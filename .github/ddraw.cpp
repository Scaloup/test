// ddraw.cpp (v2) - proxy DirectDraw + rendu HD pour Warcraft Adventures (WcAdv.exe / play44.dll), x86.
//
// Principe : le moteur (play44.dll) dessine dans une surface DirectDraw 8 bits 640x480. On laisse faire, mais on
// s'accroche a ses fonctions de decodage / copie de fond / sprites pour dessiner EN PLUS, dans un tampon HD,
// la version haute resolution de chaque element (fichier de HD\LOAD, sinon l'original agrandi). Ce tampon est
// affiche dans une fenetre transparente aux clics posee sur la fenetre du jeu.
//
// Dossiers (a cote de la DLL) :  HD\DUMP  (images utilisees par le jeu, a upscaler)
//                                HD\LOAD  (vos images upscalees, meme nom, .png ou .dds BC7)
//                                HD\config.ini, HD\hd_log.txt
// La vraie DLL DirectDraw (dgVoodoo) doit etre renommee "ddraw_dgv.dll".
#define _CRT_SECURE_NO_WARNINGS
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <tlhelp32.h>
#include <wincodec.h>
#include <cstdio>
#include <cstdint>
#include <cstdarg>
#include <cstring>
#include <cstddef>
#include <mutex>
#include <string>
#include <vector>
#include <array>
#include <unordered_map>
#include "hdcore.h"

#pragma comment(lib,"ole32.lib")
#pragma comment(lib,"windowscodecs.lib")
#pragma comment(lib,"user32.lib")
#pragma comment(lib,"gdi32.lib")
#pragma comment(linker,"/EXPORT:DirectDrawCreate=_DirectDrawCreate@12")
#pragma comment(linker,"/EXPORT:DirectDrawCreateEx=_DirectDrawCreateEx@16")
#pragma comment(linker,"/EXPORT:DirectDrawEnumerateA=_DirectDrawEnumerateA@8")
#pragma comment(linker,"/EXPORT:DirectDrawEnumerateW=_DirectDrawEnumerateW@8")
#pragma comment(linker,"/EXPORT:DirectDrawEnumerateExA=_DirectDrawEnumerateExA@12")
#pragma comment(linker,"/EXPORT:DirectDrawEnumerateExW=_DirectDrawEnumerateExW@12")
#pragma comment(linker,"/EXPORT:DirectDrawCreateClipper=_DirectDrawCreateClipper@12")

static_assert(sizeof(void*)==4,"Compiler en x86 (32 bits)");

// ---------------- structures DirectDraw minimales ----------------
struct PF { DWORD size,flags,fourcc,bpp,rm,gm,bm,am; };
struct SD { DWORD size,flags,height,width; LONG pitch; DWORD back,mip,alpha,res; void* lp; DWORD ck[8]; PF pf; DWORD caps; };
static_assert(offsetof(SD,pf)==72 && offsetof(SD,caps)==104,"layout SD");

// ---------------- etat global ----------------
static HINSTANCE g_inst; static HMODULE g_real;
static std::wstring g_dir,g_dump,g_load;
static FILE* g_log; static std::recursive_mutex g_mx; static std::once_flag g_once;
static hd::Core g_core;
static bool g_present=true, g_halftone=true, g_dumpOn=true, g_logOn=true;
static HWND g_game=nullptr, g_ov=nullptr;
static void* g_frameSurf=nullptr;
static long g_frames=0, g_shadeCalls=0, g_rectOut=0, g_maskOut=0;

static void Log(const char* f,...){ if(!g_log||!g_logOn) return; va_list a; va_start(a,f); vfprintf(g_log,f,a); va_end(a); fputc('\n',g_log); fflush(g_log); }

struct VT{ void* o[40]; };
static std::unordered_map<void**,VT> g_vt;
struct Surf{ bool skip=false; void* pal=nullptr; uint8_t* lp=nullptr; LONG pitch=0; int w=0,h=0,bpp=0; bool pal8=false,rgb=false,ro=false; };
static std::unordered_map<void*,Surf> g_surf;
typedef std::array<uint32_t,256> Pal;
static std::unordered_map<void*,Pal> g_pal; static Pal g_cur{}; static void* g_curPal=nullptr;
static int g_logCS=0;

typedef HRESULT (WINAPI *LockFn)(void*,RECT*,void*,DWORD,HANDLE);
typedef HRESULT (WINAPI *UnlockFn)(void*,void*);
typedef HRESULT (WINAPI *CreateSurfFn)(void*,void*,void**,void*);
typedef HRESULT (WINAPI *GetAttFn)(void*,void*,void**);
typedef HRESULT (WINAPI *SetPalFn)(void*,void*);
typedef HRESULT (WINAPI *QIFn)(void*,REFIID,void**);
typedef ULONG   (WINAPI *RelFn)(void*);
typedef HRESULT (WINAPI *GetPFFn)(void*,PF*);
typedef HRESULT (WINAPI *PalEntFn)(void*,DWORD,DWORD,DWORD,PALETTEENTRY*);
typedef HRESULT (WINAPI *CoopFn)(void*,HWND,DWORD);

template<class F> static F Orig(void* self,int i){
  std::lock_guard<std::recursive_mutex> l(g_mx);
  auto it=g_vt.find(*(void***)self); return it==g_vt.end()?nullptr:(F)it->second.o[i]; }

struct H{ int i; void* f; };
static void PatchVT(void** vt,const H* h,int n){
  std::lock_guard<std::recursive_mutex> l(g_mx);
  if(g_vt.count(vt)) return;
  VT& v=g_vt[vt]; memset(&v,0,sizeof v);
  for(int k=0;k<n;k++){ DWORD old; void** slot=&vt[h[k].i];
    if(!VirtualProtect(slot,4,PAGE_EXECUTE_READWRITE,&old)) continue;
    v.o[h[k].i]=*slot; *slot=h[k].f; VirtualProtect(slot,4,old,&old); } }

// ---------------- WIC : lecture / ecriture d'images ----------------
template<class T> struct Ptr{ T* p=nullptr; ~Ptr(){ if(p)p->Release(); } T** operator&(){return &p;} T* operator->(){return p;} operator T*(){return p;} };
static const GUID kWicClsid={0xcacaf262,0x9370,0x4615,{0xa1,0x3b,0x9f,0x55,0x39,0xda,0x4c,0x0a}};
static IWICImagingFactory* Wic(){
  static IWICImagingFactory* f=nullptr;
  CoInitializeEx(nullptr,COINIT_APARTMENTTHREADED);
  if(!f) CoCreateInstance(kWicClsid,nullptr,CLSCTX_INPROC_SERVER,__uuidof(IWICImagingFactory),(void**)&f);
  return f; }
static bool SavePNG(const std::wstring& path,const uint8_t* bgra,UINT w,UINT h){
  IWICImagingFactory* F=Wic(); if(!F) return false;
  Ptr<IWICStream> st; Ptr<IWICBitmapEncoder> enc; Ptr<IWICBitmapFrameEncode> fr; Ptr<IPropertyBag2> pb;
  if(FAILED(F->CreateStream(&st))) return false;
  if(FAILED(st->InitializeFromFilename(path.c_str(),GENERIC_WRITE))) return false;
  if(FAILED(F->CreateEncoder(GUID_ContainerFormatPng,nullptr,&enc))) return false;
  if(FAILED(enc->Initialize(st,WICBitmapEncoderNoCache))) return false;
  if(FAILED(enc->CreateNewFrame(&fr,&pb))) return false;
  if(FAILED(fr->Initialize(pb))) return false;
  fr->SetSize(w,h); WICPixelFormatGUID pf=GUID_WICPixelFormat32bppBGRA; fr->SetPixelFormat(&pf);
  if(FAILED(fr->WritePixels(h,w*4,w*h*4,(BYTE*)bgra))) return false;
  if(FAILED(fr->Commit())) return false; return SUCCEEDED(enc->Commit()); }
static bool LoadImageFile(const std::wstring& path,hd::Img& out){     // PNG ou DDS (BC7 inclus, Windows 10+)
  IWICImagingFactory* F=Wic(); if(!F) return false;
  Ptr<IWICBitmapDecoder> dec; Ptr<IWICBitmapFrameDecode> fr; Ptr<IWICFormatConverter> cv;
  if(FAILED(F->CreateDecoderFromFilename(path.c_str(),nullptr,GENERIC_READ,WICDecodeMetadataCacheOnDemand,&dec))) return false;
  if(FAILED(dec->GetFrame(0,&fr))) return false;
  if(FAILED(F->CreateFormatConverter(&cv))) return false;
  if(FAILED(cv->Initialize(fr,GUID_WICPixelFormat32bppBGRA,WICBitmapDitherTypeNone,nullptr,0.0,WICBitmapPaletteTypeCustom))) return false;
  UINT w=0,h=0; cv->GetSize(&w,&h); if(!w||!h||w>16384||h>16384) return false;
  out.w=(int)w; out.h=(int)h; out.px.resize((size_t)w*h);
  return SUCCEEDED(cv->CopyPixels(nullptr,w*4,(UINT)(out.px.size()*4),(BYTE*)out.px.data())); }

static std::wstring Widen(const std::string& s){ return std::wstring(s.begin(),s.end()); }
static bool Exists(const std::wstring& p){ return GetFileAttributesW(p.c_str())!=INVALID_FILE_ATTRIBUTES; }

static bool CbLoad(const std::string& stem,hd::Img& out){
  std::wstring a=g_load+Widen(stem);
  if(Exists(a+L".dds") && LoadImageFile(a+L".dds",out)) return true;
  if(Exists(a+L".png") && LoadImageFile(a+L".png",out)) return true;
  return false; }
static void CbDump(const hd::Entry& e,int key,const uint32_t* pal){
  if(!g_dumpOn) return;
  std::wstring p=g_dump+Widen(e.stem)+L".png"; if(Exists(p)) return;
  std::vector<uint32_t> px((size_t)e.w*e.h);
  for(int k=0;k<e.h;k++){ int r=g_core.bottomUp? e.h-1-k : k;
    for(int c=0;c<e.w;c++){ uint8_t idx=e.base[(size_t)r*e.w+c]; uint32_t col=pal[idx];
      if(key>=0 && (idx==key || idx==0xFF)) col&=0x00FFFFFFu;       // transparent
      px[(size_t)k*e.w+c]=col; } }
  if(!SavePNG(p,(const uint8_t*)px.data(),e.w,e.h)) Log("echec ecriture %ls",p.c_str()); }
static void CbLog(const char* m){ Log("%s",m); }

// ---------------- affichage : fenetre transparente aux clics ----------------
static HANDLE g_ovReady=nullptr;
static LRESULT CALLBACK OvProc(HWND h,UINT m,WPARAM w,LPARAM l){
  if(m==WM_NCHITTEST) return HTTRANSPARENT;
  if(m==WM_ERASEBKGND) return 1;
  if(m==WM_MOUSEACTIVATE) return MA_NOACTIVATE;
  return DefWindowProcW(h,m,w,l); }
static DWORD WINAPI OvThread(LPVOID){
  WNDCLASSW wc; memset(&wc,0,sizeof wc); wc.lpfnWndProc=OvProc; wc.hInstance=g_inst; wc.lpszClassName=L"WcAdvHDOverlay";
  RegisterClassW(&wc);
  g_ov=CreateWindowExW(WS_EX_LAYERED|WS_EX_TRANSPARENT|WS_EX_NOACTIVATE|WS_EX_TOOLWINDOW|WS_EX_TOPMOST,L"WcAdvHDOverlay",L"",WS_POPUP,0,0,640,480,nullptr,nullptr,g_inst,nullptr);
  if(g_ov){ SetLayeredWindowAttributes(g_ov,0,255,LWA_ALPHA); ShowWindow(g_ov,SW_SHOWNOACTIVATE); }
  SetEvent(g_ovReady);
  MSG msg; while(GetMessageW(&msg,nullptr,0,0)>0){ TranslateMessage(&msg); DispatchMessageW(&msg); }
  return 0; }

static std::vector<uint32_t> g_low;
static void Present(bool hdOK){
  if(!g_present) return;
  if(!g_game){ g_game=GetActiveWindow(); if(!g_game) return; }
  if(!g_ov){
    if(!g_ovReady) g_ovReady=CreateEventW(nullptr,TRUE,FALSE,nullptr);
    HANDLE t=CreateThread(nullptr,0,OvThread,nullptr,0,nullptr); if(t) CloseHandle(t);
    WaitForSingleObject(g_ovReady,3000); if(!g_ov){ Log("creation de la fenetre d'affichage impossible"); g_present=false; return; }
    Log("fenetre d'affichage creee"); }
  // la fenetre d'affichage n'est visible que lorsque le jeu est au premier plan
  { HWND fg=GetForegroundWindow(); DWORD pid=0; if(fg) GetWindowThreadProcessId(fg,&pid);
    bool show=(pid==GetCurrentProcessId()); static bool shown=true;
    if(show!=shown){ ShowWindow(g_ov,show?SW_SHOWNOACTIVATE:SW_HIDE); shown=show; }
    if(!show) return; }
  const std::vector<uint32_t>* buf=&g_core.H;
  if(!hdOK){ g_core.BuildLowres(g_low); buf=&g_low; }
  int HW=g_core.HW(), HH=g_core.HH(); if(HW<=0||HH<=0||buf->size()<(size_t)HW*HH) return;
  RECT cr; if(!GetClientRect(g_game,&cr)) return; int cw=cr.right-cr.left, ch=cr.bottom-cr.top; if(cw<=0||ch<=0) return;
  POINT pt={0,0}; ClientToScreen(g_game,&pt);
  static RECT lastCr; static POINT lastPt={-1,-1};
  if(memcmp(&lastCr,&cr,sizeof cr)||lastPt.x!=pt.x||lastPt.y!=pt.y){
    SetWindowPos(g_ov,nullptr,pt.x,pt.y,cw,ch,SWP_NOACTIVATE|SWP_NOZORDER|SWP_SHOWWINDOW);
    lastCr=cr; lastPt=pt; HDC d=GetDC(g_ov); if(d){ RECT all={0,0,cw,ch}; FillRect(d,&all,(HBRUSH)GetStockObject(BLACK_BRUSH)); ReleaseDC(g_ov,d);} }
  // rectangle 4:3 centre
  int dw=cw, dh=(int)((long long)cw*HH/HW); if(dh>ch){ dh=ch; dw=(int)((long long)ch*HW/HH); }
  int dx=(cw-dw)/2, dy=(ch-dh)/2;
  BITMAPINFO bi; memset(&bi,0,sizeof bi); bi.bmiHeader.biSize=sizeof(BITMAPINFOHEADER); bi.bmiHeader.biWidth=HW; bi.bmiHeader.biHeight=-HH;
  bi.bmiHeader.biPlanes=1; bi.bmiHeader.biBitCount=32; bi.bmiHeader.biCompression=BI_RGB;
  HDC dc=GetDC(g_ov); if(!dc) return;
  SetStretchBltMode(dc,g_halftone?HALFTONE:COLORONCOLOR); if(g_halftone) SetBrushOrgEx(dc,0,0,nullptr);
  StretchDIBits(dc,dx,dy,dw,dh,0,0,HW,HH,buf->data(),&bi,DIB_RGB_COLORS,SRCCOPY);
  ReleaseDC(g_ov,dc); }

static void EndFrameAndPresent(){
  bool ok=g_core.EndFrame(); Present(ok);
  if(++g_frames%300==1) Log("cadre %ld (copies hors cadre=%ld, masques hors cadre=%ld, ombres=%ld) : bitmaps=%zu rect=%ld masque=%ld pixelsHD=%ld pixelsRepli=%ld tuilesRattrapees=%ld srcInconnue=%ld hd=%d",
      g_frames,g_rectOut,g_maskOut,g_shadeCalls,g_core.BitmapCount(),g_core.nRect,g_core.nMask,g_core.nHdPix,g_core.nFbPix,g_core.nTiles,g_core.nUnknownSrc,(int)ok); }

// ---------------- accrochage dans play44.dll ----------------
static void* MakeHook(uint8_t* target,size_t n,void* hook){
  uint8_t* tr=(uint8_t*)VirtualAlloc(nullptr,32,MEM_COMMIT|MEM_RESERVE,PAGE_EXECUTE_READWRITE); if(!tr) return nullptr;
  memcpy(tr,target,n); tr[n]=0xE9; *(int32_t*)(tr+n+1)=(int32_t)((target+n)-(tr+n+5));
  DWORD old; if(!VirtualProtect(target,n,PAGE_EXECUTE_READWRITE,&old)) return nullptr;
  target[0]=0xE9; *(int32_t*)(target+1)=(int32_t)((uint8_t*)hook-(target+5)); for(size_t i=5;i<n;i++) target[i]=0x90;
  VirtualProtect(target,n,old,&old); FlushInstructionCache(GetCurrentProcess(),target,n);
  return tr; }

typedef void* (__cdecl *DecodeFn)(const uint8_t*,void*,void*);
typedef void  (__cdecl *RectFn)(uint8_t*,const uint8_t*,int,int,int,int);
typedef void  (__cdecl *MaskFn)(uint8_t*,const uint8_t*,const uint8_t*,int,int,int,int,int,int);
typedef void  (__cdecl *ProbeFn)(int,int,int,int,int,int,int,int,int,int);
static DecodeFn o_decode; static RectFn o_rect; static MaskFn o_mask; static ProbeFn o_shade; 

static void* __cdecl h_decode(const uint8_t* hdr,void* rc,void* fl){
  void* r=o_decode(hdr,rc,fl);
  if(r&&hdr){ int h=*(const int16_t*)(hdr+2), w=*(const int16_t*)(hdr+4);
    if(w>0&&h>0&&w<=4096&&h<=4096){ std::lock_guard<std::recursive_mutex> l(g_mx); g_core.Register((uint8_t*)r,w,h); } }
  return r; }
static void __cdecl h_rect(uint8_t* d,const uint8_t* s,int w,int h,int ds,int ss){
  o_rect(d,s,w,h,ds,ss);
  std::lock_guard<std::recursive_mutex> l(g_mx);
  if(g_core.InFrame(d)) g_core.RectCopy(d,s,w,h,ds,ss);
  else if(++g_rectOut<=20) Log("sonde copie HORS cadre : dst=%p src=%p w=%d h=%d dstStride=%d srcStride=%d",(void*)d,(const void*)s,w,h,ds,ss); }
static void __cdecl h_mask(uint8_t* d,const uint8_t* s,const uint8_t* bg,int w,int h,int ds,int ss,int bs,int key){
  o_mask(d,s,bg,w,h,ds,ss,bs,key);
  std::lock_guard<std::recursive_mutex> l(g_mx);
  if(g_core.InFrame(d)) g_core.Masked(d,s,bg,w,h,ds,ss,bs,(uint8_t)key);
  else if(++g_maskOut<=20) Log("sonde masque HORS cadre : dst=%p src=%p bg=%p w=%d h=%d %d %d %d key=%d",(void*)d,(const void*)s,(const void*)bg,w,h,ds,ss,bs,key); }
static void __cdecl h_shade(int a,int b,int c,int d,int e,int f,int g,int h,int i,int j){
  if(++g_shadeCalls<=10) Log("sonde 10005a20 (sprites ombres ?) : %08X %08X %08X w=%d h=%d %d %d %d %d",a,b,c,d,e,f,g,h,i);
  o_shade(a,b,c,d,e,f,g,h,i,j); }

static bool Match(uint8_t* p,const uint8_t* sig,size_t n){ return !memcmp(p,sig,n); }
static bool InstallHooks(HMODULE m){
  uint8_t* b=(uint8_t*)m;
  static const uint8_t sDec[]={0x51,0x8B,0x54,0x24,0x08};
  static const uint8_t sRect[]={0x8B,0x54,0x24,0x04,0x8B,0x4C,0x24,0x08};
  static const uint8_t sMask[]={0x55,0x8B,0xEC,0x51,0x53};
  static const uint8_t sShade[]={0x55,0x8B,0xEC,0x83,0xEC,0x08};
  if(!Match(b+0x14C30,sDec,5)||!Match(b+0x5B60,sRect,8)||!Match(b+0x5910,sMask,5)||!Match(b+0x5A20,sShade,6)){
    Log("play44.dll : version inconnue (octets differents) - rendu HD desactive"); return false; }
  o_decode=(DecodeFn)MakeHook(b+0x14C30,5,(void*)h_decode);
  o_rect  =(RectFn)  MakeHook(b+0x5B60, 8,(void*)h_rect);
  o_mask  =(MaskFn)  MakeHook(b+0x5910, 5,(void*)h_mask);
  o_shade =(ProbeFn) MakeHook(b+0x5A20, 6,(void*)h_shade);
  Log("play44.dll accroche (base %p) : decodeur=%p copie=%p masque=%p",(void*)b,(void*)o_decode,(void*)o_rect,(void*)o_mask);
  return o_decode&&o_rect&&o_mask&&o_shade; }

static HMODULE FindPlayDll(){
  HANDLE s=CreateToolhelp32Snapshot(TH32CS_SNAPMODULE|TH32CS_SNAPMODULE32,GetCurrentProcessId()); if(s==INVALID_HANDLE_VALUE) return nullptr;
  MODULEENTRY32W me; me.dwSize=sizeof me; HMODULE found=nullptr;
  if(Module32FirstW(s,&me)) do{
    if(GetProcAddress(me.hModule,"GetAP")&&GetProcAddress(me.hModule,"InitSubscriber")&&GetProcAddress(me.hModule,"DeInitSubscriber")){ found=me.hModule; break; }
  } while(Module32NextW(s,&me));
  CloseHandle(s); return found; }
static DWORD WINAPI HookThread(LPVOID){
  for(int i=0;i<1200;i++){ HMODULE m=FindPlayDll(); if(m){ InstallHooks(m); return 0; } Sleep(100); }
  Log("play44.dll introuvable"); return 0; }

// ---------------- hooks DirectDraw ----------------
static void PatchDD(void* dd); static void PatchSurf(void* s); static void PatchPal(void* p);
static const GUID kDD[]={{0x6C14DB80,0xA733,0x11CE,{0xA5,0x21,0x00,0x20,0xAF,0x0B,0xE5,0x60}},{0xB3A6F3E0,0x2B43,0x11CF,{0xA2,0xDE,0x00,0xAA,0x00,0xB9,0x33,0x56}},
  {0x9C59509A,0x39BD,0x11D1,{0x8C,0x4A,0x00,0xC0,0x4F,0xD9,0x30,0xC5}},{0x15E65EC0,0x3B9C,0x11D2,{0xB9,0x2F,0x00,0x60,0x97,0x97,0xEA,0x5B}}};
static const GUID kSurf[]={{0x6C14DB81,0xA733,0x11CE,{0xA5,0x21,0x00,0x20,0xAF,0x0B,0xE5,0x60}},{0x57805885,0x6EEC,0x11CF,{0x94,0x41,0xA8,0x23,0x03,0xC1,0x0E,0x27}},
  {0xDA044E00,0x69B2,0x11D0,{0xA1,0xD5,0x00,0xAA,0x00,0xB8,0xDF,0xBB}},{0x0B2B8630,0xAD35,0x11D0,{0x8E,0xA6,0x00,0x60,0x97,0x97,0xEA,0x5B}},
  {0x06675A80,0x3B9B,0x11D2,{0xB9,0x2F,0x00,0x60,0x97,0x97,0xEA,0x5B}}};
static bool IsIn(REFIID id,const GUID* a,int n){ for(int i=0;i<n;i++) if(IsEqualGUID(id,a[i])) return true; return false; }

static HRESULT WINAPI QI_H(void* self,REFIID iid,void** out){
  HRESULT hr=Orig<QIFn>(self,0)(self,iid,out);
  if(SUCCEEDED(hr)&&out&&*out){ if(IsIn(iid,kDD,4)) PatchDD(*out); else if(IsIn(iid,kSurf,5)) PatchSurf(*out); }
  return hr; }

static ULONG WINAPI Release_H(void* self){
  RelFn f=Orig<RelFn>(self,2); ULONG r=f(self);
  if(r==0){ std::lock_guard<std::recursive_mutex> l(g_mx); g_surf.erase(self); g_pal.erase(self); if(self==g_frameSurf) g_frameSurf=nullptr; }
  return r; }

static HRESULT WINAPI CoopLevel_H(void* self,HWND hwnd,DWORD fl){
  if(hwnd) g_game=hwnd;
  return Orig<CoopFn>(self,20)(self,hwnd,fl); }

static HRESULT WINAPI CreateSurf_H(void* self,void* desc,void** out,void* outer){
  HRESULT hr=Orig<CreateSurfFn>(self,6)(self,desc,out,outer);
  if(SUCCEEDED(hr)&&out&&*out){
    PatchSurf(*out); SD* d=(SD*)desc; DWORD caps=(d&&(d->flags&1))?d->caps:0;
    std::lock_guard<std::recursive_mutex> l(g_mx); Surf& s=g_surf[*out]; s=Surf(); s.skip=(caps&(0x4|0x10|0x20|0x200))!=0;
    if(g_logCS++<100 && d) Log("CreateSurface %p caps=%08X %ux%u skip=%d",*out,caps,(d->flags&4)?d->width:0,(d->flags&2)?d->height:0,(int)s.skip); }
  return hr; }

static HRESULT WINAPI GetAtt_H(void* self,void* caps,void** out){
  HRESULT hr=Orig<GetAttFn>(self,12)(self,caps,out);
  if(SUCCEEDED(hr)&&out&&*out){ PatchSurf(*out); std::lock_guard<std::recursive_mutex> l(g_mx); g_surf[*out].skip=true; }
  return hr; }

static void ApplyPal(const Pal& a){ g_cur=a; g_core.SetPalette(a.data()); }
static void SnapPal(void* pal){
  PALETTEENTRY e[256]; memset(e,0,sizeof e);
  auto f=(PalEntFn)(*(void***)pal)[4];
  if(FAILED(f(pal,0,0,256,e))) return;
  Pal a; for(int i=0;i<256;i++) a[i]=e[i].peBlue|((uint32_t)e[i].peGreen<<8)|((uint32_t)e[i].peRed<<16)|0xFF000000u;
  std::lock_guard<std::recursive_mutex> l(g_mx); g_pal[pal]=a; g_curPal=pal; ApplyPal(a); }

static HRESULT WINAPI SetPal_H(void* self,void* pal){
  HRESULT hr=Orig<SetPalFn>(self,31)(self,pal);
  if(SUCCEEDED(hr)&&pal){ PatchPal(pal); SnapPal(pal); std::lock_guard<std::recursive_mutex> l(g_mx); g_surf[self].pal=pal; }
  return hr; }

static HRESULT WINAPI SetEnt_H(void* self,DWORD fl,DWORD start,DWORD cnt,PALETTEENTRY* e){
  HRESULT hr=Orig<PalEntFn>(self,6)(self,fl,start,cnt,e);
  if(SUCCEEDED(hr)&&e){ std::lock_guard<std::recursive_mutex> l(g_mx); Pal& a=g_pal[self];
    for(DWORD i=0;i<cnt&&start+i<256;i++) a[start+i]=e[i].peBlue|((uint32_t)e[i].peGreen<<8)|((uint32_t)e[i].peRed<<16)|0xFF000000u;
    if(self==g_curPal) ApplyPal(a); }
  return hr; }

static HRESULT WINAPI Lock_H(void* self,RECT* r,void* desc,DWORD fl,HANDLE ev){
  HRESULT hr=Orig<LockFn>(self,25)(self,r,desc,fl,ev);
  if(SUCCEEDED(hr)&&desc){ SD* d=(SD*)desc; PF pf=d->pf;
    if(!(d->flags&0x1000)||pf.size==0){ memset(&pf,0,sizeof pf); pf.size=32; auto f=(GetPFFn)(*(void***)self)[21]; if(FAILED(f(self,&pf))) memset(&pf,0,sizeof pf); }
    std::lock_guard<std::recursive_mutex> l(g_mx); Surf& s=g_surf[self];
    s.lp=(uint8_t*)d->lp; s.pitch=d->pitch; s.w=r?r->right-r->left:(int)d->width; s.h=r?r->bottom-r->top:(int)d->height;
    s.bpp=pf.bpp; s.pal8=(pf.flags&0x20)!=0; s.rgb=(pf.flags&0x40)!=0; s.ro=(fl&0x10)!=0;
    if(!s.skip&&!s.ro&&s.pal8&&!r&&s.w>=320&&s.h>=200&&s.lp){ g_core.BeginFrame(s.lp,s.pitch,s.w,s.h); g_frameSurf=self; } }
  return hr; }

static HRESULT WINAPI Unlock_H(void* self,void* p){
  { std::lock_guard<std::recursive_mutex> l(g_mx);
    if(self==g_frameSurf){ g_frameSurf=nullptr; EndFrameAndPresent(); } }
  return Orig<UnlockFn>(self,32)(self,p); }

static void PatchDD(void* dd){ void** vt=*(void***)dd; static const H h[]={{0,(void*)QI_H},{6,(void*)CreateSurf_H},{20,(void*)CoopLevel_H}}; PatchVT(vt,h,3); }
static void PatchSurf(void* s){ void** vt=*(void***)s;
  static const H h[]={{0,(void*)QI_H},{2,(void*)Release_H},{12,(void*)GetAtt_H},{25,(void*)Lock_H},{31,(void*)SetPal_H},{32,(void*)Unlock_H}}; PatchVT(vt,h,6); }
static void PatchPal(void* p){ void** vt=*(void***)p; static const H h[]={{2,(void*)Release_H},{6,(void*)SetEnt_H}}; PatchVT(vt,h,2); }

// ---------------- initialisation + exports ----------------
static void Init(){ std::call_once(g_once,[]{
  wchar_t p[MAX_PATH]; GetModuleFileNameW(g_inst,p,MAX_PATH); wchar_t* sl=wcsrchr(p,L'\\'); if(sl)*sl=0;
  g_dir=p; CreateDirectoryW((g_dir+L"\\HD").c_str(),nullptr);
  CreateDirectoryW((g_dir+L"\\HD\\DUMP").c_str(),nullptr); CreateDirectoryW((g_dir+L"\\HD\\LOAD").c_str(),nullptr);
  g_dump=g_dir+L"\\HD\\DUMP\\"; g_load=g_dir+L"\\HD\\LOAD\\";
  std::wstring ini=g_dir+L"\\HD\\config.ini";
  if(!Exists(ini)){ WritePrivateProfileStringW(L"HD",L"Scale",L"4",ini.c_str()); WritePrivateProfileStringW(L"HD",L"Present",L"1",ini.c_str());
    WritePrivateProfileStringW(L"HD",L"Halftone",L"1",ini.c_str()); WritePrivateProfileStringW(L"HD",L"Dump",L"1",ini.c_str());
    WritePrivateProfileStringW(L"HD",L"BottomUp",L"1",ini.c_str()); WritePrivateProfileStringW(L"HD",L"Log",L"1",ini.c_str()); }
  int S=(int)GetPrivateProfileIntW(L"HD",L"Scale",4,ini.c_str()); if(S<1)S=1; if(S>8)S=8; g_core.S=S;
  g_present=GetPrivateProfileIntW(L"HD",L"Present",1,ini.c_str())!=0; g_halftone=GetPrivateProfileIntW(L"HD",L"Halftone",1,ini.c_str())!=0;
  g_dumpOn=GetPrivateProfileIntW(L"HD",L"Dump",1,ini.c_str())!=0; g_core.bottomUp=GetPrivateProfileIntW(L"HD",L"BottomUp",1,ini.c_str())!=0;
  g_logOn=GetPrivateProfileIntW(L"HD",L"Log",1,ini.c_str())!=0;
  g_log=_wfopen((g_dir+L"\\HD\\hd_log.txt").c_str(),L"w");
  g_core.cb.load=CbLoad; g_core.cb.dump=CbDump; g_core.cb.logf=CbLog;
  g_real=LoadLibraryW((g_dir+L"\\ddraw_dgv.dll").c_str());
  if(!g_real){ wchar_t sys[MAX_PATH]; GetSystemDirectoryW(sys,MAX_PATH); g_real=LoadLibraryW((std::wstring(sys)+L"\\ddraw.dll").c_str());
    Log("ddraw_dgv.dll introuvable : ddraw.dll systeme utilise (sans dgVoodoo)"); }
  Log("HD v2 initialise : echelle x%d, dossier %ls",S,g_dir.c_str());
  HANDLE t=CreateThread(nullptr,0,HookThread,nullptr,0,nullptr); if(t) CloseHandle(t); }); }

template<class F> static F Real(const char* n){ Init(); return g_real?(F)GetProcAddress(g_real,n):nullptr; }

extern "C" HRESULT WINAPI DirectDrawCreate(GUID* g,void** out,void* outer){
  auto f=Real<HRESULT(WINAPI*)(GUID*,void**,void*)>("DirectDrawCreate"); if(!f) return E_FAIL;
  HRESULT hr=f(g,out,outer); if(SUCCEEDED(hr)&&out&&*out) PatchDD(*out); return hr; }
extern "C" HRESULT WINAPI DirectDrawCreateEx(GUID* g,void** out,REFIID iid,void* outer){
  auto f=Real<HRESULT(WINAPI*)(GUID*,void**,REFIID,void*)>("DirectDrawCreateEx"); if(!f) return E_FAIL;
  HRESULT hr=f(g,out,iid,outer); if(SUCCEEDED(hr)&&out&&*out) PatchDD(*out); return hr; }
extern "C" HRESULT WINAPI DirectDrawEnumerateA(void* cb,void* ctx){ auto f=Real<HRESULT(WINAPI*)(void*,void*)>("DirectDrawEnumerateA"); return f?f(cb,ctx):E_FAIL; }
extern "C" HRESULT WINAPI DirectDrawEnumerateW(void* cb,void* ctx){ auto f=Real<HRESULT(WINAPI*)(void*,void*)>("DirectDrawEnumerateW"); return f?f(cb,ctx):E_FAIL; }
extern "C" HRESULT WINAPI DirectDrawEnumerateExA(void* cb,void* ctx,DWORD fl){ auto f=Real<HRESULT(WINAPI*)(void*,void*,DWORD)>("DirectDrawEnumerateExA"); return f?f(cb,ctx,fl):E_FAIL; }
extern "C" HRESULT WINAPI DirectDrawEnumerateExW(void* cb,void* ctx,DWORD fl){ auto f=Real<HRESULT(WINAPI*)(void*,void*,DWORD)>("DirectDrawEnumerateExW"); return f?f(cb,ctx,fl):E_FAIL; }
extern "C" HRESULT WINAPI DirectDrawCreateClipper(DWORD fl,void** out,void* outer){ auto f=Real<HRESULT(WINAPI*)(DWORD,void**,void*)>("DirectDrawCreateClipper"); return f?f(fl,out,outer):E_FAIL; }

BOOL APIENTRY DllMain(HINSTANCE h,DWORD reason,LPVOID){ if(reason==DLL_PROCESS_ATTACH){ g_inst=h; DisableThreadLibraryCalls(h);} return TRUE; }
