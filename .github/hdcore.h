// hdcore.h - noyau portable du compositeur HD (aucune dependance Windows).
// Idee : on laisse le moteur dessiner normalement dans la surface 8 bits 640x480 (F).
// A chaque copie de fond / sprite interceptee, on dessine en plus, dans un tampon HD (H),
// la version haute resolution du meme element (image remplacee, ou a defaut l'original agrandi).
#pragma once
#include <cstdint>
#include <cstring>
#include <cstdio>
#include <cstdarg>
#include <vector>
#include <map>
#include <string>
#include <functional>
#include <algorithm>

namespace hd {

inline uint64_t Fnv(const void* p, size_t n, uint64_t h = 1469598103934665603ULL) {
  auto b = (const uint8_t*)p; for (size_t i = 0; i < n; i++) { h ^= b[i]; h *= 1099511628211ULL; } return h; }
inline int FloorDiv(int a, int b) { int q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) q--; return q; }

struct Img { int w = 0, h = 0; std::vector<uint32_t> px; };      // BGRA (0xAARRGGBB), alpha non premultipliee

struct Entry {                                                     // un bitmap decode par le moteur
  uint8_t* base = nullptr; int w = 0, h = 0; uint64_t hash = 0; std::string stem;
  uint8_t sa[8] = {0}, sb[8] = {0}; int nsig = 0;
  bool tried = false, has = false, dumped = false; Img img;
};

struct Callbacks {
  std::function<bool(const std::string& stem, Img& out)> load;     // charge HD\LOAD\<stem>.(dds|png)
  std::function<void(const Entry& e, int key, const uint32_t* pal)> dump;   // ecrit HD\DUMP\<stem>.png
  std::function<void(const char* msg)> logf;
};

class Core {
public:
  int S = 4;                // facteur d'agrandissement du tampon HD
  bool bottomUp = true;     // les bitmaps du moteur sont stockes de bas en haut (comme dans les .rsc)
  int logLimit = 40;        // nb d'appels detailles journalises par fonction
  Callbacks cb;
  uint32_t pal[256];        // palette courante (BGRA)
  std::vector<uint32_t> H;  // tampon HD (fw*S) x (fh*S)
  uint8_t* F = nullptr; int pitch = 0, fw = 0, fh = 0; bool active = false;
  // statistiques
  long nRect = 0, nMask = 0, nHdPix = 0, nFbPix = 0, nTiles = 0, nUnknownSrc = 0;

  Core() { for (int i = 0; i < 256; i++) pal[i] = 0xFF000000u | (i * 0x010101u); }

  // ---------- registre des bitmaps ----------
  void Register(uint8_t* p, int w, int h) {
    if (!p || w <= 0 || h <= 0) return;
    size_t n = (size_t)w * h;
    // retire les anciennes entrees qui chevauchent cette zone (memoire reutilisee)
    for (auto it = bmp.begin(); it != bmp.end();) {
      uint8_t* b = it->second.base; size_t bn = (size_t)it->second.w * it->second.h;
      if (b < p + n && p < b + bn) it = bmp.erase(it); else ++it; }
    Entry e; e.base = p; e.w = w; e.h = h;
    int32_t dims[2] = { w, h };
    e.hash = Fnv(dims, sizeof dims, Fnv(p, n));
    char buf[64]; snprintf(buf, sizeof buf, "%dx%d_%016llX", w, h, (unsigned long long)e.hash); e.stem = buf;
    e.nsig = (int)std::min<size_t>(8, n); memcpy(e.sa, p, e.nsig); memcpy(e.sb, p + n - e.nsig, e.nsig);
    bmp[(uintptr_t)p] = std::move(e);
  }
  Entry* Find(const uint8_t* p) {
    if (!p) return nullptr;
    auto it = bmp.upper_bound((uintptr_t)p); if (it == bmp.begin()) return nullptr; --it;
    Entry& e = it->second; size_t n = (size_t)e.w * e.h;
    if (p < e.base || p >= e.base + n) return nullptr;
    if (memcmp(e.base, e.sa, e.nsig) || memcmp(e.base + n - e.nsig, e.sb, e.nsig)) { bmp.erase(it); return nullptr; }  // memoire reutilisee
    return &e;
  }
  size_t BitmapCount() const { return bmp.size(); }

  // ---------- cadre ----------
  void BeginFrame(uint8_t* lp, int pitch_, int w, int h) {
    F = lp; pitch = pitch_; active = true;
    if (w != fw || h != fh) {
      fw = w; fh = h; shadow.assign((size_t)w * h, 0); H.assign((size_t)w * S * h * S, 0xFF000000u);
      tx = (w + TS - 1) / TS; ty = (h + TS - 1) / TS; tileEpoch.assign((size_t)tx * ty, 0);
      FullFallback();
    }
  }
  bool InFrame(const uint8_t* d) const { return active && d >= F && d < F + (ptrdiff_t)pitch * fh; }
  void EndFrameBegin() {}

  // ---------- palette ----------
  void SetPalette(const uint32_t* p) {
    if (!memcmp(pal, p, sizeof pal)) return;
    memcpy(pal, p, sizeof pal); palEpoch++; stable = 0; }
  // A appeler a la fin de chaque cadre : renvoie true si le tampon HD est presentable.
  bool EndFrame() {
    Reconcile();
    active = false;
    if (stable < 2) { stable++; return false; }
    stable++;
    if (hdEpoch != palEpoch) {   // palette changee : on regenere les tuiles non redessinees depuis
      for (int t = 0; t < tx * ty; t++) if (tileEpoch[t] < palEpoch) { FallbackTile(t % tx, t / tx); tileEpoch[t] = palEpoch; }
      hdEpoch = palEpoch; }
    return true;
  }

  // ---------- operations interceptees (appelees APRES l'original) ----------
  void RectCopy(uint8_t* dst, const uint8_t* src, int w, int h, int dstStride, int srcStride) {
    if (!InFrame(dst) || w <= 0 || h <= 0) return;
    nRect++; bool lg = (int)nRect <= logLimit;
    Entry* e = Find(src); if (!e) nUnknownSrc++;
    if (e) Use(e, -1);
    int rs = RowStride(e, srcStride);
    if (lg) Log("RectCopy dst=%d,%d w=%d h=%d dstStride=%d srcStride=%d src=%s", RowOf(dst), ColOf(dst), w, h, dstStride, srcStride, e ? e->stem.c_str() : "inconnu");
    long off0 = e ? (long)(src - e->base) : 0;
    for (int j = 0; j < h; j++) {
      long fo = (long)(dst - F) + (long)j * dstStride; int y = FloorDiv((int)fo, pitch); int x0 = (int)(fo - (long)y * pitch);
      int r = 0, c0 = 0; if (e) { long so = off0 + (long)j * srcStride; r = FloorDiv((int)so, rs); c0 = (int)(so - (long)r * rs); }
      for (int i = 0; i < w; i++) {
        int x = x0 + i; if (y < 0 || y >= fh || x < 0 || x >= fw) continue;
        uint8_t idx = src[(long)j * srcStride + i];
        PutBlock(x, y, e, r, c0 + i, idx, true); } }
    SyncShadow(dst, w, h, dstStride);
  }

  void Masked(uint8_t* dst, const uint8_t* src, const uint8_t* bg, int w, int h, int dstStride, int srcStride, int bgStride, uint8_t key) {
    if (!InFrame(dst) || w <= 0 || h <= 0) return;
    nMask++; bool lg = (int)nMask <= logLimit;
    Entry* e = Find(src); if (!e) nUnknownSrc++;
    Entry* eb = Find(bg);
    if (e) Use(e, key);
    int rs = RowStride(e, srcStride), rb = RowStride(eb, bgStride);
    if (lg) Log("Masked dst=%d,%d w=%d h=%d dstStride=%d srcStride=%d bgStride=%d key=%d src=%s bg=%s", RowOf(dst), ColOf(dst), w, h, dstStride, srcStride, bgStride, key,
                e ? e->stem.c_str() : "inconnu", eb ? eb->stem.c_str() : "inconnu");
    long off0 = e ? (long)(src - e->base) : 0, offb = eb ? (long)(bg - eb->base) : 0;
    for (int j = 0; j < h; j++) {
      long fo = (long)(dst - F) + (long)j * dstStride; int y = FloorDiv((int)fo, pitch); int x0 = (int)(fo - (long)y * pitch);
      int r = 0, c0 = 0, rb_ = 0, cb0 = 0;
      if (e) { long so = off0 + (long)j * srcStride; r = FloorDiv((int)so, rs); c0 = (int)(so - (long)r * rs); }
      if (eb) { long bo = offb + (long)j * bgStride; rb_ = FloorDiv((int)bo, rb); cb0 = (int)(bo - (long)rb_ * rb); }
      for (int i = 0; i < w; i++) {
        int x = x0 + i; if (y < 0 || y >= fh || x < 0 || x >= fw) continue;
        uint8_t p = src[(long)j * srcStride + i];
        if (p == key) continue;
        if (p == 0xFF) {                                  // 0xFF = "laisser voir le fond" (pixel pris dans le 3e tampon)
          uint8_t q = bg[(long)j * bgStride + i]; PutBlock(x, y, eb, rb_, cb0 + i, q, true);
        } else PutBlock(x, y, e, r, c0 + i, p, false); } }
    SyncShadow(dst, w, h, dstStride);
  }

  // Compare le cadre F a l'etat connu : tout ce qui a ete modifie par une routine non interceptee
  // est rattrape en agrandissant simplement les pixels d'origine.
  void Reconcile() {
    if (!F) return;
    for (int ty_ = 0; ty_ < ty; ty_++) for (int tx_ = 0; tx_ < tx; tx_++) {
      int x0 = tx_ * TS, y0 = ty_ * TS, x1 = std::min(fw, x0 + TS), y1 = std::min(fh, y0 + TS); bool diff = false;
      for (int y = y0; y < y1 && !diff; y++) if (memcmp(F + (size_t)y * pitch + x0, &shadow[(size_t)y * fw + x0], x1 - x0)) diff = true;
      if (diff) { nTiles++; FallbackTile(tx_, ty_); tileEpoch[ty_ * tx + tx_] = palEpoch; } }
  }

  void FullFallback() { for (int ty_ = 0; ty_ < ty; ty_++) for (int tx_ = 0; tx_ < tx; tx_++) FallbackTile(tx_, ty_); hdEpoch = palEpoch; for (auto& t : tileEpoch) t = palEpoch; }

  // Version basse resolution fidele (pendant les fondus de palette) : F agrandi avec la palette courante.
  void BuildLowres(std::vector<uint32_t>& out) const {
    int HW = fw * S; out.resize((size_t)HW * fh * S);
    for (int y = 0; y < fh; y++) for (int b = 0; b < S; b++) { uint32_t* row = &out[((size_t)y * S + b) * HW];
      for (int x = 0; x < fw; x++) { uint32_t c = pal[F[(size_t)y * pitch + x]]; for (int a = 0; a < S; a++) row[x * S + a] = c; } }
  }
  int HW() const { return fw * S; }
  int HH() const { return fh * S; }

  void Log(const char* f, ...) const {
    if (!cb.logf) return; char buf[512]; va_list a; va_start(a, f); vsnprintf(buf, sizeof buf, f, a); va_end(a); cb.logf(buf); }

private:
  static const int TS = 16;
  std::map<uintptr_t, Entry> bmp;
  std::vector<uint8_t> shadow; std::vector<int> tileEpoch; int tx = 0, ty = 0;
  int palEpoch = 1, hdEpoch = 1, stable = 0;

  int RowOf(const uint8_t* d) const { return FloorDiv((int)(d - F), pitch); }
  int ColOf(const uint8_t* d) const { int r = RowOf(d); return (int)((d - F) - (long)r * pitch); }
  static int RowStride(const Entry* e, int stride) { int a = stride < 0 ? -stride : stride; if (e && a < e->w) a = e->w; return a ? a : 1; }

  void Use(Entry* e, int key) {
    if (!e->dumped) { e->dumped = true; if (cb.dump) cb.dump(*e, key, pal); }
    if (!e->tried) { e->tried = true; e->has = cb.load && cb.load(e->stem, e->img) && e->img.w > 0 && e->img.h > 0; if (e->has) Log("image HD chargee : %s (%dx%d)", e->stem.c_str(), e->img.w, e->img.h); }
  }

  inline uint32_t& Hpx(int X, int Y) { return H[(size_t)Y * fw * S + X]; }

  void PutBlock(int x, int y, Entry* e, int r, int c, uint8_t idx, bool opaque) {
    if (e && e->has && c >= 0 && c < e->w && r >= 0 && r < e->h) {
      const Img& im = e->img; int rr = bottomUp ? e->h - 1 - r : r;
      bool fast = (im.w == e->w * S && im.h == e->h * S);
      for (int b = 0; b < S; b++) {
        int sy = fast ? rr * S + b : (int)(((long)(rr * S + b) * im.h) / ((long)e->h * S));
        for (int a = 0; a < S; a++) {
          int sx = fast ? c * S + a : (int)(((long)(c * S + a) * im.w) / ((long)e->w * S));
          uint32_t p = im.px[(size_t)sy * im.w + sx]; uint32_t& d = Hpx(x * S + a, y * S + b);
          uint32_t al = p >> 24;
          if (opaque || al == 255) d = p | 0xFF000000u;
          else if (al != 0) { uint32_t ia = 255 - al, o = d;
            uint32_t B = ((p & 255) * al + (o & 255) * ia) / 255, G = (((p >> 8) & 255) * al + ((o >> 8) & 255) * ia) / 255, R = (((p >> 16) & 255) * al + ((o >> 16) & 255) * ia) / 255;
            d = 0xFF000000u | (R << 16) | (G << 8) | B; } } }
      nHdPix++; return; }
    uint32_t col = pal[idx];
    for (int b = 0; b < S; b++) for (int a = 0; a < S; a++) Hpx(x * S + a, y * S + b) = col;
    nFbPix++;
  }

  void SyncShadow(const uint8_t* dst, int w, int h, int dstStride) {
    for (int j = 0; j < h; j++) {
      long fo = (long)(dst - F) + (long)j * dstStride; int y = FloorDiv((int)fo, pitch); int x0 = (int)(fo - (long)y * pitch);
      if (y < 0 || y >= fh) continue; int xa = std::max(0, x0), xb = std::min(fw, x0 + w); if (xb <= xa) continue;
      memcpy(&shadow[(size_t)y * fw + xa], F + (size_t)y * pitch + xa, xb - xa);
      for (int t = xa / TS; t <= (xb - 1) / TS; t++) tileEpoch[(y / TS) * tx + t] = palEpoch; }
  }

  void FallbackTile(int tx_, int ty_) {
    int x0 = tx_ * TS, y0 = ty_ * TS, x1 = std::min(fw, x0 + TS), y1 = std::min(fh, y0 + TS);
    for (int y = y0; y < y1; y++) for (int x = x0; x < x1; x++) {
      uint8_t idx = F[(size_t)y * pitch + x]; shadow[(size_t)y * fw + x] = idx; uint32_t col = pal[idx];
      for (int b = 0; b < S; b++) for (int a = 0; a < S; a++) Hpx(x * S + a, y * S + b) = col; }
  }
};

}  // namespace hd
