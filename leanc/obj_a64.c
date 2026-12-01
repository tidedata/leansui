// The AArch64 executable formats: a Mach-O for macOS, loaded by dyld, its few libSystem functions bound
// through chained fixups and the whole file signed ad hoc, as Apple's linker does; or a static ELF for
// Linux. The code generator hands over its code, its data and the C functions it calls.
#include "leanc.h"

// ------------------------------------------------------------------ SHA-256
static const u32 K256[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))

static void sha256_block(u32 *h, const u8 *p) {
  u32 w[64];
  for (int i = 0; i < 16; i++) w[i] = (u32)p[4 * i] << 24 | (u32)p[4 * i + 1] << 16 | (u32)p[4 * i + 2] << 8 | p[4 * i + 3];
  for (int i = 16; i < 64; i++) {
    u32 s0 = ROR(w[i - 15], 7) ^ ROR(w[i - 15], 18) ^ (w[i - 15] >> 3);
    u32 s1 = ROR(w[i - 2], 17) ^ ROR(w[i - 2], 19) ^ (w[i - 2] >> 10);
    w[i] = w[i - 16] + s0 + w[i - 7] + s1;
  }
  u32 a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
  for (int i = 0; i < 64; i++) {
    u32 t1 = hh + (ROR(e, 6) ^ ROR(e, 11) ^ ROR(e, 25)) + ((e & f) ^ (~e & g)) + K256[i] + w[i];
    u32 t2 = (ROR(a, 2) ^ ROR(a, 13) ^ ROR(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
    hh = g, g = f, f = e, e = d + t1, d = c, c = b, b = a, a = t1 + t2;
  }
  h[0] += a, h[1] += b, h[2] += c, h[3] += d, h[4] += e, h[5] += f, h[6] += g, h[7] += hh;
}

static void sha256(const u8 *p, u64 n, u8 *out) {
  u32 h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
  u64 i = 0;
  for (; i + 64 <= n; i += 64) sha256_block(h, p + i);
  u8 last[128];
  memset(last, 0, sizeof last);
  u64 rest = n - i;
  memcpy(last, p + i, rest);
  last[rest] = 0x80;
  u64 blocks = rest + 9 <= 64 ? 1 : 2;
  u64 bits = n * 8;
  for (int k = 0; k < 8; k++) last[64 * blocks - 1 - k] = (u8)(bits >> (8 * k));
  for (u64 k = 0; k < blocks; k++) sha256_block(h, last + 64 * k);
  for (int k = 0; k < 8; k++) out[4 * k] = (u8)(h[k] >> 24), out[4 * k + 1] = (u8)(h[k] >> 16), out[4 * k + 2] = (u8)(h[k] >> 8), out[4 * k + 3] = (u8)h[k];
}

void macho_sha256(const u8 *p, u64 n, u8 *out) { sha256(p, n, out); } // (and for obj_x64_macho.c)

// ------------------------------------------------------------------ helpers
static void pad_to(Buf *b, u64 n) {
  while (b->len < n) buf_u8(b, 0);
}
static void put16(Buf *b, u16 v) { buf_put(b, &v, 2); }
static void be32(Buf *b, u32 v) {
  u8 x[4] = {(u8)(v >> 24), (u8)(v >> 16), (u8)(v >> 8), (u8)v};
  buf_put(b, x, 4);
}
static void name16(Buf *b, const char *s) {
  char n[16] = {0};
  memcpy(n, s, strlen(s));
  buf_put(b, n, 16);
}
static u64 up(u64 v, u64 a) { return (v + a - 1) & ~(a - 1); }

static void segment(Buf *b, const char *name, u64 vm, u64 vmsize, u64 off, u64 filesz, u32 prot, int nsect) {
  buf_u32(b, 0x19); // LC_SEGMENT_64
  buf_u32(b, 72 + 80 * (u32)nsect);
  name16(b, name);
  buf_u64(b, vm), buf_u64(b, vmsize), buf_u64(b, off), buf_u64(b, filesz);
  buf_u32(b, prot), buf_u32(b, prot), buf_u32(b, (u32)nsect), buf_u32(b, 0);
}
static void section(Buf *b, const char *sect, const char *seg, u64 addr, u64 size, u32 off, u32 align, u32 flags) {
  name16(b, sect), name16(b, seg);
  buf_u64(b, addr), buf_u64(b, size);
  buf_u32(b, off), buf_u32(b, align), buf_u32(b, 0), buf_u32(b, 0), buf_u32(b, flags);
  buf_u32(b, 0), buf_u32(b, 0), buf_u32(b, 0);
}

// ------------------------------------------------------------------ Mach-O
#define PAGE 0x4000ull     // Apple Silicon pages
#define HEADER_ROOM 0x1000 // the header and load commands; the code starts here
#define IMAGE_BASE 0x100000000ull

static void write_macho(Buf *o, Buf *code, Buf *data, const char **imports, int nimports, u64 entry, u64 *code_va,
                        u64 *data_va, u64 *got_va, void (*resolve)(void)) {
  // __TEXT: header, load commands, code.  __DATA: the GOT, then the data.  __LINKEDIT: fixups, signature.
  u64 text_size = up(HEADER_ROOM + code->len, PAGE);
  u64 got_size = up(8 * (u64)nimports, 16);
  u64 data_off = text_size, data_filesz = up(got_size + data->len, PAGE);
  if (data_filesz == 0) data_filesz = PAGE;
  u64 link_off = data_off + data_filesz;
  *code_va = IMAGE_BASE + HEADER_ROOM;
  *got_va = IMAGE_BASE + data_off;
  *data_va = IMAGE_BASE + data_off + got_size;
  resolve();

  // ---- chained fixups: every GOT slot binds import i of libSystem
  Buf fx = {0};
  u32 starts_off = 32, seg_count = 4;
  u32 seg_starts = starts_off + 4 + 4 * seg_count;
  seg_starts = (seg_starts + 7) & ~7u;
  u16 page_count = (u16)(data_filesz / PAGE);
  u32 seg_size = 22 + 2 * page_count;
  u32 imports_off = (seg_starts + seg_size + 3) & ~3u;
  u32 symbols_off = imports_off + 4 * (u32)nimports;
  buf_u32(&fx, 0), buf_u32(&fx, starts_off), buf_u32(&fx, imports_off), buf_u32(&fx, symbols_off);
  buf_u32(&fx, (u32)nimports), buf_u32(&fx, 1 /*DYLD_CHAINED_IMPORT*/), buf_u32(&fx, 0);
  pad_to(&fx, starts_off);
  buf_u32(&fx, seg_count);
  for (u32 i = 0; i < seg_count; i++) buf_u32(&fx, i == 2 && nimports ? seg_starts - starts_off : 0);
  pad_to(&fx, seg_starts);
  buf_u32(&fx, seg_size);
  put16(&fx, (u16)PAGE);
  put16(&fx, 2 /*DYLD_CHAINED_PTR_64*/);
  buf_u64(&fx, data_off); // the segment's offset from the header in memory
  buf_u32(&fx, 0);
  put16(&fx, page_count);
  for (u16 i = 0; i < page_count; i++) put16(&fx, i == 0 ? 0 : 0xFFFF);
  pad_to(&fx, imports_off);
  Buf names = {0};
  for (int i = 0; i < nimports; i++) {
    buf_u32(&fx, 1u | (u32)names.len << 9); // libSystem (ordinal 1), name
    buf_str(&names, imports[i]);
    buf_u8(&names, 0);
  }
  buf_put(&fx, names.p, names.len);
  while (fx.len & 7) buf_u8(&fx, 0);

  u64 fx_off = link_off;
  u64 str_off = fx_off + fx.len; // an empty symbol table: dyld wants one
  u64 sig_off = up(str_off + 16, 16);
  u32 npages = (u32)((sig_off + 4095) / 4096);
  const char *ident = "leanc.out";
  u32 ident_len = (u32)strlen(ident) + 1;
  u32 cd_len = 88 + ident_len + 32 * npages;
  u32 sig_len = 20 + cd_len;
  u64 link_filesz = sig_off + sig_len - link_off;

  // ---- header and load commands
  Buf lc = {0};
  int ncmds = 0;
  segment(&lc, "__PAGEZERO", 0, IMAGE_BASE, 0, 0, 0, 0), ncmds++;
  segment(&lc, "__TEXT", IMAGE_BASE, text_size, 0, text_size, 5, 1), ncmds++;
  section(&lc, "__text", "__TEXT", IMAGE_BASE + HEADER_ROOM, code->len, HEADER_ROOM, 2, 0x80000400);
  segment(&lc, "__DATA", IMAGE_BASE + data_off, data_filesz, data_off, data_filesz, 3, 1), ncmds++;
  section(&lc, "__data", "__DATA", IMAGE_BASE + data_off, got_size + data->len, (u32)data_off, 4, 0);
  segment(&lc, "__LINKEDIT", IMAGE_BASE + link_off, up(link_filesz, PAGE), link_off, link_filesz, 1, 0), ncmds++;
  buf_u32(&lc, 0x80000034), buf_u32(&lc, 16), buf_u32(&lc, (u32)fx_off), buf_u32(&lc, (u32)fx.len), ncmds++; // LC_DYLD_CHAINED_FIXUPS
  buf_u32(&lc, 0x2), buf_u32(&lc, 24), buf_u32(&lc, (u32)str_off), buf_u32(&lc, 0), buf_u32(&lc, (u32)str_off), buf_u32(&lc, 16), ncmds++; // LC_SYMTAB
  buf_u32(&lc, 0xB), buf_u32(&lc, 80); // LC_DYSYMTAB, all empty
  for (int i = 0; i < 18; i++) buf_u32(&lc, 0);
  ncmds++;
  buf_u32(&lc, 0xE), buf_u32(&lc, 32), buf_u32(&lc, 12); // LC_LOAD_DYLINKER
  buf_put(&lc, "/usr/lib/dyld\0\0\0\0\0\0", 20), ncmds++;
  u64 uuid_at = lc.len + 8;
  buf_u32(&lc, 0x1B), buf_u32(&lc, 24), buf_u64(&lc, 0), buf_u64(&lc, 0), ncmds++; // LC_UUID, filled in below
  buf_u32(&lc, 0x32), buf_u32(&lc, 24), buf_u32(&lc, 1), buf_u32(&lc, 0x000E0400), buf_u32(&lc, 0x000E0400), buf_u32(&lc, 0), ncmds++; // LC_BUILD_VERSION macOS 14.4
  buf_u32(&lc, 0x80000028), buf_u32(&lc, 24), buf_u64(&lc, HEADER_ROOM + entry), buf_u64(&lc, 0), ncmds++; // LC_MAIN
  buf_u32(&lc, 0xC), buf_u32(&lc, 56), buf_u32(&lc, 24), buf_u32(&lc, 2), buf_u32(&lc, 0x10000), buf_u32(&lc, 0x10000); // LC_LOAD_DYLIB
  buf_put(&lc, "/usr/lib/libSystem.B.dylib\0\0\0\0\0", 32), ncmds++;
  buf_u32(&lc, 0x1D), buf_u32(&lc, 16), buf_u32(&lc, (u32)sig_off), buf_u32(&lc, sig_len), ncmds++; // LC_CODE_SIGNATURE
  if (32 + lc.len > HEADER_ROOM) fatal("internal: Mach-O load commands too large");

  buf_u32(o, 0xFEEDFACF), buf_u32(o, 0x0100000C), buf_u32(o, 0), buf_u32(o, 2 /*MH_EXECUTE*/);
  buf_u32(o, (u32)ncmds), buf_u32(o, (u32)lc.len), buf_u32(o, 0x00200085 /*NOUNDEFS DYLDLINK TWOLEVEL PIE*/), buf_u32(o, 0);
  u64 lc_at = o->len;
  buf_put(o, lc.p, lc.len);
  pad_to(o, HEADER_ROOM);
  buf_put(o, code->p, code->len);
  pad_to(o, data_off);
  for (int i = 0; i < nimports; i++) // DYLD_CHAINED_PTR_64 bind: import i, the next slot 8 bytes on
    buf_u64(o, 1ull << 63 | (i + 1 < nimports ? 2ull : 0ull) << 51 | (u64)i);
  pad_to(o, data_off + got_size);
  buf_put(o, data->p, data->len);
  pad_to(o, link_off);
  buf_put(o, fx.p, fx.len);
  pad_to(o, sig_off);

  // a UUID from the contents, so that the same input gives the same file
  u8 h[32];
  sha256((u8 *)o->p + HEADER_ROOM, o->len - HEADER_ROOM, h);
  h[6] = (h[6] & 0x0f) | 0x40, h[8] = (h[8] & 0x3f) | 0x80;
  memcpy(o->p + lc_at + uuid_at, h, 16);

  // ---- the signature: a SuperBlob holding one CodeDirectory, the hash of every 4 KiB page before it
  Buf sig = {0};
  be32(&sig, 0xFADE0CC0), be32(&sig, sig_len), be32(&sig, 1);
  be32(&sig, 0), be32(&sig, 20); // CSSLOT_CODEDIRECTORY at 20
  be32(&sig, 0xFADE0C02), be32(&sig, cd_len), be32(&sig, 0x20400), be32(&sig, 0x20002 /*adhoc, linker-signed*/);
  be32(&sig, 88 + ident_len), be32(&sig, 88), be32(&sig, 0), be32(&sig, npages), be32(&sig, (u32)sig_off);
  buf_u8(&sig, 32), buf_u8(&sig, 2 /*SHA-256*/), buf_u8(&sig, 0), buf_u8(&sig, 12 /*4 KiB pages*/);
  be32(&sig, 0), be32(&sig, 0), be32(&sig, 0), be32(&sig, 0); // spare2, scatter, team, spare3
  be32(&sig, 0), be32(&sig, 0);                               // codeLimit64
  be32(&sig, 0), be32(&sig, 0);                               // execSegBase
  be32(&sig, (u32)(text_size >> 32)), be32(&sig, (u32)text_size); // execSegLimit
  be32(&sig, 0), be32(&sig, 1);                               // execSegFlags: main binary
  buf_put(&sig, ident, ident_len);
  for (u32 i = 0; i < npages; i++) {
    u64 at = 4096 * (u64)i, n = sig_off - at < 4096 ? sig_off - at : 4096;
    sha256((u8 *)o->p + at, n, h);
    buf_put(&sig, h, 32);
  }
  if (sig.len != sig_len) fatal("internal: code signature size");
  buf_put(o, sig.p, sig.len);
}

// ------------------------------------------------------------------ ELF
static void write_elf(Buf *o, Buf *code, Buf *data, u64 entry, u64 bss_size, u64 *code_va, u64 *data_va,
                      void (*resolve)(void)) {
  // The x86 layout: text at 0x400000 (headers first), data at DATA_BASE, the runtime page at BSS_BASE.
  // Segments are 64 KiB aligned so that kernels with 4, 16 or 64 KiB pages all load them.
  u64 code_base = TEXT_BASE + 0x1000;
  u64 text_filesz = 0x1000 + code->len;
  u64 data_off = up(text_filesz, 0x10000);
  *code_va = code_base;
  *data_va = DATA_BASE;
  resolve();
  static const u8 ident[16] = {0x7f, 'E', 'L', 'F', 2, 1, 1, 0};
  buf_put(o, ident, 16);
  u16 hdr16[] = {2 /*ET_EXEC*/, 183 /*AArch64*/};
  buf_put(o, hdr16, 4);
  buf_u32(o, 1);
  buf_u64(o, code_base + entry);
  buf_u64(o, 64);
  buf_u64(o, 0);
  buf_u32(o, 0);
  u16 sizes[] = {64, 56, 4, 64, 0, 0};
  buf_put(o, sizes, 12);
  struct {
    u32 type, flags;
    u64 off, vaddr, paddr, filesz, memsz, align;
  } ph[4] = {
      {1, 5, 0, TEXT_BASE, TEXT_BASE, text_filesz, text_filesz, 0x10000},
      {1, 6, data_off, DATA_BASE, DATA_BASE, data->len, data->len, 0x10000},
      {1, 6, 0, BSS_BASE, BSS_BASE, 0, up(bss_size, 0x10000), 0x10000},
      {0x6474e551 /*GNU_STACK*/, 6, 0, 0, 0, 0, 0, 16},
  };
  buf_put(o, ph, sizeof ph);
  pad_to(o, 0x1000);
  buf_put(o, code->p, code->len);
  pad_to(o, data_off);
  buf_put(o, data->p, data->len);
}

void a64_write_image(Buf *out, Buf *code, Buf *data, const char **imports, int nimports, u64 entry, u64 bss_size,
                     u64 *code_va, u64 *data_va, u64 *got_va, void (*resolve)(void)) {
  if (target == TARGET_ARM64_MACOS) write_macho(out, code, data, imports, nimports, entry, code_va, data_va, got_va, resolve);
  else write_elf(out, code, data, entry, bss_size, code_va, data_va, resolve);
}
