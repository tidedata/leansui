// The x86-64 Mach-O for macOS (run natively on an Intel Mac, or by Rosetta 2 on Apple Silicon).
//
// gen.c's code addresses its data, its runtime page and its globals at the fixed addresses of the Linux
// ELF (text 0x400000, data DATA_BASE, runtime page BSS_BASE), so this image keeps them: it is not PIE,
// its __PAGEZERO ends at TEXT_BASE instead of at 4 GiB (allowed for x86-64, as LuaJIT's
// `-pagezero_size` builds always were), and the runtime page is a zero-fill segment of its own. The code
// is the Linux code byte for byte at the same addresses, except where it reaches the system: those calls
// go through a GOT at the start of the data, bound by dyld through chained fixups to libSystem. The file
// is signed ad hoc, the way Apple's linker does it, so that no `codesign` step is needed.
#include "leanc.h"

#define XPAGE 0x4000ull // segments on 16 KiB boundaries: right for 4 KiB (Intel) and 16 KiB (Rosetta's host)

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

// `code` goes at TEXT_BASE + 0x1000 (as in the ELF), `entry` is an offset into it; `data` at DATA_BASE,
// its first 8 * nimports bytes being the GOT (slot i for imports[i]); `bss_size` bytes of zeros at BSS_BASE.
void x64_write_macho(Buf *o, Buf *code, Buf *data, const char **imports, int nimports, u64 entry, u64 bss_size) {
  u64 text_size = up(0x1000 + code->len, XPAGE);
  u64 data_off = text_size, data_filesz = up(data->len ? data->len : 1, XPAGE);
  u64 bss_vmsize = up(bss_size, XPAGE);
  u64 link_off = data_off + data_filesz, link_va = up(BSS_BASE + bss_vmsize, XPAGE);
  if (DATA_BASE + data_filesz > BSS_BASE) fatal("the data is larger than the %llu bytes before the runtime page", BSS_BASE - DATA_BASE);
  if (TEXT_BASE + text_size > DATA_BASE) fatal("the code is larger than the %llu bytes before the data", DATA_BASE - TEXT_BASE);

  // ---- chained fixups: GOT slot i binds import i of libSystem. Segments: __PAGEZERO, __TEXT, __DATA
  // (the GOT, index 2), __LEANC_RT, __LINKEDIT.
  Buf fx = {0};
  u32 starts_off = 32, seg_count = 5;
  u32 seg_starts = (starts_off + 4 + 4 * seg_count + 7) & ~7u;
  u16 page_count = (u16)(data_filesz / XPAGE);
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
  put16(&fx, (u16)XPAGE);
  put16(&fx, 2 /*DYLD_CHAINED_PTR_64*/);
  buf_u64(&fx, DATA_BASE - TEXT_BASE); // the segment's offset from the header in memory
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
  segment(&lc, "__PAGEZERO", 0, TEXT_BASE, 0, 0, 0, 0), ncmds++;
  segment(&lc, "__TEXT", TEXT_BASE, text_size, 0, text_size, 5, 1), ncmds++;
  section(&lc, "__text", "__TEXT", TEXT_BASE + 0x1000, code->len, 0x1000, 4, 0x80000400);
  segment(&lc, "__DATA", DATA_BASE, data_filesz, data_off, data_filesz, 3, 1), ncmds++;
  section(&lc, "__data", "__DATA", DATA_BASE, data->len, (u32)data_off, 4, 0);
  segment(&lc, "__LEANC_RT", BSS_BASE, bss_vmsize, 0, 0, 3, 0), ncmds++;
  segment(&lc, "__LINKEDIT", link_va, up(link_filesz, XPAGE), link_off, link_filesz, 1, 0), ncmds++;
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
  buf_u32(&lc, 0x80000028), buf_u32(&lc, 24), buf_u64(&lc, 0x1000 + entry), buf_u64(&lc, 0), ncmds++; // LC_MAIN
  buf_u32(&lc, 0xC), buf_u32(&lc, 56), buf_u32(&lc, 24), buf_u32(&lc, 2), buf_u32(&lc, 0x10000), buf_u32(&lc, 0x10000); // LC_LOAD_DYLIB
  buf_put(&lc, "/usr/lib/libSystem.B.dylib\0\0\0\0\0", 32), ncmds++;
  buf_u32(&lc, 0x1D), buf_u32(&lc, 16), buf_u32(&lc, (u32)sig_off), buf_u32(&lc, sig_len), ncmds++; // LC_CODE_SIGNATURE
  if (32 + lc.len > 0x1000) fatal("internal: Mach-O load commands too large");

  // CPU_TYPE_X86_64, CPU_SUBTYPE_X86_64_ALL; MH_EXECUTE; NOUNDEFS DYLDLINK TWOLEVEL (not PIE: fixed addresses)
  buf_u32(o, 0xFEEDFACF), buf_u32(o, 0x01000007), buf_u32(o, 3), buf_u32(o, 2);
  buf_u32(o, (u32)ncmds), buf_u32(o, (u32)lc.len), buf_u32(o, 0x00000085), buf_u32(o, 0);
  u64 lc_at = o->len;
  buf_put(o, lc.p, lc.len);
  pad_to(o, 0x1000);
  buf_put(o, code->p, code->len);
  pad_to(o, data_off);
  u64 got_at = o->len;
  buf_put(o, data->p, data->len);
  for (int i = 0; i < nimports; i++) { // DYLD_CHAINED_PTR_64 bind: import i, the next slot 8 bytes on
    u64 bind = 1ull << 63 | (i + 1 < nimports ? 2ull : 0ull) << 51 | (u64)i;
    memcpy(o->p + got_at + 8 * (u64)i, &bind, 8);
  }
  pad_to(o, link_off);
  buf_put(o, fx.p, fx.len);
  pad_to(o, sig_off);

  // a UUID from the contents, so that the same input gives the same file
  u8 h[32];
  macho_sha256((u8 *)o->p + 0x1000, o->len - 0x1000, h);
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
    macho_sha256((u8 *)o->p + at, n, h);
    buf_put(&sig, h, 32);
  }
  if (sig.len != sig_len) fatal("internal: code signature size");
  buf_put(o, sig.p, sig.len);
}
