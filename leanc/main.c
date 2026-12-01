// leanc driver: load modules, elaborate from `main`, emit an ELF executable.
#include "leanc.h"

bool opt_verbose;
int target = TARGET_X86_64_LINUX;
const char *wasm_exports[64];
int nwasm_exports;
bool opt_wasm_simd, opt_wasm_names;
// --kernel NAME=FORM (wasm32): another form of one of gen_wasm.c's kernels, kept so that the
// measurements in docs/WASM.md that rejected it can be repeated
static const char *wasm_forms[16];
static int nwasm_forms;
const char *wasm_kernel_form(const char *kernel) {
  int n = (int)strlen(kernel);
  for (int i = 0; i < nwasm_forms; i++)
    if (str_starts(wasm_forms[i], kernel) && wasm_forms[i][n] == '=') return wasm_forms[i] + n + 1;
  return NULL;
}

// Rt addresses its allocator state at fixed addresses. The low 4 GiB of a macOS process is its
// __PAGEZERO, so there the page is mapped at 1 TiB by the entry code. On wasm32 linear memory
// starts at 0, so the runtime page sits right after a 4 KiB null guard zone at 0x1000.
u64 rt_page_base(void) {
  if (target == TARGET_ARM64_MACOS) return 0x10000000000ull;
  if (target == TARGET_WASM32) return 0x1000ull;
  return BSS_BASE;
}
Buf map_out;
const char *opt_map;

static const char *include_dirs[32];
static int ninclude;

typedef struct Loaded {
  const char *name;
  const char *path; // the file it was found in
  struct Loaded *next;
} Loaded;
static Loaded *loaded;

static const char *dir_of(const char *path) {
  const char *slash = str_rchr(path, '/');
  return slash ? intern_n(path, (int)(slash - path)) : intern(".");
}

static void load_file(const char *path);

// Loads module `name` (once) and answers the file it is in.
static const char *load_module(const char *name, const char *from) {
  for (Loaded *l = loaded; l; l = l->next)
    if (l->name == name) return l->path;
  Loaded *l = xalloc(sizeof *l);
  l->name = name;
  l->next = loaded;
  loaded = l;
  Buf rel = {0};
  for (const char *s = name; *s; s++) buf_u8(&rel, *s == '.' ? '/' : (u8)*s);
  buf_str(&rel, ".lean");
  buf_u8(&rel, 0);
  for (int i = 0; i < ninclude; i++) {
    const char *path = fmt("%s/%s", include_dirs[i], rel.p);
    u64 len;
    char *src = plat_read_file(path, &len);
    if (src) {
      l->path = path;
      load_file(path);
      return path;
    }
  }
  fatal("%s: cannot find module '%s' (searched %d include directories; add one with -I)", from, name, ninclude);
}

static void load_file(const char *path) {
  u64 len;
  char *src = plat_read_file(path, &len);
  if (!src) fatal("cannot read '%s'", path);
  Module m = parse_module(intern(path), src, len);
  elab_add_import(intern(path), NULL);
  for (int i = 0; i < m.nimports; i++) elab_add_import(intern(path), load_module(m.imports[i], path));
  elab_add_module(&m);
}

static const char *usage =
    "leanc - a zero-dependency Lean 4 (subset) to x86-64 Linux compiler\n"
    "\n"
    "usage: leanc [options] Main.lean\n"
    "  -o FILE   output executable (default: a.out)\n"
    "  --target T  x86_64-linux (default: static ELF), x86_64-macos (Mach-O), arm64-macos (Mach-O),\n"
    "              arm64-linux (static ELF), wasm32 (WebAssembly module)\n"
    "  --export F  export Lean function F from a wasm32 module (may be repeated)\n"
    "  --simd      wasm32: use SIMD128 kernels (the module then needs a SIMD-capable engine)\n"
    "  --names     wasm32: add a name section (function names, for profiles)\n"
    "  --kernel K=FORM  wasm32: build kernel K in another form (docs/WASM.md lists them)\n"
    "  -I DIR    add a module search directory (the runtime Rt.lean must be on it)\n"
    "  -v        print statistics\n"
    "  -m FILE   write the address of every function to FILE (for reading a profile)\n"
    "  --all     compile every definition loaded, not only those main reaches (checks a whole library)\n";

static int real_main(int argc, char **argv) {
  const char *out = "a.out", *input = NULL;
  bool all = false;
  for (int i = 1; i < argc; i++) {
    const char *a = argv[i];
    if (a[0] == '-' && a[1] == 'o' && !a[2] && i + 1 < argc) out = argv[++i];
    else if (a[0] == '-' && a[1] == 'I' && !a[2] && i + 1 < argc) include_dirs[ninclude++] = intern(argv[++i]);
    else if (a[0] == '-' && a[1] == 'I' && a[2]) include_dirs[ninclude++] = intern(a + 2);
    else if (a[0] == '-' && a[1] == 'v' && !a[2]) opt_verbose = true;
    else if (intern(a) == intern("--all")) all = true;
    else if (intern(a) == intern("--target") && i + 1 < argc) {
      const char *t = intern(argv[++i]);
      if (t == intern("x86_64-linux")) target = TARGET_X86_64_LINUX;
      else if (t == intern("x86_64-macos")) target = TARGET_X86_64_MACOS;
      else if (t == intern("arm64-macos") || t == intern("aarch64-macos")) target = TARGET_ARM64_MACOS;
      else if (t == intern("arm64-linux") || t == intern("aarch64-linux")) target = TARGET_ARM64_LINUX;
      else if (t == intern("wasm32") || t == intern("wasm")) target = TARGET_WASM32;
      else fatal("unknown target '%s' (x86_64-linux, x86_64-macos, arm64-macos, arm64-linux, wasm32)", t);
    }
    else if (intern(a) == intern("--export") && i + 1 < argc) {
      if (nwasm_exports >= 64) fatal("too many --export flags");
      wasm_exports[nwasm_exports++] = intern(argv[++i]);
    }
    else if (intern(a) == intern("--simd")) opt_wasm_simd = true;
    else if (intern(a) == intern("--names")) opt_wasm_names = true;
    else if (intern(a) == intern("--kernel") && i + 1 < argc) {
      if (nwasm_forms >= 16) fatal("too many --kernel flags");
      wasm_forms[nwasm_forms++] = argv[++i];
    }
    else if (a[0] == '-' && a[1] == 'm' && !a[2] && i + 1 < argc) opt_map = argv[++i];
    else if (a[0] == '-') {
      plat_write(2, usage, strlen(usage));
      return 2;
    } else input = a;
    if (ninclude >= 30) fatal("too many -I directories");
  }
  if (!input) {
    plat_write(2, usage, strlen(usage));
    return 2;
  }
  if ((opt_wasm_simd || opt_wasm_names || nwasm_forms) && target != TARGET_WASM32)
    fatal("--simd, --names and --kernel are for --target wasm32");
  types_init();
  elab_init();
  include_dirs[ninclude++] = dir_of(input);

  load_module(intern("Rt"), "leanc");
  // On AArch64 the Linux x86-64 system calls Rt and Sys make are carried out by a layer written in Lean.
  if (target == TARGET_ARM64_MACOS) load_module(intern("Darwin"), "leanc");
  if (target == TARGET_ARM64_LINUX) load_module(intern("LinuxArm"), "leanc");
  if (target == TARGET_X86_64_MACOS) load_module(intern("DarwinX64"), "leanc");
  if (target == TARGET_WASM32) load_module(intern("Wasm"), "leanc");
  load_file(input);

  static const char *needed[] = {"Rt.alloc", "Rt.free", "Rt.panic", "Rt.panicMsg", "Rt.arrUnique", "Rt.baUnique",
                                 "Rt.objUnique", "Rt.arrNew", "Rt.arrPush", "Rt.baPush", "Rt.arrReplicate", NULL};
  for (int i = 0; needed[i]; i++) elab_require(needed[i]);
  if (target == TARGET_ARM64_MACOS) elab_require("Darwin.syscall"), elab_require("Darwin.cpuBits");
  if (target == TARGET_ARM64_LINUX) elab_require("LinuxArm.syscall"), elab_require("LinuxArm.cpuBits");
  if (target == TARGET_X86_64_MACOS) elab_require("DarwinX64.syscall"), elab_require("DarwinX64.avx512");
  if (target == TARGET_WASM32) {
    for (int i = 0; i < nwasm_exports; i++) {
      const char *fn = wasm_exports[i];
      for (const char *c = fn; *c; c++) if (*c == '=') { fn = intern(c + 1); break; }
      elab_require(fn);
    }
  }
  Func *main_fn = elab_find_func("main");
  if (!main_fn) fatal("%s: no 'main' definition (expected `def main : IO Unit`)", input);
  elab_require("main");
  if (all) elab_require_all();
  if (main_fn->nparams) fatal("%s: main must take no parameters (use Sys.args for the command line)", input);

  for (int i = 0; i < nwork; i++) elab_func(work[i]);
  elab_finish_decls();
  for (int i = 0; i < nwork; i++) live_func(work[i]->body, work[i]->vars, work[i]->nvars);
  for (int i = 0; i < ngwork; i++) live_func(gwork[i]->init, gwork[i]->vars, gwork[i]->nvars);

  Buf elf = {0};
  if (target == TARGET_X86_64_LINUX || target == TARGET_X86_64_MACOS) gen_program(main_fn, &elf);
  else if (target == TARGET_WASM32) gen_program_wasm(main_fn, &elf);
  else gen_program_a64(main_fn, &elf);
  if (!plat_write_file(out, elf.p, elf.len, target == TARGET_WASM32 ? 0644 : 0755)) fatal("cannot write '%s'", out);
  if (opt_map && !plat_write_file(opt_map, map_out.p, map_out.len, 0644)) fatal("cannot write '%s'", opt_map);
  if (opt_verbose) {
    Buf b = {0};
    buf_fmt(&b, "leanc: %s: %d functions, %d constants, %lu bytes\n", out, nwork, ngwork, elf.len);
    plat_write(2, b.p, b.len);
  }
  return 0;
}

#ifdef LEANC_HOSTED
int main(int argc, char **argv) { return real_main(argc, argv); }
#else
// No libc: the kernel jumps straight here with argc/argv on the stack.
__attribute__((used)) static void start_c(long *sp) { plat_exit(real_main((int)sp[0], (char **)(sp + 1))); }
__asm__(".globl _start\n_start:\n  xor %ebp, %ebp\n  mov %rsp, %rdi\n  and $-16, %rsp\n  call start_c\n");
#endif
