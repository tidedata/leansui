// WebAssembly (wasm32) code generator for leanc.
// Follows the same IR walk, reference counting, borrowing, and in-place mutation rules
// as gen.c and gen_a64.c, emitting structured Wasm 1.0 + bulk-memory bytecode.
//
// Value & memory model:
// - Every Lean value (scalar or heap pointer) is a Wasm i64 word.
// - Linear memory addresses are 32-bit unsigned offsets stored zero-extended in i64,
//   wrapped with i32.wrap_i64 on memory loads/stores. Thus all object headers, field
//   offsets (+0 rc, +8 tag/size, +16 cap/field0, +24 bytes/elem0), and Rt.lean's
//   allocator and free lists work unchanged.
// - Structured control flow in leanc's IR (E_IF, E_LOOP, E_BLOCK, E_MATCH) maps 1-to-1
//   onto Wasm block / loop / if / br / br_if with zero relooper.
#include "wasm.h"

#define IMMORTAL (1ull << 60)
enum { PANIC_BOUNDS = 1, PANIC_NAT_OVERFLOW = 2, PANIC_MATCH = 3, PANIC_OPTION = 4 };

// Wasm opcodes
enum {
  W_UNREACHABLE = 0x00, W_NOP = 0x01, W_BLOCK = 0x02, W_LOOP = 0x03, W_IF = 0x04,
  W_ELSE = 0x05, W_END = 0x0B, W_BR = 0x0C, W_BR_IF = 0x0D, W_RETURN = 0x0F,
  W_CALL = 0x10, W_CALL_INDIRECT = 0x11,
  W_DROP = 0x1A, W_SELECT = 0x1B,
  W_LOCAL_GET = 0x20, W_LOCAL_SET = 0x21, W_LOCAL_TEE = 0x22,
  W_I32_LOAD = 0x28, W_I64_LOAD = 0x29, W_I32_LOAD8_U = 0x2D,
  W_I64_LOAD8_U = 0x31, W_I64_LOAD16_U = 0x33, W_I64_LOAD32_U = 0x35,
  W_I32_STORE = 0x36, W_I64_STORE = 0x37, W_I32_STORE8 = 0x3A,
  W_I64_STORE8 = 0x3C, W_I64_STORE16 = 0x3D, W_I64_STORE32 = 0x3E,
  W_MEM_SIZE = 0x3F, W_MEM_GROW = 0x40,
  W_I32_CONST = 0x41, W_I64_CONST = 0x42,
  W_I32_EQZ = 0x45, W_I32_EQ = 0x46, W_I32_NE = 0x47,
  W_I32_LT_U = 0x49, W_I32_GT_U = 0x4B, W_I32_LE_U = 0x4D, W_I32_GE_U = 0x4F,
  W_I64_EQZ = 0x50, W_I64_EQ = 0x51, W_I64_NE = 0x52,
  W_I64_LT_U = 0x54, W_I64_GT_U = 0x56, W_I64_LE_U = 0x58, W_I64_GE_U = 0x5A,
  W_I32_ADD = 0x6A, W_I32_SUB = 0x6B, W_I32_MUL = 0x6C,
  W_I32_AND = 0x71, W_I32_OR = 0x72, W_I32_XOR = 0x73,
  W_I32_SHL = 0x74, W_I32_SHR_U = 0x76, W_I32_ROTL = 0x77, W_I32_ROTR = 0x78,
  W_I64_ADD = 0x7C, W_I64_SUB = 0x7D, W_I64_MUL = 0x7E,
  W_I64_DIV_U = 0x80, W_I64_REM_U = 0x82,
  W_I64_AND = 0x83, W_I64_OR = 0x84, W_I64_XOR = 0x85,
  W_I64_SHL = 0x86, W_I64_SHR_S = 0x87, W_I64_SHR_U = 0x88, W_I64_ROTR = 0x8A,
  W_I32_WRAP_I64 = 0xA7, W_I64_EXTEND_I32_S = 0xAC, W_I64_EXTEND_I32_U = 0xAD,
};

// ---------------------------------------------------------------- module state
static WasmModule mod;
static u64 page_base;
static u64 freelists;
static u64 tag_obj[256];
static int *global_fns; // Wasm func idx for each Global (0 = none)
static bool has_fd_producer;
static int imp_worker_fork = -1;

typedef struct {
  int id;          // 1..nfork_sites
  Func *fn;
  Expr *expr;
  int resume_widx;
} ForkSite;
static ForkSite *fork_sites;
static int nfork_sites, capfork_sites;
static u64 fork_frame_base;
static int max_fork_nvars;
static Func *cur_func;
static int cur_fn_nvars;
static Expr *resume_target;
static int resume_loc;

static bool has_value(Type *t) {
  t = ty_strip(t);
  return t->kind != K_UNIT && t->kind != K_NEVER;
}

static u8 abi_valtype(Type *t) {
  t = ty_strip(t);
  switch (t->kind) {
  case K_U8: case K_U16: case K_U32: case K_BOOL: case K_CHAR: case K_ENUM:
    return WASM_I32;
  default:
    return WASM_I64;
  }
}

static int add_export(const char *name, u8 kind, u32 idx) {
  if (mod.nexports == mod.capexports) {
    int cap = mod.capexports ? mod.capexports * 2 : 16;
    WasmExport *ne = xalloc(sizeof(WasmExport) * (u64)cap);
    if (mod.nexports) memcpy(ne, mod.exports, sizeof(WasmExport) * (u64)mod.nexports);
    mod.exports = ne;
    mod.capexports = cap;
  }
  mod.exports[mod.nexports++] = (WasmExport){name, kind, idx};
  return mod.nexports - 1;
}

// Allocate a new defined function slot and return its absolute Wasm func index (>= mod.nimports).
static int alloc_def_func(int type_idx) {
  if (mod.nfuncs == mod.capfuncs) {
    int cap = mod.capfuncs ? mod.capfuncs * 2 : 64;
    WasmFunc *nf = xalloc(sizeof(WasmFunc) * (u64)cap);
    if (mod.nfuncs) memcpy(nf, mod.funcs, sizeof(WasmFunc) * (u64)mod.nfuncs);
    mod.funcs = nf;
    mod.capfuncs = cap;
  }
  int slot = mod.nfuncs++;
  mod.funcs[slot].type_idx = type_idx;
  mod.funcs[slot].body = (Buf){0};
  mod.funcs[slot].name = NULL;
  return mod.nimports + slot;
}

static void name_func(int widx, const char *name) { mod.funcs[widx - mod.nimports].name = name; }

static int intern_sig_i64(int nparams, bool has_ret) {
  u8 p[64], r[1];
  if (nparams > 64) fatal("wasm: too many parameters (%d)", nparams);
  for (int i = 0; i < nparams; i++) p[i] = WASM_I64;
  r[0] = WASM_I64;
  return wasm_intern_type(&mod, p, nparams, r, has_ret ? 1 : 0);
}

// ---------------------------------------------------------------- host imports
static int find_or_add_import_raw(const char *name, const u8 *p, int nparams, const u8 *r, int nres) {
  name = intern(name);
  for (int i = 0; i < mod.nimports; i++)
    if (mod.imports[i].name == name) return i;
  int tidx = wasm_intern_type(&mod, p, nparams, r, nres);
  if (mod.nimports == mod.capimports) {
    int cap = mod.capimports ? mod.capimports * 2 : 16;
    WasmImport *ni = xalloc(sizeof(WasmImport) * (u64)cap);
    if (mod.nimports) memcpy(ni, mod.imports, sizeof(WasmImport) * (u64)mod.nimports);
    mod.imports = ni;
    mod.capimports = cap;
  }
  int idx = mod.nimports++;
  mod.imports[idx] = (WasmImport){"env", name, tidx};
  return idx;
}

static int find_or_add_import(const char *name, Func *f) {
  u8 p[64], r[1];
  for (int i = 0; i < f->nparams; i++) p[i] = abi_valtype(f->ptypes[i]);
  int nres = has_value(f->ret) ? 1 : 0;
  if (nres) r[0] = abi_valtype(f->ret);
  return find_or_add_import_raw(name, p, f->nparams, r, nres);
}

static int find_import(const char *name) {
  name = intern(name);
  for (int i = 0; i < mod.nimports; i++)
    if (mod.imports[i].name == name) return i;
  fatal("wasm: internal: import '%s' was not pre-scanned", name);
}

static bool is_fork_expr(Expr *e, Func *fn) {
  if (!e) return false;
  if (fn && fn->name == intern("Sys.fork")) return false;
  if (e->kind == E_CALL && e->fn && e->fn->name == intern("Sys.fork")) return true;
  if (e->kind == E_OP && e->num == OP_INTRIN && e->num2 == IN_SYSCALL &&
      e->nargs >= 1 && e->args[0]->kind == E_INT && e->args[0]->num == 57) return true;
  return false;
}

static bool contains_expr(Expr *e, Expr *target) {
  if (!e) return false;
  if (e == target) return true;
  if (contains_expr(e->a, target) || contains_expr(e->b, target) || contains_expr(e->c, target)) return true;
  for (int i = 0; i < e->nargs; i++)
    if (contains_expr(e->args[i], target)) return true;
  for (int i = 0; i < e->narms; i++)
    if (contains_expr(e->arms[i].body, target)) return true;
  return false;
}

static ForkSite *find_fork_site(Expr *e) {
  for (int i = 0; i < nfork_sites; i++)
    if (fork_sites[i].expr == e) return &fork_sites[i];
  return NULL;
}

static void add_fork_site(Func *fn, Expr *e) {
  if (find_fork_site(e)) return;
  if (nfork_sites == capfork_sites) {
    int cap = capfork_sites ? capfork_sites * 2 : 16;
    ForkSite *nf = xalloc(sizeof(ForkSite) * (u64)cap);
    if (nfork_sites) memcpy(nf, fork_sites, sizeof(ForkSite) * (u64)nfork_sites);
    fork_sites = nf;
    capfork_sites = cap;
  }
  int id = nfork_sites + 1;
  fork_sites[nfork_sites++] = (ForkSite){id, fn, e, 0};
  mod.has_shm = true;
  if (fn && fn->nvars > max_fork_nvars) max_fork_nvars = fn->nvars;
}

static void scan_features_expr(Expr *e, Func *fn) {
  if (!e) return;
  if (is_fork_expr(e, fn)) add_fork_site(fn, e);
  if (e->kind == E_OP && e->num == OP_INTRIN && e->num2 == IN_CCALL && e->fn && e->fn->ext) {
    const char *ext = e->fn->ext;
    if (str_starts(ext, "leanc_w_")) {
      const char *name = intern(ext + 8);
      if (name == intern("shm_grow") || name == intern("shm_wait32") || name == intern("shm_notify"))
        mod.has_shm = true;
      if (name == intern("fs_open") || name == intern("fs_open_flags") ||
          name == intern("pipe_open") || name == intern("sock_open") || name == intern("sock_accept"))
        has_fd_producer = true;
    }
  }
  scan_features_expr(e->a, fn);
  scan_features_expr(e->b, fn);
  scan_features_expr(e->c, fn);
  for (int i = 0; i < e->nargs; i++) scan_features_expr(e->args[i], fn);
  for (int i = 0; i < e->narms; i++) scan_features_expr(e->arms[i].body, fn);
}

static void scan_imports_expr(Expr *e) {
  if (!e) return;
  if (e->kind == E_OP && e->num == OP_INTRIN && e->num2 == IN_CCALL && e->fn && e->fn->ext) {
    const char *ext = e->fn->ext;
    if (str_starts(ext, "leanc_w_")) {
      const char *name = intern(ext + 8);
      if (name != intern("memory_grow") && name != intern("memory_size") &&
          name != intern("shm_grow") && name != intern("shm_wait32") && name != intern("shm_notify")) {
        if (name == intern("fs_write") && !has_fd_producer) {
          // No fd >= 3 can be produced in this module; keep zero-I/O modules (leanverify.wasm) minimal.
        } else if (name == intern("proc_getpid") && nfork_sites == 0) {
          // Single-process module: getpid returns constant 1 without a host import.
        } else {
          find_or_add_import(name, e->fn);
        }
      }
    }
  }
  scan_imports_expr(e->a);
  scan_imports_expr(e->b);
  scan_imports_expr(e->c);
  for (int i = 0; i < e->nargs; i++) scan_imports_expr(e->args[i]);
  for (int i = 0; i < e->narms; i++) scan_imports_expr(e->arms[i].body);
}

// ---------------------------------------------------------------- static data
static u64 str_addr(int id) {
  StrLit *s = &strlits[id];
  if (!s->addr) {
    while (mod.data.len & 7) buf_u8(&mod.data, 0);
    s->addr = (u64)mod.data_base + mod.data.len + 1;
    buf_u64(&mod.data, IMMORTAL);
    buf_u64(&mod.data, (u64)s->len);
    buf_u64(&mod.data, (u64)s->len);
    buf_put(&mod.data, s->bytes, (u64)s->len);
    buf_u8(&mod.data, 0);
  }
  return s->addr - 1;
}

static u64 tag_addr(int tag) {
  if (tag >= 256) fatal("too many constructors");
  if (!tag_obj[tag]) {
    while (mod.data.len & 7) buf_u8(&mod.data, 0);
    tag_obj[tag] = (u64)mod.data_base + mod.data.len + 1;
    buf_u64(&mod.data, IMMORTAL);
    buf_u64(&mod.data, (u64)tag);
  }
  return tag_obj[tag] - 1;
}

// A kernel's constant table in the data segment (8-byte aligned); its address.
static u64 static_blob(const u8 *p, int n) {
  while (mod.data.len & 7) buf_u8(&mod.data, 0);
  u64 addr = (u64)mod.data_base + mod.data.len;
  buf_put(&mod.data, p, (u64)n);
  return addr;
}
static u64 global_addr(Global *g) { return page_base + BSS_RT_SIZE + 16 * (u64)g->index; }

// ----------------------------------------------------------- function registry
// f->label stores (wasm_func_idx + 1), so 0 means unassigned.
static int fn_idx(Func *f) {
  if (!f->label) {
    int tidx = intern_sig_i64(f->nparams, has_value(f->ret));
    f->label = alloc_def_func(tidx) + 1;
    name_func(f->label - 1, f->name);
  }
  return f->label - 1;
}

static int rt_idx(const char *name) {
  Func *f = elab_find_func(name);
  if (!f || !f->queued) fatal("internal: runtime function %s not available", name);
  return fn_idx(f);
}

// Drop functions queue (t->drop_label stores wasm_func_idx + 1).
static Type **drop_queue;
static int ndrop, capdrop;
static int drop_idx(Type *t) {
  t = ty_strip(t);
  if (!t->drop_label) {
    int tidx = intern_sig_i64(1, false);
    t->drop_label = alloc_def_func(tidx) + 1;
    name_func(t->drop_label - 1, fmt("drop.%s", ty_name(t)));
    if (ndrop == capdrop) {
      int cap = capdrop ? capdrop * 2 : 64;
      Type **n = xalloc(sizeof(Type *) * (u64)cap);
      if (ndrop) memcpy(n, drop_queue, sizeof(Type *) * (u64)ndrop);
      drop_queue = n;
      capdrop = cap;
    }
    drop_queue[ndrop++] = t;
  }
  return t->drop_label - 1;
}

// Shared helper subroutines (stored as wasm_func_idx + 1, 0 = not needed).
static int sub_mulhi, sub_copy, sub_memeq, sub_zerorun, sub_plainrun, sub_sha256;
static int sub_mont381, sub_add381, sub_sub381, sub_mont381_any;
static int sub_blake2b, sub_montl, sub_fppow, sub_mont381x2, sub_fp2mul, sub_fp2sqr, sub_mont381x3, sub_crc32c, sub_chacha20;

static int need_sub_named(int *slot, int nparams, bool has_ret, const char *name) {
  if (!*slot) {
    *slot = alloc_def_func(intern_sig_i64(nparams, has_ret)) + 1;
    name_func(*slot - 1, name);
  }
  return *slot - 1;
}
#define need_sub(slot, nparams, has_ret) need_sub_named(slot, nparams, has_ret, &(#slot)[1])

// ---------------------------------------------------------- bytecode emitter
static Buf cur; // current function instruction stream (without local decl header)
static int cur_nparams;
static int cur_nvars;
static int cur_n32, cur_nv; // a kernel's i32 and v128 locals (kern_typed), declared before its i64 ones
static int tmp_top, tmp_max;
static int blk_depth;

typedef struct Loop {
  int brk_id, cont_id, depth;
  struct Loop *up;
} Loop;
static Loop *loop;

static Var *scope[4096];
static int nscope;

static int tmp_push(void) {
  int id = cur_nvars + tmp_top++;
  if (tmp_top > tmp_max) tmp_max = tmp_top;
  return id;
}
static void tmp_pop(int save) { tmp_top = save; }

static void op(u8 b) { buf_u8(&cur, b); }
static void op_u(u8 b, u32 v) { buf_u8(&cur, b); wasm_u32(&cur, v); }
static void i32_c(int v) { buf_u8(&cur, W_I32_CONST); wasm_i32(&cur, v); }
static void i64_c(u64 v) { buf_u8(&cur, W_I64_CONST); wasm_i64(&cur, (i64)v); }
static void lget(int idx) { op_u(W_LOCAL_GET, (u32)idx); }
static void lset(int idx) { op_u(W_LOCAL_SET, (u32)idx); }
static void ltee(int idx) { op_u(W_LOCAL_TEE, (u32)idx); }
static void call_fn(int idx) { op_u(W_CALL, (u32)idx); }

// Memory load/store with align=0 (always safe for any alignment in Wasm) and static offset.
static void mem_op(u8 opc, u32 off) {
  buf_u8(&cur, opc);
  wasm_u32(&cur, 0);   // align = 0 (1-byte)
  wasm_u32(&cur, off); // offset
}
static void mem_op_m1(u8 opc, u32 off) {
  buf_u8(&cur, opc);
  wasm_u32(&cur, 0x40u); // align = 0 + multi-memory flag
  wasm_u32(&cur, 1);     // memory 1 (env.shm)
  wasm_u32(&cur, off);
}
static void atomic_op_m1(u32 subop, u32 align, u32 off) {
  buf_u8(&cur, 0xFE);
  wasm_u32(&cur, subop);
  wasm_u32(&cur, align | 0x40u);
  wasm_u32(&cur, 1); // memory 1 (env.shm)
  wasm_u32(&cur, off);
}

// A kernel's i32 and v128 locals: called right after start_func(nparams, nparams), before any tmp_push.
// Returns the first i32 local; the v128 ones follow the i32 ones. (The i64 temporaries come after both.)
static int kern_typed(int n32, int nv) {
  int base = cur_nvars;
  cur_n32 = n32;
  cur_nv = nv;
  cur_nvars += n32 + nv;
  return base;
}

// SIMD128 (0xFD prefix): only kernels built under --simd emit these, and only where they measured
// faster than the scalar kernel in V8 (docs/WASM.md, "SIMD128").
enum { SV_LOAD = 0x00, SV_OR = 0x50, SV_XOR = 0x51, SV_ANY_TRUE = 0x53, SV_I8_ALL_TRUE = 0x63, SV_I8_MIN_U = 0x77 };
static void simd(u32 opc) { buf_u8(&cur, 0xFD); wasm_u32(&cur, opc); }
// v128.load: an i32 address on the stack
static void v_load(u32 off) { simd(SV_LOAD); wasm_u32(&cur, 0); wasm_u32(&cur, off); }
// The lane-wise ops of the BLS12-381 kernels (i64x2 lanes, i32x4 products widened to i64x2)
enum {
  SV_LOAD64_SPLAT = 0x0A, SV_STORE = 0x0B, SV_CONST = 0x0C, SV_SHUFFLE = 0x0D, SV_I64X2_EXTRACT = 0x1D,
  SV_AND = 0x4E, SV_LOAD64_LANE = 0x57, SV_I32X4_MUL = 0xB5, SV_I64X2_SHL = 0xCB, SV_I64X2_SHR_U = 0xCD,
  SV_I64X2_ADD = 0xCE, SV_I64X2_EXTMUL_LOW_U = 0xDE,
};
static void v_store(u32 off) { simd(SV_STORE); wasm_u32(&cur, 0); wasm_u32(&cur, off); }
static void v_load64_splat(u32 off) { simd(SV_LOAD64_SPLAT); wasm_u32(&cur, 0); wasm_u32(&cur, off); }
static void v_load64_lane(u32 off, int lane) { simd(SV_LOAD64_LANE); wasm_u32(&cur, 0); wasm_u32(&cur, off); buf_u8(&cur, (u8)lane); }
static void v_const2(u64 lo, u64 hi) { simd(SV_CONST); buf_put(&cur, (const u8 *)&lo, 8); buf_put(&cur, (const u8 *)&hi, 8); }
static void v_extract64(int lane) { simd(SV_I64X2_EXTRACT); buf_u8(&cur, (u8)lane); }
static void v_shuffle(const u8 *lanes) { simd(SV_SHUFFLE); buf_put(&cur, lanes, 16); }
static void v_const2(u64 lo, u64 hi);
// the low 32 bits of each i64x2 lane into i32x4 lanes 0 and 1 (and again in 2 and 3); the shuffle's
// second operand, a zero, is not used
static void v_narrow_low32(void) {
  static const u8 sh[16] = {0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 8, 9, 10, 11};
  v_const2(0, 0);
  simd(SV_SHUFFLE); buf_put(&cur, sh, 16);
}

// Expects i64 address on stack -> loads value.
static void load64_off(u32 off) { op(W_I32_WRAP_I64); mem_op(W_I64_LOAD, off); }
static void load32_off(u32 off) { op(W_I32_WRAP_I64); mem_op(W_I64_LOAD32_U, off); }
static void load16_off(u32 off) { op(W_I32_WRAP_I64); mem_op(W_I64_LOAD16_U, off); }
static void load8_off(u32 off) { op(W_I32_WRAP_I64); mem_op(W_I64_LOAD8_U, off); }

// Expects i64 address then i64 value on stack (caller wraps addr first).
static void store_mem_n(int bytes, u32 off) {
  u8 opc = bytes == 8 ? W_I64_STORE : bytes == 4 ? W_I64_STORE32 : bytes == 2 ? W_I64_STORE16 : W_I64_STORE8;
  mem_op(opc, off);
}
static void load_mem_n(int bytes, u32 off) {
  u8 opc = bytes == 8 ? W_I64_LOAD : bytes == 4 ? W_I64_LOAD32_U : bytes == 2 ? W_I64_LOAD16_U : W_I64_LOAD8_U;
  mem_op(opc, off);
}

static int open_block(u8 bt) {
  int id = blk_depth++;
  op(W_BLOCK);
  buf_u8(&cur, bt);
  return id;
}
static int open_loop(u8 bt) {
  int id = blk_depth++;
  op(W_LOOP);
  buf_u8(&cur, bt);
  return id;
}
static void open_if(u8 bt) {
  blk_depth++;
  op(W_IF);
  buf_u8(&cur, bt);
}
static void close_blk(void) {
  op(W_END);
  blk_depth--;
}
static void br_to(int target_id) { op_u(W_BR, (u32)(blk_depth - 1 - target_id)); }
static void br_if_to(int target_id) { op_u(W_BR_IF, (u32)(blk_depth - 1 - target_id)); }

static void emit_truncate(int bits) {
  if (bits == 64) return;
  if (bits == 1) { i64_c(1); op(W_I64_AND); }
  else if (bits == 8) { i64_c(0xFF); op(W_I64_AND); }
  else if (bits == 16) { i64_c(0xFFFF); op(W_I64_AND); }
  else if (bits == 32) { i64_c(0xFFFFFFFFull); op(W_I64_AND); }
}

static void emit_panic(int kind, int line) {
  i64_c((u64)kind);
  i64_c((u64)line);
  call_fn(rt_idx("Rt.panic"));
  op(W_UNREACHABLE);
}

// --------------------------------------------------------- reference counting
static u64 free_slot(u64 size) { return freelists + (((size + 15) & ~15ull) >> 1); }

static bool plain_struct(Type *t) {
  t = ty_strip(t);
  if (t->kind != K_STRUCT || ty_nctors(t) != 1 || !freelists) return false;
  int nf = ty_ctor_nfields(t, 0);
  if (16 + 8 * nf > 1024) return false;
  for (int i = 0; i < nf; i++)
    if (ty_is_ptr(ty_ctor_field(t, 0, i))) return false;
  return true;
}

// Increment refcount of heap pointer in local `loc`.
static void inc_loc(int loc) {
  lget(loc); op(W_I32_WRAP_I64);
  lget(loc); load64_off(0);
  i64_c(1); op(W_I64_ADD);
  mem_op(W_I64_STORE, 0);
}

static void free_inline_loc(int loc, u64 size) {
  u32 slot = (u32)free_slot(size);
  // [loc] = [slot]
  lget(loc); op(W_I32_WRAP_I64);
  i32_c((int)slot); mem_op(W_I64_LOAD, 0);
  mem_op(W_I64_STORE, 0);
  // [slot] = loc
  i32_c((int)slot);
  lget(loc);
  mem_op(W_I64_STORE, 0);
}

// Release the pointer held in local `loc`. Does not touch any other local.
static void release_loc(int loc, Type *t) {
  int save = tmp_top;
  int rc = tmp_push();
  lget(loc); load64_off(0);
  i64_c(1); op(W_I64_SUB);
  ltee(rc);
  // store decremented rc back: [loc] = rc
  lget(loc); op(W_I32_WRAP_I64);
  lget(rc);
  mem_op(W_I64_STORE, 0);
  // stack still has `rc`
  op(W_I64_EQZ);
  open_if(WASM_VOID);
  if (plain_struct(t)) {
    free_inline_loc(loc, (u64)(16 + 8 * ty_ctor_nfields(ty_strip(t), 0)));
  } else {
    lget(loc);
    call_fn(drop_idx(t));
  }
  close_blk();
  tmp_pop(save);
}

static void scope_push(Var *v) {
  if (!ty_is_ptr(v->type)) return;
  if (nscope == 4096) fatal("scope too deep");
  scope[nscope++] = v;
}

static void release_var(Var *v) {
  int loc = v->id;
  if (v->moved) {
    lget(loc);
    i64_c(0);
    op(W_I64_NE);
    open_if(WASM_VOID);
    release_loc(loc, v->type);
    close_blk();
  } else {
    release_loc(loc, v->type);
  }
}

static void cleanup_to(int depth) {
  for (int i = nscope - 1; i >= depth; i--) release_var(scope[i]);
}

static void scope_pop_to(int depth) {
  cleanup_to(depth);
  nscope = depth;
}

// ---------------------------------------------------------------- expressions
static void gen(Expr *e);

static void global_ready(Global *g) {
  u32 addr = (u32)global_addr(g);
  i32_c((int)addr);
  mem_op(W_I32_LOAD8_U, 0);
  op(W_I32_EQZ);
  open_if(WASM_VOID);
  call_fn(global_fns[g->index]);
  close_blk();
}

// Emits the i64 value of a borrowed path onto the stack.
static void gen_path(Expr *e) {
  if (e->kind == E_LOCAL) {
    lget(e->var->id);
  } else if (e->kind == E_GLOBAL) {
    global_ready(e->glob);
    i32_c((int)global_addr(e->glob));
    mem_op(W_I64_LOAD, 8);
  } else {
    gen_path(e->a);
    load64_off((u32)(16 + 8 * e->num));
  }
}

// Evaluate expression and coerce stack effect from e->type to want_val (true => 1 i64, false => 0 vals).
static void gen_adapt(Expr *e, bool want_val) {
  gen(e);
  bool got_val = has_value(e->type);
  if (got_val && !want_val) {
    if (ty_is_ptr(e->type)) {
      int save = tmp_top;
      int t = tmp_push();
      lset(t);
      release_loc(t, e->type);
      tmp_pop(save);
    } else {
      op(W_DROP);
    }
  } else if (!got_val && want_val) {
    // e had type K_NEVER (already diverged) or K_UNIT where a value was expected
    if (ty_strip(e->type)->kind == K_NEVER) op(W_UNREACHABLE);
    else i64_c(0);
  }
}

// Evaluates operands into `locs[0..n-1]` preserving leanc's ANF evaluation order:
// compound operands first, then deferred operands (E_LOCAL/E_INT/E_STR/borrowed paths).
static void gen_operands(Expr **args, int n, const char *modes, bool *temps, int *locs) {
  for (int i = 0; i < n; i++) locs[i] = tmp_push(), temps[i] = false;
  for (int i = 0; i < n; i++) {
    if (operand_deferred(args[i], modes[i])) continue;
    gen_adapt(args[i], true);
    lset(locs[i]);
    temps[i] = modes[i] == 'b' && ty_is_ptr(args[i]->type);
  }
  for (int i = 0; i < n; i++) {
    Expr *a = args[i];
    if (!operand_deferred(a, modes[i])) continue;
    if (a->kind == E_INT) {
      i64_c(a->num);
    } else if (a->kind == E_STR) {
      i64_c(str_addr((int)a->num));
    } else if (a->kind == E_LOCAL) {
      if (!has_value(a->type)) {
        i64_c(0);
      } else {
        lget(a->var->id);
        if (ty_is_ptr(a->type) && modes[i] == 'o') {
          if (a->move) {
            i64_c(0);
            lset(a->var->id);
          } else {
            inc_loc(a->var->id);
          }
        }
      }
    } else {
      gen_path(a);
    }
    lset(locs[i]);
  }
}

static void release_temps(Expr **args, int n, const bool *temps, const int *locs) {
  for (int i = 0; i < n; i++)
    if (temps[i]) release_loc(locs[i], args[i]->type);
}

// Allocate boxed object of `nfields` words with `tag`, storing ptr in `out_loc`.
static void gen_alloc_obj(int nfields, int tag, int out_loc) {
  u64 size = (u64)(16 + 8 * nfields);
  if (freelists && size <= 1024) {
    u32 slot = (u32)free_slot(size);
    i32_c((int)slot);
    mem_op(W_I64_LOAD, 0);
    ltee(out_loc);
    i64_c(0);
    op(W_I64_NE);
    open_if(WASM_VOID);
    // [slot] = [out_loc]
    i32_c((int)slot);
    lget(out_loc); load64_off(0);
    mem_op(W_I64_STORE, 0);
    op(W_ELSE);
    i64_c(size);
    call_fn(rt_idx("Rt.alloc"));
    lset(out_loc);
    close_blk();
  } else {
    i64_c(size);
    call_fn(rt_idx("Rt.alloc"));
    lset(out_loc);
  }
  // rc = 1, tag = tag
  lget(out_loc); op(W_I32_WRAP_I64); i64_c(1); mem_op(W_I64_STORE, 0);
  lget(out_loc); op(W_I32_WRAP_I64); i64_c((u64)tag); mem_op(W_I64_STORE, 8);
}

// Borrowed read: stores object ptr in `obj_loc`, and (if idx != NULL) index in `idx_loc`.
// Returns true if `obj_loc` is a temporary that must be released.
static bool gen_borrow_with_index(Expr *obj, Expr *idx, int obj_loc, int idx_loc) {
  if (expr_is_path(obj)) {
    if (idx) { gen(idx); lset(idx_loc); }
    gen_path(obj);
    lset(obj_loc);
    return false;
  }
  gen(obj);
  lset(obj_loc);
  if (idx) { gen(idx); lset(idx_loc); }
  return true;
}

static int log2_exact(u64 v) {
  if (!v || (v & (v - 1))) return -1;
  int k = 0;
  while (v > 1) v >>= 1, k++;
  return k;
}

// Emits an i32 condition (0 or 1) onto the stack.
static void gen_cond(Expr *e) {
  if (e->kind == E_OP && e->num >= OP_EQ && e->num <= OP_GE) {
    gen(e->args[0]);
    gen(e->args[1]);
    switch (e->num) {
    case OP_EQ: op(W_I64_EQ); return;
    case OP_NE: op(W_I64_NE); return;
    case OP_LT: op(W_I64_LT_U); return;
    case OP_LE: op(W_I64_LE_U); return;
    case OP_GT: op(W_I64_GT_U); return;
    case OP_GE: op(W_I64_GE_U); return;
    }
  }
  if (e->kind == E_OP && e->num == OP_LNOT) {
    gen_cond(e->args[0]);
    op(W_I32_EQZ);
    return;
  }
  gen(e);
  i64_c(0);
  op(W_I64_NE);
}

static void gen_arith(Expr *e) {
  int opk = (int)e->num;
  Expr *a = e->args[0], *b = e->args[1];
  Type *t = ty_strip(e->type);
  bool nat = t->kind == K_NAT;
  int bits = ty_bits(t);
  int save = tmp_top;

  switch (opk) {
  case OP_ADD:
    if (nat) {
      int la = tmp_push(), lr = tmp_push();
      gen(a); lset(la);
      gen(b); lget(la); op(W_I64_ADD); ltee(lr);
      lget(la); op(W_I64_LT_U);
      open_if(WASM_VOID);
      emit_panic(PANIC_NAT_OVERFLOW, e->line);
      close_blk();
      lget(lr);
    } else {
      gen(a); gen(b); op(W_I64_ADD);
      emit_truncate(bits);
    }
    tmp_pop(save);
    return;
  case OP_SUB:
    if (nat) {
      int la = tmp_push(), lb = tmp_push();
      gen(a); lset(la);
      gen(b); lset(lb);
      lget(la); lget(lb); op(W_I64_LT_U);
      open_if(WASM_I64);
      i64_c(0);
      op(W_ELSE);
      lget(la); lget(lb); op(W_I64_SUB);
      close_blk();
    } else {
      gen(a); gen(b); op(W_I64_SUB);
      emit_truncate(bits);
    }
    tmp_pop(save);
    return;
  case OP_MUL:
    if (nat) {
      int la = tmp_push(), lb = tmp_push();
      gen(a); lset(la);
      gen(b); lset(lb);
      lget(la); lget(lb);
      call_fn(need_sub(&sub_mulhi, 2, true));
      i64_c(0); op(W_I64_NE);
      open_if(WASM_VOID);
      emit_panic(PANIC_NAT_OVERFLOW, e->line);
      close_blk();
      lget(la); lget(lb); op(W_I64_MUL);
    } else {
      gen(a); gen(b); op(W_I64_MUL);
      emit_truncate(bits);
    }
    tmp_pop(save);
    return;
  case OP_DIV: case OP_MOD:
    if (b->kind == E_INT) {
      if (b->num == 0) {
        gen(a);
        if (opk == OP_DIV) { op(W_DROP); i64_c(0); }
        tmp_pop(save);
        return;
      }
      int k = log2_exact(b->num);
      if (k >= 0) {
        gen(a);
        if (opk == OP_DIV) {
          if (k) { i64_c((u64)k); op(W_I64_SHR_U); }
        } else {
          i64_c(b->num - 1); op(W_I64_AND);
        }
        tmp_pop(save);
        return;
      }
    }
    {
      int la = tmp_push(), lb = tmp_push();
      gen(a); lset(la);
      gen(b); lset(lb);
      lget(lb); op(W_I64_EQZ);
      open_if(WASM_I64);
      if (opk == OP_DIV) i64_c(0);
      else lget(la);
      op(W_ELSE);
      lget(la); lget(lb); op(opk == OP_DIV ? W_I64_DIV_U : W_I64_REM_U);
      close_blk();
    }
    tmp_pop(save);
    return;
  case OP_AND: gen(a); gen(b); op(W_I64_AND); tmp_pop(save); return;
  case OP_OR:
  case OP_XOR:
    // Recognize 64-bit / 32-bit rotate-right idiom: (x >>> n) ||| (x <<< (bits - n))
    if ((bits == 64 || bits == 32) && a->kind == E_OP && b->kind == E_OP) {
      Expr *r = a->num == OP_SHR ? a : b, *l = a->num == OP_SHR ? b : a;
      if (r->num == OP_SHR && l->num == OP_SHL && r->args[1]->kind == E_INT && l->args[1]->kind == E_INT &&
          r->args[0]->kind == E_LOCAL && l->args[0]->kind == E_LOCAL && r->args[0]->var == l->args[0]->var &&
          r->args[1]->num > 0 && r->args[1]->num < (u64)bits && r->args[1]->num + l->args[1]->num == (u64)bits) {
        if (bits == 64) {
          lget(r->args[0]->var->id);
          i64_c(r->args[1]->num);
          op(W_I64_ROTR);
        } else {
          lget(r->args[0]->var->id);
          op(W_I32_WRAP_I64);
          i32_c((int)r->args[1]->num);
          op(W_I32_ROTR);
          op(W_I64_EXTEND_I32_U);
        }
        tmp_pop(save);
        return;
      }
    }
    gen(a); gen(b); op(opk == OP_OR ? W_I64_OR : W_I64_XOR);
    tmp_pop(save);
    return;
  case OP_SHL: case OP_SHR:
    if (b->kind == E_INT) {
      u64 n = b->num;
      if (nat) {
        if (n >= 64) {
          if (opk == OP_SHR) { gen(a); op(W_DROP); i64_c(0); }
          else {
            gen(a);
            i64_c(0); op(W_I64_NE);
            open_if(WASM_VOID);
            emit_panic(PANIC_NAT_OVERFLOW, e->line);
            close_blk();
            i64_c(0);
          }
        } else if (n == 0) {
          gen(a);
        } else if (opk == OP_SHR) {
          gen(a); i64_c(n); op(W_I64_SHR_U);
        } else {
          int la = tmp_push();
          gen(a); ltee(la);
          i64_c(64 - n); op(W_I64_SHR_U);
          i64_c(0); op(W_I64_NE);
          open_if(WASM_VOID);
          emit_panic(PANIC_NAT_OVERFLOW, e->line);
          close_blk();
          lget(la); i64_c(n); op(W_I64_SHL);
        }
      } else {
        gen(a);
        n %= (u64)bits;
        if (n) { i64_c(n); op(opk == OP_SHL ? W_I64_SHL : W_I64_SHR_U); }
        if (opk == OP_SHL) emit_truncate(bits);
      }
      tmp_pop(save);
      return;
    }
    {
      int la = tmp_push(), lb = tmp_push();
      gen(a); lset(la);
      gen(b); lset(lb);
      if (nat) {
        if (opk == OP_SHR) {
          lget(lb); i64_c(64); op(W_I64_GE_U);
          open_if(WASM_I64);
          i64_c(0);
          op(W_ELSE);
          lget(la); lget(lb); op(W_I64_SHR_U);
          close_blk();
        } else {
          int lr = tmp_push();
          lget(lb); i64_c(64); op(W_I64_GE_U);
          open_if(WASM_I64);
          lget(la); i64_c(0); op(W_I64_NE);
          open_if(WASM_VOID);
          emit_panic(PANIC_NAT_OVERFLOW, e->line);
          close_blk();
          i64_c(0);
          op(W_ELSE);
          lget(la); lget(lb); op(W_I64_SHL); ltee(lr);
          lget(lb); op(W_I64_SHR_U);
          lget(la); op(W_I64_NE);
          open_if(WASM_VOID);
          emit_panic(PANIC_NAT_OVERFLOW, e->line);
          close_blk();
          lget(lr);
          close_blk();
        }
      } else {
        lget(la);
        lget(lb);
        if (bits < 64) { i64_c((u64)(bits - 1)); op(W_I64_AND); }
        op(opk == OP_SHL ? W_I64_SHL : W_I64_SHR_U);
        if (opk == OP_SHL) emit_truncate(bits);
      }
    }
    tmp_pop(save);
    return;
  }
  fatal("wasm: internal: gen_arith op %d", opk);
}

static void emit_fork_call(Expr *e) {
  ForkSite *fs = find_fork_site(e);
  if (!fs) {
    i64_c(0ull - 38ull);
    return;
  }
  if (resume_target && e == resume_target) {
    lget(resume_loc); i64_c(0); op(W_I64_NE);
    open_if(WASM_I64);
    i64_c(0); lset(resume_loc);
    i64_c(0);
    op(W_ELSE);
  }
  for (int i = 0; i < cur_fn_nvars; i++) {
    i32_c((int)(fork_frame_base + 8 * (u64)i));
    lget(i);
    mem_op(W_I64_STORE, 0);
  }
  i32_c(fs->id);
  i32_c((int)fork_frame_base);
  i32_c(cur_fn_nvars);
  call_fn(imp_worker_fork);
  if (resume_target && e == resume_target) {
    close_blk();
  }
}

static void emit_shm_addr_i32(int loc) {
  lget(loc);
  op(W_I32_WRAP_I64);
  i32_c(0x7FFFFFFF);
  op(W_I32_AND);
}

static void emit_is_shm(int loc) {
  lget(loc);
  i64_c(0x80000000ull);
  op(W_I64_AND);
  i64_c(0);
  op(W_I64_NE);
}

static void gen_intrin(Expr *e) {
  int which = (int)e->num2, n = e->nargs;
  char modes[16];
  bool temps[16];
  int locs[16];
  op_modes(e, modes);

  if (which == IN_PTR) {
    Expr *a = e->args[0];
    if (!expr_is_path(a)) fatal("line %d: leanc_ptr needs a variable", e->line);
    gen_path(a);
    return;
  }
  if (which == IN_OFPTR || which == IN_DROPPED) {
    gen(e->args[0]);
    return;
  }
  if (n > 14) fatal("line %d: too many arguments to an intrinsic", e->line);

  int save = tmp_top;
  gen_operands(e->args, n, modes, temps, locs);

  switch (which) {
  case IN_SYSCALL: {
    if (e->args[0]->kind == E_INT) {
      u64 num = e->args[0]->num;
      if (num == 0) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysRead")); }
      else if (num == 1) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysWrite")); }
      else if (num == 2) {
        if (e->args[2]->kind == E_INT && e->args[2]->num == 0) {
          lget(locs[1]); call_fn(rt_idx("Wasm.sysOpen"));
        } else {
          lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysOpenFlags"));
        }
      }
      else if (num == 3) { lget(locs[1]); call_fn(rt_idx("Wasm.sysClose")); }
      else if (num == 4) { lget(locs[1]); lget(locs[2]); call_fn(rt_idx("Wasm.sysStat")); }
      else if (num == 5) { lget(locs[1]); lget(locs[2]); call_fn(rt_idx("Wasm.sysFstat")); }
      else if (num == 7) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysPoll")); }
      else if (num == 8) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysLseek")); }
      else if (num == 9) {
        if (e->args[4]->kind == E_INT) {
          u64 fl = e->args[4]->num;
          if (fl & 0x40000ull) { i64_c(0ull - 22ull); }
          else if ((fl & 0x20ull) && !(fl & 0x01ull)) { lget(locs[2]); call_fn(rt_idx("Wasm.sysMmap")); }
          else if ((fl & 0x20ull) && (fl & 0x01ull)) { lget(locs[2]); call_fn(rt_idx("Wasm.sysMmapShared")); }
          else {
            lget(locs[2]); lget(locs[3]); lget(locs[4]); lget(locs[5]); lget(locs[6]);
            call_fn(rt_idx("Wasm.sysMmapFile"));
          }
        } else {
          lget(locs[2]); lget(locs[3]); lget(locs[4]); lget(locs[5]); lget(locs[6]);
          call_fn(rt_idx("Wasm.sysMmapAny"));
        }
      }
      else if (num == 10) { lget(locs[3]); call_fn(rt_idx("Wasm.sysMprotect")); }
      else if (num == 11 || num == 13 || num == 14 || num == 28 || num == 127 || num == 157) { i64_c(0); }
      else if (num == 16) { i64_c(0ull - 25ull); }
      else if (num == 17) { lget(locs[1]); lget(locs[2]); lget(locs[3]); lget(locs[4]); call_fn(rt_idx("Wasm.sysPread")); }
      else if (num == 18) { lget(locs[1]); lget(locs[2]); lget(locs[3]); lget(locs[4]); call_fn(rt_idx("Wasm.sysPwrite")); }
      else if (num == 22) { lget(locs[1]); call_fn(rt_idx("Wasm.sysPipe")); }
      else if (num == 35) { lget(locs[1]); call_fn(rt_idx("Wasm.sysSleep")); }
      else if (num == 39) { call_fn(rt_idx("Wasm.sysGetpid")); }
      else if (num == 41) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysSocket")); }
      else if (num == 42) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysConnect")); }
      else if (num == 43) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysAccept")); }
      else if (num == 44) {
        for (int i = 1; i <= 6; i++) lget(locs[i]);
        call_fn(rt_idx("Wasm.sysSendto"));
      }
      else if (num == 45) {
        for (int i = 1; i <= 6; i++) lget(locs[i]);
        call_fn(rt_idx("Wasm.sysRecvfrom"));
      }
      else if (num == 49) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysBind")); }
      else if (num == 50) { lget(locs[1]); lget(locs[2]); call_fn(rt_idx("Wasm.sysListen")); }
      else if (num == 51) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysGetsockname")); }
      else if (num == 54) {
        for (int i = 1; i <= 5; i++) lget(locs[i]);
        call_fn(rt_idx("Wasm.sysSetsockopt"));
      }
      else if (num == 55) { i64_c(0ull - 92ull); }
      else if (num == 57) { emit_fork_call(e); }
      else if (num == 61) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysWaitpid")); }
      else if (num == 62) { lget(locs[1]); lget(locs[2]); call_fn(rt_idx("Wasm.sysKill")); }
      else if (num == 72) { lget(locs[1]); lget(locs[2]); lget(locs[3]); call_fn(rt_idx("Wasm.sysFcntl")); }
      else if (num == 74) { lget(locs[1]); call_fn(rt_idx("Wasm.sysFsync")); }
      else if (num == 77) { lget(locs[1]); lget(locs[2]); call_fn(rt_idx("Wasm.sysFtruncate")); }
      else if (num == 82) { lget(locs[1]); lget(locs[2]); call_fn(rt_idx("Wasm.sysRename")); }
      else if (num == 83) { lget(locs[1]); lget(locs[2]); call_fn(rt_idx("Wasm.sysMkdir")); }
      else if (num == 87) { lget(locs[1]); call_fn(rt_idx("Wasm.sysUnlink")); }
      else if (num == 137) { lget(locs[1]); lget(locs[2]); call_fn(rt_idx("Wasm.sysStatfs")); }
      else if (num == 202) { lget(locs[1]); lget(locs[2]); lget(locs[3]); lget(locs[4]); call_fn(rt_idx("Wasm.sysFutex")); }
      else if (num == 203 || num == 204 || num == 321 || num == 425 || num == 426 || num == 427 ||
               num == 500 || num == 501) { i64_c(0ull - 38ull); }
      else if (num == 228) { lget(locs[2]); call_fn(rt_idx("Wasm.sysClock")); }
      else if (num == 231 || num == 60) { lget(locs[1]); call_fn(rt_idx("Wasm.sysExit")); }
      else if (num == 318) { lget(locs[1]); lget(locs[2]); call_fn(rt_idx("Wasm.sysRandom")); }
      else {
        for (int i = 0; i < 7; i++) lget(locs[i]);
        call_fn(rt_idx("Wasm.syscall"));
      }
    } else {
      for (int i = 0; i < 7; i++) lget(locs[i]);
      call_fn(rt_idx("Wasm.syscall"));
    }
    tmp_pop(save);
    return;
  }
  case IN_CCALL: {
    const char *ext = e->fn->ext;
    if (!str_starts(ext, "leanc_w_")) fatal("line %d: unsupported wasm extern '%s'", e->line, ext);
    const char *name = intern(ext + 8);
    if (name == intern("memory_grow")) {
      lget(locs[0]);
      op(W_I32_WRAP_I64);
      op(W_MEM_GROW); buf_u8(&cur, 0);
      op(W_I64_EXTEND_I32_S); // -1 (OOM) becomes 0xFFFFFFFFFFFFFFFF
    } else if (name == intern("memory_size")) {
      op(W_MEM_SIZE); buf_u8(&cur, 0);
      op(W_I64_EXTEND_I32_U);
    } else if (name == intern("shm_grow")) {
      lget(locs[0]);
      op(W_I32_WRAP_I64);
      op(W_MEM_GROW); buf_u8(&cur, 1);
      op(W_I64_EXTEND_I32_S);
    } else if (name == intern("shm_wait32")) {
      lget(locs[0]); op(W_I32_WRAP_I64);
      lget(locs[1]); op(W_I32_WRAP_I64);
      lget(locs[2]);
      atomic_op_m1(0x01, 2, 0); // memory.atomic.wait32 on Memory 1
      op(W_I64_EXTEND_I32_U);
    } else if (name == intern("shm_notify")) {
      lget(locs[0]); op(W_I32_WRAP_I64);
      lget(locs[1]); op(W_I32_WRAP_I64);
      atomic_op_m1(0x00, 2, 0); // memory.atomic.notify on Memory 1
      op(W_I64_EXTEND_I32_U);
    } else if (name == intern("fs_write") && !has_fd_producer) {
      i64_c(0xFFFFFFFFull);
    } else if (name == intern("proc_getpid") && nfork_sites == 0) {
      i64_c(1);
    } else {
      int imp = find_import(name);
      for (int i = 0; i < n; i++) {
        lget(locs[i]);
        if (abi_valtype(e->fn->ptypes[i]) == WASM_I32) op(W_I32_WRAP_I64);
      }
      call_fn(imp);
      if (has_value(e->fn->ret) && abi_valtype(e->fn->ret) == WASM_I32) op(W_I64_EXTEND_I32_U);
    }
    tmp_pop(save);
    return;
  }
  case IN_LOAD8:
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_I64);
      emit_shm_addr_i32(locs[0]); mem_op_m1(W_I64_LOAD8_U, 0);
      op(W_ELSE); lget(locs[0]); load8_off(0); close_blk();
    } else { lget(locs[0]); load8_off(0); }
    tmp_pop(save); return;
  case IN_LOAD16:
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_I64);
      emit_shm_addr_i32(locs[0]); mem_op_m1(W_I64_LOAD16_U, 0);
      op(W_ELSE); lget(locs[0]); load16_off(0); close_blk();
    } else { lget(locs[0]); load16_off(0); }
    tmp_pop(save); return;
  case IN_LOAD32: case IN_LOADACQ32:
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_I64);
      lget(locs[0]); i64_c(3); op(W_I64_AND); op(W_I64_EQZ);
      open_if(WASM_I64);
      emit_shm_addr_i32(locs[0]); atomic_op_m1(0x16, 2, 0); // i64.atomic.load32_u
      op(W_ELSE);
      emit_shm_addr_i32(locs[0]); mem_op_m1(W_I64_LOAD32_U, 0);
      close_blk();
      op(W_ELSE); lget(locs[0]); load32_off(0); close_blk();
    } else { lget(locs[0]); load32_off(0); }
    tmp_pop(save); return;
  case IN_LOAD64: case IN_LOADACQ64:
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_I64);
      lget(locs[0]); i64_c(7); op(W_I64_AND); op(W_I64_EQZ);
      open_if(WASM_I64);
      emit_shm_addr_i32(locs[0]); atomic_op_m1(0x11, 3, 0); // i64.atomic.load
      op(W_ELSE);
      emit_shm_addr_i32(locs[0]); mem_op_m1(W_I64_LOAD, 0);
      close_blk();
      op(W_ELSE); lget(locs[0]); load64_off(0); close_blk();
    } else { lget(locs[0]); load64_off(0); }
    tmp_pop(save); return;
  case IN_STORE8:
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_VOID);
      emit_shm_addr_i32(locs[0]); lget(locs[1]); mem_op_m1(W_I64_STORE8, 0);
      op(W_ELSE); lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[1]); mem_op(W_I64_STORE8, 0); close_blk();
    } else { lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[1]); mem_op(W_I64_STORE8, 0); }
    tmp_pop(save); return;
  case IN_STORE16:
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_VOID);
      emit_shm_addr_i32(locs[0]); lget(locs[1]); mem_op_m1(W_I64_STORE16, 0);
      op(W_ELSE); lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[1]); mem_op(W_I64_STORE16, 0); close_blk();
    } else { lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[1]); mem_op(W_I64_STORE16, 0); }
    tmp_pop(save); return;
  case IN_STORE32: case IN_STOREREL32:
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_VOID);
      lget(locs[0]); i64_c(3); op(W_I64_AND); op(W_I64_EQZ);
      open_if(WASM_VOID);
      emit_shm_addr_i32(locs[0]); lget(locs[1]); atomic_op_m1(0x1D, 2, 0); // i64.atomic.store32
      op(W_ELSE);
      emit_shm_addr_i32(locs[0]); lget(locs[1]); mem_op_m1(W_I64_STORE32, 0);
      close_blk();
      op(W_ELSE); lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[1]); mem_op(W_I64_STORE32, 0); close_blk();
    } else { lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[1]); mem_op(W_I64_STORE32, 0); }
    tmp_pop(save); return;
  case IN_STORE64: case IN_STOREREL64:
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_VOID);
      lget(locs[0]); i64_c(7); op(W_I64_AND); op(W_I64_EQZ);
      open_if(WASM_VOID);
      emit_shm_addr_i32(locs[0]); lget(locs[1]); atomic_op_m1(0x18, 3, 0); // i64.atomic.store
      op(W_ELSE);
      emit_shm_addr_i32(locs[0]); lget(locs[1]); mem_op_m1(W_I64_STORE, 0);
      close_blk();
      op(W_ELSE); lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[1]); mem_op(W_I64_STORE, 0); close_blk();
    } else { lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[1]); mem_op(W_I64_STORE, 0); }
    tmp_pop(save); return;
  case IN_COPY:
    lget(locs[0]); lget(locs[1]); lget(locs[2]);
    call_fn(need_sub(&sub_copy, 3, false));
    tmp_pop(save);
    return;
  case IN_MOVE: // non-overlapping bulk memory copy
    if (mod.has_shm) {
      lget(locs[0]); lget(locs[1]); lget(locs[2]);
      call_fn(need_sub(&sub_copy, 3, false));
    } else {
      lget(locs[0]); op(W_I32_WRAP_I64);
      lget(locs[1]); op(W_I32_WRAP_I64);
      lget(locs[2]); op(W_I32_WRAP_I64);
      buf_u8(&cur, 0xFC); wasm_u32(&cur, 10); buf_u8(&cur, 0); buf_u8(&cur, 0);
    }
    tmp_pop(save);
    return;
  case IN_FILL: // bulk memory fill
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_VOID);
      emit_shm_addr_i32(locs[0]); lget(locs[1]); op(W_I32_WRAP_I64); lget(locs[2]); op(W_I32_WRAP_I64);
      buf_u8(&cur, 0xFC); wasm_u32(&cur, 11); buf_u8(&cur, 1);
      op(W_ELSE);
      lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[1]); op(W_I32_WRAP_I64); lget(locs[2]); op(W_I32_WRAP_I64);
      buf_u8(&cur, 0xFC); wasm_u32(&cur, 11); buf_u8(&cur, 0);
      close_blk();
    } else {
      lget(locs[0]); op(W_I32_WRAP_I64);
      lget(locs[1]); op(W_I32_WRAP_I64);
      lget(locs[2]); op(W_I32_WRAP_I64);
      buf_u8(&cur, 0xFC); wasm_u32(&cur, 11); buf_u8(&cur, 0);
    }
    tmp_pop(save);
    return;
  case IN_MEMEQ:
    lget(locs[0]); lget(locs[1]); lget(locs[2]);
    call_fn(need_sub(&sub_memeq, 3, true));
    tmp_pop(save);
    return;
  case IN_ZERORUN:
    lget(locs[0]); lget(locs[1]);
    call_fn(need_sub(&sub_zerorun, 2, true));
    tmp_pop(save);
    return;
  case IN_PLAINRUN:
    lget(locs[0]); lget(locs[1]);
    call_fn(need_sub(&sub_plainrun, 2, true));
    tmp_pop(save);
    return;
  case IN_SHA256:
    lget(locs[0]); lget(locs[1]); lget(locs[2]);
    call_fn(need_sub(&sub_sha256, 3, false));
    tmp_pop(save);
    return;
  case IN_CAS32: {
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_I64);
      emit_shm_addr_i32(locs[0]); lget(locs[1]); lget(locs[2]);
      atomic_op_m1(0x4E, 2, 0); // i64.atomic.rmw32.cmpxchg_u
      op(W_ELSE);
    }
    int prev = tmp_push();
    lget(locs[0]); load32_off(0); ltee(prev);
    lget(locs[1]); i64_c(0xFFFFFFFFull); op(W_I64_AND);
    op(W_I64_EQ);
    open_if(WASM_VOID);
    lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[2]); mem_op(W_I64_STORE32, 0);
    close_blk();
    lget(prev);
    if (mod.has_shm) close_blk();
    tmp_pop(save);
    return;
  }
  case IN_CAS64: {
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_I64);
      emit_shm_addr_i32(locs[0]); lget(locs[1]); lget(locs[2]);
      atomic_op_m1(0x49, 3, 0); // i64.atomic.rmw.cmpxchg
      op(W_ELSE);
    }
    int prev = tmp_push();
    lget(locs[0]); load64_off(0); ltee(prev);
    lget(locs[1]); op(W_I64_EQ);
    open_if(WASM_VOID);
    lget(locs[0]); op(W_I32_WRAP_I64); lget(locs[2]); mem_op(W_I64_STORE, 0);
    close_blk();
    lget(prev);
    if (mod.has_shm) close_blk();
    tmp_pop(save);
    return;
  }
  case IN_XADD64: {
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_I64);
      emit_shm_addr_i32(locs[0]); lget(locs[1]);
      atomic_op_m1(0x1F, 3, 0); // i64.atomic.rmw.add
      op(W_ELSE);
    }
    int prev = tmp_push();
    lget(locs[0]); load64_off(0); lset(prev);
    lget(locs[0]); op(W_I32_WRAP_I64);
    lget(prev); lget(locs[1]); op(W_I64_ADD);
    mem_op(W_I64_STORE, 0);
    lget(prev);
    if (mod.has_shm) close_blk();
    tmp_pop(save);
    return;
  }
  case IN_XCHG32: {
    if (mod.has_shm) {
      emit_is_shm(locs[0]); open_if(WASM_I64);
      emit_shm_addr_i32(locs[0]); lget(locs[1]);
      atomic_op_m1(0x47, 2, 0); // i64.atomic.rmw32.xchg_u
      op(W_ELSE);
    }
    int prev = tmp_push();
    lget(locs[0]); load32_off(0); lset(prev);
    lget(locs[0]); op(W_I32_WRAP_I64);
    lget(locs[1]); mem_op(W_I64_STORE32, 0);
    lget(prev);
    if (mod.has_shm) close_blk();
    tmp_pop(save);
    return;
  }
  case IN_PAUSE: op(W_NOP); tmp_pop(save); return;
  case IN_RDTSC: i64_c(0); tmp_pop(save); return;
  case IN_CALL: {
    mod.has_table = true;
    int tidx = intern_sig_i64(3, true);
    lget(locs[1]); lget(locs[2]); lget(locs[3]);
    lget(locs[0]); op(W_I32_WRAP_I64);
    op(W_CALL_INDIRECT); wasm_u32(&cur, (u32)tidx); buf_u8(&cur, 0);
    tmp_pop(save);
    return;
  }
  }
  fatal("wasm: unknown intrinsic %d", which);
}


// Bls.Fp2 on wasm32 (OP_WASMK 2..6): the same Fp kernels, in the same order, as the Lean definitions in
// lib/Crypto/Bls12381/Tower.lean call them, so the results are those bit for bit; the intermediate Fp
// values live in the runtime page (Rt.page 0xD00, four of 48 bytes) instead of objects of their own.
#define FP2_TMP_OFF 0xD00u
enum { FPK_MUL, FPK_ADD, FPK_SUB };
enum { FPA_LOCAL, FPA_TMP };
static void fp_arg(int kind, int v) {
  if (kind == FPA_LOCAL) lget(v);
  else i64_c(page_base + FP2_TMP_OFF + 48 * (u64)v);
}
static void fp_k(int which, int ka, int va, int kb, int vb, int kc, int vc) {
  fp_arg(ka, va); fp_arg(kb, vb); fp_arg(kc, vc);
  if (which == FPK_MUL) call_fn(need_sub_named(&sub_mont381, 3, false, "sub_mont381"));
  else if (which == FPK_ADD) call_fn(need_sub_named(&sub_add381, 3, false, "sub_add381"));
  else call_fn(need_sub_named(&sub_sub381, 3, false, "sub_sub381"));
}
// x0·y0 and x1·y1 by the SIMD128 pair kernel (--simd)
static void fp_k2(int kx0, int vx0, int ky0, int vy0, int kx1, int vx1, int ky1, int vy1, int ko0, int vo0, int ko1, int vo1) {
  fp_arg(kx0, vx0); fp_arg(ky0, vy0); fp_arg(kx1, vx1); fp_arg(ky1, vy1); fp_arg(ko0, vo0); fp_arg(ko1, vo1);
  call_fn(need_sub_named(&sub_mont381x2, 6, false, "sub_mont381x2"));
}
// Fp2's products (--kernel fp2=FORM): "single", one at a time (sub_mont381, the default without --simd);
// "pairs", Fp2.mul's first two and Fp2.sqr's two at once (sub_mont381x2, SIMD128); "fused" (the --simd
// default), Fp2.mul and Fp2.sqr each one kernel (sub_fp2mul: two products in SIMD128 and the third in
// scalar code beside them, then the subtractions; sub_fp2sqr: both products in SIMD128, then the double)
static int fp2_form(void) {
  const char *f = wasm_kernel_form("fp2");
  if (!f) return opt_wasm_simd ? 3 : 1;
  if (intern(f) == intern("single")) return 1;
  if (!opt_wasm_simd && (intern(f) == intern("pairs") || intern(f) == intern("fused"))) fatal("--kernel fp2=%s needs --simd", f);
  if (intern(f) == intern("pairs")) return 2;
  if (intern(f) == intern("fused")) return 3;
  fatal("--kernel fp2=%s: the forms are single, pairs and fused (the last two need --simd)", f);
  return 1;
}
static bool fp2_pairs(void) { return fp2_form() >= 2; }
static int fp2_op(int k, const int *locs) {
  bool binary = k == 2 || k == 4 || k == 5;
  int a0 = tmp_push(), a1 = tmp_push(), b0 = tmp_push(), b1 = tmp_push();
  int o0 = tmp_push(), o1 = tmp_push(), d0 = tmp_push(), d1 = tmp_push(), out = tmp_push();
  // the six words of each coordinate (16 bytes into its Fp object)
  lget(locs[0]); load64_off(16); i64_c(16); op(W_I64_ADD); lset(a0);
  lget(locs[0]); load64_off(24); i64_c(16); op(W_I64_ADD); lset(a1);
  if (binary) {
    lget(locs[1]); load64_off(16); i64_c(16); op(W_I64_ADD); lset(b0);
    lget(locs[1]); load64_off(24); i64_c(16); op(W_I64_ADD); lset(b1);
  }
  gen_alloc_obj(6, 0, o0);
  gen_alloc_obj(6, 0, o1);
  lget(o0); i64_c(16); op(W_I64_ADD); lset(d0);
  lget(o1); i64_c(16); op(W_I64_ADD); lset(d1);
  enum { L = FPA_LOCAL, T = FPA_TMP };
  switch (k) {
  case 2: // mul: t0 = a0 b0, t1 = a1 b1, t2 = (a0 + a1)(b0 + b1); (t0 - t1, (t2 - t0) - t1)
    if (fp2_form() == 3) {
      lget(a0); lget(a1); lget(b0); lget(b1); lget(d0); lget(d1);
      call_fn(need_sub_named(&sub_fp2mul, 6, false, "sub_fp2mul"));
      break;
    }
    if (fp2_pairs()) fp_k2(L, a0, L, b0, L, a1, L, b1, T, 0, T, 1);
    else {
      fp_k(FPK_MUL, L, a0, L, b0, T, 0);
      fp_k(FPK_MUL, L, a1, L, b1, T, 1);
    }
    fp_k(FPK_ADD, L, a0, L, a1, T, 2);
    fp_k(FPK_ADD, L, b0, L, b1, T, 3);
    fp_k(FPK_MUL, T, 2, T, 3, T, 2);
    fp_k(FPK_SUB, T, 0, T, 1, L, d0);
    fp_k(FPK_SUB, T, 2, T, 0, L, d1);
    fp_k(FPK_SUB, L, d1, T, 1, L, d1);
    break;
  case 3: // sqr: ((a0 + a1)(a0 - a1), dbl (a0 a1))
    if (fp2_form() == 3) {
      lget(a0); lget(a1); lget(d0); lget(d1);
      call_fn(need_sub_named(&sub_fp2sqr, 4, false, "sub_fp2sqr"));
      break;
    }
    fp_k(FPK_ADD, L, a0, L, a1, T, 0);
    fp_k(FPK_SUB, L, a0, L, a1, T, 1);
    if (fp2_pairs()) fp_k2(T, 0, T, 1, L, a0, L, a1, L, d0, T, 2);
    else {
      fp_k(FPK_MUL, T, 0, T, 1, L, d0);
      fp_k(FPK_MUL, L, a0, L, a1, T, 2);
    }
    fp_k(FPK_ADD, T, 2, T, 2, L, d1);
    break;
  case 4: // add
    fp_k(FPK_ADD, L, a0, L, b0, L, d0);
    fp_k(FPK_ADD, L, a1, L, b1, L, d1);
    break;
  case 5: // sub
    fp_k(FPK_SUB, L, a0, L, b0, L, d0);
    fp_k(FPK_SUB, L, a1, L, b1, L, d1);
    break;
  case 6: // mulByXi: (a0 - a1, a0 + a1)
    fp_k(FPK_SUB, L, a0, L, a1, L, d0);
    fp_k(FPK_ADD, L, a0, L, a1, L, d1);
    break;
  default: fatal("wasm: internal: OP_WASMK %d", k);
  }
  gen_alloc_obj(2, 0, out);
  lget(out); op(W_I32_WRAP_I64); lget(o0); mem_op(W_I64_STORE, 16);
  lget(out); op(W_I32_WRAP_I64); lget(o1); mem_op(W_I64_STORE, 24);
  return out;
}

static int tower_op(int k, const int *locs);
static void gen_op(Expr *e) {
  int opk = (int)e->num, n = e->nargs;
  Type *t = ty_strip(e->type);
  char modes[64];
  bool temps[64];
  int locs[64];
  int save = tmp_top;

  switch (opk) {
  case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD:
  case OP_AND: case OP_OR: case OP_XOR: case OP_SHL: case OP_SHR:
    gen_arith(e);
    return;
  case OP_NOT:
    gen(e->args[0]);
    i64_c(~0ull);
    op(W_I64_XOR);
    emit_truncate(ty_bits(t));
    return;
  case OP_EQ: case OP_NE: case OP_LT: case OP_LE: case OP_GT: case OP_GE:
    gen_cond(e);
    op(W_I64_EXTEND_I32_U);
    return;
  case OP_LNOT:
    gen(e->args[0]);
    i64_c(1);
    op(W_I64_XOR);
    return;
  case OP_CONV: {
    gen(e->args[0]);
    int from = ty_bits(e->args[0]->type), to = ty_bits(t);
    if (to < from) emit_truncate(to);
    return;
  }
  case OP_CAST:
  case OP_HOT:
    gen(e->args[0]);
    return;
  case OP_ARR_GET: case OP_BA_GET: {
    int lobj = tmp_push(), lidx = tmp_push(), lres = tmp_push();
    bool temp = gen_borrow_with_index(e->args[0], e->args[1], lobj, lidx);
    lget(lidx); lget(lobj); load64_off(8); op(W_I64_GE_U);
    open_if(WASM_VOID);
    emit_panic(PANIC_BOUNDS, e->line);
    close_blk();
    if (opk == OP_BA_GET) {
      lget(lobj); lget(lidx); op(W_I64_ADD); load8_off(24);
      lset(lres);
    } else {
      lget(lobj); lget(lidx); i64_c(3); op(W_I64_SHL); op(W_I64_ADD); load64_off(24);
      lset(lres);
      if (ty_is_ptr(t)) inc_loc(lres);
    }
    if (temp) release_loc(lobj, e->args[0]->type);
    lget(lres);
    tmp_pop(save);
    return;
  }
  case OP_ARR_SIZE: case OP_BA_SIZE: case OP_TAG: {
    int lobj = tmp_push(), lres = tmp_push();
    bool temp = gen_borrow_with_index(e->args[0], NULL, lobj, 0);
    lget(lobj); load64_off(8); lset(lres);
    if (temp) release_loc(lobj, e->args[0]->type);
    lget(lres);
    tmp_pop(save);
    return;
  }
  case OP_OPT_GET: {
    int lobj = tmp_push(), lres = tmp_push();
    bool temp = gen_borrow_with_index(e->args[0], NULL, lobj, 0);
    lget(lobj); load64_off(8); op(W_I64_EQZ);
    open_if(WASM_VOID);
    emit_panic(PANIC_OPTION, e->line);
    close_blk();
    lget(lobj); load64_off(16); lset(lres);
    if (ty_is_ptr(t)) inc_loc(lres);
    if (temp) release_loc(lobj, e->args[0]->type);
    lget(lres);
    tmp_pop(save);
    return;
  }
  case OP_ARR_SET: case OP_BA_SET: {
    bool ba = opk == OP_BA_SET;
    Type *et = ba ? ty_u8 : t->elem;
    op_modes(e, modes);
    gen_operands(e->args, 3, modes, temps, locs); // locs[0]=arr, locs[1]=idx, locs[2]=val
    // ensure unique
    lget(locs[0]); load64_off(0); i64_c(1); op(W_I64_NE);
    open_if(WASM_VOID);
    lget(locs[0]);
    if (!ba) i64_c((u64)ty_is_ptr(et));
    call_fn(rt_idx(ba ? "Rt.baUnique" : "Rt.arrUnique"));
    lset(locs[0]);
    close_blk();
    // bounds check
    lget(locs[1]); lget(locs[0]); load64_off(8); op(W_I64_GE_U);
    open_if(WASM_VOID);
    emit_panic(PANIC_BOUNDS, e->line);
    close_blk();
    if (ba) {
      lget(locs[0]); lget(locs[1]); op(W_I64_ADD); op(W_I32_WRAP_I64);
      lget(locs[2]); mem_op(W_I64_STORE8, 24);
    } else {
      int lptr = tmp_push(), lold = tmp_push();
      lget(locs[0]); lget(locs[1]); i64_c(3); op(W_I64_SHL); op(W_I64_ADD); lset(lptr);
      if (ty_is_ptr(et)) { lget(lptr); load64_off(24); lset(lold); }
      lget(lptr); op(W_I32_WRAP_I64); lget(locs[2]); mem_op(W_I64_STORE, 24);
      if (ty_is_ptr(et)) release_loc(lold, et);
    }
    lget(locs[0]);
    tmp_pop(save);
    return;
  }
  case OP_ARR_PUSH: case OP_BA_PUSH: {
    bool ba = opk == OP_BA_PUSH;
    Type *et = ba ? ty_u8 : t->elem;
    op_modes(e, modes);
    gen_operands(e->args, 2, modes, temps, locs);
    // fast path: rc == 1 && size < cap
    int lsz = tmp_push();
    lget(locs[0]); load64_off(0); i64_c(1); op(W_I64_EQ);
    open_if(WASM_I32);
    lget(locs[0]); load64_off(8); ltee(lsz);
    lget(locs[0]); load64_off(16); op(W_I64_LT_U);
    op(W_ELSE);
    i32_c(0);
    close_blk();
    open_if(WASM_I64);
    if (ba) {
      lget(locs[0]); lget(lsz); op(W_I64_ADD); op(W_I32_WRAP_I64);
      lget(locs[1]); mem_op(W_I64_STORE8, 24);
    } else {
      lget(locs[0]); lget(lsz); i64_c(3); op(W_I64_SHL); op(W_I64_ADD); op(W_I32_WRAP_I64);
      lget(locs[1]); mem_op(W_I64_STORE, 24);
    }
    lget(locs[0]); op(W_I32_WRAP_I64);
    lget(lsz); i64_c(1); op(W_I64_ADD);
    mem_op(W_I64_STORE, 8);
    lget(locs[0]);
    op(W_ELSE);
    lget(locs[0]); lget(locs[1]);
    if (!ba) i64_c((u64)ty_is_ptr(et));
    call_fn(rt_idx(ba ? "Rt.baPush" : "Rt.arrPush"));
    close_blk();
    tmp_pop(save);
    return;
  }
  case OP_ARR_POP: {
    Type *et = t->elem;
    int larr = tmp_push(), lsz = tmp_push(), lold = tmp_push();
    gen(e->args[0]); lset(larr);
    lget(larr); load64_off(0); i64_c(1); op(W_I64_NE);
    open_if(WASM_VOID);
    lget(larr); i64_c((u64)ty_is_ptr(et));
    call_fn(rt_idx("Rt.arrUnique"));
    lset(larr);
    close_blk();
    lget(larr); load64_off(8); ltee(lsz);
    i64_c(0); op(W_I64_NE);
    open_if(WASM_VOID);
    lget(lsz); i64_c(1); op(W_I64_SUB); lset(lsz);
    lget(larr); op(W_I32_WRAP_I64); lget(lsz); mem_op(W_I64_STORE, 8);
    if (ty_is_ptr(et)) {
      lget(larr); lget(lsz); i64_c(3); op(W_I64_SHL); op(W_I64_ADD); load64_off(24);
      lset(lold);
      release_loc(lold, et);
    }
    close_blk();
    lget(larr);
    tmp_pop(save);
    return;
  }
  case OP_ARR_REPLICATE: {
    Type *et = t->elem;
    int lres = tmp_push();
    op_modes(e, modes);
    gen_operands(e->args, 2, modes, temps, locs);
    lget(locs[0]); lget(locs[1]); i64_c((u64)ty_is_ptr(et));
    call_fn(rt_idx("Rt.arrReplicate"));
    lset(lres);
    release_temps(e->args, 2, temps, locs);
    lget(lres);
    tmp_pop(save);
    return;
  }
  case OP_ARR_EMPTY:
    gen(e->args[0]);
    call_fn(rt_idx("Rt.arrNew"));
    return;
  case OP_PANIC:
    gen(e->args[0]);
    i64_c((u64)e->line);
    call_fn(fn_idx(e->fn));
    op(W_UNREACHABLE);
    return;
  case OP_BA_LE: {
    int w = (int)e->num2;
    int lobj = tmp_push(), lidx = tmp_push(), lsz = tmp_push(), lres = tmp_push();
    bool temp = gen_borrow_with_index(e->args[0], e->args[1], lobj, lidx);
    lget(lobj); load64_off(8); ltee(lsz);
    i64_c((u64)w); op(W_I64_GE_U);
    open_if(WASM_I32);
    lget(lidx); lget(lsz); i64_c((u64)w); op(W_I64_SUB); op(W_I64_LE_U);
    op(W_ELSE);
    i32_c(0);
    close_blk();
    open_if(WASM_I64);
    lget(lobj); lget(lidx); op(W_I64_ADD); op(W_I32_WRAP_I64);
    load_mem_n(w, 24);
    op(W_ELSE);
    lget(lobj); lget(lidx); i64_c((u64)w);
    call_fn(rt_idx("Rt.baLe"));
    close_blk();
    lset(lres);
    if (temp) release_loc(lobj, e->args[0]->type);
    lget(lres);
    tmp_pop(save);
    return;
  }
  case OP_BA_PUTLE: {
    int w = (int)e->num2;
    int lsz = tmp_push();
    op_modes(e, modes);
    gen_operands(e->args, 3, modes, temps, locs);
    lget(locs[0]); load64_off(0); i64_c(1); op(W_I64_NE);
    open_if(WASM_VOID);
    lget(locs[0]);
    call_fn(rt_idx("Rt.baUnique"));
    lset(locs[0]);
    close_blk();
    // bounds: sz >= w && idx <= sz - w
    lget(locs[0]); load64_off(8); ltee(lsz);
    i64_c((u64)w); op(W_I64_LT_U);
    open_if(WASM_VOID);
    emit_panic(PANIC_BOUNDS, e->line);
    close_blk();
    lget(locs[1]); lget(lsz); i64_c((u64)w); op(W_I64_SUB); op(W_I64_GT_U);
    open_if(WASM_VOID);
    emit_panic(PANIC_BOUNDS, e->line);
    close_blk();
    lget(locs[0]); lget(locs[1]); op(W_I64_ADD); op(W_I32_WRAP_I64);
    lget(locs[2]); store_mem_n(w, 24);
    lget(locs[0]);
    tmp_pop(save);
    return;
  }
  case OP_MULHI:
    gen(e->args[0]);
    gen(e->args[1]);
    call_fn(need_sub(&sub_mulhi, 2, true));
    return;
  case OP_CPU:
    i64_c(0);
    return;
  case OP_MONT381: {
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps, locs);
    int k = (int)e->num2;
    int lout = tmp_push();
    gen_alloc_obj(6, 0, lout);
    lget(locs[0]); i64_c(16); op(W_I64_ADD);
    lget(locs[1]); i64_c(16); op(W_I64_ADD);
    lget(lout); i64_c(16); op(W_I64_ADD);
    int *sub = k == 0 ? &sub_mont381 : k == 1 ? &sub_add381 : &sub_sub381;
    call_fn(need_sub_named(sub, 3, false, k == 0 ? "sub_mont381" : k == 1 ? "sub_add381" : "sub_sub381"));
    release_temps(e->args, n, temps, locs);
    lget(lout);
    tmp_pop(save);
    return;
  }
  case OP_WASMK: { // num2 1: Blake2b.absorbPortable (state, data, before) -> state; 2.. Fp2 (fp2_op)
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps, locs);
    if (e->num2 == 7) { // Bls.Fp.pow (a, e) -> a^e
      int lout = tmp_push();
      gen_alloc_obj(6, 0, lout);
      lget(locs[0]); i64_c(16); op(W_I64_ADD);
      lget(locs[1]);
      lget(lout); i64_c(16); op(W_I64_ADD);
      call_fn(need_sub(&sub_fppow, 3, false));
      release_temps(e->args, n, temps, locs);
      lget(lout);
      tmp_pop(save);
      return;
    }
    if (e->num2 == 14) { // ChaChaPoly.xorStream (key, counter, nonce, data) -> ByteArray
      int llen = tmp_push(), lout = tmp_push();
      lget(locs[3]); load64_off(8); ltee(llen);
      call_fn(rt_idx("Rt.baNew")); lset(lout);
      lget(lout); op(W_I32_WRAP_I64); lget(llen); mem_op(W_I64_STORE, 8);
      lget(locs[0]); i64_c(24); op(W_I64_ADD);
      lget(locs[1]);
      lget(locs[2]); i64_c(24); op(W_I64_ADD);
      lget(locs[3]); i64_c(24); op(W_I64_ADD);
      lget(lout); i64_c(24); op(W_I64_ADD);
      lget(llen);
      call_fn(need_sub(&sub_chacha20, 6, false));
      release_temps(e->args, n, temps, locs);
      lget(lout);
      tmp_pop(save);
      return;
    }
    if (e->num2 == 13) { // Crc32c.updateSliceSoft (crc, b, off, len) -> crc
      lget(locs[0]);
      lget(locs[1]); i64_c(24); op(W_I64_ADD);
      lget(locs[1]); load64_off(8);
      lget(locs[2]);
      lget(locs[3]);
      call_fn(need_sub(&sub_crc32c, 5, true));
      release_temps(e->args, n, temps, locs);
      tmp_pop(save);
      return;
    }
    if (e->num2 >= 8) {
      int lout = tower_op((int)e->num2, locs);
      release_temps(e->args, n, temps, locs);
      lget(lout);
      tmp_pop(save);
      return;
    }
    if (e->num2 >= 2) {
      int lout = fp2_op((int)e->num2, locs);
      release_temps(e->args, n, temps, locs);
      lget(lout);
      tmp_pop(save);
      return;
    }
    int lout = tmp_push();
    gen_alloc_obj(8, 0, lout);
    lget(locs[0]); i64_c(16); op(W_I64_ADD);
    lget(locs[1]); i64_c(24); op(W_I64_ADD);
    lget(locs[1]); load64_off(8);
    lget(locs[2]);
    lget(lout); i64_c(16); op(W_I64_ADD);
    call_fn(need_sub(&sub_blake2b, 5, false));
    release_temps(e->args, n, temps, locs);
    lget(lout);
    tmp_pop(save);
    return;
  }
  case OP_RTCALL: {
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps, locs);
    for (int i = 0; i < n; i++) lget(locs[i]);
    call_fn(fn_idx(e->fn));
    bool fn_val = has_value(e->fn->ret);
    bool e_val = has_value(e->type);
    int lres = 0;
    if (fn_val) { lres = tmp_push(); lset(lres); }
    release_temps(e->args, n, temps, locs);
    if (fn_val && e_val) lget(lres);
    else if (!fn_val && (e_val || ty_strip(e->type)->kind == K_NEVER)) op(W_UNREACHABLE);
    tmp_pop(save);
    return;
  }
  case OP_INTRIN:
    gen_intrin(e);
    return;
  }
  fatal("wasm: internal: unhandled op %d", opk);
}

// ------------------------------------------------------------ pattern matching
static void pat_load(Var *root, const int *path, int depth) {
  lget(root->id);
  for (int i = 0; i < depth; i++) load64_off((u32)(16 + 8 * path[i]));
}

static void pat_test(Pat *p, Var *root, int *path, int depth, int fail_blk) {
  if (p->kind == P_INT) {
    pat_load(root, path, depth);
    i64_c(p->num);
    op(W_I64_NE);
    br_if_to(fail_blk);
  } else if (p->kind == P_CTOR) {
    if (ty_nctors(p->type) > 1) {
      pat_load(root, path, depth);
      load64_off(8);
      i64_c(p->num);
      op(W_I64_NE);
      br_if_to(fail_blk);
    }
    for (int i = 0; i < p->nsub; i++) {
      path[depth] = i;
      pat_test(p->sub[i], root, path, depth + 1, fail_blk);
    }
  }
}

static void pat_bind(Pat *p, Var *root, int *path, int depth) {
  if (p->kind == P_VAR) {
    pat_load(root, path, depth);
    lset(p->var->id);
    if (ty_is_ptr(p->type)) inc_loc(p->var->id);
    scope_push(p->var);
  } else if (p->kind == P_CTOR) {
    for (int i = 0; i < p->nsub; i++) {
      path[depth] = i;
      pat_bind(p->sub[i], root, path, depth + 1);
    }
  }
}

static bool pat_can_steal(Pat *p) {
  if (p->kind != P_CTOR || p->nsub == 0) return false;
  for (int i = 0; i < p->nsub; i++) {
    Pat *s = p->sub[i];
    if (s->kind == P_VAR) continue;
    if (s->kind == P_WILD && !ty_is_ptr(s->type)) continue;
    return false;
  }
  return true;
}

static void gen_match(Expr *e) {
  bool val = has_value(e->type);
  int fork_arm = -1;
  if (resume_target) {
    for (int a = 0; a < e->narms; a++)
      if (contains_expr(e->arms[a].body, resume_target)) { fork_arm = a; break; }
  }
  int end_blk = open_block(val ? WASM_I64 : WASM_VOID);
  int path[32];
  for (int a = 0; a < e->narms; a++) {
    Arm *arm = &e->arms[a];
    int next_blk = open_block(WASM_VOID);
    int depth = nscope;
    if (fork_arm >= 0 && a != fork_arm) {
      lget(resume_loc); i64_c(0); op(W_I64_NE);
      br_if_to(next_blk);
    }
    if (fork_arm >= 0 && a == fork_arm) {
      lget(resume_loc); op(W_I64_EQZ);
      open_if(WASM_VOID);
    }
    for (int i = 0; i < arm->npats; i++) pat_test(arm->pats[i], e->args[i]->var, path, 0, next_blk);
    for (int i = 0; i < arm->npats; i++) {
      Pat *p = arm->pats[i];
      Var *root = e->args[i]->var;
      if (pat_can_steal(p)) {
        root->moved = true;
        lget(root->id); load64_off(0);
        i64_c(1); op(W_I64_EQ);
        open_if(WASM_VOID);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) {
            lget(root->id); load64_off((u32)(16 + 8 * k));
            lset(p->sub[k]->var->id);
          }
        lget(root->id);
        i64_c((u64)(16 + 8 * p->nsub));
        call_fn(rt_idx("Rt.free"));
        i64_c(0);
        lset(root->id);
        op(W_ELSE);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) {
            lget(root->id); load64_off((u32)(16 + 8 * k));
            lset(p->sub[k]->var->id);
            if (ty_is_ptr(p->sub[k]->type)) inc_loc(p->sub[k]->var->id);
          }
        close_blk();
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) scope_push(p->sub[k]->var);
      } else {
        pat_bind(p, root, path, 0);
      }
    }
    if (fork_arm >= 0 && a == fork_arm) {
      close_blk();
    }
    int save = tmp_top;
    if (val) {
      int lres = tmp_push();
      gen_adapt(arm->body, true);
      lset(lres);
      scope_pop_to(depth);
      lget(lres);
    } else {
      gen_adapt(arm->body, false);
      scope_pop_to(depth);
    }
    tmp_pop(save);
    br_to(end_blk);
    close_blk(); // next_blk
  }
  emit_panic(PANIC_MATCH, e->line);
  close_blk(); // end_blk
  if (ty_strip(e->type)->kind == K_NEVER) op(W_UNREACHABLE);
}

static void gen(Expr *e) {
  int save = tmp_top;
  switch (e->kind) {
  case E_INT: i64_c(e->num); return;
  case E_UNIT: return;
  case E_STR: i64_c(str_addr((int)e->num)); return;
  case E_LOCAL:
    if (!has_value(e->type)) return;
    lget(e->var->id);
    if (ty_is_ptr(e->type)) {
      if (e->move) {
        i64_c(0);
        lset(e->var->id);
      } else {
        inc_loc(e->var->id);
      }
    }
    return;
  case E_GLOBAL: {
    global_ready(e->glob);
    int lres = tmp_push();
    i32_c((int)global_addr(e->glob));
    mem_op(W_I64_LOAD, 8);
    if (ty_is_ptr(e->type)) {
      ltee(lres);
      inc_loc(lres);
    }
    tmp_pop(save);
    return;
  }
  case E_CALL: {
    if (is_fork_expr(e, cur_func)) {
      emit_fork_call(e);
      if (!has_value(e->type)) op(W_DROP);
      tmp_pop(save);
      return;
    }
    if (e->nargs > 60) fatal("line %d: too many arguments", e->line);
    char modes[64];
    bool temps[64];
    int locs[64];
    op_modes(e, modes);
    gen_operands(e->args, e->nargs, modes, temps, locs);
    for (int i = 0; i < e->nargs; i++) lget(locs[i]);
    call_fn(fn_idx(e->fn));
    bool fn_val = has_value(e->fn->ret);
    bool e_val = has_value(e->type);
    if (fn_val && !e_val) op(W_DROP);
    else if (!fn_val && (e_val || ty_strip(e->type)->kind == K_NEVER)) op(W_UNREACHABLE);
    tmp_pop(save);
    return;
  }
  case E_OP: gen_op(e); return;
  case E_CTOR: {
    int n = e->nargs;
    if (n == 0) {
      i64_c(tag_addr((int)e->num));
      return;
    }
    if (n > 60) fatal("line %d: constructors with more than 60 fields are not supported", e->line);
    char modes[64];
    bool temps[64];
    int locs[64];
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps, locs);
    int lobj = tmp_push();
    gen_alloc_obj(n, (int)e->num, lobj);
    for (int i = 0; i < n; i++) {
      lget(lobj); op(W_I32_WRAP_I64);
      lget(locs[i]);
      mem_op(W_I64_STORE, (u32)(16 + 8 * i));
    }
    lget(lobj);
    tmp_pop(save);
    return;
  }
  case E_ARRLIT: {
    int n = e->nargs;
    int larr = tmp_push();
    if (n > 60) {
      i64_c((u64)n);
      call_fn(rt_idx("Rt.arrNew"));
      lset(larr);
      lget(larr); op(W_I32_WRAP_I64); i64_c((u64)n); mem_op(W_I64_STORE, 8);
      for (int pass = 0; pass < 2; pass++)
        for (int i = 0; i < n; i++) {
          if (operand_deferred(e->args[i], 'o') != (pass == 1)) continue;
          int lv = tmp_push();
          gen_adapt(e->args[i], true);
          lset(lv);
          lget(larr); op(W_I32_WRAP_I64);
          lget(lv);
          mem_op(W_I64_STORE, (u32)(24 + 8 * i));
          tmp_pop(lv);
        }
      lget(larr);
      tmp_pop(save);
      return;
    }
    char modes[64];
    bool temps[64];
    int locs[64];
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps, locs);
    i64_c((u64)n);
    call_fn(rt_idx("Rt.arrNew"));
    lset(larr);
    lget(larr); op(W_I32_WRAP_I64); i64_c((u64)n); mem_op(W_I64_STORE, 8);
    for (int i = 0; i < n; i++) {
      lget(larr); op(W_I32_WRAP_I64);
      lget(locs[i]);
      mem_op(W_I64_STORE, (u32)(24 + 8 * i));
    }
    lget(larr);
    tmp_pop(save);
    return;
  }
  case E_PROJ: {
    u32 off = (u32)(16 + 8 * e->num);
    if (expr_is_path(e->a)) {
      int lres = tmp_push();
      gen_path(e->a);
      load64_off(off);
      if (ty_is_ptr(e->type)) {
        ltee(lres);
        inc_loc(lres);
      }
      tmp_pop(save);
    } else {
      int lobj = tmp_push(), lres = tmp_push();
      gen(e->a); lset(lobj);
      lget(lobj); load64_off(off); lset(lres);
      if (ty_is_ptr(e->type)) inc_loc(lres);
      release_loc(lobj, e->a->type);
      lget(lres);
      tmp_pop(save);
    }
    return;
  }
  case E_UPDATE: {
    int n = e->nargs;
    Type *t = ty_strip(e->type);
    int nf = ty_ctor_nfields(t, 0);
    if (nf > 64) fatal("line %d: structure update on >64 fields", e->line);
    Expr *ops[64];
    char modes[64];
    bool temps[64];
    int locs[64];
    for (int i = 0; i < n; i++) ops[i] = e->args[i], modes[i] = 'o';
    ops[n] = e->a;
    modes[n] = 'o';
    gen_operands(ops, n + 1, modes, temps, locs);
    // locs[n] = base obj
    lget(locs[n]); load64_off(0); i64_c(1); op(W_I64_NE);
    open_if(WASM_VOID);
    u64 mask = 0;
    for (int i = 0; i < nf; i++)
      if (ty_is_ptr(ty_ctor_field(t, 0, i))) mask |= 1ull << i;
    lget(locs[n]); i64_c((u64)nf); i64_c(mask);
    call_fn(rt_idx("Rt.objUnique"));
    lset(locs[n]);
    close_blk();
    for (int i = 0; i < n; i++) {
      u32 off = (u32)(16 + 8 * e->fields[i]);
      int lold = 0;
      if (ty_is_ptr(e->args[i]->type)) {
        lold = tmp_push();
        lget(locs[n]); load64_off(off); lset(lold);
      }
      lget(locs[n]); op(W_I32_WRAP_I64);
      lget(locs[i]); mem_op(W_I64_STORE, off);
      if (ty_is_ptr(e->args[i]->type)) {
        lget(lold); lset(locs[i]); // reuse locs[i] to hold old field to release
      }
    }
    for (int i = 0; i < n; i++)
      if (ty_is_ptr(e->args[i]->type)) release_loc(locs[i], e->args[i]->type);
    lget(locs[n]);
    tmp_pop(save);
    return;
  }
  case E_IF: {
    bool val = has_value(e->type);
    bool in_b = resume_target && contains_expr(e->b, resume_target);
    bool in_c = resume_target && contains_expr(e->c, resume_target);
    if (in_b) {
      lget(resume_loc); i64_c(0); op(W_I64_NE);
      open_if(WASM_I32); i32_c(1); op(W_ELSE); gen_cond(e->a); close_blk();
    } else if (in_c) {
      lget(resume_loc); i64_c(0); op(W_I64_NE);
      open_if(WASM_I32); i32_c(0); op(W_ELSE); gen_cond(e->a); close_blk();
    } else {
      gen_cond(e->a);
    }
    open_if(val ? WASM_I64 : WASM_VOID);
    gen_adapt(e->b, val);
    if (val || e->c->kind != E_UNIT) {
      op(W_ELSE);
      gen_adapt(e->c, val);
    }
    close_blk();
    if (ty_strip(e->type)->kind == K_NEVER) op(W_UNREACHABLE);
    return;
  }
  case E_LET: {
    bool in_b = resume_target && contains_expr(e->b, resume_target);
    if (in_b) {
      lget(resume_loc); op(W_I64_EQZ);
      open_if(WASM_VOID);
      if (has_value(e->a->type)) { gen(e->a); lset(e->var->id); }
      else gen(e->a);
      close_blk();
    } else if (has_value(e->a->type)) {
      gen(e->a);
      lset(e->var->id);
    } else {
      gen(e->a);
    }
    int depth = nscope;
    scope_push(e->var);
    bool val = has_value(e->type);
    if (val) {
      int lres = tmp_push();
      gen_adapt(e->b, true);
      lset(lres);
      scope_pop_to(depth);
      lget(lres);
    } else {
      gen_adapt(e->b, false);
      scope_pop_to(depth);
    }
    tmp_pop(save);
    return;
  }
  case E_SEQ: {
    int fork_i = -1;
    if (resume_target) {
      for (int i = 0; i < e->nargs; i++)
        if (contains_expr(e->args[i], resume_target)) { fork_i = i; break; }
    }
    for (int i = 0; i < e->nargs - 1; i++) {
      if (fork_i >= 0 && i < fork_i) {
        lget(resume_loc); op(W_I64_EQZ);
        open_if(WASM_VOID);
        gen_adapt(e->args[i], false);
        close_blk();
      } else {
        gen_adapt(e->args[i], false);
      }
    }
    if (e->nargs > 0) gen_adapt(e->args[e->nargs - 1], has_value(e->type));
    if (ty_strip(e->type)->kind == K_NEVER) op(W_UNREACHABLE);
    return;
  }
  case E_ASSIGN: {
    if (!has_value(e->var->type)) {
      gen_adapt(e->a, false);
      return;
    }
    int lnew = tmp_push();
    gen(e->a);
    lset(lnew);
    if (ty_is_ptr(e->var->type)) {
      int lold = tmp_push();
      lget(e->var->id); lset(lold);
      lget(lnew); lset(e->var->id);
      if (e->var->moved) {
        lget(lold); i64_c(0); op(W_I64_NE);
        open_if(WASM_VOID);
        release_loc(lold, e->var->type);
        close_blk();
      } else {
        release_loc(lold, e->var->type);
      }
    } else {
      lget(lnew); lset(e->var->id);
    }
    tmp_pop(save);
    return;
  }
  case E_LOOP: {
    bool in_b = resume_target && contains_expr(e->b, resume_target);
    int d_brk = open_block(WASM_VOID);
    int d_head = open_loop(WASM_VOID);
    if (e->a) {
      if (in_b) {
        lget(resume_loc); op(W_I64_EQZ);
        open_if(WASM_VOID);
        gen_cond(e->a);
        op(W_I32_EQZ);
        br_if_to(d_brk);
        close_blk();
      } else {
        gen_cond(e->a);
        op(W_I32_EQZ);
        br_if_to(d_brk);
      }
    }
    int d_cont = open_block(WASM_VOID);
    Loop l = {d_brk, d_cont, nscope, loop};
    loop = &l;
    gen_adapt(e->b, false);
    loop = l.up;
    close_blk(); // d_cont
    if (e->c) gen_adapt(e->c, false);
    br_to(d_head);
    close_blk(); // d_head
    close_blk(); // d_brk
    return;
  }
  case E_BREAK:
    cleanup_to(loop->depth);
    br_to(loop->brk_id);
    return;
  case E_CONTINUE:
    cleanup_to(loop->depth);
    br_to(loop->cont_id);
    return;
  case E_RETURN: {
    bool val = has_value(e->block->type);
    if (val) {
      int lres = tmp_push();
      gen_adapt(e->a, true);
      lset(lres);
      cleanup_to(e->block->depth);
      lget(lres);
    } else {
      gen_adapt(e->a, false);
      cleanup_to(e->block->depth);
    }
    br_to(e->block->label);
    tmp_pop(save);
    return;
  }
  case E_BLOCK: {
    Loop *save_loop = loop;
    loop = NULL;
    bool val = has_value(e->type);
    e->label = open_block(val ? WASM_I64 : WASM_VOID);
    e->depth = nscope;
    gen_adapt(e->a, val);
    close_blk();
    loop = save_loop;
    return;
  }
  case E_MATCH: gen_match(e); return;
  }
  fatal("wasm: internal: unknown expr kind %d", e->kind);
}

// --------------------------------------------------------- function assembly
static void finish_func(int fidx) {
  Buf body = {0};
  int extra = (cur_nvars - cur_nparams - cur_n32 - cur_nv) + tmp_max;
  wasm_u32(&body, (u32)((cur_n32 > 0) + (cur_nv > 0) + (extra > 0))); // local declaration groups
  if (cur_n32 > 0) { wasm_u32(&body, (u32)cur_n32); buf_u8(&body, WASM_I32); }
  if (cur_nv > 0) { wasm_u32(&body, (u32)cur_nv); buf_u8(&body, WASM_V128); }
  if (extra > 0) { wasm_u32(&body, (u32)extra); buf_u8(&body, WASM_I64); }
  buf_put(&body, cur.p, cur.len);
  buf_u8(&body, W_END);
  mod.funcs[fidx - mod.nimports].body = body;
}

static void start_func(int nparams, int nvars) {
  cur = (Buf){0};
  cur_nparams = nparams;
  cur_nvars = nvars;
  cur_n32 = cur_nv = 0;
  tmp_top = 0;
  tmp_max = 0;
  blk_depth = 0;
  nscope = 0;
  loop = NULL;
}

static void gen_body(int fidx, Expr *body, Var **params, int nparams, Type *ret_type, Global *store, int nvars) {
  cur_fn_nvars = nvars;
  resume_target = NULL;
  resume_loc = -1;
  start_func(nparams, nvars);
  for (int i = 0; i < nparams; i++) scope_push(params[i]);
  if (store) {
    int lres = tmp_push();
    gen_adapt(body, true);
    lset(lres);
    scope_pop_to(0);
    u32 addr = (u32)global_addr(store);
    i32_c((int)addr); lget(lres); mem_op(W_I64_STORE, 8);
    i32_c((int)addr); i64_c(1);   mem_op(W_I64_STORE8, 0);
  } else {
    bool val = has_value(ret_type);
    if (val) {
      int lres = tmp_push();
      gen_adapt(body, true);
      lset(lres);
      scope_pop_to(0);
      lget(lres);
    } else {
      gen_adapt(body, false);
      scope_pop_to(0);
    }
  }
  finish_func(fidx);
}

// Emits a child-worker resume entrypoint for ForkSite `fs`: restores all locals 0..f->nvars-1
// from fork_frame_base, sets `resume_loc = 1`, skips expressions before `fs->expr`, yields 0
// at `fs->expr`, and executes the child branch normally.
static void gen_resume(ForkSite *fs) {
  Func *f = fs->fn;
  cur_func = f;
  cur_fn_nvars = f->nvars;
  resume_target = fs->expr;
  start_func(0, f->nvars);
  resume_loc = tmp_push();
  for (int i = 0; i < f->nvars; i++) {
    i32_c((int)(fork_frame_base + 8 * (u64)i));
    mem_op(W_I64_LOAD, 0);
    lset(i);
  }
  i64_c(1);
  lset(resume_loc);
  for (int i = 0; i < f->nparams; i++) scope_push(f->vars[i]);
  bool val = has_value(f->ret);
  if (val) {
    int lres = tmp_push();
    gen_adapt(f->body, true);
    lset(lres);
    scope_pop_to(0);
  } else {
    gen_adapt(f->body, false);
    scope_pop_to(0);
  }
  resume_target = NULL;
  resume_loc = -1;
  cur_func = NULL;
  finish_func(fs->resume_widx);
}

static void gen_drop(Type *t) {
  int fidx = t->drop_label - 1;
  start_func(1, 1); // param 0 = ptr
  int p = 0;
  int free_fn = rt_idx("Rt.free");
  if (t->kind == K_STRING || t->kind == K_BYTES || t->kind == K_ARRAY) {
    bool ptr_elems = t->kind == K_ARRAY && ty_is_ptr(t->elem);
    if (ptr_elems) {
      int li = tmp_push(), lsz = tmp_push(), le = tmp_push();
      i64_c(0); lset(li);
      lget(p); load64_off(8); lset(lsz);
      int d_brk = open_block(WASM_VOID);
      int d_head = open_loop(WASM_VOID);
      lget(li); lget(lsz); op(W_I64_GE_U); br_if_to(d_brk);
      lget(p); lget(li); i64_c(3); op(W_I64_SHL); op(W_I64_ADD); load64_off(24);
      lset(le);
      release_loc(le, t->elem);
      lget(li); i64_c(1); op(W_I64_ADD); lset(li);
      br_to(d_head);
      close_blk();
      close_blk();
    }
    lget(p);
    lget(p); load64_off(16);
    if (t->kind == K_ARRAY) { i64_c(3); op(W_I64_SHL); }
    i64_c(24); op(W_I64_ADD);
    call_fn(free_fn);
  } else {
    int nc = ty_nctors(t);
    int ltag = tmp_push(), lf = tmp_push();
    if (nc > 1) { lget(p); load64_off(8); lset(ltag); }
    int d_done = open_block(WASM_VOID);
    for (int c = 0; c < nc; c++) {
      int nf = ty_ctor_nfields(t, c);
      if (nf == 0) continue;
      if (nc > 1) {
        lget(ltag); i64_c((u64)c); op(W_I64_EQ);
        open_if(WASM_VOID);
      }
      for (int i = 0; i < nf; i++) {
        Type *ft = ty_ctor_field(t, c, i);
        if (!ty_is_ptr(ft)) continue;
        lget(p); load64_off((u32)(16 + 8 * i)); lset(lf);
        release_loc(lf, ft);
      }
      if (freelists && 16 + 8 * nf <= 1024) {
        free_inline_loc(p, (u64)(16 + 8 * nf));
      } else {
        lget(p); i64_c((u64)(16 + 8 * nf)); call_fn(free_fn);
      }
      br_to(d_done);
      if (nc > 1) close_blk();
    }
    close_blk();
  }
  finish_func(fidx);
}

// -------------------------------------------------------- shared subroutines
static void gen_sub_mulhi(int fidx) {
  // (a: i64, b: i64) -> hi64(a * b)
  start_func(2, 2);
  int a = 0, b = 1;
  int a0 = tmp_push(), a1 = tmp_push(), b0 = tmp_push(), b1 = tmp_push();
  int p00 = tmp_push(), p01 = tmp_push(), p10 = tmp_push(), mid = tmp_push();
  lget(a); i64_c(0xFFFFFFFFull); op(W_I64_AND); lset(a0);
  lget(a); i64_c(32); op(W_I64_SHR_U); lset(a1);
  lget(b); i64_c(0xFFFFFFFFull); op(W_I64_AND); lset(b0);
  lget(b); i64_c(32); op(W_I64_SHR_U); lset(b1);
  lget(a0); lget(b0); op(W_I64_MUL); lset(p00);
  lget(a0); lget(b1); op(W_I64_MUL); lset(p01);
  lget(a1); lget(b0); op(W_I64_MUL); lset(p10);
  // mid = (p00 >> 32) + (p01 & 0xFFFFFFFF) + (p10 & 0xFFFFFFFF)
  lget(p00); i64_c(32); op(W_I64_SHR_U);
  lget(p01); i64_c(0xFFFFFFFFull); op(W_I64_AND); op(W_I64_ADD);
  lget(p10); i64_c(0xFFFFFFFFull); op(W_I64_AND); op(W_I64_ADD);
  lset(mid);
  // hi = a1*b1 + (p01 >> 32) + (p10 >> 32) + (mid >> 32)
  lget(a1); lget(b1); op(W_I64_MUL);
  lget(p01); i64_c(32); op(W_I64_SHR_U); op(W_I64_ADD);
  lget(p10); i64_c(32); op(W_I64_SHR_U); op(W_I64_ADD);
  lget(mid); i64_c(32); op(W_I64_SHR_U); op(W_I64_ADD);
  finish_func(fidx);
}

static void gen_sub_copy(int fidx) {
  // (dst, src, n) -> forward copy (keeps rep movsb forward overlap semantics, plus cross-memory copy when has_shm)
  start_func(3, 3);
  int dst = 0, src = 1, n = 2;
  lget(n); op(W_I64_EQZ);
  open_if(WASM_VOID); op(W_RETURN); close_blk();
  if (mod.has_shm) {
    emit_is_shm(dst);
    open_if(WASM_VOID);
    {
      emit_is_shm(src);
      open_if(WASM_VOID);
      emit_shm_addr_i32(dst); emit_shm_addr_i32(src); lget(n); op(W_I32_WRAP_I64);
      buf_u8(&cur, 0xFC); wasm_u32(&cur, 10); buf_u8(&cur, 1); buf_u8(&cur, 1);
      op(W_ELSE);
      emit_shm_addr_i32(dst); lget(src); op(W_I32_WRAP_I64); lget(n); op(W_I32_WRAP_I64);
      buf_u8(&cur, 0xFC); wasm_u32(&cur, 10); buf_u8(&cur, 1); buf_u8(&cur, 0);
      close_blk();
      op(W_RETURN);
    }
    close_blk();
    emit_is_shm(src);
    open_if(WASM_VOID);
    {
      lget(dst); op(W_I32_WRAP_I64); emit_shm_addr_i32(src); lget(n); op(W_I32_WRAP_I64);
      buf_u8(&cur, 0xFC); wasm_u32(&cur, 10); buf_u8(&cur, 0); buf_u8(&cur, 1);
      op(W_RETURN);
    }
    close_blk();
  }
  // If (dst - src) <_u n: dst lies inside [src, src+n), must copy forward byte-by-byte.
  lget(dst); lget(src); op(W_I64_SUB);
  lget(n); op(W_I64_LT_U);
  open_if(WASM_VOID);
  {
    int d_brk = open_block(WASM_VOID);
    int d_head = open_loop(WASM_VOID);
    lget(n); op(W_I64_EQZ); br_if_to(d_brk);
    lget(dst); op(W_I32_WRAP_I64);
    lget(src); load8_off(0);
    mem_op(W_I64_STORE8, 0);
    lget(dst); i64_c(1); op(W_I64_ADD); lset(dst);
    lget(src); i64_c(1); op(W_I64_ADD); lset(src);
    lget(n);   i64_c(1); op(W_I64_SUB); lset(n);
    br_to(d_head);
    close_blk();
    close_blk();
  }
  op(W_ELSE);
  {
    lget(dst); op(W_I32_WRAP_I64);
    lget(src); op(W_I32_WRAP_I64);
    lget(n);   op(W_I32_WRAP_I64);
    buf_u8(&cur, 0xFC); wasm_u32(&cur, 10); buf_u8(&cur, 0); buf_u8(&cur, 0);
  }
  close_blk();
  finish_func(fidx);
}

static void gen_sub_memeq(int fidx) {
  start_func(3, 3);
  int a = 0, b = 1, n = 2;
  if (opt_wasm_simd) { // 32 bytes a step: (a0 ^ b0) | (a1 ^ b1), any lane set
    int d_bv = open_block(WASM_VOID);
    int d_lv = open_loop(WASM_VOID);
    lget(n); i64_c(32); op(W_I64_LT_U); br_if_to(d_bv);
    lget(a); op(W_I32_WRAP_I64); v_load(0); lget(b); op(W_I32_WRAP_I64); v_load(0); simd(SV_XOR);
    lget(a); op(W_I32_WRAP_I64); v_load(16); lget(b); op(W_I32_WRAP_I64); v_load(16); simd(SV_XOR);
    simd(SV_OR); simd(SV_ANY_TRUE);
    open_if(WASM_VOID); i64_c(0); op(W_RETURN); close_blk();
    lget(a); i64_c(32); op(W_I64_ADD); lset(a);
    lget(b); i64_c(32); op(W_I64_ADD); lset(b);
    lget(n); i64_c(32); op(W_I64_SUB); lset(n);
    br_to(d_lv);
    close_blk();
    close_blk();
  }
  // 8-byte loop
  int d_b8 = open_block(WASM_VOID);
  int d_l8 = open_loop(WASM_VOID);
  lget(n); i64_c(8); op(W_I64_LT_U); br_if_to(d_b8);
  lget(a); load64_off(0); lget(b); load64_off(0); op(W_I64_NE);
  open_if(WASM_VOID); i64_c(0); op(W_RETURN); close_blk();
  lget(a); i64_c(8); op(W_I64_ADD); lset(a);
  lget(b); i64_c(8); op(W_I64_ADD); lset(b);
  lget(n); i64_c(8); op(W_I64_SUB); lset(n);
  br_to(d_l8);
  close_blk();
  close_blk();
  // byte loop
  int d_b1 = open_block(WASM_VOID);
  int d_l1 = open_loop(WASM_VOID);
  lget(n); op(W_I64_EQZ); br_if_to(d_b1);
  lget(a); load8_off(0); lget(b); load8_off(0); op(W_I64_NE);
  open_if(WASM_VOID); i64_c(0); op(W_RETURN); close_blk();
  lget(a); i64_c(1); op(W_I64_ADD); lset(a);
  lget(b); i64_c(1); op(W_I64_ADD); lset(b);
  lget(n); i64_c(1); op(W_I64_SUB); lset(n);
  br_to(d_l1);
  close_blk();
  close_blk();
  i64_c(1);
  finish_func(fidx);
}

static void gen_sub_run(int fidx, bool want_zero) {
  start_func(2, 2);
  int p = 0, n = 1;
  int pa = opt_wasm_simd ? kern_typed(1, 0) : 0; // (an i32 local: the address of the 32 bytes)
  int i = tmp_push(), w = tmp_push();
  i64_c(0); lset(i);
  if (opt_wasm_simd) {
    // 32 bytes a step while they are all zero (any lane set: stop) or all nonzero (the unsigned
    // minimum of the two halves has no zero lane); the word and byte loops below find where it ends.
    int d_bv = open_block(WASM_VOID);
    int d_lv = open_loop(WASM_VOID);
    lget(n); lget(i); op(W_I64_SUB); i64_c(32); op(W_I64_LT_U); br_if_to(d_bv);
    lget(p); lget(i); op(W_I64_ADD); op(W_I32_WRAP_I64); ltee(pa); v_load(0);
    lget(pa); v_load(16);
    if (want_zero) { simd(SV_OR); simd(SV_ANY_TRUE); br_if_to(d_bv); }
    else { simd(SV_I8_MIN_U); simd(SV_I8_ALL_TRUE); op(W_I32_EQZ); br_if_to(d_bv); }
    lget(i); i64_c(32); op(W_I64_ADD); lset(i);
    br_to(d_lv);
    close_blk();
    close_blk();
  }
  // 8-byte chunks
  int d_b8 = open_block(WASM_VOID);
  int d_l8 = open_loop(WASM_VOID);
  lget(n); lget(i); op(W_I64_SUB); i64_c(8); op(W_I64_LT_U); br_if_to(d_b8);
  lget(p); lget(i); op(W_I64_ADD); load64_off(0);
  if (want_zero) {
    i64_c(0); op(W_I64_NE); br_if_to(d_b8);
  } else {
    // SWAR has-zero-byte: ((w - 0x0101...) & ~w & 0x8080...) != 0
    ltee(w);
    i64_c(0x0101010101010101ull); op(W_I64_SUB);
    lget(w); i64_c(~0ull); op(W_I64_XOR); op(W_I64_AND);
    i64_c(0x8080808080808080ull); op(W_I64_AND);
    i64_c(0); op(W_I64_NE); br_if_to(d_b8);
  }
  lget(i); i64_c(8); op(W_I64_ADD); lset(i);
  br_to(d_l8);
  close_blk();
  close_blk();
  // byte tail
  int d_b1 = open_block(WASM_VOID);
  int d_l1 = open_loop(WASM_VOID);
  lget(i); lget(n); op(W_I64_GE_U); br_if_to(d_b1);
  lget(p); lget(i); op(W_I64_ADD); load8_off(0);
  if (want_zero) { i64_c(0); op(W_I64_NE); }
  else { op(W_I64_EQZ); }
  br_if_to(d_b1);
  lget(i); i64_c(1); op(W_I64_ADD); lset(i);
  br_to(d_l1);
  close_blk();
  close_blk();
  lget(i);
  finish_func(fidx);
}

// 256 bytes of the runtime page where --kernel sha256=simd keeps a block's W[t] + K[t] (the region of the
// Fp kernels' operands, which no SHA-256 call overlaps)
#define SHA_WK_OFF 0x400u
static void gen_sub_sha256(int fidx) {
  // (state: ptr to 8 u32s, data: ptr to blocks*64 bytes, blocks: count)
  static const u32 K[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2,
  };
  // i32 locals throughout; the big-endian words are i32.load and a byte swap of two rotations.
  // With --simd (or --kernel sha256=simd) the message schedule goes four words at a time in i32x4
  // vectors, a group of four ahead of the rounds that use it, each word stored with its K added into the
  // runtime page, from where the round reads it (the rounds are scalar: each needs the one before).
  // Measured on Apple M5, 16 MiB: V8 432 -> 494 MB/s, JavaScriptCore 176-259 -> 368-442 MB/s.
  // --kernel sha256=scalar keeps the schedule in sixteen i32 locals beside the rounds.
  const char *form = wasm_kernel_form("sha256");
  bool vs = opt_wasm_simd;
  if (form) {
    if (intern(form) == intern("simd")) vs = true;
    else if (intern(form) == intern("scalar")) vs = false;
    else fatal("--kernel sha256=%s: the forms are scalar (the default without --simd) and simd (with it)", form);
    if (vs && !opt_wasm_simd) fatal("--kernel sha256=simd needs --simd");
  }
  start_func(3, 3);
  int st = 0, data = 1, blocks = 2;
  int base = kern_typed(8 + 8 + 16 + 2, vs ? 7 : 0);
  int h[8], v[8], w[16], t1, t2;
  for (int i = 0; i < 8; i++) h[i] = base++;
  for (int i = 0; i < 8; i++) v[i] = base++;
  for (int i = 0; i < 16; i++) w[i] = base++;
  t1 = base++; t2 = base++;
  int X[4], VS = base + 4, VLO = base + 5, VT = base + 6;
  for (int i = 0; i < 4; i++) X[i] = base + i;
  const u32 WK = (u32)(page_base + SHA_WK_OFF);
  enum { SV_I32X4_SHL = 0xAB, SV_I32X4_SHR_U = 0xAD, SV_I32X4_ADD = 0xAE };
#define SHA_SIG(x, r1, r2, sh) do { \
    lget(x); i32_c(r1); simd(SV_I32X4_SHR_U); lget(x); i32_c(32 - (r1)); simd(SV_I32X4_SHL); simd(SV_OR); \
    lget(x); i32_c(r2); simd(SV_I32X4_SHR_U); lget(x); i32_c(32 - (r2)); simd(SV_I32X4_SHL); simd(SV_OR); simd(SV_XOR); \
    lget(x); i32_c(sh); simd(SV_I32X4_SHR_U); simd(SV_XOR); } while (0)
#define SHA_STORE_WK(x, t) do { i32_c(0); lget(x); v_const2((u64)K[t] | (u64)K[(t) + 1] << 32, (u64)K[(t) + 2] | (u64)K[(t) + 3] << 32); \
    simd(SV_I32X4_ADD); v_store(WK + 4u * (u32)(t)); } while (0)
  for (int i = 0; i < 8; i++) { lget(st); op(W_I32_WRAP_I64); mem_op(W_I32_LOAD, (u32)(4 * i)); lset(h[i]); }
  int d_brk = open_block(WASM_VOID);
  int d_lp = open_loop(WASM_VOID);
  lget(blocks); op(W_I64_EQZ); br_if_to(d_brk);
  for (int i = 0; i < 8; i++) { lget(h[i]); lset(v[i]); }
  if (vs) {
    static const u8 BSWAP[16] = {3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12};
    for (int i = 0; i < 4; i++) {
      lget(data); op(W_I32_WRAP_I64); v_load(16u * (u32)i); ltee(X[i]); lget(X[i]); v_shuffle(BSWAP); lset(X[i]);
      SHA_STORE_WK(X[i], 4 * i);
    }
  } else
  for (int i = 0; i < 16; i++) {
    lget(data); op(W_I32_WRAP_I64); mem_op(W_I32_LOAD, (u32)(4 * i)); lset(t1);
    lget(t1); i32_c(8); op(W_I32_ROTL); i32_c(0x00FF00FF); op(W_I32_AND);
    lget(t1); i32_c(8); op(W_I32_ROTR); i32_c((int)0xFF00FF00u); op(W_I32_AND);
    op(W_I32_OR); lset(w[i]);
  }
  for (int r = 0; r < 64; r++) {
    int wi = r & 15;
    if (vs && (r & 3) == 0 && r <= 44) {
      // W[t..t+3], t = r + 16, from X = W[t-16..t-1] (X[g] holding W[t-16+4g..]); X[0] then takes them
      static const u8 W1234[16] = {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19};
      static const u8 W23[16] = {8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15};
      static const u8 W0001[16] = {0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7};
      static const u8 W0167[16] = {0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28, 29, 30, 31};
      int g = (r / 4) & 3; // the group of W[t-16..t-13]
      int x0 = X[g], x1 = X[(g + 1) & 3], x2 = X[(g + 2) & 3], x3 = X[(g + 3) & 3];
      lget(x0); lget(x1); v_shuffle(W1234); lset(VT);                      // W[t-15..t-12]
      lget(x0); SHA_SIG(VT, 7, 18, 3); simd(SV_I32X4_ADD);
      lget(x2); lget(x3); v_shuffle(W1234); simd(SV_I32X4_ADD); lset(VS);   // + W[t-7..t-4]
      lget(x3); lget(x3); v_shuffle(W23); lset(VT);                        // W[t-2], W[t-1]
      SHA_SIG(VT, 17, 19, 10); lset(VLO);
      lget(VS); lget(VLO); simd(SV_I32X4_ADD); ltee(VT); lget(VT); v_shuffle(W0001); lset(VT); // W[t], W[t+1] in lanes 2, 3
      SHA_SIG(VT, 17, 19, 10); lset(VT);
      lget(VLO); lget(VT); v_shuffle(W0167); lget(VS); simd(SV_I32X4_ADD); lset(x0);
      SHA_STORE_WK(x0, r + 16);
    }
    if (!vs && r >= 16) {
      int w15 = w[(r - 15) & 15], w2 = w[(r - 2) & 15], w7 = w[(r - 7) & 15];
      lget(w15); i32_c(7);  op(W_I32_ROTR);
      lget(w15); i32_c(18); op(W_I32_ROTR); op(W_I32_XOR);
      lget(w15); i32_c(3);  op(W_I32_SHR_U); op(W_I32_XOR);
      lget(w2); i32_c(17); op(W_I32_ROTR);
      lget(w2); i32_c(19); op(W_I32_ROTR); op(W_I32_XOR);
      lget(w2); i32_c(10); op(W_I32_SHR_U); op(W_I32_XOR);
      op(W_I32_ADD);
      lget(w[wi]); op(W_I32_ADD);
      lget(w7); op(W_I32_ADD);
      lset(w[wi]);
    }
    int a = v[(64 - r) & 7], b = v[(65 - r) & 7], c = v[(66 - r) & 7], d = v[(67 - r) & 7];
    int e = v[(68 - r) & 7], f = v[(69 - r) & 7], g = v[(70 - r) & 7], hh = v[(71 - r) & 7];
    // t1 = hh + S1(e) + Ch(e,f,g) + K[r] + w, Ch = g ^ (e & (f ^ g))
    lget(e); i32_c(6);  op(W_I32_ROTR);
    lget(e); i32_c(11); op(W_I32_ROTR); op(W_I32_XOR);
    lget(e); i32_c(25); op(W_I32_ROTR); op(W_I32_XOR);
    lget(g); lget(e); lget(f); lget(g); op(W_I32_XOR); op(W_I32_AND); op(W_I32_XOR);
    op(W_I32_ADD);
    lget(hh); op(W_I32_ADD);
    if (vs) { i32_c(0); mem_op(W_I32_LOAD, WK + 4u * (u32)r); op(W_I32_ADD); }
    else { i32_c((int)K[r]); op(W_I32_ADD); lget(w[wi]); op(W_I32_ADD); }
    lset(t1);
    // t2 = S0(a) + Maj(a,b,c), Maj = (a & (b | c)) | (b & c)
    lget(a); i32_c(2);  op(W_I32_ROTR);
    lget(a); i32_c(13); op(W_I32_ROTR); op(W_I32_XOR);
    lget(a); i32_c(22); op(W_I32_ROTR); op(W_I32_XOR);
    lget(a); lget(b); lget(c); op(W_I32_OR); op(W_I32_AND);
    lget(b); lget(c); op(W_I32_AND); op(W_I32_OR);
    op(W_I32_ADD);
    lset(t2);
    lget(d); lget(t1); op(W_I32_ADD); lset(d);
    lget(t1); lget(t2); op(W_I32_ADD); lset(hh);
  }
  for (int i = 0; i < 8; i++) { lget(h[i]); lget(v[i]); op(W_I32_ADD); lset(h[i]); }
  lget(data); i64_c(64); op(W_I64_ADD); lset(data);
  lget(blocks); i64_c(1); op(W_I64_SUB); lset(blocks);
  br_to(d_lp);
  close_blk();
  close_blk();
  for (int i = 0; i < 8; i++) { lget(st); op(W_I32_WRAP_I64); lget(h[i]); mem_op(W_I32_STORE, (u32)(4 * i)); }
#undef SHA_SIG
#undef SHA_STORE_WK
  finish_func(fidx);
}

// ------------------------------------------------------------- CRC-32C (Crc32c.updateSliceSoft)
// (crc, pd: the bytes, size: their count, off, len) -> the reflected CRC-32C (polynomial 0x82F63B78,
// no inversion) of pd[off, min(off + len, size)), eight bytes a step through eight tables of 256 words
// ("slicing by 8"), the rest a byte at a time through the first. WebAssembly has no CRC instruction and
// SIMD128 no carry-less product, so this is scalar in both builds. (An off + len past 2^64 reads to the
// end, as native Lean's Nat does; the Lean definition compiled for wasm32 would stop with an overflow.)
static void gen_sub_crc32c(int fidx) {
  static u32 T[8][256];
  for (u32 i = 0; i < 256; i++) {
    u32 c = i;
    for (int k = 0; k < 8; k++) c = (c & 1) ? (c >> 1) ^ 0x82F63B78u : c >> 1;
    T[0][i] = c;
  }
  for (int t = 1; t < 8; t++)
    for (int i = 0; i < 256; i++) T[t][i] = (T[t - 1][i] >> 8) ^ T[0][T[t - 1][i] & 0xFF];
  u32 tab = (u32)static_blob((const u8 *)T, sizeof T);
  start_func(5, 5);
  int crc = 0, pd = 1, size = 2, off = 3, len = 4;
  int base = kern_typed(4, 0);
  int c = base, p = base + 1, end = base + 2, lo = base + 3;
  lget(off); lget(size); op(W_I64_GE_U);
  open_if(WASM_VOID); lget(crc); op(W_RETURN); close_blk();
  // n = min(len, size - off)
  lget(pd); lget(off); op(W_I64_ADD); op(W_I32_WRAP_I64); lset(p);
  lget(p);
  lget(len); lget(size); lget(off); op(W_I64_SUB); lget(len); lget(size); lget(off); op(W_I64_SUB); op(W_I64_LT_U);
  op(W_SELECT); op(W_I32_WRAP_I64); op(W_I32_ADD); lset(end);
  lget(crc); op(W_I32_WRAP_I64); lset(c);
  // T[k][x] for the byte x on the stack (an i32): i32.load at tab + 1024 k + 4 x
#define CRC_T(k) do { i32_c(2); op(W_I32_SHL); mem_op(W_I32_LOAD, tab + 1024u * (u32)(k)); } while (0)
  int d_b8 = open_block(WASM_VOID);
  int d_l8 = open_loop(WASM_VOID);
  lget(end); lget(p); op(W_I32_SUB); i32_c(8); op(W_I32_LT_U); br_if_to(d_b8);
  lget(p); mem_op(W_I32_LOAD, 0); lget(c); op(W_I32_XOR); lset(lo);
  lget(lo); i32_c(0xFF); op(W_I32_AND); CRC_T(7);
  lget(lo); i32_c(8); op(W_I32_SHR_U); i32_c(0xFF); op(W_I32_AND); CRC_T(6); op(W_I32_XOR);
  lget(lo); i32_c(16); op(W_I32_SHR_U); i32_c(0xFF); op(W_I32_AND); CRC_T(5); op(W_I32_XOR);
  lget(lo); i32_c(24); op(W_I32_SHR_U); CRC_T(4); op(W_I32_XOR);
  lget(p); mem_op(W_I32_LOAD, 4); lset(lo);
  lget(lo); i32_c(0xFF); op(W_I32_AND); CRC_T(3); op(W_I32_XOR);
  lget(lo); i32_c(8); op(W_I32_SHR_U); i32_c(0xFF); op(W_I32_AND); CRC_T(2); op(W_I32_XOR);
  lget(lo); i32_c(16); op(W_I32_SHR_U); i32_c(0xFF); op(W_I32_AND); CRC_T(1); op(W_I32_XOR);
  lget(lo); i32_c(24); op(W_I32_SHR_U); CRC_T(0); op(W_I32_XOR);
  lset(c);
  lget(p); i32_c(8); op(W_I32_ADD); lset(p);
  br_to(d_l8);
  close_blk();
  close_blk();
  int d_b1 = open_block(WASM_VOID);
  int d_l1 = open_loop(WASM_VOID);
  lget(p); lget(end); op(W_I32_GE_U); br_if_to(d_b1);
  lget(c); lget(p); mem_op(W_I32_LOAD8_U, 0); op(W_I32_XOR); i32_c(0xFF); op(W_I32_AND); CRC_T(0);
  lget(c); i32_c(8); op(W_I32_SHR_U); op(W_I32_XOR); lset(c);
  lget(p); i32_c(1); op(W_I32_ADD); lset(p);
  br_to(d_l1);
  close_blk();
  close_blk();
#undef CRC_T
  lget(c); op(W_I64_EXTEND_I32_U);
  finish_func(fidx);
}

// ------------------------------------------------------------- BLAKE2b (Blake2b.absorbPortable)
static const u64 B2_IV[8] = {0x6A09E667F3BCC908ull, 0xBB67AE8584CAA73Bull, 0x3C6EF372FE94F82Bull,
                             0xA54FF53A5F1D36F1ull, 0x510E527FADE682D1ull, 0x9B05688C2B3E6C1Full,
                             0x1F83D9ABFB41BD6Bull, 0x5BE0CD19137E2179ull};
static const u8 B2_SIGMA[10][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
    {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
    {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
    {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
    {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0},
};
// 128 bytes of the runtime page (past the allocator's free lists, which end below Rt.page 0x400) where the
// kernel pads a last, partial block with zeros.
#define B2_PAD_OFF 0xF00u

// The forms of the BLAKE2b kernel (--kernel blake2b=FORM), kept so that the measurements in docs/WASM.md
// can be repeated. Each reads a message word from the block where it is used and adds it before the late
// operand ((a + m) + b, so one add is off the path that carries b from the previous step), except
// "locals" and "mem-plain".
//   loop4 (the default)  the twelve rounds as three turns of a loop over four, each message word's offset
//                        read from a table: as fast as any form in V8 within 10%, and the only kind that
//                        JavaScriptCore (Safari) runs well (it ran "mem" at 0.66x the Lean code)
//   loop1 .. loop12      the same with 1, 2, 3, 6 or 12 rounds a turn
//   mem                  the twelve rounds written out, the offsets constants (V8's fastest)
//   mem-fence            "mem" with a store into the page before each round (so that an engine cannot keep
//                        all sixteen message words in registers); JavaScriptCore still ran it slower than loop4
//   mem-rotxor           "mem" with rotr(x) ^ rotr(y) for rotr(x ^ y)
//   mem-plain            "mem" adding (a + b) + m
//   locals               the sixteen message words in locals (26 + 16 live words, which JavaScriptCore spills)
//   simd                 (--simd only) G on all four columns at once, two i64x2 vectors a row, the rotations
//                        by 32, 24 and 16 bits one i8x16.shuffle each, by 63 an add and a shift, the rows
//                        turned between column and diagonal steps by i8x16.shuffle, each message pair
//                        v128.load64_splat + v128.load64_lane
typedef struct { bool msg_mem, reassoc, rotxor; int loop; bool fence, simd; } B2Form; // loop: rounds per iteration, 0: none
static B2Form b2_form(void) {
  const char *f = wasm_kernel_form("blake2b");
  B2Form r = {true, true, false, 4, false, false};
  if (!f) return r;
  if ((intern(f) == intern("simd"))) {
    if (!opt_wasm_simd) fatal("--kernel blake2b=simd needs --simd");
    return (B2Form){true, true, false, 0, false, true};
  }
  if ((intern(f) == intern("mem"))) return (B2Form){true, true, false, 0, false};
  if ((intern(f) == intern("locals"))) return (B2Form){false, false, false, 0, false};
  if ((intern(f) == intern("mem-plain"))) return (B2Form){true, false, false, 0, false};
  if ((intern(f) == intern("mem-rotxor"))) return (B2Form){true, true, true, 0, false};
  if ((intern(f) == intern("mem-fence"))) return (B2Form){true, true, false, 0, true};
  for (int u = 1; u <= 12; u++)
    if (12 % u == 0 && intern(f) == intern(fmt("loop%d", u))) return (B2Form){true, true, false, u, false};
  fatal("--kernel blake2b=%s: the forms are loop1, loop2, loop3, loop4, loop6, loop12, mem, mem-fence, mem-rotxor, mem-plain, locals, simd", f);
  return r;
}

// One compression of the block at `blk` (an i64 local holding its address) into h[0..7], scalar: the
// sixteen working words are locals, the rotations i64.rotr.
static void b2_compress_scalar(B2Form F, int blk, int t, int lastmask, const int *h, const int *v, const int *m) {
  static const int GA[8] = {0, 1, 2, 3, 0, 1, 2, 3}, GB[8] = {4, 5, 6, 7, 5, 6, 7, 4};
  static const int GC[8] = {8, 9, 10, 11, 10, 11, 8, 9}, GD[8] = {12, 13, 14, 15, 15, 12, 13, 14};
  if (!F.msg_mem)
    for (int i = 0; i < 16; i++) { lget(blk); load64_off((u32)(8 * i)); lset(m[i]); }
  for (int i = 0; i < 8; i++) { lget(h[i]); lset(v[i]); }
  for (int i = 0; i < 4; i++) { i64_c(B2_IV[i]); lset(v[8 + i]); }
  i64_c(B2_IV[4]); lget(t); op(W_I64_XOR); lset(v[12]);
  i64_c(B2_IV[5]); lset(v[13]);
  i64_c(B2_IV[6]); lget(lastmask); op(W_I64_XOR); lset(v[14]);
  i64_c(B2_IV[7]); lset(v[15]);
#define B2_MSG(k) do { if (F.loop) { lget(blk); lget(tab); load8_off((u32)(toff + (k))); op(W_I64_ADD); load64_off(0); } \
                         else if (F.msg_mem) { lget(blk); load64_off((u32)(8 * (k))); } else lget(m[k]); } while (0)
#define B2_XR(p, q, n) do { if (F.rotxor) { lget(p); i64_c(n); op(W_I64_ROTR); lget(q); i64_c(n); op(W_I64_ROTR); op(W_I64_XOR); } \
                            else { lget(p); lget(q); op(W_I64_XOR); i64_c(n); op(W_I64_ROTR); } lset(p); } while (0)
  int d_rounds = -1, tab = -1;
  u64 tab_addr = 0;
  static const u8 ident[16] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
  if (F.loop) {
    // the twelve rounds as one loop over a table of their message words' byte offsets
    u8 offs[12 * 16];
    for (int r = 0; r < 12; r++) for (int k = 0; k < 16; k++) offs[16 * r + k] = (u8)(8 * B2_SIGMA[r % 10][k]);
    tab = tmp_push();
    tab_addr = static_blob(offs, sizeof offs);
    i64_c(tab_addr); lset(tab);
    d_rounds = open_loop(WASM_VOID);
  }
  for (int r = 0; r < (F.loop ? F.loop : 12); r++) {
    const u8 *s = F.loop ? ident + 0 : B2_SIGMA[r % 10];
    // mem-fence: a store into the page before each round, which an engine cannot tell from a store into
    // the block, so it reads the round's message words again rather than keeping all sixteen in registers
    if (F.fence) { i32_c(0); i64_c((u64)r); mem_op(W_I64_STORE, (u32)(page_base + B2_PAD_OFF + 128)); }
    int toff = 16 * r;
    for (int g = 0; g < 8; g++) {
      int a = v[GA[g]], b = v[GB[g]], c = v[GC[g]], d = v[GD[g]];
      int x = s[2 * g], y = s[2 * g + 1];
      if (F.reassoc) { lget(a); B2_MSG(x); op(W_I64_ADD); lget(b); op(W_I64_ADD); lset(a); }
      else { lget(a); lget(b); op(W_I64_ADD); B2_MSG(x); op(W_I64_ADD); lset(a); }
      B2_XR(d, a, 32);
      lget(c); lget(d); op(W_I64_ADD); lset(c);
      B2_XR(b, c, 24);
      if (F.reassoc) { lget(a); B2_MSG(y); op(W_I64_ADD); lget(b); op(W_I64_ADD); lset(a); }
      else { lget(a); lget(b); op(W_I64_ADD); B2_MSG(y); op(W_I64_ADD); lset(a); }
      B2_XR(d, a, 16);
      lget(c); lget(d); op(W_I64_ADD); lset(c);
      B2_XR(b, c, 63);
    }
  }
  if (F.loop) {
    lget(tab); i64_c(16 * (u64)F.loop); op(W_I64_ADD); ltee(tab);
    i64_c(tab_addr + 12 * 16); op(W_I64_LT_U);
    br_if_to(d_rounds);
    close_blk();
  }
#undef B2_MSG
#undef B2_XR
  for (int i = 0; i < 8; i++) {
    lget(h[i]); lget(v[i]); op(W_I64_XOR); lget(v[i + 8]); op(W_I64_XOR); lset(h[i]);
  }
}

// One compression in SIMD128 (--kernel blake2b=simd): the state H[0..3] and the rows R[0..7] are v128
// locals, row k's columns 0,1 in R[2k] and 2,3 in R[2k+1].
enum { SV_I64X2_REPLACE = 0x1E };
static void b2_compress_simd(int blk, int t, int lastmask, const int *H, const int *R) {
  static const u8 ROT32[16] = {4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11};
  static const u8 ROT24[16] = {3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10};
  static const u8 ROT16[16] = {2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9};
  static const u8 HILO[16] = {8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23}; // (x.1, y.0)
  for (int i = 0; i < 4; i++) { lget(H[i]); lset(R[i]); }
  v_const2(B2_IV[0], B2_IV[1]); lset(R[4]);
  v_const2(B2_IV[2], B2_IV[3]); lset(R[5]);
  v_const2(B2_IV[4], B2_IV[5]); i64_c(B2_IV[4]); lget(t); op(W_I64_XOR); simd(SV_I64X2_REPLACE); buf_u8(&cur, 0); lset(R[6]);
  v_const2(B2_IV[6], B2_IV[7]); i64_c(B2_IV[6]); lget(lastmask); op(W_I64_XOR); simd(SV_I64X2_REPLACE); buf_u8(&cur, 0); lset(R[7]);
  // a pair of message words: the low lane m[x], the high one m[y]
#define B2V_MSG(x, y) do { lget(blk); op(W_I32_WRAP_I64); lget(blk); op(W_I32_WRAP_I64); v_load64_splat(8u * (u32)(x)); \
                           v_load64_lane(8u * (u32)(y), 1); } while (0)
#define B2V_ROT(dst, a, tab) do { lget(dst); lget(a); simd(SV_XOR); ltee(dst); lget(dst); v_shuffle(tab); lset(dst); } while (0)
  for (int r = 0; r < 12; r++) {
    const u8 *s = B2_SIGMA[r % 10];
    for (int half = 0; half < 2; half++) {
      // a, b, c, d: the rows' vectors for columns (0,1) and (2,3), in the column order of this step
      int a0 = R[0], a1 = R[1], b0 = R[2], b1 = R[3], c0 = R[4], c1 = R[5], d0 = R[6], d1 = R[7];
      const u8 *ms = s + 8 * half;
      for (int pass = 0; pass < 2; pass++) { // the two halves of G: rotations 32, 24, then 16, 63
        for (int v = 0; v < 2; v++) {
          int a = v ? a1 : a0, b = v ? b1 : b0;
          lget(a); B2V_MSG(ms[4 * v + pass], ms[4 * v + 2 + pass]); simd(SV_I64X2_ADD); lget(b); simd(SV_I64X2_ADD); lset(a);
        }
        for (int v = 0; v < 2; v++) { int a = v ? a1 : a0, d = v ? d1 : d0; B2V_ROT(d, a, pass ? ROT16 : ROT32); }
        for (int v = 0; v < 2; v++) { int c = v ? c1 : c0, d = v ? d1 : d0; lget(c); lget(d); simd(SV_I64X2_ADD); lset(c); }
        for (int v = 0; v < 2; v++) {
          int b = v ? b1 : b0, c = v ? c1 : c0;
          if (!pass) B2V_ROT(b, c, ROT24);
          else { // rotr 63: (x + x) ^ (x >> 63)
            lget(b); lget(c); simd(SV_XOR); ltee(b); lget(b); simd(SV_I64X2_ADD); lget(b); i32_c(63); simd(SV_I64X2_SHR_U);
            simd(SV_XOR); lset(b);
          }
        }
      }
      // turn the rows: diagonalize after the column step, back after the diagonal one. Row b by one
      // column left, row c by two (a swap of its vectors), row d by three (one right).
      int bl = half; // 0: (b0,b1),(b2,b3) -> (b1,b2),(b3,b0) and d likewise; 1: back
      {
        int x = R[2], y = R[3];
        int tx = R[8]; // a spare vector
        if (!bl) { lget(x); lget(y); v_shuffle(HILO); lset(tx); lget(y); lget(x); v_shuffle(HILO); lset(R[3]); lget(tx); lset(R[2]); }
        else     { lget(y); lget(x); v_shuffle(HILO); lset(tx); lget(x); lget(y); v_shuffle(HILO); lset(R[3]); lget(tx); lset(R[2]); }
      }
      { lget(R[4]); lget(R[5]); lset(R[4]); lset(R[5]); }
      {
        int x = R[6], y = R[7], tx = R[8];
        if (!bl) { lget(y); lget(x); v_shuffle(HILO); lset(tx); lget(x); lget(y); v_shuffle(HILO); lset(R[7]); lget(tx); lset(R[6]); }
        else     { lget(x); lget(y); v_shuffle(HILO); lset(tx); lget(y); lget(x); v_shuffle(HILO); lset(R[7]); lget(tx); lset(R[6]); }
      }
    }
  }
#undef B2V_MSG
#undef B2V_ROT
  for (int i = 0; i < 4; i++) { lget(H[i]); lget(R[i]); simd(SV_XOR); lget(R[i + 4]); simd(SV_XOR); lset(H[i]); }
}

// (ps: the state's eight words, pd: the data's bytes, n: their count, before: bytes hashed before,
// pout: eight words) -> Blake2b.absorbPortable: every block but the last as it lies, the last one
// (counted as `before + n` and marked final) padded with zeros in the runtime page unless it is whole.
static void gen_sub_blake2b(int fidx) {
  // (The two-lane SIMD128 form, --kernel blake2b=simd, ran 16 MiB at 701 MB/s in V8 against loop4's
  // 1080 and at 472 against 1373 in JavaScriptCore on Apple M5: a 64-bit lane has no rotate in SIMD128,
  // so each rotation is a shuffle or two shifts, and the scalar code has six integer pipes.)
  start_func(5, 5);
  int ps = 0, pd = 1, n = 2, before = 3, pout = 4;
  B2Form F = b2_form();
  int H[4], R[9];
  if (F.simd) {
    int vb = kern_typed(0, 13);
    for (int i = 0; i < 4; i++) H[i] = vb + i;
    for (int i = 0; i < 9; i++) R[i] = vb + 4 + i;
  }
  int t = tmp_push(), lastmask = tmp_push(), blk = tmp_push(), rem = tmp_push();
  int h[8], v[16], m[16];
  for (int i = 0; i < 8; i++) h[i] = F.simd ? -1 : tmp_push();
  for (int i = 0; i < 16; i++) v[i] = F.simd ? -1 : tmp_push();
  for (int i = 0; i < 16; i++) m[i] = F.msg_mem ? -1 : tmp_push();
  if (F.simd) for (int i = 0; i < 4; i++) { lget(ps); op(W_I32_WRAP_I64); v_load(16u * (u32)i); lset(H[i]); }
  else for (int i = 0; i < 8; i++) { lget(ps); load64_off((u32)(8 * i)); lset(h[i]); }
  lget(before); lset(t);
  lget(n); lset(rem);
  int d_brk = open_block(WASM_VOID);
  int d_lp = open_loop(WASM_VOID);
  lget(rem); i64_c(128); op(W_I64_GT_U);
  open_if(WASM_VOID);
  {
    lget(pd); lset(blk);
    lget(t); i64_c(128); op(W_I64_ADD); lset(t);
    i64_c(0); lset(lastmask);
  }
  op(W_ELSE);
  {
    lget(t); lget(rem); op(W_I64_ADD); lset(t);
    i64_c(~0ull); lset(lastmask);
    lget(pd); lset(blk);
    lget(rem); i64_c(128); op(W_I64_NE);
    open_if(WASM_VOID);
    {
      u32 pad = (u32)(page_base + B2_PAD_OFF);
      i32_c((int)pad); i32_c(0); i32_c(128);
      buf_u8(&cur, 0xFC); wasm_u32(&cur, 11); buf_u8(&cur, 0); // memory.fill
      i32_c((int)pad); lget(pd); op(W_I32_WRAP_I64); lget(rem); op(W_I32_WRAP_I64);
      buf_u8(&cur, 0xFC); wasm_u32(&cur, 10); buf_u8(&cur, 0); buf_u8(&cur, 0); // memory.copy
      i64_c(pad); lset(blk);
    }
    close_blk();
  }
  close_blk();
  if (F.simd) b2_compress_simd(blk, t, lastmask, H, R);
  else b2_compress_scalar(F, blk, t, lastmask, h, v, m);
  lget(lastmask); i64_c(0); op(W_I64_NE); br_if_to(d_brk);
  lget(pd); i64_c(128); op(W_I64_ADD); lset(pd);
  lget(rem); i64_c(128); op(W_I64_SUB); lset(rem);
  br_to(d_lp);
  close_blk();
  close_blk();
  if (F.simd) for (int i = 0; i < 4; i++) { lget(pout); op(W_I32_WRAP_I64); lget(H[i]); v_store(16u * (u32)i); }
  else for (int i = 0; i < 8; i++) { lget(pout); op(W_I32_WRAP_I64); lget(h[i]); mem_op(W_I64_STORE, (u32)(8 * i)); }
  finish_func(fidx);
}

// BLS12-381 Fp prime p (six 64-bit words, twelve 32-bit limbs)
static const u64 BLS_P[6] = {
  0xB9FEFFFFFFFFAAABull, 0x1EABFFFEB153FFFFull, 0x6730D2A0F6B0F624ull,
  0x64774B84F38512BFull, 0x4B1BA7B6434BACD7ull, 0x1A0111EA397FE69Aull
};

// 12-limb 32-bit CIOS Montgomery multiplication modulo BLS12-381's p (R = 2^384).
// Two 32-bit half-rounds per 64-bit word of b, dropping the top overflow word at each
// 64-bit boundary so it matches Fast.Ref.mulMont381 bit-for-bit on ALL 384-bit inputs.
// Since the 30-bit kernel below this is only the path for inputs whose top word is not below p's
// (unreduced numbers, which Fp never holds: Ref's answer there is not the field product).
static void gen_sub_mont381_any(int fidx) {
  static const u32 P32[12] = {
    0xFFFFAAABu, 0xB9FEFFFFu, 0xB153FFFFu, 0x1EABFFFEu,
    0xF6B0F624u, 0x6730D2A0u, 0xF38512BFu, 0x64774B84u,
    0x434BACD7u, 0x4B1BA7B6u, 0x397FE69Au, 0x1A0111EAu,
  };
  start_func(3, 3);
  int pa = 0, pb = 1, pout = 2;
  int a[12], t[13], bi, m, c, s, u[6], borrow;
  for (int i = 0; i < 12; i++) a[i] = tmp_push();
  for (int i = 0; i < 13; i++) t[i] = tmp_push();
  bi = tmp_push(); m = tmp_push(); c = tmp_push(); s = tmp_push();
  for (int i = 0; i < 6; i++) u[i] = tmp_push();
  borrow = tmp_push();

  // Load 12 32-bit limbs of a
  for (int i = 0; i < 12; i++) { lget(pa); load32_off((u32)(4 * i)); lset(a[i]); }
  for (int i = 0; i < 13; i++) { i64_c(0); lset(t[i]); }

  for (int r = 0; r < 12; r++) {
    lget(pb); load32_off((u32)(4 * r)); lset(bi);
    // t += a * bi
    i64_c(0); lset(c);
    for (int j = 0; j < 12; j++) {
      lget(t[j]);
      lget(a[j]); lget(bi); op(W_I64_MUL); op(W_I64_ADD);
      lget(c); op(W_I64_ADD);
      ltee(s);
      i64_c(0xFFFFFFFFull); op(W_I64_AND); lset(t[j]);
      lget(s); i64_c(32); op(W_I64_SHR_U); lset(c);
    }
    // t[12] += c (at r even, t[12] started at 0; at r odd, t[12] can be up to 1 from r-1)
    lget(t[12]); lget(c); op(W_I64_ADD); lset(t[12]);

    // m = (t[0] * 0xFFFCFFFD) & 0xFFFFFFFF
    lget(t[0]); i64_c(0xFFFCFFFDull); op(W_I64_MUL);
    i64_c(0xFFFFFFFFull); op(W_I64_AND); lset(m);

    // c = (t[0] + m * P32[0]) >> 32
    lget(t[0]);
    lget(m); i64_c(P32[0]); op(W_I64_MUL); op(W_I64_ADD);
    i64_c(32); op(W_I64_SHR_U); lset(c);

    // for j = 1..11: sum = t[j] + m * P32[j] + c; t[j-1] = sum & 0xFFFFFFFF; c = sum >> 32
    for (int j = 1; j < 12; j++) {
      lget(t[j]);
      lget(m); i64_c(P32[j]); op(W_I64_MUL); op(W_I64_ADD);
      lget(c); op(W_I64_ADD);
      ltee(s);
      i64_c(0xFFFFFFFFull); op(W_I64_AND); lset(t[j - 1]);
      lget(s); i64_c(32); op(W_I64_SHR_U); lset(c);
    }
    // sum = t[12] + c; t[11] = sum & 0xFFFFFFFF; t[12] = (r odd ? 0 : sum >> 32)
    lget(t[12]); lget(c); op(W_I64_ADD); ltee(s);
    i64_c(0xFFFFFFFFull); op(W_I64_AND); lset(t[11]);
    if (r & 1) {
      i64_c(0); lset(t[12]);
    } else {
      lget(s); i64_c(32); op(W_I64_SHR_U); lset(t[12]);
    }
  }

  // Recombine twelve 32-bit limbs into six 64-bit words in t[0..5]
  for (int i = 0; i < 6; i++) {
    lget(t[2 * i]);
    lget(t[2 * i + 1]); i64_c(32); op(W_I64_SHL);
    op(W_I64_OR);
    lset(t[i]);
  }
  // Conditional subtraction of p: u = t - p; if borrow == 0 store u else store t
  i64_c(0); lset(borrow);
  for (int i = 0; i < 6; i++) {
    // e = t[i] - P[i]; d = e - borrow; borrow = (t[i] < P[i]) | (e < borrow)
    lget(t[i]); i64_c(BLS_P[i]); op(W_I64_SUB); ltee(s);
    lget(borrow); op(W_I64_SUB); lset(u[i]);
    lget(t[i]); i64_c(BLS_P[i]); op(W_I64_LT_U);
    lget(s); lget(borrow); op(W_I64_LT_U);
    op(W_I32_OR); op(W_I64_EXTEND_I32_U); lset(borrow);
  }
  lget(borrow); op(W_I64_EQZ);
  open_if(WASM_VOID);
  for (int i = 0; i < 6; i++) { lget(pout); op(W_I32_WRAP_I64); lget(u[i]); mem_op(W_I64_STORE, (u32)(8 * i)); }
  op(W_ELSE);
  for (int i = 0; i < 6; i++) { lget(pout); op(W_I32_WRAP_I64); lget(t[i]); mem_op(W_I64_STORE, (u32)(8 * i)); }
  close_blk();
  finish_func(fidx);
}

// -p^-1 mod 2^bits (bits <= 64), and bits [L*i, L*i + L) of p.
// Column bounds of the 30-bit-limb products, followed while their code is emitted: each column's bound
// grows by every product added to it (the largest its operands can be) and every carry, and shrinks to
// 2^30 - 1 when it is masked; generation stops if any could reach 2^64. So a kernel whose carries come
// too late (or whose operands may be larger than its callers give it) is not built at all.
typedef unsigned __int128 u128;
typedef struct { u128 b[32]; const char *what; } ColB;
static void cb_reset(ColB *C, const char *what) { memset(C, 0, sizeof *C); C->what = what; }
static void cb_check(ColB *C, int c) {
  if (C->b[c] >> 64) fatal("wasm: internal: %s: column %d can reach 2^64", C->what, c);
}
static void cb_prod(ColB *C, int c, u64 x, u64 y) { C->b[c] += (u128)x * y; cb_check(C, c); }
static void cb_carry(ColB *C, int to, int from) { C->b[to] += C->b[from] >> 30; cb_check(C, to); }
static void cb_mask(ColB *C, int c) { if (C->b[c] > (1ull << 30) - 1) C->b[c] = (1ull << 30) - 1; }
static u64 bls_pinv(int bits) {
  u64 x = 1;
  for (int i = 0; i < 7; i++) x *= 2 - BLS_P[0] * x; // Newton: x = p^-1 mod 2^64
  x = 0 - x;
  return bits >= 64 ? x : x & ((1ull << bits) - 1);
}
static u64 bls_limb(int L, int i) {
  int bit = L * i, k = bit / 64, sh = bit % 64;
  if (k >= 6) return 0;
  u64 v = BLS_P[k] >> sh;
  if (sh && sh + L > 64 && k + 1 < 6) v |= BLS_P[k + 1] << (64 - sh);
  return v & ((1ull << L) - 1);
}

// Limb i (L bits) of the six words in locals W.
static void emit_limb_of_words(const int *W, int L, int i) {
  int bit = L * i, k = bit / 64, sh = bit % 64;
  lget(W[k]);
  if (sh) { i64_c((u64)sh); op(W_I64_SHR_U); }
  if (sh + L > 64 && k + 1 < 6) { lget(W[k + 1]); i64_c((u64)(64 - sh)); op(W_I64_SHL); op(W_I64_OR); }
  i64_c((1ull << L) - 1); op(W_I64_AND);
}

// Six words w[k] from normalized L-bit limbs R[0..n), limb i holding bits L*i - off .. of the result.
static void emit_pack_words(const int *R, int n, int L, int off, int *w) {
  for (int k = 0; k < 6; k++) {
    bool first = true;
    for (int i = 0; i < n; i++) {
      int lo = L * i - off, hi = lo + L;
      if (hi <= 64 * k || lo >= 64 * k + 64) continue;
      lget(R[i]);
      if (lo >= 64 * k) { if (lo > 64 * k) { i64_c((u64)(lo - 64 * k)); op(W_I64_SHL); } }
      else { i64_c((u64)(64 * k - lo)); op(W_I64_SHR_U); }
      if (!first) op(W_I64_OR);
      first = false;
    }
    lset(w[k]);
  }
}

// Stores t - p at pout if that does not borrow, else t; without a branch (the outcome is a coin toss
// for field elements, and a mispredicted branch costs more than the six selects).
static void emit_store_minus_p(const int *t, const int *u, int s, int borrow, int pout, u32 off) {
  i64_c(0); lset(borrow);
  for (int i = 0; i < 6; i++) {
    lget(t[i]); i64_c(BLS_P[i]); op(W_I64_SUB); ltee(s);
    lget(borrow); op(W_I64_SUB); lset(u[i]);
    lget(t[i]); i64_c(BLS_P[i]); op(W_I64_LT_U);
    lget(s); lget(borrow); op(W_I64_LT_U);
    op(W_I32_OR); op(W_I64_EXTEND_I32_U); lset(borrow);
  }
  for (int i = 0; i < 6; i++) {
    lget(pout); op(W_I32_WRAP_I64);
    lget(t[i]); lget(u[i]); lget(borrow); op(W_I32_WRAP_I64); op(W_SELECT);
    mem_op(W_I64_STORE, off + (u32)(8 * i));
  }
}

// Montgomery multiplication modulo BLS12-381's p (R = 2^384) in thirteen 30-bit limbs: products are
// below 2^60 and are summed by column without a carry after each (the 32-bit form above carries after
// every product); one pass of carries after row 6 keeps every column below 2^64. R = 2^(12*30 + 24):
// twelve reduction steps of 30 bits and a last one of 24. For a, b < p the result is below 2p and the
// last subtraction makes it a·b/R mod p, reduced, which is Fast.Ref.mulMont381's answer; inputs whose top
// word is not below p's take the 32-bit kernel, which gives Ref's answer for every input. (A squaring
// form, 91 products instead of 169, measured no faster in V8: the reduction and the carries dominate.)
static void gen_sub_mont381_ps(int fidx, const char *form);
// The row form's options (--kernel fpmul=FORM): where the limbs of a come from (locals, or the runtime page
// at FPL_OFF), whether b's limbs are all formed first or each when its row starts, whether p's limbs are
// constants or a table, and how the carries after row 6 are made (side by side, or one chain).
typedef struct { bool a_mem, b_lazy, p_tab, carry_chain; } RowForm;
#define FPL_OFF 0x400u
static void gen_sub_mont381_rows(int fidx, RowForm F);
static void gen_sub_mont381_any(int fidx);
static void gen_sub_mont381(int fidx) {
  const char *form = wasm_kernel_form("fpmul");
  // the default is "rows-abc": with a's limbs in locals JavaScriptCore spills about 300 words a product and
  // runs it at 0.8x (V8 runs every rows form within noise of each other)
  RowForm F = {true, true, false, true};
  if (form && intern(form) == intern("rows")) F = (RowForm){false, false, false, false};
  else if (!form) {}
  else if (str_starts(form, "rows-")) {
    F = (RowForm){false, false, false, false};
    for (const char *c = form + 5; *c; c++) {
      if (*c == 'a') F.a_mem = true;
      else if (*c == 'b') F.b_lazy = true;
      else if (*c == 'p') F.p_tab = true;
      else if (*c == 'c') F.carry_chain = true;
      else fatal("--kernel fpmul=%s: rows-[abpc]: a from memory, b lazily, p from a table, carries as a chain", form);
    }
  } else if (intern(form) == intern("words32")) { gen_sub_mont381_any(fidx); return; }
  else { gen_sub_mont381_ps(fidx, form); return; }
  gen_sub_mont381_rows(fidx, F);
}
static void gen_sub_mont381_rows(int fidx, RowForm F) {
  enum { L = 30, N = 13, LAST = 384 - (N - 1) * L };
  start_func(3, 3);
  int pa = 0, pb = 1, pout = 2;
  int WA[6], WB[6], a[N], b[N], T[2 * N + 1], w[6], u[6], cs[N];
  for (int i = 0; i < 6; i++) WA[i] = tmp_push(), WB[i] = tmp_push(), w[i] = tmp_push(), u[i] = tmp_push();
  for (int i = 0; i < N; i++) a[i] = F.a_mem ? -1 : tmp_push(), b[i] = F.b_lazy ? -1 : tmp_push(), cs[i] = F.carry_chain ? -1 : tmp_push();
  for (int i = 0; i < 2 * N + 1; i++) T[i] = tmp_push();
  int m = tmp_push(), s = tmp_push(), borrow = tmp_push(), br = tmp_push(), abase = tmp_push(), pbase = tmp_push();
  const u64 ML = (1ull << L) - 1;
  ColB CB;
  cb_reset(&CB, "sub_mont381");
  u32 A_AT = (u32)(page_base + FPL_OFF), P_AT = 0;
  if (F.p_tab) {
    u8 tab[8 * N];
    for (int j = 0; j < N; j++) { u64 v = bls_limb(L, j); memcpy(tab + 8 * j, &v, 8); }
    P_AT = (u32)static_blob(tab, sizeof tab);
  }

  lget(pa); load64_off(40); i64_c(BLS_P[5]); op(W_I64_LT_U);
  lget(pb); load64_off(40); i64_c(BLS_P[5]); op(W_I64_LT_U);
  op(W_I32_AND); op(W_I32_EQZ);
  open_if(WASM_VOID);
  lget(pa); lget(pb); lget(pout); call_fn(need_sub(&sub_mont381_any, 3, false));
  op(W_RETURN);
  close_blk();

  // the page and the table through a local each: an engine then folds the offsets into its loads
  if (F.a_mem) { i64_c(A_AT); lset(abase); }
  if (F.p_tab) { i64_c(P_AT); lset(pbase); }
  for (int i = 0; i < 6; i++) {
    lget(pa); load64_off((u32)(8 * i)); lset(WA[i]);
    lget(pb); load64_off((u32)(8 * i)); lset(WB[i]);
  }
  for (int i = 0; i < N; i++) {
    if (F.a_mem) { lget(abase); op(W_I32_WRAP_I64); emit_limb_of_words(WA, L, i); mem_op(W_I64_STORE, 8 * (u32)i); }
    else { emit_limb_of_words(WA, L, i); lset(a[i]); }
    if (!F.b_lazy) { emit_limb_of_words(WB, L, i); lset(b[i]); }
  }
  bool init[2 * N + 1];
  memset(init, 0, sizeof init);
  for (int r = 0; r < N; r++) {
    int bv = b[r];
    if (F.b_lazy) { emit_limb_of_words(WB, L, r); lset(br); bv = br; }
    for (int j = 0; j < N; j++) {
      int c = r + j;
      if (init[c]) lget(T[c]);
      if (F.a_mem) { lget(abase); load64_off(8 * (u32)j); } else lget(a[j]);
      lget(bv); op(W_I64_MUL);
      if (init[c]) op(W_I64_ADD);
      init[c] = true;
      lset(T[c]);
      cb_prod(&CB, c, ML, ML); // a and b below p: limbs below 2^30 (the top one far below)
    }
    int bits = r < N - 1 ? L : LAST;
    lget(T[r]); i64_c(bls_pinv(bits)); op(W_I64_MUL); i64_c((1ull << bits) - 1); op(W_I64_AND); lset(m);
    for (int j = 0; j < N; j++) {
      int c = r + j;
      lget(T[c]); lget(m);
      if (F.p_tab) { lget(pbase); load64_off(8 * (u32)j); } else i64_c(bls_limb(L, j));
      op(W_I64_MUL); op(W_I64_ADD); lset(T[c]);
      cb_prod(&CB, c, (1ull << bits) - 1, bls_limb(L, j));
    }
    if (r < N - 1) { lget(T[r + 1]); lget(T[r]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); lset(T[r + 1]); cb_carry(&CB, r + 1, r); }
    if (r == 6 && F.carry_chain) {
      // columns 7..18 carried one after another into the next (column 19 is still untouched)
      for (int c = r + 1; c < r + N; c++) {
        if (init[c + 1]) { lget(T[c + 1]); lget(T[c]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); }
        else { lget(T[c]); i64_c(L); op(W_I64_SHR_U); init[c + 1] = true; }
        lset(T[c + 1]);
        cb_carry(&CB, c + 1, c);
        lget(T[c]); i64_c(ML); op(W_I64_AND); lset(T[c]);
        cb_mask(&CB, c);
      }
    } else if (r == 6) {
      // carries of columns 7..18 side by side, each added one column up
      u128 carry[N];
      for (int c = r + 1; c < r + N; c++) {
        lget(T[c]); i64_c(L); op(W_I64_SHR_U); lset(cs[c - r - 1]);
        lget(T[c]); i64_c(ML); op(W_I64_AND); lset(T[c]);
        carry[c - r - 1] = CB.b[c] >> 30;
        cb_mask(&CB, c);
      }
      for (int c = r + 2; c <= r + N; c++) {
        if (init[c]) { lget(T[c]); lget(cs[c - r - 2]); op(W_I64_ADD); lset(T[c]); }
        else { lget(cs[c - r - 2]); lset(T[c]); init[c] = true; }
        CB.b[c] += carry[c - r - 2];
        cb_check(&CB, c);
      }
    }
  }
  // T[12] is divisible by 2^24 now: the result is T[12..] / 2^24 once the columns are normalized
  int *R = T + (N - 1);
  i64_c(0); lset(R[N]);
  for (int i = 0; i < N; i++) {
    lget(R[i + 1]); lget(R[i]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); lset(R[i + 1]);
    cb_carry(&CB, N - 1 + i + 1, N - 1 + i);
    lget(R[i]); i64_c(ML); op(W_I64_AND); lset(R[i]);
    cb_mask(&CB, N - 1 + i);
  }
  emit_pack_words(R, N + 1, L, LAST, w);
  emit_store_minus_p(w, u, s, borrow, pout, 0);
  finish_func(fidx);
}

// The same product, column by column ("product scanning"): each column's a·b products are summed, its high
// part set aside for the next column, then its m·p products added and, below column 13, the column's m
// found. Only the running column and a carry are live; the limbs of a, b and m are read where they are
// used, from locals or from the runtime page (FPL_OFF), as the form says:
//   cols       a, b, m from the page, p as constants
//   cols-pt    a, b, m from the page, p from a table
//   cols-b     b in locals, a and m from the page
//   cols-bm    b and m in locals, a from the page
static void gen_sub_mont381_ps(int fidx, const char *form) {
  enum { L = 30, N = 13, LAST = 384 - (N - 1) * L };
  bool b_loc = false, m_loc = false, p_tab = false;
  if (intern(form) == intern("cols")) {}
  else if (intern(form) == intern("cols-pt")) p_tab = true;
  else if (intern(form) == intern("cols-b")) b_loc = true;
  else if (intern(form) == intern("cols-bm")) b_loc = m_loc = true;
  else fatal("--kernel fpmul=%s: the forms are rows, cols, cols-pt, cols-b, cols-bm", form);
  start_func(3, 3);
  int pa = 0, pb = 1, pout = 2;
  int WA[6], WB[6], b[N], mm[N], R[N + 1], w[6], u[6];
  for (int i = 0; i < 6; i++) WA[i] = tmp_push(), WB[i] = tmp_push(), w[i] = tmp_push(), u[i] = tmp_push();
  for (int i = 0; i < N; i++) b[i] = b_loc ? tmp_push() : -1, mm[i] = m_loc ? tmp_push() : -1;
  for (int i = 0; i <= N; i++) R[i] = tmp_push();
  int acc = tmp_push(), hi = tmp_push(), s = tmp_push(), borrow = tmp_push(), m = tmp_push();
  const u64 ML = (1ull << L) - 1;
  u32 A_AT = (u32)(page_base + FPL_OFF), B_AT = A_AT + 8 * N, M_AT = B_AT + 8 * N;
  u32 P_AT = 0;
  if (p_tab) {
    u8 tab[8 * N];
    for (int j = 0; j < N; j++) { u64 v = bls_limb(L, j); memcpy(tab + 8 * j, &v, 8); }
    P_AT = (u32)static_blob(tab, sizeof tab);
  }
#define PS_A(i) do { i32_c(0); mem_op(W_I64_LOAD, A_AT + 8 * (u32)(i)); } while (0)
#define PS_B(i) do { if (b_loc) lget(b[i]); else { i32_c(0); mem_op(W_I64_LOAD, B_AT + 8 * (u32)(i)); } } while (0)
#define PS_M(i) do { if (m_loc) lget(mm[i]); else { i32_c(0); mem_op(W_I64_LOAD, M_AT + 8 * (u32)(i)); } } while (0)
#define PS_P(i) do { if (p_tab) { i32_c(0); mem_op(W_I64_LOAD, P_AT + 8 * (u32)(i)); } else i64_c(bls_limb(L, i)); } while (0)

  lget(pa); load64_off(40); i64_c(BLS_P[5]); op(W_I64_LT_U);
  lget(pb); load64_off(40); i64_c(BLS_P[5]); op(W_I64_LT_U);
  op(W_I32_AND); op(W_I32_EQZ);
  open_if(WASM_VOID);
  lget(pa); lget(pb); lget(pout); call_fn(need_sub(&sub_mont381_any, 3, false));
  op(W_RETURN);
  close_blk();

  for (int i = 0; i < 6; i++) {
    lget(pa); load64_off((u32)(8 * i)); lset(WA[i]);
    lget(pb); load64_off((u32)(8 * i)); lset(WB[i]);
  }
  for (int i = 0; i < N; i++) {
    i32_c(0); emit_limb_of_words(WA, L, i); mem_op(W_I64_STORE, A_AT + 8 * (u32)i);
    if (b_loc) { emit_limb_of_words(WB, L, i); lset(b[i]); }
    else { i32_c(0); emit_limb_of_words(WB, L, i); mem_op(W_I64_STORE, B_AT + 8 * (u32)i); }
  }
  i64_c(0); lset(acc);
  for (int k = 0; k < 2 * N - 1; k++) {
    int lo = k > N - 1 ? k - (N - 1) : 0, top = k < N - 1 ? k : N - 1;
    // a·b: at most 13 products below 2^60 and a carry below 2^35
    for (int i = lo; i <= top; i++) { PS_A(i); PS_B(k - i); op(W_I64_MUL); lget(acc); op(W_I64_ADD); lset(acc); }
    lget(acc); i64_c(L); op(W_I64_SHR_U); lset(hi);
    lget(acc); i64_c(ML); op(W_I64_AND); lset(acc);
    // m·p: the m found in lower columns
    int mtop = k - 1 < N - 1 ? k - 1 : N - 1;
    for (int j = lo; j <= mtop; j++) { PS_M(j); PS_P(k - j); op(W_I64_MUL); lget(acc); op(W_I64_ADD); lset(acc); }
    if (k < N) {
      int bits = k < N - 1 ? L : LAST;
      lget(acc); i64_c(bls_pinv(bits)); op(W_I64_MUL); i64_c((1ull << bits) - 1); op(W_I64_AND);
      if (m_loc) ltee(mm[k]); else { lset(m); i32_c(0); lget(m); mem_op(W_I64_STORE, M_AT + 8 * (u32)k); lget(m); }
      i64_c(bls_limb(L, 0)); op(W_I64_MUL); lget(acc); op(W_I64_ADD); lset(acc);
    }
    if (k >= N - 1) { lget(acc); i64_c(ML); op(W_I64_AND); lset(R[k - (N - 1)]); }
    lget(acc); i64_c(L); op(W_I64_SHR_U); lget(hi); op(W_I64_ADD); lset(acc);
  }
  lget(acc); lset(R[N]);
#undef PS_A
#undef PS_B
#undef PS_M
#undef PS_P
  // R[0] (column 12) has its low 24 bits zero: the result is R / 2^24
  emit_pack_words(R, N + 1, L, LAST, w);
  emit_store_minus_p(w, u, s, borrow, pout, 0);
  finish_func(fidx);
}

// Six-word helpers over locals for the fused kernels below.
static void w6_load(int ptr, int *w) { for (int i = 0; i < 6; i++) { lget(ptr); load64_off(8 * (u32)i); lset(w[i]); } }
static void w6_store(int ptr, const int *w) { for (int i = 0; i < 6; i++) { lget(ptr); op(W_I32_WRAP_I64); lget(w[i]); mem_op(W_I64_STORE, 8 * (u32)i); } }
// out = x + y, the carry out of the top word dropped (no carry leaves it: both are below 2^383)
static void w6_add_raw(const int *x, const int *y, int *out, int c, int s) {
  i64_c(0); lset(c);
  for (int i = 0; i < 6; i++) {
    lget(x[i]); lget(y[i]); op(W_I64_ADD); ltee(s);
    lget(c); op(W_I64_ADD); lset(out[i]);
    if (i < 5) {
      lget(s); lget(y[i]); op(W_I64_LT_U);
      lget(out[i]); lget(c); op(W_I64_LT_U);
      op(W_I32_ADD); op(W_I64_EXTEND_I32_U); lset(c);
    }
  }
}
// out = x - y and the borrow (0 or 1) in `bo`
static void w6_sub_raw(const int *x, const int *y, int *out, int bo, int s) {
  i64_c(0); lset(bo);
  for (int i = 0; i < 6; i++) {
    lget(x[i]); lget(y[i]); op(W_I64_SUB); ltee(s);
    lget(bo); op(W_I64_SUB); lset(out[i]);
    lget(x[i]); lget(y[i]); op(W_I64_LT_U);
    lget(s); lget(bo); op(W_I64_LT_U);
    op(W_I32_OR); op(W_I64_EXTEND_I32_U); lset(bo);
  }
}
// six words of p into locals
static void w6_p(int *w) { for (int i = 0; i < 6; i++) { i64_c(BLS_P[i]); lset(w[i]); } }
// Fast.subMod381 for reduced x, y: x - y, p added back (under a mask) when that borrows; out may be x
static void w6_submod(const int *x, const int *y, int *out, int *tmp, int bo, int s, int mask, int b) {
  w6_sub_raw(x, y, tmp, bo, s);
  i64_c(0); lget(bo); op(W_I64_SUB); lset(mask);
  i64_c(0); lset(bo);
  for (int i = 0; i < 6; i++) {
    lget(tmp[i]); i64_c(BLS_P[i]); lget(mask); op(W_I64_AND); ltee(b);
    op(W_I64_ADD); ltee(s);
    lget(bo); op(W_I64_ADD); lset(out[i]);
    if (i < 5) {
      lget(s); lget(b); op(W_I64_LT_U);
      lget(out[i]); lget(bo); op(W_I64_LT_U);
      op(W_I32_ADD); op(W_I64_EXTEND_I32_U); lset(bo);
    }
  }
}
// x - p unless that borrows, else x (x below 2p), into out (which may be x)
static void w6_minus_p(const int *x, int *out, int *tmp, int bo, int s) {
  int pw[6];
  for (int i = 0; i < 6; i++) pw[i] = -1;
  i64_c(0); lset(bo);
  for (int i = 0; i < 6; i++) {
    lget(x[i]); i64_c(BLS_P[i]); op(W_I64_SUB); ltee(s);
    lget(bo); op(W_I64_SUB); lset(tmp[i]);
    lget(x[i]); i64_c(BLS_P[i]); op(W_I64_LT_U);
    lget(s); lget(bo); op(W_I64_LT_U);
    op(W_I32_OR); op(W_I64_EXTEND_I32_U); lset(bo);
  }
  (void)pw;
  for (int i = 0; i < 6; i++) { lget(x[i]); lget(tmp[i]); lget(bo); op(W_I32_WRAP_I64); op(W_SELECT); lset(out[i]); }
}

// Several Montgomery products at once (--simd): two in SIMD128, lane 0 and lane 1 of every i64x2 (the rows
// of the 30-bit kernel above with each column an i64x2, each product i64x2.extmul_low_i32x4_u of two
// limbs' low 32 bits, m for both lanes from one i32x4.mul, of which only the low 30 bits, or 24 in the
// last row, matter), and in some modes a third by the scalar rows, row for row between the vector ones:
// the two kinds of instruction go to different units, so the third product costs little more than two.
//   LN_X2      (px0, py0, px1, py1, po0, po1): x0·y0, x1·y1
//   LN_FP2MUL  (pa0, pa1, pb0, pb1, pd0, pd1): Bls.Fp2.mul: a0·b0 and a1·b1 in the lanes, (a0 + a1)(b0 + b1)
//              in scalar code, then the three subtractions, without leaving the kernel
//   LN_FP2SQR  (pa0, pa1, pd0, pd1): Bls.Fp2.sqr: (a0 + a1)(a0 - a1) and a0·a1 in the lanes, then the double
//   LN_X3      (px0, py0, px1, py1, px2, py2, po0, po1, po2): x0·y0, x1·y1 in the lanes, x2·y2 in scalar code;
//              for the fused tower kernels, whose operands are always reduced, so it has no fallback
// The products' answers are sub_mont381's, so each is the field product below p, and what the Fp2 modes
// compute from them is what Tower.lean computes. Two shortcuts that keep that: a sum or difference that
// only feeds a product is left below 2p, unreduced (a0 + a1, a0 - a1 + p; a product of numbers below 2p is
// still below 2p before its last subtraction, and the columns' bound holds for any thirteen 30-bit limbs);
// and inputs whose top word is not below p's (not reduced) go through the separate kernels in the
// definitions' order instead.
#define X2_OFF 0xB40u     // the lanes' limbs (2 x 13 x 16 bytes), and the fallbacks' temporaries
#define X2_RAW_OFF 0xDC0u // the Fp2.sqr operands that feed lane 0 (2 x 48 bytes)
enum { LN_X2, LN_FP2MUL, LN_FP2SQR, LN_X3 };
static void gen_sub_mont381_lanes(int fidx, int mode) {
  enum { L = 30, N = 13, LAST = 384 - (N - 1) * L };
  bool single = mode == LN_FP2MUL || mode == LN_X3;
  int np = mode == LN_FP2SQR ? 4 : mode == LN_X3 ? 9 : 6;
  start_func(np, np);
  int base = kern_typed(0, 2 * N + 1 + 2);
  int T[2 * N + 1];
  for (int i = 0; i < 2 * N + 1; i++) T[i] = base + i;
  int vm = base + 2 * N + 1, vt = vm + 1;
  int px0, py0, px1, py1, po0 = -1, po1 = -1;
  if (mode == LN_X2) { px0 = 0; py0 = 1; px1 = 2; py1 = 3; po0 = 4; po1 = 5; }
  else if (mode == LN_X3) { px0 = 0; py0 = 1; px1 = 2; py1 = 3; po0 = 6; po1 = 7; }
  else if (mode == LN_FP2MUL) { px0 = 0; px1 = 1; py0 = 2; py1 = 3; }
  else { px0 = tmp_push(); py0 = tmp_push(); px1 = 0; py1 = 1; } // lane 0's operands are made in the page
  int pd0 = mode == LN_X2 || mode == LN_X3 ? -1 : np - 2, pd1 = mode == LN_X2 || mode == LN_X3 ? -1 : np - 1;
  int w[6], u[6], R[N + 1], s = tmp_push(), borrow = tmp_push(), pg = tmp_push(), pt = tmp_push();
  int c = tmp_push(), mask = tmp_push(), bb = tmp_push();
  int t0w[6], t1w[6], t2w[6], ea[6], eb[6];
  for (int i = 0; i < 6; i++) w[i] = tmp_push(), u[i] = tmp_push();
  for (int i = 0; i < 6; i++) t0w[i] = tmp_push(), t1w[i] = tmp_push(), t2w[i] = tmp_push(), ea[i] = tmp_push(), eb[i] = tmp_push();
  for (int i = 0; i <= N; i++) R[i] = tmp_push();
  // the scalar product's limbs and columns
  int a2[N], b2[N], T2[2 * N + 1], m2 = single ? tmp_push() : -1;
  for (int i = 0; i < N; i++) a2[i] = single ? tmp_push() : -1, b2[i] = single ? tmp_push() : -1;
  for (int i = 0; i < 2 * N + 1; i++) T2[i] = single ? tmp_push() : -1;
  const u64 ML = (1ull << L) - 1;
  ColB CV, CS;
  cb_reset(&CV, "sub_mont381x2 lanes");
  cb_reset(&CS, "sub_mont381x2 scalar");
  // the lanes' operands: field elements below 2p (sums left unreduced), so limbs below 2^30
  u32 XA = 0, YB = 16 * N; // offsets from pg: x limbs then y limbs, sixteen bytes a limb

  // inputs not reduced (a top word not below p's): the separate kernels, in the definitions' order
  if (mode != LN_X3) {
    int ins[4] = {0, 1, 2, 3}, nin = mode == LN_FP2SQR ? 2 : 4;
    for (int i = 0; i < nin; i++) {
      lget(ins[i]); load64_off(40); i64_c(BLS_P[5]); op(W_I64_LT_U);
      if (i) op(W_I32_AND);
    }
    op(W_I32_EQZ);
    open_if(WASM_VOID);
    int mont = need_sub(&sub_mont381, 3, false);
    int add = need_sub_named(&sub_add381, 3, false, "sub_add381"), sub = need_sub_named(&sub_sub381, 3, false, "sub_sub381");
    u64 t = page_base + X2_OFF;
#define TMP(k) i64_c(t + 48 * (u64)(k))
    if (mode == LN_X2) {
      // an output may be the second product's input: that one first into the page, then the copy
      lget(px1); lget(py1); TMP(0); call_fn(mont);
      lget(px0); lget(py0); lget(po0); call_fn(mont);
      for (int i = 0; i < 6; i++) { lget(po1); op(W_I32_WRAP_I64); TMP(0); load64_off(8 * (u32)i); mem_op(W_I64_STORE, 8 * (u32)i); }
    } else if (mode == LN_FP2MUL) {
      lget(0); lget(2); TMP(0); call_fn(mont);
      lget(1); lget(3); TMP(1); call_fn(mont);
      lget(0); lget(1); TMP(2); call_fn(add);
      lget(2); lget(3); TMP(3); call_fn(add);
      TMP(2); TMP(3); TMP(2); call_fn(mont);
      TMP(0); TMP(1); lget(pd0); call_fn(sub);
      TMP(2); TMP(0); lget(pd1); call_fn(sub);
      lget(pd1); TMP(1); lget(pd1); call_fn(sub);
    } else {
      lget(0); lget(1); TMP(0); call_fn(add);
      lget(0); lget(1); TMP(1); call_fn(sub);
      TMP(0); TMP(1); lget(pd0); call_fn(mont);
      lget(0); lget(1); TMP(2); call_fn(mont);
      TMP(2); TMP(2); lget(pd1); call_fn(add);
    }
#undef TMP
    op(W_RETURN);
    close_blk();
  }
  if (mode == LN_FP2SQR) {
    // lane 0: (a0 + a1) and (a0 + (p - a1)), both below 2p, into the page
    w6_load(0, ea); w6_load(1, eb);
    w6_add_raw(ea, eb, w, c, s);
    i64_c(page_base + X2_RAW_OFF); lset(px0);
    w6_store(px0, w);
    w6_p(u); w6_sub_raw(u, eb, w, borrow, s); w6_add_raw(ea, w, u, c, s);
    i64_c(page_base + X2_RAW_OFF + 48); lset(py0);
    w6_store(py0, u);
  }
  i64_c(page_base + X2_OFF); lset(pg);
  // the constants as a table (an engine may build a v128.const anew at every use): p's limbs, each in
  // all four i32 lanes, then the masks and -p^-1 for 30 and 24 bits
  {
    u8 tab[16 * (N + 4)];
    for (int j = 0; j < N; j++) { u64 pj = bls_limb(L, j); pj |= pj << 32; memcpy(tab + 16 * j, &pj, 8); memcpy(tab + 16 * j + 8, &pj, 8); }
    u64 cc[8] = {ML, ML, (1ull << LAST) - 1, (1ull << LAST) - 1, 0, 0, 0, 0};
    u64 i30 = bls_pinv(L) & 0xFFFFFFFFull, i24 = bls_pinv(LAST) & 0xFFFFFFFFull;
    cc[4] = cc[5] = i30 | i30 << 32;
    cc[6] = cc[7] = i24 | i24 << 32;
    memcpy(tab + 16 * N, cc, 64);
    i64_c(static_blob(tab, sizeof tab)); lset(pt);
  }
#define X2_PT(off) do { lget(pt); op(W_I32_WRAP_I64); v_load(off); } while (0)

  // the lanes' limbs: word k of both x's as one i64x2, limb j = (w_k >> sh | w_k+1 << (64 - sh)) & ML, then
  // its low halves narrowed into i32x4 lanes 0 and 1
  for (int side = 0; side < 2; side++) {
    int p0 = side ? py0 : px0, p1 = side ? py1 : px1;
    u32 at = side ? YB : XA;
    for (int j = 0; j < N; j++) {
      int bit = L * j, k = bit / 64, sh = bit % 64;
      // (v128.load64_lane takes its address below the vector)
      lget(pg); op(W_I32_WRAP_I64);
      lget(p1); op(W_I32_WRAP_I64); lget(p0); op(W_I32_WRAP_I64); v_load64_splat(8 * (u32)k);
      v_load64_lane(8 * (u32)k, 1);
      if (sh) { i32_c(sh); simd(SV_I64X2_SHR_U); }
      if (sh + L > 64 && k + 1 < 6) {
        lget(p1); op(W_I32_WRAP_I64); lget(p0); op(W_I32_WRAP_I64); v_load64_splat(8 * (u32)(k + 1));
        v_load64_lane(8 * (u32)(k + 1), 1);
        i32_c(64 - sh); simd(SV_I64X2_SHL); simd(SV_OR);
      }
      X2_PT(16 * N); simd(SV_AND);
      v_narrow_low32();
      v_store(at + 16 * (u32)j);
    }
  }
  if (mode == LN_X3) {
    // the scalar product: x2·y2
    w6_load(4, w);
    for (int i = 0; i < N; i++) { emit_limb_of_words(w, L, i); lset(a2[i]); }
    w6_load(5, w);
    for (int i = 0; i < N; i++) { emit_limb_of_words(w, L, i); lset(b2[i]); }
  } else if (single) {
    // the scalar product: (a0 + a1)(b0 + b1), the sums below 2p
    w6_load(0, ea); w6_load(1, eb); w6_add_raw(ea, eb, w, c, s);
    for (int i = 0; i < N; i++) { emit_limb_of_words(w, L, i); lset(a2[i]); }
    w6_load(2, ea); w6_load(3, eb); w6_add_raw(ea, eb, w, c, s);
    for (int i = 0; i < N; i++) { emit_limb_of_words(w, L, i); lset(b2[i]); }
  }
  bool init[2 * N + 1], init2[2 * N + 1];
  memset(init, 0, sizeof init);
  memset(init2, 0, sizeof init2);
  for (int r = 0; r < N; r++) {
    int bits = r < N - 1 ? L : LAST;
    // T[r + j] += x_j · y_r
    lget(pg); op(W_I32_WRAP_I64); v_load(YB + 16 * (u32)r); lset(vt);
    for (int j = 0; j < N; j++) {
      int cc = r + j;
      if (init[cc]) lget(T[cc]);
      lget(pg); op(W_I32_WRAP_I64); v_load(XA + 16 * (u32)j);
      lget(vt);
      simd(SV_I64X2_EXTMUL_LOW_U);
      if (init[cc]) simd(SV_I64X2_ADD);
      init[cc] = true;
      lset(T[cc]);
      cb_prod(&CV, cc, ML, ML);
    }
    // m = (T[r] · pinv) mod 2^bits in each lane, narrowed
    lget(T[r]); X2_PT(16 * N + (bits == L ? 32 : 48)); simd(SV_I32X4_MUL);
    X2_PT(16 * N + (bits == L ? 0 : 16)); simd(SV_AND); v_narrow_low32(); lset(vm);
    for (int j = 0; j < N; j++) {
      int cc = r + j;
      lget(T[cc]); lget(vm); X2_PT(16 * (u32)j); simd(SV_I64X2_EXTMUL_LOW_U); simd(SV_I64X2_ADD); lset(T[cc]);
      cb_prod(&CV, cc, (1ull << bits) - 1, bls_limb(L, j));
    }
    if (r < N - 1) { lget(T[r + 1]); lget(T[r]); i32_c(L); simd(SV_I64X2_SHR_U); simd(SV_I64X2_ADD); lset(T[r + 1]); cb_carry(&CV, r + 1, r); }
    if (r == 6) {
      // columns 7..18 carried one after another (column 19 is untouched yet)
      for (int cc = r + 1; cc < r + N; cc++) {
        lget(T[cc]); i32_c(L); simd(SV_I64X2_SHR_U);
        if (init[cc + 1]) { lget(T[cc + 1]); simd(SV_I64X2_ADD); }
        init[cc + 1] = true;
        lset(T[cc + 1]);
        cb_carry(&CV, cc + 1, cc);
        lget(T[cc]); X2_PT(16 * N); simd(SV_AND); lset(T[cc]);
        cb_mask(&CV, cc);
      }
    }
    if (single) {
      // the scalar product's row r (as in gen_sub_mont381_rows), carries after row 6 as a chain
      for (int j = 0; j < N; j++) {
        int cc = r + j;
        if (init2[cc]) lget(T2[cc]);
        lget(a2[j]); lget(b2[r]); op(W_I64_MUL);
        if (init2[cc]) op(W_I64_ADD);
        init2[cc] = true;
        lset(T2[cc]);
        cb_prod(&CS, cc, ML, ML);
      }
      lget(T2[r]); i64_c(bls_pinv(bits)); op(W_I64_MUL); i64_c((1ull << bits) - 1); op(W_I64_AND); lset(m2);
      for (int j = 0; j < N; j++) {
        int cc = r + j;
        lget(T2[cc]); lget(m2); i64_c(bls_limb(L, j)); op(W_I64_MUL); op(W_I64_ADD); lset(T2[cc]);
        cb_prod(&CS, cc, (1ull << bits) - 1, bls_limb(L, j));
      }
      if (r < N - 1) { lget(T2[r + 1]); lget(T2[r]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); lset(T2[r + 1]); cb_carry(&CS, r + 1, r); }
      if (r == 6)
        for (int cc = r + 1; cc < r + N; cc++) {
          lget(T2[cc]); i64_c(L); op(W_I64_SHR_U);
          if (init2[cc + 1]) { lget(T2[cc + 1]); op(W_I64_ADD); }
          init2[cc + 1] = true;
          lset(T2[cc + 1]);
          cb_carry(&CS, cc + 1, cc);
          lget(T2[cc]); i64_c(ML); op(W_I64_AND); lset(T2[cc]);
          cb_mask(&CS, cc);
        }
    }
  }
  // normalize columns 12..25; each product's limbs into six words, p taken off unless that borrows
  int *C = T + (N - 1);
  v_const2(0, 0); lset(C[N]);
  for (int i = 0; i < N; i++) {
    lget(C[i + 1]); lget(C[i]); i32_c(L); simd(SV_I64X2_SHR_U); simd(SV_I64X2_ADD); lset(C[i + 1]);
    cb_carry(&CV, N - 1 + i + 1, N - 1 + i);
    lget(C[i]); X2_PT(16 * N); simd(SV_AND); lset(C[i]);
    cb_mask(&CV, N - 1 + i);
  }
  for (int lane = 0; lane < 2; lane++) {
    for (int i = 0; i <= N; i++) { lget(C[i]); v_extract64(lane); lset(R[i]); }
    emit_pack_words(R, N + 1, L, LAST, w);
    w6_minus_p(w, lane ? t1w : t0w, u, borrow, s);
  }
  if (single) {
    int *R2 = T2 + (N - 1);
    i64_c(0); lset(R2[N]);
    for (int i = 0; i < N; i++) {
      lget(R2[i + 1]); lget(R2[i]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); lset(R2[i + 1]);
      cb_carry(&CS, N - 1 + i + 1, N - 1 + i);
      lget(R2[i]); i64_c(ML); op(W_I64_AND); lset(R2[i]);
      cb_mask(&CS, N - 1 + i);
    }
    emit_pack_words(R2, N + 1, L, LAST, w);
    w6_minus_p(w, t2w, u, borrow, s);
  }
  if (mode == LN_X2) { w6_store(po0, t0w); w6_store(po1, t1w); }
  else if (mode == LN_X3) { w6_store(po0, t0w); w6_store(po1, t1w); w6_store(8, t2w); }
  else if (mode == LN_FP2MUL) {
    // (t0 - t1, (t2 - t0) - t1)
    w6_submod(t0w, t1w, w, u, borrow, s, mask, bb); w6_store(pd0, w);
    w6_submod(t2w, t0w, w, u, borrow, s, mask, bb);
    w6_submod(w, t1w, w, u, borrow, s, mask, bb); w6_store(pd1, w);
  } else {
    // (t0, t1 + t1 reduced)
    w6_store(pd0, t0w);
    w6_add_raw(t1w, t1w, w, c, s);
    w6_minus_p(w, w, u, borrow, s); w6_store(pd1, w);
  }
#undef X2_PT
  finish_func(fidx);
}
static void gen_sub_mont381x2(int fidx) { gen_sub_mont381_lanes(fidx, LN_X2); }
static void gen_sub_fp2mul(int fidx) { gen_sub_mont381_lanes(fidx, LN_FP2MUL); }
static void gen_sub_fp2sqr(int fidx) { gen_sub_mont381_lanes(fidx, LN_FP2SQR); }
static void gen_sub_mont381x3(int fidx) { gen_sub_mont381_lanes(fidx, LN_X3); }

// ------------------------------------------------ fused tower kernels: Fp6 and Fp12 in one call each
// Bls.Fp6.mul, Bls.Fp12.mul, Bls.Fp12.sqr, Bls.Fp12.mulByLine and Bls.Fp12.cyclotomicSqr (OP_WASMK 8..12),
// each one kernel. Its program is the definition in lib/Crypto/Bls12381/Tower.lean written out as Fp
// operations (FI_MUL Fast.mulMont381, FI_ADD Fast.addMod381, FI_SUB Fast.subMod381, FI_NEG Fp.neg; every
// value in a slot of its own, 48 bytes of the kernel scratch KS_BASE), built below by the same
// definitions in C. Its call copies the operands' words into slots, runs the kernel, and builds the result's
// objects from the output slots, so no object is made for an intermediate value.
// The kernel runs the program one of two ways:
//   - an operand whose top word is not below p's (not reduced): every operation in program order by the
//     separate kernels (sub_mont381, sub_add381, sub_sub381; Fp.neg written out), which give the definitions'
//     answers for any input, so the result is the definition's;
//   - all operands reduced: every value of the program is then the field value, reduced (each kernel gives
//     the field answer below p for operands below p), whatever the order, so the products are taken as soon
//     as their operands are ready, three at a time with --simd (sub_mont381x3: two in SIMD128 lanes, one in
//     scalar code beside them), then a pair (sub_mont381x2) or one; the additions run between them.
// Both ways give the same six words for every output as the Lean definition.
#define KS_SIZE 0x6000u   // the kernel scratch: up to 512 slots, between the globals and the data segment
static u64 ks_base;
enum { FI_MUL, FI_ADD, FI_SUB, FI_NEG };
typedef struct { u8 op; short d, x, y; } FIns;
#define FP_MAXI 768
typedef struct {
  FIns ins[FP_MAXI];
  int n, nslots, nin, nout;
  short in[24], out[12];
  char args[6];  // the operands' kinds: '2' Fp2, '6' Fp6, 'c' Fp12; the result's kind is res
  char res;
} FProg;
static int fp_slot(FProg *P) {
  if (P->nslots >= (int)(KS_SIZE / 48)) fatal("wasm: internal: tower kernel needs too many slots");
  return P->nslots++;
}
static int fp_ins(FProg *P, int opk, int x, int y) {
  if (P->n >= FP_MAXI) fatal("wasm: internal: tower kernel too long");
  int d = fp_slot(P);
  P->ins[P->n++] = (FIns){(u8)opk, (short)d, (short)x, (short)y};
  return d;
}
typedef struct { int c0, c1; } TF2;
typedef struct { TF2 c0, c1, c2; } TF6;
typedef struct { TF6 c0, c1; } TF12;
static FProg *TP; // the program being built
static int tf_mul(int x, int y) { return fp_ins(TP, FI_MUL, x, y); }
static int tf_add(int x, int y) { return fp_ins(TP, FI_ADD, x, y); }
static int tf_sub(int x, int y) { return fp_ins(TP, FI_SUB, x, y); }
// Fp2, as Tower.lean
static TF2 t2_add(TF2 a, TF2 b) { return (TF2){tf_add(a.c0, b.c0), tf_add(a.c1, b.c1)}; }
static TF2 t2_sub(TF2 a, TF2 b) { return (TF2){tf_sub(a.c0, b.c0), tf_sub(a.c1, b.c1)}; }
static TF2 t2_dbl(TF2 a) { return (TF2){tf_add(a.c0, a.c0), tf_add(a.c1, a.c1)}; }
static TF2 t2_mul(TF2 a, TF2 b) {
  int t0 = tf_mul(a.c0, b.c0), t1 = tf_mul(a.c1, b.c1);
  int t2 = tf_mul(tf_add(a.c0, a.c1), tf_add(b.c0, b.c1));
  return (TF2){tf_sub(t0, t1), tf_sub(tf_sub(t2, t0), t1)};
}
static TF2 t2_sqr(TF2 a) {
  int t0 = tf_mul(tf_add(a.c0, a.c1), tf_sub(a.c0, a.c1));
  int t1 = tf_mul(a.c0, a.c1);
  return (TF2){t0, tf_add(t1, t1)};
}
static TF2 t2_xi(TF2 a) { return (TF2){tf_sub(a.c0, a.c1), tf_add(a.c0, a.c1)}; }
// Fp6
static TF6 t6_add(TF6 a, TF6 b) { return (TF6){t2_add(a.c0, b.c0), t2_add(a.c1, b.c1), t2_add(a.c2, b.c2)}; }
static TF6 t6_sub(TF6 a, TF6 b) { return (TF6){t2_sub(a.c0, b.c0), t2_sub(a.c1, b.c1), t2_sub(a.c2, b.c2)}; }
static TF6 t6_mulByV(TF6 a) { return (TF6){t2_xi(a.c2), a.c0, a.c1}; }
static TF6 t6_mul(TF6 a, TF6 b) {
  TF2 t0 = t2_mul(a.c0, b.c0), t1 = t2_mul(a.c1, b.c1), t2 = t2_mul(a.c2, b.c2);
  TF2 t3 = t2_xi(t2_sub(t2_sub(t2_mul(t2_add(a.c1, a.c2), t2_add(b.c1, b.c2)), t1), t2));
  TF2 r1 = t2_add(t2_sub(t2_sub(t2_mul(t2_add(a.c0, a.c1), t2_add(b.c0, b.c1)), t0), t1), t2_xi(t2));
  TF2 r2 = t2_add(t2_sub(t2_sub(t2_mul(t2_add(a.c0, a.c2), t2_add(b.c0, b.c2)), t0), t2), t1);
  return (TF6){t2_add(t3, t0), r1, r2};
}
static TF6 t6_mulBy01(TF6 a, TF2 b0, TF2 b1) {
  TF2 t0 = t2_mul(a.c0, b0), t1 = t2_mul(a.c1, b1);
  TF2 t3 = t2_xi(t2_mul(a.c2, b1));
  TF2 r1 = t2_sub(t2_sub(t2_mul(t2_add(a.c0, a.c1), t2_add(b0, b1)), t0), t1);
  TF2 r2 = t2_add(t2_mul(a.c2, b0), t1);
  return (TF6){t2_add(t3, t0), r1, r2};
}
static TF6 t6_mulBy1(TF6 a, TF2 b) { return (TF6){t2_xi(t2_mul(a.c2, b)), t2_mul(a.c0, b), t2_mul(a.c1, b)}; }
// Fp12
static TF12 t12_mul(TF12 a, TF12 b) {
  TF6 t0 = t6_mul(a.c0, b.c0), t1 = t6_mul(a.c1, b.c1);
  TF6 r1 = t6_sub(t6_sub(t6_mul(t6_add(a.c0, a.c1), t6_add(b.c0, b.c1)), t0), t1);
  return (TF12){t6_add(t0, t6_mulByV(t1)), r1};
}
static TF12 t12_sqr(TF12 a) {
  TF6 t0 = t6_mul(t6_add(a.c0, a.c1), t6_add(a.c0, t6_mulByV(a.c1)));
  TF6 t1 = t6_mul(a.c0, a.c1);
  return (TF12){t6_sub(t6_sub(t0, t1), t6_mulByV(t1)), t6_add(t1, t1)};
}
static TF12 t12_mulByLine(TF12 a, TF2 l0, TF2 l1, TF2 l2) {
  TF6 t0 = t6_mulBy01(a.c0, l0, l1), t1 = t6_mulBy1(a.c1, l2);
  TF6 r1 = t6_sub(t6_sub(t6_mulBy01(t6_add(a.c0, a.c1), l0, t2_add(l1, l2)), t0), t1);
  return (TF12){t6_add(t0, t6_mulByV(t1)), r1};
}
static void t4_sqr(TF2 a0, TF2 a1, TF2 *r0, TF2 *r1) {
  TF2 t0 = t2_sqr(a0), t1 = t2_sqr(a1);
  *r0 = t2_add(t2_xi(t1), t0);
  *r1 = t2_sub(t2_sub(t2_sqr(t2_add(a0, a1)), t0), t1);
}
static TF12 t12_cyc(TF12 a) {
  TF2 t00, t01, t10, t11, t20, t21;
  t4_sqr(a.c0.c0, a.c1.c1, &t00, &t01);
  t4_sqr(a.c1.c0, a.c0.c2, &t10, &t11);
  t4_sqr(a.c0.c1, a.c1.c2, &t20, &t21);
  TF2 r00 = t2_add(t2_dbl(t2_sub(t00, a.c0.c0)), t00);
  TF2 r01 = t2_add(t2_dbl(t2_sub(t10, a.c0.c1)), t10);
  TF2 r02 = t2_add(t2_dbl(t2_sub(t20, a.c0.c2)), t20);
  TF2 x21 = t2_xi(t21);
  TF2 r10 = t2_add(t2_dbl(t2_add(x21, a.c1.c0)), x21);
  TF2 r11 = t2_add(t2_dbl(t2_add(t01, a.c1.c1)), t01);
  TF2 r12 = t2_add(t2_dbl(t2_add(t11, a.c1.c2)), t11);
  return (TF12){{r00, r01, r02}, {r10, r11, r12}};
}
// operands and results: the slots of an Fp2, Fp6, Fp12 in field order (c0 before c1, each Fp in turn)
static TF2 tin2(void) { TF2 a; a.c0 = fp_slot(TP); TP->in[TP->nin++] = (short)a.c0; a.c1 = fp_slot(TP); TP->in[TP->nin++] = (short)a.c1; return a; }
static TF6 tin6(void) { TF6 a; a.c0 = tin2(); a.c1 = tin2(); a.c2 = tin2(); return a; }
static TF12 tin12(void) { TF12 a; a.c0 = tin6(); a.c1 = tin6(); return a; }
static void tout2(TF2 a) { TP->out[TP->nout++] = (short)a.c0; TP->out[TP->nout++] = (short)a.c1; }
static void tout6(TF6 a) { tout2(a.c0); tout2(a.c1); tout2(a.c2); }
static void tout12(TF12 a) { tout6(a.c0); tout6(a.c1); }
static FProg tprogs[13];
static bool tprog_built[13];
static FProg *tower_prog(int k) {
  if (k < 8 || k > 12) fatal("wasm: internal: tower kernel %d", k);
  FProg *P = &tprogs[k];
  if (tprog_built[k]) return P;
  memset(P, 0, sizeof *P);
  TP = P;
  if (k == 8) { memcpy(P->args, "66", 3); P->res = '6'; TF6 a = tin6(), b = tin6(); tout6(t6_mul(a, b)); }
  else if (k == 9) { memcpy(P->args, "c", 2); P->res = 'c'; TF12 a = tin12(); tout12(t12_cyc(a)); }
  else if (k == 10) {
    memcpy(P->args, "c222", 5); P->res = 'c';
    TF12 a = tin12(); TF2 l0 = tin2(), l1 = tin2(), l2 = tin2();
    tout12(t12_mulByLine(a, l0, l1, l2));
  } else if (k == 11) { memcpy(P->args, "cc", 3); P->res = 'c'; TF12 a = tin12(), b = tin12(); tout12(t12_mul(a, b)); }
  else { memcpy(P->args, "c", 2); P->res = 'c'; TF12 a = tin12(); tout12(t12_sqr(a)); }
  tprog_built[k] = true;
  return P;
}
static int sub_tower[13];
static const char *tower_name(int k) {
  static const char *names[] = {"sub_fp6mul", "sub_fp12cyc", "sub_fp12line", "sub_fp12mul", "sub_fp12sqr"};
  return names[k - 8];
}
static u64 ks_slot(int s) { return ks_base + 48 * (u64)s; }

// The call: the operands' words into their slots, the kernel, the result's objects.
static void tower_copy_in(char kind, int obj, int **slot) {
  int save = tmp_top;
  if (kind == 'f') {
    u64 at = ks_slot(*(*slot)++);
    for (int w = 0; w < 6; w++) { i32_c(0); lget(obj); load64_off(16 + 8 * (u32)w); mem_op(W_I64_STORE, (u32)(at + 8 * (u32)w)); }
    return;
  }
  int nf = kind == '2' ? 2 : kind == '6' ? 3 : 2;
  char sub = kind == '2' ? 'f' : kind == '6' ? '2' : '6';
  int t = tmp_push();
  for (int i = 0; i < nf; i++) { lget(obj); load64_off(16 + 8 * (u32)i); lset(t); tower_copy_in(sub, t, slot); }
  tmp_pop(save);
}
static int tower_build_out(char kind, const short **slot) {
  if (kind == 'f') {
    int o = tmp_push();
    gen_alloc_obj(6, 0, o);
    u64 at = ks_slot(*(*slot)++);
    for (int w = 0; w < 6; w++) { lget(o); op(W_I32_WRAP_I64); i32_c(0); mem_op(W_I64_LOAD, (u32)(at + 8 * (u32)w)); mem_op(W_I64_STORE, 16 + 8 * (u32)w); }
    return o;
  }
  int nf = kind == '2' ? 2 : kind == '6' ? 3 : 2;
  char sub = kind == '2' ? 'f' : kind == '6' ? '2' : '6';
  int f[3];
  for (int i = 0; i < nf; i++) f[i] = tower_build_out(sub, slot);
  int o = tmp_push();
  gen_alloc_obj(nf, 0, o);
  for (int i = 0; i < nf; i++) { lget(o); op(W_I32_WRAP_I64); lget(f[i]); mem_op(W_I64_STORE, 16 + 8 * (u32)i); }
  return o;
}
static int tower_op(int k, const int *locs) {
  FProg *P = tower_prog(k);
  int slots[24];
  for (int i = 0; i < P->nin; i++) slots[i] = P->in[i];
  int *sp = slots;
  for (int i = 0; P->args[i]; i++) tower_copy_in(P->args[i], locs[i], &sp);
  call_fn(need_sub_named(&sub_tower[k], 0, false, tower_name(k)));
  const short *op_ = P->out;
  return tower_build_out(P->res, &op_);
}

// Fp.neg written out: x if x is zero, else p - x (wrapping, as subRaw does), into d
static void tower_neg(int x, int d, int *w, int *u, int bo, int s, int z) {
  for (int i = 0; i < 6; i++) { i32_c(0); mem_op(W_I64_LOAD, (u32)(ks_slot(x) + 8 * (u32)i)); lset(w[i]); }
  lget(w[0]); for (int i = 1; i < 6; i++) { lget(w[i]); op(W_I64_OR); }
  lset(z);
  i64_c(0); lset(bo);
  for (int i = 0; i < 6; i++) {
    i64_c(BLS_P[i]); lget(w[i]); op(W_I64_SUB); ltee(s);
    lget(bo); op(W_I64_SUB); lset(u[i]);
    i64_c(BLS_P[i]); lget(w[i]); op(W_I64_LT_U);
    lget(s); lget(bo); op(W_I64_LT_U);
    op(W_I32_OR); op(W_I64_EXTEND_I32_U); lset(bo);
  }
  for (int i = 0; i < 6; i++) {
    i32_c(0); lget(u[i]); lget(w[i]); lget(z); op(W_I64_EQZ); op(W_SELECT); mem_op(W_I64_STORE, (u32)(ks_slot(d) + 8 * (u32)i));
  }
}
static void gen_sub_tower_lt(int fidx, int k);
// --kernel tower=FORM: "lt" (the default with --simd), the values in limbs and reduced lazily
// (gen_sub_tower_lt); "words" (the default without), every value six reduced words, each operation a
// kernel of its own (below). Without SIMD128 the limbs' additions are thirteen scalar ones each, and
// the kernels grow so large that JavaScriptCore runs "lt" at 0.5 to 0.8x "words" (V8 about the same).
static bool tower_lt(void) {
  const char *f = wasm_kernel_form("tower");
  if (!f) return opt_wasm_simd;
  if (intern(f) == intern("lt")) return true;
  if (intern(f) == intern("words")) return false;
  fatal("--kernel tower=%s: the forms are lt and words", f);
  return true;
}
static void gen_sub_tower(int fidx, int k) {
  if (tower_lt()) { gen_sub_tower_lt(fidx, k); return; }
  FProg *P = tower_prog(k);
  start_func(0, 0);
  int w[6], u[6], bo = tmp_push(), s = tmp_push(), z = tmp_push();
  for (int i = 0; i < 6; i++) w[i] = tmp_push(), u[i] = tmp_push();
  int mont = need_sub_named(&sub_mont381, 3, false, "sub_mont381");
  int add = need_sub_named(&sub_add381, 3, false, "sub_add381"), sub = need_sub_named(&sub_sub381, 3, false, "sub_sub381");
  // any operand not reduced: the program in order, by the separate kernels
  for (int i = 0; i < P->nin; i++) {
    i32_c(0); mem_op(W_I64_LOAD, (u32)(ks_slot(P->in[i]) + 40)); i64_c(BLS_P[5]); op(W_I64_LT_U);
    if (i) op(W_I32_AND);
  }
  op(W_I32_EQZ);
  open_if(WASM_VOID);
  for (int i = 0; i < P->n; i++) {
    FIns *I = &P->ins[i];
    if (I->op == FI_MUL) { i64_c(ks_slot(I->x)); i64_c(ks_slot(I->y)); i64_c(ks_slot(I->d)); call_fn(mont); }
    else if (I->op == FI_ADD) { i64_c(ks_slot(I->x)); i64_c(ks_slot(I->y)); i64_c(ks_slot(I->d)); call_fn(add); }
    else if (I->op == FI_SUB) { i64_c(ks_slot(I->x)); i64_c(ks_slot(I->y)); i64_c(ks_slot(I->d)); call_fn(sub); }
    else tower_neg(I->x, I->d, w, u, bo, s, z);
  }
  op(W_RETURN);
  close_blk();
  // all reduced: the additions as soon as their operands are ready, the products in threes
  bool ready[KS_SIZE / 48], done[FP_MAXI];
  memset(ready, 0, sizeof ready);
  memset(done, 0, sizeof done);
  for (int i = 0; i < P->nin; i++) ready[P->in[i]] = true;
  int left = P->n;
  while (left > 0) {
    for (bool more = true; more;) {
      more = false;
      for (int i = 0; i < P->n; i++) {
        FIns *I = &P->ins[i];
        if (done[i] || I->op == FI_MUL || !ready[I->x] || !ready[I->y]) continue;
        if (I->op == FI_ADD) { i64_c(ks_slot(I->x)); i64_c(ks_slot(I->y)); i64_c(ks_slot(I->d)); call_fn(add); }
        else if (I->op == FI_SUB) { i64_c(ks_slot(I->x)); i64_c(ks_slot(I->y)); i64_c(ks_slot(I->d)); call_fn(sub); }
        else tower_neg(I->x, I->d, w, u, bo, s, z);
        done[i] = ready[I->d] = more = true;
        left--;
      }
    }
    int R[FP_MAXI], nr = 0;
    for (int i = 0; i < P->n; i++) {
      FIns *I = &P->ins[i];
      if (!done[i] && I->op == FI_MUL && ready[I->x] && ready[I->y]) R[nr++] = i;
    }
    if (!nr && left) fatal("wasm: internal: tower kernel %d does not progress", k);
    int j = 0;
    if (opt_wasm_simd) {
      for (; nr - j >= 3; j += 3) {
        FIns *A = &P->ins[R[j]], *B = &P->ins[R[j + 1]], *C = &P->ins[R[j + 2]];
        i64_c(ks_slot(A->x)); i64_c(ks_slot(A->y)); i64_c(ks_slot(B->x)); i64_c(ks_slot(B->y));
        i64_c(ks_slot(C->x)); i64_c(ks_slot(C->y)); i64_c(ks_slot(A->d)); i64_c(ks_slot(B->d)); i64_c(ks_slot(C->d));
        call_fn(need_sub_named(&sub_mont381x3, 9, false, "sub_mont381x3"));
      }
      if (nr - j == 2) {
        FIns *A = &P->ins[R[j]], *B = &P->ins[R[j + 1]];
        i64_c(ks_slot(A->x)); i64_c(ks_slot(A->y)); i64_c(ks_slot(B->x)); i64_c(ks_slot(B->y));
        i64_c(ks_slot(A->d)); i64_c(ks_slot(B->d));
        call_fn(need_sub_named(&sub_mont381x2, 6, false, "sub_mont381x2"));
        j += 2;
      }
    }
    for (; j < nr; j++) { FIns *A = &P->ins[R[j]]; i64_c(ks_slot(A->x)); i64_c(ks_slot(A->y)); i64_c(ks_slot(A->d)); call_fn(mont); }
    for (int q = 0; q < nr; q++) { done[R[q]] = ready[P->ins[R[q]].d] = true; left--; }
  }
  finish_func(fidx);
}

// ------------------------------------------- the tower in limbs, reduced lazily (the default tower form)
// The fused tower kernels' reduced path in a form of its own: every value of the program is kept as
// thirteen 30-bit limbs in i64 words (a slot of 112 bytes in the LT area, limb 13 always zero so that
// SIMD128 can take the limbs in pairs), not reduced below p after each operation: an addition adds the
// limbs, a subtraction x - y adds a multiple of p whose limbs are each at least y's (so no limb goes
// below zero), a product (sub_lt1, sub_lt2, sub_lt3) takes one pass of carries over its operands and
// leaves its result's limbs normalized and its value below vx·vy·p/2^384 + p. Every value is then the
// field value plus some multiple of p; the outputs are brought below p at the end (sub_ltout), which
// gives the six words the definitions' reduced arithmetic gives. While the code is generated, every
// slot carries a bound on each limb and on its value (in units of p), and every column of every
// product a bound (cb_*): generation stops if any could reach 2^64, or a value 2^390.

#define LT_SLOT 112u
#define LT_NSLOT 192
#define LT_PACK 640u // the lanes' packed limbs (2 x 13 x 16 bytes) and the amem form's 13 words, before the slots
#define LT_SIZE (LT_PACK + LT_SLOT * LT_NSLOT)
#define LT_LIM ((1ull << 30) + 255) // a product's operands: every limb at most this after their pass
static u64 lt_base;
static int sub_lt1, sub_lt2, sub_lt3, sub_ltout, sub_ltred;
static u64 lt_addr(int phys) { return lt_base + LT_PACK + LT_SLOT * (u64)phys; }
enum { SV_I64X2_SUB = 0xD1, SV_STORE64_LANE = 0x5B };
static void v_store64_lane(u32 off, int lane) { simd(SV_STORE64_LANE); wasm_u32(&cur, 0); wasm_u32(&cur, off); buf_u8(&cur, (u8)lane); }

// The products: LT_ONE (px, py, po) in scalar code; LT_TWO (px0, py0, px1, py1, po0, po1) in the two
// lanes of SIMD128 (i64x2 columns, i64x2.extmul_low_i32x4_u products, as sub_mont381x2); LT_THREE
// (px0, py0, px1, py1, px2, py2, po0, po1, po2) the two lanes and a third product in scalar code, row
// for row beside them. Arguments are LT slots; an output may be an operand (all are read first). The
// rows are sub_mont381's (R = 2^384, the last reduction step 24 bits), so a result is (x·y + m·p)/2^384.
enum { LT_ONE, LT_TWO, LT_THREE };
// --kernel ltmul=FORM: how the tower in limbs takes its products. "three" (the default): two in SIMD128
// lanes and one in scalar code in one kernel; "three-amem": the same with the scalar product's first
// operand read from memory where used; "two": only the lane pairs (and single ones); "one": every
// product in scalar code (SIMD128 then only in the additions).
static int lt_group(void) {
  const char *f = wasm_kernel_form("ltmul");
  if (!f || intern(f) == intern("three") || intern(f) == intern("three-amem")) return 3;
  if (intern(f) == intern("two")) return 2;
  if (intern(f) == intern("one")) return 1;
  fatal("--kernel ltmul=%s: the forms are three, three-amem, two, one", f);
  return 3;
}
static bool lt_amem(void) { const char *f = wasm_kernel_form("ltmul"); return f && intern(f) == intern("three-amem"); }
static void gen_sub_lt(int fidx, int mode) {
  enum { L = 30, N = 13, LAST = 384 - (N - 1) * L };
  bool lanes = mode != LT_ONE, scal = mode != LT_TWO, amem = lt_amem() && scal;
  int np = mode == LT_ONE ? 3 : mode == LT_TWO ? 6 : 9;
  start_func(np, np);
  int vb = lanes ? kern_typed(0, 2 * N + 1 + 3) : 0;
  int VT[2 * N + 1], vm = vb + 2 * N + 1, vt = vm + 1, vp = vt + 1;
  for (int i = 0; i < 2 * N + 1; i++) VT[i] = vb + i;
  int px0 = 0, py0 = 1, px1 = 2, py1 = 3, px2 = -1, py2 = -1, po0 = -1, po1 = -1, po2 = -1;
  if (mode == LT_ONE) { px2 = 0; py2 = 1; po2 = 2; }
  else if (mode == LT_TWO) { po0 = 4; po1 = 5; }
  else { px2 = 4; py2 = 5; po0 = 6; po1 = 7; po2 = 8; }
  int a2[N], b2[N], T2[2 * N + 1], m2 = tmp_push(), x = tmp_push(), prev = tmp_push();
  for (int i = 0; i < N; i++) a2[i] = scal ? tmp_push() : -1, b2[i] = scal ? tmp_push() : -1;
  for (int i = 0; i < 2 * N + 1; i++) T2[i] = scal ? tmp_push() : -1;
  const u64 ML = (1ull << L) - 1;
  u32 PK = (u32)lt_base, YB = 16 * N;
  ColB CV, CS;
  cb_reset(&CV, "sub_lt lanes");
  cb_reset(&CS, "sub_lt scalar");
  // p's limbs in all four i32 lanes, then the masks and -p^-1 (as sub_mont381x2's table)
  u32 PT;
  {
    u8 tab[16 * (N + 4)];
    for (int j = 0; j < N; j++) { u64 pj = bls_limb(L, j); pj |= pj << 32; memcpy(tab + 16 * j, &pj, 8); memcpy(tab + 16 * j + 8, &pj, 8); }
    u64 cc[8] = {ML, ML, (1ull << LAST) - 1, (1ull << LAST) - 1, 0, 0, 0, 0};
    u64 i30 = bls_pinv(L) & 0xFFFFFFFFull, i24 = bls_pinv(LAST) & 0xFFFFFFFFull;
    cc[4] = cc[5] = i30 | i30 << 32;
    cc[6] = cc[7] = i24 | i24 << 32;
    memcpy(tab + 16 * N, cc, 64);
    PT = (u32)static_blob(tab, sizeof tab);
  }
#define LT_PT(off) do { i32_c(0); v_load(PT + (off)); } while (0)
  // the operands' pass of carries: n_0 = x_0 & ML, n_j = (x_j & ML) + (x_j-1 >> 30), n_12 = x_12 + (x_11 >> 30)
  if (lanes)
    for (int side = 0; side < 2; side++) {
      int p0 = side ? py0 : px0, p1 = side ? py1 : px1;
      for (int j = 0; j < N; j++) {
        lget(p1); op(W_I32_WRAP_I64); lget(p0); op(W_I32_WRAP_I64); v_load64_splat(8 * (u32)j);
        v_load64_lane(8 * (u32)j, 1);
        lset(vt);
        i32_c(0);
        lget(vt);
        if (j < N - 1) { LT_PT(16 * N); simd(SV_AND); }
        if (j) { lget(vp); i32_c(L); simd(SV_I64X2_SHR_U); simd(SV_I64X2_ADD); }
        v_narrow_low32();
        v_store(PK + (side ? YB : 0) + 16 * (u32)j);
        lget(vt); lset(vp);
      }
    }
  u32 AM = PK + 2 * YB; // amem: the scalar product's first operand, after its pass
  if (scal)
    for (int side = 0; side < 2; side++) {
      int p = side ? py2 : px2, *d = side ? b2 : a2;
      for (int j = 0; j < N; j++) {
        lget(p); load64_off(8 * (u32)j); lset(x);
        if (amem && !side) i32_c(0);
        lget(x);
        if (j < N - 1) { i64_c(ML); op(W_I64_AND); }
        if (j) { lget(prev); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); }
        if (amem && !side) mem_op(W_I64_STORE, AM + 8 * (u32)j);
        else lset(d[j]);
        lget(x); lset(prev);
      }
    }
  bool init[2 * N + 1], init2[2 * N + 1];
  memset(init, 0, sizeof init);
  memset(init2, 0, sizeof init2);
  for (int r = 0; r < N; r++) {
    int bits = r < N - 1 ? L : LAST;
    u64 mmax = (1ull << bits) - 1;
    if (lanes) {
      i32_c(0); v_load(PK + YB + 16 * (u32)r); lset(vt);
      for (int j = 0; j < N; j++) {
        int c = r + j;
        if (init[c]) lget(VT[c]);
        i32_c(0); v_load(PK + 16 * (u32)j);
        lget(vt);
        simd(SV_I64X2_EXTMUL_LOW_U);
        if (init[c]) simd(SV_I64X2_ADD);
        init[c] = true;
        lset(VT[c]);
        cb_prod(&CV, c, LT_LIM, LT_LIM);
      }
      lget(VT[r]); LT_PT(16 * N + (bits == L ? 32 : 48)); simd(SV_I32X4_MUL);
      LT_PT(16 * N + (bits == L ? 0 : 16)); simd(SV_AND); v_narrow_low32(); lset(vm);
      for (int j = 0; j < N; j++) {
        int c = r + j;
        lget(VT[c]); lget(vm); LT_PT(16 * (u32)j); simd(SV_I64X2_EXTMUL_LOW_U); simd(SV_I64X2_ADD); lset(VT[c]);
        cb_prod(&CV, c, mmax, bls_limb(L, j));
      }
      if (r < N - 1) { lget(VT[r + 1]); lget(VT[r]); i32_c(L); simd(SV_I64X2_SHR_U); simd(SV_I64X2_ADD); lset(VT[r + 1]); cb_carry(&CV, r + 1, r); }
      if (r == 6)
        for (int c = r + 1; c < r + N; c++) {
          lget(VT[c]); i32_c(L); simd(SV_I64X2_SHR_U);
          if (init[c + 1]) { lget(VT[c + 1]); simd(SV_I64X2_ADD); }
          init[c + 1] = true;
          lset(VT[c + 1]);
          cb_carry(&CV, c + 1, c);
          lget(VT[c]); LT_PT(16 * N); simd(SV_AND); lset(VT[c]);
          cb_mask(&CV, c);
        }
    }
    if (scal) {
      for (int j = 0; j < N; j++) {
        int c = r + j;
        if (init2[c]) lget(T2[c]);
        if (amem) { i32_c(0); mem_op(W_I64_LOAD, AM + 8 * (u32)j); } else lget(a2[j]);
        lget(b2[r]); op(W_I64_MUL);
        if (init2[c]) op(W_I64_ADD);
        init2[c] = true;
        lset(T2[c]);
        cb_prod(&CS, c, LT_LIM, LT_LIM);
      }
      lget(T2[r]); i64_c(bls_pinv(bits)); op(W_I64_MUL); i64_c(mmax); op(W_I64_AND); lset(m2);
      for (int j = 0; j < N; j++) {
        int c = r + j;
        lget(T2[c]); lget(m2); i64_c(bls_limb(L, j)); op(W_I64_MUL); op(W_I64_ADD); lset(T2[c]);
        cb_prod(&CS, c, mmax, bls_limb(L, j));
      }
      if (r < N - 1) { lget(T2[r + 1]); lget(T2[r]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); lset(T2[r + 1]); cb_carry(&CS, r + 1, r); }
      if (r == 6)
        for (int c = r + 1; c < r + N; c++) {
          lget(T2[c]); i64_c(L); op(W_I64_SHR_U);
          if (init2[c + 1]) { lget(T2[c + 1]); op(W_I64_ADD); }
          init2[c + 1] = true;
          lset(T2[c + 1]);
          cb_carry(&CS, c + 1, c);
          lget(T2[c]); i64_c(ML); op(W_I64_AND); lset(T2[c]);
          cb_mask(&CS, c);
        }
    }
  }
  // columns 12..25 normalized (column 12's low 24 bits are zero), then shifted down 24 bits into the
  // output's thirteen limbs; its limb 13 zero
  if (lanes) {
    int *C = VT + (N - 1);
    v_const2(0, 0); lset(C[N]);
    for (int i = 0; i < N; i++) {
      lget(C[i + 1]); lget(C[i]); i32_c(L); simd(SV_I64X2_SHR_U); simd(SV_I64X2_ADD); lset(C[i + 1]);
      cb_carry(&CV, N - 1 + i + 1, N - 1 + i);
      lget(C[i]); LT_PT(16 * N); simd(SV_AND); lset(C[i]);
      cb_mask(&CV, N - 1 + i);
    }
    for (int j = 0; j < N; j++) {
      lget(C[j]); i32_c(LAST); simd(SV_I64X2_SHR_U);
      lget(C[j + 1]); i32_c(L - LAST); simd(SV_I64X2_SHL); LT_PT(16 * N); simd(SV_AND);
      simd(SV_OR); lset(vt);
      lget(po0); op(W_I32_WRAP_I64); lget(vt); v_store64_lane(8 * (u32)j, 0);
      lget(po1); op(W_I32_WRAP_I64); lget(vt); v_store64_lane(8 * (u32)j, 1);
    }
    lget(po0); op(W_I32_WRAP_I64); i64_c(0); mem_op(W_I64_STORE, 8 * N);
    lget(po1); op(W_I32_WRAP_I64); i64_c(0); mem_op(W_I64_STORE, 8 * N);
  }
  if (scal) {
    int *C = T2 + (N - 1);
    i64_c(0); lset(C[N]);
    for (int i = 0; i < N; i++) {
      lget(C[i + 1]); lget(C[i]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); lset(C[i + 1]);
      cb_carry(&CS, N - 1 + i + 1, N - 1 + i);
      lget(C[i]); i64_c(ML); op(W_I64_AND); lset(C[i]);
      cb_mask(&CS, N - 1 + i);
    }
    for (int j = 0; j < N; j++) {
      lget(po2); op(W_I32_WRAP_I64);
      lget(C[j]); i64_c(LAST); op(W_I64_SHR_U);
      lget(C[j + 1]); i64_c(L - LAST); op(W_I64_SHL); i64_c(ML); op(W_I64_AND);
      op(W_I64_OR); mem_op(W_I64_STORE, 8 * (u32)j);
    }
    lget(po2); op(W_I32_WRAP_I64); i64_c(0); mem_op(W_I64_STORE, 8 * N);
  }
#undef LT_PT
  finish_func(fidx);
}

// (pin: an LT slot whose value V is below 2^390, any limbs below 2^62; pout: six words) -> V mod p, reduced:
// the limbs normalized; q = floor(V / 2^330) / (floor(p / 2^330) + 1), at most floor(V/p) and at least
// floor(V/p) - 1, so V - q·p is below 2p (signed carries, then normalized); p off unless that borrows.
static void gen_sub_ltout_or_red(int fidx, bool red);
static void gen_sub_ltout(int fidx) { gen_sub_ltout_or_red(fidx, false); }
// (pin, pout: LT slots) the same, below 2p and normalized (not reduced below p), as limbs at pout
static void gen_sub_ltred(int fidx) { gen_sub_ltout_or_red(fidx, true); }
static void gen_sub_ltout_or_red(int fidx, bool red) {
  enum { L = 30, N = 13 };
  start_func(2, 2);
  int pin = 0, pout = 1;
  int l[N], w[6], u[6], s = tmp_push(), borrow = tmp_push(), q = tmp_push();
  for (int i = 0; i < N; i++) l[i] = tmp_push();
  for (int i = 0; i < 6; i++) w[i] = tmp_push(), u[i] = tmp_push();
  const u64 ML = (1ull << L) - 1;
  u64 p60 = BLS_P[5] >> 10; // floor(p / 2^330)
  for (int i = 0; i < N; i++) { lget(pin); load64_off(8 * (u32)i); lset(l[i]); }
  for (int i = 0; i < N - 1; i++) {
    lget(l[i + 1]); lget(l[i]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); lset(l[i + 1]);
    lget(l[i]); i64_c(ML); op(W_I64_AND); lset(l[i]);
  }
  lget(l[N - 1]); i64_c(L); op(W_I64_SHL); lget(l[N - 2]); op(W_I64_OR); i64_c(p60 + 1); op(W_I64_DIV_U); lset(q);
  for (int i = 0; i < N; i++) { lget(l[i]); lget(q); i64_c(bls_limb(L, i)); op(W_I64_MUL); op(W_I64_SUB); lset(l[i]); }
  for (int i = 0; i < N - 1; i++) {
    lget(l[i + 1]); lget(l[i]); i64_c(L); op(W_I64_SHR_S); op(W_I64_ADD); lset(l[i + 1]);
    lget(l[i]); i64_c(ML); op(W_I64_AND); lset(l[i]);
  }
  if (red) {
    for (int i = 0; i < N; i++) { lget(pout); op(W_I32_WRAP_I64); lget(l[i]); mem_op(W_I64_STORE, 8 * (u32)i); }
    lget(pout); op(W_I32_WRAP_I64); i64_c(0); mem_op(W_I64_STORE, 8 * N);
    finish_func(fidx);
    return;
  }
  emit_pack_words(l, N, L, 0, w);
  emit_store_minus_p(w, u, s, borrow, pout, 0);
  finish_func(fidx);
}

// A slot's bounds: each limb's, and the value's in units of p.
typedef struct { u64 l[14]; double v; } LBnd;
static double lt_p_over_r(void) { return ((double)BLS_P[5] + 1.0) / 18446744073709551616.0; } // p / 2^384, rounded up
static double lt_vlimit(void) { return 64.0 / (((double)BLS_P[5] + 1.0) / 18446744073709551616.0) * (1.0 - 1e-9); } // 2^390 / p, rounded down
// k·p in thirteen 30-bit limbs (k below 2^9)
static void lt_kp(int k, u64 *kl) {
  u64 wv[7];
  u128 c = 0;
  for (int i = 0; i < 6; i++) { c += (u128)BLS_P[i] * (u64)k; wv[i] = (u64)c; c >>= 64; }
  wv[6] = (u64)c;
  for (int i = 0; i < 13; i++) {
    int bit = 30 * i, wi = bit / 64, sh = bit % 64;
    u64 v = wv[wi] >> sh;
    if (sh && sh + 30 > 64 && wi + 1 < 7) v |= wv[wi + 1] << (64 - sh);
    kl[i] = v & ((1ull << 30) - 1);
  }
  kl[13] = 0;
}
// A multiple k·p of p as limbs K with K_i at least need_i (borrowing from the next limb up), k the
// smallest from at least kmin for which that works.
static int lt_kp_cover(double kmin, const u64 *need, u64 *K) {
  for (int k = (int)kmin < 1 ? 1 : (int)kmin; k < 600; k++) {
    if ((double)k < kmin) continue;
    u64 kl[14];
    lt_kp(k, kl);
    i64 t[14];
    for (int i = 0; i < 14; i++) t[i] = (i64)kl[i];
    bool ok = true;
    for (int i = 0; i < 12 && ok; i++) {
      if (t[i] < (i64)need[i]) {
        i64 b = ((i64)need[i] - t[i] + (1ll << 30) - 1) >> 30;
        t[i] += b << 30;
        t[i + 1] -= b;
      }
    }
    if (t[12] < (i64)need[12] || need[13] != 0) ok = false;
    if (!ok) continue;
    for (int i = 0; i < 14; i++) K[i] = (u64)t[i];
    return k;
  }
  fatal("wasm: internal: no multiple of p covers a subtraction's limbs (value %.1f p, limbs %llx %llx .. %llx)", kmin,
        (unsigned long long)need[0], (unsigned long long)need[1], (unsigned long long)need[12]);
  return 0;
}
// limb 12 times 2^360 is at most the value (no limb is negative): below v·(p5 + 1)·2^320
static void lt_cap_top(LBnd *B) {
  double top = B->v * (((double)BLS_P[5] + 1.0) / 18446744073709551616.0) * 16777216.0 + 1.0;
  if (top < (double)B->l[12]) B->l[12] = (u64)top;
}
// the bounds after a pass of carries: n_0 = x_0 & ML, n_j = (x_j & ML) + (x_j-1 >> 30), n_12 = x_12 + (x_11 >> 30)
static void lt_pass_bounds(LBnd *B) {
  const u64 ML = (1ull << 30) - 1;
  u64 o[14];
  memcpy(o, B->l, sizeof o);
  B->l[0] = o[0] < ML ? o[0] : ML;
  for (int i = 1; i < 12; i++) B->l[i] = (o[i] < ML ? o[i] : ML) + (o[i - 1] >> 30);
  B->l[12] = o[12] + (o[11] >> 30);
  lt_cap_top(B);
}
static void lt_bound_check(const LBnd *B, const char *what) {
  for (int i = 0; i < 14; i++) if (B->l[i] >> 62) fatal("wasm: internal: tower in limbs: %s: a limb can reach 2^62", what);
  if (B->v >= lt_vlimit()) fatal("wasm: internal: tower in limbs: %s: a value can reach 2^390", what);
}
// a product's operand after its pass of carries: every limb within LT_LIM
static void lt_operand_check(const LBnd *B) {
  const u64 ML = (1ull << 30) - 1;
  for (int i = 0; i < 13; i++) {
    u64 n = i == 0 ? (B->l[0] < ML ? B->l[0] : ML) : (i < 12 && B->l[i] > ML ? ML : B->l[i]) + (B->l[i - 1] >> 30);
    if (i == 12) {
      // n_12·2^360 is at most the value, below v·p < v·(p5 + 1)·2^320
      double top = B->v * (((double)BLS_P[5] + 1.0) / 18446744073709551616.0) * 16777216.0;
      if ((double)n > top + 1.0) n = (u64)(top + 1.0);
    }
    if (n > LT_LIM) fatal("wasm: internal: tower in limbs: a product's operand limb %d can exceed 2^30 + 255", i);
  }
}
// K, a multiple of p as limbs, in the data segment (shared by equal ones); its address
static u64 lt_cseen[64][14], lt_cat[64];
static int lt_nconst; // reset per module
static u64 lt_const_addr(const u64 *K) {
  for (int i = 0; i < lt_nconst; i++) if (!memcmp(lt_cseen[i], K, sizeof lt_cseen[i])) return lt_cat[i];
  u8 b[112];
  memcpy(b, K, 112);
  u64 a = static_blob(b, 112);
  if (lt_nconst < 64) { memcpy(lt_cseen[lt_nconst], K, sizeof lt_cseen[lt_nconst]); lt_cat[lt_nconst++] = a; }
  return a;
}

typedef struct { int n; short ins[3]; } LStep; // n = 0: one addition, subtraction or negation; 1..3 products
static void gen_sub_tower_lt(int fidx, int k) {
  FProg *P = tower_prog(k);
  start_func(0, 0);
  int DV[8], dl[13], npass = 0, nred = 0, nmul = 0;
  for (int i = 0; i < P->n; i++) nmul += P->ins[i].op == FI_MUL;
  if (opt_wasm_simd) { int vb = kern_typed(0, 8); for (int j = 0; j < 8; j++) DV[j] = vb + j; }
  int w[6], u[6], bo = tmp_push(), s = tmp_push(), z = tmp_push();
  for (int j = 0; j < 13; j++) dl[j] = tmp_push();
  for (int i = 0; i < 6; i++) w[i] = tmp_push(), u[i] = tmp_push();
  int mont = need_sub_named(&sub_mont381, 3, false, "sub_mont381");
  int add = need_sub_named(&sub_add381, 3, false, "sub_add381"), sub = need_sub_named(&sub_sub381, 3, false, "sub_sub381");
  // any operand not reduced: the program in order, by the separate kernels
  for (int i = 0; i < P->nin; i++) {
    i32_c(0); mem_op(W_I64_LOAD, (u32)(ks_slot(P->in[i]) + 40)); i64_c(BLS_P[5]); op(W_I64_LT_U);
    if (i) op(W_I32_AND);
  }
  op(W_I32_EQZ);
  open_if(WASM_VOID);
  for (int i = 0; i < P->n; i++) {
    FIns *I = &P->ins[i];
    if (I->op == FI_MUL) { i64_c(ks_slot(I->x)); i64_c(ks_slot(I->y)); i64_c(ks_slot(I->d)); call_fn(mont); }
    else if (I->op == FI_ADD) { i64_c(ks_slot(I->x)); i64_c(ks_slot(I->y)); i64_c(ks_slot(I->d)); call_fn(add); }
    else if (I->op == FI_SUB) { i64_c(ks_slot(I->x)); i64_c(ks_slot(I->y)); i64_c(ks_slot(I->d)); call_fn(sub); }
    else tower_neg(I->x, I->d, w, u, bo, s, z);
  }
  op(W_RETURN);
  close_blk();

  // the order: additions as soon as their operands are ready, the products in threes (two with SIMD128
  // lanes, one in scalar code) or, without --simd, one at a time
  static LStep steps[FP_MAXI];
  int nst = 0;
  {
    bool ready[KS_SIZE / 48], done[FP_MAXI];
    memset(ready, 0, sizeof ready);
    memset(done, 0, sizeof done);
    for (int i = 0; i < P->nin; i++) ready[P->in[i]] = true;
    int left = P->n;
    while (left > 0) {
      for (bool more = true; more;) {
        more = false;
        for (int i = 0; i < P->n; i++) {
          FIns *I = &P->ins[i];
          if (done[i] || I->op == FI_MUL || !ready[I->x] || !ready[I->y]) continue;
          steps[nst++] = (LStep){0, {(short)i, 0, 0}};
          done[i] = ready[I->d] = more = true;
          left--;
        }
      }
      int Rr[FP_MAXI], nr = 0;
      for (int i = 0; i < P->n; i++) {
        FIns *I = &P->ins[i];
        if (!done[i] && I->op == FI_MUL && ready[I->x] && ready[I->y]) Rr[nr++] = i;
      }
      if (!nr && left) fatal("wasm: internal: tower kernel %d does not progress", k);
      int g = opt_wasm_simd ? lt_group() : 1;
      for (int j = 0; j < nr; j += g) {
        LStep st = {nr - j < g ? nr - j : g, {0, 0, 0}};
        for (int q = 0; q < st.n; q++) st.ins[q] = (short)Rr[j + q];
        steps[nst++] = st;
      }
      for (int q = 0; q < nr; q++) { done[Rr[q]] = ready[P->ins[Rr[q]].d] = true; left--; }
    }
  }
  // each value's last use, then a slot of the LT area for each while it is live
  int nv = P->nslots;
  int *last = xalloc(sizeof(int) * (u64)nv), *phys = xalloc(sizeof(int) * (u64)nv);
  LBnd *B = xalloc(sizeof(LBnd) * (u64)nv);
  for (int v = 0; v < nv; v++) last[v] = -1, phys[v] = -1;
  for (int si = 0; si < nst; si++) {
    int cnt = steps[si].n ? steps[si].n : 1;
    for (int q = 0; q < cnt; q++) { FIns *I = &P->ins[steps[si].ins[q]]; last[I->x] = last[I->y] = si; }
  }
  for (int i = 0; i < P->nout; i++) last[P->out[i]] = nst;
  bool used[LT_NSLOT];
  memset(used, 0, sizeof used);
#define LT_ALLOC(v) do { int f_ = 0; while (f_ < LT_NSLOT && used[f_]) f_++; \
    if (f_ == LT_NSLOT) fatal("wasm: internal: tower kernel %d needs more than %d slots", k, LT_NSLOT); \
    used[f_] = true; phys[v] = f_; } while (0)
  // the operands into limbs
  const u64 ML = (1ull << 30) - 1;
  for (int i = 0; i < P->nin; i++) {
    int v = P->in[i];
    if (phys[v] >= 0) continue;
    LT_ALLOC(v);
    for (int j = 0; j < 6; j++) { i32_c(0); mem_op(W_I64_LOAD, (u32)(ks_slot(v) + 8 * (u32)j)); lset(w[j]); }
    u32 at = (u32)lt_addr(phys[v]);
    for (int j = 0; j < 13; j++) { i32_c(0); emit_limb_of_words(w, 30, j); mem_op(W_I64_STORE, at + 8 * (u32)j); }
    i32_c(0); i64_c(0); mem_op(W_I64_STORE, at + 104);
    for (int j = 0; j < 12; j++) B[v].l[j] = ML;
    B[v].l[12] = bls_limb(30, 12);
    B[v].l[13] = 0;
    B[v].v = 1.0;
  }
  for (int si = 0; si < nst; si++) {
    LStep *st = &steps[si];
    int cnt = st->n ? st->n : 1;
    for (int q = 0; q < cnt; q++) LT_ALLOC(P->ins[st->ins[q]].d);
    if (st->n == 0) {
      FIns *I = &P->ins[st->ins[0]];
      u32 X = (u32)lt_addr(phys[I->x]), Y = (u32)lt_addr(phys[I->y]), D = (u32)lt_addr(phys[I->d]);
      LBnd *bx = &B[I->x], *by = &B[I->y], *bd = &B[I->d];
      u64 K[14];
      memset(K, 0, sizeof K);
      int kk = 0;
      if (I->op == FI_SUB) kk = lt_kp_cover(by->v, by->l, K);
      else if (I->op == FI_NEG) kk = lt_kp_cover(bx->v, bx->l, K);
      LBnd nb;
      for (int j = 0; j < 14; j++) {
        if (I->op == FI_ADD) nb.l[j] = bx->l[j] + by->l[j];
        else if (I->op == FI_SUB) nb.l[j] = bx->l[j] + K[j];
        else nb.l[j] = K[j];
      }
      nb.v = I->op == FI_ADD ? bx->v + by->v : I->op == FI_SUB ? bx->v + kk : (double)kk;
      lt_cap_top(&nb);
      lt_bound_check(&nb, "an addition");
      // a pass of carries when a limb could reach 2^36 (a product's operands must stay below 2^38)
      bool pass = false;
      for (int j = 0; j < 13; j++) if (nb.l[j] >> 36) pass = true;
      if (pass) { lt_pass_bounds(&nb); npass++; }
      u64 KA = I->op == FI_ADD ? 0 : lt_const_addr(K);
      if (opt_wasm_simd) {
        for (int j = 0; j < 7; j++) {
          if (I->op == FI_NEG) { i32_c(0); v_load((u32)KA + 16 * (u32)j); i32_c(0); v_load(X + 16 * (u32)j); simd(SV_I64X2_SUB); }
          else {
            i32_c(0); v_load(X + 16 * (u32)j);
            if (I->op == FI_SUB) { i32_c(0); v_load((u32)KA + 16 * (u32)j); simd(SV_I64X2_ADD); }
            i32_c(0); v_load(Y + 16 * (u32)j);
            simd(I->op == FI_ADD ? SV_I64X2_ADD : SV_I64X2_SUB);
          }
          if (pass) lset(DV[j]);
          else { lset(DV[7]); i32_c(0); lget(DV[7]); v_store(D + 16 * (u32)j); }
        }
        if (pass) {
          // pair j's limbs (2j, 2j+1) take the carries of limbs 2j-1 and 2j: from the top pair down, so each
          // reads its neighbour below before that changes; limb 12 keeps its high bits, limb 13 stays zero
          static const u8 sh[16] = {8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23};
          for (int j = 6; j >= 0; j--) {
            if (j) lget(DV[j - 1]); else v_const2(0, 0);
            lget(DV[j]);
            simd(SV_SHUFFLE); buf_put(&cur, sh, 16);
            i32_c(30); simd(SV_I64X2_SHR_U);
            if (j == 6) { v_const2(~0ull, 0); simd(SV_AND); lget(DV[j]); simd(SV_I64X2_ADD); }
            else { lget(DV[j]); v_const2(ML, ML); simd(SV_AND); simd(SV_I64X2_ADD); }
            lset(DV[j]);
          }
          for (int j = 0; j < 7; j++) { i32_c(0); lget(DV[j]); v_store(D + 16 * (u32)j); }
        }
      } else {
        for (int j = 0; j < 13; j++) {
          if (I->op == FI_NEG) { i64_c(K[j]); i32_c(0); mem_op(W_I64_LOAD, X + 8 * (u32)j); op(W_I64_SUB); }
          else {
            i32_c(0); mem_op(W_I64_LOAD, X + 8 * (u32)j);
            if (I->op == FI_SUB) { i64_c(K[j]); op(W_I64_ADD); }
            i32_c(0); mem_op(W_I64_LOAD, Y + 8 * (u32)j);
            op(I->op == FI_ADD ? W_I64_ADD : W_I64_SUB);
          }
          if (pass) lset(dl[j]);
          else { lset(dl[0]); i32_c(0); lget(dl[0]); mem_op(W_I64_STORE, D + 8 * (u32)j); }
        }
        if (pass) {
          for (int j = 12; j >= 1; j--) {
            lget(dl[j]);
            if (j < 12) { i64_c(ML); op(W_I64_AND); }
            lget(dl[j - 1]); i64_c(30); op(W_I64_SHR_U); op(W_I64_ADD); lset(dl[j]);
          }
          lget(dl[0]); i64_c(ML); op(W_I64_AND); lset(dl[0]);
          for (int j = 0; j < 13; j++) { i32_c(0); lget(dl[j]); mem_op(W_I64_STORE, D + 8 * (u32)j); }
        }
        i32_c(0); i64_c(0); mem_op(W_I64_STORE, D + 104);
      }
      // a value that could grow too far: brought below 2p (sub_ltred), its limbs normalized
      if (nb.v > 40.0) {
        i64_c(D); i64_c(D); call_fn(need_sub(&sub_ltred, 2, false));
        for (int j = 0; j < 13; j++) nb.l[j] = ML;
        nb.l[13] = 0;
        nb.v = 2.0;
        lt_cap_top(&nb);
        nred++;
      }
      *bd = nb;
    } else {
      for (int q = 0; q < st->n; q++) {
        FIns *I = &P->ins[st->ins[q]];
        lt_operand_check(&B[I->x]);
        lt_operand_check(&B[I->y]);
        LBnd nb;
        for (int j = 0; j < 13; j++) nb.l[j] = ML;
        nb.l[13] = 0;
        nb.v = B[I->x].v * B[I->y].v * lt_p_over_r() * (1.0 + 1e-12) + 1.0;
        lt_cap_top(&nb);
        lt_bound_check(&nb, "a product");
        B[I->d] = nb;
      }
      FIns *I0 = &P->ins[st->ins[0]], *I1 = &P->ins[st->ins[1]], *I2 = &P->ins[st->ins[2]];
      if (st->n == 3) {
        i64_c(lt_addr(phys[I0->x])); i64_c(lt_addr(phys[I0->y])); i64_c(lt_addr(phys[I1->x])); i64_c(lt_addr(phys[I1->y]));
        i64_c(lt_addr(phys[I2->x])); i64_c(lt_addr(phys[I2->y]));
        i64_c(lt_addr(phys[I0->d])); i64_c(lt_addr(phys[I1->d])); i64_c(lt_addr(phys[I2->d]));
        call_fn(need_sub(&sub_lt3, 9, false));
      } else if (st->n == 2) {
        i64_c(lt_addr(phys[I0->x])); i64_c(lt_addr(phys[I0->y])); i64_c(lt_addr(phys[I1->x])); i64_c(lt_addr(phys[I1->y]));
        i64_c(lt_addr(phys[I0->d])); i64_c(lt_addr(phys[I1->d]));
        call_fn(need_sub(&sub_lt2, 6, false));
      } else {
        i64_c(lt_addr(phys[I0->x])); i64_c(lt_addr(phys[I0->y])); i64_c(lt_addr(phys[I0->d]));
        call_fn(need_sub(&sub_lt1, 3, false));
      }
    }
    // slots whose value is not used again
    for (int q = 0; q < cnt; q++) {
      FIns *I = &P->ins[st->ins[q]];
      int vs[3] = {I->x, I->y, I->d};
      for (int t = 0; t < 3; t++) {
        int v = vs[t];
        if (phys[v] >= 0 && last[v] <= si && used[phys[v]]) { used[phys[v]] = false; }
      }
    }
  }
#undef LT_ALLOC
  // the results, reduced, into their six-word slots
  for (int i = 0; i < P->nout; i++) {
    int v = P->out[i];
    lt_bound_check(&B[v], "a result");
    i64_c(lt_addr(phys[v])); i64_c(ks_slot(v)); call_fn(need_sub(&sub_ltout, 2, false));
  }
  if (opt_verbose) {
    Buf b = {0};
    buf_fmt(&b, "leanc: %s: %d products, %d steps, %d passes of carries, %d reductions below 2p\n", tower_name(k), nmul, nst, npass, nred);
    plat_write(2, b.p, b.len);
  }
  finish_func(fidx);
}

// Fast.addMod381 and Fast.subMod381 without a branch on the outcome: a + b with p taken off unless
// that borrows (a select per word), a - b with p added under a mask of the borrow.
static void gen_sub_addsub381_v2(int fidx, bool is_sub) {
  start_func(3, 3);
  int pa = 0, pb = 1, pout = 2;
  int r[6], u[6], c = tmp_push(), s = tmp_push(), b = tmp_push(), la = tmp_push(), mask = tmp_push();
  for (int i = 0; i < 6; i++) r[i] = tmp_push(), u[i] = tmp_push();
  if (!is_sub) {
    i64_c(0); lset(c);
    for (int i = 0; i < 6; i++) {
      lget(pa); load64_off((u32)(8 * i));
      lget(pb); load64_off((u32)(8 * i)); ltee(b);
      op(W_I64_ADD); ltee(s);
      lget(c); op(W_I64_ADD); lset(r[i]);
      if (i < 5) {
        lget(s); lget(b); op(W_I64_LT_U);
        lget(r[i]); lget(c); op(W_I64_LT_U);
        op(W_I32_ADD); op(W_I64_EXTEND_I32_U); lset(c);
      }
    }
    emit_store_minus_p(r, u, s, c, pout, 0);
  } else {
    i64_c(0); lset(c);
    for (int i = 0; i < 6; i++) {
      lget(pa); load64_off((u32)(8 * i)); ltee(la);
      lget(pb); load64_off((u32)(8 * i)); ltee(b);
      op(W_I64_SUB); ltee(s);
      lget(c); op(W_I64_SUB); lset(r[i]);
      lget(la); lget(b); op(W_I64_LT_U);
      lget(s); lget(c); op(W_I64_LT_U);
      op(W_I32_OR); op(W_I64_EXTEND_I32_U); lset(c);
    }
    // mask = all ones if it borrowed; r + (p & mask), carries as in the sum
    i64_c(0); lget(c); op(W_I64_SUB); lset(mask);
    i64_c(0); lset(c);
    for (int i = 0; i < 6; i++) {
      lget(r[i]); i64_c(BLS_P[i]); lget(mask); op(W_I64_AND); ltee(b);
      op(W_I64_ADD); ltee(s);
      lget(c); op(W_I64_ADD); lset(u[i]);
      if (i < 5) {
        lget(s); lget(b); op(W_I64_LT_U);
        lget(u[i]); lget(c); op(W_I64_LT_U);
        op(W_I32_ADD); op(W_I64_EXTEND_I32_U); lset(c);
      }
      lget(pout); op(W_I32_WRAP_I64); lget(u[i]); mem_op(W_I64_STORE, (u32)(8 * i));
    }
  }
  finish_func(fidx);
}

// ------------------------------------------------- Bls.Fp.pow: exponentiation in thirteen limbs
// The base field in a form of its own, inside one kernel: thirteen 30-bit limbs (i64 words), Montgomery
// with R' = 2^390, values kept below 2p rather than reduced after every product. Fp's own form is
// R = 2^384, so a value enters multiplied by 2^396 mod p (a·2^6) and leaves multiplied by 2^384 mod p
// (x·2^-6), then is reduced below p: the field element Fp.pow's Lean definition computes, reduced, so the
// same six words.

// 2^k mod p as six words
static void bls_pow2_mod(int k, u64 *x) {
  memset(x, 0, 48);
  x[0] = 1;
  for (int i = 0; i < k; i++) {
    u64 c = 0;
    for (int w = 0; w < 6; w++) { u64 n = (x[w] << 1) | c; c = x[w] >> 63; x[w] = n; }
    // x >= p ? x - p
    bool ge = true;
    for (int w = 5; w >= 0; w--) { if (x[w] != BLS_P[w]) { ge = x[w] > BLS_P[w]; break; } }
    if (ge) {
      u64 b = 0;
      for (int w = 0; w < 6; w++) { u64 d = x[w] - BLS_P[w] - b; b = (x[w] < BLS_P[w]) || (x[w] - BLS_P[w] < b); x[w] = d; }
    }
  }
}
// thirteen 30-bit limbs of six words, as a data-segment table; its address
static u64 limbs_blob(const u64 *x) {
  u8 tab[8 * 13];
  for (int i = 0; i < 13; i++) {
    int bit = 30 * i, k = bit / 64, sh = bit % 64;
    u64 v = x[k] >> sh;
    if (sh + 30 > 64 && k + 1 < 6) v |= x[k + 1] << (64 - sh);
    v &= (1ull << 30) - 1;
    memcpy(tab + 8 * i, &v, 8);
  }
  return static_blob(tab, sizeof tab);
}

// (pa, pb, pout: thirteen limbs each, below 2p) -> a·b/2^390 mod p, below 2p, at pout (which may be pa or
// pb: both are read before it is written). The rows of the 30-bit kernel above, with a thirteenth full row.
static void gen_sub_montl(int fidx) {
  enum { L = 30, N = 13 };
  // --kernel montl=FORM: "chain" (the default), a's limbs in locals and the carries after row 6 one after
  // another; "locals", those carries side by side; "amem", a's limbs read from pa where used, the carries
  // side by side; "amem-chain", a from pa and the carries one after another
  const char *f = wasm_kernel_form("montl");
  bool a_mem = false, chain = false;
  if (!f || intern(f) == intern("chain")) chain = true;
  else if (intern(f) == intern("locals")) {}
  else if (intern(f) == intern("amem")) a_mem = true;
  else if (intern(f) == intern("amem-chain")) a_mem = chain = true;
  else fatal("--kernel montl=%s: the forms are locals, amem, chain, amem-chain", f);
  start_func(3, 3);
  int pa = 0, pb = 1, pout = 2;
  int a[N], T[2 * N + 1], cs[N];
  for (int i = 0; i < N; i++) a[i] = a_mem ? -1 : tmp_push(), cs[i] = chain ? -1 : tmp_push();
  for (int i = 0; i < 2 * N + 1; i++) T[i] = tmp_push();
  int m = tmp_push(), br = tmp_push();
  const u64 ML = (1ull << L) - 1;
  ColB CB;
  cb_reset(&CB, "sub_montl");
  if (!a_mem) for (int i = 0; i < N; i++) { lget(pa); load64_off(8 * (u32)i); lset(a[i]); }
  bool init[2 * N + 1];
  memset(init, 0, sizeof init);
  for (int r = 0; r < N; r++) {
    lget(pb); load64_off(8 * (u32)r); lset(br);
    for (int j = 0; j < N; j++) {
      int c = r + j;
      if (init[c]) lget(T[c]);
      if (a_mem) { lget(pa); load64_off(8 * (u32)j); } else lget(a[j]);
      lget(br); op(W_I64_MUL);
      if (init[c]) op(W_I64_ADD);
      init[c] = true;
      lset(T[c]);
      cb_prod(&CB, c, ML, ML); // thirteen normalized limbs (values below 2p)
    }
    lget(T[r]); i64_c(bls_pinv(L)); op(W_I64_MUL); i64_c(ML); op(W_I64_AND); lset(m);
    for (int j = 0; j < N; j++) {
      int c = r + j;
      lget(T[c]); lget(m); i64_c(bls_limb(L, j)); op(W_I64_MUL); op(W_I64_ADD); lset(T[c]);
      cb_prod(&CB, c, ML, bls_limb(L, j));
    }
    lget(T[r + 1]); lget(T[r]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); lset(T[r + 1]);
    cb_carry(&CB, r + 1, r);
    if (r == 6 && chain) {
      for (int c = r + 1; c < r + N; c++) {
        if (init[c + 1]) { lget(T[c + 1]); lget(T[c]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); }
        else { lget(T[c]); i64_c(L); op(W_I64_SHR_U); init[c + 1] = true; }
        lset(T[c + 1]);
        cb_carry(&CB, c + 1, c);
        lget(T[c]); i64_c(ML); op(W_I64_AND); lset(T[c]);
        cb_mask(&CB, c);
      }
    } else if (r == 6) {
      u128 carry[N];
      for (int c = r + 1; c < r + N; c++) {
        lget(T[c]); i64_c(L); op(W_I64_SHR_U); lset(cs[c - r - 1]);
        lget(T[c]); i64_c(ML); op(W_I64_AND); lset(T[c]);
        carry[c - r - 1] = CB.b[c] >> 30;
        cb_mask(&CB, c);
      }
      for (int c = r + 2; c <= r + N; c++) {
        if (init[c]) { lget(T[c]); lget(cs[c - r - 2]); op(W_I64_ADD); lset(T[c]); }
        else { lget(cs[c - r - 2]); lset(T[c]); init[c] = true; }
        CB.b[c] += carry[c - r - 2];
        cb_check(&CB, c);
      }
    }
  }
  // the result is columns 13..25, normalized
  for (int c = N; c < 2 * N; c++) {
    if (c + 1 < 2 * N) { lget(T[c + 1]); lget(T[c]); i64_c(L); op(W_I64_SHR_U); op(W_I64_ADD); lset(T[c + 1]); cb_carry(&CB, c + 1, c); }
    lget(pout); op(W_I32_WRAP_I64); lget(T[c]); i64_c(ML); op(W_I64_AND); mem_op(W_I64_STORE, 8 * (u32)(c - N));
  }
  finish_func(fidx);
}

// The page between the allocator's free lists and the Fp2 temporaries: a table of a^1..a^15 (fifteen of 104
// bytes), the accumulator, a's limbs, and the six-word accumulator of the exact path.
#define POW_TAB_OFF 0x400u
#define POW_ACC_OFF 0xA20u
#define POW_A_OFF   0xA90u
#define POW_W_OFF   0xB00u

// (pa: six words, pe: an Array UInt64, pout: six words) -> Bls.Fp.pow a e. A reduced a (its top word below
// p's, so a < p) is raised in fixed windows of four bits over the thirteen-limb form; any other a takes the
// definition's own square-and-multiply over Fast.mulMont381 (sub_mont381), whose answer is Ref's for every
// input, so the result is the definition's in every case.
static void gen_sub_fppow(int fidx) {
  start_func(3, 3);
  int pa = 0, pe = 1, pout = 2;
  int n = tmp_push(), wi = tmp_push(), v = tmp_push(), started = tmp_push(), q = tmp_push();
  int w[6], u[6], R[13], s = tmp_push(), borrow = tmp_push();
  for (int i = 0; i < 6; i++) w[i] = tmp_push(), u[i] = tmp_push();
  for (int i = 0; i < 13; i++) R[i] = tmp_push();
  int montl = need_sub(&sub_montl, 3, false), mont = need_sub(&sub_mont381, 3, false);
  u64 cin[6], cout_[6], one[6];
  bls_pow2_mod(396, cin);
  bls_pow2_mod(384, cout_);
  bls_pow2_mod(384, one); // R mod p: Fp.one
  u64 CIN = limbs_blob(cin), COUT = limbs_blob(cout_);
  u64 TAB = page_base + POW_TAB_OFF, ACC = page_base + POW_ACC_OFF, AL = page_base + POW_A_OFF, SW = page_base + POW_W_OFF;
  lget(pe); load64_off(8); lset(n);
  i64_c(0); lset(started);

  lget(pa); load64_off(40); i64_c(BLS_P[5]); op(W_I64_GE_U);
  open_if(WASM_VOID);
  {
    // the definition, bit by bit from the top: acc := acc^2 once started; acc := acc·a (or a) on a one
    lget(n); i64_c(6); op(W_I64_SHL); lset(wi);
    int d_brk = open_block(WASM_VOID);
    int d = open_loop(WASM_VOID);
    lget(wi); op(W_I64_EQZ); br_if_to(d_brk);
    lget(wi); i64_c(1); op(W_I64_SUB); lset(wi);
    lget(started); op(W_I64_EQZ); op(W_I32_EQZ);
    open_if(WASM_VOID);
    i64_c(SW); i64_c(SW); i64_c(SW); call_fn(mont);
    close_blk();
    lget(pe); lget(wi); i64_c(6); op(W_I64_SHR_U); i64_c(3); op(W_I64_SHL); op(W_I64_ADD); load64_off(24);
    lget(wi); i64_c(63); op(W_I64_AND); op(W_I64_SHR_U); i64_c(1); op(W_I64_AND); op(W_I64_EQZ); op(W_I32_EQZ);
    open_if(WASM_VOID);
    lget(started); op(W_I64_EQZ);
    open_if(WASM_VOID);
    for (int i = 0; i < 6; i++) { i64_c(SW); op(W_I32_WRAP_I64); lget(pa); load64_off(8 * (u32)i); mem_op(W_I64_STORE, 8 * (u32)i); }
    i64_c(1); lset(started);
    op(W_ELSE);
    i64_c(SW); lget(pa); i64_c(SW); call_fn(mont);
    close_blk();
    close_blk();
    br_to(d);
    close_blk();
    close_blk();
    lget(started); op(W_I64_EQZ);
    open_if(WASM_VOID);
    for (int i = 0; i < 6; i++) { lget(pout); op(W_I32_WRAP_I64); i64_c(one[i]); mem_op(W_I64_STORE, 8 * (u32)i); }
    op(W_ELSE);
    for (int i = 0; i < 6; i++) { lget(pout); op(W_I32_WRAP_I64); i64_c(SW); load64_off(8 * (u32)i); mem_op(W_I64_STORE, 8 * (u32)i); }
    close_blk();
    op(W_RETURN);
  }
  close_blk();

  // a (< p) into thirteen limbs, then into R' form; the table a, a^2, .., a^15
  for (int i = 0; i < 6; i++) { lget(pa); load64_off(8 * (u32)i); lset(w[i]); }
  for (int i = 0; i < 13; i++) { i64_c(AL); op(W_I32_WRAP_I64); emit_limb_of_words(w, 30, i); mem_op(W_I64_STORE, 8 * (u32)i); }
  i64_c(AL); i64_c(CIN); i64_c(TAB); call_fn(montl);
  for (int k = 2; k <= 15; k++) { i64_c(TAB + 104 * (u64)(k - 2)); i64_c(TAB); i64_c(TAB + 104 * (u64)(k - 1)); call_fn(montl); }
  // four bits at a time from the top window: acc := acc^16 · a^v
  lget(n); i64_c(4); op(W_I64_SHL); lset(wi);
  {
    int d_brk = open_block(WASM_VOID);
    int d = open_loop(WASM_VOID);
    lget(wi); op(W_I64_EQZ); br_if_to(d_brk);
    lget(wi); i64_c(1); op(W_I64_SUB); lset(wi);
    lget(pe); lget(wi); i64_c(4); op(W_I64_SHR_U); i64_c(3); op(W_I64_SHL); op(W_I64_ADD); load64_off(24);
    lget(wi); i64_c(15); op(W_I64_AND); i64_c(2); op(W_I64_SHL); op(W_I64_SHR_U); i64_c(15); op(W_I64_AND); lset(v);
    // the address of a^v in the table
    lget(v); i64_c(1); op(W_I64_SUB); i64_c(104); op(W_I64_MUL); i64_c(TAB); op(W_I64_ADD); lset(q);
    lget(started); op(W_I64_EQZ); op(W_I32_EQZ);
    open_if(WASM_VOID);
    for (int k = 0; k < 4; k++) { i64_c(ACC); i64_c(ACC); i64_c(ACC); call_fn(montl); }
    lget(v); op(W_I64_EQZ); op(W_I32_EQZ);
    open_if(WASM_VOID);
    i64_c(ACC); lget(q); i64_c(ACC); call_fn(montl);
    close_blk();
    op(W_ELSE);
    lget(v); op(W_I64_EQZ); op(W_I32_EQZ);
    open_if(WASM_VOID);
    for (int i = 0; i < 13; i++) { i64_c(ACC); op(W_I32_WRAP_I64); lget(q); load64_off(8 * (u32)i); mem_op(W_I64_STORE, 8 * (u32)i); }
    i64_c(1); lset(started);
    close_blk();
    close_blk();
    br_to(d);
    close_blk();
    close_blk();
  }
  lget(started); op(W_I64_EQZ);
  open_if(WASM_VOID);
  for (int i = 0; i < 6; i++) { lget(pout); op(W_I32_WRAP_I64); i64_c(one[i]); mem_op(W_I64_STORE, 8 * (u32)i); }
  op(W_RETURN);
  close_blk();
  // back to R = 2^384 (still below 2p), into six words, reduced
  i64_c(ACC); i64_c(COUT); i64_c(ACC); call_fn(montl);
  for (int i = 0; i < 13; i++) { i64_c(ACC); load64_off(8 * (u32)i); lset(R[i]); }
  emit_pack_words(R, 13, 30, 0, w);
  emit_store_minus_p(w, u, s, borrow, pout, 0);
  finish_func(fidx);
}

// --------------------------------------------------- ChaCha20 (RFC 8439) kernel
// (pkey: 8 x i64 words at key+24, ctr0: u32, pnonce: 12B at nonce+24, pin, pout, len) -> ()
// With --simd (and unless --kernel chacha20=scalar): computes 4 ChaCha20 blocks (256 bytes) at a
// time in sixteen i32x4 SIMD128 vectors (byte-shuffle rotations for 16 and 8, shl/shr_u for 12
// and 7, 4x4 matrix transpose and XOR into pout), then scalar i32 blocks + byte tail for < 256 B.
#define CHACHA_SCRATCH_OFF 0xF80u

static void gen_sub_chacha20(int fidx) {
  const char *form = wasm_kernel_form("chacha20");
  bool use_simd4 = opt_wasm_simd;
  if (form) {
    if (intern(form) == intern("simd4")) {
      if (!opt_wasm_simd) fatal("--kernel chacha20=simd4 needs --simd");
      use_simd4 = true;
    } else if (intern(form) == intern("scalar")) {
      use_simd4 = false;
    } else {
      fatal("--kernel chacha20=%s: the forms are scalar and simd4 (needs --simd)", form);
    }
  }
  enum {
    SV_I32X4_SPLAT = 0x11,
    SV_I32X4_SHL = 0xAB,
    SV_I32X4_SHR_U = 0xAD,
    SV_I32X4_ADD = 0xAE,
  };
  static const u32 CC[4] = {0x61707865u, 0x3320646eu, 0x79622d32u, 0x6b206574u};
  static const u8 R16[16] = {2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13};
  static const u8 R8[16]  = {3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14};
  static const u8 LO32[16] = {0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23};
  static const u8 HI32[16] = {8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31};
  static const u8 LO64[16] = {0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23};
  static const u8 HI64[16] = {8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31};

  start_func(6, 6);
  int pkey = 0, ctr0 = 1, pnonce = 2, pin = 3, pout = 4, len = 5;
  int b32 = kern_typed(33, use_simd4 ? 36 : 0);
  int ip = b32 + 0, op_ = b32 + 1, rem = b32 + 2, ctr = b32 + 3;
  int k[8], nv[3], x[16];
  for (int i = 0; i < 8; i++) k[i] = b32 + 4 + i;
  for (int i = 0; i < 3; i++) nv[i] = b32 + 12 + i;
  for (int i = 0; i < 16; i++) x[i] = b32 + 15 + i;
  int ti = b32 + 31, tn = b32 + 32;

  lget(len); op(W_I64_EQZ);
  open_if(WASM_VOID); op(W_RETURN); close_blk();

  lget(pin); op(W_I32_WRAP_I64); lset(ip);
  lget(pout); op(W_I32_WRAP_I64); lset(op_);
  lget(len); op(W_I32_WRAP_I64); lset(rem);
  lget(ctr0); op(W_I32_WRAP_I64); lset(ctr);
  for (int i = 0; i < 8; i++) {
    lget(pkey); op(W_I32_WRAP_I64); mem_op(W_I32_LOAD, 8u * (u32)i); lset(k[i]);
  }
  for (int i = 0; i < 3; i++) {
    lget(pnonce); op(W_I32_WRAP_I64); mem_op(W_I32_LOAD, 4u * (u32)i); lset(nv[i]);
  }

  if (use_simd4) {
    int vb = b32 + 33;
    int s[16], v0[16], tr[4];
    for (int i = 0; i < 16; i++) s[i] = vb + i;
    for (int i = 0; i < 16; i++) v0[i] = vb + 16 + i;
    for (int i = 0; i < 4; i++) tr[i] = vb + 32 + i;

    lget(rem); i32_c(256); op(W_I32_GE_U);
    open_if(WASM_VOID);
    {
      for (int i = 0; i < 4; i++) { i32_c((int)CC[i]); simd(SV_I32X4_SPLAT); lset(v0[i]); }
      for (int i = 0; i < 8; i++) { lget(k[i]); simd(SV_I32X4_SPLAT); lset(v0[4 + i]); }
      lget(ctr); simd(SV_I32X4_SPLAT);
      v_const2(0x0000000100000000ull, 0x0000000300000002ull);
      simd(SV_I32X4_ADD); lset(v0[12]);
      for (int i = 0; i < 3; i++) { lget(nv[i]); simd(SV_I32X4_SPLAT); lset(v0[13 + i]); }

      int d_brk = open_block(WASM_VOID);
      int d_lp = open_loop(WASM_VOID);
      lget(rem); i32_c(256); op(W_I32_LT_U); br_if_to(d_brk);

      for (int i = 0; i < 16; i++) { lget(v0[i]); lset(s[i]); }
      i32_c(10); lset(ti);
      {
        int r_lp = open_loop(WASM_VOID);
#define CC_VQR(a, b, c, d) do { \
          lget(s[a]); lget(s[b]); simd(SV_I32X4_ADD); ltee(s[a]); \
          lget(s[d]); simd(SV_XOR); ltee(s[d]); lget(s[d]); v_shuffle(R16); lset(s[d]); \
          lget(s[c]); lget(s[d]); simd(SV_I32X4_ADD); ltee(s[c]); \
          lget(s[b]); simd(SV_XOR); ltee(s[b]); \
          i32_c(12); simd(SV_I32X4_SHL); lget(s[b]); i32_c(20); simd(SV_I32X4_SHR_U); simd(SV_OR); lset(s[b]); \
          lget(s[a]); lget(s[b]); simd(SV_I32X4_ADD); ltee(s[a]); \
          lget(s[d]); simd(SV_XOR); ltee(s[d]); lget(s[d]); v_shuffle(R8); lset(s[d]); \
          lget(s[c]); lget(s[d]); simd(SV_I32X4_ADD); ltee(s[c]); \
          lget(s[b]); simd(SV_XOR); ltee(s[b]); \
          i32_c(7); simd(SV_I32X4_SHL); lget(s[b]); i32_c(25); simd(SV_I32X4_SHR_U); simd(SV_OR); lset(s[b]); \
        } while (0)
        CC_VQR(0, 4, 8, 12);
        CC_VQR(1, 5, 9, 13);
        CC_VQR(2, 6, 10, 14);
        CC_VQR(3, 7, 11, 15);
        CC_VQR(0, 5, 10, 15);
        CC_VQR(1, 6, 11, 12);
        CC_VQR(2, 7, 8, 13);
        CC_VQR(3, 4, 9, 14);
#undef CC_VQR
        lget(ti); i32_c(1); op(W_I32_SUB); ltee(ti); br_if_to(r_lp);
        close_blk();
      }
      for (int i = 0; i < 16; i++) {
        lget(s[i]); lget(v0[i]); simd(SV_I32X4_ADD); lset(s[i]);
      }
      // Transpose 4 groups of 4 words and XOR against 4 contiguous 64-byte blocks.
      for (int g = 0; g < 4; g++) {
        u32 go = 16u * (u32)g;
        lget(s[4 * g + 0]); lget(s[4 * g + 1]); v_shuffle(LO32); lset(tr[0]);
        lget(s[4 * g + 0]); lget(s[4 * g + 1]); v_shuffle(HI32); lset(tr[1]);
        lget(s[4 * g + 2]); lget(s[4 * g + 3]); v_shuffle(LO32); lset(tr[2]);
        lget(s[4 * g + 2]); lget(s[4 * g + 3]); v_shuffle(HI32); lset(tr[3]);
        // Block 0
        lget(op_); lget(tr[0]); lget(tr[2]); v_shuffle(LO64); lget(ip); v_load(go); simd(SV_XOR); v_store(go);
        // Block 1
        lget(op_); lget(tr[0]); lget(tr[2]); v_shuffle(HI64); lget(ip); v_load(64u + go); simd(SV_XOR); v_store(64u + go);
        // Block 2
        lget(op_); lget(tr[1]); lget(tr[3]); v_shuffle(LO64); lget(ip); v_load(128u + go); simd(SV_XOR); v_store(128u + go);
        // Block 3
        lget(op_); lget(tr[1]); lget(tr[3]); v_shuffle(HI64); lget(ip); v_load(192u + go); simd(SV_XOR); v_store(192u + go);
      }
      lget(ip); i32_c(256); op(W_I32_ADD); lset(ip);
      lget(op_); i32_c(256); op(W_I32_ADD); lset(op_);
      lget(rem); i32_c(256); op(W_I32_SUB); lset(rem);
      lget(ctr); i32_c(4); op(W_I32_ADD); lset(ctr);
      lget(v0[12]); v_const2(0x0000000400000004ull, 0x0000000400000004ull); simd(SV_I32X4_ADD); lset(v0[12]);
      br_to(d_lp);
      close_blk();
      close_blk();
    }
    close_blk();
  }

  // Scalar i32 blocks (64 B each) + partial final block (< 64 B)
  {
    int d_brk = open_block(WASM_VOID);
    int d_lp = open_loop(WASM_VOID);
    lget(rem); op(W_I32_EQZ); br_if_to(d_brk);
    for (int i = 0; i < 4; i++) { i32_c((int)CC[i]); lset(x[i]); }
    for (int i = 0; i < 8; i++) { lget(k[i]); lset(x[4 + i]); }
    lget(ctr); lset(x[12]);
    for (int i = 0; i < 3; i++) { lget(nv[i]); lset(x[13 + i]); }
    i32_c(10); lset(ti);
    {
      int r_lp = open_loop(WASM_VOID);
#define CC_SQR(a, b, c, d) do { \
        lget(x[a]); lget(x[b]); op(W_I32_ADD); ltee(x[a]); \
        lget(x[d]); op(W_I32_XOR); i32_c(16); op(W_I32_ROTL); ltee(x[d]); \
        lget(x[c]); op(W_I32_ADD); ltee(x[c]); \
        lget(x[b]); op(W_I32_XOR); i32_c(12); op(W_I32_ROTL); ltee(x[b]); \
        lget(x[a]); op(W_I32_ADD); ltee(x[a]); \
        lget(x[d]); op(W_I32_XOR); i32_c(8); op(W_I32_ROTL); ltee(x[d]); \
        lget(x[c]); op(W_I32_ADD); ltee(x[c]); \
        lget(x[b]); op(W_I32_XOR); i32_c(7); op(W_I32_ROTL); lset(x[b]); \
      } while (0)
      CC_SQR(0, 4, 8, 12);
      CC_SQR(1, 5, 9, 13);
      CC_SQR(2, 6, 10, 14);
      CC_SQR(3, 7, 11, 15);
      CC_SQR(0, 5, 10, 15);
      CC_SQR(1, 6, 11, 12);
      CC_SQR(2, 7, 8, 13);
      CC_SQR(3, 4, 9, 14);
#undef CC_SQR
      lget(ti); i32_c(1); op(W_I32_SUB); ltee(ti); br_if_to(r_lp);
      close_blk();
    }
    for (int i = 0; i < 4; i++) { lget(x[i]); i32_c((int)CC[i]); op(W_I32_ADD); lset(x[i]); }
    for (int i = 0; i < 8; i++) { lget(x[4 + i]); lget(k[i]); op(W_I32_ADD); lset(x[4 + i]); }
    lget(x[12]); lget(ctr); op(W_I32_ADD); lset(x[12]);
    for (int i = 0; i < 3; i++) { lget(x[13 + i]); lget(nv[i]); op(W_I32_ADD); lset(x[13 + i]); }

    lget(rem); i32_c(64); op(W_I32_GE_U);
    open_if(WASM_VOID);
    {
      for (int i = 0; i < 16; i++) {
        lget(op_);
        lget(ip); mem_op(W_I32_LOAD, 4u * (u32)i);
        lget(x[i]); op(W_I32_XOR);
        mem_op(W_I32_STORE, 4u * (u32)i);
      }
      lget(ip); i32_c(64); op(W_I32_ADD); lset(ip);
      lget(op_); i32_c(64); op(W_I32_ADD); lset(op_);
      lget(rem); i32_c(64); op(W_I32_SUB); lset(rem);
      lget(ctr); i32_c(1); op(W_I32_ADD); lset(ctr);
    }
    op(W_ELSE);
    {
      u32 scr = (u32)(page_base + CHACHA_SCRATCH_OFF);
      for (int i = 0; i < 16; i++) {
        i32_c((int)scr); lget(x[i]); mem_op(W_I32_STORE, 4u * (u32)i);
      }
      i32_c(0); lset(ti);
      lget(rem); lset(tn);
      int t_brk = open_block(WASM_VOID);
      int t_lp = open_loop(WASM_VOID);
      lget(ti); lget(tn); op(W_I32_GE_U); br_if_to(t_brk);
      lget(op_); lget(ti); op(W_I32_ADD);
      lget(ip); lget(ti); op(W_I32_ADD); mem_op(W_I32_LOAD8_U, 0);
      i32_c((int)scr); lget(ti); op(W_I32_ADD); mem_op(W_I32_LOAD8_U, 0);
      op(W_I32_XOR);
      mem_op(W_I32_STORE8, 0);
      lget(ti); i32_c(1); op(W_I32_ADD); lset(ti);
      br_to(t_lp);
      close_blk();
      close_blk();
      i32_c(0); lset(rem);
    }
    close_blk();
    br_to(d_lp);
    close_blk();
    close_blk();
  }
  finish_func(fidx);
}

// ------------------------------------------------------------ export wrappers
// Wraps an exported Lean function in a JS-callable wasm32 ABI (UInt32 -> i32, UInt64 -> i64).
static void emit_export_wrapper(const char *spec) {
  const char *eq = NULL;
  for (const char *s = spec; *s; s++) if (*s == '=') { eq = s; break; }
  const char *exp_name, *fn_name;
  if (eq) {
    exp_name = intern_n(spec, (int)(eq - spec));
    fn_name = intern(eq + 1);
  } else {
    fn_name = intern(spec);
    const char *dot = str_rchr(spec, '.');
    exp_name = dot ? intern(dot + 1) : fn_name;
  }
  Func *f = elab_find_func(fn_name);
  if (!f || !f->queued) fatal("wasm: --export '%s': function '%s' not found", spec, fn_name);

  u8 p[64], r[1];
  for (int i = 0; i < f->nparams; i++) p[i] = abi_valtype(f->ptypes[i]);
  int nres = has_value(f->ret) ? 1 : 0;
  if (nres) r[0] = abi_valtype(f->ret);
  int tidx = wasm_intern_type(&mod, p, f->nparams, r, nres);
  int widx = alloc_def_func(tidx);
  name_func(widx, fmt("export.%s", exp_name));

  start_func(f->nparams, f->nparams);
  for (int i = 0; i < f->nparams; i++) {
    lget(i);
    if (p[i] == WASM_I32) op(W_I64_EXTEND_I32_U);
  }
  call_fn(fn_idx(f));
  if (nres && r[0] == WASM_I32) op(W_I32_WRAP_I64);
  finish_func(widx);
  add_export(exp_name, 0x00, (u32)widx);
}

// ----------------------------------------------------------------- entry point
void gen_program_wasm(Func *main_fn, Buf *out) {
  memset(&mod, 0, sizeof mod);
  mod.names = opt_wasm_names;
  memset(tag_obj, 0, sizeof tag_obj);
  drop_queue = NULL; ndrop = capdrop = 0;
  has_fd_producer = false;
  imp_worker_fork = -1;
  fork_sites = NULL; nfork_sites = capfork_sites = 0;
  fork_frame_base = 0; max_fork_nvars = 0;
  cur_func = NULL; cur_fn_nvars = 0; resume_target = NULL; resume_loc = -1;
  sub_mulhi = sub_copy = sub_memeq = sub_zerorun = sub_plainrun = sub_sha256 = 0;
  sub_mont381 = sub_add381 = sub_sub381 = sub_mont381_any = 0;
  sub_blake2b = sub_montl = sub_fppow = sub_mont381x2 = sub_fp2mul = sub_fp2sqr = sub_mont381x3 = sub_crc32c = sub_chacha20 = 0;
  memset(sub_tower, 0, sizeof sub_tower);
  sub_lt1 = sub_lt2 = sub_lt3 = sub_ltout = sub_ltred = 0;
  lt_nconst = 0;
  memset(tprog_built, 0, sizeof tprog_built);

  page_base = rt_page_base(); // 0x1000
  Global *fl = elab_find_global("Rt.freeLists");
  freelists = fl && fl->init && fl->init->kind == E_INT ? fl->init->num : 0;
  u64 bss_end = page_base + BSS_RT_SIZE + 16 * (u64)nglobals;
  ks_base = (bss_end + 63) & ~63ull;
  lt_base = ks_base + KS_SIZE;

  // Pass 0a: scan reachable functions & globals for fork sites, shared-memory usage, and fd producers.
  for (int i = 0; i < nwork; i++) {
    if (work[i]->node && (work[i]->node->flag & 4)) continue;
    scan_features_expr(work[i]->body, work[i]);
  }
  for (int i = 0; i < ngwork; i++) scan_features_expr(gwork[i]->init, NULL);

  u64 data_start = lt_base + LT_SIZE;
  if (nfork_sites > 0) {
    fork_frame_base = (data_start + 63) & ~63ull;
    u64 frame_sz = ((u64)(max_fork_nvars > 0 ? max_fork_nvars : 1) * 8 + 63) & ~63ull;
    data_start = fork_frame_base + frame_sz;
  }
  mod.data_base = (u32)data_start;

  // Pass 0b: pre-scan all reachable functions & globals for host imports so nimports is finalized
  // before any defined function index is allocated.
  for (int i = 0; i < nwork; i++) scan_imports_expr(work[i]->body);
  for (int i = 0; i < ngwork; i++) scan_imports_expr(gwork[i]->init);
  if (nfork_sites > 0) {
    u8 fp[3] = {WASM_I32, WASM_I32, WASM_I32}, fr[1] = {WASM_I64};
    imp_worker_fork = find_or_add_import_raw("worker_fork", fp, 3, fr, 1);
  }

  global_fns = xalloc(sizeof(int) * (u64)(nglobals + 1));
  for (int i = 0; i < ngwork; i++) {
    global_fns[gwork[i]->index] = alloc_def_func(intern_sig_i64(0, false));
    name_func(global_fns[gwork[i]->index], fmt("init.%s", gwork[i]->name));
  }

  // Emit `_start` wrapper calling `main`.
  int start_idx = alloc_def_func(intern_sig_i64(0, false));
  name_func(start_idx, "_start");
  start_func(0, 0);
  call_fn(fn_idx(main_fn));
  if (has_value(main_fn->ret)) op(W_DROP);
  finish_func(start_idx);

  // Allocate fork-resume entrypoints and dispatcher `__leanc_fork_resume(siteId: i32)` if needed.
  int fork_resume_idx = -1;
  if (nfork_sites > 0) {
    for (int i = 0; i < nfork_sites; i++) {
      fork_sites[i].resume_widx = alloc_def_func(intern_sig_i64(0, false));
      name_func(fork_sites[i].resume_widx, fmt("fork_resume.%s.%d", fork_sites[i].fn->name, fork_sites[i].id));
    }
    u8 rp[1] = {WASM_I32};
    int rtid = wasm_intern_type(&mod, rp, 1, NULL, 0);
    fork_resume_idx = alloc_def_func(rtid);
    name_func(fork_resume_idx, "__leanc_fork_resume");
    start_func(1, 1);
    for (int i = 0; i < nfork_sites; i++) {
      lget(0); i32_c(fork_sites[i].id); op(W_I32_EQ);
      open_if(WASM_VOID);
      call_fn(fork_sites[i].resume_widx);
      op(W_RETURN);
      close_blk();
    }
    op(W_UNREACHABLE);
    finish_func(fork_resume_idx);
  }

  // Exports: linear memory + _start + optional shm / fork resume + any --export functions
  add_export("memory", 0x02, 0);
  if (mod.has_shm) add_export("shm", 0x02, 1);
  add_export("_start", 0x00, (u32)start_idx);
  if (fork_resume_idx >= 0) add_export("__leanc_fork_resume", 0x00, (u32)fork_resume_idx);
  for (int i = 0; i < nwasm_exports; i++) emit_export_wrapper(wasm_exports[i]);

  // Compile functions (same fixed-point worklist as gen_a64.c)
  bool *emitted = xalloc(sizeof(bool) * ((u64)nwork + 1));
  for (int i = 0; i < nwork; i++) {
    Func *f = work[i];
    if (f->node && (f->node->flag & 4)) continue;
    emitted[i] = true;
    cur_func = f;
    Var **params = xalloc(sizeof(Var *) * (u64)(f->nparams + 1));
    for (int k = 0; k < f->nparams; k++) params[k] = f->vars[k];
    gen_body(fn_idx(f), f->body, params, f->nparams, f->ret, NULL, f->nvars);
  }
  cur_func = NULL;
  for (int i = 0; i < ngwork; i++) {
    Global *g = gwork[i];
    gen_body(global_fns[g->index], g->init, NULL, 0, g->type, g, g->nvars);
  }
  for (bool again = true; again;) {
    again = false;
    for (int i = 0; i < nwork; i++) {
      Func *f = work[i];
      if (emitted[i] || !f->label) continue;
      emitted[i] = again = true;
      cur_func = f;
      Var **params = xalloc(sizeof(Var *) * (u64)(f->nparams + 1));
      for (int k = 0; k < f->nparams; k++) params[k] = f->vars[k];
      gen_body(fn_idx(f), f->body, params, f->nparams, f->ret, NULL, f->nvars);
    }
  }
  cur_func = NULL;
  for (int i = 0; i < nfork_sites; i++) gen_resume(&fork_sites[i]);
  for (int i = 0; i < ndrop; i++) gen_drop(drop_queue[i]);

  // Emit requested helper subroutines
  if (sub_mulhi)    gen_sub_mulhi(sub_mulhi - 1);
  if (sub_copy)     gen_sub_copy(sub_copy - 1);
  if (sub_memeq)    gen_sub_memeq(sub_memeq - 1);
  if (sub_zerorun)  gen_sub_run(sub_zerorun - 1, true);
  if (sub_plainrun) gen_sub_run(sub_plainrun - 1, false);
  if (sub_sha256)   gen_sub_sha256(sub_sha256 - 1);
  if (sub_blake2b)  gen_sub_blake2b(sub_blake2b - 1);
  for (int k = 8; k <= 12; k++) if (sub_tower[k]) gen_sub_tower(sub_tower[k] - 1, k); // ask for the ones below
  if (sub_lt3)      gen_sub_lt(sub_lt3 - 1, LT_THREE);
  if (sub_lt2)      gen_sub_lt(sub_lt2 - 1, LT_TWO);
  if (sub_lt1)      gen_sub_lt(sub_lt1 - 1, LT_ONE);
  if (sub_ltout)    gen_sub_ltout(sub_ltout - 1);
  if (sub_ltred)    gen_sub_ltred(sub_ltred - 1);
  if (sub_mont381x3) gen_sub_mont381x3(sub_mont381x3 - 1);
  if (sub_mont381x2) gen_sub_mont381x2(sub_mont381x2 - 1); // asks for sub_mont381
  if (sub_fp2mul)   gen_sub_fp2mul(sub_fp2mul - 1); // asks for sub_mont381, sub_add381, sub_sub381
  if (sub_fp2sqr)   gen_sub_fp2sqr(sub_fp2sqr - 1);
  if (sub_fppow)    gen_sub_fppow(sub_fppow - 1); // asks for sub_montl and sub_mont381
  if (sub_crc32c)   gen_sub_crc32c(sub_crc32c - 1);
  if (sub_chacha20) gen_sub_chacha20(sub_chacha20 - 1);
  if (sub_montl)    gen_sub_montl(sub_montl - 1);
  if (sub_mont381)  gen_sub_mont381(sub_mont381 - 1);
  if (sub_mont381_any) gen_sub_mont381_any(sub_mont381_any - 1);
  if (sub_add381)   gen_sub_addsub381_v2(sub_add381 - 1, false);
  if (sub_sub381)   gen_sub_addsub381_v2(sub_sub381 - 1, true);

  u64 data_end = (u64)mod.data_base + mod.data.len;
  u32 pages = (u32)((data_end + 65535) / 65536);
  if (pages < 2) pages = 2;
  mod.init_pages = pages;

  wasm_write_module(&mod, out);
}
