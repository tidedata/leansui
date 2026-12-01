// Code generator for AArch64: typed IR -> A64 machine code, one 32-bit word at a time.
//
// This is gen.c for another processor, function for function: the same walk over the IR, the same
// reference counting, the same operand areas. Where gen.c keeps a value in rax, this keeps it in x0;
// where gen.c pushes on rsp, this pushes on x28, a stack of its own (sp must stay 16-byte aligned,
// and leanc pushes 8-byte words). docs/ARM64.md has the whole mapping.
//
//   x0          the value of the expression (rax)
//   x1 x2 x3 x4 scratch (rcx rdx rsi rdi)
//   x5-x8       scratch for the longer sequences
//   x16 x17     immediates and addresses being put together
//   x19-x27     the busiest number-valued locals, kept across calls (saved by whoever uses them)
//   x28         the Lean stack: arguments at [x28 + 8i] at a call, the callee owns them, the caller pops
//   x29         frame pointer: parameters at [x29 + 16 + 8i], locals at [x29 - 8(slot+1)]
//   x30         return address, saved next to x29 at [x29 + 8]
//   sp          the C stack: only libSystem (and signal delivery) uses it
//   x18         never touched (reserved by the platform)
#include "leanc.h"

enum { X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15, X16, X17, X18, X19, XZR = 31 };
enum { LSP = 28, FP = 29, LR = 30 };
enum { EQ, NE, HS, LO, MI, PL, VS, VC, HI, LS, GE, LT, GT, LE, AL };
enum { PANIC_BOUNDS = 1, PANIC_NAT_OVERFLOW, PANIC_MATCH, PANIC_OPTION, PANIC_SHIFT };

#define IMMORTAL (1ull << 62)
#define STACK_GUARD (16ull << 20) // PROT_NONE under the Lean stack; also the largest frame

static Buf code, data;

// ------------------------------------------------------------------ labels
static int *label_pos;
static int nlabels, caplabels;
enum { FX_B26 = 1, FX_B19, FX_ADRP_DATA, FX_ADRP_GOT, FX_ADR };
typedef struct {
  int at;     // offset of the instruction in code
  int label;  // or, for FX_ADRP_*, the offset in data / the GOT slot
  int kind;
} Fixup;
static Fixup *fixups;
static int nfixups, capfixups;

static int new_label(void) {
  if (nlabels == caplabels) {
    int cap = caplabels ? caplabels * 2 : 1024;
    int *n = xalloc(sizeof(int) * (u64)cap);
    memcpy(n, label_pos, sizeof(int) * (u64)nlabels);
    label_pos = n;
    caplabels = cap;
  }
  label_pos[nlabels] = -1;
  return nlabels++ + 1;
}
static u64 placed_at = ~0ull;
static void place(int l) {
  label_pos[l - 1] = (int)code.len;
  placed_at = code.len;
}
static void fixup(int kind, int label) {
  if (nfixups == capfixups) {
    int cap = capfixups ? capfixups * 2 : 4096;
    Fixup *n = xalloc(sizeof(Fixup) * (u64)cap);
    memcpy(n, fixups, sizeof(Fixup) * (u64)nfixups);
    fixups = n;
    capfixups = cap;
  }
  fixups[nfixups].at = (int)code.len;
  fixups[nfixups].label = label;
  fixups[nfixups++].kind = kind;
}

// ---------------------------------------------------------------- encoding
static void ins(u32 w) { buf_u32(&code, w); }

// The logical-immediate encoding (N:immr:imms) of v as a 64-bit mask, or -1 if v has none.
static int logical_imm(u64 v) {
  if (v == 0 || v == ~0ull) return -1;
  int size = 64;
  while (size > 2) {
    int half = size / 2;
    u64 mask = (1ull << half) - 1;
    if ((v & mask) != ((v >> half) & mask)) break;
    size = half;
  }
  u64 mask = size == 64 ? ~0ull : (1ull << size) - 1;
  u64 e = v & mask;
  // rotate e right until it is a run of ones starting at bit 0
  int rot = 0;
  while (rot < size) {
    u64 r = rot ? ((e >> rot) | (e << (size - rot))) & mask : e;
    if ((r & 1) && ((r + 1) & r) == 0) break; // ones from bit 0, contiguous
    rot++;
  }
  if (rot == size) return -1;
  u64 r = rot ? ((e >> rot) | (e << (size - rot))) & mask : e;
  int ones = 0;
  while (r & 1) ones++, r >>= 1;
  if (r) return -1;
  int immr = (size - rot) % size;
  int imms = (int)((~(u32)(size - 1) << 1) & 0x3f) | (ones - 1);
  int n = size == 64 ? 1 : 0;
  return n << 12 | immr << 6 | imms;
}

static void mov_rr(int d, int s) {
  if (d == s) return;
  if (d == LSP || s == LSP || d == 31 || s == 31) ins(0x91000000 | (u32)s << 5 | (u32)d); // add d, s, #0 (sp-safe)
  else ins(0xAA0003E0 | (u32)s << 16 | (u32)d);                                          // orr d, xzr, s
}
static void mov_ri(int r, u64 v) {
  int nz = 0, nones = 0;
  for (int i = 0; i < 4; i++) {
    if ((v >> (16 * i)) & 0xffff) nz++;
    if (((v >> (16 * i)) & 0xffff) == 0xffff) nones++;
  }
  if (nz <= 1) {
    int hw = 0;
    for (int i = 0; i < 4; i++)
      if ((v >> (16 * i)) & 0xffff) hw = i;
    ins(0xD2800000 | (u32)hw << 21 | (u32)((v >> (16 * hw)) & 0xffff) << 5 | (u32)r); // movz
    return;
  }
  if (nones >= 3) { // movn
    int hw = 0;
    for (int i = 0; i < 4; i++)
      if (((v >> (16 * i)) & 0xffff) != 0xffff) hw = i;
    ins(0x92800000 | (u32)hw << 21 | (u32)((~v >> (16 * hw)) & 0xffff) << 5 | (u32)r);
    return;
  }
  int li = logical_imm(v);
  if (li >= 0) { // orr r, xzr, #v
    ins(0xB2000000 | (u32)li << 10 | 31u << 5 | (u32)r);
    return;
  }
  bool first = true;
  for (int i = 0; i < 4; i++) {
    u32 h = (u32)((v >> (16 * i)) & 0xffff);
    if (!h) continue;
    ins((first ? 0xD2800000 : 0xF2800000) | (u32)i << 21 | h << 5 | (u32)r);
    first = false;
  }
}

enum { A_ADD, A_SUB, A_AND, A_ORR, A_EOR, A_ADDS, A_SUBS, A_ANDS };
static const u32 alu_reg_op[] = {0x8B000000, 0xCB000000, 0x8A000000, 0xAA000000, 0xCA000000, 0xAB000000, 0xEB000000, 0xEA000000};
static void alu_rrr(int op, int d, int n, int m) { ins(alu_reg_op[op] | (u32)m << 16 | (u32)n << 5 | (u32)d); }
// d = n (op) imm, through x16 when the immediate has no encoding. d and n may be x28 for add/sub.
static void alu_ri(int op, int d, int n, i64 imm) {
  if (op == A_ADD || op == A_SUB || op == A_ADDS || op == A_SUBS) {
    bool sub = op == A_SUB || op == A_SUBS, s = op == A_ADDS || op == A_SUBS;
    if (imm < 0 && imm > -4096) imm = -imm, sub = !sub;
    if (imm >= 0 && imm < 4096) {
      ins((sub ? 0xD1000000 : 0x91000000) | (s ? 1u << 29 : 0) | (u32)imm << 10 | (u32)n << 5 | (u32)d);
      return;
    }
    if (imm >= 0 && imm < (1 << 24) && !(imm & 0xfff) && !s) {
      ins((sub ? 0xD1000000 : 0x91000000) | 1u << 22 | (u32)(imm >> 12) << 10 | (u32)n << 5 | (u32)d);
      return;
    }
    mov_ri(X16, (u64)imm);
    if (n == LSP || d == LSP) // extended-register form, which takes sp-like registers
      ins((sub ? 0xCB206000 : 0x8B206000) | (s ? 1u << 29 : 0) | 16u << 16 | (u32)n << 5 | (u32)d);
    else alu_rrr(sub ? (s ? A_SUBS : A_SUB) : (s ? A_ADDS : A_ADD), d, n, X16);
    return;
  }
  int li = logical_imm((u64)imm);
  if (li >= 0) {
    static const u32 lop[] = {[A_AND] = 0x92000000, [A_ORR] = 0xB2000000, [A_EOR] = 0xD2000000, [A_ANDS] = 0xF2000000};
    ins(lop[op] | (u32)li << 10 | (u32)n << 5 | (u32)d);
    return;
  }
  mov_ri(X16, (u64)imm);
  alu_rrr(op, d, n, X16);
}
static void cmp_rr(int a, int b) { alu_rrr(A_SUBS, XZR, a, b); }
static void cmp_ri(int a, i64 imm) { alu_ri(A_SUBS, XZR, a, imm); }
static void cset(int d, int cc) { ins(0x9A9F07E0 | (u32)(cc ^ 1) << 12 | (u32)d); }
static void csel(int d, int n, int m, int cc) { ins(0x9A800000 | (u32)m << 16 | (u32)cc << 12 | (u32)n << 5 | (u32)d); }
// ccmp xn, #0, #nzcv, cc: when cc holds, the flags of xn - 0; otherwise nzcv
static void ccmp_zero(int n, int nzcv, int cc) { ins(0xFA400800 | (u32)cc << 12 | (u32)n << 5 | (u32)nzcv); }

// loads and stores: size 1, 2, 4 or 8 bytes; zero-extending loads
static void ldst(bool load, int size, int rt, int base, i64 disp) {
  int lg = size == 8 ? 3 : size == 4 ? 2 : size == 2 ? 1 : 0;
  u32 sz = (u32)lg << 30;
  if (disp >= 0 && !(disp & (size - 1)) && (disp >> lg) < 4096) {
    ins(0x39000000 | sz | (load ? 1u << 22 : 0) | (u32)(disp >> lg) << 10 | (u32)base << 5 | (u32)rt);
  } else if (disp >= -256 && disp < 256) {
    ins(0x38000000 | sz | (load ? 1u << 22 : 0) | ((u32)disp & 0x1ff) << 12 | (u32)base << 5 | (u32)rt);
  } else {
    mov_ri(X17, (u64)disp);
    ins(0x38206800 | sz | (load ? 1u << 22 : 0) | 17u << 16 | (u32)base << 5 | (u32)rt);
  }
}
static void ldr(int rt, int base, i64 disp) { ldst(true, 8, rt, base, disp); }
static void str(int rt, int base, i64 disp) { ldst(false, 8, rt, base, disp); }
// [base + index << shift] (shift 0 or the size's log)
static void ldst_idx(bool load, int size, int rt, int base, int index, bool scaled) {
  int lg = size == 8 ? 3 : size == 4 ? 2 : size == 2 ? 1 : 0;
  ins(0x38206800 | (u32)lg << 30 | (load ? 1u << 22 : 0) | (u32)index << 16 | (scaled ? 1u << 12 : 0) | (u32)base << 5 |
      (u32)rt);
}
static void push(int r) { ins(0xF8000C00 | 0x1F8u << 12 | (u32)LSP << 5 | (u32)r); } // str r, [x28, #-8]!
static void pop(int r) { ins(0xF8400400 | 8u << 12 | (u32)LSP << 5 | (u32)r); }    // ldr r, [x28], #8
static void push_imm(u64 v) {
  if (v == 0) {
    push(XZR);
    return;
  }
  mov_ri(X16, v);
  push(X16);
}
static void store_imm(int base, i64 disp, u64 v) {
  if (v == 0) {
    str(XZR, base, disp);
    return;
  }
  mov_ri(X16, v);
  str(X16, base, disp);
}
static void sp_sub(int n) { alu_ri(A_SUB, LSP, LSP, n); }
static void sp_add(int n) {
  if (n) alu_ri(A_ADD, LSP, LSP, n);
}

static void b(int label) {
  fixup(FX_B26, label);
  ins(0x14000000);
}
static void bl(int label) {
  fixup(FX_B26, label);
  ins(0x94000000);
}
static void bcc(int cc, int label) {
  fixup(FX_B19, label);
  ins(0x54000000 | (u32)cc);
}
static void cbz(int r, int label) {
  fixup(FX_B19, label);
  ins(0xB4000000 | (u32)r);
}
static void cbnz(int r, int label) {
  fixup(FX_B19, label);
  ins(0xB5000000 | (u32)r);
}
// A forward branch to the next placed spot, as gen.c's jcc8/patch8.
static int bcc_fwd(int cc) {
  int l = new_label();
  bcc(cc, l);
  return l;
}
static int b_fwd(void) {
  int l = new_label();
  b(l);
  return l;
}
static void patch(int l) { place(l); }

// refcount word at [r]: +1 / -1 (the result of -1 is left in x17, the flags set from it)
static void inc_mem(int r) {
  ldr(X17, r, 0);
  alu_ri(A_ADD, X17, X17, 1);
  str(X17, r, 0);
}
static void dec_mem(int r) {
  ldr(X17, r, 0);
  alu_ri(A_SUBS, X17, X17, 1);
  str(X17, r, 0);
}
// x0 <- zero-extended value of the given width
static void truncate(int r, int bits) {
  if (bits == 32) ins(0x2A0003E0 | (u32)r << 16 | (u32)r);      // mov wr, wr
  else if (bits == 16) ins(0x53003C00 | (u32)r << 5 | (u32)r); // uxth
  else if (bits == 8) ins(0x53001C00 | (u32)r << 5 | (u32)r);  // uxtb
}

// ------------------------------------------------------------- data and GOT
// Data is addressed relative to the code (adrp + add), so the image can be loaded anywhere.
static void adr_data(int r, u64 off) {
  fixup(FX_ADRP_DATA, (int)off);
  ins(0x90000000 | (u32)r);
  ins(0x91000000 | (u32)r << 5 | (u32)r); // add r, r, #lo12 (filled in)
}

static u64 str_addr(int id) { // offset in data, + 1 (0 = not yet placed)
  StrLit *s = &strlits[id];
  if (!s->addr) {
    while (data.len & 7) buf_u8(&data, 0);
    s->addr = data.len + 1;
    buf_u64(&data, IMMORTAL);
    buf_u64(&data, (u64)s->len);
    buf_u64(&data, (u64)s->len);
    buf_put(&data, s->bytes, (u64)s->len);
    buf_u8(&data, 0);
  }
  return s->addr - 1;
}
static u64 tag_obj[256];
static u64 tag_addr(int tag) {
  if (tag >= 256) fatal("too many constructors");
  if (!tag_obj[tag]) {
    while (data.len & 7) buf_u8(&data, 0);
    tag_obj[tag] = data.len + 1;
    buf_u64(&data, IMMORTAL);
    buf_u64(&data, (u64)tag);
  }
  return tag_obj[tag] - 1;
}

// Imported C functions (macOS): one GOT slot each.
static const char *imports[256];
static int nimports;
static int import_slot(const char *sym) {
  sym = intern(sym);
  for (int i = 0; i < nimports; i++)
    if (imports[i] == sym) return i;
  if (nimports == 256) fatal("too many imported C functions");
  imports[nimports] = sym;
  return nimports++;
}
// x9-x15 hold locals across calls inside the program, but the C library may change them: they are saved on
// the C stack around each call into it.
static void stp_(u32 base_op, int a, int b2, int n, int off) {
  ins(base_op | ((u32)(off / 8) & 0x7f) << 15 | (u32)b2 << 10 | (u32)n << 5 | (u32)a);
}
static void save_x9_x15(void) {
  stp_(0xA9800000, 9, 10, 31, -64); // stp x9, x10, [sp, #-64]!
  stp_(0xA9000000, 11, 12, 31, 16);
  stp_(0xA9000000, 13, 14, 31, 32);
  str(15, 31, 48);
}
static void restore_x9_x15(void) {
  stp_(0xA9400000, 11, 12, 31, 16); // ldp
  stp_(0xA9400000, 13, 14, 31, 32);
  ldr(15, 31, 48);
  stp_(0xA8C00000, 9, 10, 31, 64); // ldp x9, x10, [sp], #64
}
static void call_import(const char *sym) {
  int slot = import_slot(sym);
  fixup(FX_ADRP_GOT, slot);
  ins(0x90000000 | X16);
  ins(0xF9400000 | 16u << 5 | X16); // ldr x16, [x16, #lo12] (filled in)
  ins(0xD63F0000 | 16u << 5);        // blr x16
}

// ------------------------------------------------------------ function state
static int nslots;
static Var *scope[4096];
static int nscope;
typedef struct {
  int label, kind, line;
} Stub;
static Stub stubs[4096];
static int nstubs;
typedef struct Loop {
  int brk, cont, depth;
  struct Loop *up;
} Loop;
static Loop *loop;

static i64 disp(Var *v) { return v->is_param ? 16 + 8 * v->slot : -8 * (i64)(v->slot + 1); }

static Var *x0_var;
static u64 x0_at;
static void load_var(int r, Var *v) {
  if (r == X0 && x0_var == v && x0_at == code.len && placed_at != code.len) return;
  if (v->reg) mov_rr(r, v->reg);
  else ldr(r, FP, disp(v));
  if (r == X0) x0_var = v, x0_at = code.len;
}
static void store_var(Var *v, int r) {
  if (v->reg) mov_rr(v->reg, r);
  else str(r, FP, disp(v));
  if (r == X0) x0_var = v, x0_at = code.len;
}
static void bind_slot(Var *v) {
  if (!v->is_param) v->slot = nslots++;
}
static void scope_push(Var *v) {
  if (!ty_is_ptr(v->type)) return;
  if (nscope == 4096) fatal("scope too deep");
  scope[nscope++] = v;
}
static int fn_label(Func *f) {
  if (!f->label) f->label = new_label();
  return f->label;
}
static int rt_label(const char *name) {
  Func *f = elab_find_func(name);
  if (!f || !f->queued) fatal("internal: runtime function %s not available", name);
  return fn_label(f);
}

static int panic_label(int kind, int line) {
  for (int i = 0; i < nstubs; i++)
    if (stubs[i].kind == kind && stubs[i].line == line) return stubs[i].label;
  if (nstubs == 4096) fatal("function too large");
  int l = new_label();
  stubs[nstubs].label = l;
  stubs[nstubs].kind = kind;
  stubs[nstubs++].line = line;
  return l;
}
static void panic_if(int cc, int kind, int line) {
  int l = panic_label(kind, line);
  if (cc == AL) b(l);
  else bcc(cc, l);
}

// ------------------------------------------------------- reference counting
static Type **drop_queue;
static int ndrop, capdrop;
static int drop_label(Type *t) {
  t = ty_strip(t);
  if (!t->drop_label) {
    t->drop_label = new_label();
    if (ndrop == capdrop) {
      int cap = capdrop ? capdrop * 2 : 64;
      Type **n = xalloc(sizeof(Type *) * (u64)cap);
      memcpy(n, drop_queue, sizeof(Type *) * (u64)ndrop);
      drop_queue = n;
      capdrop = cap;
    }
    drop_queue[ndrop++] = t;
  }
  return t->drop_label;
}

// Drops the reference in r. Clobbers everything except x0 (if keep_x0).
static bool plain_struct(Type *t);
static void free_inline(int r, u64 size);
static void release(int r, Type *t, bool keep_x0) {
  dec_mem(r);
  int skip = bcc_fwd(NE);
  if (plain_struct(t)) {
    free_inline(r, (u64)(16 + 8 * ty_ctor_nfields(ty_strip(t), 0)));
    patch(skip);
    return;
  }
  if (keep_x0) push(X0);
  push(r);
  bl(drop_label(t));
  pop(X1);
  if (keep_x0) pop(X0);
  patch(skip);
}
static void release_var(Var *v, bool keep_x0) {
  ldr(X1, FP, disp(v));
  int skip = 0;
  if (v->moved) skip = new_label(), cbz(X1, skip);
  release(X1, v->type, keep_x0);
  if (v->moved) patch(skip);
}
static void cleanup_to(int depth, bool keep_x0) {
  for (int i = nscope - 1; i >= depth; i--) release_var(scope[i], keep_x0);
}
static void scope_pop_to(int depth, bool keep_x0) {
  cleanup_to(depth, keep_x0);
  nscope = depth;
}
static bool has_value(Type *t) {
  t = ty_strip(t);
  return t->kind != K_UNIT && t->kind != K_NEVER;
}

// ------------------------------------------------------------- expressions
static void gen(Expr *e);
static u64 page_base;
static u64 global_addr(Global *g) { return page_base + BSS_RT_SIZE + 16 * (u64)g->index; }
static int *global_labels;

// Ensures the constant is initialised; leaves its slot address in x1.
static void global_ready(Global *g) {
  mov_ri(X1, global_addr(g));
  ldst(true, 1, X16, X1, 0);
  int ok = new_label();
  cbnz(X16, ok);
  bl(global_labels[g->index]);
  mov_ri(X1, global_addr(g));
  place(ok);
}

static void gen_path(Expr *e, int r) {
  if (e->kind == E_LOCAL) {
    load_var(r, e->var);
  } else if (e->kind == E_GLOBAL) {
    global_ready(e->glob);
    ldr(r, X1, 8);
  } else {
    gen_path(e->a, r);
    ldr(r, r, 16 + 8 * (i64)e->num);
  }
}

static bool is_simple(Expr *e) {
  if (e->kind == E_INT) return true;
  return e->kind == E_LOCAL && !ty_is_ptr(e->type);
}
// x0 = x0 (op) <simple>
static void alu_simple(int op, Expr *e) {
  if (e->kind == E_INT) alu_ri(op, X0, X0, (i64)e->num);
  else if (e->var->reg) alu_rrr(op, X0, X0, e->var->reg);
  else {
    ldr(X16, FP, disp(e->var));
    alu_rrr(op, X0, X0, X16);
  }
}
static void cmp_simple(Expr *e) {
  if (e->kind == E_INT) {
    if (e->num < 4096) cmp_ri(X0, (i64)e->num);
    else {
      mov_ri(X16, e->num);
      cmp_rr(X0, X16);
    }
  } else if (e->var->reg) cmp_rr(X0, e->var->reg);
  else {
    ldr(X16, FP, disp(e->var));
    cmp_rr(X0, X16);
  }
}

// Evaluates a and b into x0 and x1.
static void gen_two(Expr *a, Expr *b) {
  if (is_simple(b)) {
    gen(a);
    if (b->kind == E_INT) mov_ri(X1, b->num);
    else load_var(X1, b->var);
  } else {
    gen(a);
    push(X0);
    gen(b);
    mov_rr(X1, X0);
    pop(X0);
  }
}

static int cmp_cc(int op) {
  switch (op) {
  case OP_EQ: return EQ;
  case OP_NE: return NE;
  case OP_LT: return LO;
  case OP_LE: return LS;
  case OP_GT: return HI;
  default: return HS;
  }
}
static bool is_cmp(Expr *e) { return e->kind == E_OP && e->num >= OP_EQ && e->num <= OP_GE; }

static bool is_pure(Expr *e, int depth);
static int pure_need(Expr *e);
static int pure_in(Expr *e, int want, u32 avail);
#define SCRATCH 0x1FFu // x0-x8: the temporaries of arithmetic done in registers

static void gen_cmp_flags(Expr *e) {
  Expr *a = e->args[0], *b = e->args[1];
  if (is_pure(a, 0) && is_pure(b, 0) && pure_need(a) < 8 && pure_need(b) < 8) {
    int ra = pure_in(a, X0, SCRATCH);
    if (b->kind == E_INT && b->num < 4096) cmp_ri(ra, (i64)b->num);
    else cmp_rr(ra, pure_in(b, X1, SCRATCH & ~(1u << X0)));
    return;
  }
  if (is_simple(b)) {
    gen(a);
    cmp_simple(b);
  } else {
    gen_two(a, b);
    cmp_rr(X0, X1);
  }
}

static void gen_branch(Expr *e, int label, bool when) {
  if (is_cmp(e)) {
    gen_cmp_flags(e);
    int cc = cmp_cc((int)e->num);
    bcc(when ? cc : cc ^ 1, label);
    return;
  }
  if (e->kind == E_OP && e->num == OP_LNOT) {
    gen_branch(e->args[0], label, !when);
    return;
  }
  if (e->kind == E_INT) {
    if ((e->num != 0) == when) b(label);
    return;
  }
  if (e->kind == E_IF && ty_strip(e->type) == ty_bool) {
    if (e->c->kind == E_INT && e->c->num == 0) { // a && b
      if (!when) {
        gen_branch(e->a, label, false);
        gen_branch(e->b, label, false);
      } else {
        int skip = new_label();
        gen_branch(e->a, skip, false);
        gen_branch(e->b, label, true);
        place(skip);
      }
      return;
    }
    if (e->b->kind == E_INT && e->b->num == 1) { // a || b
      if (when) {
        gen_branch(e->a, label, true);
        gen_branch(e->c, label, true);
      } else {
        int skip = new_label();
        gen_branch(e->a, skip, true);
        gen_branch(e->c, label, false);
        place(skip);
      }
      return;
    }
  }
  gen(e);
  if (when) cbnz(X0, label);
  else cbz(X0, label);
}

static int log2_exact(u64 v) {
  if (!v || (v & (v - 1))) return -1;
  int n = 0;
  while (v >>= 1) n++;
  return n;
}

static void lsl_ri(int d, int n, int sh) { ins(0xD3400000 | (u32)((64 - sh) & 63) << 16 | (u32)(63 - sh) << 10 | (u32)n << 5 | (u32)d); }
static void lsr_ri(int d, int n, int sh) { ins(0xD3400000 | (u32)sh << 16 | 63u << 10 | (u32)n << 5 | (u32)d); }

static void gen_arith(Expr *e) {
  int op = (int)e->num;
  Expr *a = e->args[0], *b = e->args[1];
  Type *t = ty_strip(e->type);
  bool nat = t->kind == K_NAT;
  int bits = ty_bits(t);
  switch (op) {
  case OP_ADD: case OP_AND: case OP_OR: case OP_XOR: {
    int alu = op == OP_ADD ? (nat ? A_ADDS : A_ADD) : op == OP_AND ? A_AND : op == OP_OR ? A_ORR : A_EOR;
    if ((op == OP_OR || op == OP_XOR) && (bits == 32 || bits == 64) && a->kind == E_OP && b->kind == E_OP) {
      Expr *r = a->num == OP_SHR ? a : b, *l = a->num == OP_SHR ? b : a;
      if (r->num == OP_SHR && l->num == OP_SHL && r->args[1]->kind == E_INT && l->args[1]->kind == E_INT &&
          r->args[0]->kind == E_LOCAL && l->args[0]->kind == E_LOCAL && r->args[0]->var == l->args[0]->var &&
          r->args[1]->num > 0 && r->args[1]->num < (u64)bits && r->args[1]->num + l->args[1]->num == (u64)bits) {
        load_var(X0, r->args[0]->var);
        u32 n = (u32)r->args[1]->num; // extr d, s, s, #n is a rotate right
        if (bits == 64) ins(0x93C00000 | 0u << 16 | n << 10 | 0u << 5 | X0);
        else ins(0x13800000 | 0u << 16 | n << 10 | 0u << 5 | X0);
        return;
      }
    }
    if (is_simple(b)) {
      gen(a);
      alu_simple(alu, b);
    } else if (is_simple(a)) {
      gen(b);
      alu_simple(alu, a);
    } else {
      gen_two(a, b);
      alu_rrr(alu, X0, X0, X1);
    }
    if (op == OP_ADD) {
      if (nat) panic_if(HS, PANIC_NAT_OVERFLOW, e->line);
      else truncate(X0, bits);
    }
    return;
  }
  case OP_SUB:
    if (is_simple(b)) {
      gen(a);
      alu_simple(A_SUBS, b);
    } else {
      gen_two(a, b);
      alu_rrr(A_SUBS, X0, X0, X1);
    }
    if (nat) csel(X0, XZR, X0, LO); // truncated subtraction: a - b = 0 when b > a
    else truncate(X0, bits);
    return;
  case OP_MUL:
    gen_two(a, b);
    if (nat) {
      ins(0x9BC07C00 | 1u << 16 | 0u << 5 | X2); // umulh x2, x0, x1
      ins(0x9B007C00 | 1u << 16 | 0u << 5 | X0); // mul x0, x0, x1
      cbnz(X2, panic_label(PANIC_NAT_OVERFLOW, e->line));
    } else {
      ins(0x9B007C00 | 1u << 16 | 0u << 5 | X0);
      truncate(X0, bits);
    }
    return;
  case OP_DIV: case OP_MOD: {
    if (b->kind == E_INT && log2_exact(b->num) >= 0) {
      gen(a);
      int k = log2_exact(b->num);
      if (op == OP_DIV) {
        if (k) lsr_ri(X0, X0, k);
      } else {
        alu_ri(A_AND, X0, X0, (i64)(b->num - 1));
      }
      return;
    }
    gen_two(a, b);
    // udiv gives 0 for a zero divisor: x / 0 = 0 as in Lean, and x - 0 * 0 = x for x % 0
    ins(0x9AC00800 | 1u << 16 | 0u << 5 | X2); // udiv x2, x0, x1
    if (op == OP_DIV) mov_rr(X0, X2);
    else ins(0x9B008000 | 1u << 16 | 0u << 10 | 2u << 5 | X0); // msub x0, x2, x1, x0
    return;
  }
  case OP_SHL: case OP_SHR: {
    if (b->kind == E_INT) {
      gen(a);
      u64 n = b->num;
      if (nat) {
        if (n >= 64) {
          if (op == OP_SHR) mov_ri(X0, 0);
          else cbnz(X0, panic_label(PANIC_NAT_OVERFLOW, e->line)); // only 0 <<< n stays representable
        } else if (n) {
          if (op == OP_SHL) {
            lsr_ri(X2, X0, (int)(64 - n));
            cbnz(X2, panic_label(PANIC_NAT_OVERFLOW, e->line));
            lsl_ri(X0, X0, (int)n);
          } else {
            lsr_ri(X0, X0, (int)n);
          }
        }
      } else {
        n %= (u64)bits;
        if (n) {
          if (op == OP_SHL) lsl_ri(X0, X0, (int)n);
          else lsr_ri(X0, X0, (int)n);
        }
        if (op == OP_SHL) truncate(X0, bits);
      }
      return;
    }
    gen_two(a, b);
    u32 shl64 = 0x9AC02000, shr64 = 0x9AC02400;
    if (nat) {
      if (op == OP_SHR) {
        ins(shr64 | 1u << 16 | 0u << 5 | X0);
        cmp_ri(X1, 64);
        csel(X0, XZR, X0, HS);
      } else {
        // a count of 64 or more overflows unless the value is 0 (0 <<< n = 0): with a count of 64 or
        // more the flags are those of x0 - 0, otherwise Z; below, lslv takes the count modulo 64
        cmp_ri(X1, 64);
        ccmp_zero(X0, 4, HS);
        panic_if(NE, PANIC_NAT_OVERFLOW, e->line);
        ins(shl64 | 1u << 16 | 0u << 5 | X2); // x2 = x0 << x1
        ins(shr64 | 1u << 16 | 2u << 5 | X3); // x3 = x2 >> x1
        cmp_rr(X3, X0);
        panic_if(NE, PANIC_NAT_OVERFLOW, e->line);
        mov_rr(X0, X2);
      }
    } else {
      if (bits < 32) alu_ri(A_AND, X1, X1, bits - 1);
      u32 opc = op == OP_SHL ? shl64 : shr64;
      if (bits != 64) opc &= 0x7FFFFFFF; // the 32-bit form takes the count modulo 32
      ins(opc | 1u << 16 | 0u << 5 | X0);
      if (op == OP_SHL) truncate(X0, bits);
    }
    return;
  }
  }
  fatal("internal: gen_arith op %d", op);
}

// ---- arithmetic in registers
// A pure expression is arithmetic on numbers whose leaves are literals, number-valued locals and
// number-valued fields reached from a local: evaluating it calls nothing and touches no reference
// count, so it is computed in registers (x0-x8 as temporaries, the locals where they are kept) rather
// than through x0 and the Lean stack. Sethi-Ullman style: the left operand into the destination, the
// right one into a fresh temporary, a local kept in a register used where it is.
static bool pure_leaf(Expr *e) {
  if (e->kind == E_INT) return true;
  if (ty_is_ptr(e->type)) return false;
  if (e->kind == E_LOCAL) return true;
  if (e->kind != E_PROJ) return false;
  Expr *r = e->a;
  while (r->kind == E_PROJ) r = r->a;
  return r->kind == E_LOCAL;
}
static int reg_of(Expr *e) { return e->kind == E_LOCAL && !ty_is_ptr(e->type) ? e->var->reg : 0; }

static bool is_pure(Expr *e, int depth) {
  if (pure_leaf(e)) return true;
  if (depth > 24 || e->kind != E_OP || ty_is_ptr(e->type)) return false;
  switch (e->num) {
  case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD: case OP_AND: case OP_OR: case OP_XOR:
  case OP_SHL: case OP_SHR: case OP_EQ: case OP_NE: case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_MULHI:
    if (e->nargs != 2) return false;
    if (ty_is_ptr(e->args[0]->type) || ty_is_ptr(e->args[1]->type)) return false;
    return is_pure(e->args[0], depth + 1) && is_pure(e->args[1], depth + 1);
  case OP_NOT: case OP_LNOT: case OP_CONV: case OP_CAST: case OP_HOT:
    if (e->nargs != 1 || ty_is_ptr(e->args[0]->type)) return false;
    return is_pure(e->args[0], depth + 1);
  }
  return false;
}

// How many registers evaluating e into a destination takes, the destination included (0: e is a local
// already in a register).
static int pure_need(Expr *e) {
  if (reg_of(e)) return 0;
  if (e->kind != E_OP) return 1;
  if (e->nargs == 1) {
    int n = pure_need(e->args[0]);
    return n ? n : 1;
  }
  Expr *a = e->args[0], *b = e->args[1];
  int na = pure_need(a), nb = b->kind == E_INT ? 0 : pure_need(b);
  if (!na) return nb ? nb : 1;
  if (!nb) return na;
  return na > nb + 1 ? na : nb + 1;
}

static bool uses_reg(Expr *e, int r) {
  if (reg_of(e) == r) return true;
  if (e->kind != E_OP) return false;
  for (int i = 0; i < e->nargs; i++)
    if (uses_reg(e->args[i], r)) return true;
  return false;
}

static int pick_temp(u32 avail) {
  for (int r = 0; r < 9; r++)
    if ((avail >> r) & 1) return r;
  fatal("internal: out of temporaries");
}

static void gen_pure(Expr *e, int rd, u32 avail);
// A register holding the value of e: its own if it is a local kept in one, else `want`, computed.
static int pure_in(Expr *e, int want, u32 avail) {
  int r = reg_of(e);
  if (r) return r;
  gen_pure(e, want, avail);
  return want;
}

static void ror_ri(int d, int n, int sh, int bits) {
  if (bits == 64) ins(0x93C00000 | (u32)n << 16 | (u32)sh << 10 | (u32)n << 5 | (u32)d); // extr d, n, n, #sh
  else ins(0x13800000 | (u32)n << 16 | (u32)sh << 10 | (u32)n << 5 | (u32)d);
}

static void gen_pure(Expr *e, int rd, u32 avail) {
  avail |= 1u << rd;
  if (e->kind != E_OP) {
    int r = reg_of(e);
    if (r) mov_rr(rd, r);
    else if (e->kind == E_INT) mov_ri(rd, e->num);
    else if (e->kind == E_LOCAL) load_var(rd, e->var);
    else gen_path(e, rd);
    return;
  }
  int op = (int)e->num;
  Type *t = ty_strip(e->type);
  int bits = ty_bits(t);
  bool nat = t->kind == K_NAT;
  if (e->nargs == 1) {
    Expr *a = e->args[0];
    int ra = pure_in(a, rd, avail);
    switch (op) {
    case OP_NOT:
      ins(0xAA2003E0 | (u32)ra << 16 | (u32)rd); // mvn
      truncate(rd, bits);
      return;
    case OP_LNOT: alu_ri(A_EOR, rd, ra, 1); return;
    case OP_CONV:
      mov_rr(rd, ra);
      if (bits < ty_bits(a->type)) truncate(rd, bits);
      return;
    default: mov_rr(rd, ra); return; // OP_CAST, OP_HOT
    }
  }
  Expr *a = e->args[0], *b = e->args[1];
  // (x >>> n) ||| (x <<< (w - n)), as rotr is written: one rotation
  if ((op == OP_OR || op == OP_XOR) && (bits == 32 || bits == 64) && a->kind == E_OP && b->kind == E_OP) {
    Expr *r = a->num == OP_SHR ? a : b, *l = a->num == OP_SHR ? b : a;
    if (r->num == OP_SHR && l->num == OP_SHL && r->args[1]->kind == E_INT && l->args[1]->kind == E_INT &&
        r->args[0]->kind == E_LOCAL && l->args[0]->kind == E_LOCAL && r->args[0]->var == l->args[0]->var &&
        r->args[1]->num > 0 && r->args[1]->num < (u64)bits && r->args[1]->num + l->args[1]->num == (u64)bits) {
      int rx = pure_in(r->args[0], rd, avail);
      ror_ri(rd, rx, (int)r->args[1]->num, bits);
      return;
    }
  }
  bool imm = b->kind == E_INT;
  int ra, rb = -1;
  if (reg_of(a)) {
    ra = reg_of(a);
    if (!imm) rb = pure_in(b, rd, avail);
  } else if (imm || reg_of(b)) {
    ra = pure_in(a, rd, avail);
    if (!imm) rb = reg_of(b);
  } else {
    ra = pure_in(a, rd, avail);
    u32 rest = avail & ~(1u << rd) & SCRATCH;
    rb = pure_in(b, pick_temp(rest), rest);
  }
  // operations with no immediate form, and Nat addition and subtraction (whose carry is the overflow test, so
  // the immediate must not be turned around) beyond 12 bits: the literal into x16
  if (imm && (op == OP_MUL || op == OP_MULHI || ((op == OP_DIV || op == OP_MOD) && log2_exact(b->num) < 0) ||
              (nat && (op == OP_ADD || op == OP_SUB) && b->num >= 4096))) {
    mov_ri(X16, b->num);
    rb = X16, imm = false;
  }
  switch (op) {
  case OP_ADD: case OP_AND: case OP_OR: case OP_XOR: {
    int alu = op == OP_ADD ? (nat ? A_ADDS : A_ADD) : op == OP_AND ? A_AND : op == OP_OR ? A_ORR : A_EOR;
    if (imm) alu_ri(alu, rd, ra, (i64)b->num);
    else alu_rrr(alu, rd, ra, rb);
    if (op == OP_ADD) {
      if (nat) panic_if(HS, PANIC_NAT_OVERFLOW, e->line);
      else truncate(rd, bits);
    }
    return;
  }
  case OP_SUB:
    if (imm) alu_ri(A_SUBS, rd, ra, (i64)b->num);
    else alu_rrr(A_SUBS, rd, ra, rb);
    if (nat) csel(rd, XZR, rd, LO);
    else truncate(rd, bits);
    return;
  case OP_MUL:
    if (nat) {
      ins(0x9BC07C00 | (u32)rb << 16 | (u32)ra << 5 | X17); // umulh x17, ra, rb
      ins(0x9B007C00 | (u32)rb << 16 | (u32)ra << 5 | (u32)rd);
      cbnz(X17, panic_label(PANIC_NAT_OVERFLOW, e->line));
    } else {
      ins(0x9B007C00 | (u32)rb << 16 | (u32)ra << 5 | (u32)rd);
      truncate(rd, bits);
    }
    return;
  case OP_MULHI: ins(0x9BC07C00 | (u32)rb << 16 | (u32)ra << 5 | (u32)rd); return;
  case OP_DIV: case OP_MOD:
    if (imm) { // a power of two
      int k = log2_exact(b->num);
      if (op == OP_DIV) {
        if (k) lsr_ri(rd, ra, k);
        else mov_rr(rd, ra);
      } else alu_ri(A_AND, rd, ra, (i64)(b->num - 1));
      return;
    }
    ins(0x9AC00800 | (u32)rb << 16 | (u32)ra << 5 | X17); // udiv x17, ra, rb
    if (op == OP_DIV) mov_rr(rd, X17);
    else ins(0x9B008000 | (u32)rb << 16 | (u32)ra << 10 | 17u << 5 | (u32)rd); // msub rd, x17, rb, ra
    return;
  case OP_SHL: case OP_SHR:
    if (imm) {
      u64 n = b->num;
      if (nat) {
        if (n >= 64) {
          if (op == OP_SHR) mov_ri(rd, 0);
          else {
            cbnz(ra, panic_label(PANIC_NAT_OVERFLOW, e->line));
            mov_ri(rd, 0);
          }
        } else if (n) {
          if (op == OP_SHL) {
            lsr_ri(X17, ra, (int)(64 - n));
            cbnz(X17, panic_label(PANIC_NAT_OVERFLOW, e->line));
            lsl_ri(rd, ra, (int)n);
          } else lsr_ri(rd, ra, (int)n);
        } else mov_rr(rd, ra);
      } else {
        n %= (u64)bits;
        if (!n) mov_rr(rd, ra);
        else if (op == OP_SHL) lsl_ri(rd, ra, (int)n);
        else lsr_ri(rd, ra, (int)n);
        if (op == OP_SHL) truncate(rd, bits);
      }
      return;
    }
    {
      u32 shl64 = 0x9AC02000, shr64 = 0x9AC02400;
      if (nat) {
        cmp_ri(rb, 64);
        if (op == OP_SHR) {
          ins(shr64 | (u32)rb << 16 | (u32)ra << 5 | (u32)rd);
          csel(rd, XZR, rd, HS);
        } else {
          ccmp_zero(ra, 4, HS); // a count of 64 or more overflows unless ra is 0, as above
          panic_if(NE, PANIC_NAT_OVERFLOW, e->line);
          ins(shl64 | (u32)rb << 16 | (u32)ra << 5 | X17); // x17 = ra << rb
          ins(shr64 | (u32)rb << 16 | 17u << 5 | X16);      // x16 = x17 >> rb
          cmp_rr(X16, ra);
          panic_if(NE, PANIC_NAT_OVERFLOW, e->line);
          mov_rr(rd, X17);
        }
      } else {
        if (bits < 32) {
          alu_ri(A_AND, X17, rb, bits - 1);
          rb = X17;
        }
        u32 opc = op == OP_SHL ? shl64 : shr64;
        if (bits != 64) opc &= 0x7FFFFFFF;
        ins(opc | (u32)rb << 16 | (u32)ra << 5 | (u32)rd);
        if (op == OP_SHL) truncate(rd, bits);
      }
      return;
    }
  default: // comparisons
    if (imm) {
      if (b->num < 4096) cmp_ri(ra, (i64)b->num);
      else {
        mov_ri(X16, b->num);
        cmp_rr(ra, X16);
      }
    } else cmp_rr(ra, rb);
    cset(rd, cmp_cc(op));
    return;
  }
}

// Operands into an outgoing area: operand i at [x28 + 8i].
static void gen_operands(Expr **args, int n, const char *modes, bool *temps) {
  if (n == 0) return;
  sp_sub(8 * n);
  for (int i = 0; i < n; i++) {
    temps[i] = false;
    if (operand_deferred(args[i], modes[i])) continue;
    gen(args[i]);
    str(X0, LSP, 8 * i);
    temps[i] = modes[i] == 'b' && ty_is_ptr(args[i]->type);
  }
  for (int i = 0; i < n; i++) {
    Expr *a = args[i];
    if (!operand_deferred(a, modes[i])) continue;
    if (a->kind == E_INT) {
      store_imm(LSP, 8 * i, a->num);
      continue;
    } else if (a->kind == E_STR) {
      adr_data(X0, str_addr((int)a->num));
    } else if (a->kind == E_LOCAL && !ty_is_ptr(a->type) && a->var->reg) {
      str(a->var->reg, LSP, 8 * i);
      continue;
    } else if (a->kind == E_LOCAL) {
      load_var(X0, a->var);
      if (ty_is_ptr(a->type) && modes[i] == 'o') {
        if (a->move) store_imm(FP, disp(a->var), 0);
        else inc_mem(X0);
      }
    } else {
      gen_path(a, X0);
    }
    str(X0, LSP, 8 * i);
  }
}
static void release_temps(Expr **args, int n, bool *temps) {
  for (int i = 0; i < n; i++)
    if (temps[i]) {
      ldr(X1, LSP, 8 * i);
      release(X1, args[i]->type, true);
    }
}

// Rt.alloc and Rt.free keep a free list per size up to 1024 bytes, its head at Rt.freeLists + size / 2.
// An object of a fixed size is taken from (given back to) its list here, Rt.alloc called only when the
// list is empty. The address is read from Rt.freeLists itself (0: not known, always call).
static u64 freelists;
static u64 free_slot(u64 size) { return freelists + (((size + 15) & ~15ull) >> 1); }
static void gen_alloc_obj(int nfields, int tag) {
  u64 size = (u64)(16 + 8 * nfields);
  int done = 0;
  if (freelists && size <= 1024) {
    int slow = new_label();
    mov_ri(X16, free_slot(size));
    ldr(X0, X16, 0);
    cbz(X0, slow);
    ldr(X17, X0, 0);
    str(X17, X16, 0);
    done = b_fwd();
    place(slow);
  }
  push_imm(size);
  bl(rt_label("Rt.alloc"));
  pop(X1);
  if (done) patch(done);
  store_imm(X0, 0, 1);
  store_imm(X0, 8, (u64)tag);
}
// A structure of numbers only: freeing it is putting it on its list.
static bool plain_struct(Type *t) {
  t = ty_strip(t);
  if (t->kind != K_STRUCT || ty_nctors(t) != 1 || !freelists) return false;
  int nf = ty_ctor_nfields(t, 0);
  if (16 + 8 * nf > 1024) return false;
  for (int i = 0; i < nf; i++)
    if (ty_is_ptr(ty_ctor_field(t, 0, i))) return false;
  return true;
}
static void free_inline(int r, u64 size) { // r = the object; uses x16, x17
  mov_ri(X16, free_slot(size));
  ldr(X17, X16, 0);
  str(X17, r, 0);
  str(r, X16, 0);
}

static bool path_has_global(Expr *e) {
  while (e->kind == E_PROJ) e = e->a;
  return e->kind == E_GLOBAL;
}
// Borrowed read: x1 = the object, x0 = the index (if any). True when x1 is a temporary to release.
static bool gen_borrow_with_index(Expr *obj, Expr *idx) {
  if (expr_is_path(obj)) {
    if (idx) gen(idx);
    bool save = idx && path_has_global(obj);
    if (save) push(X0);
    gen_path(obj, X1);
    if (save) pop(X0);
    return false;
  }
  gen(obj);
  if (idx) {
    push(X0);
    gen(idx);
    pop(X1);
  } else {
    mov_rr(X1, X0);
  }
  return true;
}

// ---- shared subroutines, emitted once at the end (called with bl; they keep x19-x29)
static int sub_copy, sub_fill, sub_memeq, sub_zerorun, sub_plainrun, sub_sha256, sub_mont381, sub_add381, sub_sub381, sub_sha512, sub_blake2b, sub_mul25519, sub_sq25519, sub_crc32c, sub_aes128_block, sub_aes128_ctr, sub_ghash;
static int need_sub(int *l) {
  if (!*l) *l = new_label();
  return *l;
}

static void gen_vec(Expr *e);
static void gen_sha256_body(void);
static void gen_mont381_body(void);
static void gen_sha512_body(void);
static void gen_blake2b_body(void);
static void gen_fe25519_body(bool sq);
static void gen_crc32c_body(void);
static void gen_aes128_block_body(void);
static void gen_aes128_ctr_body(void);
static void gen_ghash_body(void);

static void gen_intrin(Expr *e) {
  int which = (int)e->num2, n = e->nargs;
  char modes[16];
  bool temps[16];
  op_modes(e, modes);
  if (which == IN_PTR) {
    Expr *a = e->args[0];
    if (!expr_is_path(a)) fatal("line %d: leanc_ptr needs a variable (the object must outlive the pointer)", e->line);
    gen_path(a, X0);
    return;
  }
  if (which == IN_OFPTR || which == IN_DROPPED) {
    gen(e->args[0]);
    return;
  }
  if (n > 14) fatal("line %d: too many arguments to an intrinsic", e->line);
  gen_operands(e->args, n, modes, temps);
  switch (which) {
  case IN_SYSCALL: { // the system layer, in Lean, takes the call as it is
    const char *f = target == TARGET_ARM64_MACOS ? "Darwin.syscall" : "LinuxArm.syscall";
    bl(rt_label(f));
    sp_add(8 * n);
    return;
  }
  case IN_SVC: // number, a..f
    pop(X8);
    for (int i = 0; i < 6; i++) pop(i);
    ins(0xD4000001);
    return;
  case IN_CCALL: {
    // "leanc_c_NAME" or "leanc_cvN_NAME": arguments in x0-x7, the variadic ones (after the first N) on sp
    const char *ext = e->fn->ext, *name;
    int named = n;
    if (str_starts(ext, "leanc_cv")) {
      named = ext[8] - '0';
      name = ext + 10;
    } else name = ext + 8;
    if (target != TARGET_ARM64_MACOS) fatal("line %d: C functions can only be called on macOS", e->line);
    int nv = n - named, spare = (nv * 8 + 15) & ~15;
    save_x9_x15();
    if (nv > 0) {
      alu_ri(A_SUB, 31, 31, spare);
      for (int i = 0; i < nv; i++) {
        ldr(X16, LSP, 8 * (named + i));
        str(X16, 31, 8 * i);
      }
    }
    for (int i = 0; i < named && i < 8; i++) ldr(i, LSP, 8 * i);
    call_import(fmt("_%s", name));
    if (nv > 0) alu_ri(A_ADD, 31, 31, spare);
    restore_x9_x15();
    sp_add(8 * n);
    return;
  }
  case IN_LOAD8: pop(X1); ldst(true, 1, X0, X1, 0); return;
  case IN_LOAD16: pop(X1); ldst(true, 2, X0, X1, 0); return;
  case IN_LOAD32: pop(X1); ldst(true, 4, X0, X1, 0); return;
  case IN_LOAD64: pop(X1); ldr(X0, X1, 0); return;
  case IN_STORE8: pop(X1); pop(X0); ldst(false, 1, X0, X1, 0); return;
  case IN_STORE16: pop(X1); pop(X0); ldst(false, 2, X0, X1, 0); return;
  case IN_STORE32: pop(X1); pop(X0); ldst(false, 4, X0, X1, 0); return;
  case IN_STORE64: pop(X1); pop(X0); str(X0, X1, 0); return;
  // AArch64 reorders plain accesses to different addresses: these order the ones after (before) them
  case IN_LOADACQ64: pop(X1); ins(0xC8DFFC00 | (u32)X1 << 5 | X0); return;          // ldar x0, [x1]
  case IN_STOREREL64: pop(X1); pop(X0); ins(0xC89FFC00 | (u32)X1 << 5 | X0); return; // stlr x0, [x1]
  case IN_LOADACQ32: pop(X1); ins(0x88DFFC00 | (u32)X1 << 5 | X0); return;          // ldar w0, [x1]
  case IN_STOREREL32: pop(X1); pop(X0); ins(0x889FFC00 | (u32)X1 << 5 | X0); return; // stlr w0, [x1]
  case IN_COPY: case IN_MOVE: // dst src n
    pop(X4), pop(X3), pop(X1);
    bl(need_sub(&sub_copy));
    return;
  case IN_FILL: // dst byte n
    pop(X4), pop(X0), pop(X1);
    bl(need_sub(&sub_fill));
    return;
  case IN_MEMEQ: // a b n -> Bool
    pop(X3), pop(X4), pop(X1);
    bl(need_sub(&sub_memeq));
    return;
  case IN_CAS32: // addr expected new -> previous value
    pop(X4), pop(X0), pop(X3);
    ins(0x88E0FC00 | 0u << 16 | 4u << 5 | X3); // casal w0, w3, [x4]
    truncate(X0, 32);
    return;
  case IN_CAS64:
    pop(X4), pop(X0), pop(X3);
    ins(0xC8E0FC00 | 0u << 16 | 4u << 5 | X3); // casal x0, x3, [x4]
    return;
  case IN_XADD64: // addr delta -> previous value
    pop(X4), pop(X1);
    ins(0xF8E00000 | 1u << 16 | 4u << 5 | X0); // ldaddal x1, x0, [x4]
    return;
  case IN_XCHG32: // addr value -> previous value
    pop(X4), pop(X1);
    ins(0xB8E08000 | 1u << 16 | 4u << 5 | X0); // swpal w1, w0, [x4]
    return;
  case IN_PAUSE: ins(0xD503203F); return; // yield
  case IN_ZERORUN:
    pop(X3), pop(X1);
    bl(need_sub(&sub_zerorun));
    return;
  case IN_PLAINRUN:
    pop(X3), pop(X1);
    bl(need_sub(&sub_plainrun));
    return;
  case IN_SHA256: // state, data, blocks
    pop(X4), pop(X3), pop(X1);
    bl(need_sub(&sub_sha256));
    return;
  case IN_CALL: // address, then x0 x1 x2
    pop(X16), pop(X0), pop(X1), pop(X2);
    save_x9_x15();
    ins(0xD63F0000 | 16u << 5);
    restore_x9_x15();
    return;
  case IN_RDTSC: ins(0xD53BE040 | X0); return; // mrs x0, cntvct_el0
  }
  fatal("internal: unknown intrinsic %d", which);
}

static void gen_op(Expr *e) {
  int op = (int)e->num, n = e->nargs;
  Type *t = ty_strip(e->type);
  char modes[64];
  bool temps[64];
  if (is_pure(e, 0) && pure_need(e) <= 9) {
    gen_pure(e, X0, SCRATCH);
    return;
  }
  switch (op) {
  case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD: case OP_AND: case OP_OR: case OP_XOR:
  case OP_SHL: case OP_SHR:
    gen_arith(e);
    return;
  case OP_NOT:
    gen(e->args[0]);
    ins(0xAA2003E0 | 0u << 16 | X0); // mvn x0, x0
    truncate(X0, ty_bits(t));
    return;
  case OP_EQ: case OP_NE: case OP_LT: case OP_LE: case OP_GT: case OP_GE:
    gen_cmp_flags(e);
    cset(X0, cmp_cc(op));
    return;
  case OP_LNOT:
    gen(e->args[0]);
    alu_ri(A_EOR, X0, X0, 1);
    return;
  case OP_CONV: {
    gen(e->args[0]);
    int from = ty_bits(e->args[0]->type), to = ty_bits(t);
    if (to < from) truncate(X0, to);
    return;
  }
  case OP_CAST:
    gen(e->args[0]);
    return;
  case OP_ARR_GET: case OP_BA_GET: {
    bool temp = gen_borrow_with_index(e->args[0], e->args[1]);
    ldr(X2, X1, 8);
    cmp_rr(X0, X2);
    panic_if(HS, PANIC_BOUNDS, e->line);
    if (op == OP_BA_GET) {
      alu_rrr(A_ADD, X16, X1, X0);
      ldst(true, 1, X0, X16, 24);
    } else {
      ins(0x8B000000 | 0u << 16 | 3u << 10 | 1u << 5 | X16); // add x16, x1, x0, lsl #3
      ldr(X0, X16, 24);
      if (ty_is_ptr(t)) inc_mem(X0);
    }
    if (temp) release(X1, e->args[0]->type, true);
    return;
  }
  case OP_ARR_SIZE: case OP_BA_SIZE: case OP_TAG: {
    bool temp = gen_borrow_with_index(e->args[0], NULL);
    ldr(X0, X1, 8);
    if (temp) release(X1, e->args[0]->type, true);
    return;
  }
  case OP_OPT_GET: {
    bool temp = gen_borrow_with_index(e->args[0], NULL);
    ldr(X16, X1, 8);
    cbz(X16, panic_label(PANIC_OPTION, e->line));
    ldr(X0, X1, 16);
    if (ty_is_ptr(t)) inc_mem(X0);
    if (temp) release(X1, e->args[0]->type, true);
    return;
  }
  case OP_ARR_SET: case OP_BA_SET: {
    bool ba = op == OP_BA_SET;
    Type *et = ba ? ty_u8 : t->elem;
    op_modes(e, modes);
    gen_operands(e->args, 3, modes, temps); // [x28] arr, [x28+8] index, [x28+16] value
    ldr(X0, LSP, 0);
    ldr(X16, X0, 0);
    cmp_ri(X16, 1);
    int fast = bcc_fwd(EQ);
    if (!ba) push_imm((u64)ty_is_ptr(et));
    push(X0);
    bl(rt_label(ba ? "Rt.baUnique" : "Rt.arrUnique"));
    sp_add(ba ? 8 : 16);
    patch(fast);
    ldr(X2, LSP, 8);
    ldr(X16, X0, 8);
    cmp_rr(X2, X16);
    panic_if(HS, PANIC_BOUNDS, e->line);
    ldr(X1, LSP, 16);
    if (ba) {
      alu_rrr(A_ADD, X16, X0, X2);
      ldst(false, 1, X1, X16, 24);
    } else {
      ins(0x8B000000 | 2u << 16 | 3u << 10 | 0u << 5 | X16); // add x16, x0, x2, lsl #3
      if (ty_is_ptr(et)) ldr(X3, X16, 24);
      str(X1, X16, 24);
    }
    sp_add(24);
    if (!ba && ty_is_ptr(et)) release(X3, et, true);
    return;
  }
  case OP_ARR_PUSH: case OP_BA_PUSH: {
    bool ba = op == OP_BA_PUSH;
    Type *et = ba ? ty_u8 : t->elem;
    op_modes(e, modes);
    sp_sub(8);
    gen_operands(e->args, 2, modes, temps); // [x28] arr, [x28+8] value
    store_imm(LSP, 16, (u64)ty_is_ptr(et));
    ldr(X0, LSP, 0);
    ldr(X16, X0, 0);
    cmp_ri(X16, 1);
    int slow1 = bcc_fwd(NE);
    ldr(X2, X0, 8);
    ldr(X16, X0, 16);
    cmp_rr(X2, X16);
    int slow2 = bcc_fwd(HS);
    ldr(X1, LSP, 8);
    if (ba) {
      alu_rrr(A_ADD, X16, X0, X2);
      ldst(false, 1, X1, X16, 24);
    } else {
      ins(0x8B000000 | 2u << 16 | 3u << 10 | 0u << 5 | X16);
      str(X1, X16, 24);
    }
    alu_ri(A_ADD, X2, X2, 1);
    str(X2, X0, 8);
    int done = b_fwd();
    patch(slow1);
    patch(slow2);
    bl(rt_label(ba ? "Rt.baPush" : "Rt.arrPush"));
    patch(done);
    sp_add(24);
    return;
  }
  case OP_ARR_POP: {
    Type *et = t->elem;
    gen(e->args[0]);
    ldr(X16, X0, 0);
    cmp_ri(X16, 1);
    int fast = bcc_fwd(EQ);
    push_imm((u64)ty_is_ptr(et));
    push(X0);
    bl(rt_label("Rt.arrUnique"));
    sp_add(16);
    patch(fast);
    ldr(X2, X0, 8);
    int empty = new_label();
    cbz(X2, empty);
    alu_ri(A_SUB, X2, X2, 1);
    str(X2, X0, 8);
    if (ty_is_ptr(et)) {
      ins(0x8B000000 | 2u << 16 | 3u << 10 | 0u << 5 | X16);
      ldr(X3, X16, 24);
      release(X3, et, true);
    }
    place(empty);
    return;
  }
  case OP_ARR_REPLICATE: {
    Type *et = t->elem;
    op_modes(e, modes);
    sp_sub(8);
    gen_operands(e->args, 2, modes, temps);
    store_imm(LSP, 16, (u64)ty_is_ptr(et));
    bl(rt_label("Rt.arrReplicate"));
    release_temps(e->args, 2, temps);
    sp_add(24);
    return;
  }
  case OP_ARR_EMPTY:
    gen(e->args[0]);
    push(X0);
    bl(rt_label("Rt.arrNew"));
    pop(X1);
    return;
  case OP_PANIC:
    gen(e->args[0]);
    push_imm((u64)e->line);
    push(X0);
    bl(fn_label(e->fn));
    return;
  case OP_BA_LE: {
    int w = (int)e->num2;
    bool temp = gen_borrow_with_index(e->args[0], e->args[1]);
    ldr(X2, X1, 8);
    alu_ri(A_SUBS, X2, X2, w);
    int slow1 = bcc_fwd(LO);
    cmp_rr(X0, X2);
    int slow2 = bcc_fwd(HI);
    alu_rrr(A_ADD, X16, X1, X0);
    ldst(true, w, X0, X16, 24);
    int done = b_fwd();
    patch(slow1);
    patch(slow2);
    push(X1);
    push_imm((u64)w);
    push(X0);
    push(X1);
    bl(rt_label("Rt.baLe"));
    sp_add(24);
    pop(X1);
    patch(done);
    if (temp) release(X1, e->args[0]->type, true);
    return;
  }
  case OP_BA_PUTLE: {
    int w = (int)e->num2;
    op_modes(e, modes);
    gen_operands(e->args, 3, modes, temps); // [x28] array, [x28+8] index, [x28+16] value
    ldr(X0, LSP, 0);
    ldr(X16, X0, 0);
    cmp_ri(X16, 1);
    int fast = bcc_fwd(EQ);
    push(X0);
    bl(rt_label("Rt.baUnique"));
    sp_add(8);
    patch(fast);
    ldr(X2, LSP, 8);
    ldr(X3, X0, 8);
    alu_ri(A_SUBS, X3, X3, w);
    panic_if(LO, PANIC_BOUNDS, e->line);
    cmp_rr(X2, X3);
    panic_if(HI, PANIC_BOUNDS, e->line);
    ldr(X1, LSP, 16);
    alu_rrr(A_ADD, X16, X0, X2);
    ldst(false, w, X1, X16, 24);
    sp_add(24);
    return;
  }
  case OP_HOT:
    gen(e->args[0]);
    return;
  case OP_MULHI:
    gen_two(e->args[0], e->args[1]);
    ins(0x9BC07C00 | 1u << 16 | 0u << 5 | X0); // umulh x0, x0, x1
    return;
  case OP_CPU: // in CPUID's shape, worked out by the system layer
    bl(rt_label(target == TARGET_ARM64_MACOS ? "Darwin.cpuBits" : "LinuxArm.cpuBits"));
    return;
  case OP_VEC:
    gen_vec(e);
    return;
  case OP_HASHBLOCKS: {
    // [x28] the state (owned, made unique, returned), [x28+8] the data (borrowed), [x28+16] off, [x28+24] blocks;
    // BLAKE2b: [x28+32] the counter, [x28+40] the last-block flag
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    ldr(X0, LSP, 0);
    ldr(X16, X0, 0);
    cmp_ri(X16, 1);
    int fast = bcc_fwd(EQ);
    push(X0);
    bl(rt_label("Rt.baUnique"));
    sp_add(8);
    str(X0, LSP, 0);
    patch(fast);
    ldr(X2, X0, 8);
    cmp_ri(X2, 64);
    panic_if(LO, PANIC_BOUNDS, e->line);
    ldr(X1, LSP, 24);
    ldr(X2, LSP, 16);
    ldr(X3, LSP, 8);
    ldr(X5, X3, 8);
    if (e->num2 == 1) {
      lsr_ri(X6, X5, 7);
      cmp_rr(X1, X6); // blocks <= size / 128
      panic_if(HI, PANIC_BOUNDS, e->line);
      ins(0xCB000000 | 1u << 16 | 7u << 10 | 5u << 5 | X6); // sub x6, x5, x1, lsl #7
      cmp_rr(X2, X6); // off <= size - 128 blocks
      panic_if(HI, PANIC_BOUNDS, e->line);
    } else { // BLAKE2b reads bytes past the end as zero (its padding), and an `off` past the end reads only
      // zeros and counts none of the data's bytes, as from `off = size` (Ref.blake2bBlocks): off := min off size
      cmp_rr(X2, X5);
      csel(X2, X5, X2, HI);
      lsr_ri(X6, X1, 50); // no more than 2^50 blocks, so that their bytes can be counted
      cbnz(X6, panic_label(PANIC_BOUNDS, e->line));
      alu_ri(A_ADD, X6, X3, 24);
      alu_rrr(A_ADD, X6, X6, X5); // x6: the end of the data
    }
    alu_ri(A_ADD, X3, X3, 24);
    alu_rrr(A_ADD, X3, X3, X2);
    alu_ri(A_ADD, X4, X0, 24);
    push(X0);
    if (e->num2 == 1) bl(need_sub(&sub_sha512));
    else {
      ldr(X2, LSP, 8 + 32);
      ldr(X5, LSP, 8 + 40);
      bl(need_sub(&sub_blake2b));
    }
    pop(X0);
    release_temps(e->args, n, temps);
    sp_add(8 * n);
    return;
  }
  case OP_MONT381: {
    // a new Bls.Fp (Ed25519.Fe): one constructor, six (ten) words; then the shared routine on the words of
    // the operands (x2, x3: the same for a square) and of the result (x4)
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    int k = (int)e->num2;
    gen_alloc_obj(k >= 3 ? 10 : 6, 0);
    ldr(X2, LSP, 0);
    alu_ri(A_ADD, X2, X2, 16);
    if (n > 1) {
      ldr(X3, LSP, 8);
      alu_ri(A_ADD, X3, X3, 16);
    } else mov_rr(X3, X2);
    alu_ri(A_ADD, X4, X0, 16);
    push(X0);
    int *sub = k == 0 ? &sub_mont381 : k == 1 ? &sub_add381 : k == 2 ? &sub_sub381 : k == 3 ? &sub_mul25519 : &sub_sq25519;
    bl(need_sub(sub));
    pop(X0);
    release_temps(e->args, n, temps);
    sp_add(8 * n);
    return;
  }
  case OP_CRC32C: {
    // [x28] crc (UInt32), [x28+8] data (borrowed ByteArray), [x28+16] off, [x28+24] len -> UInt32
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    ldr(X0, LSP, 0);
    ldr(X3, LSP, 8);
    ldr(X2, LSP, 16);
    ldr(X1, LSP, 24);
    ldr(X4, X3, 8); // data.size
    cmp_rr(X2, X4);
    int zero_len = bcc_fwd(HS);
    alu_rrr(A_SUB, X5, X4, X2); // avail = size - off
    cmp_rr(X1, X5);
    csel(X1, X5, X1, HI); // len = min(len, avail)
    alu_ri(A_ADD, X3, X3, 24);
    alu_rrr(A_ADD, X3, X3, X2);
    int call_sub = b_fwd();
    patch(zero_len);
    mov_ri(X1, 0);
    patch(call_sub);
    bl(need_sub(&sub_crc32c));
    release_temps(e->args, n, temps);
    sp_add(8 * n);
    return;
  }
  case OP_AES128: {
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    if (e->num2 == 1) {
      // Fast.aes128Block (rk176 src : ByteArray) (off : Nat) : ByteArray
      ldr(X2, LSP, 0);
      ldr(X5, X2, 8);
      cmp_ri(X5, 176);
      panic_if(LO, PANIC_BOUNDS, e->line);
      ldr(X3, LSP, 8);
      ldr(X5, X3, 8);
      cmp_ri(X5, 16);
      panic_if(LO, PANIC_BOUNDS, e->line);
      alu_ri(A_SUB, X5, X5, 16);
      ldr(X1, LSP, 16);
      cmp_rr(X1, X5);
      panic_if(HI, PANIC_BOUNDS, e->line);
      mov_ri(X0, 16);
      push(X0);
      bl(rt_label("Rt.baNew"));
      sp_add(8);
      mov_ri(X1, 16);
      str(X1, X0, 8);
      ldr(X2, LSP, 0);
      alu_ri(A_ADD, X2, X2, 24);
      ldr(X3, LSP, 8);
      ldr(X1, LSP, 16);
      alu_ri(A_ADD, X3, X3, 24);
      alu_rrr(A_ADD, X3, X3, X1);
      alu_ri(A_ADD, X4, X0, 24);
      push(X0);
      bl(need_sub(&sub_aes128_block));
      pop(X0);
    } else {
      // Fast.aes128Ctr (rk176 iv12 : ByteArray) (ctr0 : UInt32) (data : ByteArray) : ByteArray
      ldr(X2, LSP, 0);
      ldr(X5, X2, 8);
      cmp_ri(X5, 176);
      panic_if(LO, PANIC_BOUNDS, e->line);
      ldr(X3, LSP, 8);
      ldr(X5, X3, 8);
      cmp_ri(X5, 12);
      panic_if(LO, PANIC_BOUNDS, e->line);
      ldr(X0, LSP, 24);
      ldr(X16, X0, 0);
      cmp_ri(X16, 1);
      int fast = bcc_fwd(EQ);
      push(X0);
      bl(rt_label("Rt.baUnique"));
      sp_add(8);
      str(X0, LSP, 24);
      patch(fast);
      ldr(X1, X0, 8); // data.size
      alu_ri(A_ADD, X4, X0, 24);
      ldr(X2, LSP, 0);
      alu_ri(A_ADD, X2, X2, 24);
      ldr(X3, LSP, 8);
      alu_ri(A_ADD, X3, X3, 24);
      ldr(X5, LSP, 16); // ctr0
      push(X0);
      bl(need_sub(&sub_aes128_ctr));
      pop(X0);
    }
    release_temps(e->args, n, temps);
    sp_add(8 * n);
    return;
  }
  case OP_GHASH: {
    // Fast.ghashBlocks (h16 x16 data : ByteArray) (off nBlocks : Nat) : ByteArray
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    ldr(X2, LSP, 0);
    ldr(X5, X2, 8);
    cmp_ri(X5, 16);
    panic_if(LO, PANIC_BOUNDS, e->line);
    ldr(X0, LSP, 8);
    ldr(X16, X0, 0);
    cmp_ri(X16, 1);
    int fast = bcc_fwd(EQ);
    push(X0);
    bl(rt_label("Rt.baUnique"));
    sp_add(8);
    str(X0, LSP, 8);
    patch(fast);
    ldr(X5, X0, 8);
    cmp_ri(X5, 16);
    panic_if(LO, PANIC_BOUNDS, e->line);
    ldr(X3, LSP, 16); // data
    ldr(X5, X3, 8);   // data.size
    ldr(X6, LSP, 24); // off
    ldr(X1, LSP, 32); // nBlocks
    lsr_ri(X7, X5, 4);
    cmp_rr(X1, X7); // nBlocks <= size / 16
    panic_if(HI, PANIC_BOUNDS, e->line);
    ins(0xCB000000 | 1u << 16 | 4u << 10 | 5u << 5 | X7); // sub x7, x5, x1, lsl #4
    cmp_rr(X6, X7); // off <= size - 16 * nBlocks
    panic_if(HI, PANIC_BOUNDS, e->line);
    ldr(X2, LSP, 0);
    alu_ri(A_ADD, X2, X2, 24);
    alu_ri(A_ADD, X3, X3, 24);
    alu_rrr(A_ADD, X3, X3, X6);
    alu_ri(A_ADD, X4, X0, 24);
    push(X0);
    bl(need_sub(&sub_ghash));
    pop(X0);
    release_temps(e->args, n, temps);
    sp_add(8 * n);
    return;
  }
  case OP_RTCALL:
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    bl(fn_label(e->fn));
    release_temps(e->args, n, temps);
    sp_add(8 * n);
    return;
  case OP_INTRIN:
    gen_intrin(e);
    return;
  }
  fatal("internal: gen_op %d", op);
}

// ---- pattern matching
static void pat_load(Var *root, int *path, int depth, int r) {
  load_var(r, root);
  for (int i = 0; i < depth; i++) ldr(r, r, 16 + 8 * path[i]);
}
static void pat_test(Pat *p, Var *root, int *path, int depth, int fail) {
  if (p->kind == P_INT) {
    pat_load(root, path, depth, X0);
    if (p->num < 4096) cmp_ri(X0, (i64)p->num);
    else {
      mov_ri(X1, p->num);
      cmp_rr(X0, X1);
    }
    bcc(NE, fail);
  } else if (p->kind == P_CTOR) {
    if (ty_nctors(p->type) > 1) {
      pat_load(root, path, depth, X0);
      ldr(X16, X0, 8);
      cmp_ri(X16, (i64)p->num);
      bcc(NE, fail);
    }
    for (int i = 0; i < p->nsub; i++) {
      path[depth] = i;
      pat_test(p->sub[i], root, path, depth + 1, fail);
    }
  }
}
static void pat_bind(Pat *p, Var *root, int *path, int depth) {
  if (p->kind == P_VAR) {
    bind_slot(p->var);
    pat_load(root, path, depth, X0);
    if (ty_is_ptr(p->type)) inc_mem(X0);
    store_var(p->var, X0);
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
  int end = new_label();
  int path[32];
  bool value = has_value(e->type);
  for (int a = 0; a < e->narms; a++) {
    Arm *arm = &e->arms[a];
    int next = new_label();
    int depth = nscope;
    for (int i = 0; i < arm->npats; i++) pat_test(arm->pats[i], e->args[i]->var, path, 0, next);
    for (int i = 0; i < arm->npats; i++) {
      Pat *p = arm->pats[i];
      Var *root = e->args[i]->var;
      if (pat_can_steal(p)) {
        root->moved = true;
        ldr(X0, FP, disp(root));
        ldr(X16, X0, 0);
        cmp_ri(X16, 1);
        int shared = new_label(), bound = new_label();
        bcc(NE, shared);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) {
            bind_slot(p->sub[k]->var);
            ldr(X1, X0, 16 + 8 * k);
            store_var(p->sub[k]->var, X1);
          }
        push_imm((u64)(16 + 8 * p->nsub));
        push(X0);
        bl(rt_label("Rt.free"));
        sp_add(16);
        store_imm(FP, disp(root), 0);
        b(bound);
        place(shared);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) {
            ldr(X1, X0, 16 + 8 * k);
            if (ty_is_ptr(p->sub[k]->type)) inc_mem(X1);
            store_var(p->sub[k]->var, X1);
          }
        place(bound);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) scope_push(p->sub[k]->var);
      } else {
        pat_bind(p, root, path, 0);
      }
    }
    gen(arm->body);
    scope_pop_to(depth, value);
    b(end);
    place(next);
  }
  panic_if(AL, PANIC_MATCH, e->line);
  place(end);
}

static void gen(Expr *e) {
  switch (e->kind) {
  case E_INT: mov_ri(X0, e->num); return;
  case E_UNIT: return;
  case E_STR: adr_data(X0, str_addr((int)e->num)); return;
  case E_LOCAL:
    load_var(X0, e->var);
    if (ty_is_ptr(e->type)) {
      if (e->move) store_imm(FP, disp(e->var), 0);
      else inc_mem(X0);
    }
    return;
  case E_GLOBAL:
    global_ready(e->glob);
    ldr(X0, X1, 8);
    if (ty_is_ptr(e->type)) inc_mem(X0);
    return;
  case E_CALL: {
    if (e->nargs > 60) fatal("line %d: too many arguments", e->line);
    char modes[64];
    bool temps[64];
    op_modes(e, modes);
    gen_operands(e->args, e->nargs, modes, temps);
    bl(fn_label(e->fn));
    sp_add(8 * e->nargs);
    return;
  }
  case E_OP: gen_op(e); return;
  case E_CTOR: {
    int n = e->nargs;
    if (n == 0) {
      adr_data(X0, tag_addr((int)e->num));
      return;
    }
    if (n > 60) fatal("line %d: constructors with more than 60 fields are not supported", e->line);
    char modes[64];
    bool temps[64];
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    gen_alloc_obj(n, (int)e->num);
    for (int i = 0; i < n; i++) {
      ldr(X1, LSP, 8 * i);
      str(X1, X0, 16 + 8 * i);
    }
    sp_add(8 * n);
    return;
  }
  case E_ARRLIT: {
    int n = e->nargs;
    char modes[64];
    bool temps[64];
    if (n > 60) {
      push_imm((u64)n);
      bl(rt_label("Rt.arrNew"));
      pop(X1);
      store_imm(X0, 8, (u64)n);
      push(X0);
      for (int pass = 0; pass < 2; pass++)
        for (int i = 0; i < n; i++) {
          if (operand_deferred(e->args[i], 'o') != (pass == 1)) continue;
          gen(e->args[i]);
          ldr(X1, LSP, 0);
          str(X0, X1, 24 + 8 * (i64)i);
        }
      pop(X0);
      return;
    }
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    push_imm((u64)n);
    bl(rt_label("Rt.arrNew"));
    pop(X1);
    store_imm(X0, 8, (u64)n);
    for (int i = 0; i < n; i++) {
      ldr(X1, LSP, 8 * i);
      str(X1, X0, 24 + 8 * i);
    }
    sp_add(8 * n);
    return;
  }
  case E_PROJ: {
    i64 off = 16 + 8 * (i64)e->num;
    if (expr_is_path(e->a)) {
      gen_path(e->a, X0);
      ldr(X0, X0, off);
      if (ty_is_ptr(e->type)) inc_mem(X0);
    } else {
      gen(e->a);
      mov_rr(X1, X0);
      ldr(X0, X1, off);
      if (ty_is_ptr(e->type)) inc_mem(X0);
      release(X1, e->a->type, true);
    }
    return;
  }
  case E_UPDATE: {
    int n = e->nargs;
    Type *t = ty_strip(e->type);
    int nf = ty_ctor_nfields(t, 0);
    if (nf > 64) fatal("line %d: structure update on a structure with more than 64 fields", e->line);
    Expr *ops[64];
    char modes[64];
    bool temps[64];
    for (int i = 0; i < n; i++) ops[i] = e->args[i], modes[i] = 'o';
    ops[n] = e->a;
    modes[n] = 'o';
    gen_operands(ops, n + 1, modes, temps);
    ldr(X0, LSP, 8 * n);
    ldr(X16, X0, 0);
    cmp_ri(X16, 1);
    int fast = bcc_fwd(EQ);
    u64 mask = 0;
    for (int i = 0; i < nf; i++)
      if (ty_is_ptr(ty_ctor_field(t, 0, i))) mask |= 1ull << i;
    push_imm(mask);
    push_imm((u64)nf);
    push(X0);
    bl(rt_label("Rt.objUnique"));
    sp_add(24);
    str(X0, LSP, 8 * n);
    patch(fast);
    for (int i = 0; i < n; i++) {
      i64 off = 16 + 8 * (i64)e->fields[i];
      ldr(X1, LSP, 8 * i);
      if (ty_is_ptr(e->args[i]->type)) {
        ldr(X2, X0, off);
        str(X2, LSP, 8 * i);
      }
      str(X1, X0, off);
    }
    for (int i = 0; i < n; i++)
      if (ty_is_ptr(e->args[i]->type)) {
        ldr(X1, LSP, 8 * i);
        release(X1, e->args[i]->type, false);
      }
    ldr(X0, LSP, 8 * n);
    sp_add(8 * (n + 1));
    return;
  }
  case E_IF: {
    int els = new_label(), end = new_label();
    gen_branch(e->a, els, false);
    gen(e->b);
    if (e->c->kind == E_UNIT) {
      place(els);
      return;
    }
    b(end);
    place(els);
    gen(e->c);
    place(end);
    return;
  }
  case E_LET: {
    int r = e->var->reg;
    if (r && is_pure(e->a, 0) && !uses_reg(e->a, r) && pure_need(e->a) <= 9) {
      gen_pure(e->a, r, SCRATCH);
      bind_slot(e->var);
    } else {
      gen(e->a);
      bind_slot(e->var);
      store_var(e->var, X0);
    }
    int depth = nscope;
    scope_push(e->var);
    gen(e->b);
    scope_pop_to(depth, has_value(e->type));
    return;
  }
  case E_SEQ:
    for (int i = 0; i < e->nargs; i++) {
      gen(e->args[i]);
      if (i < e->nargs - 1 && ty_is_ptr(e->args[i]->type)) release(X0, e->args[i]->type, false);
    }
    return;
  case E_ASSIGN: {
    Expr *u = e->a;
    if (u->kind == E_OP && (u->num == OP_ARR_SET || u->num == OP_BA_SET || u->num == OP_BA_PUTLE) &&
        u->args[0]->kind == E_LOCAL && u->args[0]->var == e->var && u->args[0]->move &&
        !(u->num == OP_ARR_SET && ty_is_ptr(ty_strip(u->type)->elem))) {
      bool ba = u->num != OP_ARR_SET;
      int w = u->num == OP_BA_PUTLE ? (int)u->num2 : u->num == OP_BA_SET ? 1 : 8;
      Expr *idx = u->args[1], *val = u->args[2];
      if (is_simple(idx)) { // the value in x1, the index in x2
        gen(val);
        mov_rr(X1, X0);
        if (idx->kind == E_INT) mov_ri(X2, idx->num);
        else load_var(X2, idx->var);
      } else {
        gen(idx);
        push(X0);
        gen(val);
        mov_rr(X1, X0);
        pop(X2);
      }
      ldr(X0, FP, disp(e->var));
      ldr(X16, X0, 0);
      cmp_ri(X16, 1);
      int fast = bcc_fwd(EQ);
      push(X1);
      push(X2);
      if (!ba) push_imm(0);
      push(X0);
      bl(rt_label(ba ? "Rt.baUnique" : "Rt.arrUnique"));
      sp_add(ba ? 8 : 16);
      pop(X2);
      pop(X1);
      str(X0, FP, disp(e->var));
      patch(fast);
      if (w == 1 || !ba) {
        ldr(X16, X0, 8);
        cmp_rr(X2, X16);
        panic_if(HS, PANIC_BOUNDS, e->line);
      } else {
        ldr(X3, X0, 8);
        alu_ri(A_SUBS, X3, X3, w);
        panic_if(LO, PANIC_BOUNDS, e->line);
        cmp_rr(X2, X3);
        panic_if(HI, PANIC_BOUNDS, e->line);
      }
      if (!ba) {
        ins(0x8B000000 | 2u << 16 | 3u << 10 | 0u << 5 | X16);
        str(X1, X16, 24);
      } else {
        alu_rrr(A_ADD, X16, X0, X2);
        ldst(false, w, X1, X16, 24);
      }
      return;
    }
    if (e->var->reg && is_pure(e->a, 0) && !uses_reg(e->a, e->var->reg) && pure_need(e->a) <= 9) {
      gen_pure(e->a, e->var->reg, SCRATCH);
      return;
    }
    gen(e->a);
    if (ty_is_ptr(e->var->type)) {
      ldr(X1, FP, disp(e->var));
      str(X0, FP, disp(e->var));
      int skip = 0;
      if (e->var->moved) skip = new_label(), cbz(X1, skip);
      release(X1, e->var->type, false);
      if (e->var->moved) patch(skip);
    } else {
      store_var(e->var, X0);
    }
    return;
  }
  case E_LOOP: {
    Loop l = {new_label(), new_label(), nscope, loop};
    int head = new_label();
    place(head);
    if (e->a) gen_branch(e->a, l.brk, false);
    loop = &l;
    gen(e->b);
    loop = l.up;
    place(l.cont);
    if (e->c) gen(e->c);
    b(head);
    place(l.brk);
    return;
  }
  case E_BREAK:
    cleanup_to(loop->depth, false);
    b(loop->brk);
    return;
  case E_CONTINUE:
    cleanup_to(loop->depth, false);
    b(loop->cont);
    return;
  case E_RETURN:
    gen(e->a);
    cleanup_to(e->block->depth, has_value(e->block->type));
    b(e->block->label);
    return;
  case E_BLOCK: {
    Loop *save = loop;
    loop = NULL;
    e->label = new_label();
    e->depth = nscope;
    gen(e->a);
    place(e->label);
    loop = save;
    return;
  }
  case E_MATCH: gen_match(e); return;
  }
  fatal("internal: gen: unknown node %d", e->kind);
}

// ------------------------------------------------------------- functions
static void count_uses(Expr *e, u64 w) {
  if (!e) return;
  if ((e->kind == E_LOCAL || e->kind == E_LET || e->kind == E_ASSIGN) && e->var) e->var->uses += w;
  if (e->kind == E_LET && e->a && e->a->kind == E_OP && e->a->num == OP_HOT) e->var->uses += 1ull << 40;
  u64 inner = e->kind == E_LOOP && w < 4096 ? w * 8 : w;
  count_uses(e->a, inner);
  count_uses(e->b, inner);
  count_uses(e->c, inner);
  for (int i = 0; i < e->nargs; i++) count_uses(e->args[i], w);
  for (int i = 0; i < e->narms; i++) count_uses(e->arms[i].body, w);
}

// Registers kept across calls: x19-x27 and x9-x15, sixteen where x86 has five. A function saves those
// it uses; around a call into the C library (which may change x9-x15) they are saved by the caller.
//
// Which number-valued local lives in which register comes from its live range: the stretch of the code
// between its definition and its last use, in the order gen() emits code (a loop stretches the range of
// every local it uses but does not define over all of it). Locals whose ranges do not meet share a
// register, so the long straight-line arithmetic of the field and hash code keeps nearly everything in
// registers. Busier locals (loops count eight times) choose first.
#define NKEEP 16
static const int keep_regs[NKEEP] = {19, 20, 21, 22, 23, 24, 25, 26, 27, 9, 10, 11, 12, 13, 14, 15};
static int *ra_first, *ra_last, ra_pos, ra_n;
static Var **ra_vars;
static bool ra_ok(Var *v) { return v && v->id >= 0 && v->id < ra_n && ra_vars[v->id] == v; }
static void ra_def(Var *v) {
  if (!ra_ok(v)) return;
  if (ra_first[v->id] < 0) ra_first[v->id] = ra_pos;
  ra_last[v->id] = ra_pos++;
}
static void ra_use(Var *v) {
  if (!ra_ok(v)) return;
  if (ra_first[v->id] < 0) ra_first[v->id] = ra_pos; // (cannot happen: defined before used)
  ra_last[v->id] = ra_pos++;
}
static void ra_pat(Pat *p) {
  if (p->kind == P_VAR) ra_def(p->var);
  for (int i = 0; i < p->nsub; i++) ra_pat(p->sub[i]);
}
static Var *ra_root(Expr *e) {
  while (e->kind == E_PROJ) e = e->a;
  return e->kind == E_LOCAL ? e->var : NULL;
}
static void ra_walk(Expr *e);
// Operands: compound ones in order, then every plain local and path root, whose reads gen_operands defers
// until the compound ones are done (reading them later than they are read only makes ranges longer).
static void ra_operands(Expr **args, int n) {
  for (int i = 0; i < n; i++)
    if (!expr_is_path(args[i]) && args[i]->kind != E_INT && args[i]->kind != E_STR) ra_walk(args[i]);
  for (int i = 0; i < n; i++)
    if (expr_is_path(args[i])) ra_use(ra_root(args[i]));
}
static void ra_walk(Expr *e) {
  if (!e) return;
  switch (e->kind) {
  case E_INT: case E_STR: case E_UNIT: case E_GLOBAL: case E_BREAK: case E_CONTINUE: return;
  case E_LOCAL: ra_use(e->var); return;
  case E_CALL: case E_CTOR: case E_ARRLIT: case E_OP: ra_operands(e->args, e->nargs); return;
  case E_PROJ:
    if (expr_is_path(e->a)) ra_use(ra_root(e->a));
    else ra_walk(e->a);
    return;
  case E_UPDATE:
    ra_operands(e->args, e->nargs);
    ra_operands(&e->a, 1);
    return;
  case E_IF: ra_walk(e->a), ra_walk(e->b), ra_walk(e->c); return;
  case E_LET:
    ra_walk(e->a);
    ra_def(e->var);
    ra_walk(e->b);
    return;
  case E_SEQ:
    for (int i = 0; i < e->nargs; i++) ra_walk(e->args[i]);
    return;
  case E_ASSIGN:
    ra_walk(e->a);
    ra_use(e->var);
    return;
  case E_LOOP: {
    int start = ra_pos++;
    ra_walk(e->a);
    ra_walk(e->b);
    ra_walk(e->c);
    int end = ra_pos++;
    for (int i = 0; i < ra_n; i++) // used in the loop, defined before it: live all through it
      if (ra_first[i] >= 0 && ra_first[i] < start && ra_last[i] > start && ra_last[i] < end) ra_last[i] = end;
    return;
  }
  case E_RETURN: ra_walk(e->a); return;
  case E_BLOCK: ra_walk(e->a); return;
  case E_MATCH:
    for (int a = 0; a < e->narms; a++) {
      for (int i = 0; i < e->nargs; i++) ra_use(e->args[i]->var);
      for (int i = 0; i < e->arms[a].npats; i++) ra_pat(e->arms[a].pats[i]);
      ra_walk(e->arms[a].body);
    }
    for (int i = 0; i < e->nargs; i++) ra_use(e->args[i]->var);
    return;
  }
  fatal("internal: register allocation: unknown node %d", e->kind);
}

static int assign_registers(Expr *body, Var **vars, int nvars, int nparams) {
  for (int i = 0; i < nvars; i++) vars[i]->uses = 0, vars[i]->reg = 0;
  count_uses(body, 1);
  ra_n = nvars;
  ra_vars = vars;
  ra_first = xalloc(sizeof(int) * (u64)(nvars + 1));
  ra_last = xalloc(sizeof(int) * (u64)(nvars + 1));
  for (int i = 0; i < nvars; i++) ra_first[i] = ra_last[i] = -1;
  ra_pos = 0;
  for (int i = 0; i < nparams; i++) ra_def(vars[i]);
  ra_walk(body);
  // candidates, busiest first
  int *order = xalloc(sizeof(int) * (u64)(nvars + 1)), nc = 0;
  for (int i = 0; i < nvars; i++) {
    Var *v = vars[i];
    if (ty_is_ptr(v->type) || !has_value(v->type) || ra_first[i] < 0) continue;
    int k = nc++;
    while (k > 0 && vars[order[k - 1]]->uses < v->uses) order[k] = order[k - 1], k--;
    order[k] = i;
  }
  // per register, which positions are taken (a bit each)
  int words = ra_pos / 64 + 1;
  u64 *taken = xalloc(sizeof(u64) * (u64)words * NKEEP);
  memset(taken, 0, sizeof(u64) * (u64)words * NKEEP);
  int used = 0;
  for (int c = 0; c < nc; c++) {
    int i = order[c], f = ra_first[i], l = ra_last[i];
    for (int r = 0; r < NKEEP; r++) {
      u64 *t = taken + (u64)r * (u64)words;
      bool free_ = true;
      for (int p = f; p <= l && free_; p++)
        if ((t[p >> 6] >> (p & 63)) & 1) free_ = false;
      if (!free_) continue;
      for (int p = f; p <= l; p++) t[p >> 6] |= 1ull << (p & 63);
      vars[i]->reg = keep_regs[r];
      if (r + 1 > used) used = r + 1;
      break;
    }
  }
  return used;
}

static void prologue(void) {
  ins(0xA9800000 | (u32)(-2 & 0x7f) << 15 | (u32)LR << 10 | (u32)LSP << 5 | FP); // stp x29, x30, [x28, #-16]!
  mov_rr(FP, LSP);
}
static void epilogue(void) {
  mov_rr(LSP, FP);
  ins(0xA8C00000 | 2u << 15 | (u32)LR << 10 | (u32)LSP << 5 | FP); // ldp x29, x30, [x28], #16
  ins(0xD65F03C0);                                                  // ret
}

static void gen_body(Expr *body, Var **params, int nparams, Global *store, Var **vars, int nvars) {
  int nkept = assign_registers(body, vars, nvars, nparams);
  prologue();
  int frame_at = (int)code.len;
  ins(0xD1000000 | (u32)LSP << 5 | LSP);           // sub x28, x28, #frame & 0xfff
  ins(0xD1400000 | (u32)LSP << 5 | LSP);           // sub x28, x28, #frame >> 12, lsl #12
  for (int i = 0; i < nkept; i++) str(keep_regs[i], FP, -8 * (i64)(i + 1));
  for (int i = 0; i < nparams; i++)
    if (params[i]->reg) ldr(params[i]->reg, FP, disp(params[i]));
  nslots = nkept;
  nscope = 0;
  nstubs = 0;
  loop = NULL;
  x0_var = NULL;
  for (int i = 0; i < nparams; i++) scope_push(params[i]);
  gen(body);
  scope_pop_to(0, has_value(body->type));
  if (store) {
    mov_ri(X1, global_addr(store));
    str(X0, X1, 8);
    store_imm(X1, 0, 1);
  }
  for (int i = 0; i < nkept; i++) ldr(keep_regs[i], FP, -8 * (i64)(i + 1));
  epilogue();
  u32 frame = (u32)(8 * nslots + 15) & ~15u;
  // a frame is entered by moving x28 down by its size and then written anywhere inside it: no bigger than
  // the guard, so a frame past the stack's end always has its first bytes on the guard
  if (frame >= STACK_GUARD) fatal("frame too large");
  u32 w0 = 0xD1000000 | (frame & 0xfff) << 10 | (u32)LSP << 5 | LSP;
  u32 w1 = 0xD1400000 | (frame >> 12) << 10 | (u32)LSP << 5 | LSP;
  memcpy(code.p + frame_at, &w0, 4);
  memcpy(code.p + frame_at + 4, &w1, 4);
  for (int i = 0; i < nstubs; i++) {
    place(stubs[i].label);
    push_imm((u64)stubs[i].line);
    push_imm((u64)stubs[i].kind);
    bl(rt_label("Rt.panic"));
  }
}

static void gen_drop(Type *t) {
  place(t->drop_label);
  prologue();
  int free_fn = rt_label("Rt.free");
  if (t->kind == K_STRING || t->kind == K_BYTES || t->kind == K_ARRAY) {
    bool ptr_elems = t->kind == K_ARRAY && ty_is_ptr(t->elem);
    if (ptr_elems) {
      push_imm(0); // [x29-8] = index
      int head = new_label(), done = new_label();
      place(head);
      ldr(X1, FP, 16);
      ldr(X0, FP, -8);
      ldr(X16, X1, 8);
      cmp_rr(X0, X16);
      bcc(HS, done);
      ins(0x8B000000 | 0u << 16 | 3u << 10 | 1u << 5 | X16); // add x16, x1, x0, lsl #3
      ldr(X0, X16, 24);
      release(X0, t->elem, false);
      ldr(X16, FP, -8);
      alu_ri(A_ADD, X16, X16, 1);
      str(X16, FP, -8);
      b(head);
      place(done);
    }
    ldr(X0, FP, 16);
    ldr(X1, X0, 16); // capacity
    if (t->kind == K_ARRAY) lsl_ri(X1, X1, 3);
    alu_ri(A_ADD, X1, X1, 24);
    push(X1);
    push(X0);
    bl(free_fn);
  } else {
    int nc = ty_nctors(t);
    int done = new_label();
    for (int c = 0; c < nc; c++) {
      int nf = ty_ctor_nfields(t, c);
      if (nf == 0) continue;
      int next = new_label();
      ldr(X0, FP, 16);
      if (nc > 1) {
        ldr(X16, X0, 8);
        cmp_ri(X16, c);
        bcc(NE, next);
      }
      for (int i = 0; i < nf; i++) {
        Type *ft = ty_ctor_field(t, c, i);
        if (!ty_is_ptr(ft)) continue;
        ldr(X0, FP, 16);
        ldr(X0, X0, 16 + 8 * i);
        release(X0, ft, false);
      }
      ldr(X0, FP, 16);
      if (freelists && 16 + 8 * nf <= 1024) free_inline(X0, (u64)(16 + 8 * nf));
      else {
        push_imm((u64)(16 + 8 * nf));
        push(X0);
        bl(free_fn);
      }
      b(done);
      place(next);
    }
    place(done);
  }
  epilogue();
}

// ------------------------------------------------------------ subroutines
static void ldst_post(bool load, int size, int rt, int base, int step) { // [base], #step
  int lg = size == 8 ? 3 : size == 4 ? 2 : size == 2 ? 1 : 0;
  ins(0x38000400 | (u32)lg << 30 | (load ? 1u << 22 : 0) | ((u32)step & 0x1ff) << 12 | (u32)base << 5 | (u32)rt);
}
static void q_post(bool load, int q, int base) { // ldr/str q, [base], #16
  ins((load ? 0x3CC00400 : 0x3C800400) | 16u << 12 | (u32)base << 5 | (u32)q);
}

static void gen_subroutines(void) {
  if (sub_copy) { // x4 = dst, x3 = src, x1 = n; forward, as rep movsb, even when the regions overlap
    place(sub_copy);
    int ret = new_label(), bytes = new_label(), l16 = new_label(), tail = new_label();
    cbz(X1, ret);
    alu_rrr(A_SUB, X16, X4, X3); // dst - src < n: dst lies inside the source, copy a byte at a time
    cmp_rr(X16, X1);
    bcc(LO, bytes);
    place(l16);
    cmp_ri(X1, 16);
    bcc(LO, tail);
    q_post(true, 0, X3);
    q_post(false, 0, X4);
    alu_ri(A_SUB, X1, X1, 16);
    b(l16);
    place(tail);
    cbz(X1, ret);
    place(bytes);
    ldst_post(true, 1, X16, X3, 1);
    ldst_post(false, 1, X16, X4, 1);
    alu_ri(A_SUBS, X1, X1, 1);
    bcc(NE, bytes);
    place(ret);
    ins(0xD65F03C0);
  }
  if (sub_fill) { // x4 = dst, x0 = byte, x1 = n
    place(sub_fill);
    int ret = new_label(), l16 = new_label(), bytes = new_label();
    ins(0x4E010C00 | 0u << 5 | 0); // dup v0.16b, w0
    place(l16);
    cmp_ri(X1, 16);
    bcc(LO, bytes);
    q_post(false, 0, X4);
    alu_ri(A_SUB, X1, X1, 16);
    b(l16);
    place(bytes);
    cbz(X1, ret);
    ldst_post(false, 1, X0, X4, 1);
    alu_ri(A_SUB, X1, X1, 1);
    b(bytes);
    place(ret);
    ins(0xD65F03C0);
  }
  if (sub_memeq) { // x3, x4, x1 = n -> x0 = 1 when equal
    place(sub_memeq);
    int l8 = new_label(), tail = new_label(), yes = new_label(), no = new_label();
    place(l8);
    cmp_ri(X1, 8);
    bcc(LO, tail);
    ldst_post(true, 8, X16, X3, 8);
    ldst_post(true, 8, X17, X4, 8);
    cmp_rr(X16, X17);
    bcc(NE, no);
    alu_ri(A_SUB, X1, X1, 8);
    b(l8);
    place(tail);
    cbz(X1, yes);
    ldst_post(true, 1, X16, X3, 1);
    ldst_post(true, 1, X17, X4, 1);
    cmp_rr(X16, X17);
    bcc(NE, no);
    alu_ri(A_SUB, X1, X1, 1);
    b(tail);
    place(yes);
    mov_ri(X0, 1);
    ins(0xD65F03C0);
    place(no);
    mov_ri(X0, 0);
    ins(0xD65F03C0);
  }
  for (int plain = 0; plain < 2; plain++) { // x3 = address, x1 = n -> x0 = the run of zero (non-zero) bytes
    int l = plain ? sub_plainrun : sub_zerorun;
    if (!l) continue;
    place(l);
    int l8 = new_label(), found = new_label(), bytes = new_label(), done = new_label();
    mov_ri(X0, 0);
    if (plain) {
      mov_ri(X5, 0x0101010101010101ull);
      mov_ri(X6, 0x8080808080808080ull);
    }
    place(l8);
    alu_ri(A_ADD, X16, X0, 8);
    cmp_rr(X16, X1);
    bcc(HI, bytes);
    ldst_idx(true, 8, X17, X3, X0, false);
    if (plain) { // a zero byte: (v - 0x01..) & ~v & 0x80.., exact for the lowest one
      alu_rrr(A_SUB, X7, X17, X5);
      ins(0x8A200000 | 17u << 16 | 7u << 5 | X7); // bic x7, x7, x17
      alu_rrr(A_AND, X17, X7, X6);
    }
    cbnz(X17, found);
    mov_rr(X0, X16);
    b(l8);
    place(found);
    ins(0xDAC00000 | 17u << 5 | X17);                   // rbit
    ins(0xDAC01000 | 17u << 5 | X17);                   // clz: the lowest set bit
    ins(0x8B400000 | 17u << 16 | 3u << 10 | 0u << 5 | X0); // add x0, x0, x17, lsr #3
    ins(0xD65F03C0);
    place(bytes);
    cmp_rr(X0, X1);
    bcc(HS, done);
    ldst_idx(true, 1, X17, X3, X0, false);
    if (plain) cbz(X17, done);
    else cbnz(X17, done);
    alu_ri(A_ADD, X0, X0, 1);
    b(bytes);
    place(done);
    ins(0xD65F03C0);
  }
  if (sub_sha256) {
    place(sub_sha256);
    gen_sha256_body();
  }
  if (sub_mont381 || sub_add381 || sub_sub381) gen_mont381_body();
  if (sub_sha512) {
    place(sub_sha512);
    gen_sha512_body();
  }
  if (sub_blake2b) {
    place(sub_blake2b);
    gen_blake2b_body();
  }
  if (sub_mul25519) {
    place(sub_mul25519);
    gen_fe25519_body(false);
  }
  if (sub_sq25519) {
    place(sub_sq25519);
    gen_fe25519_body(true);
  }
  if (sub_crc32c) {
    place(sub_crc32c);
    gen_crc32c_body();
  }
  if (sub_aes128_block) {
    place(sub_aes128_block);
    gen_aes128_block_body();
  }
  if (sub_aes128_ctr) {
    place(sub_aes128_ctr);
    gen_aes128_ctr_body();
  }
  if (sub_ghash) {
    place(sub_ghash);
    gen_ghash_body();
  }
}

// ------------------------------------------------------------ vector unit
// OP_VEC: each 64-byte slot of the array is four 128-bit registers. A "group" is four consecutive
// vector registers (v0-v3 the first operand and the result, v4-v7 the second, ...).
static void v3(u32 op, int d, int n, int m) { ins(op | (u32)m << 16 | (u32)n << 5 | (u32)d); }
static void vgroup3(u32 op, int d, int n, int m) {
  for (int i = 0; i < 4; i++) v3(op, d + i, n + i, m + i);
}
enum { V_ADD4S = 0x4EA08400, V_ADD8H = 0x4E608400, V_SUB8H = 0x6E608400, V_ADD2D = 0x4EE08400, V_EOR = 0x6E201C00,
       V_AND16B = 0x4E201C00, V_ORR = 0x4EA01C00, V_ZIP1_4S = 0x4E803800, V_ZIP2_4S = 0x4E807800,
       V_ZIP1_2D = 0x4EC03800, V_ZIP2_2D = 0x4EC07800 };
static void vmov(int d, int n) {
  if (d != n) v3(V_ORR, d, n, n);
}
static void vslot_addr(int r, u64 slot) { // r = x16 + 64 * slot (x16 is kept)
  if (64 * slot < 4096) alu_ri(A_ADD, r, X16, (i64)(64 * slot));
  else mov_ri(r, 64 * slot), alu_rrr(A_ADD, r, X16, r);
}
static void vload(int g, u64 slot) { // ld1 {vg-vg+3.16b}, [x17]
  vslot_addr(X17, slot);
  ins(0x4C402000 | 17u << 5 | (u32)g);
}
static void vstore(int g, u64 slot) {
  vslot_addr(X17, slot);
  ins(0x4C002000 | 17u << 5 | (u32)g);
}
// d = s rotated right by n on each 32-bit lane (d and s different groups unless n is 16 or 0)
static void vror32(int d, int s, int n) {
  n &= 31;
  for (int i = 0; i < 4; i++) {
    if (n == 0) vmov(d + i, s + i);
    else if (n == 16) ins(0x6E600800 | (u32)(s + i) << 5 | (u32)(d + i)); // rev32 .8h
    else {
      ins(0x6F000400 | (u32)(64 - n) << 16 | (u32)(s + i) << 5 | (u32)(d + i)); // ushr .4s #n
      ins(0x6F005400 | (u32)(32 + 32 - n) << 16 | (u32)(s + i) << 5 | (u32)(d + i)); // sli .4s #(32-n)
    }
  }
}

static void gen_vec(Expr *e) {
  int which = (int)e->num2, n = e->nargs;
  u64 slot[8] = {0}, top = 0;
  bool scalar = which == V_SET32;
  for (int i = 1; i < n - (scalar ? 1 : 0); i++) {
    if (e->args[i]->kind != E_INT) fatal("line %d: the slots of a vector operation must be literal numbers", e->line);
    slot[i - 1] = e->args[i]->num;
  }
  bool count = which == V_ROR32 || which == V_SRL64 || which == V_SLL64 || which == V_XORROR32 || which == V_SHUF128;
  int nslots = n - 1 - (count || scalar ? 1 : 0);
  for (int i = 0; i < nslots; i++)
    if (slot[i] > top) top = slot[i];
  if (top > 4096 || (count && slot[nslots] > 255)) fatal("line %d: vector operand out of range", e->line);
  if (scalar) {
    gen(e->args[2]);
    push(X0);
  }
  gen(e->args[0]);
  ldr(X16, X0, 0);
  cmp_ri(X16, 1);
  int fast = bcc_fwd(EQ);
  push(X0);
  bl(rt_label("Rt.baUnique"));
  sp_add(8);
  patch(fast);
  if (scalar) pop(X1);
  ldr(X2, X0, 8);
  mov_ri(X16, 64 * (top + 1));
  cmp_rr(X2, X16);
  panic_if(LO, PANIC_BOUNDS, e->line);
  alu_ri(A_ADD, X16, X0, 24); // x16: register 0 of the file
  int k = (int)slot[nslots];  // the count or selector, for the ops that have one
  switch (which) {
  case V_ADD32: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_ADD4S, 0, 0, 4); break;
  case V_XOR: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_EOR, 0, 0, 4); break;
  case V_AND: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_AND16B, 0, 0, 4); break;
  case V_ADD16: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_ADD8H, 0, 0, 4); break;
  case V_SUB16: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_SUB8H, 0, 0, 4); break;
  case V_ADD64: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_ADD2D, 0, 0, 4); break;
  case V_ROR32: vload(4, slot[1]), vror32(0, 4, k); break;
  case V_SRL64: case V_SLL64:
    vload(4, slot[1]);
    for (int i = 0; i < 4; i++) {
      if (k == 0) vmov(i, 4 + i); // (the count is below 64: elab takes it modulo 64, as Fast.Ref does)
      else if (which == V_SRL64) ins(0x6F400400 | (u32)(128 - k) << 16 | (u32)(4 + i) << 5 | (u32)i); // ushr .2d
      else ins(0x4F405400 | (u32)k << 16 | (u32)(4 + i) << 5 | (u32)i);                             // shl .2d
    }
    break;
  case V_MADD52LO: case V_MADD52HI: {
    // eight 64-bit lanes, one at a time (no 64-bit multiply in the vector unit)
    mov_ri(X7, 0xFFFFFFFFFFFFFull);
    for (int i = 0; i < 8; i++) {
      ldr(X3, X16, (i64)(64 * slot[2] + 8 * i));
      ldr(X4, X16, (i64)(64 * slot[3] + 8 * i));
      ldr(X5, X16, (i64)(64 * slot[1] + 8 * i));
      alu_rrr(A_AND, X3, X3, X7);
      alu_rrr(A_AND, X4, X4, X7);
      ins(0x9B007C00 | 4u << 16 | 3u << 5 | X6); // mul x6, x3, x4
      if (which == V_MADD52HI) {
        ins(0x9BC07C00 | 4u << 16 | 3u << 5 | X3); // umulh x3, x3, x4
        lsr_ri(X6, X6, 52);
        ins(0xAA000000 | 3u << 16 | 12u << 10 | 6u << 5 | X6); // orr x6, x6, x3, lsl #12
      }
      alu_rrr(A_AND, X6, X6, X7);
      alu_rrr(A_ADD, X5, X5, X6);
      str(X5, X16, (i64)(64 * slot[0] + 8 * i));
    }
    return;
  }
  case V_QUARTER32: {
    // a, b, c, d in groups; the message words from memory; each rotation lands in the spare group
    int A = 0, B = 4, C = 16, D = 20, MX = 24, MY = 28, T = 8, x;
    vload(A, slot[0]), vload(B, slot[1]), vload(C, slot[2]), vload(D, slot[3]), vload(MX, slot[4]), vload(MY, slot[5]);
    for (int half = 0; half < 2; half++) {
      int m = half ? MY : MX, r1 = half ? 8 : 16, r2 = half ? 7 : 12;
      vgroup3(V_ADD4S, A, A, B), vgroup3(V_ADD4S, A, A, m); // a += b + m
      vgroup3(V_EOR, D, D, A);                              // d = (d ^ a) >>> r1
      if (r1 == 16) vror32(D, D, 16);
      else vror32(T, D, r1), x = D, D = T, T = x;
      vgroup3(V_ADD4S, C, C, D);                            // c += d
      vgroup3(V_EOR, B, B, C);                              // b = (b ^ c) >>> r2
      vror32(T, B, r2), x = B, B = T, T = x;
    }
    vstore(B, slot[1]), vstore(C, slot[2]), vstore(D, slot[3]);
    vstore(A, slot[0]);
    return;
  }
  case V_MOVE: vload(0, slot[1]); break;
  case V_SET32:
    for (int i = 0; i < 4; i++) ins(0x4E040C00 | 1u << 5 | (u32)i); // dup v.4s, w1
    break;
  case V_ADD32X3: vload(0, slot[1]), vload(4, slot[2]), vload(8, slot[3]), vgroup3(V_ADD4S, 0, 0, 4), vgroup3(V_ADD4S, 0, 0, 8); break;
  case V_XORROR32: vload(4, slot[1]), vload(8, slot[2]), vgroup3(V_EOR, 4, 4, 8), vror32(0, 4, k); break;
  case V_UNPCKLDQ: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_ZIP1_4S, 0, 0, 4); break;
  case V_UNPCKHDQ: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_ZIP2_4S, 0, 0, 4); break;
  case V_UNPCKLQDQ: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_ZIP1_2D, 0, 0, 4); break;
  case V_UNPCKHQDQ: vload(0, slot[1]), vload(4, slot[2]), vgroup3(V_ZIP2_2D, 0, 0, 4); break;
  case V_SHUF128: // quarters 0, 1 from a; 2, 3 from b
    vload(4, slot[1]), vload(8, slot[2]);
    vmov(0, 4 + (k & 3)), vmov(1, 4 + ((k >> 2) & 3)), vmov(2, 8 + ((k >> 4) & 3)), vmov(3, 8 + ((k >> 6) & 3));
    break;
  default: fatal("internal: vector operation %d", which);
  }
  vstore(0, slot[0]);
}

// SHA-256's compression function by the SHA2 instructions: x4 = the eight words of state, x3 = the data,
// x1 = how many 64-byte blocks. The state is ABCD in v0 and EFGH in v1, as the words lie in memory; each
// `sha256h`/`sha256h2` pair does four rounds, `sha256su0`/`sha256su1` roll the schedule in v4-v7 forward.
static void gen_sha256_body(void) {
  static const u32 K[64] = {
      0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
      0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
      0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
      0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
      0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
      0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
      0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
      0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
  int over = new_label(), ret = new_label(), top = new_label();
  b(over);
  while (code.len & 15) ins(0);
  int k = (int)code.len;
  for (int i = 0; i < 64; i++) ins(K[i]);
  place(over);
  cbz(X1, ret);
  i64 d = k - (i64)code.len; // adr x5, K
  ins(0x10000000 | ((u32)d & 3) << 29 | (((u32)(d >> 2)) & 0x7ffff) << 5 | X5);
  ins(0x4C40A800 | 4u << 5 | 0); // ld1 {v0.4s, v1.4s}, [x4]
  place(top);
  ins(0x4CDF2000 | 3u << 5 | 4); // ld1 {v4.16b-v7.16b}, [x3], #64
  for (int i = 4; i < 8; i++) ins(0x6E200800 | (u32)i << 5 | (u32)i); // rev32: the words are big-endian
  vmov(2, 0), vmov(3, 1);
  for (int g = 0; g < 16; g++) {
    int m = 4 + g % 4;
    ins(0x3DC00000 | (u32)g << 10 | 5u << 5 | 18); // ldr q18, [x5, #16g]
    v3(V_ADD4S, 16, m, 18);                         // v16 = W + K
    if (g < 12) ins(0x5E282800 | (u32)(4 + (g + 1) % 4) << 5 | (u32)m); // sha256su0
    vmov(17, 0);
    v3(0x5E004000, 0, 1, 16);  // sha256h q0, q1, v16.4s
    v3(0x5E005000, 1, 17, 16); // sha256h2 q1, q17, v16.4s
    if (g < 12) v3(0x5E006000, m, 4 + (g + 2) % 4, 4 + (g + 3) % 4); // sha256su1
  }
  v3(V_ADD4S, 0, 0, 2), v3(V_ADD4S, 1, 1, 3);
  alu_ri(A_SUBS, X1, X1, 1);
  bcc(NE, top);
  ins(0x4C00A800 | 4u << 5 | 0); // st1 {v0.4s, v1.4s}, [x4]
  place(ret);
  ins(0xD65F03C0);
}

// Fast.mulMont381 (lib/Crypto/Bls12381/Fp.lean): the Montgomery product modulo BLS12-381's p, x2 = a's six
// words, x3 = b's, x4 = where the result's go. The six rounds of Fast.Ref.mulMont381, each
// t = (t + a*b_i + m*p) / 2^64 with m = (t + a*b_i) * -p^-1 mod 2^64, the top word kept modulo 2^64 as the
// Lean keeps it, then t - p unless that borrows: the same answer for every input, reduced or not.
// a*b_i is added as two carry chains (the low halves into t_0..t_5, the high halves into t_1..t_6), m*p the
// same way; m*q_0's low half is -t_0, so only its carry (t_0 != 0) is needed. The seven words of t rotate
// through x6 x7 x8 x16 x17 x9 x10 instead of moving. Keeps x9-x15 and x19-x29 (saves those it uses).
// The sum and the difference (Fast.addMod381, Fast.subMod381), x2 = a, x3 = b, x4 = the result, as the Lean
// computes them: the words added (subtracted) with the carry out of the top dropped, then p subtracted
// (added) under a mask, so with no branch: a sum less p, plus p again where that borrowed, is the sum
// itself. They use x0-x8, x16, x17 only.
static void gen_add381(int tab, bool sub) {
  static const int s_[6] = {5, 6, 7, 8, 16, 17};
  for (int j = 0; j < 6; j += 2) stp_(0xA9400000, s_[j], s_[j + 1], X2, 8 * j); // ldp: a
  for (int j = 0; j < 6; j += 2) {
    stp_(0xA9400000, X0, X1, X3, 8 * j); // ldp: b
    for (int k = 0; k < 2; k++) {
      u32 op = sub ? (j + k ? 0xFA000000 : 0xEB000000) : (j + k ? 0xBA000000 : 0xAB000000); // sbcs subs adcs adds
      ins(op | (u32)(X0 + k) << 16 | (u32)s_[j + k] << 5 | (u32)s_[j + k]);
    }
  }
  i64 d = tab - (i64)code.len; // adr x2, the table
  ins(0x10000000 | ((u32)d & 3) << 29 | (((u32)(d >> 2)) & 0x7ffff) << 5 | X2);
  if (!sub) { // the sum less p, in place
    for (int j = 0; j < 6; j += 2) {
      stp_(0xA9400000, X0, X1, X2, 8 * j);
      for (int k = 0; k < 2; k++) ins((j + k ? 0xFA000000 : 0xEB000000) | (u32)(X0 + k) << 16 | (u32)s_[j + k] << 5 | (u32)s_[j + k]);
    }
  }
  ins(0xDA9F23E0 | X3); // csetm x3, lo: all ones where it borrowed
  for (int j = 0; j < 6; j += 2) {
    stp_(0xA9400000, X0, X1, X2, 8 * j);
    alu_rrr(A_AND, X0, X0, X3);
    alu_rrr(A_AND, X1, X1, X3);
    for (int k = 0; k < 2; k++) ins((j + k ? 0xBA000000 : 0xAB000000) | (u32)(X0 + k) << 16 | (u32)s_[j + k] << 5 | (u32)s_[j + k]);
  }
  for (int j = 0; j < 6; j += 2) stp_(0xA9000000, s_[j], s_[j + 1], X4, 8 * j);
  ins(0xD65F03C0);
}

static void gen_mont381_body(void) {
  static const u64 q[6] = {0xB9FEFFFFFFFFAAABull, 0x1EABFFFEB153FFFFull, 0x6730D2A0F6B0F624ull,
                           0x64774B84F38512BFull, 0x4B1BA7B6434BACD7ull, 0x1A0111EA397FE69Aull};
  int over = new_label();
  b(over);
  while (code.len & 7) ins(0);
  int tab = (int)code.len;
  for (int j = 0; j < 6; j++) ins((u32)q[j]), ins((u32)(q[j] >> 32));
  ins(0xFFFCFFFDu), ins(0x89F3FFFCu); // -p^-1 mod 2^64
  place(over);
  if (sub_add381) place(sub_add381), gen_add381(tab, false);
  if (sub_sub381) place(sub_sub381), gen_add381(tab, true);
  if (!sub_mont381) return;
  place(sub_mont381);
  // save x9-x15 and x19-x24 on the Lean stack
  static const int sv[14] = {9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 31};
  for (int k = 0; k < 14; k += 2) stp_(0xA9800000, sv[k], sv[k + 1] == 31 ? XZR : sv[k + 1], LSP, -16);
  i64 d = tab - (i64)code.len; // adr x5, the table
  ins(0x10000000 | ((u32)d & 3) << 29 | (((u32)(d >> 2)) & 0x7ffff) << 5 | X5);
  static const int lo[6] = {0, 1, 12, 13, 14, 15}, hi[6] = {19, 20, 21, 22, 23, 24};
  int t[7] = {6, 7, 8, 16, 17, 9, 10};
  const int B = 11; // b_i, then m
#define MUL(dd, n, m) ins(0x9B007C00 | (u32)(m) << 16 | (u32)(n) << 5 | (u32)(dd))
#define UMULH(dd, n, m) ins(0x9BC07C00 | (u32)(m) << 16 | (u32)(n) << 5 | (u32)(dd))
#define ADDS(dd, n, m) alu_rrr(A_ADDS, dd, n, m)
#define ADCS(dd, n, m) ins(0xBA000000 | (u32)(m) << 16 | (u32)(n) << 5 | (u32)(dd))
#define ADC(dd, n, m) ins(0x9A000000 | (u32)(m) << 16 | (u32)(n) << 5 | (u32)(dd))
  for (int i = 0; i < 6; i++) {
    ldr(B, X3, 8 * i);
    for (int j = 0; j < 6; j += 2) stp_(0xA9400000, lo[j], lo[j + 1], X2, 8 * j); // ldp: a_j, a_j+1
    for (int j = 0; j < 6; j++) {
      UMULH(hi[j], lo[j], B);
      MUL(lo[j], lo[j], B);
    }
    if (i == 0) {
      mov_rr(t[0], lo[0]);
      ADDS(t[1], lo[1], hi[0]);
      for (int j = 2; j < 6; j++) ADCS(t[j], lo[j], hi[j - 1]);
      ADC(t[6], hi[5], XZR);
    } else {
      ADDS(t[0], t[0], lo[0]);
      for (int j = 1; j < 6; j++) ADCS(t[j], t[j], lo[j]);
      ADC(t[6], XZR, XZR);
      ADDS(t[1], t[1], hi[0]);
      for (int j = 2; j < 6; j++) ADCS(t[j], t[j], hi[j - 1]);
      ADC(t[6], t[6], hi[5]);
    }
    // m = t_0 * -p^-1; t += m * p
    ldr(hi[0], X5, 48);
    MUL(B, t[0], hi[0]);
    for (int j = 0; j < 6; j += 2) stp_(0xA9400000, lo[j], lo[j + 1], X5, 8 * j); // ldp: q_j, q_j+1
    for (int j = 0; j < 6; j++) {
      UMULH(hi[j], B, lo[j]);
      if (j) MUL(lo[j], B, lo[j]);
    }
    alu_ri(A_SUBS, XZR, t[0], 1); // the carry of t_0 + (m*q_0 mod 2^64): t_0 != 0
    for (int j = 1; j < 6; j++) ADCS(t[j], t[j], lo[j]);
    ADC(t[6], t[6], XZR);
    ADDS(t[1], t[1], hi[0]);
    for (int j = 2; j < 6; j++) ADCS(t[j], t[j], hi[j - 1]);
    ADC(t[6], t[6], hi[5]);
    int t0 = t[0];
    for (int j = 0; j < 6; j++) t[j] = t[j + 1];
    t[6] = t0;
  }
  // t - p unless that borrows
  for (int j = 0; j < 6; j += 2) stp_(0xA9400000, lo[j], lo[j + 1], X5, 8 * j);
  alu_rrr(A_SUBS, hi[0], t[0], lo[0]);
  for (int j = 1; j < 6; j++) ins(0xFA000000 | (u32)lo[j] << 16 | (u32)t[j] << 5 | (u32)hi[j]); // sbcs
  for (int j = 0; j < 6; j++) csel(hi[j], t[j], hi[j], LO);
  for (int j = 0; j < 6; j += 2) stp_(0xA9000000, hi[j], hi[j + 1], X4, 8 * j);
#undef MUL
#undef UMULH
#undef ADDS
#undef ADCS
#undef ADC
  for (int k = 12; k >= 0; k -= 2) stp_(0xA8C00000, sv[k], sv[k + 1] == 31 ? XZR : sv[k + 1], LSP, 16);
  ins(0xD65F03C0);
}

// SHA-512's compression function by the FEAT_SHA512 instructions: x4 = the eight words of state (least
// significant byte first), x3 = the data, x1 = how many 128-byte blocks; x0 is kept. The state is ab, cd,
// ef, gh in v8-v11; each `dround` is two rounds (`sha512h`/`sha512h2`), the five working registers v0-v4
// renamed from one to the next, while `sha512su0`/`sha512su1` roll the schedule in v12-v19 forward and
// the constants stream through v20-v31 (the sequence of Linux's arch/arm64/crypto/sha512-ce-core.S).
static void gen_sha512_body(void) {
  static const u64 K[80] = {
      0x428a2f98d728ae22ull, 0x7137449123ef65cdull, 0xb5c0fbcfec4d3b2full, 0xe9b5dba58189dbbcull, 0x3956c25bf348b538ull,
      0x59f111f1b605d019ull, 0x923f82a4af194f9bull, 0xab1c5ed5da6d8118ull, 0xd807aa98a3030242ull, 0x12835b0145706fbeull,
      0x243185be4ee4b28cull, 0x550c7dc3d5ffb4e2ull, 0x72be5d74f27b896full, 0x80deb1fe3b1696b1ull, 0x9bdc06a725c71235ull,
      0xc19bf174cf692694ull, 0xe49b69c19ef14ad2ull, 0xefbe4786384f25e3ull, 0x0fc19dc68b8cd5b5ull, 0x240ca1cc77ac9c65ull,
      0x2de92c6f592b0275ull, 0x4a7484aa6ea6e483ull, 0x5cb0a9dcbd41fbd4ull, 0x76f988da831153b5ull, 0x983e5152ee66dfabull,
      0xa831c66d2db43210ull, 0xb00327c898fb213full, 0xbf597fc7beef0ee4ull, 0xc6e00bf33da88fc2ull, 0xd5a79147930aa725ull,
      0x06ca6351e003826full, 0x142929670a0e6e70ull, 0x27b70a8546d22ffcull, 0x2e1b21385c26c926ull, 0x4d2c6dfc5ac42aedull,
      0x53380d139d95b3dfull, 0x650a73548baf63deull, 0x766a0abb3c77b2a8ull, 0x81c2c92e47edaee6ull, 0x92722c851482353bull,
      0xa2bfe8a14cf10364ull, 0xa81a664bbc423001ull, 0xc24b8b70d0f89791ull, 0xc76c51a30654be30ull, 0xd192e819d6ef5218ull,
      0xd69906245565a910ull, 0xf40e35855771202aull, 0x106aa07032bbd1b8ull, 0x19a4c116b8d2d0c8ull, 0x1e376c085141ab53ull,
      0x2748774cdf8eeb99ull, 0x34b0bcb5e19b48a8ull, 0x391c0cb3c5c95a63ull, 0x4ed8aa4ae3418acbull, 0x5b9cca4f7763e373ull,
      0x682e6ff3d6b2b8a3ull, 0x748f82ee5defb2fcull, 0x78a5636f43172f60ull, 0x84c87814a1f0ab72ull, 0x8cc702081a6439ecull,
      0x90befffa23631e28ull, 0xa4506cebde82bde9ull, 0xbef9a3f7b2c67915ull, 0xc67178f2e372532bull, 0xca273eceea26619cull,
      0xd186b8c721c0c207ull, 0xeada7dd6cde0eb1eull, 0xf57d4f7fee6ed178ull, 0x06f067aa72176fbaull, 0x0a637dc5a2c898a6ull,
      0x113f9804bef90daeull, 0x1b710b35131c471bull, 0x28db77f523047d84ull, 0x32caab7b40c72493ull, 0x3c9ebe0a15c9bebcull,
      0x431d67c49c100d4cull, 0x4cc5d4becb3e42b6ull, 0x597f299cfc657e2aull, 0x5fcb6fab3ad6faecull, 0x6c44198c4a475817ull};
  int over = new_label(), ret = new_label(), top = new_label();
  b(over);
  while (code.len & 15) ins(0);
  int k = (int)code.len;
  for (int i = 0; i < 80; i++) ins((u32)K[i]), ins((u32)(K[i] >> 32));
  place(over);
  cbz(X1, ret);
  i64 d = k - (i64)code.len; // adr x6, K
  ins(0x10000000 | ((u32)d & 3) << 29 | (((u32)(d >> 2)) & 0x7ffff) << 5 | X6);
  ins(0x4C402C00 | 4u << 5 | 8);  // ld1 {v8.2d-v11.2d}, [x4]
  ins(0x4CDF2C00 | 6u << 5 | 20); // ld1 {v20.2d-v23.2d}, [x6], #64: the first eight constants
  place(top);
  ins(0x4CDF2000 | 3u << 5 | 12); // ld1 {v12.16b-v15.16b}, [x3], #64
  ins(0x4CDF2000 | 3u << 5 | 16); // ld1 {v16.16b-v19.16b}, [x3], #64
  for (int i = 12; i < 20; i++) ins(0x4E200800 | (u32)i << 5 | (u32)i); // rev64: the words are big-endian
  mov_rr(X5, X6);
  for (int i = 0; i < 4; i++) vmov(i, 8 + i);
  // dround r: the working registers i0..i4 rotate with period 5; the constant pair r is in v20-v23 for the
  // first four, then v24-v31 in turn, pair r + 4 loaded into its register meanwhile; the schedule's pair r
  // is v12 + r % 8, replaced by pair r + 8 for r < 32
  static const int rot[5][5] = {{0, 1, 2, 3, 4}, {3, 0, 4, 2, 1}, {2, 3, 1, 4, 0}, {4, 2, 0, 1, 3}, {1, 4, 3, 0, 2}};
  for (int r = 0; r < 40; r++) {
    int i0 = rot[r % 5][0], i1 = rot[r % 5][1], i2 = rot[r % 5][2], i3 = rot[r % 5][3], i4 = rot[r % 5][4];
    int rc0 = r < 4 ? 20 + r : 24 + (r - 4) % 8, rc1 = r + 4 < 40 ? 24 + r % 8 : -1;
    int in0 = 12 + r % 8, in1 = r < 32 ? 12 + (r + 1) % 8 : -1, in2 = 12 + (r + 7) % 8, in3 = 12 + (r + 4) % 8,
        in4 = 12 + (r + 5) % 8;
    if (rc1 >= 0) ins(0x4CDF7C00 | 5u << 5 | (u32)rc1);  // ld1 {v<rc1>.2d}, [x5], #16
    v3(V_ADD2D, 5, rc0, in0);                             // v5 = K + W
    ins(0x6E000000 | (u32)i3 << 16 | 8u << 11 | (u32)i2 << 5 | 6); // ext v6, v<i2>, v<i3>, #8
    ins(0x6E000000 | 5u << 16 | 8u << 11 | 5u << 5 | 5);           // ext v5, v5, v5, #8
    ins(0x6E000000 | (u32)i2 << 16 | 8u << 11 | (u32)i1 << 5 | 7); // ext v7, v<i1>, v<i2>, #8
    v3(V_ADD2D, i3, i3, 5);
    if (in1 >= 0) {
      ins(0x6E000000 | (u32)in4 << 16 | 8u << 11 | (u32)in3 << 5 | 5); // ext v5, v<in3>, v<in4>, #8
      ins(0xCEC08000 | (u32)in1 << 5 | (u32)in0);                       // sha512su0 v<in0>, v<in1>
    }
    ins(0xCE608000 | 7u << 16 | 6u << 5 | (u32)i3); // sha512h q<i3>, q6, v7.2d
    if (in1 >= 0) ins(0xCE608800 | 5u << 16 | (u32)in2 << 5 | (u32)in0); // sha512su1 v<in0>, v<in2>, v5.2d
    v3(V_ADD2D, i4, i1, i3);
    ins(0xCE608400 | (u32)i0 << 16 | (u32)i1 << 5 | (u32)i3); // sha512h2 q<i3>, q<i1>, v<i0>.2d
  }
  for (int i = 0; i < 4; i++) v3(V_ADD2D, 8 + i, 8 + i, i);
  alu_ri(A_SUBS, X1, X1, 1);
  bcc(NE, top);
  ins(0x4C002C00 | 4u << 5 | 8); // st1 {v8.2d-v11.2d}, [x4]
  place(ret);
  ins(0xD65F03C0);
}

// BLAKE2b's compression function: x4 = the eight chaining words, x3 = the data, x6 = its end, x1 = how
// many 128-byte blocks, x2 = the bytes hashed before (a block counts those and the data's up to its end),
// x5 = 1 if the last block is the final one. A block that runs past the end is read from a copy on the C stack, padded with zeros. The sixteen working words stay in registers for all twelve rounds, the message words are
// read where G needs them (the schedule is applied here, so nothing is looked up while it runs), and
// a rotation is `ror` (extr). Keeps x9-x15 and x19-x29 (saves those it uses).
static void gen_blake2b_body(void) {
  static const u64 iv[8] = {0x6A09E667F3BCC908ull, 0xBB67AE8584CAA73Bull, 0x3C6EF372FE94F82Bull, 0xA54FF53A5F1D36F1ull,
                            0x510E527FADE682D1ull, 0x9B05688C2B3E6C1Full, 0x1F83D9ABFB41BD6Bull, 0x5BE0CD19137E2179ull};
  static const u8 sigma[10][16] = {
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
      {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
      {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
      {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
      {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};
  static const int A[8] = {0, 1, 2, 3, 0, 1, 2, 3}, B_[8] = {4, 5, 6, 7, 5, 6, 7, 4}, C[8] = {8, 9, 10, 11, 10, 11, 8, 9},
                   D[8] = {12, 13, 14, 15, 15, 12, 13, 14};
  static const int V[16] = {0, 24, 25, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 26};
  static const int sv[14] = {9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25};
  int ret = new_label(), top = new_label(), whole = new_label(), copy = new_label(), copied = new_label();
  cbz(X1, ret);
  for (int k = 0; k < 14; k += 2) stp_(0xA9800000, sv[k], sv[k + 1], LSP, -16);
  str(26, LSP, -8), alu_ri(A_SUB, LSP, LSP, 16);
  alu_ri(A_SUB, 31, 31, 128);
  alu_rrr(A_SUB, X5, XZR, X5); // all ones for a final block
  alu_rrr(A_SUB, X2, X2, X3);  // block i's counter: t + (where its bytes end, the data's end at most) - x3
  place(top);
  // x8: the block, where it lies or, when fewer than 128 bytes are left, a zero-padded copy at sp
  mov_rr(X8, X3);
  alu_rrr(A_SUBS, X7, X6, X3);
  csel(X7, XZR, X7, LT); // bytes left (none if past the end)
  cmp_ri(X7, 128);
  bcc(GE, whole);
  for (int j = 0; j < 128; j += 16) stp_(0xA9000000, XZR, XZR, 31, j);
  mov_rr(X8, 31);
  mov_rr(X17, X3);
  place(copy);
  cbz(X7, copied);
  ldst_post(true, 1, X16, X17, 1);
  ldst_post(false, 1, X16, X8, 1);
  alu_ri(A_SUB, X7, X7, 1);
  b(copy);
  place(copied);
  mov_rr(X8, 31);
  place(whole);
  for (int j = 0; j < 8; j += 2) stp_(0xA9400000, V[j], V[j + 1], X4, 8 * j); // ldp: h
  for (int j = 0; j < 8; j++) mov_ri(V[8 + j], iv[j]);
  alu_ri(A_ADD, X16, X3, 128);
  cmp_rr(X16, X6);
  csel(X16, X6, X16, HI);
  alu_rrr(A_ADD, X16, X16, X2);
  alu_rrr(A_EOR, V[12], V[12], X16);
  cmp_ri(X1, 1);
  csel(X16, X5, XZR, EQ);
  alu_rrr(A_EOR, V[14], V[14], X16);
  for (int r = 0; r < 12; r++)
    for (int g = 0; g < 8; g++) {
      int a = V[A[g]], b_ = V[B_[g]], c = V[C[g]], d = V[D[g]];
      ldr(X16, X8, 8 * sigma[r % 10][2 * g]);
      ldr(X17, X8, 8 * sigma[r % 10][2 * g + 1]);
      alu_rrr(A_ADD, a, a, b_), alu_rrr(A_ADD, a, a, X16);
      alu_rrr(A_EOR, d, d, a), ror_ri(d, d, 32, 64);
      alu_rrr(A_ADD, c, c, d);
      alu_rrr(A_EOR, b_, b_, c), ror_ri(b_, b_, 24, 64);
      alu_rrr(A_ADD, a, a, b_), alu_rrr(A_ADD, a, a, X17);
      alu_rrr(A_EOR, d, d, a), ror_ri(d, d, 16, 64);
      alu_rrr(A_ADD, c, c, d);
      alu_rrr(A_EOR, b_, b_, c), ror_ri(b_, b_, 63, 64);
    }
  for (int j = 0; j < 8; j += 2) {
    stp_(0xA9400000, X16, X17, X4, 8 * j); // ldp: h_j, h_j+1
    alu_rrr(A_EOR, X16, X16, V[j]), alu_rrr(A_EOR, X16, X16, V[j + 8]);
    alu_rrr(A_EOR, X17, X17, V[j + 1]), alu_rrr(A_EOR, X17, X17, V[j + 9]);
    stp_(0xA9000000, X16, X17, X4, 8 * j);
  }
  alu_ri(A_ADD, X3, X3, 128);
  alu_ri(A_SUBS, X1, X1, 1);
  bcc(NE, top);
  alu_ri(A_ADD, 31, 31, 128);
  alu_ri(A_ADD, LSP, LSP, 16), ldr(26, LSP, -8);
  for (int k = 12; k >= 0; k -= 2) stp_(0xA8C00000, sv[k], sv[k + 1], LSP, 16);
  place(ret);
  ins(0xD65F03C0);
}

// Ed25519.Fe.mul and .sq (Fast.mul25519, Fast.sq25519 in lib/Crypto/Ed25519.lean): x2 = a's ten limbs,
// x3 = b's, x4 = the result's. The Lean's arithmetic exactly, modulo 2^64 as it is: the nineteen column
// sums by `mul` and `madd` (a square's cross products as (2 a_i) a_j), the upper nine carried into each
// other and folded in times 608, then `carry`. The folded words wait in the result's own memory while
// the lower columns are summed. Keeps x9-x15 and x19-x29 (saves those it uses).
static void gen_fe25519_body(bool sq) {
  static const int Ar[10] = {9, 10, 11, 12, 13, 14, 15, 19, 20, 21}, Br[10] = {22, 23, 24, 25, 26, 27, 5, 6, 7, 8};
  static const int sv[16] = {9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27};
  const int ACC = X0, TMP = X1, K608 = X16, PREV = X17, R0 = X2, R1 = X3;
  for (int k = 0; k < 16; k += 2) stp_(0xA9800000, sv[k], sv[k + 1], LSP, -16);
  for (int j = 0; j < 10; j += 2) stp_(0xA9400000, Ar[j], Ar[j + 1], X2, 8 * j);
  if (!sq)
    for (int j = 0; j < 10; j += 2) stp_(0xA9400000, Br[j], Br[j + 1], X3, 8 * j);
  else
    for (int j = 0; j < 9; j++) alu_rrr(A_ADD, Br[j], Ar[j], Ar[j]); // 2 a_j
  mov_ri(K608, 608);
#define MUL_(d, n, m) ins(0x9B007C00 | (u32)(m) << 16 | (u32)(n) << 5 | (u32)(d))
#define MADD_(d, n, m, a) ins(0x9B000000 | (u32)(m) << 16 | (u32)(a) << 10 | (u32)(n) << 5 | (u32)(d))
  // column k into ACC
#define COLUMN(k)                                                                                    \
  do {                                                                                               \
    bool first = true;                                                                               \
    for (int i = 0; i < 10; i++) {                                                                   \
      int j = (k) - i;                                                                               \
      if (j < 0 || j > 9) continue;                                                                  \
      int x, y;                                                                                      \
      if (!sq) x = Ar[i], y = Br[j];                                                                 \
      else if (i < j) x = Br[i], y = Ar[j];                                                          \
      else if (i == j) x = Ar[i], y = Ar[i];                                                         \
      else continue;                                                                                 \
      if (first) MUL_(ACC, x, y);                                                                    \
      else MADD_(ACC, x, y, ACC);                                                                    \
      first = false;                                                                                 \
    }                                                                                                \
  } while (0)
  // c10..c18, each with the carry of the one before; c_k & mask26 (c19 for the last) into the result's words
  for (int k = 10; k <= 18; k++) {
    COLUMN(k);
    if (k > 10) {
      lsr_ri(TMP, PREV, 26);
      alu_rrr(A_ADD, ACC, ACC, TMP);
    }
    mov_rr(PREV, ACC);
    alu_ri(A_AND, TMP, ACC, 0x3ffffff);
    str(TMP, X4, 8 * (k - 10));
  }
  lsr_ri(TMP, PREV, 26);
  str(TMP, X4, 72); // c19
  // r_k = c_k + 608 * that, then carry's chain: R_k = r_k + R_(k-1) >> 26
  for (int k = 0; k <= 9; k++) {
    COLUMN(k);
    ldr(TMP, X4, 8 * k);
    MADD_(ACC, TMP, K608, ACC);
    if (k > 0) {
      lsr_ri(TMP, PREV, 26);
      alu_rrr(A_ADD, ACC, ACC, TMP);
    }
    mov_rr(PREV, ACC);
    if (k == 0) mov_rr(R0, ACC);
    else if (k == 1) mov_rr(R1, ACC);
    else {
      alu_ri(A_AND, TMP, ACC, 0x3ffffff);
      str(TMP, X4, 8 * k);
    }
  }
  // t0 = (R0 & mask) + 608 (R9 >> 26); t1 = (R1 & mask) + t0 >> 26
  lsr_ri(TMP, PREV, 26);
  alu_ri(A_AND, R0, R0, 0x3ffffff);
  MADD_(R0, TMP, K608, R0);
  alu_ri(A_AND, R1, R1, 0x3ffffff);
  lsr_ri(TMP, R0, 26);
  alu_rrr(A_ADD, R1, R1, TMP);
  alu_ri(A_AND, R0, R0, 0x3ffffff);
  stp_(0xA9000000, R0, R1, X4, 0);
#undef COLUMN
#undef MUL_
#undef MADD_
  for (int k = 14; k >= 0; k -= 2) stp_(0xA8C00000, sv[k], sv[k + 1], LSP, 16);
  ins(0xD65F03C0);
}

// Hardware CRC-32C (FEAT_CRC): w0 = running crc, x3 = data ptr, x1 = byte count -> w0 (zero-extended in x0).
static void gen_crc32c_body(void) {
  int l32 = new_label(), l8 = new_label(), l4 = new_label(), l2 = new_label(), l1 = new_label(), done = new_label();
  ins(0x2A0003E0 | 0u << 16 | X0); // mov w0, w0 (clear upper 32 bits even when len == 0)
  place(l32);
  cmp_ri(X1, 32);
  bcc(LO, l8);
  for (int i = 0; i < 4; i++) {
    ldst_post(true, 8, X2, X3, 8);
    ins(0x9AC05C00 | 2u << 16 | 0u << 5 | X0); // crc32cx w0, w0, x2
  }
  alu_ri(A_SUB, X1, X1, 32);
  b(l32);
  place(l8);
  cmp_ri(X1, 8);
  bcc(LO, l4);
  ldst_post(true, 8, X2, X3, 8);
  ins(0x9AC05C00 | 2u << 16 | 0u << 5 | X0); // crc32cx w0, w0, x2
  alu_ri(A_SUB, X1, X1, 8);
  b(l8);
  place(l4);
  cmp_ri(X1, 4);
  bcc(LO, l2);
  ldst_post(true, 4, X2, X3, 4);
  ins(0x1AC05800 | 2u << 16 | 0u << 5 | X0); // crc32cw w0, w0, w2
  alu_ri(A_SUB, X1, X1, 4);
  place(l2);
  cmp_ri(X1, 2);
  bcc(LO, l1);
  ldst_post(true, 2, X2, X3, 2);
  ins(0x1AC05400 | 2u << 16 | 0u << 5 | X0); // crc32ch w0, w0, w2
  alu_ri(A_SUB, X1, X1, 2);
  place(l1);
  cbz(X1, done);
  ldst_post(true, 1, X2, X3, 1);
  ins(0x1AC05000 | 2u << 16 | 0u << 5 | X0); // crc32cb w0, w0, w2
  place(done);
  ins(0xD65F03C0);
}

// Hardware AES-128 single block (FEAT_AES): x2 = 176-byte round keys, x3 = 16-byte input, x4 = 16-byte output.
static void gen_aes128_block_body(void) {
  ins(0x3DC00000 | 3u << 5 | 0); // ldr q0, [x3]
  for (int r = 0; r <= 10; r++)
    ins(0x3DC00000 | (u32)r << 10 | 2u << 5 | (u32)(16 + r)); // ldr q(16+r), [x2, #16*r]
  for (int r = 0; r < 9; r++) {
    ins(0x4E284800 | (u32)(16 + r) << 5 | 0); // aese v0.16b, v(16+r).16b
    ins(0x4E286800 | 0u << 5 | 0);            // aesmc v0.16b, v0.16b
  }
  ins(0x4E284800 | 25u << 5 | 0); // aese v0.16b, v25.16b
  v3(V_EOR, 0, 0, 26);            // eor v0.16b, v0.16b, v26.16b
  ins(0x3D800000 | 4u << 5 | 0);  // str q0, [x4]
  ins(0xD65F03C0);
}

// Hardware AES-128-CTR in-place (FEAT_AES): x2 = 176-byte round keys, x3 = 12-byte IV, w5 = initial counter,
// x4 = data ptr, x1 = byte count. Processes 4 blocks (64 B) interleaved per iteration, then 16 B, then tail.
static void gen_aes128_ctr_body(void) {
  int ret = new_label(), l64 = new_label(), l16 = new_label(), ltail = new_label(), tloop = new_label(), done = new_label();
  cbz(X1, ret);
  for (int r = 0; r <= 10; r++)
    ins(0x3DC00000 | (u32)r << 10 | 2u << 5 | (u32)(16 + r)); // ldr q(16+r), [x2, #16*r]
  alu_ri(A_SUB, 31, 31, 16);
  ldr(X6, X3, 0);
  ldst(true, 4, X7, X3, 8);
  ins(0xF9000000 | 31u << 5 | X6);  // str x6, [sp]
  ins(0xB9000800 | 31u << 5 | X7);  // str w7, [sp, #8]
  ins(0xB9000C00 | 31u << 5 | XZR); // str wzr, [sp, #12]
  ins(0x3DC00000 | 31u << 5 | 12);  // ldr q12, [sp]  (iv12 || 0)
  place(l64);
  cmp_ri(X1, 64);
  bcc(LO, l16);
  for (int i = 0; i < 4; i++) {
    vmov(i, 12);
    ins(0x5AC00800 | 5u << 5 | X6);           // rev w6, w5
    ins(0x4E1C1C00 | 6u << 5 | (u32)i);       // ins v<i>.s[3], w6
    ins(0x11000400 | 5u << 5 | X5);           // add w5, w5, #1
  }
  for (int r = 0; r < 9; r++) {
    for (int i = 0; i < 4; i++) ins(0x4E284800 | (u32)(16 + r) << 5 | (u32)i);
    for (int i = 0; i < 4; i++) ins(0x4E286800 | (u32)i << 5 | (u32)i);
  }
  for (int i = 0; i < 4; i++) ins(0x4E284800 | 25u << 5 | (u32)i);
  for (int i = 0; i < 4; i++) v3(V_EOR, i, i, 26);
  ins(0x4C402000 | 4u << 5 | 4); // ld1 {v4.16b-v7.16b}, [x4]
  for (int i = 0; i < 4; i++) v3(V_EOR, i, i, 4 + i);
  ins(0x4C002000 | 4u << 5 | 0); // st1 {v0.16b-v3.16b}, [x4]
  alu_ri(A_ADD, X4, X4, 64);
  alu_ri(A_SUB, X1, X1, 64);
  b(l64);
  place(l16);
  cmp_ri(X1, 16);
  bcc(LO, ltail);
  vmov(0, 12);
  ins(0x5AC00800 | 5u << 5 | X6);
  ins(0x4E1C1C00 | 6u << 5 | 0);
  ins(0x11000400 | 5u << 5 | X5);
  for (int r = 0; r < 9; r++) {
    ins(0x4E284800 | (u32)(16 + r) << 5 | 0);
    ins(0x4E286800 | 0u << 5 | 0);
  }
  ins(0x4E284800 | 25u << 5 | 0);
  v3(V_EOR, 0, 0, 26);
  ins(0x3DC00000 | 4u << 5 | 4); // ldr q4, [x4]
  v3(V_EOR, 0, 0, 4);
  ins(0x3C810400 | 4u << 5 | 0); // str q0, [x4], #16
  alu_ri(A_SUB, X1, X1, 16);
  b(l16);
  place(ltail);
  cbz(X1, done);
  vmov(0, 12);
  ins(0x5AC00800 | 5u << 5 | X6);
  ins(0x4E1C1C00 | 6u << 5 | 0);
  for (int r = 0; r < 9; r++) {
    ins(0x4E284800 | (u32)(16 + r) << 5 | 0);
    ins(0x4E286800 | 0u << 5 | 0);
  }
  ins(0x4E284800 | 25u << 5 | 0);
  v3(V_EOR, 0, 0, 26);
  ins(0x3D800000 | 31u << 5 | 0); // str q0, [sp]
  mov_ri(X7, 0);
  place(tloop);
  ldst_idx(true, 1, X6, X4, X7, false);
  ldst_idx(true, 1, X8, 31, X7, false);
  alu_rrr(A_EOR, X6, X6, X8);
  ldst_idx(false, 1, X6, X4, X7, false);
  alu_ri(A_ADD, X7, X7, 1);
  cmp_rr(X7, X1);
  bcc(LO, tloop);
  place(done);
  alu_ri(A_ADD, 31, 31, 16);
  place(ret);
  ins(0xD65F03C0);
}

// Hardware GHASH over nBlocks 16-byte blocks (FEAT_PMULL): x2 = 16-byte H, x4 = 16-byte X (in/out),
// x3 = data ptr, x1 = nBlocks. Uses bit-reversed byte reflection (`rbit.16b`) so GF(2^128) polynomial
// bits sit directly in little-endian bit order, Karatsuba `pmull`/`pmull2`, and 2-step `0x87` reduction.
static void gen_ghash_body(void) {
  int ret = new_label(), top = new_label();
  cbz(X1, ret);
  ins(0x3DC00000 | 2u << 5 | 1); // ldr q1, [x2] (H)
  ins(0x6E605800 | 1u << 5 | 1); // rbit v1.16b, v1.16b
  ins(0x6E000000 | 1u << 16 | 8u << 11 | 1u << 5 | 2); // ext v2.16b, v1.16b, v1.16b, #8
  v3(V_EOR, 2, 2, 1);            // v2.d[0] = H0 ^ H1
  ins(0x3DC00000 | 4u << 5 | 0); // ldr q0, [x4] (X)
  ins(0x6E605800 | 0u << 5 | 0); // rbit v0.16b, v0.16b
  ins(0x4F00E400 | 8);           // movi v8.16b, #0
  mov_ri(X6, 0x87);
  ins(0x4E080C00 | 6u << 5 | 9); // dup v9.2d, x6  (0x87 in both halves)
  place(top);
  ins(0x3CC10400 | 3u << 5 | 3); // ldr q3, [x3], #16
  ins(0x6E605800 | 3u << 5 | 3); // rbit v3.16b, v3.16b
  v3(V_EOR, 0, 0, 3);            // v0 = X ^ B
  ins(0x0EE0E000 | 1u << 16 | 0u << 5 | 4); // pmull v4.1q, v0.1d, v1.1d   (Z0)
  ins(0x4EE0E000 | 1u << 16 | 0u << 5 | 5); // pmull2 v5.1q, v0.2d, v1.2d  (Z2)
  ins(0x6E000000 | 0u << 16 | 8u << 11 | 0u << 5 | 6); // ext v6, v0, v0, #8
  v3(V_EOR, 6, 6, 0);                       // v6.d[0] = A0 ^ A1
  ins(0x0EE0E000 | 2u << 16 | 6u << 5 | 7); // pmull v7.1q, v6.1d, v2.1d   (Am * Hm)
  v3(V_EOR, 7, 7, 4);
  v3(V_EOR, 7, 7, 5);                       // v7 = Z1
  ins(0x6E000000 | 7u << 16 | 8u << 11 | 8u << 5 | 6); // ext v6, v8, v7, #8  (Z1.lo << 64)
  v3(V_EOR, 4, 4, 6);                       // v4 = L
  ins(0x6E000000 | 8u << 16 | 8u << 11 | 7u << 5 | 6); // ext v6, v7, v8, #8  (Z1.hi)
  v3(V_EOR, 5, 5, 6);                       // v5 = U
  // Reduce U modulo x^128 + x^7 + x^2 + x + 1 (0x87):
  ins(0x4EE0E000 | 9u << 16 | 5u << 5 | 6); // pmull2 v6.1q, v5.2d, v9.2d  (T1 = U1 * 0x87)
  ins(0x6E000000 | 6u << 16 | 8u << 11 | 8u << 5 | 7); // ext v7, v8, v6, #8  (T1.lo << 64)
  v3(V_EOR, 4, 4, 7);                       // L ^= T1.lo << 64
  ins(0x6E000000 | 8u << 16 | 8u << 11 | 6u << 5 | 7); // ext v7, v6, v8, #8  (T1.hi)
  v3(V_EOR, 5, 5, 7);                       // U0' = U0 ^ T1.hi
  ins(0x0EE0E000 | 9u << 16 | 5u << 5 | 6); // pmull v6.1q, v5.1d, v9.1d   (T2 = U0' * 0x87)
  v3(V_EOR, 0, 4, 6);                       // X = L ^ T2
  alu_ri(A_SUBS, X1, X1, 1);
  bcc(NE, top);
  ins(0x6E605800 | 0u << 5 | 0); // rbit v0.16b, v0.16b
  ins(0x3D800000 | 4u << 5 | 0); // str q0, [x4]
  place(ret);
  ins(0xD65F03C0);
}

// ------------------------------------------------------------ the program
void a64_write_image(Buf *out, Buf *code, Buf *data, const char **imports, int nimports, u64 entry, u64 bss_size,
                     u64 *code_va, u64 *data_va, u64 *got_va, void (*resolve)(void));
static u64 lay_code, lay_data, lay_got;

static void resolve_fixups(void) {
  for (int i = 0; i < nfixups; i++) {
    Fixup *f = &fixups[i];
    u32 w;
    memcpy(&w, code.p + f->at, 4);
    u64 pc = lay_code + (u64)f->at;
    if (f->kind == FX_B26 || f->kind == FX_B19) {
      int target_pos = label_pos[f->label - 1];
      if (target_pos < 0) fatal("internal: unresolved label %d", f->label);
      i64 d = ((i64)target_pos - f->at) / 4;
      if (f->kind == FX_B26) {
        if (d < -(1 << 25) || d >= (1 << 25)) fatal("internal: branch out of range");
        w |= (u32)d & 0x3ffffff;
      } else {
        if (d < -(1 << 18) || d >= (1 << 18)) fatal("internal: conditional branch out of range (function over 1 MiB?)");
        w |= ((u32)d & 0x7ffff) << 5;
      }
      memcpy(code.p + f->at, &w, 4);
    } else {
      u64 tgt = f->kind == FX_ADRP_DATA ? lay_data + (u64)f->label : lay_got + 8 * (u64)f->label;
      i64 pages = (i64)(tgt >> 12) - (i64)(pc >> 12);
      w |= ((u32)pages & 3) << 29 | (((u32)(pages >> 2)) & 0x7ffff) << 5;
      memcpy(code.p + f->at, &w, 4);
      u32 w2;
      memcpy(&w2, code.p + f->at + 4, 4);
      u32 lo = (u32)(tgt & 0xfff);
      if (f->kind == FX_ADRP_GOT) lo >>= 3; // ldr scaled by 8
      w2 |= lo << 10;
      memcpy(code.p + f->at + 4, &w2, 4);
    }
  }
}

static int fail_label;

void gen_program_a64(Func *main_fn, Buf *out) {
  page_base = rt_page_base();
  Global *fl = elab_find_global("Rt.freeLists");
  freelists = fl && fl->init && fl->init->kind == E_INT ? fl->init->num : 0;
  global_labels = xalloc(sizeof(int) * (u64)(ngwork + 1));
  for (int i = 0; i < ngwork; i++) global_labels[gwork[i]->index] = new_label();
  u64 bss_size = BSS_RT_SIZE + 16 * (u64)nglobals + 0x1000;
  // The Lean stack (x28): 256 MiB, touched lazily, above STACK_GUARD bytes that may not be touched at all,
  // so that recursion past its end faults rather than running on into whatever is mapped below
  const u64 stack = 256ull << 20;

  // ---- entry point
  u64 entry = code.len;
  fail_label = new_label();
  if (target == TARGET_ARM64_MACOS) {
    // dyld calls us as main(argc, argv): map the runtime page where Rt expects it, a Lean stack, and lay
    // out argc and argv as Linux's initial stack has them (Rt.argc and Rt.argv read them from there)
    mov_rr(19, X0), mov_rr(20, X1);
    mov_ri(X0, page_base), mov_ri(X1, (bss_size + 0x3fff) & ~0x3fffull), mov_ri(X2, 3), mov_ri(X3, 0x1002);
    mov_ri(X4, ~0ull), mov_ri(X5, 0);
    call_import("_mmap");
    mov_ri(X16, page_base);
    cmp_rr(X0, X16);
    bcc(NE, fail_label);
    mov_ri(X0, 0), mov_ri(X1, STACK_GUARD + stack), mov_ri(X2, 3), mov_ri(X3, 0x1002), mov_ri(X4, ~0ull);
    mov_ri(X5, 0);
    call_import("_mmap");
    cmp_ri(X0, 0);
    bcc(LT, fail_label);
    mov_rr(21, X0);
    mov_ri(X1, STACK_GUARD), mov_ri(X2, 0); // PROT_NONE
    call_import("_mprotect");
    fixup(FX_B19, fail_label);
    ins(0x35000000 | X0); // cbnz w0: mprotect's result is an int
    mov_ri(X16, STACK_GUARD + stack);
    alu_rrr(A_ADD, LSP, 21, X16);
    alu_ri(A_ADD, X16, 19, 2); // room for argc, argv[0..argc), a null, rounded to 16
    lsl_ri(X16, X16, 3);
    alu_ri(A_ADD, X16, X16, 15);
    alu_ri(A_AND, X16, X16, -16);
    alu_rrr(A_SUB, LSP, LSP, X16);
    str(19, LSP, 0);
    mov_ri(X2, 0);
    int top = new_label(), done = new_label();
    place(top);
    cmp_rr(X2, 19);
    bcc(HS, done);
    ldst_idx(true, 8, X3, 20, X2, true);
    ins(0x8B000000 | 2u << 16 | 3u << 10 | (u32)LSP << 5 | X4); // add x4, x28, x2, lsl #3
    str(X3, X4, 8);
    alu_ri(A_ADD, X2, X2, 1);
    b(top);
    place(done);
    ins(0x8B000000 | 2u << 16 | 3u << 10 | (u32)LSP << 5 | X4);
    str(XZR, X4, 8);
    mov_ri(X16, page_base);
    str(LSP, X16, 0);
  } else {
    // Linux: the kernel left argc, argv, envp at sp; the runtime page is part of the image
    mov_ri(X16, page_base);
    mov_rr(X1, 31);
    str(X1, X16, 0);
    mov_ri(X0, 0), mov_ri(X1, STACK_GUARD + stack), mov_ri(X2, 3), mov_ri(X3, 0x22), mov_ri(X4, ~0ull);
    mov_ri(X5, 0);
    mov_ri(X8, 222); // mmap
    ins(0xD4000001);
    alu_ri(A_ADDS, XZR, X0, 4095); // an error is -4095..-1
    bcc(HS, fail_label);
    mov_rr(19, X0);
    mov_ri(X1, STACK_GUARD), mov_ri(X2, 0); // PROT_NONE
    mov_ri(X8, 226); // mprotect
    ins(0xD4000001);
    cbnz(X0, fail_label);
    mov_ri(X16, STACK_GUARD + stack);
    alu_rrr(A_ADD, LSP, 19, X16);
  }
  bl(fn_label(main_fn));
  if (ty_strip(main_fn->ret)->kind == K_UNIT) mov_ri(X0, 0);
  if (target == TARGET_ARM64_MACOS) {
    call_import("_exit");
    place(fail_label);
    mov_ri(X0, 2);
    static const char msg[] = "leanc: cannot map the runtime page or the stack\n";
    u64 off = data.len;
    buf_put(&data, msg, sizeof msg - 1);
    adr_data(X1, off);
    mov_ri(X2, sizeof msg - 1);
    call_import("_write");
    mov_ri(X0, 1);
    call_import("_exit");
  } else {
    mov_ri(X8, 94); // exit_group
    ins(0xD4000001);
    place(fail_label);
    mov_ri(X0, 1);
    mov_ri(X8, 94);
    ins(0xD4000001);
  }

  bool *emitted = xalloc(sizeof(bool) * ((u64)nwork + 1));
  for (int i = 0; i < nwork; i++) {
    Func *f = work[i];
    if (f->node && (f->node->flag & 4)) continue;
    emitted[i] = true;
    place(fn_label(f));
    Var **params = xalloc(sizeof(Var *) * (u64)(f->nparams + 1));
    for (int k = 0; k < f->nparams; k++) params[k] = f->vars[k];
    gen_body(f->body, params, f->nparams, NULL, f->vars, f->nvars);
  }
  for (int i = 0; i < ngwork; i++) {
    place(global_labels[gwork[i]->index]);
    gen_body(gwork[i]->init, NULL, 0, gwork[i], gwork[i]->vars, gwork[i]->nvars);
  }
  for (bool again = true; again;) {
    again = false;
    for (int i = 0; i < nwork; i++) {
      Func *f = work[i];
      if (emitted[i] || !f->label) continue;
      emitted[i] = again = true;
      place(f->label);
      Var **params = xalloc(sizeof(Var *) * (u64)(f->nparams + 1));
      for (int k = 0; k < f->nparams; k++) params[k] = f->vars[k];
      gen_body(f->body, params, f->nparams, NULL, f->vars, f->nvars);
    }
  }
  for (int i = 0; i < ndrop; i++) gen_drop(drop_queue[i]);
  gen_subroutines();

  a64_write_image(out, &code, &data, imports, nimports, entry, bss_size, &lay_code, &lay_data, &lay_got,
                  resolve_fixups);
  if (opt_map) {
    for (int i = 0; i < nwork; i++)
      if (emitted[i]) buf_fmt(&map_out, "%lx %s\n", lay_code + (u64)label_pos[work[i]->label - 1], work[i]->name);
    buf_fmt(&map_out, "%lx (end)\n", lay_code + (u64)code.len);
  }
}
