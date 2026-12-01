// Code generator: typed IR -> x86-64 machine code, emitted byte by byte.
//
// Deliberately simple: every value is 8 bytes, expression results live in
// rax, locals live in the frame, temporaries on the machine stack. No
// register allocator, no assembler, no linker. The interesting part is the
// reference counting, which follows the ownership contract from live.c.
//
// Calling convention (private to leanc output): arguments are stored in an
// outgoing area on the stack, argument i at [rsp + 8*i] at the call; the
// callee owns them; the caller pops the area; result in rax; no register is
// preserved across a call.
//
// Heap object layout:
//   constructor object   [0] refcount  [8] tag    [16 + 8*i] field i
//   Array                [0] refcount  [8] size   [16] capacity  [24 + 8*i] element i
//   ByteArray / String   [0] refcount  [8] size   [16] capacity  [24 + i]   byte i
#include "leanc.h"

enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11 };
enum { CC_O, CC_NO, CC_B, CC_AE, CC_E, CC_NE, CC_BE, CC_A };
enum { ALU_ADD, ALU_OR, ALU_ADC, ALU_SBB, ALU_AND, ALU_SUB, ALU_XOR, ALU_CMP };
enum { PANIC_BOUNDS = 1, PANIC_NAT_OVERFLOW, PANIC_MATCH, PANIC_OPTION, PANIC_SHIFT };

#define IMMORTAL (1ull << 62)

static Buf code, data;

// ------------------------------------------------------------------ labels
static int *label_pos;
static int nlabels, caplabels;
typedef struct {
  int at;    // offset of rel32 in code
  int label;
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
  return nlabels++ + 1; // 0 means "no label"
}
static u64 placed_at = ~0ull;
static void place(int l) {
  label_pos[l - 1] = (int)code.len;
  placed_at = code.len;
}
static void fix(int label) {
  if (nfixups == capfixups) {
    int cap = capfixups ? capfixups * 2 : 4096;
    Fixup *n = xalloc(sizeof(Fixup) * (u64)cap);
    memcpy(n, fixups, sizeof(Fixup) * (u64)nfixups);
    fixups = n;
    capfixups = cap;
  }
  fixups[nfixups].at = (int)code.len;
  fixups[nfixups++].label = label;
  buf_u32(&code, 0);
}

// ---------------------------------------------------------------- encoding
static void b1(int a) { buf_u8(&code, (u8)a); }

static void modrm_mem(int reg, int base, i64 disp) {
  int r = reg & 7, b = base & 7;
  int mod = (disp == 0 && b != 5) ? 0 : (disp >= -128 && disp <= 127) ? 1 : 2;
  b1(mod << 6 | r << 3 | b);
  if (b == 4) b1(0x24);
  if (mod == 1) b1((int)disp & 0xff);
  if (mod == 2) buf_u32(&code, (u32)disp);
}

// op reg, [base+disp]   (op1 < 0: single-byte opcode)
static void ins_mem(int w, int op0, int op1, int reg, int base, i64 disp) {
  int rex = 0x40 | (w ? 8 : 0) | ((reg >> 3) << 2) | (base >> 3);
  if (rex != 0x40) b1(rex);
  b1(op0);
  if (op1 >= 0) b1(op1);
  modrm_mem(reg, base, disp);
}

static void ins_rr(int w, int op0, int op1, int reg, int rm) {
  int rex = 0x40 | (w ? 8 : 0) | ((reg >> 3) << 2) | (rm >> 3);
  if (rex != 0x40) b1(rex);
  b1(op0);
  if (op1 >= 0) b1(op1);
  b1(0xC0 | (reg & 7) << 3 | (rm & 7));
}

// op reg, [base + index*scale + disp8]
static void ins_idx(int w, int op0, int op1, int reg, int base, int index, int scale, int disp) {
  int rex = 0x40 | (w ? 8 : 0) | ((reg >> 3) << 2) | ((index >> 3) << 1) | (base >> 3);
  if (rex != 0x40) b1(rex);
  b1(op0);
  if (op1 >= 0) b1(op1);
  b1(0x40 | (reg & 7) << 3 | 4);
  b1(scale << 6 | (index & 7) << 3 | (base & 7));
  b1(disp);
}

static void mov_rm(int reg, int base, i64 disp) { ins_mem(1, 0x8B, -1, reg, base, disp); }
static void mov_mr(int base, i64 disp, int reg) { ins_mem(1, 0x89, -1, reg, base, disp); }
static void mov_rr(int dst, int src) {
  if (dst != src) ins_rr(1, 0x89, -1, src, dst);
}
// Flag-preserving constant load.
static void mov_ri(int reg, u64 imm) {
  if (imm <= 0xffffffffull) {
    if (reg >> 3) b1(0x41);
    b1(0xB8 | (reg & 7));
    buf_u32(&code, (u32)imm);
  } else {
    b1(0x48 | (reg >> 3));
    b1(0xB8 | (reg & 7));
    buf_u64(&code, imm);
  }
}
static void store_imm(int base, i64 disp, u32 imm) {
  ins_mem(1, 0xC7, -1, 0, base, disp);
  buf_u32(&code, imm);
}
static void push_r(int reg) {
  if (reg >> 3) b1(0x41);
  b1(0x50 | (reg & 7));
}
static void pop_r(int reg) {
  if (reg >> 3) b1(0x41);
  b1(0x58 | (reg & 7));
}
static void push_imm(u32 imm) {
  b1(0x68);
  buf_u32(&code, imm);
}
static void alu_rr(int op, int dst, int src) { ins_rr(1, op << 3 | 1, -1, src, dst); }
static void alu_rm(int op, int reg, int base, i64 disp) { ins_mem(1, op << 3 | 3, -1, reg, base, disp); }
static void alu_ri(int op, int reg, i64 imm) {
  if (imm >= -128 && imm <= 127) {
    ins_rr(1, 0x83, -1, op, reg);
    b1((int)imm & 0xff);
  } else {
    ins_rr(1, 0x81, -1, op, reg);
    buf_u32(&code, (u32)imm);
  }
}
static void test_rr(int a, int b) { ins_rr(1, 0x85, -1, b, a); }
static void shift_ri(int w, int kind /*4 shl, 5 shr*/, int reg, int n) {
  ins_rr(w, 0xC1, -1, kind, reg);
  b1(n);
}
static void shift_cl(int w, int kind, int reg) { ins_rr(w, 0xD3, -1, kind, reg); }
static void setcc_movzx(int cc) { // al = cc; eax = zero-extended
  b1(0x0F), b1(0x90 | cc), b1(0xC0);
  b1(0x0F), b1(0xB6), b1(0xC0);
}
static void cmov(int cc, int dst, int src) { ins_rr(1, 0x0F, 0x40 | cc, dst, src); }
static void jmp(int label) {
  b1(0xE9);
  fix(label);
}
static void jcc(int cc, int label) {
  b1(0x0F), b1(0x80 | cc);
  fix(label);
}
static void call(int label) {
  b1(0xE8);
  fix(label);
}
static int jcc8(int cc) { // short forward jump, returns patch position
  b1(0x70 | cc), b1(0);
  return (int)code.len;
}
static int jmp8(void) {
  b1(0xEB), b1(0);
  return (int)code.len;
}
static void patch8(int at) {
  i64 d = (i64)code.len - at;
  if (d > 127) fatal("internal: short jump out of range");
  code.p[at - 1] = (char)d;
}
static void inc_mem(int base) { ins_mem(1, 0xFF, -1, 0, base, 0); }
static void dec_mem(int base) { ins_mem(1, 0xFF, -1, 1, base, 0); }
static void cmp_mem_imm8(int base, i64 disp, int imm) {
  ins_mem(1, 0x83, -1, 7, base, disp);
  b1(imm);
}
// eax <- zero-extended value of the given width
static void truncate(int reg, int bits) {
  if (bits == 32) ins_rr(0, 0x89, -1, reg, reg);
  else if (bits == 16) ins_rr(0, 0x0F, 0xB7, reg, reg);
  else if (bits == 8) {
    if (reg >= 4) fatal("internal: truncate8 on high register");
    ins_rr(0, 0x0F, 0xB6, reg, reg);
  }
}

// ------------------------------------------------------------- data section
static u64 str_addr(int id) {
  StrLit *s = &strlits[id];
  if (!s->addr) {
    while (data.len & 7) buf_u8(&data, 0);
    s->addr = DATA_BASE + data.len;
    buf_u64(&data, IMMORTAL);
    buf_u64(&data, (u64)s->len);
    buf_u64(&data, (u64)s->len);
    buf_put(&data, s->bytes, (u64)s->len);
    buf_u8(&data, 0);
  }
  return s->addr;
}

// Nullary constructors of boxed types are shared immortal objects: {rc, tag}.
static u64 tag_obj[256];
static u64 tag_addr(int tag) {
  if (tag >= 256) fatal("too many constructors");
  if (!tag_obj[tag]) {
    while (data.len & 7) buf_u8(&data, 0);
    tag_obj[tag] = DATA_BASE + data.len;
    buf_u64(&data, IMMORTAL);
    buf_u64(&data, (u64)tag);
  }
  return tag_obj[tag];
}

// --------------------------------------------------------- function context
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

// A local that is not a pointer lives in a register if it was given one (see assign_registers), otherwise
// in its frame slot. Reading into rax what was just read or written from rax, with nothing emitted since
// and no jump arriving in between, needs no instruction at all.
static Var *rax_var;
static u64 rax_at;
static void load_var(int reg, Var *v) {
  if (reg == RAX && rax_var == v && rax_at == code.len && placed_at != code.len) return;
  if (v->reg) mov_rr(reg, v->reg);
  else mov_rm(reg, RBP, disp(v));
  if (reg == RAX) rax_var = v, rax_at = code.len;
}
static void store_var(Var *v, int reg) {
  if (v->reg) mov_rr(v->reg, reg);
  else mov_mr(RBP, disp(v), reg);
  if (reg == RAX) rax_var = v, rax_at = code.len;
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

static void panic_if(int cc, int kind, int line) {
  int l = 0;
  for (int i = 0; i < nstubs; i++)
    if (stubs[i].kind == kind && stubs[i].line == line) l = stubs[i].label;
  if (!l) {
    if (nstubs == 4096) fatal("function too large");
    l = new_label();
    stubs[nstubs].label = l;
    stubs[nstubs].kind = kind;
    stubs[nstubs++].line = line;
  }
  if (cc < 0) jmp(l);
  else jcc(cc, l);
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

// Drops the reference in `reg`. Clobbers everything except rax (if keep_rax).
static void release(int reg, Type *t, bool keep_rax) {
  dec_mem(reg);
  int skip = jcc8(CC_NE);
  if (keep_rax) push_r(RAX);
  push_r(reg);
  call(drop_label(t));
  pop_r(RCX);
  if (keep_rax) pop_r(RAX);
  patch8(skip);
}

static void release_var(Var *v, bool keep_rax) {
  mov_rm(RCX, RBP, disp(v));
  int skip = 0;
  if (v->moved) {
    test_rr(RCX, RCX);
    skip = jcc8(CC_E);
  }
  release(RCX, v->type, keep_rax);
  if (v->moved) patch8(skip);
}

// Emits releases for scope entries [depth, nscope) without popping them.
static void cleanup_to(int depth, bool keep_rax) {
  for (int i = nscope - 1; i >= depth; i--) release_var(scope[i], keep_rax);
}
static void scope_pop_to(int depth, bool keep_rax) {
  cleanup_to(depth, keep_rax);
  nscope = depth;
}

static bool has_value(Type *t) {
  t = ty_strip(t);
  return t->kind != K_UNIT && t->kind != K_NEVER;
}

// ------------------------------------------------------------- expressions
static void gen(Expr *e);

static u64 global_addr(Global *g) { return BSS_BASE + BSS_RT_SIZE + 16 * (u64)g->index; }
static int *global_labels;

// Ensures the constant is initialised; leaves its slot address in rcx.
static void global_ready(Global *g) {
  mov_ri(RCX, global_addr(g));
  ins_mem(0, 0x80, -1, 7, RCX, 0); // cmp byte [rcx], 0
  b1(0);
  int ok = jcc8(CC_NE);
  call(global_labels[g->index]);
  mov_ri(RCX, global_addr(g));
  patch8(ok);
}

// Loads a borrowed pointer (or scalar) reachable through a path into `reg`.
static void gen_path(Expr *e, int reg) {
  if (e->kind == E_LOCAL) {
    load_var(reg, e->var);
  } else if (e->kind == E_GLOBAL) {
    global_ready(e->glob);
    mov_rm(reg, RCX, 8);
  } else {
    gen_path(e->a, reg);
    mov_rm(reg, reg, 16 + 8 * (i64)e->num);
  }
}

static bool is_simple(Expr *e) {
  if (e->kind == E_INT) return e->num <= 0x7fffffffull;
  return e->kind == E_LOCAL && !ty_is_ptr(e->type);
}
static void alu_simple(int op, Expr *e) { // op rax, <simple>
  if (e->kind == E_INT) alu_ri(op, RAX, (i64)e->num);
  else if (e->var->reg) alu_rr(op, RAX, e->var->reg);
  else alu_rm(op, RAX, RBP, disp(e->var));
}

// Evaluates a and b into rax and rcx (b may be folded by the caller instead).
static void gen_two(Expr *a, Expr *b) {
  if (is_simple(b)) {
    gen(a);
    if (b->kind == E_INT) mov_ri(RCX, b->num);
    else load_var(RCX, b->var);
  } else {
    gen(a);
    push_r(RAX);
    gen(b);
    mov_rr(RCX, RAX);
    pop_r(RAX);
  }
}

static int cmp_cc(int op) {
  switch (op) {
  case OP_EQ: return CC_E;
  case OP_NE: return CC_NE;
  case OP_LT: return CC_B;
  case OP_LE: return CC_BE;
  case OP_GT: return CC_A;
  default: return CC_AE;
  }
}
static bool is_cmp(Expr *e) { return e->kind == E_OP && e->num >= OP_EQ && e->num <= OP_GE; }

static void gen_cmp_flags(Expr *e) {
  Expr *a = e->args[0], *b = e->args[1];
  if (is_simple(b)) {
    gen(a);
    alu_simple(ALU_CMP, b);
  } else {
    gen_two(a, b);
    alu_rr(ALU_CMP, RAX, RCX);
  }
}

// Jumps to `label` when e evaluates to `when`; falls through otherwise.
static void gen_branch(Expr *e, int label, bool when) {
  if (is_cmp(e)) {
    gen_cmp_flags(e);
    int cc = cmp_cc((int)e->num);
    jcc(when ? cc : cc ^ 1, label);
    return;
  }
  if (e->kind == E_OP && e->num == OP_LNOT) {
    gen_branch(e->args[0], label, !when);
    return;
  }
  if (e->kind == E_INT) {
    if ((e->num != 0) == when) jmp(label);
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
  test_rr(RAX, RAX);
  jcc(when ? CC_NE : CC_E, label);
}

static int log2_exact(u64 v) {
  if (!v || (v & (v - 1))) return -1;
  int n = 0;
  while (v >>= 1) n++;
  return n;
}

static void gen_arith(Expr *e) {
  int op = (int)e->num;
  Expr *a = e->args[0], *b = e->args[1];
  Type *t = ty_strip(e->type);
  bool nat = t->kind == K_NAT;
  int bits = ty_bits(t);
  switch (op) {
  case OP_ADD: case OP_AND: case OP_OR: case OP_XOR: {
    int alu = op == OP_ADD ? ALU_ADD : op == OP_AND ? ALU_AND : op == OP_OR ? ALU_OR : ALU_XOR;
    // (x >>> c) ||| (x <<< (w - c))  is a single rotate instruction
    if ((op == OP_OR || op == OP_XOR) && (bits == 32 || bits == 64) && a->kind == E_OP && b->kind == E_OP) {
      Expr *r = a->num == OP_SHR ? a : b, *l = a->num == OP_SHR ? b : a;
      if (r->num == OP_SHR && l->num == OP_SHL && r->args[1]->kind == E_INT && l->args[1]->kind == E_INT &&
          r->args[0]->kind == E_LOCAL && l->args[0]->kind == E_LOCAL && r->args[0]->var == l->args[0]->var &&
          r->args[1]->num > 0 && r->args[1]->num < (u64)bits && r->args[1]->num + l->args[1]->num == (u64)bits) {
        load_var(RAX, r->args[0]->var);
        ins_rr(bits == 64, 0xC1, -1, 1, RAX); // ror
        b1((int)r->args[1]->num);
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
      alu_rr(alu, RAX, RCX);
    }
    if (op == OP_ADD) {
      if (nat) panic_if(CC_B, PANIC_NAT_OVERFLOW, e->line);
      else truncate(RAX, bits);
    }
    return;
  }
  case OP_SUB:
    if (is_simple(b)) {
      gen(a);
      alu_simple(ALU_SUB, b);
    } else {
      gen_two(a, b);
      alu_rr(ALU_SUB, RAX, RCX);
    }
    if (nat) { // truncated subtraction: a - b = 0 when b > a
      mov_ri(RCX, 0);
      cmov(CC_B, RAX, RCX);
    } else {
      truncate(RAX, bits);
    }
    return;
  case OP_MUL:
    gen_two(a, b);
    if (nat) {
      ins_rr(1, 0xF7, -1, 4, RCX); // mul rcx
      panic_if(CC_B, PANIC_NAT_OVERFLOW, e->line);
    } else {
      ins_rr(1, 0x0F, 0xAF, RAX, RCX); // imul rax, rcx
      truncate(RAX, bits);
    }
    return;
  case OP_DIV: case OP_MOD: {
    if (b->kind == E_INT && log2_exact(b->num) >= 0) {
      gen(a);
      int k = log2_exact(b->num);
      if (op == OP_DIV) {
        if (k) shift_ri(1, 5, RAX, k);
      } else if (b->num - 1 <= 0x7fffffff) {
        alu_ri(ALU_AND, RAX, (i64)(b->num - 1));
      } else {
        mov_ri(RCX, b->num - 1);
        alu_rr(ALU_AND, RAX, RCX);
      }
      return;
    }
    gen_two(a, b);
    // Lean: x / 0 = 0 and x % 0 = x
    int zero = 0, end = 0;
    bool check = !(b->kind == E_INT && b->num != 0);
    if (check) {
      test_rr(RCX, RCX);
      zero = jcc8(CC_E);
    }
    mov_ri(RDX, 0);
    ins_rr(1, 0xF7, -1, 6, RCX); // div rcx
    if (op == OP_MOD) mov_rr(RAX, RDX);
    if (check) {
      if (op == OP_DIV) {
        end = jmp8();
        patch8(zero);
        mov_ri(RAX, 0);
        patch8(end);
      } else {
        patch8(zero);
      }
    }
    return;
  }
  case OP_SHL: case OP_SHR: {
    int kind = op == OP_SHL ? 4 : 5;
    if (b->kind == E_INT) {
      gen(a);
      u64 n = b->num;
      if (nat) {
        if (n >= 64) {
          if (op == OP_SHR) {
            mov_ri(RAX, 0);
          } else { // only 0 <<< n stays representable
            test_rr(RAX, RAX);
            panic_if(CC_NE, PANIC_NAT_OVERFLOW, e->line);
          }
        } else if (n) {
          if (op == OP_SHL) {
            mov_rr(RDX, RAX);
            shift_ri(1, 5, RDX, (int)(64 - n));
            test_rr(RDX, RDX);
            panic_if(CC_NE, PANIC_NAT_OVERFLOW, e->line);
          }
          shift_ri(1, kind, RAX, (int)n);
        }
      } else {
        n %= (u64)bits; // Lean: shift amount is taken modulo the width
        if (n) shift_ri(bits == 64, kind, RAX, (int)n);
        if (op == OP_SHL) truncate(RAX, bits);
      }
      return;
    }
    gen_two(a, b);
    if (nat) {
      if (op == OP_SHR) {
        shift_cl(1, 5, RAX);
        alu_ri(ALU_CMP, RCX, 64);
        mov_ri(RDX, 0);
        cmov(CC_AE, RAX, RDX);
      } else {
        // a count of 64 or more overflows unless the value is 0 (0 <<< n = 0); below, shl takes the
        // count modulo 64, which leaves 0 as 0
        mov_ri(RSI, 0);
        alu_ri(ALU_CMP, RCX, 64);
        cmov(CC_AE, RSI, RAX);
        test_rr(RSI, RSI);
        panic_if(CC_NE, PANIC_NAT_OVERFLOW, e->line);
        mov_rr(RDX, RAX);
        shift_cl(1, 4, RAX);
        mov_rr(RSI, RAX);
        shift_cl(1, 5, RSI);
        alu_rr(ALU_CMP, RSI, RDX);
        panic_if(CC_NE, PANIC_NAT_OVERFLOW, e->line);
      }
    } else {
      if (bits < 32) alu_ri(ALU_AND, RCX, bits - 1);
      shift_cl(bits == 64, kind, RAX);
      if (op == OP_SHL) truncate(RAX, bits);
    }
    return;
  }
  }
  fatal("internal: gen_arith op %d", op);
}

// Evaluates operands into an outgoing area: operand i at [rsp + 8*i].
// temps[i] is set when the operand is a borrowed temporary the caller must
// release after the operation.
static void gen_operands(Expr **args, int n, const char *modes, bool *temps) {
  if (n == 0) return;
  alu_ri(ALU_SUB, RSP, 8 * n);
  for (int i = 0; i < n; i++) {
    temps[i] = false;
    if (operand_deferred(args[i], modes[i])) continue;
    gen(args[i]);
    mov_mr(RSP, 8 * i, RAX);
    temps[i] = modes[i] == 'b' && ty_is_ptr(args[i]->type);
  }
  for (int i = 0; i < n; i++) {
    Expr *a = args[i];
    if (!operand_deferred(a, modes[i])) continue;
    if (a->kind == E_INT) {
      if (a->num <= 0x7fffffff) {
        store_imm(RSP, 8 * i, (u32)a->num);
        continue;
      }
      mov_ri(RAX, a->num);
    } else if (a->kind == E_STR) {
      mov_ri(RAX, str_addr((int)a->num));
    } else if (a->kind == E_LOCAL) {
      load_var(RAX, a->var);
      if (ty_is_ptr(a->type) && modes[i] == 'o') {
        if (a->move) store_imm(RBP, disp(a->var), 0);
        else inc_mem(RAX);
      }
    } else {
      gen_path(a, RAX);
    }
    mov_mr(RSP, 8 * i, RAX);
  }
}

// Releases borrowed temporaries left in the operand area, keeping rax.
static void release_temps(Expr **args, int n, bool *temps) {
  for (int i = 0; i < n; i++)
    if (temps[i]) {
      mov_rm(RCX, RSP, 8 * i);
      release(RCX, args[i]->type, true);
    }
}

static void gen_alloc_obj(int nfields, int tag) {
  push_imm((u32)(16 + 8 * nfields));
  call(rt_label("Rt.alloc"));
  pop_r(RCX);
  store_imm(RAX, 0, 1);
  store_imm(RAX, 8, (u32)tag);
}

// Borrowed read of an indexable/taggable object: evaluates `obj` so that a
// pointer to it ends up in rcx while rax holds the value of `idx` (if any).
// Returns true when rcx is an owned temporary that must be released.
static bool path_has_global(Expr *e) {
  while (e->kind == E_PROJ) e = e->a;
  return e->kind == E_GLOBAL;
}

static bool gen_borrow_with_index(Expr *obj, Expr *idx) {
  if (expr_is_path(obj)) {
    if (idx) gen(idx);
    bool save = idx && path_has_global(obj); // initialising a constant may call
    if (save) push_r(RAX);
    gen_path(obj, RCX);
    if (save) pop_r(RAX);
    return false;
  }
  gen(obj);
  if (idx) {
    push_r(RAX);
    gen(idx);
    pop_r(RCX);
  } else {
    mov_rr(RCX, RAX);
  }
  return true;
}

// An SSE instruction on two xmm registers: an optional prefix, 0F, an optional second map byte, the opcode.
static void sse_rr(int pfx, int map, int op, int reg, int rm) {
  if (pfx) b1(pfx);
  if (reg > 7 || rm > 7) b1(0x40 | (reg >> 3) << 2 | rm >> 3);
  b1(0x0F);
  if (map) b1(map);
  b1(op), b1(0xC0 | (reg & 7) << 3 | (rm & 7));
}
// The same with its second operand in memory at [base + disp8] (base rsi or rdi).
static void sse_rm(int pfx, int map, int op, int reg, int base, int disp) {
  if (pfx) b1(pfx);
  if (reg > 7) b1(0x44);
  b1(0x0F);
  if (map) b1(map);
  b1(op), b1(0x40 | (reg & 7) << 3 | base), b1(disp);
}
// The same with its second operand at a place in the code (addressed from rip).
static void sse_at(int pfx, int map, int op, int reg, int target) {
  if (pfx) b1(pfx);
  if (reg > 7) b1(0x44);
  b1(0x0F);
  if (map) b1(map);
  b1(op), b1(0x05 | (reg & 7) << 3);
  buf_u32(&code, (u32)(target - ((int)code.len + 4)));
}

// Whether the system keeps the AVX state (1) or not (0), noted by Fast.cpuBits (case OP_CPU), which code asks
// before it takes the SHA routine: the routine is legacy SSE and the SHA instructions, which processors
// without AVX have too (Goldmont, Goldmont Plus, Tremont), and it begins with `vzeroupper` only where that
// instruction exists and the upper halves of the vector registers may be in use (see rt/Rt.lean).
#define VEX_STATE (BSS_BASE + 0x28)

// SHA-256's compression function by the SHA instructions: rdi = the eight words of state, rsi = the
// data, rcx = how many 64-byte blocks. The sequence is Intel's: the state is kept as ABEF and CDGH in
// two registers, each `sha256rnds2` does two rounds, and the message schedule is four registers that
// `sha256msg1` and `sha256msg2` roll forward.
static void gen_sha256(void) {
  static const u32 K[64] = {
      0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
      0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
      0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
      0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
      0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
      0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
      0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
      0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
  enum { MSG = 0, S0 = 1, S1 = 2, M0 = 3, TMP = 7, MASK = 8, SAVE0 = 9, SAVE1 = 10 };
#define MOVDQA(d, s) sse_rr(0x66, 0, 0x6F, d, s)
#define PSHUFD(d, s, i) (sse_rr(0x66, 0, 0x70, d, s), b1(i))
#define PALIGNR(d, s, i) (sse_rr(0x66, 0x3A, 0x0F, d, s), b1(i))
#define PBLENDW(d, s, i) (sse_rr(0x66, 0x3A, 0x0E, d, s), b1(i))
#define PADDD(d, s) sse_rr(0x66, 0, 0xFE, d, s)
#define RNDS2(d, s) sse_rr(0, 0x38, 0xCB, d, s)
  b1(0xE9), buf_u32(&code, 64 * 4 + 16); // over the constants
  int k = (int)code.len;
  for (int i = 0; i < 64; i++) buf_u32(&code, K[i]);
  int mask = (int)code.len;
  buf_u32(&code, 0x00010203), buf_u32(&code, 0x04050607), buf_u32(&code, 0x08090a0b), buf_u32(&code, 0x0c0d0e0f);
  ins_rr(1, 0x85, -1, RCX, RCX); // test rcx, rcx
  b1(0x0F), b1(0x84), buf_u32(&code, 0);
  int none = (int)code.len;
  b1(0x83), b1(0x3C), b1(0x25), buf_u32(&code, (u32)VEX_STATE), b1(0); // cmp dword [VEX_STATE], 0
  b1(0x74), b1(3);                    // je: no AVX, so no `vzeroupper` (it would fault)
  b1(0xC5), b1(0xF8), b1(0x77);       // vzeroupper: no penalty for mixing with the wide registers' users
  sse_rm(0xF3, 0, 0x6F, TMP, RDI, 0); // movdqu: DCBA
  sse_rm(0xF3, 0, 0x6F, S1, RDI, 16); // HGFE
  PSHUFD(TMP, TMP, 0xB1);             // CDAB
  PSHUFD(S1, S1, 0x1B);               // EFGH
  MOVDQA(S0, TMP);
  PALIGNR(S0, S1, 8);                 // ABEF
  PBLENDW(S1, TMP, 0xF0);             // CDGH
  sse_at(0xF3, 0, 0x6F, MASK, mask);
  int top = (int)code.len;
  MOVDQA(SAVE0, S0);
  MOVDQA(SAVE1, S1);
  for (int i = 0; i < 16; i++) {
    int m = M0 + i % 4, next = M0 + (i + 1) % 4, last = M0 + (i + 3) % 4;
    if (i < 4) {
      sse_rm(0xF3, 0, 0x6F, m, RSI, 16 * i);
      sse_rr(0x66, 0x38, 0x00, m, MASK); // pshufb: the words are big-endian
    }
    sse_at(0xF3, 0, 0x6F, MSG, k + 16 * i); // (movdqu: the constants lie wherever the code put them)
    PADDD(MSG, m);
    RNDS2(S1, S0);
    if (i >= 3 && i <= 14) {
      MOVDQA(TMP, m);
      PALIGNR(TMP, last, 4);
      PADDD(next, TMP);
      sse_rr(0, 0x38, 0xCD, next, m); // sha256msg2
    }
    PSHUFD(MSG, MSG, 0x0E);
    RNDS2(S0, S1);
    if (i >= 1 && i <= 12) sse_rr(0, 0x38, 0xCC, last, m); // sha256msg1
  }
  PADDD(S0, SAVE0);
  PADDD(S1, SAVE1);
  alu_ri(ALU_ADD, RSI, 64);
  alu_ri(ALU_SUB, RCX, 1);
  b1(0x0F), b1(0x85), buf_u32(&code, (u32)(top - ((int)code.len + 4)));
  PSHUFD(TMP, S0, 0x1B); // FEBA
  PSHUFD(S1, S1, 0xB1);  // DCHG
  MOVDQA(S0, TMP);
  PBLENDW(S0, S1, 0xF0); // DCBA
  PALIGNR(S1, TMP, 8);   // HGFE
  sse_rm(0xF3, 0, 0x7F, S0, RDI, 0);
  sse_rm(0xF3, 0, 0x7F, S1, RDI, 16);
  u32 d = (u32)((int)code.len - none);
  memcpy(code.p + none - 4, &d, 4);
#undef MOVDQA
#undef PSHUFD
#undef PALIGNR
#undef PBLENDW
#undef PADDD
#undef RNDS2
}

// Three short routines given as their bytes, each with the assembly it was put together from.

// Copies rcx bytes from rsi to rdi; the regions must not overlap. Up to 512 bytes go sixteen at a time
// (`rep movsb` takes some thirty cycles to get going, which is most of a short copy):
//       cmp rcx, 16 / jb 3f / cmp rcx, 512 / ja 5f
//       movdqu xmm1, [rsi+rcx-16] / lea rdx, [rdi+rcx-16]        ; the last sixteen, and where they go
//   1:  movdqu xmm0, [rsi] / movdqu [rdi], xmm0 / add rsi, 16 / add rdi, 16 / sub rcx, 16
//       cmp rcx, 16 / jae 1b / movdqu [rdx], xmm1 / jmp 9f
//   3:  cmp rcx, 8 / jb 5f                                       ; 8 to 15: two words that may overlap
//       mov rax, [rsi] / mov rdx, [rsi+rcx-8] / mov [rdi], rax / mov [rdi+rcx-8], rdx / jmp 9f
//   5:  rep movsb
//   9:
static const u8 code_move[] = {
    0x48, 0x83, 0xF9, 0x10, 0x72, 0x34, 0x48, 0x81, 0xF9, 0x00, 0x02, 0x00, 0x00, 0x77, 0x43, 0xF3, 0x0F,
    0x6F, 0x4C, 0x0E, 0xF0, 0x48, 0x8D, 0x54, 0x0F, 0xF0, 0xF3, 0x0F, 0x6F, 0x06, 0xF3, 0x0F, 0x7F, 0x07,
    0x48, 0x83, 0xC6, 0x10, 0x48, 0x83, 0xC7, 0x10, 0x48, 0x83, 0xE9, 0x10, 0x48, 0x83, 0xF9, 0x10, 0x73,
    0xE6, 0xF3, 0x0F, 0x7F, 0x0A, 0xEB, 0x1A, 0x48, 0x83, 0xF9, 0x08, 0x72, 0x12, 0x48, 0x8B, 0x06, 0x48,
    0x8B, 0x54, 0x0E, 0xF8, 0x48, 0x89, 0x07, 0x48, 0x89, 0x54, 0x0F, 0xF8, 0xEB, 0x02, 0xF3, 0xA4};

// rax = how many of the rcx bytes at rsi, from the first on, are zero:
//       xor eax, eax / pxor xmm1, xmm1
//   1:  lea rdx, [rax+16] / cmp rdx, rcx / ja 3f
//       movdqu xmm0, [rsi+rax] / pcmpeqb xmm0, xmm1 / pmovmskb edx, xmm0    ; a bit for each zero byte
//       cmp edx, 0xFFFF / jne 2f / add rax, 16 / jmp 1b
//   2:  not edx / bsf edx, edx / add rax, rdx / jmp 9f
//   3:  cmp rax, rcx / jae 9f / cmp byte [rsi+rax], 0 / jne 9f / inc rax / jmp 3b
//   9:
static const u8 code_zerorun[] = {
    0x31, 0xC0, 0x66, 0x0F, 0xEF, 0xC9, 0x48, 0x8D, 0x50, 0x10, 0x48, 0x39, 0xCA, 0x77, 0x25, 0xF3, 0x0F,
    0x6F, 0x04, 0x06, 0x66, 0x0F, 0x74, 0xC1, 0x66, 0x0F, 0xD7, 0xD0, 0x81, 0xFA, 0xFF, 0xFF, 0x00, 0x00,
    0x75, 0x06, 0x48, 0x83, 0xC0, 0x10, 0xEB, 0xDC, 0xF7, 0xD2, 0x0F, 0xBC, 0xD2, 0x48, 0x01, 0xD0, 0xEB,
    0x10, 0x48, 0x39, 0xC8, 0x73, 0x0B, 0x80, 0x3C, 0x06, 0x00, 0x75, 0x05, 0x48, 0xFF, 0xC0, 0xEB, 0xF0};

// rax = how many of the rcx bytes at rsi, from the first on, are not zero: the same, looking for the
// first zero byte (`test edx, edx / jnz 2f`, and no `not`; `je 9f` in the byte loop).
static const u8 code_plainrun[] = {
    0x31, 0xC0, 0x66, 0x0F, 0xEF, 0xC9, 0x48, 0x8D, 0x50, 0x10, 0x48, 0x39, 0xCA, 0x77, 0x1F, 0xF3,
    0x0F, 0x6F, 0x04, 0x06, 0x66, 0x0F, 0x74, 0xC1, 0x66, 0x0F, 0xD7, 0xD0, 0x85, 0xD2, 0x75, 0x06,
    0x48, 0x83, 0xC0, 0x10, 0xEB, 0xE0, 0x0F, 0xBC, 0xD2, 0x48, 0x01, 0xD0, 0xEB, 0x10, 0x48, 0x39,
    0xC8, 0x73, 0x0B, 0x80, 0x3C, 0x06, 0x00, 0x74, 0x05, 0x48, 0xFF, 0xC0, 0xEB, 0xF0};

// ---------------------------------------------------------- Fast.mulMont381 (lib/Crypto/Bls12381/Fp.lean)
// The Montgomery product of two numbers modulo BLS12-381's p, six 64-bit words each: a routine placed
// once after the program's functions and called with rdi = the result's words, rsi = a's, rdx = b's.
// It keeps rbx, rbp and r12-r15. The same six rounds as the Lean (Fast.Ref.mulMont381), in one of two
// forms chosen the first time it runs by CPUID leaf 7 and kept in the runtime page:
//   * with BMI2 and ADX: `mulx` and the two carry chains of `adcx` (CF) and `adox` (OF), the seven
//     accumulator words in r8-r14, renamed from round to round instead of moved;
//   * otherwise `mul` with `add`/`adc` into r8-r13, the two chains' carries in r14 and r15.
// Each round's words are exact; the top word is kept modulo 2^64, as the Lean keeps it, and the last
// step is the Lean's `sub p` (t - p unless that borrows), so both forms give its answer for any input.
enum { R12 = 12, R13, R14, R15 };
#define MONT_FEATURES (BSS_BASE + 0x20) // 0: not asked yet, 1: mul/adc, 2: mulx/adcx/adox (see rt/Rt.lean)
static int mont_label, addmod_label, submod_label;
static int mont_consts; // code offset of q0..q5, inv (placed once, before whichever of the routines are used)
// op reg, [rip + to the constant at `at`] (nothing may follow the displacement)
static void ins_rip(int w, int op0, int op1, int reg, int at) {
  int rex = 0x40 | (w ? 8 : 0) | ((reg >> 3) << 2);
  if (rex != 0x40) b1(rex);
  b1(op0);
  if (op1 >= 0) b1(op1);
  b1(0x05 | (reg & 7) << 3);
  buf_u32(&code, (u32)(at - ((int)code.len + 4)));
}
// mulx hi, lo, [base + disp] (base < 0: [rip + to `disp`]): hi:lo = rdx * the word. VEX.LZ.F2.0F38.W1 F6 /r,
// hi in ModRM.reg, lo in VEX.vvvv.
static void mulx(int hi, int lo, int base, int disp) {
  b1(0xC4);
  b1((~hi & 8) << 4 | 0x40 | (base >= 0 ? (~base & 8) << 2 : 0x20) | 0x02);
  b1(0x80 | (~lo & 15) << 3 | 0x03);
  b1(0xF6);
  if (base >= 0) modrm_mem(hi, base, disp);
  else b1(0x05 | (hi & 7) << 3), buf_u32(&code, (u32)(disp - ((int)code.len + 4)));
}
// adcx dst, src (66 REX.W 0F 38 F6 /r) and adox dst, src (F3 REX.W 0F 38 F6 /r): add with the carry in CF
// (OF), setting only CF (OF).
static void adx_rr(int pfx, int dst, int src) {
  b1(pfx), b1(0x48 | (dst >> 3) << 2 | src >> 3), b1(0x0F), b1(0x38), b1(0xF6), b1(0xC0 | (dst & 7) << 3 | (src & 7));
}
static void adcx(int dst, int src) { adx_rr(0x66, dst, src); }
static void adox(int dst, int src) { adx_rr(0xF3, dst, src); }
// t - p unless that borrows, from the six words in t[] to [rdi]
static void mont_final(const int *t) {
  static const int s[6] = {RAX, RBX, RCX, RDX, RSI, RBP};
  for (int j = 0; j < 6; j++) {
    mov_rr(s[j], t[j]);
    ins_rip(1, j ? 0x1B : 0x2B, -1, s[j], mont_consts + 8 * j); // sub/sbb s, [q_j]
  }
  for (int j = 0; j < 6; j++) cmov(CC_B, s[j], t[j]); // borrowed: t itself
  for (int j = 0; j < 6; j++) mov_mr(RDI, 8 * j, s[j]);
}
static void gen_p381_consts(void) {
  static const u64 q[6] = {0xB9FEFFFFFFFFAAABull, 0x1EABFFFEB153FFFFull, 0x6730D2A0F6B0F624ull,
                           0x64774B84F38512BFull, 0x4B1BA7B6434BACD7ull, 0x1A0111EA397FE69Aull};
  mont_consts = (int)code.len;
  for (int j = 0; j < 6; j++) buf_u64(&code, q[j]);
  buf_u64(&code, 0x89F3FFFCFFFCFFFDull); // -p^-1 mod 2^64
}
// Fast.addMod381 (sub = false) and Fast.subMod381 (sub = true), the same registers as the product.
//   add: s = a + b over six words (a carry out of the top dropped: Bls.Fp.addRaw), then Bls.Fp.sub p s;
//   sub: d = a - b (Bls.Fp.subRaw), then p added (top carry dropped) where that borrowed, under a mask.
static void gen_addsub381(bool sub) {
  static const int t[6] = {R8, R9, R10, R11, R12, R13};
  static const int saved[5] = {RBX, RBP, R12, R13, R14};
  place(sub ? submod_label : addmod_label);
  for (int i = 0; i < 5; i++) push_r(saved[i]);
  for (int j = 0; j < 6; j++) mov_rm(t[j], RSI, 8 * j);
  for (int j = 0; j < 6; j++) alu_rm(sub ? (j ? ALU_SBB : ALU_SUB) : (j ? ALU_ADC : ALU_ADD), t[j], RDX, 8 * j);
  if (!sub) {
    mont_final(t);
  } else {
    static const int m[6] = {RAX, RCX, RDX, RSI, RBP, R14};
    alu_rr(ALU_SBB, RBX, RBX); // all ones where it borrowed
    for (int j = 0; j < 6; j++) {
      ins_rip(1, 0x8B, -1, m[j], mont_consts + 8 * j); // mov m_j, [q_j]
      alu_rr(ALU_AND, m[j], RBX);
    }
    for (int j = 0; j < 6; j++) alu_rr(j ? ALU_ADC : ALU_ADD, t[j], m[j]);
    for (int j = 0; j < 6; j++) mov_mr(RDI, 8 * j, t[j]);
  }
  for (int i = 4; i >= 0; i--) pop_r(saved[i]);
  b1(0xC3);
}
static void gen_mont381(void) {
  int inv = mont_consts + 48;
  place(mont_label);
  static const int saved[6] = {RBX, RBP, R12, R13, R14, R15};
  for (int i = 0; i < 6; i++) push_r(saved[i]);
  mov_rr(RCX, RDX); // b
  b1(0x8B), b1(0x04), b1(0x25), buf_u32(&code, (u32)MONT_FEATURES); // mov eax, [features]
  test_rr(RAX, RAX);
  int known = jcc8(CC_NE);
  push_r(RCX);
  mov_ri(RAX, 0);
  b1(0x0F), b1(0xA2);                         // cpuid: leaf 0, eax = the highest basic leaf
  mov_ri(RBX, 0);
  alu_ri(ALU_CMP, RAX, 7);                    // (a leaf above it answers as the highest does)
  int no_leaf7 = jcc8(CC_B);
  mov_ri(RAX, 7);
  alu_rr(ALU_XOR, RCX, RCX);
  b1(0x0F), b1(0xA2);                         // cpuid: leaf 7, ebx
  patch8(no_leaf7);
  b1(0x81), b1(0xE3), buf_u32(&code, 0x80100); // and ebx, BMI2 | ADX
  b1(0x81), b1(0xFB), buf_u32(&code, 0x80100); // cmp ebx, BMI2 | ADX
  mov_ri(RAX, 1);
  int one = jcc8(CC_NE);
  mov_ri(RAX, 2);
  patch8(one);
  b1(0x89), b1(0x04), b1(0x25), buf_u32(&code, (u32)MONT_FEATURES); // mov [features], eax
  pop_r(RCX);
  patch8(known);
  alu_ri(ALU_CMP, RAX, 2);
  int adx = new_label();
  jcc(CC_E, adx);

  // ---- mul / adc: t in r8-r13, the a-chain's carry in r14, the m-chain's in r15, b_i in rbx, m in rbp
  {
    static const int t[6] = {R8, R9, R10, R11, R12, R13};
    for (int i = 0; i < 6; i++) {
      mov_rm(RBX, RCX, 8 * i);
      for (int j = 0; j < 6; j++) {
        mov_rm(RAX, RSI, 8 * j);
        ins_rr(1, 0xF7, -1, 4, RBX); // mul rbx
        if (j > 0) alu_rr(ALU_ADD, RAX, R14), alu_ri(ALU_ADC, RDX, 0);
        if (i > 0) alu_rr(ALU_ADD, t[j], RAX), alu_ri(ALU_ADC, RDX, 0);
        else mov_rr(t[j], RAX);
        mov_rr(R14, RDX);
      }
      mov_rr(RBP, t[0]);
      ins_rip(1, 0x0F, 0xAF, RBP, inv); // imul rbp, [inv]
      for (int j = 0; j < 6; j++) {
        mov_rr(RAX, RBP);
        ins_rip(1, 0xF7, -1, 4, mont_consts + 8 * j); // mul qword [q_j]
        if (j > 0) alu_rr(ALU_ADD, RAX, R15), alu_ri(ALU_ADC, RDX, 0);
        alu_rr(ALU_ADD, RAX, t[j]), alu_ri(ALU_ADC, RDX, 0);
        if (j > 0) mov_rr(t[j - 1], RAX);
        mov_rr(R15, RDX);
      }
      mov_rr(t[5], R14);
      alu_rr(ALU_ADD, t[5], R15);
    }
    mont_final(t);
  }
  int done = new_label();
  jmp(done);

  // ---- mulx / adcx / adox: round i's words t_j in r8 + (i + j) mod 7
  place(adx);
  {
    static const int r[7] = {R8, R9, R10, R11, R12, R13, R14};
    for (int k = 0; k < 6; k++) ins_rr(0, 0x31, -1, r[k], r[k]); // xor r32, r32
    for (int i = 0; i < 6; i++) {
      int t[7];
      for (int j = 0; j < 7; j++) t[j] = r[(i + j) % 7];
      mov_rm(RDX, RCX, 8 * i);
      ins_rr(0, 0x31, -1, t[6], t[6]); // t6 = 0, CF = OF = 0
      for (int j = 0; j < 6; j++) {
        mulx(RBX, RAX, RSI, 8 * j);
        adcx(t[j], RAX);
        adox(t[j + 1], RBX);
      }
      mov_ri(RAX, 0);
      adcx(t[6], RAX);
      mov_rr(RDX, t[0]);
      ins_rip(1, 0x0F, 0xAF, RDX, inv); // imul rdx, [inv]: m
      alu_rr(ALU_XOR, RAX, RAX);        // CF = OF = 0
      for (int j = 0; j < 6; j++) {
        mulx(RBX, RAX, -1, mont_consts + 8 * j);
        adcx(t[j], RAX);
        adox(t[j + 1], RBX);
      }
      mov_ri(RAX, 0);
      adcx(t[6], RAX); // (the carries out of the seventh word are dropped, as the Lean drops them)
    }
    int t[6];
    for (int j = 0; j < 6; j++) t[j] = r[(6 + j) % 7];
    mont_final(t);
  }
  place(done);
  for (int i = 5; i >= 0; i--) pop_r(saved[i]);
  b1(0xC3);
}

// ---------------------------------------------------------- AVX-512 kernels (Fast.blake2b8)
// EVEX.512 with any of zmm0-31 as reg, vvvv and a register rm; a memory rm is [base + disp32]
// (EV_BASE(r): rax, rcx, rdx, rbx, rsi or rdi) or [rip + to the code offset `disp`] (EV_RIP, nothing after
// the displacement). The displacement is always 32 bits, which EVEX never scales (only disp8 is), so no
// operand size enters into it. `bcst`: the memory operand is one qword broadcast to the eight lanes.
#define EV_BASE(r) (-(r) - 1)
enum { EV_RAX = EV_BASE(0), EV_RIP = -100 };
static void evex(int mm, int pp, int w, int opc, int reg, int vvvv, int rm, int disp, bool bcst) {
  int x = rm >= 0 ? rm >> 4 & 1 : 0, b = rm >= 0 ? rm >> 3 & 1 : 0;
  if (rm < 0 && rm != EV_RIP && ((-rm - 1) > 7 || (-rm - 1) == 4 || (-rm - 1) == 5)) fatal("internal: EVEX memory base");
  b1(0x62);
  b1((~reg >> 3 & 1) << 7 | !x << 6 | !b << 5 | (~reg >> 4 & 1) << 4 | mm); // R X B R' 0 0 m m
  b1(w << 7 | (~vvvv & 15) << 3 | 4 | pp);                                   // W vvvv 1 pp
  b1(0x40 | (bcst ? 0x10 : 0) | (~vvvv >> 4 & 1) << 3);                       // z L'L=10 b V' aaa=0
  b1(opc);
  if (rm >= 0) b1(0xC0 | (reg & 7) << 3 | (rm & 7));
  else if (rm != EV_RIP) b1(0x80 | (reg & 7) << 3 | (-rm - 1)), buf_u32(&code, (u32)disp); // (not rsp, rbp: no SIB)
  else b1(0x05 | (reg & 7) << 3), buf_u32(&code, (u32)(disp - ((int)code.len + 4)));
}
#define SLOT(s) (24 + 64 * (s))
static void vload(int z, int disp) { evex(1, 2, 1, 0x6F, z, 0, EV_RAX, disp, false); }  // vmovdqu64 z, [rax+d]
static void vstore(int disp, int z) { evex(1, 2, 1, 0x7F, z, 0, EV_RAX, disp, false); } // vmovdqu64 [rax+d], z
static void vpaddq(int d, int a, int b) { evex(1, 1, 1, 0xD4, d, a, b, 0, false); }
static void vpxorq(int d, int a, int b) { evex(1, 1, 1, 0xEF, d, a, b, 0, false); }
static void vprorq(int d, int a, int n) { evex(1, 1, 1, 0x72, 0, d, a, 0, false), b1(n); } // /0, vvvv = d
static void vpunpcklqdq(int d, int a, int b) { evex(1, 1, 1, 0x6C, d, a, b, 0, false); }
static void vpunpckhqdq(int d, int a, int b) { evex(1, 1, 1, 0x6D, d, a, b, 0, false); }
static void vshufi64x2(int d, int a, int b, int sel) { evex(3, 1, 1, 0x43, d, a, b, 0, false), b1(sel); }
static void vbroadcastq_at(int z, int at) { evex(2, 1, 1, 0x59, z, 0, EV_RIP, at, false); } // vpbroadcastq z, [rip+]

// rows in zmm r[0..7] (8 qwords each) -> columns in zmm c[0..7]; t[0..7] are scratch, and r is too
static void transpose8(const int *r, const int *t, const int *c) {
  for (int i = 0; i < 4; i++) {
    vpunpcklqdq(t[2 * i], r[2 * i], r[2 * i + 1]); // [r0[0] r1[0] r0[2] r1[2] ...]
    vpunpckhqdq(t[2 * i + 1], r[2 * i], r[2 * i + 1]);
  }
  // u0 = [01 x 0,4 | 23 x 0,4], u1 = [.. 2,6], u2 = [.. 1,5], u3 = [.. 3,7]; u4-u7 the same for rows 4-7
  vshufi64x2(r[0], t[0], t[2], 0x88), vshufi64x2(r[1], t[0], t[2], 0xDD);
  vshufi64x2(r[2], t[1], t[3], 0x88), vshufi64x2(r[3], t[1], t[3], 0xDD);
  vshufi64x2(r[4], t[4], t[6], 0x88), vshufi64x2(r[5], t[4], t[6], 0xDD);
  vshufi64x2(r[6], t[5], t[7], 0x88), vshufi64x2(r[7], t[5], t[7], 0xDD);
  vshufi64x2(c[0], r[0], r[4], 0x88), vshufi64x2(c[4], r[0], r[4], 0xDD);
  vshufi64x2(c[2], r[1], r[5], 0x88), vshufi64x2(c[6], r[1], r[5], 0xDD);
  vshufi64x2(c[1], r[2], r[6], 0x88), vshufi64x2(c[5], r[2], r[6], 0xDD);
  vshufi64x2(c[3], r[3], r[7], 0x88), vshufi64x2(c[7], r[3], r[7], 0xDD);
}

// Fast.fpMul8 (lib/Fast.lean, Ref.fpMul8): eight Montgomery products modulo BLS12-381's p in 52-bit digits,
// one per lane. rdi, rsi, rdx = the first register of d, a and b; rax is left alone. a's digits in zmm0-7;
// the accumulators t0-t8 in zmm8-16, renamed each round (round i's t_j is zmm 8 + (i + j) mod 9, so the
// dropped t0, zeroed, is the next round's t8); m in zmm17, carries in zmm18. b's digits are memory
// operands, p's digits and -p^-1 mod 2^52 broadcast from the routine's constants.
static int fpmul8_label;
static void vpmadd52(bool hi, int d, int a, int rm, int disp, bool bcst) { evex(2, 1, 1, hi ? 0xB5 : 0xB4, d, a, rm, disp, bcst); }
static void gen_fpmul8(void) {
  static const u64 p52[8] = {0xEFFFFFFFFAAABull, 0xFEB153FFFFB9Full, 0x6B0F6241EABFFull, 0x12BF6730D2A0Full,
                             0x764774B84F385ull, 0x1BA7B6434BACDull, 0x1EA397FE69A4Bull, 0x1A011ull};
  int consts = (int)code.len;
  for (int j = 0; j < 8; j++) buf_u64(&code, p52[j]);
  buf_u64(&code, 0x3FFFCFFFCFFFDull); // -p^-1 mod 2^52
  buf_u64(&code, 0xFFFFFFFFFFFFFull); // 2^52 - 1
  int kinv = consts + 64, mask = consts + 72;
  enum { M = 17, C = 18, BW = 19, S = 28 };
  place(fpmul8_label);
  for (int j = 0; j < 8; j++) evex(1, 2, 1, 0x6F, j, 0, EV_BASE(RSI), 64 * j, false); // vmovdqu64 zmm j, [rsi+64j]
  for (int k = 0; k < 9; k++) vpxorq(8 + k, 8 + k, 8 + k);
  for (int i = 0; i < 8; i++) {
    int t[9];
    for (int j = 0; j < 9; j++) t[j] = 8 + (i + j) % 9;
    for (int j = 0; j < 8; j++) vpmadd52(false, t[j], j, EV_BASE(RDX), 64 * i, false);
    for (int j = 0; j < 8; j++) vpmadd52(true, t[j + 1], j, EV_BASE(RDX), 64 * i, false);
    vpxorq(M, M, M);
    vpmadd52(false, M, t[0], EV_RIP, kinv, true); // m = t0 * -p^-1 mod 2^52
    for (int j = 0; j < 8; j++) vpmadd52(false, t[j], M, EV_RIP, consts + 8 * j, true);
    for (int j = 0; j < 8; j++) vpmadd52(true, t[j + 1], M, EV_RIP, consts + 8 * j, true);
    evex(1, 1, 1, 0x73, 2, C, t[0], 0, false), b1(52); // vpsrlq C, t0, 52  (/2, vvvv = C)
    vpaddq(t[1], t[1], C);
    vpxorq(t[0], t[0], t[0]);
  }
  int u[8];
  for (int j = 0; j < 8; j++) u[j] = 8 + (8 + j) % 9;
  for (int j = 0; j < 7; j++) {
    evex(1, 1, 1, 0x73, 2, C, u[j], 0, false), b1(52);  // vpsrlq C, u_j, 52
    vpaddq(u[j + 1], u[j + 1], C);
    evex(1, 1, 1, 0xDB, u[j], u[j], EV_RIP, mask, true); // vpandq u_j, u_j, [mask]{1to8}
  }
  // d = u - p digit by digit (the borrow in BW, 0 or 1), the top digit not cut; S = all ones where it borrowed
  vpxorq(BW, BW, BW);
  for (int j = 0; j < 8; j++) {
    int dj = 20 + j;
    evex(1, 1, 1, 0xFB, dj, u[j], EV_RIP, consts + 8 * j, true); // vpsubq d_j, u_j, [p_j]{1to8}
    evex(1, 1, 1, 0xFB, dj, dj, BW, 0, false);                   // vpsubq d_j, d_j, BW
    evex(1, 1, 1, 0x73, 2, BW, dj, 0, false), b1(63);            // vpsrlq BW, d_j, 63
    if (j < 7) evex(1, 1, 1, 0xDB, dj, dj, EV_RIP, mask, true);  // vpandq d_j, d_j, [mask]{1to8}
  }
  evex(1, 1, 1, 0x72, 4, S, 27, 0, false), b1(63); // vpsraq S, d_7, 63  (/4)
  for (int j = 0; j < 8; j++) {
    evex(3, 1, 1, 0x25, u[j], 20 + j, S, 0, false), b1(0xE4);   // vpternlogq u_j, d_j, S: S ? u_j : d_j
    evex(1, 2, 1, 0x7F, u[j], 0, EV_BASE(RDI), 64 * j, false); // vmovdqu64 [rdi+64j], u_j
  }
  b1(0xC5), b1(0xF8), b1(0x77); // vzeroupper
  b1(0xC3);
}

// Fast.blake2b8 (lib/Fast.lean, Ref.blake2b8): rax = the byte array, left as it was; registers 0-25 of it
// as there. The message words m0-m15 of the eight lanes go to zmm16-31, the working words v0-v15 live in
// zmm0-15 for all twelve rounds.
static int blake_label;
static void gen_blake2b8(void) {
  static const u64 iv[8] = {0x6A09E667F3BCC908ull, 0xBB67AE8584CAA73Bull, 0x3C6EF372FE94F82Bull, 0xA54FF53A5F1D36F1ull,
                            0x510E527FADE682D1ull, 0x9B05688C2B3E6C1Full, 0x1F83D9ABFB41BD6Bull, 0x5BE0CD19137E2179ull};
  static const u8 sigma[10][16] = {
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
      {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
      {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
      {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
      {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};
  static const int ga[8] = {0, 1, 2, 3, 0, 1, 2, 3}, gb[8] = {4, 5, 6, 7, 5, 6, 7, 4};
  static const int gc[8] = {8, 9, 10, 11, 10, 11, 8, 9}, gd[8] = {12, 13, 14, 15, 15, 12, 13, 14};
  int consts = (int)code.len;
  for (int i = 0; i < 8; i++) buf_u64(&code, iv[i]);
  place(blake_label);
  // the blocks: half h of lane e's block (words 8h..8h+7) is at byte 512 + 128e + 64h
  for (int h = 0; h < 2; h++) {
    int r[8], t[8], c[8];
    for (int i = 0; i < 8; i++) r[i] = i, t[i] = 8 + i, c[i] = 16 + 8 * h + i;
    for (int e = 0; e < 8; e++) vload(r[e], SLOT(8) + 128 * e + 64 * h);
    transpose8(r, t, c);
  }
  for (int k = 0; k < 8; k++) vload(k, SLOT(k));
  for (int k = 0; k < 8; k++) vbroadcastq_at(8 + k, consts + 8 * k);
  evex(1, 1, 1, 0xEF, 12, 12, EV_RAX, SLOT(24), false); // v12 ^= t
  evex(1, 1, 1, 0xEF, 14, 14, EV_RAX, SLOT(25), false); // v14 ^= f
  for (int r = 0; r < 12; r++) {
    const u8 *s = sigma[r % 10];
    for (int g = 0; g < 8; g++) {
      int a = ga[g], b = gb[g], c = gc[g], d = gd[g];
      vpaddq(a, a, b), vpaddq(a, a, 16 + s[2 * g]);
      vpxorq(d, d, a), vprorq(d, d, 32);
      vpaddq(c, c, d);
      vpxorq(b, b, c), vprorq(b, b, 24);
      vpaddq(a, a, b), vpaddq(a, a, 16 + s[2 * g + 1]);
      vpxorq(d, d, a), vprorq(d, d, 16);
      vpaddq(c, c, d);
      vpxorq(b, b, c), vprorq(b, b, 63);
    }
  }
  for (int k = 0; k < 8; k++) {
    vpxorq(k, k, 8 + k);
    evex(1, 1, 1, 0xEF, k, k, EV_RAX, SLOT(k), false); // ^= h_k
    vstore(SLOT(k), k);
  }
  b1(0xC5), b1(0xF8), b1(0x77); // vzeroupper
  b1(0xC3);
}

// ---------------------------------------------------------- macOS: libSystem
// On x86_64-macos the few C functions the system layer uses are GOT slots at the start of the data, one
// per function, bound by dyld (see obj_x64_macho.c).
#define MACHO_GOT_SLOTS 256
static const char *imports[MACHO_GOT_SLOTS];
static int nimports;
static u64 got_slot(const char *sym) {
  sym = intern(sym);
  int i = 0;
  while (i < nimports && imports[i] != sym) i++;
  if (i == nimports) {
    if (nimports == MACHO_GOT_SLOTS) fatal("too many imported C functions");
    imports[nimports++] = sym;
  }
  return DATA_BASE + 8 * (u64)i;
}
// call [slot] with the System V stack: rsp 16-byte aligned at the call, given back as it was afterwards.
// libSystem keeps rbx, rbp and r12-r15, as leanc's own functions expect of a call.
static void call_c(const char *sym) {
  mov_rr(RAX, RSP);
  alu_ri(ALU_AND, RSP, -16);
  push_r(RAX), push_r(RAX);
  alu_rr(ALU_XOR, RAX, RAX); // al: no vector registers hold arguments (for the variadic ones)
  b1(0xFF), b1(0x14), b1(0x25), buf_u32(&code, (u32)got_slot(sym)); // call [abs32]
  mov_rm(RSP, RSP, 0);
}
// "leanc_c_NAME" or "leanc_cvN_NAME" (variadic after N named arguments: on x86-64 they go the same way):
// the arguments, at [rsp + 8i], into rdi rsi rdx rcx r8 r9.
static void gen_ccall(const char *ext, int n) {
  static const int cregs[] = {RDI, RSI, RDX, RCX, R8, R9};
  if (target != TARGET_X86_64_MACOS) fatal("C functions can only be called on macOS (%s)", ext);
  if (n > 6) fatal("%s: more than six arguments", ext);
  const char *name = str_starts(ext, "leanc_cv") ? ext + 10 : ext + 8;
  for (int i = 0; i < n; i++) mov_rm(cregs[i], RSP, 8 * i);
  call_c(fmt("_%s", name));
  if (n) alu_ri(ALU_ADD, RSP, 8 * n);
}

static void gen_intrin(Expr *e) {
  static const int sysregs[] = {RAX, RDI, RSI, RDX, R10, R8, R9};
  int which = (int)e->num2, n = e->nargs;
  char modes[16];
  bool temps[16];
  op_modes(e, modes);
  if (which == IN_PTR) {
    // The address of a heap object. Only meaningful while the caller keeps
    // the object alive in a variable, which is how rt/ and lib/Sys use it.
    Expr *a = e->args[0];
    if (!expr_is_path(a)) fatal("line %d: leanc_ptr needs a variable (the object must outlive the pointer)", e->line);
    gen_path(a, RAX);
    return;
  }
  if (which == IN_OFPTR || which == IN_DROPPED) {
    gen(e->args[0]);
    return;
  }
  gen_operands(e->args, n, modes, temps);
  switch (which) {
  case IN_SYSCALL:
    if (target == TARGET_X86_64_MACOS) { // the system layer, in Lean (rt/DarwinX64.lean), takes the call as it is
      call(rt_label("DarwinX64.syscall"));
      alu_ri(ALU_ADD, RSP, 8 * n);
      return;
    }
    for (int i = 0; i < 7; i++) pop_r(sysregs[i]);
    b1(0x0F), b1(0x05);
    return;
  case IN_LOAD8: pop_r(RCX); ins_mem(0, 0x0F, 0xB6, RAX, RCX, 0); return;
  case IN_LOAD16: pop_r(RCX); ins_mem(0, 0x0F, 0xB7, RAX, RCX, 0); return;
  case IN_LOAD32: case IN_LOADACQ32: pop_r(RCX); ins_mem(0, 0x8B, -1, RAX, RCX, 0); return;
  case IN_LOAD64: case IN_LOADACQ64: pop_r(RCX); mov_rm(RAX, RCX, 0); return; // TSO: every load acquires
  case IN_STORE8: pop_r(RCX); pop_r(RAX); ins_mem(0, 0x88, -1, RAX, RCX, 0); return;
  case IN_STORE16: pop_r(RCX); pop_r(RAX); b1(0x66); ins_mem(0, 0x89, -1, RAX, RCX, 0); return;
  case IN_STORE32: case IN_STOREREL32: pop_r(RCX); pop_r(RAX); ins_mem(0, 0x89, -1, RAX, RCX, 0); return;
  case IN_STORE64: case IN_STOREREL64: pop_r(RCX); pop_r(RAX); mov_mr(RCX, 0, RAX); return; // and every store releases
  case IN_COPY: // dst src n
    pop_r(RDI), pop_r(RSI), pop_r(RCX);
    b1(0xF3), b1(0xA4);
    return;
  case IN_FILL: // dst byte n
    pop_r(RDI), pop_r(RAX), pop_r(RCX);
    b1(0xF3), b1(0xAA);
    return;
  case IN_MEMEQ: { // a b n -> Bool
    // Eight bytes at a time while eight are left, then `repe cmpsb` for the rest (which alone takes
    // a couple of cycles over every byte).
    pop_r(RSI), pop_r(RDI), pop_r(RCX);
    int top = (int)code.len;
    alu_ri(ALU_CMP, RCX, 8);
    int tail = jcc8(CC_B);
    mov_rm(RAX, RSI, 0);
    ins_mem(1, 0x3B, -1, RAX, RDI, 0); // cmp rax, [rdi]
    int differ = jcc8(CC_NE);
    alu_ri(ALU_ADD, RSI, 8);
    alu_ri(ALU_ADD, RDI, 8);
    alu_ri(ALU_SUB, RCX, 8);
    b1(0xEB), b1((u8)(top - ((int)code.len + 1)));
    patch8(tail);
    alu_rr(ALU_CMP, RAX, RAX); // ZF = 1 so that nothing left compares equal
    b1(0xF3), b1(0xA6);
    patch8(differ);
    setcc_movzx(CC_E);
    return;
  }
  case IN_CAS32: // addr expected new -> previous value
    pop_r(RDI), pop_r(RAX), pop_r(RSI);
    b1(0xF0);
    ins_mem(0, 0x0F, 0xB1, RSI, RDI, 0);
    truncate(RAX, 32);
    return;
  case IN_CAS64:
    pop_r(RDI), pop_r(RAX), pop_r(RSI);
    b1(0xF0);
    ins_mem(1, 0x0F, 0xB1, RSI, RDI, 0);
    return;
  case IN_XADD64: // addr delta -> previous value
    pop_r(RDI), pop_r(RAX);
    b1(0xF0);
    ins_mem(1, 0x0F, 0xC1, RAX, RDI, 0);
    return;
  case IN_XCHG32: // addr value -> previous value
    pop_r(RDI), pop_r(RAX);
    ins_mem(0, 0x87, -1, RAX, RDI, 0);
    truncate(RAX, 32);
    return;
  case IN_PAUSE: b1(0xF3), b1(0x90); return;
  case IN_MOVE: // dst src n
    pop_r(RDI), pop_r(RSI), pop_r(RCX);
    buf_put(&code, code_move, sizeof code_move);
    return;
  case IN_ZERORUN: // address, how many bytes -> how many of them, from the first on, are zero
    pop_r(RSI), pop_r(RCX);
    buf_put(&code, code_zerorun, sizeof code_zerorun);
    return;
  case IN_PLAINRUN:
    pop_r(RSI), pop_r(RCX);
    buf_put(&code, code_plainrun, sizeof code_plainrun);
    return;
  case IN_SHA256: // state, data, blocks
    pop_r(RDI), pop_r(RSI), pop_r(RCX);
    gen_sha256();
    return;
  case IN_CALL: // address, then what it finds in rdi, rsi, rdx; it must keep rbx, rbp and r12-r15
    pop_r(RAX), pop_r(RDI), pop_r(RSI), pop_r(RDX);
    b1(0xFF), b1(0xD0);
    return;
  case IN_CCALL:
    gen_ccall(e->fn->ext, n);
    return;
  case IN_RDTSC:
    b1(0x0F), b1(0x31);
    shift_ri(1, 4, RDX, 32);
    alu_rr(ALU_OR, RAX, RDX);
    return;
  }
  fatal("internal: unknown intrinsic %d", which);
}

static void gen_op(Expr *e) {
  int op = (int)e->num, n = e->nargs;
  Type *t = ty_strip(e->type);
  char modes[64];
  bool temps[64];
  switch (op) {
  case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD: case OP_AND: case OP_OR: case OP_XOR:
  case OP_SHL: case OP_SHR:
    gen_arith(e);
    return;
  case OP_NOT:
    gen(e->args[0]);
    ins_rr(1, 0xF7, -1, 2, RAX);
    truncate(RAX, ty_bits(t));
    return;
  case OP_EQ: case OP_NE: case OP_LT: case OP_LE: case OP_GT: case OP_GE:
    gen_cmp_flags(e);
    setcc_movzx(cmp_cc(op));
    return;
  case OP_LNOT:
    gen(e->args[0]);
    alu_ri(ALU_XOR, RAX, 1);
    return;
  case OP_CONV: {
    gen(e->args[0]);
    int from = ty_bits(e->args[0]->type), to = ty_bits(t);
    if (to < from) truncate(RAX, to);
    return;
  }
  case OP_CAST:
    gen(e->args[0]);
    return;
  case OP_ARR_GET: case OP_BA_GET: {
    bool temp = gen_borrow_with_index(e->args[0], e->args[1]);
    alu_rm(ALU_CMP, RAX, RCX, 8);
    panic_if(CC_AE, PANIC_BOUNDS, e->line);
    if (op == OP_BA_GET) {
      ins_idx(0, 0x0F, 0xB6, RAX, RCX, RAX, 0, 24);
    } else {
      ins_idx(1, 0x8B, -1, RAX, RCX, RAX, 3, 24);
      if (ty_is_ptr(t)) inc_mem(RAX);
    }
    if (temp) release(RCX, e->args[0]->type, true);
    return;
  }
  case OP_ARR_SIZE: case OP_BA_SIZE: case OP_TAG: {
    bool temp = gen_borrow_with_index(e->args[0], NULL);
    mov_rm(RAX, RCX, 8);
    if (temp) release(RCX, e->args[0]->type, true);
    return;
  }
  case OP_OPT_GET: {
    bool temp = gen_borrow_with_index(e->args[0], NULL);
    cmp_mem_imm8(RCX, 8, 0);
    panic_if(CC_E, PANIC_OPTION, e->line);
    mov_rm(RAX, RCX, 16);
    if (ty_is_ptr(t)) inc_mem(RAX);
    if (temp) release(RCX, e->args[0]->type, true);
    return;
  }
  case OP_ARR_SET: case OP_BA_SET: {
    bool ba = op == OP_BA_SET;
    Type *et = ba ? ty_u8 : t->elem;
    op_modes(e, modes);
    gen_operands(e->args, 3, modes, temps); // [rsp] arr, [rsp+8] index, [rsp+16] value
    mov_rm(RAX, RSP, 0);
    cmp_mem_imm8(RAX, 0, 1);
    int fast = jcc8(CC_E);
    if (!ba) push_imm(ty_is_ptr(et));
    push_r(RAX);
    call(rt_label(ba ? "Rt.baUnique" : "Rt.arrUnique"));
    alu_ri(ALU_ADD, RSP, ba ? 8 : 16);
    patch8(fast);
    mov_rm(RDX, RSP, 8);
    alu_rm(ALU_CMP, RDX, RAX, 8);
    panic_if(CC_AE, PANIC_BOUNDS, e->line);
    mov_rm(RCX, RSP, 16);
    if (ba) {
      ins_idx(0, 0x88, -1, RCX, RAX, RDX, 0, 24);
    } else {
      if (ty_is_ptr(et)) ins_idx(1, 0x8B, -1, RSI, RAX, RDX, 3, 24);
      ins_idx(1, 0x89, -1, RCX, RAX, RDX, 3, 24);
    }
    alu_ri(ALU_ADD, RSP, 24);
    if (!ba && ty_is_ptr(et)) release(RSI, et, true);
    return;
  }
  case OP_ARR_PUSH: case OP_BA_PUSH: {
    bool ba = op == OP_BA_PUSH;
    Type *et = ba ? ty_u8 : t->elem;
    op_modes(e, modes);
    // reserve a third slot for the "elements are pointers" flag of the slow path
    alu_ri(ALU_SUB, RSP, 8);
    gen_operands(e->args, 2, modes, temps); // [rsp] arr, [rsp+8] value
    store_imm(RSP, 16, ty_is_ptr(et));
    mov_rm(RAX, RSP, 0);
    cmp_mem_imm8(RAX, 0, 1);
    int slow1 = jcc8(CC_NE);
    mov_rm(RDX, RAX, 8);
    alu_rm(ALU_CMP, RDX, RAX, 16);
    int slow2 = jcc8(CC_AE);
    mov_rm(RCX, RSP, 8);
    if (ba) ins_idx(0, 0x88, -1, RCX, RAX, RDX, 0, 24);
    else ins_idx(1, 0x89, -1, RCX, RAX, RDX, 3, 24);
    alu_ri(ALU_ADD, RDX, 1);
    mov_mr(RAX, 8, RDX);
    int done = jmp8();
    patch8(slow1);
    patch8(slow2);
    call(rt_label(ba ? "Rt.baPush" : "Rt.arrPush"));
    patch8(done);
    alu_ri(ALU_ADD, RSP, 24);
    return;
  }
  case OP_ARR_POP: {
    Type *et = t->elem;
    gen(e->args[0]);
    cmp_mem_imm8(RAX, 0, 1);
    int fast = jcc8(CC_E);
    push_imm(ty_is_ptr(et));
    push_r(RAX);
    call(rt_label("Rt.arrUnique"));
    alu_ri(ALU_ADD, RSP, 16);
    patch8(fast);
    mov_rm(RDX, RAX, 8);
    test_rr(RDX, RDX);
    int empty = jcc8(CC_E);
    alu_ri(ALU_SUB, RDX, 1);
    mov_mr(RAX, 8, RDX);
    if (ty_is_ptr(et)) {
      ins_idx(1, 0x8B, -1, RSI, RAX, RDX, 3, 24);
      release(RSI, et, true);
    }
    patch8(empty);
    return;
  }
  case OP_ARR_REPLICATE: {
    Type *et = t->elem;
    op_modes(e, modes);
    alu_ri(ALU_SUB, RSP, 8);
    gen_operands(e->args, 2, modes, temps);
    store_imm(RSP, 16, ty_is_ptr(et));
    call(rt_label("Rt.arrReplicate"));
    release_temps(e->args, 2, temps);
    alu_ri(ALU_ADD, RSP, 24);
    return;
  }
  case OP_ARR_EMPTY:
    gen(e->args[0]);
    push_r(RAX);
    call(rt_label("Rt.arrNew"));
    pop_r(RCX);
    return;
  case OP_PANIC:
    gen(e->args[0]);
    push_imm((u32)e->line);
    push_r(RAX);
    call(fn_label(e->fn));
    return;
  case OP_BA_LE: {
    // rcx = the array, rax = the index; in range: one load. Otherwise the runtime reads what bytes there are.
    int w = (int)e->num2;
    bool temp = gen_borrow_with_index(e->args[0], e->args[1]);
    mov_rm(RDX, RCX, 8);
    alu_ri(ALU_SUB, RDX, w);
    int slow1 = jcc8(CC_B);
    alu_rr(ALU_CMP, RAX, RDX);
    int slow2 = jcc8(CC_A);
    if (w == 8) ins_idx(1, 0x8B, -1, RAX, RCX, RAX, 0, 24);
    else if (w == 4) ins_idx(0, 0x8B, -1, RAX, RCX, RAX, 0, 24);
    else ins_idx(0, 0x0F, 0xB7, RAX, RCX, RAX, 0, 24);
    int done = jmp8();
    patch8(slow1);
    patch8(slow2);
    push_r(RCX);
    push_imm((u32)w);
    push_r(RAX);
    push_r(RCX);
    call(rt_label("Rt.baLe"));
    alu_ri(ALU_ADD, RSP, 24);
    pop_r(RCX);
    patch8(done);
    if (temp) release(RCX, e->args[0]->type, true);
    return;
  }
  case OP_BA_PUTLE: {
    int w = (int)e->num2;
    op_modes(e, modes);
    gen_operands(e->args, 3, modes, temps); // [rsp] array, [rsp+8] index, [rsp+16] value
    mov_rm(RAX, RSP, 0);
    cmp_mem_imm8(RAX, 0, 1);
    int fast = jcc8(CC_E);
    push_r(RAX);
    call(rt_label("Rt.baUnique"));
    alu_ri(ALU_ADD, RSP, 8);
    patch8(fast);
    mov_rm(RDX, RSP, 8);
    mov_rm(RSI, RAX, 8);
    alu_ri(ALU_SUB, RSI, w);
    panic_if(CC_B, PANIC_BOUNDS, e->line);
    alu_rr(ALU_CMP, RDX, RSI);
    panic_if(CC_A, PANIC_BOUNDS, e->line);
    mov_rm(RCX, RSP, 16);
    if (w == 2) b1(0x66);
    ins_idx(w == 8, 0x89, -1, RCX, RAX, RDX, 0, 24);
    alu_ri(ALU_ADD, RSP, 24);
    return;
  }
  case OP_HOT:
    gen(e->args[0]);
    return;
  case OP_MULHI:
    gen_two(e->args[0], e->args[1]);
    ins_rr(1, 0xF7, -1, 4, RCX); // mul rcx: rdx:rax = rax * rcx
    mov_rr(RAX, RDX);
    return;
  case OP_CPU: {
    // CPUID leaf 7 (ebx low, ecx high) with what this system cannot run cleared (tools/x86emu/cpubits.py):
    // * leaf 7 is 0 if leaf 0 says there is none: a leaf above the highest answers as the highest does;
    // * AVX2 (bit 5) needs the AVX state kept: leaf 1's OSXSAVE and XCR0 bits 1 and 2 (SDM 14.3); whether
    //   it is goes to VEX_STATE for the SHA routine. SHA (bit 29) needs no AVX: it is kept either way;
    // * AVX-512 F, DQ, IFMA, BW, VL (16, 17, 21, 30, 31) need the opmask and zmm state too (XCR0 & 0xE6);
    //   macOS gives a thread that state only when the thread first uses it, so there the system layer is
    //   asked (DarwinX64.avx512) when XCR0 has the AVX state and not the rest.
    push_r(RBX);
    mov_ri(RAX, 0);
    b1(0x0F), b1(0xA2);  // cpuid: leaf 0, eax = the highest basic leaf
    push_r(RAX);
    mov_ri(RAX, 1);
    b1(0x0F), b1(0xA2);  // leaf 1: ecx bit 27 = the system uses XSAVE
    mov_rr(RSI, RCX);
    pop_r(RAX);
    mov_ri(RBX, 0);
    mov_ri(RDI, 0);
    alu_ri(ALU_CMP, RAX, 7);
    int no_leaf7 = jcc8(CC_B);
    mov_ri(RAX, 7);
    mov_ri(RCX, 0);
    b1(0x0F), b1(0xA2);  // leaf 7: features in ebx and ecx
    mov_rr(RDI, RCX);
    patch8(no_leaf7);
    ins_rr(0, 0x0F, 0xBA, 4, RSI), b1(27); // bt esi, 27
    int no_xsave = jcc8(CC_AE);
    mov_ri(RCX, 0);
    b1(0x0F), b1(0x01), b1(0xD0); // xgetbv: which state the system saves
    mov_rr(RCX, RAX);
    alu_ri(ALU_AND, RAX, 6);
    alu_ri(ALU_CMP, RAX, 6);      // xmm and ymm
    int no_avx = jcc8(CC_NE);
    b1(0xC7), b1(0x04), b1(0x25), buf_u32(&code, (u32)VEX_STATE), buf_u32(&code, 1); // mov dword [VEX_STATE], 1
    alu_ri(ALU_AND, RCX, 0xE6);
    alu_ri(ALU_CMP, RCX, 0xE6);   // and the masks and both halves of zmm
    int saved = jcc8(CC_E), lazily = -1;
    if (target == TARGET_X86_64_MACOS) {
      push_r(RBX);
      push_r(RDI);
      call(rt_label("DarwinX64.avx512"));
      pop_r(RDI);
      pop_r(RBX);
      test_rr(RAX, RAX);
      lazily = jcc8(CC_NE);
    }
    mov_ri(RAX, 0x3FDCFFFF);      // no AVX-512: clear F, DQ, IFMA, BW, VL
    int done = jmp8();
    patch8(no_xsave);
    patch8(no_avx);
    b1(0xC7), b1(0x04), b1(0x25), buf_u32(&code, (u32)VEX_STATE), buf_u32(&code, 0); // mov dword [VEX_STATE], 0
    mov_ri(RAX, 0x3FDCFFDF);      // no AVX either: AVX-512 and AVX2
    patch8(done);
    alu_rr(ALU_AND, RBX, RAX);
    patch8(saved);
    if (lazily >= 0) patch8(lazily);
    shift_ri(1, 4, RDI, 32);
    ins_rr(0, 0x89, -1, RBX, RAX); // mov eax, ebx
    alu_rr(ALU_OR, RAX, RDI);
    pop_r(RBX);
    return;
  }
  case OP_VEC: {
    // d = a (op) b on 64-byte slots of the array, in place. EVEX.512 with zmm0 (and zmm1), [rax + disp32].
    int which = (int)e->num2;
    u64 slot[8] = {0}, top = 0;
    bool scalar = which == V_SET32; // the last argument is a number computed at run time
    for (int i = 1; i < n - (scalar ? 1 : 0); i++) {
      if (e->args[i]->kind != E_INT) fatal("line %d: the slots of a vector operation must be literal numbers", e->line);
      slot[i - 1] = e->args[i]->num;
    }
    // (the last argument of some is a count or a selector, not a slot)
    bool count = which == V_ROR32 || which == V_SRL64 || which == V_SLL64 || which == V_XORROR32 || which == V_SHUF128;
    int nslots = n - 1 - (count || scalar ? 1 : 0);
    for (int i = 0; i < nslots; i++)
      if (slot[i] > top) top = slot[i];
    if (which == V_BLAKE2B8) top = 25; // (registers 0-25, none named)
    if (which == V_FPMUL8) top += 7;    // (eight registers from each one named)
    if (top > 4096 || (count && slot[nslots] > 255)) fatal("line %d: vector operand out of range", e->line);
    if (scalar) {
      gen(e->args[2]);
      push_r(RAX);
    }
    gen(e->args[0]);
    cmp_mem_imm8(RAX, 0, 1);
    int fast = jcc8(CC_E);
    push_r(RAX);
    call(rt_label("Rt.baUnique"));
    alu_ri(ALU_ADD, RSP, 8);
    patch8(fast);
    if (scalar) pop_r(RCX);
    mov_rm(RDX, RAX, 8);
    alu_ri(ALU_CMP, RDX, (i64)(64 * (top + 1)));
    panic_if(CC_B, PANIC_BOUNDS, e->line);
    if (which == V_BLAKE2B8) { // a routine, on rax
      if (!blake_label) blake_label = new_label();
      call(blake_label);
      return;
    }
    if (which == V_FPMUL8) { // a routine, on the addresses of d, a and b
      ins_mem(1, 0x8D, -1, RDI, RAX, (i64)SLOT(slot[0])); // lea
      ins_mem(1, 0x8D, -1, RSI, RAX, (i64)SLOT(slot[1]));
      ins_mem(1, 0x8D, -1, RDX, RAX, (i64)SLOT(slot[2]));
      if (!fpmul8_label) fpmul8_label = new_label();
      call(fpmul8_label);
      return;
    }
#define EVEX(mm, p1, opc, modrm, s) (b1(0x62), b1(0xF0 | (mm)), b1(p1), b1(0x48), b1(opc), b1(modrm), buf_u32(&code, (u32)(24 + 64 * (s))))
#define VLOAD0(s) EVEX(1, 0xFE, 0x6F, 0x80, s) /* vmovdqu64 zmm0, [slot] */
#define VLOAD1(s) EVEX(1, 0xFE, 0x6F, 0x88, s) /* vmovdqu64 zmm1, [slot] */
#define VSTORE0(s) EVEX(1, 0xFE, 0x7F, 0x80, s) /* vmovdqu64 [slot], zmm0 */
    switch (which) {
    case V_ADD32: VLOAD0(slot[1]); EVEX(1, 0x7D, 0xFE, 0x80, slot[2]); break;  // vpaddd
    case V_XOR: VLOAD0(slot[1]); EVEX(1, 0x7D, 0xEF, 0x80, slot[2]); break;    // vpxord
    case V_AND: VLOAD0(slot[1]); EVEX(1, 0x7D, 0xDB, 0x80, slot[2]); break;    // vpandd
    case V_ADD16: VLOAD0(slot[1]); EVEX(1, 0x7D, 0xFD, 0x80, slot[2]); break;  // vpaddw
    case V_SUB16: VLOAD0(slot[1]); EVEX(1, 0x7D, 0xF9, 0x80, slot[2]); break;  // vpsubw
    case V_ADD64: VLOAD0(slot[1]); EVEX(1, 0xFD, 0xD4, 0x80, slot[2]); break;  // vpaddq
    case V_ROR32: EVEX(1, 0x7D, 0x72, 0x80, slot[1]); b1((int)slot[2]); break; // vprord zmm0, [a], n   (/0)
    case V_SRL64: EVEX(1, 0xFD, 0x73, 0x90, slot[1]); b1((int)slot[2]); break; // vpsrlq zmm0, [a], n   (/2)
    case V_SLL64: EVEX(1, 0xFD, 0x73, 0xB0, slot[1]); b1((int)slot[2]); break; // vpsllq zmm0, [a], n   (/6)
    case V_MADD52LO: case V_MADD52HI: // zmm0 = acc + the low (high) 52 bits of a * b, per 64-bit lane
      VLOAD0(slot[1]);
      VLOAD1(slot[2]);
      EVEX(2, 0xF5, which == V_MADD52LO ? 0xB4 : 0xB5, 0x80, slot[3]);
      break;
    case V_QUARTER32: {
      // a, b, c, d in zmm0-3; the eight steps between registers; the message words straight from memory
#define VLOADR(r, s) EVEX(1, 0xFE, 0x6F, 0x80 | ((r) << 3), s)
#define VSTORER(r, s) EVEX(1, 0xFE, 0x7F, 0x80 | ((r) << 3), s)
#define VRR(opc, d, s) (b1(0x62), b1(0xF1), b1(0x05 | ((~(d) & 15) << 3)), b1(0x48), b1(opc), b1(0xC0 | ((d) << 3) | (s)))
#define VADDM(d, s) (b1(0x62), b1(0xF1), b1(0x05 | ((~(d) & 15) << 3)), b1(0x48), b1(0xFE), b1(0x80 | ((d) << 3)), buf_u32(&code, (u32)(24 + 64 * (s))))
#define VROR(d, n) (b1(0x62), b1(0xF1), b1(0x05 | ((~(d) & 15) << 3)), b1(0x48), b1(0x72), b1(0xC0 | (d)), b1(n))
      for (int r = 0; r < 4; r++) VLOADR(r, slot[r]);
      VRR(0xFE, 0, 1), VADDM(0, slot[4]); // a += b + mx
      VRR(0xEF, 3, 0), VROR(3, 16);       // d = (d ^ a) >>> 16
      VRR(0xFE, 2, 3);                    // c += d
      VRR(0xEF, 1, 2), VROR(1, 12);       // b = (b ^ c) >>> 12
      VRR(0xFE, 0, 1), VADDM(0, slot[5]); // a += b + my
      VRR(0xEF, 3, 0), VROR(3, 8);
      VRR(0xFE, 2, 3);
      VRR(0xEF, 1, 2), VROR(1, 7);
      for (int r = 1; r < 4; r++) VSTORER(r, slot[r]);
#undef VLOADR
#undef VSTORER
#undef VRR
#undef VADDM
#undef VROR
      break; // (zmm0, a, is stored below like every operation's result)
    }
    case V_MOVE: VLOAD0(slot[1]); break;
    case V_SET32: b1(0x62), b1(0xF2), b1(0x7D), b1(0x48), b1(0x7C), b1(0xC1); break; // vpbroadcastd zmm0, ecx
    case V_ADD32X3:
      VLOAD0(slot[1]);
      EVEX(1, 0x7D, 0xFE, 0x80, slot[2]);
      EVEX(1, 0x7D, 0xFE, 0x80, slot[3]);
      break;
    case V_XORROR32:
      VLOAD0(slot[1]);
      EVEX(1, 0x7D, 0xEF, 0x80, slot[2]);
      b1(0x62), b1(0xF1), b1(0x7D), b1(0x48), b1(0x72), b1(0xC0), b1((int)slot[3]); // vprord zmm0, zmm0, n
      break;
    case V_UNPCKLDQ: VLOAD0(slot[1]); EVEX(1, 0x7D, 0x62, 0x80, slot[2]); break;
    case V_UNPCKHDQ: VLOAD0(slot[1]); EVEX(1, 0x7D, 0x6A, 0x80, slot[2]); break;
    case V_UNPCKLQDQ: VLOAD0(slot[1]); EVEX(1, 0xFD, 0x6C, 0x80, slot[2]); break;
    case V_UNPCKHQDQ: VLOAD0(slot[1]); EVEX(1, 0xFD, 0x6D, 0x80, slot[2]); break;
    case V_SHUF128: VLOAD0(slot[1]); EVEX(3, 0x7D, 0x43, 0x80, slot[2]); b1((int)slot[3]); break; // vshufi32x4
    default: fatal("internal: vector operation %d", which);
    }
    VSTORE0(slot[0]);
#undef EVEX
#undef VLOAD0
#undef VLOAD1
#undef VSTORE0
    return;
  }
  case OP_MONT381:
    // a new Bls.Fp (one constructor, six words), then the routine on the words of a, b and the result
    if (e->num2 > 2) fatal("internal: field operation %d has no x86-64 routine", (int)e->num2);
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    gen_alloc_obj(6, 0);
    ins_mem(1, 0x8D, -1, RDI, RAX, 16); // lea rdi, [rax+16]
    mov_rm(RSI, RSP, 0);
    alu_ri(ALU_ADD, RSI, 16);
    mov_rm(RDX, RSP, 8);
    alu_ri(ALU_ADD, RDX, 16);
    push_r(RAX);
    {
      int *l = e->num2 == 1 ? &addmod_label : e->num2 == 2 ? &submod_label : &mont_label;
      if (!*l) *l = new_label();
      call(*l);
    }
    pop_r(RAX);
    release_temps(e->args, n, temps);
    alu_ri(ALU_ADD, RSP, 8 * n);
    return;
  case OP_RTCALL:
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    call(fn_label(e->fn));
    release_temps(e->args, n, temps);
    if (n) alu_ri(ALU_ADD, RSP, 8 * n);
    return;
  case OP_INTRIN:
    gen_intrin(e);
    return;
  }
  fatal("internal: gen_op %d", op);
}

// ---- pattern matching
static void pat_load(Var *root, int *path, int depth, int reg) {
  load_var(reg, root);
  for (int i = 0; i < depth; i++) mov_rm(reg, reg, 16 + 8 * path[i]);
}

static void pat_test(Pat *p, Var *root, int *path, int depth, int fail) {
  if (p->kind == P_INT) {
    pat_load(root, path, depth, RAX);
    if (p->num <= 0x7fffffff) {
      alu_ri(ALU_CMP, RAX, (i64)p->num);
    } else {
      mov_ri(RCX, p->num);
      alu_rr(ALU_CMP, RAX, RCX);
    }
    jcc(CC_NE, fail);
  } else if (p->kind == P_CTOR) {
    if (ty_nctors(p->type) > 1) {
      pat_load(root, path, depth, RAX);
      if (p->num < 128) {
        cmp_mem_imm8(RAX, 8, (int)p->num);
      } else {
        mov_rm(RCX, RAX, 8);
        alu_ri(ALU_CMP, RCX, (i64)p->num);
      }
      jcc(CC_NE, fail);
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
    pat_load(root, path, depth, RAX);
    if (ty_is_ptr(p->type)) inc_mem(RAX);
    store_var(p->var, RAX);
    scope_push(p->var);
  } else if (p->kind == P_CTOR) {
    for (int i = 0; i < p->nsub; i++) {
      path[depth] = i;
      pat_bind(p->sub[i], root, path, depth + 1);
    }
  }
}

// A constructor pattern whose fields are all bound directly can take the
// fields out of a uniquely referenced scrutinee instead of copying them:
// destructuring a value you own is free.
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
        mov_rm(RAX, RBP, disp(root));
        cmp_mem_imm8(RAX, 0, 1);
        int shared = new_label(), bound = new_label();
        jcc(CC_NE, shared);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) {
            bind_slot(p->sub[k]->var);
            mov_rm(RCX, RAX, 16 + 8 * k);
            store_var(p->sub[k]->var, RCX);
          }
        push_imm((u32)(16 + 8 * p->nsub));
        push_r(RAX);
        call(rt_label("Rt.free"));
        alu_ri(ALU_ADD, RSP, 16);
        store_imm(RBP, disp(root), 0);
        jmp(bound);
        place(shared);
        for (int k = 0; k < p->nsub; k++)
          if (p->sub[k]->kind == P_VAR) {
            mov_rm(RCX, RAX, 16 + 8 * k);
            if (ty_is_ptr(p->sub[k]->type)) inc_mem(RCX);
            store_var(p->sub[k]->var, RCX);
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
    jmp(end);
    place(next);
  }
  panic_if(-1, PANIC_MATCH, e->line);
  place(end);
}

static void gen(Expr *e) {
  switch (e->kind) {
  case E_INT: mov_ri(RAX, e->num); return;
  case E_UNIT: return;
  case E_STR: mov_ri(RAX, str_addr((int)e->num)); return;
  case E_LOCAL:
    load_var(RAX, e->var);
    if (ty_is_ptr(e->type)) {
      if (e->move) store_imm(RBP, disp(e->var), 0);
      else inc_mem(RAX);
    }
    return;
  case E_GLOBAL:
    global_ready(e->glob);
    mov_rm(RAX, RCX, 8);
    if (ty_is_ptr(e->type)) inc_mem(RAX);
    return;
  case E_CALL: {
    if (e->nargs > 60) fatal("line %d: too many arguments", e->line);
    char modes[64];
    bool temps[64];
    op_modes(e, modes);
    gen_operands(e->args, e->nargs, modes, temps);
    call(fn_label(e->fn));
    if (e->nargs) alu_ri(ALU_ADD, RSP, 8 * e->nargs);
    return;
  }
  case E_OP: gen_op(e); return;
  case E_CTOR: {
    int n = e->nargs;
    if (n == 0) {
      mov_ri(RAX, tag_addr((int)e->num));
      return;
    }
    if (n > 60) fatal("line %d: constructors with more than 60 fields are not supported", e->line);
    char modes[64];
    bool temps[64];
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    gen_alloc_obj(n, (int)e->num);
    for (int i = 0; i < n; i++) {
      mov_rm(RCX, RSP, 8 * i);
      mov_mr(RAX, 16 + 8 * i, RCX);
    }
    alu_ri(ALU_ADD, RSP, 8 * n);
    return;
  }
  case E_ARRLIT: {
    int n = e->nargs;
    char modes[64];
    bool temps[64];
    if (n > 60) {
      // Long literals are filled in place, in the same order the operand
      // contract prescribes: compound elements first, then plain ones.
      push_imm((u32)n);
      call(rt_label("Rt.arrNew"));
      pop_r(RCX);
      store_imm(RAX, 8, (u32)n);
      push_r(RAX);
      for (int pass = 0; pass < 2; pass++)
        for (int i = 0; i < n; i++) {
          if (operand_deferred(e->args[i], 'o') != (pass == 1)) continue;
          gen(e->args[i]);
          mov_rm(RCX, RSP, 0);
          mov_mr(RCX, 24 + 8 * (i64)i, RAX);
        }
      pop_r(RAX);
      return;
    }
    op_modes(e, modes);
    gen_operands(e->args, n, modes, temps);
    push_imm((u32)n);
    call(rt_label("Rt.arrNew"));
    pop_r(RCX);
    store_imm(RAX, 8, (u32)n);
    for (int i = 0; i < n; i++) {
      mov_rm(RCX, RSP, 8 * i);
      mov_mr(RAX, 24 + 8 * i, RCX);
    }
    if (n) alu_ri(ALU_ADD, RSP, 8 * n);
    return;
  }
  case E_PROJ: {
    i64 off = 16 + 8 * (i64)e->num;
    if (expr_is_path(e->a)) {
      gen_path(e->a, RAX);
      mov_rm(RAX, RAX, off);
      if (ty_is_ptr(e->type)) inc_mem(RAX);
    } else {
      gen(e->a);
      mov_rr(RCX, RAX);
      mov_rm(RAX, RCX, off);
      if (ty_is_ptr(e->type)) inc_mem(RAX);
      release(RCX, e->a->type, true);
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
    gen_operands(ops, n + 1, modes, temps); // [rsp+8i] value i, [rsp+8n] base
    mov_rm(RAX, RSP, 8 * n);
    cmp_mem_imm8(RAX, 0, 1);
    int fast = jcc8(CC_E);
    u64 mask = 0;
    for (int i = 0; i < nf; i++)
      if (ty_is_ptr(ty_ctor_field(t, 0, i))) mask |= 1ull << i;
    mov_ri(RCX, mask);
    push_r(RCX);
    push_imm((u32)nf);
    push_r(RAX);
    call(rt_label("Rt.objUnique"));
    alu_ri(ALU_ADD, RSP, 24);
    mov_mr(RSP, 8 * n, RAX);
    patch8(fast);
    for (int i = 0; i < n; i++) {
      i64 off = 16 + 8 * (i64)e->fields[i];
      mov_rm(RCX, RSP, 8 * i);
      if (ty_is_ptr(e->args[i]->type)) { // keep the old value for release
        mov_rm(RDX, RAX, off);
        mov_mr(RSP, 8 * i, RDX);
      }
      mov_mr(RAX, off, RCX);
    }
    for (int i = 0; i < n; i++)
      if (ty_is_ptr(e->args[i]->type)) {
        mov_rm(RCX, RSP, 8 * i);
        release(RCX, e->args[i]->type, false);
      }
    mov_rm(RAX, RSP, 8 * n);
    alu_ri(ALU_ADD, RSP, 8 * (n + 1));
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
    jmp(end);
    place(els);
    gen(e->c);
    place(end);
    return;
  }
  case E_LET: {
    gen(e->a);
    bind_slot(e->var);
    store_var(e->var, RAX);
    int depth = nscope;
    scope_push(e->var);
    gen(e->b);
    scope_pop_to(depth, has_value(e->type));
    return;
  }
  case E_SEQ:
    for (int i = 0; i < e->nargs; i++) {
      gen(e->args[i]);
      if (i < e->nargs - 1 && ty_is_ptr(e->args[i]->type)) release(RAX, e->args[i]->type, false);
    }
    return;
  case E_ASSIGN: {
    // `x := x.set! i v` (or a wider store), with this the last use of the old x: if nobody else holds
    // the array, which is the usual case, the element is stored where it is and x is not touched.
    Expr *u = e->a;
    if (u->kind == E_OP && (u->num == OP_ARR_SET || u->num == OP_BA_SET || u->num == OP_BA_PUTLE) &&
        u->args[0]->kind == E_LOCAL && u->args[0]->var == e->var && u->args[0]->move &&
        !(u->num == OP_ARR_SET && ty_is_ptr(ty_strip(u->type)->elem))) {
      bool ba = u->num != OP_ARR_SET;
      int w = u->num == OP_BA_PUTLE ? (int)u->num2 : u->num == OP_BA_SET ? 1 : 8;
      Expr *idx = u->args[1], *val = u->args[2];
      if (is_simple(idx)) { // the value in rcx, the index in rdx
        gen(val);
        mov_rr(RCX, RAX);
        if (idx->kind == E_INT) mov_ri(RDX, idx->num);
        else load_var(RDX, idx->var);
      } else {
        gen(idx);
        push_r(RAX);
        gen(val);
        mov_rr(RCX, RAX);
        pop_r(RDX);
      }
      mov_rm(RAX, RBP, disp(e->var));
      cmp_mem_imm8(RAX, 0, 1);
      int fast = jcc8(CC_E);
      push_r(RCX); // shared after all: a copy of its own, which becomes x
      push_r(RDX);
      if (!ba) push_imm(0);
      push_r(RAX);
      call(rt_label(ba ? "Rt.baUnique" : "Rt.arrUnique"));
      alu_ri(ALU_ADD, RSP, ba ? 8 : 16);
      pop_r(RDX);
      pop_r(RCX);
      mov_mr(RBP, disp(e->var), RAX);
      patch8(fast);
      if (w == 1 || !ba) {
        alu_rm(ALU_CMP, RDX, RAX, 8);
        panic_if(CC_AE, PANIC_BOUNDS, e->line);
      } else {
        mov_rm(RSI, RAX, 8);
        alu_ri(ALU_SUB, RSI, w);
        panic_if(CC_B, PANIC_BOUNDS, e->line);
        alu_rr(ALU_CMP, RDX, RSI);
        panic_if(CC_A, PANIC_BOUNDS, e->line);
      }
      if (!ba) ins_idx(1, 0x89, -1, RCX, RAX, RDX, 3, 24);
      else if (w == 1) ins_idx(0, 0x88, -1, RCX, RAX, RDX, 0, 24);
      else {
        if (w == 2) b1(0x66);
        ins_idx(w == 8, 0x89, -1, RCX, RAX, RDX, 0, 24);
      }
      return;
    }
    gen(e->a);
    if (ty_is_ptr(e->var->type)) {
      mov_rm(RCX, RBP, disp(e->var));
      mov_mr(RBP, disp(e->var), RAX);
      int skip = 0;
      if (e->var->moved) {
        test_rr(RCX, RCX);
        skip = jcc8(CC_E);
      }
      release(RCX, e->var->type, false);
      if (e->var->moved) patch8(skip);
    } else {
      store_var(e->var, RAX);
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
    jmp(head);
    place(l.brk);
    return;
  }
  case E_BREAK:
    cleanup_to(loop->depth, false);
    jmp(loop->brk);
    return;
  case E_CONTINUE:
    cleanup_to(loop->depth, false);
    jmp(loop->cont);
    return;
  case E_RETURN:
    gen(e->a);
    cleanup_to(e->block->depth, has_value(e->block->type));
    jmp(e->block->label);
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
// How much each local is used, a use inside a loop counting eight times (and so on, loop within loop).
static void count_uses(Expr *e, u64 w) {
  if (!e) return;
  if ((e->kind == E_LOCAL || e->kind == E_LET || e->kind == E_ASSIGN) && e->var) e->var->uses += w;
  // `let x := Fast.hot ...`: the program says this one is worth a register
  if (e->kind == E_LET && e->a && e->a->kind == E_OP && e->a->num == OP_HOT) e->var->uses += 1ull << 40;
  u64 inner = e->kind == E_LOOP && w < 4096 ? w * 8 : w;
  count_uses(e->a, inner);
  count_uses(e->b, inner);
  count_uses(e->c, inner);
  for (int i = 0; i < e->nargs; i++) count_uses(e->args[i], w);
  for (int i = 0; i < e->narms; i++) count_uses(e->arms[i].body, w);
}

// The registers a function may keep for itself across calls (it saves and restores the ones it uses):
// the five busiest locals that are plain numbers get one each.
static const int keep_regs[] = {RBX, 12, 13, 14, 15};
static int assign_registers(Expr *body, Var **vars, int nvars) {
  for (int i = 0; i < nvars; i++) vars[i]->uses = 0, vars[i]->reg = 0;
  count_uses(body, 1);
  int n = 0;
  for (; n < 5; n++) {
    Var *best = NULL;
    for (int i = 0; i < nvars; i++) {
      Var *v = vars[i];
      if (v->reg || v->uses < 3 || ty_is_ptr(v->type) || !has_value(v->type)) continue;
      if (!best || v->uses > best->uses) best = v;
    }
    if (!best) break;
    best->reg = keep_regs[n];
  }
  return n;
}

static void gen_body(Expr *body, Var **params, int nparams, Global *store, Var **vars, int nvars) {
  int nkept = assign_registers(body, vars, nvars);
  b1(0x55);                   // push rbp
  mov_rr(RBP, RSP);
  ins_rr(1, 0x81, -1, 5, RSP); // sub rsp, imm32
  int frame_at = (int)code.len;
  buf_u32(&code, 0);
  // the caller's values of the registers this function keeps go to the first frame slots
  for (int i = 0; i < nkept; i++) mov_mr(RBP, -8 * (i64)(i + 1), keep_regs[i]);
  for (int i = 0; i < nparams; i++)
    if (params[i]->reg) mov_rm(params[i]->reg, RBP, disp(params[i]));
  nslots = nkept;
  nscope = 0;
  nstubs = 0;
  loop = NULL;
  rax_var = NULL;
  for (int i = 0; i < nparams; i++) scope_push(params[i]);
  gen(body);
  scope_pop_to(0, has_value(body->type));
  if (store) {
    mov_ri(RCX, global_addr(store));
    mov_mr(RCX, 8, RAX);
    store_imm(RCX, 0, 1);
  }
  for (int i = 0; i < nkept; i++) mov_rm(keep_regs[i], RBP, -8 * (i64)(i + 1));
  b1(0xC9), b1(0xC3); // leave; ret
  u32 frame = (u32)(8 * nslots + 15) & ~15u;
  memcpy(code.p + frame_at, &frame, 4);
  for (int i = 0; i < nstubs; i++) {
    place(stubs[i].label);
    push_imm((u32)stubs[i].line);
    push_imm((u32)stubs[i].kind);
    call(rt_label("Rt.panic"));
  }
}

static void gen_drop(Type *t) {
  place(t->drop_label);
  b1(0x55);
  mov_rr(RBP, RSP);
  int free_fn = rt_label("Rt.free");
  if (t->kind == K_STRING || t->kind == K_BYTES || t->kind == K_ARRAY) {
    bool ptr_elems = t->kind == K_ARRAY && ty_is_ptr(t->elem);
    if (ptr_elems) {
      push_imm(0); // [rbp-8] = index
      int head = new_label(), done = new_label();
      place(head);
      mov_rm(RCX, RBP, 16);
      mov_rm(RAX, RBP, -8);
      alu_rm(ALU_CMP, RAX, RCX, 8);
      jcc(CC_AE, done);
      ins_idx(1, 0x8B, -1, RAX, RCX, RAX, 3, 24);
      release(RAX, t->elem, false);
      inc_mem(RSP); // index++
      jmp(head);
      place(done);
    }
    mov_rm(RAX, RBP, 16);
    mov_rm(RCX, RAX, 16); // capacity
    if (t->kind == K_ARRAY) shift_ri(1, 4, RCX, 3);
    alu_ri(ALU_ADD, RCX, 24);
    push_r(RCX);
    push_r(RAX);
    call(free_fn);
  } else {
    int nc = ty_nctors(t);
    int done = new_label();
    for (int c = 0; c < nc; c++) {
      int nf = ty_ctor_nfields(t, c);
      if (nf == 0) continue; // nullary constructors are immortal
      int next = new_label();
      mov_rm(RAX, RBP, 16);
      if (nc > 1) {
        if (c < 128) {
          cmp_mem_imm8(RAX, 8, c);
        } else {
          mov_rm(RCX, RAX, 8);
          alu_ri(ALU_CMP, RCX, c);
        }
        jcc(CC_NE, next);
      }
      for (int i = 0; i < nf; i++) {
        Type *ft = ty_ctor_field(t, c, i);
        if (!ty_is_ptr(ft)) continue;
        mov_rm(RAX, RBP, 16);
        mov_rm(RAX, RAX, 16 + 8 * i);
        release(RAX, ft, false);
      }
      push_imm((u32)(16 + 8 * nf));
      mov_rm(RAX, RBP, 16);
      push_r(RAX);
      call(free_fn);
      jmp(done);
      place(next);
    }
    place(done);
  }
  b1(0xC9), b1(0xC3);
}

void gen_program(Func *main_fn, Buf *out) {
  // reserve labels for constant initialisers
  global_labels = xalloc(sizeof(int) * (u64)(ngwork + 1));
  for (int i = 0; i < ngwork; i++) global_labels[gwork[i]->index] = new_label();

  // entry point
  bool macos = target == TARGET_X86_64_MACOS;
  if (macos) {
    // dyld calls us as main(argc, argv): lay out argc, argv[0..argc) and a null the way Linux's initial
    // stack has them (Rt.argc and Rt.argv read them from there)
    for (int i = 0; i < MACHO_GOT_SLOTS; i++) buf_u64(&data, 0); // the GOT
    push_imm(0);
    mov_rr(RCX, RDI);
    int top = (int)code.len;
    test_rr(RCX, RCX);
    int done = jcc8(CC_E);
    alu_ri(ALU_SUB, RCX, 1);
    b1(0xFF), b1(0x34), b1(0xCE); // push qword [rsi + rcx*8]
    b1(0xEB), b1((u8)(top - ((int)code.len + 1)));
    patch8(done);
    push_r(RDI);
  }
  mov_ri(RCX, BSS_BASE);
  mov_mr(RCX, 0, RSP); // initial stack pointer: argc, argv, envp
  call(fn_label(main_fn));
  if (ty_strip(main_fn->ret)->kind == K_UNIT) mov_ri(RDI, 0);
  else mov_rr(RDI, RAX);
  if (macos) call_c("__exit");
  else {
    mov_ri(RAX, 231); // exit_group
    b1(0x0F), b1(0x05);
  }

  // A function marked @[inline] is compiled on its own only if a call to it remains somewhere.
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
  if (mont_label || addmod_label || submod_label) gen_p381_consts();
  if (mont_label) gen_mont381();
  if (addmod_label) gen_addsub381(false);
  if (submod_label) gen_addsub381(true);
  if (blake_label) gen_blake2b8();
  if (fpmul8_label) gen_fpmul8();

  u64 code_base = TEXT_BASE + 0x1000;
  if (opt_map) {
    // one line per function, in address order: where it starts, and its name
    for (int i = 0; i < nwork; i++)
      if (emitted[i]) buf_fmt(&map_out, "%lx %s\n", code_base + (u64)label_pos[work[i]->label - 1], work[i]->name);
    for (int i = 0; i < ngwork; i++)
      buf_fmt(&map_out, "%lx (constant %d)\n", code_base + (u64)label_pos[global_labels[gwork[i]->index] - 1], i);
    buf_fmt(&map_out, "%lx (end)\n", code_base + (u64)code.len);
  }
  for (int i = 0; i < nfixups; i++) {
    int target = label_pos[fixups[i].label - 1];
    if (target < 0) fatal("internal: unresolved label %d", fixups[i].label);
    int rel = target - (fixups[i].at + 4);
    memcpy(code.p + fixups[i].at, &rel, 4);
  }

  // ---- ELF64 executable: headers, text (RX), data (RW), bss (RW)
  u64 bss_size = BSS_RT_SIZE + 16 * (u64)nglobals + 0x1000;
  if (macos) {
    x64_write_macho(out, &code, &data, imports, nimports, 0, bss_size);
    return;
  }
  u64 text_filesz = 0x1000 + code.len;
  u64 data_off = (text_filesz + 0xfff) & ~0xfffull;
  Buf *o = out;
  static const u8 ident[16] = {0x7f, 'E', 'L', 'F', 2, 1, 1, 0};
  buf_put(o, ident, 16);
  u16 hdr16[] = {2 /*ET_EXEC*/, 62 /*x86-64*/};
  buf_put(o, hdr16, 4);
  buf_u32(o, 1);
  buf_u64(o, code_base); // entry
  buf_u64(o, 64);        // phoff
  buf_u64(o, 0);         // shoff
  buf_u32(o, 0);
  u16 sizes[] = {64, 56, 4, 64, 0, 0};
  buf_put(o, sizes, 12);
  struct {
    u32 type, flags;
    u64 off, vaddr, paddr, filesz, memsz, align;
  } ph[4] = {
      {1, 5, 0, TEXT_BASE, TEXT_BASE, text_filesz, text_filesz, 0x1000},
      {1, 6, data_off, DATA_BASE, DATA_BASE, data.len, data.len, 0x1000},
      {1, 6, 0, BSS_BASE, BSS_BASE, 0, bss_size, 0x1000},
      {0x6474e551 /*GNU_STACK*/, 6, 0, 0, 0, 0, 0, 16},
  };
  buf_put(o, ph, sizeof ph);
  while (o->len < 0x1000) buf_u8(o, 0);
  buf_put(o, code.p, code.len);
  while (o->len < data_off) buf_u8(o, 0);
  buf_put(o, data.p, data.len);
}
