// leanc — a zero-dependency Lean 4 (subset) -> x86-64 ELF compiler.
//
// No libc, no LLVM, no assembler, no linker. The only thing needed to build
// this compiler is a C compiler; the only thing it needs at run time is a
// Linux kernel.
#ifndef LEANC_H
#define LEANC_H

typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef long long i64;
// Macros rather than a typedef: C23 made bool, true and false keywords, and
// this file has to compile the same way under every C standard.
#define bool int
#define true 1
#define false 0
#define NULL ((void *)0)

// ---------------------------------------------------------------- platform
void *xalloc(u64 size); // zeroed, never freed
void plat_write(int fd, const void *buf, u64 len);
void plat_exit(int code) __attribute__((noreturn));
// Reads a whole file. Returns NULL if it cannot be opened.
char *plat_read_file(const char *path, u64 *len);
bool plat_write_file(const char *path, const void *buf, u64 len, int mode);

void *memcpy(void *d, const void *s, unsigned long n);
void *memset(void *d, int c, unsigned long n);
int memcmp(const void *a, const void *b, unsigned long n);
unsigned long strlen(const char *s);

// ------------------------------------------------------------------- utils
typedef struct {
  char *p;
  u64 len, cap;
} Buf;
void buf_put(Buf *b, const void *data, u64 len);
void buf_u8(Buf *b, u8 v);
void buf_u32(Buf *b, u32 v);
void buf_u64(Buf *b, u64 v);
void buf_str(Buf *b, const char *s);
void buf_fmt(Buf *b, const char *fmt, ...);
void buf_vfmt(Buf *b, const char *fmt, __builtin_va_list ap);

const char *intern(const char *s);
const char *intern_n(const char *s, int n);
const char *fmt(const char *fmt, ...); // interned result
bool str_starts(const char *s, const char *prefix);
const char *str_rchr(const char *s, char c);

void fatal_at(const char *file, int line, int col, const char *fmt, ...)
    __attribute__((noreturn));
void fatal(const char *fmt, ...) __attribute__((noreturn));

// ------------------------------------------------------------------- lexer
enum {
  T_EOF,
  T_IDENT,  // foo, Foo.bar, get!
  T_KW,     // reserved word (text interned)
  T_NUM,
  T_STR,
  T_CHAR,
  T_INTERP, // s!"..." raw body in str/slen
  T_SYM,    // punctuation (text interned)
  T_DOTID,  // .foo / .foo.bar   (space_before tells postfix vs leading)
  T_DOTNUM, // .1
};

typedef struct {
  int kind;
  const char *text; // interned: identifier / keyword / symbol
  u64 num;
  const char *str; // string literal bytes (unescaped) or raw interp body
  int slen;
  int line, col;
  bool space_before;
} Token;

typedef struct {
  const char *file;
  Token *toks;
  int ntoks;
} TokenStream;

TokenStream lex(const char *file, const char *src, u64 len, int line0, int col0);

// --------------------------------------------------------------------- AST
enum {
  N_NUM = 1,
  N_STR,
  N_CHAR,
  N_INTERP,   // list = parts (N_STR or expr)
  N_IDENT,    // name
  N_DOTID,    // name (leading-dot constructor / function)
  N_APP,      // a = fn, list = args
  N_FIELD,    // a = expr, name = field/method
  N_INDEX,    // a[b]  flag: '!' or '?' or 0
  N_BINOP,    // name = op, a, b
  N_UNOP,     // name = op, a
  N_IF,       // a = cond, b = then, c = else (may be NULL in do)
  N_MATCH,    // list = scrutinees, list2 = arms
  N_ARM,      // list = patterns, a = body
  N_LET,      // name / a = pattern, type, b = value, c = body (NULL in do); flag bit0 mut bit1 arrow
  N_DO,       // list = statements
  N_STRUCT,   // a = base (with) or NULL, list = N_FIELDINIT
  N_FIELDINIT,// name, a = value
  N_ANON,     // ⟨ list ⟩
  N_TUPLE,    // ( list )
  N_UNIT,     // ()
  N_ARRLIT,   // #[ list ]
  N_ASCRIBE,  // (a : type)
  N_NESTED,   // (← a)
  N_RANGE,    // [a:b:c]  a/c may be NULL
  N_ASSIGN,   // name := a   flag bit1 arrow
  N_FOR,      // name in a do b
  N_WHILE,    // a = cond, b = body
  N_REPEAT,   // b = body
  N_RETURN,   // a (may be NULL)
  N_BREAK,
  N_CONTINUE,
  N_UNLESS,   // a = cond, b = body
  N_FUN,
  // types
  N_TYNAME,   // name, list = args
  N_TYPROD,   // a × b
  N_TYFUN,    // a → b
  // declarations
  N_DEF,      // name, list = params (N_PARAM), type = return type, a = body, str = extern symbol
  N_PARAM,    // name, type
  N_STRUCTDECL, // name, list = fields (N_PARAM, a = default)
  N_INDDECL,  // name, list = ctors (N_CTORDECL: name, list = params)
  N_CTORDECL,
  N_ALIAS,    // abbrev name := type
};

typedef struct Node Node;
struct Node {
  int kind;
  int line, col;
  const char *file;
  const char *name;
  u64 num;
  const char *str;
  int slen;
  Node *a, *b, *c;
  Node **list;
  int n;
  Node **list2;
  int n2;
  Node *type;
  int flag;
  // declaration context (for name resolution inside bodies)
  const char *ns;        // enclosing namespace ("" if none)
  const char **opens;    // opened namespaces
  int nopens;
};

typedef struct {
  Node **decls;
  int ndecls;
  const char **imports;
  int nimports;
} Module;

Module parse_module(const char *file, const char *src, u64 len);

// ------------------------------------------------------------------- types
enum {
  K_NAT = 1,
  K_U8,
  K_U16,
  K_U32,
  K_U64,
  K_USIZE,
  K_BOOL,
  K_CHAR,
  K_UNIT,
  K_ENUM,   // inductive with only nullary constructors (scalar)
  // heap types below (is_ptr)
  K_STRING,
  K_BYTES,
  K_ARRAY,  // elem
  K_OPTION, // elem
  K_PROD,   // a, b
  K_STRUCT, // decl
  K_IND,    // decl (boxed inductive)
  K_NEVER,
  K_IO,     // IO-wrapped view: base type in elem
  K_HOLE,   // elaboration only: a type not known yet (`#[]`, `none` with nothing to say which); `a` once known
};

typedef struct Type Type;
typedef struct TypeDecl TypeDecl;
typedef struct Func Func;

typedef struct {
  const char *name;
  Type *type;
  Node *type_node;
  Node *dflt;
} Field;

typedef struct {
  const char *name; // short name
  Field *fields;
  int nfields;
} Ctor;

struct TypeDecl {
  const char *name; // fully qualified
  Node *node;
  Ctor *ctors;
  int nctors;
  bool is_struct;
  bool resolved, resolving;
  Type *type;
};

struct Type {
  int kind;
  Type *elem, *a, *b;
  TypeDecl *decl;
  bool io;        // IO-wrapped view of base type (base in elem)
  Type *io_type;  // cached IO wrapper
  const char *name;
  int drop_label; // codegen: label of drop function, 0 if not yet requested
  Type *next;
};

extern Type *ty_nat, *ty_u8, *ty_u16, *ty_u32, *ty_u64, *ty_usize, *ty_bool,
    *ty_char, *ty_unit, *ty_string, *ty_bytes, *ty_never;
Type *ty_array(Type *elem);
Type *ty_option(Type *elem);
Type *ty_prod(Type *a, Type *b);
Type *ty_io(Type *t);
Type *ty_strip(Type *t); // remove IO wrapper
bool ty_is_ptr(Type *t);
bool ty_is_int(Type *t);
int ty_bits(Type *t);
const char *ty_name(Type *t);
int ty_nctors(Type *t);
int ty_ctor_nfields(Type *t, int tag);
Type *ty_ctor_field(Type *t, int tag, int i);

// ---------------------------------------------------------------- typed IR
enum {
  E_INT = 1,  // num
  E_STR,      // num = string literal id
  E_LOCAL,    // var
  E_GLOBAL,   // glob
  E_CALL,     // fn, args
  E_OP,       // num = op, args
  E_CTOR,     // num = tag, args
  E_PROJ,     // a, num = field index (single-ctor types; num2 = tag)
  E_UPDATE,   // a = base, args = values, fields = indices
  E_IF,       // a, b, c
  E_LET,      // var, a = init, b = body
  E_SEQ,      // args
  E_ASSIGN,   // var, a
  E_LOOP,     // a = cond (or NULL), b = body, c = post (or NULL)
  E_RETURN,   // a ; block = target block or NULL for function
  E_BREAK,
  E_CONTINUE,
  E_BLOCK,    // a = body (term-level do block)
  E_MATCH,    // args = scrutinee vars (E_LOCAL of hidden vars), arms
  E_ARRLIT,   // args
  E_UNIT,
};

enum {
  OP_ADD = 1, OP_SUB, OP_MUL, OP_DIV, OP_MOD,
  OP_AND, OP_OR, OP_XOR, OP_SHL, OP_SHR, OP_NOT,
  OP_EQ, OP_NE, OP_LT, OP_LE, OP_GT, OP_GE,
  OP_LNOT,
  OP_CONV,       // numeric conversion to e->type
  OP_ARR_GET, OP_ARR_SET, OP_ARR_SIZE, OP_ARR_PUSH, OP_ARR_REPLICATE,
  OP_ARR_EMPTY,  // arg: capacity
  OP_ARR_POP,
  OP_BA_GET, OP_BA_SET, OP_BA_SIZE, OP_BA_PUSH,
  OP_TAG,        // constructor tag of boxed value
  OP_OPT_GET,    // Option.get!
  OP_RTCALL,     // call runtime function e->fn; ownership in e->own ("o"/"b" per arg)
  OP_CAST,       // reinterpret (String <-> ByteArray), owned -> owned
  OP_INTRIN,     // raw machine intrinsic, num2 = which
  OP_PANIC,      // args[0] = message string
  // Operations that stand in for functions defined in lib/Fast.lean (the Lean there is what they mean).
  OP_BA_LE,      // little-endian load of num2 bytes at args[1]; bytes past the end read as zero
  OP_BA_PUTLE,   // little-endian store of num2 bytes of args[2] at args[1]
  OP_MULHI,      // high 64 bits of a 64x64 product
  OP_CPU,        // CPUID leaf 7: ebx in the low half, ecx in the high half (AVX-512 bits cleared if the OS does not save zmm)
  OP_VEC,        // a vector instruction on 64-byte slots of a byte array; num2 = which, the slots are literals
  OP_HOT,        // its argument, unchanged: a local defined as this gets a register before any other
  OP_HASHBLOCKS, // a hash's compression function over whole blocks of a byte array, num2 = which: 1 Fast.sha512Blocks, 2 Fast.blake2bBlocks (AArch64 only)
  OP_MONT381,    // a field operation on Bls.Fp (Ed25519.Fe): num2 0 Fast.mulMont381, 1 Fast.addMod381, 2 Fast.subMod381;
                 // 3 Fast.mul25519, 4 Fast.sq25519 (AArch64 only)
  OP_CRC32C,     // Fast.crc32cSlice: hardware CRC-32C over a slice of a byte array (AArch64 FEAT_CRC)
  OP_AES128,     // hardware AES-128 (AArch64 FEAT_AES): num2 1 Fast.aes128Block, 2 Fast.aes128Ctr
  OP_GHASH,      // Fast.ghashBlocks: hardware GF(2^128) GHASH over 16-byte blocks (AArch64 FEAT_PMULL)
  OP_WASMK,      // a wasm32-only kernel in gen_wasm.c standing in for a Lean function: num2 1 Blake2b.absorbPortable,
                 // 2 Bls.Fp2.mul, 3 .sqr, 4 .add, 5 .sub, 6 .mulByXi, 7 Bls.Fp.pow, 8 Bls.Fp6.mul,
                 // 9 Bls.Fp12.cyclotomicSqr, 10 .mulByLine, 11 .mul, 12 .sqr, 13 Crc32c.updateSliceSoft
};

// OP_VEC: d = a (op) b on 16 lanes of 32 bits unless noted; ROR32 rotates by a literal count.
enum {
  V_ADD32 = 1, V_XOR, V_ROR32, V_ADD16, V_SUB16, V_ADD64, V_AND, V_SRL64, V_SLL64, V_MADD52LO, V_MADD52HI,
  V_MOVE,      // d = a
  V_SET32,     // d = sixteen copies of a number (the one operand that is not a literal)
  V_ADD32X3,   // d = a + b + c
  V_XORROR32,  // d = (a xor b) rotated right by a literal count
  V_UNPCKLDQ, V_UNPCKHDQ, V_UNPCKLQDQ, V_UNPCKHQDQ, // interleave the low (high) halves of each quarter, by 32 or 64 bits
  V_SHUF128,   // d = quarters of a and b picked by a literal
  V_QUARTER32, // the add-rotate-xor quarter-round of BLAKE2s and BLAKE3 on registers a, b, c, d with two message registers
  V_BLAKE2B8,  // BLAKE2b's compression function on eight messages over registers 0-25 (x86-64 only; a routine)
  V_FPMUL8,    // eight Montgomery products modulo BLS12-381's p in 52-bit digits, d a b each eight registers (x86-64 only)
};

enum {
  IN_SYSCALL = 1, IN_LOAD8, IN_LOAD16, IN_LOAD32, IN_LOAD64,
  IN_STORE8, IN_STORE16, IN_STORE32, IN_STORE64,
  IN_COPY, IN_FILL, IN_MEMEQ,
  IN_CAS32, IN_CAS64, IN_XADD64, IN_XCHG32, IN_PAUSE, IN_RDTSC,
  IN_CALL,    // call the machine code at an address, with three arguments (rdi, rsi, rdx)
  IN_SHA256,  // SHA-256's compression function over whole blocks, by the SHA instructions
  IN_MOVE,    // copy between regions that do not overlap: sixteen bytes at a time up to 512, `rep movsb` beyond
  IN_ZERORUN, IN_PLAINRUN, // how many bytes from an address on are zero (are not zero), sixteen at a time
  IN_PTR,     // address of heap object (borrowed arg)
  IN_OFPTR,   // reinterpret raw address as heap object (takes ownership)
  IN_DROPPED, // forget a value without releasing it
  IN_CCALL,   // AArch64 only: call a C function (libSystem on macOS) named by the extern, "leanc_c_NAME" or
              // "leanc_cvN_NAME" (variadic after N named arguments)
  IN_SVC,     // AArch64 Linux only: the raw `svc #0`, number in x8, arguments in x0-x5
  IN_LOADACQ64, IN_STOREREL64, // load-acquire, store-release: `ldar`, `stlr` on AArch64; plain `mov` on x86-64
  IN_LOADACQ32, IN_STOREREL32, // 32-bit load-acquire, store-release: `ldar w0`, `stlr w0` (AF_XDP / io_uring rings)
};

typedef struct Var Var;
struct Var {
  const char *name;
  Type *type;
  int id;      // index within function (liveness bit)
  int slot;    // frame slot (locals) or param index
  bool is_param;
  bool is_mut;
  bool moved;  // some reference moves out of this variable
  bool hidden;
  int reg;     // the register that holds it for the whole function, or 0 (it lives in its frame slot)
  u64 uses;    // how often it is read or written, loops counting for more: decides who gets a register
};

typedef struct Global Global;
struct Global {
  const char *name;
  Type *type;
  Node *node;
  int index;       // slot in bss
  bool compiled;
  struct Expr *init;
  Var **vars;
  int nvars;
  Global *next;
};

typedef struct Pat Pat;
struct Pat {
  int kind; // P_WILD, P_VAR, P_INT, P_CTOR
  Var *var;
  u64 num;
  Type *type;
  Pat **sub;
  int nsub;
};
enum { P_WILD = 1, P_VAR, P_INT, P_CTOR };

typedef struct Expr Expr;
typedef struct {
  Pat **pats;
  int npats;
  Expr *body;
} Arm;

struct Expr {
  int kind;
  Type *type;
  int line;
  u64 num, num2;
  Var *var;
  Func *fn;
  Global *glob;
  Expr *a, *b, *c;
  Expr **args;
  int nargs;
  int *fields;
  Arm *arms;
  int narms;
  const char *own;
  bool move;        // E_LOCAL: this read moves the value out
  Expr *block;      // E_RETURN target
  int label;        // codegen scratch
  int depth;        // codegen scratch (scope depth)
};

struct Func {
  const char *name;
  Node *node;
  Type **ptypes;
  const char **pnames;
  int nparams;
  Type *ret;      // may be IO-wrapped
  const char *ext; // extern symbol, or NULL
  int intrin;     // IN_* if extern maps to an intrinsic
  bool sig_done;
  bool queued, compiled;
  Expr *body;
  Var **vars;
  int nvars;
  int label;      // code label
  Func *next;
};

// ---------------------------------------------------------------- elaborator
typedef struct {
  const char *bytes;
  int len;
  u64 addr; // data address of object, assigned at layout
} StrLit;

extern StrLit *strlits;
extern int nstrlits;
extern Global *globals_head;
extern int nglobals;

void types_init(void);
void elab_init(void);
void elab_add_module(Module *m);
void elab_add_import(const char *file, const char *imported); // `file` imports `imported` (NULL: none)
void elab_finish_decls(void);
Func *elab_find_func(const char *name);
Global *elab_find_global(const char *name);
void elab_func(Func *f);        // elaborate body (on demand)
void elab_global(Global *g);
Func *elab_require(const char *name); // find + queue for compilation
void elab_require_all(void);           // queue every function and constant (leanc --all)
extern Func **work;              // functions queued for codegen
extern int nwork;
extern Global **gwork;           // globals in initialisation order
extern int ngwork;
int intern_strlit(const char *bytes, int len);

// ------------------------------------------------------------------ liveness
void live_func(Expr *body, Var **vars, int nvars);
bool expr_is_path(Expr *e);
void op_modes(Expr *e, char *modes);
bool operand_deferred(Expr *a, char mode);

// ------------------------------------------------------------------- codegen
enum { TARGET_X86_64_LINUX, TARGET_ARM64_MACOS, TARGET_ARM64_LINUX, TARGET_X86_64_MACOS, TARGET_WASM32 };
extern int target;
extern const char *wasm_exports[64];
extern int nwasm_exports;
// wasm32 only: --simd (SIMD128 kernels where they are faster), --names (a "name" section, for
// profiles). Neither changes the native targets.
extern bool opt_wasm_simd, opt_wasm_names;
const char *wasm_kernel_form(const char *kernel); // --kernel KERNEL=FORM, or NULL
u64 rt_page_base(void); // where the runtime page (Rt.page 0) is on this target
void gen_program(Func *main_fn, Buf *out);      // x86-64 (gen.c)
void gen_program_a64(Func *main_fn, Buf *out);  // AArch64 (gen_a64.c)
void gen_program_wasm(Func *main_fn, Buf *out); // WebAssembly wasm32 (gen_wasm.c)
void x64_write_macho(Buf *o, Buf *code, Buf *data, const char **imports, int nimports, u64 entry, u64 bss_size);
void macho_sha256(const u8 *p, u64 n, u8 *out); // (obj_a64.c) for the Mach-O UUID and signature

#define TEXT_BASE 0x400000ull
#define DATA_BASE 0x10000000ull
#define BSS_BASE 0x20000000ull
#define BSS_RT_SIZE 0x1000ull // runtime scratch + allocator state (see rt/Rt.lean)

extern bool opt_verbose;
extern Buf map_out;
extern const char *opt_map;

#endif
