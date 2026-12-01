// WebAssembly (wasm32) binary module structures shared between gen_wasm.c and obj_wasm.c.
#ifndef LEANC_WASM_H
#define LEANC_WASM_H

#include "leanc.h"

#define WASM_I32     0x7Fu
#define WASM_I64     0x7Eu
#define WASM_V128    0x7Bu
#define WASM_FUNCREF 0x70u
#define WASM_VOID    0x40u

typedef struct {
  u8 params[64];
  int nparams;
  u8 results[2];
  int nresults;
} WasmType;

typedef struct {
  const char *mod;
  const char *name;
  int type_idx;
} WasmImport;

typedef struct {
  const char *name;
  u8 kind; // 0 = func, 2 = memory
  u32 idx;
} WasmExport;

typedef struct {
  int type_idx;
  Buf body; // encoded local declarations + instructions + 0x0B end
  const char *name; // for the name section (--names), may be NULL
} WasmFunc;

typedef struct {
  WasmType *types;
  int ntypes, captypes;
  WasmImport *imports;
  int nimports, capimports;
  WasmFunc *funcs;
  int nfuncs, capfuncs;
  WasmExport *exports;
  int nexports, capexports;
  bool has_table;
  bool has_shm;       // multi-memory: import env.memory (mem 0, private) + env.shm (mem 1, shared)
  bool names;         // emit a "name" custom section
  u32 init_pages;
  u32 data_base;
  Buf data;
} WasmModule;

void wasm_u32(Buf *b, u32 v);
void wasm_i32(Buf *b, int v);
void wasm_i64(Buf *b, i64 v);
void wasm_str(Buf *b, const char *s);
int wasm_intern_type(WasmModule *m, const u8 *params, int nparams, const u8 *results, int nresults);
void wasm_write_module(WasmModule *m, Buf *out);

#endif
