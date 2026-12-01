// WebAssembly (wasm32) binary module writer.
// Emits a standalone .wasm binary (version 1, bulk memory, linear memory, exports).
#include "wasm.h"

void wasm_u32(Buf *b, u32 v) {
  do {
    u8 byte = (u8)(v & 0x7Fu);
    v >>= 7;
    if (v) byte |= 0x80u;
    buf_u8(b, byte);
  } while (v);
}

void wasm_i32(Buf *b, int v) {
  for (;;) {
    u8 byte = (u8)(v & 0x7F);
    v >>= 7;
    if ((v == 0 && !(byte & 0x40)) || (v == -1 && (byte & 0x40))) {
      buf_u8(b, byte);
      return;
    }
    buf_u8(b, byte | 0x80u);
  }
}

void wasm_i64(Buf *b, i64 v) {
  for (;;) {
    u8 byte = (u8)(v & 0x7F);
    v >>= 7;
    if ((v == 0 && !(byte & 0x40)) || (v == -1 && (byte & 0x40))) {
      buf_u8(b, byte);
      return;
    }
    buf_u8(b, byte | 0x80u);
  }
}

void wasm_str(Buf *b, const char *s) {
  u32 n = (u32)strlen(s);
  wasm_u32(b, n);
  buf_put(b, s, n);
}

int wasm_intern_type(WasmModule *m, const u8 *params, int nparams, const u8 *results, int nresults) {
  if (nparams > 64 || nresults > 2) fatal("wasm: function signature too large");
  for (int i = 0; i < m->ntypes; i++) {
    WasmType *t = &m->types[i];
    if (t->nparams == nparams && t->nresults == nresults &&
        (!nparams || memcmp(t->params, params, (unsigned long)nparams) == 0) &&
        (!nresults || memcmp(t->results, results, (unsigned long)nresults) == 0))
      return i;
  }
  if (m->ntypes == m->captypes) {
    int cap = m->captypes ? m->captypes * 2 : 32;
    WasmType *nt = xalloc(sizeof(WasmType) * (u64)cap);
    if (m->ntypes) memcpy(nt, m->types, sizeof(WasmType) * (u64)m->ntypes);
    m->types = nt;
    m->captypes = cap;
  }
  WasmType *t = &m->types[m->ntypes];
  if (nparams) memcpy(t->params, params, (unsigned long)nparams);
  t->nparams = nparams;
  if (nresults) memcpy(t->results, results, (unsigned long)nresults);
  t->nresults = nresults;
  return m->ntypes++;
}

static void write_sec(Buf *out, u8 id, Buf *sec) {
  if (sec->len == 0) return;
  buf_u8(out, id);
  wasm_u32(out, (u32)sec->len);
  buf_put(out, sec->p, sec->len);
}

void wasm_write_module(WasmModule *m, Buf *out) {
  // Magic "\0asm" + version 1
  static const u8 hdr[8] = {0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00};
  buf_put(out, hdr, 8);

  // Section 1: Type
  if (m->ntypes > 0) {
    Buf s = {0};
    wasm_u32(&s, (u32)m->ntypes);
    for (int i = 0; i < m->ntypes; i++) {
      WasmType *t = &m->types[i];
      buf_u8(&s, 0x60);
      wasm_u32(&s, (u32)t->nparams);
      if (t->nparams) buf_put(&s, t->params, (u64)t->nparams);
      wasm_u32(&s, (u32)t->nresults);
      if (t->nresults) buf_put(&s, t->results, (u64)t->nresults);
    }
    write_sec(out, 1, &s);
  }

  // Section 2: Import
  if (m->nimports > 0 || m->has_shm) {
    Buf s = {0};
    wasm_u32(&s, (u32)(m->nimports + (m->has_shm ? 2 : 0)));
    for (int i = 0; i < m->nimports; i++) {
      wasm_str(&s, m->imports[i].mod);
      wasm_str(&s, m->imports[i].name);
      buf_u8(&s, 0x00); // func import
      wasm_u32(&s, (u32)m->imports[i].type_idx);
    }
    if (m->has_shm) {
      // Memory 0: private linear memory (env.memory, min = init_pages)
      wasm_str(&s, "env");
      wasm_str(&s, "memory");
      buf_u8(&s, 0x02); // memory import
      buf_u8(&s, 0x00); // limits: min only
      wasm_u32(&s, m->init_pages);
      // Memory 1: shared linear memory (env.shm, min = 1, max = 16384 = 1 GiB, shared)
      wasm_str(&s, "env");
      wasm_str(&s, "shm");
      buf_u8(&s, 0x02); // memory import
      buf_u8(&s, 0x03); // limits: has max + shared
      wasm_u32(&s, 1);
      wasm_u32(&s, 16384);
    }
    write_sec(out, 2, &s);
  }

  // Section 3: Function
  if (m->nfuncs > 0) {
    Buf s = {0};
    wasm_u32(&s, (u32)m->nfuncs);
    for (int i = 0; i < m->nfuncs; i++) wasm_u32(&s, (u32)m->funcs[i].type_idx);
    write_sec(out, 3, &s);
  }

  // Section 4: Table (for IN_CALL / call_indirect if referenced)
  if (m->has_table) {
    Buf s = {0};
    wasm_u32(&s, 1);
    buf_u8(&s, WASM_FUNCREF);
    buf_u8(&s, 0x00); // limits: min only
    wasm_u32(&s, 1);
    write_sec(out, 4, &s);
  }

  // Section 5: Memory (1 linear memory, min = init_pages, no max; omitted when imported via has_shm)
  if (!m->has_shm) {
    Buf s = {0};
    wasm_u32(&s, 1);
    buf_u8(&s, 0x00); // limits: min only
    wasm_u32(&s, m->init_pages);
    write_sec(out, 5, &s);
  }

  // Section 7: Export
  if (m->nexports > 0) {
    Buf s = {0};
    wasm_u32(&s, (u32)m->nexports);
    for (int i = 0; i < m->nexports; i++) {
      wasm_str(&s, m->exports[i].name);
      buf_u8(&s, m->exports[i].kind);
      wasm_u32(&s, m->exports[i].idx);
    }
    write_sec(out, 7, &s);
  }

  // Section 10: Code
  if (m->nfuncs > 0) {
    Buf s = {0};
    wasm_u32(&s, (u32)m->nfuncs);
    for (int i = 0; i < m->nfuncs; i++) {
      Buf *body = &m->funcs[i].body;
      wasm_u32(&s, (u32)body->len);
      buf_put(&s, body->p, body->len);
    }
    write_sec(out, 10, &s);
  }

  // Section 11: Data (static literals: strings, nullary constructors, constants)
  if (m->data.len > 0) {
    Buf s = {0};
    wasm_u32(&s, 1);
    buf_u8(&s, 0x00); // active segment, memory 0
    buf_u8(&s, 0x41); // i32.const
    wasm_i32(&s, (int)m->data_base);
    buf_u8(&s, 0x0B); // end
    wasm_u32(&s, (u32)m->data.len);
    buf_put(&s, m->data.p, m->data.len);
    write_sec(out, 11, &s);
  }

  // Custom section "name" (--names): function names, so that profiles name Lean functions.
  if (m->names) {
    Buf fn = {0};
    int n = 0;
    for (int i = 0; i < m->nimports; i++) n++;
    for (int i = 0; i < m->nfuncs; i++)
      if (m->funcs[i].name) n++;
    wasm_u32(&fn, (u32)n);
    for (int i = 0; i < m->nimports; i++) {
      wasm_u32(&fn, (u32)i);
      wasm_str(&fn, m->imports[i].name);
    }
    for (int i = 0; i < m->nfuncs; i++)
      if (m->funcs[i].name) {
        wasm_u32(&fn, (u32)(m->nimports + i));
        wasm_str(&fn, m->funcs[i].name);
      }
    Buf s = {0};
    wasm_str(&s, "name");
    buf_u8(&s, 1); // function names
    wasm_u32(&s, (u32)fn.len);
    buf_put(&s, fn.p, fn.len);
    write_sec(out, 0, &s);
  }
}
