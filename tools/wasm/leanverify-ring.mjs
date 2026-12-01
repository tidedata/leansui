// The layout of the pool's SharedArrayBuffer (leanverify-pool.mjs writes it, leanverify-worker.mjs
// reads it), in 32-bit words from the start:
//
//   word 0          seq: bumped (and notified) each time jobs are published; idle workers wait on it
//   word 1          stop: set to make every worker leave its loop
//   words 16..      64 job slots of 8 words: state, op, id, header offset and length, data offset and
//                   length (byte offsets into the same buffer), spare
//   bytes 4096..    the arena: request headers and the data they go with (a bundle, a checkpoint),
//                   written once by the pool and read in place by every worker that needs them
//
// A slot goes free -> ready (pool) -> taken (the worker that won the compareExchange) -> done (that
// worker, once its result is posted) -> free (pool, when the result arrives).
export const RING = {
  seq: 0, stop: 1,
  slot0: 16, slots: 64, slotWords: 8,
  state: 0, op: 1, id: 2, hdrOff: 3, hdrLen: 4, dataOff: 5, dataLen: 6,
  free: 0, ready: 1, taken: 2, done: 3,
  ctlWords: 16 + 64 * 8,
  arena0: 4096,
};
