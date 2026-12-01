#!/usr/bin/env python3
"""Prints the end-of-epoch certified checkpoint summaries held in a local corpus.

Runs where the corpus is (read-only):

    SUI_CORPUS=/path/to/corpus python3 tools/epochs/corpus_eoe.py > eoe-corpus.txt

For every finished epoch in $SUI_CORPUS/epochs.jsonl it reads the head of
chk/<last>.chk (0x01 ++ BCS(CheckpointData)), finds the CheckpointSummary and the
AuthorityQuorumSignInfo after it, and prints one line:

    <epoch> <seq> <summary hex> <signature-info hex>

Nothing here is trusted: the client checks every certificate from the genesis committee on.
"""
import json
import os
import sys

CORPUS = os.environ.get("SUI_CORPUS", os.path.expanduser("~/sui-corpus"))


def uleb(b, i):
    v = 0
    s = 0
    while True:
        x = b[i]
        i += 1
        v |= (x & 0x7F) << s
        s += 7
        if x < 0x80:
            return v, i


def digest(b, i):
    if b[i] != 32:
        raise ValueError("digest length %d at %d" % (b[i], i))
    return i + 33


def commitments(b, i):
    n, i = uleb(b, i)
    for _ in range(n):
        v, i = uleb(b, i)
        if v > 1:
            raise ValueError("commitment variant %d" % v)
        i = digest(b, i)
    return i


def summary_end(b, i):
    """End of the CheckpointSummary at i, and whether it has end-of-epoch data."""
    i += 24  # epoch, sequence_number, network_total_transactions
    i = digest(b, i)  # content_digest
    t = b[i]
    i += 1
    if t == 1:
        i = digest(b, i)  # previous_digest
    i += 32 + 8  # epoch_rolling_gas_cost_summary, timestamp_ms
    i = commitments(b, i)
    t = b[i]
    i += 1
    eoe = t == 1
    if eoe:
        n, i = uleb(b, i)
        for _ in range(n):
            if b[i] != 96:
                raise ValueError("committee key length")
            i += 105
        i += 8  # next_epoch_protocol_version
        i = commitments(b, i)
    n, i = uleb(b, i)  # version_specific_data
    return i + n, eoe


def sig_end(b, i):
    i += 8 + 48
    n, i = uleb(b, i)
    return i + n


def main():
    epochs = [json.loads(l) for l in open(os.path.join(CORPUS, "epochs.jsonl")) if l.strip()]
    missing = 0
    for e in epochs:
        last = e.get("last")
        if last is None:
            continue
        path = os.path.join(CORPUS, "chk", "%d.chk" % last)
        try:
            with open(path, "rb") as f:
                b = f.read(1 << 17)
        except OSError:
            missing += 1
            sys.stderr.write("no %s\n" % path)
            continue
        if b[0] != 1:
            raise ValueError("%s: not a blob" % path)
        s_end, eoe = summary_end(b, 1)
        epoch = int.from_bytes(b[1:9], "little")
        seq = int.from_bytes(b[9:17], "little")
        if not eoe or epoch != e["epoch"] or seq != last:
            raise ValueError("%s: epoch %d seq %d eoe %s" % (path, epoch, seq, eoe))
        g_end = sig_end(b, s_end)
        sys.stdout.write("%d %d %s %s\n" % (epoch, seq, b[1:s_end].hex(), b[s_end:g_end].hex()))
    sys.stderr.write("%d epochs, %d missing\n" % (len(epochs), missing))


main()
