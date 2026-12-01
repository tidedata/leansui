#!/usr/bin/env python3
"""Finds and extracts the end-of-epoch checkpoints the corpus does not have, from the public bucket.

    python3 -I tools/epochs/bucket_eoe.py FIRST_EPOCH FIRST_SEQ CACHE_DIR > eoe-bucket.txt

FIRST_SEQ is the first checkpoint of FIRST_EPOCH (from data/epochs.tsv). For each epoch from
there on, it bisects https://checkpoints.mainnet.sui.io/<seq>.binpb.zst for the first checkpoint
of the next epoch (the epoch is read by `epochs info`, built with `lake build epochs`), and prints
the last checkpoint of the epoch as `epochs extract` does:

    <epoch> <seq> <summary hex> <signature-info hex>

It stops at the epoch still open (the tip's). Downloads are kept in CACHE_DIR. The bucket keeps
30 days, so FIRST_SEQ must be younger than that. Nothing fetched is trusted: the client verifies
every certificate.
"""
import os
import subprocess
import sys

BUCKET = "https://checkpoints.mainnet.sui.io"
EPOCHS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".lake", "build", "bin", "epochs")
PER_EPOCH = 356000  # about 4.1 checkpoints a second for 24 hours


def fetch(cache, seq):
    """Path of <seq>.binpb.zst in the cache, or None if the bucket does not have it."""
    path = os.path.join(cache, "%d.binpb.zst" % seq)
    if os.path.exists(path):
        return path
    tmp = path + ".part"
    code = subprocess.run(
        ["curl", "-s", "-o", tmp, "-w", "%{http_code}", "--retry", "3", "%s/%d.binpb.zst" % (BUCKET, seq)],
        capture_output=True, text=True).stdout.strip()
    if code == "404":
        os.remove(tmp)
        return None
    if code != "200":
        raise RuntimeError("GET %d: HTTP %s" % (seq, code))
    os.rename(tmp, path)
    return path


def epoch_of(cache, seq):
    """The epoch of checkpoint seq, or None when the bucket has no such checkpoint (yet)."""
    path = fetch(cache, seq)
    if path is None:
        return None
    out = subprocess.run([EPOCHS, "info", path], capture_output=True, text=True, check=True).stdout.split()
    if int(out[0]) != seq:
        raise RuntimeError("%s holds checkpoint %s" % (path, out[0]))
    return int(out[1])


def main():
    epoch, first, cache = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    os.makedirs(cache, exist_ok=True)
    if epoch_of(cache, first) != epoch:
        raise RuntimeError("checkpoint %d is not in epoch %d" % (first, epoch))
    requests = 0
    while True:
        # lo is in `epoch`; find hi in a later epoch, then bisect
        lo, hi, step = first, None, PER_EPOCH - 4000
        while hi is None:
            e = epoch_of(cache, lo + step)
            requests += 1
            if e is None:
                # past the tip: is the epoch still open?
                tip_lo, tip_hi = lo, lo + step
                while tip_hi - tip_lo > 1:
                    mid = (tip_lo + tip_hi) // 2
                    requests += 1
                    if epoch_of(cache, mid) is None:
                        tip_hi = mid
                    else:
                        tip_lo = mid
                if epoch_of(cache, tip_lo) == epoch:
                    sys.stderr.write("epoch %d is open (tip %d); %d requests\n" % (epoch, tip_lo, requests))
                    return
                step = tip_lo - lo
                continue
            if e == epoch:
                lo, step = lo + step, 8000
            else:
                hi = lo + step
        while hi - lo > 1:
            mid = (lo + hi) // 2
            requests += 1
            if epoch_of(cache, mid) == epoch:
                lo = mid
            else:
                hi = mid
        line = subprocess.run([EPOCHS, "extract", fetch(cache, lo)], capture_output=True, text=True, check=True).stdout
        if not line.startswith("%d %d " % (epoch, lo)):
            raise RuntimeError("checkpoint %d does not end epoch %d" % (lo, epoch))
        sys.stdout.write(line)
        sys.stdout.flush()
        sys.stderr.write("epoch %d ends at %d\n" % (epoch, lo))
        epoch, first = epoch + 1, hi


main()
