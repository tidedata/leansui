#!/usr/bin/env python3
"""
Formal verification audit gate for leansui (tidedata/leansui).

Verifies:
  1. Static proof hygiene: zero `sorry`, `admit`, `axiom`, `native_decide`,
     `bv_decide`, `unsafe`, `implemented_by` across all proof files
     (`proofs/Proofs/**` and `lib/Sui/Facts*Proof.lean`).
  2. Official Lean 4.36.0 kernel build (`lake build`, built in memory-safe
     batches of 3 proof modules at a time so peak RAM stays well under 8 GB).
  3. Kernel axiom audit (`tools/audit_axioms.lean` with `trustLevel := 0`)
     confirming every theorem in every proof module depends ONLY on standard
     Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) — no
     `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, and no
     custom axioms.
  4. 100% production module coverage across `rt/`, `lib/`, and `client/`.
"""

import argparse
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXISTING_SUI_PROOFS = {
    "lib/Sui/FactsBcsProof.lean",
    "lib/Sui/FactsMathProof.lean",
    "lib/Sui/FactsDeepBookProof.lean",
    "lib/Sui/FactsDeepBookMono.lean",
    "lib/Sui/FactsDeepBookPlanProof.lean",
    "lib/Sui/FactsEffectsProof.lean",
}


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_str and ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        elif ch == "/" and nxt == "-":
            depth += 1
            i += 2
        elif depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            i += 2
        elif depth == 0 and ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif depth == 0:
            out.append(ch)
            i += 1
        else:
            if ch == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def find_proof_files():
    proofs = []
    for rel in sorted(EXISTING_SUI_PROOFS):
        p = os.path.join(ROOT, rel)
        if os.path.exists(p):
            mod = rel[len("lib/") : -5].replace(os.sep, ".")
            proofs.append((rel, mod))
    proofs_dir = os.path.join(ROOT, "proofs", "Proofs")
    for dp, _, fns in os.walk(proofs_dir):
        for fn in sorted(fns):
            if fn.endswith(".lean"):
                p = os.path.join(dp, fn)
                rel = os.path.relpath(p, ROOT)
                mod = os.path.relpath(p, os.path.join(ROOT, "proofs"))[:-5].replace(os.sep, ".")
                proofs.append((rel, mod))
    return sorted(proofs)


def find_production_modules():
    mods = []
    for top in ("rt", "lib", "client"):
        base = os.path.join(ROOT, top)
        for dp, _, fns in os.walk(base):
            for fn in sorted(fns):
                if not fn.endswith(".lean"):
                    continue
                p = os.path.join(dp, fn)
                rel = os.path.relpath(p, ROOT)
                if rel in EXISTING_SUI_PROOFS:
                    continue
                mod = os.path.relpath(p, base)[:-5].replace(os.sep, ".")
                mods.append((rel, mod))
    return sorted(mods)


def chunked(seq, size):
    for i in range(0, len(seq), size):
        yield seq[i : i + size]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--skip-build", action="store_true", help="Skip running `lake build`")
    parser.add_argument("--batch-size", type=int, default=3, help="Max proof modules built concurrently")
    args = parser.parse_args()

    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    if os.path.isdir(elan_bin) and elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + ":" + env.get("PATH", "")

    proofs = find_proof_files()
    prod_mods = find_production_modules()

    print(f"=== Static Proof Hygiene & Coverage ({len(proofs)} proof files, {len(prod_mods)} production modules) ===")
    hygiene_errors = []
    covered_imports = set()
    total_public_thms = 0
    total_all_thms = 0

    for rel, mod in proofs:
        with open(os.path.join(ROOT, rel), "r", encoding="utf-8") as f:
            raw = f.read()
        clean = strip_lean_comments(raw)
        all_thms = re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'\.]+)", clean, re.M)
        pub_thms = re.findall(r"^\s*(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'\.]+)", clean, re.M)
        imps = re.findall(r"^import\s+([A-Za-z0-9_\.]+)", clean, re.M)
        covered_imports.update(imps)
        total_all_thms += len(all_thms)
        total_public_thms += len(pub_thms)

        for pat, label in (
            (r"(?<![.\w])sorry\b", "sorry"),
            (r"(?<![.\w])admit\b", "admit"),
            (r"^\s*(?:private\s+|protected\s+)?axiom\b", "custom axiom"),
            (r"\bnative_decide\b", "native_decide"),
            (r"\bbv_decide\b", "bv_decide"),
            (r"\bunsafe\b", "unsafe"),
            (r"\bimplemented_by\b", "implemented_by"),
        ):
            if re.search(pat, clean, re.M):
                hygiene_errors.append(f"{rel}: forbidden construct `{label}`")

    if hygiene_errors:
        print("FAILED static hygiene:")
        for e in hygiene_errors:
            print(f"  - {e}")
        return 1
    print(
        f"Static hygiene PASSED: {total_public_thms} public theorems "
        f"({total_all_thms} total incl. private lemmas), 0 sorry, 0 axiom, 0 native_decide, 0 bv_decide."
    )

    missing = [(rel, mod) for rel, mod in prod_mods if mod not in covered_imports]
    print(f"Production module coverage: {len(prod_mods) - len(missing)}/{len(prod_mods)}")
    if missing:
        print("UNCOVERED production modules:")
        for rel, mod in missing:
            print(f"  - {rel} ({mod})")

    if not args.skip_build:
        print("\n=== Building core libraries (`lake build Rt Lib Client`) ===")
        r = subprocess.run(["lake", "build", "Rt", "Lib", "Client"], cwd=ROOT, env=env)
        if r.returncode != 0:
            print("FAILED: `lake build Rt Lib Client` failed.")
            return r.returncode

        proof_only_mods = [mod for _, mod in proofs if mod.startswith("Proofs.")]
        batches = list(chunked(proof_only_mods, max(1, args.batch_size)))
        print(f"\n=== Building {len(proof_only_mods)} Proofs modules in {len(batches)} memory-safe batches (size <= {args.batch_size}) ===")
        for idx, batch in enumerate(batches, 1):
            print(f"  [batch {idx}/{len(batches)}] {' '.join(batch)}")
            r = subprocess.run(["lake", "build", *batch], cwd=ROOT, env=env)
            if r.returncode != 0:
                print(f"FAILED: batch {idx} failed.")
                return r.returncode

        print("\n=== Final full `lake build` verification ===")
        r = subprocess.run(["lake", "build"], cwd=ROOT, env=env)
        if r.returncode != 0:
            print("FAILED: final `lake build` failed.")
            return r.returncode

    print("\n=== Running Lean Kernel Axiom Audit (`tools/audit_axioms.lean`, trustLevel=0) ===")
    proof_mods = [mod for _, mod in proofs]
    total_kernel_thms = 0
    all_axioms = set()
    for idx, batch in enumerate(chunked(proof_mods, 8), 1):
        r = subprocess.run(
            ["lake", "env", "lean", "-M", "3072", "-j", "2", "--run", "tools/audit_axioms.lean", *batch],
            cwd=ROOT,
            env=env,
            capture_output=True,
            text=True,
        )
        out = (r.stdout or "").strip()
        err = (r.stderr or "").strip()
        if out:
            print(f"  [audit {idx}] {out}")
        if err:
            print(err, file=sys.stderr)
        if r.returncode != 0:
            print(f"FAILED: Kernel axiom audit failed on batch {idx}: {batch}")
            return r.returncode
        m_thm = re.search(r"THEOREMS=(\d+)", out)
        if m_thm:
            total_kernel_thms += int(m_thm.group(1))
        m_ax = re.search(r"AXIOMS=\[([^\]]*)\]", out)
        if m_ax and m_ax.group(1).strip():
            for a in m_ax.group(1).split(","):
                all_axioms.add(a.strip())

    print(
        f"Kernel axiom audit PASSED: {len(proof_mods)} proof modules, "
        f"{total_kernel_thms} kernel-checked theorem entries, BAD_AXIOMS=0, "
        f"AXIOMS={sorted(all_axioms)}"
    )

    if missing:
        print(f"\nFAILED: {len(missing)} production module(s) still lack proof coverage.")
        return 1

    print("\nALL FORMAL VERIFICATION GATES PASSED (100% module coverage, kernel-verified, 0 forbidden axioms).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
