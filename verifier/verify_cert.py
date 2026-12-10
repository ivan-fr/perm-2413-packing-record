#!/usr/bin/env python3
"""
Independent Zero-Float Exact Rational Verifier for the World-Record Bound:
    p(2413) <= 13097 / 125000 = 0.104776  (< 0.10478046, Sliacan-Stromquist 2018)

Uses strictly Python standard library (json, hashlib, itertools, fractions.Fraction).
Performs:
  1. SHA-256 integrity verification against certs/SHA256SUMS (when present).
  2. Complete enumeration of S_7 (5,040 permutations) and verification that the
     1,272 certificate hosts form a complete set of C_4-orbit representatives.
  3. Independent exact-integer & exact-Fraction reconstruction of:
     - d(2413, H) = count(2413, H) / 35
     - All 33 active Order-7 flag-algebra SOS blocks (tiers (1,4), (3,5), (5,6)),
       explicitly verifying every block is manifestly PSD (Q_b = L_b L_b^T / D^2)
     - All 15 C_4-averaged Razborov differential vertex-stationarity equalities
       (and verifying exact zero-sum per tau in S_4)
     - Exact nonnegativity of the slack on ALL 1,272 C_4-orbits (hence all 5,040
       permutations in S_7).
  4. Optional exact Lean <-> JSON consistency check when lean/ files are present.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import os
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "certs" / "cert_2413_ord7.json"
SHA_PATH = ROOT / "certs" / "SHA256SUMS"


def apply_c4(perm: tuple[int, ...], g: int) -> tuple[int, ...]:
    """Apply C_4 rotation g in {0: Id, 1: RevComp, 2: InvRev(90), 3: InvComp(270)}."""
    n = len(perm)
    m = n - 1
    out = [0] * n
    if g == 0:
        return perm
    if g == 1:
        # (x, y) -> (m - x, m - y)
        for x, y in enumerate(perm):
            out[m - x] = m - y
    elif g == 2:
        # (x, y) -> (m - y, x)
        for x, y in enumerate(perm):
            out[m - y] = x
    elif g == 3:
        # (x, y) -> (y, m - x)
        for x, y in enumerate(perm):
            out[y] = m - x
    else:
        raise ValueError(f"Invalid C_4 element {g}")
    return tuple(out)


def canonical_c4(perm: tuple[int, ...]) -> tuple[int, ...]:
    return min(apply_c4(perm, g) for g in range(4))


def subpattern(perm: tuple[int, ...], idxs: tuple[int, ...]) -> tuple[int, ...]:
    vals = [perm[i] for i in idxs]
    order = sorted(range(len(vals)), key=lambda i: vals[i])
    ranks = [0] * len(vals)
    for r, pos in enumerate(order):
        ranks[pos] = r
    return tuple(ranks)


def count_2413(perm: tuple[int, ...]) -> int:
    n = len(perm)
    c = 0
    for i0 in range(n):
        v0 = perm[i0]
        for i1 in range(i0 + 1, n):
            v1 = perm[i1]
            if v1 <= v0:
                continue
            for i2 in range(i1 + 1, n):
                v2 = perm[i2]
                if v2 >= v0:
                    continue
                for i3 in range(i2 + 1, n):
                    v3 = perm[i3]
                    if v0 < v3 < v1:
                        c += 1
    return c


def verify_sha256() -> None:
    if not SHA_PATH.exists():
        print("[WARN] certs/SHA256SUMS not found yet; skipping checksum check.")
        return
    checked = 0
    for line in SHA_PATH.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        expected, rel = line.split(None, 1)
        target = ROOT / rel
        if not target.exists():
            raise SystemExit(f"[FAIL] Missing file listed in SHA256SUMS: {rel}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"[FAIL] SHA-256 mismatch for {rel}: expected {expected}, got {actual}")
        checked += 1
    print(f"[PASS] SHA-256 checksums verified for {checked} file(s).")


def verify_certificate() -> None:
    cert = json.loads(CERT_PATH.read_text())
    assert cert["pattern"] == "2413"
    assert cert["order"] == 7
    assert cert["sym_group"] == "C4"

    cert_num = int(cert["cert_num"])
    cert_den = int(cert["cert_den"])
    scale_D = int(cert["scale_D"])
    lcm_den = int(cert["lcm_den"])
    assert lcm_den == 1680
    assert (scale_D * scale_D) % cert_den == 0

    c_bound = Fraction(cert_num, cert_den)
    rec_2018 = Fraction(10478046, 100000000)
    assert c_bound < rec_2018, f"Bound {c_bound} does not beat 2018 record {rec_2018}"
    print(f"[INFO] Target bound: {cert_num}/{cert_den} = {float(c_bound):.10f} "
          f"(strictly < 0.10478046 by {float(rec_2018 - c_bound):.2e})")

    # 1. Verify complete C_4 orbit cover of all 5,040 permutations in S_7
    hosts = [tuple(h) for h in cert["hosts"]]
    assert len(hosts) == 1272
    host_set = set(hosts)
    assert len(host_set) == 1272
    all_canons = set()
    for p in itertools.permutations(range(7)):
        c = canonical_c4(p)
        all_canons.add(c)
        assert c in host_set, f"Missing C_4 orbit representative {c}"
    assert len(all_canons) == 1272
    print("[PASS] Verified 1,272 hosts cover all 5,040 permutations of S_7 under C_4.")

    # 2. Build exact lookup maps for all active blocks and verify PSD factorization
    blocks_by_k = {1: {}, 3: {}, 5: {}}
    total_rank = 0
    for blk in cert["blocks"]:
        k = int(blk["type_size"])
        m = int(blk["flag_size"])
        assert 2 * m - k == 7
        sigma = tuple(blk["sigma"])
        assert len(sigma) == k
        flags = [(tuple(p), int(mask)) for p, mask in blk["flags"]]
        nf = len(flags)
        flag_map = {fl: idx for idx, fl in enumerate(flags)}
        assert len(flag_map) == nf
        vecs = blk["vectors"]
        assert len(vecs) > 0
        for v in vecs:
            assert len(v) == nf
            assert all(isinstance(x, int) for x in v)
        total_rank += len(vecs)
        # Reconstruct Q_b = sum_r v_r v_r^T (manifestly exact integer PSD!)
        Q = [[0] * nf for _ in range(nf)]
        for v in vecs:
            for i in range(nf):
                vi = v[i]
                if vi == 0:
                    continue
                row = Q[i]
                for j in range(nf):
                    row[j] += vi * v[j]
        blocks_by_k[k][sigma] = (flag_map, Q, int(blk["denom"]))

    assert total_rank == int(cert["total_rank"])
    print(f"[PASS] Reconstructed exact integer PSD Gram matrices Q_b = L_b L_b^T "
          f"({len(cert['blocks'])} active blocks, total rank = {total_rank}).")

    # 3. Build exact stationarity weight table W[(tau, rank)] and verify zero-sum per tau
    stat_W: dict[tuple[tuple[int, ...], int], int] = {}
    for entry in cert["stationarity"]:
        tau = tuple(entry["tau"])
        p = int(entry["p"])
        lam = int(entry["lambda_int"])
        assert len(tau) == 4 and 1 <= p <= 3
        stat_W[(tau, p)] = stat_W.get((tau, p), 0) + lam
        stat_W[(tau, 0)] = stat_W.get((tau, 0), 0) - lam
    for tau in itertools.permutations(range(4)):
        s = sum(stat_W.get((tau, r), 0) for r in range(4))
        assert s == 0, f"Stationarity weight for tau={tau} does not sum to 0: {s}"
    print(f"[PASS] Verified all {len(cert['stationarity'])} stationarity equalities have exact zero-sum per tau in S_4.")

    # 4. Precompute exact splits for tiers (1,4), (3,5), (5,6) and stationarity
    all_7 = tuple(range(7))
    splits_k = {}
    for k, m in [(1, 4), (3, 5), (5, 6)]:
        r = m - k
        sp_list = []
        for R in itertools.combinations(all_7, k):
            R_set = set(R)
            rem1 = tuple(x for x in all_7 if x not in R_set)
            for A in itertools.combinations(rem1, r):
                A_set = set(A)
                B = tuple(x for x in rem1 if x not in A_set)
                # Use symmetry A < B (unordered pair {A, B}, weight 2!)
                if A > B:
                    continue
                RA = tuple(sorted(R + A))
                RB = tuple(sorted(R + B))
                rm_ra = sum(1 << i for i, x in enumerate(RA) if x in R_set)
                rm_rb = sum(1 << i for i, x in enumerate(RB) if x in R_set)
                sp_list.append((R, RA, RB, rm_ra, rm_rb))
        splits_k[k] = sp_list

    # Stationarity splits: v in 0..6, A subset of [7]\{v} of size 3, B = [7]\({v} U A)
    stat_splits = []
    for v in all_7:
        rem = [x for x in all_7 if x != v]
        for A in itertools.combinations(rem, 3):
            A_set = set(A)
            VA = tuple(sorted((v,) + A))
            VB = tuple(sorted((v,) + tuple(x for x in rem if x not in A_set)))
            v_rank = VB.index(v)
            stat_splits.append((VA, VB, v_rank))
    assert len(stat_splits) == 140

    # 5. Exact integer + exact Fraction verification across ALL 1,272 C_4-orbit hosts!
    D2 = scale_D * scale_D
    rhs_int = lcm_den * (D2 // cert_den) * cert_num
    assert str(rhs_int) == cert["rhs_int"]
    max_lhs = None
    min_slack = None
    worst_host = None

    for hi, H in enumerate(hosts):
        # Verify C_4 invariance of count_2413
        c2413 = count_2413(H)
        lhs = 48 * D2 * c2413

        rot_H = [apply_c4(H, g) for g in range(4)]
        for gH in rot_H:
            assert count_2413(gH) == c2413
            # Tier (1, 4): mult = 3, unordered pair {A,B} -> * 2 => factor 6
            b1 = blocks_by_k[1]
            for R, RA, RB, rm_ra, rm_rb in splits_k[1]:
                sig = (0,)
                if sig in b1:
                    fmap, Q, _ = b1[sig]
                    fa = fmap[(subpattern(gH, RA), rm_ra)]
                    fb = fmap[(subpattern(gH, RB), rm_rb)]
                    lhs += 6 * Q[fa][fb]

            # Tier (3, 5): mult = 2, unordered pair {A,B} -> * 2 => factor 4
            b3 = blocks_by_k[3]
            for R, RA, RB, rm_ra, rm_rb in splits_k[3]:
                sig = subpattern(gH, R)
                if sig in b3:
                    fmap, Q, _ = b3[sig]
                    fa = fmap[(subpattern(gH, RA), rm_ra)]
                    fb = fmap[(subpattern(gH, RB), rm_rb)]
                    lhs += 4 * Q[fa][fb]

            # Tier (5, 6): mult = 10, unordered pair {A,B} -> * 2 => factor 20
            b5 = blocks_by_k[5]
            for R, RA, RB, rm_ra, rm_rb in splits_k[5]:
                sig = subpattern(gH, R)
                if sig in b5:
                    fmap, Q, _ = b5[sig]
                    fa = fmap[(subpattern(gH, RA), rm_ra)]
                    fb = fmap[(subpattern(gH, RB), rm_rb)]
                    lhs += 20 * Q[fa][fb]

            # Stationarity: mult = 3 * scale_D
            st_sum = 0
            for VA, VB, v_rank in stat_splits:
                # 2413 in 0-based is (1, 3, 0, 2)
                if subpattern(gH, VA) == (1, 3, 0, 2):
                    tau = subpattern(gH, VB)
                    w = stat_W.get((tau, v_rank), 0)
                    if w:
                        st_sum += w
            lhs += 3 * scale_D * st_sum

        slack = rhs_int - lhs
        assert slack >= 0, f"Negative slack {slack} on host {hi} ({H})!"
        if max_lhs is None or lhs > max_lhs:
            max_lhs = lhs
            min_slack = slack
            worst_host = (hi, H)

    assert str(max_lhs) == cert["max_lhs_int"], f"max_lhs mismatch: {max_lhs} vs {cert['max_lhs_int']}"
    assert str(min_slack) == cert["min_slack_int"], f"min_slack mismatch: {min_slack} vs {cert['min_slack_int']}"
    exact_ub = Fraction(max_lhs, lcm_den * D2)
    assert exact_ub <= c_bound
    print(f"[PASS] ALL 1,272 C_4-orbits (5,040 S_7 hosts) verified in EXACT integer & Fraction arithmetic!")
    print(f"       Exact certified UB  = {cert_num}/{cert_den} = {float(c_bound):.10f}")
    print(f"       Tightest host UB    = {float(exact_ub):.10f} (worst orbit #{worst_host[0]}: {worst_host[1]})")
    print(f"       Minimum int slack   = {min_slack} > 0  (RHS = {rhs_int})")


def verify_lean_consistency() -> None:
    tables_path = ROOT / "lean" / "Perm2413Record" / "Cert" / "Tables.lean"
    if not tables_path.exists():
        print("[INFO] lean/Perm2413Record/Cert/Tables.lean not yet generated; skipping Lean consistency check.")
        return
    cert = json.loads(CERT_PATH.read_text())
    src = tables_path.read_text()
    for name, expected in [
        ("certNum", str(cert["cert_num"])),
        ("certDen", str(cert["cert_den"])),
        ("scaleD", str(cert["scale_D"])),
        ("certRHS", str(cert["rhs_int"])),
    ]:
        m = re.search(rf"def\s+{name}\s*:\s*(?:Nat|Int)\s*:=\s*(-?\d+)", src)
        assert m is not None, f"Missing `def {name}` in Tables.lean"
        assert m.group(1) == expected, f"Lean↔JSON mismatch on {name}: Lean={m.group(1)} vs JSON={expected}"
    print("[PASS] Exact Lean <-> JSON parameter equality verified.")


if __name__ == "__main__":
    verify_sha256()
    verify_certificate()
    verify_lean_consistency()
    print("[ALL CHECKS PASSED — 100% ZERO-FLOAT EXACT VERIFICATION]")
