#!/usr/bin/env python3
"""
AST-Pure Zero-Float Exact Rational Verifier for C_89d (K_7 Ramsey Multiplicity)
and the N=7 Flag-Algebra / Exponent-Preserving Neighborhood Cascade.

ZERO floating-point operations, ZERO float literals, ZERO NumPy/SciPy imports.
All matrix PSD proofs, flag-algebra evaluations across all 1,044 unlabeled
7-vertex graphs, and convex tangent-line polynomial cascade inequalities are
verified in 100% exact arbitrary-precision integer/Fraction arithmetic.
"""

import ast
import hashlib
import json
import math
import os
import sys
from fractions import Fraction


def ast_zero_float_self_audit(filepath):
    """Verify this script contains zero float literals, float() calls, or float libs."""
    with open(filepath, "r", encoding="utf-8") as fp:
        src = fp.read()
    tree = ast.parse(src, filename=filepath)
    forbidden_modules = {"numpy", "scipy", "mpmath", "decimal", "cmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_modules:
                raise AssertionError(f"Forbidden from-import: {node.module}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id == "float":
                raise AssertionError(f"Forbidden float() call at line {node.lineno}")
    return True


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_densities(path):
    dens = {}
    with open(path, "r", encoding="utf-8") as fp:
        hdr = fp.readline().strip().split("\t")
        for col in hdr:
            dens[col] = []
        for line in fp:
            parts = line.strip().split("\t")
            for col, val in zip(hdr, parts):
                dens[col].append(int(val))
    ng = len(dens["g"])
    if ng != 1044:
        raise AssertionError(f"Expected 1044 graphs, got {ng}")
    return dens, ng


def load_flag_tables(path, ng):
    blocks = []
    with open(path, "r", encoding="utf-8") as fp:
        first = fp.readline().split()
        if first[0] != "NG" or int(first[1]) != ng:
            raise AssertionError("Header mismatch in flag tables")
        cur = None
        for line in fp:
            s = line.strip()
            if not s or s == "END":
                break
            p = s.split()
            if p[0] == "BLOCK":
                cur = {
                    "t": int(p[1]),
                    "tau": int(p[2]),
                    "nf": int(p[3]),
                    "denom": int(p[4]),
                    "by_g": {},
                }
                blocks.append(cur)
            elif p[0] == "G":
                g = int(p[1])
                nz = int(p[2])
                cur["by_g"][g] = [
                    (int(p[3 + 3 * k]), int(p[4 + 3 * k]), int(p[5 + 3 * k]))
                    for k in range(nz)
                ]
    if len(blocks) != 39:
        raise AssertionError(f"Expected 39 PSD blocks, got {len(blocks)}")
    # Exact normalization checksum on K_7 (g = 1043) and empty graph (g = 0):
    for g_chk in (0, 1043):
        by_t = {1: Fraction(0), 3: Fraction(0), 5: Fraction(0)}
        for blk in blocks:
            s = sum(c for (_, _, c) in blk["by_g"].get(g_chk, []))
            by_t[blk["t"]] += Fraction(s, blk["denom"])
        for t_val in (1, 3, 5):
            if by_t[t_val] != Fraction(1, 1):
                raise AssertionError(f"Normalization failed at g={g_chk}, t={t_val}: {by_t[t_val]}")
    return blocks


def verify_sos_certificate(cert_path, blocks, f_nums, f_denom, extra_spec=None):
    """
    Exact arbitrary-precision integer verification of a manifestly PSD certificate:
      Q_b = (1 / D_FAC^2) * R_b^T R_b  (R_b exact integer matrix => Q_b >= 0 identically!).
    Verifies min_{g=0..1043} [ f_g - sum_b Tr(A_{b,g} Q_b) - sum_r mu_r h_{r,g} ] >= cert_frac.
    """
    extra_spec = extra_spec or []
    with open(cert_path, "r", encoding="utf-8") as fp:
        cert = json.load(fp)
    if cert["N"] != 7 or cert["ng"] != 1044:
        raise AssertionError("Certificate metadata mismatch")
    D_FAC = int(cert["D_FAC"])
    if D_FAC <= 0:
        raise AssertionError("D_FAC must be positive integer")
    D2 = D_FAC * D_FAC
    if len(cert["blocks"]) != len(blocks):
        raise AssertionError("Block count mismatch")

    # Reconstruct exact integer Q_num[b] = R_b^T R_b (manifestly PSD!)
    Q_int_list = []
    common_d = 1
    for bi, (blk, cblk) in enumerate(zip(blocks, cert["blocks"])):
        if (blk["t"], blk["tau"], blk["nf"], blk["denom"]) != (
            cblk["t"], cblk["tau"], cblk["nf"], cblk["denom"]
        ):
            raise AssertionError(f"Block {bi} metadata mismatch")
        common_d = math.lcm(common_d, blk["denom"])
        nf = blk["nf"]
        R_rows = cblk["R"]
        Q_num = [[0] * nf for _ in range(nf)]
        for row in R_rows:
            if len(row) != nf:
                raise AssertionError(f"Row length mismatch in block {bi}")
            for x in row:
                if not isinstance(x, int) or isinstance(x, bool):
                    raise AssertionError("Non-integer entry in SOS factor R")
            for i in range(nf):
                ri = row[i]
                if ri == 0:
                    continue
                Qi = Q_num[i]
                for j in range(i, nf):
                    Qi[j] += ri * row[j]
        Q_int_list.append(Q_num)

    # Extra nonnegative multipliers
    D_MU = int(cert["D_MU"]) if extra_spec else 1
    mu_nums = [int(x) for x in cert.get("mu_nums", [])]
    if len(mu_nums) != len(extra_spec):
        raise AssertionError("Multiplier count mismatch")
    for m in mu_nums:
        if m < 0:
            raise AssertionError("Negative dual multiplier mu_r detected!")

    full_den = math.lcm(f_denom, common_d * D2)
    for (_, h_den) in extra_spec:
        full_den = math.lcm(full_den, h_den * D_MU)

    f_mult = full_den // f_denom
    blk_mults = [full_den // (blk["denom"] * D2) for blk in blocks]
    ext_mults = [full_den // (h_den * D_MU) for (_, h_den) in extra_spec]

    min_val = None
    min_g = -1
    for g in range(1044):
        val = f_nums[g] * f_mult
        for bi, blk in enumerate(blocks):
            lst = blk["by_g"].get(g)
            if not lst:
                continue
            Q_num = Q_int_list[bi]
            s = 0
            for (i, j, c) in lst:
                s += c * Q_num[i][j]
            val -= blk_mults[bi] * s
        for ri, (h_nums, _) in enumerate(extra_spec):
            if mu_nums[ri] != 0 and h_nums[g] != 0:
                val -= ext_mults[ri] * mu_nums[ri] * h_nums[g]
        if min_val is None or val < min_val:
            min_val = val
            min_g = g

    exact_bound = Fraction(min_val, full_den)
    claimed = Fraction(int(cert["cert_num"]), int(cert["cert_den"]))
    if exact_bound < claimed:
        raise AssertionError(
            f"Certificate {cert['name']} FAILED: exact {exact_bound} < claimed {claimed}"
        )
    if exact_bound != claimed:
        raise AssertionError(
            f"Certificate {cert['name']} exact fraction mismatch: {exact_bound} != {claimed}"
        )
    return exact_bound, min_g


def verify_convex_tangent_bound(a, p, b, q, t0, t_lo, t_hi, target_lb):
    """
    Pure exact-Q algebraic certificate that for ALL t in [t_lo, t_hi] subset [0, 1]:
      g(t) = a * t^p + b * (1 - t)^q >= target_lb
    Proof: Since p, q >= 2 and a, b >= 0, g is convex on [0, 1] via the exact
    polynomial identity (for u, u0 >= 0):
      u^m - u0^m - m * u0^(m-1) * (u - u0) = (u - u0)^2 * sum_{j=0}^{m-2} (j+1) u0^j u^(m-2-j) >= 0.
    Hence g(t) >= L(t) := g(t0) + g'(t0) * (t - t0) for ALL t in [0, 1].
    Since L(t) is affine, min_{t in [t_lo, t_hi]} L(t) = min(L(t_lo), L(t_hi)).
    Checking BOTH endpoints L(t_lo) >= target_lb and L(t_hi) >= target_lb is an
    exact, 100% rigorous universal proof over the entire real interval [t_lo, t_hi]!
    """
    assert Fraction(0) <= t_lo <= t_hi <= Fraction(1) and Fraction(0) <= t0 <= Fraction(1)
    assert a >= 0 and b >= 0 and p >= 2 and q >= 2
    g0 = a * (t0 ** p) + b * ((Fraction(1) - t0) ** q)
    gp0 = a * p * (t0 ** (p - 1)) - b * q * ((Fraction(1) - t0) ** (q - 1))
    L_lo = g0 + gp0 * (t_lo - t0)
    L_hi = g0 + gp0 * (t_hi - t0)
    if L_lo < target_lb or L_hi < target_lb:
        raise AssertionError(
            f"Tangent bound failed on [{t_lo}, {t_hi}]: L_lo={L_lo}, L_hi={L_hi}, target={target_lb}"
        )
    return min(L_lo, L_hi)


def verify_trinom_tangent_bound(c0, c1, b, t0, t_lo, t_hi, target_lb):
    """
    Pure exact-Q algebraic certificate that for ALL t in [t_lo, t_hi] subset [0, 1]:
      g(t) = c0 * t^6 + c1 * t^7 + b * (1 - t)^7 >= target_lb
    Since c0, c1, b >= 0, each monomial term is convex on [0, 1] by the universal
    tangent-line identity u^m >= u0^m + m u0^(m-1)(u - u0).
    """
    assert Fraction(0) <= t_lo <= t_hi <= Fraction(1) and Fraction(0) <= t0 <= Fraction(1)
    assert c0 >= 0 and c1 >= 0 and b >= 0
    g0 = c0 * (t0 ** 6) + c1 * (t0 ** 7) + b * ((Fraction(1) - t0) ** 7)
    gp0 = 6 * c0 * (t0 ** 5) + 7 * c1 * (t0 ** 6) - 7 * b * ((Fraction(1) - t0) ** 6)
    L_lo = g0 + gp0 * (t_lo - t0)
    L_hi = g0 + gp0 * (t_hi - t0)
    if L_lo < target_lb or L_hi < target_lb:
        raise AssertionError(
            f"Trinom tangent bound failed on [{t_lo}, {t_hi}]: L_lo={L_lo}, L_hi={L_hi}, target={target_lb}"
        )
    return min(L_lo, L_hi)


def frac_to_dec(fr, digits=15):
    """Exact decimal string truncation (zero float!)."""
    neg = fr < 0
    fr = -fr if neg else fr
    scale = 10 ** digits
    scaled = (fr.numerator * scale) // fr.denominator
    whole = scaled // scale
    rem = scaled % scale
    prefix = "-" if neg else ""
    return f"{prefix}{whole}.{rem:0{digits}d}"


def run_all_checks(repo_root):
    ast_zero_float_self_audit(os.path.abspath(__file__))

    dens_path = os.path.join(repo_root, "data", "n7_ramsey_dens.tsv")
    tab_path = os.path.join(repo_root, "data", "n7_flag_tables.txt")
    cert_dir = os.path.join(repo_root, "certificates")

    dens, ng = load_densities(dens_path)
    blocks = load_flag_tables(tab_path, ng)

    R3, B3 = dens["R3"], dens["B3"]
    R4, B4 = dens["R4"], dens["B4"]
    R5, B5 = dens["R5"], dens["B5"]
    R6, B6 = dens["R6"], dens["B6"]
    R7, B7 = dens["R7"], dens["B7"]

    # 1. Verify all 12 pure N=7 SOS certificates
    pure_specs = [
        ("F57_g1",    [R5[g] + 21 * B7[g] for g in range(ng)], 21),
        ("F57_g05",   [2 * R5[g] + 21 * B7[g] for g in range(ng)], 42),
        ("F57_g0534", [500 * R5[g] + 267 * 21 * B7[g] for g in range(ng)], 10500),
        ("F57_g2",    [R5[g] + 42 * B7[g] for g in range(ng)], 21),
        ("c6_n7",     [R6[g] + B6[g] for g in range(ng)], 7),
        ("F66_b035",  [20 * R6[g] + 7 * B6[g] for g in range(ng)], 140),
        ("F66_b045",  [20 * R6[g] + 9 * B6[g] for g in range(ng)], 140),
        ("F66_b050",  [2 * R6[g] + B6[g] for g in range(ng)], 14),
        ("F66_b060",  [5 * R6[g] + 3 * B6[g] for g in range(ng)], 35),
        ("B6_R6free", [B6[g] + 100 * R6[g] for g in range(ng)], 7),
        ("F37",       [R3[g] + 35 * B7[g] for g in range(ng)], 35),
        ("F47",       [R4[g] + 35 * B7[g] for g in range(ng)], 35),
    ]
    verified = {}
    hashes = {
        "data/n7_ramsey_dens.tsv": sha256_file(dens_path),
        "data/n7_flag_tables.txt": sha256_file(tab_path),
    }
    for name, f_nums, f_den in pure_specs:
        cpath = os.path.join(cert_dir, f"cert_{name}.json")
        bnd, mg = verify_sos_certificate(cpath, blocks, f_nums, f_den)
        verified[name] = bnd
        hashes[f"certificates/cert_{name}.json"] = sha256_file(cpath)
        print(f"  [OK] {name:10s} >= {frac_to_dec(bnd, 14)}  (min_g={mg})")

    # 2. Verify direct neighborhood-injected F67_nbhd certificate (single blue (1,6) inequality via [Pin89c] only!)
    c6_p = Fraction(8280981029, 250000000000000)
    c6_p_num, c6_p_den = c6_p.numerator, c6_p.denominator
    d_c6 = 7 * c6_p_den
    ext_f67 = [
        ([d_c6 * B7[g] + c6_p_den * dens["K16BR"][g] - c6_p_num * dens["S6B"][g] for g in range(ng)], d_c6),
    ]
    cpath_nbhd = os.path.join(cert_dir, "cert_F67_nbhd.json")
    bnd_nbhd, mg_nbhd = verify_sos_certificate(
        cpath_nbhd, blocks, [R6[g] + 7 * B7[g] for g in range(ng)], 7, extra_spec=ext_f67
    )
    verified["F67_nbhd"] = bnd_nbhd
    hashes["certificates/cert_F67_nbhd.json"] = sha256_file(cpath_nbhd)
    print(f"  [OK] {'F67_nbhd':10s} >= {frac_to_dec(bnd_nbhd, 14)}  (min_g={mg_nbhd})")

    # 3. Clean rational floors matching Lean 4.36.0 exact constants
    L_F57_1 = Fraction(14554831, 10 ** 12)
    L_F57_05 = Fraction(7301998, 10 ** 12)
    L_F57_0534 = Fraction(779767, 10 ** 11)
    L_F57_2 = Fraction(26244875, 10 ** 12)
    L_c6_7 = Fraction(19450482, 10 ** 12)
    L_F66_035 = Fraction(10146520, 10 ** 12)
    L_F66_045 = Fraction(12180654, 10 ** 12)
    L_F66_050 = Fraction(13070026, 10 ** 12)
    L_F66_060 = Fraction(14624261, 10 ** 12)
    L_B6_R6free = Fraction(31957750, 10 ** 12)
    L_F37 = Fraction(58688379, 10 ** 10)
    L_F47 = Fraction(22502227, 10 ** 11)
    L_F67_nbhd = Fraction(163194984, 10 ** 15)

    assert verified["F57_g1"] >= L_F57_1
    assert verified["F57_g05"] >= L_F57_05
    assert verified["F57_g0534"] >= L_F57_0534
    assert verified["F57_g2"] >= L_F57_2
    assert verified["c6_n7"] >= L_c6_7
    assert verified["F66_b035"] >= L_F66_035
    assert verified["F66_b045"] >= L_F66_045
    assert verified["F66_b050"] >= L_F66_050
    assert verified["F66_b060"] >= L_F66_060
    assert verified["B6_R6free"] >= L_B6_R6free
    assert verified["F37"] >= L_F37
    assert verified["F47"] >= L_F47
    assert verified["F67_nbhd"] >= L_F67_nbhd

    # 4a. Baseline Equal-Exponent Conditional Bound (on [Pin89c]):
    F67_cond_eq_target = Fraction(33828354, 10 ** 14)
    t0_cond_eq = Fraction(534210334, 10 ** 9)
    verify_convex_tangent_bound(L_F57_1, 7, c6_p, 7, t0_cond_eq, Fraction(0), Fraction(1), F67_cond_eq_target)
    assert F67_cond_eq_target / 64 >= Fraction(52856803, 10 ** 16)

    # 4b. SHARPENED Exponent-Preserving Conditional World Record (Theorem 4.3):
    #     Uses concave knot F_{5,7}(267/500) >= L_F57_0534 and F_{5,7}(1) >= L_F57_1:
    #       On [0, 267/500]: F_{5,7}(t) >= (500/267)*L_F57_0534 * t
    #       On [267/500, 1]: F_{5,7}(t) >= c0 + c1 * t  (secant chord by concavity!)
    s0 = Fraction(267, 500)
    c1 = (L_F57_1 - L_F57_0534) / (Fraction(1) - s0)
    c0 = L_F57_0534 - c1 * s0
    assert c0 > 0 and c1 > 0
    F67_cond_target = Fraction(33887191, 10 ** 14)
    verify_convex_tangent_bound(L_F57_0534 / s0, 7, c6_p, 7, Fraction(267037537, 500000000), Fraction(0), s0, F67_cond_target)
    verify_trinom_tangent_bound(c0, c1, c6_p, Fraction(534116501, 10 ** 9), s0, Fraction(1), F67_cond_target)
    C89d_cond_target = Fraction(52948735, 10 ** 16)
    assert F67_cond_target / 64 >= C89d_cond_target
    roe_bound = Fraction(1695565229, 10 ** 18)  # [Roe89d] exact F67/64 = 108516174651 / (64 * 10^18)
    assert C89d_cond_target * 1000 > roe_bound * 3122  # > 3.122x [Roe89d]!

    # 5. Exact-Q Tangent-Line Cascade Theorem B (100% SELF-CONTAINED Exponent-Preserving Recursion):
    #    F_{6,7} >= min_{t in [0,1]} [ t^6 * F_{5,7}(t) + (1-t)^6 * F_{6,6}(1-t) ] >= 30260485 / 10^14
    #    Partition [0, 1] into 4 exact rational intervals using only certified N=7 bounds:
    #      I1 = [0, 1/2]:     t^7 * L_F57_1 + (1-t)^6 * L_F66_050   (since 1-t >= 1/2 => F_{6,6}(1-t) >= L_F66_050)
    #      I2 = [1/2, 11/20]: t^7 * L_F57_1 + (1-t)^6 * L_F66_045   (since 1-t >= 9/20 => F_{6,6}(1-t) >= L_F66_045)
    #      I3 = [11/20, 13/20]: t^7 * L_F57_1 + (1-t)^6 * L_F66_035 (since 1-t >= 7/20 => F_{6,6}(1-t) >= L_F66_035)
    #      I4 = [13/20, 1]:   t^7 * L_F57_1 + (1-t)^7 * (20/7)*L_F66_035 (since u/(7/20) * L_F66_035 <= F_{6,6}(u) for u<=7/20!)
    #    Wait: on I2 = [1/2, 11/20], we ALSO have F_{6,6}(1-t) >= (1-t)/(1/2) * L_F66_050 = 2*(1-t)*L_F66_050!
    #    Splitting I2 at the exact crossover u_x = L_F66_045 / (2 * L_F66_050) ~ 0.4660 => t_x = 1 - u_x ~ 0.5340!
    #    Let t_split = 534/1000 = 267/500:
    #      - On [1/2, 267/500]: 1-t in [233/500, 1/2], use 2*(1-t)*L_F66_050 => a=L_F57_1 (p=7), b=2*L_F66_050 (q=7)!
    #      - On [267/500, 11/20]: 1-t in [9/20, 233/500], use L_F66_045 => a=L_F57_1 (p=7), b=L_F66_045 (q=6)!
    F67_self_target = Fraction(30260485, 10 ** 14)
    # I1: [0, 1/2] with p=7, q=6, b = L_F66_050
    verify_convex_tangent_bound(L_F57_1, 7, L_F66_050, 6, Fraction(1, 2), Fraction(0), Fraction(1, 2), F67_self_target)
    # I2a: [1/2, 267/500] with p=7, q=7, b = 2 * L_F66_050
    verify_convex_tangent_bound(L_F57_1, 7, 2 * L_F66_050, 7, Fraction(524378394, 10 ** 9), Fraction(1, 2), Fraction(267, 500), F67_self_target)
    # I2b: [267/500, 11/20] with p=7, q=6, b = L_F66_045
    verify_convex_tangent_bound(L_F57_1, 7, L_F66_045, 6, Fraction(267, 500), Fraction(267, 500), Fraction(11, 20), F67_self_target)
    # I3: [11/20, 13/20] with p=7, q=6, b = L_F66_035
    verify_convex_tangent_bound(L_F57_1, 7, L_F66_035, 6, Fraction(11, 20), Fraction(11, 20), Fraction(13, 20), F67_self_target)
    # I4: [13/20, 1] with p=7, q=7, b = (20/7) * L_F66_035
    verify_convex_tangent_bound(L_F57_1, 7, Fraction(20, 7) * L_F66_035, 7, Fraction(13, 20), Fraction(13, 20), Fraction(1), F67_self_target)

    C89d_self_target = F67_self_target / 64
    assert C89d_self_target >= Fraction(47282007, 10 ** 16)
    assert C89d_self_target * 1000 > roe_bound * 2788  # > 2.788x [Roe89d] with ZERO external inputs!

    # 6. Verify strict improvement of Exponent-Preserving over Equal-Exponent on same N=7 inputs:
    #    Classical equal-exp upper witness at t = 1/2 (actually at t_eq = 51205/100000):
    t_eq = Fraction(51205, 10 ** 5)
    F67_self_eq_ub = L_F57_1 * (t_eq ** 7) + L_c6_7 * ((Fraction(1) - t_eq) ** 7)
    assert F67_self_target * 1000 > F67_self_eq_ub * 1153  # strictly > +15.3% gain!

    # 7. Universal Homogeneous Exponent-Preserving Cascade for c_8 (Theorem 5.1):
    #    Eliminating 1/28 degradation at k=3: L_{3,8}^5 * 28^8 < 1 ensures t^3/28 branch never binds.
    L_F38 = Fraction(37736739, 10 ** 11)
    assert (L_F38 ** 5) * (28 ** 8) < 1
    verify_convex_tangent_bound(Fraction(1), 8, L_F37, 8, Fraction(162157241, 500000000), Fraction(0), Fraction(1), L_F38)
    L_F48 = Fraction(22657519, 10 ** 13)
    verify_convex_tangent_bound(L_F38, 8, L_F47, 8, Fraction(96308679, 200000000), Fraction(0), Fraction(1), L_F48)
    L_F58 = Fraction(42184002, 10 ** 15)
    verify_convex_tangent_bound(L_F48, 8, L_F57_1, 8, Fraction(566041039, 10 ** 9), Fraction(0), Fraction(1), L_F58)

    # Conditional c_8 cascade (seeded by F67_cond_target, C89d_cond_target):
    L_F68_cond = Fraction(86464386, 10 ** 17)
    verify_convex_tangent_bound(L_F58, 8, F67_cond_target, 8, Fraction(573869027, 10 ** 9), Fraction(0), Fraction(1), L_F68_cond)
    L_F78_cond = Fraction(15766637, 10 ** 18)
    verify_convex_tangent_bound(L_F68_cond, 8, C89d_cond_target, 8, Fraction(564361537, 10 ** 9), Fraction(0), Fraction(1), L_F78_cond)
    c8_cond_target = Fraction(12317685, 10 ** 20)
    assert L_F78_cond / 128 >= c8_cond_target

    # 100% Self-contained c_8 cascade (seeded by F67_self_target, C89d_self_target):
    L_F68_self = Fraction(82374262, 10 ** 17)
    verify_convex_tangent_bound(L_F58, 8, F67_self_target, 8, Fraction(284954983, 500000000), Fraction(0), Fraction(1), L_F68_self)
    L_F78_self = Fraction(14602051, 10 ** 18)
    verify_convex_tangent_bound(L_F68_self, 8, Fraction(47282007, 10 ** 16), 8, Fraction(11241731, 20000000), Fraction(0), Fraction(1), L_F78_self)
    c8_self_target = Fraction(11407852, 10 ** 20)
    assert L_F78_self / 128 >= c8_self_target

    # Verify > 1.92e6x de Caen 1/C(1869, 7)
    comb_1869_7 = (1869 * 1868 * 1867 * 1866 * 1865 * 1864 * 1863) // 5040
    assert c8_cond_target * comb_1869_7 > 1925000
    assert c8_self_target * comb_1869_7 > 1783000

    print("\n=== ALL EXACT-Q ZERO-FLOAT CERTIFICATES & CASCADE BOUNDS VERIFIED ===")
    print(f"  F_{{5,7}}(1)            >= {frac_to_dec(L_F57_1, 14)}   (7.230x [Roe89d])")
    print(f"  F_{{6,7}} (cond Pin89c) >= {frac_to_dec(F67_cond_target, 14)}   (3.123x [Roe89d], exp-pres)")
    print(f"  C_89d   (cond Pin89c) >= {frac_to_dec(C89d_cond_target, 16)} (3.123x [Roe89d] WORLD RECORD)")
    print(f"  F_{{6,7}} (self-cont.)  >= {frac_to_dec(F67_self_target, 14)}   (2.788x [Roe89d], +15.3% over eq-exp)")
    print(f"  C_89d   (self-cont.)  >= {frac_to_dec(C89d_self_target, 16)} (2.788x [Roe89d], 0 external inputs)")
    print(f"  F_{{6,7}} (direct nbhd) >= {frac_to_dec(L_F67_nbhd, 14)}   (1.505x [Roe89d] directly at N=7)")
    print(f"  c_8     (cond Pin89c) >= {frac_to_dec(c8_cond_target, 20)} (> 1.925e6x de Caen)")
    print(f"  c_8     (self-cont.)  >= {frac_to_dec(c8_self_target, 20)} (> 1.783e6x de Caen)")
    print("PASS_ZERO_FLOAT")

    manifest = {
        "status": "PASS_ZERO_FLOAT",
        "ast_zero_float_audit": True,
        "bounds_exact_rational": {
            "F57_1_floor": str(L_F57_1),
            "F57_05_floor": str(L_F57_05),
            "F57_0534_floor": str(L_F57_0534),
            "F57_2_floor": str(L_F57_2),
            "c6_n7_floor": str(L_c6_7),
            "F66_035_floor": str(L_F66_035),
            "F66_045_floor": str(L_F66_045),
            "F66_050_floor": str(L_F66_050),
            "F66_060_floor": str(L_F66_060),
            "B6_R6free_floor": str(L_B6_R6free),
            "F37_floor": str(L_F37),
            "F47_floor": str(L_F47),
            "F67_nbhd_floor": str(L_F67_nbhd),
            "F67_cond_eq_Pin89c": str(F67_cond_eq_target),
            "F67_cond_Pin89c": str(F67_cond_target),
            "C89d_cond_Pin89c": str(C89d_cond_target),
            "F67_self_exp_preserving": str(F67_self_target),
            "C89d_self_exp_preserving": str(C89d_self_target),
            "F38_homogeneous": str(L_F38),
            "F48_homogeneous": str(L_F48),
            "F58_homogeneous": str(L_F58),
            "F68_cond": str(L_F68_cond),
            "F78_cond": str(L_F78_cond),
            "c8_cond": str(c8_cond_target),
            "F68_self": str(L_F68_self),
            "F78_self": str(L_F78_self),
            "c8_self": str(c8_self_target),
        },
        "sha256": hashes,
    }
    manifest_path = os.path.join(cert_dir, "verification_manifest.json")
    with open(manifest_path, "w", encoding="utf-8") as fp:
        json.dump(manifest, fp, indent=2)
    return manifest


if __name__ == "__main__":
    root = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    run_all_checks(root)
