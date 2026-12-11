import copy
import json
import os
import sys
from fractions import Fraction
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "src"))

import verify_zero_float as vzf
import independent_replicator as repl


def test_ast_zero_float_purity():
    assert vzf.ast_zero_float_self_audit(os.path.join(REPO_ROOT, "src", "verify_zero_float.py"))


def test_n7_graph_enumeration_and_complement_duality():
    dens, ng = vzf.load_densities(os.path.join(REPO_ROOT, "data", "n7_ramsey_dens.tsv"))
    assert ng == 1044
    comp = dens["comp"]
    for g in range(ng):
        cg = comp[g]
        assert comp[cg] == g
        for k in ("3", "4", "5", "6", "7"):
            assert dens[f"R{k}"][cg] == dens[f"B{k}"][g]
            assert dens[f"B{k}"][cg] == dens[f"R{k}"][g]
    # Unique empty graph (B7=1) and unique K7 (R7=1)
    assert sum(dens["R7"]) == 1
    assert sum(dens["B7"]) == 1
    assert dens["B7"][0] == 1 and dens["R7"][1043] == 1


def test_all_zero_float_certificates_and_cascades():
    manifest = vzf.run_all_checks(REPO_ROOT)
    assert manifest["status"] == "PASS_ZERO_FLOAT"
    assert manifest["ast_zero_float_audit"] is True
    assert len(manifest["sha256"]) == 15


def test_independent_80_digit_replicator():
    out = repl.run_replicator(REPO_ROOT)
    assert len(out) == 13


def test_tamper_inflate_bound_rejected(tmp_path):
    dens, ng = vzf.load_densities(os.path.join(REPO_ROOT, "data", "n7_ramsey_dens.tsv"))
    blocks = vzf.load_flag_tables(os.path.join(REPO_ROOT, "data", "n7_flag_tables.txt"), ng)
    with open(os.path.join(REPO_ROOT, "certificates", "cert_F57_g1.json"), "r", encoding="utf-8") as fp:
        cert = json.load(fp)
    cert["cert_num"] = str(int(cert["cert_num"]) + 1)
    bad = tmp_path / "bad_inflate.json"
    bad.write_text(json.dumps(cert), encoding="utf-8")
    f_nums = [dens["R5"][g] + 21 * dens["B7"][g] for g in range(ng)]
    with pytest.raises(AssertionError):
        vzf.verify_sos_certificate(str(bad), blocks, f_nums, 21)


def test_tamper_corrupt_R_entry_rejected(tmp_path):
    dens, ng = vzf.load_densities(os.path.join(REPO_ROOT, "data", "n7_ramsey_dens.tsv"))
    blocks = vzf.load_flag_tables(os.path.join(REPO_ROOT, "data", "n7_flag_tables.txt"), ng)
    with open(os.path.join(REPO_ROOT, "certificates", "cert_F57_g1.json"), "r", encoding="utf-8") as fp:
        cert = json.load(fp)
    cert["blocks"][0]["R"][0][0] += 1000
    bad = tmp_path / "bad_R.json"
    bad.write_text(json.dumps(cert), encoding="utf-8")
    f_nums = [dens["R5"][g] + 21 * dens["B7"][g] for g in range(ng)]
    with pytest.raises(AssertionError):
        vzf.verify_sos_certificate(str(bad), blocks, f_nums, 21)


def test_tamper_non_integer_R_entry_rejected(tmp_path):
    dens, ng = vzf.load_densities(os.path.join(REPO_ROOT, "data", "n7_ramsey_dens.tsv"))
    blocks = vzf.load_flag_tables(os.path.join(REPO_ROOT, "data", "n7_flag_tables.txt"), ng)
    with open(os.path.join(REPO_ROOT, "certificates", "cert_c6_n7.json"), "r", encoding="utf-8") as fp:
        cert = json.load(fp)
    cert["blocks"][0]["R"][0][0] = 1.5
    bad = tmp_path / "bad_float.json"
    bad.write_text(json.dumps(cert), encoding="utf-8")
    f_nums = [dens["R6"][g] + dens["B6"][g] for g in range(ng)]
    with pytest.raises(AssertionError):
        vzf.verify_sos_certificate(str(bad), blocks, f_nums, 7)


def test_tamper_negative_multiplier_rejected(tmp_path):
    dens, ng = vzf.load_densities(os.path.join(REPO_ROOT, "data", "n7_ramsey_dens.tsv"))
    blocks = vzf.load_flag_tables(os.path.join(REPO_ROOT, "data", "n7_flag_tables.txt"), ng)
    with open(os.path.join(REPO_ROOT, "certificates", "cert_F67_nbhd.json"), "r", encoding="utf-8") as fp:
        cert = json.load(fp)
    cert["mu_nums"][0] = -1
    bad = tmp_path / "bad_mu.json"
    bad.write_text(json.dumps(cert), encoding="utf-8")
    dummy_ext = [([0] * ng, 1)]
    f_nums = [dens["R6"][g] + 7 * dens["B7"][g] for g in range(ng)]
    with pytest.raises(AssertionError):
        vzf.verify_sos_certificate(str(bad), blocks, f_nums, 7, extra_spec=dummy_ext)


def test_tamper_drop_block_rejected(tmp_path):
    dens, ng = vzf.load_densities(os.path.join(REPO_ROOT, "data", "n7_ramsey_dens.tsv"))
    blocks = vzf.load_flag_tables(os.path.join(REPO_ROOT, "data", "n7_flag_tables.txt"), ng)
    with open(os.path.join(REPO_ROOT, "certificates", "cert_F57_g1.json"), "r", encoding="utf-8") as fp:
        cert = json.load(fp)
    cert["blocks"].pop()
    bad = tmp_path / "bad_blocks.json"
    bad.write_text(json.dumps(cert), encoding="utf-8")
    f_nums = [dens["R5"][g] + 21 * dens["B7"][g] for g in range(ng)]
    with pytest.raises(AssertionError):
        vzf.verify_sos_certificate(str(bad), blocks, f_nums, 21)


def test_exact_convex_tangent_polynomial_identities():
    """Verify u^m - u0^m - m*u0^(m-1)*(u - u0) == (u - u0)^2 * sum_{j=0}^{m-2} (j+1)*u0^j*u^(m-2-j)."""
    pts = [Fraction(k, 20) for k in range(21)]
    for m in (6, 7, 8):
        for u in pts:
            for u0 in pts:
                lhs = (u ** m) - (u0 ** m) - m * (u0 ** (m - 1)) * (u - u0)
                rhs = ((u - u0) ** 2) * sum((j + 1) * (u0 ** j) * (u ** (m - 2 - j)) for j in range(m - 1))
                assert lhs == rhs
                assert lhs >= 0


def test_goodman_c3_exact_check_and_random_coloring_upper_bounds():
    """Sanity: certified lower bounds strictly below Erdos uniform random graphon upper bounds."""
    with open(os.path.join(REPO_ROOT, "certificates", "verification_manifest.json"), "r", encoding="utf-8") as fp:
        m = json.load(fp)
    c89d_cond = Fraction(m["bounds_exact_rational"]["C89d_cond_Pin89c"])
    c89d_self = Fraction(m["bounds_exact_rational"]["C89d_self_exp_preserving"])
    c8_cond = Fraction(m["bounds_exact_rational"]["c8_cond"])
    c8_self = Fraction(m["bounds_exact_rational"]["c8_self"])
    erdos_ub_k7 = Fraction(1, 2 ** 20)
    erdos_ub_k8 = Fraction(1, 2 ** 27)
    assert Fraction(0) < c89d_self < c89d_cond < erdos_ub_k7
    assert Fraction(0) < c8_self < c8_cond < erdos_ub_k8
