# Sharp $N=7$ Flag-Algebra Certificates and an Exponent-Preserving Neighborhood Cascade for the Ramsey Multiplicities of $K_7$ and $K_8$

[![Verify Certificates, Tests & Lean 4.36.0](https://github.com/lluiseriksson/ramsey-k7-flag-cascade/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/ramsey-k7-flag-cascade/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT

## Main Certified Lower Bounds

Using **13 manifestly PSD exact integer sum-of-squares (SOS) flag-algebra certificates** on only the $1{,}044$ unlabeled seven-vertex graphs ($39$ ordered-root blocks, $12\times$ smaller than ambient eight) together with an **Exponent-Preserving Neighborhood Recursion**, we certify:

| Constant / Bound | External $c_6$? | Exact Certified Rational Lower Bound | Decimal Value | Benchmark Comparison |
| :--- | :---: | :--- | :--- | :--- |
| $F_{5,7}(1) = \inf(R_5 + B_7)$ | **No** | $14554831 / 10^{12}$ | $1.4554831 \times 10^{-5}$ | **$7.230\times$** Röhrig (`[Roe89d]`) |
| $F_{6,7}(1)$ (direct $N=7$ nbhd) | Yes (`[Pin89c]`) | $163194984 / 10^{15}$ | $1.6319498 \times 10^{-7}$ | **$1.503\times$** `[Roe89d]` directly at $N=7$ |
| $F_{6,7}(1)$ (self-contained, exp-pres.) | **No** | $30260485 / 10^{14}$ | $3.0260485 \times 10^{-7}$ | **$2.788\times$** `[Roe89d]`, **$+15.30\%$** vs equal-exp |
| **$C_{89d} = c_7$ (self-contained)** | **No** | **$47282007 / 10^{16}$** | **$4.7282007 \times 10^{-9}$** | **$2.788\times$** `[Roe89d]` (0 external inputs) |
| $F_{6,7}(1)$ (conditional, exp-pres.) | Yes (`[Pin89c]`) | $33887191 / 10^{14}$ | $3.3887191 \times 10^{-7}$ | **$3.123\times$** `[Roe89d]` |
| **$C_{89d} = c_7$ (conditional)** | Yes (`[Pin89c]`) | **$52948735 / 10^{16}$** | **$5.2948735 \times 10^{-9}$** | **$3.123\times$** `[Roe89d]` |
| **$c_8$ (self-contained cascade)** | **No** | **$11407852 / 10^{20}$** | **$1.1407852 \times 10^{-13}$** | **$1.783 \times 10^6\times$** de Caen; $+7.3\%$ vs Bollobás eq-exp |
| **$c_8$ (conditional cascade)** | Yes (`[Pin89c]`) | **$12317685 / 10^{20}$** | **$1.2317685 \times 10^{-13}$** | **$1.925 \times 10^6\times$** de Caen; $+7.5\%$ vs Bollobás eq-exp |

## Four-Layer Independent Verification

```bash
# 1. Rebuild all 1,044 unlabeled 7-vertex graphs & 39 flag-product tables from scratch (C, zero warnings)
gcc -O3 -Wall -Wextra src/n7_table_builder.c -o /tmp/n7_table_builder
/tmp/n7_table_builder /tmp/n7_chk
diff -q data/n7_ramsey_dens.tsv /tmp/n7_chk/n7_ramsey_dens.tsv
diff -q data/n7_flag_tables.txt /tmp/n7_chk/n7_flag_tables.txt

# 2. AST-pure zero-float exact rational verifier across all 13 JSON certificates + cascades
python3 src/verify_zero_float.py .

# 3. Independent 80-digit rank-1 SOS replicator + 11-test adversarial tamper suite
pytest -v -W error tests/test_adversarial.py

# 4. Standalone Init-only Lean 4.36.0 kernel verification (zero Mathlib, zero sorryAx, zero native_decide)
lean -DwarningAsError=true lean/RamseyK7Cascade.lean
```

## Verification Boundary

- **Exact finite check ($1{,}044$ graphs $\times$ $39$ blocks, $199{,}346$ sparse entries per certificate):** Verified independently by `src/verify_zero_float.py` (exact `fractions.Fraction`, AST-audited zero floats) and `src/independent_replicator.py` (80-digit `Decimal` explicit rank-1 summation without forming dense $Q_b$).
- **Formal Lean 4.36.0 kernel (`lean/RamseyK7Cascade.lean`):** Machine-checks SOS positivity (`sosEval_nonneg`), the finite averaging bridge (`flag_algebra_averaging_bridge`), the universal inductive tangent-line convexity inequality (`pow_tangent_nonneg` for all $n \ge 1$), `sym_pow7_ge_inv64`, `sym_pow8_ge_inv128`, and every exact cascade deduction from the certified constants to $F_{6,7}$, $C_{89d} = c_7$, and $c_8$ using at most `[propext, Quot.sound]` (zero `Classical.choice` on all cascade/arithmetic theorems).

## Repository Layout

- `paper/paper.tex`, `paper/paper.pdf` — Complete zero-warning A4 manuscript.
- `figures/` — 300-DPI publication figures (`fig1_f57_pareto`, `fig2_cascade_envelope`, `fig3_n7_spectrum_and_progress`).
- `src/n7_table_builder.c` — From-scratch $N=7$ graph enumeration ($1{,}044$ graphs) and $39$-block flag-product builder.
- `src/verify_zero_float.py` — AST-pure zero-float exact-$\mathbb{Q}$ verifier and SHA-256 manifest generator.
- `src/independent_replicator.py` — Independent 80-digit `Decimal` rank-1 SOS replay checker & benchmark validator.
- `src/make_figures.py` — Reproducible figure generation script.
- `data/` — Exact integer subgraph counts (`n7_ramsey_dens.tsv`) and 39-block flag tables (`n7_flag_tables.txt`).
- `certificates/` — All 13 manifestly PSD integer JSON certificates ($D = 10^8$, $3.4$\,MB total) + `verification_manifest.json`.
- `lean/RamseyK7Cascade.lean` — Standalone `Init`-only Lean 4.36.0 formalization.
- `tests/test_adversarial.py` — 11-test adversarial verification & tamper-rejection suite.
