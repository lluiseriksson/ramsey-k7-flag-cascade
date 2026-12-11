#!/usr/bin/env python3
"""Generate 300-DPI publication figures for the C_89d Ramsey multiplicity paper."""

import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(REPO_ROOT, "figures")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.25,
})

# --- Figure 1: F_{5,7}(gamma) Pareto Kink & F_{6,6}(beta) Concave Excess ---
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))

gammas = np.array([0.0, 0.25, 0.50, 0.75, 1.00, 1.50, 1.80, 2.00, 3.00])
f57_vals = np.array([0.0, 3.6116e-6, 7.3020e-6, 1.0942e-5, 1.45548e-5, 2.16133e-5, 2.5806e-5, 2.62449e-5, 2.62449e-5])
ax1.plot(gammas, f57_vals * 1e5, "o-", color="#1f4e79", lw=2.0, ms=5, label=r"Certified $N=7$ $F_{5,7}(\gamma)$")
ax1.axhline(0.20131, color="#c0392b", ls="--", lw=1.5, label=r"[Roe89d] $F_{5,7}(1) \geq 2.013\times 10^{-6}$")
ax1.axhline(2.62449, color="#7f8c8d", ls=":", lw=1.2, label=r"$B_7=0$ plateau $2.624\times 10^{-5}$")
ax1.axvline(1.83, color="#27ae60", ls="-.", lw=1.1, alpha=0.8)
ax1.annotate(r"Kink $\gamma^* \approx 1.83$", xy=(1.83, 2.58), xytext=(2.05, 1.95),
             arrowprops=dict(arrowstyle="->", color="#27ae60", lw=1.0), fontsize=8.5, color="#1e8449")
ax1.annotate(r"$7.23\times$ gain at $\gamma=1$", xy=(1.0, 1.455), xytext=(0.12, 1.85),
             arrowprops=dict(arrowstyle="->", color="#1f4e79", lw=1.0), fontsize=8.5, color="#1f4e79")
ax1.set_xlabel(r"Weight $\gamma$ in $F_{5,7}(\gamma) = \inf(R_5 + \gamma B_7)$")
ax1.set_ylabel(r"Certified lower bound ($\times 10^{-5}$)")
ax1.set_title(r"(a) Exact $N=7$ Pareto Frontier of $F_{5,7}(\gamma)$")
ax1.set_xlim(-0.05, 3.1)
ax1.set_ylim(-0.05, 3.05)
ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

betas = np.array([0.0, 0.35, 0.45, 0.50, 0.60, 1.00])
f66_vals = np.array([0.0, 1.01465e-5, 1.21807e-5, 1.30700e-5, 1.46243e-5, 1.94505e-5])
c6_lin = betas * 1.94505e-5
ax2.plot(betas, f66_vals * 1e5, "s-", color="#8e44ad", lw=2.0, ms=5.5, label=r"Certified $N=7$ $F_{6,6}(\beta)$")
ax2.plot(betas, c6_lin * 1e5, "--", color="#7f8c8d", lw=1.5, label=r"Linear relaxation $\beta \cdot c_6^{(N=7)}$")
ax2.fill_between(betas, c6_lin * 1e5, f66_vals * 1e5, color="#d2b4de", alpha=0.45, label="Concave excess (drives +15.3% gain)")
ax2.annotate(r"$+34.4\%$ at $\beta=0.50$", xy=(0.50, 1.307), xytext=(0.12, 1.62),
             arrowprops=dict(arrowstyle="->", color="#6c3483", lw=1.0), fontsize=8.5, color="#6c3483")
ax2.set_xlabel(r"Weight $\beta$ in $F_{6,6}(\beta) = \inf(R_6 + \beta B_6)$")
ax2.set_ylabel(r"Certified lower bound ($\times 10^{-5}$)")
ax2.set_title(r"(b) Concave Excess of $F_{6,6}(\beta)$ over $\beta c_6$")
ax2.set_xlim(-0.02, 1.04)
ax2.set_ylim(-0.05, 2.25)
ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

plt.tight_layout()
plt.savefig(os.path.join(FIG_DIR, "fig1_f57_pareto.png"), bbox_inches="tight")
plt.savefig(os.path.join(FIG_DIR, "fig1_f57_pareto.pdf"), bbox_inches="tight")
plt.close()

# --- Figure 2: Degree-Partition Envelopes & Exact Tangent-Line Certificates ---
fig, ax = plt.subplots(figsize=(8.6, 4.4))
t = np.linspace(0.32, 0.72, 1200)
a_roe = 2.013100e-6
a_our = 14554831e-12
c6_pin = 8280981029.0 / 250000000000000.0
c6_n7 = 19450482e-12
f66_050 = 13070026e-12
f66_045 = 12180654e-12
f66_035 = 10146520e-12

y_roe = (a_roe * t**7 + c6_pin * (1 - t)**7) * 1e7
y_self_eq = (a_our * t**7 + c6_n7 * (1 - t)**7) * 1e7
y_cond = (a_our * t**7 + c6_pin * (1 - t)**7) * 1e7

# 5-interval self-contained exponent-preserving envelope E_self(t)
y_self_exp = np.empty_like(t)
for i, tv in enumerate(t):
    if tv <= 0.5:
        y_self_exp[i] = (a_our * tv**7 + f66_050 * (1 - tv)**6) * 1e7
    elif tv <= 267/500:
        y_self_exp[i] = (a_our * tv**7 + 2 * f66_050 * (1 - tv)**7) * 1e7
    elif tv <= 0.55:
        y_self_exp[i] = (a_our * tv**7 + f66_045 * (1 - tv)**6) * 1e7
    elif tv <= 0.65:
        y_self_exp[i] = (a_our * tv**7 + f66_035 * (1 - tv)**6) * 1e7
    else:
        y_self_exp[i] = (a_our * tv**7 + (20/7) * f66_035 * (1 - tv)**7) * 1e7

ax.plot(t, y_cond, "-", color="#1f4e79", lw=2.2, label=r"Conditional on [Pin89c]: $\min = 3.3828\times 10^{-7}$ ($3.117\times$)")
ax.plot(t, y_self_exp, "-", color="#8e44ad", lw=2.2, label=r"Self-contained $N=7$ (Exp-Preserving): $\min = 3.0260\times 10^{-7}$ ($2.788\times$)")
ax.plot(t, y_self_eq, "--", color="#2e86c1", lw=1.5, label=r"Self-contained $N=7$ (Equal-Exp): $\min = 2.6244\times 10^{-7}$ ($2.418\times$)")
ax.plot(t, y_roe, ":", color="#c0392b", lw=1.8, label=r"[Roe89d] baseline: $\min = 1.0852\times 10^{-7}$ ($1.000\times$)")

# Mark exact rational tangent-line lower bounds
ax.axhline(3.3828354, color="#1f4e79", ls="-.", lw=1.0, alpha=0.7)
ax.axhline(3.0260485, color="#8e44ad", ls="-.", lw=1.0, alpha=0.7)
ax.scatter([0.534210334], [3.3828354], color="#1f4e79", zorder=5, s=40)
ax.scatter([0.524378394], [3.0260485], color="#8e44ad", zorder=5, s=40)
for split in [0.5, 0.534, 0.55, 0.65]:
    ax.axvline(split, color="#bdc3c7", ls="--", lw=0.8)

ax.set_xlabel(r"Red degree $t = d_R(x) \in [0, 1]$")
ax.set_ylabel(r"Lower envelope for $F_{6,7}$ ($\times 10^{-7}$)")
ax.set_title(r"Pointwise Degree-Partition Envelopes and Exact-$\mathbb{Q}$ Tangent Certificates for $F_{6,7}$")
ax.set_xlim(0.35, 0.70)
ax.set_ylim(0.5, 9.5)
ax.legend(loc="upper right", frameon=True, framealpha=0.95)
plt.tight_layout()
plt.savefig(os.path.join(FIG_DIR, "fig2_cascade_envelope.png"), bbox_inches="tight")
plt.savefig(os.path.join(FIG_DIR, "fig2_cascade_envelope.pdf"), bbox_inches="tight")
plt.close()

# --- Figure 3: Full N=7 Asymmetric Ramsey Spectrum & Historical C_89d Progress ---
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.3), gridspec_kw={"width_ratios": [1.05, 1.25]})

# Left: Upper-triangular heatmap of log10(F_{k,l}) certified at N=7
mat = np.full((5, 5), np.nan)
vals_kl = {
    (0, 0): 0.25,
    (0, 1): 1.05014e-1, (0, 2): 4.51803e-2, (0, 3): 1.83208e-2, (0, 4): 5.86872e-3,
    (1, 1): 2.91844e-2, (1, 2): 7.55373e-3, (1, 3): 1.49575e-3, (1, 4): 2.24894e-4,
    (2, 2): 1.46752e-3, (2, 3): 1.94748e-4, (2, 4): 1.45548e-5,
    (3, 3): 1.94505e-5, (3, 4): 3.02605e-7,
    (4, 4): 4.72820e-9,
}
for (i, j), v in vals_kl.items():
    mat[i, j] = np.log10(v)

im = ax1.imshow(mat, cmap="YlGnBu_r", vmin=-9.0, vmax=-0.5, aspect="equal")
ticks = ["3", "4", "5", "6", "7"]
ax1.set_xticks(range(5)); ax1.set_xticklabels(ticks)
ax1.set_yticks(range(5)); ax1.set_yticklabels(ticks)
ax1.set_xlabel(r"Blue clique size $\ell$")
ax1.set_ylabel(r"Red clique size $k$")
ax1.set_title(r"(a) Certified Self-Contained $N=7$ Matrix $F_{k,\ell}$")
ax1.grid(False)
for (i, j), v in vals_kl.items():
    txt = f"{v:.2e}".replace("e-0", "e-")
    color = "white" if np.log10(v) < -4.2 else "black"
    ax1.text(j, i, txt, ha="center", va="center", fontsize=7.2, color=color, fontweight="bold" if (i, j) in [(2,4),(3,4),(4,4)] else "normal")
cbar = plt.colorbar(im, ax=ax1, fraction=0.046, pad=0.04)
cbar.set_label(r"$\log_{10} F_{k,\ell}$", fontsize=8.5)

# Right: Horizontal log-scale progression bar chart for C_89d
labels = [
    "[ES1935]\nAveraging",
    "[dC1983]+[Rad2026]\nR(7,7)<=540",
    "[Roe89d] (2026)\nN=8 PPSS + Pin89c",
    "This Work (Self)\nPure N=7 Exp-Pres.",
    "This Work (Cond.)\nN=7 + Pin89c",
    "[Pinho2026] UB\nStep graphon",
]
vals_bar = [8.97e-18, 3.02e-14, 1.6956e-9, 4.7282e-9, 5.2857e-9, 6.3073e-7]
colors = ["#95a5a6", "#7f8c8d", "#e67e22", "#8e44ad", "#1f4e79", "#27ae60"]
y_pos = np.arange(len(labels))
bars = ax2.barh(y_pos, vals_bar, color=colors, height=0.58, edgecolor="black", linewidth=0.6)
ax2.set_xscale("log")
ax2.set_yticks(y_pos)
ax2.set_yticklabels(labels, fontsize=8.2)
ax2.set_xlim(1e-18, 8e-5)
ax2.set_xlabel(r"Bound on $C_{89d} = c_7$ (log scale)")
ax2.set_title(r"(b) Progression of Certified Bounds on $C_{89d}$")
for bar, v in zip(bars, vals_bar):
    ax2.text(v * 1.35, bar.get_y() + bar.get_height()/2, f"{v:.3e}", va="center", ha="left", fontsize=7.8)

plt.tight_layout()
plt.savefig(os.path.join(FIG_DIR, "fig3_n7_spectrum_and_progress.png"), bbox_inches="tight")
plt.savefig(os.path.join(FIG_DIR, "fig3_n7_spectrum_and_progress.pdf"), bbox_inches="tight")
plt.close()

print("GENERATED_ALL_3_FIGURES_300DPI")
