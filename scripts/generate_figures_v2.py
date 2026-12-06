"""Generate publication-grade 4-panel 300 DPI figure for ARR-2026-45T3ASHJ3R9RAVHB v2."""

from __future__ import annotations

import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent.parent
    rep = json.loads((root / "data" / "verification_report.json").read_text(encoding="utf-8"))
    out_dir = root / "paper" / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "fig1_kummer_padic_condorcet_v2.png"

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9,
        "axes.titlesize": 10,
        "axes.labelsize": 9,
        "xtick.labelsize": 8,
        "ytick.labelsize": 8,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(2, 2, figsize=(11.5, 8.2), dpi=300)
    plt.subplots_adjust(wspace=0.28, hspace=0.38, left=0.07, right=0.97, top=0.89, bottom=0.09)

    # -------------------------------------------------------------------------
    # Panel (a): K=6 p-adic exponent compression & zero-gap 3-adic closure
    # -------------------------------------------------------------------------
    ax = axes[0, 0]
    labels = ["Simplex\n$12^{719}$\n(43 primes)", "v1 Per-Basis\n$2^{1076}3^{284}$\n(26 primes)",
              "v2 Kummer\n$2^{1074}3^{273}$\n(25 primes)", "True $I_{6,4}$\n$2^{1065}3^{273}$"]
    x = np.arange(len(labels))
    w = 0.34
    e2_vals = [1438, 1076, 1074, 1065]
    e3_vals = [719, 284, 273, 273]
    b1 = ax.bar(x - w / 2, e2_vals, w, color="#2563eb", edgecolor="#1e3a8a", linewidth=0.8, label="$p = 2$ exponent $e_2$")
    b2 = ax.bar(x + w / 2, e3_vals, w, color="#dc2626", edgecolor="#7f1d1d", linewidth=0.8, label="$p = 3$ exponent $e_3$")
    for rect in b1:
        h = rect.get_height()
        ax.text(rect.get_x() + rect.get_width() / 2, h + 22, f"{int(h)}", ha="center", va="bottom", fontsize=7.5, fontweight="bold", color="#1e3a8a")
    for rect in b2:
        h = rect.get_height()
        ax.text(rect.get_x() + rect.get_width() / 2, h + 22, f"{int(h)}", ha="center", va="bottom", fontsize=7.5, fontweight="bold", color="#7f1d1d")
    ax.annotate("Exact 3-adic match\n(gap = 0 trits!)", xy=(2 + w / 2 + 0.04, 345), xytext=(2.58, 720),
                ha="center", fontsize=7.6, fontweight="bold", color="#991b1b",
                bbox=dict(boxstyle="round,pad=0.3", facecolor="#fef2f2", edgecolor="#dc2626", lw=0.8),
                arrowprops=dict(arrowstyle="->", color="#dc2626", lw=1.0))
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=7.8)
    ax.set_ylabel("Reduced denominator exponent at $K = 6$")
    ax.set_ylim(0, 1680)
    ax.grid(axis="y", linestyle=":", alpha=0.4)
    ax.legend(loc="upper right", frameon=True, fontsize=7.8)
    ax.set_title("(a) $K=6$ $p$-Adic Envelope: Simplex $\\to$ v1 $\\to$ v2 Kummer", fontweight="bold")

    # -------------------------------------------------------------------------
    # Panel (b): All-K (K = 5..15) Kummer 3-adic gain kappa_3 & unique K=8 tie
    # -------------------------------------------------------------------------
    ax = axes[0, 1]
    ktab = rep["kummer_rank1_law"]["K_5_to_15"]
    ks = [row["K"] for row in ktab]
    kappas = [row["kappa3"] for row in ktab]
    strict_flags = [row["strict_unique_b0"] for row in ktab]
    colors = ["#059669" if sf else "#d97706" for sf in strict_flags]
    bars = ax.bar(ks, kappas, width=0.65, color=colors, edgecolor="#1f2937", linewidth=0.7)
    for k_val, kap_val, sf in zip(ks, kappas, strict_flags):
        ax.text(k_val, kap_val + 1.0, f"{kap_val}", ha="center", va="bottom", fontsize=7.5, fontweight="bold",
                color="#065f46" if sf else "#92400e")
    ax.annotate("Unique Legendre tie ($B=5$)\n$48M-9 = 16119 = 3^4\\cdot 199$\n(upper bound $\\leq 16101$)",
                xy=(8, 27.5), xytext=(7.2, 41),
                ha="center", fontsize=7.3, color="#92400e",
                bbox=dict(boxstyle="round,pad=0.3", facecolor="#fffbeb", edgecolor="#d97706", lw=0.8),
                arrowprops=dict(arrowstyle="->", color="#d97706", lw=1.0))
    # Custom legend handles
    from matplotlib.patches import Patch
    ax.legend(handles=[
        Patch(facecolor="#059669", edgecolor="#1f2937", label="Strict unique $b=0$ $\\Rightarrow$ exact $v_3$ law"),
        Patch(facecolor="#d97706", edgecolor="#1f2937", label="$K=8$ boundary tie ($\\kappa_3=23$ upper bound)"),
    ], loc="upper left", frameon=True, fontsize=7.4)
    ax.set_xticks(ks)
    ax.set_xlabel("Number of candidates $K$")
    ax.set_ylabel("Exact Rank-1 Kummer 3-adic gain $\\kappa_3(K)$")
    ax.set_ylim(0, max(kappas) + 14)
    ax.grid(axis="y", linestyle=":", alpha=0.4)
    ax.set_title("(b) Exact All-$K$ 3-Adic Kummer Gain $\\kappa_3(K)$ ($K=5\\dots 15$)", fontweight="bold")

    # -------------------------------------------------------------------------
    # Panel (c): Independent 4D Cauchy vs Laurent-Xu & 3-adic orbit separation (K=5)
    # -------------------------------------------------------------------------
    ax = axes[1, 0]
    cats = ["$Y_\\pm$ (K=5)\nv1: 44 $\\to$ v2: 38", "3-vs-1 (K=5)\nv1: 38 $\\to$ v2: 34",
            "2-vs-2 (K=5)\nv1: 24 $\\to$ v2: 20", "$\\beta_{\\mathrm{tier}}$\n4D Cauchy", "$\\beta_{\\mathrm{asym}}$\n4D Cauchy"]
    xc = np.arange(len(cats))
    v1_e3 = [44, 38, 24, 6, 2]
    v2_e3 = [38, 34, 20, 5, 2]
    w2 = 0.34
    r1 = ax.bar(xc - w2 / 2, v1_e3, w2, color="#94a3b8", edgecolor="#334155", linewidth=0.7, label="Per-basis $E_3$ (no Kummer)")
    r2 = ax.bar(xc + w2 / 2, v2_e3, w2, color="#7c3aed", edgecolor="#4c1d95", linewidth=0.8, label="Rank-1 Kummer $E_3 - \\kappa_3$")
    for rect in r1:
        h = rect.get_height()
        ax.text(rect.get_x() + rect.get_width() / 2, h + 0.8, f"{int(h)}", ha="center", va="bottom", fontsize=7.5, color="#334155")
    for rect in r2:
        h = rect.get_height()
        ax.text(rect.get_x() + rect.get_width() / 2, h + 0.8, f"{int(h)}", ha="center", va="bottom", fontsize=7.5, fontweight="bold", color="#4c1d95")
    ax.axhline(38, color="#dc2626", linestyle="--", linewidth=1.0, alpha=0.75, zorder=1)
    ax.text(4.42, 39.2, "Exact $v_3(I_{5,4}) = 38$\n($Y_\\pm$ isolated: $38 > 34$)", ha="right", va="bottom",
            fontsize=7.3, fontweight="bold", color="#991b1b")
    ax.set_xticks(xc)
    ax.set_xticklabels(cats, fontsize=7.4)
    ax.set_ylabel("3-adic pole exponent")
    ax.set_ylim(0, 56)
    ax.grid(axis="y", linestyle=":", alpha=0.4)
    ax.legend(loc="upper right", frameon=True, fontsize=7.4)
    ax.set_title("(c) $K=5$ Orbit Isolation & Zero-Gap 4D Cauchy Profiles", fontweight="bold")

    # -------------------------------------------------------------------------
    # Panel (d): 3,840 Perturbation Spectrum & Multi-Opponent Prime Suppression
    # -------------------------------------------------------------------------
    ax = axes[1, 1]
    prof = rep["m4_enumeration"]["perturbation_profiles_3840"]
    act_keys = sorted(int(k) for k in prof.keys())
    act_vals = [prof[str(k)] for k in act_keys]
    x_pos = np.arange(len(act_keys))
    bar_cols = ["#ea580c" if k in (816, 1256, 1262) else "#0d9488" for k in act_keys]
    b4 = ax.bar(x_pos, act_vals, width=0.68, color=bar_cols, edgecolor="#134e4a", linewidth=0.7)
    for xp, val in zip(x_pos, act_vals):
        ax.text(xp, val + 12, f"{val}", ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#111827")
    ax.annotate("lex (816)", xy=(0, 415), xytext=(0.95, 565), ha="center", fontsize=7.4, fontweight="bold", color="#c2410c",
                arrowprops=dict(arrowstyle="->", color="#c2410c", lw=0.9))
    ax.annotate("rev & sf (1256)", xy=(8, 510), xytext=(6.45, 585), ha="center", fontsize=7.2, fontweight="bold", color="#c2410c",
                arrowprops=dict(arrowstyle="->", color="#c2410c", lw=0.9))
    ax.annotate("max (1262)", xy=(9, 415), xytext=(8.65, 555), ha="center", fontsize=7.2, fontweight="bold", color="#c2410c",
                arrowprops=dict(arrowstyle="->", color="#c2410c", lw=0.9))
    ax.text(4.5, 705,
            "All 3,840 chambers share the 61 strictly interior bases ($\\Rightarrow$ per-basis rigidity)\n"
            "Multi-opponent primes: $m=2,3:\\{2\\}$; $m=4:\\{2,3\\}$; $m=5:$ $|\\det|=5$ killed by $\\tanh(t)$!",
            ha="center", va="center", fontsize=7.2,
            bbox=dict(boxstyle="round,pad=0.35", facecolor="#f0fdfa", edgecolor="#0d9488", lw=0.8))
    ax.set_xticks(x_pos)
    ax.set_xticklabels([str(k) for k in act_keys], rotation=30, ha="right", fontsize=7.4)
    ax.set_xlabel("Active basis count $|\\mathcal{B}_{\\mathrm{act}}(\\pi, \\sigma)|$")
    ax.set_ylabel("Signed coordinate perturbations (sum = 3,840)")
    ax.set_ylim(0, 790)
    ax.grid(axis="y", linestyle=":", alpha=0.4)
    ax.set_title("(d) Chamber Perturbation Spectrum & Multi-Opponent Primes", fontweight="bold")

    fig.suptitle("ARR-2026-45T3ASHJ3R9RAVHB v2 — Rank-1 Kummer Perturbation Law & Multi-Opponent $p$-Adic Structure",
                 fontsize=11, fontweight="bold", y=0.975)
    fig.savefig(out_path, dpi=300)
    print(f"WROTE FIGURE: {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
