# ARR-2026-45T3ASHJ3R9RAVHB v2 — Rank-1 Kummer Perturbation Theory, Exact All-$K$ $3$-Adic Valuation Law, Universal $2$-Adic Frobenius–Kummer Sharpening, and Multi-Opponent Tangent-Number Prime Suppression for Continuous IAC Condorcet Probabilities

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**AIRR Record:** <https://airr.science/papers/ARR-2026-45T3ASHJ3R9RAVHB/> (`ARR-2026-45T3ASHJ3R9RAVHB` v2)  
**License:** MIT (code, Lean 4 formalization, data, scripts) / CC-BY-4.0 (manuscript)

## Headline Results (v2)

1. **Unconditional Exact All-$K$ $3$-Adic Valuation Law ($K \ge 5, K \ne 8$):**
   $$v_3(\operatorname{denom}(I_{K,4})) = 48M - 4 - v_3\!\left(\binom{48M-5}{6M-1, 6M-1, 6M-1, 6M-1, 24M-1}\right), \qquad M = \frac{K!}{120},$$
   with exact shift-independent leading residue $3^{v_3(\operatorname{denom}(I_{K,4}))} I_{K,4} \equiv 2\mu_3(M) \not\equiv 0 \pmod 3$.
   - $K = 5$: $v_3 = 38$, residue $1 \bmod 3$ (zero gap!).
   - $K = 6$: $v_3 = 273$, residue $2 \bmod 3$ (zero gap — blindly matches the external 420-digit numerator of $I_{6,4}$!).
   - $K = 7$: $v_3 = 2{,}003$, residue $2 \bmod 3$ (new unconditional exact prediction!).
   - $K = 8$: unique Legendre boundary exception ($48M - 9 = 16{,}119 = 3^4 \cdot 199$), unconditional upper bound $v_3 \le 16{,}101$ ($\kappa_3 = 23$).
   - All $K \ge 9$: proved unconditionally to infinity via exponential Legendre dominance ($3^{v_3(K!)} - 4 > 2\operatorname{digits}_3(K!)$).
2. **Universal $2$-Adic Frobenius–Kummer Sharpening:**
   $$\operatorname{denom}(I_{K,4}) \;\Big|\; Q_{\mathrm{v2}}(K) \coloneqq 2^{180M - 6} \cdot 3^{48M - 4 - \kappa_3(M)} \qquad (\forall\, K \ge 5).$$
   At $K = 6$, $Q_{\mathrm{v2}}(6) = 2^{1074} 3^{273} < (2^{61}-1)^{25}$ compresses $12^{719}$ by $2^{364} 3^{446} > 10^{322}$ and cuts $61$-bit CRT primes from $43$ (simplex) $\to$ $26$ (v1) $\to$ **$25$** (v2); at $K = 5$, $Q_{\mathrm{v2}}(5) = 2^{174} 3^{38} < (2^{61}-1)^4$ compresses $12^{119}$ by $2^{64} 3^{81} > 8.1\times 10^{57}$ and cuts $61$-bit CRT primes from $7$ (simplex) $\to$ $5$ (v1) $\to$ **$4$** (v2).
3. **100% Independent 4D Cauchy Residue Verification in $\mathbb{Q}(i)$:** Certifies $\boldsymbol{\beta}_{\mathrm{unit}} \mapsto 1/16$, $\boldsymbol{\beta}_{\mathrm{asym}} \mapsto 869{,}035/(2^{20}\cdot 3^2)$ ($v_3 = 2$, gap $0$), and $\boldsymbol{\beta}_{\mathrm{tier}} \mapsto 2{,}630{,}439{,}775/(2^{27}\cdot 3^5)$ ($v_3 = 5 = 6 - 1$, gap $0$), cross-checked against coalesced Laurent–Xu across two shifts and two chambers (`lex=816`, `rev=1256`).
4. **Multi-Opponent Classification & Universal Odd-$m$ Tangent-Number Prime Suppression:** Classifies $\mathbf{M}_2$ (unimodular) and $\mathbf{M}_3$ ($208$ unimodular + $2$ $|\det|=2$ bases), exhibits the explicit strictly interior $|\det|=5$ basis $Y^{(5)}$ of $\mathbf{M}_5$, and proves $2^{2r+1} I_{K,2r+1} = \sum_{j=0}^r (-1)^{r-j}\binom{2r+1}{2j} 2^{2j} T_{r-j+1} I_{K,2j}$, forcing $v_5(\operatorname{denom}(I_{K,5})) = 0$ identically for all $K \ge 6$.

## Machine-Checked Artifacts

### Standalone Zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`)
- `lean/CondorcetPadic/Core.lean` (`thm01`–`thm05`)
- `lean/CondorcetPadic/Cokernel.lean` (`thm06`–`thm09`, matrix-level `det5 A = 0` and exact $Y_\pm$ rank-1 collapse)
- `lean/CondorcetPadic/Kummer.lean` (`thm10`–`thm15`, universal Legendre, 2-adic Kummer, infinite $K \ge 9$ proof)
- `lean/CondorcetPadic/MultiOpponent.lean` (`thm16`–`thm18`, tangent-number reductions, $\mathbf{M}_5$ `det6 = 5`, $\mathbf{M}_3$ `det4 = ±2`)
- `lean/AuditAxioms.lean` (`data/lean_axioms_audit.txt`): **0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 warnings** (`4` zero-axiom: `thm01, thm04, thm14, thm15`; `3` `[propext]`: `thm08, thm17, thm18`; `7` `[propext, Quot.sound]`: `thm02, thm03, thm05, thm09, thm10, thm12, thm16`; `4` `[propext, Classical.choice, Quot.sound]`: `thm06, thm07, thm11, thm13`).

### Zero-Float Exact Python & Adversarial Pytest
- `scripts/verify_condorcet_padic_v2.py`: `17,363` AST nodes, `(0, 0, 0)` floats / banned CAS imports / float divisions, `5,214` exact assertions across 5 suites, canonical SHA-256 `e8cff7be4af14e5406bf689d739c6978e73a8a9b74ae184f47ea6590d0b87d18`.
- `tests/test_condorcet_padic_v2.py`: `6/6` adversarial pytest suites passing.

## Reproduce

```bash
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean
python scripts/verify_condorcet_padic_v2.py
pytest -v
```
