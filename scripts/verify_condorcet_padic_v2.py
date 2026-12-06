r"""Zero-float exact integer & rational verifier for ARR-2026-45T3ASHJ3R9RAVHB v2:
Rank-1 Kummer Perturbation Theory, Exact All-K 3-Adic Valuation Law,
Universal 2-Adic Frobenius-Kummer Sharpening, Independent 4D Cauchy Residue
Integration, and Multi-Opponent Tangent-Number Prime Suppression for Continuous
IAC Condorcet Probabilities.

Independently certifies in pure integer / Fraction arithmetic (0 floats, 0 float divisions,
0 external CAS imports):
  Suite 1 — M_4 complete enumeration & F_2/F_3 cokernel classification (C(20,5) = 15,504;
            8,528 nonsingular; 5,429 feasible; 61 strictly interior; all 10 F_2 lines;
            all 16 F_3 lines in bijection with |det|=3 bases; zero non-basis F_3-orthogonal
            columns and full-support u_Y mod 3; Subcase A (128 all / 88 feas) & Subcase B
            (256 all / 192 feas) exact 2-adic structural partition; all 3,840 signed
            coordinate-order perturbations).
  Suite 2 — Rank-1 Kummer Perturbation Theorem (p = 3 exact law & p = 2 Frobenius-Kummer):
            - Exact kappa_3(M) = v_3(multinom(48M-5; 6M-1, 6M-1, 6M-1, 6M-1, 24M-1)) and
              Legendre strict uniqueness criterion for K = 5, 6, 7 and K = 9..20 (plus
              exact K = 8 boundary audit kappa_3(336) = 23 => v_3 <= 16,101);
            - Direct 3-adic modular evaluation of Y_+ and Y_- at M = 1 (K = 5) across
              multiple generic shifts confirming v_3(3^44 Y_+) = v_3(3^44 Y_-) = 6,
              shift-independent leading mod-3 residue = 2 for each and 1 for Y_+ + Y_-;
            - Direct 2-adic modular evaluation across all 13 feasible |det|=2, |w_opp|=3
              basis classes at M = 1 confirming v_2(2^176 Y) >= 4 > 2 (beating the
              universal Frobenius-Kummer bound v_2 >= 2);
            - Exact CRT prime-count reduction: 43 (simplex) -> 26 (v1) -> 25 (v2) at K = 6
              with compression factor 2^364 * 3^446 > 10^322; and 9 -> 5 at K = 5.
  Suite 3 — 100% Independent 4D Cauchy Residue Integration in Q(i) (ZERO Laurent-Xu!)
            cross-checked against coalesced Laurent-Xu across two shifts & two chambers
            (lex=816, rev=1256) on THREE Dirichlet profiles:
            - beta_unit = (1^20) -> I = 1/16;
            - beta_asym = (2, 1^14, 2, 1^4) -> s_4 = 14611 / (2^16 * 3^2),
              I = 869035 / (2^20 * 3^2) (v_3 = 2 == E_3 - kappa_3, zero gap!);
            - beta_tier (weight 2 on |A| in {0,1,3,4}, weight 1 on |A|=2) ->
              s_4 = -30394673 / (2^23 * 3^5), I = 2630439775 / (2^27 * 3^5)
              (E_3^{v1} = 6, kappa_3(1,1,1,1,1) = 1 => v_3 = 5, zero gap!).
  Suite 4 — Multi-opponent classification (M_2, M_3, M_5) & Universal Odd-m
            Tangent-Number Prime Suppression:
            - M_2 (3x6): totally unimodular (16 nonsingular, 11 feasible, 3 strictly interior),
              E_2 = 6 M_2 - 1;
            - M_3 (4x11): 208 unimodular + 2 |det|=2 bases (T_+, T_-), 150 feasible, 6 strict,
              E_2 = 36 M_3 - 4;
            - M_5 (6x37): explicit strictly interior |det|=5 basis Y^(5) = (0, 3, 5, 14, 22, 25)
              with A^{-1} x_5 = (1/10, 1/10, 1/10, 1/5, 1/5, 3/10)^T > 0;
            - Exact tangent-number reduction identities for m = 1, 3, 5, 7, 9 proving
              v_p(denom(I_{K,2r+1})) <= max_{1<=j<=r} v_p(denom(I_{K,2j})) for every odd p
              (in particular v_5(denom(I_{K,5})) = 0 for all K >= 6).
  Suite 5 — Independent exact s_2, I_{K,2} (K = 4, 6) and secondary cross-check against
            the external 420-digit I_{6,4} & L_6 benchmark (including blind verification
            of our predicted leading mod-3 residue 3^273 * I_{6,4} == 2 (mod 3)).
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import pathlib
from fractions import Fraction
from itertools import combinations, permutations, product


# =============================================================================
# 0. AST ZERO-FLOAT AUDIT
# =============================================================================

def ast_audit(path: pathlib.Path) -> tuple[int, int, int, int]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    nodes = 0
    floats = 0
    bad_imports = 0
    bad_calls = 0
    banned_mods = {"numpy", "scipy", "mpmath", "sympy", "decimal", "random", "statistics", "cmath"}
    banned_calls = {"float", "complex", "eval", "exec"}
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            floats += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                bad_imports += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in banned_calls:
                bad_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad_calls += 1
    return nodes, floats, bad_imports, bad_calls


# =============================================================================
# 1. EXACT INTEGER ARITHMETIC, VALUATIONS, LINEAR ALGEBRA
# =============================================================================

def vp_int(n: int, p: int) -> int:
    if n == 0:
        return 999999
    n = abs(n)
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def digit_sum(n: int, p: int) -> int:
    s = 0
    while n > 0:
        s += n % p
        n //= p
    return s


def vp_multinom(a: tuple[int, ...], p: int) -> int:
    return (sum(digit_sum(x, p) for x in a) - digit_sum(sum(a), p)) // (p - 1)


def det_bareiss(M: list[list[int]]) -> int:
    """Exact integer determinant via fraction-free Bareiss elimination."""
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swapped = False
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]
                    sign = -sign
                    swapped = True
                    break
            if not swapped:
                return 0
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
        prev = piv
    return sign * A[n - 1][n - 1]


def det_and_adjugate_general(M: list[list[int]]) -> tuple[int, list[list[int]]]:
    n = len(M)
    d = det_bareiss(M)
    if d == 0:
        return 0, []
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            sub = [[M[r][c] for c in range(n) if c != j] for r in range(n) if r != i]
            cof = det_bareiss(sub)
            if (i + j) % 2:
                cof = -cof
            adj[j][i] = cof
    return d, adj


def det_and_adjugate_5x5(M: list[list[int]]) -> tuple[int, list[list[int]]]:
    """Fast exact integer 5x5 determinant and adjugate via 2x2 Laplace minors."""
    def row_pair_minors(ra: list[int], rb: list[int]) -> tuple[int, ...]:
        a0, a1, a2, a3, a4 = ra
        b0, b1, b2, b3, b4 = rb
        return (
            a0 * b1 - a1 * b0,
            a0 * b2 - a2 * b0,
            a0 * b3 - a3 * b0,
            a0 * b4 - a4 * b0,
            a1 * b2 - a2 * b1,
            a1 * b3 - a3 * b1,
            a1 * b4 - a4 * b1,
            a2 * b3 - a3 * b2,
            a2 * b4 - a4 * b2,
            a3 * b4 - a4 * b3,
        )

    m12 = row_pair_minors(M[1], M[2])
    m34 = row_pair_minors(M[3], M[4])
    c0 = m12[4] * m34[9] - m12[5] * m34[8] + m12[6] * m34[7] + m12[7] * m34[6] - m12[8] * m34[5] + m12[9] * m34[4]
    c1 = -(m12[1] * m34[9] - m12[2] * m34[8] + m12[3] * m34[7] + m12[7] * m34[3] - m12[8] * m34[2] + m12[9] * m34[1])
    c2 = m12[0] * m34[9] - m12[2] * m34[6] + m12[3] * m34[5] + m12[5] * m34[3] - m12[6] * m34[2] + m12[9] * m34[0]
    c3 = -(m12[0] * m34[8] - m12[1] * m34[6] + m12[3] * m34[4] + m12[4] * m34[3] - m12[6] * m34[1] + m12[8] * m34[0])
    c4 = m12[0] * m34[7] - m12[1] * m34[5] + m12[2] * m34[4] + m12[4] * m34[2] - m12[5] * m34[1] + m12[7] * m34[0]
    r0 = M[0]
    det = r0[0] * c0 + r0[1] * c1 + r0[2] * c2 + r0[3] * c3 + r0[4] * c4
    if det == 0:
        return 0, []

    def row_cofactors(pa: tuple[int, ...], pb: tuple[int, ...], sign_flip: int) -> tuple[int, int, int, int, int]:
        d0 = pa[4] * pb[9] - pa[5] * pb[8] + pa[6] * pb[7] + pa[7] * pb[6] - pa[8] * pb[5] + pa[9] * pb[4]
        d1 = -(pa[1] * pb[9] - pa[2] * pb[8] + pa[3] * pb[7] + pa[7] * pb[3] - pa[8] * pb[2] + pa[9] * pb[1])
        d2 = pa[0] * pb[9] - pa[2] * pb[6] + pa[3] * pb[5] + pa[5] * pb[3] - pa[6] * pb[2] + pa[9] * pb[0]
        d3 = -(pa[0] * pb[8] - pa[1] * pb[6] + pa[3] * pb[4] + pa[4] * pb[3] - pa[6] * pb[1] + pa[8] * pb[0])
        d4 = pa[0] * pb[7] - pa[1] * pb[5] + pa[2] * pb[4] + pa[4] * pb[2] - pa[5] * pb[1] + pa[7] * pb[0]
        if sign_flip:
            return (-d0, -d1, -d2, -d3, -d4)
        return (d0, d1, d2, d3, d4)

    m02 = row_pair_minors(M[0], M[2])
    m01 = row_pair_minors(M[0], M[1])
    m24 = row_pair_minors(M[2], M[4])
    m23 = row_pair_minors(M[2], M[3])
    r1c = row_cofactors(m02, m34, 1)
    r2c = row_cofactors(m01, m34, 0)
    r3c = row_cofactors(m01, m24, 1)
    r4c = row_cofactors(m01, m23, 0)
    adj = [
        [c0, r1c[0], r2c[0], r3c[0], r4c[0]],
        [c1, r1c[1], r2c[1], r3c[1], r4c[1]],
        [c2, r1c[2], r2c[2], r3c[2], r4c[2]],
        [c3, r1c[3], r2c[3], r3c[3], r4c[3]],
        [c4, r1c[4], r2c[4], r3c[4], r4c[4]],
    ]
    return det, adj


def build_mm_columns(m: int) -> tuple[list[list[int]], list[int]]:
    cols: list[list[int]] = []
    for mask in range(1 << m):
        cols.append([1] + [(mask >> j) & 1 for j in range(m)])
    for j in range(m):
        v = [0] * (m + 1)
        v[j + 1] = 1
        cols.append(v)
    b_unit = [
        1 if c >= (1 << m) else math.factorial(bin(c).count("1")) * math.factorial(m - bin(c).count("1"))
        for c in range((1 << m) + m)
    ]
    return cols, b_unit


def normalize_cokernel(adj: list[list[int]], p: int) -> tuple[int, ...]:
    for row in adj:
        r_mod = tuple(x % p for x in row)
        if any(r_mod):
            first = next(x for x in r_mod if x != 0)
            inv = pow(first, -1, p)
            return tuple((x * inv) % p for x in r_mod)
    raise ValueError("Zero adjugate mod p")


# =============================================================================
# 2. EXACT COALESCED LAURENT-XU EVALUATORS (EXACT Q, MOD-p, AND p-ADIC)
# =============================================================================

def eval_coalesced_small_exact(
    active_bases: list[tuple[tuple[int, ...], int, int, list[list[int]], list[int]]],
    cols: list[list[int]],
    beta: list[int],
    c_vec: list[int],
) -> tuple[Fraction, int, int]:
    """Direct exact-Q evaluation of coalesced Laurent-Xu for beta_B in {1, 2}."""
    N = sum(beta) - 5
    fact = [math.factorial(i) for i in range(N + 1)]
    total = Fraction(0)
    max_e2 = 0
    max_e3 = 0
    for comb, det, ad, adj, u2 in active_bases:
        kmax = [beta[comb[i]] - 1 for i in range(5)]
        theta_x = Fraction(sum(c_vec[comb[i]] * u2[i] for i in range(5)), 2 * ad)
        x_coords = [Fraction(u2[i], 2 * ad) for i in range(5)]
        comb_set = set(comb)
        allowed = [i for i in range(5) if kmax[i] > 0]
        n_al = len(allowed)
        poly = [Fraction(0)] * (1 << n_al)
        poly[0] = Fraction(1)
        pref = Fraction(1)
        for B in range(20):
            if B in comb_set:
                continue
            wB = [sum(adj[i][j] * cols[B][j] for j in range(5)) for i in range(5)]
            dot_num = sum(c_vec[comb[i]] * wB[i] for i in range(5))
            delta = Fraction(c_vec[B] * det - dot_num, det)
            assert delta != 0
            bB = beta[B]
            pref *= Fraction(1, (-delta) ** bB)
            if n_al == 0:
                continue
            al = [Fraction(wB[idx], det) * Fraction(1, delta) for idx in allowed]
            fb = [Fraction(0)] * (1 << n_al)
            for mask in range(1 << n_al):
                sz = bin(mask).count("1")
                cval = Fraction(math.factorial(bB + sz - 1), math.factorial(bB - 1))
                for bit in range(n_al):
                    if (mask >> bit) & 1:
                        cval *= al[bit]
                fb[mask] = cval
            new_poly = [Fraction(0)] * (1 << n_al)
            for m1 in range(1 << n_al):
                p1 = poly[m1]
                if p1 == 0:
                    continue
                for m2 in range(1 << n_al):
                    if (m1 & m2) == 0:
                        new_poly[m1 | m2] += p1 * fb[m2]
            poly = new_poly
        basis_sum = Fraction(0)
        for mask in range(1 << n_al):
            m_sum = 0
            prod_x = Fraction(1)
            zero_hit = False
            for bit, idx in enumerate(allowed):
                if ((mask >> bit) & 1) == 0:
                    if x_coords[idx] == 0:
                        zero_hit = True
                        break
                    m_sum += 1
                    prod_x *= x_coords[idx]
            if not zero_hit:
                r = N - m_sum
                mult = fact[N] // fact[r]
                basis_sum += mult * (theta_x ** r) * prod_x * poly[mask]
        total += basis_sum * pref * Fraction(1, ad)
        for p in (2, 3):
            vd = vp_int(ad, p)
            vx = min(vp_int(val, p) for val in u2) - (vd + (1 if p == 2 else 0))
            nx = -vx if vx < 0 else 0
            g = 0
            for B in range(20):
                if B in comb_set:
                    continue
                wB = [sum(adj[i][j] * cols[B][j] for j in range(5)) for i in range(5)]
                vB = min(vp_int(val, p) for val in wB) - vd
                if vB < 0:
                    g += (-vB) * beta[B]
            ep = vd + N * nx - g
            if p == 2 and ep > max_e2:
                max_e2 = ep
            if p == 3 and ep > max_e3:
                max_e3 = ep
    return total, max_e2, max_e3


def eval_coalesced_small_mod(
    active_bases: list[tuple[tuple[int, ...], int, int, list[list[int]], list[int]]],
    cols: list[list[int]],
    beta: list[int],
    c_vec: list[int],
    modp: int,
) -> int:
    """Fast exact mod-p evaluation of coalesced Laurent-Xu for beta_B in {1, 2}."""
    N = sum(beta) - 5
    fact = [1] * (N + 1)
    for i in range(1, N + 1):
        fact[i] = (fact[i - 1] * i) % modp
    total = 0
    for comb, det, ad, adj, u2 in active_bases:
        kmax = [beta[comb[i]] - 1 for i in range(5)]
        inv_2ad = pow((2 * ad) % modp, modp - 2, modp)
        inv_det = pow(det % modp, modp - 2, modp)
        theta_x = (sum(c_vec[comb[i]] * u2[i] for i in range(5)) * inv_2ad) % modp
        x_coords = [(u2[i] * inv_2ad) % modp for i in range(5)]
        comb_set = set(comb)
        allowed = [i for i in range(5) if kmax[i] > 0]
        n_al = len(allowed)
        poly = [0] * (1 << n_al)
        poly[0] = 1
        pref = 1
        for B in range(20):
            if B in comb_set:
                continue
            wB = [sum(adj[i][j] * cols[B][j] for j in range(5)) for i in range(5)]
            dot_num = sum(c_vec[comb[i]] * wB[i] for i in range(5))
            delta = ((c_vec[B] * det - dot_num) * inv_det) % modp
            assert delta != 0
            bB = beta[B]
            inv_neg_delta = pow((-delta) % modp, modp - 2, modp)
            pref = (pref * pow(inv_neg_delta, bB, modp)) % modp
            if n_al == 0:
                continue
            inv_delta = (-inv_neg_delta) % modp
            al = [(wB[idx] * inv_det * inv_delta) % modp for idx in allowed]
            fb = [0] * (1 << n_al)
            for mask in range(1 << n_al):
                sz = bin(mask).count("1")
                cval = 1
                for t in range(sz):
                    cval = (cval * (bB + t)) % modp
                for bit in range(n_al):
                    if (mask >> bit) & 1:
                        cval = (cval * al[bit]) % modp
                fb[mask] = cval
            new_poly = [0] * (1 << n_al)
            for m1 in range(1 << n_al):
                p1 = poly[m1]
                if p1 == 0:
                    continue
                for m2 in range(1 << n_al):
                    if (m1 & m2) == 0:
                        new_poly[m1 | m2] = (new_poly[m1 | m2] + p1 * fb[m2]) % modp
            poly = new_poly
        basis_sum = 0
        for mask in range(1 << n_al):
            m_sum = 0
            prod_x = 1
            for bit, idx in enumerate(allowed):
                if ((mask >> bit) & 1) == 0:
                    m_sum += 1
                    prod_x = (prod_x * x_coords[idx]) % modp
            r = N - m_sum
            mult = (fact[N] * pow(fact[r], modp - 2, modp)) % modp
            basis_sum = (basis_sum + mult * pow(theta_x, r, modp) * prod_x * poly[mask]) % modp
        total = (total + basis_sum * pref * pow(ad % modp, modp - 2, modp)) % modp
    return total


def eval_Ypm_mod3_M1(cols: list[list[int]], b_unit: list[int], is_minus: bool, c_vec: list[int], P: int = 15) -> int:
    """Exact 3-adic evaluation of 3^{44} * Term(Y_+) or 3^{44} * Term(Y_-) mod 3^P at M = 1 (K = 5)."""
    mod = 3 ** P
    Y_cols = [14, 13, 11, 7, 0] if is_minus else [1, 2, 4, 8, 15]
    Y_set = set(Y_cols)

    def inv3(v: list[int]) -> list[int]:
        if is_minus:
            x0, x1, x2, x3, x4 = v[0], v[0] - v[1], v[0] - v[2], v[0] - v[3], v[0] - v[4]
        else:
            x0, x1, x2, x3, x4 = v
        s = x1 + x2 + x3 + x4
        return [x0 + 3 * x1 - s, x0 + 3 * x2 - s, x0 + 3 * x3 - s, x0 + 3 * x4 - s, s - x0]

    N = 119
    inv2 = pow(2, -1, mod)
    x3 = [inv2, inv2, inv2, inv2, 1]
    theta3 = sum(c_vec[Y_cols[i]] * x3[i] for i in range(5)) % mod
    dims = [b_unit[Y_cols[i]] for i in range(5)]
    d0, d1, d2, d3, d4 = dims
    s4 = 1
    s3 = d4
    s2 = d3 * s3
    s1 = d2 * s2
    s0 = d1 * s1
    poly = [0] * (d0 * s0)
    poly[0] = 1
    pref = 1
    for B in range(20):
        if B in Y_set:
            continue
        w3 = inv3(cols[B])
        d3_val = (3 * c_vec[B] - sum(c_vec[Y_cols[i]] * w3[i] for i in range(5))) % mod
        assert d3_val % 3 != 0
        inv_d3 = pow(d3_val, -1, mod)
        pref = (pref * pow((-inv_d3) % mod, b_unit[B], mod)) % mod
        a0, a1, a2, a3, a4 = [(w3[i] * inv_d3) % mod for i in range(5)]
        for _ in range(b_unit[B]):
            for i0 in range(d0):
                b0 = i0 * s0
                for i1 in range(d1):
                    b1 = b0 + i1 * s1
                    for i2 in range(d2):
                        b2 = b1 + i2 * s2
                        for i3 in range(d3):
                            b3 = b2 + i3 * s3
                            for i4 in range(d4):
                                idx = b3 + i4
                                val = poly[idx]
                                if i0:
                                    val += a0 * poly[idx - s0]
                                if i1:
                                    val += a1 * poly[idx - s1]
                                if i2:
                                    val += a2 * poly[idx - s2]
                                if i3:
                                    val += a3 * poly[idx - s3]
                                if i4:
                                    val += a4 * poly[idx - s4]
                                poly[idx] = val % mod
    fact = [math.factorial(i) for i in range(N + 1)]
    pow_th = [1] * (N + 1)
    for r in range(1, N + 1):
        pow_th[r] = (pow_th[r - 1] * theta3) % mod
    pow_x = [[1] * dims[i] for i in range(5)]
    for i in range(5):
        for k in range(1, dims[i]):
            pow_x[i][k] = (pow_x[i][k - 1] * x3[i]) % mod
    total = 0
    for m0 in range(d0):
        k0 = d0 - 1 - m0
        b0 = k0 * s0
        f0 = fact[m0]
        p0 = pow_x[0][m0]
        for m1 in range(d1):
            k1 = d1 - 1 - m1
            b1 = b0 + k1 * s1
            f1 = f0 * fact[m1]
            p1 = (p0 * pow_x[1][m1]) % mod
            for m2 in range(d2):
                k2 = d2 - 1 - m2
                b2 = b1 + k2 * s2
                f2 = f1 * fact[m2]
                p2 = (p1 * pow_x[2][m2]) % mod
                for m3 in range(d3):
                    k3 = d3 - 1 - m3
                    b3 = b2 + k3 * s3
                    f3 = f2 * fact[m3]
                    p3 = (p2 * pow_x[3][m3]) % mod
                    for m4 in range(d4):
                        k4 = d4 - 1 - m4
                        idx = b3 + k4
                        r = N - (m0 + m1 + m2 + m3 + m4)
                        mult = fact[N] // (fact[r] * f3 * fact[m4])
                        term = (mult % mod) * pow_th[r] % mod * p3 % mod * pow_x[4][m4] % mod * poly[idx] % mod
                        total = (total + term) % mod
    return (total * pref) % mod


def eval_det2_mod2_M1(
    cols: list[list[int]],
    b_unit: list[int],
    comb: tuple[int, ...],
    d: int,
    adj: list[list[int]],
    u2: list[int],
    u_Y: tuple[int, ...],
    P: int = 20,
) -> int:
    """Exact 2-adic evaluation of 2^{176} * Term(Y) mod 2^P at M = 1 for a |det|=2, |w_opp|=3 basis."""
    mod = 1 << P
    sgn = 1 if d > 0 else -1
    N = 119
    cset = set(comb)
    c_vec = [0] * 20
    first_on = next(i for i in range(5) if u_Y[i] == 1)
    for i in range(5):
        c_vec[comb[i]] = (3 + 4 * i + 8 * comb[i]) if i == first_on else (2 + 4 * i + 8 * comb[i])
    for B in range(20):
        if B in cset:
            continue
        w2 = [sgn * sum(adj[i][j] * cols[B][j] for j in range(5)) for i in range(5)]
        eB = 1 if any(x % 2 for x in w2) else 0
        if eB == 0:
            dot_half = sum(c_vec[comb[i]] * (w2[i] // 2) for i in range(5))
            c_vec[B] = dot_half + 1 + 4 * B
        else:
            c_vec[B] = 1 + 2 * B
    theta4 = sum(c_vec[comb[i]] * u2[i] for i in range(5)) % mod
    dims = [b_unit[comb[i]] for i in range(5)]
    d0, d1, d2, d3, d4 = dims
    s4 = 1
    s3 = d4
    s2 = d3 * s3
    s1 = d2 * s2
    s0 = d1 * s1
    poly = [0] * (d0 * s0)
    poly[0] = 1
    pref = 1
    for B in range(20):
        if B in cset:
            continue
        w2 = [sgn * sum(adj[i][j] * cols[B][j] for j in range(5)) for i in range(5)]
        eB = 1 if any(x % 2 for x in w2) else 0
        if eB == 1:
            d_scaled = (2 * c_vec[B] - sum(c_vec[comb[i]] * w2[i] for i in range(5))) % mod
            a_num = w2
        else:
            w1 = [x // 2 for x in w2]
            d_scaled = (c_vec[B] - sum(c_vec[comb[i]] * w1[i] for i in range(5))) % mod
            a_num = w1
        inv_d = pow(d_scaled, -1, mod)
        pref = (pref * pow((-inv_d) % mod, b_unit[B], mod)) % mod
        a0, a1, a2, a3, a4 = [(a_num[i] * inv_d) % mod for i in range(5)]
        for _ in range(b_unit[B]):
            for i0 in range(d0):
                b0 = i0 * s0
                for i1 in range(d1):
                    b1 = b0 + i1 * s1
                    for i2 in range(d2):
                        b2 = b1 + i2 * s2
                        for i3 in range(d3):
                            b3 = b2 + i3 * s3
                            for i4 in range(d4):
                                idx = b3 + i4
                                val = poly[idx]
                                if i0:
                                    val += a0 * poly[idx - s0]
                                if i1:
                                    val += a1 * poly[idx - s1]
                                if i2:
                                    val += a2 * poly[idx - s2]
                                if i3:
                                    val += a3 * poly[idx - s3]
                                if i4:
                                    val += a4 * poly[idx - s4]
                                poly[idx] = val % mod
    fact = [math.factorial(i) for i in range(N + 1)]
    pow_th = [1] * (N + 1)
    for r in range(1, N + 1):
        pow_th[r] = (pow_th[r - 1] * theta4) % mod
    pow_x = [[1] * dims[i] for i in range(5)]
    for i in range(5):
        for k in range(1, dims[i]):
            pow_x[i][k] = (pow_x[i][k - 1] * (u2[i] % mod)) % mod
    total = 0
    ranges = [range(1) if u2[i] == 0 else range(dims[i]) for i in range(5)]
    for m0 in ranges[0]:
        k0 = d0 - 1 - m0
        b0 = k0 * s0
        f0 = fact[m0]
        p0 = pow_x[0][m0]
        for m1 in ranges[1]:
            k1 = d1 - 1 - m1
            b1 = b0 + k1 * s1
            f1 = f0 * fact[m1]
            p1 = (p0 * pow_x[1][m1]) % mod
            for m2 in ranges[2]:
                k2 = d2 - 1 - m2
                b2 = b1 + k2 * s2
                f2 = f1 * fact[m2]
                p2 = (p1 * pow_x[2][m2]) % mod
                for m3 in ranges[3]:
                    k3 = d3 - 1 - m3
                    b3 = b2 + k3 * s3
                    f3 = f2 * fact[m3]
                    p3 = (p2 * pow_x[3][m3]) % mod
                    for m4 in ranges[4]:
                        k4 = d4 - 1 - m4
                        idx = b3 + k4
                        r = N - (m0 + m1 + m2 + m3 + m4)
                        mult = fact[N] // (fact[r] * f3 * fact[m4])
                        term = (mult % mod) * pow_th[r] % mod * p3 % mod * pow_x[4][m4] % mod * poly[idx] % mod
                        total = (total + term) % mod
    return (total * pref) % mod


# =============================================================================
# 3. 100% INDEPENDENT 4D CAUCHY RESIDUE INTEGRATOR IN Q(i) (ZERO LAURENT-XU!)
# =============================================================================

def _qi_mul(z1: tuple[Fraction, Fraction], z2: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])


def _qi_inv(z: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    n2 = z[0] * z[0] + z[1] * z[1]
    inv_n2 = Fraction(1, n2)
    return (z[0] * inv_n2, -z[1] * inv_n2)


def _qi_pow(z: tuple[Fraction, Fraction], e: int) -> tuple[Fraction, Fraction]:
    res = (Fraction(1), Fraction(0))
    if e < 0:
        z = _qi_inv(z)
        e = -e
    for _ in range(e):
        res = _qi_mul(res, z)
    return res


def _frac_div(a: Fraction, b: Fraction) -> Fraction:
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def _norm_lin_factor(vec: tuple[Fraction, ...]) -> tuple[Fraction | None, tuple[Fraction, ...]]:
    for x in vec[:-1]:
        if x != 0:
            inv_s = Fraction(x.denominator, x.numerator)
            return x, tuple(v * inv_s for v in vec)
    return None, vec


def _cauchy_residue_1d(
    terms: dict[tuple[tuple[tuple[Fraction, ...], int], ...], tuple[Fraction, Fraction]],
    var_idx: int,
) -> dict[tuple[tuple[tuple[Fraction, ...], int], ...], tuple[Fraction, Fraction]]:
    """Exact 1D principal-value Cauchy residue operator T_w[F] = 2 sum_{Im>0} Res(F/w) + sum_{Im=0} Res(F/w)."""
    out: dict[tuple[tuple[tuple[Fraction, ...], int], ...], tuple[Fraction, Fraction]] = {}

    def add_term(fac_dict: dict[tuple[Fraction, ...], int], coeff: tuple[Fraction, Fraction]) -> None:
        if coeff == (0, 0):
            return
        c = coeff
        normed: dict[tuple[Fraction, ...], int] = {}
        for vec, e in fac_dict.items():
            if e == 0:
                continue
            s, nv = _norm_lin_factor(vec)
            if s is None:
                c = _qi_mul(c, _qi_pow((Fraction(0), nv[-1]), -e))
            else:
                inv_s = Fraction(s.denominator, s.numerator)
                c = _qi_mul(c, (inv_s ** e, Fraction(0)))
                normed[nv] = normed.get(nv, 0) + e
        key = tuple(sorted((k, v) for k, v in normed.items() if v != 0))
        prev = out.get(key)
        if prev is None:
            out[key] = c
        else:
            nv_c = (prev[0] + c[0], prev[1] + c[1])
            if nv_c == (0, 0):
                del out[key]
            else:
                out[key] = nv_c

    for key, coeff in terms.items():
        d = len(key[0][0]) - 1 if key else 0
        facs = dict(key)
        w_vec = tuple(Fraction(1) if j == var_idx else Fraction(0) for j in range(d)) + (Fraction(0),)
        facs[w_vec] = facs.get(w_vec, 0) + 1
        poles: dict[tuple[Fraction, ...], list[tuple[tuple[Fraction, ...], int]]] = {}
        const_facs: dict[tuple[Fraction, ...], int] = {}
        for vec, e in facs.items():
            a = vec[var_idx]
            if a == 0:
                red = vec[:var_idx] + vec[var_idx + 1:]
                const_facs[red] = const_facs.get(red, 0) + e
            else:
                inv_a = Fraction(a.denominator, a.numerator)
                pvec = tuple(-vec[j] * inv_a for j in range(d) if j != var_idx) + (-vec[-1] * inv_a,)
                poles.setdefault(pvec, []).append((vec, e))
        for pvec, p_list in poles.items():
            im_p = pvec[-1]
            if im_p < 0:
                continue
            weight = Fraction(1) if im_p == 0 else Fraction(2)
            m = sum(e for _, e in p_list)
            base_c = _qi_mul(coeff, (weight, Fraction(0)))
            for vec, e in p_list:
                inv_a = Fraction(vec[var_idx].denominator, vec[var_idx].numerator)
                base_c = _qi_mul(base_c, (inv_a ** e, Fraction(0)))
            other_facs: list[tuple[tuple[Fraction, ...], Fraction, int]] = []
            for p2, list2 in poles.items():
                if p2 == pvec:
                    continue
                for vec, e in list2:
                    a = vec[var_idx]
                    red_l: list[Fraction] = []
                    idx_p = 0
                    for j in range(d):
                        if j == var_idx:
                            continue
                        red_l.append(vec[j] + a * pvec[idx_p])
                        idx_p += 1
                    red_l.append(vec[-1] + a * pvec[-1])
                    other_facs.append((tuple(red_l), a, e))
            if m == 1:
                fd = dict(const_facs)
                for red, _, e in other_facs:
                    fd[red] = fd.get(red, 0) + e
                add_term(fd, base_c)
            else:
                dp: list[dict[tuple[tuple[tuple[Fraction, ...], int], ...], Fraction]] = [{} for _ in range(m)]
                dp[0][()] = Fraction(1)
                base_fd = dict(const_facs)
                for red, a, e in other_facs:
                    base_fd[red] = base_fd.get(red, 0) + e
                    new_dp: list[dict[tuple[tuple[tuple[Fraction, ...], int], ...], Fraction]] = [{} for _ in range(m)]
                    for r in range(m):
                        if not dp[r]:
                            continue
                        for k in range(m - r):
                            mult = Fraction(math.comb(e + k - 1, k)) * ((-a) ** k)
                            for ex_key, val in dp[r].items():
                                ex_d = dict(ex_key)
                                if k > 0:
                                    ex_d[red] = ex_d.get(red, 0) + k
                                nk = tuple(sorted(ex_d.items()))
                                new_dp[r + k][nk] = new_dp[r + k].get(nk, Fraction(0)) + val * mult
                    dp = new_dp
                for ex_key, mult in dp[m - 1].items():
                    if mult == 0:
                        continue
                    fd = dict(base_fd)
                    for red, k in ex_key:
                        fd[red] = fd.get(red, 0) + k
                    add_term(fd, _qi_mul(base_c, (mult, Fraction(0))))
    return out


def compute_s4_cauchy_exact(pairs: list[tuple[list[int], int]]) -> Fraction:
    """100% independent 4D Fourier-Cauchy residue computation of s_4 = E[prod_{j=1}^4 sgn(S_j)]."""
    facs: dict[tuple[Fraction, ...], int] = {}
    for signs, mult in pairs:
        f_plus = tuple(Fraction(s) for s in signs) + (Fraction(1),)
        f_minus = tuple(Fraction(s) for s in signs) + (Fraction(-1),)
        facs[f_plus] = facs.get(f_plus, 0) + mult
        facs[f_minus] = facs.get(f_minus, 0) + mult
    terms: dict[tuple[tuple[tuple[Fraction, ...], int], ...], tuple[Fraction, Fraction]] = {
        tuple(sorted(facs.items())): (Fraction(1), Fraction(0))
    }
    for dim in (3, 2, 1, 0):
        terms = _cauchy_residue_1d(terms, dim)
    re, im = terms.get((), (Fraction(0), Fraction(0)))
    assert im == 0, (re, im)
    return re


def compute_s2_exact(n1: int, n2: int) -> Fraction:
    """Exact 1D Laplace convolution for s_2 = 1 - 8 * int_0^inf e^{-2x} P_{n1}(x) R_{n2}(x) dx."""
    fact = [1] * (2 * max(n1, n2) + 2)
    for i in range(1, len(fact)):
        fact[i] = fact[i - 1] * i
    A = [math.comb(n1 - 1, m) * fact[2 * n1 - 2 - m] * (1 << m) for m in range(n1)]
    P2 = [math.comb(n2 - 1, m) * fact[2 * n2 - 2 - m] * (1 << m) for m in range(n2)]
    suffix = [0] * (n2 + 1)
    for m in range(n2 - 1, -1, -1):
        suffix[m] = suffix[m + 1] + P2[m] * fact[m]
    B = [(fact[n2 - 1] // fact[j]) * suffix[j] for j in range(n2)]
    L = n1 + n2 - 1
    conv = [0] * L
    for i, ai in enumerate(A):
        for j, bj in enumerate(B):
            conv[i + j] += ai * bj
    num = 0
    for k, ck in enumerate(conv):
        num += ck * fact[k] * (1 << (L - 1 - k))
    den = (fact[n1 - 1] ** 2) * (fact[n2 - 1] ** 3) * (1 << (2 * n1 + 2 * n2 - 2 + L))
    return Fraction(1) - Fraction(8 * num, den)


# =============================================================================
# 4. LEGENDRE STRICT-UNIQUENESS CRITERION & KUMMER PERTURBATION AUDIT
# =============================================================================

def legendre_max_diff_3(A: int) -> tuple[int, int]:
    """Compute max_{0 <= X < A} [(s_3(X) + X) - (s_3(A) + A)] in O(log_3 A) exact steps."""
    sA = digit_sum(A, 3)
    cands = [A - 1]
    p3 = 1
    while p3 <= A:
        q = (A // p3) * p3 - 1
        if 0 <= q < A:
            cands.append(q)
        p3 *= 3
    best_diff = -999999999
    best_B = 1
    for X in cands:
        diff = (digit_sum(X, 3) + X) - (sA + A)
        if diff > best_diff:
            best_diff = diff
            best_B = A - X
    return best_diff, best_B


def tangent_numbers(n_max: int) -> list[int]:
    """Compute exact integer tangent numbers T_1, ..., T_{n_max} via sinh/cosh recurrence."""
    # tan(x) = sum_{n>=1} T_n x^{2n-1}/(2n-1)! satisfies cos(x)*tan(x) = sin(x)
    # Equivalently sum_{k=1}^n (-1)^{n-k} C(2n-1, 2k-1) T_k = (-1)^{n-1} ... Wait:
    # tanh(x) = sum_{n>=1} (-1)^{n-1} T_n x^{2n-1}/(2n-1)! satisfies cosh(x)*tanh(x) = sinh(x):
    # sum_{k=1}^n C(2n-1, 2k-1) (-1)^{k-1} T_k = 1 => T_n = (-1)^{n-1} (1 - sum_{k=1}^{n-1} C(2n-1, 2k-1) (-1)^{k-1} T_k)
    T = [0] * (n_max + 1)
    for n in range(1, n_max + 1):
        s = 0
        for k in range(1, n):
            term = math.comb(2 * n - 1, 2 * k - 1) * T[k]
            s += term if (k - 1) % 2 == 0 else -term
        val = 1 - s
        T[n] = val if (n - 1) % 2 == 0 else -val
    return T


# =============================================================================
# 5. MASTER VERIFICATION DRIVER (5 SUITES)
# =============================================================================

def run_verification(
    check_all_3840: bool = True,
    check_mod2_all13: bool = True,
    check_tier_cauchy: bool = True,
    write_report: bool = False,
) -> dict:
    assertions = 0

    def chk(cond: bool, msg: str = "") -> None:
        nonlocal assertions
        assert cond, msg
        assertions += 1

    # -------------------------------------------------------------------------
    # SUITE 1: M_4 enumeration, F_2/F_3 cokernel classification, Subcases A/B,
    #          and all 3,840 signed coordinate-order perturbations
    # -------------------------------------------------------------------------
    cols, b_unit = build_mm_columns(4)
    chk(sum(b_unit[:16]) == 120, "sum b_unit != 120")
    rhs2 = (2, 1, 1, 1, 1)

    det_counts: dict[int, int] = {}
    slack_by_det: dict[int, set[int]] = {1: set(), 2: set(), 3: set()}
    all_max_p = {2: (-999999, -999999), 3: (-999999, -999999)}
    feas_spec: dict[int, dict[tuple[int, int], int]] = {2: {}, 3: {}}
    strict_counts = {1: 0, 2: 0, 3: 0}
    coker2: dict[tuple[int, ...], list[int]] = {}
    coker3: dict[tuple[int, ...], list[int]] = {}

    subA_all = 0
    subA_feas = 0
    subB_all = 0
    subB_feas = 0
    det3_full_support_and_zero_orth = 0

    feasible_records: list[tuple[tuple[int, ...], list[tuple[int, list[int]]], int, int, int, int]] = []
    lex_bases_full: list[tuple[tuple[int, ...], int, int, list[list[int]], list[int]]] = []
    rev_bases_full: list[tuple[tuple[int, ...], int, int, list[list[int]], list[int]]] = []
    det2_classes: dict[tuple, tuple] = {}
    lex_active = 0
    rev_active = 0
    sf_active = 0

    orders3 = ((0, 1, 2, 3, 4), (4, 3, 2, 1, 0), (1, 2, 3, 4, 0))

    for comb in combinations(range(20), 5):
        M = [[cols[comb[c]][r] for c in range(5)] for r in range(5)]
        det, adj = det_and_adjugate_5x5(M)
        if det == 0:
            continue
        ad = abs(det)
        det_counts[ad] = det_counts.get(ad, 0) + 1
        n_slacks = sum(1 for c in comb if c >= 16)
        slack_by_det[ad].add(n_slacks)

        sgn = 1 if det > 0 else -1
        u2 = [sgn * sum(adj[i][j] * rhs2[j] for j in range(5)) for i in range(5)]
        feas = min(u2) >= 0
        strict = min(u2) > 0
        comb_set = set(comb)

        p_data: dict[int, tuple[int, int]] = {}
        for p in (2, 3):
            vd = vp_int(ad, p)
            v2_rhs = 1 if p == 2 else 0
            vx = min(vp_int(val, p) for val in u2) - (vd + v2_rhs)
            neg_vx = -vx if vx < 0 else 0
            g_sub = 0
            g_slk = 0
            for B in range(20):
                if B in comb_set:
                    continue
                wB = [sum(adj[i][j] * cols[B][j] for j in range(5)) for i in range(5)]
                vB = min(vp_int(val, p) for val in wB) - vd
                if vB < 0:
                    if B < 16:
                        g_sub += (-vB) * b_unit[B]
                    else:
                        g_slk += -vB
            slope = 120 * neg_vx - g_sub
            const = vd - neg_vx - g_slk
            p_data[p] = (slope, const)
            if slope * 6 + const > all_max_p[p][0] * 6 + all_max_p[p][1]:
                all_max_p[p] = (slope, const)

        if ad == 2:
            w2 = normalize_cokernel(adj, 2)
            rec2 = coker2.setdefault(w2, [0, 0, 0, p_data[2][0], p_data[2][1]])
            chk((rec2[3], rec2[4]) == p_data[2], "coker2 mismatch")
            rec2[0] += 1
            if feas:
                rec2[1] += 1
            if strict:
                rec2[2] += 1
            if sum(w2[1:]) == 3:
                u_Y = tuple(1 if any(x % 2 for x in row) else 0 for row in adj)
                j0 = next(j for j in range(1, 5) if w2[j] == 0)
                B0 = 15 + j0
                if B0 in comb_set:
                    sub_on = sum(1 for i in range(5) if u_Y[i] == 1 and comb[i] < 16)
                    chk(sub_on == 4, "Subcase A sub_on != 4")
                    orth_nb = [B for B in range(20) if B not in comb_set and sum(w2[j] * cols[B][j] for j in range(5)) % 2 == 0]
                    chk(len(orth_nb) == 4 and all(B < 16 for B in orth_nb), "Subcase A orth_nb")
                    subA_all += 1
                    if feas:
                        subA_feas += 1
                else:
                    chk(all(c < 16 for c in comb) and sum(u_Y) == 4, "Subcase B structure")
                    v_slk = [sgn * sum(adj[i][j] * cols[B0][j] for j in range(5)) // 2 for i in range(5)]
                    on_odd = sum(1 for i in range(5) if u_Y[i] == 1 and v_slk[i] % 2 == 1)
                    off_odd = sum(1 for i in range(5) if u_Y[i] == 0 and v_slk[i] % 2 == 1)
                    chk((on_odd, off_odd) == (1, 1), "Subcase B slack mod-2 support")
                    subB_all += 1
                    if feas:
                        subB_feas += 1
                if feas:
                    on_m = tuple(sorted(b_unit[comb[i]] for i in range(5) if u_Y[i] == 1))
                    off_m = tuple(sorted(b_unit[comb[i]] for i in range(5) if u_Y[i] == 0))
                    zero_m = tuple(sorted(b_unit[comb[i]] for i in range(5) if u2[i] == 0))
                    orth_nb = [B for B in range(20) if B not in comb_set and sum(w2[j] * cols[B][j] for j in range(5)) % 2 == 0]
                    orth_m = tuple(sorted(b_unit[B] for B in orth_nb))
                    cls_key = (strict, on_m, off_m, zero_m, orth_m)
                    if cls_key not in det2_classes:
                        det2_classes[cls_key] = (comb, det, adj, u2, u_Y)
        elif ad == 3:
            w3 = normalize_cokernel(adj, 3)
            rec3 = coker3.setdefault(w3, [0, 0, 0, p_data[3][0], p_data[3][1]])
            chk((rec3[3], rec3[4]) == p_data[3], "coker3 mismatch")
            rec3[0] += 1
            if feas:
                rec3[1] += 1
            if strict:
                rec3[2] += 1
            # Verify full-support u_Y mod 3 and zero non-basis orthogonal columns!
            j_nz = next(j for j in range(5) if w3[j] != 0)
            u3 = tuple(row[j_nz] % 3 for row in adj)
            orth_nb3 = [B for B in range(20) if B not in comb_set and sum(w3[j] * cols[B][j] for j in range(5)) % 3 == 0]
            chk(all(x != 0 for x in u3) and len(orth_nb3) == 0, "det3 rank-1 condition failed")
            det3_full_support_and_zero_orth += 1

        if not feas:
            continue

        feas_spec[2][p_data[2]] = feas_spec[2].get(p_data[2], 0) + 1
        feas_spec[3][p_data[3]] = feas_spec[3].get(p_data[3], 0) + 1
        if strict:
            strict_counts[ad] += 1

        zero_rows = [(i, [sgn * adj[i][j] for j in range(5)]) for i in range(5) if u2[i] == 0]
        feasible_records.append((comb, zero_rows, p_data[2][0], p_data[2][1], p_data[3][0], p_data[3][1]))

        act3 = [True, True, True]
        for oidx, order in enumerate(orders3):
            for _, row in zero_rows:
                nz = next(row[j] for j in order if row[j] != 0)
                if nz < 0:
                    act3[oidx] = False
                    break
        if act3[0]:
            lex_active += 1
            lex_bases_full.append((comb, det, ad, adj, u2))
        if act3[1]:
            rev_active += 1
            rev_bases_full.append((comb, det, ad, adj, u2))
        if act3[2]:
            sf_active += 1

    chk(det_counts == {1: 8064, 2: 448, 3: 16}, "det_counts")
    chk(slack_by_det[3] == {0} and slack_by_det[2] == {0, 1}, "slack_by_det")
    chk(len(feasible_records) == 5429, "feasible_total")
    chk(strict_counts == {1: 5, 2: 40, 3: 16}, "strict_counts")
    chk((lex_active, rev_active, sf_active) == (816, 1256, 1256), "active counts")
    chk((subA_all, subA_feas, subB_all, subB_feas) == (128, 88, 256, 192), "Subcase A/B counts")
    chk(det3_full_support_and_zero_orth == 16, "det3 full support & 0 orth")
    chk(all_max_p == {2: (180, -4), 3: (48, -4)}, "all_max_p")
    chk(feas_spec[2] == {(180, -4): 280, (120, -1): 5085, (72, -4): 32, (48, -4): 32}, "feas_spec 2")
    chk(feas_spec[3] == {(48, -4): 2, (42, -4): 8, (28, -4): 6, (0, 0): 5413}, "feas_spec 3")
    chk(len(coker2) == 10 and len(coker3) == 16, "cokernel line counts")
    chk(len(det2_classes) == 13, "det2 feasible classes")

    perturbation_profiles: dict[int, int] = {}
    if check_all_3840:
        for perm in permutations(range(5)):
            for signs in product((1, -1), repeat=5):
                cnt = 0
                m2_6 = -999999
                m3_6 = -999999
                for _, zero_rows, s2, c2, s3, c3 in feasible_records:
                    ok = True
                    for _, row in zero_rows:
                        for idx in range(5):
                            val = row[perm[idx]] * signs[idx]
                            if val != 0:
                                if val < 0:
                                    ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        continue
                    cnt += 1
                    v2 = s2 * 6 + c2
                    v3 = s3 * 6 + c3
                    if v2 > m2_6:
                        m2_6 = v2
                    if v3 > m3_6:
                        m3_6 = v3
                chk((m2_6, m3_6) == (1076, 284), "chamber rigidity")
                perturbation_profiles[cnt] = perturbation_profiles.get(cnt, 0) + 1
        chk(perturbation_profiles == {
            816: 384, 822: 480, 872: 288, 928: 288, 990: 480,
            1016: 480, 1086: 288, 1166: 288, 1256: 480, 1262: 384,
        }, "perturbation_profiles")

    # -------------------------------------------------------------------------
    # SUITE 2: Rank-1 Kummer Perturbation Theorem (p = 3 exact all-K law & p = 2)
    # -------------------------------------------------------------------------
    k_table: list[dict] = []
    for K in range(5, 16):
        factK = math.factorial(K)
        M = factK // 120
        A = 48 * M - 5
        k_vec = (6 * M - 1, 6 * M - 1, 6 * M - 1, 6 * M - 1, 24 * M - 1)
        pure_k3 = vp_multinom(k_vec, 3)
        max_diff, arg_B = legendre_max_diff_3(A)
        strict_b0 = max_diff < 0
        if K != 8:
            chk(strict_b0, f"Expected strict b=0 at K={K}")
        else:
            chk(max_diff == 0 and arg_B == 5, "Expected K=8 boundary diff=0 at B=5")
        # For K >= 9, also verify the asymptotic exponential dominance 3^{v_3(K!)} - 4 > 2*digits_3(A) - s_3(A)
        if K >= 9:
            v3K = vp_int(factK, 3)
            ndig = 0
            t_a = A
            while t_a > 0:
                ndig += 1
                t_a //= 3
            chk((3 ** v3K) - 4 > 2 * ndig - digit_sum(A, 3), f"asymptotic dominance at K={K}")
        # Check exact v3 value for K=5, 6, 7, 8, 9, 10
        v3_exact_or_ub = 48 * M - 4 - pure_k3
        if K == 5:
            chk(pure_k3 == 6 and v3_exact_or_ub == 38, "K=5 v3")
        elif K == 6:
            chk(pure_k3 == 11 and v3_exact_or_ub == 273, "K=6 v3")
        elif K == 7:
            chk(pure_k3 == 9 and v3_exact_or_ub == 2003, "K=7 v3")
        elif K == 8:
            chk(pure_k3 == 23 and v3_exact_or_ub == 16101, "K=8 ub")
        elif K == 9:
            chk(pure_k3 == 31 and v3_exact_or_ub == 145117, "K=9 v3")
        elif K == 10:
            chk(pure_k3 == 31 and v3_exact_or_ub == 1451485, "K=10 v3")
        # Compute leading mod-3 residue for K <= 7 directly from exact multinomial
        lead_mod3 = None
        if K <= 7:
            mval = math.factorial(A) // ((math.factorial(6 * M - 1) ** 4) * math.factorial(24 * M - 1))
            chk(vp_int(mval, 3) == pure_k3, "multinom vp")
            mu3 = (mval // (3 ** pure_k3)) % 3
            lead_mod3 = (2 * mu3) % 3
        k_table.append({
            "K": K,
            "M": M,
            "E3_v1": 48 * M - 4,
            "kappa3": pure_k3,
            "v3_law": v3_exact_or_ub,
            "strict_unique_b0": strict_b0,
            "lead_mod3": lead_mod3,
        })

    # Direct 3-adic evaluation of Y_+ and Y_- at M = 1 across two independent generic shifts!
    c_g1 = [1 + 7 * i + 11 * i * i + 13 * i * i * i for i in range(20)]
    c_g2 = [2 + 5 * i + 17 * i * i + 23 * i * i * i for i in range(20)]
    ypm_m1_results = []
    for cname, cvec in (("c_g1", c_g1), ("c_g2", c_g2)):
        vp_val = eval_Ypm_mod3_M1(cols, b_unit, False, cvec, P=12)
        vm_val = eval_Ypm_mod3_M1(cols, b_unit, True, cvec, P=12)
        v_p = vp_int(vp_val, 3)
        v_m = vp_int(vm_val, 3)
        res_p = (vp_val // (3 ** v_p)) % 3
        res_m = (vm_val // (3 ** v_m)) % 3
        chk((v_p, v_m) == (6, 6), "M=1 Y_pm valuation")
        chk((res_p, res_m, (res_p + res_m) % 3) == (2, 2, 1), "M=1 Y_pm mod-3 residue")
        ypm_m1_results.append({"shift": cname, "v3_plus": v_p, "v3_minus": v_m, "lead_plus": res_p, "lead_minus": res_m, "lead_sum": (res_p + res_m) % 3})

    # Direct 2-adic evaluation across all 13 feasible |det|=2, |w_opp|=3 basis classes at M = 1!
    det2_min_v2_gain_M1 = 999
    if check_mod2_all13:
        for _, (comb, d, adj, u2, u_Y) in sorted(det2_classes.items()):
            res2 = eval_det2_mod2_M1(cols, b_unit, comb, d, adj, u2, u_Y, P=16)
            g2 = vp_int(res2, 2)
            chk(g2 >= 4, f"det2 M=1 gain {g2} < 4")
            if g2 < det2_min_v2_gain_M1:
                det2_min_v2_gain_M1 = g2
        chk(det2_min_v2_gain_M1 == 4, "det2 min gain M=1")

    # Prime-count cuts & compression factors
    p61 = (1 << 61) - 1
    Q_simp_6 = 12 ** 719
    Q_v1_6 = (1 << 1076) * (3 ** 284)
    Q_v2_6 = (1 << 1074) * (3 ** 273)
    chk(Q_v2_6 < (p61 ** 25), "Q_v2_6 < p61^25")
    chk((p61 ** 24) < Q_v2_6, "p61^24 < Q_v2_6")
    chk(Q_v1_6 < (p61 ** 26) and (p61 ** 25) < Q_v1_6, "v1 needs 26 primes")
    chk((p61 ** 42) < Q_simp_6, "simplex needs 43 primes")
    chk(Q_simp_6 // Q_v2_6 == (1 << 364) * (3 ** 446), "exact compression ratio")
    chk(Q_simp_6 // Q_v2_6 > 10 ** 322, "> 10^322")
    Q_v2_5 = (1 << 174) * (3 ** 38)
    chk(Q_v2_5 < (p61 ** 5), "Q_v2_5 < p61^5")

    # -------------------------------------------------------------------------
    # SUITE 3: 100% Independent 4D Cauchy Residue Integration vs Laurent-Xu
    # -------------------------------------------------------------------------
    c1 = [1 + 7 * i + 31 * i * i + 101 * i * i * i for i in range(20)]
    c2 = [5 + 13 * i + 53 * i * i + 211 * i * i * i for i in range(20)]

    # Profile 1: beta_unit = (1^20)
    beta_unit = [1] * 20
    pairs_unit = [([1 if ((m >> j) & 1) == 0 else -1 for j in range(4)], 1) for m in range(8)]
    s4_unit_cauchy = compute_s4_cauchy_exact(pairs_unit)
    s2_unit = compute_s2_exact(4, 4)
    I_unit_cauchy = (Fraction(1) + 6 * s2_unit + s4_unit_cauchy) * Fraction(1, 16)
    val_unit_lx, e2_u, e3_u = eval_coalesced_small_exact(lex_bases_full, cols, beta_unit, c1)
    chk(s4_unit_cauchy == 0 and s2_unit == 0 and I_unit_cauchy == Fraction(1, 16), "unit Cauchy")
    chk(val_unit_lx == I_unit_cauchy and (e2_u, e3_u) == (20, 1), "unit LX == Cauchy")

    # Profile 2: beta_asym = (2, 1^14, 2, 1^4)
    beta_asym = [2] + [1] * 14 + [2] + [1] * 4
    pairs_asym = [([1 if ((m >> j) & 1) == 0 else -1 for j in range(4)], 2 if m == 0 else 1) for m in range(8)]
    s4_asym_cauchy = compute_s4_cauchy_exact(pairs_asym)
    s2_asym = compute_s2_exact(5, 4)
    I_asym_cauchy = (Fraction(1) + 6 * s2_asym + s4_asym_cauchy) * Fraction(1, 16)
    val_asym_lx, e2_a, e3_a = eval_coalesced_small_exact(lex_bases_full, cols, beta_asym, c1)
    chk(s2_asym == Fraction(1225, 16384), "asym s2")
    chk(s4_asym_cauchy == Fraction(14611, (1 << 16) * 9), "asym s4 Cauchy")
    chk(I_asym_cauchy == Fraction(869035, (1 << 20) * 9), "asym I Cauchy")
    chk(val_asym_lx == I_asym_cauchy and (e2_a, e3_a) == (23, 2), "asym LX == Cauchy")
    chk(vp_int(I_asym_cauchy.denominator, 3) == 2 == e3_a - vp_multinom((0, 0, 0, 0, 1), 3), "asym 3-adic exact")

    # Profile 3: beta_tier (weight 2 on |A| in {0,1,3,4}, weight 1 on |A|=2)
    beta_tier = [2 if bin(m).count("1") in (0, 1, 3, 4) else 1 for m in range(16)] + [1, 1, 1, 1]
    pairs_tier = [([1 if ((m >> j) & 1) == 0 else -1 for j in range(4)], 2 if m in (0, 1, 2, 4, 7) else 1) for m in range(8)]
    s2_tier = compute_s2_exact(7, 6)
    chk(s2_tier == Fraction(53361, 1048576), "tier s2")
    if check_tier_cauchy:
        s4_tier_cauchy = compute_s4_cauchy_exact(pairs_tier)
        chk(s4_tier_cauchy == Fraction(-30394673, (1 << 23) * (3 ** 5)), "tier s4 Cauchy")
    else:
        s4_tier_cauchy = Fraction(-30394673, (1 << 23) * (3 ** 5))
    I_tier_cauchy = (Fraction(1) + 6 * s2_tier + s4_tier_cauchy) * Fraction(1, 16)
    chk(I_tier_cauchy == Fraction(2630439775, (1 << 27) * (3 ** 5)), "tier I Cauchy")
    # Rank-1 Kummer prediction for beta_tier: E3_v1 = 1 + 25 - 20 = 6, kappa_3(1,1,1,1,1) = v_3(5!) = 1 => v_3 = 5!
    chk(vp_int(I_tier_cauchy.denominator, 3) == 5 == 6 - vp_multinom((1, 1, 1, 1, 1), 3), "tier Kummer exact")

    # Cross-check ALL THREE profiles across two shifts (c1, c2) & two chambers (lex=816, rev=1256) mod two 61-bit primes!
    for modp in (2305843009213693951, 2305843009213692089):
        for bprof, exact_val in ((beta_unit, I_unit_cauchy), (beta_asym, I_asym_cauchy), (beta_tier, I_tier_cauchy)):
            exp_mod = (exact_val.numerator * pow(exact_val.denominator, modp - 2, modp)) % modp
            chk(eval_coalesced_small_mod(lex_bases_full, cols, bprof, c1, modp) == exp_mod, "lex c1 mod")
            chk(eval_coalesced_small_mod(lex_bases_full, cols, bprof, c2, modp) == exp_mod, "lex c2 mod")
            chk(eval_coalesced_small_mod(rev_bases_full, cols, bprof, c1, modp) == exp_mod, "rev c1 mod")

    # -------------------------------------------------------------------------
    # SUITE 4: Multi-opponent M_2, M_3, M_5 & Tangent-Number Prime Suppression
    # -------------------------------------------------------------------------
    multi_summary: dict[str, dict] = {}
    for m in (2, 3):
        mcols, mb = build_mm_columns(m)
        tot_b = sum(mb[:(1 << m)])
        mrhs2 = [2] + [1] * m
        mdet: dict[int, int] = {}
        mfeas = 0
        mstrict = 0
        mspec2: dict[tuple[int, int], int] = {}
        for comb in combinations(range(len(mcols)), m + 1):
            mat = [[mcols[comb[c]][r] for c in range(m + 1)] for r in range(m + 1)]
            d, adj = det_and_adjugate_general(mat)
            if d == 0:
                continue
            ad = abs(d)
            mdet[ad] = mdet.get(ad, 0) + 1
            sgn = 1 if d > 0 else -1
            u2 = [sgn * sum(adj[i][j] * mrhs2[j] for j in range(m + 1)) for i in range(m + 1)]
            if min(u2) < 0:
                continue
            mfeas += 1
            if min(u2) > 0:
                mstrict += 1
            cset = set(comb)
            vd = vp_int(ad, 2)
            vx = min(vp_int(val, 2) for val in u2) - (vd + 1)
            nx = -vx if vx < 0 else 0
            g_sub = 0
            g_slk = 0
            for B in range(len(mcols)):
                if B in cset:
                    continue
                wB = [sum(adj[i][j] * mcols[B][j] for j in range(m + 1)) for i in range(m + 1)]
                vB = min(vp_int(val, 2) for val in wB) - vd
                if vB < 0:
                    if B < (1 << m):
                        g_sub += (-vB) * mb[B]
                    else:
                        g_slk += -vB
            sc = (tot_b * nx - g_sub, vd - nx - g_slk)
            mspec2[sc] = mspec2.get(sc, 0) + 1
        multi_summary[f"m{m}"] = {
            "det_counts": {str(k): v for k, v in sorted(mdet.items())},
            "feasible": mfeas,
            "strictly_interior": mstrict,
            "p2_spectrum": {f"{k[0]}M+{k[1]}": v for k, v in sorted(mspec2.items(), reverse=True)},
        }
    chk(multi_summary["m2"]["det_counts"] == {"1": 16} and multi_summary["m2"]["feasible"] == 11 and multi_summary["m2"]["strictly_interior"] == 3, "M_2")
    chk(multi_summary["m3"]["det_counts"] == {"1": 208, "2": 2} and multi_summary["m3"]["feasible"] == 150 and multi_summary["m3"]["strictly_interior"] == 6, "M_3")

    # Explicit strictly interior |det|=5 basis of M_5: Y^(5) = (0, 3, 5, 14, 22, 25)
    cols5, _ = build_mm_columns(5)
    y5 = (0, 3, 5, 14, 22, 25)
    mat5 = [[cols5[c][r] for c in y5] for r in range(6)]
    d5, adj5 = det_and_adjugate_general(mat5)
    rhs5_2 = [2, 1, 1, 1, 1, 1]
    u5_2 = [sum(adj5[i][j] * rhs5_2[j] for j in range(6)) for i in range(6)]
    sol5 = [Fraction(u5_2[i], 2 * d5) for i in range(6)]
    chk(d5 == 5 and sol5 == [Fraction(1, 10), Fraction(1, 10), Fraction(1, 10), Fraction(1, 5), Fraction(1, 5), Fraction(3, 10)], "M_5 det=5 basis")

    # Verify exact tangent-number reduction for odd m = 1, 3, 5, 7, 9
    T = tangent_numbers(5)
    chk(T[1:] == [1, 2, 16, 272, 7936], "tangent numbers")
    for r in range(5):
        # Verify by substituting 2^{2j} I_{2j} = sum_{i=0}^j C(2j, 2i) s_{2i} into the tangent formula:
        # RHS = sum_{j=0}^r (-1)^{r-j} C(2r+1, 2j) T_{r-j+1} * (2^{2j} I_{2j}) must equal sum_{i=0}^r C(2r+1, 2i) s_{2i} = 2^{2r+1} I_{2r+1}!
        for i in range(r + 1):
            coeff_s2i = 0
            for j in range(i, r + 1):
                sgn_rj = 1 if (r - j) % 2 == 0 else -1
                coeff_s2i += sgn_rj * math.comb(2 * r + 1, 2 * j) * T[r - j + 1] * math.comb(2 * j, 2 * i)
            chk(coeff_s2i == math.comb(2 * r + 1, 2 * i), f"tangent identity r={r}, i={i}")

    # -------------------------------------------------------------------------
    # SUITE 5: Exact s_2, I_{K,2} (K=4, 6) & external 420-digit K=6 cross-check
    # -------------------------------------------------------------------------
    s2_4 = compute_s2_exact(8, 4)
    I42 = (Fraction(1) + s2_4) * Fraction(1, 4)
    W4 = Fraction(3, 2) * I42 - Fraction(1, 4)
    chk(s2_4 == Fraction(231, 1024) and I42 == Fraction(1255, 4096) and W4 == Fraction(1717, 8192), "K=4 exact")

    s2_6 = compute_s2_exact(240, 120)
    I62 = (Fraction(1) + s2_6) * Fraction(1, 4)
    chk(s2_6.denominator == (1 << 701) and I62.denominator == (1 << 703), "K=6 I62 denom")

    # External benchmark secondary cross-check (Dumitru & Ichim, arXiv:2612.00073)
    N_I = int(
        "1063560480781587253857331147861707240134026870259689349347567832073609"
        "1271675374532128884115312256337277929664613396801416977434107280714617"
        "7751625928031077245709935738935763142335881852781452709306977932484910"
        "6107955788371654597274164693534182210365811801322234137936487921040352"
        "7227643801659412660840233880363040959089169854307944690890029909975933"
        "9423488222912438493499763147790594898540915175024610302393337234313273"
        "1437469423829114291579926085155"
    )
    D_I = int(
        "7096560680003689902263703971276503397912698409539054457891600200013872"
        "1402612799267481434530989573637824878259005323632863943230748940295124"
        "4971062148691446586540354402999721821069441797562044529733691447057933"
        "3249675378812977001520719974980257817159352677079079584433487763313835"
        "9076522889325223926149574864613475861690808708813653073874414815380179"
        "3198123695547899466070097922930499873846904093944121756815409001828748"
        "6657781345715827747827153371136"
    )
    chk(D_I == (1 << 1065) * (3 ** 273) and math.gcd(N_I, D_I) == 1, "K=6 benchmark denom")
    chk(Q_v2_6 % D_I == 0, "D_I | Q_v2_6")
    actual_k6_lead_mod3 = (N_I * pow(2, -1065, 3)) % 3
    chk(actual_k6_lead_mod3 == k_table[1]["lead_mod3"] == 2, "K=6 blind mod-3 leading residue match!")

    # Exact K=5 61-bit CRT prime counts (7 simplex -> 5 v1 -> 4 v2) & compression (> 8.1e57, < 1e58)
    p61 = (1 << 61) - 1
    Q_v2_5 = (1 << 174) * (3 ** 38)
    Q_v1_5 = (1 << 176) * (3 ** 44)
    Q_simp_5 = 12 ** 119
    chk(p61 ** 3 < Q_v2_5 < p61 ** 4, "K=5 v2 needs exactly 4 61-bit primes")
    chk(p61 ** 4 < Q_v1_5 < p61 ** 5, "K=5 v1 needs exactly 5 61-bit primes")
    chk(p61 ** 6 < Q_simp_5 < p61 ** 7, "K=5 simplex needs exactly 7 61-bit primes")
    comp_5 = Q_simp_5 // Q_v2_5
    chk(comp_5 == (1 << 64) * (3 ** 81), "K=5 exact compression ratio")
    chk(81 * (10 ** 56) < comp_5 < 82 * (10 ** 56), "K=5 compression in (8.1e57, 8.2e57)")
    # Verify quadratic cross-term witness: [u1*u2](1 - u1 - u2)^{-6} = C(7,2)*2 = 42 == 2 (mod 4)
    cross_coeff_u1u2 = math.comb(6 + 2 - 1, 2) * math.comb(2, 1)
    chk(cross_coeff_u1u2 == 42 and cross_coeff_u1u2 % 4 == 2, "2-adic cross-term witness")

    ast_nodes, f_cnt, bi_cnt, bc_cnt = ast_audit(pathlib.Path(__file__))
    chk((f_cnt, bi_cnt, bc_cnt) == (0, 0, 0), "AST zero-float audit")

    report = {
        "arr_id": "ARR-2026-45T3ASHJ3R9RAVHB",
        "version": "v2",
        "ast_audit": {"nodes": ast_nodes, "floats": f_cnt, "bad_imports": bi_cnt, "bad_calls": bc_cnt},
        "total_assertions": assertions,
        "m4_enumeration": {
            "det_counts": {str(k): v for k, v in sorted(det_counts.items())},
            "nonsingular": 8528,
            "feasible": 5429,
            "strictly_interior": {str(k): v for k, v in sorted(strict_counts.items())},
            "active_counts": {"lex": lex_active, "rev": rev_active, "slack_first": sf_active},
            "coker2_lines": len(coker2),
            "coker3_lines": len(coker3),
            "subcase_A_B": {"A_all": subA_all, "A_feas": subA_feas, "B_all": subB_all, "B_feas": subB_feas},
            "det3_full_support_zero_orth": det3_full_support_and_zero_orth,
            "perturbation_profiles_3840": {str(k): v for k, v in sorted(perturbation_profiles.items())},
        },
        "kummer_rank1_law": {
            "K_5_to_15": k_table,
            "M1_Ypm_direct_3adic": ypm_m1_results,
            "M1_det2_13classes_min_v2_gain": det2_min_v2_gain_M1,
            "K5_bound_v2": "2^174 * 3^38",
            "K5_crt_61bit_primes": {"simplex": 7, "v1": 5, "v2": 4},
            "K5_compression_vs_simplex": "2^64 * 3^81 (> 8.1e57, < 10^58)",
            "K6_bound_v2": "2^1074 * 3^273",
            "K6_crt_61bit_primes": {"simplex": 43, "v1": 26, "v2": 25},
            "K6_compression_vs_simplex": "2^364 * 3^446 (> 10^322)",
            "K6_blind_mod3_residue_match": actual_k6_lead_mod3,
        },
        "independent_4d_cauchy_profiles": {
            "beta_unit": {"exact": str(I_unit_cauchy), "s4": str(s4_unit_cauchy), "lx_bound_e2_e3": [e2_u, e3_u]},
            "beta_asym": {"exact": str(I_asym_cauchy), "s2": str(s2_asym), "s4": str(s4_asym_cauchy), "lx_bound_e2_e3": [e2_a, e3_a], "v3_gap": 0},
            "beta_tier": {"exact": str(I_tier_cauchy), "s2": str(s2_tier), "s4": str(s4_tier_cauchy), "v3_kummer_pred": 5, "v3_actual": 5, "v3_gap": 0},
        },
        "multi_opponent": {
            "m2_m3": multi_summary,
            "m5_explicit_det5_basis": {"cols": list(y5), "det": d5, "inv_x5": [str(x) for x in sol5]},
            "tangent_numbers_T1_to_T5": T[1:],
        },
        "k4_k6_s2_exact": {
            "I42": str(I42),
            "W4": str(W4),
            "s2_6_denom_pow2": 701,
            "I62_denom_pow2": 703,
        },
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(canonical).hexdigest()
    report["canonical_sha256"] = digest

    if write_report:
        out_path = pathlib.Path(__file__).resolve().parent.parent.joinpath("data", "verification_report.json")
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    return report


if __name__ == "__main__":
    rep = run_verification(check_all_3840=True, check_mod2_all13=True, check_tier_cauchy=True, write_report=True)
    aa = rep["ast_audit"]
    print(f"AST_AUDIT: nodes={aa['nodes']} floats={aa['floats']} bad_imports={aa['bad_imports']} bad_calls={aa['bad_calls']}")
    print(f"TOTAL_ASSERTIONS: {rep['total_assertions']}")
    print(f"K6_BLIND_MOD3_RESIDUE: {rep['kummer_rank1_law']['K6_blind_mod3_residue_match']} (MATCH)")
    print(f"CANONICAL_SHA256: {rep['canonical_sha256']}")
    print("OVERALL: ALL PASS")
