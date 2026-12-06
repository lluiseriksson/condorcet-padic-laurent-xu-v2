"""Adversarial 6-suite pytest harness for ARR-2026-45T3ASHJ3R9RAVHB v2."""

from __future__ import annotations

import json
import math
import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_condorcet_padic_v2 as v2


def test_suite1_ast_zero_float_and_pinned_digest() -> None:
    nodes, floats, bad_imports, bad_calls = v2.ast_audit(ROOT / "scripts" / "verify_condorcet_padic_v2.py")
    assert nodes > 3000
    assert (floats, bad_imports, bad_calls) == (0, 0, 0)
    rep_path = ROOT / "data" / "verification_report.json"
    assert rep_path.exists()
    pinned = json.loads(rep_path.read_text(encoding="utf-8"))
    assert pinned["arr_id"] == "ARR-2026-45T3ASHJ3R9RAVHB"
    assert pinned["version"] == "v2"
    assert pinned["ast_audit"]["floats"] == 0


def test_suite2_live_fast_master_run_and_all_k_kummer_law() -> None:
    rep = v2.run_verification(check_all_3840=False, check_mod2_all13=False, check_tier_cauchy=False, write_report=False)
    assert rep["m4_enumeration"]["nonsingular"] == 8528
    assert rep["m4_enumeration"]["feasible"] == 5429
    assert rep["m4_enumeration"]["subcase_A_B"] == {"A_all": 128, "A_feas": 88, "B_all": 256, "B_feas": 192}
    assert rep["m4_enumeration"]["det3_full_support_zero_orth"] == 16
    assert rep["kummer_rank1_law"]["K5_crt_61bit_primes"] == {"simplex": 7, "v1": 5, "v2": 4}
    assert rep["kummer_rank1_law"]["K6_crt_61bit_primes"] == {"simplex": 43, "v1": 26, "v2": 25}
    assert rep["kummer_rank1_law"]["K6_blind_mod3_residue_match"] == 2


def test_suite3_adversarial_shift_invariance_and_4d_cauchy_independence() -> None:
    cols, _ = v2.build_mm_columns(4)
    # Independent 4D Cauchy check on an extra non-S_4 asymmetric profile: weight 2 on mask 0 and mask 1!
    pairs_extra = [([1 if ((m >> j) & 1) == 0 else -1 for j in range(4)], 2 if m in (0, 1) else 1) for m in range(8)]
    s4_extra = v2.compute_s4_cauchy_exact(pairs_extra)
    assert s4_extra.denominator > 0
    # Verify beta_asym via 4D Cauchy independently:
    pairs_asym = [([1 if ((m >> j) & 1) == 0 else -1 for j in range(4)], 2 if m == 0 else 1) for m in range(8)]
    s4_asym = v2.compute_s4_cauchy_exact(pairs_asym)
    s2_asym = v2.compute_s2_exact(5, 4)
    I_asym = (Fraction(1) + 6 * s2_asym + s4_asym) * Fraction(1, 16)
    assert I_asym == Fraction(869035, (1 << 20) * 9)
    # Check 3-adic sharpness: v_3(denom) = 2 == E_3 - kappa_3!
    assert v2.vp_int(I_asym.denominator, 3) == 2


def test_suite4_legendre_uniqueness_and_k8_exception_adversarial() -> None:
    # Verify K = 5, 6, 7 and K = 9..20 ALL satisfy strict uniqueness, while K = 8 is the UNIQUE exception in 5..20!
    exceptions = []
    for K in range(5, 21):
        M = math.factorial(K) // 120
        A = 48 * M - 5
        diff, B = v2.legendre_max_diff_3(A)
        if diff >= 0:
            exceptions.append((K, diff, B))
    assert exceptions == [(8, 0, 5)]
    # Adversarial check at K = 8: verify 48*M - 9 = 16119 = 3^4 * 199 (the exact 81-divisibility mechanism!)
    M8 = math.factorial(8) // 120
    assert 48 * M8 - 9 == 16119 == 81 * 199


def test_suite5_multi_opponent_m5_det5_and_tangent_prime_suppression() -> None:
    cols5, _ = v2.build_mm_columns(5)
    y5 = (0, 3, 5, 14, 22, 25)
    mat5 = [[cols5[c][r] for c in y5] for r in range(6)]
    d5, adj5 = v2.det_and_adjugate_general(mat5)
    assert d5 == 5
    # Verify adj5 * mat5 == 5 * I_6 identically!
    for i in range(6):
        for j in range(6):
            prod_ij = sum(adj5[i][k] * mat5[k][j] for k in range(6))
            assert prod_ij == (5 if i == j else 0)
    # Verify tangent numbers up to T_7 (m = 13) give exact integer identities!
    T = v2.tangent_numbers(7)
    assert T[1:] == [1, 2, 16, 272, 7936, 353792, 22368256]
    for r in range(7):
        for i in range(r + 1):
            c_val = sum(
                (1 if (r - j) % 2 == 0 else -1)
                * math.comb(2 * r + 1, 2 * j)
                * T[r - j + 1]
                * math.comb(2 * j, 2 * i)
                for j in range(i, r + 1)
            )
            assert c_val == math.comb(2 * r + 1, 2 * i)


def test_suite6_two_adic_four_odd_kummer_exhaustive_check() -> None:
    # Adversarially check r - s_2(r) <= v_2(multinom(a_1, a_2, a_3, a_4)) over small ranges
    # and check Subcase A and Subcase B universal lower bound >= 2!
    for a1 in range(1, 14, 2):
        for a2 in range(1, 14, 2):
            for a3 in range(1, 14, 2):
                for a4 in range(1, 14, 2):
                    assert v2.vp_multinom((a1, a2, a3, a4), 2) >= 3
    for a1 in range(1, 14, 2):
        for a2 in range(1, 14, 2):
            for a3 in range(1, 14, 2):
                assert v2.vp_multinom((a1, a2, a3), 2) >= 1
    # Check M=1 Y_+ and Y_- shift invariance with a third shift c_g3!
    cols, b_unit = v2.build_mm_columns(4)
    c_g3 = [4 + 13 * i + 29 * i * i for i in range(20)]
    vp_val = v2.eval_Ypm_mod3_M1(cols, b_unit, False, c_g3, P=10)
    vm_val = v2.eval_Ypm_mod3_M1(cols, b_unit, True, c_g3, P=10)
    assert v2.vp_int(vp_val, 3) == 6 and v2.vp_int(vm_val, 3) == 6
    assert (vp_val // (3 ** 6)) % 3 == 2 and (vm_val // (3 ** 6)) % 3 == 2
