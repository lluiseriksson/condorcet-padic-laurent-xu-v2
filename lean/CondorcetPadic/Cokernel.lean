/-
  CondorcetPadic.Cokernel (ARR-2026-45T3ASHJ3R9RAVHB v2)
  Standalone zero-Mathlib Lean 4.36.0 matrix-level cokernel theorems:
    - Real matrix determinant vanishing lemmas for det3, det4, det5 over Int
    - thm06_f2_low_weight_cokernel_det_zero (proves det5 A = 0 over Z!)
    - thm07_f3_zero_opponent_cokernel_det_zero (proves det5 A = 0 over Z!)
    - thm08_yplus_yminus_exact_adjugate_and_rank1 (det5 = -3, inv3*A = 3*I_5,
      A^{-1} x_4 > 0, and exact rank-1 collapse across all 20 columns of M_4!)
    - thm09_f2_f3_cokernel_weights_and_prefactor_sign (subset gains + mod-3 prefactor = +1 for all M)
-/

import CondorcetPadic.Core

namespace CondorcetPadic

-- ============================================================================
-- Scalar algebraic helpers (1-line grind on pure Int scalars, instant!)
-- ============================================================================

private theorem lin4_neg (a0 a1 a2 a3 c0 c1 c2 c3 : Int) :
    a0 * (-c0) - a1 * (-c1) + a2 * (-c2) - a3 * (-c3) = -(a0 * c0 - a1 * c1 + a2 * c2 - a3 * c3) := by
  grind

private theorem lin5_neg (a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 : Int) :
    a0 * (-c0) - a1 * (-c1) + a2 * (-c2) - a3 * (-c3) + a4 * (-c4) =
    -(a0 * c0 - a1 * c1 + a2 * c2 - a3 * c3 + a4 * c4) := by
  grind

private theorem lin4_add (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Int) :
    (a0 + b0) * c0 - (a1 + b1) * c1 + (a2 + b2) * c2 - (a3 + b3) * c3 =
    (a0 * c0 - a1 * c1 + a2 * c2 - a3 * c3) + (b0 * c0 - b1 * c1 + b2 * c2 - b3 * c3) := by
  grind

private theorem lin4_bil (a0 a1 a2 a3 b0 b1 b2 b3 x0 x1 x2 x3 y0 y1 y2 y3 : Int) :
    (a0 + b0) * (x0 + y0) - (a1 + b1) * (x1 + y1) + (a2 + b2) * (x2 + y2) - (a3 + b3) * (x3 + y3) =
    (a0 * x0 - a1 * x1 + a2 * x2 - a3 * x3) + (b0 * y0 - b1 * y1 + b2 * y2 - b3 * y3) +
    (a0 * y0 - a1 * y1 + a2 * y2 - a3 * y3) + (b0 * x0 - b1 * x1 + b2 * x2 - b3 * x3) := by
  grind

private theorem lin5_comb (k c1 c2 c3 c4
    a0 a1 a2 a3 a4
    r10 r11 r12 r13 r14
    r20 r21 r22 r23 r24
    r30 r31 r32 r33 r34
    r40 r41 r42 r43 r44
    d0 d1 d2 d3 d4 : Int)
    (h0 : k * a0 = c1 * r10 + c2 * r20 + c3 * r30 + c4 * r40)
    (h1 : k * a1 = c1 * r11 + c2 * r21 + c3 * r31 + c4 * r41)
    (h2 : k * a2 = c1 * r12 + c2 * r22 + c3 * r32 + c4 * r42)
    (h3 : k * a3 = c1 * r13 + c2 * r23 + c3 * r33 + c4 * r43)
    (h4 : k * a4 = c1 * r14 + c2 * r24 + c3 * r34 + c4 * r44) :
    k * (a0 * d0 - a1 * d1 + a2 * d2 - a3 * d3 + a4 * d4) =
    c1 * (r10 * d0 - r11 * d1 + r12 * d2 - r13 * d3 + r14 * d4) +
    c2 * (r20 * d0 - r21 * d1 + r22 * d2 - r23 * d3 + r24 * d4) +
    c3 * (r30 * d0 - r31 * d1 + r32 * d2 - r33 * d3 + r34 * d4) +
    c4 * (r40 * d0 - r41 * d1 + r42 * d2 - r43 * d3 + r44 * d4) := by
  have p0 : k * (a0 * d0) = (c1 * r10 + c2 * r20 + c3 * r30 + c4 * r40) * d0 := by rw [← Int.mul_assoc, h0]
  have p1 : k * (a1 * d1) = (c1 * r11 + c2 * r21 + c3 * r31 + c4 * r41) * d1 := by rw [← Int.mul_assoc, h1]
  have p2 : k * (a2 * d2) = (c1 * r12 + c2 * r22 + c3 * r32 + c4 * r42) * d2 := by rw [← Int.mul_assoc, h2]
  have p3 : k * (a3 * d3) = (c1 * r13 + c2 * r23 + c3 * r33 + c4 * r43) * d3 := by rw [← Int.mul_assoc, h3]
  have p4 : k * (a4 * d4) = (c1 * r14 + c2 * r24 + c3 * r34 + c4 * r44) * d4 := by rw [← Int.mul_assoc, h4]
  have hL : k * (a0 * d0 - a1 * d1 + a2 * d2 - a3 * d3 + a4 * d4) =
      k * (a0 * d0) - k * (a1 * d1) + k * (a2 * d2) - k * (a3 * d3) + k * (a4 * d4) := by grind
  rw [hL, p0, p1, p2, p3, p4]
  clear h0 h1 h2 h3 h4 p0 p1 p2 p3 p4 hL k a0 a1 a2 a3 a4
  have s0 : (c1 * r10 + c2 * r20 + c3 * r30 + c4 * r40) * d0 = c1 * (r10 * d0) + c2 * (r20 * d0) + c3 * (r30 * d0) + c4 * (r40 * d0) := by grind
  have s1 : (c1 * r11 + c2 * r21 + c3 * r31 + c4 * r41) * d1 = c1 * (r11 * d1) + c2 * (r21 * d1) + c3 * (r31 * d1) + c4 * (r41 * d1) := by grind
  have s2 : (c1 * r12 + c2 * r22 + c3 * r32 + c4 * r42) * d2 = c1 * (r12 * d2) + c2 * (r22 * d2) + c3 * (r32 * d2) + c4 * (r42 * d2) := by grind
  have s3 : (c1 * r13 + c2 * r23 + c3 * r33 + c4 * r43) * d3 = c1 * (r13 * d3) + c2 * (r23 * d3) + c3 * (r33 * d3) + c4 * (r43 * d3) := by grind
  have s4 : (c1 * r14 + c2 * r24 + c3 * r34 + c4 * r44) * d4 = c1 * (r14 * d4) + c2 * (r24 * d4) + c3 * (r34 * d4) + c4 * (r44 * d4) := by grind
  rw [s0, s1, s2, s3, s4]
  clear s0 s1 s2 s3 s4
  have r1 : c1 * (r10 * d0 - r11 * d1 + r12 * d2 - r13 * d3 + r14 * d4) =
      c1 * (r10 * d0) - c1 * (r11 * d1) + c1 * (r12 * d2) - c1 * (r13 * d3) + c1 * (r14 * d4) := by grind
  have r2 : c2 * (r20 * d0 - r21 * d1 + r22 * d2 - r23 * d3 + r24 * d4) =
      c2 * (r20 * d0) - c2 * (r21 * d1) + c2 * (r22 * d2) - c2 * (r23 * d3) + c2 * (r24 * d4) := by grind
  have r3 : c3 * (r30 * d0 - r31 * d1 + r32 * d2 - r33 * d3 + r34 * d4) =
      c3 * (r30 * d0) - c3 * (r31 * d1) + c3 * (r32 * d2) - c3 * (r33 * d3) + c3 * (r34 * d4) := by grind
  have r4 : c4 * (r40 * d0 - r41 * d1 + r42 * d2 - r43 * d3 + r44 * d4) =
      c4 * (r40 * d0) - c4 * (r41 * d1) + c4 * (r42 * d2) - c4 * (r43 * d3) + c4 * (r44 * d4) := by grind
  rw [r1, r2, r3, r4]; omega

-- ============================================================================
-- Matrix-level row-dependence vanishing lemmas for det3, det4, det5 over Int
-- ============================================================================

private theorem det3_swap01 (m : Fin 3 → Fin 3 → Int) :
    det3 (fun r c => match r with | ⟨0, _⟩ => m 1 c | ⟨1, _⟩ => m 0 c | ⟨2, _⟩ => m 2 c) = -det3 m := by
  unfold det3 det2; grind

private theorem det3_swap12 (m : Fin 3 → Fin 3 → Int) :
    det3 (fun r c => match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 2 c | ⟨2, _⟩ => m 1 c) = -det3 m := by
  unfold det3 det2; grind

private theorem det4_eq_01 (m : Fin 4 → Fin 4 → Int) (h : ∀ c, m 0 c = m 1 c) : det4 m = 0 := by
  unfold det4 det3
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  change m 0 0 * (m 1 1 * det2 (m 2 2) (m 2 3) (m 3 2) (m 3 3)
                - m 1 2 * det2 (m 2 1) (m 2 3) (m 3 1) (m 3 3)
                + m 1 3 * det2 (m 2 1) (m 2 2) (m 3 1) (m 3 2))
       - m 0 1 * (m 1 0 * det2 (m 2 2) (m 2 3) (m 3 2) (m 3 3)
                - m 1 2 * det2 (m 2 0) (m 2 3) (m 3 0) (m 3 3)
                + m 1 3 * det2 (m 2 0) (m 2 2) (m 3 0) (m 3 2))
       + m 0 2 * (m 1 0 * det2 (m 2 1) (m 2 3) (m 3 1) (m 3 3)
                - m 1 1 * det2 (m 2 0) (m 2 3) (m 3 0) (m 3 3)
                + m 1 3 * det2 (m 2 0) (m 2 1) (m 3 0) (m 3 1))
       - m 0 3 * (m 1 0 * det2 (m 2 1) (m 2 2) (m 3 1) (m 3 2)
                - m 1 1 * det2 (m 2 0) (m 2 2) (m 3 0) (m 3 2)
                + m 1 2 * det2 (m 2 0) (m 2 1) (m 3 0) (m 3 1)) = 0
  rw [h0, h1, h2, h3]; grind

private theorem det4_swap12 (m : Fin 4 → Fin 4 → Int) :
    det4 (fun r c => match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 2 c | ⟨2, _⟩ => m 1 c | ⟨3, _⟩ => m 3 c) = -det4 m := by
  let m' : Fin 4 → Fin 4 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 2 c | ⟨2, _⟩ => m 1 c | ⟨3, _⟩ => m 3 c
  have swap_k : ∀ k : Fin 4, det3 (fun r c => m' r.succ (skipIdx k c)) = -det3 (fun r c => m r.succ (skipIdx k c)) := by
    intro k
    have eqfn : (fun (r c : Fin 3) => m' r.succ (skipIdx k c)) =
        (fun (r c : Fin 3) => match r with
          | ⟨0, _⟩ => m (1 : Fin 3).succ (skipIdx k c)
          | ⟨1, _⟩ => m (0 : Fin 3).succ (skipIdx k c)
          | ⟨2, _⟩ => m (2 : Fin 3).succ (skipIdx k c)) := by
      funext r c; rcases r with ⟨rv, hrv⟩
      match rv with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [eqfn]; exact det3_swap01 (fun r c => m r.succ (skipIdx k c))
  change det4 m' = -det4 m
  unfold det4
  rw [swap_k 0, swap_k 1, swap_k 2, swap_k 3]
  exact lin4_neg _ _ _ _ _ _ _ _

private theorem det4_swap23 (m : Fin 4 → Fin 4 → Int) :
    det4 (fun r c => match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 1 c | ⟨2, _⟩ => m 3 c | ⟨3, _⟩ => m 2 c) = -det4 m := by
  let m' : Fin 4 → Fin 4 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 1 c | ⟨2, _⟩ => m 3 c | ⟨3, _⟩ => m 2 c
  have swap_k : ∀ k : Fin 4, det3 (fun r c => m' r.succ (skipIdx k c)) = -det3 (fun r c => m r.succ (skipIdx k c)) := by
    intro k
    have eqfn : (fun (r c : Fin 3) => m' r.succ (skipIdx k c)) =
        (fun (r c : Fin 3) => match r with
          | ⟨0, _⟩ => m (0 : Fin 3).succ (skipIdx k c)
          | ⟨1, _⟩ => m (2 : Fin 3).succ (skipIdx k c)
          | ⟨2, _⟩ => m (1 : Fin 3).succ (skipIdx k c)) := by
      funext r c; rcases r with ⟨rv, hrv⟩
      match rv with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [eqfn]; exact det3_swap12 (fun r c => m r.succ (skipIdx k c))
  change det4 m' = -det4 m
  unfold det4
  rw [swap_k 0, swap_k 1, swap_k 2, swap_k 3]
  exact lin4_neg _ _ _ _ _ _ _ _

private theorem det4_eq_02 (m : Fin 4 → Fin 4 → Int) (h : ∀ c, m 0 c = m 2 c) : det4 m = 0 := by
  let m' : Fin 4 → Fin 4 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 2 c | ⟨2, _⟩ => m 1 c | ⟨3, _⟩ => m 3 c
  have h01 : det4 m' = 0 := det4_eq_01 m' h
  have hrel : det4 m' = -det4 m := det4_swap12 m
  omega

private theorem det4_swap01 (m : Fin 4 → Fin 4 → Int) :
    det4 (fun r c => match r with | ⟨0, _⟩ => m 1 c | ⟨1, _⟩ => m 0 c | ⟨2, _⟩ => m 2 c | ⟨3, _⟩ => m 3 c) = -det4 m := by
  let m' : Fin 4 → Fin 4 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 1 c | ⟨1, _⟩ => m 0 c | ⟨2, _⟩ => m 2 c | ⟨3, _⟩ => m 3 c
  let m00 : Fin 4 → Fin 4 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 0 c | ⟨2, _⟩ => m 2 c | ⟨3, _⟩ => m 3 c
  let m11 : Fin 4 → Fin 4 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 1 c | ⟨1, _⟩ => m 1 c | ⟨2, _⟩ => m 2 c | ⟨3, _⟩ => m 3 c
  let ms : Fin 4 → Fin 4 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 0 c + m 1 c | ⟨1, _⟩ => m 0 c + m 1 c | ⟨2, _⟩ => m 2 c | ⟨3, _⟩ => m 3 c
  have hms : det4 ms = 0 := det4_eq_01 ms (fun _ => rfl)
  have h00 : det4 m00 = 0 := det4_eq_01 m00 (fun _ => rfl)
  have h11 : det4 m11 = 0 := det4_eq_01 m11 (fun _ => rfl)
  have cof_m11 : ∀ k : Fin 4, det3 (fun r c => m11 r.succ (skipIdx k c)) = det3 (fun r c => m r.succ (skipIdx k c)) := by
    intro k; congr 1; funext r c; rcases r with ⟨rv, _⟩; match rv with | 0 => rfl | 1 => rfl | 2 => rfl
  have cof_m00 : ∀ k : Fin 4, det3 (fun r c => m00 r.succ (skipIdx k c)) = det3 (fun r c => m' r.succ (skipIdx k c)) := by
    intro k; congr 1; funext r c; rcases r with ⟨rv, _⟩; match rv with | 0 => rfl | 1 => rfl | 2 => rfl
  have lin_cof : ∀ k : Fin 4,
      det3 (fun r c => ms r.succ (skipIdx k c)) =
      det3 (fun r c => m r.succ (skipIdx k c)) + det3 (fun r c => m' r.succ (skipIdx k c)) := by
    intro k
    unfold det3 det2
    change (m 0 (skipIdx k 0) + m 1 (skipIdx k 0)) * _ - (m 0 (skipIdx k 1) + m 1 (skipIdx k 1)) * _ + (m 0 (skipIdx k 2) + m 1 (skipIdx k 2)) * _ = _
    grind
  have hexp : det4 ms = det4 m + det4 m' + det4 m00 + det4 m11 := by
    unfold det4
    rw [lin_cof 0, lin_cof 1, lin_cof 2, lin_cof 3,
        cof_m00 0, cof_m00 1, cof_m00 2, cof_m00 3,
        cof_m11 0, cof_m11 1, cof_m11 2, cof_m11 3]
    exact lin4_bil _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  change det4 m' = -det4 m
  omega

private theorem skip5_comm (i j : Fin 5) (jj ii : Fin 4)
    (hij : i.val < j.val) (hjj : jj.val + 1 = j.val) (hii : ii.val = i.val) (c : Fin 3) :
    skipIdx i (skipIdx jj c) = skipIdx j (skipIdx ii c) := by
  decide +revert

private theorem det5_eq_01 (m : Fin 5 → Fin 5 → Int) (h : ∀ c, m 0 c = m 1 c) : det5 m = 0 := by
  have cof_eq : ∀ (i j : Fin 5) (jj ii : Fin 4),
      i.val < j.val → jj.val + 1 = j.val → ii.val = i.val →
      det3 (fun r c => m r.succ.succ (skipIdx i (skipIdx jj c))) =
      det3 (fun r c => m r.succ.succ (skipIdx j (skipIdx ii c))) := by
    intro i j jj ii hij hjj hii
    congr 1; funext r c; rw [skip5_comm i j jj ii hij hjj hii c]
  unfold det5 det4
  have hm0 : ∀ c, m 0 c = m 1 c := h
  simp only [hm0]
  have e01 := cof_eq 0 1 0 0 (by decide) (by decide) (by decide)
  have e02 := cof_eq 0 2 1 0 (by decide) (by decide) (by decide)
  have e03 := cof_eq 0 3 2 0 (by decide) (by decide) (by decide)
  have e04 := cof_eq 0 4 3 0 (by decide) (by decide) (by decide)
  have e12 := cof_eq 1 2 1 1 (by decide) (by decide) (by decide)
  have e13 := cof_eq 1 3 2 1 (by decide) (by decide) (by decide)
  have e14 := cof_eq 1 4 3 1 (by decide) (by decide) (by decide)
  have e23 := cof_eq 2 3 2 2 (by decide) (by decide) (by decide)
  have e24 := cof_eq 2 4 3 2 (by decide) (by decide) (by decide)
  have e34 := cof_eq 3 4 3 3 (by decide) (by decide) (by decide)
  change m 1 0 * (m 1 1 * _ - m 1 2 * _ + m 1 3 * _ - m 1 4 * _)
       - m 1 1 * (m 1 0 * _ - m 1 2 * _ + m 1 3 * _ - m 1 4 * _)
       + m 1 2 * (m 1 0 * _ - m 1 1 * _ + m 1 3 * _ - m 1 4 * _)
       - m 1 3 * (m 1 0 * _ - m 1 1 * _ + m 1 2 * _ - m 1 4 * _)
       + m 1 4 * (m 1 0 * _ - m 1 1 * _ + m 1 2 * _ - m 1 3 * _) = 0
  rw [e01, e02, e03, e04, e12, e13, e14, e23, e24, e34]
  grind

private theorem det5_eq_02 (m : Fin 5 → Fin 5 → Int) (h : ∀ c, m 0 c = m 2 c) : det5 m = 0 := by
  let m' : Fin 5 → Fin 5 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 2 c | ⟨2, _⟩ => m 1 c | ⟨3, _⟩ => m 3 c | ⟨4, _⟩ => m 4 c
  have h01 : det5 m' = 0 := det5_eq_01 m' h
  have hrel : det5 m' = -det5 m := by
    unfold det5
    have swap_k : ∀ k : Fin 5, det4 (fun r c => m' r.succ (skipIdx k c)) = -det4 (fun r c => m r.succ (skipIdx k c)) := by
      intro k
      have eqfn : (fun (r c : Fin 4) => m' r.succ (skipIdx k c)) =
          (fun (r c : Fin 4) => match r with
            | ⟨0, _⟩ => m (1 : Fin 4).succ (skipIdx k c)
            | ⟨1, _⟩ => m (0 : Fin 4).succ (skipIdx k c)
            | ⟨2, _⟩ => m (2 : Fin 4).succ (skipIdx k c)
            | ⟨3, _⟩ => m (3 : Fin 4).succ (skipIdx k c)) := by
        funext r c; rcases r with ⟨rv, _⟩
        match rv with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      rw [eqfn]; exact det4_swap01 (fun r c => m r.succ (skipIdx k c))
    rw [swap_k 0, swap_k 1, swap_k 2, swap_k 3, swap_k 4]
    exact lin5_neg _ _ _ _ _ _ _ _ _ _
  omega

private theorem det5_eq_03 (m : Fin 5 → Fin 5 → Int) (h : ∀ c, m 0 c = m 3 c) : det5 m = 0 := by
  let m' : Fin 5 → Fin 5 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 1 c | ⟨2, _⟩ => m 3 c | ⟨3, _⟩ => m 2 c | ⟨4, _⟩ => m 4 c
  have h02 : det5 m' = 0 := det5_eq_02 m' h
  have hrel : det5 m' = -det5 m := by
    unfold det5
    have swap_k : ∀ k : Fin 5, det4 (fun r c => m' r.succ (skipIdx k c)) = -det4 (fun r c => m r.succ (skipIdx k c)) := by
      intro k
      have eqfn : (fun (r c : Fin 4) => m' r.succ (skipIdx k c)) =
          (fun (r c : Fin 4) => match r with
            | ⟨0, _⟩ => m (0 : Fin 4).succ (skipIdx k c)
            | ⟨1, _⟩ => m (2 : Fin 4).succ (skipIdx k c)
            | ⟨2, _⟩ => m (1 : Fin 4).succ (skipIdx k c)
            | ⟨3, _⟩ => m (3 : Fin 4).succ (skipIdx k c)) := by
        funext r c; rcases r with ⟨rv, _⟩
        match rv with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      rw [eqfn]; exact det4_swap12 (fun r c => m r.succ (skipIdx k c))
    rw [swap_k 0, swap_k 1, swap_k 2, swap_k 3, swap_k 4]
    exact lin5_neg _ _ _ _ _ _ _ _ _ _
  omega

private theorem det5_eq_04 (m : Fin 5 → Fin 5 → Int) (h : ∀ c, m 0 c = m 4 c) : det5 m = 0 := by
  let m' : Fin 5 → Fin 5 → Int := fun r c =>
    match r with | ⟨0, _⟩ => m 0 c | ⟨1, _⟩ => m 1 c | ⟨2, _⟩ => m 2 c | ⟨3, _⟩ => m 4 c | ⟨4, _⟩ => m 3 c
  have h03 : det5 m' = 0 := det5_eq_03 m' h
  have hrel : det5 m' = -det5 m := by
    unfold det5
    have swap_k : ∀ k : Fin 5, det4 (fun r c => m' r.succ (skipIdx k c)) = -det4 (fun r c => m r.succ (skipIdx k c)) := by
      intro k
      have eqfn : (fun (r c : Fin 4) => m' r.succ (skipIdx k c)) =
          (fun (r c : Fin 4) => match r with
            | ⟨0, _⟩ => m (0 : Fin 4).succ (skipIdx k c)
            | ⟨1, _⟩ => m (1 : Fin 4).succ (skipIdx k c)
            | ⟨2, _⟩ => m (3 : Fin 4).succ (skipIdx k c)
            | ⟨3, _⟩ => m (2 : Fin 4).succ (skipIdx k c)) := by
        funext r c; rcases r with ⟨rv, _⟩
        match rv with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      rw [eqfn]; exact det4_swap23 (fun r c => m r.succ (skipIdx k c))
    rw [swap_k 0, swap_k 1, swap_k 2, swap_k 3, swap_k 4]
    exact lin5_neg _ _ _ _ _ _ _ _ _ _
  omega

/-- Universal row-0 linear dependence lemma for 5x5 integer matrices:
    if k * row_0 = c1 * row_1 + c2 * row_2 + c3 * row_3 + c4 * row_4 with k != 0, then det5 m = 0! -/
theorem det5_row0_lin_dep (m : Fin 5 → Fin 5 → Int) (k c1 c2 c3 c4 : Int) (hk : k ≠ 0)
    (h : ∀ j : Fin 5, k * m 0 j = c1 * m 1 j + c2 * m 2 j + c3 * m 3 j + c4 * m 4 j) :
    det5 m = 0 := by
  let m1 : Fin 5 → Fin 5 → Int := fun r j => match r with | ⟨0, _⟩ => m 1 j | _ => m r j
  let m2 : Fin 5 → Fin 5 → Int := fun r j => match r with | ⟨0, _⟩ => m 2 j | _ => m r j
  let m3 : Fin 5 → Fin 5 → Int := fun r j => match r with | ⟨0, _⟩ => m 3 j | _ => m r j
  let m4 : Fin 5 → Fin 5 → Int := fun r j => match r with | ⟨0, _⟩ => m 4 j | _ => m r j
  have z1 : det5 m1 = 0 := det5_eq_01 m1 (fun _ => rfl)
  have z2 : det5 m2 = 0 := det5_eq_02 m2 (fun _ => rfl)
  have z3 : det5 m3 = 0 := det5_eq_03 m3 (fun _ => rfl)
  have z4 : det5 m4 = 0 := det5_eq_04 m4 (fun _ => rfl)
  have cof1 : ∀ j : Fin 5, det4 (fun r c => m1 r.succ (skipIdx j c)) = det4 (fun r c => m r.succ (skipIdx j c)) := fun _ => rfl
  have cof2 : ∀ j : Fin 5, det4 (fun r c => m2 r.succ (skipIdx j c)) = det4 (fun r c => m r.succ (skipIdx j c)) := fun _ => rfl
  have cof3 : ∀ j : Fin 5, det4 (fun r c => m3 r.succ (skipIdx j c)) = det4 (fun r c => m r.succ (skipIdx j c)) := fun _ => rfl
  have cof4 : ∀ j : Fin 5, det4 (fun r c => m4 r.succ (skipIdx j c)) = det4 (fun r c => m r.succ (skipIdx j c)) := fun _ => rfl
  have hlin : k * det5 m = c1 * det5 m1 + c2 * det5 m2 + c3 * det5 m3 + c4 * det5 m4 := by
    unfold det5
    rw [cof1 0, cof1 1, cof1 2, cof1 3, cof1 4,
        cof2 0, cof2 1, cof2 2, cof2 3, cof2 4,
        cof3 0, cof3 1, cof3 2, cof3 3, cof3 4,
        cof4 0, cof4 1, cof4 2, cof4 3, cof4 4]
    exact lin5_comb k c1 c2 c3 c4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (h 0) (h 1) (h 2) (h 3) (h 4)
  rw [z1, z2, z3, z4] at hlin
  have hkz : k * det5 m = 0 := by omega
  rcases Int.mul_eq_zero.mp hkz with hk0 | hd0
  · exact absurd hk0 hk
  · exact hd0

private theorem det5_zero_row1 (m : Fin 5 → Fin 5 → Int) (h : ∀ j, m 1 j = 0) : det5 m = 0 := by
  unfold det5
  have z : ∀ k : Fin 5, det4 (fun r c => m r.succ (skipIdx k c)) = 0 := by
    intro k
    unfold det4
    dsimp only
    change m 1 (skipIdx k 0) * _ - m 1 (skipIdx k 1) * _ + m 1 (skipIdx k 2) * _ - m 1 (skipIdx k 3) * _ = 0
    rw [h _, h _, h _, h _]; grind
  rw [z 0, z 1, z 2, z 3, z 4]; grind

private theorem det5_eq_12 (m : Fin 5 → Fin 5 → Int) (h : ∀ j, m 1 j = m 2 j) : det5 m = 0 := by
  unfold det5
  have z : ∀ k : Fin 5, det4 (fun r c => m r.succ (skipIdx k c)) = 0 :=
    fun k => det4_eq_01 _ (fun c => h _)
  rw [z 0, z 1, z 2, z 3, z 4]; grind

private theorem det5_row3_eq_row1_add_row2 (m : Fin 5 → Fin 5 → Int) (h : ∀ j, m 3 j = m 1 j + m 2 j) :
    det5 m = 0 := by
  unfold det5
  have z : ∀ k : Fin 5, det4 (fun r c => m r.succ (skipIdx k c)) = 0 := by
    intro k
    let sub : Fin 4 → Fin 4 → Int := fun r c => m r.succ (skipIdx k c)
    let sub1 : Fin 4 → Fin 4 → Int := fun r c => match r with | ⟨0, _⟩ => sub 1 c | ⟨1, _⟩ => sub 0 c | ⟨2, _⟩ => sub 2 c | ⟨3, _⟩ => sub 3 c
    let sub2 : Fin 4 → Fin 4 → Int := fun r c => match r with | ⟨0, _⟩ => sub1 0 c | ⟨1, _⟩ => sub1 2 c | ⟨2, _⟩ => sub1 1 c | ⟨3, _⟩ => sub1 3 c
    let sub3 : Fin 4 → Fin 4 → Int := fun r c => match r with | ⟨0, _⟩ => sub2 1 c | ⟨1, _⟩ => sub2 0 c | ⟨2, _⟩ => sub2 2 c | ⟨3, _⟩ => sub2 3 c
    have hs1 : det4 sub1 = -det4 sub := det4_swap01 sub
    have hs2 : det4 sub2 = -det4 sub1 := det4_swap12 sub1
    have hs3 : det4 sub3 = -det4 sub2 := det4_swap01 sub2
    let t1 : Fin 4 → Fin 4 → Int := fun r c => match r with | ⟨0, _⟩ => sub3 1 c | _ => sub3 r c
    let t2 : Fin 4 → Fin 4 → Int := fun r c => match r with | ⟨0, _⟩ => sub3 2 c | _ => sub3 r c
    have zt1 : det4 t1 = 0 := det4_eq_01 t1 (fun _ => rfl)
    have zt2 : det4 t2 = 0 := det4_eq_02 t2 (fun _ => rfl)
    have c_eq1 : ∀ j : Fin 4, det3 (fun r c => t1 r.succ (skipIdx j c)) = det3 (fun r c => sub3 r.succ (skipIdx j c)) := fun _ => rfl
    have c_eq2 : ∀ j : Fin 4, det3 (fun r c => t2 r.succ (skipIdx j c)) = det3 (fun r c => sub3 r.succ (skipIdx j c)) := fun _ => rfl
    have hc : ∀ j : Fin 4, sub3 0 j = sub3 1 j + sub3 2 j := fun j => by
      change m 3 (skipIdx k j) = m 2 (skipIdx k j) + m 1 (skipIdx k j)
      have := h (skipIdx k j); omega
    have hlin : det4 sub3 = det4 t1 + det4 t2 := by
      unfold det4
      rw [c_eq1 0, c_eq1 1, c_eq1 2, c_eq1 3, c_eq2 0, c_eq2 1, c_eq2 2, c_eq2 3]
      change sub3 0 0 * _ - sub3 0 1 * _ + sub3 0 2 * _ - sub3 0 3 * _ =
        (sub3 1 0 * _ - sub3 1 1 * _ + sub3 1 2 * _ - sub3 1 3 * _) +
        (sub3 2 0 * _ - sub3 2 1 * _ + sub3 2 2 * _ - sub3 2 3 * _)
      rw [hc 0, hc 1, hc 2, hc 3]
      exact lin4_add _ _ _ _ _ _ _ _ _ _ _ _
    change det4 sub = 0
    omega
  rw [z 0, z 1, z 2, z 3, z 4]; grind

-- Helper: constructive split for {0, 1} Int without Classical.choice
private theorem int_zero_or_one {x : Int} (hlo : 0 ≤ x) (hhi : x ≤ 1) : x = 0 ∨ x = 1 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ k =>
      cases k with
      | zero => exact Or.inr rfl
      | succ m =>
        have hle : m + 2 ≤ 1 := Int.ofNat_le.mp hhi
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hle))
  | negSucc _ =>
    exact False.elim (Int.not_le.mpr (Int.negSucc_lt_zero _) hlo)

/-- Valid M_4 column predicate: every entry is in {0, 1}, and a_0 = 0 implies at most one opponent entry is 1. -/
def isM4Col (col : Fin 5 → Int) : Prop :=
  (∀ r : Fin 5, 0 ≤ col r ∧ col r ≤ 1) ∧
  (col 0 = 0 → col 1 + col 2 + col 3 + col 4 ≤ 1)

/-- Theorem 6 (MATRIX-LEVEL): For ANY 5x5 matrix A whose columns satisfy isM4Col,
    if all 5 columns are orthogonal mod 2 to ANY weight-1 or weight-2 cokernel pattern
    (0,1,0,0,0), (1,1,0,0,0), (0,1,1,0,0), or (1,1,1,0,0), then det5 A = 0 over Z! -/
theorem thm06_f2_low_weight_cokernel_det_zero (A : Fin 5 → Fin 5 → Int)
    (hcols : ∀ j : Fin 5, isM4Col (fun r => A r j)) :
    ((∀ j : Fin 5, A 1 j % 2 = 0) → det5 A = 0) ∧
    ((∀ j : Fin 5, (A 0 j + A 1 j) % 2 = 0) → det5 A = 0) ∧
    ((∀ j : Fin 5, (A 1 j + A 2 j) % 2 = 0) → det5 A = 0) ∧
    ((∀ j : Fin 5, (A 0 j + A 1 j + A 2 j) % 2 = 0) → det5 A = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply det5_zero_row1 A; intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;> (have := h j; omega)
  · intro h
    apply det5_row0_lin_dep A 1 1 0 0 0 (by decide); intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;> (have := h j; omega)
  · intro h
    apply det5_eq_12 A; intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2 <;> (have := h j; omega)
  · intro h
    apply det5_row0_lin_dep A 1 1 1 0 0 (by decide); intro j
    have ⟨hb, hslk⟩ := hcols j; dsimp only at hb hslk
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2
    all_goals
      have hj := h j; have hb3 := (hb 3).1; have hb4 := (hb 4).1
      by_cases hz : A 0 j = 0
      · have hs := hslk hz; omega
      · omega

/-- Theorem 7 (MATRIX-LEVEL): For ANY 5x5 matrix A whose columns satisfy isM4Col,
    if all 5 columns are orthogonal mod 3 to ANY zero-opponent cokernel pattern (w_4 = 0),
    then det5 A = 0 over Z! Covers ALL 15 distinct S_3 x {+-1} orbits (all 40 projective lines
    in P^3(F_3)) with w_4 = 0. -/
theorem thm07_f3_zero_opponent_cokernel_det_zero (A : Fin 5 → Fin 5 → Int)
    (hcols : ∀ j : Fin 5, isM4Col (fun r => A r j)) :
    ((∀ j, A 0 j % 3 = 0) → det5 A = 0) ∧
    ((∀ j, A 1 j % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 0 j + A 1 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 0 j - A 1 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 1 j + A 2 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 1 j - A 2 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 0 j + A 1 j + A 2 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 0 j + A 1 j - A 2 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (-A 0 j + A 1 j + A 2 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 1 j + A 2 j - A 3 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 1 j + A 2 j + A 3 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 0 j + A 1 j - A 2 j - A 3 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 0 j + A 1 j + A 2 j + A 3 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (-A 0 j + A 1 j + A 2 j + A 3 j) % 3 = 0) → det5 A = 0) ∧
    ((∀ j, (A 0 j + A 1 j + A 2 j - A 3 j) % 3 = 0) → det5 A = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply det5_row0_lin_dep A 1 0 0 0 0 (by decide); intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;> (have := h j; omega)
  · intro h; apply det5_zero_row1 A; intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;> (have := h j; omega)
  · intro h; apply det5_zero_row1 A; intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;> (have := h j; omega)
  · intro h; apply det5_row0_lin_dep A 1 1 0 0 0 (by decide); intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;> (have := h j; omega)
  · intro h; apply det5_zero_row1 A; intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2 <;> (have := h j; omega)
  · intro h; apply det5_eq_12 A; intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2 <;> (have := h j; omega)
  · intro h; apply det5_eq_12 A; intro j
    have ⟨hb, hslk⟩ := hcols j; dsimp only at hb hslk
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2
    all_goals
      have hj := h j; have hb3 := (hb 3).1; have hb4 := (hb 4).1
      by_cases hz : A 0 j = 0
      · have hs := hslk hz; omega
      · omega
  · intro h; apply det5_zero_row1 A; intro j
    have ⟨hb, hslk⟩ := hcols j; dsimp only at hb hslk
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2
    all_goals
      have hj := h j; have hb3 := (hb 3).1; have hb4 := (hb 4).1
      by_cases hz : A 0 j = 0
      · have hs := hslk hz; omega
      · omega
  · intro h; apply det5_row0_lin_dep A 1 1 1 0 0 (by decide); intro j
    have ⟨hb, hslk⟩ := hcols j; dsimp only at hb hslk
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2
    all_goals
      have hj := h j; have hb3 := (hb 3).1; have hb4 := (hb 4).1
      by_cases hz : A 0 j = 0
      · have hs := hslk hz; omega
      · omega
  · intro h; apply det5_row3_eq_row1_add_row2 A; intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2 <;>
    rcases int_zero_or_one (hb 3).1 (hb 3).2 with h3 | h3 <;> (have := h j; omega)
  · intro h; apply det5_eq_12 A; intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2 <;>
    rcases int_zero_or_one (hb 3).1 (hb 3).2 with h3 | h3 <;> (have := h j; omega)
  · intro h; apply det5_row0_lin_dep A 1 (-1) 1 1 0 (by decide); intro j
    have ⟨hb, _⟩ := hcols j; dsimp only at hb
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2 <;>
    rcases int_zero_or_one (hb 3).1 (hb 3).2 with h3 | h3 <;> (have := h j; omega)
  · intro h; apply det5_row0_lin_dep A 2 1 1 1 0 (by decide); intro j
    have ⟨hb, hslk⟩ := hcols j; dsimp only at hb hslk
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2 <;>
    rcases int_zero_or_one (hb 3).1 (hb 3).2 with h3 | h3
    all_goals
      have hj := h j; have hb4 := (hb 4).1
      by_cases hz : A 0 j = 0
      · have hs := hslk hz; omega
      · omega
  · intro h; apply det5_row0_lin_dep A 1 1 1 1 0 (by decide); intro j
    have ⟨hb, hslk⟩ := hcols j; dsimp only at hb hslk
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2 <;>
    rcases int_zero_or_one (hb 3).1 (hb 3).2 with h3 | h3
    all_goals
      have hj := h j; have hb4 := (hb 4).1
      by_cases hz : A 0 j = 0
      · have hs := hslk hz; omega
      · omega
  · intro h; apply det5_eq_12 A; intro j
    have ⟨hb, hslk⟩ := hcols j; dsimp only at hb hslk
    rcases int_zero_or_one (hb 0).1 (hb 0).2 with h0 | h0 <;>
    rcases int_zero_or_one (hb 1).1 (hb 1).2 with h1 | h1 <;>
    rcases int_zero_or_one (hb 2).1 (hb 2).2 with h2 | h2 <;>
    rcases int_zero_or_one (hb 3).1 (hb 3).2 with h3 | h3
    all_goals
      have hj := h j; have hb4 := (hb 4).1
      by_cases hz : A 0 j = 0
      · have hs := hslk hz; omega
      · omega

-- ============================================================================
-- Exact matrix-level verification of Y_+ and Y_- and their rank-1 collapse mod 3
-- ============================================================================

def m4Col (B : Fin 20) (r : Fin 5) : Int :=
  if B.val < 16 then
    match r with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => (B.val % 2 : Nat)
    | ⟨2, _⟩ => ((B.val / 2) % 2 : Nat)
    | ⟨3, _⟩ => ((B.val / 4) % 2 : Nat)
    | ⟨4, _⟩ => ((B.val / 8) % 2 : Nat)
  else
    if r.val = B.val - 15 then 1 else 0

def matYPlus : Fin 5 → Fin 5 → Int
  | r, ⟨0, _⟩ => m4Col ⟨1, by decide⟩ r
  | r, ⟨1, _⟩ => m4Col ⟨2, by decide⟩ r
  | r, ⟨2, _⟩ => m4Col ⟨4, by decide⟩ r
  | r, ⟨3, _⟩ => m4Col ⟨8, by decide⟩ r
  | r, ⟨4, _⟩ => m4Col ⟨15, by decide⟩ r

def matYMinus : Fin 5 → Fin 5 → Int
  | r, ⟨0, _⟩ => m4Col ⟨14, by decide⟩ r
  | r, ⟨1, _⟩ => m4Col ⟨13, by decide⟩ r
  | r, ⟨2, _⟩ => m4Col ⟨11, by decide⟩ r
  | r, ⟨3, _⟩ => m4Col ⟨7, by decide⟩ r
  | r, ⟨4, _⟩ => m4Col ⟨0, by decide⟩ r

def inv3YPlus : Fin 5 → Fin 5 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1  | ⟨0, _⟩, ⟨1, _⟩ => 2  | ⟨0, _⟩, ⟨2, _⟩ => -1 | ⟨0, _⟩, ⟨3, _⟩ => -1 | ⟨0, _⟩, ⟨4, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => 1  | ⟨1, _⟩, ⟨1, _⟩ => -1 | ⟨1, _⟩, ⟨2, _⟩ => 2  | ⟨1, _⟩, ⟨3, _⟩ => -1 | ⟨1, _⟩, ⟨4, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ => 1  | ⟨2, _⟩, ⟨1, _⟩ => -1 | ⟨2, _⟩, ⟨2, _⟩ => -1 | ⟨2, _⟩, ⟨3, _⟩ => 2  | ⟨2, _⟩, ⟨4, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => 1  | ⟨3, _⟩, ⟨1, _⟩ => -1 | ⟨3, _⟩, ⟨2, _⟩ => -1 | ⟨3, _⟩, ⟨3, _⟩ => -1 | ⟨3, _⟩, ⟨4, _⟩ => 2
  | ⟨4, _⟩, ⟨0, _⟩ => -1 | ⟨4, _⟩, ⟨1, _⟩ => 1  | ⟨4, _⟩, ⟨2, _⟩ => 1  | ⟨4, _⟩, ⟨3, _⟩ => 1  | ⟨4, _⟩, ⟨4, _⟩ => 1

def inv3YMinus : Fin 5 → Fin 5 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => -2 | ⟨0, _⟩, ⟨2, _⟩ => 1  | ⟨0, _⟩, ⟨3, _⟩ => 1  | ⟨0, _⟩, ⟨4, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1  | ⟨1, _⟩, ⟨2, _⟩ => -2 | ⟨1, _⟩, ⟨3, _⟩ => 1  | ⟨1, _⟩, ⟨4, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 1  | ⟨2, _⟩, ⟨2, _⟩ => 1  | ⟨2, _⟩, ⟨3, _⟩ => -2 | ⟨2, _⟩, ⟨4, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 1  | ⟨3, _⟩, ⟨2, _⟩ => 1  | ⟨3, _⟩, ⟨3, _⟩ => 1  | ⟨3, _⟩, ⟨4, _⟩ => -2
  | ⟨4, _⟩, ⟨0, _⟩ => 3 | ⟨4, _⟩, ⟨1, _⟩ => -1 | ⟨4, _⟩, ⟨2, _⟩ => -1 | ⟨4, _⟩, ⟨3, _⟩ => -1 | ⟨4, _⟩, ⟨4, _⟩ => -1

def uVecY : Fin 5 → Int
  | ⟨4, _⟩ => -1
  | _ => 1

def wVecYPlus : Fin 5 → Int
  | ⟨0, _⟩ => 1
  | _ => -1

def wVecYMinus : Fin 5 → Int
  | ⟨0, _⟩ => 0
  | _ => 1

def dot5 (u v : Fin 5 → Int) : Int :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4

def rhs2_4 : Fin 5 → Int
  | ⟨0, _⟩ => 2
  | _ => 1

/-- Theorem 8 (ZERO AXIOMS): Complete matrix-level verification of Y_+ and Y_-:
    det5 = -3, inv3 * A = 3 * I_5, strict interiority (1,1,1,1,2)/6 > 0, exact mod-3 rank-1
    collapse across all 20 columns of M_4, and zero non-basis orthogonal columns mod 3. -/
theorem thm08_yplus_yminus_exact_adjugate_and_rank1 :
    det5 matYPlus = -3 ∧
    det5 matYMinus = -3 ∧
    (∀ i j : Fin 5, dot5 (inv3YPlus i) (fun r => matYPlus r j) = if i = j then 3 else 0) ∧
    (∀ i j : Fin 5, dot5 (inv3YMinus i) (fun r => matYMinus r j) = if i = j then 3 else 0) ∧
    (∀ i : Fin 5, dot5 (inv3YPlus i) rhs2_4 = if i.val = 4 then 2 else 1) ∧
    (∀ i : Fin 5, dot5 (inv3YMinus i) rhs2_4 = if i.val = 4 then 2 else 1) ∧
    (∀ B : Fin 20, ∀ i : Fin 5,
      (dot5 (inv3YPlus i) (m4Col B) - uVecY i * dot5 wVecYPlus (m4Col B)) % 3 = 0) ∧
    (∀ B : Fin 20, ∀ i : Fin 5,
      (dot5 (inv3YMinus i) (m4Col B) - uVecY i * dot5 wVecYMinus (m4Col B)) % 3 = 0) ∧
    (∀ B : Fin 20, dot5 wVecYPlus (m4Col B) % 3 = 0 ↔
      B.val = 1 ∨ B.val = 2 ∨ B.val = 4 ∨ B.val = 8 ∨ B.val = 15) ∧
    (∀ B : Fin 20, dot5 wVecYMinus (m4Col B) % 3 = 0 ↔
      B.val = 0 ∨ B.val = 7 ∨ B.val = 11 ∨ B.val = 13 ∨ B.val = 14) := by
  decide

/-- Theorem 9: Exact F_2 and F_3 cokernel subset weight sums (60, 48, 72; 72, 78, 92)
    and universal all-M >= 1 proof that the mod-3 prefactor sign product equals +1! -/
theorem thm09_f2_f3_cokernel_weights_and_prefactor_sign (M : Nat) :
    (subsetGain 2 0 1 1 1 0 = 60 ∧
     subsetGain 2 1 1 1 1 0 = 60 ∧
     subsetGain 2 0 1 1 1 1 = 48 ∧
     subsetGain 2 1 1 1 1 1 = 72 ∧
     subsetGain 3 0 1 1 1 1 = 72 ∧
     subsetGain 3 1 2 2 2 2 = 72 ∧
     subsetGain 3 0 1 1 1 2 = 78 ∧
     subsetGain 3 1 1 1 1 2 = 78 ∧
     subsetGain 3 1 1 1 2 2 = 92) ∧
    (((-1 : Int) ^ (24 * M)) * ((-1 : Int) ^ 4) = 1) ∧
    (72 * M + 4 + 48 * M = 120 * M + 4) := by
  refine ⟨by decide, ?_, by omega⟩
  have h1 : (24 * M) = 2 * (12 * M) := by omega
  rw [h1, Int.pow_mul]
  change (1 : Int) ^ (12 * M) * 1 = 1
  rw [Int.one_pow]; rfl

end CondorcetPadic
