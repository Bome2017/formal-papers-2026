module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.PureBraidUnipotency

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal Gauge Equivalence Between `orthogRepFunctor` and `rationalFieldRepFunctor`

This module proves (`orthogFlipMatrix_eq_gauge_conj`, `orthogWordMatrixProduct_eq_gauge_conj`) that
every complex-orthogonal single-flip matrix `orthogFlipMatrix ζ h` is conjugate to
`rationalFlipMatrix (Complex.ofReal ∘ ζ) h` via the diagonal matrix `orthogGaugeDiag ζ H` of
square-root triangle edge-product weights `cSqrtRat (triEdgeProd ζ t)`, and deduces universal
degree-2 unipotency, unit determinant, unit main diagonal, and commutativity for closed loops under
`orthogRepFunctor` (`closedHom_orthog_unipotent`).
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry Matrix

/-! ### 5. Diagonal Gauge Equivalence Between `orthogFlipMatrix` and `rationalFlipMatrix` -/

/-- Diagonal gauge matrix `diag_k (cSqrtRat (triEdgeProd ζ t_k))` on `H`. -/
@[expose] noncomputable def orthogGaugeDiag {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (H : FlipTriangulation n outer) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  Matrix.diagonal fun k ↦ cSqrtRat (triEdgeProd ζ (triBasisEquiv H k).1)

/-- Inverse diagonal gauge matrix `diag_k ((cSqrtRat (triEdgeProd ζ t_k))⁻¹)` on `H`. -/
@[expose] noncomputable def orthogGaugeDiagInv {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (H : FlipTriangulation n outer) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  Matrix.diagonal fun k ↦ (cSqrtRat (triEdgeProd ζ (triBasisEquiv H k).1))⁻¹

private lemma cSqrtRat_ne_zero {x : ℝ} (hx : x ≠ 0) : cSqrtRat x ≠ 0 := by
  intro h0
  have hsq := cSqrtRat_sq x
  rw [h0, zero_pow (by decide)] at hsq
  exact hx (Complex.ofReal_injective hsq.symm)

theorem orthogGaugeDiag_mul_inv {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ) (H : FlipTriangulation n outer) :
    orthogGaugeDiag ζ H * orthogGaugeDiagInv ζ H = 1 := by
  unfold orthogGaugeDiag orthogGaugeDiagInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  funext k
  exact mul_inv_cancel₀ (cSqrtRat_ne_zero (triEdgeProd_ne_zero hζ _))

theorem orthogGaugeDiagInv_mul {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ) (H : FlipTriangulation n outer) :
    orthogGaugeDiagInv ζ H * orthogGaugeDiag ζ H = 1 := by
  unfold orthogGaugeDiag orthogGaugeDiagInv
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  funext k
  exact inv_mul_cancel₀ (cSqrtRat_ne_zero (triEdgeProd_ne_zero hζ _))

private lemma eq_of_sq_eq_and_pos_dot {a b : ℂ} (hsq : a ^ 2 = b ^ 2)
    (hdot : 0 < a.re * b.re + a.im * b.im) : a = b := by
  have hmul : (a - b) * (a + b) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hmul with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hab : a = -b := eq_neg_of_add_eq_zero_left hadd
    rw [hab, Complex.neg_re, Complex.neg_im] at hdot
    nlinarith [sq_nonneg b.re, sq_nonneg b.im]

private lemma eq_of_sq_cSqrtRat {a b : ℂ} {s u v r w : ℝ}
    (hsq : a ^ 2 = b ^ 2)
    (hsign :
      (0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < s * r) ∨
      (u < 0 ∧ v < 0 ∧ 0 < w ∧ s * r < 0) ∨
      (0 < u ∧ v < 0 ∧ w < 0 ∧ 0 < s * r) ∨
      (u < 0 ∧ 0 < v ∧ w < 0 ∧ 0 < s * r))
    (ha : a = (s : ℂ) * cSqrtRat u * cSqrtRat v)
    (hb : b = (r : ℂ) * cSqrtRat w) :
    a = b := by
  apply eq_of_sq_eq_and_pos_dot hsq
  rw [ha, hb]
  rcases hsign with ⟨hu, hv, hw, hsr⟩ | ⟨hu, hv, hw, hsr⟩ | ⟨hu, hv, hw, hsr⟩ | ⟨hu, hv, hw, hsr⟩
  · rw [cSqrtRat_nonneg hu.le, cSqrtRat_nonneg hv.le, cSqrtRat_nonneg hw.le]
    have h1 : (s : ℂ) * (Real.sqrt u : ℂ) * (Real.sqrt v : ℂ) =
        ((s * Real.sqrt u * Real.sqrt v : ℝ) : ℂ) := by push_cast; ring
    have h2 : (r : ℂ) * (Real.sqrt w : ℂ) = ((r * Real.sqrt w : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hprod : (s * Real.sqrt u * Real.sqrt v) * (r * Real.sqrt w) =
        (s * r) * (Real.sqrt u * Real.sqrt v * Real.sqrt w) := by ring
    rw [hprod]
    exact mul_pos hsr (mul_pos (mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv))
      (Real.sqrt_pos.mpr hw))
  · rw [cSqrtRat_neg hu, cSqrtRat_neg hv, cSqrtRat_nonneg hw.le]
    have h1 : (s : ℂ) * (Complex.I * (Real.sqrt (-u) : ℂ)) * (Complex.I * (Real.sqrt (-v) : ℂ)) =
        ((-s * Real.sqrt (-u) * Real.sqrt (-v) : ℝ) : ℂ) := by
      calc (s : ℂ) * (Complex.I * (Real.sqrt (-u) : ℂ)) * (Complex.I * (Real.sqrt (-v) : ℂ))
        _ = (Complex.I * Complex.I) * ((s : ℂ) * (Real.sqrt (-u) : ℂ) * (Real.sqrt (-v) : ℂ)) := by
              ring
        _ = ((-s * Real.sqrt (-u) * Real.sqrt (-v) : ℝ) : ℂ) := by
              rw [Complex.I_mul_I]; push_cast; ring
    have h2 : (r : ℂ) * (Real.sqrt w : ℂ) = ((r * Real.sqrt w : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hprod : (-s * Real.sqrt (-u) * Real.sqrt (-v)) * (r * Real.sqrt w) =
        (-(s * r)) * (Real.sqrt (-u) * Real.sqrt (-v) * Real.sqrt w) := by ring
    rw [hprod]
    exact mul_pos (neg_pos.mpr hsr)
      (mul_pos (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hu)) (Real.sqrt_pos.mpr (neg_pos.mpr hv)))
        (Real.sqrt_pos.mpr hw))
  · rw [cSqrtRat_nonneg hu.le, cSqrtRat_neg hv, cSqrtRat_neg hw]
    have h1 : (s : ℂ) * (Real.sqrt u : ℂ) * (Complex.I * (Real.sqrt (-v) : ℂ)) =
        Complex.I * ((s * Real.sqrt u * Real.sqrt (-v) : ℝ) : ℂ) := by push_cast; ring
    have h2 : (r : ℂ) * (Complex.I * (Real.sqrt (-w) : ℂ)) =
        Complex.I * ((r * Real.sqrt (-w) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hprod : (0 * (s * Real.sqrt u * Real.sqrt (-v)) - 1 * 0) *
          (0 * (r * Real.sqrt (-w)) - 1 * 0) +
        (0 * 0 + 1 * (s * Real.sqrt u * Real.sqrt (-v))) *
          (0 * 0 + 1 * (r * Real.sqrt (-w))) =
        (s * r) * (Real.sqrt u * Real.sqrt (-v) * Real.sqrt (-w)) := by ring
    rw [hprod]
    exact mul_pos hsr
      (mul_pos (mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr (neg_pos.mpr hv)))
        (Real.sqrt_pos.mpr (neg_pos.mpr hw)))
  · rw [cSqrtRat_neg hu, cSqrtRat_nonneg hv.le, cSqrtRat_neg hw]
    have h1 : (s : ℂ) * (Complex.I * (Real.sqrt (-u) : ℂ)) * (Real.sqrt v : ℂ) =
        Complex.I * ((s * Real.sqrt (-u) * Real.sqrt v : ℝ) : ℂ) := by push_cast; ring
    have h2 : (r : ℂ) * (Complex.I * (Real.sqrt (-w) : ℂ)) =
        Complex.I * ((r * Real.sqrt (-w) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hprod : (0 * (s * Real.sqrt (-u) * Real.sqrt v) - 1 * 0) *
          (0 * (r * Real.sqrt (-w)) - 1 * 0) +
        (0 * 0 + 1 * (s * Real.sqrt (-u) * Real.sqrt v)) *
          (0 * 0 + 1 * (r * Real.sqrt (-w))) =
        (s * r) * (Real.sqrt (-u) * Real.sqrt v * Real.sqrt (-w)) := by ring
    rw [hprod]
    exact mul_pos hsr
      (mul_pos (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hu)) (Real.sqrt_pos.mpr hv))
        (Real.sqrt_pos.mpr (neg_pos.mpr hw)))

private lemma forward_four_entries_gauge {zi v1 zk v3 : ℝ}
    (hiv1 : zi < v1) (hik : zi < zk) (hiv3 : zi < v3)
    (hv1k : v1 ≠ zk) (hkv3 : zk ≠ v3) (hv1v3 : v1 ≠ v3) :
    let j := if v1 < v3 then v1 else v3
    let l := if v1 < v3 then v3 else v1
    let isIJKL := if v1 < v3 then true else false
    let q := quadTypeOf isIJKL j zk l
    let c := kCos q zi j zk l
    let s := kSin q zi j zk l
    let w_ta := cSqrtRat ((v1 - zi) * (zk - v1) * (zi - zk))
    let w_tb := cSqrtRat ((zk - zi) * (v3 - zk) * (zi - v3))
    let w_tap := cSqrtRat ((v1 - zi) * (v3 - v1) * (zi - v3))
    let w_tbp := cSqrtRat ((zk - v1) * (v3 - zk) * (v1 - v3))
    let w_ijk := if v1 < v3 then w_ta else w_tb
    let w_ikl := if v1 < v3 then w_tb else w_ta
    let r_tap_ta : ℂ := ((zi : ℂ) - v3) / ((zi : ℂ) - zk)
    let r_tap_tb : ℂ := ((zi : ℂ) - v1) / ((zi : ℂ) - zk)
    let r_tbp_ta : ℂ := ((v3 : ℂ) - zk) / ((zi : ℂ) - zk)
    let r_tbp_tb : ℂ := ((v1 : ℂ) - zk) / ((zi : ℂ) - zk)
    c * w_tap = (if v1 < v3 then r_tap_ta else r_tap_tb) * w_ijk ∧
    s * w_tap = (if v1 < v3 then r_tap_tb else r_tap_ta) * w_ikl ∧
    (-s) * w_tbp = (if v1 < v3 then r_tbp_ta else r_tbp_tb) * w_ijk ∧
    c * w_tbp = (if v1 < v3 then r_tbp_tb else r_tbp_ta) * w_ikl := by
  intro j l isIJKL q c s w_ta w_tb w_tap w_tbp w_ijk w_ikl r_tap_ta r_tap_tb r_tbp_ta r_tbp_tb
  have hik_c : (zi : ℂ) - zk ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hik.ne)
  have hr1_pos : 0 < (zi - v3) / (zi - zk) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hr2_pos : 0 < (zi - v1) / (zi - zk) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  by_cases hlt : v1 < v3
  · have hjl_c : (v1 : ℂ) - v3 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hlt.ne)
    dsimp only [c, s, q, isIJKL, j, l, w_ijk, w_ikl]
    simp only [hlt, ↓reduceIte]
    have sq1 : (kCos (quadTypeOf true v1 zk v3) zi v1 zk v3 * w_tap) ^ 2 =
        (r_tap_ta * w_ta) ^ 2 := by
      dsimp only [r_tap_ta, w_tap, w_ta]
      rw [mul_pow, mul_pow, kCos_def, mul_pow, sBit_sq_cast, one_mul,
        cSqrtRat_sq, cSqrtRat_sq, cSqrtRat_sq]
      push_cast; field_simp; ring
    have sq2 : (kSin (quadTypeOf true v1 zk v3) zi v1 zk v3 * w_tap) ^ 2 =
        (r_tap_tb * w_tb) ^ 2 := by
      dsimp only [r_tap_tb, w_tap, w_tb]
      rw [mul_pow, mul_pow, kSin_def, mul_pow, rBit_sq_cast, one_mul,
        cSqrtRat_sq, cSqrtRat_sq, cSqrtRat_sq]
      push_cast; field_simp; ring
    have sq3 : (-kSin (quadTypeOf true v1 zk v3) zi v1 zk v3 * w_tbp) ^ 2 =
        (r_tbp_ta * w_ta) ^ 2 := by
      dsimp only [r_tbp_ta, w_tbp, w_ta]
      rw [mul_pow, neg_sq, mul_pow, kSin_def, mul_pow, rBit_sq_cast, one_mul,
        cSqrtRat_sq, cSqrtRat_sq, cSqrtRat_sq]
      push_cast; field_simp; ring
    have sq4 : (kCos (quadTypeOf true v1 zk v3) zi v1 zk v3 * w_tbp) ^ 2 =
        (r_tbp_tb * w_tb) ^ 2 := by
      dsimp only [r_tbp_tb, w_tbp, w_tb]
      rw [mul_pow, mul_pow, kCos_def, mul_pow, sBit_sq_cast, one_mul,
        cSqrtRat_sq, cSqrtRat_sq, cSqrtRat_sq]
      push_cast; field_simp; ring
    have h_tap_neg : (v1 - zi) * (v3 - v1) * (zi - v3) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    rcases lt_or_gt_of_ne hv1k.symm with hkv1 | hv1k_lt
    · -- Case B: `zi < zk < v1 < v3`
      have hq : quadTypeOf true v1 zk v3 = .B := by
        rw [quadTypeOf_eq_fromOrder]; simp [quadTypeFromOrder_true_zero, hkv1]
      have hc_neg : ((zi - v3) * (v1 - zk)) / ((zi - zk) * (v1 - v3)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      have hs_pos : 0 < ((zi - v1) * (zk - v3)) / ((zi - zk) * (v1 - v3)) :=
        div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      have hta_pos : 0 < (v1 - zi) * (zk - v1) * (zi - zk) :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
      have htb_neg : (zk - zi) * (v3 - zk) * (zi - v3) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
      have htbp_pos : 0 < (zk - v1) * (v3 - zk) * (v1 - v3) :=
        mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
      have hr3_neg : (v3 - zk) / (zi - zk) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
      have hr4_neg : (v1 - zk) / (zi - zk) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
      refine ⟨
        eq_of_sq_cSqrtRat (s := -1) (r := (zi - v3) / (zi - zk)) sq1
          (Or.inr (Or.inl ⟨hc_neg, h_tap_neg, hta_pos, by linarith⟩))
          (by dsimp only [w_tap]; rw [hq, kCos_def, sBit_B]; push_cast; ring)
          (by dsimp only [r_tap_ta, w_ta]; push_cast; ring),
        eq_of_sq_cSqrtRat (s := 1) (r := (zi - v1) / (zi - zk)) sq2
          (Or.inr (Or.inr (Or.inl ⟨hs_pos, h_tap_neg, htb_neg, by linarith⟩)))
          (by dsimp only [w_tap]; rw [hq, kSin_def, rBit_B]; push_cast; ring)
          (by dsimp only [r_tap_tb, w_tb]; push_cast; ring),
        eq_of_sq_cSqrtRat (s := -1) (r := (v3 - zk) / (zi - zk)) sq3
          (Or.inl ⟨hs_pos, htbp_pos, hta_pos, by linarith⟩)
          (by dsimp only [w_tbp]; rw [hq, kSin_def, rBit_B]; push_cast; ring)
          (by dsimp only [r_tbp_ta, w_ta]; push_cast; ring),
        eq_of_sq_cSqrtRat (s := -1) (r := (v1 - zk) / (zi - zk)) sq4
          (Or.inr (Or.inr (Or.inr ⟨hc_neg, htbp_pos, htb_neg, by linarith⟩)))
          (by dsimp only [w_tbp]; rw [hq, kCos_def, sBit_B]; push_cast; ring)
          (by dsimp only [r_tbp_tb, w_tb]; push_cast; ring)⟩
    · rcases lt_or_gt_of_ne hkv3 with hkv3_lt | hv3k
      · -- Case A: `zi < v1 < zk < v3`
        have hq : quadTypeOf true v1 zk v3 = .A := by
          rw [quadTypeOf_eq_fromOrder]
          simp [quadTypeFromOrder_true_one, not_lt.mpr hv1k_lt.le, not_lt.mpr hkv3_lt.le]
        have hc_pos : 0 < ((zi - v3) * (v1 - zk)) / ((zi - zk) * (v1 - v3)) :=
          div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
            (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hs_pos : 0 < ((zi - v1) * (zk - v3)) / ((zi - zk) * (v1 - v3)) :=
          div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
            (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hta_neg : (v1 - zi) * (zk - v1) * (zi - zk) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
        have htb_neg : (zk - zi) * (v3 - zk) * (zi - v3) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
        have htbp_neg : (zk - v1) * (v3 - zk) * (v1 - v3) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
        have hr3_neg : (v3 - zk) / (zi - zk) < 0 :=
          div_neg_of_pos_of_neg (by linarith) (by linarith)
        have hr4_pos : 0 < (v1 - zk) / (zi - zk) :=
          div_pos_of_neg_of_neg (by linarith) (by linarith)
        refine ⟨
          eq_of_sq_cSqrtRat (s := 1) (r := (zi - v3) / (zi - zk)) sq1
            (Or.inr (Or.inr (Or.inl ⟨hc_pos, h_tap_neg, hta_neg, by linarith⟩)))
            (by dsimp only [w_tap]; rw [hq, kCos_def, sBit_A]; push_cast; ring)
            (by dsimp only [r_tap_ta, w_ta]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := 1) (r := (zi - v1) / (zi - zk)) sq2
            (Or.inr (Or.inr (Or.inl ⟨hs_pos, h_tap_neg, htb_neg, by linarith⟩)))
            (by dsimp only [w_tap]; rw [hq, kSin_def, rBit_A]; push_cast; ring)
            (by dsimp only [r_tap_tb, w_tb]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := -1) (r := (v3 - zk) / (zi - zk)) sq3
            (Or.inr (Or.inr (Or.inl ⟨hs_pos, htbp_neg, hta_neg, by linarith⟩)))
            (by dsimp only [w_tbp]; rw [hq, kSin_def, rBit_A]; push_cast; ring)
            (by dsimp only [r_tbp_ta, w_ta]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := 1) (r := (v1 - zk) / (zi - zk)) sq4
            (Or.inr (Or.inr (Or.inl ⟨hc_pos, htbp_neg, htb_neg, by linarith⟩)))
            (by dsimp only [w_tbp]; rw [hq, kCos_def, sBit_A]; push_cast; ring)
            (by dsimp only [r_tbp_tb, w_tb]; push_cast; ring)⟩
      · -- Case C: `zi < v1 < v3 < zk`
        have hq : quadTypeOf true v1 zk v3 = .C := by
          rw [quadTypeOf_eq_fromOrder]
          simp [quadTypeFromOrder_true_two, not_lt.mpr hv1k_lt.le, hv3k]
        have hc_pos : 0 < ((zi - v3) * (v1 - zk)) / ((zi - zk) * (v1 - v3)) :=
          div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
            (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hs_neg : ((zi - v1) * (zk - v3)) / ((zi - zk) * (v1 - v3)) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
            (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hta_neg : (v1 - zi) * (zk - v1) * (zi - zk) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
        have htb_pos : 0 < (zk - zi) * (v3 - zk) * (zi - v3) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
        have htbp_pos : 0 < (zk - v1) * (v3 - zk) * (v1 - v3) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
        have hr3_pos : 0 < (v3 - zk) / (zi - zk) :=
          div_pos_of_neg_of_neg (by linarith) (by linarith)
        have hr4_pos : 0 < (v1 - zk) / (zi - zk) :=
          div_pos_of_neg_of_neg (by linarith) (by linarith)
        refine ⟨
          eq_of_sq_cSqrtRat (s := 1) (r := (zi - v3) / (zi - zk)) sq1
            (Or.inr (Or.inr (Or.inl ⟨hc_pos, h_tap_neg, hta_neg, by linarith⟩)))
            (by dsimp only [w_tap]; rw [hq, kCos_def, sBit_C]; push_cast; ring)
            (by dsimp only [r_tap_ta, w_ta]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := -1) (r := (zi - v1) / (zi - zk)) sq2
            (Or.inr (Or.inl ⟨hs_neg, h_tap_neg, htb_pos, by linarith⟩))
            (by dsimp only [w_tap]; rw [hq, kSin_def, rBit_C]; push_cast; ring)
            (by dsimp only [r_tap_tb, w_tb]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := 1) (r := (v3 - zk) / (zi - zk)) sq3
            (Or.inr (Or.inr (Or.inr ⟨hs_neg, htbp_pos, hta_neg, by linarith⟩)))
            (by dsimp only [w_tbp]; rw [hq, kSin_def, rBit_C]; push_cast; ring)
            (by dsimp only [r_tbp_ta, w_ta]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := 1) (r := (v1 - zk) / (zi - zk)) sq4
            (Or.inl ⟨hc_pos, htbp_pos, htb_pos, by linarith⟩)
            (by dsimp only [w_tbp]; rw [hq, kCos_def, sBit_C]; push_cast; ring)
            (by dsimp only [r_tbp_tb, w_tb]; push_cast; ring)⟩
  · -- `v3 < v1` (`isIJKL = false`, Cases D, E, F)
    have hgt : v3 < v1 := lt_of_le_of_ne (le_of_not_gt hlt) hv1v3.symm
    have hjl_c : (v3 : ℂ) - v1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hgt.ne)
    dsimp only [c, s, q, isIJKL, j, l, w_ijk, w_ikl]
    simp only [hlt, ↓reduceIte]
    have sq1 : (kCos (quadTypeOf false v3 zk v1) zi v3 zk v1 * w_tap) ^ 2 =
        (r_tap_tb * w_tb) ^ 2 := by
      dsimp only [r_tap_tb, w_tap, w_tb]
      rw [mul_pow, mul_pow, kCos_def, mul_pow, sBit_sq_cast, one_mul,
        cSqrtRat_sq, cSqrtRat_sq, cSqrtRat_sq]
      push_cast; field_simp; ring
    have sq2 : (kSin (quadTypeOf false v3 zk v1) zi v3 zk v1 * w_tap) ^ 2 =
        (r_tap_ta * w_ta) ^ 2 := by
      dsimp only [r_tap_ta, w_tap, w_ta]
      rw [mul_pow, mul_pow, kSin_def, mul_pow, rBit_sq_cast, one_mul,
        cSqrtRat_sq, cSqrtRat_sq, cSqrtRat_sq]
      push_cast; field_simp
    have sq3 : (-kSin (quadTypeOf false v3 zk v1) zi v3 zk v1 * w_tbp) ^ 2 =
        (r_tbp_tb * w_tb) ^ 2 := by
      dsimp only [r_tbp_tb, w_tbp, w_tb]
      rw [mul_pow, neg_sq, mul_pow, kSin_def, mul_pow, rBit_sq_cast, one_mul,
        cSqrtRat_sq, cSqrtRat_sq, cSqrtRat_sq]
      push_cast; field_simp; ring
    have sq4 : (kCos (quadTypeOf false v3 zk v1) zi v3 zk v1 * w_tbp) ^ 2 =
        (r_tbp_ta * w_ta) ^ 2 := by
      dsimp only [r_tbp_ta, w_tbp, w_ta]
      rw [mul_pow, mul_pow, kCos_def, mul_pow, sBit_sq_cast, one_mul,
        cSqrtRat_sq, cSqrtRat_sq, cSqrtRat_sq]
      push_cast; field_simp; ring
    have h_tap_pos : 0 < (v1 - zi) * (v3 - v1) * (zi - v3) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
    rcases lt_or_gt_of_ne hkv3 with hkv3_lt | hv3k
    · -- Case E: `zi < zk < v3 < v1`
      have hq : quadTypeOf false v3 zk v1 = .E := by
        rw [quadTypeOf_eq_fromOrder]; simp [quadTypeFromOrder_false_zero, hkv3_lt]
      have hc_neg : ((zi - v1) * (v3 - zk)) / ((zi - zk) * (v3 - v1)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      have hs_pos : 0 < ((zi - v3) * (zk - v1)) / ((zi - zk) * (v3 - v1)) :=
        div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
          (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      have hta_pos : 0 < (v1 - zi) * (zk - v1) * (zi - zk) :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
      have htb_neg : (zk - zi) * (v3 - zk) * (zi - v3) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
      have htbp_neg : (zk - v1) * (v3 - zk) * (v1 - v3) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
      have hr3_neg : (v3 - zk) / (zi - zk) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
      have hr4_neg : (v1 - zk) / (zi - zk) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
      refine ⟨
        eq_of_sq_cSqrtRat (s := 1) (r := (zi - v1) / (zi - zk)) sq1
          (Or.inr (Or.inr (Or.inr ⟨hc_neg, h_tap_pos, htb_neg, by linarith⟩)))
          (by dsimp only [w_tap]; rw [hq, kCos_def, sBit_E]; push_cast; ring)
          (by dsimp only [r_tap_tb, w_tb]; push_cast; ring),
        eq_of_sq_cSqrtRat (s := 1) (r := (zi - v3) / (zi - zk)) sq2
          (Or.inl ⟨hs_pos, h_tap_pos, hta_pos, by linarith⟩)
          (by dsimp only [w_tap]; rw [hq, kSin_def, rBit_E]; push_cast; ring)
          (by dsimp only [r_tap_ta, w_ta]; push_cast; ring),
        eq_of_sq_cSqrtRat (s := -1) (r := (v1 - zk) / (zi - zk)) sq3
          (Or.inr (Or.inr (Or.inl ⟨hs_pos, htbp_neg, htb_neg, by linarith⟩)))
          (by dsimp only [w_tbp]; rw [hq, kSin_def, rBit_E]; push_cast; ring)
          (by dsimp only [r_tbp_tb, w_tb]; push_cast; ring),
        eq_of_sq_cSqrtRat (s := 1) (r := (v3 - zk) / (zi - zk)) sq4
          (Or.inr (Or.inl ⟨hc_neg, htbp_neg, hta_pos, by linarith⟩))
          (by dsimp only [w_tbp]; rw [hq, kCos_def, sBit_E]; push_cast; ring)
          (by dsimp only [r_tbp_ta, w_ta]; push_cast; ring)⟩
    · rcases lt_or_gt_of_ne hv1k.symm with hkv1 | hv1k_lt
      · -- Case D: `zi < v3 < zk < v1`
        have hq : quadTypeOf false v3 zk v1 = .D := by
          rw [quadTypeOf_eq_fromOrder]
          simp [quadTypeFromOrder_false_one, not_lt.mpr hv3k.le, not_lt.mpr hkv1.le]
        have hc_pos : 0 < ((zi - v1) * (v3 - zk)) / ((zi - zk) * (v3 - v1)) :=
          div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
            (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hs_pos : 0 < ((zi - v3) * (zk - v1)) / ((zi - zk) * (v3 - v1)) :=
          div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
            (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hta_pos : 0 < (v1 - zi) * (zk - v1) * (zi - zk) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
        have htb_pos : 0 < (zk - zi) * (v3 - zk) * (zi - v3) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
        have htbp_pos : 0 < (zk - v1) * (v3 - zk) * (v1 - v3) :=
          mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
        have hr3_pos : 0 < (v3 - zk) / (zi - zk) :=
          div_pos_of_neg_of_neg (by linarith) (by linarith)
        have hr4_neg : (v1 - zk) / (zi - zk) < 0 :=
          div_neg_of_pos_of_neg (by linarith) (by linarith)
        refine ⟨
          eq_of_sq_cSqrtRat (s := 1) (r := (zi - v1) / (zi - zk)) sq1
            (Or.inl ⟨hc_pos, h_tap_pos, htb_pos, by linarith⟩)
            (by dsimp only [w_tap]; rw [hq, kCos_def, sBit_D]; push_cast; ring)
            (by dsimp only [r_tap_tb, w_tb]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := 1) (r := (zi - v3) / (zi - zk)) sq2
            (Or.inl ⟨hs_pos, h_tap_pos, hta_pos, by linarith⟩)
            (by dsimp only [w_tap]; rw [hq, kSin_def, rBit_D]; push_cast; ring)
            (by dsimp only [r_tap_ta, w_ta]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := -1) (r := (v1 - zk) / (zi - zk)) sq3
            (Or.inl ⟨hs_pos, htbp_pos, htb_pos, by linarith⟩)
            (by dsimp only [w_tbp]; rw [hq, kSin_def, rBit_D]; push_cast; ring)
            (by dsimp only [r_tbp_tb, w_tb]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := 1) (r := (v3 - zk) / (zi - zk)) sq4
            (Or.inl ⟨hc_pos, htbp_pos, hta_pos, by linarith⟩)
            (by dsimp only [w_tbp]; rw [hq, kCos_def, sBit_D]; push_cast; ring)
            (by dsimp only [r_tbp_ta, w_ta]; push_cast; ring)⟩
      · -- Case F: `zi < v3 < v1 < zk`
        have hq : quadTypeOf false v3 zk v1 = .F := by
          rw [quadTypeOf_eq_fromOrder]
          simp [quadTypeFromOrder_false_two, not_lt.mpr hv3k.le, hv1k_lt]
        have hc_pos : 0 < ((zi - v1) * (v3 - zk)) / ((zi - zk) * (v3 - v1)) :=
          div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
            (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hs_neg : ((zi - v3) * (zk - v1)) / ((zi - zk) * (v3 - v1)) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
            (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hta_neg : (v1 - zi) * (zk - v1) * (zi - zk) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
        have htb_pos : 0 < (zk - zi) * (v3 - zk) * (zi - v3) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
        have htbp_neg : (zk - v1) * (v3 - zk) * (v1 - v3) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
        have hr3_pos : 0 < (v3 - zk) / (zi - zk) :=
          div_pos_of_neg_of_neg (by linarith) (by linarith)
        have hr4_pos : 0 < (v1 - zk) / (zi - zk) :=
          div_pos_of_neg_of_neg (by linarith) (by linarith)
        refine ⟨
          eq_of_sq_cSqrtRat (s := 1) (r := (zi - v1) / (zi - zk)) sq1
            (Or.inl ⟨hc_pos, h_tap_pos, htb_pos, by linarith⟩)
            (by dsimp only [w_tap]; rw [hq, kCos_def, sBit_F]; push_cast; ring)
            (by dsimp only [r_tap_tb, w_tb]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := 1) (r := (zi - v3) / (zi - zk)) sq2
            (Or.inr (Or.inr (Or.inr ⟨hs_neg, h_tap_pos, hta_neg, by linarith⟩)))
            (by dsimp only [w_tap]; rw [hq, kSin_def, rBit_F]; push_cast; ring)
            (by dsimp only [r_tap_ta, w_ta]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := -1) (r := (v1 - zk) / (zi - zk)) sq3
            (Or.inr (Or.inl ⟨hs_neg, htbp_neg, htb_pos, by linarith⟩))
            (by dsimp only [w_tbp]; rw [hq, kSin_def, rBit_F]; push_cast; ring)
            (by dsimp only [r_tbp_tb, w_tb]; push_cast; ring),
          eq_of_sq_cSqrtRat (s := 1) (r := (v3 - zk) / (zi - zk)) sq4
            (Or.inr (Or.inr (Or.inl ⟨hc_pos, htbp_neg, hta_neg, by linarith⟩)))
            (by dsimp only [w_tbp]; rw [hq, kCos_def, sBit_F]; push_cast; ring)
            (by dsimp only [r_tbp_ta, w_ta]; push_cast; ring)⟩

private lemma orthogFlipMatrix_eq_gauge_forward {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂)
    {u v w z : Fin (n + 3)} (hp : IsFlipPair H₁.tri H₂.tri u v w z)
    (hmin : ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z) :
    orthogFlipMatrix ζ h =
      orthogGaugeDiagInv ζ H₂ * rationalFlipMatrix (Complex.ofReal ∘ ζ) h *
        orthogGaugeDiag ζ H₁ := by
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, _, _, _, _, -⟩
  ext r c
  unfold orthogGaugeDiagInv orthogGaugeDiag
  rw [orthogFlipMatrix_def, rationalFlipMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp only [matOfAmbientOp_def]
  rw [orthogSingleFlipOp_eq_quad ζ hζ h hp huv hvw hwu hwz hzu hvz,
    rationalSingleFlipOp_eq_quad (Complex.ofReal ∘ ζ) (Complex.ofReal_injective.comp hζ)
      h hp huv hvw hwu hwz hzu hvz]
  dsimp only [orthogQuadOp_def]
  simp only [hmin.1, hmin.2.1, hmin.2.2, and_self, ↓reduceIte]
  set tr := (triBasisEquiv H₂ r).1
  set tc := (triBasisEquiv H₁ c).1
  have hw_tr_ne : cSqrtRat (triEdgeProd ζ tr) ≠ 0 :=
    cSqrtRat_ne_zero (triEdgeProd_ne_zero hζ tr)
  apply mul_left_cancel₀ hw_tr_ne
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hw_tr_ne, one_mul]
  obtain ⟨e1, e2, e3, e4⟩ := forward_four_entries_gauge
    (lt_of_le_of_ne hmin.1 (hζ.ne huv))
    (lt_of_le_of_ne hmin.2.1 (hζ.ne hwu.symm))
    (lt_of_le_of_ne hmin.2.2 (hζ.ne hzu.symm))
    (hζ.ne hvw) (hζ.ne hwz) (hζ.ne hvz)
  dsimp only [orthogFromMinVerts_apply, rationalQuadOp_apply, Function.comp_apply]
  simp only [↓reduceIte]
  obtain ⟨hne_ab, _, _, _, _, hne_apbp⟩ := quad_four_tris_distinct u v w z huv hvw hwu hwz hzu hvz
  set ta := OrientedTriangle.mk u v w huv hvw hwu
  set tb := OrientedTriangle.mk u w z hwu.symm hwz hzu
  set tap := OrientedTriangle.mk u v z huv hvz hzu
  set tbp := OrientedTriangle.mk v w z hvw hwz hvz.symm
  have w_ta_eq : cSqrtRat (triEdgeProd ζ ta) =
      cSqrtRat ((ζ v - ζ u) * (ζ w - ζ v) * (ζ u - ζ w)) := by
    dsimp only [ta]; rw [triEdgeProd_mk]
  have w_tb_eq : cSqrtRat (triEdgeProd ζ tb) =
      cSqrtRat ((ζ w - ζ u) * (ζ z - ζ w) * (ζ u - ζ z)) := by
    dsimp only [tb]; rw [triEdgeProd_mk]
  have w_tap_eq : cSqrtRat (triEdgeProd ζ tap) =
      cSqrtRat ((ζ v - ζ u) * (ζ z - ζ v) * (ζ u - ζ z)) := by
    dsimp only [tap]; rw [triEdgeProd_mk]
  have w_tbp_eq : cSqrtRat (triEdgeProd ζ tbp) =
      cSqrtRat ((ζ w - ζ v) * (ζ z - ζ w) * (ζ v - ζ z)) := by
    dsimp only [tbp]; rw [triEdgeProd_mk]
  by_cases hr1 : tr = tap
  · rw [hr1, w_tap_eq]
    simp only [↓reduceIte]
    by_cases hlt : ζ v < ζ z <;> simp only [hlt, ↓reduceIte] at e1 e2 ⊢
    · by_cases hc1 : tc = ta
      · rw [hc1, w_ta_eq]; simp only [triBasisInd_def, hne_ab.symm, ↓reduceIte]
        linear_combination e1
      · by_cases hc2 : tc = tb
        · rw [hc2, w_tb_eq]; simp only [triBasisInd_def, hne_ab, ↓reduceIte]
          linear_combination e2
        · simp only [triBasisInd_def, Ne.symm hc1, Ne.symm hc2, ↓reduceIte]; ring
    · by_cases hc1 : tc = ta
      · rw [hc1, w_ta_eq]; simp only [triBasisInd_def, hne_ab.symm, ↓reduceIte]
        linear_combination e2
      · by_cases hc2 : tc = tb
        · rw [hc2, w_tb_eq]; simp only [triBasisInd_def, hne_ab, ↓reduceIte]
          linear_combination e1
        · simp only [triBasisInd_def, Ne.symm hc1, Ne.symm hc2, ↓reduceIte]; ring
  · by_cases hr2 : tr = tbp
    · rw [hr2, w_tbp_eq]
      simp only [hne_apbp.symm, ↓reduceIte]
      by_cases hlt : ζ v < ζ z <;> simp only [hlt, ↓reduceIte] at e3 e4 ⊢
      · by_cases hc1 : tc = ta
        · rw [hc1, w_ta_eq]; simp only [triBasisInd_def, hne_ab.symm, ↓reduceIte]
          linear_combination e3
        · by_cases hc2 : tc = tb
          · rw [hc2, w_tb_eq]; simp only [triBasisInd_def, hne_ab, ↓reduceIte]
            linear_combination e4
          · simp only [triBasisInd_def, Ne.symm hc1, Ne.symm hc2, ↓reduceIte]; ring
      · by_cases hc1 : tc = ta
        · rw [hc1, w_ta_eq]; simp only [triBasisInd_def, hne_ab.symm, ↓reduceIte]
          linear_combination e4
        · by_cases hc2 : tc = tb
          · rw [hc2, w_tb_eq]; simp only [triBasisInd_def, hne_ab, ↓reduceIte]
            linear_combination e3
          · simp only [triBasisInd_def, Ne.symm hc1, Ne.symm hc2, ↓reduceIte]; ring
    · simp only [hr1, hr2, ↓reduceIte]
      by_cases hor : tr = ta ∨ tr = tb
      · simp only [hor, ↓reduceIte]; ring
      · simp only [hor, ↓reduceIte, triBasisInd_def]
        split_ifs with hrc_eq
        · rw [hrc_eq]; ring
        · ring

/-- Diagonal gauge conjugation identity: every single-flip complex-orthogonal matrix is conjugate to
its rational flip matrix via `orthogGaugeDiag`. -/
theorem orthogFlipMatrix_eq_gauge_conj {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    orthogFlipMatrix ζ h =
      orthogGaugeDiagInv ζ H₂ * rationalFlipMatrix (Complex.ofReal ∘ ζ) h *
        orthogGaugeDiag ζ H₁ := by
  obtain ⟨u, v, w, z, hp⟩ := id h
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, _, _, _, _, -⟩
  have hp_rot : IsFlipPair H₁.tri H₂.tri w z u v := by
    have h1 := (OrientedTriangle.mk_cyclic u w z hwu.symm hwz hzu).symm
    have h2 := OrientedTriangle.mk_cyclic w u v hwu huv hvw
    have h1' := (OrientedTriangle.mk_cyclic v w z hvw hwz hvz.symm).symm
    have h2' := OrientedTriangle.mk_cyclic z u v hzu huv hvz
    rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
      ⟨_, _, _, _, _, _, hout, ht1, ht2, ht1', ht2', hrest⟩
    rw [isFlipPair_iff]
    refine ⟨hwz, hzu, hwu.symm, huv, hvw, hvz.symm, hout, h1 ▸ ht2, h2 ▸ ht1,
      h1' ▸ ht2', h2' ▸ ht1', ?_⟩
    rw [h1, h2, h1', h2']
    exact Finset.erase_right_comm.trans (hrest.trans Finset.erase_right_comm)
  by_cases c1 : ζ u ≤ ζ v ∧ ζ u ≤ ζ w ∧ ζ u ≤ ζ z
  · exact orthogFlipMatrix_eq_gauge_forward ζ hζ h hp c1
  · by_cases c2 : ζ w ≤ ζ z ∧ ζ w ≤ ζ u ∧ ζ w ≤ ζ v
    · exact orthogFlipMatrix_eq_gauge_forward ζ hζ h hp_rot c2
    · -- Otherwise the minimum of `{ζ u, ζ v, ζ w, ζ z}` is `ζ v` or `ζ z`, which is a forward
      -- minimum for `h.symm`!
      have hsym_eq : orthogFlipMatrix ζ h.symm =
          orthogGaugeDiagInv ζ H₁ * rationalFlipMatrix (Complex.ofReal ∘ ζ) h.symm *
            orthogGaugeDiag ζ H₂ := by
        by_cases c3 : ζ v ≤ ζ w ∧ ζ v ≤ ζ z ∧ ζ v ≤ ζ u
        · exact orthogFlipMatrix_eq_gauge_forward ζ hζ h.symm hp.symm c3
        · have c4 : ζ z ≤ ζ u ∧ ζ z ≤ ζ v ∧ ζ z ≤ ζ w := by
            simp only [not_and_or, not_le] at c1 c2 c3
            refine ⟨?_, ?_, ?_⟩ <;>
              (rcases c1 with h | h | h <;> rcases c2 with h' | h' | h' <;>
               rcases c3 with h'' | h'' | h'' <;> linarith)
          exact orthogFlipMatrix_eq_gauge_forward ζ hζ h.symm hp_rot.symm c4
      -- Invert `hsym_eq` using `orthogFlipMatrix_mul_symm` and `rationalFlipMatrix_mul_symm`.
      have h_orth_inv := orthogFlipMatrix_symm_mul ζ hζ h
      have h_rat_inv := rationalFlipMatrix_mul_symm (Complex.ofReal ∘ ζ)
        (Complex.ofReal_injective.comp hζ) h
      have hrhs_mul : orthogFlipMatrix ζ h.symm *
          (orthogGaugeDiagInv ζ H₂ * rationalFlipMatrix (Complex.ofReal ∘ ζ) h *
            orthogGaugeDiag ζ H₁) = 1 := by
        rw [hsym_eq]
        calc (orthogGaugeDiagInv ζ H₁ * rationalFlipMatrix (Complex.ofReal ∘ ζ) h.symm *
              orthogGaugeDiag ζ H₂) *
            (orthogGaugeDiagInv ζ H₂ * rationalFlipMatrix (Complex.ofReal ∘ ζ) h *
              orthogGaugeDiag ζ H₁)
          _ = orthogGaugeDiagInv ζ H₁ * rationalFlipMatrix (Complex.ofReal ∘ ζ) h.symm *
              (orthogGaugeDiag ζ H₂ * orthogGaugeDiagInv ζ H₂) *
              rationalFlipMatrix (Complex.ofReal ∘ ζ) h * orthogGaugeDiag ζ H₁ := by
                simp only [Matrix.mul_assoc]
          _ = orthogGaugeDiagInv ζ H₁ *
              (rationalFlipMatrix (Complex.ofReal ∘ ζ) h.symm *
                rationalFlipMatrix (Complex.ofReal ∘ ζ) h) *
              orthogGaugeDiag ζ H₁ := by
                rw [orthogGaugeDiag_mul_inv ζ hζ H₂, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = 1 := by
                rw [h_rat_inv, Matrix.mul_one, orthogGaugeDiagInv_mul ζ hζ H₁]
      calc orthogFlipMatrix ζ h
        _ = orthogFlipMatrix ζ h * 1 := (Matrix.mul_one _).symm
        _ = orthogFlipMatrix ζ h * (orthogFlipMatrix ζ h.symm *
              (orthogGaugeDiagInv ζ H₂ * rationalFlipMatrix (Complex.ofReal ∘ ζ) h *
                orthogGaugeDiag ζ H₁)) := by rw [hrhs_mul]
        _ = (orthogFlipMatrix ζ h * orthogFlipMatrix ζ h.symm) * _ :=
              (Matrix.mul_assoc _ _ _).symm
        _ = orthogGaugeDiagInv ζ H₂ * rationalFlipMatrix (Complex.ofReal ∘ ζ) h *
              orthogGaugeDiag ζ H₁ := by rw [h_orth_inv, Matrix.one_mul]

/-- Gauge conjugation on `FlipWord`s: `orthogWordMatrixProduct` equals the `orthogGaugeDiag`
conjugate of `rationalWordMatrixProduct`. -/
theorem orthogWordMatrixProduct_eq_gauge_conj {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    orthogWordMatrixProduct ζ w =
      orthogGaugeDiagInv ζ H₂ * rationalWordMatrixProduct (Complex.ofReal ∘ ζ) w *
        orthogGaugeDiag ζ H₁ := by
  induction w with
  | nil H =>
    change (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) =
      orthogGaugeDiagInv ζ H * 1 * orthogGaugeDiag ζ H
    rw [Matrix.mul_one, orthogGaugeDiagInv_mul ζ hζ H]
  | @cons Ha Hb Hc h rest ih =>
    change orthogWordMatrixProduct ζ rest * orthogFlipMatrix ζ h =
      orthogGaugeDiagInv ζ Hc *
        (rationalWordMatrixProduct (Complex.ofReal ∘ ζ) rest *
          rationalFlipMatrix (Complex.ofReal ∘ ζ) h) *
        orthogGaugeDiag ζ Ha
    rw [ih, orthogFlipMatrix_eq_gauge_conj ζ hζ h]
    calc (orthogGaugeDiagInv ζ Hc * rationalWordMatrixProduct (Complex.ofReal ∘ ζ) rest *
          orthogGaugeDiag ζ Hb) *
        (orthogGaugeDiagInv ζ Hb * rationalFlipMatrix (Complex.ofReal ∘ ζ) h *
          orthogGaugeDiag ζ Ha)
      _ = orthogGaugeDiagInv ζ Hc * rationalWordMatrixProduct (Complex.ofReal ∘ ζ) rest *
          (orthogGaugeDiag ζ Hb * orthogGaugeDiagInv ζ Hb) *
          rationalFlipMatrix (Complex.ofReal ∘ ζ) h * orthogGaugeDiag ζ Ha := by
            simp only [Matrix.mul_assoc]
      _ = orthogGaugeDiagInv ζ Hc *
          (rationalWordMatrixProduct (Complex.ofReal ∘ ζ) rest *
            rationalFlipMatrix (Complex.ofReal ∘ ζ) h) *
          orthogGaugeDiag ζ Ha := by
            rw [orthogGaugeDiag_mul_inv ζ hζ Hb, Matrix.mul_one]
            simp only [Matrix.mul_assoc]

/-- Universal degree-2 unipotency for `orthogRepFunctor` on closed morphisms at any relabeling of
`stdBaseStrictTriangulation n`: `(M₁ - 1) * (M₂ - 1) = 0`, `(M₁ - 1) ^ 2 = 0`, `M₁.det = 1`,
`M₁ * M₂ = M₂ * M₁`, and `M₁ k k = 1` for every `k`. -/
theorem closedHom_orthog_unipotent {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℝ) (hζ : Function.Injective ζ)
    {H : FlipTriangulation n outer} (φ : Equiv.Perm (Fin (n + 3)))
    (hH : H.tri = mapStrictTriangulation φ (stdBaseStrictTriangulation n))
    (g₁ g₂ : (⟨H⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H⟩) :
    let M₁ := ((orthogRepFunctor ζ hζ).map g₁).val
    let M₂ := ((orthogRepFunctor ζ hζ).map g₂).val
    (M₁ - 1) * (M₂ - 1) = 0 ∧
    (M₁ - 1) * (M₁ - 1) = 0 ∧
    M₁.det = 1 ∧
    M₁ * M₂ = M₂ * M₁ ∧
    (∀ k : Fin (2 * n + 1), M₁ k k = 1) := by
  have hζc : Function.Injective (Complex.ofReal ∘ ζ) := Complex.ofReal_injective.comp hζ
  obtain ⟨hr12, _, _, hr_comm, hr_diag⟩ :=
    closedHom_rational_unipotent (Complex.ofReal ∘ ζ) hζc φ hH g₁ g₂
  have hconj : ∀ g : (⟨H⟩ : AbstractFlipGroupoid n outer) ⟶ ⟨H⟩,
      ((orthogRepFunctor ζ hζ).map g).val =
        orthogGaugeDiagInv ζ H * ((rationalFieldRepFunctor (Complex.ofReal ∘ ζ) hζc).map g).val *
          orthogGaugeDiag ζ H := fun g ↦ by
    obtain ⟨w, rfl⟩ : ∃ w : FlipWord H H, g = AbstractFlipGroupoid.ofWord w :=
      Quotient.inductionOn g fun w ↦ ⟨w, rfl⟩
    rw [orthogRepFunctor_ofWord_val, rationalFieldRepFunctor_ofWord_val]
    exact orthogWordMatrixProduct_eq_gauge_conj ζ hζ w
  let D := orthogGaugeDiag ζ H
  let Di := orthogGaugeDiagInv ζ H
  have hDDi : D * Di = 1 := orthogGaugeDiag_mul_inv ζ hζ H
  have hDiD : Di * D = 1 := orthogGaugeDiagInv_mul ζ hζ H
  let R₁ := ((rationalFieldRepFunctor (Complex.ofReal ∘ ζ) hζc).map g₁).val
  let R₂ := ((rationalFieldRepFunctor (Complex.ofReal ∘ ζ) hζc).map g₂).val
  have hsub_conj : ∀ R : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ,
      Di * R * D - 1 = Di * (R - 1) * D := fun R ↦ by
    rw [mul_sub, sub_mul, Matrix.mul_one, hDiD]
  have ho12 : (Di * R₁ * D - 1) * (Di * R₂ * D - 1) = 0 := by
    rw [hsub_conj R₁, hsub_conj R₂]
    calc (Di * (R₁ - 1) * D) * (Di * (R₂ - 1) * D)
      _ = Di * (R₁ - 1) * (D * Di) * (R₂ - 1) * D := by simp only [Matrix.mul_assoc]
      _ = Di * ((R₁ - 1) * (R₂ - 1)) * D := by
            rw [hDDi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by
            have hr12' : (R₁ - 1) * (R₂ - 1) = 0 := hr12
            rw [hr12', Matrix.mul_zero, Matrix.zero_mul]
  have ho11 : (Di * R₁ * D - 1) * (Di * R₁ * D - 1) = 0 := by
    have hr11 : (R₁ - 1) * (R₁ - 1) = 0 :=
      (closedHom_rational_unipotent (Complex.ofReal ∘ ζ) hζc φ hH g₁ g₁).2.1
    rw [hsub_conj R₁]
    calc (Di * (R₁ - 1) * D) * (Di * (R₁ - 1) * D)
      _ = Di * (R₁ - 1) * (D * Di) * (R₁ - 1) * D := by simp only [Matrix.mul_assoc]
      _ = Di * ((R₁ - 1) * (R₁ - 1)) * D := by
            rw [hDDi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hr11, Matrix.mul_zero, Matrix.zero_mul]
  have ho_det : (Di * R₁ * D).det = 1 := by
    have heq : 1 + (Di * R₁ * D - 1) = Di * R₁ * D := add_sub_cancel 1 _
    rw [← heq]
    exact det_one_add_of_sq_eq_zero _ ho11
  have ho_comm : (Di * R₁ * D) * (Di * R₂ * D) = (Di * R₂ * D) * (Di * R₁ * D) := by
    have hr_comm' : R₁ * R₂ = R₂ * R₁ := hr_comm
    calc (Di * R₁ * D) * (Di * R₂ * D)
      _ = Di * R₁ * (D * Di) * R₂ * D := by simp only [Matrix.mul_assoc]
      _ = Di * (R₁ * R₂) * D := by rw [hDDi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Di * (R₂ * R₁) * D := by rw [hr_comm']
      _ = Di * (R₂ * 1 * R₁) * D := by rw [Matrix.mul_one]
      _ = Di * (R₂ * (D * Di) * R₁) * D := by rw [← hDDi]
      _ = (Di * R₂ * D) * (Di * R₁ * D) := by simp only [Matrix.mul_assoc]
  have ho_diag : ∀ k : Fin (2 * n + 1), (Di * R₁ * D) k k = 1 := fun k ↦ by
    have hrk : R₁ k k = 1 := hr_diag two_ne_zero k
    simp [D, Di, orthogGaugeDiag, orthogGaugeDiagInv, Matrix.diagonal_mul, Matrix.mul_diagonal,
      hrk, inv_mul_cancel₀ (cSqrtRat_ne_zero (triEdgeProd_ne_zero hζ _))]
  dsimp only [D, Di, R₁, R₂] at ho12 ho11 ho_det ho_comm ho_diag
  rw [← hconj g₁, ← hconj g₂] at ho12 ho_comm
  rw [← hconj g₁] at ho11 ho_det ho_diag
  exact ⟨ho12, ho11, ho_det, ho_comm, ho_diag⟩

end Papers.arxiv_2606_20473

end
