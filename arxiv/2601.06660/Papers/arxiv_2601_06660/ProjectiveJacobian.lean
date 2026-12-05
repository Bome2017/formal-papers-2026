module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Bedratyuk, "Relative Invariants from
   Moving Frames on an Extended Manifold", arXiv:2601.06660, https://arxiv.org/abs/2601.06660.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06660.Defs
public import Papers.arxiv_2601_06660.ProjectiveFrame
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Projective Invariantized Jacobians, Non-Freeness for `n = 3`, and Integral Invariants

This file formalizes the second half of Section 3.2 (lines 1078–1177), the Euclidean integral
`G`-invariant framework from Section 3.1 (lines 938–977), and Section 3.3 (lines 1179–1213) of
Leonid Bedratyuk, *Relative Invariants from Moving Frames on an Extended Manifold*
(`arXiv:2601.06660`).

## Main declarations

* `invTotalJacobian`: the invariantized total projective Jacobian `J(ρ(x) · x, x)` evaluated on
  `n`-point configurations with `n ≥ 4`.
* `diagProjActFDeriv`: the Fréchet derivative of the diagonal projective map `diagProjActMat g`
  on `Fin n → ℝ × ℝ`.
* `projIdxInv1`, `projIdxInv2`: unified indexed invariants equal to `1` for `i < 4` and to
  `projInvI1`, `projInvI2` for `i ≥ 4`.
* `imageProjIntegrand`, `imageProjIntegrandAbs`: the signed and absolute-value projective
  integral-invariant integrands `ℐ_{α, β}`.
* `singleJacobian_frameMatrix_p1`, `singleJacobian_frameMatrix_p2`,
  `singleJacobian_frameMatrix_p3`, `singleJacobian_frameMatrix_p4`,
  `singleJacobian_frameMatrix_fifth`: explicit invariantized single-point Jacobians.
* `invTotalJacobian_four` and `invTotalJacobian_eq`: explicit formula for the invariantized total
  Jacobian for `n = 4` and repaired general formula for `n ≥ 4`.
* `mixedComb_projActMat`, `invTotalJacobian_projActMat`, `invTotalJacobian_normalize_eq_one`:
  weight-`-1` transformation law of `invTotalJacobian` and idempotent normalization.
* `relInvariant_four_points_eq`, `relInvariant_factors_through_normalized_frame`, and
  `relInvariant_factors_through_projInvCoords`: complete generation of joint relative projective
  invariants of integer weight `w` for `n ≥ 4`.
* `dim_three_points_lt_pgl3`, `nontrivial_stabilizer_three_points`,
  `delta_three_points_weight_one_third`, `delta_inv_three_points_weight_neg_one_third`: dimension
  gap `6 < 8`, explicit nontrivial stabilizer for every non-collinear 3-point triple, and repaired
  weight `+1/3` of `δ₁₂₃` (and `-1/3` of `δ₁₂₃⁻¹`).
* `integral_invariant_of_abs_jacobian_weight`, `integral_invariant_of_pos_jacobian_weight`,
  `integral_invariant_of_weightedRelativeInvariant`: change-of-variables criteria for integral
  invariants.
* `integral_image_projIntegrandAbs_eq` and `integral_image_projIntegrand_eq_of_pos_jacobian`:
  projective invariance of image integral invariants `ℐ_{α, β}`.

## Source correspondence

* `arXiv:2601.06660`, Section 3.1 (lines 938–977): `integral_invariant_of_abs_jacobian_weight`,
  `integral_invariant_of_pos_jacobian_weight`, `integral_invariant_of_weightedRelativeInvariant`.
* `arXiv:2601.06660`, Section 3.2 (lines 1078–1177): `singleJacobian_frameMatrix_*`,
  `invTotalJacobian`, `invTotalJacobian_four`, `invTotalJacobian_eq`, `mixedComb_projActMat`,
  `invTotalJacobian_projActMat`, `relInvariant_four_points_eq`,
  `relInvariant_factors_through_normalized_frame`, `relInvariant_factors_through_projInvCoords`,
  `nontrivial_stabilizer_three_points`, `delta_three_points_weight_one_third`,
  `delta_inv_three_points_weight_neg_one_third`.
* `arXiv:2601.06660`, Section 3.3 (lines 1179–1213): `projIdxInv1`, `projIdxInv2`,
  `imageProjIntegrand`, `imageProjIntegrandAbs`, `integral_image_projIntegrandAbs_eq`,
  `integral_image_projIntegrand_eq_of_pos_jacobian`.

## Formalization Notes

* `\eqref{n>4}` (line 1100): the source writes `(δ₁₂₃ δ₁₂₄ δ₁₃₄ δ₂₃₄)^{2n - 1}` without sign;
  the exact formula is `(-1)^(n - 4) (δ₁₂₃ δ₁₂₄ δ₁₃₄ δ₂₃₄)^(2n - 9)` (`invTotalJacobian_eq`).
* Line 1174: the source states that `δ₁₂₃` has weight `-1/3`; its true weight is `+1/3`, while
  `δ₁₂₃⁻¹` has weight `-1/3` (`delta_three_points_weight_one_third`,
  `delta_inv_three_points_weight_neg_one_third`).
* Lines 950 and 1199–1204: the signed integral invariant without `|·|` can flip sign under
  orientation-reversing projective maps; it holds unconditionally with `|J_inv|`
  (`integral_image_projIntegrandAbs_eq`) and with signed `J_inv` whenever the total Jacobian is
  positive (`integral_image_projIntegrand_eq_of_pos_jacobian`).
-/

public section

namespace Papers.arxiv_2601_06660

open Matrix MeasureTheory
open scoped MatrixGroups

noncomputable section

/-! ### Private Helpers for Inverse Projective Maps and Finite Products -/

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i
  | 0 => h0
  | 1 => h1
  | 2 => h2

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma prod_fin_four (f : Fin 4 → ℝ) :
    (∏ i : Fin 4, f i) = f 0 * f 1 * f 2 * f 3 := by
  rw [Fin.prod_univ_four]

private lemma prod_fin_split {n : ℕ} (hn : 4 ≤ n) (f : Fin n → ℝ) :
    (∏ i : Fin n, f i) =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * f ⟨2, by omega⟩ * f ⟨3, by omega⟩ *
        ∏ k : Fin (n - 4), f ⟨k.val + 4, by omega⟩ := by
  let e : Fin 4 ⊕ Fin (n - 4) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have he : (∏ i : Fin n, f i) =
      (∏ j : Fin 4, f (e (Sum.inl j))) * ∏ k : Fin (n - 4), f (e (Sum.inr k)) := by
    rw [← Fintype.prod_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.prod_sum_type]
  rw [he, Fin.prod_univ_four]
  have h0 : e (Sum.inl 0) = ⟨0, by omega⟩ := Fin.ext rfl
  have h1 : e (Sum.inl 1) = ⟨1, by omega⟩ := Fin.ext rfl
  have h2 : e (Sum.inl 2) = ⟨2, by omega⟩ := Fin.ext rfl
  have h3 : e (Sum.inl 3) = ⟨3, by omega⟩ := Fin.ext rfl
  have hr : ∀ k : Fin (n - 4), e (Sum.inr k) = ⟨k.val + 4, by omega⟩ := by
    intro k
    apply Fin.ext
    simp [e, Nat.add_comm]
  simp only [h0, h1, h2, h3, hr]

private lemma projDenom_inv_projActMat {g : GL (Fin 3) ℝ} {p : ℝ × ℝ}
    (hp : projDenom g.val p ≠ 0) :
    projDenom (g⁻¹).val (projActMat g.val p) ≠ 0 := by
  have hmul := projDenom_mul (g := (g⁻¹).val) (h := g.val) (p := p) hp
  have hinv : (g⁻¹).val * g.val = (1 : Matrix (Fin 3) (Fin 3) ℝ) := Units.inv_mul g
  rw [hinv, projDenom_one] at hmul
  intro h0
  rw [h0, zero_mul] at hmul
  exact one_ne_zero hmul

private lemma projActMat_inv_projActMat {g : GL (Fin 3) ℝ} {p : ℝ × ℝ}
    (hp : projDenom g.val p ≠ 0) :
    projActMat (g⁻¹).val (projActMat g.val p) = p := by
  have hinv_den := projDenom_inv_projActMat hp
  have hmul := projActMat_mul (g := (g⁻¹).val) (h := g.val) (p := p) hp hinv_den
  have hinv : (g⁻¹).val * g.val = (1 : Matrix (Fin 3) (Fin 3) ℝ) := Units.inv_mul g
  rw [← hmul, hinv, projActMat_one]

private lemma gl_val_det_ne_zero (g : GL (Fin 3) ℝ) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero

private lemma frameGL_projDenom_ne_zero_of_lt4 {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩)) :
    projDenom (frameGL hx).val (x ⟨0, by omega⟩) ≠ 0 ∧
    projDenom (frameGL hx).val (x ⟨1, by omega⟩) ≠ 0 ∧
    projDenom (frameGL hx).val (x ⟨2, by omega⟩) ≠ 0 ∧
    projDenom (frameGL hx).val (x ⟨3, by omega⟩) ≠ 0 := by
  rcases (isGeneralPosition4_iff _ _ _ _).mp hx with ⟨h123, h124, h134, h234⟩
  rw [frameGL_val]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [projDenom_frameMatrix_p1]
    exact mul_ne_zero (mul_ne_zero h123 h124) h134
  · rw [projDenom_frameMatrix_p2]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h123 h124) h234)
  · rw [projDenom_frameMatrix_p3]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h123 h134) h234)
  · rw [projDenom_frameMatrix_p4]
    exact mul_ne_zero (mul_ne_zero h124 h134) h234

private lemma frameGL_projDenom_ne_zero {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    ∀ i : Fin n, projDenom (frameGL hx).val (x i) ≠ 0 := by
  have h4 := frameGL_projDenom_ne_zero_of_lt4 hn hx
  intro i
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; exact h4.1
  · by_cases h1 : i.val = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; rw [hi]; exact h4.2.1
    · by_cases h2 : i.val = 2
      · have hi : i = ⟨2, by omega⟩ := Fin.ext h2; rw [hi]; exact h4.2.2.1
      · by_cases h3 : i.val = 3
        · have hi : i = ⟨3, by omega⟩ := Fin.ext h3; rw [hi]; exact h4.2.2.2
        · have h4ge : 4 ≤ i.val := by omega
          let k : Fin (n - 4) := ⟨i.val - 4, by omega⟩
          have hi : i = ⟨k.val + 4, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hi, frameGL_val, projDenom_frameMatrix]
          exact hmix k

/-! ### Section 3.2: Invariantized Single-Point Jacobians (TeX L1085–1092) -/

/-- Invariantized single-point Jacobian at the first frame point `p₁`. -/
theorem singleJacobian_frameMatrix_p1 {p₁ p₂ p₃ p₄ : ℝ × ℝ}
    (hp : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    singleJacobian (frameMatrix p₁ p₂ p₃ p₄) p₁ =
      -(delta p₂ p₃ p₄ ^ 2) / (delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₁ p₃ p₄) := by
  rcases (isGeneralPosition4_iff _ _ _ _).mp hp with ⟨h123, h124, h134, _⟩
  rw [singleJacobian_apply, det_frameMatrix, projDenom_frameMatrix_p1]
  field_simp [h123, h124, h134]

/-- Invariantized single-point Jacobian at the second frame point `p₂`. -/
theorem singleJacobian_frameMatrix_p2 {p₁ p₂ p₃ p₄ : ℝ × ℝ}
    (hp : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    singleJacobian (frameMatrix p₁ p₂ p₃ p₄) p₂ =
      delta p₁ p₃ p₄ ^ 2 / (delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₂ p₃ p₄) := by
  rcases (isGeneralPosition4_iff _ _ _ _).mp hp with ⟨h123, h124, _, h234⟩
  rw [singleJacobian_apply, det_frameMatrix, projDenom_frameMatrix_p2]
  field_simp [h123, h124, h234]

/-- Invariantized single-point Jacobian at the third frame point `p₃`. -/
theorem singleJacobian_frameMatrix_p3 {p₁ p₂ p₃ p₄ : ℝ × ℝ}
    (hp : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    singleJacobian (frameMatrix p₁ p₂ p₃ p₄) p₃ =
      delta p₁ p₂ p₄ ^ 2 / (delta p₁ p₂ p₃ * delta p₂ p₃ p₄ * delta p₁ p₃ p₄) := by
  rcases (isGeneralPosition4_iff _ _ _ _).mp hp with ⟨h123, _, h134, h234⟩
  rw [singleJacobian_apply, det_frameMatrix, projDenom_frameMatrix_p3]
  field_simp [h123, h134, h234]

/-- Invariantized single-point Jacobian at the fourth frame point `p₄`. -/
theorem singleJacobian_frameMatrix_p4 {p₁ p₂ p₃ p₄ : ℝ × ℝ}
    (hp : IsGeneralPosition4 p₁ p₂ p₃ p₄) :
    singleJacobian (frameMatrix p₁ p₂ p₃ p₄) p₄ =
      -(delta p₁ p₂ p₃ ^ 2) / (delta p₁ p₂ p₄ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄) := by
  rcases (isGeneralPosition4_iff _ _ _ _).mp hp with ⟨_, h124, h134, h234⟩
  rw [singleJacobian_apply, det_frameMatrix, projDenom_frameMatrix_p4]
  field_simp [h124, h134, h234]

/-- Invariantized single-point Jacobian at any fifth point `q`. -/
theorem singleJacobian_frameMatrix_fifth (p₁ p₂ p₃ p₄ q : ℝ × ℝ) :
    singleJacobian (frameMatrix p₁ p₂ p₃ p₄) q =
      -((delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄) ^ 2) /
        mixedComb p₁ p₂ p₃ p₄ q ^ 3 := by
  rw [singleJacobian_apply, det_frameMatrix, projDenom_frameMatrix]

/-! ### Section 3.2: Invariantized Total Jacobian and Transformation Laws (TeX L1096–1142) -/

/-- The invariantized total projective Jacobian `J(ρ(x) · x, x)` for `n ≥ 4` points. -/
def invTotalJacobian {n : ℕ} (_hn : 4 ≤ n) (x : Fin n → ℝ × ℝ) : ℝ :=
  totalJacobian
    (frameMatrix (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)) x

theorem invTotalJacobian_def {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ℝ × ℝ) :
    invTotalJacobian hn x =
      totalJacobian
        (frameMatrix (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩))
        x := by
  rfl

/-- Exact formula for the invariantized total Jacobian when `n = 4`. -/
theorem invTotalJacobian_four {x : Fin 4 → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x 0) (x 1) (x 2) (x 3)) :
    invTotalJacobian (by omega) x =
      (delta (x 0) (x 1) (x 2) * delta (x 0) (x 1) (x 3) *
        delta (x 0) (x 2) (x 3) * delta (x 1) (x 2) (x 3))⁻¹ := by
  rw [invTotalJacobian_def, totalJacobian_apply, prod_fin_four]
  change singleJacobian (frameMatrix (x 0) (x 1) (x 2) (x 3)) (x 0) *
      singleJacobian (frameMatrix (x 0) (x 1) (x 2) (x 3)) (x 1) *
      singleJacobian (frameMatrix (x 0) (x 1) (x 2) (x 3)) (x 2) *
      singleJacobian (frameMatrix (x 0) (x 1) (x 2) (x 3)) (x 3) = _
  rw [singleJacobian_frameMatrix_p1 hx, singleJacobian_frameMatrix_p2 hx,
    singleJacobian_frameMatrix_p3 hx, singleJacobian_frameMatrix_p4 hx]
  rcases (isGeneralPosition4_iff _ _ _ _).mp hx with ⟨h123, h124, h134, h234⟩
  field_simp [h123, h124, h134, h234]

/-- Exact formula for `invTotalJacobian` when `n ≥ 4`, with sign `(-1)^(n - 4)` and exponent
`2 * n - 9`. -/
theorem invTotalJacobian_eq {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    invTotalJacobian hn x =
      (-1 : ℝ) ^ (n - 4) *
        (delta (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) *
          delta (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨3, by omega⟩) *
          delta (x ⟨0, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) *
          delta (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)) ^ (2 * (n : ℤ) - 9) /
        ∏ k : Fin (n - 4),
          mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
            (x ⟨k.val + 4, by omega⟩) ^ 3 := by
  set p₁ := x ⟨0, by omega⟩
  set p₂ := x ⟨1, by omega⟩
  set p₃ := x ⟨2, by omega⟩
  set p₄ := x ⟨3, by omega⟩
  set D := delta p₁ p₂ p₃ * delta p₁ p₂ p₄ * delta p₁ p₃ p₄ * delta p₂ p₃ p₄
  have hD : D ≠ 0 := by
    rcases (isGeneralPosition4_iff _ _ _ _).mp hx with ⟨h123, h124, h134, h234⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h123 h124) h134) h234
  rw [invTotalJacobian_def, totalJacobian_apply, prod_fin_split hn]
  have h4 : singleJacobian (frameMatrix p₁ p₂ p₃ p₄) p₁ *
      singleJacobian (frameMatrix p₁ p₂ p₃ p₄) p₂ *
      singleJacobian (frameMatrix p₁ p₂ p₃ p₄) p₃ *
      singleJacobian (frameMatrix p₁ p₂ p₃ p₄) p₄ = D⁻¹ := by
    let y : Fin 4 → ℝ × ℝ := ![p₁, p₂, p₃, p₄]
    have hy : IsGeneralPosition4 (y 0) (y 1) (y 2) (y 3) := hx
    have h4y := invTotalJacobian_four hy
    rw [invTotalJacobian_def, totalJacobian_apply, prod_fin_four] at h4y
    exact h4y
  have htail : (∏ k : Fin (n - 4),
      singleJacobian (frameMatrix p₁ p₂ p₃ p₄) (x ⟨k.val + 4, by omega⟩)) =
      ((-1 : ℝ) ^ (n - 4) * D ^ (2 * (n - 4))) /
        ∏ k : Fin (n - 4), mixedComb p₁ p₂ p₃ p₄ (x ⟨k.val + 4, by omega⟩) ^ 3 := by
    have hcongr : (∏ k : Fin (n - 4),
        singleJacobian (frameMatrix p₁ p₂ p₃ p₄) (x ⟨k.val + 4, by omega⟩)) =
        ∏ k : Fin (n - 4), -(D ^ 2) / mixedComb p₁ p₂ p₃ p₄ (x ⟨k.val + 4, by omega⟩) ^ 3 :=
      Finset.prod_congr rfl fun k _ ↦ singleJacobian_frameMatrix_fifth p₁ p₂ p₃ p₄ _
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    congr 1
    rw [show -(D ^ 2) = (-1 : ℝ) * D ^ 2 by ring, mul_pow, ← pow_mul, mul_comm 2 (n - 4)]
  have hmix_prod : (∏ k : Fin (n - 4), mixedComb p₁ p₂ p₃ p₄ (x ⟨k.val + 4, by omega⟩) ^ 3) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 3 (hmix k)
  rw [h4, htail, mul_div_assoc', ← zpow_neg_one D, ← zpow_natCast D (2 * (n - 4)),
    show (-1 : ℝ) ^ (n - 4) * D ^ ((2 * (n - 4) : ℕ) : ℤ) =
      D ^ ((2 * (n - 4) : ℕ) : ℤ) * (-1 : ℝ) ^ (n - 4) by ring,
    ← mul_assoc, ← zpow_add₀ hD]
  have hexp : (-1 : ℤ) + ((2 * (n - 4) : ℕ) : ℤ) = 2 * (n : ℤ) - 9 := by omega
  rw [hexp]
  field_simp [hmix_prod]

/-- Nonvanishing of `invTotalJacobian` on generic configurations where all `mixedComb`
denominators are nonzero. -/
theorem invTotalJacobian_ne_zero {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    invTotalJacobian hn x ≠ 0 := by
  rw [invTotalJacobian_eq hn hx hmix]
  rcases (isGeneralPosition4_iff _ _ _ _).mp hx with ⟨h123, h124, h134, h234⟩
  have hD : delta (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) *
      delta (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨3, by omega⟩) *
      delta (x ⟨0, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) *
      delta (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h123 h124) h134) h234
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hD)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 3 (hmix k)

/-- Transformation law for `mixedComb` under planar projective maps. -/
theorem mixedComb_projActMat (g : Matrix (Fin 3) (Fin 3) ℝ) {p₁ p₂ p₃ p₄ q : ℝ × ℝ}
    (hs1 : projDenom g p₁ ≠ 0) (hs2 : projDenom g p₂ ≠ 0)
    (hs3 : projDenom g p₃ ≠ 0) (hs4 : projDenom g p₄ ≠ 0) (hsq : projDenom g q ≠ 0) :
    mixedComb (projActMat g p₁) (projActMat g p₂) (projActMat g p₃) (projActMat g p₄)
        (projActMat g q) =
      (g.det ^ 3 /
        (projDenom g p₁ ^ 2 * projDenom g p₂ ^ 2 * projDenom g p₃ ^ 2 *
          projDenom g p₄ ^ 2 * projDenom g q)) *
        mixedComb p₁ p₂ p₃ p₄ q := by
  simp only [mixedComb_def,
    delta_projActMat g p₂ p₃ p₄ hs2 hs3 hs4,
    delta_projActMat g p₁ p₂ p₃ hs1 hs2 hs3,
    delta_projActMat g p₁ p₄ q hs1 hs4 hsq,
    delta_projActMat g p₁ p₃ p₄ hs1 hs3 hs4,
    delta_projActMat g p₁ p₂ p₄ hs1 hs2 hs4,
    delta_projActMat g p₂ p₃ q hs2 hs3 hsq]
  field_simp [hs1, hs2, hs3, hs4, hsq]

private lemma totalJacobian_ne_zero {n : ℕ} {g : GL (Fin 3) ℝ} {x : Fin n → ℝ × ℝ}
    (hden : ∀ i : Fin n, projDenom g.val (x i) ≠ 0) :
    totalJacobian g.val x ≠ 0 := by
  rw [totalJacobian_apply]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [singleJacobian_apply]
  exact div_ne_zero (gl_val_det_ne_zero g) (pow_ne_zero 3 (hden i))

private lemma totalJacobianPGL_inv_projActPGL {n : ℕ} (g : GL (Fin 3) ℝ) (x : Fin n → ℝ × ℝ)
    (hden : ∀ i : Fin n, projDenom g.val (x i) ≠ 0) :
    totalJacobianPGL (ProjGenLinGroup.mk g)⁻¹ (diagProjActPGL (ProjGenLinGroup.mk g) x) =
      (totalJacobian g.val x)⁻¹ := by
  have h1 : totalJacobianPGL ((ProjGenLinGroup.mk g)⁻¹ * ProjGenLinGroup.mk g) x = 1 := by
    rw [inv_mul_cancel]
    change totalJacobianPGL (ProjGenLinGroup.mk 1) x = 1
    rw [totalJacobianPGL_mk, Units.val_one, totalJacobian_one]
  have hinv_den : ∀ i : Fin n,
      projDenomNeZeroPGL (ProjGenLinGroup.mk g)⁻¹
        (projActPGL (ProjGenLinGroup.mk g) (x i)) := by
    intro i
    rw [← map_inv, projDenomNeZeroPGL_mk, projActPGL_mk]
    exact projDenom_inv_projActMat (hden i)
  have hmul := totalJacobianPGL_mul
    (g := (ProjGenLinGroup.mk g)⁻¹) (h := ProjGenLinGroup.mk g) (x := x)
    (fun i ↦ (projDenomNeZeroPGL_mk g (x i)).mpr (hden i)) hinv_den
  rw [h1, totalJacobianPGL_mk] at hmul
  exact eq_inv_of_mul_eq_one_left hmul.symm

/-- `invTotalJacobian` transforms as a relative invariant of weight `-1` with respect to
`totalJacobian`. -/
theorem invTotalJacobian_projActMat {n : ℕ} (hn : 4 ≤ n) (g : GL (Fin 3) ℝ)
    {x : Fin n → ℝ × ℝ} (hden : ∀ i : Fin n, projDenom g.val (x i) ≠ 0)
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    invTotalJacobian hn (diagProjActMat g.val x) =
      (totalJacobian g.val x)⁻¹ * invTotalJacobian hn x := by
  obtain ⟨hgp, hframe⟩ := framePGL_right_equivariant hx g
    (hden ⟨0, by omega⟩) (hden ⟨1, by omega⟩) (hden ⟨2, by omega⟩) (hden ⟨3, by omega⟩)
  have hFden : ∀ i : Fin n, projDenomNeZeroPGL (framePGL hx)
      (projActPGL (ProjGenLinGroup.mk g)⁻¹
        (diagProjActPGL (ProjGenLinGroup.mk g) x i)) := by
    intro i
    rw [diagProjActPGL_apply, ← map_inv, projActPGL_mk, projActPGL_mk,
      projActMat_inv_projActMat (hden i), framePGL_def, projDenomNeZeroPGL_mk]
    exact frameGL_projDenom_ne_zero hn hx hmix i
  have hinv_den : ∀ i : Fin n, projDenomNeZeroPGL (ProjGenLinGroup.mk g)⁻¹
      (diagProjActPGL (ProjGenLinGroup.mk g) x i) := by
    intro i
    rw [diagProjActPGL_apply, ← map_inv, projDenomNeZeroPGL_mk, projActPGL_mk]
    exact projDenom_inv_projActMat (hden i)
  have hmul := totalJacobianPGL_mul (g := framePGL hx) (h := (ProjGenLinGroup.mk g)⁻¹)
    (x := diagProjActPGL (ProjGenLinGroup.mk g) x) hinv_den hFden
  have hback : diagProjActPGL (ProjGenLinGroup.mk g)⁻¹
      (diagProjActPGL (ProjGenLinGroup.mk g) x) = x := by
    funext i
    rw [diagProjActPGL_apply, diagProjActPGL_apply, ← map_inv, projActPGL_mk, projActPGL_mk]
    exact projActMat_inv_projActMat (hden i)
  have hinvJ : totalJacobianPGL (ProjGenLinGroup.mk g)⁻¹
      (diagProjActPGL (ProjGenLinGroup.mk g) x) = (totalJacobian g.val x)⁻¹ := by
    simpa only [diagProjActPGL_apply] using totalJacobianPGL_inv_projActPGL g x hden
  rw [← hframe, hback, hinvJ] at hmul
  rw [invTotalJacobian_def, diagProjActMat_apply, diagProjActMat_apply, diagProjActMat_apply,
    diagProjActMat_apply, ← frameGL_val hgp, ← totalJacobianPGL_mk, ← framePGL_def hgp,
    ← diagProjActPGL_mk g x, hmul, mul_comm]
  congr 1
  rw [framePGL_def, totalJacobianPGL_mk, frameGL_val, invTotalJacobian_def]

/-- On the canonical cross-section points `K_4`, `frameMatrix` reduces to `-1`. -/
theorem frameMatrix_crossSection4 :
    frameMatrix (0, -1) (1, 1) (1, 0) (0, 0) = (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  revert i j
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_
  · rw [frameMatrix_apply_00, delta_eq, delta_eq, Matrix.smul_apply, Matrix.one_apply]
    norm_num
  · rw [frameMatrix_apply_01, delta_eq, delta_eq, Matrix.smul_apply, Matrix.one_apply]
    norm_num
  · rw [frameMatrix_apply_02, delta_eq, delta_eq, det2_apply, Matrix.smul_apply, Matrix.one_apply]
    norm_num
  · rw [frameMatrix_apply_10, delta_eq, delta_eq, Matrix.smul_apply, Matrix.one_apply]
    norm_num
  · rw [frameMatrix_apply_11, delta_eq, delta_eq, Matrix.smul_apply, Matrix.one_apply]
    norm_num
  · rw [frameMatrix_apply_12, delta_eq, delta_eq, det2_apply, Matrix.smul_apply, Matrix.one_apply]
    norm_num
  · rw [frameMatrix_apply_20, delta_eq, delta_eq, delta_eq, delta_eq, Matrix.smul_apply,
      Matrix.one_apply]
    norm_num
  · rw [frameMatrix_apply_21, delta_eq, delta_eq, delta_eq, delta_eq, Matrix.smul_apply,
      Matrix.one_apply]
    norm_num
  · rw [frameMatrix_apply_22, frameDelta_def, delta_eq, delta_eq, delta_eq, delta_eq,
      det2_apply, det2_apply, Matrix.smul_apply, Matrix.one_apply]
    norm_num

/-- On `crossSection4`, the invariantized total Jacobian equals `1`. -/
theorem invTotalJacobian_crossSection4 :
    invTotalJacobian (by omega) crossSection4 = 1 := by
  rw [invTotalJacobian_def]
  change totalJacobian
      (frameMatrix (crossSection4 0) (crossSection4 1) (crossSection4 2) (crossSection4 3))
      crossSection4 = 1
  rw [crossSection4_0, crossSection4_1, crossSection4_2, crossSection4_3,
    frameMatrix_crossSection4, totalJacobian_smul (by norm_num : (-1 : ℝ) ≠ 0), totalJacobian_one]

/-- Repeated invariantization under the moving frame normalizes `invTotalJacobian` to `1`. -/
theorem invTotalJacobian_normalize_eq_one {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    invTotalJacobian hn
      (diagProjActMat
        (frameMatrix (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩))
        x) = 1 := by
  have hden := frameGL_projDenom_ne_zero hn hx hmix
  have hne := invTotalJacobian_ne_zero hn hx hmix
  have hact := invTotalJacobian_projActMat hn (frameGL hx) hden hx hmix
  rw [frameGL_val] at hact
  change invTotalJacobian hn
      (diagProjActMat
        (frameMatrix (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩))
        x) =
      (invTotalJacobian hn x)⁻¹ * invTotalJacobian hn x at hact
  rw [hact, inv_mul_cancel₀ hne]

/-! ### Section 3.2: Generation of Joint Relative Projective Invariants (TeX L1145–1158) -/

/-- For `n = 4`, any relative invariant of integer weight `w` with respect to `totalJacobian` is
uniquely determined on general-position configurations by `invTotalJacobian ^ (-w)` and its value
on `crossSection4`. -/
theorem relInvariant_four_points_eq (F : (Fin 4 → ℝ × ℝ) → ℝ) (w : ℤ)
    (hF : ∀ (g : GL (Fin 3) ℝ) (x : Fin 4 → ℝ × ℝ),
      (∀ i : Fin 4, projDenom g.val (x i) ≠ 0) →
      F (diagProjActMat g.val x) = (totalJacobian g.val x) ^ w * F x)
    {x : Fin 4 → ℝ × ℝ} (hx : IsGeneralPosition4 (x 0) (x 1) (x 2) (x 3)) :
    F x = (invTotalJacobian (by omega) x) ^ (-w) * F crossSection4 := by
  have hden : ∀ i : Fin 4, projDenom (frameGL hx).val (x i) ≠ 0 := by
    have h4 := frameGL_projDenom_ne_zero_of_lt4 (by omega : 4 ≤ 4) hx
    exact forall_fin4 h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
  have hact : diagProjActMat (frameGL hx).val x = crossSection4 := by
    funext i
    revert i
    refine forall_fin4 ?_ ?_ ?_ ?_
    · rw [diagProjActMat_apply, frameGL_val, crossSection4_0]; exact frameMatrix_mul_vec_p1 hx
    · rw [diagProjActMat_apply, frameGL_val, crossSection4_1]; exact frameMatrix_mul_vec_p2 hx
    · rw [diagProjActMat_apply, frameGL_val, crossSection4_2]; exact frameMatrix_mul_vec_p3 hx
    · rw [diagProjActMat_apply, frameGL_val, crossSection4_3]
      exact frameMatrix_mul_vec_p4 hx
  have hinv_ne : invTotalJacobian (by omega) x ≠ 0 := by
    rw [invTotalJacobian_four hx]
    rcases (isGeneralPosition4_iff _ _ _ _).mp hx with ⟨h123, h124, h134, h234⟩
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h123 h124) h134) h234)
  have hrel := hF (frameGL hx) x hden
  rw [hact, frameGL_val] at hrel
  change F crossSection4 = invTotalJacobian (by omega) x ^ w * F x at hrel
  calc
    F x = (invTotalJacobian (by omega) x ^ (-w) * invTotalJacobian (by omega) x ^ w) * F x := by
      rw [← zpow_add₀ hinv_ne, neg_add_cancel, zpow_zero, one_mul]
    _ = invTotalJacobian (by omega) x ^ (-w) * (invTotalJacobian (by omega) x ^ w * F x) := by
      ring
    _ = invTotalJacobian (by omega) x ^ (-w) * F crossSection4 := by rw [← hrel]

/-- Raising `invTotalJacobian` to `-w` produces a relative invariant of weight `w`. -/
theorem invTotalJacobian_zpow_neg_projActMat {n : ℕ} (hn : 4 ≤ n) (w : ℤ)
    (g : GL (Fin 3) ℝ) {x : Fin n → ℝ × ℝ}
    (hden : ∀ i : Fin n, projDenom g.val (x i) ≠ 0)
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    invTotalJacobian hn (diagProjActMat g.val x) ^ (-w) =
      totalJacobian g.val x ^ w * invTotalJacobian hn x ^ (-w) := by
  rw [invTotalJacobian_projActMat hn g hden hx hmix, mul_zpow, _root_.inv_zpow, ← _root_.zpow_neg,
    neg_neg]

/-- For `n ≥ 4`, any weight-`w` relative projective invariant `F` factors through the normalized
frame configuration `diagProjActMat (frameGL hx).val x` with `invTotalJacobian hn x ^ (-w)`. -/
theorem relInvariant_factors_through_normalized_frame {n : ℕ} (hn : 4 ≤ n)
    (F : (Fin n → ℝ × ℝ) → ℝ) (w : ℤ)
    (hF : ∀ (g : GL (Fin 3) ℝ) (x : Fin n → ℝ × ℝ),
      (∀ i : Fin n, projDenom g.val (x i) ≠ 0) →
      F (diagProjActMat g.val x) = (totalJacobian g.val x) ^ w * F x)
    {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    F x = invTotalJacobian hn x ^ (-w) * F (diagProjActMat (frameGL hx).val x) := by
  have hden := frameGL_projDenom_ne_zero hn hx hmix
  have hinv_ne := invTotalJacobian_ne_zero hn hx hmix
  have hrel := hF (frameGL hx) x hden
  have hJ : totalJacobian (frameGL hx).val x = invTotalJacobian hn x := by
    rw [frameGL_val, invTotalJacobian_def]
  rw [hJ] at hrel
  calc
    F x = (invTotalJacobian hn x ^ (-w) * invTotalJacobian hn x ^ w) * F x := by
      rw [← zpow_add₀ hinv_ne, neg_add_cancel, zpow_zero, one_mul]
    _ = invTotalJacobian hn x ^ (-w) * (invTotalJacobian hn x ^ w * F x) := by ring
    _ = invTotalJacobian hn x ^ (-w) * F (diagProjActMat (frameGL hx).val x) := by rw [← hrel]

/-- For `n ≥ 4`, any weight-`w` relative projective invariant `F` factors explicitly through
`invTotalJacobian hn x ^ (-w)` and the `2(n - 4)` fundamental invariants `(projInvI1, projInvI2)`
on generic configurations. -/
theorem relInvariant_factors_through_projInvCoords {n : ℕ} (hn : 4 ≤ n)
    (F : (Fin n → ℝ × ℝ) → ℝ) (w : ℤ)
    (hF : ∀ (g : GL (Fin 3) ℝ) (x : Fin n → ℝ × ℝ),
      (∀ i : Fin n, projDenom g.val (x i) ≠ 0) →
      F (diagProjActMat g.val x) = (totalJacobian g.val x) ^ w * F x)
    {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (h14 : ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (h34 : ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    F x = invTotalJacobian hn x ^ (-w) *
      F (fun i : Fin n ↦
        if i.val = 0 then (0, -1)
        else if i.val = 1 then (1, 1)
        else if i.val = 2 then (1, 0)
        else if i.val = 3 then (0, 0)
        else
          let p₁ := x ⟨0, by omega⟩
          let p₂ := x ⟨1, by omega⟩
          let p₃ := x ⟨2, by omega⟩
          let p₄ := x ⟨3, by omega⟩
          ((1 + projInvI1 p₁ p₂ p₃ p₄ (x i))⁻¹,
            -((1 + projInvI1 p₁ p₂ p₃ p₄ (x i)) * projInvI2 p₁ p₂ p₃ p₄ (x i))⁻¹)) := by
  have hbase := relInvariant_factors_through_normalized_frame hn F w hF hx hmix
  rcases (isGeneralPosition4_iff _ _ _ _).mp hx with ⟨h123, h124, _, h234⟩
  have hact : diagProjActMat (frameGL hx).val x = fun i : Fin n ↦
      if i.val = 0 then (0, -1)
      else if i.val = 1 then (1, 1)
      else if i.val = 2 then (1, 0)
      else if i.val = 3 then (0, 0)
      else
        let p₁ := x ⟨0, by omega⟩
        let p₂ := x ⟨1, by omega⟩
        let p₃ := x ⟨2, by omega⟩
        let p₄ := x ⟨3, by omega⟩
        ((1 + projInvI1 p₁ p₂ p₃ p₄ (x i))⁻¹,
          -((1 + projInvI1 p₁ p₂ p₃ p₄ (x i)) * projInvI2 p₁ p₂ p₃ p₄ (x i))⁻¹) := by
    funext i
    rw [diagProjActMat_apply, frameGL_val]
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      simp only [h0, ↓reduceIte]
      rw [hi]
      exact frameMatrix_mul_vec_p1 hx
    · by_cases h1 : i.val = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
        simp only [h1, ↓reduceIte]
        rw [hi]
        exact frameMatrix_mul_vec_p2 hx
      · by_cases h2 : i.val = 2
        · have hi : i = ⟨2, by omega⟩ := Fin.ext h2
          simp only [h2, ↓reduceIte]
          rw [hi]
          exact frameMatrix_mul_vec_p3 hx
        · by_cases h3 : i.val = 3
          · have hi : i = ⟨3, by omega⟩ := Fin.ext h3
            simp only [h3, ↓reduceIte]
            rw [hi]
            exact frameMatrix_mul_vec_p4 hx
          · have h4 : 4 ≤ i.val := by omega
            let k : Fin (n - 4) := ⟨i.val - 4, by omega⟩
            have hi : x i = x ⟨k.val + 4, by omega⟩ :=
              congrArg x (Fin.ext (by dsimp [k]; omega))
            simp only [h0, h1, h2, h3, ↓reduceIte]
            ext
            · exact frameMatrix_projAct_fst_eq_inv h123 h234 (hi ▸ h14 k) (hi ▸ hmix k)
            · exact frameMatrix_projAct_snd_eq_inv h123 h124 h234 (hi ▸ h14 k) (hi ▸ h34 k)
                (hi ▸ hmix k)
  rwa [hact] at hbase

/-- For `n ≥ 4`, any weight-`w` relative projective invariant `F` factors explicitly through
`invTotalJacobian hn x ^ (-w)` and `normalizedFromInvariants` applied to the `2(n - 4)`
fundamental invariants `(projInvI1, projInvI2)` on generic configurations. -/
theorem relInvariant_factors_through_projInvs {n : ℕ} (hn : 4 ≤ n)
    (F : (Fin n → ℝ × ℝ) → ℝ) (w : ℤ)
    (hF : ∀ (g : GL (Fin 3) ℝ) (x : Fin n → ℝ × ℝ),
      (∀ i : Fin n, projDenom g.val (x i) ≠ 0) →
      F (diagProjActMat g.val x) = (totalJacobian g.val x) ^ w * F x)
    {x : Fin n → ℝ × ℝ}
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (h14 : ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (h34 : ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    F x = invTotalJacobian hn x ^ (-w) *
      F (normalizedFromInvariants fun k : Fin (n - 4) ↦
        (projInvI1 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
            (x ⟨k.val + 4, by omega⟩),
          projInvI2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
            (x ⟨k.val + 4, by omega⟩))) := by
  have hbase := relInvariant_factors_through_normalized_frame hn F w hF hx hmix
  rwa [diagProjActMat_frameGL_eq_normalizedFromInvariants hn hx h14 h34 hmix] at hbase

/-! ### Section 3.2: `n = 3` Non-Freeness and Weight `+1/3` of `δ₁₂₃` (TeX L1159–1177) -/

private lemma finrank_fin_three_prod : Module.finrank ℝ (Fin 3 → ℝ × ℝ) = 6 := by
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, h2]
  rfl

private lemma finrank_gl3_sub_one : Module.finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ) - 1 = 8 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

/-- For `n = 3`, `dim (ℝ²)³ = 6 < 8 = dim PGL(3, ℝ)`. -/
theorem dim_three_points_lt_pgl3 :
    Module.finrank ℝ (Fin 3 → ℝ × ℝ) < Module.finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ) - 1 := by
  rw [finrank_fin_three_prod, finrank_gl3_sub_one]
  norm_num

/-- Non-freeness of the `PGL(3, ℝ)` action for `n = 3`: every non-collinear triple of planar
points has a nontrivial stabilizer element in `PGL(3, ℝ)`. -/
theorem nontrivial_stabilizer_three_points (x : Fin 3 → ℝ × ℝ)
    (hx : delta (x 0) (x 1) (x 2) ≠ 0) :
    ∃ g : PGL(Fin 3, ℝ), g ≠ 1 ∧
      (∀ i : Fin 3, projDenomNeZeroPGL g (x i)) ∧ diagProjActPGL g x = x := by
  set p₀ := x 0
  set p₁ := x 1
  set p₂ := x 2
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => p₁.1 - p₀.1
      | 0, 1 => p₂.1 - p₀.1
      | 0, 2 => p₀.1
      | 1, 0 => p₁.2 - p₀.2
      | 1, 1 => p₂.2 - p₀.2
      | 1, 2 => p₀.2
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1
  have hAdet : A.det ≠ 0 := by
    have hdet : A.det = delta p₀ p₁ p₂ := by
      rw [Matrix.det_fin_three, delta_eq]
      dsimp only [A, Matrix.of_apply]
      ring
    rw [hdet]
    exact hx
  let D₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 1, 1 => 3
      | 2, 0 => 1
      | 2, 1 => 2
      | 2, 2 => 1
      | _, _ => 0
  have hDdet : D₀.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    dsimp only [D₀, Matrix.of_apply]
    norm_num
  let AGL : GL (Fin 3) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero A hAdet
  let D₀GL : GL (Fin 3) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero D₀ hDdet
  let GGL : GL (Fin 3) ℝ := AGL * D₀GL * AGL⁻¹
  have hA_val : AGL.val = A := rfl
  have hD0_val : D₀GL.val = D₀ := rfl
  have hAden : ∀ q : ℝ × ℝ, projDenom AGL.val q = 1 := by
    intro q
    rw [projDenom_apply, hA_val]
    dsimp only [A, Matrix.of_apply]
    ring
  have hAinv_den : ∀ q : ℝ × ℝ, projDenom (AGL⁻¹).val q = 1 := by
    intro q
    have hmul : (AGL.val * (AGL⁻¹).val) 2 0 * q.1 + (AGL.val * (AGL⁻¹).val) 2 1 * q.2 +
        (AGL.val * (AGL⁻¹).val) 2 2 = 1 := by
      change ((AGL * AGL⁻¹ : GL (Fin 3) ℝ).val 2 0) * q.1 +
          ((AGL * AGL⁻¹ : GL (Fin 3) ℝ).val 2 1) * q.2 +
          ((AGL * AGL⁻¹ : GL (Fin 3) ℝ).val 2 2) = 1
      rw [mul_inv_cancel, Units.val_one]
      simp
    have heq : (AGL.val * (AGL⁻¹).val) 2 0 * q.1 + (AGL.val * (AGL⁻¹).val) 2 1 * q.2 +
        (AGL.val * (AGL⁻¹).val) 2 2 = projDenom (AGL⁻¹).val q := by
      rw [projDenom_apply]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, hA_val]
      dsimp only [A, Matrix.of_apply]
      ring
    linarith
  have hAe0 : projActMat AGL.val (0, 0) = p₀ := by
    ext <;> simp [projActMat_fst, projActMat_snd, hA_val, A]
  have hAe1 : projActMat AGL.val (1, 0) = p₁ := by
    ext <;> simp [projActMat_fst, projActMat_snd, hA_val, A]
  have hAe2 : projActMat AGL.val (0, 1) = p₂ := by
    ext <;> simp [projActMat_fst, projActMat_snd, hA_val, A]
  have hAinv0 : projActMat (AGL⁻¹).val p₀ = (0, 0) := by
    rw [← hAe0, ← projActMat_mul (by rw [hAden]; exact one_ne_zero)
      (by rw [hAinv_den]; exact one_ne_zero), Units.inv_mul, projActMat_one]
  have hAinv1 : projActMat (AGL⁻¹).val p₁ = (1, 0) := by
    rw [← hAe1, ← projActMat_mul (by rw [hAden]; exact one_ne_zero)
      (by rw [hAinv_den]; exact one_ne_zero), Units.inv_mul, projActMat_one]
  have hAinv2 : projActMat (AGL⁻¹).val p₂ = (0, 1) := by
    rw [← hAe2, ← projActMat_mul (by rw [hAden]; exact one_ne_zero)
      (by rw [hAinv_den]; exact one_ne_zero), Units.inv_mul, projActMat_one]
  have hD0_den0 : projDenom D₀GL.val (0, 0) = 1 := by
    rw [projDenom_apply, hD0_val]; dsimp only [D₀, Matrix.of_apply]; norm_num
  have hD0_den1 : projDenom D₀GL.val (1, 0) = 2 := by
    rw [projDenom_apply, hD0_val]; dsimp only [D₀, Matrix.of_apply]; norm_num
  have hD0_den2 : projDenom D₀GL.val (0, 1) = 3 := by
    rw [projDenom_apply, hD0_val]; dsimp only [D₀, Matrix.of_apply]; norm_num
  have hD0_act0 : projActMat D₀GL.val (0, 0) = (0, 0) := by
    ext <;> simp [projActMat_fst, projActMat_snd, hD0_val, D₀]
  have hD0_act1 : projActMat D₀GL.val (1, 0) = (1, 0) := by
    ext <;> simp [projActMat_fst, projActMat_snd, hD0_val, D₀]; norm_num
  have hD0_act2 : projActMat D₀GL.val (0, 1) = (0, 1) := by
    ext <;> simp [projActMat_fst, projActMat_snd, hD0_val, D₀]; norm_num
  have hDA_den : ∀ i : Fin 3, projDenom (D₀GL.val * (AGL⁻¹).val) (x i) ≠ 0 := by
    intro i
    rw [projDenom_mul (by rw [hAinv_den]; exact one_ne_zero)]
    fin_cases i
    · change projDenom D₀GL.val (projActMat (AGL⁻¹).val p₀) * projDenom (AGL⁻¹).val p₀ ≠ 0
      rw [hAinv0, hD0_den0, hAinv_den]; norm_num
    · change projDenom D₀GL.val (projActMat (AGL⁻¹).val p₁) * projDenom (AGL⁻¹).val p₁ ≠ 0
      rw [hAinv1, hD0_den1, hAinv_den]; norm_num
    · change projDenom D₀GL.val (projActMat (AGL⁻¹).val p₂) * projDenom (AGL⁻¹).val p₂ ≠ 0
      rw [hAinv2, hD0_den2, hAinv_den]; norm_num
  refine ⟨ProjGenLinGroup.mk GGL, ?_, ?_, ?_⟩
  · intro hg
    have hconj : ProjGenLinGroup.mk AGL * ProjGenLinGroup.mk D₀GL *
        (ProjGenLinGroup.mk AGL)⁻¹ = 1 := by
      simpa only [GGL, map_mul, map_inv] using hg
    have hD1 : ProjGenLinGroup.mk D₀GL = (1 : PGL(Fin 3, ℝ)) := by
      calc
        ProjGenLinGroup.mk D₀GL
          = (ProjGenLinGroup.mk AGL)⁻¹ *
              (ProjGenLinGroup.mk AGL * ProjGenLinGroup.mk D₀GL *
                (ProjGenLinGroup.mk AGL)⁻¹) * ProjGenLinGroup.mk AGL := by group
        _ = 1 := by rw [hconj, mul_one, inv_mul_cancel]
    change ProjGenLinGroup.mk D₀GL = ProjGenLinGroup.mk 1 at hD1
    obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hD1
    have hval := congrArg Units.val hu
    rw [Units.val_one, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply] at hval
    have h00 := congrFun (congrFun hval 0) 0
    have h11 := congrFun (congrFun hval 1) 1
    rw [Matrix.mul_diagonal, hD0_val] at h00 h11
    simp only [Matrix.one_apply_eq, D₀, Matrix.of_apply] at h00 h11
    linarith
  · intro i
    rw [projDenomNeZeroPGL_mk]
    change projDenom (AGL.val * D₀GL.val * (AGL⁻¹).val) (x i) ≠ 0
    rw [Matrix.mul_assoc, projDenom_mul (hDA_den i), hAden]
    exact mul_ne_zero one_ne_zero (hDA_den i)
  · funext i
    rw [diagProjActPGL_apply, projActPGL_mk]
    change projActMat (AGL.val * D₀GL.val * (AGL⁻¹).val) (x i) = x i
    rw [Matrix.mul_assoc, projActMat_mul (hDA_den i) (by rw [hAden]; exact one_ne_zero)]
    fin_cases i
    · change projActMat AGL.val (projActMat (D₀GL.val * (AGL⁻¹).val) p₀) = p₀
      rw [projActMat_mul (by rw [hAinv_den]; exact one_ne_zero)
          (by rw [hAinv0, hD0_den0]; exact one_ne_zero),
        hAinv0, hD0_act0, hAe0]
    · change projActMat AGL.val (projActMat (D₀GL.val * (AGL⁻¹).val) p₁) = p₁
      rw [projActMat_mul (by rw [hAinv_den]; exact one_ne_zero)
          (by rw [hAinv1, hD0_den1]; norm_num),
        hAinv1, hD0_act1, hAe1]
    · change projActMat AGL.val (projActMat (D₀GL.val * (AGL⁻¹).val) p₂) = p₂
      rw [projActMat_mul (by rw [hAinv_den]; exact one_ne_zero)
          (by rw [hAinv2, hD0_den2]; norm_num),
        hAinv2, hD0_act2, hAe2]

/-- Repaired algebraic rational weight `+1/3` of `δ₁₂₃` for `n = 3`:
`δ(g · x₀, g · x₁, g · x₂) ^ 3 = J(g, x) ^ 1 * δ(x₀, x₁, x₂) ^ 3`. -/
theorem delta_three_points_weight_one_third (g : Matrix (Fin 3) (Fin 3) ℝ)
    {x : Fin 3 → ℝ × ℝ} (hden : ∀ i : Fin 3, projDenom g (x i) ≠ 0) :
    delta (projActMat g (x 0)) (projActMat g (x 1)) (projActMat g (x 2)) ^ 3 =
      totalJacobian g x ^ (1 : ℤ) * delta (x 0) (x 1) (x 2) ^ 3 := by
  rw [delta_projActMat g (x 0) (x 1) (x 2) (hden 0) (hden 1) (hden 2),
    totalJacobian_apply, Fin.prod_univ_three, singleJacobian_apply, singleJacobian_apply,
    singleJacobian_apply, zpow_one, mul_pow]
  have hs0 := hden 0
  have hs1 := hden 1
  have hs2 := hden 2
  field_simp [hs0, hs1, hs2]

/-- Algebraic rational weight `-1/3` of the reciprocal `δ₁₂₃⁻¹` for `n = 3`. -/
theorem delta_inv_three_points_weight_neg_one_third (g : Matrix (Fin 3) (Fin 3) ℝ)
    (hgdet : g.det ≠ 0) {x : Fin 3 → ℝ × ℝ} (hden : ∀ i : Fin 3, projDenom g (x i) ≠ 0)
    (hδ : delta (x 0) (x 1) (x 2) ≠ 0) :
    (delta (projActMat g (x 0)) (projActMat g (x 1)) (projActMat g (x 2)))⁻¹ ^ 3 =
      totalJacobian g x ^ (-1 : ℤ) * (delta (x 0) (x 1) (x 2))⁻¹ ^ 3 := by
  have h3 := delta_three_points_weight_one_third g hden
  rw [zpow_one] at h3
  have hJ : totalJacobian g x ≠ 0 := by
    rw [totalJacobian_apply, Fin.prod_univ_three]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
      · rw [singleJacobian_apply]
        exact div_ne_zero hgdet (pow_ne_zero 3 (hden _))
  have hδ3 : delta (x 0) (x 1) (x 2) ^ 3 ≠ 0 := pow_ne_zero 3 hδ
  have hact3 : delta (projActMat g (x 0)) (projActMat g (x 1)) (projActMat g (x 2)) ^ 3 ≠ 0 := by
    rw [h3]
    exact mul_ne_zero hJ hδ3
  rw [inv_pow, inv_pow, _root_.zpow_neg_one]
  field_simp [hact3, hJ, hδ3]
  rw [h3, div_self (mul_ne_zero hJ hδ3)]

/-- Positive real-power formulation of weight `+1/3` for `δ₁₂₃` under orientation- and
denominator-preserving projective transformations. -/
theorem delta_three_points_rpow_one_third (g : Matrix (Fin 3) (Fin 3) ℝ)
    {x : Fin 3 → ℝ × ℝ} (hg : 0 < g.det) (hden : ∀ i : Fin 3, 0 < projDenom g (x i)) :
    delta (projActMat g (x 0)) (projActMat g (x 1)) (projActMat g (x 2)) =
      totalJacobian g x ^ ((1 : ℝ) / 3) * delta (x 0) (x 1) (x 2) := by
  have h0 := hden 0
  have h1 := hden 1
  have h2 := hden 2
  have hJ : 0 ≤ totalJacobian g x := by
    rw [totalJacobian_apply, Fin.prod_univ_three]
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;>
      · rw [singleJacobian_apply]
        exact div_nonneg hg.le (pow_nonneg (hden _).le 3)
  have hrpow : totalJacobian g x ^ ((1 : ℝ) / 3) =
      g.det / (projDenom g (x 0) * projDenom g (x 1) * projDenom g (x 2)) := by
    have hpow3 : (totalJacobian g x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
        (g.det / (projDenom g (x 0) * projDenom g (x 1) * projDenom g (x 2))) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ,
        show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
        totalJacobian_apply, Fin.prod_univ_three, singleJacobian_apply, singleJacobian_apply,
        singleJacobian_apply]
      field_simp [h0.ne', h1.ne', h2.ne']
    exact (pow_left_inj₀ (Real.rpow_nonneg hJ _)
      (div_nonneg hg.le (mul_nonneg (mul_nonneg h0.le h1.le) h2.le))
      (by norm_num : (3 : ℕ) ≠ 0)).mp hpow3
  rw [delta_projActMat g (x 0) (x 1) (x 2) h0.ne' h1.ne' h2.ne', hrpow]

/-! ### Section 3.1 & 3.3: Euclidean Integral `G`-Invariants (TeX L938–977) -/

/-- Change-of-variables criterion for integral `G`-invariants with absolute-value Jacobian weight:
if `F (Φ x) * |(Φ' x).toLinearMap.det| = F x` on `s`, then `∫ y in Φ '' s, F y ∂volume`
equals `∫ x in s, F x ∂volume`. -/
theorem integral_invariant_of_abs_jacobian_weight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {s : Set E} (hs : MeasurableSet s)
    {Φ : E → E} {Φ' : E → E →L[ℝ] E}
    (hΦ' : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x)
    (hΦinj : Set.InjOn Φ s)
    {F : E → ℝ}
    (hF : ∀ x ∈ s, F (Φ x) * |(Φ' x).toLinearMap.det| = F x) :
    ∫ y in Φ '' s, F y ∂volume = ∫ x in s, F x ∂volume := by
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs hΦ' hΦinj F]
  refine MeasureTheory.setIntegral_congr_fun hs fun x hx ↦ ?_
  simpa [smul_eq_mul, mul_comm] using hF x hx

/-- Signed change-of-variables criterion for integral `G`-invariants when the Jacobian determinant
is nonnegative on `s`: if `F (Φ x) * (Φ' x).toLinearMap.det = F x` on `s`, then
`∫ y in Φ '' s, F y ∂volume = ∫ x in s, F x ∂volume`. -/
theorem integral_invariant_of_pos_jacobian_weight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {s : Set E} (hs : MeasurableSet s)
    {Φ : E → E} {Φ' : E → E →L[ℝ] E}
    (hΦ' : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x)
    (hΦinj : Set.InjOn Φ s)
    (hdet : ∀ x ∈ s, 0 ≤ (Φ' x).toLinearMap.det)
    {F : E → ℝ}
    (hF : ∀ x ∈ s, F (Φ x) * (Φ' x).toLinearMap.det = F x) :
    ∫ y in Φ '' s, F y ∂volume = ∫ x in s, F x ∂volume := by
  refine integral_invariant_of_abs_jacobian_weight hs hΦ' hΦinj fun x hx ↦ ?_
  rw [abs_of_nonneg (hdet x hx)]
  exact hF x hx

/-- Bridge between weighted relative invariants (`IsWeightedRelativeInvariant` of weight `-1` with
respect to a Jacobian multiplier `μ`) and Euclidean integral `G`-invariance. -/
theorem integral_invariant_of_weightedRelativeInvariant
    {G E : Type*} [Group G] [MulAction G E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {μ : G → E → ℝˣ} {F : E → ℝ}
    (hF : IsWeightedRelativeInvariant G μ (-1) F)
    {s : Set E} (hs : MeasurableSet s) (g : G)
    {Φ' : E → E →L[ℝ] E}
    (hΦ' : ∀ x ∈ s, HasFDerivWithinAt (fun y : E ↦ g • y) (Φ' x) s x)
    (hΦinj : Set.InjOn (fun y : E ↦ g • y) s)
    (hμ : ∀ x ∈ s, (μ g x : ℝ) = (Φ' x).toLinearMap.det)
    (hdet : ∀ x ∈ s, 0 ≤ (Φ' x).toLinearMap.det) :
    ∫ y in (fun y : E ↦ g • y) '' s, F y ∂volume = ∫ x in s, F x ∂volume := by
  refine integral_invariant_of_pos_jacobian_weight hs hΦ' hΦinj hdet fun x hx ↦ ?_
  have hFx := (isWeightedRelativeInvariant_iff.mp hF) g x
  rw [hFx, hμ x hx, _root_.zpow_neg_one]
  have hne : (Φ' x).toLinearMap.det ≠ 0 := by
    rw [← hμ x hx]
    exact Units.ne_zero (μ g x)
  rw [mul_comm (((Φ' x).toLinearMap.det)⁻¹) (F x), mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-! ### Section 3.3: Diagonal Projective Derivative and Injectivity -/

/-- Fréchet derivative of the diagonal projective map `diagProjActMat g` at
`x : Fin n → ℝ × ℝ`. -/
def diagProjActFDeriv {n : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → ℝ × ℝ) :
    (Fin n → ℝ × ℝ) →L[ℝ] (Fin n → ℝ × ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n ↦
    (projActFDeriv g (x i)).comp (ContinuousLinearMap.proj i)

theorem diagProjActFDeriv_def {n : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → ℝ × ℝ) :
    diagProjActFDeriv g x =
      ContinuousLinearMap.pi fun i : Fin n ↦
        (projActFDeriv g (x i)).comp (ContinuousLinearMap.proj i) := by
  rfl

@[simp]
theorem diagProjActFDeriv_apply {n : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ) (x v : Fin n → ℝ × ℝ)
    (i : Fin n) :
    diagProjActFDeriv g x v i = projActFDeriv g (x i) (v i) := by
  rfl

/-- Differentiability of the diagonal projective map `diagProjActMat g` wherever all projective
denominators are nonzero. -/
theorem hasFDerivAt_diagProjActMat {n : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → ℝ × ℝ)
    (hden : ∀ i : Fin n, projDenom g (x i) ≠ 0) :
    HasFDerivAt (diagProjActMat g) (diagProjActFDeriv g x) x := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  simp_rw [diagProjActMat_apply]
  exact (hasFDerivAt_projActMat g (x i) (hden i)).comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ × ℝ) i).hasFDerivAt

/-- The Jacobian determinant of `diagProjActFDeriv g x` equals `totalJacobian g x`. -/
theorem det_diagProjActFDeriv {n : ℕ} (g : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → ℝ × ℝ)
    (hden : ∀ i : Fin n, projDenom g (x i) ≠ 0) :
    (diagProjActFDeriv g x).toLinearMap.det = totalJacobian g x := by
  change (diagProjActFDeriv g x).det = totalJacobian g x
  rw [diagProjActFDeriv_def, ContinuousLinearMap.det_pi, totalJacobian_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (projActFDeriv g (x i)).toLinearMap.det = singleJacobian g (x i)
  rw [det_projActFDeriv g (x i) (hden i), singleJacobian_apply]

/-- Injectivity of `diagProjActMat g.val` on any set of configurations with nonzero denominators,
via its explicit inverse `diagProjActMat (g⁻¹).val`. -/
theorem injOn_diagProjActMat {n : ℕ} (g : GL (Fin 3) ℝ) {s : Set (Fin n → ℝ × ℝ)}
    (hden : ∀ x ∈ s, ∀ i : Fin n, projDenom g.val (x i) ≠ 0) :
    Set.InjOn (diagProjActMat g.val) s := by
  intro x hx y hy hxy
  funext i
  have h1 := congrFun hxy i
  simp only [diagProjActMat_apply] at h1
  have h2 := congrArg (projActMat (g⁻¹).val) h1
  rwa [projActMat_inv_projActMat (hden x hx i), projActMat_inv_projActMat (hden y hy i)] at h2

/-! ### Section 3.3: Image Projective Invariants `ℐ_{α, β}` (TeX L1179–1213) -/

/-- Indexed first fundamental projective invariant: `1` for `i < 4` and `projInvI1` for
`i ≥ 4`. -/
def projIdxInv1 (n : ℕ) (x : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  if _ : 4 ≤ i.val then
    projInvI1 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x i)
  else 1

/-- Indexed second fundamental projective invariant: `1` for `i < 4` and `projInvI2` for
`i ≥ 4`. -/
def projIdxInv2 (n : ℕ) (x : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  if _ : 4 ≤ i.val then
    projInvI2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x i)
  else 1

@[simp]
theorem projIdxInv1_of_lt {n : ℕ} (x : Fin n → ℝ × ℝ) {i : Fin n} (hi : i.val < 4) :
    projIdxInv1 n x i = 1 := by
  simp [projIdxInv1, not_le.mpr hi]

theorem projIdxInv1_of_ge {n : ℕ} (x : Fin n → ℝ × ℝ) {i : Fin n} (hi : 4 ≤ i.val) :
    projIdxInv1 n x i =
      projInvI1 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
        (x ⟨3, by omega⟩) (x i) := by
  simp [projIdxInv1, hi]

@[simp]
theorem projIdxInv2_of_lt {n : ℕ} (x : Fin n → ℝ × ℝ) {i : Fin n} (hi : i.val < 4) :
    projIdxInv2 n x i = 1 := by
  simp [projIdxInv2, not_le.mpr hi]

theorem projIdxInv2_of_ge {n : ℕ} (x : Fin n → ℝ × ℝ) {i : Fin n} (hi : 4 ≤ i.val) :
    projIdxInv2 n x i =
      projInvI2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
        (x ⟨3, by omega⟩) (x i) := by
  simp [projIdxInv2, hi]

/-- Projective invariance of `projIdxInv1` under invertible planar projective maps. -/
theorem projIdxInv1_projActMat {n : ℕ} (hn : 4 ≤ n) {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hgdet : g.det ≠ 0) {x : Fin n → ℝ × ℝ}
    (hden : ∀ i : Fin n, projDenom g (x i) ≠ 0)
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (h14 : ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (i : Fin n) :
    projIdxInv1 n (diagProjActMat g x) i = projIdxInv1 n x i := by
  by_cases hi : 4 ≤ i.val
  · rw [projIdxInv1_of_ge _ hi, projIdxInv1_of_ge _ hi]
    simp only [diagProjActMat_apply]
    let k : Fin (n - 4) := ⟨i.val - 4, by omega⟩
    have hxi : x i = x ⟨k.val + 4, by omega⟩ := congrArg x (Fin.ext (by dsimp [k]; omega))
    rcases (isGeneralPosition4_iff _ _ _ _).mp hx with ⟨h123, _, _, h234⟩
    exact projInvI1_projActMat hgdet (hden ⟨0, by omega⟩) (hden ⟨1, by omega⟩)
      (hden ⟨2, by omega⟩) (hden ⟨3, by omega⟩) (hden i) h123 h234 (hxi ▸ h14 k)
  · have hlt : i.val < 4 := Nat.lt_of_not_le hi
    rw [projIdxInv1_of_lt _ hlt, projIdxInv1_of_lt _ hlt]

/-- Projective invariance of `projIdxInv2` under invertible planar projective maps. -/
theorem projIdxInv2_projActMat {n : ℕ} (hn : 4 ≤ n) {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hgdet : g.det ≠ 0) {x : Fin n → ℝ × ℝ}
    (hden : ∀ i : Fin n, projDenom g (x i) ≠ 0)
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (h34 : ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (i : Fin n) :
    projIdxInv2 n (diagProjActMat g x) i = projIdxInv2 n x i := by
  by_cases hi : 4 ≤ i.val
  · rw [projIdxInv2_of_ge _ hi, projIdxInv2_of_ge _ hi]
    simp only [diagProjActMat_apply]
    let k : Fin (n - 4) := ⟨i.val - 4, by omega⟩
    have hxi : x i = x ⟨k.val + 4, by omega⟩ := congrArg x (Fin.ext (by dsimp [k]; omega))
    rcases (isGeneralPosition4_iff _ _ _ _).mp hx with ⟨_, h124, _, _⟩
    exact projInvI2_projActMat hgdet (hden ⟨0, by omega⟩) (hden ⟨1, by omega⟩)
      (hden ⟨2, by omega⟩) (hden ⟨3, by omega⟩) (hden i) h124 (hxi ▸ h34 k)
  · have hlt : i.val < 4 := Nat.lt_of_not_le hi
    rw [projIdxInv2_of_lt _ hlt, projIdxInv2_of_lt _ hlt]

/-- Signed integrand of the planar projective image invariant `ℐ_{α, β}`. -/
def imageProjIntegrand {n : ℕ} (hn : 4 ≤ n) (α β : Fin n → ℤ) (u : (ℝ × ℝ) → ℝ)
    (x : Fin n → ℝ × ℝ) : ℝ :=
  invTotalJacobian hn x * ∏ i : Fin n, projIdxInv1 n x i ^ α i * projIdxInv2 n x i ^ β i * u (x i)

theorem imageProjIntegrand_def {n : ℕ} (hn : 4 ≤ n) (α β : Fin n → ℤ) (u : (ℝ × ℝ) → ℝ)
    (x : Fin n → ℝ × ℝ) :
    imageProjIntegrand hn α β u x =
      invTotalJacobian hn x *
        ∏ i : Fin n, projIdxInv1 n x i ^ α i * projIdxInv2 n x i ^ β i * u (x i) := by
  rfl

/-- Unsigned (absolute-Jacobian) integrand of `ℐ_{α, β}`, weighted by `|invTotalJacobian hn x|`. -/
def imageProjIntegrandAbs {n : ℕ} (hn : 4 ≤ n) (α β : Fin n → ℤ) (u : (ℝ × ℝ) → ℝ)
    (x : Fin n → ℝ × ℝ) : ℝ :=
  |invTotalJacobian hn x| *
    ∏ i : Fin n, projIdxInv1 n x i ^ α i * projIdxInv2 n x i ^ β i * u (x i)

theorem imageProjIntegrandAbs_def {n : ℕ} (hn : 4 ≤ n) (α β : Fin n → ℤ) (u : (ℝ × ℝ) → ℝ)
    (x : Fin n → ℝ × ℝ) :
    imageProjIntegrandAbs hn α β u x =
      |invTotalJacobian hn x| *
        ∏ i : Fin n, projIdxInv1 n x i ^ α i * projIdxInv2 n x i ^ β i * u (x i) := by
  rfl

/-- Pointwise transformation identity for the signed integrand `imageProjIntegrand` under a
projective deformation `u ↦ u ∘ g⁻¹` and coordinate transform `x ↦ g · x`. -/
theorem imageProjIntegrand_projActMat {n : ℕ} (hn : 4 ≤ n) (g : GL (Fin 3) ℝ)
    (α β : Fin n → ℤ) (u : (ℝ × ℝ) → ℝ) {x : Fin n → ℝ × ℝ}
    (hden : ∀ i : Fin n, projDenom g.val (x i) ≠ 0)
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (h14 : ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (h34 : ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    imageProjIntegrand hn α β (fun p ↦ u (projActMat (g⁻¹).val p)) (diagProjActMat g.val x) =
      (totalJacobian g.val x)⁻¹ * imageProjIntegrand hn α β u x := by
  have hgdet : g.val.det ≠ 0 := gl_val_det_ne_zero g
  rw [imageProjIntegrand_def, imageProjIntegrand_def, invTotalJacobian_projActMat hn g hden hx hmix]
  have hprod : (∏ i : Fin n,
      projIdxInv1 n (diagProjActMat g.val x) i ^ α i *
        projIdxInv2 n (diagProjActMat g.val x) i ^ β i *
        u (projActMat (g⁻¹).val (diagProjActMat g.val x i))) =
      ∏ i : Fin n, projIdxInv1 n x i ^ α i * projIdxInv2 n x i ^ β i * u (x i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [diagProjActMat_apply, projActMat_inv_projActMat (hden i),
      projIdxInv1_projActMat hn hgdet hden hx h14 i,
      projIdxInv2_projActMat hn hgdet hden hx h34 i]
  rw [hprod, mul_assoc]

/-- Pointwise transformation identity for the absolute-Jacobian integrand
`imageProjIntegrandAbs`. -/
theorem imageProjIntegrandAbs_projActMat {n : ℕ} (hn : 4 ≤ n) (g : GL (Fin 3) ℝ)
    (α β : Fin n → ℤ) (u : (ℝ × ℝ) → ℝ) {x : Fin n → ℝ × ℝ}
    (hden : ∀ i : Fin n, projDenom g.val (x i) ≠ 0)
    (hx : IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (h14 : ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (h34 : ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hmix : ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    imageProjIntegrandAbs hn α β (fun p ↦ u (projActMat (g⁻¹).val p)) (diagProjActMat g.val x) =
      |totalJacobian g.val x|⁻¹ * imageProjIntegrandAbs hn α β u x := by
  have hgdet : g.val.det ≠ 0 := gl_val_det_ne_zero g
  rw [imageProjIntegrandAbs_def, imageProjIntegrandAbs_def,
    invTotalJacobian_projActMat hn g hden hx hmix, abs_mul, abs_inv]
  have hprod : (∏ i : Fin n,
      projIdxInv1 n (diagProjActMat g.val x) i ^ α i *
        projIdxInv2 n (diagProjActMat g.val x) i ^ β i *
        u (projActMat (g⁻¹).val (diagProjActMat g.val x i))) =
      ∏ i : Fin n, projIdxInv1 n x i ^ α i * projIdxInv2 n x i ^ β i * u (x i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [diagProjActMat_apply, projActMat_inv_projActMat (hden i),
      projIdxInv1_projActMat hn hgdet hden hx h14 i,
      projIdxInv2_projActMat hn hgdet hden hx h34 i]
  rw [hprod, mul_assoc]

private lemma isAddHaarMeasure_volume_fin_prod (n : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ × ℝ)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  exact Measure.pi.isAddHaarMeasure _

/-- Unconditional projective invariance of the absolute-Jacobian image integral invariant
`ℐ_{α, β}` for all `g ∈ GL(3, ℝ)` on any measurable domain `s` with nonzero projective
denominators, general-position first four points, and nonvanishing `14`/`34`/`mixedComb`
denominators. -/
theorem integral_image_projIntegrandAbs_eq {n : ℕ} (hn : 4 ≤ n) (g : GL (Fin 3) ℝ)
    (α β : Fin n → ℤ) (u : (ℝ × ℝ) → ℝ) {s : Set (Fin n → ℝ × ℝ)} (hs : MeasurableSet s)
    (hden : ∀ x ∈ s, ∀ i : Fin n, projDenom g.val (x i) ≠ 0)
    (hx : ∀ x ∈ s, IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (h14 : ∀ x ∈ s, ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (h34 : ∀ x ∈ s, ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hmix : ∀ x ∈ s, ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    ∫ y in diagProjActMat g.val '' s,
        imageProjIntegrandAbs hn α β (fun p ↦ u (projActMat (g⁻¹).val p)) y ∂volume =
      ∫ x in s, imageProjIntegrandAbs hn α β u x ∂volume := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ × ℝ)) :=
    isAddHaarMeasure_volume_fin_prod n
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx' ↦ (hasFDerivAt_diagProjActMat g.val x (hden x hx')).hasFDerivWithinAt)
    (injOn_diagProjActMat g hden)]
  refine MeasureTheory.setIntegral_congr_fun hs fun x hx' ↦ ?_
  rw [imageProjIntegrandAbs_projActMat hn g α β u (hden x hx') (hx x hx')
      (h14 x hx') (h34 x hx') (hmix x hx'),
    show (diagProjActFDeriv g.val x).det = (diagProjActFDeriv g.val x).toLinearMap.det from rfl,
    det_diagProjActFDeriv g.val x (hden x hx'), smul_eq_mul]
  have hJ : |totalJacobian g.val x| ≠ 0 := abs_ne_zero.mpr (totalJacobian_ne_zero (hden x hx'))
  rw [← mul_assoc, mul_inv_cancel₀ hJ, one_mul]

/-- Signed projective invariance of the image integral invariant `ℐ_{α, β}` whenever the total
Jacobian `totalJacobian g.val x` is positive on `s`. -/
theorem integral_image_projIntegrand_eq_of_pos_jacobian {n : ℕ} (hn : 4 ≤ n) (g : GL (Fin 3) ℝ)
    (α β : Fin n → ℤ) (u : (ℝ × ℝ) → ℝ) {s : Set (Fin n → ℝ × ℝ)} (hs : MeasurableSet s)
    (hden : ∀ x ∈ s, ∀ i : Fin n, projDenom g.val (x i) ≠ 0)
    (hx : ∀ x ∈ s, IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (h14 : ∀ x ∈ s, ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (h34 : ∀ x ∈ s, ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hmix : ∀ x ∈ s, ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hpos : ∀ x ∈ s, 0 < totalJacobian g.val x) :
    ∫ y in diagProjActMat g.val '' s,
        imageProjIntegrand hn α β (fun p ↦ u (projActMat (g⁻¹).val p)) y ∂volume =
      ∫ x in s, imageProjIntegrand hn α β u x ∂volume := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ × ℝ)) :=
    isAddHaarMeasure_volume_fin_prod n
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx' ↦ (hasFDerivAt_diagProjActMat g.val x (hden x hx')).hasFDerivWithinAt)
    (injOn_diagProjActMat g hden)]
  refine MeasureTheory.setIntegral_congr_fun hs fun x hx' ↦ ?_
  rw [imageProjIntegrand_projActMat hn g α β u (hden x hx') (hx x hx')
      (h14 x hx') (h34 x hx') (hmix x hx'),
    show (diagProjActFDeriv g.val x).det = (diagProjActFDeriv g.val x).toLinearMap.det from rfl,
    det_diagProjActFDeriv g.val x (hden x hx'), abs_of_pos (hpos x hx'), smul_eq_mul]
  have hJ : totalJacobian g.val x ≠ 0 := (hpos x hx').ne'
  rw [← mul_assoc, mul_inv_cancel₀ hJ, one_mul]

/-- Specialization of `integral_image_projIntegrand_eq_of_pos_jacobian` when `0 < g.val.det` and
all projective denominators are positive on `s`. -/
theorem integral_image_projIntegrand_eq_of_pos_det_pos_denom {n : ℕ} (hn : 4 ≤ n)
    (g : GL (Fin 3) ℝ) (hgdet : 0 < g.val.det) (α β : Fin n → ℤ) (u : (ℝ × ℝ) → ℝ)
    {s : Set (Fin n → ℝ × ℝ)} (hs : MeasurableSet s)
    (hden : ∀ x ∈ s, ∀ i : Fin n, 0 < projDenom g.val (x i))
    (hx : ∀ x ∈ s, IsGeneralPosition4 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
      (x ⟨3, by omega⟩))
    (h14 : ∀ x ∈ s, ∀ k : Fin (n - 4),
      delta (x ⟨0, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (h34 : ∀ x ∈ s, ∀ k : Fin (n - 4),
      delta (x ⟨2, by omega⟩) (x ⟨3, by omega⟩) (x ⟨k.val + 4, by omega⟩) ≠ 0)
    (hmix : ∀ x ∈ s, ∀ k : Fin (n - 4),
      mixedComb (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) (x ⟨3, by omega⟩)
        (x ⟨k.val + 4, by omega⟩) ≠ 0) :
    ∫ y in diagProjActMat g.val '' s,
        imageProjIntegrand hn α β (fun p ↦ u (projActMat (g⁻¹).val p)) y ∂volume =
      ∫ x in s, imageProjIntegrand hn α β u x ∂volume := by
  refine integral_image_projIntegrand_eq_of_pos_jacobian hn g α β u hs
    (fun x hx' i ↦ (hden x hx' i).ne') hx h14 h34 hmix fun x hx' ↦ ?_
  rw [totalJacobian_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  rw [singleJacobian_apply]
  exact div_pos hgdet (pow_pos (hden x hx' i) 3)

end

end Papers.arxiv_2601_06660
