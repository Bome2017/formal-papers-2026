module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22084.EigenvalueBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher-Order Non-Asymptotic Eigenvalue Bounds

This module formalizes Section 3.3 of Francesco Hrobat and Yuji Nakatsukasa, *Matrix Perturbation
Theory in the Tangent Space of Isospectral Matrices* (`arXiv:2602.22084`), building on
`Papers.arxiv-2602.22084.EigenvalueBounds`:

1. **Non-asymptotic bounds under `4 * ‖E‖ ≤ eigGap d i`**: sharper bounds on the eigenvalue
   perturbation `‖eigBranchVal d E i s - d i‖`, the first- and second-order right and left
   eigenvector residuals `r_i^{(1)}(s)`, `ℓ_i^{(1)}(s)`, `r_i^{(2)}(s)`, `ℓ_i^{(2)}(s)`, and the
   denominator lower bound `3 / 4 ≤ ‖⟪y_i(s), x_i(s)⟫_𝕜‖` for `s ∈ Set.Icc 0 1`.
2. **Exact derivative remainder identities**: first- and second-order algebraic decompositions of
   `deriv (eigBranchVal d E i) s - 2 * s * B(i, :) E(:, i)` and
   `deriv (eigBranchVal d E i) s - (2 * s * B(i, :) E(:, i) - 3 * s^2 * B(i, :) E B(:, i))`
   on `3 * |s| * ‖E‖ < eigGap d i`.
3. **Cubic and quartic non-asymptotic eigenvalue bounds**: integrated remainder estimates with
   explicit universal constants `C₁ = 56 / 9` and `C₂ = 3379 / 243`, for `t ∈ Set.Icc 0 1` and at
   `t = 1`, stated both with `canonicalCommutatorPartner d E` and directly for any zero-diagonal
   commutator partner `B` satisfying `E = Matrix.diagonal d * B - B * Matrix.diagonal d`, together
   with existential and universe-polymorphic universal formulations.

## Main declarations

- `norm_eigBranchVal_sub_le_of_four_mul`, `norm_eigResidual1_eigBranchRightVec_le_of_four_mul`,
  `norm_leftEigResidual1_eigBranchLeftVec_le_of_four_mul`,
  `norm_eigResidual2_eigBranchRightVec_le_of_four_mul`,
  `norm_leftEigResidual2_eigBranchLeftVec_le_of_four_mul`,
  `three_fourths_le_norm_inner_eigBranchLeftVec_eigBranchRightVec`.
- `deriv_eigBranchVal_sub_first_order_eq`, `deriv_eigBranchVal_sub_second_order_eq`,
  `norm_deriv_eigBranchVal_cubic_remainder_le`, `norm_deriv_eigBranchVal_quartic_remainder_le`.
- `norm_eigBranchVal_cubic_remainder_le`, `norm_eigBranchVal_one_cubic_remainder_le`,
  `norm_eigBranchVal_one_cubic_remainder_le_of_commutator`,
  `exists_cubic_eigenvalue_bound`, `exists_cubic_eigenvalue_bound_of_commutator`,
  `exists_universal_cubic_eigenvalue_bound`,
  `exists_universal_cubic_eigenvalue_bound_of_commutator`.
- `norm_eigBranchVal_quartic_remainder_le_of_four_mul`,
  `norm_eigBranchVal_one_quartic_remainder_le`,
  `norm_eigBranchVal_one_quartic_remainder_le_of_commutator`,
  `exists_quartic_eigenvalue_bound`, `exists_quartic_eigenvalue_bound_of_commutator`,
  `exists_universal_quartic_eigenvalue_bound`,
  `exists_universal_quartic_eigenvalue_bound_of_commutator`.

## Source correspondence

- Subsection 3.3 (`main.tex`, lines 730–750):
  - First theorem (`main.tex`, lines 736–742): `norm_eigBranchVal_cubic_remainder_le`,
    `norm_eigBranchVal_one_cubic_remainder_le`,
    `norm_eigBranchVal_one_cubic_remainder_le_of_commutator`, `exists_cubic_eigenvalue_bound`,
    `exists_cubic_eigenvalue_bound_of_commutator`, `exists_universal_cubic_eigenvalue_bound`,
    `exists_universal_cubic_eigenvalue_bound_of_commutator`.
  - Second theorem (`main.tex`, lines 744–750):
    `norm_eigBranchVal_quartic_remainder_le_of_four_mul`,
    `norm_eigBranchVal_one_quartic_remainder_le`,
    `norm_eigBranchVal_one_quartic_remainder_le_of_commutator`, `exists_quartic_eigenvalue_bound`,
    `exists_quartic_eigenvalue_bound_of_commutator`, `exists_universal_quartic_eigenvalue_bound`,
    `exists_universal_quartic_eigenvalue_bound_of_commutator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_22084

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology ComplexOrder NNReal Interval

/-! ### Further Improvements under `ρ_i ≤ 1 / 4` (Section 3.3) -/

section FurtherImprovements

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]

private lemma three_mul_abs_lt_of_mem_Icc {eta a t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h3 : 3 * a < eta) (ha : 0 ≤ a) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    3 * |s| * a < eta := by
  have hs_le_one : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2.trans ht.2
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le_one zero_le_three) ha]

private lemma three_mul_lt_eigGap_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (i : n)
    (hgap4 : 4 * ‖E‖ ≤ eigGap d i) :
    3 * ‖E‖ < eigGap d i := by
  linarith [eigGap_pos hd i, norm_nonneg E]

private lemma three_mul_abs_lt_eigGap_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (i : n)
    (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    3 * |s| * ‖E‖ < eigGap d i :=
  three_mul_abs_lt_of_mem_Icc hs (three_mul_lt_eigGap_of_four_mul hd i hgap4) (norm_nonneg E)
    ⟨hs.1, le_rfl⟩

private lemma rho_le_quarter_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (i : n)
    (hgap4 : 4 * ‖E‖ ≤ eigGap d i) :
    ‖E‖ / eigGap d i ≤ 1 / 4 := by
  rw [div_le_div_iff₀ (eigGap_pos hd i) zero_lt_four]
  linarith

omit [Fintype n] [Nontrivial n] in
private lemma colVec_conj_eq_neg_rowVec (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    colVec (canonicalCommutatorPartner (star ∘ d) Eᴴ) i =
      - rowVec (canonicalCommutatorPartner d E) i := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp only [colVec_apply, canonicalCommutatorPartner_apply, hj, Ne.symm hj, ↓reduceIte,
      Matrix.conjTranspose_apply, Function.comp_apply, PiLp.neg_apply, rowVec_apply]
    rw [star_div₀, star_sub, ← neg_sub (star (d i)) (star (d j)), div_neg]

omit [Fintype n] [Nontrivial n] in
private lemma leftEigResidual1_conj_eq (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ)
    (y : EuclideanSpace 𝕜 n) :
    leftEigResidual1 d E i t y = eigResidual1 (star ∘ d) Eᴴ i t y := by
  rw [leftEigResidual1_def, eigResidual1_def, colVec_conj_eq_neg_rowVec, smul_neg, sub_eq_add_neg]

omit [Nontrivial n] in
private lemma leftEigResidual2_conj_eq (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) (t : ℝ)
    (y : EuclideanSpace 𝕜 n) :
    leftEigResidual2 d E i t y = eigResidual2 (star ∘ d) Eᴴ i t y := by
  rw [leftEigResidual2_def, eigResidual2_def, ← leftEigResidual1_conj_eq,
    colVec_conj_eq_neg_rowVec]
  have hdiag : Matrix.diagonal (star ∘ d) - (star ∘ d) i • (1 : Matrix n n 𝕜) =
      (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜))ᴴ := by
    ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Matrix.diagonal_apply_ne d (Ne.symm hab), Matrix.one_apply_ne (Ne.symm hab)]
  rw [hdiag, Matrix.pinv_conjTranspose]; ext j; simp [Matrix.mulVec_neg]

/-- Under `4 * ‖E‖ ≤ eigGap d i`, `‖eigBranchVal d E i s - d i‖ ≤ (28 / 9) * s^2 * ‖E‖ * ρ_i`
for all `s ∈ Set.Icc 0 1`. -/
theorem norm_eigBranchVal_sub_le_of_four_mul {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0) (i : n)
    (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖eigBranchVal d E i s - d i‖ ≤ (28 / 9) * s ^ 2 * ‖E‖ * (‖E‖ / eigGap d i) := by
  have hgap3 : 3 * ‖E‖ < eigGap d i := three_mul_lt_eigGap_of_four_mul hd i hgap4
  have hbound := (thm_boundeige2 hd hE i hs hgap3).1.trans (thm_boundeige2 hd hE i hs hgap3).2
  set rho := ‖E‖ / eigGap d i
  have hrho_nn : 0 ≤ rho := div_nonneg (norm_nonneg E) (eigGap_nonneg d i)
  have hrho_le : rho ≤ 1 / 4 := rho_le_quarter_of_four_mul hd i hgap4
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have ha_ge : (1 : ℝ) / 2 ≤ 1 - 2 * rho := by linarith
  have hrho2_le : rho ^ 2 / (1 - 2 * rho) ≤ (1 / 2) * rho := by
    have h1 : rho ^ 2 / (1 - 2 * rho) ≤ rho ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg rho) (by norm_num) ha_ge
    have h2 : rho ^ 2 / (1 / 2) = 2 * rho * rho := by ring
    have h3 : 2 * rho * rho ≤ 2 * (1 / 4) * rho :=
      mul_le_mul_of_nonneg_right (by linarith) hrho_nn
    linarith
  have hnum_le : s ^ 2 * ‖E‖ * (rho + (s / 3) * (rho ^ 2 / (1 - 2 * rho))) ≤
      s ^ 2 * ‖E‖ * ((7 / 6) * rho) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (s / 3) * (rho ^ 2 / (1 - 2 * rho)) ≤ (1 / 3) * ((1 / 2) * rho) :=
      mul_le_mul (by linarith) hrho2_le (by positivity) (by norm_num)
    linarith
  have hden_ge : (3 : ℝ) / 8 ≤ 1 - 2 * rho - rho ^ 2 / (1 - 2 * rho) := by
    have h1 : rho ^ 2 / (1 - 2 * rho) ≤ (1 / 2) * (1 / 4) :=
      hrho2_le.trans (mul_le_mul_of_nonneg_left hrho_le (by norm_num))
    linarith
  have hdiv := div_le_div₀ (by positivity) hnum_le (by norm_num : (0 : ℝ) < 3 / 8) hden_ge
  exact hbound.trans (hdiv.trans_eq (by ring))

/-- Under `4 * ‖E‖ ≤ eigGap d i`, `‖r_i^{(1)}(s)‖ ≤ (32 / 9) * (s * ρ_i)^2` for
`s ∈ Set.Icc 0 1`. -/
theorem norm_eigResidual1_eigBranchRightVec_le_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖eigResidual1 d E i s (eigBranchRightVec d E i s)‖ ≤
      (32 / 9) * (s * (‖E‖ / eigGap d i)) ^ 2 := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hs3 : 3 * |s| * ‖E‖ < eigGap d i := three_mul_abs_lt_eigGap_of_four_mul hd i hgap4 hs
  have hbounds := eigBranchRightVec_residual_bounds hd hE i hs3
  set rho := ‖E‖ / eigGap d i
  set delta := ‖eigBranchVal d E i s - d i‖
  have hrho_nn : 0 ≤ rho := by positivity
  have hrho_le : rho ≤ 1 / 4 := rho_le_quarter_of_four_mul hd i hgap4
  have hdelta1 : delta ≤ s * ‖E‖ := by
    simpa [abs_of_nonneg hs0] using norm_eigBranchVal_sub_le hd hE i hs3
  have hdelta2 : delta ≤ (28 / 9) * s ^ 2 * ‖E‖ * rho :=
    norm_eigBranchVal_sub_le_of_four_mul hd hE i hgap4 hs
  have hdelta3 : delta ≤ (7 / 9) * s * ‖E‖ := by
    have hs2 : s ^ 2 ≤ s := by nlinarith
    have h1 : (28 / 9) * s ^ 2 * ‖E‖ * rho ≤ (28 / 9) * s * ‖E‖ * (1 / 4) := by
      have ha : (28 / 9) * s ^ 2 * ‖E‖ ≤ (28 / 9) * s * ‖E‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by norm_num)) (norm_nonneg E)
      exact mul_le_mul ha hrho_le hrho_nn (by positivity)
    linarith
  have hnum_le : |s| * (delta + |s| * ‖E‖) * ‖colVec (canonicalCommutatorPartner d E) i‖ ≤
      s * ((16 / 9) * s * ‖E‖) * rho := by
    rw [abs_of_nonneg hs0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hs0)
      (norm_colVec_canonicalCommutatorPartner_le hd E i) (norm_nonneg _) (by positivity)
  have hden_ge : eigGap d i * (1 / 2) ≤
      eigGap d i * (1 - (delta + |s| * ‖E‖) / eigGap d i) := by
    rw [abs_of_nonneg hs0]
    refine mul_le_mul_of_nonneg_left ?_ hgap.le
    have h1 : (delta + s * ‖E‖) / eigGap d i ≤ 2 * s * rho := by
      rw [show 2 * s * rho = (2 * s * ‖E‖) / eigGap d i from by dsimp only [rho]; ring]
      exact div_le_div_of_nonneg_right (by linarith) hgap.le
    have h2 : 2 * s * rho ≤ 2 * 1 * (1 / 4) :=
      mul_le_mul (by linarith) hrho_le hrho_nn (by norm_num)
    linarith
  have hdiv := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  refine hbounds.2.1.1.trans (hdiv.trans_eq ?_)
  dsimp only [rho]
  field [hgap.ne']

/-- Under `4 * ‖E‖ ≤ eigGap d i`, `‖ℓ_i^{(1)}(s)‖ ≤ (32 / 9) * (s * ρ_i)^2` for
`s ∈ Set.Icc 0 1`. -/
theorem norm_leftEigResidual1_eigBranchLeftVec_le_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖leftEigResidual1 d E i s (eigBranchLeftVec d E i s)‖ ≤
      (32 / 9) * (s * (‖E‖ / eigGap d i)) ^ 2 := by
  have hd' : Pairwise (fun a b ↦ (star ∘ d) a ≠ (star ∘ d) b) :=
    fun a b hab h ↦ hd hab (star_injective h)
  have hgap4' : 4 * ‖Eᴴ‖ ≤ eigGap (star ∘ d) i := by
    rw [Matrix.l2_opNorm_conjTranspose, eigGap_conj]; exact hgap4
  rw [leftEigResidual1_conj_eq, eigBranchLeftVec_def]
  have hres := norm_eigResidual1_eigBranchRightVec_le_of_four_mul hd'
    (fun j ↦ by simp [hE j]) i hgap4' hs
  rwa [Matrix.l2_opNorm_conjTranspose, eigGap_conj] at hres

/-- Under `4 * ‖E‖ ≤ eigGap d i`, `‖r_i^{(2)}(s)‖ ≤ (92 / 9) * (s * ρ_i)^3` for
`s ∈ Set.Icc 0 1`. -/
theorem norm_eigResidual2_eigBranchRightVec_le_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖eigResidual2 d E i s (eigBranchRightVec d E i s)‖ ≤
      (92 / 9) * (s * (‖E‖ / eigGap d i)) ^ 3 := by
  have hgap : 0 < eigGap d i := eigGap_pos hd i
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hs3 : 3 * |s| * ‖E‖ < eigGap d i := three_mul_abs_lt_eigGap_of_four_mul hd i hgap4 hs
  have hbounds := (eigBranchRightVec_residual_bounds hd hE i hs3).2.2
  have hbound := hbounds.1.trans hbounds.2
  rw [abs_of_nonneg hs0] at hbound
  set rho := ‖E‖ / eigGap d i
  set delta := ‖eigBranchVal d E i s - d i‖
  have hrho_nn : 0 ≤ rho := by positivity
  have hrho_le : rho ≤ 1 / 4 := rho_le_quarter_of_four_mul hd i hgap4
  have hdelta : delta ≤ (28 / 9) * s ^ 2 * ‖E‖ * rho :=
    norm_eigBranchVal_sub_le_of_four_mul hd hE i hgap4 hs
  have hdelta_div : delta / eigGap d i ≤ (28 / 9) * s ^ 2 * rho ^ 2 := by
    rw [div_le_iff₀ hgap]
    exact hdelta.trans_eq (by dsimp only [rho]; field [hgap.ne'])
  have hnum_le : s * (delta / eigGap d i) * rho + 2 * (s * rho) ^ 3 ≤
      (46 / 9) * (s * rho) ^ 3 := by
    have h1 : s * (delta / eigGap d i) * rho ≤ s * ((28 / 9) * s ^ 2 * rho ^ 2) * rho :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdelta_div hs0) hrho_nn
    linarith [show s * ((28 / 9) * s ^ 2 * rho ^ 2) * rho = (28 / 9) * (s * rho) ^ 3 from by ring]
  have hden_ge : (1 : ℝ) / 2 ≤ 1 - 2 * s * rho := by
    have h1 : 2 * s * rho ≤ 2 * 1 * (1 / 4) :=
      mul_le_mul (by linarith) hrho_le hrho_nn (by norm_num)
    linarith
  have hinv_le : 1 / (1 - 2 * s * rho) ≤ 2 := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hden_ge
  have hprod := mul_le_mul hnum_le hinv_le (by positivity) (by positivity)
  exact hbound.trans (hprod.trans_eq (by ring))

/-- Under `4 * ‖E‖ ≤ eigGap d i`, `‖ℓ_i^{(2)}(s)‖ ≤ (92 / 9) * (s * ρ_i)^3` for
`s ∈ Set.Icc 0 1`. -/
theorem norm_leftEigResidual2_eigBranchLeftVec_le_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖leftEigResidual2 d E i s (eigBranchLeftVec d E i s)‖ ≤
      (92 / 9) * (s * (‖E‖ / eigGap d i)) ^ 3 := by
  have hd' : Pairwise (fun a b ↦ (star ∘ d) a ≠ (star ∘ d) b) :=
    fun a b hab h ↦ hd hab (star_injective h)
  have hgap4' : 4 * ‖Eᴴ‖ ≤ eigGap (star ∘ d) i := by
    rw [Matrix.l2_opNorm_conjTranspose, eigGap_conj]; exact hgap4
  rw [leftEigResidual2_conj_eq, eigBranchLeftVec_def]
  have hres := norm_eigResidual2_eigBranchRightVec_le_of_four_mul hd'
    (fun j ↦ by simp [hE j]) i hgap4' hs
  rwa [Matrix.l2_opNorm_conjTranspose, eigGap_conj] at hres

private lemma norm_eigResidual0_le_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖eigResidual0 i (eigBranchRightVec d E i s)‖ ≤ 2 * s * (‖E‖ / eigGap d i) := by
  have hs3 : 3 * |s| * ‖E‖ < eigGap d i := three_mul_abs_lt_eigGap_of_four_mul hd i hgap4 hs
  have hbounds := eigBranchRightVec_residual_bounds hd hE i hs3
  have h1 := hbounds.1.1.trans hbounds.1.2
  rw [abs_of_nonneg hs.1] at h1
  set rho := ‖E‖ / eigGap d i
  have hrho_nn : 0 ≤ rho := div_nonneg (norm_nonneg E) (eigGap_nonneg d i)
  have hrho_le : rho ≤ 1 / 4 := rho_le_quarter_of_four_mul hd i hgap4
  have hsr : s * rho ≤ 1 * (1 / 4) := mul_le_mul hs.2 hrho_le hrho_nn zero_le_one
  have hden : (1 : ℝ) / 2 ≤ 1 - 2 * s * rho := by rw [mul_assoc]; linarith
  exact h1.trans
    ((div_le_div_of_nonneg_left (mul_nonneg hs.1 hrho_nn) (by norm_num) hden).trans_eq (by ring))

private lemma norm_leftEigResidual0_le_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖leftEigResidual0 i (eigBranchLeftVec d E i s)‖ ≤ 2 * s * (‖E‖ / eigGap d i) := by
  have hs3 : 3 * |s| * ‖E‖ < eigGap d i := three_mul_abs_lt_eigGap_of_four_mul hd i hgap4 hs
  have hsE : s * ‖E‖ ≤ ‖E‖ := mul_le_of_le_one_left (norm_nonneg E) hs.2
  have hlam : ‖eigBranchVal d E i s - d i‖ ≤ s * ‖E‖ := by
    simpa [abs_of_nonneg hs.1] using norm_eigBranchVal_sub_le hd hE i hs3
  have hbounds := leftEigenvector_residual_bounds hd hE (eigBranchLeftVec_apply_self d E i s)
    (eigBranchLeftVec_mulVec hd hE i hs3)
    (by linarith [mul_nonneg (abs_nonneg s) (norm_nonneg E)])
    (by linarith [norm_nonneg E])
  have h1 := hbounds.1.1.trans hbounds.1.2
  rw [abs_of_nonneg hs.1] at h1
  set rho := ‖E‖ / eigGap d i
  have hrho_nn : 0 ≤ rho := div_nonneg (norm_nonneg E) (eigGap_nonneg d i)
  have hrho_le : rho ≤ 1 / 4 := rho_le_quarter_of_four_mul hd i hgap4
  have hsr : s * rho ≤ 1 * (1 / 4) := mul_le_mul hs.2 hrho_le hrho_nn zero_le_one
  have hden : (1 : ℝ) / 2 ≤ 1 - 2 * s * rho := by rw [mul_assoc]; linarith
  exact h1.trans
    ((div_le_div_of_nonneg_left (mul_nonneg hs.1 hrho_nn) (by norm_num) hden).trans_eq (by ring))

/-- Under `4 * ‖E‖ ≤ eigGap d i`, `3 / 4 ≤ ‖⟪y_i(s), x_i(s)⟫_𝕜‖` for `s ∈ Set.Icc 0 1`. -/
theorem three_fourths_le_norm_inner_eigBranchLeftVec_eigBranchRightVec {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (3 : ℝ) / 4 ≤ ‖⟪eigBranchLeftVec d E i s, eigBranchRightVec d E i s⟫_𝕜‖ := by
  set rho := ‖E‖ / eigGap d i
  have hrho_nn : 0 ≤ rho := div_nonneg (norm_nonneg E) (eigGap_nonneg d i)
  have hrho_le : rho ≤ 1 / 4 := rho_le_quarter_of_four_mul hd i hgap4
  have hsr : s * rho ≤ 1 * (1 / 4) := mul_le_mul hs.2 hrho_le hrho_nn zero_le_one
  have h2sr : 2 * s * rho ≤ 1 / 2 := by rw [mul_assoc]; linarith
  have hr0_le : ‖eigResidual0 i (eigBranchRightVec d E i s)‖ ≤ 1 / 2 :=
    (norm_eigResidual0_le_of_four_mul hd hE i hgap4 hs).trans h2sr
  have hl0_le : ‖leftEigResidual0 i (eigBranchLeftVec d E i s)‖ ≤ 1 / 2 :=
    (norm_leftEigResidual0_le_of_four_mul hd hE i hgap4 hs).trans h2sr
  rw [inner_eigBranchLeftVec_eigBranchRightVec_eq E i s]
  set l0 : EuclideanSpace 𝕜 n := leftEigResidual0 i (eigBranchLeftVec d E i s)
  set r0 : EuclideanSpace 𝕜 n := eigResidual0 i (eigBranchRightVec d E i s)
  have hrev : (1 : ℝ) - ‖⟪l0, r0⟫_𝕜‖ ≤ ‖(1 : 𝕜) + ⟪l0, r0⟫_𝕜‖ := by
    simpa using norm_sub_norm_le (1 : 𝕜) (-⟪l0, r0⟫_𝕜)
  have hinner : ‖⟪l0, r0⟫_𝕜‖ ≤ 1 / 4 :=
    (norm_inner_le_norm l0 r0).trans
      ((mul_le_mul hl0_le hr0_le (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  linarith

omit [Nontrivial n] in
private lemma inner_unit_basis_left (i : n) (w : EuclideanSpace 𝕜 n) :
    ⟪(WithLp.toLp 2 (Pi.single i (1 : 𝕜)) : EuclideanSpace 𝕜 n), w⟫_𝕜 = w i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

omit [Nontrivial n] in
private lemma inner_e_mulVec_colVec_B (d : n → 𝕜) (E : Matrix n n 𝕜) (i : n) :
    ⟪(WithLp.toLp 2 (Pi.single i (1 : 𝕜)) : EuclideanSpace 𝕜 n),
        WithLp.toLp 2 (E *ᵥ (colVec (canonicalCommutatorPartner d E) i).ofLp)⟫_𝕜 =
      - ⟪rowVec (canonicalCommutatorPartner d E) i, colVec E i⟫_𝕜 := by
  rw [inner_unit_basis_left, PiLp.toLp_apply, inner_rowVec, Matrix.mulVec, Matrix.mulVec,
    dotProduct, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp [colVec_def]
  · simp only [colVec_def, WithLp.ofLp_toLp, canonicalCommutatorPartner_apply, hj, Ne.symm hj,
      ↓reduceIte]
    rw [← neg_sub (d i) (d j), div_neg, div_eq_mul_inv, div_eq_mul_inv]
    ring

omit [Nontrivial n] in
private lemma inner_rowVec_B_diagonal_sub_aux {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (w : EuclideanSpace 𝕜 n) :
    ⟪rowVec (canonicalCommutatorPartner d E) i,
        WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ w.ofLp)⟫_𝕜 =
      - (E *ᵥ w.ofLp) i := by
  set B := canonicalCommutatorPartner d E
  have hcomm : E = Matrix.diagonal d * B - B * Matrix.diagonal d :=
    diagonal_mul_canonicalCommutatorPartner_sub hd hE
  simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, ← RCLike.star_def, star_star,
    Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hEj := congrFun (congrFun hcomm i) j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hEj
  rw [hEj]; ring

omit [Nontrivial n] in
private lemma inner_e_mulVec_pinv_mulVec_colVec_B {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) :
    let B := canonicalCommutatorPartner d E
    let u : EuclideanSpace 𝕜 n := WithLp.toLp 2
      ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ (E *ᵥ (colVec B i).ofLp))
    ⟪(WithLp.toLp 2 (Pi.single i (1 : 𝕜)) : EuclideanSpace 𝕜 n),
        WithLp.toLp 2 (E *ᵥ u.ofLp)⟫_𝕜 =
      - ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 := by
  intro B u
  have he : ⟪(WithLp.toLp 2 (Pi.single i (1 : 𝕜)) : EuclideanSpace 𝕜 n),
      WithLp.toLp 2 (E *ᵥ u.ofLp)⟫_𝕜 = (E *ᵥ u.ofLp) i :=
    inner_unit_basis_left i (WithLp.toLp 2 (E *ᵥ u.ofLp))
  have hdiag : Matrix.diagonal d - d i • (1 : Matrix n n 𝕜) =
      Matrix.diagonal (fun j ↦ d j - d i) := by ext a b; by_cases hab : a = b <;> simp [hab]
  have hu_eq : WithLp.toLp 2 ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)) *ᵥ u.ofLp) =
      orthProjComplement i (WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)) := by
    ext j; simp only [u, hdiag, pinv_diagonal, Matrix.mulVec_diagonal, orthProjComplement_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp only [hj, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (hd hj)), one_mul]
  have horth : ⟪rowVec B i, orthProjComplement i (WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp))⟫_𝕜 =
      ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, rowVec_apply, orthProjComplement_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : j = i <;> simp [hj, B]
  have hinner := inner_rowVec_B_diagonal_sub_aux hd hE i u
  rw [hu_eq, horth] at hinner
  rw [he, ← neg_neg ((E *ᵥ u.ofLp) i), hinner]

omit [DecidableEq n] [Nontrivial n] in
private lemma inner_toLp_mulVec_conjTranspose_aux (M : Matrix n n 𝕜)
    (x y : EuclideanSpace 𝕜 n) :
    ⟪y, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_𝕜 = ⟪WithLp.toLp 2 (Mᴴ *ᵥ y.ofLp), x⟫_𝕜 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, ← RCLike.star_def, star_sum, star_mul', star_star, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; ring

omit [Nontrivial n] in
private lemma inner_pinv_conjTranspose_mulVec_rowVec_B {d : n → 𝕜}
    (E : Matrix n n 𝕜) (i : n) :
    let B := canonicalCommutatorPartner d E
    let v : EuclideanSpace 𝕜 n := WithLp.toLp 2
      ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinvᴴ *ᵥ (Eᴴ *ᵥ (rowVec B i).ofLp))
    ⟪v, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 =
      ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 := by
  intro B v
  set P := (Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv
  have h1 : ⟪v, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 =
      ⟪WithLp.toLp 2 (Eᴴ *ᵥ (rowVec B i).ofLp),
        WithLp.toLp 2 (P *ᵥ (E *ᵥ (Pi.single i 1)))⟫_𝕜 :=
    (inner_toLp_mulVec_conjTranspose_aux P
      (WithLp.toLp 2 (E *ᵥ (Pi.single i 1))) (WithLp.toLp 2 (Eᴴ *ᵥ (rowVec B i).ofLp))).symm
  have hcol : WithLp.toLp 2 (P *ᵥ (E *ᵥ (Pi.single i 1))) = colVec B i :=
    (canonicalCommutatorPartner_col_eq_pinv d E i).symm.trans (colVec_def B i).symm
  have h2 : ⟪WithLp.toLp 2 (Eᴴ *ᵥ (rowVec B i).ofLp), colVec B i⟫_𝕜 =
      ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 :=
    (inner_toLp_mulVec_conjTranspose_aux E (colVec B i) (rowVec B i)).symm
  rw [h1, hcol, h2]

/-- Exact first-order eigenvalue derivative remainder identity on `3 * |s| * ‖E‖ < eigGap d i`. -/
theorem deriv_eigBranchVal_sub_first_order_eq {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) {s : ℝ} (hs : 3 * |s| * ‖E‖ < eigGap d i) :
    let B := canonicalCommutatorPartner d E
    let x := eigBranchRightVec d E i s
    let y := eigBranchLeftVec d E i s
    let r0 := eigResidual0 i x
    let r1 := eigResidual1 d E i s x
    let l0 := leftEigResidual0 i y
    let l1 := leftEigResidual1 d E i s y
    let c₁ : 𝕜 := 2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜
    deriv (eigBranchVal d E i) s - c₁ =
      (⟪WithLp.toLp 2 (Pi.single i 1), WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 +
        ⟪l1, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 +
        ⟪l0, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜 -
        c₁ * ⟪l0, r0⟫_𝕜) / ⟪y, x⟫_𝕜 := by
  dsimp only
  set B := canonicalCommutatorPartner d E
  set x := eigBranchRightVec d E i s
  set y := eigBranchLeftVec d E i s
  set r0 := eigResidual0 i x
  set r1 := eigResidual1 d E i s x
  set l0 := leftEigResidual0 i y
  set l1 := leftEigResidual1 d E i s y
  set c₁ : 𝕜 := 2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜
  have hderiv : deriv (eigBranchVal d E i) s =
      ⟪y, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 / ⟪y, x⟫_𝕜 :=
    (hasDerivAt_eigBranchVal hd hE i hs).deriv
  have hyx_ne : ⟪y, x⟫_𝕜 ≠ 0 := inner_eigBranchLeftVec_eigBranchRightVec_ne_zero hd E i hs
  have hyx_eq : ⟪y, x⟫_𝕜 = 1 + ⟪l0, r0⟫_𝕜 := inner_eigBranchLeftVec_eigBranchRightVec_eq E i s
  let e : EuclideanSpace 𝕜 n := WithLp.toLp 2 (Pi.single i (1 : 𝕜))
  have hx_split : x = e - (s : 𝕜) • colVec B i + r1 := by
    dsimp only [e, r1, B]; rw [eigResidual1_def]; abel
  have hl0_split : l0 = (s : 𝕜) • rowVec B i + l1 := by
    dsimp only [l0, l1, B]; rw [leftEigResidual0_def, leftEigResidual1_def]; abel
  have hEx : WithLp.toLp 2 (E *ᵥ x.ofLp) =
      WithLp.toLp 2 (E *ᵥ e.ofLp) - (s : 𝕜) • WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp) +
        WithLp.toLp 2 (E *ᵥ r1.ofLp) := by
    conv_lhs => rw [hx_split]
    rw [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul]
    rfl
  have hEe_col : WithLp.toLp 2 (E *ᵥ e.ofLp) = colVec E i := by
    ext j; simp [e, Matrix.mulVec_single]
  have hee : ⟪e, WithLp.toLp 2 (E *ᵥ e.ofLp)⟫_𝕜 = 0 := by
    rw [inner_unit_basis_left]; simp [e, hE i]
  have heB : ⟪e, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 = - ⟪rowVec B i, colVec E i⟫_𝕜 :=
    inner_e_mulVec_colVec_B d E i
  have hnum_eq : ⟪y, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 =
      c₁ + ⟪e, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 + ⟪l1, WithLp.toLp 2 (E *ᵥ e.ofLp)⟫_𝕜 +
        ⟪l0, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜 := by
    have h1 : ⟪y, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 =
        ⟪e, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 + ⟪l0, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 := by
      have hy0 : y = e + l0 := by dsimp only [e, l0]; rw [leftEigResidual0_def]; abel
      conv_lhs => rw [hy0]
      rw [inner_add_left]
    have h2 : ⟪e, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 =
        (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜 + ⟪e, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 := by
      rw [hEx, inner_add_right, inner_sub_right, inner_smul_right, hee, heB]
      ring
    have h3 : ⟪l0, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 =
        ⟪l0, WithLp.toLp 2 (E *ᵥ e.ofLp)⟫_𝕜 + ⟪l0, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜 := by
      have hx0 : WithLp.toLp 2 (E *ᵥ x.ofLp) =
          WithLp.toLp 2 (E *ᵥ e.ofLp) + WithLp.toLp 2 (E *ᵥ r0.ofLp) := by
        have hx0' : x = e + r0 := by dsimp only [e, r0]; rw [eigResidual0_def]; abel
        conv_lhs => rw [hx0']
        rw [WithLp.ofLp_add, Matrix.mulVec_add]; rfl
      rw [hx0, inner_add_right]
    have h4 : ⟪l0, WithLp.toLp 2 (E *ᵥ e.ofLp)⟫_𝕜 =
        (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜 + ⟪l1, WithLp.toLp 2 (E *ᵥ e.ofLp)⟫_𝕜 := by
      rw [hl0_split, inner_add_left, inner_smul_left, hEe_col]
      simp only [RCLike.conj_ofReal]
    rw [h1, h2, h3, h4]
    dsimp only [c₁]
    ring
  rw [hderiv, eq_div_iff hyx_ne, sub_mul, div_mul_cancel₀ _ hyx_ne, hnum_eq, hyx_eq]
  ring

/-- Exact second-order eigenvalue derivative remainder identity on
`3 * |s| * ‖E‖ < eigGap d i`. -/
theorem deriv_eigBranchVal_sub_second_order_eq {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) {s : ℝ} (hs : 3 * |s| * ‖E‖ < eigGap d i) :
    let B := canonicalCommutatorPartner d E
    let x := eigBranchRightVec d E i s
    let y := eigBranchLeftVec d E i s
    let r0 := eigResidual0 i x
    let r1 := eigResidual1 d E i s x
    let r2 := eigResidual2 d E i s x
    let l0 := leftEigResidual0 i y
    let l1 := leftEigResidual1 d E i s y
    let l2 := leftEigResidual2 d E i s y
    let c₂ : 𝕜 := 2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜 -
      3 * (s : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜
    deriv (eigBranchVal d E i) s - c₂ =
      (⟪WithLp.toLp 2 (Pi.single i 1), WithLp.toLp 2 (E *ᵥ r2.ofLp)⟫_𝕜 +
        ⟪l2, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 +
        (s : 𝕜) * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 -
        (s : 𝕜) * ⟪l1, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 +
        ⟪l1, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 -
        c₂ * ⟪l0, r0⟫_𝕜) / ⟪y, x⟫_𝕜 := by
  dsimp only
  set B := canonicalCommutatorPartner d E
  set x := eigBranchRightVec d E i s
  set y := eigBranchLeftVec d E i s
  set r0 := eigResidual0 i x
  set r1 := eigResidual1 d E i s x
  set r2 := eigResidual2 d E i s x
  set l0 := leftEigResidual0 i y
  set l1 := leftEigResidual1 d E i s y
  set l2 := leftEigResidual2 d E i s y
  set c₁ : 𝕜 := 2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜
  set c₂ : 𝕜 := c₁ - 3 * (s : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜
  have hyx_ne : ⟪y, x⟫_𝕜 ≠ 0 := inner_eigBranchLeftVec_eigBranchRightVec_ne_zero hd E i hs
  have hyx_eq : ⟪y, x⟫_𝕜 = 1 + ⟪l0, r0⟫_𝕜 := inner_eigBranchLeftVec_eigBranchRightVec_eq E i s
  have hfirst := deriv_eigBranchVal_sub_first_order_eq hd hE i hs
  change deriv (eigBranchVal d E i) s - c₁ = _ at hfirst
  let e : EuclideanSpace 𝕜 n := WithLp.toLp 2 (Pi.single i (1 : 𝕜))
  let u : EuclideanSpace 𝕜 n := WithLp.toLp 2
    ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinv *ᵥ (E *ᵥ (colVec B i).ofLp))
  let v : EuclideanSpace 𝕜 n := WithLp.toLp 2
    ((Matrix.diagonal d - d i • (1 : Matrix n n 𝕜)).pinvᴴ *ᵥ (Eᴴ *ᵥ (rowVec B i).ofLp))
  have hr1_split : r1 = ((s : 𝕜) ^ 2) • u + r2 := by
    dsimp only [r1, r2, u, B]; rw [eigResidual2_def]; abel
  have hl1_split : l1 = - (((s : 𝕜) ^ 2) • v) + l2 := by
    dsimp only [l1, l2, v, B]; rw [leftEigResidual2_def]; abel
  have hr0_split : r0 = - ((s : 𝕜) • colVec B i) + r1 := by
    dsimp only [r0, r1, B]; rw [eigResidual0_def, eigResidual1_def]; abel
  have hl0_split : l0 = (s : 𝕜) • rowVec B i + l1 := by
    dsimp only [l0, l1, B]; rw [leftEigResidual0_def, leftEigResidual1_def]; abel
  have hEr1 : WithLp.toLp 2 (E *ᵥ r1.ofLp) =
      ((s : 𝕜) ^ 2) • WithLp.toLp 2 (E *ᵥ u.ofLp) + WithLp.toLp 2 (E *ᵥ r2.ofLp) := by
    conv_lhs => rw [hr1_split]
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
  have hEr0 : WithLp.toLp 2 (E *ᵥ r0.ofLp) =
      - ((s : 𝕜) • WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)) + WithLp.toLp 2 (E *ᵥ r1.ofLp) := by
    conv_lhs => rw [hr0_split]
    rw [WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_neg,
      Matrix.mulVec_smul]; rfl
  have heu : ⟪e, WithLp.toLp 2 (E *ᵥ u.ofLp)⟫_𝕜 =
      - ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 :=
    inner_e_mulVec_pinv_mulVec_colVec_B hd hE i
  have hve : ⟪v, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 =
      ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 :=
    inner_pinv_conjTranspose_mulVec_rowVec_B E i
  have ht1 : ⟪e, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 =
      - (s : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 +
        ⟪e, WithLp.toLp 2 (E *ᵥ r2.ofLp)⟫_𝕜 := by
    rw [hEr1, inner_add_right, inner_smul_right, heu]; ring
  have ht2 : ⟪l1, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 =
      - (s : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 +
        ⟪l2, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 := by
    rw [hl1_split, inner_add_left, inner_neg_left, inner_smul_left, hve]
    simp only [map_pow, RCLike.conj_ofReal]
    ring
  have ht3 : ⟪l0, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜 =
      - (s : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 +
        (s : 𝕜) * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 -
        (s : 𝕜) * ⟪l1, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 +
        ⟪l1, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 := by
    rw [hl0_split, hEr0, inner_add_left, inner_add_right, inner_add_right, inner_neg_right,
      inner_neg_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [RCLike.conj_ofReal]
    ring
  rw [eq_div_iff hyx_ne, sub_mul]
  have hfirst' : deriv (eigBranchVal d E i) s * ⟪y, x⟫_𝕜 - c₁ * ⟪y, x⟫_𝕜 =
      ⟪e, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 +
        ⟪l1, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 +
        ⟪l0, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜 - c₁ * ⟪l0, r0⟫_𝕜 := by
    have h := (eq_div_iff hyx_ne).mp hfirst
    linear_combination h
  rw [ht1, ht2, ht3, hyx_eq] at hfirst'
  rw [hyx_eq]
  dsimp only [c₂]
  linear_combination hfirst'

omit [Nontrivial n] in
private lemma norm_unit_basis_le_one (i : n) :
    ‖(WithLp.toLp 2 (Pi.single i (1 : 𝕜)) : EuclideanSpace 𝕜 n)‖ = 1 := by
  have h1 : (WithLp.toLp 2 (Pi.single i (1 : 𝕜)) : EuclideanSpace 𝕜 n) =
      PiLp.single 2 i (1 : 𝕜) := by
    ext j; simp [PiLp.single_apply, Pi.single_apply]
  rw [h1, PiLp.norm_single, norm_one]

omit [Nontrivial n] in
private lemma norm_mulVec_unit_basis_le (E : Matrix n n 𝕜) (i : n) :
    ‖WithLp.toLp 2 (E *ᵥ (Pi.single i (1 : 𝕜)))‖ ≤ ‖E‖ := by
  let e : EuclideanSpace 𝕜 n := WithLp.toLp 2 (Pi.single i (1 : 𝕜))
  have h := E.l2_opNorm_mulVec e
  rwa [norm_unit_basis_le_one i, mul_one] at h

/-- Pointwise cubic integrand bound on `‖deriv (eigBranchVal d E i) s - 2 * s * B(i,:) E(:,i)‖`
for `s ∈ Set.Icc 0 1` under `4 * ‖E‖ ≤ eigGap d i`. -/
theorem norm_deriv_eigBranchVal_cubic_remainder_le {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let B := canonicalCommutatorPartner d E
    ‖deriv (eigBranchVal d E i) s - 2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜‖ ≤
      (56 / 3) * s ^ 2 * ‖E‖ * (‖E‖ / eigGap d i) ^ 2 := by
  dsimp only
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hs3 : 3 * |s| * ‖E‖ < eigGap d i := three_mul_abs_lt_eigGap_of_four_mul hd i hgap4 hs
  rw [deriv_eigBranchVal_sub_first_order_eq hd hE i hs3, norm_div]
  set B := canonicalCommutatorPartner d E
  set rho := ‖E‖ / eigGap d i
  set x := eigBranchRightVec d E i s
  set y := eigBranchLeftVec d E i s
  set r0 : EuclideanSpace 𝕜 n := eigResidual0 i x
  set r1 : EuclideanSpace 𝕜 n := eigResidual1 d E i s x
  set l0 : EuclideanSpace 𝕜 n := leftEigResidual0 i y
  set l1 : EuclideanSpace 𝕜 n := leftEigResidual1 d E i s y
  have hrho_nn : 0 ≤ rho := div_nonneg (norm_nonneg E) (eigGap_nonneg d i)
  have hrho_le : rho ≤ 1 / 4 := rho_le_quarter_of_four_mul hd i hgap4
  have hr0_le : ‖r0‖ ≤ 2 * s * rho := norm_eigResidual0_le_of_four_mul hd hE i hgap4 hs
  have hl0_le : ‖l0‖ ≤ 2 * s * rho := norm_leftEigResidual0_le_of_four_mul hd hE i hgap4 hs
  have hr1_le : ‖r1‖ ≤ 4 * (s * rho) ^ 2 :=
    (norm_eigResidual1_eigBranchRightVec_le_of_four_mul hd hE i hgap4 hs).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hl1_le : ‖l1‖ ≤ 4 * (s * rho) ^ 2 :=
    (norm_leftEigResidual1_eigBranchLeftVec_le_of_four_mul hd hE i hgap4 hs).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  let e : EuclideanSpace 𝕜 n := WithLp.toLp 2 (Pi.single i (1 : 𝕜))
  have ht1 : ‖⟪e, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜‖ ≤ 4 * s ^ 2 * ‖E‖ * rho ^ 2 := by
    have h1 := (norm_inner_le_norm (𝕜 := 𝕜) e
      (WithLp.toLp 2 (E *ᵥ r1.ofLp) : EuclideanSpace 𝕜 n)).trans
      (mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec r1) (norm_nonneg e))
    rw [norm_unit_basis_le_one i, one_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hr1_le (norm_nonneg E)).trans_eq (by ring))
  have ht2 : ‖⟪l1, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜‖ ≤ 4 * s ^ 2 * ‖E‖ * rho ^ 2 :=
    ((norm_inner_le_norm l1
        (WithLp.toLp 2 (E *ᵥ (Pi.single i (1 : 𝕜))) : EuclideanSpace 𝕜 n)).trans
      (mul_le_mul hl1_le (norm_mulVec_unit_basis_le E i) (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
  have ht3 : ‖⟪l0, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜‖ ≤ 4 * s ^ 2 * ‖E‖ * rho ^ 2 :=
    ((norm_inner_le_norm l0 (WithLp.toLp 2 (E *ᵥ r0.ofLp) : EuclideanSpace 𝕜 n)).trans
      (mul_le_mul hl0_le ((E.l2_opNorm_mulVec r0).trans
        (mul_le_mul_of_nonneg_left hr0_le (norm_nonneg E))) (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
  have ht4 : ‖(2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜) * ⟪l0, r0⟫_𝕜‖ ≤
      2 * s ^ 2 * ‖E‖ * rho ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hs0]
    have h2 : (‖(2 : 𝕜)‖ : ℝ) = 2 := by simp
    have hB : ‖⟪rowVec B i, colVec E i⟫_𝕜‖ ≤ rho * ‖E‖ :=
      (norm_inner_le_norm (rowVec B i) (colVec E i)).trans
        (mul_le_mul (norm_rowVec_canonicalCommutatorPartner_le hd E i) (norm_colVec_le E i)
          (norm_nonneg _) (by positivity))
    have hlr : ‖⟪l0, r0⟫_𝕜‖ ≤ (2 * s * rho) * (2 * s * rho) :=
      (norm_inner_le_norm l0 r0).trans (mul_le_mul hl0_le hr0_le (norm_nonneg _) (by positivity))
    rw [h2]
    have hprod : 2 * s * ‖⟪rowVec B i, colVec E i⟫_𝕜‖ * ‖⟪l0, r0⟫_𝕜‖ ≤
        (8 * s ^ 2 * ‖E‖ * rho ^ 2) * (s * rho) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hlr
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h2' : s * rho ≤ 1 * (1 / 4) := mul_le_mul hs1 hrho_le hrho_nn zero_le_one
    exact hprod.trans ((mul_le_mul_of_nonneg_left h2' (by positivity)).trans_eq (by ring))
  have hnum_le :
      ‖⟪e, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 +
          ⟪l1, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 +
          ⟪l0, WithLp.toLp 2 (E *ᵥ r0.ofLp)⟫_𝕜 -
          (2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜) * ⟪l0, r0⟫_𝕜‖ ≤
        14 * s ^ 2 * ‖E‖ * rho ^ 2 := by
    refine ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
    exact (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by ring)
  have hden := three_fourths_le_norm_inner_eigBranchLeftVec_eigBranchRightVec hd hE i hgap4 hs
  exact (div_le_div₀ (by positivity) hnum_le (by norm_num) hden).trans_eq (by ring)

/-- Pointwise quartic integrand bound on
`‖deriv (eigBranchVal d E i) s - (2 * s * B(i,:) E(:,i) - 3 * s^2 * B(i,:) E B(:,i))‖`
for `s ∈ Set.Icc 0 1` under `4 * ‖E‖ ≤ eigGap d i`. -/
theorem norm_deriv_eigBranchVal_quartic_remainder_le {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let B := canonicalCommutatorPartner d E
    ‖deriv (eigBranchVal d E i) s -
        (2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜 -
          3 * (s : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜)‖ ≤
      (13516 / 243) * s ^ 3 * ‖E‖ * (‖E‖ / eigGap d i) ^ 3 := by
  dsimp only
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hs3 : 3 * |s| * ‖E‖ < eigGap d i := three_mul_abs_lt_eigGap_of_four_mul hd i hgap4 hs
  rw [deriv_eigBranchVal_sub_second_order_eq hd hE i hs3, norm_div]
  set B := canonicalCommutatorPartner d E
  set rho := ‖E‖ / eigGap d i
  set x := eigBranchRightVec d E i s
  set y := eigBranchLeftVec d E i s
  set r0 : EuclideanSpace 𝕜 n := eigResidual0 i x
  set r1 : EuclideanSpace 𝕜 n := eigResidual1 d E i s x
  set r2 : EuclideanSpace 𝕜 n := eigResidual2 d E i s x
  set l0 : EuclideanSpace 𝕜 n := leftEigResidual0 i y
  set l1 : EuclideanSpace 𝕜 n := leftEigResidual1 d E i s y
  set l2 : EuclideanSpace 𝕜 n := leftEigResidual2 d E i s y
  set c₂ : 𝕜 := 2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜 -
    3 * (s : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜
  have hrho_nn : 0 ≤ rho := div_nonneg (norm_nonneg E) (eigGap_nonneg d i)
  have hrho_le : rho ≤ 1 / 4 := rho_le_quarter_of_four_mul hd i hgap4
  have hB_row : ‖rowVec B i‖ ≤ rho := norm_rowVec_canonicalCommutatorPartner_le hd E i
  have hB_col : ‖colVec B i‖ ≤ rho := norm_colVec_canonicalCommutatorPartner_le hd E i
  have hr0_le : ‖r0‖ ≤ 2 * s * rho := norm_eigResidual0_le_of_four_mul hd hE i hgap4 hs
  have hl0_le : ‖l0‖ ≤ 2 * s * rho := norm_leftEigResidual0_le_of_four_mul hd hE i hgap4 hs
  have hr1_le : ‖r1‖ ≤ (32 / 9) * (s * rho) ^ 2 :=
    norm_eigResidual1_eigBranchRightVec_le_of_four_mul hd hE i hgap4 hs
  have hl1_le : ‖l1‖ ≤ (32 / 9) * (s * rho) ^ 2 :=
    norm_leftEigResidual1_eigBranchLeftVec_le_of_four_mul hd hE i hgap4 hs
  have hr2_le : ‖r2‖ ≤ (92 / 9) * (s * rho) ^ 3 :=
    norm_eigResidual2_eigBranchRightVec_le_of_four_mul hd hE i hgap4 hs
  have hl2_le : ‖l2‖ ≤ (92 / 9) * (s * rho) ^ 3 :=
    norm_leftEigResidual2_eigBranchLeftVec_le_of_four_mul hd hE i hgap4 hs
  let e : EuclideanSpace 𝕜 n := WithLp.toLp 2 (Pi.single i (1 : 𝕜))
  have ht1 : ‖⟪e, WithLp.toLp 2 (E *ᵥ r2.ofLp)⟫_𝕜‖ ≤ (92 / 9) * s ^ 3 * ‖E‖ * rho ^ 3 := by
    have h1 := (norm_inner_le_norm (𝕜 := 𝕜) e
      (WithLp.toLp 2 (E *ᵥ r2.ofLp) : EuclideanSpace 𝕜 n)).trans
      (mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec r2) (norm_nonneg e))
    rw [norm_unit_basis_le_one i, one_mul] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hr2_le (norm_nonneg E)).trans_eq (by ring))
  have ht2 : ‖⟪l2, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜‖ ≤
      (92 / 9) * s ^ 3 * ‖E‖ * rho ^ 3 :=
    ((norm_inner_le_norm l2
        (WithLp.toLp 2 (E *ᵥ (Pi.single i (1 : 𝕜))) : EuclideanSpace 𝕜 n)).trans
      (mul_le_mul hl2_le (norm_mulVec_unit_basis_le E i) (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
  have ht3 : ‖(s : 𝕜) * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜‖ ≤
      (32 / 9) * s ^ 3 * ‖E‖ * rho ^ 3 := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hs0]
    have h1 := (norm_inner_le_norm (𝕜 := 𝕜) (rowVec B i)
      (WithLp.toLp 2 (E *ᵥ r1.ofLp) : EuclideanSpace 𝕜 n)).trans
      (mul_le_mul hB_row ((E.l2_opNorm_mulVec r1).trans
        (mul_le_mul_of_nonneg_left hr1_le (norm_nonneg E))) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left h1 hs0).trans_eq (by ring)
  have ht4 : ‖(s : 𝕜) * ⟪l1, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜‖ ≤
      (32 / 9) * s ^ 3 * ‖E‖ * rho ^ 3 := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hs0]
    have h1 := (norm_inner_le_norm (𝕜 := 𝕜) l1
      (WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp) : EuclideanSpace 𝕜 n)).trans
      (mul_le_mul hl1_le ((E.l2_opNorm_mulVec (colVec B i)).trans
        (mul_le_mul_of_nonneg_left hB_col (norm_nonneg E))) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left h1 hs0).trans_eq (by ring)
  have ht5 : ‖⟪l1, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜‖ ≤
      (256 / 81) * s ^ 3 * ‖E‖ * rho ^ 3 := by
    have h1 := (norm_inner_le_norm (𝕜 := 𝕜) l1
      (WithLp.toLp 2 (E *ᵥ r1.ofLp) : EuclideanSpace 𝕜 n)).trans
      (mul_le_mul hl1_le ((E.l2_opNorm_mulVec r1).trans
        (mul_le_mul_of_nonneg_left hr1_le (norm_nonneg E))) (norm_nonneg _) (by positivity))
    have h2 : ((32 / 9) * (s * rho) ^ 2) * (‖E‖ * ((32 / 9) * (s * rho) ^ 2)) =
        ((1024 / 81) * s ^ 3 * ‖E‖ * rho ^ 3) * (s * rho) := by ring
    have hsr : s * rho ≤ 1 * (1 / 4) := mul_le_mul hs1 hrho_le hrho_nn zero_le_one
    rw [h2] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hsr (by positivity)).trans_eq (by ring))
  have hc2_le : ‖c₂‖ ≤ (11 / 4) * s * ‖E‖ * rho := by
    dsimp only [c₂]
    have h2_norm : (‖(2 : 𝕜)‖ : ℝ) = 2 := by simp
    have h3_norm : (‖(3 : 𝕜)‖ : ℝ) = 3 := by simp
    have ha1 : ‖2 * (s : 𝕜) * ⟪rowVec B i, colVec E i⟫_𝕜‖ ≤ 2 * s * ‖E‖ * rho := by
      rw [norm_mul, norm_mul, h2_norm, RCLike.norm_ofReal, abs_of_nonneg hs0]
      have hin := (norm_inner_le_norm (𝕜 := 𝕜) (rowVec B i) (colVec E i)).trans
        (mul_le_mul hB_row (norm_colVec_le E i) (norm_nonneg _) (by positivity))
      exact (mul_le_mul_of_nonneg_left hin (by positivity)).trans_eq (by ring)
    have ha2 : ‖3 * (s : 𝕜) ^ 2 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜‖ ≤
        (3 / 4) * s * ‖E‖ * rho := by
      rw [norm_mul, norm_mul, h3_norm, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hs0]
      have hin := (norm_inner_le_norm (𝕜 := 𝕜) (rowVec B i)
        (WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp) : EuclideanSpace 𝕜 n)).trans
        (mul_le_mul hB_row ((E.l2_opNorm_mulVec (colVec B i)).trans
          (mul_le_mul_of_nonneg_left hB_col (norm_nonneg E))) (norm_nonneg _) (by positivity))
      have hprod := (mul_le_mul_of_nonneg_left hin (by positivity)).trans_eq
        (show 3 * s ^ 2 * (rho * (‖E‖ * rho)) = (3 * s * ‖E‖ * rho) * (s * rho) from by ring)
      have hsr : s * rho ≤ 1 * (1 / 4) := mul_le_mul hs1 hrho_le hrho_nn zero_le_one
      exact hprod.trans ((mul_le_mul_of_nonneg_left hsr (by positivity)).trans_eq (by ring))
    exact (norm_sub_le _ _).trans (by linarith)
  have ht6 : ‖c₂ * ⟪l0, r0⟫_𝕜‖ ≤ 11 * s ^ 3 * ‖E‖ * rho ^ 3 := by
    rw [norm_mul]
    have hlr : ‖⟪l0, r0⟫_𝕜‖ ≤ (2 * s * rho) * (2 * s * rho) :=
      (norm_inner_le_norm l0 r0).trans (mul_le_mul hl0_le hr0_le (norm_nonneg _) (by positivity))
    exact (mul_le_mul hc2_le hlr (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hnum_le :
      ‖⟪e, WithLp.toLp 2 (E *ᵥ r2.ofLp)⟫_𝕜 +
          ⟪l2, WithLp.toLp 2 (E *ᵥ (Pi.single i 1))⟫_𝕜 +
          (s : 𝕜) * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 -
          (s : 𝕜) * ⟪l1, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜 +
          ⟪l1, WithLp.toLp 2 (E *ᵥ r1.ofLp)⟫_𝕜 -
          c₂ * ⟪l0, r0⟫_𝕜‖ ≤
        (3379 / 81) * s ^ 3 * ‖E‖ * rho ^ 3 := by
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans ?_
    linarith
  have hden := three_fourths_le_norm_inner_eigBranchLeftVec_eigBranchRightVec hd hE i hgap4 hs
  exact (div_le_div₀ (by positivity) hnum_le (by norm_num) hden).trans_eq (by ring)

private lemma intervalIntegral_two_mul_const (c : 𝕜) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (2 * (s : 𝕜) * c) = (t : 𝕜) ^ 2 * c := by
  have h1 : (fun s : ℝ ↦ 2 * (s : 𝕜) * c) = fun s : ℝ ↦ ((2 * s : ℝ) : 𝕜) * c := by
    ext s; simp only [RCLike.ofReal_mul, RCLike.ofReal_ofNat]
  rw [h1, intervalIntegral.integral_mul_const, RCLike.intervalIntegral_ofReal,
    intervalIntegral.integral_const_mul, integral_id]
  have h2 : (2 : ℝ) * ((t ^ 2 - 0 ^ 2) / 2) = t ^ 2 := by ring
  rw [h2, RCLike.ofReal_pow]

private lemma intervalIntegral_three_sq_const (c : 𝕜) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (3 * (s : 𝕜) ^ 2 * c) = (t : 𝕜) ^ 3 * c := by
  have h1 : (fun s : ℝ ↦ 3 * (s : 𝕜) ^ 2 * c) = fun s : ℝ ↦ ((3 * s ^ 2 : ℝ) : 𝕜) * c := by
    ext s; simp only [RCLike.ofReal_mul, RCLike.ofReal_ofNat, RCLike.ofReal_pow]
  rw [h1, intervalIntegral.integral_mul_const, RCLike.intervalIntegral_ofReal,
    intervalIntegral.integral_const_mul, integral_pow]
  have h2 : (3 : ℝ) * ((t ^ (2 + 1) - 0 ^ (2 + 1)) / (((2 : ℕ) : ℝ) + 1)) = t ^ 3 := by
    norm_num; ring
  rw [h2, RCLike.ofReal_pow]

private lemma continuousOn_deriv_eigBranchVal {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) (E : Matrix n n 𝕜) (i : n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hgap3 : 3 * ‖E‖ < eigGap d i) :
    ContinuousOn (deriv (eigBranchVal d E i)) (Set.uIcc (0 : ℝ) t) := by
  let U : Set ℝ := {s : ℝ | 3 * |s| * ‖E‖ < eigGap d i}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hsubU : Set.uIcc (0 : ℝ) t ⊆ U := by
    rw [Set.uIcc_of_le ht.1]
    exact fun s hs ↦ three_mul_abs_lt_of_mem_Icc ht hgap3 (norm_nonneg E) hs
  have hcd : ContDiffOn ℝ ⊤ (eigBranchVal d E i) U :=
    fun s hs ↦ (contDiffAt_eigBranchVal hd E i hs).contDiffWithinAt
  exact (hcd.continuousOn_deriv_of_isOpen hU_open (by simp)).mono hsubU

private lemma intervalIntegrable_deriv_eigBranchVal {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) (E : Matrix n n 𝕜) (i : n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hgap3 : 3 * ‖E‖ < eigGap d i) :
    IntervalIntegrable (deriv (eigBranchVal d E i)) MeasureTheory.volume 0 t :=
  (continuousOn_deriv_eigBranchVal hd E i ht hgap3).intervalIntegrable

private lemma eigBranchVal_integral_eq {d : n → 𝕜} (hd : Pairwise (fun a b ↦ d a ≠ d b))
    (E : Matrix n n 𝕜) (i : n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hgap3 : 3 * ‖E‖ < eigGap d i) :
    eigBranchVal d E i t - d i = ∫ s in (0 : ℝ)..t, deriv (eigBranchVal d E i) s := by
  have hdiff : ∀ s ∈ Set.uIcc (0 : ℝ) t, DifferentiableAt ℝ (eigBranchVal d E i) s := by
    rw [Set.uIcc_of_le ht.1]
    intro s hs
    exact (contDiffAt_eigBranchVal hd E i
      (three_mul_abs_lt_of_mem_Icc ht hgap3 (norm_nonneg E) hs)).differentiableAt (by simp)
  have hint := intervalIntegral.integral_deriv_eq_sub hdiff
    (intervalIntegrable_deriv_eigBranchVal hd E i ht hgap3)
  simpa [eigBranchVal_zero] using hint.symm

omit [Nontrivial n] in
private lemma canonicalCommutatorPartner_eq_of_commutator {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E B : Matrix n n 𝕜}
    (hcomm : E = Matrix.diagonal d * B - B * Matrix.diagonal d) (hB : ∀ j : n, B j j = 0) :
    B = canonicalCommutatorPartner d E := by
  ext a b
  simp only [canonicalCommutatorPartner_apply]
  split_ifs with hab
  · subst hab; exact hB a
  · have hEab := congrFun (congrFun hcomm a) b
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hEab
    rw [hEab, mul_comm (B a b) (d b), ← sub_mul,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hd hab))]

/-- **Section 3.3 first eigenvalue improvement** (general `t ∈ Set.Icc 0 1`, explicit constant
`C₁ = 56 / 9`): under `4 * ‖E‖ ≤ eigGap d i`,
`‖eigBranchVal d E i t - d i - t^2 * B(i, :) E(:, i)‖ ≤ (56 / 9) * t^3 * ‖E‖ * ρ_i^2`. -/
theorem norm_eigBranchVal_cubic_remainder_le {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let B := canonicalCommutatorPartner d E
    ‖eigBranchVal d E i t - d i - (t : 𝕜) ^ 2 * ⟪rowVec B i, colVec E i⟫_𝕜‖ ≤
      (56 / 9) * t ^ 3 * ‖E‖ * (‖E‖ / eigGap d i) ^ 2 := by
  dsimp only
  have hgap3 : 3 * ‖E‖ < eigGap d i := three_mul_lt_eigGap_of_four_mul hd i hgap4
  set B := canonicalCommutatorPartner d E
  set c : 𝕜 := ⟪rowVec B i, colVec E i⟫_𝕜
  have hsub : eigBranchVal d E i t - d i - (t : 𝕜) ^ 2 * c =
      ∫ s in (0 : ℝ)..t, (deriv (eigBranchVal d E i) s - 2 * (s : 𝕜) * c) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_deriv_eigBranchVal hd E i ht hgap3)
      (Continuous.intervalIntegrable (by fun_prop) 0 t),
      ← eigBranchVal_integral_eq hd E i ht hgap3, intervalIntegral_two_mul_const]
  rw [hsub]
  set M : ℝ := (56 / 3) * ‖E‖ * (‖E‖ / eigGap d i) ^ 2
  have hg_int : IntervalIntegrable (fun s : ℝ ↦ M * s ^ 2) MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hle_ae : ∀ᵐ s ∂MeasureTheory.volume,
      s ∈ Set.Ioc (0 : ℝ) t →
        ‖deriv (eigBranchVal d E i) s - 2 * (s : 𝕜) * c‖ ≤ M * s ^ 2 := by
    filter_upwards with s hs
    exact (norm_deriv_eigBranchVal_cubic_remainder_le hd hE i hgap4
      ⟨hs.1.le, hs.2.trans ht.2⟩).trans_eq (by dsimp only [M]; ring)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le ht.1 hle_ae hg_int
  rw [intervalIntegral.integral_const_mul, integral_pow] at hint_le
  exact hint_le.trans_eq (by dsimp only [M]; ring)

/-- **Section 3.3 first eigenvalue improvement** at `t = 1` with explicit constant `C₁ = 56 / 9`:
under `4 * ‖E‖ ≤ eigGap d i`,
`‖eigBranchVal d E i 1 - d i - B(i, :) E(:, i)‖ ≤ (56 / 9) * ‖E‖^3 / eigGap d i^2`. -/
theorem norm_eigBranchVal_one_cubic_remainder_le {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) :
    let B := canonicalCommutatorPartner d E
    ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜‖ ≤
      (56 / 9) * ‖E‖ ^ 3 / eigGap d i ^ 2 := by
  have h := norm_eigBranchVal_cubic_remainder_le hd hE i hgap4 ⟨zero_le_one, le_rfl⟩
  simpa [div_pow] using h.trans_eq (by ring)

/-- **Section 3.3 first eigenvalue improvement** stated for an arbitrary zero-diagonal commutator
partner `B` satisfying `E = Matrix.diagonal d * B - B * Matrix.diagonal d`, with explicit constant
`C₁ = 56 / 9`. -/
theorem norm_eigBranchVal_one_cubic_remainder_le_of_commutator {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E B : Matrix n n 𝕜}
    (hcomm : E = Matrix.diagonal d * B - B * Matrix.diagonal d) (hB : ∀ j : n, B j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) :
    ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜‖ ≤
      (56 / 9) * ‖E‖ ^ 3 / eigGap d i ^ 2 := by
  have hE : ∀ j : n, E j j = 0 := (exists_diagonal_commutator_iff hd E).mp ⟨B, hcomm⟩
  rw [canonicalCommutatorPartner_eq_of_commutator hd hcomm hB]
  exact norm_eigBranchVal_one_cubic_remainder_le hd hE i hgap4

/-- Existential formulation of the Section 3.3 first eigenvalue improvement matching the paper's
quantifier ("where `C₁` is a constant independent from all the quantities involved"). -/
theorem exists_cubic_eigenvalue_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {d : n → 𝕜}, Pairwise (fun a b ↦ d a ≠ d b) →
        ∀ {E : Matrix n n 𝕜}, (∀ j : n, E j j = 0) →
          ∀ (i : n), 4 * ‖E‖ ≤ eigGap d i →
            ‖eigBranchVal d E i 1 - d i -
                ⟪rowVec (canonicalCommutatorPartner d E) i, colVec E i⟫_𝕜‖ ≤
              C₁ * ‖E‖ ^ 3 / eigGap d i ^ 2 :=
  ⟨56 / 9, by norm_num, fun {d} hd {E} hE i hgap4 ↦
    norm_eigBranchVal_one_cubic_remainder_le hd hE i hgap4⟩

/-- Existential commutator-partner formulation of the Section 3.3 first eigenvalue improvement
matching `main.tex` lines 736–742. -/
theorem exists_cubic_eigenvalue_bound_of_commutator :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {d : n → 𝕜}, Pairwise (fun a b ↦ d a ≠ d b) →
        ∀ {E B : Matrix n n 𝕜}, E = Matrix.diagonal d * B - B * Matrix.diagonal d →
          (∀ j : n, B j j = 0) →
            ∀ (i : n), 4 * ‖E‖ ≤ eigGap d i →
              ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜‖ ≤
                C₁ * ‖E‖ ^ 3 / eigGap d i ^ 2 :=
  ⟨56 / 9, by norm_num, fun {d} hd {E B} hcomm hB i hgap4 ↦
    norm_eigBranchVal_one_cubic_remainder_le_of_commutator hd hcomm hB i hgap4⟩

/-- **Section 3.3 second eigenvalue improvement** (general `t ∈ Set.Icc 0 1`, explicit constant
`C₂ = 3379 / 243`): under `4 * ‖E‖ ≤ eigGap d i`,
`‖eigBranchVal d E i t - d i - t^2 * B(i, :) E(:, i) + t^3 * B(i, :) E B(:, i)‖ ≤`
`(3379 / 243) * t^4 * ‖E‖ * ρ_i^3`. -/
theorem norm_eigBranchVal_quartic_remainder_le_of_four_mul {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let B := canonicalCommutatorPartner d E
    ‖eigBranchVal d E i t - d i - (t : 𝕜) ^ 2 * ⟪rowVec B i, colVec E i⟫_𝕜 +
        (t : 𝕜) ^ 3 * ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜‖ ≤
      (3379 / 243) * t ^ 4 * ‖E‖ * (‖E‖ / eigGap d i) ^ 3 := by
  dsimp only
  have hgap3 : 3 * ‖E‖ < eigGap d i := three_mul_lt_eigGap_of_four_mul hd i hgap4
  set B := canonicalCommutatorPartner d E
  set c₁ : 𝕜 := ⟪rowVec B i, colVec E i⟫_𝕜
  set c₂ : 𝕜 := ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜
  have hsub : eigBranchVal d E i t - d i - (t : 𝕜) ^ 2 * c₁ + (t : 𝕜) ^ 3 * c₂ =
      ∫ s in (0 : ℝ)..t,
        (deriv (eigBranchVal d E i) s - (2 * (s : 𝕜) * c₁ - 3 * (s : 𝕜) ^ 2 * c₂)) := by
    have hint1 := intervalIntegrable_deriv_eigBranchVal hd E i ht hgap3
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ 2 * (s : 𝕜) * c₁ - 3 * (s : 𝕜) ^ 2 * c₂)
        MeasureTheory.volume 0 t := Continuous.intervalIntegrable (by fun_prop) 0 t
    have hint2a : IntervalIntegrable (fun s : ℝ ↦ 2 * (s : 𝕜) * c₁) MeasureTheory.volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have hint2b : IntervalIntegrable (fun s : ℝ ↦ 3 * (s : 𝕜) ^ 2 * c₂)
        MeasureTheory.volume 0 t := Continuous.intervalIntegrable (by fun_prop) 0 t
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_sub hint2a hint2b,
      ← eigBranchVal_integral_eq hd E i ht hgap3, intervalIntegral_two_mul_const,
      intervalIntegral_three_sq_const]
    abel
  rw [hsub]
  set M : ℝ := (13516 / 243) * ‖E‖ * (‖E‖ / eigGap d i) ^ 3
  have hg_int : IntervalIntegrable (fun s : ℝ ↦ M * s ^ 3) MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hle_ae : ∀ᵐ s ∂MeasureTheory.volume,
      s ∈ Set.Ioc (0 : ℝ) t →
        ‖deriv (eigBranchVal d E i) s - (2 * (s : 𝕜) * c₁ - 3 * (s : 𝕜) ^ 2 * c₂)‖ ≤
          M * s ^ 3 := by
    filter_upwards with s hs
    exact (norm_deriv_eigBranchVal_quartic_remainder_le hd hE i hgap4
      ⟨hs.1.le, hs.2.trans ht.2⟩).trans_eq (by dsimp only [M]; ring)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le ht.1 hle_ae hg_int
  rw [intervalIntegral.integral_const_mul, integral_pow] at hint_le
  exact hint_le.trans_eq (by dsimp only [M]; ring)

/-- **Section 3.3 second eigenvalue improvement** at `t = 1` with explicit constant
`C₂ = 3379 / 243`: under `4 * ‖E‖ ≤ eigGap d i`,
`‖eigBranchVal d E i 1 - d i - B(i, :) E(:, i) + B(i, :) E B(:, i)‖ ≤`
`(3379 / 243) * ‖E‖^4 / eigGap d i^3`. -/
theorem norm_eigBranchVal_one_quartic_remainder_le {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E : Matrix n n 𝕜} (hE : ∀ j : n, E j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) :
    let B := canonicalCommutatorPartner d E
    ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜 +
        ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜‖ ≤
      (3379 / 243) * ‖E‖ ^ 4 / eigGap d i ^ 3 := by
  have h := norm_eigBranchVal_quartic_remainder_le_of_four_mul hd hE i hgap4 ⟨zero_le_one, le_rfl⟩
  simpa [div_pow] using h.trans_eq (by ring)

/-- **Section 3.3 second eigenvalue improvement** stated for an arbitrary zero-diagonal commutator
partner `B` satisfying `E = Matrix.diagonal d * B - B * Matrix.diagonal d`, with explicit constant
`C₂ = 3379 / 243`. -/
theorem norm_eigBranchVal_one_quartic_remainder_le_of_commutator {d : n → 𝕜}
    (hd : Pairwise (fun a b ↦ d a ≠ d b)) {E B : Matrix n n 𝕜}
    (hcomm : E = Matrix.diagonal d * B - B * Matrix.diagonal d) (hB : ∀ j : n, B j j = 0)
    (i : n) (hgap4 : 4 * ‖E‖ ≤ eigGap d i) :
    ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜 +
        ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜‖ ≤
      (3379 / 243) * ‖E‖ ^ 4 / eigGap d i ^ 3 := by
  have hE : ∀ j : n, E j j = 0 := (exists_diagonal_commutator_iff hd E).mp ⟨B, hcomm⟩
  rw [canonicalCommutatorPartner_eq_of_commutator hd hcomm hB]
  exact norm_eigBranchVal_one_quartic_remainder_le hd hE i hgap4

/-- Existential formulation of the Section 3.3 second eigenvalue improvement matching the paper's
quantifier ("where `C₂` is a constant independent from all the quantities involved"). -/
theorem exists_quartic_eigenvalue_bound :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {d : n → 𝕜}, Pairwise (fun a b ↦ d a ≠ d b) →
        ∀ {E : Matrix n n 𝕜}, (∀ j : n, E j j = 0) →
          ∀ (i : n), 4 * ‖E‖ ≤ eigGap d i →
            let B := canonicalCommutatorPartner d E
            ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜 +
                ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜‖ ≤
              C₂ * ‖E‖ ^ 4 / eigGap d i ^ 3 :=
  ⟨3379 / 243, by norm_num, fun {d} hd {E} hE i hgap4 ↦
    norm_eigBranchVal_one_quartic_remainder_le hd hE i hgap4⟩

/-- Existential commutator-partner formulation of the Section 3.3 second eigenvalue improvement
matching `main.tex` lines 744–750. -/
theorem exists_quartic_eigenvalue_bound_of_commutator :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {d : n → 𝕜}, Pairwise (fun a b ↦ d a ≠ d b) →
        ∀ {E B : Matrix n n 𝕜}, E = Matrix.diagonal d * B - B * Matrix.diagonal d →
          (∀ j : n, B j j = 0) →
            ∀ (i : n), 4 * ‖E‖ ≤ eigGap d i →
              ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜 +
                  ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜‖ ≤
                C₂ * ‖E‖ ^ 4 / eigGap d i ^ 3 :=
  ⟨3379 / 243, by norm_num, fun {d} hd {E B} hcomm hB i hgap4 ↦
    norm_eigBranchVal_one_quartic_remainder_le_of_commutator hd hcomm hB i hgap4⟩

end FurtherImprovements

section UniversalBounds

/-- Universe-polymorphic universal existential formulation of the Section 3.3 first eigenvalue
improvement across all finite nontrivial index types and `RCLike` scalar fields. -/
theorem exists_universal_cubic_eigenvalue_bound.{u, v} :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {n : Type u} {𝕜 : Type v} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
        {d : n → 𝕜}, Pairwise (fun a b ↦ d a ≠ d b) →
        ∀ {E : Matrix n n 𝕜}, (∀ j : n, E j j = 0) →
          ∀ (i : n), 4 * ‖E‖ ≤ eigGap d i →
            ‖eigBranchVal d E i 1 - d i -
                ⟪rowVec (canonicalCommutatorPartner d E) i, colVec E i⟫_𝕜‖ ≤
              C₁ * ‖E‖ ^ 3 / eigGap d i ^ 2 :=
  ⟨56 / 9, by norm_num, fun {n 𝕜} _ _ _ _ {d} hd {E} hE i hgap4 ↦
    norm_eigBranchVal_one_cubic_remainder_le hd hE i hgap4⟩

/-- Universe-polymorphic universal existential commutator-partner formulation of the Section 3.3
first eigenvalue improvement matching `main.tex` lines 736–742. -/
theorem exists_universal_cubic_eigenvalue_bound_of_commutator.{u, v} :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {n : Type u} {𝕜 : Type v} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
        {d : n → 𝕜}, Pairwise (fun a b ↦ d a ≠ d b) →
        ∀ {E B : Matrix n n 𝕜}, E = Matrix.diagonal d * B - B * Matrix.diagonal d →
          (∀ j : n, B j j = 0) →
            ∀ (i : n), 4 * ‖E‖ ≤ eigGap d i →
              ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜‖ ≤
                C₁ * ‖E‖ ^ 3 / eigGap d i ^ 2 :=
  ⟨56 / 9, by norm_num, fun {n 𝕜} _ _ _ _ {d} hd {E B} hcomm hB i hgap4 ↦
    norm_eigBranchVal_one_cubic_remainder_le_of_commutator hd hcomm hB i hgap4⟩

/-- Universe-polymorphic universal existential formulation of the Section 3.3 second eigenvalue
improvement across all finite nontrivial index types and `RCLike` scalar fields. -/
theorem exists_universal_quartic_eigenvalue_bound.{u, v} :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {n : Type u} {𝕜 : Type v} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
        {d : n → 𝕜}, Pairwise (fun a b ↦ d a ≠ d b) →
        ∀ {E : Matrix n n 𝕜}, (∀ j : n, E j j = 0) →
          ∀ (i : n), 4 * ‖E‖ ≤ eigGap d i →
            let B := canonicalCommutatorPartner d E
            ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜 +
                ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜‖ ≤
              C₂ * ‖E‖ ^ 4 / eigGap d i ^ 3 :=
  ⟨3379 / 243, by norm_num, fun {n 𝕜} _ _ _ _ {d} hd {E} hE i hgap4 ↦
    norm_eigBranchVal_one_quartic_remainder_le hd hE i hgap4⟩

/-- Universe-polymorphic universal existential commutator-partner formulation of the Section 3.3
second eigenvalue improvement matching `main.tex` lines 744–750. -/
theorem exists_universal_quartic_eigenvalue_bound_of_commutator.{u, v} :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {n : Type u} {𝕜 : Type v} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nontrivial n]
        {d : n → 𝕜}, Pairwise (fun a b ↦ d a ≠ d b) →
        ∀ {E B : Matrix n n 𝕜}, E = Matrix.diagonal d * B - B * Matrix.diagonal d →
          (∀ j : n, B j j = 0) →
            ∀ (i : n), 4 * ‖E‖ ≤ eigGap d i →
              ‖eigBranchVal d E i 1 - d i - ⟪rowVec B i, colVec E i⟫_𝕜 +
                  ⟪rowVec B i, WithLp.toLp 2 (E *ᵥ (colVec B i).ofLp)⟫_𝕜‖ ≤
                C₂ * ‖E‖ ^ 4 / eigGap d i ^ 3 :=
  ⟨3379 / 243, by norm_num, fun {n 𝕜} _ _ _ _ {d} hd {E B} hcomm hB i hgap4 ↦
    norm_eigBranchVal_one_quartic_remainder_le_of_commutator hd hcomm hB i hgap4⟩

end UniversalBounds

end Papers.arxiv_2602_22084
