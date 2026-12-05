module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Hegde, Jon Cockayne, Chris. J. Oates,
   "Extrapolating from Regularised Solutions for Solving Ill-Conditioned Linear Systems in
   Machine Learning", arXiv:2606.30328 (v1), https://arxiv.org/abs/2606.30328. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Tikhonov-Regularised Linear Systems, Spectral Expansions, and Conditioning

For `arXiv:2606.30328v1` (*Extrapolating from Regularised Solutions for Solving Ill-Conditioned
Linear Systems in Machine Learning* by Disha Hegde, Jon Cockayne, and Chris. J. Oates), this
module formalizes Tikhonov-regularised linear solves, shifted spectral calculus, condition-number
monotonicity, a priori norm bounds, the variational characterization of the smallest eigenvalue, and
higher-order derivatives and spectral bounds for the solution trajectory. All proofs are verified
under standard Lean axioms.

## Main declarations

- **Tikhonov regularised solution**: `tikhonovSol`, `tikhonovSol_def`, `tikhonovSol_zero`,
  `posDef_add_smul_one`, `isUnit_add_smul_one`, `add_smul_one_mulVec_tikhonovSol`,
  `mulVec_tikhonovSol_zero`, `continuousAt_tikhonovSol_zero`, `tendsto_tikhonovSol_zero`,
  `tendsto_tikhonovSol_nhdsWithin_zero`.
- **Shifted spectrum and conditioning**: `isHermitian_add_smul_one`, `eigenvalues₀_add_smul_one`,
  `minEigenvalue_add_smul_one`, `maxEigenvalue_add_smul_one`, `l2CondNumber_posDef_eq`,
  `l2CondNumber_add_smul_one`, `one_le_l2CondNumber_add_smul_one`,
  `l2CondNumber_add_smul_one_le_of_le`, `l2CondNumber_add_smul_one_lt_of_lt`.
- **Norm comparisons and a priori bounds**: `pi_norm_le_euclideanSpace_norm`,
  `euclideanSpace_norm_le_sqrt_mul_pi_norm`, `norm_toLp_tikhonovSol_le`,
  `norm_tikhonovSol_le_inv_minEigenvalue_mul_norm_two`.
- **Variational smallest-eigenvalue bounds**: `isLeast_norm_toEuclideanLin_unitSphere`,
  `isGreatest_inv_norm_toEuclideanLin_unitSphere`, `minEigenvalue_eq_sInf_unitSphere`,
  `inv_minEigenvalue_eq_sSup_unitSphere`, `minEigenvalue_le_inf'_norm_toEuclideanLin`,
  `sup'_inv_norm_toEuclideanLin_le_inv_minEigenvalue`.
- **Spectral expansion, smoothness, and $n$-th derivative bounds**:
  `posDef_add_smul_one_of_gt_neg_minEigenvalue`, `pow_inv_add_smul_one_mulVec_apply_eq_sum`,
  `tikhonovSol_apply_eq_sum`, `contDiffOn_tikhonovSol_apply_Ioi`, `contDiffOn_tikhonovSol_apply`,
  `iteratedDerivWithin_tikhonovSol_apply`, `norm_toLp_pow_inv_add_smul_one_mulVec_le`,
  `abs_pow_inv_add_smul_one_mulVec_apply_le`.

## Source correspondence

- `01_introduction.tex`:
  - Eq. `\eqref{eq: tik}` (lines 6–9): `tikhonovSol`, `posDef_add_smul_one`,
    `add_smul_one_mulVec_tikhonovSol`, `mulVec_tikhonovSol_zero`, `tendsto_tikhonovSol_zero`.
  - Line 11: conditioning monotonicity `l2CondNumber_add_smul_one_le_of_le` and
    `l2CondNumber_add_smul_one_lt_of_lt`.
- `02_methodology.tex`:
  - Lines 9–12: `pi_norm_le_euclideanSpace_norm`, `euclideanSpace_norm_le_sqrt_mul_pi_norm`,
    `l2CondNumber_posDef_eq`, `l2CondNumber_add_smul_one`.
  - Eq. `\eqref{eq: num er 2}` (line 143): `norm_toLp_tikhonovSol_le` and
    `norm_tikhonovSol_le_inv_minEigenvalue_mul_norm_two`.
  - Lines 183–188: `isLeast_norm_toEuclideanLin_unitSphere`,
    `isGreatest_inv_norm_toEuclideanLin_unitSphere`, `minEigenvalue_eq_sInf_unitSphere`,
    `inv_minEigenvalue_eq_sSup_unitSphere`, `minEigenvalue_le_inf'_norm_toEuclideanLin`,
    `sup'_inv_norm_toEuclideanLin_le_inv_minEigenvalue`.
- `A2_proofs.tex`:
  - Lines 90–111: `pow_inv_add_smul_one_mulVec_apply_eq_sum`, `tikhonovSol_apply_eq_sum`,
    `contDiffOn_tikhonovSol_apply`, `iteratedDerivWithin_tikhonovSol_apply`,
    `norm_toLp_pow_inv_add_smul_one_mulVec_le`, `abs_pow_inv_add_smul_one_mulVec_apply_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2606_30328

/-! ### 1. Tikhonov Regularised Solution -/

section TikhonovSolution

/-- The Tikhonov-regularised solution `(A + σ I)⁻¹ b` to the linear system `A x = b`. -/
noncomputable def tikhonovSol {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (σ : ℝ) : Fin d → ℝ :=
  (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ b

/-- Definitional expansion of `tikhonovSol`. -/
theorem tikhonovSol_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (σ : ℝ) :
    tikhonovSol A b σ = (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ b :=
  rfl

/-- At `σ = 0`, `tikhonovSol A b 0` equals the unregularised solution `A⁻¹ *ᵥ b`. -/
@[simp]
theorem tikhonovSol_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    tikhonovSol A b 0 = A⁻¹ *ᵥ b := by
  simp [tikhonovSol_def]

/-- Adding a nonnegative scalar multiple of the identity preserves positive definiteness. -/
theorem posDef_add_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ : ℝ}
    (hσ : 0 ≤ σ) : (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  hA.add_posSemidef (Matrix.PosSemidef.one.smul hσ)

/-- For positive-definite `A` and `0 ≤ σ`, the shifted matrix `A + σ I` is invertible. -/
theorem isUnit_add_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ : ℝ}
    (hσ : 0 ≤ σ) : IsUnit (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  (posDef_add_smul_one hA hσ).isUnit

/-- For positive-definite `A` and `0 ≤ σ`, `tikhonovSol A b σ` solves `(A + σ I) x = b`. -/
theorem add_smul_one_mulVec_tikhonovSol {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b : Fin d → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ tikhonovSol A b σ = b := by
  rw [tikhonovSol_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_add_smul_one hA hσ)),
    Matrix.one_mulVec]

/-- For positive-definite `A`, `tikhonovSol A b 0` solves `A x = b`. -/
theorem mulVec_tikhonovSol_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b : Fin d → ℝ) : A *ᵥ tikhonovSol A b 0 = b := by
  simpa using add_smul_one_mulVec_tikhonovSol hA b le_rfl

/-- For positive-definite `A`, the Tikhonov trajectory `σ ↦ tikhonovSol A b σ` is continuous at
`σ = 0`. -/
theorem continuousAt_tikhonovSol_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b : Fin d → ℝ) : ContinuousAt (tikhonovSol A b) 0 := by
  have hshift : Continuous (fun σ : ℝ ↦ A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hdet0 : (A + (0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
    simpa using hA.det_pos.ne'
  have hinv_eq : (fun σ : ℝ ↦ (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) =
      fun σ : ℝ ↦ ((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).det)⁻¹ •
        (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).adjugate := by
    ext σ i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hinv : ContinuousAt (fun σ : ℝ ↦ (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) 0 := by
    rw [hinv_eq]
    exact (hshift.matrix_det.continuousAt.inv₀ hdet0).smul hshift.matrix_adjugate.continuousAt
  have hmul : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M *ᵥ b) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hcomp : tikhonovSol A b =
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M *ᵥ b) ∘
        (fun σ : ℝ ↦ (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) := rfl
  rw [hcomp]
  exact hmul.continuousAt.comp hinv

/-- As `σ → 0`, `tikhonovSol A b σ` converges to the unregularised solution `A⁻¹ *ᵥ b`. -/
theorem tendsto_tikhonovSol_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b : Fin d → ℝ) : Tendsto (tikhonovSol A b) (𝓝 0) (𝓝 (A⁻¹ *ᵥ b)) := by
  simpa only [tikhonovSol_zero] using (continuousAt_tikhonovSol_zero hA b).tendsto

/-- As `σ → 0⁺`, `tikhonovSol A b σ` converges to `A⁻¹ *ᵥ b`. -/
theorem tendsto_tikhonovSol_nhdsWithin_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : Fin d → ℝ) :
    Tendsto (tikhonovSol A b) (𝓝[≥] 0) (𝓝 (A⁻¹ *ᵥ b)) :=
  (tendsto_tikhonovSol_zero hA b).mono_left nhdsWithin_le_nhds

end TikhonovSolution

/-! ### 2. Shifted Spectrum, Condition Number, and Conditioning Monotonicity -/

section ShiftedSpectrum

/-- Shifting a real symmetric matrix `A` by `σ I` preserves symmetry (`IsHermitian`). -/
theorem isHermitian_add_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (σ : ℝ) : (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
  hA.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all σ))

/-- Shifting a real symmetric matrix `A` by `σ I` shifts every decreasingly sorted eigenvalue
by `σ`. -/
theorem eigenvalues₀_add_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (σ : ℝ) (k : Fin (Fintype.card (Fin d))) :
    (isHermitian_add_smul_one hA σ).eigenvalues₀ k = hA.eigenvalues₀ k + σ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set w := hT.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ i,
      (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (w i) =
        (hA.eigenvalues₀ i + σ) • w i := by
    intro i
    have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (w i) = w i := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hT.apply_eigenvectorBasis finrank_euclideanSpace i, hone]
    dsimp only [w, Matrix.IsHermitian.eigenvalues₀]
    rw [RCLike.ofReal_real_eq_id, id_eq, add_smul]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_add_smul_one hA σ))
    finrank_euclideanSpace w (μ := fun i ↦ hA.eigenvalues₀ i + σ)
    (fun _ _ hij ↦ by simpa only [add_le_add_iff_right] using hA.eigenvalues₀_antitone hij) hw
  simpa only [Matrix.IsHermitian.eigenvalues₀] using congrFun heq k

/-- Shifting a nonempty real symmetric matrix `A` by `σ I` shifts `minEigenvalue` by `σ`. -/
theorem minEigenvalue_add_smul_one {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (σ : ℝ) :
    (isHermitian_add_smul_one hA σ).minEigenvalue = hA.minEigenvalue + σ := by
  rw [Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
    Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last, eigenvalues₀_add_smul_one]

/-- Shifting a nonempty real symmetric matrix `A` by `σ I` shifts `maxEigenvalue` by `σ`. -/
theorem maxEigenvalue_add_smul_one {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (σ : ℝ) :
    (isHermitian_add_smul_one hA σ).maxEigenvalue = hA.maxEigenvalue + σ := by
  rw [Matrix.IsHermitian.maxEigenvalue_def, Matrix.IsHermitian.maxEigenvalue_def,
    eigenvalues₀_add_smul_one]

/-- For a positive-definite real matrix on `Fin d` (`d ≠ 0`), the `ℓ₂` condition number equals
`λ_max(A) / λ_min(A)`. -/
theorem l2CondNumber_posDef_eq {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    A.l2CondNumber = hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue := by
  rw [Matrix.l2CondNumber_def, hA.l2_opNorm_mul_l2_opNorm_inv]

/-- For positive-definite `A` and `0 ≤ σ`, the `ℓ₂` condition number of `A + σ I` equals
`(λ_max(A) + σ) / (λ_min(A) + σ)`. -/
theorem l2CondNumber_add_smul_one {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {σ : ℝ} (hσ : 0 ≤ σ) :
    (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber =
      (hA.isHermitian.maxEigenvalue + σ) / (hA.isHermitian.minEigenvalue + σ) := by
  rw [l2CondNumber_posDef_eq (posDef_add_smul_one hA hσ), minEigenvalue_add_smul_one,
    maxEigenvalue_add_smul_one]

/-- For positive-definite `A` (`d ≠ 0`) and `0 ≤ σ`, `1 ≤ (A + σ I).l2CondNumber`. -/
theorem one_le_l2CondNumber_add_smul_one {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {σ : ℝ} (hσ : 0 ≤ σ) :
    1 ≤ (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber :=
  Matrix.one_le_l2CondNumber (isUnit_add_smul_one hA hσ)

/-- Conditioning improves monotonically with the nugget: if `0 ≤ σ₁ ≤ σ₂`, then
`(A + σ₂ I).l2CondNumber ≤ (A + σ₁ I).l2CondNumber`. -/
theorem l2CondNumber_add_smul_one_le_of_le {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {σ₁ σ₂ : ℝ} (h1 : 0 ≤ σ₁) (h12 : σ₁ ≤ σ₂) :
    (A + σ₂ • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber ≤
      (A + σ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber := by
  have h2 : 0 ≤ σ₂ := h1.trans h12
  rw [l2CondNumber_add_smul_one hA h2, l2CondNumber_add_smul_one hA h1]
  have hm : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hle : hA.isHermitian.minEigenvalue ≤ hA.isHermitian.maxEigenvalue :=
    hA.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hm h2) (add_pos_of_pos_of_nonneg hm h1)]
  have hnonneg :
      0 ≤ (hA.isHermitian.maxEigenvalue - hA.isHermitian.minEigenvalue) * (σ₂ - σ₁) :=
    mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h12)
  linarith

/-- Strict conditioning monotonicity: when `λ_min(A) < λ_max(A)` and `0 ≤ σ₁ < σ₂`,
`(A + σ₂ I).l2CondNumber < (A + σ₁ I).l2CondNumber`. -/
theorem l2CondNumber_add_smul_one_lt_of_lt {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hlt : hA.isHermitian.minEigenvalue < hA.isHermitian.maxEigenvalue)
    {σ₁ σ₂ : ℝ} (h1 : 0 ≤ σ₁) (h12 : σ₁ < σ₂) :
    (A + σ₂ • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber <
      (A + σ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).l2CondNumber := by
  have h2 : 0 ≤ σ₂ := h1.trans h12.le
  rw [l2CondNumber_add_smul_one hA h2, l2CondNumber_add_smul_one hA h1]
  have hm : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  rw [div_lt_div_iff₀ (add_pos_of_pos_of_nonneg hm h2) (add_pos_of_pos_of_nonneg hm h1)]
  have hpos :
      0 < (hA.isHermitian.maxEigenvalue - hA.isHermitian.minEigenvalue) * (σ₂ - σ₁) :=
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h12)
  linarith

end ShiftedSpectrum

/-! ### 3. Norm Comparisons and A Priori Bounds on `tikhonovSol` -/

section NormBounds

/-- The `ℓ_∞` sup norm on `Fin d → ℝ` is at most the Euclidean `ℓ_2` norm. -/
theorem pi_norm_le_euclideanSpace_norm {d : ℕ} (x : Fin d → ℝ) :
    ‖x‖ ≤ ‖WithLp.toLp 2 x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- The Euclidean `ℓ_2` norm on `Fin d → ℝ` is at most `√d` times the `ℓ_∞` sup norm. -/
theorem euclideanSpace_norm_le_sqrt_mul_pi_norm {d : ℕ} (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt d * ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt d * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _ : Fin d, ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq

/-- A priori `ℓ_2` norm bound: `‖x_σ‖₂ ≤ (λ_min(A) + σ)⁻¹ * ‖b‖₂` for `A.PosDef`, `0 ≤ σ`. -/
theorem norm_toLp_tikhonovSol_le {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : Fin d → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖WithLp.toLp 2 (tikhonovSol A b σ)‖ ≤
      (hA.isHermitian.minEigenvalue + σ)⁻¹ * ‖WithLp.toLp 2 b‖ := by
  have hM := posDef_add_smul_one hA hσ
  have hlin :
      WithLp.toLp 2 (tikhonovSol A b σ) =
        (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin (WithLp.toLp 2 b) := by
    rfl
  rw [hlin, ← minEigenvalue_add_smul_one hA.isHermitian σ]
  exact hM.norm_toEuclideanLin_inv_le (WithLp.toLp 2 b)

/-- A priori `ℓ_∞` norm bound: `‖x_σ‖_∞ ≤ λ_min(A)⁻¹ * ‖b‖₂` for `A.PosDef`, `0 ≤ σ`. -/
theorem norm_tikhonovSol_le_inv_minEigenvalue_mul_norm_two {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖tikhonovSol A b σ‖ ≤ hA.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 b‖ := by
  have hinv : (hA.isHermitian.minEigenvalue + σ)⁻¹ ≤ hA.isHermitian.minEigenvalue⁻¹ :=
    inv_anti₀ hA.minEigenvalue_pos (le_add_of_nonneg_right hσ)
  exact (pi_norm_le_euclideanSpace_norm _).trans
    ((norm_toLp_tikhonovSol_le hA b hσ).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)))

end NormBounds

/-! ### 4. Variational Characterization of `λ_min(M)⁻¹` -/

section VariationalMinEigenvalue

/-- On the Euclidean unit sphere, `‖M v‖₂` attains its minimum value `λ_min(M)` for `M.PosDef`. -/
theorem isLeast_norm_toEuclideanLin_unitSphere {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    IsLeast {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ r = ‖M.toEuclideanLin v‖}
      hM.isHermitian.minEigenvalue := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  set k₀ : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set v₀ := hT.eigenvectorBasis finrank_euclideanSpace k₀
  have hv₀_norm : ‖v₀‖ = 1 :=
    (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 k₀
  have hv₀_eig : M.toEuclideanLin v₀ = hM.isHermitian.minEigenvalue • v₀ := by
    rw [Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    exact hT.apply_eigenvectorBasis finrank_euclideanSpace k₀
  have hmem : hM.isHermitian.minEigenvalue ∈
      {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ r = ‖M.toEuclideanLin v‖} := by
    refine ⟨v₀, hv₀_norm, ?_⟩
    rw [hv₀_eig, norm_smul, Real.norm_of_nonneg hM.minEigenvalue_pos.le, hv₀_norm, mul_one]
  refine ⟨hmem, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hlow := hM.posSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin v
  simpa only [← Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last, hv, mul_one] using hlow

/-- On the Euclidean unit sphere, `‖M v‖₂⁻¹` attains its maximum value `λ_min(M)⁻¹` for
`M.PosDef`. -/
theorem isGreatest_inv_norm_toEuclideanLin_unitSphere {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    IsGreatest {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ r = ‖M.toEuclideanLin v‖⁻¹}
      hM.isHermitian.minEigenvalue⁻¹ := by
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := (isLeast_norm_toEuclideanLin_unitSphere hM).1
  refine ⟨⟨v₀, hv₀, by rw [← hv₀_eq]⟩, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  exact inv_anti₀ hM.minEigenvalue_pos
    ((isLeast_norm_toEuclideanLin_unitSphere hM).2 ⟨v, hv, rfl⟩)

/-- Infimum characterization `λ_min(M) = inf_{‖v‖₂ = 1} ‖M v‖₂` for `M.PosDef`. -/
theorem minEigenvalue_eq_sInf_unitSphere {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) :
    hM.isHermitian.minEigenvalue =
      sInf {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ r = ‖M.toEuclideanLin v‖} :=
  (isLeast_norm_toEuclideanLin_unitSphere hM).csInf_eq.symm

/-- Variational supremum identity `λ_min(M)⁻¹ = sup_{‖v‖₂ = 1} ‖M v‖₂⁻¹` for `M.PosDef`. -/
theorem inv_minEigenvalue_eq_sSup_unitSphere {d : ℕ} [NeZero d] {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) :
    hM.isHermitian.minEigenvalue⁻¹ =
      sSup {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ r = ‖M.toEuclideanLin v‖⁻¹} :=
  (isGreatest_inv_norm_toEuclideanLin_unitSphere hM).csSup_eq.symm

/-- Finite-sample estimator upper bound on `λ_min(M)`: `λ_min(M) ≤ min_{v ∈ V} ‖M v‖₂` for any
nonempty finite set `V` of unit vectors. -/
theorem minEigenvalue_le_inf'_norm_toEuclideanLin {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) {V : Finset (EuclideanSpace ℝ (Fin d))}
    (hV : V.Nonempty) (hV_norm : ∀ v ∈ V, ‖v‖ = 1) :
    hM.isHermitian.minEigenvalue ≤ V.inf' hV (fun v ↦ ‖M.toEuclideanLin v‖) :=
  Finset.le_inf' hV _ fun v hv ↦
    (isLeast_norm_toEuclideanLin_unitSphere hM).2 ⟨v, hV_norm v hv, rfl⟩

/-- Finite-sample estimator lower bound on `λ_min(M)⁻¹`: `max_{v ∈ V} ‖M v‖₂⁻¹ ≤ λ_min(M)⁻¹` for
any nonempty finite set `V` of unit vectors. -/
theorem sup'_inv_norm_toEuclideanLin_le_inv_minEigenvalue {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) {V : Finset (EuclideanSpace ℝ (Fin d))}
    (hV : V.Nonempty) (hV_norm : ∀ v ∈ V, ‖v‖ = 1) :
    V.sup' hV (fun v ↦ ‖M.toEuclideanLin v‖⁻¹) ≤ hM.isHermitian.minEigenvalue⁻¹ :=
  Finset.sup'_le hV _ fun v hv ↦
    (isGreatest_inv_norm_toEuclideanLin_unitSphere hM).2 ⟨v, hV_norm v hv, rfl⟩

end VariationalMinEigenvalue

/-! ### 5. Spectral Expansion, Smoothness, Higher Derivatives, and Spectral Bound -/

section SpectralExpansionAndDerivatives

/-- For positive-definite `A` (`d ≠ 0`) and `σ > -λ_min(A)`, the shifted matrix `A + σ I` remains
positive definite. -/
theorem posDef_add_smul_one_of_gt_neg_minEigenvalue {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ : ℝ}
    (hσ : -hA.isHermitian.minEigenvalue < σ) :
    (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  refine (isHermitian_add_smul_one hA.isHermitian σ).posDef_iff_minEigenvalue_pos.mpr ?_
  rw [minEigenvalue_add_smul_one hA.isHermitian σ]
  linarith

private lemma pow_inv_add_smul_one_mulVec_eigenvectorBasis {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {σ : ℝ}
    (hne : ∀ k : Fin d, hA.isHermitian.eigenvalues k + σ ≠ 0)
    (hunit : IsUnit (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (k : Fin d) (m : ℕ) :
    ((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ m) *ᵥ
        (hA.isHermitian.eigenvectorBasis k).ofLp =
      ((hA.isHermitian.eigenvalues k + σ)⁻¹ ^ m) •
        (hA.isHermitian.eigenvectorBasis k).ofLp := by
  set M := A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)
  set v := (hA.isHermitian.eigenvectorBasis k).ofLp
  have hMv : M *ᵥ v = (hA.isHermitian.eigenvalues k + σ) • v := by
    change (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hA.isHermitian.mulVec_eigenvectorBasis k, add_smul]
  have hMinv : M⁻¹ *ᵥ v = (hA.isHermitian.eigenvalues k + σ)⁻¹ • v := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
    have hid : v = M⁻¹ *ᵥ (M *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    rw [hMv, Matrix.mulVec_smul] at hid
    calc
      M⁻¹ *ᵥ v = ((hA.isHermitian.eigenvalues k + σ)⁻¹ *
          (hA.isHermitian.eigenvalues k + σ)) • (M⁻¹ *ᵥ v) := by
        rw [inv_mul_cancel₀ (hne k), one_smul]
      _ = (hA.isHermitian.eigenvalues k + σ)⁻¹ •
          ((hA.isHermitian.eigenvalues k + σ) • (M⁻¹ *ᵥ v)) := (smul_smul _ _ (M⁻¹ *ᵥ v)).symm
      _ = (hA.isHermitian.eigenvalues k + σ)⁻¹ • v := by rw [← hid]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hMinv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']

private lemma pow_inv_add_smul_one_mulVec_apply_eq_sum_aux {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ) {σ : ℝ}
    (hne : ∀ k : Fin d, hA.isHermitian.eigenvalues k + σ ≠ 0)
    (hunit : IsUnit (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (m : ℕ) (i : Fin d) :
    (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ m) *ᵥ b) i =
      ∑ k : Fin d,
        (inner ℝ (hA.isHermitian.eigenvectorBasis k) (WithLp.toLp 2 b) *
          (hA.isHermitian.eigenvectorBasis k).ofLp i) *
          ((hA.isHermitian.eigenvalues k + σ)⁻¹) ^ m := by
  set e := hA.isHermitian.eigenvectorBasis
  have hb_lp : WithLp.toLp 2 b = ∑ k : Fin d, inner ℝ (e k) (WithLp.toLp 2 b) • e k :=
    (e.sum_repr' (WithLp.toLp 2 b)).symm
  have hb : b = ∑ k : Fin d, inner ℝ (e k) (WithLp.toLp 2 b) • (e k).ofLp := by
    have := congrArg WithLp.ofLp hb_lp
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using this
  conv_lhs => rw [hb]
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_inv_add_smul_one_mulVec_eigenvectorBasis hA hne hunit k m, Pi.smul_apply, smul_eq_mul]
  ring

/-- Spectral expansion of `((A + σ I)⁻¹ ^ (m + 1)) *ᵥ b` in the orthonormal eigenbasis of `A`
for `A.PosDef` and `0 ≤ σ`. -/
theorem pow_inv_add_smul_one_mulVec_apply_eq_sum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : Fin d → ℝ) (m : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (i : Fin d) :
    (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (m + 1)) *ᵥ b) i =
      ∑ k : Fin d,
        (inner ℝ (hA.isHermitian.eigenvectorBasis k) (WithLp.toLp 2 b) *
          (hA.isHermitian.eigenvectorBasis k).ofLp i) *
          ((hA.isHermitian.eigenvalues k + σ)⁻¹) ^ (m + 1) :=
  pow_inv_add_smul_one_mulVec_apply_eq_sum_aux hA b
    (fun k ↦ (add_pos_of_pos_of_nonneg (hA.eigenvalues_pos k) hσ).ne')
    (isUnit_add_smul_one hA hσ) (m + 1) i

/-- Spectral expansion of the Tikhonov solution `tikhonovSol A b σ` in the orthonormal eigenbasis
of `A` for `A.PosDef` and `0 ≤ σ`. -/
theorem tikhonovSol_apply_eq_sum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b : Fin d → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (i : Fin d) :
    tikhonovSol A b σ i =
      ∑ k : Fin d,
        (inner ℝ (hA.isHermitian.eigenvectorBasis k) (WithLp.toLp 2 b) *
          (hA.isHermitian.eigenvectorBasis k).ofLp i) *
          (hA.isHermitian.eigenvalues k + σ)⁻¹ := by
  simpa only [tikhonovSol_def, zero_add, pow_one] using
    pow_inv_add_smul_one_mulVec_apply_eq_sum hA b 0 hσ i

private lemma tikhonovSol_apply_eq_sum_Ioi {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : Fin d → ℝ) {σ : ℝ} (hσ : -hA.isHermitian.minEigenvalue < σ)
    (i : Fin d) :
    tikhonovSol A b σ i =
      ∑ k : Fin d,
        (inner ℝ (hA.isHermitian.eigenvectorBasis k) (WithLp.toLp 2 b) *
          (hA.isHermitian.eigenvectorBasis k).ofLp i) *
          (hA.isHermitian.eigenvalues k + σ)⁻¹ := by
  have hne : ∀ k : Fin d, hA.isHermitian.eigenvalues k + σ ≠ 0 := fun k ↦ by
    have hle := hA.isHermitian.minEigenvalue_le_eigenvalues k
    linarith
  have hunit := (posDef_add_smul_one_of_gt_neg_minEigenvalue hA hσ).isUnit
  simpa only [tikhonovSol_def, pow_one] using
    pow_inv_add_smul_one_mulVec_apply_eq_sum_aux hA b hne hunit 1 i

/-- On the open ray `(-λ_min(A), ∞)`, each coordinate `σ ↦ tikhonovSol A b σ i` is `C^m` for every
`m : WithTop ℕ∞`. -/
theorem contDiffOn_tikhonovSol_apply_Ioi {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : Fin d → ℝ) (i : Fin d) (m : WithTop ℕ∞) :
    ContDiffOn ℝ m (fun σ ↦ tikhonovSol A b σ i) (Ioi (-hA.isHermitian.minEigenvalue)) := by
  let g : ℝ → ℝ := fun σ ↦
    ∑ k : Fin d,
      (inner ℝ (hA.isHermitian.eigenvectorBasis k) (WithLp.toLp 2 b) *
        (hA.isHermitian.eigenvectorBasis k).ofLp i) *
        (hA.isHermitian.eigenvalues k + σ)⁻¹
  have hg : ContDiffOn ℝ m g (Ioi (-hA.isHermitian.minEigenvalue)) := by
    refine ContDiffOn.sum fun k _ ↦ ContDiffOn.mul contDiffOn_const ?_
    refine (contDiffOn_const.add contDiffOn_id).inv fun σ hσ ↦ ?_
    have hle := hA.isHermitian.minEigenvalue_le_eigenvalues k
    dsimp only [id_eq]
    linarith [mem_Ioi.mp hσ]
  exact hg.congr fun σ hσ ↦ tikhonovSol_apply_eq_sum_Ioi hA b (mem_Ioi.mp hσ) i

/-- On `[0, ∞)`, each coordinate `σ ↦ tikhonovSol A b σ i` is `C^m` for every
`m : WithTop ℕ∞`. -/
theorem contDiffOn_tikhonovSol_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (b : Fin d → ℝ) (i : Fin d) (m : WithTop ℕ∞) :
    ContDiffOn ℝ m (fun σ ↦ tikhonovSol A b σ i) (Ici 0) := by
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  refine (contDiffOn_tikhonovSol_apply_Ioi hA b i m).mono fun σ hσ ↦ ?_
  have hmin := hA.minEigenvalue_pos
  exact mem_Ioi.mpr (by linarith [mem_Ici.mp hσ])

private lemma iteratedDeriv_add_inv (c : ℝ) (n : ℕ) {s : ℝ} (hs : c + s ≠ 0) :
    iteratedDeriv n (fun t : ℝ ↦ (c + t)⁻¹) s =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * ((c + s)⁻¹) ^ (n + 1) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hU : IsOpen {t : ℝ | c + t ≠ 0} := isOpen_ne.preimage (continuous_const.add continuous_id)
    have hev : iteratedDeriv n (fun t : ℝ ↦ (c + t)⁻¹) =ᶠ[𝓝 s]
        fun t : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * ((c + t)⁻¹) ^ (n + 1) := by
      filter_upwards [hU.mem_nhds hs] with t ht
      exact ih ht
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (c + t)⁻¹) (-(1 : ℝ) / (c + s) ^ 2) s :=
      ((hasDerivAt_id s).const_add c).inv hs
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((c + t)⁻¹) ^ (n + 1))
        ((↑(n + 1) : ℝ) * ((c + s)⁻¹) ^ n * (-(1 : ℝ) / (c + s) ^ 2)) s := by
      simpa only [Nat.add_sub_cancel] using hd1.fun_pow (n + 1)
    have hd3 : HasDerivAt
        (fun t : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * ((c + t)⁻¹) ^ (n + 1))
        ((-1 : ℝ) ^ n * (n.factorial : ℝ) *
          ((↑(n + 1) : ℝ) * ((c + s)⁻¹) ^ n * (-(1 : ℝ) / (c + s) ^ 2))) s :=
      hd2.const_mul ((-1 : ℝ) ^ n * (n.factorial : ℝ))
    rw [hd3.deriv, pow_succ (-1 : ℝ) n, Nat.factorial_succ]
    push_cast
    rw [pow_succ _ (n + 1), div_eq_mul_inv, ← inv_pow]
    ring

/-- Exact `n`-th derivative of the Tikhonov coordinate trajectory on `[0, ∞)`:
`(d^n / dσ^n) [x_σ]_i = (-1)^n n! [ (A + σ I)^{-(n+1)} b ]_i`. -/
theorem iteratedDerivWithin_tikhonovSol_apply {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ) (i : Fin d)
    (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    iteratedDerivWithin n (fun s ↦ tikhonovSol A b s i) (Ici 0) σ =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) *
        (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (n + 1)) *ᵥ b) i := by
  have hmem : σ ∈ Ioi (-hA.isHermitian.minEigenvalue) := by
    have hmin := hA.minEigenvalue_pos
    exact mem_Ioi.mpr (by linarith)
  have hcd : ContDiffAt ℝ n (fun s ↦ tikhonovSol A b s i) σ :=
    (contDiffOn_tikhonovSol_apply_Ioi hA b i n).contDiffAt (isOpen_Ioi.mem_nhds hmem)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd hσ]
  let g : ℝ → ℝ := fun s ↦
    ∑ k : Fin d,
      (inner ℝ (hA.isHermitian.eigenvectorBasis k) (WithLp.toLp 2 b) *
        (hA.isHermitian.eigenvectorBasis k).ofLp i) *
        (hA.isHermitian.eigenvalues k + s)⁻¹
  have hev : (fun s ↦ tikhonovSol A b s i) =ᶠ[𝓝 σ] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hmem] with s hs
    exact tikhonovSol_apply_eq_sum_Ioi hA b (mem_Ioi.mp hs) i
  rw [hev.iteratedDeriv_eq n]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin d)), ContDiffAt ℝ n
      (fun s ↦ (inner ℝ (hA.isHermitian.eigenvectorBasis k) (WithLp.toLp 2 b) *
        (hA.isHermitian.eigenvectorBasis k).ofLp i) *
        (hA.isHermitian.eigenvalues k + s)⁻¹) σ := by
    intro k _
    refine ContDiffAt.mul contDiffAt_const ?_
    refine (contDiffAt_const.add contDiffAt_id).inv ?_
    exact (add_pos_of_pos_of_nonneg (hA.eigenvalues_pos k) hσ).ne'
  rw [iteratedDeriv_fun_sum hterm]
  simp_rw [iteratedDeriv_const_mul_field]
  have hsum : (∑ k : Fin d,
      (inner ℝ (hA.isHermitian.eigenvectorBasis k) (WithLp.toLp 2 b) *
        (hA.isHermitian.eigenvectorBasis k).ofLp i) *
        iteratedDeriv n (fun s ↦ (hA.isHermitian.eigenvalues k + s)⁻¹) σ) =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) *
        ∑ k : Fin d,
          (inner ℝ (hA.isHermitian.eigenvectorBasis k) (WithLp.toLp 2 b) *
            (hA.isHermitian.eigenvectorBasis k).ofLp i) *
            ((hA.isHermitian.eigenvalues k + σ)⁻¹) ^ (n + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_add_inv (hA.isHermitian.eigenvalues k) n
      (add_pos_of_pos_of_nonneg (hA.eigenvalues_pos k) hσ).ne']
    ring
  rw [hsum, pow_inv_add_smul_one_mulVec_apply_eq_sum hA b n hσ i]

/-- Euclidean norm bound on iterated inverse actions:
`‖(A + σ I)^{-m} b‖₂ ≤ (λ_min(A) + σ)^{-m} * ‖b‖₂`. -/
theorem norm_toLp_pow_inv_add_smul_one_mulVec_le {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ) (m : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    ‖WithLp.toLp 2 (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ m) *ᵥ b)‖ ≤
      (hA.isHermitian.minEigenvalue + σ)⁻¹ ^ m * ‖WithLp.toLp 2 b‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hM := posDef_add_smul_one hA hσ
    have hstep :
        ‖WithLp.toLp 2 (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (m + 1)) *ᵥ b)‖ ≤
          (hA.isHermitian.minEigenvalue + σ)⁻¹ *
            ‖WithLp.toLp 2 (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ m) *ᵥ b)‖ := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hlin :
          WithLp.toLp 2 ((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ
            (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ m) *ᵥ b)) =
            (A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin
              (WithLp.toLp 2 (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ m) *ᵥ b)) :=
        rfl
      rw [hlin, ← minEigenvalue_add_smul_one hA.isHermitian σ]
      exact hM.norm_toEuclideanLin_inv_le _
    have hinv_nn : 0 ≤ (hA.isHermitian.minEigenvalue + σ)⁻¹ :=
      inv_nonneg.mpr (add_nonneg hA.minEigenvalue_pos.le hσ)
    calc
      ‖WithLp.toLp 2 (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (m + 1)) *ᵥ b)‖
          ≤ (hA.isHermitian.minEigenvalue + σ)⁻¹ *
              ‖WithLp.toLp 2 (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ m) *ᵥ b)‖ := hstep
      _ ≤ (hA.isHermitian.minEigenvalue + σ)⁻¹ *
            ((hA.isHermitian.minEigenvalue + σ)⁻¹ ^ m * ‖WithLp.toLp 2 b‖) :=
          mul_le_mul_of_nonneg_left ih hinv_nn
      _ = (hA.isHermitian.minEigenvalue + σ)⁻¹ ^ (m + 1) * ‖WithLp.toLp 2 b‖ := by
          rw [pow_succ', mul_assoc]

/-- Coordinatewise spectral bound for the `(n + 1)`-th inverse power:
`|[(A + σ I)^{-(n+1)} b]_i| ≤ λ_min(A)^{-(n+1)} * ‖b‖₂`. -/
theorem abs_pow_inv_add_smul_one_mulVec_apply_le {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ) (n : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (i : Fin d) :
    |(((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (n + 1)) *ᵥ b) i| ≤
      hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) * ‖WithLp.toLp 2 b‖ := by
  have hinv_le : (hA.isHermitian.minEigenvalue + σ)⁻¹ ≤ hA.isHermitian.minEigenvalue⁻¹ :=
    inv_anti₀ hA.minEigenvalue_pos (le_add_of_nonneg_right hσ)
  have hpow_le :
      (hA.isHermitian.minEigenvalue + σ)⁻¹ ^ (n + 1) ≤
        hA.isHermitian.minEigenvalue⁻¹ ^ (n + 1) :=
    pow_le_pow_left₀ (inv_nonneg.mpr (add_nonneg hA.minEigenvalue_pos.le hσ)) hinv_le (n + 1)
  have hcoord :
      |(((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (n + 1)) *ᵥ b) i| ≤
        ‖((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (n + 1)) *ᵥ b‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_le_pi_norm (((A + σ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ^ (n + 1)) *ᵥ b) i
  exact hcoord.trans ((pi_norm_le_euclideanSpace_norm _).trans
    ((norm_toLp_pow_inv_add_smul_one_mulVec_le hA b (n + 1) hσ).trans
      (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))))

end SpectralExpansionAndDerivatives

end Papers.arxiv_2606_30328
