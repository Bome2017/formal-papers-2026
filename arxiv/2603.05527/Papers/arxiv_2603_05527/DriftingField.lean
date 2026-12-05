module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "Drifting to Boltzmann:
   Million-Fold Acceleration in Boltzmann Sampling with Force-Guided Drifting", arXiv:2603.05527
   (v1), https://arxiv.org/abs/2603.05527. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Boltzmann Distribution, Kernels, and Drifting Fields

Formalizes Section 2 of Pipi Hu, *Drifting to Boltzmann: Million-Fold Acceleration in Boltzmann
Sampling with Force-Guided Drifting* (`arXiv:2603.05527v1`).

## Main declarations

- `boltzmannPartitionFunction`, `boltzmannDensity`, `integral_boltzmannDensity_eq_one`,
  `molecularForce`, `gradient_log_boltzmannDensity`: the Boltzmann partition function
  `Z = ∫ exp(-U(x) / kBT)`, equilibrium density `p_Boltz(x) = Z⁻¹ exp(-U(x) / kBT)`, unit
  integral normalization, molecular force `F(x) = -∇ U(x)`, and the score–force identity
  `∇ log p_Boltz(x) = F(x) / kBT`.
- `gaussianKernel`, `hasGradientAt_gaussianKernel_right`,
  `gaussianKernel_mul_sub_eq_neg_sq_smul_gradient`: Gaussian kernel `exp(-‖x - y‖² / (2τ²))` and
  the gradient identity `k(x, y) • (y - x) = -τ² • ∇_y k(x, y)`.
- `laplacianKernel`, `hasGradientAt_laplacianKernel_right`, `gradient_laplacianKernel_right`,
  `laplacianKernel_mul_sub_eq_neg_smul_gradient`: Laplacian kernel `exp(-‖x - y‖ / τ)`, its
  off-diagonal gradient, and the normalized relation
  `(k_Lap(x, y) / ‖y - x‖) • (y - x) = -τ • ∇_y k_Lap(x, y)`.
- `empiricalAttraction`, `empiricalRepulsion`, `empiricalDriftingField`,
  `empiricalDriftingField_antisymm`, `empiricalDriftingField_self`, `empiricalDriftingLoss`:
  empirical drifting fields, decomposition, anti-symmetry, equilibrium at `q = p`, and stop-gradient
  loss.
- `kernelPartition`, `normalizedKernelWeight`, `populationAttraction`, `populationRepulsion`,
  `populationDriftingField`, `populationDriftingField_eq_attraction_sub_repulsion`,
  `populationDriftingField_antisymm`, `populationDriftingField_self`,
  `populationJointDriftingField`, `populationJointDriftingField_eq_attraction_sub_repulsion`,
  `populationJointDriftingField_antisymm`, `populationJointDriftingField_self`,
  `populationDriftingLoss`, `populationDriftingLoss_eq_integral_norm_sq`: population drifting
  fields, joint double-integral factorization, anti-symmetry, equilibrium, and stop-gradient loss.

## Source correspondence

- `sec:boltzmann`, Eqs. `(1)–(3)` (`eq:boltzmann`, `eq:force`, `eq:score-force`).
- `sec:drifting`, Eqs. `(4)–(9)` (`eq:drifting-field`, `eq:decompose-V`, `eq:attraction`,
  `eq:repulsion`, `eq:laplacian-kernel`, `eq:drifting-loss`).
- `sec:identity`, Step 1 (`eq:kernel-grad`) and Remark `rem:gaussian-needed`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_05527

open MeasureTheory

section Boltzmann

/-- The Boltzmann equilibrium probability density `p_Boltz(x) = Z⁻¹ * exp(-U(x) / kBT)` for
potential energy `U : E → ℝ`, thermal energy scale `kBT : ℝ`, and partition function `Z : ℝ`. -/
noncomputable def boltzmannDensity {E : Type*} (U : E → ℝ) (kBT Z : ℝ) (x : E) : ℝ :=
  Z⁻¹ * Real.exp (-U x / kBT)

/-- Definitional unfolding lemma for `boltzmannDensity`. -/
theorem boltzmannDensity_def {E : Type*} (U : E → ℝ) (kBT Z : ℝ) (x : E) :
    boltzmannDensity U kBT Z x = Z⁻¹ * Real.exp (-U x / kBT) := rfl

/-- Positivity of the Boltzmann density when the partition function `Z` is positive. -/
theorem boltzmannDensity_pos {E : Type*} {U : E → ℝ} {kBT Z : ℝ} (hZ : 0 < Z) (x : E) :
    0 < boltzmannDensity U kBT Z x :=
  mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)

/-- Logarithm of the Boltzmann density for positive partition function `Z`. -/
theorem log_boltzmannDensity {E : Type*} {U : E → ℝ} {kBT Z : ℝ} (hZ : 0 < Z) (x : E) :
    Real.log (boltzmannDensity U kBT Z x) = -Real.log Z - U x / kBT := by
  rw [boltzmannDensity_def, Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  ring

/-- The molecular force field `F(x) = -∇ U(x)` associated with a potential energy `U : E → ℝ`. -/
noncomputable def molecularForce {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E → ℝ) (x : E) : E :=
  -gradient U x

/-- Definitional unfolding lemma for `molecularForce`. -/
theorem molecularForce_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E → ℝ) (x : E) :
    molecularForce U x = -gradient U x := rfl

/-- **Score–force identity** (`eq:score-force`): for a differentiable potential energy `U` and
positive partition function `Z`, the score function `∇ log p_Boltz(x)` equals `kBT⁻¹ • F(x)`. -/
theorem gradient_log_boltzmannDensity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : E → ℝ} {kBT Z : ℝ} {x : E}
    (hU : DifferentiableAt ℝ U x) (hZ : 0 < Z) :
    gradient (fun y ↦ Real.log (boltzmannDensity U kBT Z y)) x =
      kBT⁻¹ • molecularForce U x := by
  have hfn : (fun y ↦ Real.log (boltzmannDensity U kBT Z y)) =
      fun y ↦ -Real.log Z - kBT⁻¹ * U y := by
    ext y
    rw [log_boltzmannDensity hZ y, div_eq_inv_mul, mul_comm]
  rw [hfn]
  have hdiff : DifferentiableAt ℝ (fun y ↦ kBT⁻¹ * U y) x := hU.const_mul kBT⁻¹
  have hsub : gradient (fun y ↦ -Real.log Z - kBT⁻¹ * U y) x =
      gradient (fun _ : E ↦ -Real.log Z) x - gradient (fun y ↦ kBT⁻¹ * U y) x :=
    TauCeti.gradient_sub (differentiableAt_const (-Real.log Z)) hdiff
  have hsmul : gradient (fun y ↦ kBT⁻¹ * U y) x = kBT⁻¹ • gradient U x := by
    change gradient (kBT⁻¹ • U) x = kBT⁻¹ • gradient U x
    rw [TauCeti.gradient_const_smul kBT⁻¹, RCLike.conj_to_real]
  rw [hsub, gradient_fun_const, zero_sub, hsmul, molecularForce_def, smul_neg]

/-- Partition function `Z = ∫ x, exp(-U(x) / kBT)` (`eq:boltzmann`). -/
noncomputable def boltzmannPartitionFunction {E : Type*} [MeasureSpace E]
    (U : E → ℝ) (kBT : ℝ) : ℝ :=
  ∫ x, Real.exp (-U x / kBT)

/-- Definitional unfolding lemma for `boltzmannPartitionFunction`. -/
theorem boltzmannPartitionFunction_def {E : Type*} [MeasureSpace E]
    (U : E → ℝ) (kBT : ℝ) :
    boltzmannPartitionFunction U kBT = ∫ x, Real.exp (-U x / kBT) := rfl

/-- Normalization of `boltzmannDensity` when `Z = boltzmannPartitionFunction U kBT` is
nonzero (`eq:boltzmann`). -/
theorem integral_boltzmannDensity_eq_one {E : Type*} [MeasureSpace E]
    (U : E → ℝ) (kBT : ℝ) (hZ : boltzmannPartitionFunction U kBT ≠ 0) :
    ∫ x, boltzmannDensity U kBT (boltzmannPartitionFunction U kBT) x = 1 := by
  simp only [boltzmannDensity_def, integral_const_mul, ← boltzmannPartitionFunction_def]
  exact inv_mul_cancel₀ hZ

end Boltzmann

section Kernels

/-- The isotropic Gaussian kernel `k(x, y) = exp(-‖x - y‖² / (2 * τ²))` with bandwidth `τ`. -/
noncomputable def gaussianKernel {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2))

/-- Definitional unfolding lemma for `gaussianKernel`. -/
theorem gaussianKernel_def {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x y : E) :
    gaussianKernel τ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) := rfl

/-- The Gaussian kernel is strictly positive everywhere. -/
theorem gaussianKernel_pos {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x y : E) :
    0 < gaussianKernel τ x y :=
  Real.exp_pos _

/-- Symmetry of the Gaussian kernel in its arguments. -/
theorem gaussianKernel_symm {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x y : E) :
    gaussianKernel τ x y = gaussianKernel τ y x := by
  simp only [gaussianKernel_def, norm_sub_rev]

/-- Self-evaluation of the Gaussian kernel equals `1`. -/
@[simp]
theorem gaussianKernel_self {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x : E) :
    gaussianKernel τ x x = 1 := by
  simp [gaussianKernel_def]

/-- Gradient of `y ↦ ‖x - y‖²` on a complete real inner product space is `(2 : ℝ) • (y - x)`. -/
theorem hasGradientAt_norm_sub_sq_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x y : E) :
    HasGradientAt (fun z ↦ ‖x - z‖ ^ 2) ((2 : ℝ) • (y - x)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun z ↦ x - z) (-(ContinuousLinearMap.id ℝ E)) y :=
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)).congr_fderiv (by simp)
  refine (HasFDerivAt.norm_sq hsub).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, neg_apply,
    ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [inner_neg_right, inner_sub_left, inner_smul_left, inner_sub_left,
    RCLike.conj_to_real]
  ring

/-- **Kernel gradient identity** (`eq:kernel-grad`, derivative form): for `τ ≠ 0`, the gradient of
`y ↦ gaussianKernel τ x y` is `(-(τ ^ 2)⁻¹ * gaussianKernel τ x y) • (y - x)`. -/
theorem hasGradientAt_gaussianKernel_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {τ : ℝ} (hτ : τ ≠ 0) (x y : E) :
    HasGradientAt (fun z ↦ gaussianKernel τ x z)
      ((-(τ ^ 2)⁻¹ * gaussianKernel τ x y) • (y - x)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z ↦ ‖x - z‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (y - x))) y :=
    hasGradientAt_norm_sub_sq_right x y
  have h2 := HasFDerivAt.exp (HasFDerivAt.const_mul h1 (-(2 * τ ^ 2)⁻¹))
  have hfn : (fun z ↦ Real.exp (-(2 * τ ^ 2)⁻¹ * ‖x - z‖ ^ 2)) =
      fun z ↦ gaussianKernel τ x z := by
    ext z
    rw [gaussianKernel_def]
    congr 1
    field_simp [hτ]
  rw [hfn] at h2
  refine h2.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, _root_.smul_apply, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real]
  rw [gaussianKernel_def]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [hτ, h2ne]

/-- Gradient value formula for `y ↦ gaussianKernel τ x y`. -/
theorem gradient_gaussianKernel_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {τ : ℝ} (hτ : τ ≠ 0) (x y : E) :
    gradient (fun z ↦ gaussianKernel τ x z) y =
      (-(τ ^ 2)⁻¹ * gaussianKernel τ x y) • (y - x) :=
  (hasGradientAt_gaussianKernel_right hτ x y).gradient

/-- **Kernel gradient identity** (`eq:kernel-grad`):
`k(x, y) • (y - x) = -(τ ^ 2) • ∇_y k(x, y)`. -/
theorem gaussianKernel_mul_sub_eq_neg_sq_smul_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {τ : ℝ} (hτ : τ ≠ 0) (x y : E) :
    gaussianKernel τ x y • (y - x) =
      -(τ ^ 2) • gradient (fun z ↦ gaussianKernel τ x z) y := by
  rw [gradient_gaussianKernel_right hτ x y, smul_smul]
  congr 1
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  field_simp [hτ2]

/-- The Laplacian kernel `k_Lap(x, y) = exp(-‖x - y‖ / τ)` (`eq:laplacian-kernel`). -/
noncomputable def laplacianKernel {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ / τ)

/-- Definitional unfolding lemma for `laplacianKernel`. -/
theorem laplacianKernel_def {E : Type*} [NormedAddCommGroup E] (τ : ℝ) (x y : E) :
    laplacianKernel τ x y = Real.exp (-‖x - y‖ / τ) := rfl

/-- Gradient of the Laplacian kernel away from the diagonal (`rem:gaussian-needed`), exhibiting
the additional `‖y - x‖⁻¹` normalization factor. -/
theorem hasGradientAt_laplacianKernel_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {τ : ℝ} (hτ : τ ≠ 0) {x y : E} (hxy : y ≠ x) :
    HasGradientAt (fun z ↦ laplacianKernel τ x z)
      ((-((τ * ‖y - x‖)⁻¹ * laplacianKernel τ x y)) • (y - x)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun z ↦ ‖x - z‖ ^ 2)
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (y - x))) y :=
    hasGradientAt_norm_sub_sq_right x y
  have hsq_ne : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm))
  have hnorm : HasFDerivAt (fun z ↦ ‖x - z‖)
      ((1 / (2 * Real.sqrt (‖x - y‖ ^ 2))) •
        InnerProductSpace.toDual ℝ E ((2 : ℝ) • (y - x))) y := by
    convert HasFDerivAt.sqrt hsq hsq_ne using 2
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hexp := HasFDerivAt.exp (HasFDerivAt.const_mul hnorm (-τ⁻¹))
  have hfn : (fun z ↦ Real.exp (-τ⁻¹ * ‖x - z‖)) = fun z ↦ laplacianKernel τ x z := by
    ext z
    rw [laplacianKernel_def]
    congr 1
    ring
  rw [hfn] at hexp
  refine hexp.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, _root_.smul_apply, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real, Real.sqrt_sq (norm_nonneg _)]
  rw [laplacianKernel_def, norm_sub_rev]
  have hnorm_ne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [hτ, hnorm_ne, h2ne]

/-- Gradient value formula for `y ↦ laplacianKernel τ x y` away from the diagonal. -/
theorem gradient_laplacianKernel_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {τ : ℝ} (hτ : τ ≠ 0) {x y : E} (hxy : y ≠ x) :
    gradient (fun z ↦ laplacianKernel τ x z) y =
      (-((τ * ‖y - x‖)⁻¹ * laplacianKernel τ x y)) • (y - x) :=
  (hasGradientAt_laplacianKernel_right hτ hxy).gradient

/-- **Laplacian kernel gradient relation** (`rem:gaussian-needed`):
`(k_Lap(x, y) / ‖y - x‖) • (y - x) = -τ • ∇_y k_Lap(x, y)` away from `y = x`. -/
theorem laplacianKernel_mul_sub_eq_neg_smul_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {τ : ℝ} (hτ : τ ≠ 0) {x y : E} (hxy : y ≠ x) :
    (laplacianKernel τ x y / ‖y - x‖) • (y - x) =
      -τ • gradient (fun z ↦ laplacianKernel τ x z) y := by
  rw [gradient_laplacianKernel_right hτ hxy, smul_smul]
  congr 1
  have hnorm : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  field_simp [hτ, hnorm]

end Kernels

section EmpiricalDrifting

/-- Normalized kernel weight `k̄(x, y_j) = k(x, y_j) / ∑ i ∈ s, k(x, y_i)` over a finite sample
indexed by `s : Finset ι`. -/
noncomputable def empiricalNormalizedWeight {V ι : Type*} (k : V → V → ℝ) (x : V)
    (s : Finset ι) (y : ι → V) (j : ι) : ℝ :=
  k x (y j) / ∑ i ∈ s, k x (y i)

/-- Definitional unfolding lemma for `empiricalNormalizedWeight`. -/
theorem empiricalNormalizedWeight_def {V ι : Type*} (k : V → V → ℝ) (x : V)
    (s : Finset ι) (y : ι → V) (j : ι) :
    empiricalNormalizedWeight k x s y j = k x (y j) / ∑ i ∈ s, k x (y i) := rfl

/-- Normalized kernel weights are nonnegative when the kernel is nonnegative. -/
theorem empiricalNormalizedWeight_nonneg {V ι : Type*} {k : V → V → ℝ}
    (hk : ∀ a b, 0 ≤ k a b) (x : V) (s : Finset ι) (y : ι → V) (j : ι) :
    0 ≤ empiricalNormalizedWeight k x s y j :=
  div_nonneg (hk x (y j)) (Finset.sum_nonneg fun i _ ↦ hk x (y i))

/-- Normalized kernel weights sum to `1` whenever the partition sum is nonzero. -/
theorem sum_empiricalNormalizedWeight {V ι : Type*} {k : V → V → ℝ} {x : V}
    {s : Finset ι} {y : ι → V} (hZ : ∑ i ∈ s, k x (y i) ≠ 0) :
    ∑ j ∈ s, empiricalNormalizedWeight k x s y j = 1 := by
  simp only [empiricalNormalizedWeight_def, ← Finset.sum_div]
  exact div_self hZ

/-- Empirical attraction field `V_p^+(x) = ∑ j ∈ s, k̄(x, y_j^+) • (y_j^+ - x)`
(`eq:attraction`). -/
noncomputable def empiricalAttraction {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (x : V) : V :=
  ∑ j ∈ s, empiricalNormalizedWeight k x s yPos j • (yPos j - x)

/-- Definitional unfolding lemma for `empiricalAttraction`. -/
theorem empiricalAttraction_def {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (x : V) :
    empiricalAttraction k s yPos x =
      ∑ j ∈ s, empiricalNormalizedWeight k x s yPos j • (yPos j - x) := rfl

/-- Empirical repulsion field `V_q^-(x) = ∑ j ∈ t, k̄(x, y_j^-) • (y_j^- - x)`
(`eq:repulsion`). -/
noncomputable def empiricalRepulsion {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (t : Finset κ) (yNeg : κ → V) (x : V) : V :=
  ∑ j ∈ t, empiricalNormalizedWeight k x t yNeg j • (yNeg j - x)

/-- Definitional unfolding lemma for `empiricalRepulsion`. -/
theorem empiricalRepulsion_def {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (t : Finset κ) (yNeg : κ → V) (x : V) :
    empiricalRepulsion k t yNeg x =
      ∑ j ∈ t, empiricalNormalizedWeight k x t yNeg j • (yNeg j - x) := rfl

/-- Empirical drifting field
`V_{p,q}(x) = (Z_p Z_q)⁻¹ ∑_{i,j} k(x, y_i^+) k(x, y_j^-) • (y_i^+ - y_j^-)`
(`eq:drifting-field`). -/
noncomputable def empiricalDriftingField {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (t : Finset κ) (yNeg : κ → V) (x : V) : V :=
  ((∑ i ∈ s, k x (yPos i)) * (∑ j ∈ t, k x (yNeg j)))⁻¹ •
    ∑ i ∈ s, ∑ j ∈ t, (k x (yPos i) * k x (yNeg j)) • (yPos i - yNeg j)

/-- Definitional unfolding lemma for `empiricalDriftingField`. -/
theorem empiricalDriftingField_def {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (t : Finset κ) (yNeg : κ → V) (x : V) :
    empiricalDriftingField k s yPos t yNeg x =
      ((∑ i ∈ s, k x (yPos i)) * (∑ j ∈ t, k x (yNeg j)))⁻¹ •
        ∑ i ∈ s, ∑ j ∈ t, (k x (yPos i) * k x (yNeg j)) • (yPos i - yNeg j) := rfl

/-- **Attraction–repulsion decomposition** (`eq:decompose-V`) for the empirical drifting field. -/
theorem empiricalDriftingField_eq_attraction_sub_repulsion {V ι κ : Type*}
    [AddCommGroup V] [Module ℝ V] {k : V → V → ℝ}
    {s : Finset ι} {yPos : ι → V} {t : Finset κ} {yNeg : κ → V} {x : V}
    (hZp : ∑ i ∈ s, k x (yPos i) ≠ 0) (hZq : ∑ j ∈ t, k x (yNeg j) ≠ 0) :
    empiricalDriftingField k s yPos t yNeg x =
      empiricalAttraction k s yPos x - empiricalRepulsion k t yNeg x := by
  rw [empiricalDriftingField_def, empiricalAttraction_def, empiricalRepulsion_def]
  have hsplit : ∑ i ∈ s, ∑ j ∈ t, (k x (yPos i) * k x (yNeg j)) • (yPos i - yNeg j) =
      (∑ j ∈ t, k x (yNeg j)) • (∑ i ∈ s, k x (yPos i) • (yPos i - x)) -
        (∑ i ∈ s, k x (yPos i)) • (∑ j ∈ t, k x (yNeg j) • (yNeg j - x)) := by
    have hterm : ∀ i ∈ s, ∀ j ∈ t,
        (k x (yPos i) * k x (yNeg j)) • (yPos i - yNeg j) =
          k x (yNeg j) • (k x (yPos i) • (yPos i - x)) -
            k x (yPos i) • (k x (yNeg j) • (yNeg j - x)) := by
      intro i _ j _
      have hy : yPos i - yNeg j = (yPos i - x) - (yNeg j - x) := by abel
      rw [hy, smul_sub, mul_comm (k x (yPos i)) (k x (yNeg j)), mul_smul,
        mul_comm (k x (yNeg j)) (k x (yPos i)), mul_smul]
    calc ∑ i ∈ s, ∑ j ∈ t, (k x (yPos i) * k x (yNeg j)) • (yPos i - yNeg j)
        = ∑ i ∈ s, ∑ j ∈ t,
            (k x (yNeg j) • (k x (yPos i) • (yPos i - x)) -
              k x (yPos i) • (k x (yNeg j) • (yNeg j - x))) :=
          Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (hterm i hi)
      _ = (∑ i ∈ s, ∑ j ∈ t, k x (yNeg j) • (k x (yPos i) • (yPos i - x))) -
            (∑ i ∈ s, ∑ j ∈ t, k x (yPos i) • (k x (yNeg j) • (yNeg j - x))) := by
          simp only [Finset.sum_sub_distrib]
      _ = (∑ j ∈ t, ∑ i ∈ s, k x (yNeg j) • (k x (yPos i) • (yPos i - x))) -
            (∑ i ∈ s, ∑ j ∈ t, k x (yPos i) • (k x (yNeg j) • (yNeg j - x))) := by
          rw [Finset.sum_comm]
      _ = (∑ j ∈ t, k x (yNeg j)) • (∑ i ∈ s, k x (yPos i) • (yPos i - x)) -
            (∑ i ∈ s, k x (yPos i)) • (∑ j ∈ t, k x (yNeg j) • (yNeg j - x)) := by
          simp only [← Finset.smul_sum, ← Finset.sum_smul]
  rw [hsplit, smul_sub]
  congr 1
  · simp only [empiricalNormalizedWeight_def, div_eq_inv_mul, mul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    rw [mul_inv_rev]
    calc ((∑ b ∈ t, k x (yNeg b))⁻¹ * (∑ a ∈ s, k x (yPos a))⁻¹) * ∑ b ∈ t, k x (yNeg b)
        = ((∑ b ∈ t, k x (yNeg b)) * (∑ b ∈ t, k x (yNeg b))⁻¹) *
            (∑ a ∈ s, k x (yPos a))⁻¹ := by ring
      _ = (∑ a ∈ s, k x (yPos a))⁻¹ := by rw [mul_inv_cancel₀ hZq, one_mul]
  · simp only [empiricalNormalizedWeight_def, div_eq_inv_mul, mul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    congr 1
    rw [mul_inv_rev]
    calc ((∑ b ∈ t, k x (yNeg b))⁻¹ * (∑ a ∈ s, k x (yPos a))⁻¹) * ∑ a ∈ s, k x (yPos a)
        = ((∑ a ∈ s, k x (yPos a)) * (∑ a ∈ s, k x (yPos a))⁻¹) *
            (∑ b ∈ t, k x (yNeg b))⁻¹ := by ring
      _ = (∑ b ∈ t, k x (yNeg b))⁻¹ := by rw [mul_inv_cancel₀ hZp, one_mul]

/-- **Anti-symmetry** of the empirical drifting field (`sec:drifting`):
`V_{p,q}(x) = -V_{q,p}(x)`. -/
theorem empiricalDriftingField_antisymm {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (yPos : ι → V) (t : Finset κ) (yNeg : κ → V) (x : V) :
    empiricalDriftingField k s yPos t yNeg x =
      -empiricalDriftingField k t yNeg s yPos x := by
  simp only [empiricalDriftingField_def, mul_comm (∑ i ∈ s, k x (yPos i)), ← smul_neg]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (k x (yPos i)), ← smul_neg, neg_sub]

/-- **Equilibrium at `q = p`** (`sec:drifting`): `V_{p,p}(x) = 0`. -/
theorem empiricalDriftingField_self {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (k : V → V → ℝ) (s : Finset ι) (y : ι → V) (x : V) :
    empiricalDriftingField k s y s y x = 0 := by
  have h := empiricalDriftingField_antisymm k s y s y x
  have h2 : (2 : ℝ) • empiricalDriftingField k s y s y x = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Empirical self-play drifting loss (`eq:drifting-loss`) with stop-gradient identity:
`L(θ) = (|B|)⁻¹ ∑_{b ∈ B} ‖f_θ(ε_b) - (f_θ(ε_b) + V(f_θ(ε_b)))‖²`. -/
noncomputable def empiricalDriftingLoss {V β : Type*} [NormedAddCommGroup V]
    (B : Finset β) (f : β → V) (field : V → V) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ b ∈ B, ‖f b - (f b + field (f b))‖ ^ 2

/-- Simplification of `empiricalDriftingLoss` showing the stop-gradient residual equals
`‖field(f b)‖²`. -/
theorem empiricalDriftingLoss_eq_sum_norm_sq {V β : Type*} [NormedAddCommGroup V]
    (B : Finset β) (f : β → V) (field : V → V) :
    empiricalDriftingLoss B f field =
      (B.card : ℝ)⁻¹ * ∑ b ∈ B, ‖field (f b)‖ ^ 2 := by
  rw [empiricalDriftingLoss]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sub_add_cancel_left, norm_neg]

end EmpiricalDrifting

section PopulationDrifting

/-- Kernel partition normalizer `Z_p(x) = ∫ y, p(y) * k(x, y)`. -/
noncomputable def kernelPartition {E : Type*} [MeasureSpace E]
    (k : E → E → ℝ) (p : E → ℝ) (x : E) : ℝ :=
  ∫ y, p y * k x y

/-- Definitional unfolding lemma for `kernelPartition`. -/
theorem kernelPartition_def {E : Type*} [MeasureSpace E]
    (k : E → E → ℝ) (p : E → ℝ) (x : E) :
    kernelPartition k p x = ∫ y, p y * k x y := rfl

/-- Normalized kernel weight `k̄_p(x, y) = k(x, y) / Z_p(x)` in the population limit. -/
noncomputable def normalizedKernelWeight {E : Type*} [MeasureSpace E]
    (k : E → E → ℝ) (p : E → ℝ) (x y : E) : ℝ :=
  k x y / kernelPartition k p x

/-- Definitional unfolding lemma for `normalizedKernelWeight`. -/
theorem normalizedKernelWeight_def {E : Type*} [MeasureSpace E]
    (k : E → E → ℝ) (p : E → ℝ) (x y : E) :
    normalizedKernelWeight k p x y = k x y / kernelPartition k p x := rfl

/-- Population attraction field `V_p^+(x) = ∫ y, (p(y) * k̄_p(x, y)) • (y - x)`
(`eq:main-identity` LHS). -/
noncomputable def populationAttraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (k : E → E → ℝ) (p : E → ℝ) (x : E) : E :=
  ∫ y, (p y * normalizedKernelWeight k p x y) • (y - x)

/-- Definitional unfolding lemma for `populationAttraction`. -/
theorem populationAttraction_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (k : E → E → ℝ) (p : E → ℝ) (x : E) :
    populationAttraction k p x = ∫ y, (p y * normalizedKernelWeight k p x y) • (y - x) := rfl

/-- Ratio form `V_p^+(x) = (Z_p(x))⁻¹ • ∫ y, (p(y) * k(x, y)) • (y - x)`. -/
theorem populationAttraction_eq_inv_smul_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] (k : E → E → ℝ) (p : E → ℝ) (x : E) :
    populationAttraction k p x =
      (kernelPartition k p x)⁻¹ • ∫ y, (p y * k x y) • (y - x) := by
  rw [populationAttraction_def, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [normalizedKernelWeight_def, div_eq_inv_mul, ← mul_assoc, mul_comm (p y), mul_assoc, mul_smul]

/-- Population repulsion field `V_q^-(x) = ∫ y, (q(y) * k̄_q(x, y)) • (y - x)`. -/
noncomputable def populationRepulsion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (k : E → E → ℝ) (q : E → ℝ) (x : E) : E :=
  populationAttraction k q x

/-- Definitional unfolding lemma for `populationRepulsion`. -/
theorem populationRepulsion_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (k : E → E → ℝ) (q : E → ℝ) (x : E) :
    populationRepulsion k q x = populationAttraction k q x := rfl

/-- Population drifting field `V_{p,q}(x) = V_p^+(x) - V_q^-(x)` (`eq:decompose-V`). -/
noncomputable def populationDriftingField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (k : E → E → ℝ) (p q : E → ℝ) (x : E) : E :=
  populationAttraction k p x - populationRepulsion k q x

/-- Definitional unfolding lemma for `populationDriftingField`. -/
theorem populationDriftingField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (k : E → E → ℝ) (p q : E → ℝ) (x : E) :
    populationDriftingField k p q x =
      populationAttraction k p x - populationRepulsion k q x := rfl

/-- **Attraction–repulsion decomposition** (`eq:decompose-V`) in the population limit. -/
theorem populationDriftingField_eq_attraction_sub_repulsion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] (k : E → E → ℝ) (p q : E → ℝ) (x : E) :
    populationDriftingField k p q x =
      populationAttraction k p x - populationRepulsion k q x := rfl

/-- **Anti-symmetry** (`sec:drifting`) of the population drifting field:
`V_{p,q}(x) = -V_{q,p}(x)`. -/
theorem populationDriftingField_antisymm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (k : E → E → ℝ) (p q : E → ℝ) (x : E) :
    populationDriftingField k p q x = -populationDriftingField k q p x := by
  simp [populationDriftingField_def, populationRepulsion_def, neg_sub]

/-- **Equilibrium at `q = p`** (`sec:drifting`): `V_{p,p}(x) = 0`. -/
theorem populationDriftingField_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (k : E → E → ℝ) (p : E → ℝ) (x : E) :
    populationDriftingField k p p x = 0 := by
  simp [populationDriftingField_def, populationRepulsion_def]

/-- Joint population drifting field
`V_{p,q}(x) = (Z_p(x) Z_q(x))⁻¹ • ∫ y⁺, ∫ y⁻, (p(y⁺) q(y⁻) k(x, y⁺) k(x, y⁻)) • (y⁺ - y⁻)`
(`eq:drifting-field`). -/
noncomputable def populationJointDriftingField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] (k : E → E → ℝ) (p q : E → ℝ) (x : E) : E :=
  (kernelPartition k p x * kernelPartition k q x)⁻¹ •
    ∫ yPos, ∫ yNeg, (p yPos * q yNeg * k x yPos * k x yNeg) • (yPos - yNeg)

/-- Definitional unfolding lemma for `populationJointDriftingField`. -/
theorem populationJointDriftingField_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] (k : E → E → ℝ) (p q : E → ℝ) (x : E) :
    populationJointDriftingField k p q x =
      (kernelPartition k p x * kernelPartition k q x)⁻¹ •
        ∫ yPos, ∫ yNeg, (p yPos * q yNeg * k x yPos * k x yNeg) • (yPos - yNeg) := rfl

/-- **Attraction–repulsion factorization** (`eq:drifting-field` → `eq:decompose-V`):
under nonzero normalizers and integrability of the scalar weights and weighted displacements, the
joint double-integral population drifting field factors into
`populationAttraction k p x - populationRepulsion k q x`. -/
theorem populationJointDriftingField_eq_attraction_sub_repulsion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    {k : E → E → ℝ} {p q : E → ℝ} {x : E}
    (hZp : kernelPartition k p x ≠ 0) (hZq : kernelPartition k q x ≠ 0)
    (hp : Integrable (fun y ↦ p y * k x y)) (hq : Integrable (fun y ↦ q y * k x y))
    (hpv : Integrable (fun y ↦ (p y * k x y) • (y - x)))
    (hqv : Integrable (fun y ↦ (q y * k x y) • (y - x))) :
    populationJointDriftingField k p q x =
      populationAttraction k p x - populationRepulsion k q x := by
  by_cases hE : CompleteSpace E
  swap
  · simp [populationJointDriftingField_def, populationAttraction_def, populationRepulsion_def,
      integral_of_not_completeSpace hE]
  rw [populationJointDriftingField_def, populationRepulsion_def,
    populationAttraction_eq_inv_smul_integral, populationAttraction_eq_inv_smul_integral]
  have hinner : ∀ yPos : E,
      ∫ yNeg, (p yPos * q yNeg * k x yPos * k x yNeg) • (yPos - yNeg) =
        kernelPartition k q x • ((p yPos * k x yPos) • (yPos - x)) -
          (p yPos * k x yPos) • ∫ yNeg, (q yNeg * k x yNeg) • (yNeg - x) := by
    intro yPos
    have hpt : (fun yNeg ↦ (p yPos * q yNeg * k x yPos * k x yNeg) • (yPos - yNeg)) =
        fun yNeg ↦ (q yNeg * k x yNeg) • ((p yPos * k x yPos) • (yPos - x)) -
          (p yPos * k x yPos) • ((q yNeg * k x yNeg) • (yNeg - x)) := by
      ext yNeg
      have hy : yPos - yNeg = (yPos - x) - (yNeg - x) := by abel
      rw [hy, smul_sub, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> ring
    have hsub1 : Integrable (fun yNeg ↦ (q yNeg * k x yNeg) • ((p yPos * k x yPos) • (yPos - x))) :=
      hq.smul_const _
    have hsub2 : Integrable (fun yNeg ↦ (p yPos * k x yPos) • ((q yNeg * k x yNeg) • (yNeg - x))) :=
      hqv.smul _
    rw [hpt, integral_sub hsub1 hsub2, integral_smul_const, integral_smul, kernelPartition_def]
  have houter :
      ∫ yPos, ∫ yNeg, (p yPos * q yNeg * k x yPos * k x yNeg) • (yPos - yNeg) =
        kernelPartition k q x • (∫ yPos, (p yPos * k x yPos) • (yPos - x)) -
          kernelPartition k p x • (∫ yNeg, (q yNeg * k x yNeg) • (yNeg - x)) := by
    simp_rw [hinner]
    have hsub1 :
        Integrable (fun yPos ↦ kernelPartition k q x • ((p yPos * k x yPos) • (yPos - x))) :=
      hpv.smul _
    have hsub2 :
        Integrable
          (fun yPos ↦ (p yPos * k x yPos) • ∫ yNeg, (q yNeg * k x yNeg) • (yNeg - x)) :=
      hp.smul_const _
    rw [integral_sub hsub1 hsub2, integral_smul, integral_smul_const, kernelPartition_def,
      kernelPartition_def]
  rw [houter, smul_sub, smul_smul, smul_smul]
  congr 1
  · congr 1
    rw [mul_inv_rev]
    calc ((kernelPartition k q x)⁻¹ * (kernelPartition k p x)⁻¹) * kernelPartition k q x
        = (kernelPartition k q x * (kernelPartition k q x)⁻¹) *
            (kernelPartition k p x)⁻¹ := by ring
      _ = (kernelPartition k p x)⁻¹ := by rw [mul_inv_cancel₀ hZq, one_mul]
  · congr 1
    rw [mul_inv_rev]
    calc ((kernelPartition k q x)⁻¹ * (kernelPartition k p x)⁻¹) * kernelPartition k p x
        = (kernelPartition k p x * (kernelPartition k p x)⁻¹) *
            (kernelPartition k q x)⁻¹ := by ring
      _ = (kernelPartition k q x)⁻¹ := by rw [mul_inv_cancel₀ hZp, one_mul]

/-- **Anti-symmetry** (`sec:drifting`) of the joint population drifting field via Fubini's
theorem: `V_{p,q}(x) = -V_{q,p}(x)`. -/
theorem populationJointDriftingField_antisymm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [SFinite (volume : Measure E)]
    {k : E → E → ℝ} {p q : E → ℝ} {x : E}
    (hint : Integrable
      (fun z : E × E ↦ (p z.1 * q z.2 * k x z.1 * k x z.2) • (z.1 - z.2))
      ((volume : Measure E).prod (volume : Measure E))) :
    populationJointDriftingField k p q x = -populationJointDriftingField k q p x := by
  rw [populationJointDriftingField_def, populationJointDriftingField_def,
    mul_comm (kernelPartition k p x), ← smul_neg]
  congr 1
  rw [integral_integral_swap hint]
  simp_rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun yNeg ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun yPos ↦ ?_)
  dsimp only
  rw [← smul_neg, neg_sub]
  congr 1
  ring

/-- **Equilibrium at `q = p`** (`sec:drifting`) for the joint population drifting field:
`V_{p,p}(x) = 0`. -/
theorem populationJointDriftingField_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [SFinite (volume : Measure E)]
    {k : E → E → ℝ} {p : E → ℝ} {x : E}
    (hint : Integrable
      (fun z : E × E ↦ (p z.1 * p z.2 * k x z.1 * k x z.2) • (z.1 - z.2))
      ((volume : Measure E).prod (volume : Measure E))) :
    populationJointDriftingField k p p x = 0 := by
  have h := populationJointDriftingField_antisymm hint
  have h2 : (2 : ℝ) • populationJointDriftingField k p p x = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Population self-play drifting loss (`eq:drifting-loss`) with stop-gradient identity:
`L(θ) = ∫ ε, ‖f_θ(ε) - (f_θ(ε) + V(f_θ(ε)))‖² ∂μ`. -/
noncomputable def populationDriftingLoss {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    (μ : Measure Ω) (f : Ω → V) (field : V → V) : ℝ :=
  ∫ ε, ‖f ε - (f ε + field (f ε))‖ ^ 2 ∂μ

/-- Definitional unfolding lemma for `populationDriftingLoss`. -/
theorem populationDriftingLoss_def {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    (μ : Measure Ω) (f : Ω → V) (field : V → V) :
    populationDriftingLoss μ f field = ∫ ε, ‖f ε - (f ε + field (f ε))‖ ^ 2 ∂μ := rfl

/-- Simplification of `populationDriftingLoss` showing the stop-gradient residual equals
`‖field (f ε)‖²`. -/
theorem populationDriftingLoss_eq_integral_norm_sq {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] (μ : Measure Ω) (f : Ω → V) (field : V → V) :
    populationDriftingLoss μ f field = ∫ ε, ‖field (f ε)‖ ^ 2 ∂μ := by
  rw [populationDriftingLoss_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [sub_add_cancel_left, norm_neg]

end PopulationDrifting

end Papers.arxiv_2603_05527
