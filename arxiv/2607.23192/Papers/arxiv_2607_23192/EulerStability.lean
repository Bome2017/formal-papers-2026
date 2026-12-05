module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2607_23192.BasisInvariance
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Explicit Euler Heat-Flow Discretization and Stability Analysis

This module formalizes the explicit Euler time-stepping scheme (`eq:euler_scheme`) and stability
analysis (`eq:tau_condition`) from Section 5 (`main.tex` lines 1363–1398) of Alvaro Almeida Gomez
and Jorge Duque Franco, *Data-Driven Diffusion Processes on Differential Forms via the Projected
Ambient Connection Laplacian* (`arXiv:2607.23192`).

## Main declarations

* `Papers.«arxiv-2607.23192».SphereHeatFlow.explicitEulerStep`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.explicitEulerIter`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.explicitEulerStep_eq_one_sub_smul`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.explicitEulerIter_eq_pow_const`:
  explicit forward Euler scheme `ω^{(s+1)} = ω^{(s)} - τ_s Â ω^{(s)}` (`eq:euler_scheme`).
* `Papers.«arxiv-2607.23192».SphereHeatFlow.norm_eigenvalue_le_l2OpNorm`:
  spectral radius bound `|λ| ≤ ‖A‖₂` for real eigenvalues of `A`.
* `Papers.«arxiv-2607.23192».SphereHeatFlow.l2OpNorm_one_sub_smul_le_one_of_posSemidef`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.norm_explicitEulerStep_le_of_posSemidef`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.l2OpNorm_one_sub_smul_le_one_of_coercive`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.norm_explicitEulerStep_le_of_coercive`:
  Euclidean `L²` contractivity `‖I - τ A‖₂ ≤ 1` when `A` is symmetric positive semidefinite
  (`0 ≤ τ ≤ 2 / ‖A‖₂`) or coercive (`⟪A x, x⟫ ≥ c ‖A x‖²`, `0 ≤ τ ≤ 2 c`).
* `Papers.«arxiv-2607.23192».SphereHeatFlow
    .one_lt_l2OpNorm_one_sub_smul_of_kernel_and_transpose_ne_zero`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.threeSpherePts`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.threeSphereFrame`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.threePointDiffusionCounterexample`:
  instability theorem and explicit 3-point sample on `S² ⊂ ℝ³` demonstrating that for the
  non-symmetric discrete operator `Â = (2 / t²) O_k (I - CL) O_kᵀ`, the condition
  `0 < τ ≤ 1 / ‖Â‖₂` (`eq:tau_condition`) does not ensure `‖I - τ Â‖₂ ≤ 1`.
* `Papers.«arxiv-2607.23192».SphereHeatFlow.weightedEuclideanNorm`,
  `Papers.«arxiv-2607.23192».SphereHeatFlow.weightedNorm_explicitEulerStep_diffusion_le`:
  repaired contraction guarantee in the degree-weighted norm `‖u‖_D = √(∑_i d_i u_i²)`.

## Source correspondence

* `eq:euler_scheme` (`main.tex` lines 1363–1377): `explicitEulerStep`, `explicitEulerIter`,
  `explicitEulerStep_eq_one_sub_smul`, `explicitEulerIter_eq_pow_const`.
* `eq:tau_condition` (`main.tex` lines 1379–1397): `norm_eigenvalue_le_l2OpNorm`,
  `l2OpNorm_one_sub_smul_le_one_of_posSemidef`, `l2OpNorm_one_sub_smul_le_one_of_coercive`,
  `one_lt_l2OpNorm_one_sub_smul_of_kernel_and_transpose_ne_zero`,
  `threePointDiffusionCounterexample`, `weightedNorm_explicitEulerStep_diffusion_le`.

## Formalization notes

* Non-symmetric Euclidean `L²` contractivity claim under `τ_s ≤ 1 / ‖Â‖₂` (`eq:tau_condition`,
  `main.tex` lines 1384–1392): when `Â` is non-symmetric (as occurs for non-uniform point clouds
  with varying discrete degrees), `ker(Â) ⊈ ker(Âᵀ)` implies `‖I - τ Â‖₂ > 1` for every `τ > 0`
  (witnessed on `S²` by `threePointDiffusionCounterexample`), whereas contractivity holds in the
  degree-weighted norm (`weightedNorm_explicitEulerStep_diffusion_le`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Papers.arxiv_2607_23192.DifferentialArray

namespace Papers.arxiv_2607_23192.SphereHeatFlow

/-! ### 1. Explicit Euler scheme `ω^{(s+1)} = ω^{(s)} - τ_s Â ω^{(s)}` -/

section EulerScheme

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem toEuclideanLin_one (ω : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin ω = ω := by
  ext i
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [Matrix.one_apply]

private theorem toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (ω : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin ω = A.toEuclideanLin (B.toEuclideanLin ω) := by
  ext i
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Single step of the explicit (forward) Euler scheme
`ω^{(s+1)} = ω^{(s)} - τ_s Â ω^{(s)}` (`eq:euler_scheme`, `main.tex` lines 1368–1374). -/
def explicitEulerStep (A : Matrix ι ι ℝ) (τ : ℝ) (ω : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ω - τ • A.toEuclideanLin ω

/-- Definitional formula for `explicitEulerStep`. -/
theorem explicitEulerStep_def (A : Matrix ι ι ℝ) (τ : ℝ) (ω : EuclideanSpace ℝ ι) :
    explicitEulerStep A τ ω = ω - τ • A.toEuclideanLin ω :=
  rfl

/-- Matrix-operator form `explicitEulerStep A τ ω = (1 - τ • A).toEuclideanLin ω`. -/
theorem explicitEulerStep_eq_one_sub_smul (A : Matrix ι ι ℝ) (τ : ℝ) (ω : EuclideanSpace ℝ ι) :
    explicitEulerStep A τ ω = (1 - τ • A).toEuclideanLin ω := by
  rw [explicitEulerStep_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one]

/-- Multi-step explicit Euler iteration `ω^{(s)}` with step-size schedule `τ : ℕ → ℝ` starting
from `ω₀` (`eq:euler_scheme`, `main.tex` lines 1365–1375). -/
def explicitEulerIter (A : Matrix ι ι ℝ) (τ : ℕ → ℝ) (ω₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => ω₀
  | s + 1 => explicitEulerStep A (τ s) (explicitEulerIter A τ ω₀ s)

@[simp]
theorem explicitEulerIter_zero (A : Matrix ι ι ℝ) (τ : ℕ → ℝ) (ω₀ : EuclideanSpace ℝ ι) :
    explicitEulerIter A τ ω₀ 0 = ω₀ :=
  rfl

@[simp]
theorem explicitEulerIter_succ (A : Matrix ι ι ℝ) (τ : ℕ → ℝ) (ω₀ : EuclideanSpace ℝ ι) (s : ℕ) :
    explicitEulerIter A τ ω₀ (s + 1) =
      explicitEulerStep A (τ s) (explicitEulerIter A τ ω₀ s) :=
  rfl

/-- For a constant step size `τ_s = τ`, the `s`-th Euler iterate equals
`((1 - τ • A) ^ s).toEuclideanLin ω₀`. -/
theorem explicitEulerIter_eq_pow_const (A : Matrix ι ι ℝ) (τ : ℝ)
    (ω₀ : EuclideanSpace ℝ ι) (s : ℕ) :
    explicitEulerIter A (fun _ ↦ τ) ω₀ s = ((1 - τ • A) ^ s).toEuclideanLin ω₀ := by
  induction s with
  | zero => rw [explicitEulerIter_zero, pow_zero, toEuclideanLin_one]
  | succ s ih =>
    rw [explicitEulerIter_succ, ih, explicitEulerStep_eq_one_sub_smul, pow_succ',
      toEuclideanLin_mul_apply]

/-- **Spectral radius bound** (`main.tex` line 1391): every real eigenvalue `λ` of `A` satisfies
`|λ| ≤ ‖A‖₂`. -/
theorem norm_eigenvalue_le_l2OpNorm (A : Matrix ι ι ℝ) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0)
    {lam : ℝ} (heig : A.toEuclideanLin v = lam • v) :
    |lam| ≤ ‖A‖ := by
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : ‖A.toEuclideanLin v‖ = |lam| * ‖v‖ := by
    rw [heig, norm_smul, Real.norm_eq_abs]
  have h2 : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
    rw [← Matrix.toEuclideanCLM_apply]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) v
  rw [h1] at h2
  exact le_of_mul_le_mul_right h2 hv_norm

end EulerScheme

/-! ### 2. Euclidean `L²` contractivity under symmetric PSD or coercive assumptions -/

section Contractivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem l2OpNorm_eq_toEuclideanCLM_opNorm (M : Matrix ι ι ℝ) :
    ‖M‖ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ :=
  (Matrix.l2_opNorm_toEuclideanCLM M).symm

/-- **Coercive Euclidean `L²` contractivity**: if `⟪A x, x⟫ ≥ c ‖A x‖²` for all `x` and
`0 ≤ τ ≤ 2 c`, then `‖I - τ A‖₂ ≤ 1`. -/
theorem l2OpNorm_one_sub_smul_le_one_of_coercive {A : Matrix ι ι ℝ} {c : ℝ}
    (hcoerc : ∀ x : EuclideanSpace ℝ ι, c * ‖A.toEuclideanLin x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫_ℝ)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτc : τ ≤ 2 * c) :
    ‖1 - τ • A‖ ≤ 1 := by
  rw [l2OpNorm_eq_toEuclideanCLM_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, Matrix.toEuclideanCLM_apply, ← explicitEulerStep_eq_one_sub_smul,
    explicitEulerStep_def]
  have hsq : ‖x - τ • A.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hcomm : ⟪x, A.toEuclideanLin x⟫_ℝ = ⟪A.toEuclideanLin x, x⟫_ℝ := real_inner_comm _ _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0, mul_pow,
      real_inner_smul_right, hcomm]
    have htc : τ * (c * ‖A.toEuclideanLin x‖ ^ 2) ≤ τ * ⟪A.toEuclideanLin x, x⟫_ℝ :=
      mul_le_mul_of_nonneg_left (hcoerc x) hτ0
    have hquad_bound :
        τ ^ 2 * ‖A.toEuclideanLin x‖ ^ 2 ≤ 2 * (τ * (c * ‖A.toEuclideanLin x‖ ^ 2)) := by
      have h1 : τ ^ 2 * ‖A.toEuclideanLin x‖ ^ 2 = τ * (τ * ‖A.toEuclideanLin x‖ ^ 2) := by ring
      have h2 : 2 * (τ * (c * ‖A.toEuclideanLin x‖ ^ 2)) =
          (2 * c) * (τ * ‖A.toEuclideanLin x‖ ^ 2) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hτc (mul_nonneg hτ0 (sq_nonneg _))
    linarith
  nlinarith [norm_nonneg (x - τ • A.toEuclideanLin x), norm_nonneg x]

/-- Stepwise Euclidean `L²` contractivity under coercivity. -/
theorem norm_explicitEulerStep_le_of_coercive {A : Matrix ι ι ℝ} {c : ℝ}
    (hcoerc : ∀ x : EuclideanSpace ℝ ι, c * ‖A.toEuclideanLin x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫_ℝ)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτc : τ ≤ 2 * c) (ω : EuclideanSpace ℝ ι) :
    ‖explicitEulerStep A τ ω‖ ≤ ‖ω‖ := by
  rw [explicitEulerStep_eq_one_sub_smul, ← Matrix.toEuclideanCLM_apply]
  calc
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 - τ • A) ω‖ ≤
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 - τ • A)‖ * ‖ω‖ :=
      ContinuousLinearMap.le_opNorm _ ω
    _ = ‖1 - τ • A‖ * ‖ω‖ := by rw [← l2OpNorm_eq_toEuclideanCLM_opNorm]
    _ ≤ 1 * ‖ω‖ := mul_le_mul_of_nonneg_right
      (l2OpNorm_one_sub_smul_le_one_of_coercive hcoerc hτ0 hτc) (norm_nonneg ω)
    _ = ‖ω‖ := one_mul _

/-- **Symmetric positive-semidefinite Euclidean `L²` contractivity**: if `A` is symmetric positive
semidefinite and `0 ≤ τ` with `τ * ‖A‖₂ ≤ 2` (in particular `0 ≤ τ ≤ 1 / ‖A‖₂`), then
`‖I - τ A‖₂ ≤ 1`. -/
theorem l2OpNorm_one_sub_smul_le_one_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτA : τ * ‖A‖ ≤ 2) :
    ‖1 - τ • A‖ ≤ 1 := by
  rw [l2OpNorm_eq_toEuclideanCLM_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, Matrix.toEuclideanCLM_apply, ← explicitEulerStep_eq_one_sub_smul,
    explicitEulerStep_def]
  let b := hA.isHermitian.eigenvectorBasis
  let ev := hA.isHermitian.eigenvalues
  have hx : x = ∑ j, ⟪b j, x⟫_ℝ • b j := (b.sum_repr' x).symm
  have hAx : A.toEuclideanLin x = ∑ j, (⟪b j, x⟫_ℝ * ev j) • b j := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [b, ev]
    rw [map_smul, hA.isHermitian.toEuclideanLin_eigenvectorBasis, smul_smul]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hstep : x - τ • A.toEuclideanLin x =
      ∑ j, (⟪b j, x⟫_ℝ * (1 - τ * ev j)) • b j := by
    conv_lhs => arg 1; rw [hx]
    conv_lhs => arg 2; arg 2; rw [hAx]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    ring
  have hnorm_x : ‖x‖ ^ 2 = ∑ j, ⟪b j, x⟫_ℝ ^ 2 := by
    have h := b.repr.norm_map x
    rw [← h, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [b.repr_apply_apply]
  have hnorm_step : ‖x - τ • A.toEuclideanLin x‖ ^ 2 =
      ∑ j, (⟪b j, x⟫_ℝ * (1 - τ * ev j)) ^ 2 := by
    have h := b.repr.norm_map (x - τ • A.toEuclideanLin x)
    rw [← h, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hstep, map_sum]
    simp [b.repr_self, Pi.single_apply, mul_pow, sq_abs]
  have hsq : ‖x - τ • A.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hnorm_step, hnorm_x]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hev_nonneg : 0 ≤ ev j := hA.eigenvalues_nonneg j
    have hev_le : ev j ≤ ‖A‖ := by
      rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
      calc
        ev j ≤ |ev j| := le_abs_self _
        _ = ‖ev j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ev‖ := norm_le_pi_norm ev j
    have hprod_nonneg : 0 ≤ τ * ev j := mul_nonneg hτ0 hev_nonneg
    have hprod_le : τ * ev j ≤ 2 := by
      calc
        τ * ev j ≤ τ * ‖A‖ := mul_le_mul_of_nonneg_left hev_le hτ0
        _ ≤ 2 := hτA
    have hfac : (1 - τ * ev j) ^ 2 ≤ 1 := by nlinarith
    calc
      (⟪b j, x⟫_ℝ * (1 - τ * ev j)) ^ 2 = ⟪b j, x⟫_ℝ ^ 2 * (1 - τ * ev j) ^ 2 := by ring
      _ ≤ ⟪b j, x⟫_ℝ ^ 2 * 1 := mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
      _ = ⟪b j, x⟫_ℝ ^ 2 := mul_one _
  nlinarith [norm_nonneg (x - τ • A.toEuclideanLin x), norm_nonneg x]

/-- Stepwise Euclidean `L²` contractivity for symmetric positive-semidefinite operators. -/
theorem norm_explicitEulerStep_le_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτA : τ * ‖A‖ ≤ 2) (ω : EuclideanSpace ℝ ι) :
    ‖explicitEulerStep A τ ω‖ ≤ ‖ω‖ := by
  rw [explicitEulerStep_eq_one_sub_smul, ← Matrix.toEuclideanCLM_apply]
  calc
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 - τ • A) ω‖ ≤
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 - τ • A)‖ * ‖ω‖ :=
      ContinuousLinearMap.le_opNorm _ ω
    _ = ‖1 - τ • A‖ * ‖ω‖ := by rw [← l2OpNorm_eq_toEuclideanCLM_opNorm]
    _ ≤ 1 * ‖ω‖ := mul_le_mul_of_nonneg_right
      (l2OpNorm_one_sub_smul_le_one_of_posSemidef hA hτ0 hτA) (norm_nonneg ω)
    _ = ‖ω‖ := one_mul _

end Contractivity

/-! ### 3. Non-symmetric instability and concrete 3-point `S²` counterexample -/

section NonSymmetricCounterexample

/-- **Kernel–transpose instability criterion**: if `A v = 0` and `Aᵀ v ≠ 0` (which happens
whenever `A` is non-symmetric with a null vector not orthogonal to its range), then
`1 < ‖I - τ A‖₂` for EVERY positive step size `τ > 0` — regardless of how small `τ > 0` is. -/
theorem one_lt_l2OpNorm_one_sub_smul_of_kernel_and_transpose_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0)
    (hAv : A.toEuclideanLin v = 0) (hATv : Aᵀ.toEuclideanLin v ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    1 < ‖1 - τ • A‖ := by
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hATv_norm : 0 < ‖Aᵀ.toEuclideanLin v‖ := norm_pos_iff.mpr hATv
  have horth : ⟪v, Aᵀ.toEuclideanLin v⟫_ℝ = 0 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      hAv, inner_zero_left]
  have hnorm_T : ‖(1 - τ • A)ᵀ.toEuclideanLin v‖ ^ 2 =
      ‖v‖ ^ 2 + τ ^ 2 * ‖Aᵀ.toEuclideanLin v‖ ^ 2 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hτ, real_inner_smul_right,
      horth]
    ring
  have hstrict : ‖v‖ < ‖(1 - τ • A)ᵀ.toEuclideanLin v‖ := by
    have hsq : ‖v‖ ^ 2 < ‖(1 - τ • A)ᵀ.toEuclideanLin v‖ ^ 2 := by
      rw [hnorm_T]
      nlinarith [sq_pos_of_pos hτ, sq_pos_of_pos hATv_norm]
    nlinarith [norm_nonneg ((1 - τ • A)ᵀ.toEuclideanLin v)]
  have hop_bound : ‖(1 - τ • A)ᵀ.toEuclideanLin v‖ ≤ ‖(1 - τ • A)ᵀ‖ * ‖v‖ := by
    rw [← Matrix.toEuclideanCLM_apply]
    exact ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 - τ • A)ᵀ) v
  have hnorm_adj : ‖(1 - τ • A)ᵀ‖ = ‖1 - τ • A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  rw [hnorm_adj] at hop_bound
  nlinarith

/-- Three sample points on the unit 2-sphere `S² ⊂ ℝ³` with distinct pairwise squared distances
(`4`, `2`, `2`): `(0, 0, 1)`, `(0, 0, -1)`, and `(1, 0, 0)`. -/
def threeSpherePts : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 0, 1]
  | 1 => WithLp.toLp 2 ![0, 0, -1]
  | 2 => WithLp.toLp 2 ![1, 0, 0]

/-- Local orthonormal tangent frames on `S²` at `threeSpherePts`. -/
def threeSphereFrame : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => WithLp.toLp 2 ![1, 0, 0]
  | 0, 1 => WithLp.toLp 2 ![0, 1, 0]
  | 1, 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1, 1 => WithLp.toLp 2 ![0, 1, 0]
  | 2, 0 => WithLp.toLp 2 ![0, 1, 0]
  | 2, 1 => WithLp.toLp 2 ![0, 0, 1]

/-- **Concrete counterexample to `eq:tau_condition` (`main.tex` lines 1384–1392)**:
on the 3-point sample `threeSpherePts` of `S² ⊂ ℝ³` (`k = 0`, `d = 2`, `t = 1`), the discrete
projected ambient connection Laplacian `Â = discreteAmbientLaplacianMatrix (k := 0) threeSpherePts
threeSphereFrame 1` satisfies `‖Â‖₂ > 0` and `τ = 0.9 / ‖Â‖₂ ∈ (0, 1 / ‖Â‖₂]`, yet
`1 < ‖I - τ Â‖₂` for EVERY `τ > 0` (including `τ = 0.9 / ‖Â‖₂`). -/
theorem threePointDiffusionCounterexample :
    let A := discreteAmbientLaplacianMatrix (k := 0) threeSpherePts threeSphereFrame 1
    (∀ i : Fin 3, ‖threeSpherePts i‖ = 1) ∧
    (∀ i : Fin 3, Orthonormal ℝ (threeSphereFrame i)) ∧
    0 < ‖A‖ ∧
    (0 < (0.9 : ℝ) / ‖A‖ ∧ (0.9 : ℝ) / ‖A‖ ≤ 1 / ‖A‖) ∧
    (∀ τ : ℝ, 0 < τ → 1 < ‖1 - τ • A‖) := by
  intro A
  have hpts : ∀ i : Fin 3, ‖threeSpherePts i‖ = 1 := by
    intro i
    fin_cases i <;> simp [threeSpherePts, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hframe : ∀ i : Fin 3, Orthonormal ℝ (threeSphereFrame i) := by
    intro i
    rw [orthonormal_iff_ite]
    intro r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      simp [threeSphereFrame, PiLp.inner_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  let idx0 : Fin 0 → Fin 3 := Fin.elim0
  let J0 : MultiIndex 2 0 := ⟨∅, by simp [Set.powersetCard.mem_iff]⟩
  have hJ0_uniq : ∀ J : MultiIndex 2 0, J = J0 := by
    intro J
    apply Subtype.ext
    exact Finset.card_eq_zero.mp (Set.powersetCard.mem_iff.mp J.2)
  have hI0_uniq : ∀ I : Fin 0 → Fin 3, I = idx0 := fun I ↦ funext fun r ↦ Fin.elim0 r
  have hbasis : basisBlockMatrix (k := 0) threeSphereFrame =
      Matrix.of fun p q ↦ if p.1 = q.1 then (1 : ℝ) else 0 := by
    ext ⟨i, I⟩ ⟨j, J⟩
    rw [basisBlockMatrix_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp [localWedgeBasis_def, wedgeArray_def, vecTensorProd_apply]
    · simp [hij]
  have hgram (i j : Fin 3) (L J : MultiIndex 2 0) :
      (alignmentGramMatrix threeSphereFrame i j L J).det = 1 := by
    rw [Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
  have hA_entry (i j : Fin 3) :
      A (i, idx0) (j, idx0) =
        2 * ((if i = j then 1 else 0) - diffusionWeight threeSpherePts 1 i j) := by
    dsimp only [A, discreteAmbientLaplacianMatrix_def]
    rw [Matrix.smul_apply, smul_eq_mul, one_pow, div_one]
    congr 1
    rw [hbasis, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single J0]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single J0]
          · simp only [Matrix.of_apply, Matrix.transpose_apply, ite_true, mul_one,
              Matrix.sub_apply, Matrix.one_apply, connectionLaplacianBlockMatrix_apply, hgram]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
          · intro b _ hb
            exact absurd (hJ0_uniq b) hb
          · intro hJ
            exact absurd (Finset.mem_univ J0) hJ
        · intro a _ hai
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Matrix.of_apply, Ne.symm hai]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · intro x _ hx
        exact absurd (hJ0_uniq x) hx
      · intro hJ
        exact absurd (Finset.mem_univ J0) hJ
    · intro r _ hrj
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [Matrix.of_apply, Matrix.transpose_apply, Ne.symm hrj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  let v : EuclideanSpace ℝ (Fin 3 × (Fin 0 → Fin 3)) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := congrArg (fun u : EuclideanSpace ℝ (Fin 3 × (Fin 0 → Fin 3)) ↦ u (0, idx0)) h0
    simp [v] at hval
  have hAv : A.toEuclideanLin v = 0 := by
    ext ⟨i, I⟩
    rw [hI0_uniq I, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
      Fintype.sum_prod_type]
    have hsum0 :
        (∑ x : Fin 3, ∑ y : Fin 0 → Fin 3, A (i, idx0) (x, y) * v (x, y)) =
          ∑ x : Fin 3, A (i, idx0) (x, idx0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single idx0]
      · simp [v]
      · intro y _ hy
        exact absurd (hI0_uniq y) hy
      · intro h
        exact absurd (Finset.mem_univ idx0) h
    rw [hsum0]
    simp_rw [hA_entry, ← Finset.mul_sum]
    have hsum_i :
        ∑ x : Fin 3,
          ((if i = x then (1 : ℝ) else 0) - diffusionWeight threeSpherePts 1 i x) = 0 := by
      have h1 := sum_diffusionWeight threeSpherePts 1 i
      rw [Fin.sum_univ_three] at h1 ⊢
      fin_cases i <;> simp at h1 ⊢ <;> linarith
    rw [hsum_i, mul_zero]
    rfl
  have hATv : Aᵀ.toEuclideanLin v ≠ 0 := by
    intro h0
    have hval := congrArg (fun u : EuclideanSpace ℝ (Fin 3 × (Fin 0 → Fin 3)) ↦ u (0, idx0)) h0
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
      Fintype.sum_prod_type] at hval
    have hsum0 :
        (∑ x : Fin 3, ∑ y : Fin 0 → Fin 3, Aᵀ (0, idx0) (x, y) * v (x, y)) =
          ∑ x : Fin 3, A (x, idx0) (0, idx0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single idx0]
      · simp [v, Matrix.transpose_apply]
      · intro y _ hy
        exact absurd (hI0_uniq y) hy
      · intro h
        exact absurd (Finset.mem_univ idx0) h
    rw [hsum0] at hval
    simp_rw [hA_entry, ← Finset.mul_sum] at hval
    have hzero_rhs : (0 : EuclideanSpace ℝ (Fin 3 × (Fin 0 → Fin 3))) (0, idx0) = 0 := rfl
    rw [hzero_rhs, mul_eq_zero] at hval
    rcases hval with h2 | hsum
    · norm_num at h2
    · rw [Fin.sum_univ_three] at hsum
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero, zero_sub] at hsum
      have hd0 : threeSpherePts 0 - threeSpherePts 0 = 0 := sub_self _
      have hd01 : ‖threeSpherePts 0 - threeSpherePts 1‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [threeSpherePts]
        norm_num
      have hd02 : ‖threeSpherePts 0 - threeSpherePts 2‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [threeSpherePts]
        norm_num
      have hd12 : ‖threeSpherePts 1 - threeSpherePts 2‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [threeSpherePts]
        norm_num
      have hG00 : gaussianKernel 1 (threeSpherePts 0) (threeSpherePts 0) = 1 := by
        simp [gaussianKernel_def]
      have hG10 : gaussianKernel 1 (threeSpherePts 1) (threeSpherePts 0) = Real.exp (-2) := by
        rw [gaussianKernel_def, norm_sub_rev, hd01]
        norm_num
      have hG20 : gaussianKernel 1 (threeSpherePts 2) (threeSpherePts 0) = Real.exp (-1) := by
        rw [gaussianKernel_def, norm_sub_rev, hd02]
        norm_num
      have hdeg0 : discreteDegree threeSpherePts 1 0 = 1 + Real.exp (-2) + Real.exp (-1) := by
        rw [discreteDegree_def, Fin.sum_univ_three, hG00, gaussianKernel_def, hd01,
          gaussianKernel_def, hd02]
        norm_num
      have hdeg1 : discreteDegree threeSpherePts 1 1 = Real.exp (-2) + 1 + Real.exp (-1) := by
        rw [discreteDegree_def, Fin.sum_univ_three, hG10, gaussianKernel_def, sub_self, norm_zero,
          gaussianKernel_def, hd12]
        norm_num
      have hdeg2 : discreteDegree threeSpherePts 1 2 = Real.exp (-1) + Real.exp (-1) + 1 := by
        rw [discreteDegree_def, Fin.sum_univ_three, hG20, gaussianKernel_def, norm_sub_rev, hd12,
          gaussianKernel_def, sub_self, norm_zero]
        norm_num
      rw [diffusionWeight_def, diffusionWeight_def, diffusionWeight_def, hG00, hG10, hG20,
        hdeg0, hdeg1, hdeg2] at hsum
      have hp0 : 0 < 1 + Real.exp (-2) + Real.exp (-1) := by positivity
      have hp1 : 0 < Real.exp (-2) + 1 + Real.exp (-1) := by positivity
      have hp2 : 0 < Real.exp (-1) + Real.exp (-1) + 1 := by positivity
      have hfield : (1 + Real.exp (-2)) * (Real.exp (-1) + Real.exp (-1) + 1) +
          Real.exp (-1) * (1 + Real.exp (-2) + Real.exp (-1)) =
          (1 + Real.exp (-2) + Real.exp (-1)) * (Real.exp (-1) + Real.exp (-1) + 1) := by
        have h1 : Real.exp (-2) + 1 + Real.exp (-1) = 1 + Real.exp (-2) + Real.exp (-1) := by ring
        rw [h1] at hsum hp1
        field_simp [hp0.ne', hp2.ne'] at hsum
        linarith
      have hexp_eq : Real.exp (-1) = Real.exp (-2) := by nlinarith [Real.exp_pos (-1)]
      have hlin := Real.exp_injective hexp_eq
      linarith
  have hnorm_pos : 0 < ‖A‖ := by
    refine lt_of_le_of_ne (norm_nonneg A) (Ne.symm fun h0 ↦ ?_)
    have hA0 : A = 0 := norm_eq_zero.mp h0
    apply hATv
    simp [hA0]
  exact ⟨hpts, hframe, hnorm_pos,
    ⟨div_pos (by norm_num) hnorm_pos, div_le_div_of_nonneg_right (by norm_num) hnorm_pos.le⟩,
    fun τ hτ ↦ one_lt_l2OpNorm_one_sub_smul_of_kernel_and_transpose_ne_zero A hv_ne hAv hATv hτ⟩

end NonSymmetricCounterexample

/-! ### 4. Repaired stability in the degree-weighted norm -/

section WeightedStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The degree-weighted Euclidean norm `‖u‖_D = √(∑_i d_i u_i²)` associated to positive weights
`d : ι → ℝ`. -/
def weightedEuclideanNorm (d : ι → ℝ) (u : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (∑ i : ι, d i * u i ^ 2)

/-- Symmetrically normalized diffusion Laplacian `c • (1 - D^{-1/2} G D^{-1/2})`, which is
symmetric positive semidefinite for any symmetric nonnegative kernel `G` and positive degrees `d`.
-/
def symmNormalizedLaplacian (G : Matrix ι ι ℝ) (d : ι → ℝ) (c : ℝ) : Matrix ι ι ℝ :=
  c • (1 - Matrix.of fun i j ↦ G i j / (Real.sqrt (d i) * Real.sqrt (d j)))

/-- Symmetry and positive semidefiniteness of `symmNormalizedLaplacian G d c` when `G` is
symmetric with nonnegative entries, `d_i = ∑_j G_{ij} > 0`, and `0 ≤ c`. -/
theorem posSemidef_symmNormalizedLaplacian {G : Matrix ι ι ℝ} (hG_symm : G.IsSymm)
    (hG_nonneg : ∀ i j, 0 ≤ G i j) {d : ι → ℝ} (hd_pos : ∀ i, 0 < d i)
    (hd_sum : ∀ i, ∑ j, G i j = d i) {c : ℝ} (hc : 0 ≤ c) :
    (symmNormalizedLaplacian G d c).PosSemidef := by
  rw [Matrix.PosSemidef]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [symmNormalizedLaplacian, Matrix.conjTranspose_apply, RCLike.star_def,
      RCLike.conj_to_real, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul]
    have hGij : G j i = G i j := congrFun (congrFun hG_symm i) j
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, hGij, mul_comm]
  · rw [Finsupp.sum_fintype x
        (fun i xi ↦ x.sum fun j xj ↦ star xi * symmNormalizedLaplacian G d c i j * xj)
        (fun _ ↦ by simp)]
    have hinner_sum :
        (∑ i : ι, x.sum fun j xj ↦ star (x i) * symmNormalizedLaplacian G d c i j * xj) =
          ∑ i : ι, ∑ j : ι, star (x i) * symmNormalizedLaplacian G d c i j * x j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finsupp.sum_fintype x _ (fun _ ↦ by simp)
    rw [hinner_sum]
    simp only [symmNormalizedLaplacian, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, star_trivial]
    have hfactor :
        (∑ i : ι, ∑ j : ι,
            x i * (c * ((if i = j then (1 : ℝ) else 0) -
              G i j / (Real.sqrt (d i) * Real.sqrt (d j)))) * x j) =
          c * ∑ i : ι, ∑ j : ι,
            x i * ((if i = j then (1 : ℝ) else 0) -
              G i j / (Real.sqrt (d i) * Real.sqrt (d j))) * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor]
    refine mul_nonneg hc ?_
    have hquad :
        (∑ i : ι, ∑ j : ι,
            x i * ((if i = j then (1 : ℝ) else 0) -
              G i j / (Real.sqrt (d i) * Real.sqrt (d j))) * x j) =
          (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
            G i j * (x i / Real.sqrt (d i) - x j / Real.sqrt (d j)) ^ 2 := by
      have hterm1 : (∑ i : ι, x i * x i) =
          ∑ i : ι, ∑ j : ι, G i j * (x i / Real.sqrt (d i)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, hd_sum i, div_pow, Real.sq_sqrt (hd_pos i).le,
          mul_div_cancel₀ _ (hd_pos i).ne', sq]
      have hterm2 : (∑ i : ι, ∑ j : ι, G i j * (x j / Real.sqrt (d j)) ^ 2) =
          ∑ i : ι, x i * x i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym (i : ι) : G i j = G j i := congrFun (congrFun hG_symm j) i
        have hcol : ∑ i : ι, G i j = d j := by
          simp_rw [hsym]
          exact hd_sum j
        rw [← Finset.sum_mul, hcol, div_pow, Real.sq_sqrt (hd_pos j).le,
          mul_div_cancel₀ _ (hd_pos j).ne', sq]
      calc
        ∑ i : ι, ∑ j : ι,
            x i * ((if i = j then (1 : ℝ) else 0) -
              G i j / (Real.sqrt (d i) * Real.sqrt (d j))) * x j =
            (∑ i : ι, x i * x i) -
              ∑ i : ι, ∑ j : ι,
                G i j * ((x i / Real.sqrt (d i)) * (x j / Real.sqrt (d j))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hdiag : (∑ j : ι, x i * (if i = j then (1 : ℝ) else 0) * x j) = x i * x i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hij; simp [Ne.symm hij]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [← hdiag, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, G i j * (x i / Real.sqrt (d i)) ^ 2 +
              (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, G i j * (x j / Real.sqrt (d j)) ^ 2 -
              ∑ i : ι, ∑ j : ι,
                G i j * ((x i / Real.sqrt (d i)) * (x j / Real.sqrt (d j))) := by
          rw [← hterm1, hterm2]
          ring
        _ = (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
              G i j * (x i / Real.sqrt (d i) - x j / Real.sqrt (d j)) ^ 2 := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          have hhalf :
              (∑ i : ι, ∑ j : ι, G i j * ((x i / Real.sqrt (d i)) * (x j / Real.sqrt (d j)))) =
                (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
                  2 * (G i j * ((x i / Real.sqrt (d i)) * (x j / Real.sqrt (d j)))) := by
            simp_rw [← Finset.mul_sum]
            ring
          rw [hhalf, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (hG_nonneg i j) (sq_nonneg _)

/-- **Repaired degree-weighted stability of explicit Euler diffusion**: for the row-normalized
diffusion Laplacian `L = c • (1 - D^{-1} G)`, explicit Euler stepping `u ↦ u - τ L u` is a
contraction in the degree-weighted norm `weightedEuclideanNorm d` for all `0 ≤ τ` with
`τ * ‖symmNormalizedLaplacian G d c‖₂ ≤ 2`. -/
theorem weightedNorm_explicitEulerStep_diffusion_le {G : Matrix ι ι ℝ} (hG_symm : G.IsSymm)
    (hG_nonneg : ∀ i j, 0 ≤ G i j) {d : ι → ℝ} (hd_pos : ∀ i, 0 < d i)
    (hd_sum : ∀ i, ∑ j, G i j = d i) {c : ℝ} (hc : 0 ≤ c)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτS : τ * ‖symmNormalizedLaplacian G d c‖ ≤ 2)
    (u : EuclideanSpace ℝ ι) :
    let L : Matrix ι ι ℝ := c • (1 - Matrix.of fun i j ↦ G i j / d i)
    weightedEuclideanNorm d (explicitEulerStep L τ u) ≤ weightedEuclideanNorm d u := by
  intro L
  let S := symmNormalizedLaplacian G d c
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Real.sqrt (d i) * u i
  have hw_norm : ‖w‖ = weightedEuclideanNorm d u := by
    rw [EuclideanSpace.norm_eq, weightedEuclideanNorm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hd_pos i).le]
  have hstep_w : (1 - τ • S).toEuclideanLin w =
      WithLp.toLp 2 fun i ↦ Real.sqrt (d i) * (explicitEulerStep L τ u) i := by
    ext i
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      S, symmNormalizedLaplacian, Matrix.of_apply, smul_eq_mul, w, explicitEulerStep_def,
      PiLp.sub_apply, PiLp.smul_apply, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_apply, L]
    have hsum_eq :
        ∑ j : ι, ((if i = j then (1 : ℝ) else 0) -
            τ * (c * ((if i = j then (1 : ℝ) else 0) -
              G i j / (Real.sqrt (d i) * Real.sqrt (d j))))) *
          (Real.sqrt (d j) * u j) =
        Real.sqrt (d i) * (u i - τ * (c * (u i - ∑ j : ι, G i j / d i * u j))) := by
      have hterm (j : ι) :
          ((if i = j then (1 : ℝ) else 0) -
              τ * (c * ((if i = j then (1 : ℝ) else 0) -
                G i j / (Real.sqrt (d i) * Real.sqrt (d j))))) *
            (Real.sqrt (d j) * u j) =
          (if i = j then Real.sqrt (d i) * u i else 0) -
            τ * c * (if i = j then Real.sqrt (d i) * u i else 0) +
            τ * c * Real.sqrt (d i) * (G i j / d i * u j) := by
        have hsq_j : Real.sqrt (d j) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos j)).ne'
        have hsq_i : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos i)).ne'
        have hdi : d i = Real.sqrt (d i) * Real.sqrt (d i) :=
          (Real.mul_self_sqrt (hd_pos i).le).symm
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hself : G i i / (Real.sqrt (d i) * Real.sqrt (d i)) = G i i / d i := by rw [← hdi]
          rw [hself]
          ring
        · simp only [hij, ↓reduceIte]
          have h1 : (G i j / (Real.sqrt (d i) * Real.sqrt (d j))) * Real.sqrt (d j) =
              G i j / Real.sqrt (d i) := by
            rw [← div_div, div_mul_cancel₀ _ hsq_j]
          have h2 : Real.sqrt (d i) * (G i j / d i) = G i j / Real.sqrt (d i) := by
            have hd_div : G i j / d i = G i j / (Real.sqrt (d i) * Real.sqrt (d i)) := by rw [← hdi]
            rw [hd_div, ← div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hsq_i]
          calc
            (0 - τ * (c * (0 - G i j / (Real.sqrt (d i) * Real.sqrt (d j))))) *
                (Real.sqrt (d j) * u j) =
              τ * c * ((G i j / (Real.sqrt (d i) * Real.sqrt (d j))) * Real.sqrt (d j)) * u j := by
              ring
            _ = τ * c * (G i j / Real.sqrt (d i)) * u j := by rw [h1]
            _ = τ * c * (Real.sqrt (d i) * (G i j / d i)) * u j := by rw [← h2]
            _ = 0 - τ * c * 0 + τ * c * Real.sqrt (d i) * (G i j / d i * u j) := by ring
      have hsum_ite (a : ℝ) : (∑ j : ι, if i = j then a else 0) = a := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [div_eq_mul_inv, mul_assoc, mul_left_comm (G i _) (d i)⁻¹, ← Finset.mul_sum,
        hsum_ite]
      ring
    have hsum_rhs :
        ∑ j : ι, c * ((if i = j then (1 : ℝ) else 0) - G i j / d i) * u j =
          c * (u i - ∑ j : ι, G i j / d i * u j) := by
      have hterm2 (j : ι) :
          c * ((if i = j then (1 : ℝ) else 0) - G i j / d i) * u j =
            (if i = j then c * u i else 0) - c * (G i j / d i * u j) := by
        by_cases hij : i = j <;> simp [hij] <;> ring
      have hsum_ite (a : ℝ) : (∑ j : ι, if i = j then a else 0) = a := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hterm2]
      rw [Finset.sum_sub_distrib, hsum_ite]
      simp only [div_eq_mul_inv, mul_assoc, mul_left_comm (G i _) (d i)⁻¹, ← Finset.mul_sum]
      ring
    rw [hsum_eq, hsum_rhs]
  have hstep_norm : ‖(1 - τ • S).toEuclideanLin w‖ =
      weightedEuclideanNorm d (explicitEulerStep L τ u) := by
    rw [hstep_w, EuclideanSpace.norm_eq, weightedEuclideanNorm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hd_pos i).le]
  have hcontr : ‖(1 - τ • S).toEuclideanLin w‖ ≤ ‖w‖ := by
    rw [← explicitEulerStep_eq_one_sub_smul]
    exact norm_explicitEulerStep_le_of_posSemidef
      (posSemidef_symmNormalizedLaplacian hG_symm hG_nonneg hd_pos hd_sum hc) hτ0 hτS w
  rwa [hstep_norm, hw_norm] at hcontr

end WeightedStability

end Papers.arxiv_2607_23192.SphereHeatFlow

end
