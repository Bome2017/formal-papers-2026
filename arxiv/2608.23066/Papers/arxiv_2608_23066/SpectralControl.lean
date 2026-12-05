module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Hui Huang, and Hicham
   Kouhkouh, "Convergence of Time-Discrete Finite-Particle Consensus-Based Optimization in Hilbert
   Spaces", arXiv:2608.23066 (2026-08-24), https://arxiv.org/abs/2608.23066.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_23066.Consensus
public import Papers.arxiv_2608_23066.Regularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Spectral Hilbert-Space CBO for 1D Inverse Source PDE Control and Dimension Sensitivity

Formalization of Sections 5.1 and 5.2 of `arXiv:2608.23066` on the infinite-dimensional Hilbert
space `UnitIntervalL2 = Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))`:

* **Section 5.1 (`\label{sec:control of pde}`, `\label{ex:control pde}`)**: Dirichlet sine modes
  `dirichletSineFn`, eigenvalues `dirichletEigenvalue`, strong 1D ODE and homogeneous BCs,
  complete orthonormal basis `dirichletSineMode` / `dirichletSineBasis`, bounded inverse-Laplacian
  operator `poissonSolutionOp`, PDE tracking cost `pdeControlObjective`, exact Parseval energy
  formula, Assumption 4.1-(1) regularity, and unique global minimizer `optimalControl` over all of
  `UnitIntervalL2` with zero Galerkin truncation error (instantiated on `threeModeTarget`).
* **Algorithm 1 (`\label{alg:cbo_pde}`)**: Log-sum-exp stabilized Gibbs weights
  `stableGibbsWeights = gibbsWeights`, coefficient-space `spectralCboStep` and
  `spectralCboTrajectory`, `empiricalSwarmVariance`, Parseval distance identity, and exact
  multi-step trajectory equivariance with `cboTrajectory` under `fourierSynthesis`.
* **Section 5.2 (Dimension Sensitivity)**: Step-function target `stepTargetFn = 1_{[1/4, 3/4]}`,
  exact Fourier sine coefficients `stepTargetCoeff` with infinitely many nonzero modes, isotropic
  `O(M)` variance divergence and stability breakdown vs. uniform `π ^ 2 / 6` inverse-square
  trace-class stability across both experimental parameter regimes, and plateau convergence
  iteration threshold equivalence (`plateauEnergy`, `plateau_threshold_set_eq`).

## Main declarations

* **Dirichlet eigenmodes and $L^2((0, 1))$ basis**: `UnitIntervalL2`, `dirichletSineFn`,
  `dirichletEigenvalue`, `neg_laplacian_dirichletSineFn`, `dirichletSineMode`,
  `orthonormal_dirichletSineMode`, `dirichletSineBasis`, `not_finiteDimensional_unitIntervalL2`.
* **PDE control functional and global minimizer**: `poissonSolutionOp`, `fourierSynthesis`,
  `pdeControlObjective`, `pdeControlGrad`, `spectralControlEnergy`,
  `pdeControlObjective_fourierSynthesis`, `optimalControl`,
  `forall_pdeControlObjective_le_iff_eq_optimalControl`, `threeModeTarget`,
  `threeModeOptimalControl`, `threeModeOptimalControl_is_unique_global_minimizer`.
* **Algorithm 1 and equivariance**: `stableGibbsWeights`, `stableGibbsWeights_eq_gibbsWeights`,
  `spectralConsensusCoeff`, `spectralConsensusDist`, `spectralCboStep`, `spectralCboTrajectory`,
  `fourierSynthesis_spectralCboTrajectory`, `fourierSynthesis_spectralConsensusCoeff_trajectory`,
  `empiricalSwarmVariance`.
* **Dimension sensitivity**: `stepTargetFn`, `stepTargetCoeff`,
  `exists_ge_stepTargetCoeff_ne_zero`, `isotropicEigenvalues`, `traceClassEigenvalues`,
  `truncatedTrace_traceClassEigenvalues_le`, `traceClass_stability_example1`,
  `traceClass_stability_example2`, `plateauEnergy`, `plateau_threshold_iff`,
  `plateau_threshold_set_eq`, `sInf_plateau_threshold_eq`, `isLeast_sInf_plateau_threshold`.

## Source correspondence

Read against `main.tex` lines 956–1223:

* Section 5.1, Example 1 (`\label{sec:control of pde}`, `\label{ex:control pde}`):
  `UnitIntervalL2`, `dirichletSineFn`, `dirichletEigenvalue`, `neg_laplacian_dirichletSineFn`,
  `dirichletSineMode`, `orthonormal_dirichletSineMode`, `poissonSolutionOp`,
  `pdeControlObjective`, `pdeControlObjective_fourierSynthesis`, `optimalControl`,
  `forall_pdeControlObjective_le_iff_eq_optimalControl`, `threeModeTarget`, and
  `threeModeOptimalControl_is_unique_global_minimizer`.
* Section 5.1, Algorithm 1 (`\label{alg:cbo_pde}`):
  `stableGibbsWeights`, `stableGibbsWeights_eq_gibbsWeights`, `spectralConsensusCoeff`,
  `spectralConsensusDist_eq_norm_sub`, `spectralCboStep`, `spectralCboTrajectory`,
  `fourierSynthesis_spectralCboTrajectory`, `fourierSynthesis_spectralConsensusCoeff_trajectory`,
  and `empiricalSwarmVariance`.
* Section 5.2, Example 2 (Dimension Sensitivity):
  `stepTargetFn`, `stepTargetCoeff_eq`, `exists_ge_stepTargetCoeff_ne_zero`,
  `truncatedTrace_isotropicEigenvalues`, `exists_isotropic_consensus_breakdown`,
  `truncatedTrace_traceClassEigenvalues_le`, `traceClass_stability_example1`,
  `traceClass_stability_example2`, `plateauEnergy`, `plateau_threshold_iff`,
  `plateau_threshold_set_eq`, `sInf_plateau_threshold_eq`, and `isLeast_sInf_plateau_threshold`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2608_23066

/-! ### Section 5.1a: Infinite-dimensional $L^2((0, 1))$ carrier and Dirichlet sine eigenmodes -/

section DirichletSineBasis

/-- Canonical infinite-dimensional real Hilbert space $H = L^2((0, 1))$ equipped with restricted
Lebesgue measure. -/
abbrev UnitIntervalL2 : Type := Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

/-- Every function continuous on `[0, 1]` belongs to $L^2((0, 1))$. -/
theorem memLp_unitInterval_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hIcc : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Standard $L^2((0, 1))$ inner product `⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..1, u x * v x` on `MemLp.toLp`
lifts (`main.tex` L973). -/
theorem inner_toLp_unitInterval {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The `(k + 1)`-st normalized Dirichlet Laplacian sine eigenfunction
`φ_k(x) = √2 * sin(((k : ℝ) + 1) * π * x)` (0-indexed `k : ℕ`). -/
noncomputable def dirichletSineFn (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x)

/-- Defining formula for `dirichletSineFn`. -/
theorem dirichletSineFn_def (k : ℕ) (x : ℝ) :
    dirichletSineFn k x = Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x) := by rfl

/-- The `(k + 1)`-st Dirichlet Laplacian eigenvalue `μ_k = (((k : ℝ) + 1) * π) ^ 2`. -/
noncomputable def dirichletEigenvalue (k : ℕ) : ℝ := (((k : ℝ) + 1) * Real.pi) ^ 2

/-- Defining formula for `dirichletEigenvalue`. -/
theorem dirichletEigenvalue_def (k : ℕ) :
    dirichletEigenvalue k = (((k : ℝ) + 1) * Real.pi) ^ 2 := by rfl

/-- Strict positivity `0 < dirichletEigenvalue k` for every `k : ℕ`. -/
theorem dirichletEigenvalue_pos (k : ℕ) : 0 < dirichletEigenvalue k := by
  rw [dirichletEigenvalue_def]; positivity

/-- Non-vanishing of `dirichletEigenvalue k`. -/
theorem dirichletEigenvalue_ne_zero (k : ℕ) : dirichletEigenvalue k ≠ 0 :=
  (dirichletEigenvalue_pos k).ne'

/-- Spectral gap bound `π ^ 2 ≤ dirichletEigenvalue k` for all `k : ℕ`. -/
theorem pi_sq_le_dirichletEigenvalue (k : ℕ) : Real.pi ^ 2 ≤ dirichletEigenvalue k := by
  rw [dirichletEigenvalue_def]
  exact pow_le_pow_left₀ Real.pi_pos.le
    (by nlinarith [Real.pi_pos, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) 2

/-- Continuity of `dirichletSineFn k` on `ℝ`. -/
theorem continuous_dirichletSineFn (k : ℕ) : Continuous (dirichletSineFn k) := by
  unfold dirichletSineFn; fun_prop

/-- Left homogeneous Dirichlet boundary condition `dirichletSineFn k 0 = 0`. -/
@[simp, grind =]
theorem dirichletSineFn_zero (k : ℕ) : dirichletSineFn k 0 = 0 := by simp [dirichletSineFn_def]

/-- Right homogeneous Dirichlet boundary condition `dirichletSineFn k 1 = 0`. -/
@[simp, grind =]
theorem dirichletSineFn_one (k : ℕ) : dirichletSineFn k 1 = 0 := by
  rw [dirichletSineFn_def, mul_one,
    show ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero]

private lemma hasDerivAt_dirichletSineFn (k : ℕ) (x : ℝ) :
    HasDerivAt (dirichletSineFn k)
      (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
        Real.cos (((k : ℝ) + 1) * Real.pi * x)) x := by
  set ω : ℝ := ((k : ℝ) + 1) * Real.pi
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
  refine (((hlin.sin).const_mul (Real.sqrt 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- First spatial derivative of `dirichletSineFn k`. -/
theorem deriv_dirichletSineFn (k : ℕ) (x : ℝ) :
    deriv (dirichletSineFn k) x =
      Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
        Real.cos (((k : ℝ) + 1) * Real.pi * x) :=
  (hasDerivAt_dirichletSineFn k x).deriv

/-- Strong 1D Dirichlet Laplacian eigenvalue identity
`-deriv (deriv (dirichletSineFn k)) x = dirichletEigenvalue k * dirichletSineFn k x`. -/
theorem neg_laplacian_dirichletSineFn (k : ℕ) (x : ℝ) :
    -deriv (deriv (dirichletSineFn k)) x = dirichletEigenvalue k * dirichletSineFn k x := by
  set ω : ℝ := ((k : ℝ) + 1) * Real.pi
  have hd1 : deriv (dirichletSineFn k) = fun t : ℝ ↦ (Real.sqrt 2 * ω) * Real.cos (ω * t) :=
    funext fun t ↦ deriv_dirichletSineFn k t
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
  have hd2 := (hlin.cos).const_mul (Real.sqrt 2 * ω)
  rw [hd1, hd2.deriv, dirichletEigenvalue_def, dirichletSineFn_def]
  dsimp only [ω]; ring

/-- Every `dirichletSineFn k` belongs to $L^2((0, 1))$. -/
theorem memLp_dirichletSineFn (k : ℕ) :
    MemLp (dirichletSineFn k) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_unitInterval_of_continuousOn (continuous_dirichletSineFn k).continuousOn

/-- The `(k + 1)`-st Dirichlet sine mode in `UnitIntervalL2 = Lp ℝ 2 (volume.restrict (Ioo 0 1))`.
-/
noncomputable def dirichletSineMode (k : ℕ) : UnitIntervalL2 :=
  (memLp_dirichletSineFn k).toLp (dirichletSineFn k)

/-- Defining formula for `dirichletSineMode`. -/
theorem dirichletSineMode_def (k : ℕ) :
    dirichletSineMode k = (memLp_dirichletSineFn k).toLp (dirichletSineFn k) := by rfl

/-- Inner product of a `MemLp.toLp` element against `dirichletSineMode k`. -/
theorem inner_toLp_dirichletSineMode (k : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪hf.toLp f, dirichletSineMode k⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * dirichletSineFn k x :=
  inner_toLp_unitInterval hf (memLp_dirichletSineFn k)

private lemma intervalIntegral_cos_int_mul_pi (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hω : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
      (fun x _ ↦ by
        convert ((hasDerivAt_id' x).const_mul ((m : ℝ) * Real.pi)).sin.div_const
          ((m : ℝ) * Real.pi) using 1
        field_simp [hω])
      ((by fun_prop : Continuous fun x : ℝ ↦
        Real.cos ((m : ℝ) * Real.pi * x)).intervalIntegrable 0 1)]
    simp [Real.sin_int_mul_pi]

/-- Exact Kronecker-delta interval integral of `dirichletSineFn k * dirichletSineFn l` on `(0, 1)`
via product-to-sum trigonometry and the Fundamental Theorem of Calculus. -/
theorem intervalIntegral_dirichletSineFn_mul (k l : ℕ) :
    ∫ x in (0 : ℝ)..1, dirichletSineFn k x * dirichletSineFn l x =
      if k = l then 1 else 0 := by
  have hprod : ∀ x : ℝ, dirichletSineFn k x * dirichletSineFn l x =
      Real.cos ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Real.pi * x) -
        Real.cos ((((k : ℤ) + (l : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x) := fun x ↦ by
    rw [dirichletSineFn_def, dirichletSineFn_def,
      show (((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Real.pi * x =
        (((k : ℝ) + 1) * Real.pi * x) - (((l : ℝ) + 1) * Real.pi * x) by push_cast; ring,
      show (((k : ℤ) + (l : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x =
        (((k : ℝ) + 1) * Real.pi * x) + (((l : ℝ) + 1) * Real.pi * x) by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    linear_combination (Real.sin (((k : ℝ) + 1) * Real.pi * x) *
      Real.sin (((l : ℝ) + 1) * Real.pi * x)) * Real.mul_self_sqrt zero_le_two
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.cos ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * Real.pi * x)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.cos ((((k : ℤ) + (l : ℤ) + 2 : ℤ) : ℝ) * Real.pi * x)).intervalIntegrable 0 1),
    intervalIntegral_cos_int_mul_pi, intervalIntegral_cos_int_mul_pi]
  simp [show (k : ℤ) + (l : ℤ) + 2 ≠ 0 by omega, show ((k : ℤ) - (l : ℤ) = 0) ↔ k = l by omega]

/-- Kronecker-delta inner products of `dirichletSineMode` in `UnitIntervalL2`. -/
theorem inner_dirichletSineMode (k l : ℕ) :
    ⟪dirichletSineMode k, dirichletSineMode l⟫_ℝ = if k = l then 1 else 0 := by
  rw [dirichletSineMode_def, dirichletSineMode_def, inner_toLp_unitInterval,
    intervalIntegral_dirichletSineFn_mul]

/-- Exact orthonormality of `dirichletSineMode : ℕ → UnitIntervalL2`. -/
theorem orthonormal_dirichletSineMode : Orthonormal ℝ dirichletSineMode :=
  orthonormal_iff_ite.mpr inner_dirichletSineMode

/-- Exact orthonormality of the first `M` Dirichlet sine modes
`fun k : Fin M ↦ dirichletSineMode k`. -/
theorem orthonormal_dirichletSineMode_fin (M : ℕ) :
    Orthonormal ℝ (fun k : Fin M ↦ dirichletSineMode k) :=
  orthonormal_dirichletSineMode.comp _ Fin.val_injective

/-- `UnitIntervalL2 = Lp ℝ 2 (volume.restrict (Ioo 0 1))` is genuinely infinite-dimensional. -/
theorem not_finiteDimensional_unitIntervalL2 : ¬ FiniteDimensional ℝ UnitIntervalL2 :=
  fun _ ↦ Infinite.not_finite orthonormal_dirichletSineMode.linearIndependent.finite

/-- Completeness of `dirichletSineMode` in `UnitIntervalL2`. -/
theorem orthogonal_span_dirichletSineMode_eq_bot :
    (Submodule.span ℝ (Set.range dirichletSineMode))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have hmem : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
  have horth : ∀ k : ℕ, 0 < k →
      ∫ x in (0 : ℝ)..1,
        (f : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (1 - 0)) = 0 := by
    intro k hk
    have h0 : ⟪dirichletSineMode (k - 1), f⟫_ℝ = 0 := hf _ (Submodule.subset_span ⟨k - 1, rfl⟩)
    rw [L2.inner_def] at h0
    have h1 : ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x * dirichletSineFn (k - 1) x = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine (integral_congr_ae ?_).trans h0
      filter_upwards [(memLp_dirichletSineFn (k - 1)).coeFn_toLp] with x hx
      rw [dirichletSineMode_def, hx, RCLike.inner_apply, conj_trivial]
    have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    rw [show (fun x : ℝ ↦ (f : ℝ → ℝ) x * dirichletSineFn (k - 1) x) = fun x ↦ Real.sqrt 2 *
          ((f : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (1 - 0))) by
        ext x; rw [dirichletSineFn_def, hcast, sub_zero, sub_zero, div_one]; ring,
      intervalIntegral.integral_const_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hint : IntegrableOn (f : ℝ → ℝ) (Ioc 0 1) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by simp)
    exact hmem.integrable one_le_two
  have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hint horth
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm)

/-- Complete orthonormal Hilbert basis `{dirichletSineMode k}_{k : ℕ}` of `UnitIntervalL2`. -/
noncomputable def dirichletSineBasis : HilbertBasis ℕ ℝ UnitIntervalL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletSineMode
    orthogonal_span_dirichletSineMode_eq_bot

@[simp, grind =]
theorem dirichletSineBasis_apply (k : ℕ) : dirichletSineBasis k = dirichletSineMode k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_dirichletSineMode
    orthogonal_span_dirichletSineMode_eq_bot) k

/-- Coordinate evaluation of `dirichletSineBasis.repr` against `dirichletSineMode k`. -/
theorem dirichletSineBasis_repr_apply (u : UnitIntervalL2) (k : ℕ) :
    dirichletSineBasis.repr u k = ⟪dirichletSineMode k, u⟫_ℝ := by
  rw [HilbertBasis.repr_apply_apply, dirichletSineBasis_apply]

end DirichletSineBasis

/-! ### Section 5.1b: Spectral Poisson solution operator, PDE cost, and global minimizer -/

section PdeOptimalControl

private lemma divEigenvalue_sq_le (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    ‖x k / dirichletEigenvalue k‖ ^ 2 ≤ (1 / Real.pi ^ 2) ^ 2 * ‖x k‖ ^ 2 := by
  have hnorm : ‖x k / dirichletEigenvalue k‖ ≤ (1 / Real.pi ^ 2) * ‖x k‖ := by
    rw [norm_div, Real.norm_of_nonneg (dirichletEigenvalue_pos k).le, div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos Real.pi_pos) (pi_sq_le_dirichletEigenvalue k)) (norm_nonneg _)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private lemma memℓp_divEigenvalue (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k ↦ x k / dirichletEigenvalue k) 2 := by
  have hx2 : Summable fun k ↦ ‖x k‖ ^ 2 := by
    simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hsum := Summable.of_nonneg_of_le (fun k ↦ sq_nonneg ‖x k / dirichletEigenvalue k‖)
    (divEigenvalue_sq_le x) (hx2.mul_left _)
  exact memℓp_gen (by simpa using hsum)

private noncomputable def invEigenvalueSeqCLM :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ x k / dirichletEigenvalue k, memℓp_divEigenvalue x⟩
      map_add' := fun x y ↦ lp.ext (funext fun k ↦ add_div (x k) (y k) (dirichletEigenvalue k))
      map_smul' := fun r x ↦ lp.ext (funext fun k ↦
        mul_div_assoc r (x k) (dirichletEigenvalue k)) }
    (1 / Real.pi ^ 2) fun x ↦ by
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have hx2 : Summable fun k ↦ ‖x k‖ ^ 2 := by simpa using (lp.memℓp x).summable h2
      have hnorm_sq : ∀ y : lp (fun _ : ℕ ↦ ℝ) 2, ‖y‖ ^ 2 = ∑' k, ‖y k‖ ^ 2 := fun y ↦ by
        simpa using lp.norm_rpow_eq_tsum h2 y
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hnorm_sq, mul_pow, hnorm_sq, ← tsum_mul_left]
      exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (divEigenvalue_sq_le x)
        (hx2.mul_left _)).tsum_le_tsum (divEigenvalue_sq_le x) (hx2.mul_left _)

/-- Bounded linear inverse Dirichlet Laplacian operator `poissonSolutionOp : H →L[ℝ] H` solving
`-Δy = u` on `(0, 1)` with homogeneous Dirichlet BCs (`y = ∑' k, (⟪φ_k, u⟫ / μ_k) • φ_k`). -/
noncomputable def poissonSolutionOp : UnitIntervalL2 →L[ℝ] UnitIntervalL2 :=
  dirichletSineBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (invEigenvalueSeqCLM.comp
      dirichletSineBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Spectral coordinate formula for `poissonSolutionOp`. -/
@[simp, grind =]
theorem dirichletSineBasis_repr_poissonSolutionOp (u : UnitIntervalL2) (k : ℕ) :
    dirichletSineBasis.repr (poissonSolutionOp u) k =
      dirichletSineBasis.repr u k / dirichletEigenvalue k := by
  change (dirichletSineBasis.repr (dirichletSineBasis.repr.symm
    (invEigenvalueSeqCLM (dirichletSineBasis.repr u)))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

/-- Fourier coefficient identity `⟪φ_k, poissonSolutionOp u⟫ = ⟪φ_k, u⟫ / μ_k`. -/
theorem inner_dirichletSineMode_poissonSolutionOp (u : UnitIntervalL2) (k : ℕ) :
    ⟪dirichletSineMode k, poissonSolutionOp u⟫_ℝ =
      ⟪dirichletSineMode k, u⟫_ℝ / dirichletEigenvalue k := by
  rw [← dirichletSineBasis_repr_apply, dirichletSineBasis_repr_poissonSolutionOp,
    dirichletSineBasis_repr_apply]

/-- Unconditional Hilbert-space spectral expansion `y = ∑' k, (⟪φ_k, u⟫ / μ_k) • φ_k` of
`poissonSolutionOp u` for every `u : UnitIntervalL2` (`main.tex` L977). -/
theorem hasSum_poissonSolutionOp (u : UnitIntervalL2) :
    HasSum (fun k : ℕ ↦ (⟪dirichletSineMode k, u⟫_ℝ / dirichletEigenvalue k) •
      dirichletSineMode k) (poissonSolutionOp u) := by
  have h := dirichletSineBasis.hasSum_repr (poissonSolutionOp u)
  simpa only [dirichletSineBasis_apply, dirichletSineBasis_repr_apply,
    inner_dirichletSineMode_poissonSolutionOp] using h

/-- Eigenvalue action of `poissonSolutionOp` on `dirichletSineMode k`. -/
@[simp, grind =]
theorem poissonSolutionOp_dirichletSineMode (k : ℕ) :
    poissonSolutionOp (dirichletSineMode k) =
      (1 / dirichletEigenvalue k) • dirichletSineMode k := by
  refine dirichletSineBasis.repr.injective (lp.ext (funext fun j ↦ ?_))
  rw [dirichletSineBasis_repr_poissonSolutionOp, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, dirichletSineBasis_repr_apply, inner_dirichletSineMode]
  by_cases hjk : j = k <;> simp [hjk, div_eq_inv_mul]

/-- Operator norm bound `‖poissonSolutionOp u‖ ≤ (1 / π ^ 2) * ‖u‖` for all `u : UnitIntervalL2`.
-/
theorem norm_poissonSolutionOp_apply_le (u : UnitIntervalL2) :
    ‖poissonSolutionOp u‖ ≤ (1 / Real.pi ^ 2) * ‖u‖ := by
  change ‖dirichletSineBasis.repr.symm (invEigenvalueSeqCLM (dirichletSineBasis.repr u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have hle : ‖invEigenvalueSeqCLM‖ ≤ 1 / Real.pi ^ 2 :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  exact (invEigenvalueSeqCLM.le_opNorm (dirichletSineBasis.repr u)).trans
    (by rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Symmetry (`⟪poissonSolutionOp u, v⟫ = ⟪u, poissonSolutionOp v⟫`) on `UnitIntervalL2`. -/
theorem inner_poissonSolutionOp_left (u v : UnitIntervalL2) :
    ⟪poissonSolutionOp u, v⟫_ℝ = ⟪u, poissonSolutionOp v⟫_ℝ := by
  rw [← dirichletSineBasis.repr.inner_map_map (poissonSolutionOp u) v,
    ← dirichletSineBasis.repr.inner_map_map u (poissonSolutionOp v),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, dirichletSineBasis_repr_poissonSolutionOp]; ring

/-- Injectivity of `poissonSolutionOp` on `UnitIntervalL2`. -/
theorem poissonSolutionOp_injective : Function.Injective poissonSolutionOp := fun u v huv ↦
  dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ by
    have hk := congrArg (fun w ↦ dirichletSineBasis.repr w k) huv
    simp only [dirichletSineBasis_repr_poissonSolutionOp] at hk
    exact (div_left_inj₀ (dirichletEigenvalue_ne_zero k)).mp hk))

/-- Finite-mode Fourier synthesis map `fourierSynthesis M c = ∑ k : Fin M, c k • φ_k`. -/
noncomputable def fourierSynthesis (M : ℕ) (c : Fin M → ℝ) : UnitIntervalL2 :=
  ∑ k : Fin M, c k • dirichletSineMode k

/-- Defining formula for `fourierSynthesis`. -/
theorem fourierSynthesis_def (M : ℕ) (c : Fin M → ℝ) :
    fourierSynthesis M c = ∑ k : Fin M, c k • dirichletSineMode k := by rfl

@[simp]
theorem fourierSynthesis_zero (M : ℕ) : fourierSynthesis M 0 = 0 := by simp [fourierSynthesis_def]

theorem fourierSynthesis_add (M : ℕ) (c d : Fin M → ℝ) :
    fourierSynthesis M (fun k ↦ c k + d k) = fourierSynthesis M c + fourierSynthesis M d := by
  simp_rw [fourierSynthesis_def, add_smul, Finset.sum_add_distrib]

theorem fourierSynthesis_sub (M : ℕ) (c d : Fin M → ℝ) :
    fourierSynthesis M (fun k ↦ c k - d k) = fourierSynthesis M c - fourierSynthesis M d := by
  simp_rw [fourierSynthesis_def, sub_smul, Finset.sum_sub_distrib]

theorem fourierSynthesis_smul (M : ℕ) (r : ℝ) (c : Fin M → ℝ) :
    fourierSynthesis M (fun k ↦ r * c k) = r • fourierSynthesis M c := by
  simp_rw [fourierSynthesis_def, Finset.smul_sum, smul_smul]

/-- Every synthesized state `fourierSynthesis M c` belongs to the `M`-mode active subspace. -/
theorem fourierSynthesis_mem_activeSubspace (M : ℕ) (c : Fin M → ℝ) :
    fourierSynthesis M c ∈ activeSubspace (fun k : Fin M ↦ dirichletSineMode k) :=
  sum_smul_mem_activeSubspace (fun k : Fin M ↦ dirichletSineMode k) c

/-- Characterization of `activeSubspace (fun k : Fin M ↦ dirichletSineMode k)` as the range of
`fourierSynthesis M`. -/
theorem mem_activeSubspace_iff_exists_fourierSynthesis {M : ℕ} {u : UnitIntervalL2} :
    u ∈ activeSubspace (fun k : Fin M ↦ dirichletSineMode k) ↔
      ∃ c : Fin M → ℝ, fourierSynthesis M c = u := by
  rw [mem_activeSubspace_iff, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun c ↦ by rw [fourierSynthesis_def]

/-- Exact Parseval inner-product identity on `fourierSynthesis M`. -/
theorem inner_fourierSynthesis (M : ℕ) (c d : Fin M → ℝ) :
    ⟪fourierSynthesis M c, fourierSynthesis M d⟫_ℝ = ∑ k : Fin M, c k * d k := by
  rw [fourierSynthesis_def, fourierSynthesis_def, (orthonormal_dirichletSineMode_fin M).inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [starRingEnd_apply, star_trivial]

/-- Coordinate recovery `⟪dirichletSineMode k, fourierSynthesis M c⟫ = c k` for `k : Fin M`. -/
@[simp, grind =]
theorem inner_dirichletSineMode_fourierSynthesis {M : ℕ} (c : Fin M → ℝ) (k : Fin M) :
    ⟪dirichletSineMode k, fourierSynthesis M c⟫_ℝ = c k := by
  rw [fourierSynthesis_def, inner_sum]
  simp_rw [real_inner_smul_right, inner_dirichletSineMode]
  have hsum : ∑ l : Fin M, c l * (if (k : ℕ) = (l : ℕ) then (1 : ℝ) else 0) =
      ∑ l : Fin M, if l = k then c l else 0 :=
    Finset.sum_congr rfl fun l _ ↦ by
      by_cases hlk : l = k
      · subst hlk; simp
      · simp [hlk, show (k : ℕ) ≠ (l : ℕ) from fun h ↦ hlk (Fin.ext h.symm)]
  rw [hsum, Finset.sum_ite_eq' Finset.univ k]
  simp

/-- High-frequency vanishing `⟪dirichletSineMode k, fourierSynthesis M c⟫ = 0` for `M ≤ k`. -/
theorem inner_dirichletSineMode_fourierSynthesis_of_ge {M : ℕ} (c : Fin M → ℝ) {k : ℕ}
    (hk : M ≤ k) : ⟪dirichletSineMode k, fourierSynthesis M c⟫_ℝ = 0 := by
  rw [fourierSynthesis_def, inner_sum]
  exact Finset.sum_eq_zero fun l _ ↦ by
    rw [real_inner_smul_right, inner_dirichletSineMode]; simp [show k ≠ (l : ℕ) by omega]

/-- Every `u ∈ activeSubspace` equals the synthesis of its first `M` Fourier coefficients. -/
theorem fourierSynthesis_inner_eq_self {M : ℕ} {u : UnitIntervalL2}
    (hu : u ∈ activeSubspace (fun k : Fin M ↦ dirichletSineMode k)) :
    fourierSynthesis M (fun k : Fin M ↦ ⟪dirichletSineMode k, u⟫_ℝ) = u := by
  obtain ⟨c, rfl⟩ := mem_activeSubspace_iff_exists_fourierSynthesis.mp hu
  congr 1; ext k; exact inner_dirichletSineMode_fourierSynthesis c k

/-- Parseval squared-norm identity `‖fourierSynthesis M c‖ ^ 2 = ∑ k : Fin M, c k ^ 2`. -/
theorem norm_sq_fourierSynthesis (M : ℕ) (c : Fin M → ℝ) :
    ‖fourierSynthesis M c‖ ^ 2 = ∑ k : Fin M, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fourierSynthesis]; simp_rw [sq]

/-- Parseval norm identity `‖fourierSynthesis M c‖ = √(∑ k : Fin M, c k ^ 2)`. -/
theorem norm_fourierSynthesis (M : ℕ) (c : Fin M → ℝ) :
    ‖fourierSynthesis M c‖ = Real.sqrt (∑ k : Fin M, c k ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fourierSynthesis]

/-- Analytical spectral inversion of `-Δ` within the active subspace (`main.tex` L981). -/
theorem poissonSolutionOp_fourierSynthesis (M : ℕ) (c : Fin M → ℝ) :
    poissonSolutionOp (fourierSynthesis M c) =
      fourierSynthesis M (fun k ↦ c k / dirichletEigenvalue k) := by
  simp_rw [fourierSynthesis_def, map_sum, map_smul, poissonSolutionOp_dirichletSineMode,
    smul_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; ring

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {g' : ι → ℝ}
    {x : ℝ} (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, g i t) (∑ i ∈ s, g' i) x := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using hasDerivAt_const x (0 : ℝ)
  | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      exact (hg a (Finset.mem_cons_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- Strong boundary-value verification for finite-mode states:
`y(x) = ∑ k : Fin M, (c k / μ_k) * φ_k(x)` satisfies `y 0 = 0`, `y 1 = 0`, and
`-y''(x) = ∑ k : Fin M, c k * φ_k(x)` for all `x : ℝ` (`main.tex` L968, L981). -/
theorem strong_poisson_bvp_fourierSynthesis {M : ℕ} (c : Fin M → ℝ) :
    let y : ℝ → ℝ := fun x ↦ ∑ k : Fin M, (c k / dirichletEigenvalue k) * dirichletSineFn k x
    y 0 = 0 ∧ y 1 = 0 ∧
      ∀ x : ℝ, -deriv (deriv y) x = ∑ k : Fin M, c k * dirichletSineFn k x := by
  intro y
  refine ⟨by simp [y], by simp [y], fun x ↦ ?_⟩
  have hd1 : deriv y = fun t ↦
      ∑ k : Fin M, (c k / dirichletEigenvalue k) * deriv (dirichletSineFn k) t :=
    funext fun t ↦ (hasDerivAt_finset_sum Finset.univ fun k _ ↦ by
      simpa only [deriv_dirichletSineFn] using
        (hasDerivAt_dirichletSineFn k t).const_mul (c k / dirichletEigenvalue k)).deriv
  have hd2 : HasDerivAt (deriv y)
      (∑ k : Fin M, (c k / dirichletEigenvalue k) * deriv (deriv (dirichletSineFn k)) x) x := by
    rw [hd1]
    refine hasDerivAt_finset_sum Finset.univ fun k _ ↦ ?_
    set ω : ℝ := ((k : ℝ) + 1) * Real.pi
    have hcos : HasDerivAt (deriv (dirichletSineFn k))
        ((Real.sqrt 2 * ω) * (-Real.sin (ω * x) * ω)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
      exact ((hlin.cos).const_mul (Real.sqrt 2 * ω)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only [ω]; exact deriv_dirichletSineFn k t)
    simpa only [hcos.deriv] using hcos.const_mul (c k / dirichletEigenvalue k)
  rw [hd2.deriv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlap := neg_laplacian_dirichletSineFn k x
  have hμ := dirichletEigenvalue_ne_zero k
  calc
    -((c k / dirichletEigenvalue k) * deriv (deriv (dirichletSineFn k)) x)
        = (c k / dirichletEigenvalue k) * (-deriv (deriv (dirichletSineFn k)) x) := by ring
    _ = (c k / dirichletEigenvalue k) * (dirichletEigenvalue k * dirichletSineFn k x) := by
          rw [hlap]
    _ = c k * dirichletSineFn k x := by field_simp [hμ]

/-- Inverse-source PDE optimal control objective (`\label{ex:control pde}`, `main.tex` L967):
`ℰ(u) = (1 / 2) * ‖poissonSolutionOp u - y_d‖ ^ 2 + (ν / 2) * ‖u‖ ^ 2`. -/
noncomputable def pdeControlObjective (ν : ℝ) (y_d u : UnitIntervalL2) : ℝ :=
  (1 / 2) * ‖poissonSolutionOp u - y_d‖ ^ 2 + (ν / 2) * ‖u‖ ^ 2

/-- Defining formula for `pdeControlObjective`. -/
theorem pdeControlObjective_def (ν : ℝ) (y_d u : UnitIntervalL2) :
    pdeControlObjective ν y_d u =
      (1 / 2) * ‖poissonSolutionOp u - y_d‖ ^ 2 + (ν / 2) * ‖u‖ ^ 2 := by rfl

/-- Nonnegativity of `pdeControlObjective ν y_d u` whenever `0 ≤ ν`. -/
theorem pdeControlObjective_nonneg {ν : ℝ} (hν : 0 ≤ ν) (y_d u : UnitIntervalL2) :
    0 ≤ pdeControlObjective ν y_d u := by rw [pdeControlObjective_def]; positivity

/-- Frequency-domain energy formula (`main.tex` L982 & Algorithm 1 line 8):
`(1 / 2) * ∑ k : Fin M, ((c k / μ_k - d k) ^ 2 + ν * c k ^ 2)`. -/
noncomputable def spectralControlEnergy {M : ℕ} (ν : ℝ) (d c : Fin M → ℝ) : ℝ :=
  (1 / 2) * ∑ k : Fin M, ((c k / dirichletEigenvalue k - d k) ^ 2 + ν * c k ^ 2)

/-- Defining formula for `spectralControlEnergy`. -/
theorem spectralControlEnergy_def {M : ℕ} (ν : ℝ) (d c : Fin M → ℝ) :
    spectralControlEnergy ν d c =
      (1 / 2) * ∑ k : Fin M, ((c k / dirichletEigenvalue k - d k) ^ 2 + ν * c k ^ 2) := by rfl

/-- Exact Parseval identity equating the continuous $L^2((0, 1))$ PDE tracking objective to the
discrete `Fin M` frequency-domain sum (`main.tex` L982). -/
theorem pdeControlObjective_fourierSynthesis (ν : ℝ) {M : ℕ} (d c : Fin M → ℝ) :
    pdeControlObjective ν (fourierSynthesis M d) (fourierSynthesis M c) =
      spectralControlEnergy ν d c := by
  rw [pdeControlObjective_def, spectralControlEnergy_def, poissonSolutionOp_fourierSynthesis,
    ← fourierSynthesis_sub, norm_sq_fourierSynthesis, norm_sq_fourierSynthesis,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Explicit Hilbert-space Fréchet gradient field of `pdeControlObjective ν y_d`:
`∇ℰ(u) = poissonSolutionOp (poissonSolutionOp u - y_d) + ν • u`. -/
noncomputable def pdeControlGrad (ν : ℝ) (y_d u : UnitIntervalL2) : UnitIntervalL2 :=
  poissonSolutionOp (poissonSolutionOp u - y_d) + ν • u

/-- Defining formula for `pdeControlGrad`. -/
theorem pdeControlGrad_def (ν : ℝ) (y_d u : UnitIntervalL2) :
    pdeControlGrad ν y_d u = poissonSolutionOp (poissonSolutionOp u - y_d) + ν • u := by rfl

/-- Exact second-order Taylor identity for `pdeControlObjective` on all of `UnitIntervalL2`. -/
theorem pdeControlObjective_sub_eq (ν : ℝ) (y_d u v : UnitIntervalL2) :
    pdeControlObjective ν y_d v - pdeControlObjective ν y_d u =
      ⟪pdeControlGrad ν y_d u, v - u⟫_ℝ +
        (1 / 2) * ‖poissonSolutionOp (v - u)‖ ^ 2 + (ν / 2) * ‖v - u‖ ^ 2 := by
  set w : UnitIntervalL2 := v - u
  have hv : v = u + w := (add_sub_cancel u v).symm
  have h1 : ‖poissonSolutionOp v - y_d‖ ^ 2 =
      ‖poissonSolutionOp u - y_d‖ ^ 2 +
        2 * ⟪poissonSolutionOp (poissonSolutionOp u - y_d), w⟫_ℝ +
        ‖poissonSolutionOp w‖ ^ 2 := by
    rw [hv, map_add, show poissonSolutionOp u + poissonSolutionOp w - y_d =
      (poissonSolutionOp u - y_d) + poissonSolutionOp w by abel, norm_add_sq_real,
      ← inner_poissonSolutionOp_left (poissonSolutionOp u - y_d) w]
  have h2 : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := by rw [hv, norm_add_sq_real]
  rw [pdeControlObjective_def, pdeControlObjective_def, pdeControlGrad_def, h1, h2,
    inner_add_left, real_inner_smul_left]
  dsimp only [w]; ring

/-- Global Fréchet differentiability of `pdeControlObjective ν y_d` on `UnitIntervalL2`. -/
theorem hasFDerivAt_pdeControlObjective (ν : ℝ) (y_d u : UnitIntervalL2) :
    HasFDerivAt (pdeControlObjective ν y_d) (innerSL ℝ (pdeControlGrad ν y_d u)) u := by
  have hnorm_half : ∀ z : UnitIntervalL2,
      HasFDerivAt (fun w : UnitIntervalL2 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ z) z := fun z ↦ by
    refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h; simp [nsmul_eq_mul]
  have htrack : HasFDerivAt
      (fun w : UnitIntervalL2 ↦ (1 / 2 : ℝ) * ‖poissonSolutionOp w - y_d‖ ^ 2)
      ((innerSL ℝ (poissonSolutionOp u - y_d)).comp poissonSolutionOp) u :=
    ((hnorm_half (poissonSolutionOp u - y_d)).comp u
      (poissonSolutionOp.hasFDerivAt.sub_const y_d)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hpen : HasFDerivAt (fun w : UnitIntervalL2 ↦ (ν / 2 : ℝ) * ‖w‖ ^ 2)
      (ν • innerSL ℝ u) u :=
    ((hnorm_half u).const_mul ν).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)
  refine ((htrack.add hpen).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (pdeControlObjective_def _ _ _).symm)).congr_fderiv ?_
  ext h
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    pdeControlGrad_def, inner_add_left, real_inner_smul_left, inner_poissonSolutionOp_left,
    smul_eq_mul]

/-- Strong monotonicity `ν * ‖u - v‖ ^ 2 ≤ ⟪∇ℰ(u) - ∇ℰ(v), u - v⟫` of `pdeControlGrad ν y_d`. -/
theorem inner_pdeControlGrad_sub_ge (ν : ℝ) (y_d u v : UnitIntervalL2) :
    ν * ‖u - v‖ ^ 2 ≤ ⟪pdeControlGrad ν y_d u - pdeControlGrad ν y_d v, u - v⟫_ℝ := by
  have hsub : pdeControlGrad ν y_d u - pdeControlGrad ν y_d v =
      poissonSolutionOp (poissonSolutionOp (u - v)) + ν • (u - v) := by
    rw [pdeControlGrad_def, pdeControlGrad_def,
      show (poissonSolutionOp (poissonSolutionOp u - y_d) + ν • u) -
          (poissonSolutionOp (poissonSolutionOp v - y_d) + ν • v) =
        (poissonSolutionOp (poissonSolutionOp u - y_d) -
          poissonSolutionOp (poissonSolutionOp v - y_d)) + (ν • u - ν • v) by abel,
      ← map_sub, show (poissonSolutionOp u - y_d) - (poissonSolutionOp v - y_d) =
        poissonSolutionOp u - poissonSolutionOp v by abel, ← map_sub, ← smul_sub]
  rw [hsub, inner_add_left, inner_poissonSolutionOp_left, real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖poissonSolutionOp (u - v)‖]

/-- Assumption 4.1-(1) one-sided Lipschitz (semiconvexity) verification for `pdeControlGrad`. -/
theorem isOneSidedLipschitzGrad_pdeControlGrad {ν C : ℝ} (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (y_d : UnitIntervalL2) : IsOneSidedLipschitzGrad C (pdeControlGrad ν y_d) := by
  rw [isOneSidedLipschitzGrad_iff]; intro u v
  exact ((by nlinarith [sq_nonneg ‖u - v‖] : -C * ‖u - v‖ ^ 2 ≤ 0).trans
    (mul_nonneg hν (sq_nonneg _))).trans (inner_pdeControlGrad_sub_ge ν y_d u v)

/-- Assumption 4.1-(1) global quadratic Taylor upper bound (`HasQuadUpperBound`) for
`pdeControlObjective ν y_d` with positive constant `L = ν + 1 / π ^ 4`. -/
theorem hasQuadUpperBound_pdeControlObjective (ν : ℝ) (y_d : UnitIntervalL2) :
    HasQuadUpperBound (ν + 1 / Real.pi ^ 4) (pdeControlObjective ν y_d)
      (pdeControlGrad ν y_d) := by
  rw [hasQuadUpperBound_iff]; intro u v; rw [pdeControlObjective_sub_eq]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (norm_poissonSolutionOp_apply_le (v - u)) 2
  have hsq : ‖poissonSolutionOp (v - u)‖ ^ 2 ≤ (1 / Real.pi ^ 4) * ‖v - u‖ ^ 2 :=
    hpow.trans_eq (by ring)
  linarith

/-- Assumption 4.1-(1) continuous Fréchet differentiability `ContDiff ℝ 1` of
`pdeControlObjective ν y_d` on `UnitIntervalL2`. -/
theorem contDiff_one_pdeControlObjective {ν : ℝ} (hν : 0 ≤ ν) (y_d : UnitIntervalL2) :
    ContDiff ℝ 1 (pdeControlObjective ν y_d) :=
  contDiff_one_of_osl_of_quadUpperBound (hasFDerivAt_pdeControlObjective ν y_d)
    (isOneSidedLipschitzGrad_pdeControlGrad hν zero_le_one y_d)
    (hasQuadUpperBound_pdeControlObjective ν y_d)

/-- Frequency-domain optimal control coefficients `u_k^* = (d_k * μ_k) / (1 + ν * μ_k ^ 2)`
(`main.tex` L979). -/
noncomputable def optimalControlCoeff {M : ℕ} (ν : ℝ) (d : Fin M → ℝ) (k : Fin M) : ℝ :=
  (d k * dirichletEigenvalue k) / (1 + ν * dirichletEigenvalue k ^ 2)

/-- Defining formula for `optimalControlCoeff`. -/
theorem optimalControlCoeff_def {M : ℕ} (ν : ℝ) (d : Fin M → ℝ) (k : Fin M) :
    optimalControlCoeff ν d k =
      (d k * dirichletEigenvalue k) / (1 + ν * dirichletEigenvalue k ^ 2) := by rfl

/-- Exact analytical optimal control `u^* = ∑ k : Fin M, u_k^* • φ_k` (`main.tex` L979). -/
noncomputable def optimalControl (M : ℕ) (ν : ℝ) (d : Fin M → ℝ) : UnitIntervalL2 :=
  fourierSynthesis M (optimalControlCoeff ν d)

/-- Defining formula for `optimalControl`. -/
theorem optimalControl_def (M : ℕ) (ν : ℝ) (d : Fin M → ℝ) :
    optimalControl M ν d = fourierSynthesis M (optimalControlCoeff ν d) := by rfl

/-- `optimalControl M ν d` resides inside `activeSubspace (fun k : Fin M ↦ dirichletSineMode k)`.
-/
theorem optimalControl_mem_activeSubspace (M : ℕ) (ν : ℝ) (d : Fin M → ℝ) :
    optimalControl M ν d ∈ activeSubspace (fun k : Fin M ↦ dirichletSineMode k) :=
  fourierSynthesis_mem_activeSubspace M _

/-- First-order optimality `∇ℰ(u^*) = 0` in the full infinite-dimensional space `UnitIntervalL2`.
-/
theorem pdeControlGrad_optimalControl {M : ℕ} {ν : ℝ} (hν : 0 < ν) (d : Fin M → ℝ) :
    pdeControlGrad ν (fourierSynthesis M d) (optimalControl M ν d) = 0 := by
  rw [pdeControlGrad_def, optimalControl_def, poissonSolutionOp_fourierSynthesis,
    ← fourierSynthesis_sub, poissonSolutionOp_fourierSynthesis, ← fourierSynthesis_smul,
    ← fourierSynthesis_add]
  convert fourierSynthesis_zero M with k
  simp only [optimalControlCoeff_def, Pi.zero_apply]
  have hμ : dirichletEigenvalue k ≠ 0 := dirichletEigenvalue_ne_zero k
  have hden : 1 + ν * dirichletEigenvalue k ^ 2 ≠ 0 := by positivity
  field_simp [hμ, hden]; ring

/-- Exact quadratic optimality gap over **all** `u : UnitIntervalL2`. -/
theorem pdeControlObjective_sub_optimalControl {M : ℕ} {ν : ℝ} (hν : 0 < ν) (d : Fin M → ℝ)
    (u : UnitIntervalL2) :
    pdeControlObjective ν (fourierSynthesis M d) u -
        pdeControlObjective ν (fourierSynthesis M d) (optimalControl M ν d) =
      (1 / 2) * ‖poissonSolutionOp (u - optimalControl M ν d)‖ ^ 2 +
        (ν / 2) * ‖u - optimalControl M ν d‖ ^ 2 := by
  rw [pdeControlObjective_sub_eq ν (fourierSynthesis M d) (optimalControl M ν d) u,
    pdeControlGrad_optimalControl hν d, inner_zero_left, zero_add]

/-- Global minimality `ℰ(u^*) ≤ ℰ(u)` over **all** `u : UnitIntervalL2` (`main.tex` L978–991). -/
theorem pdeControlObjective_optimalControl_le {M : ℕ} {ν : ℝ} (hν : 0 < ν) (d : Fin M → ℝ)
    (u : UnitIntervalL2) :
    pdeControlObjective ν (fourierSynthesis M d) (optimalControl M ν d) ≤
      pdeControlObjective ν (fourierSynthesis M d) u := by
  have hgap := pdeControlObjective_sub_optimalControl hν d u
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖poissonSolutionOp (u - optimalControl M ν d)‖ ^ 2 +
      (ν / 2) * ‖u - optimalControl M ν d‖ ^ 2 := by positivity
  linarith

/-- Unique global minimizer characterization on the entire Hilbert space `UnitIntervalL2`. -/
theorem forall_pdeControlObjective_le_iff_eq_optimalControl {M : ℕ} {ν : ℝ} (hν : 0 < ν)
    (d : Fin M → ℝ) (u : UnitIntervalL2) :
    (∀ v : UnitIntervalL2,
      pdeControlObjective ν (fourierSynthesis M d) u ≤
        pdeControlObjective ν (fourierSynthesis M d) v) ↔
      u = optimalControl M ν d := by
  refine ⟨fun hmin ↦ ?_, by rintro rfl v; exact pdeControlObjective_optimalControl_le hν d v⟩
  have hle := hmin (optimalControl M ν d)
  have hgap := pdeControlObjective_sub_optimalControl hν d u
  have hS_nn : 0 ≤ (1 / 2 : ℝ) * ‖poissonSolutionOp (u - optimalControl M ν d)‖ ^ 2 := by
    positivity
  have hmul : (ν / 2) * ‖u - optimalControl M ν d‖ ^ 2 ≤ 0 := by linarith
  have hsq : ‖u - optimalControl M ν d‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hmul (by positivity : 0 < ν / 2)
  have hzero : ‖u - optimalControl M ν d‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (u - optimalControl M ν d)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Zero Galerkin spatial truncation error (`main.tex` L986–991, L1104): when `y_d` lies in the
`M`-mode active subspace (`0 < ν`), `pdeControlObjective ν y_d` attains a unique global minimizer
`u_star` on all of `UnitIntervalL2`, `u_star` belongs to the active subspace, and the Galerkin
subspace minimum coincides with the infinite-dimensional minimum over `UnitIntervalL2`. -/
theorem existsUnique_global_minimizer_in_activeSubspace {M : ℕ} {ν : ℝ} (hν : 0 < ν)
    {y_d : UnitIntervalL2}
    (hy : y_d ∈ activeSubspace (fun k : Fin M ↦ dirichletSineMode k)) :
    ∃! u_star : UnitIntervalL2,
      (∀ v : UnitIntervalL2, pdeControlObjective ν y_d u_star ≤ pdeControlObjective ν y_d v) ∧
        u_star ∈ activeSubspace (fun k : Fin M ↦ dirichletSineMode k) ∧
        IsLeast (pdeControlObjective ν y_d ''
          (activeSubspace (fun k : Fin M ↦ dirichletSineMode k) : Set UnitIntervalL2))
          (pdeControlObjective ν y_d u_star) ∧
        IsLeast (pdeControlObjective ν y_d '' Set.univ) (pdeControlObjective ν y_d u_star) ∧
        0 ≤ pdeControlObjective ν y_d u_star := by
  set d : Fin M → ℝ := fun k ↦ ⟪dirichletSineMode k, y_d⟫_ℝ
  rw [← fourierSynthesis_inner_eq_self hy]
  refine ⟨optimalControl M ν d, ⟨pdeControlObjective_optimalControl_le hν d,
    optimalControl_mem_activeSubspace M ν d,
    ⟨⟨optimalControl M ν d, optimalControl_mem_activeSubspace M ν d, rfl⟩, ?_⟩,
    ⟨⟨optimalControl M ν d, mem_univ _, rfl⟩, ?_⟩,
    pdeControlObjective_nonneg hν.le _ _⟩, fun u h ↦
      (forall_pdeControlObjective_le_iff_eq_optimalControl hν d u).mp h.1⟩
  · rintro _ ⟨v, _, rfl⟩; exact pdeControlObjective_optimalControl_le hν d v
  · rintro _ ⟨v, _, rfl⟩; exact pdeControlObjective_optimalControl_le hν d v

/-- Concrete 3-mode target state `y_d = 2 • φ₀ - φ₁ + (1 / 2) • φ₂` (`main.tex` L988 & L1104). -/
noncomputable def threeModeTarget : UnitIntervalL2 :=
  (2 : ℝ) • dirichletSineMode 0 - dirichletSineMode 1 + (1 / 2 : ℝ) • dirichletSineMode 2

/-- Defining formula for `threeModeTarget`. -/
theorem threeModeTarget_def :
    threeModeTarget =
      (2 : ℝ) • dirichletSineMode 0 - dirichletSineMode 1 +
        (1 / 2 : ℝ) • dirichletSineMode 2 := by rfl

/-- Exact analytical minimizer for `threeModeTarget` (`main.tex` L979, L988). -/
noncomputable def threeModeOptimalControl (ν : ℝ) : UnitIntervalL2 :=
  ((2 * dirichletEigenvalue 0) / (1 + ν * dirichletEigenvalue 0 ^ 2)) • dirichletSineMode 0 -
    (dirichletEigenvalue 1 / (1 + ν * dirichletEigenvalue 1 ^ 2)) • dirichletSineMode 1 +
    (((1 / 2 : ℝ) * dirichletEigenvalue 2) / (1 + ν * dirichletEigenvalue 2 ^ 2)) •
      dirichletSineMode 2

/-- Defining formula for `threeModeOptimalControl`. -/
theorem threeModeOptimalControl_def (ν : ℝ) :
    threeModeOptimalControl ν =
      ((2 * dirichletEigenvalue 0) / (1 + ν * dirichletEigenvalue 0 ^ 2)) • dirichletSineMode 0 -
        (dirichletEigenvalue 1 / (1 + ν * dirichletEigenvalue 1 ^ 2)) • dirichletSineMode 1 +
        (((1 / 2 : ℝ) * dirichletEigenvalue 2) / (1 + ν * dirichletEigenvalue 2 ^ 2)) •
          dirichletSineMode 2 := by rfl

private noncomputable def threeModeCoeff (M : ℕ) (k : Fin M) : ℝ :=
  if (k : ℕ) = 0 then 2 else if (k : ℕ) = 1 then -1 else if (k : ℕ) = 2 then 1 / 2 else 0

private lemma fourierSynthesis_threeModeCoeff {M : ℕ} (hM : 3 ≤ M) :
    fourierSynthesis M (threeModeCoeff M) = threeModeTarget := by
  let k0 : Fin M := ⟨0, by omega⟩
  let k1 : Fin M := ⟨1, by omega⟩
  let k2 : Fin M := ⟨2, by omega⟩
  have h01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; norm_num [k0, k1] at this
  have h02 : k0 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; norm_num [k0, k2] at this
  have h12 : k1 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; norm_num [k1, k2] at this
  let s : Finset (Fin M) := {k0, k1, k2}
  rw [fourierSynthesis_def, ← Finset.sum_subset (Finset.subset_univ s)]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp only [threeModeCoeff, k0, k1, k2, ↓reduceIte]
    norm_num; rw [threeModeTarget_def]; module
  · intro k _ hks
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hks (by simp [s, show k = k0 from Fin.ext h])
    have hk1 : (k : ℕ) ≠ 1 := fun h ↦ hks (by simp [s, show k = k1 from Fin.ext h])
    have hk2 : (k : ℕ) ≠ 2 := fun h ↦ hks (by simp [s, show k = k2 from Fin.ext h])
    simp [threeModeCoeff, hk0, hk1, hk2]

private lemma optimalControl_threeModeCoeff {M : ℕ} (hM : 3 ≤ M) (ν : ℝ) :
    optimalControl M ν (threeModeCoeff M) = threeModeOptimalControl ν := by
  let k0 : Fin M := ⟨0, by omega⟩
  let k1 : Fin M := ⟨1, by omega⟩
  let k2 : Fin M := ⟨2, by omega⟩
  have h01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; norm_num [k0, k1] at this
  have h02 : k0 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; norm_num [k0, k2] at this
  have h12 : k1 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; norm_num [k1, k2] at this
  let s : Finset (Fin M) := {k0, k1, k2}
  rw [optimalControl_def, fourierSynthesis_def, ← Finset.sum_subset (Finset.subset_univ s)]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp only [optimalControlCoeff_def, threeModeCoeff, k0, k1, k2, ↓reduceIte]
    norm_num; rw [threeModeOptimalControl_def]; module
  · intro k _ hks
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hks (by simp [s, show k = k0 from Fin.ext h])
    have hk1 : (k : ℕ) ≠ 1 := fun h ↦ hks (by simp [s, show k = k1 from Fin.ext h])
    have hk2 : (k : ℕ) ≠ 2 := fun h ↦ hks (by simp [s, show k = k2 from Fin.ext h])
    simp [optimalControlCoeff_def, threeModeCoeff, hk0, hk1, hk2]

/-- For every `M ≥ 3` (e.g. `M = 10`, `main.tex` L986 & L1104), both `threeModeTarget` and
`threeModeOptimalControl ν` belong to `activeSubspace (fun k : Fin M ↦ dirichletSineMode k)`. -/
theorem threeModeTarget_and_optimalControl_mem_activeSubspace {M : ℕ} (hM : 3 ≤ M) (ν : ℝ) :
    threeModeTarget ∈ activeSubspace (fun k : Fin M ↦ dirichletSineMode k) ∧
      threeModeOptimalControl ν ∈ activeSubspace (fun k : Fin M ↦ dirichletSineMode k) := by
  rw [← fourierSynthesis_threeModeCoeff hM, ← optimalControl_threeModeCoeff hM ν]
  exact ⟨fourierSynthesis_mem_activeSubspace M _, optimalControl_mem_activeSubspace M ν _⟩

/-- Unique infinite-dimensional global minimality of `threeModeOptimalControl ν` (`0 < ν`) for
`threeModeTarget` over all of `UnitIntervalL2`. -/
theorem threeModeOptimalControl_is_unique_global_minimizer {ν : ℝ} (hν : 0 < ν)
    (u : UnitIntervalL2) :
    (∀ v : UnitIntervalL2,
      pdeControlObjective ν threeModeTarget u ≤ pdeControlObjective ν threeModeTarget v) ↔
      u = threeModeOptimalControl ν := by
  have h3 : (3 : ℕ) ≤ 3 := le_rfl
  rw [← fourierSynthesis_threeModeCoeff h3, ← optimalControl_threeModeCoeff h3 ν]
  exact forall_pdeControlObjective_le_iff_eq_optimalControl hν (threeModeCoeff 3) u

end PdeOptimalControl

/-! ### Section 5.1c: Algorithm 1 — Log-sum-exp Gibbs weights and spectral CBO equivariance -/

section SpectralAlgorithm

/-- Log-sum-exp stabilized Gibbs weights (`\label{alg:cbo_pde}`, `main.tex` L1012–1015):
subtracts `M_max = max_j (-α * E_vec j)` before exponentiation. -/
noncomputable def stableGibbsWeights {N : ℕ} (E_vec : Fin N → ℝ) (α : ℝ) (i : Fin N) : ℝ :=
  let M_max := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ -α * E_vec j)
  Real.exp (-α * E_vec i - M_max) / ∑ l : Fin N, Real.exp (-α * E_vec l - M_max)

/-- Defining formula for `stableGibbsWeights`. -/
theorem stableGibbsWeights_def {N : ℕ} (E_vec : Fin N → ℝ) (α : ℝ) (i : Fin N) :
    stableGibbsWeights E_vec α i =
      let M_max := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ -α * E_vec j)
      Real.exp (-α * E_vec i - M_max) / ∑ l : Fin N, Real.exp (-α * E_vec l - M_max) := by rfl

/-- Overflow/underflow stability bounds for `stableGibbsWeights`: every shifted numerator
satisfies `exp(-α E_j - M_max) ≤ 1` and the denominator lies in `[1, N]`. -/
theorem stableGibbsWeights_shifted_exp_bounds {N : ℕ} (E_vec : Fin N → ℝ) (α : ℝ) (i : Fin N) :
    let M_max := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ -α * E_vec j)
    (∀ j : Fin N, Real.exp (-α * E_vec j - M_max) ≤ 1) ∧
      1 ≤ ∑ l : Fin N, Real.exp (-α * E_vec l - M_max) ∧
      ∑ l : Fin N, Real.exp (-α * E_vec l - M_max) ≤ N := by
  intro M_max
  have hle : ∀ j : Fin N, Real.exp (-α * E_vec j - M_max) ≤ 1 := fun j ↦ by
    have hj := Finset.le_sup' (f := fun l : Fin N ↦ -α * E_vec l) (Finset.mem_univ j)
    exact Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨j_max, _, hj_max⟩ :=
    Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ i⟩ (fun l : Fin N ↦ -α * E_vec l)
  have hge_one : 1 ≤ ∑ l : Fin N, Real.exp (-α * E_vec l - M_max) := by
    have hterm : Real.exp (-α * E_vec j_max - M_max) = 1 := by
      dsimp only [M_max]; rw [hj_max, sub_self, Real.exp_zero]
    rw [← hterm]
    exact Finset.single_le_sum (f := fun l : Fin N ↦ Real.exp (-α * E_vec l - M_max))
      (fun l _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j_max)
  have hle_N : ∑ l : Fin N, Real.exp (-α * E_vec l - M_max) ≤ N :=
    (Finset.sum_le_sum fun l _ ↦ hle l).trans_eq (by simp)
  exact ⟨hle, hge_one, hle_N⟩

/-- Exact algebraic equivalence between `stableGibbsWeights` (Algorithm 1) and `gibbsWeights`. -/
theorem stableGibbsWeights_eq_gibbsWeights {H : Type*} {N : ℕ} (ℰ : H → ℝ) (α : ℝ)
    (x : Fin N → H) (i : Fin N) :
    stableGibbsWeights (fun j ↦ ℰ (x j)) α i = gibbsWeights ℰ α x i := by
  rw [stableGibbsWeights_def, gibbsWeights_def]; dsimp only
  set M_max := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ -α * ℰ (x j))
  have hshift : ∀ l : Fin N,
      Real.exp (-α * ℰ (x l) - M_max) = Real.exp (-α * ℰ (x l)) * Real.exp (-M_max) :=
    fun l ↦ by rw [sub_eq_add_neg, Real.exp_add]
  simp_rw [hshift, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

/-- Coordinate-wise empirical consensus coefficients `m_{n,k}^{α,N}` in Algorithm 1 (line 16). -/
noncomputable def spectralConsensusCoeff {M N : ℕ} (ν : ℝ) (d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) (k : Fin M) : ℝ :=
  ∑ j : Fin N, stableGibbsWeights (fun l ↦ spectralControlEnergy ν d (c l)) α j * c j k

/-- Defining formula for `spectralConsensusCoeff`. -/
theorem spectralConsensusCoeff_def {M N : ℕ} (ν : ℝ) (d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) (k : Fin M) :
    spectralConsensusCoeff ν d α c k =
      ∑ j : Fin N, stableGibbsWeights (fun l ↦ spectralControlEnergy ν d (c l)) α j * c j k := by
  rfl

/-- Synthesizing `spectralConsensusCoeff` recovers the Hilbert-space `consensusPoint`. -/
theorem fourierSynthesis_spectralConsensusCoeff {M N : ℕ} (ν : ℝ) (d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) :
    fourierSynthesis M (spectralConsensusCoeff ν d α c) =
      consensusPoint (pdeControlObjective ν (fourierSynthesis M d)) α
        (fun j ↦ fourierSynthesis M (c j)) := by
  rw [fourierSynthesis_def, consensusPoint_def]
  simp_rw [spectralConsensusCoeff_def, Finset.sum_smul, ← fourierSynthesis_smul]
  simp_rw [fourierSynthesis_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← fourierSynthesis_def]
  have henergy : (fun l : Fin N ↦ spectralControlEnergy ν d (c l)) =
      fun l ↦ pdeControlObjective ν (fourierSynthesis M d) (fourierSynthesis M (c l)) :=
    funext fun l ↦ (pdeControlObjective_fourierSynthesis ν d (c l)).symm
  rw [henergy, stableGibbsWeights_eq_gibbsWeights]

/-- Coefficient-space $L^2$-distance `D_n^i = √(∑ l, (X_{n,l}^i - m_{n,l}^{α,N}) ^ 2)` in
Algorithm 1 (line 26). -/
noncomputable def spectralConsensusDist {M N : ℕ} (ν : ℝ) (d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) (i : Fin N) : ℝ :=
  Real.sqrt (∑ l : Fin M, (c i l - spectralConsensusCoeff ν d α c l) ^ 2)

/-- Defining formula for `spectralConsensusDist`. -/
theorem spectralConsensusDist_def {M N : ℕ} (ν : ℝ) (d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) (i : Fin N) :
    spectralConsensusDist ν d α c i =
      Real.sqrt (∑ l : Fin M, (c i l - spectralConsensusCoeff ν d α c l) ^ 2) := by rfl

/-- Exact Parseval $L^2$-distance identity (`main.tex` L1026). -/
theorem spectralConsensusDist_eq_norm_sub {M N : ℕ} (ν : ℝ) (d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) (i : Fin N) :
    spectralConsensusDist ν d α c i =
      ‖fourierSynthesis M (c i) -
        consensusPoint (pdeControlObjective ν (fourierSynthesis M d)) α
          (fun j ↦ fourierSynthesis M (c j))‖ := by
  rw [← fourierSynthesis_spectralConsensusCoeff, ← fourierSynthesis_sub, norm_fourierSynthesis,
    spectralConsensusDist_def]

/-- Single Euler-Maruyama update in coefficient space (`\label{alg:cbo_pde}`, lines 28–29). -/
noncomputable def spectralCboStep {M N : ℕ} (lam σ h ν : ℝ) (β d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) (z : Fin M → ℝ) (i : Fin N) (k : Fin M) : ℝ :=
  c i k - lam * h * (c i k - spectralConsensusCoeff ν d α c k) +
    σ * Real.sqrt h * spectralConsensusDist ν d α c i * (Real.sqrt (β k) * z k)

/-- Defining formula for `spectralCboStep`. -/
theorem spectralCboStep_def {M N : ℕ} (lam σ h ν : ℝ) (β d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) (z : Fin M → ℝ) (i : Fin N) (k : Fin M) :
    spectralCboStep lam σ h ν β d α c z i k =
      c i k - lam * h * (c i k - spectralConsensusCoeff ν d α c k) +
        σ * Real.sqrt h * spectralConsensusDist ν d α c i * (Real.sqrt (β k) * z k) := by rfl

/-- Exact one-step equivariance between `spectralCboStep` and `cboStep` under `fourierSynthesis`.
-/
theorem fourierSynthesis_spectralCboStep {M N : ℕ} (lam σ h ν : ℝ) (β d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) (z : Fin M → ℝ) (i : Fin N) :
    fourierSynthesis M (spectralCboStep lam σ h ν β d α c z i) =
      cboStep lam σ h β (fun k : Fin M ↦ dirichletSineMode k)
        (pdeControlObjective ν (fourierSynthesis M d)) α
        (fun j ↦ fourierSynthesis M (c j)) z i := by
  rw [cboStep_def, noiseIncrement_def, commonNoise_def, ← spectralConsensusDist_eq_norm_sub,
    ← fourierSynthesis_spectralConsensusCoeff, ← fourierSynthesis_sub, ← fourierSynthesis_smul,
    ← fourierSynthesis_sub]
  have hnoise : (σ * Real.sqrt h * spectralConsensusDist ν d α c i) •
      ∑ k : Fin M, (Real.sqrt (β k) * z k) • dirichletSineMode k =
      fourierSynthesis M (fun k ↦
        σ * Real.sqrt h * spectralConsensusDist ν d α c i * (Real.sqrt (β k) * z k)) := by
    rw [fourierSynthesis_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have hstep : spectralCboStep lam σ h ν β d α c z i =
      fun k ↦ c i k - lam * h * (c i k - spectralConsensusCoeff ν d α c k) +
        σ * Real.sqrt h * spectralConsensusDist ν d α c i * (Real.sqrt (β k) * z k) :=
    funext fun k ↦ spectralCboStep_def lam σ h ν β d α c z i k
  rw [hnoise, ← fourierSynthesis_add, hstep]

/-- Multi-step coefficient-space CBO trajectory of Algorithm 1 (`\label{alg:cbo_pde}`). -/
noncomputable def spectralCboTrajectory {Ω : Type*} {M N : ℕ} (lam σ h ν : ℝ) (β d : Fin M → ℝ)
    (α : ℝ) (C₀ : Fin N → Ω → Fin M → ℝ) (ζ : ℕ → Fin M → Ω → ℝ) :
    ℕ → Fin N → Ω → Fin M → ℝ
  | 0, i, ω => C₀ i ω
  | n + 1, i, ω =>
      spectralCboStep lam σ h ν β d α
        (fun j ↦ spectralCboTrajectory lam σ h ν β d α C₀ ζ n j ω) (fun k ↦ ζ n k ω) i

@[simp, grind =]
theorem spectralCboTrajectory_zero {Ω : Type*} {M N : ℕ} (lam σ h ν : ℝ) (β d : Fin M → ℝ)
    (α : ℝ) (C₀ : Fin N → Ω → Fin M → ℝ) (ζ : ℕ → Fin M → Ω → ℝ) (i : Fin N) (ω : Ω) :
    spectralCboTrajectory lam σ h ν β d α C₀ ζ 0 i ω = C₀ i ω := by rfl

@[simp, grind =]
theorem spectralCboTrajectory_succ {Ω : Type*} {M N : ℕ} (lam σ h ν : ℝ) (β d : Fin M → ℝ)
    (α : ℝ) (C₀ : Fin N → Ω → Fin M → ℝ) (ζ : ℕ → Fin M → Ω → ℝ) (n : ℕ) (i : Fin N) (ω : Ω) :
    spectralCboTrajectory lam σ h ν β d α C₀ ζ (n + 1) i ω =
      spectralCboStep lam σ h ν β d α
        (fun j ↦ spectralCboTrajectory lam σ h ν β d α C₀ ζ n j ω) (fun k ↦ ζ n k ω) i := by
  rfl

/-- Exact multi-step trajectory equivariance between Algorithm 1 (`spectralCboTrajectory`) and
`cboTrajectory` under `fourierSynthesis M`. -/
theorem fourierSynthesis_spectralCboTrajectory {Ω : Type*} {M N : ℕ} (lam σ h ν : ℝ)
    (β d : Fin M → ℝ) (α : ℝ) (C₀ : Fin N → Ω → Fin M → ℝ) (ζ : ℕ → Fin M → Ω → ℝ)
    (n : ℕ) (i : Fin N) (ω : Ω) :
    fourierSynthesis M (spectralCboTrajectory lam σ h ν β d α C₀ ζ n i ω) =
      cboTrajectory lam σ h β (fun k : Fin M ↦ dirichletSineMode k)
        (pdeControlObjective ν (fourierSynthesis M d)) α
        (fun j ω' ↦ fourierSynthesis M (C₀ j ω')) ζ n i ω := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
      rw [spectralCboTrajectory_succ, cboTrajectory_succ, fourierSynthesis_spectralCboStep]
      have hfun : (fun j : Fin N ↦
          fourierSynthesis M (spectralCboTrajectory lam σ h ν β d α C₀ ζ n j ω)) =
          fun j ↦ cboTrajectory lam σ h β (fun k : Fin M ↦ dirichletSineMode k)
            (pdeControlObjective ν (fourierSynthesis M d)) α
            (fun l ω' ↦ fourierSynthesis M (C₀ l ω')) ζ n j ω := funext fun j ↦ ih j
      rw [hfun]

/-- Equivariance of the Algorithm 1 output (`\label{alg:cbo_pde}`, line 34): synthesizing the
coefficient-space consensus control `m_n^{α,N}` at any iteration `n` recovers the Hilbert-space
`consensusPoint` along `cboTrajectory`. -/
theorem fourierSynthesis_spectralConsensusCoeff_trajectory {Ω : Type*} {M N : ℕ} (lam σ h ν : ℝ)
    (β d : Fin M → ℝ) (α : ℝ) (C₀ : Fin N → Ω → Fin M → ℝ) (ζ : ℕ → Fin M → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    fourierSynthesis M
        (spectralConsensusCoeff ν d α
          (fun j ↦ spectralCboTrajectory lam σ h ν β d α C₀ ζ n j ω)) =
      consensusPoint (pdeControlObjective ν (fourierSynthesis M d)) α
        (fun j ↦ cboTrajectory lam σ h β (fun k : Fin M ↦ dirichletSineMode k)
          (pdeControlObjective ν (fourierSynthesis M d)) α
          (fun l ω' ↦ fourierSynthesis M (C₀ l ω')) ζ n j ω) := by
  rw [fourierSynthesis_spectralConsensusCoeff]
  have hfun : (fun j : Fin N ↦
      fourierSynthesis M (spectralCboTrajectory lam σ h ν β d α C₀ ζ n j ω)) =
      fun j ↦ cboTrajectory lam σ h β (fun k : Fin M ↦ dirichletSineMode k)
        (pdeControlObjective ν (fourierSynthesis M d)) α
        (fun l ω' ↦ fourierSynthesis M (C₀ l ω')) ζ n j ω :=
    funext fun j ↦ fourierSynthesis_spectralCboTrajectory lam σ h ν β d α C₀ ζ n j ω
  rw [hfun]

/-- Pathwise empirical swarm variance `V_n^{emp} = (1 / N) * ∑ i, ‖x i - m^{α,N}(x)‖ ^ 2`
(`main.tex` L1102). -/
noncomputable def empiricalSwarmVariance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ‖x i - consensusPoint ℰ α x‖ ^ 2

/-- Defining formula for `empiricalSwarmVariance`. -/
theorem empiricalSwarmVariance_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) :
    empiricalSwarmVariance ℰ α x =
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖x i - consensusPoint ℰ α x‖ ^ 2 := by rfl

/-- Nonnegativity of `empiricalSwarmVariance`. -/
theorem empiricalSwarmVariance_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (ℰ : H → ℝ) (α : ℝ) (x : Fin N → H) :
    0 ≤ empiricalSwarmVariance ℰ α x := by
  rw [empiricalSwarmVariance_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact Parseval formula for `empiricalSwarmVariance` in Fourier coefficient coordinates. -/
theorem empiricalSwarmVariance_fourierSynthesis {M N : ℕ} (ν : ℝ) (d : Fin M → ℝ) (α : ℝ)
    (c : Fin N → Fin M → ℝ) :
    empiricalSwarmVariance (pdeControlObjective ν (fourierSynthesis M d)) α
        (fun i ↦ fourierSynthesis M (c i)) =
      (1 / (N : ℝ)) *
        ∑ i : Fin N, ∑ k : Fin M, (c i k - spectralConsensusCoeff ν d α c k) ^ 2 := by
  rw [empiricalSwarmVariance_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← fourierSynthesis_spectralConsensusCoeff, ← fourierSynthesis_sub, norm_sq_fourierSynthesis]

/-- Integrating `empiricalSwarmVariance` recovers the expected `swarmVariance` (Corollary 3.3). -/
theorem integral_empiricalSwarmVariance_eq_swarmVariance {H Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    {N : ℕ} [NeZero N] {ℰ : H → ℝ} (hℰ : Continuous ℰ) (α : ℝ)
    {X : Fin N → Ω → H} {μ : Measure Ω} (hX_L2 : ∀ i, MemLp (X i) 2 μ) :
    ∫ ω, empiricalSwarmVariance ℰ α (fun i ↦ X i ω) ∂μ = swarmVariance ℰ α X μ := by
  have hm_L2 : MemLp (fun ω ↦ consensusPoint ℰ α (fun j ↦ X j ω)) 2 μ :=
    memLp_consensusPoint_of_memLp hℰ α (fun j ↦ (hX_L2 j).aestronglyMeasurable) hX_L2
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ ‖X i ω - consensusPoint ℰ α (fun j ↦ X j ω)‖ ^ 2) μ :=
    fun i _ ↦ ((hX_L2 i).sub hm_L2).norm.integrable_sq
  simp_rw [empiricalSwarmVariance_def, swarmVariance_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ hint]

end SpectralAlgorithm

/-! ### Section 5.2: Dimension sensitivity, covariance scaling, and plateau threshold -/

section DimensionSensitivity

/-- Discontinuous step-function target `y_d(x) = 1_{[1/4, 3/4]}(x)` (`main.tex` L1113). -/
noncomputable def stepTargetFn (x : ℝ) : ℝ :=
  Set.indicator (Icc (1 / 4 : ℝ) (3 / 4)) (fun _ ↦ 1) x

/-- Defining formula for `stepTargetFn`. -/
theorem stepTargetFn_def (x : ℝ) :
    stepTargetFn x = Set.indicator (Icc (1 / 4 : ℝ) (3 / 4)) (fun _ ↦ 1) x := by rfl

theorem stepTargetFn_of_mem {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) : stepTargetFn x = 1 :=
  Set.indicator_of_mem hx _

theorem stepTargetFn_of_notMem {x : ℝ} (hx : x ∉ Icc (1 / 4 : ℝ) (3 / 4)) : stepTargetFn x = 0 :=
  Set.indicator_of_notMem hx _

/-- `stepTargetFn` belongs to $L^2((0, 1))$. -/
theorem memLp_stepTargetFn : MemLp stepTargetFn 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := isFiniteMeasure_restrict.2 (by simp)
  refine MemLp.of_bound
    ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable) 1
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · rw [Real.norm_eq_abs, stepTargetFn_of_mem hx, abs_one]
  · rw [Real.norm_eq_abs, stepTargetFn_of_notMem hx, abs_zero]
    exact zero_le_one

/-- $L^2((0, 1))$ lift of `stepTargetFn`. -/
noncomputable def stepTargetL2 : UnitIntervalL2 := memLp_stepTargetFn.toLp stepTargetFn

/-- Defining formula for `stepTargetL2`. -/
theorem stepTargetL2_def : stepTargetL2 = memLp_stepTargetFn.toLp stepTargetFn := by rfl

/-- Fourier sine coefficients `d_k = ∫_0^1 y_d(x) φ_k(x) dx` of `stepTargetFn` (`main.tex` L1110).
-/
noncomputable def stepTargetCoeff (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, stepTargetFn x * dirichletSineFn k x

/-- Defining formula for `stepTargetCoeff`. -/
theorem stepTargetCoeff_def (k : ℕ) :
    stepTargetCoeff k = ∫ x in (0 : ℝ)..1, stepTargetFn x * dirichletSineFn k x := by rfl

/-- `stepTargetCoeff k` equals `⟪stepTargetL2, dirichletSineMode k⟫_ℝ`. -/
theorem inner_stepTargetL2_dirichletSineMode (k : ℕ) :
    ⟪stepTargetL2, dirichletSineMode k⟫_ℝ = stepTargetCoeff k :=
  inner_toLp_dirichletSineMode k memLp_stepTargetFn

/-- Closed-form Fourier sine coefficients of `stepTargetFn = 1_{[1/4, 3/4]}` (`main.tex` L1113):
`d_k = (√2 / ((k + 1) π)) * (cos((k + 1) π / 4) - cos(3 (k + 1) π / 4))`. -/
theorem stepTargetCoeff_eq (k : ℕ) :
    stepTargetCoeff k =
      (Real.sqrt 2 / (((k : ℝ) + 1) * Real.pi)) *
        (Real.cos (((k : ℝ) + 1) * Real.pi / 4) -
          Real.cos (3 * ((k : ℝ) + 1) * Real.pi / 4)) := by
  rw [stepTargetCoeff_def]
  have hind : (fun x : ℝ ↦ stepTargetFn x * dirichletSineFn k x) =
      Set.indicator (Icc (1 / 4 : ℝ) (3 / 4)) (dirichletSineFn k) := by
    ext x; by_cases hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · rw [stepTargetFn_of_mem hx, Set.indicator_of_mem hx, one_mul]
    · rw [stepTargetFn_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  have hinter : Icc (1 / 4 : ℝ) (3 / 4) ∩ Ioc 0 1 = Icc (1 / 4 : ℝ) (3 / 4) :=
    Set.inter_eq_left.mpr fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hind, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, hinter,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
  set ω : ℝ := ((k : ℝ) + 1) * Real.pi
  have hω : ω ≠ 0 := mul_ne_zero (by positivity) Real.pi_ne_zero
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ -(Real.sqrt 2 / ω) * Real.cos (ω * t))
    (fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
      refine ((hlin.cos).const_mul (-(Real.sqrt 2 / ω))).congr_deriv ?_
      rw [dirichletSineFn_def]; dsimp only [ω]; field_simp [hω])
    ((continuous_dirichletSineFn k).intervalIntegrable _ _),
    show ω * (3 / 4 : ℝ) = 3 * ((k : ℝ) + 1) * Real.pi / 4 by dsimp only [ω]; ring,
    show ω * (1 / 4 : ℝ) = ((k : ℝ) + 1) * Real.pi / 4 by dsimp only [ω]; ring]
  dsimp only [ω]; ring

/-- Exact positive value `stepTargetCoeff (8 * m) = 2 / ((8 * m + 1) * π)` along `k = 8 * m`,
exhibiting slow `O(1 / k)` decay (`main.tex` L1115). -/
theorem stepTargetCoeff_eight_mul (m : ℕ) :
    stepTargetCoeff (8 * m) = 2 / (((8 * (m : ℝ)) + 1) * Real.pi) := by
  rw [stepTargetCoeff_eq]; push_cast
  have hc1 : Real.cos (((8 * (m : ℝ) + 1) * Real.pi) / 4) = Real.sqrt 2 / 2 := by
    rw [show ((8 * (m : ℝ) + 1) * Real.pi) / 4 =
      Real.pi / 4 + (m : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four]
  have hc2 : Real.cos (3 * (8 * (m : ℝ) + 1) * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    rw [show 3 * (8 * (m : ℝ) + 1) * Real.pi / 4 =
      (Real.pi - Real.pi / 4) + ((3 * m : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_four, neg_div]
  rw [hc1, hc2, show Real.sqrt 2 / 2 - -Real.sqrt 2 / 2 = Real.sqrt 2 by ring,
    div_mul_eq_mul_div, Real.mul_self_sqrt zero_le_two]

/-- Infinitely many Fourier sine modes of `stepTargetFn` are nonzero (`main.tex` L1110). -/
theorem exists_ge_stepTargetCoeff_ne_zero (m : ℕ) :
    ∃ k ≥ m, stepTargetCoeff k ≠ 0 :=
  ⟨8 * m, by omega, by rw [stepTargetCoeff_eight_mul]; positivity⟩

/-- For every finite truncation dimension `M : ℕ`, `stepTargetL2` does not belong to the
`M`-mode active subspace (`main.tex` L1110–1115). -/
theorem stepTargetL2_notMem_activeSubspace (M : ℕ) :
    stepTargetL2 ∉ activeSubspace (fun k : Fin M ↦ dirichletSineMode k) := by
  intro hmem
  obtain ⟨c, hc⟩ := mem_activeSubspace_iff_exists_fourierSynthesis.mp hmem
  have hzero : ⟪dirichletSineMode (8 * M), stepTargetL2⟫_ℝ = 0 := by
    rw [← hc]; exact inner_dirichletSineMode_fourierSynthesis_of_ge c (by omega)
  rw [real_inner_comm, inner_stepTargetL2_dirichletSineMode] at hzero
  exact (by rw [stepTargetCoeff_eight_mul]; positivity : stepTargetCoeff (8 * M) ≠ 0) hzero

/-- Isotropic noise covariance eigenvalues `β_k = 1` of standard finite-dimensional CBO
(`main.tex` L1166). -/
def isotropicEigenvalues (M : ℕ) : Fin M → ℝ := fun _ ↦ 1

/-- Defining formula for `isotropicEigenvalues`. -/
theorem isotropicEigenvalues_def (M : ℕ) (k : Fin M) : isotropicEigenvalues M k = 1 := by rfl

/-- Linear `O(M)` growth of total stochastic variance under isotropic noise (`main.tex` L1166). -/
@[simp, grind =]
theorem truncatedTrace_isotropicEigenvalues (M : ℕ) :
    truncatedTrace (isotropicEigenvalues M) = (M : ℝ) := by
  rw [truncatedTrace_def]; simp [isotropicEigenvalues_def]

/-- Divergence `lim_{M → ∞} C_{Q,M} = +∞` for isotropic exploration noise (`main.tex` L1166). -/
theorem tendsto_truncatedTrace_isotropicEigenvalues :
    Tendsto (fun M : ℕ ↦ truncatedTrace (isotropicEigenvalues M)) atTop atTop := by
  simp_rw [truncatedTrace_isotropicEigenvalues]; exact tendsto_natCast_atTop_atTop

/-- For any `σ > 0` and any `lam : ℝ`, the consensus stability condition
`σ ^ 2 * C_{Q,M} < 2 * lam` fails for all sufficiently large dimensions `M`. -/
theorem exists_isotropic_consensus_breakdown {lam σ : ℝ} (hσ : 0 < σ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ¬ (σ ^ 2 * truncatedTrace (isotropicEigenvalues M) < 2 * lam) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge ((2 * lam) / σ ^ 2)
  refine ⟨M₀, fun M hM hlt ↦ ?_⟩
  rw [truncatedTrace_isotropicEigenvalues] at hlt
  have hge := (div_le_iff₀ (sq_pos_of_pos hσ)).mp (hM₀.trans (Nat.cast_le.mpr hM))
  linarith

/-- Explicit breakdown of isotropic noise in Example 2 (`lam = 1, σ = 1 / 10`) for `M ≥ 200` and
in Example 1 (`lam = 1, σ = 1 / 5`) for `M ≥ 50`. -/
theorem isotropic_breakdown_examples :
    (∀ M : ℕ, 200 ≤ M →
      ¬ ((1 / 10 : ℝ) ^ 2 * truncatedTrace (isotropicEigenvalues M) < 2 * (1 : ℝ))) ∧
      (∀ M : ℕ, 50 ≤ M →
        ¬ ((1 / 5 : ℝ) ^ 2 * truncatedTrace (isotropicEigenvalues M) < 2 * (1 : ℝ))) := by
  constructor <;> intro M hM <;> rw [truncatedTrace_isotropicEigenvalues]
  · have : (200 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  · have : (50 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith

/-- Inverse-square trace-class covariance eigenvalues `β_k = 1 / (k + 1) ^ 2` (`main.tex` L1003,
L1040, L1168). -/
noncomputable def traceClassEigenvalues (M : ℕ) : Fin M → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2

/-- Defining formula for `traceClassEigenvalues`. -/
theorem traceClassEigenvalues_def (M : ℕ) (k : Fin M) :
    traceClassEigenvalues M k = 1 / ((k : ℝ) + 1) ^ 2 := by rfl

theorem traceClassEigenvalues_pos {M : ℕ} (k : Fin M) : 0 < traceClassEigenvalues M k := by
  rw [traceClassEigenvalues_def]; positivity

theorem traceClassEigenvalues_nonneg {M : ℕ} (k : Fin M) : 0 ≤ traceClassEigenvalues M k :=
  (traceClassEigenvalues_pos k).le

/-- Strict positivity `0 < C_{Q,M}` of the inverse-square truncated trace for `M ≥ 1`. -/
theorem truncatedTrace_traceClassEigenvalues_pos (M : ℕ) [NeZero M] :
    0 < truncatedTrace (traceClassEigenvalues M) :=
  truncatedTrace_pos fun k ↦ traceClassEigenvalues_pos k

/-- Basel series evaluation `∑' k : ℕ, 1 / (k + 1) ^ 2 = π ^ 2 / 6` for the full covariance trace.
-/
theorem hasSum_inv_add_one_sq :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)).mpr
    hasSum_zeta_two
  simpa only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] using hshift

/-- Dimension-uniform upper bound `truncatedTrace (traceClassEigenvalues M) ≤ π ^ 2 / 6` holding
simultaneously for **every** Galerkin truncation dimension `M : ℕ` (`main.tex` L1170). -/
theorem truncatedTrace_traceClassEigenvalues_le (M : ℕ) :
    truncatedTrace (traceClassEigenvalues M) ≤ Real.pi ^ 2 / 6 := by
  have hle := truncatedTrace_le_tsum_eigenvalue (M := M)
    (β := fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2)
    (fun k ↦ by positivity) hasSum_inv_add_one_sq.summable
  rwa [hasSum_inv_add_one_sq.tsum_eq] at hle

/-- Dimension-uniform stability in Example 1 (`lam = 1`, `σ = 1 / 5`, `h = 1 / 100`, `main.tex`
L1040): the consensus conditions hold simultaneously for **every** `M : ℕ`. -/
theorem traceClass_stability_example1 (M : ℕ) :
    (1 / 5 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues M) < 2 * (1 : ℝ) ∧
      (0 : ℝ) < 1 / 100 ∧
      (1 / 100 : ℝ) <
        (2 * (1 : ℝ) - (1 / 5 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues M)) /
          (1 : ℝ) ^ 2 ∧
      0 < consensusRate 1 (1 / 5) (1 / 100) (traceClassEigenvalues M) ∧
      1 - (1 / 100 : ℝ) * consensusRate 1 (1 / 5) (1 / 100) (traceClassEigenvalues M) < 1 := by
  have htr := truncatedTrace_traceClassEigenvalues_le M
  have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hparam : (1 / 5 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues M) < 2 * (1 : ℝ) := by
    linarith
  have hh_pos : (0 : ℝ) < 1 / 100 := by norm_num
  have hh_ub : (1 / 100 : ℝ) <
      (2 * (1 : ℝ) - (1 / 5 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues M)) /
        (1 : ℝ) ^ 2 := by linarith
  exact ⟨hparam, hh_pos, hh_ub,
    consensusRate_pos traceClassEigenvalues_nonneg hparam hh_ub,
    one_sub_mul_consensusRate_lt_one traceClassEigenvalues_nonneg hh_pos hparam hh_ub⟩

/-- Dimension-uniform stability in Example 2 (`lam = 1`, `σ = 1 / 10`, `h = 1 / 100`, `main.tex`
L1108): the consensus conditions hold simultaneously for **every** `M : ℕ`. -/
theorem traceClass_stability_example2 (M : ℕ) :
    (1 / 10 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues M) < 2 * (1 : ℝ) ∧
      (0 : ℝ) < 1 / 100 ∧
      (1 / 100 : ℝ) <
        (2 * (1 : ℝ) - (1 / 10 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues M)) /
          (1 : ℝ) ^ 2 ∧
      0 < consensusRate 1 (1 / 10) (1 / 100) (traceClassEigenvalues M) ∧
      1 - (1 / 100 : ℝ) * consensusRate 1 (1 / 10) (1 / 100) (traceClassEigenvalues M) < 1 := by
  have htr := truncatedTrace_traceClassEigenvalues_le M
  have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hparam : (1 / 10 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues M) < 2 * (1 : ℝ) := by
    linarith
  have hh_pos : (0 : ℝ) < 1 / 100 := by norm_num
  have hh_ub : (1 / 100 : ℝ) <
      (2 * (1 : ℝ) - (1 / 10 : ℝ) ^ 2 * truncatedTrace (traceClassEigenvalues M)) /
        (1 : ℝ) ^ 2 := by linarith
  exact ⟨hparam, hh_pos, hh_ub,
    consensusRate_pos traceClassEigenvalues_nonneg hparam hh_ub,
    one_sub_mul_consensusRate_lt_one traceClassEigenvalues_nonneg hh_pos hparam hh_ub⟩

/-- Consensus energy gap `E_gap(n) = ℰ(m_n^{α,N}) - ℰ_min` (`main.tex` L1196). -/
noncomputable def consensusEnergyGap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (ℰ : H → ℝ) (ℰ_min α : ℝ) (X : ℕ → Fin N → H) (n : ℕ) : ℝ :=
  ℰ (consensusPoint ℰ α (X n)) - ℰ_min

/-- Defining formula for `consensusEnergyGap`. -/
theorem consensusEnergyGap_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (ℰ : H → ℝ) (ℰ_min α : ℝ) (X : ℕ → Fin N → H) (n : ℕ) :
    consensusEnergyGap ℰ ℰ_min α X n = ℰ (consensusPoint ℰ α (X n)) - ℰ_min := by rfl

/-- Terminal plateau energy estimate `E_plat = (1 / 50) * ∑_{n = N_iter - 49}^{N_iter} E_gap(n)`
averaged over the final `50` iterations (`main.tex` L1200). -/
noncomputable def plateauEnergy (E_gap : ℕ → ℝ) (N_iter : ℕ) : ℝ :=
  (1 / 50 : ℝ) * ∑ n ∈ Finset.Icc (N_iter - 49) N_iter, E_gap n

/-- Defining formula for `plateauEnergy`. -/
theorem plateauEnergy_def (E_gap : ℕ → ℝ) (N_iter : ℕ) :
    plateauEnergy E_gap N_iter =
      (1 / 50 : ℝ) * ∑ n ∈ Finset.Icc (N_iter - 49) N_iter, E_gap n := by rfl

/-- Pointwise equivalence of the `5%` plateau convergence criterion (`main.tex` L1208–1217):
`E_gap n - E_plat ≤ 0.05 * E_plat ↔ E_gap n ≤ 1.05 * E_plat`. -/
theorem plateau_threshold_iff (E_gap : ℕ → ℝ) (E_plat : ℝ) (n : ℕ) :
    E_gap n - E_plat ≤ (5 / 100 : ℝ) * E_plat ↔ E_gap n ≤ (105 / 100 : ℝ) * E_plat := by
  constructor <;> intro h <;> linarith

/-- Equality of the convergence-iteration threshold sets (`main.tex` L1208–1217). -/
theorem plateau_threshold_set_eq (E_gap : ℕ → ℝ) (E_plat : ℝ) :
    {n : ℕ | E_gap n - E_plat ≤ (5 / 100 : ℝ) * E_plat} =
      {n : ℕ | E_gap n ≤ (105 / 100 : ℝ) * E_plat} := by
  ext n; exact plateau_threshold_iff E_gap E_plat n

/-- Equality of the minimum convergence iteration `n^* = sInf {n | ...}` (`main.tex` L1208–1217).
-/
theorem sInf_plateau_threshold_eq (E_gap : ℕ → ℝ) (E_plat : ℝ) :
    sInf {n : ℕ | E_gap n - E_plat ≤ (5 / 100 : ℝ) * E_plat} =
      sInf {n : ℕ | E_gap n ≤ (105 / 100 : ℝ) * E_plat} := by
  rw [plateau_threshold_set_eq]

/-- Non-vacuity of `n^*`: whenever `49 ≤ N_iter` (e.g. `N_iter = 500` in Example 2) and
`∀ n, 0 ≤ E_gap n`, the `5%` plateau threshold set is nonempty and its `sInf` is a genuine
`IsLeast` element `n^* ≤ N_iter` of both equivalent sets. -/
theorem isLeast_sInf_plateau_threshold {E_gap : ℕ → ℝ} {N_iter : ℕ} (hN : 49 ≤ N_iter)
    (hnn : ∀ n, 0 ≤ E_gap n) :
    let E_plat := plateauEnergy E_gap N_iter
    let n_star := sInf {n : ℕ | E_gap n - E_plat ≤ (5 / 100 : ℝ) * E_plat}
    IsLeast {n : ℕ | E_gap n - E_plat ≤ (5 / 100 : ℝ) * E_plat} n_star ∧
      IsLeast {n : ℕ | E_gap n ≤ (105 / 100 : ℝ) * E_plat} n_star ∧
      n_star ≤ N_iter := by
  intro E_plat n_star
  let W : Finset ℕ := Finset.Icc (N_iter - 49) N_iter
  have hW_card : W.card = 50 := by simp only [W, Nat.card_Icc]; omega
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hE_plat_nn : 0 ≤ E_plat := by
    dsimp only [E_plat]; rw [plateauEnergy_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ hnn n)
  obtain ⟨m, hmW, hm_le⟩ : ∃ m ∈ W, E_gap m ≤ E_plat := by
    by_contra! hgt
    have hsum_gt := Finset.sum_lt_sum_of_nonempty hW_ne hgt
    rw [Finset.sum_const, hW_card, nsmul_eq_mul] at hsum_gt
    norm_num at hsum_gt
    have hdef : E_plat = (1 / 50 : ℝ) * ∑ n ∈ W, E_gap n := by
      dsimp only [E_plat]; rw [plateauEnergy_def]
    linarith
  have hm_mem : m ∈ {n : ℕ | E_gap n - E_plat ≤ (5 / 100 : ℝ) * E_plat} := by
    change E_gap m - E_plat ≤ (5 / 100 : ℝ) * E_plat; linarith
  have hne : {n : ℕ | E_gap n - E_plat ≤ (5 / 100 : ℝ) * E_plat}.Nonempty := ⟨m, hm_mem⟩
  have hleast1 : IsLeast {n : ℕ | E_gap n - E_plat ≤ (5 / 100 : ℝ) * E_plat} n_star :=
    ⟨Nat.sInf_mem hne, fun _ hk ↦ Nat.sInf_le hk⟩
  have hleast2 : IsLeast {n : ℕ | E_gap n ≤ (105 / 100 : ℝ) * E_plat} n_star := by
    rwa [← plateau_threshold_set_eq]
  exact ⟨hleast1, hleast2, (Nat.sInf_le hm_mem).trans (Finset.mem_Icc.mp hmW).2⟩

end DimensionSensitivity

end Papers.arxiv_2608_23066
