module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Ditlevsen, Peter Ditlevsen, "Early
   Warning Signals Can Vanish or Amplify: Dimensionality in Complex Systems", arXiv:2609.01164,
   https://arxiv.org/abs/2609.01164. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Diffusion.BakryEmery
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multidimensional Saddle-Node Projection, Masking, and Risk Underestimation

Formalizes Section 2 of Susanne Ditlevsen and Peter Ditlevsen, *"Early Warning Signals Can Vanish
or Amplify: Dimensionality in Complex Systems"* (`arXiv:2609.01164v1`): orthogonal observation
geometry, saddle-node equilibria and linearization, the stationary 2D linearized critical plus
orthogonal Ornstein–Uhlenbeck model, and tipping-proximity underestimation.

## Main declarations

* Observation geometry: `obsAngle`, `obsOrthogVec`, `obsVector_eq_cos_add_sin`,
  `exists_obsOrthogVec_in_span`, `exists_obsOrthogVec_euclidean`, `inner_obsVector_eq`.
* Saddle-node normal form: `saddleNodeDrift`, `saddleNodeEquil`, `saddleNodeRate`,
  `saddleNodeDrift_eq_zero_iff`, `deriv_saddleNodeDrift_equil`, `saddleNodeDrift_taylor`.
* Stationary 2D process: `snProjectedMeasure`, `snCriticalProc`, `snOrthogProc`,
  `snObservedProc`, `snAutocorr`, `snCriticalProc_snOrthogProc_integral_eq`,
  `variance_snObservedProc`, `tendsto_variance_snObservedProc_atTop`, `masking_dominance_ineq`,
  `general_orthogonal_variance_bound`, `snAutocorr_snObservedProc_eq_weighted`,
  `snAutocorr_snObservedProc_eq_exp`, `tendsto_snAutocorr_snObservedProc_one`.
* Tipping proximity: `snObservedVarFormula`, `snProximityFactor`,
  `neg_lam_eq_sq_variance_inversion`, `snProximity_proxy_eq`, `snProximityFactor_pos_and_lt_one`.

## Source correspondence (`main.tex`, lines 74–341)

* `\label{fig:Zobservation}` (lines 76–80, 166–249): `obsAngle` through `inner_obsVector_eq`.
* `\label{eq:SNmodel}`, `\label{eq:OUapproxGeneral}` (lines 280–290): `saddleNodeDrift`–`_taylor`.
* `\label{eq:VarZ}` and masking (lines 291–297, 312–313): `snProjectedMeasure`–`general_*_tendsto`.
* `\label{eq:ACZ}` (lines 299–310): `snAutocorr`, `covariance_*`, `snAutocorr_*`, `tendsto_*_one`.
* Underestimation `f(\lambda_0, \lambda_t)` (lines 326–341): `snObservedVarFormula`–`*_zero_orthog`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01164

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Orthogonal Observation Geometry -/

section ObservationGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Angle `\theta = \arccos \langle X, Z \rangle` between two vectors `X` and `Z`. -/
noncomputable def obsAngle (X Z : E) : ℝ := Real.arccos (inner ℝ X Z)
theorem obsAngle_def (X Z : E) : obsAngle X Z = Real.arccos (inner ℝ X Z) := rfl
@[simp, grind =] theorem obsAngle_apply (X Z : E) :
    obsAngle X Z = Real.arccos (inner ℝ X Z) := rfl

theorem obsAngle_mem_Icc (X Z : E) : obsAngle X Z ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
theorem obsAngle_mem_Icc_pi_div_two {X Z : E} (hXZ : 0 ≤ inner ℝ X Z) :
    obsAngle X Z ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hXZ⟩
theorem cos_obsAngle {X Z : E} (hX : ‖X‖ = 1) (hZ : ‖Z‖ = 1) :
    Real.cos (obsAngle X Z) = inner ℝ X Z := by
  have habs : |inner ℝ X Z| ≤ 1 := by simpa [hX, hZ] using abs_real_inner_le_norm X Z
  exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
theorem sin_obsAngle (X Z : E) :
    Real.sin (obsAngle X Z) = Real.sqrt (1 - (inner ℝ X Z) ^ 2) := Real.sin_arccos _

/-- Normalized residual orthogonal to `X` within `\mathrm{span} \{X, Z\}`. -/
noncomputable def obsOrthogVec (X Z : E) : E :=
  ‖Z - (inner ℝ X Z) • X‖⁻¹ • (Z - (inner ℝ X Z) • X)
theorem obsOrthogVec_def (X Z : E) :
    obsOrthogVec X Z = ‖Z - (inner ℝ X Z) • X‖⁻¹ • (Z - (inner ℝ X Z) • X) := rfl
@[simp, grind =] theorem obsOrthogVec_apply (X Z : E) :
    obsOrthogVec X Z = ‖Z - (inner ℝ X Z) • X‖⁻¹ • (Z - (inner ℝ X Z) • X) := rfl

theorem obsOrthogVec_mem_span (X Z : E) : obsOrthogVec X Z ∈ Submodule.span ℝ ({X, Z} : Set E) :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
theorem inner_obsOrthogVec_left {X Z : E} (hX : ‖X‖ = 1) : inner ℝ X (obsOrthogVec X Z) = 0 := by
  have hXX : inner ℝ X X = 1 := by rw [real_inner_self_eq_norm_sq, hX]; norm_num
  rw [obsOrthogVec_apply, inner_smul_right, inner_sub_right, inner_smul_right, hXX]; ring

private lemma norm_sq_sub_inner_smul {X Z : E} (hX : ‖X‖ = 1) (hZ : ‖Z‖ = 1) :
    ‖Z - (inner ℝ X Z) • X‖ ^ 2 = 1 - (inner ℝ X Z) ^ 2 := by
  have hXX : inner ℝ X X = 1 := by rw [real_inner_self_eq_norm_sq, hX]; norm_num
  have hZZ : inner ℝ Z Z = 1 := by rw [real_inner_self_eq_norm_sq, hZ]; norm_num
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    real_inner_comm Z X, hXX, hZZ]
  simp only [RCLike.conj_to_real]; ring

theorem norm_sub_inner_smul_eq_sin {X Z : E} (hX : ‖X‖ = 1) (hZ : ‖Z‖ = 1) :
    ‖Z - (inner ℝ X Z) • X‖ = Real.sin (obsAngle X Z) := by
  rw [sin_obsAngle, ← norm_sq_sub_inner_smul hX hZ, Real.sqrt_sq (norm_nonneg _)]
theorem norm_obsOrthogVec {X Z : E} (hperp : ‖Z - (inner ℝ X Z) • X‖ ≠ 0) :
    ‖obsOrthogVec X Z‖ = 1 := by
  rw [obsOrthogVec_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hperp]

theorem sin_obsAngle_eq_zero_of_norm_sub_eq_zero {X Z : E} (hX : ‖X‖ = 1) (hZ : ‖Z‖ = 1)
    (h0 : ‖Z - (inner ℝ X Z) • X‖ = 0) : Real.sin (obsAngle X Z) = 0 ∧ (Z = X ∨ Z = -X) := by
  have hsin : Real.sin (obsAngle X Z) = 0 := by rw [← norm_sub_inner_smul_eq_sin hX hZ, h0]
  have hsq : 1 - (inner ℝ X Z) ^ 2 = 0 := by rw [← norm_sq_sub_inner_smul hX hZ, h0]; norm_num
  have hZeq : Z = (inner ℝ X Z) • X := sub_eq_zero.mp (norm_eq_zero.mp h0)
  exact ⟨hsin, (sq_eq_one_iff.mp (sub_eq_zero.mp hsq).symm).imp
    (fun h ↦ by simpa [h] using hZeq) (fun h ↦ by simpa [h] using hZeq)⟩

theorem obsVector_eq_cos_add_proj {X Z : E} (hX : ‖X‖ = 1) (hZ : ‖Z‖ = 1) :
    Z = Real.cos (obsAngle X Z) • X + (Z - (inner ℝ X Z) • X) := by rw [cos_obsAngle hX hZ]; abel
theorem obsVector_eq_cos_add_sin {X Z : E} (hX : ‖X‖ = 1) (hZ : ‖Z‖ = 1) :
    Z = Real.cos (obsAngle X Z) • X + Real.sin (obsAngle X Z) • obsOrthogVec X Z := by
  rw [← norm_sub_inner_smul_eq_sin hX hZ, obsOrthogVec_apply, smul_smul, cos_obsAngle hX hZ]
  by_cases h0 : ‖Z - (inner ℝ X Z) • X‖ = 0
  · simp [← sub_eq_zero.mp (norm_eq_zero.mp h0)]
  · rw [mul_inv_cancel₀ h0, one_smul]; abel
theorem exists_obsOrthogVec_in_span {X Z : E} (hX : ‖X‖ = 1) (hZ : ‖Z‖ = 1)
    (hperp : ‖Z - (inner ℝ X Z) • X‖ ≠ 0) :
    ∃ Y ∈ Submodule.span ℝ ({X, Z} : Set E), inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧
      Z = Real.cos (obsAngle X Z) • X + Real.sin (obsAngle X Z) • Y :=
  ⟨obsOrthogVec X Z, obsOrthogVec_mem_span X Z, inner_obsOrthogVec_left hX,
    norm_obsOrthogVec hperp, obsVector_eq_cos_add_sin hX hZ⟩

/-- In `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`), any unit vectors `X, Z` admit a unit orthogonal `Y`
(in `\mathrm{span} \{X, Z\}` when `Z \ne \pm X`) with `Z = cos θ • X + sin θ • Y`. -/
theorem exists_obsOrthogVec_euclidean {d : ℕ} (hd : 2 ≤ d)
    (X Z : EuclideanSpace ℝ (Fin d)) (hX : ‖X‖ = 1) (hZ : ‖Z‖ = 1) :
    ∃ Y : EuclideanSpace ℝ (Fin d), inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧
      Z = Real.cos (obsAngle X Z) • X + Real.sin (obsAngle X Z) • Y ∧
      (‖Z - (inner ℝ X Z) • X‖ ≠ 0 → Y ∈ Submodule.span ℝ ({X, Z} : Set _)) := by
  by_cases hperp : ‖Z - (inner ℝ X Z) • X‖ = 0
  · let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ ({X} : Set _)
    have hfinS : Module.finrank ℝ S = 1 := finrank_span_singleton (fun h ↦ by simp [h] at hX)
    have hsum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = d := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S
    have : Nontrivial Sᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
    obtain ⟨w, hw0⟩ := exists_ne (0 : Sᗮ)
    have hw : (w : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    refine ⟨‖(w : EuclideanSpace ℝ (Fin d))‖⁻¹ • (w : EuclideanSpace ℝ (Fin d)), ?_, ?_, ?_,
      fun hne ↦ False.elim (hne hperp)⟩
    · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · obtain ⟨hsin, _⟩ := sin_obsAngle_eq_zero_of_norm_sub_eq_zero hX hZ hperp
      rw [hsin, zero_smul, add_zero, cos_obsAngle hX hZ, ← sub_eq_zero.mp (norm_eq_zero.mp hperp)]
  · exact ⟨obsOrthogVec X Z, inner_obsOrthogVec_left hX, norm_obsOrthogVec hperp,
      obsVector_eq_cos_add_sin hX hZ, fun _ ↦ obsOrthogVec_mem_span X Z⟩

theorem inner_obsVector_eq {theta : ℝ} {X Y Z : E}
    (hZ : Z = Real.cos theta • X + Real.sin theta • Y) (S : E) :
    inner ℝ Z S = Real.cos theta * inner ℝ X S + Real.sin theta * inner ℝ Y S := by
  rw [hZ, inner_add_left, inner_smul_left, inner_smul_left]; simp only [RCLike.conj_to_real]

end ObservationGeometry

/-! ### 2. Saddle-Node Normal Form and Linearization -/

section SaddleNodeNormalForm

/-- Saddle-node drift `x \mapsto -(x^2 + \lambda)`. -/
def saddleNodeDrift (lam x : ℝ) : ℝ := -(x ^ 2 + lam)
theorem saddleNodeDrift_def (lam : ℝ) : saddleNodeDrift lam = fun x ↦ -(x ^ 2 + lam) := rfl
@[simp, grind =] theorem saddleNodeDrift_apply (lam x : ℝ) :
    saddleNodeDrift lam x = -(x ^ 2 + lam) := rfl

/-- Stable equilibrium `\mu(\lambda) = \sqrt{-\lambda}` of the saddle-node normal form. -/
noncomputable def saddleNodeEquil (lam : ℝ) : ℝ := Real.sqrt (-lam)
theorem saddleNodeEquil_def : saddleNodeEquil = fun lam ↦ Real.sqrt (-lam) := rfl
@[simp, grind =] theorem saddleNodeEquil_apply (lam : ℝ) :
    saddleNodeEquil lam = Real.sqrt (-lam) := rfl

/-- Linearized mean-reversion rate `\alpha(\lambda) = 2 \sqrt{-\lambda}`. -/
noncomputable def saddleNodeRate (lam : ℝ) : ℝ := 2 * Real.sqrt (-lam)
theorem saddleNodeRate_def : saddleNodeRate = fun lam ↦ 2 * Real.sqrt (-lam) := rfl
@[simp, grind =] theorem saddleNodeRate_apply (lam : ℝ) :
    saddleNodeRate lam = 2 * Real.sqrt (-lam) := rfl

theorem saddleNodeRate_pos {lam : ℝ} (hlam : lam < 0) : 0 < saddleNodeRate lam :=
  mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hlam))

theorem saddleNodeDrift_eq_zero_iff {lam x : ℝ} (hlam : lam < 0) :
    saddleNodeDrift lam x = 0 ↔ x = saddleNodeEquil lam ∨ x = -saddleNodeEquil lam := by
  rw [saddleNodeDrift_apply, saddleNodeEquil_apply, neg_eq_zero, add_eq_zero_iff_eq_neg]
  conv_lhs => rw [← Real.sq_sqrt (neg_pos.mpr hlam).le]
  exact sq_eq_sq_iff_eq_or_eq_neg

theorem saddleNodeDrift_zero_eq_zero_iff (x : ℝ) : saddleNodeDrift 0 x = 0 ↔ x = 0 := by simp
theorem saddleNodeDrift_lt_zero_of_pos {lam x : ℝ} (hlam : 0 < lam) :
    saddleNodeDrift lam x < 0 := by rw [saddleNodeDrift_apply]; linarith [sq_nonneg x]
theorem hasDerivAt_saddleNodeDrift (lam x : ℝ) : HasDerivAt (saddleNodeDrift lam) (-2 * x) x := by
  rw [saddleNodeDrift_def]; exact ((hasDerivAt_pow 2 x).add_const lam).neg.congr_deriv (by ring)
theorem deriv_saddleNodeDrift_equil (lam : ℝ) :
    deriv (saddleNodeDrift lam) (saddleNodeEquil lam) = -saddleNodeRate lam := by
  rw [(hasDerivAt_saddleNodeDrift lam _).deriv, saddleNodeRate_apply, saddleNodeEquil_apply]; ring
theorem deriv_saddleNodeDrift_equil_neg {lam : ℝ} (hlam : lam < 0) :
    deriv (saddleNodeDrift lam) (saddleNodeEquil lam) < 0 := by
  rw [deriv_saddleNodeDrift_equil]; exact neg_lt_zero.mpr (saddleNodeRate_pos hlam)
theorem deriv_saddleNodeDrift_neg_equil_pos {lam : ℝ} (hlam : lam < 0) :
    0 < deriv (saddleNodeDrift lam) (-saddleNodeEquil lam) := by
  rw [(hasDerivAt_saddleNodeDrift lam _).deriv, saddleNodeEquil_apply]
  linarith [Real.sqrt_pos.mpr (neg_pos.mpr hlam)]
theorem saddleNodeDrift_taylor {lam : ℝ} (hlam : lam ≤ 0) (x : ℝ) :
    saddleNodeDrift lam x =
      -saddleNodeRate lam * (x - saddleNodeEquil lam) - (x - saddleNodeEquil lam) ^ 2 := by
  rw [saddleNodeDrift_apply, saddleNodeRate_apply, saddleNodeEquil_apply]
  linear_combination -(Real.sq_sqrt (neg_nonneg.mpr hlam))

end SaddleNodeNormalForm

/-! ### 3. Stationary 2D Linearized Saddle-Node + OU Process, Variance, and Autocorrelation -/

section Stationary2DProcess

/-- Stationary probability measure for the linearized critical and orthogonal OU modes. -/
noncomputable def snProjectedMeasure (lam beta sigma tau : ℝ) : Measure stationaryOU2DSpace :=
  stationaryOU2DMeasure (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2)
theorem snProjectedMeasure_def (lam beta sigma tau : ℝ) : snProjectedMeasure lam beta sigma tau =
    stationaryOU2DMeasure (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) := rfl
@[simp, grind =] theorem snProjectedMeasure_apply (lam beta sigma tau : ℝ) :
    snProjectedMeasure lam beta sigma tau =
      stationaryOU2DMeasure (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) := rfl
instance instIsProbabilityMeasure_snProjectedMeasure (lam beta sigma tau : ℝ) :
    IsProbabilityMeasure (snProjectedMeasure lam beta sigma tau) := by
  rw [snProjectedMeasure_def]; infer_instance

/-- Linearized critical process `X_t` centered at `saddleNodeEquil lam`. -/
noncomputable def snCriticalProc (lam beta sigma tau : ℝ) (ω : stationaryOU2DSpace)
    (t : ℝ≥0) : ℝ := saddleNodeEquil lam +
  (stationaryIndependentOU2D (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) ω t).1
theorem snCriticalProc_def (lam beta sigma tau : ℝ) : snCriticalProc lam beta sigma tau =
    fun ω t ↦ saddleNodeEquil lam +
      (stationaryIndependentOU2D (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) ω t).1 := rfl
@[simp, grind =] theorem snCriticalProc_apply (lam beta sigma tau : ℝ) (ω : stationaryOU2DSpace)
    (t : ℝ≥0) : snCriticalProc lam beta sigma tau ω t = saddleNodeEquil lam +
      (stationaryIndependentOU2D (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) ω t).1 := rfl

/-- Stationary orthogonal zero-mean Ornstein–Uhlenbeck process `Y_t`. -/
noncomputable def snOrthogProc (lam beta sigma tau : ℝ) (ω : stationaryOU2DSpace)
    (t : ℝ≥0) : ℝ :=
  (stationaryIndependentOU2D (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) ω t).2
theorem snOrthogProc_def (lam beta sigma tau : ℝ) : snOrthogProc lam beta sigma tau = fun ω t ↦
    (stationaryIndependentOU2D (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) ω t).2 := rfl
@[simp, grind =] theorem snOrthogProc_apply (lam beta sigma tau : ℝ) (ω : stationaryOU2DSpace)
    (t : ℝ≥0) : snOrthogProc lam beta sigma tau ω t =
      (stationaryIndependentOU2D (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) ω t).2 := rfl

/-- Scalar observation process `Z_t = cos θ * X_t + sin θ * Y_t`. -/
noncomputable def snObservedProc (theta lam beta sigma tau : ℝ) (ω : stationaryOU2DSpace)
    (t : ℝ≥0) : ℝ := Real.cos theta * snCriticalProc lam beta sigma tau ω t +
  Real.sin theta * snOrthogProc lam beta sigma tau ω t
theorem snObservedProc_def (theta lam beta sigma tau : ℝ) :
    snObservedProc theta lam beta sigma tau = fun ω t ↦
      Real.cos theta * snCriticalProc lam beta sigma tau ω t +
        Real.sin theta * snOrthogProc lam beta sigma tau ω t := rfl
@[simp, grind =] theorem snObservedProc_apply (theta lam beta sigma tau : ℝ)
    (ω : stationaryOU2DSpace) (t : ℝ≥0) : snObservedProc theta lam beta sigma tau ω t =
      Real.cos theta * snCriticalProc lam beta sigma tau ω t +
        Real.sin theta * snOrthogProc lam beta sigma tau ω t := rfl

/-- Lag-`Δ` autocorrelation of a continuous-time process `U` at time `t` under `P`. -/
noncomputable def snAutocorr (U : stationaryOU2DSpace → ℝ≥0 → ℝ)
    (P : Measure stationaryOU2DSpace) (t Δ : ℝ≥0) : ℝ :=
  cov[fun ω ↦ U ω t, fun ω ↦ U ω (t + Δ); P] / variance (fun ω ↦ U ω t) P
theorem snAutocorr_def (U : stationaryOU2DSpace → ℝ≥0 → ℝ) (P : Measure stationaryOU2DSpace) :
    snAutocorr U P = fun t Δ ↦
      cov[fun ω ↦ U ω t, fun ω ↦ U ω (t + Δ); P] / variance (fun ω ↦ U ω t) P := rfl
@[simp, grind =] theorem snAutocorr_apply (U : stationaryOU2DSpace → ℝ≥0 → ℝ)
    (P : Measure stationaryOU2DSpace) (t Δ : ℝ≥0) : snAutocorr U P t Δ =
      cov[fun ω ↦ U ω t, fun ω ↦ U ω (t + Δ); P] / variance (fun ω ↦ U ω t) P := rfl

/-- Pathwise Langevin integral SDE for `snCriticalProc` and `snOrthogProc`. -/
theorem snCriticalProc_snOrthogProc_integral_eq {sigma tau : ℝ} (hsigma : 0 ≤ sigma)
    (htau : 0 ≤ tau) (lam beta : ℝ) (ω : stationaryOU2DSpace) (t : ℝ≥0) :
    snCriticalProc lam beta sigma tau ω t = (snCriticalProc lam beta sigma tau ω 0 -
        saddleNodeRate lam * ∫ s in (0 : ℝ)..(t : ℝ),
          (snCriticalProc lam beta sigma tau ω s.toNNReal - saddleNodeEquil lam)) +
        sigma * gluedWienerProcess t ω.2.1 ∧
      snOrthogProc lam beta sigma tau ω t = (snOrthogProc lam beta sigma tau ω 0 -
          beta * ∫ s in (0 : ℝ)..(t : ℝ), snOrthogProc lam beta sigma tau ω s.toNNReal) +
        tau * gluedWienerProcess t ω.2.2 := by
  have hSDE := stationaryIndependentOU2D_integral_eq
    (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) ω t
  have h0_1 : (stationaryIndependentOU2D (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) ω 0).1 =
      ω.1.1 := by
    rw [stationaryIndependentOU2D_fst_eq_ornsteinUhlenbeckPathwise, ornsteinUhlenbeckPathwise_zero]
  have h0_2 : (stationaryIndependentOU2D (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2) ω 0).2 =
      ω.1.2 := by
    rw [stationaryIndependentOU2D_snd_eq_ornsteinUhlenbeckPathwise, ornsteinUhlenbeckPathwise_zero]
  refine ⟨?_, ?_⟩
  · simp only [snCriticalProc_apply, h0_1, add_sub_cancel_left]
    rw [hSDE.1, Real.sqrt_sq hsigma]; ring
  · simp only [snOrthogProc_apply, h0_2]; rw [hSDE.2, Real.sqrt_sq htau]

theorem indepFun_snCriticalProc_snOrthogProc (lam beta sigma tau : ℝ) :
    IndepFun (fun ω t ↦ snCriticalProc lam beta sigma tau ω t)
      (fun ω t ↦ snOrthogProc lam beta sigma tau ω t) (snProjectedMeasure lam beta sigma tau) :=
  (indepFun_stationaryIndependentOU2D_coords (saddleNodeRate lam) beta (sigma ^ 2) (tau ^ 2)).comp
    (measurable_pi_iff.mpr fun t ↦ measurable_const.add (ContinuousMap.measurable_eval t))
    (measurable_pi_iff.mpr fun t ↦ ContinuousMap.measurable_eval t)

theorem hasLaw_snCriticalProc {lam beta sigma tau : ℝ} (hlam : lam < 0) (hbeta : 0 < beta)
    (hsigma : 0 < sigma) (htau : 0 < tau) (t : ℝ≥0) :
    HasLaw (fun ω ↦ snCriticalProc lam beta sigma tau ω t)
      (gaussianReal (saddleNodeEquil lam) (Real.toNNReal (sigma ^ 2 / (4 * Real.sqrt (-lam)))))
      (snProjectedMeasure lam beta sigma tau) := by
  have hlaw := gaussianReal_const_add
    ((measurePreserving_fst (μ := gaussianReal 0 _) (ν := gaussianReal 0 _)).hasLaw.comp
      (hasLaw_stationaryIndependentOU2D_eval
        (saddleNodeRate_pos hlam) hbeta (sq_pos_of_pos hsigma) (sq_pos_of_pos htau) t))
    (saddleNodeEquil lam)
  have hvar : Real.toNNReal (sigma ^ 2 / (2 * saddleNodeRate lam)) =
      Real.toNNReal (sigma ^ 2 / (4 * Real.sqrt (-lam))) := by
    rw [saddleNodeRate_apply]; congr 1; ring
  rw [hvar] at hlaw; simpa [snCriticalProc_apply, snProjectedMeasure_apply, zero_add] using hlaw

theorem hasLaw_snOrthogProc {lam beta sigma tau : ℝ} (hlam : lam < 0) (hbeta : 0 < beta)
    (hsigma : 0 < sigma) (htau : 0 < tau) (t : ℝ≥0) :
    HasLaw (fun ω ↦ snOrthogProc lam beta sigma tau ω t)
      (gaussianReal 0 (Real.toNNReal (tau ^ 2 / (2 * beta))))
      (snProjectedMeasure lam beta sigma tau) :=
  (measurePreserving_snd (μ := gaussianReal 0 _) (ν := gaussianReal 0 _)).hasLaw.comp
    (hasLaw_stationaryIndependentOU2D_eval
      (saddleNodeRate_pos hlam) hbeta (sq_pos_of_pos hsigma) (sq_pos_of_pos htau) t)

private lemma memLp_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) : MemLp X 2 P := by
  have hmem : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  rw [← hX.map_eq] at hmem
  exact (memLp_map_measure_iff hmem.aestronglyMeasurable hX.aemeasurable).mp hmem
private lemma variance_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) : Var[X; P] = v := by
  rw [← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_gaussianReal]

theorem variance_snCriticalProc {lam beta sigma tau : ℝ} (hlam : lam < 0) (hbeta : 0 < beta)
    (hsigma : 0 < sigma) (htau : 0 < tau) (t : ℝ≥0) :
    variance (fun ω ↦ snCriticalProc lam beta sigma tau ω t)
        (snProjectedMeasure lam beta sigma tau) = sigma ^ 2 / (4 * Real.sqrt (-lam)) := by
  rw [variance_of_hasLaw_gaussianReal (hasLaw_snCriticalProc hlam hbeta hsigma htau t),
    Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))]

theorem variance_snOrthogProc {lam beta sigma tau : ℝ} (hlam : lam < 0) (hbeta : 0 < beta)
    (hsigma : 0 < sigma) (htau : 0 < tau) (t : ℝ≥0) :
    variance (fun ω ↦ snOrthogProc lam beta sigma tau ω t)
        (snProjectedMeasure lam beta sigma tau) = tau ^ 2 / (2 * beta) := by
  rw [variance_of_hasLaw_gaussianReal (hasLaw_snOrthogProc hlam hbeta hsigma htau t),
    Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (mul_pos two_pos hbeta).le)]

/-- Exact stationary variance of `snObservedProc`:
`Var(Z_t) = (cos θ * σ)^2 / (4 √(-λ)) + (sin θ * τ)^2 / (2 β)`. -/
theorem variance_snObservedProc (theta : ℝ) {lam beta sigma tau : ℝ} (hlam : lam < 0)
    (hbeta : 0 < beta) (hsigma : 0 < sigma) (htau : 0 < tau) (t : ℝ≥0) :
    variance (fun ω ↦ snObservedProc theta lam beta sigma tau ω t)
        (snProjectedMeasure lam beta sigma tau) =
      (Real.cos theta * sigma) ^ 2 / (4 * Real.sqrt (-lam)) +
        (Real.sin theta * tau) ^ 2 / (2 * beta) := by
  have hind : IndepFun (fun ω ↦ Real.cos theta * snCriticalProc lam beta sigma tau ω t)
      (fun ω ↦ Real.sin theta * snOrthogProc lam beta sigma tau ω t)
      (snProjectedMeasure lam beta sigma tau) :=
    (indepFun_snCriticalProc_snOrthogProc lam beta sigma tau).comp
      (by fun_prop : Measurable fun f : ℝ≥0 → ℝ ↦ Real.cos theta * f t)
      (by fun_prop : Measurable fun f : ℝ≥0 → ℝ ↦ Real.sin theta * f t)
  simp_rw [snObservedProc_apply]
  rw [hind.variance_fun_add
      ((memLp_of_hasLaw_gaussianReal
        (hasLaw_snCriticalProc hlam hbeta hsigma htau t)).const_mul _)
      ((memLp_of_hasLaw_gaussianReal
        (hasLaw_snOrthogProc hlam hbeta hsigma htau t)).const_mul _),
    variance_const_mul, variance_const_mul, variance_snCriticalProc hlam hbeta hsigma htau t,
    variance_snOrthogProc hlam hbeta hsigma htau t]
  ring

private lemma tendsto_inv_sqrt_neg_atTop :
    Tendsto (fun lam : ℝ ↦ (4 * Real.sqrt (-lam))⁻¹) (nhdsWithin 0 (Set.Iio 0)) atTop := by
  have hc : ContinuousAt (fun lam : ℝ ↦ 4 * Real.sqrt (-lam)) 0 := by fun_prop
  have ht : Tendsto (fun lam : ℝ ↦ 4 * Real.sqrt (-lam)) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
    (eventually_nhdsWithin_of_forall fun _ (h : _ < 0) ↦
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (neg_pos.mpr h))))

theorem tendsto_variance_snObservedProc_atTop {theta beta sigma tau : ℝ}
    (hcos : Real.cos theta ≠ 0) (hbeta : 0 < beta) (hsigma : 0 < sigma) (htau : 0 < tau)
    (t : ℝ≥0) :
    Tendsto (fun lam ↦ variance (fun ω ↦ snObservedProc theta lam beta sigma tau ω t)
        (snProjectedMeasure lam beta sigma tau)) (nhdsWithin 0 (Set.Iio 0)) atTop := by
  have h1 : Tendsto (fun lam : ℝ ↦ (Real.cos theta * sigma) ^ 2 / (4 * Real.sqrt (-lam)) +
      (Real.sin theta * tau) ^ 2 / (2 * beta)) (nhdsWithin 0 (Set.Iio 0)) atTop := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_sqrt_neg_atTop.const_mul_atTop
      (sq_pos_of_ne_zero (mul_ne_zero hcos hsigma.ne'))).atTop_add tendsto_const_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (variance_snObservedProc theta hlam hbeta hsigma htau t).symm

theorem variance_snObservedProc_pi_div_two {lam beta sigma tau : ℝ} (hlam : lam < 0)
    (hbeta : 0 < beta) (hsigma : 0 < sigma) (htau : 0 < tau) (t : ℝ≥0) :
    variance (fun ω ↦ snObservedProc (Real.pi / 2) lam beta sigma tau ω t)
        (snProjectedMeasure lam beta sigma tau) = tau ^ 2 / (2 * beta) := by
  rw [variance_snObservedProc (Real.pi / 2) hlam hbeta hsigma htau t]; simp

theorem masking_dominance_ineq {theta lam beta sigma tau : ℝ} (hbeta : 0 < beta)
    (hsin : Real.sin theta ≠ 0) (htau : tau ≠ 0)
    (hlam : lam < -(((beta * (Real.cos theta * sigma) ^ 2) /
      (2 * (Real.sin theta * tau) ^ 2)) ^ 2)) :
    (Real.cos theta * sigma) ^ 2 / (4 * Real.sqrt (-lam)) <
      (Real.sin theta * tau) ^ 2 / (2 * beta) := by
  set c : ℝ := (beta * (Real.cos theta * sigma) ^ 2) / (2 * (Real.sin theta * tau) ^ 2)
  have hsin_sq : 0 < (Real.sin theta * tau) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hsin htau)
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hbeta.le (sq_nonneg _)) (mul_pos two_pos hsin_sq).le
  have hsqrt : c < Real.sqrt (-lam) := Real.lt_sqrt_of_sq_lt (lt_neg_of_lt_neg hlam)
  rw [div_lt_div_iff₀ (mul_pos (by norm_num) (hc0.trans_lt hsqrt)) (mul_pos two_pos hbeta)]
  nlinarith [(div_lt_iff₀ (mul_pos two_pos hsin_sq)).mp hsqrt]

private lemma abs_integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    |∫ ω, A ω * B ω ∂P| ≤ Real.sqrt (∫ ω, A ω ^ 2 ∂P) * Real.sqrt (∫ ω, B ω ^ 2 ∂P) := by
  have hdisc : (∫ ω, A ω * B ω ∂P) ^ 2 ≤ (∫ ω, A ω ^ 2 ∂P) * (∫ ω, B ω ^ 2 ∂P) := by
    by_cases hB0 : ∫ ω, B ω ^ 2 ∂P = 0
    · have hBae : ∀ᵐ ω ∂P, B ω = 0 :=
        ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hB.integrable_sq).mp hB0).mono
          fun _ h ↦ sq_eq_zero_iff.mp h
      rw [integral_eq_zero_of_ae (hBae.mono fun _ h ↦ by simp [h]), hB0]; norm_num
    · have hBpos : 0 < ∫ ω, B ω ^ 2 ∂P :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hB0)
      set t : ℝ := (∫ ω, A ω * B ω ∂P) / (∫ ω, B ω ^ 2 ∂P)
      have hab : Integrable (fun ω ↦ 2 * t * (A ω * B ω)) P := (hA.integrable_mul hB).const_mul _
      have h1 : Integrable (fun ω ↦ A ω ^ 2 - 2 * t * (A ω * B ω)) P := hA.integrable_sq.sub hab
      have h2 : Integrable (fun ω ↦ t ^ 2 * B ω ^ 2) P := hB.integrable_sq.const_mul (t ^ 2)
      have hnn : 0 ≤ ∫ ω, (A ω - t * B ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hfun : (fun ω ↦ (A ω - t * B ω) ^ 2) =
          fun ω ↦ (A ω ^ 2 - 2 * t * (A ω * B ω)) + t ^ 2 * B ω ^ 2 := by ext ω; ring
      rw [hfun, integral_add h1 h2, integral_sub hA.integrable_sq hab, integral_const_mul,
        integral_const_mul] at hnn
      have htb : t * ∫ ω, B ω ^ 2 ∂P = ∫ ω, A ω * B ω ∂P := div_mul_cancel₀ _ hBpos.ne'
      nlinarith [mul_nonneg hnn hBpos.le]
  calc |∫ ω, A ω * B ω ∂P| = Real.sqrt ((∫ ω, A ω * B ω ∂P) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ ω, A ω ^ 2 ∂P) * (∫ ω, B ω ^ 2 ∂P)) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt (∫ ω, A ω ^ 2 ∂P) * Real.sqrt (∫ ω, B ω ^ 2 ∂P) :=
        Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _

/-- General stationary orthogonal variance lower bound without Gaussian assumptions. -/
theorem general_orthogonal_variance_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (theta : ℝ) {X : ℝ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ lam < 0, MemLp (X lam) 2 P) (hY : MemLp Y 2 P) {lam : ℝ} (hlam : lam < 0) :
    (Real.sqrt (Var[fun ω ↦ Real.cos theta * X lam ω; P]) -
        Real.sqrt (Var[fun ω ↦ Real.sin theta * Y ω; P])) ^ 2 ≤
      Var[fun ω ↦ Real.cos theta * X lam ω + Real.sin theta * Y ω; P] := by
  have h1 := (hX lam hlam).const_mul (Real.cos theta)
  have h2 := hY.const_mul (Real.sin theta)
  have hcs := abs_integral_mul_le_sqrt
    (A := fun ω ↦ Real.cos theta * X lam ω - P[fun ω ↦ Real.cos theta * X lam ω])
    (B := fun ω ↦ Real.sin theta * Y ω - P[fun ω ↦ Real.sin theta * Y ω])
    (h1.sub (memLp_const _)) (h2.sub (memLp_const _))
  rw [← variance_eq_integral h1.aemeasurable, ← variance_eq_integral h2.aemeasurable] at hcs
  change |cov[fun ω ↦ Real.cos theta * X lam ω, fun ω ↦ Real.sin theta * Y ω; P]| ≤ _ at hcs
  rw [variance_fun_add h1 h2, sub_sq,
    Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
  linarith [(abs_le.mp hcs).1]

theorem general_orthogonal_variance_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {X : ℝ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ lam < 0, MemLp (X lam) 2 P) (hY : MemLp Y 2 P)
    (hind : ∀ lam < 0, IndepFun (X lam) Y P)
    (hdiv : Tendsto (fun lam ↦ Var[X lam; P]) (nhdsWithin 0 (Set.Iio 0)) atTop) :
    Tendsto (fun lam ↦ Var[fun ω ↦ Real.cos theta * X lam ω + Real.sin theta * Y ω; P])
      (nhdsWithin 0 (Set.Iio 0)) atTop := by
  have h1 : Tendsto (fun lam ↦ Real.cos theta ^ 2 * Var[X lam; P] +
      Real.sin theta ^ 2 * Var[Y; P]) (nhdsWithin 0 (Set.Iio 0)) atTop :=
    (hdiv.const_mul_atTop (sq_pos_of_ne_zero hcos)).atTop_add tendsto_const_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hind' := (hind lam hlam).comp (measurable_const_mul (Real.cos theta))
    (measurable_const_mul (Real.sin theta))
  rw [hind'.variance_fun_add ((hX lam hlam).const_mul _) (hY.const_mul _),
    variance_const_mul, variance_const_mul]

theorem covariance_snCriticalProc {lam beta sigma tau : ℝ} (hlam : lam < 0) (hbeta : 0 < beta)
    (hsigma : 0 < sigma) (htau : 0 < tau) (t Δ : ℝ≥0) :
    cov[fun ω ↦ snCriticalProc lam beta sigma tau ω t,
        fun ω ↦ snCriticalProc lam beta sigma tau ω (t + Δ);
        snProjectedMeasure lam beta sigma tau] =
      (sigma ^ 2 / (4 * Real.sqrt (-lam))) * Real.exp (-2 * Real.sqrt (-lam) * (Δ : ℝ)) := by
  have hfst (u : ℝ≥0) : Integrable (fun ω ↦ (stationaryIndependentOU2D (saddleNodeRate lam) beta
      (sigma ^ 2) (tau ^ 2) ω u).1) (snProjectedMeasure lam beta sigma tau) :=
    (memLp_of_hasLaw_gaussianReal ((measurePreserving_fst (μ := gaussianReal 0 _)
      (ν := gaussianReal 0 _)).hasLaw.comp (hasLaw_stationaryIndependentOU2D_eval
        (saddleNodeRate_pos hlam) hbeta (sq_pos_of_pos hsigma) (sq_pos_of_pos htau) u))).integrable
      one_le_two
  simp_rw [snCriticalProc_apply]
  rw [covariance_const_add_left (hfst t), covariance_const_add_right (hfst (t + Δ)),
    snProjectedMeasure_apply, covariance_stationaryIndependentOU2D_fst (saddleNodeRate_pos hlam)
      (sq_pos_of_pos hsigma) t (t + Δ)]
  have habs : |((t + Δ : ℝ≥0) : ℝ) - (t : ℝ)| = (Δ : ℝ) := by simp [abs_of_nonneg Δ.coe_nonneg]
  rw [habs, saddleNodeRate_apply]; ring_nf

theorem covariance_snOrthogProc {beta tau : ℝ} (hbeta : 0 < beta) (htau : 0 < tau)
    (lam sigma : ℝ) (t Δ : ℝ≥0) :
    cov[fun ω ↦ snOrthogProc lam beta sigma tau ω t,
        fun ω ↦ snOrthogProc lam beta sigma tau ω (t + Δ);
        snProjectedMeasure lam beta sigma tau] =
      (tau ^ 2 / (2 * beta)) * Real.exp (-beta * (Δ : ℝ)) := by
  simp_rw [snOrthogProc_apply, snProjectedMeasure_apply]
  rw [covariance_stationaryIndependentOU2D_snd hbeta (sq_pos_of_pos htau) t (t + Δ)]
  have habs : |((t + Δ : ℝ≥0) : ℝ) - (t : ℝ)| = (Δ : ℝ) := by simp [abs_of_nonneg Δ.coe_nonneg]
  rw [habs]

theorem snAutocorr_snCriticalProc {lam beta sigma tau : ℝ} (hlam : lam < 0) (hbeta : 0 < beta)
    (hsigma : 0 < sigma) (htau : 0 < tau) (t Δ : ℝ≥0) :
    snAutocorr (snCriticalProc lam beta sigma tau) (snProjectedMeasure lam beta sigma tau) t Δ =
      Real.exp (-2 * Real.sqrt (-lam) * (Δ : ℝ)) := by
  rw [snAutocorr_apply, covariance_snCriticalProc hlam hbeta hsigma htau t Δ,
    variance_snCriticalProc hlam hbeta hsigma htau t]
  field_simp [(Real.sqrt_pos.mpr (neg_pos.mpr hlam)).ne']

theorem snAutocorr_snOrthogProc {lam beta sigma tau : ℝ} (hlam : lam < 0) (hbeta : 0 < beta)
    (hsigma : 0 < sigma) (htau : 0 < tau) (t Δ : ℝ≥0) :
    snAutocorr (snOrthogProc lam beta sigma tau) (snProjectedMeasure lam beta sigma tau) t Δ =
      Real.exp (-beta * (Δ : ℝ)) := by
  rw [snAutocorr_apply, covariance_snOrthogProc hbeta htau lam sigma t Δ,
    variance_snOrthogProc hlam hbeta hsigma htau t]
  field_simp [htau.ne', hbeta.ne']

private lemma covariance_linear_comb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (a b : ℝ)
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P)
    (hXY : cov[X₁, Y₂; P] = 0) (hYX : cov[Y₁, X₂; P] = 0) :
    cov[fun ω ↦ a * X₁ ω + b * Y₁ ω, fun ω ↦ a * X₂ ω + b * Y₂ ω; P] =
      a ^ 2 * cov[X₁, X₂; P] + b ^ 2 * cov[Y₁, Y₂; P] := by
  change cov[(fun ω ↦ a * X₁ ω) + (fun ω ↦ b * Y₁ ω),
      (fun ω ↦ a * X₂ ω) + (fun ω ↦ b * Y₂ ω); P] = _
  rw [covariance_add_left (hX₁.const_mul a) (hY₁.const_mul b)
      ((hX₂.const_mul a).add (hY₂.const_mul b)),
    covariance_add_right (hX₁.const_mul a) (hX₂.const_mul a) (hY₂.const_mul b),
    covariance_add_right (hY₁.const_mul b) (hX₂.const_mul a) (hY₂.const_mul b)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hXY, hYX]; ring

/-- Weighted-variance representation of the `Δ`-lag autocorrelation of `snObservedProc`. -/
theorem snAutocorr_snObservedProc_eq_weighted (theta : ℝ) {lam beta sigma tau : ℝ}
    (hlam : lam < 0) (hbeta : 0 < beta) (hsigma : 0 < sigma) (htau : 0 < tau) (t Δ : ℝ≥0) :
    snAutocorr (snObservedProc theta lam beta sigma tau) (snProjectedMeasure lam beta sigma tau)
        t Δ =
        (Real.cos theta ^ 2 * snAutocorr (snCriticalProc lam beta sigma tau)
            (snProjectedMeasure lam beta sigma tau) t Δ *
          variance (fun ω ↦ snCriticalProc lam beta sigma tau ω t)
            (snProjectedMeasure lam beta sigma tau) +
        Real.sin theta ^ 2 * snAutocorr (snOrthogProc lam beta sigma tau)
            (snProjectedMeasure lam beta sigma tau) t Δ * variance
            (fun ω ↦ snOrthogProc lam beta sigma tau ω t) (snProjectedMeasure lam beta sigma tau)) /
      (Real.cos theta ^ 2 * variance (fun ω ↦ snCriticalProc lam beta sigma tau ω t)
            (snProjectedMeasure lam beta sigma tau) + Real.sin theta ^ 2 *
          variance (fun ω ↦ snOrthogProc lam beta sigma tau ω t)
            (snProjectedMeasure lam beta sigma tau)) := by
  set P := snProjectedMeasure lam beta sigma tau
  set X := snCriticalProc lam beta sigma tau; set Y := snOrthogProc lam beta sigma tau
  have hL (u : ℝ≥0) := memLp_of_hasLaw_gaussianReal (hasLaw_snCriticalProc hlam hbeta hsigma htau u)
  have hR (u : ℝ≥0) := memLp_of_hasLaw_gaussianReal (hasLaw_snOrthogProc hlam hbeta hsigma htau u)
  have hcross1 : cov[fun ω ↦ X ω t, fun ω ↦ Y ω (t + Δ); P] = 0 :=
    ((indepFun_snCriticalProc_snOrthogProc lam beta sigma tau).comp
      (measurable_pi_apply t) (measurable_pi_apply (t + Δ))).covariance_eq_zero (hL t) (hR (t + Δ))
  have hcross2 : cov[fun ω ↦ Y ω t, fun ω ↦ X ω (t + Δ); P] = 0 :=
    ((indepFun_snCriticalProc_snOrthogProc lam beta sigma tau).symm.comp
      (measurable_pi_apply t) (measurable_pi_apply (t + Δ))).covariance_eq_zero (hR t) (hL (t + Δ))
  have hcov : cov[fun ω ↦ snObservedProc theta lam beta sigma tau ω t,
      fun ω ↦ snObservedProc theta lam beta sigma tau ω (t + Δ); P] =
      Real.cos theta ^ 2 * cov[fun ω ↦ X ω t, fun ω ↦ X ω (t + Δ); P] +
        Real.sin theta ^ 2 * cov[fun ω ↦ Y ω t, fun ω ↦ Y ω (t + Δ); P] := by
    simp_rw [snObservedProc_apply]
    exact covariance_linear_comb _ _ (hL t) (hL (t + Δ)) (hR t) (hR (t + Δ)) hcross1 hcross2
  have hvarZ : variance (fun ω ↦ snObservedProc theta lam beta sigma tau ω t) P =
      Real.cos theta ^ 2 * variance (fun ω ↦ X ω t) P +
        Real.sin theta ^ 2 * variance (fun ω ↦ Y ω t) P := by
    rw [variance_snObservedProc theta hlam hbeta hsigma htau t, variance_snCriticalProc hlam hbeta
      hsigma htau t, variance_snOrthogProc hlam hbeta hsigma htau t]; ring
  have hVX : variance (fun ω ↦ X ω t) P ≠ 0 := by
    have : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
    rw [variance_snCriticalProc hlam hbeta hsigma htau t]; positivity
  have hVY : variance (fun ω ↦ Y ω t) P ≠ 0 := by
    rw [variance_snOrthogProc hlam hbeta hsigma htau t]; positivity
  rw [snAutocorr_apply, hcov, hvarZ, snAutocorr_apply, snAutocorr_apply]; field_simp [hVX, hVY]

/-- Closed-form exponential expansion of the `Δ`-lag autocorrelation of `snObservedProc`. -/
theorem snAutocorr_snObservedProc_eq_exp (theta : ℝ) {lam beta sigma tau : ℝ} (hlam : lam < 0)
    (hbeta : 0 < beta) (hsigma : 0 < sigma) (htau : 0 < tau) (t Δ : ℝ≥0) :
    snAutocorr (snObservedProc theta lam beta sigma tau) (snProjectedMeasure lam beta sigma tau)
        t Δ =
      Real.exp (-2 * Real.sqrt (-lam) * (Δ : ℝ)) *
          (((Real.cos theta * sigma) ^ 2 / (4 * Real.sqrt (-lam))) /
            ((Real.cos theta * sigma) ^ 2 / (4 * Real.sqrt (-lam)) +
              (Real.sin theta * tau) ^ 2 / (2 * beta))) +
        Real.exp (-beta * (Δ : ℝ)) * (((Real.sin theta * tau) ^ 2 / (2 * beta)) /
            ((Real.cos theta * sigma) ^ 2 / (4 * Real.sqrt (-lam)) +
              (Real.sin theta * tau) ^ 2 / (2 * beta))) := by
  rw [snAutocorr_snObservedProc_eq_weighted theta hlam hbeta hsigma htau t Δ,
    snAutocorr_snCriticalProc hlam hbeta hsigma htau t Δ,
    snAutocorr_snOrthogProc hlam hbeta hsigma htau t Δ,
    variance_snCriticalProc hlam hbeta hsigma htau t,
    variance_snOrthogProc hlam hbeta hsigma htau t]; ring

/-- As `\lambda \uparrow 0^-` (`cos θ \ne 0`), `snObservedProc` autocorrelation tends to `1`. -/
theorem tendsto_snAutocorr_snObservedProc_one {theta beta sigma tau : ℝ}
    (hcos : Real.cos theta ≠ 0) (hbeta : 0 < beta) (hsigma : 0 < sigma) (htau : 0 < tau)
    (t Δ : ℝ≥0) :
    Tendsto (fun lam ↦ snAutocorr (snObservedProc theta lam beta sigma tau)
        (snProjectedMeasure lam beta sigma tau) t Δ) (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
  set sx := (Real.cos theta * sigma) ^ 2; set sy := (Real.sin theta * tau) ^ 2 / (2 * beta)
  have hsx : 0 < sx := sq_pos_of_ne_zero (mul_ne_zero hcos hsigma.ne')
  have hcont : ContinuousAt (fun lam : ℝ ↦ Real.exp (-2 * Real.sqrt (-lam) * (Δ : ℝ))) 0 := by
    fun_prop
  have hexp1 : Tendsto (fun lam : ℝ ↦ Real.exp (-2 * Real.sqrt (-lam) * (Δ : ℝ)))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hA_top : Tendsto (fun lam : ℝ ↦ sx / (4 * Real.sqrt (-lam)))
      (nhdsWithin 0 (Set.Iio 0)) atTop := by
    simp_rw [div_eq_mul_inv]; exact tendsto_inv_sqrt_neg_atTop.const_mul_atTop hsx
  have hB_zero : Tendsto (fun lam : ℝ ↦ sy / (sx / (4 * Real.sqrt (-lam)) + sy))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
    tendsto_const_nhds.div_atTop (hA_top.atTop_add tendsto_const_nhds)
  have hW_one : Tendsto (fun lam : ℝ ↦ (sx / (4 * Real.sqrt (-lam))) /
      (sx / (4 * Real.sqrt (-lam)) + sy)) (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
    have hsub : (fun lam : ℝ ↦ (sx / (4 * Real.sqrt (-lam))) /
        (sx / (4 * Real.sqrt (-lam)) + sy)) =ᶠ[nhdsWithin 0 (Set.Iio 0)]
        fun lam ↦ 1 - sy / (sx / (4 * Real.sqrt (-lam)) + sy) := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam < 0)
      have hr : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
      have hd : 0 < sx / (4 * Real.sqrt (-lam)) + sy := by positivity
      rw [one_sub_div hd.ne', add_sub_cancel_right]
    simpa using (tendsto_const_nhds.sub hB_zero).congr' hsub.symm
  have htot : Tendsto (fun lam : ℝ ↦ Real.exp (-2 * Real.sqrt (-lam) * (Δ : ℝ)) *
      ((sx / (4 * Real.sqrt (-lam))) / (sx / (4 * Real.sqrt (-lam)) + sy)) +
      Real.exp (-beta * (Δ : ℝ)) * (sy / (sx / (4 * Real.sqrt (-lam)) + sy)))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
    simpa using (hexp1.mul hW_one).add (tendsto_const_nhds.mul hB_zero)
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (snAutocorr_snObservedProc_eq_exp theta hlam hbeta hsigma htau t Δ).symm

end Stationary2DProcess

/-! ### 4. Tipping-Proximity Underestimation -/

section TippingProximity

/-- Closed-form stationary observed variance `σ_X^2 / (4 √(-λ)) + σ_Y^2 / (2 β)`. -/
noncomputable def snObservedVarFormula (sigmaXSq sigmaYSq beta lam : ℝ) : ℝ :=
  sigmaXSq / (4 * Real.sqrt (-lam)) + sigmaYSq / (2 * beta)
theorem snObservedVarFormula_def (sigmaXSq sigmaYSq beta : ℝ) :
    snObservedVarFormula sigmaXSq sigmaYSq beta =
      fun lam ↦ sigmaXSq / (4 * Real.sqrt (-lam)) + sigmaYSq / (2 * beta) := rfl
@[simp, grind =] theorem snObservedVarFormula_apply (sigmaXSq sigmaYSq beta lam : ℝ) :
    snObservedVarFormula sigmaXSq sigmaYSq beta lam =
      sigmaXSq / (4 * Real.sqrt (-lam)) + sigmaYSq / (2 * beta) := rfl

/-- Tipping-proximity underestimation factor `f(\lambda_0, \lambda_t)`. -/
noncomputable def snProximityFactor (sigmaXSq sigmaYSq beta lam0 lamt : ℝ) : ℝ :=
  (sigmaXSq ^ 2 / 16 + sigmaYSq ^ 2 / (4 * beta ^ 2) * (-lamt) +
      sigmaXSq * sigmaYSq / (4 * beta) * Real.sqrt (-lamt)) /
    (sigmaXSq ^ 2 / 16 + sigmaYSq ^ 2 / (4 * beta ^ 2) * (-lam0) +
      sigmaXSq * sigmaYSq / (4 * beta) * Real.sqrt (-lam0))
theorem snProximityFactor_def (sigmaXSq sigmaYSq beta lam0 : ℝ) :
    snProximityFactor sigmaXSq sigmaYSq beta lam0 = fun lamt ↦
      (sigmaXSq ^ 2 / 16 + sigmaYSq ^ 2 / (4 * beta ^ 2) * (-lamt) +
          sigmaXSq * sigmaYSq / (4 * beta) * Real.sqrt (-lamt)) /
        (sigmaXSq ^ 2 / 16 + sigmaYSq ^ 2 / (4 * beta ^ 2) * (-lam0) +
          sigmaXSq * sigmaYSq / (4 * beta) * Real.sqrt (-lam0)) := rfl
@[simp, grind =] theorem snProximityFactor_apply (sigmaXSq sigmaYSq beta lam0 lamt : ℝ) :
    snProximityFactor sigmaXSq sigmaYSq beta lam0 lamt =
      (sigmaXSq ^ 2 / 16 + sigmaYSq ^ 2 / (4 * beta ^ 2) * (-lamt) +
          sigmaXSq * sigmaYSq / (4 * beta) * Real.sqrt (-lamt)) /
        (sigmaXSq ^ 2 / 16 + sigmaYSq ^ 2 / (4 * beta ^ 2) * (-lam0) +
          sigmaXSq * sigmaYSq / (4 * beta) * Real.sqrt (-lam0)) := rfl

theorem variance_snObservedProc_eq_formula (theta : ℝ) {lam beta sigma tau : ℝ}
    (hlam : lam < 0) (hbeta : 0 < beta) (hsigma : 0 < sigma) (htau : 0 < tau) (t : ℝ≥0) :
    variance (fun ω ↦ snObservedProc theta lam beta sigma tau ω t)
        (snProjectedMeasure lam beta sigma tau) =
      snObservedVarFormula ((Real.cos theta * sigma) ^ 2) ((Real.sin theta * tau) ^ 2) beta lam :=
  variance_snObservedProc theta hlam hbeta hsigma htau t

theorem neg_lam_eq_sq_variance_inversion {lamt sigma : ℝ} (hlam : lamt < 0) (hsigma : sigma ≠ 0) :
    -lamt = (sigma ^ 2 / (4 * (sigma ^ 2 / (4 * Real.sqrt (-lamt))))) ^ 2 := by
  have hs0 : Real.sqrt (-lamt) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hlam)).ne'
  field_simp [pow_ne_zero 2 hsigma, hs0]; exact (Real.sq_sqrt (neg_pos.mpr hlam).le).symm

private lemma snProximity_poly_eq {sigmaXSq sigmaYSq beta lam : ℝ} (hlam : lam < 0)
    (hbeta : beta ≠ 0) :
    sigmaXSq ^ 2 / 16 + sigmaYSq ^ 2 / (4 * beta ^ 2) * (-lam) +
        sigmaXSq * sigmaYSq / (4 * beta) * Real.sqrt (-lam) =
      (sigmaXSq / 4 + sigmaYSq / (2 * beta) * Real.sqrt (-lam)) ^ 2 := by
  calc sigmaXSq ^ 2 / 16 + sigmaYSq ^ 2 / (4 * beta ^ 2) * (-lam) +
        sigmaXSq * sigmaYSq / (4 * beta) * Real.sqrt (-lam)
      = sigmaXSq ^ 2 / 16 + sigmaYSq ^ 2 / (4 * beta ^ 2) * (Real.sqrt (-lam) ^ 2) +
          sigmaXSq * sigmaYSq / (4 * beta) * Real.sqrt (-lam) := by
        rw [Real.sq_sqrt (neg_pos.mpr hlam).le]
    _ = _ := by field_simp [hbeta]; ring

private lemma snObservedVarFormula_eq_div {sigmaXSq sigmaYSq beta lam : ℝ} (hlam : lam < 0)
    (hbeta : beta ≠ 0) : snObservedVarFormula sigmaXSq sigmaYSq beta lam =
      (sigmaXSq / 4 + sigmaYSq / (2 * beta) * Real.sqrt (-lam)) / Real.sqrt (-lam) := by
  have hs0 : Real.sqrt (-lam) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hlam)).ne'
  rw [snObservedVarFormula_apply]; field_simp [hs0, hbeta]

/-- Proxy variance ratio identity `-λ_t = q * (-λ_0) * snProximityFactor σ_X^2 σ_Y^2 β λ_0 λ_t`. -/
theorem snProximity_proxy_eq {sigmaXSq sigmaYSq beta lam0 lamt q : ℝ} (hlam0 : lam0 < 0)
    (hlamt : lamt < 0) (hbeta : 0 < beta) (hsx : 0 < sigmaXSq) (hsy : 0 ≤ sigmaYSq)
    (hproxy : 1 / snObservedVarFormula sigmaXSq sigmaYSq beta lamt ^ 2 =
      q * (1 / snObservedVarFormula sigmaXSq sigmaYSq beta lam0 ^ 2)) :
    -lamt = q * (-lam0) * snProximityFactor sigmaXSq sigmaYSq beta lam0 lamt := by
  have hu0 : 0 < Real.sqrt (-lam0) := Real.sqrt_pos.mpr (neg_pos.mpr hlam0)
  have hut : 0 < Real.sqrt (-lamt) := Real.sqrt_pos.mpr (neg_pos.mpr hlamt)
  have hp0 : 0 < sigmaXSq / 4 + sigmaYSq / (2 * beta) * Real.sqrt (-lam0) := by positivity
  have hpt : 0 < sigmaXSq / 4 + sigmaYSq / (2 * beta) * Real.sqrt (-lamt) := by positivity
  rw [snObservedVarFormula_eq_div hlam0 hbeta.ne',
    snObservedVarFormula_eq_div hlamt hbeta.ne'] at hproxy
  rw [snProximityFactor_apply, snProximity_poly_eq hlamt hbeta.ne',
    snProximity_poly_eq hlam0 hbeta.ne']
  have hsq0 : Real.sqrt (-lam0) ^ 2 = -lam0 := Real.sq_sqrt (neg_pos.mpr hlam0).le
  have hsqt : Real.sqrt (-lamt) ^ 2 = -lamt := Real.sq_sqrt (neg_pos.mpr hlamt).le
  field_simp [hp0.ne', hpt.ne', hu0.ne', hut.ne'] at hproxy ⊢
  rw [hsq0, hsqt] at hproxy
  linear_combination hproxy

theorem snProximityFactor_pos_and_lt_one {sigmaXSq sigmaYSq beta lam0 lamt : ℝ}
    (hlt : lam0 < lamt) (hlamt : lamt < 0) (hbeta : 0 < beta) (hsx : 0 < sigmaXSq)
    (hsy : 0 < sigmaYSq) :
    0 < snProximityFactor sigmaXSq sigmaYSq beta lam0 lamt ∧
      snProximityFactor sigmaXSq sigmaYSq beta lam0 lamt < 1 := by
  have hlam0 : lam0 < 0 := hlt.trans hlamt
  have hsqrt0 : 0 < Real.sqrt (-lam0) := Real.sqrt_pos.mpr (neg_pos.mpr hlam0)
  have hsqrtt : 0 < Real.sqrt (-lamt) := Real.sqrt_pos.mpr (neg_pos.mpr hlamt)
  have hlt_p : sigmaXSq / 4 + sigmaYSq / (2 * beta) * Real.sqrt (-lamt) <
      sigmaXSq / 4 + sigmaYSq / (2 * beta) * Real.sqrt (-lam0) := by
    have := mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (neg_pos.mpr hlamt).le (neg_lt_neg hlt))
      (by positivity : 0 < sigmaYSq / (2 * beta))
    linarith
  have hpt_pos : 0 < sigmaXSq / 4 + sigmaYSq / (2 * beta) * Real.sqrt (-lamt) := by positivity
  have hp0_pos : 0 < sigmaXSq / 4 + sigmaYSq / (2 * beta) * Real.sqrt (-lam0) := by positivity
  rw [snProximityFactor_apply, snProximity_poly_eq hlamt hbeta.ne',
    snProximity_poly_eq hlam0 hbeta.ne']
  exact ⟨div_pos (sq_pos_of_pos hpt_pos) (sq_pos_of_pos hp0_pos),
    (div_lt_one (sq_pos_of_pos hp0_pos)).mpr (sq_lt_sq' (by linarith) hlt_p)⟩

theorem snProximityFactor_underestimates {sigmaXSq sigmaYSq beta lam0 lamt q : ℝ}
    (hlt : lam0 < lamt) (hlamt : lamt < 0) (hbeta : 0 < beta) (hsx : 0 < sigmaXSq)
    (hsy : 0 < sigmaYSq) (hq : 0 < q) :
    q * snProximityFactor sigmaXSq sigmaYSq beta lam0 lamt < q :=
  mul_lt_of_lt_one_right hq (snProximityFactor_pos_and_lt_one hlt hlamt hbeta hsx hsy).2

theorem snProximityFactor_zero_orthog {sigmaXSq : ℝ} (hsx : sigmaXSq ≠ 0) (beta lam0 lamt : ℝ) :
    snProximityFactor sigmaXSq 0 beta lam0 lamt = 1 := by
  rw [snProximityFactor_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul, add_zero,
    mul_zero]
  exact div_self (div_ne_zero (pow_ne_zero 2 hsx) (by norm_num))

end TippingProximity

end Papers.arxiv_2609_01164
