module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu, "Latent representation learning based model
correction and uncertainty quantification for PDEs", arXiv:2603.24948 (v1),
https://arxiv.org/abs/2603.24948v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_24948/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Model Corrections in Physics-Informed Neural Networks

Formalization of the PDE boundary-value formulation, noisy pointwise Gaussian observation model,
standard PINN least-squares objective, misspecification inconsistency, additive discrepancy and
operator-level correction, finite-data non-identifiability, and the operator-correction special
case of latent-space correction.

## Main declarations

- `Papers.arxiv_2603_24948.PDEProblem`, `Papers.arxiv_2603_24948.PDEProblem.IsSolution`,
  `Papers.arxiv_2603_24948.PDEProblem.isSolution_iff`,
  `Papers.arxiv_2603_24948.PDEProblem.withDiffOp`:
  general boundary-value PDE on a domain `Ω ⊆ ℝ^d` with boundary `frontier Ω`.
- `Papers.arxiv_2603_24948.PointwiseSample`, `Papers.arxiv_2603_24948.ObservationSet`,
  `Papers.arxiv_2603_24948.noisyObservationLaw`,
  `Papers.arxiv_2603_24948.noisyObservationLaw_eq_map_add`,
  `Papers.arxiv_2603_24948.integral_id_noisyObservationLaw`,
  `Papers.arxiv_2603_24948.variance_id_noisyObservationLaw`: finite pointwise observation datasets
  and Gaussian observation laws with exact mean and variance.
- `Papers.arxiv_2603_24948.pinnResidualLoss`, `Papers.arxiv_2603_24948.pinnBoundaryLoss`,
  `Papers.arxiv_2603_24948.pinnDataLoss`, `Papers.arxiv_2603_24948.pinnTotalLoss`: standard
  weighted least-squares PINN loss terms and total objective, with nonnegativity, zero-loss
  characterizations, exact-solution optimality (`pinnTotalLoss_eq_zero_of_isSolution`), and
  misspecification inconsistency (`pinnTotalLoss_misspecified_eq_zero_iff`,
  `pinnTotalLoss_pos_of_misspecified`, `ne_solution_of_pinnTotalLoss_misspecified_eq_zero`).
- `Papers.arxiv_2603_24948.modelDiscrepancy`, `Papers.arxiv_2603_24948.correctedOperator`,
  `Papers.arxiv_2603_24948.corrected_forcing_eq_of_modelDiscrepancy`,
  `Papers.arxiv_2603_24948.isSolution_corrected_iff`,
  `Papers.arxiv_2603_24948.pinnResidualLoss_corrected_eq_zero_of_modelDiscrepancy`,
  `Papers.arxiv_2603_24948.sampleVanishingPerturbation`,
  `Papers.arxiv_2603_24948.exists_distinct_corrections_same_pinnLoss`,
  `Papers.arxiv_2603_24948.exists_distinct_operator_corrections_same_pinnLoss`: additive
  discrepancy and operator-level model correction together with finite-data non-identifiability.
- `Papers.arxiv_2603_24948.latentCorrectedForcing`,
  `Papers.arxiv_2603_24948.remark_operator_correction_special_case`,
  `Papers.arxiv_2603_24948.remark_operator_correction_forcing_law_eq`: reduction of latent-space
  forcing correction to operator-level correction.

## Source correspondence

Corresponds to `LVM_GP_CM_modified_version.tex`:

- Section 2.1:
  - `\label{eq:general_PDE}`: `PDEProblem`, `PDEProblem.IsSolution`, `PDEProblem.isSolution_iff`.
  - Noisy pointwise measurement model: `PointwiseSample`, `ObservationSet`, `noisyObservationLaw`,
    `noisyObservationLaw_eq_map_add`, `integral_id_noisyObservationLaw`,
    `variance_id_noisyObservationLaw`.
  - `\label{eq:pinn_loss}`, `\label{eq:pinn_data_term}`:
    `pinnResidualLoss`, `pinnBoundaryLoss`, `pinnDataLoss`, `pinnTotalLoss`,
    `pinnTotalLoss_eq_zero_of_isSolution`, `pinnTotalLoss_misspecified_eq_zero_iff`,
    `pinnTotalLoss_pos_of_misspecified`, `ne_solution_of_pinnTotalLoss_misspecified_eq_zero`.
  - Model discrepancy and `\label{eq:operator_correction}`: `modelDiscrepancy`,
    `correctedOperator`, `corrected_forcing_eq_of_modelDiscrepancy`, `isSolution_corrected_iff`,
    `pinnResidualLoss_corrected_eq_zero_of_modelDiscrepancy`,
    `pinnTotalLoss_corrected_eq_zero_of_modelDiscrepancy`,
    `exists_distinct_corrections_same_pinnLoss`,
    `exists_distinct_operator_corrections_same_pinnLoss`.
- Section 3.1, Remark 3.1 (lines 300–310; `\label{eq:corrected force term}`):
  `latentCorrectedForcing`, `remark_operator_correction_special_case`,
  `remark_operator_correction_forcing_law_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2603_24948

/-! ### General PDE Boundary-Value Problem -/

section PDEProblem

/-- A general boundary-value PDE problem on a domain `Ω ⊆ ℝ^d` with differential operator
`diffOp`, boundary operator `bdryOp`, forcing term `forcing`, and boundary datum `bdryVal`. -/
@[ext]
structure PDEProblem (d : ℕ) where
  /-- Spatial domain `Ω ⊆ ℝ^d`. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  /-- Differential operator acting on scalar fields on `ℝ^d`. -/
  diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Boundary operator acting on scalar fields on `ℝ^d`. -/
  bdryOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Forcing (source) term `f : ℝ^d → ℝ`. -/
  forcing : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Prescribed boundary datum `b : ℝ^d → ℝ`. -/
  bdryVal : EuclideanSpace ℝ (Fin d) → ℝ

variable {d : ℕ}

/-- A scalar field `u : ℝ^d → ℝ` solves `P` if `P.diffOp u x = P.forcing x` on `P.domain` and
`P.bdryOp u x = P.bdryVal x` on the topological boundary `frontier P.domain`. -/
def PDEProblem.IsSolution (P : PDEProblem d) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ P.domain, P.diffOp u x = P.forcing x) ∧
    (∀ x ∈ frontier P.domain, P.bdryOp u x = P.bdryVal x)

/-- Characterization of `PDEProblem.IsSolution` by interior and boundary equations. -/
@[simp, grind =]
theorem PDEProblem.isSolution_iff (P : PDEProblem d) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    P.IsSolution u ↔
      (∀ x ∈ P.domain, P.diffOp u x = P.forcing x) ∧
        (∀ x ∈ frontier P.domain, P.bdryOp u x = P.bdryVal x) :=
  Iff.rfl

/-- A solution of `P` satisfies the governing operator equation at every point of `P.domain`. -/
theorem PDEProblem.IsSolution.diffOp_eq {P : PDEProblem d} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : P.IsSolution u) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.domain) :
    P.diffOp u x = P.forcing x :=
  hu.1 x hx

/-- A solution of `P` satisfies the boundary condition at every point of `frontier P.domain`. -/
theorem PDEProblem.IsSolution.bdryOp_eq {P : PDEProblem d} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : P.IsSolution u) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier P.domain) :
    P.bdryOp u x = P.bdryVal x :=
  hu.2 x hx

/-- Replace the differential operator of `P` while keeping domain, boundary operator, forcing,
and boundary datum fixed. -/
def PDEProblem.withDiffOp (P : PDEProblem d)
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) : PDEProblem d :=
  { P with diffOp := 𝒩 }

/-- Definitional unfolding of `PDEProblem.withDiffOp`. -/
theorem PDEProblem.withDiffOp_def (P : PDEProblem d)
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    P.withDiffOp 𝒩 = { P with diffOp := 𝒩 } :=
  rfl

@[simp]
theorem PDEProblem.withDiffOp_domain (P : PDEProblem d)
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (P.withDiffOp 𝒩).domain = P.domain :=
  rfl

@[simp]
theorem PDEProblem.withDiffOp_diffOp (P : PDEProblem d)
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (P.withDiffOp 𝒩).diffOp = 𝒩 :=
  rfl

@[simp]
theorem PDEProblem.withDiffOp_bdryOp (P : PDEProblem d)
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (P.withDiffOp 𝒩).bdryOp = P.bdryOp :=
  rfl

@[simp]
theorem PDEProblem.withDiffOp_forcing (P : PDEProblem d)
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (P.withDiffOp 𝒩).forcing = P.forcing :=
  rfl

@[simp]
theorem PDEProblem.withDiffOp_bdryVal (P : PDEProblem d)
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    (P.withDiffOp 𝒩).bdryVal = P.bdryVal :=
  rfl

end PDEProblem

/-! ### Noisy Pointwise Observation Datasets -/

section Observations

/-- A finite collection of `N` pointwise measurements in `ℝ^d` paired with scalar values. -/
@[ext]
structure PointwiseSample (d N : ℕ) where
  /-- Measurement or collocation locations in `ℝ^d`. -/
  points : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Observed scalar values at each measurement location. -/
  values : Fin N → ℝ

/-- Combined dataset consisting of pointwise measurements for the solution `u`, forcing `f`, and
boundary datum `b`. -/
@[ext]
structure ObservationSet (d N_u N_f N_b : ℕ) where
  /-- Pointwise observations of the solution field `u`. -/
  uSample : PointwiseSample d N_u
  /-- Pointwise observations of the forcing field `f`. -/
  fSample : PointwiseSample d N_f
  /-- Pointwise observations of the boundary field `b`. -/
  bSample : PointwiseSample d N_b

variable {d : ℕ}

/-- Gaussian probability law of a noisy pointwise measurement `g(x) + ε` with `ε ~ N(0, v)`. -/
noncomputable def noisyObservationLaw (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : NNReal) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (g x) v

/-- Definitional unfolding of `noisyObservationLaw`. -/
theorem noisyObservationLaw_def (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : NNReal) :
    noisyObservationLaw g x v = ProbabilityTheory.gaussianReal (g x) v :=
  rfl

/-- Every noisy pointwise observation law is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureNoisyObservationLaw (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : NNReal) :
    IsProbabilityMeasure (noisyObservationLaw g x v) := by
  rw [noisyObservationLaw_def]
  infer_instance

/-- Adding the deterministic value `g x` to a centered Gaussian noise `N(0, v)` yields
`noisyObservationLaw g x v`. -/
theorem noisyObservationLaw_eq_map_add (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : NNReal) :
    noisyObservationLaw g x v = (ProbabilityTheory.gaussianReal 0 v).map (g x + ·) := by
  rw [noisyObservationLaw_def, ProbabilityTheory.gaussianReal_map_const_add, zero_add]

/-- Zero observation variance recovers the Dirac mass at the exact field value `g x`. -/
@[simp]
theorem noisyObservationLaw_zero_var (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    noisyObservationLaw g x 0 = Measure.dirac (g x) := by
  rw [noisyObservationLaw_def, ProbabilityTheory.gaussianReal_zero_var]

/-- The expectation of a noisy pointwise measurement under `noisyObservationLaw g x v` is `g x`. -/
@[simp]
theorem integral_id_noisyObservationLaw (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : NNReal) :
    ∫ y, y ∂noisyObservationLaw g x v = g x := by
  rw [noisyObservationLaw_def, ProbabilityTheory.integral_id_gaussianReal]

/-- The variance of the identity random variable under `noisyObservationLaw g x v` is `v`. -/
@[simp]
theorem variance_id_noisyObservationLaw (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : NNReal) :
    Var[id; noisyObservationLaw g x v] = v := by
  rw [noisyObservationLaw_def, ProbabilityTheory.variance_id_gaussianReal]

/-- The variance of `fun y ↦ y` under `noisyObservationLaw g x v` is `v`. -/
@[simp]
theorem variance_fun_id_noisyObservationLaw (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : NNReal) :
    Var[fun y ↦ y; noisyObservationLaw g x v] = v := by
  rw [noisyObservationLaw_def, ProbabilityTheory.variance_fun_id_gaussianReal]

end Observations

/-! ### Standard PINN Least-Squares Loss and Misspecification Inconsistency -/

section PINNLoss

private lemma half_sum_sq_nonneg {N : ℕ} (a b : Fin N → ℝ) :
    0 ≤ (1 / 2 : ℝ) * ∑ i, (a i - b i) ^ 2 := by
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i - b i)

private lemma half_sum_sq_eq_zero_iff {N : ℕ} (a b : Fin N → ℝ) :
    (1 / 2 : ℝ) * ∑ i, (a i - b i) ^ 2 = 0 ↔ ∀ i, a i = b i := by
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right hhalf,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (a i - b i))]
  constructor
  · intro h i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _
    simp [h i]

variable {d N_u N_f N_b : ℕ}

/-- PDE residual least-squares loss `(1 / 2) * ∑_i (𝒩 u (x_f^i) - f̄^i)^2`. -/
noncomputable def pinnResidualLoss
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_f : PointwiseSample d N_f) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (𝒩 u (S_f.points i) - S_f.values i) ^ 2

/-- Definitional unfolding of `pinnResidualLoss`. -/
theorem pinnResidualLoss_def (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_f : PointwiseSample d N_f) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pinnResidualLoss 𝒩 S_f u = (1 / 2 : ℝ) * ∑ i, (𝒩 u (S_f.points i) - S_f.values i) ^ 2 :=
  rfl

/-- Boundary residual least-squares loss `(1 / 2) * ∑_i (ℬ u (x_b^i) - b̄^i)^2`. -/
noncomputable def pinnBoundaryLoss
    (ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_b : PointwiseSample d N_b) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (ℬ u (S_b.points i) - S_b.values i) ^ 2

/-- Definitional unfolding of `pinnBoundaryLoss`. -/
theorem pinnBoundaryLoss_def (ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_b : PointwiseSample d N_b) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pinnBoundaryLoss ℬ S_b u = (1 / 2 : ℝ) * ∑ i, (ℬ u (S_b.points i) - S_b.values i) ^ 2 :=
  rfl

/-- Data mismatch least-squares loss `(1 / 2) * ∑_i (u (x_u^i) - ū^i)^2`. -/
noncomputable def pinnDataLoss (S_u : PointwiseSample d N_u)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (u (S_u.points i) - S_u.values i) ^ 2

/-- Definitional unfolding of `pinnDataLoss`. -/
theorem pinnDataLoss_def (S_u : PointwiseSample d N_u) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pinnDataLoss S_u u = (1 / 2 : ℝ) * ∑ i, (u (S_u.points i) - S_u.values i) ^ 2 :=
  rfl

/-- Weighted total PINN least-squares loss combining PDE residual, boundary, and data terms. -/
noncomputable def pinnTotalLoss (ω_f ω_b ω_u : ℝ)
    (𝒩 ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ω_f * pinnResidualLoss 𝒩 D.fSample u + ω_b * pinnBoundaryLoss ℬ D.bSample u +
    ω_u * pinnDataLoss D.uSample u

/-- Definitional unfolding of `pinnTotalLoss`. -/
theorem pinnTotalLoss_def (ω_f ω_b ω_u : ℝ)
    (𝒩 ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pinnTotalLoss ω_f ω_b ω_u 𝒩 ℬ D u =
      ω_f * pinnResidualLoss 𝒩 D.fSample u + ω_b * pinnBoundaryLoss ℬ D.bSample u +
        ω_u * pinnDataLoss D.uSample u :=
  rfl

/-- The PDE residual least-squares loss is nonnegative. -/
theorem pinnResidualLoss_nonneg
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_f : PointwiseSample d N_f) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ pinnResidualLoss 𝒩 S_f u :=
  half_sum_sq_nonneg (fun i ↦ 𝒩 u (S_f.points i)) S_f.values

/-- The boundary residual least-squares loss is nonnegative. -/
theorem pinnBoundaryLoss_nonneg
    (ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_b : PointwiseSample d N_b) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ pinnBoundaryLoss ℬ S_b u :=
  half_sum_sq_nonneg (fun i ↦ ℬ u (S_b.points i)) S_b.values

/-- The data mismatch least-squares loss is nonnegative. -/
theorem pinnDataLoss_nonneg (S_u : PointwiseSample d N_u) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ pinnDataLoss S_u u :=
  half_sum_sq_nonneg (fun i ↦ u (S_u.points i)) S_u.values

/-- The weighted total PINN loss is nonnegative whenever all weights are nonnegative. -/
theorem pinnTotalLoss_nonneg {ω_f ω_b ω_u : ℝ} (hω_f : 0 ≤ ω_f) (hω_b : 0 ≤ ω_b) (hω_u : 0 ≤ ω_u)
    (𝒩 ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ pinnTotalLoss ω_f ω_b ω_u 𝒩 ℬ D u := by
  rw [pinnTotalLoss_def]
  exact add_nonneg
    (add_nonneg (mul_nonneg hω_f (pinnResidualLoss_nonneg 𝒩 D.fSample u))
      (mul_nonneg hω_b (pinnBoundaryLoss_nonneg ℬ D.bSample u)))
    (mul_nonneg hω_u (pinnDataLoss_nonneg D.uSample u))

/-- The PDE residual loss vanishes if and only if `𝒩 u` matches the forcing sample at all
collocation points. -/
@[simp]
theorem pinnResidualLoss_eq_zero_iff
    (𝒩 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_f : PointwiseSample d N_f) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pinnResidualLoss 𝒩 S_f u = 0 ↔ ∀ i, 𝒩 u (S_f.points i) = S_f.values i :=
  half_sum_sq_eq_zero_iff (fun i ↦ 𝒩 u (S_f.points i)) S_f.values

/-- The boundary loss vanishes if and only if `ℬ u` matches the boundary sample at all boundary
points. -/
@[simp]
theorem pinnBoundaryLoss_eq_zero_iff
    (ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S_b : PointwiseSample d N_b) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pinnBoundaryLoss ℬ S_b u = 0 ↔ ∀ i, ℬ u (S_b.points i) = S_b.values i :=
  half_sum_sq_eq_zero_iff (fun i ↦ ℬ u (S_b.points i)) S_b.values

/-- The data mismatch loss vanishes if and only if `u` interpolates all solution observations. -/
@[simp]
theorem pinnDataLoss_eq_zero_iff (S_u : PointwiseSample d N_u)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pinnDataLoss S_u u = 0 ↔ ∀ i, u (S_u.points i) = S_u.values i :=
  half_sum_sq_eq_zero_iff (fun i ↦ u (S_u.points i)) S_u.values

/-- For strictly positive weights, the total PINN loss vanishes if and only if the residual,
boundary, and data terms all vanish pointwise at every sample point. -/
theorem pinnTotalLoss_eq_zero_iff {ω_f ω_b ω_u : ℝ} (hω_f : 0 < ω_f) (hω_b : 0 < ω_b)
    (hω_u : 0 < ω_u) (𝒩 ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pinnTotalLoss ω_f ω_b ω_u 𝒩 ℬ D u = 0 ↔
      (∀ i, 𝒩 u (D.fSample.points i) = D.fSample.values i) ∧
        (∀ i, ℬ u (D.bSample.points i) = D.bSample.values i) ∧
          (∀ i, u (D.uSample.points i) = D.uSample.values i) := by
  have hf : 0 ≤ ω_f * pinnResidualLoss 𝒩 D.fSample u :=
    mul_nonneg hω_f.le (pinnResidualLoss_nonneg 𝒩 D.fSample u)
  have hb : 0 ≤ ω_b * pinnBoundaryLoss ℬ D.bSample u :=
    mul_nonneg hω_b.le (pinnBoundaryLoss_nonneg ℬ D.bSample u)
  have hu : 0 ≤ ω_u * pinnDataLoss D.uSample u :=
    mul_nonneg hω_u.le (pinnDataLoss_nonneg D.uSample u)
  rw [pinnTotalLoss_def, add_eq_zero_iff_of_nonneg (add_nonneg hf hb) hu,
    add_eq_zero_iff_of_nonneg hf hb, mul_eq_zero, mul_eq_zero, mul_eq_zero,
    or_iff_right hω_f.ne', or_iff_right hω_b.ne', or_iff_right hω_u.ne',
    pinnResidualLoss_eq_zero_iff, pinnBoundaryLoss_eq_zero_iff, pinnDataLoss_eq_zero_iff,
    and_assoc]

/-- An exact PDE solution achieves zero total PINN loss on noise-free observations sampled inside
the domain and along its boundary. -/
theorem pinnTotalLoss_eq_zero_of_isSolution {P : PDEProblem d} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (ω_f ω_b ω_u : ℝ) (D : ObservationSet d N_u N_f N_b) (hu : P.IsSolution u)
    (hf_dom : ∀ i, D.fSample.points i ∈ P.domain)
    (hb_dom : ∀ i, D.bSample.points i ∈ frontier P.domain)
    (hf_val : ∀ i, D.fSample.values i = P.forcing (D.fSample.points i))
    (hb_val : ∀ i, D.bSample.values i = P.bdryVal (D.bSample.points i))
    (hu_val : ∀ i, D.uSample.values i = u (D.uSample.points i)) :
    pinnTotalLoss ω_f ω_b ω_u P.diffOp P.bdryOp D u = 0 := by
  have hres : pinnResidualLoss P.diffOp D.fSample u = 0 :=
    (pinnResidualLoss_eq_zero_iff P.diffOp D.fSample u).mpr fun i ↦ by
      rw [hf_val i, hu.diffOp_eq (hf_dom i)]
  have hbdry : pinnBoundaryLoss P.bdryOp D.bSample u = 0 :=
    (pinnBoundaryLoss_eq_zero_iff P.bdryOp D.bSample u).mpr fun i ↦ by
      rw [hb_val i, hu.bdryOp_eq (hb_dom i)]
  have hdata : pinnDataLoss D.uSample u = 0 :=
    (pinnDataLoss_eq_zero_iff D.uSample u).mpr fun i ↦ (hu_val i).symm
  rw [pinnTotalLoss_def, hres, hbdry, hdata]
  ring

/-- Evaluated at a true solution `u` with exact boundary and solution observations, the total PINN
loss under a misspecified differential operator `𝒩_tilde` reduces entirely to the weighted
residual term. -/
theorem pinnTotalLoss_misspecified_eq_mul_residual {P : PDEProblem d}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (ω_f ω_b ω_u : ℝ)
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (hu : P.IsSolution u)
    (hb_dom : ∀ i, D.bSample.points i ∈ frontier P.domain)
    (hb_val : ∀ i, D.bSample.values i = P.bdryVal (D.bSample.points i))
    (hu_val : ∀ i, D.uSample.values i = u (D.uSample.points i)) :
    pinnTotalLoss ω_f ω_b ω_u 𝒩_tilde P.bdryOp D u =
      ω_f * pinnResidualLoss 𝒩_tilde D.fSample u := by
  have hbdry : pinnBoundaryLoss P.bdryOp D.bSample u = 0 :=
    (pinnBoundaryLoss_eq_zero_iff P.bdryOp D.bSample u).mpr fun i ↦ by
      rw [hb_val i, hu.bdryOp_eq (hb_dom i)]
  have hdata : pinnDataLoss D.uSample u = 0 :=
    (pinnDataLoss_eq_zero_iff D.uSample u).mpr fun i ↦ (hu_val i).symm
  rw [pinnTotalLoss_def, hbdry, hdata]
  ring

/-- For a true solution `u` of `P` with exact observations and positive residual weight `ω_f > 0`,
the misspecified PINN total loss vanishes if and only if `𝒩_tilde u` agrees with the true forcing
at every forcing collocation point. -/
theorem pinnTotalLoss_misspecified_eq_zero_iff {P : PDEProblem d}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {ω_f : ℝ} (ω_b ω_u : ℝ)
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (hω_f : 0 < ω_f) (hu : P.IsSolution u)
    (hb_dom : ∀ i, D.bSample.points i ∈ frontier P.domain)
    (hf_val : ∀ i, D.fSample.values i = P.forcing (D.fSample.points i))
    (hb_val : ∀ i, D.bSample.values i = P.bdryVal (D.bSample.points i))
    (hu_val : ∀ i, D.uSample.values i = u (D.uSample.points i)) :
    pinnTotalLoss ω_f ω_b ω_u 𝒩_tilde P.bdryOp D u = 0 ↔
      ∀ i, 𝒩_tilde u (D.fSample.points i) = P.forcing (D.fSample.points i) := by
  rw [pinnTotalLoss_misspecified_eq_mul_residual ω_f ω_b ω_u 𝒩_tilde D hu hb_dom hb_val hu_val,
    mul_eq_zero, or_iff_right hω_f.ne', pinnResidualLoss_eq_zero_iff]
  simp only [hf_val]

/-- Misspecification inconsistency: if `𝒩_tilde u` disagrees with the true forcing at some
collocation point while `u` solves `P` and observations are exact, then the misspecified PINN
total loss at `u` is strictly positive for any `ω_f > 0`. -/
theorem pinnTotalLoss_pos_of_misspecified {P : PDEProblem d} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {ω_f : ℝ} (ω_b ω_u : ℝ)
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (hω_f : 0 < ω_f) (hu : P.IsSolution u)
    (hb_dom : ∀ i, D.bSample.points i ∈ frontier P.domain)
    (hf_val : ∀ i, D.fSample.values i = P.forcing (D.fSample.points i))
    (hb_val : ∀ i, D.bSample.values i = P.bdryVal (D.bSample.points i))
    (hu_val : ∀ i, D.uSample.values i = u (D.uSample.points i))
    (hmiss : ∃ i, 𝒩_tilde u (D.fSample.points i) ≠ P.forcing (D.fSample.points i)) :
    0 < pinnTotalLoss ω_f ω_b ω_u 𝒩_tilde P.bdryOp D u := by
  have hnonneg : 0 ≤ pinnTotalLoss ω_f ω_b ω_u 𝒩_tilde P.bdryOp D u := by
    rw [pinnTotalLoss_misspecified_eq_mul_residual ω_f ω_b ω_u 𝒩_tilde D hu hb_dom hb_val hu_val]
    exact mul_nonneg hω_f.le (pinnResidualLoss_nonneg 𝒩_tilde D.fSample u)
  have hne : pinnTotalLoss ω_f ω_b ω_u 𝒩_tilde P.bdryOp D u ≠ 0 := by
    intro hzero
    have hall :=
      (pinnTotalLoss_misspecified_eq_zero_iff ω_b ω_u 𝒩_tilde D hω_f hu hb_dom hf_val hb_val
        hu_val).mp hzero
    rcases hmiss with ⟨i, hi⟩
    exact hi (hall i)
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Under operator misspecification at any forcing collocation point, no zero-loss minimizer of the
misspecified PINN objective with `ω_f > 0` and `ω_b, ω_u ≥ 0` can coincide with the true field
`u`. -/
theorem ne_solution_of_pinnTotalLoss_misspecified_eq_zero {P : PDEProblem d}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {ω_f ω_b ω_u : ℝ}
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (hω_f : 0 < ω_f) (hω_b : 0 ≤ ω_b) (hω_u : 0 ≤ ω_u)
    (hf_val : ∀ i, D.fSample.values i = P.forcing (D.fSample.points i))
    (hmiss : ∃ i, 𝒩_tilde u (D.fSample.points i) ≠ P.forcing (D.fSample.points i))
    (hv : pinnTotalLoss ω_f ω_b ω_u 𝒩_tilde P.bdryOp D v = 0) :
    v ≠ u := by
  intro hvu
  subst hvu
  have hres_nonneg : 0 ≤ ω_f * pinnResidualLoss 𝒩_tilde D.fSample v :=
    mul_nonneg hω_f.le (pinnResidualLoss_nonneg 𝒩_tilde D.fSample v)
  have hbdry_nonneg : 0 ≤ ω_b * pinnBoundaryLoss P.bdryOp D.bSample v :=
    mul_nonneg hω_b (pinnBoundaryLoss_nonneg P.bdryOp D.bSample v)
  have hdata_nonneg : 0 ≤ ω_u * pinnDataLoss D.uSample v :=
    mul_nonneg hω_u (pinnDataLoss_nonneg D.uSample v)
  have hres_zero : ω_f * pinnResidualLoss 𝒩_tilde D.fSample v = 0 := by
    rw [pinnTotalLoss_def] at hv
    linarith
  have hres : pinnResidualLoss 𝒩_tilde D.fSample v = 0 :=
    (mul_eq_zero.mp hres_zero).resolve_left hω_f.ne'
  have hall := (pinnResidualLoss_eq_zero_iff 𝒩_tilde D.fSample v).mp hres
  rcases hmiss with ⟨i, hi⟩
  exact hi ((hall i).trans (hf_val i))

end PINNLoss

/-! ### Additive Discrepancy, Operator-Level Correction, and Non-Identifiability -/

section ModelCorrection

variable {d N N_u N_f N_b : ℕ}

/-- Pointwise additive model discrepancy `s(x) = f(x) - 𝒩_tilde[u](x)` associated with a
misspecified differential operator `𝒩_tilde`, forcing term `f`, and field `u`. -/
def modelDiscrepancy (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x - 𝒩_tilde u x

/-- Definitional unfolding of `modelDiscrepancy`. -/
theorem modelDiscrepancy_def
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    modelDiscrepancy 𝒩_tilde f u x = f x - 𝒩_tilde u x :=
  rfl

/-- Operator-level additive correction `(𝒩_tilde + 𝒞)[u](x) = 𝒩_tilde[u](x) + 𝒞[u](x)`. -/
def correctedOperator
    (𝒩_tilde 𝒞 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  𝒩_tilde u x + 𝒞 u x

/-- Definitional unfolding of `correctedOperator`. -/
theorem correctedOperator_def
    (𝒩_tilde 𝒞 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    correctedOperator 𝒩_tilde 𝒞 u x = 𝒩_tilde u x + 𝒞 u x :=
  rfl

/-- Adding the zero correction operator leaves `𝒩_tilde` unchanged. -/
@[simp]
theorem correctedOperator_zero
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    correctedOperator 𝒩_tilde (fun _ _ ↦ 0) u x = 𝒩_tilde u x := by
  rw [correctedOperator_def, add_zero]

/-- Adding the exact model discrepancy to `𝒩_tilde u x` recovers the forcing value `f x`. -/
@[simp]
theorem corrected_forcing_eq_of_modelDiscrepancy
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    𝒩_tilde u x + modelDiscrepancy 𝒩_tilde f u x = f x := by
  rw [modelDiscrepancy_def]
  ring

/-- Evaluating the discrepancy-augmented operator at `(u, x)` recovers `f x`. -/
@[simp]
theorem correctedOperator_modelDiscrepancy
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    correctedOperator 𝒩_tilde (fun _ ↦ modelDiscrepancy 𝒩_tilde f u) u x = f x := by
  rw [correctedOperator_def, corrected_forcing_eq_of_modelDiscrepancy]

/-- A scalar field `u` satisfies the operator-corrected equation `(𝒩_tilde + 𝒞)[u] = f` on `Ω`
if and only if `𝒞 u` equals `modelDiscrepancy 𝒩_tilde f u` at every point of `Ω`. -/
theorem isSolution_corrected_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (𝒩_tilde 𝒞 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∀ x ∈ Ω, correctedOperator 𝒩_tilde 𝒞 u x = f x) ↔
      ∀ x ∈ Ω, 𝒞 u x = modelDiscrepancy 𝒩_tilde f u x := by
  refine forall₂_congr fun x _ ↦ ?_
  rw [correctedOperator_def, modelDiscrepancy_def]
  constructor <;> intro h <;> linarith

/-- Equivalence between solving the operator-corrected PDE problem and matching the pointwise
model discrepancy on `P.domain` together with the boundary condition on `frontier P.domain`. -/
theorem isSolution_withDiffOp_corrected_iff (P : PDEProblem d)
    (𝒩_tilde 𝒞 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    (P.withDiffOp (correctedOperator 𝒩_tilde 𝒞)).IsSolution u ↔
      (∀ x ∈ P.domain, 𝒞 u x = modelDiscrepancy 𝒩_tilde P.forcing u x) ∧
        (∀ x ∈ frontier P.domain, P.bdryOp u x = P.bdryVal x) := by
  rw [PDEProblem.isSolution_iff, PDEProblem.withDiffOp_domain, PDEProblem.withDiffOp_diffOp,
    PDEProblem.withDiffOp_bdryOp, PDEProblem.withDiffOp_forcing, PDEProblem.withDiffOp_bdryVal,
    isSolution_corrected_iff]

/-- Augmenting a misspecified operator `𝒩_tilde` with the exact model discrepancy restores zero
PINN residual loss on noise-free forcing observations. -/
theorem pinnResidualLoss_corrected_eq_zero_of_modelDiscrepancy
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) (S_f : PointwiseSample d N_f)
    (hf_val : ∀ i, S_f.values i = f (S_f.points i)) :
    pinnResidualLoss (correctedOperator 𝒩_tilde (fun _ ↦ modelDiscrepancy 𝒩_tilde f u)) S_f u =
      0 := by
  rw [pinnResidualLoss_eq_zero_iff]
  intro i
  rw [correctedOperator_modelDiscrepancy, hf_val i]

/-- Augmenting a misspecified operator with the exact model discrepancy restores zero total PINN
loss at a true solution `u` on noise-free observations. -/
theorem pinnTotalLoss_corrected_eq_zero_of_modelDiscrepancy {P : PDEProblem d}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (ω_f ω_b ω_u : ℝ)
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (hu : P.IsSolution u)
    (hb_dom : ∀ i, D.bSample.points i ∈ frontier P.domain)
    (hf_val : ∀ i, D.fSample.values i = P.forcing (D.fSample.points i))
    (hb_val : ∀ i, D.bSample.values i = P.bdryVal (D.bSample.points i))
    (hu_val : ∀ i, D.uSample.values i = u (D.uSample.points i)) :
    pinnTotalLoss ω_f ω_b ω_u
      (correctedOperator 𝒩_tilde (fun _ ↦ modelDiscrepancy 𝒩_tilde P.forcing u)) P.bdryOp D u =
      0 := by
  rw [pinnTotalLoss_misspecified_eq_mul_residual ω_f ω_b ω_u _ D hu hb_dom hb_val hu_val,
    pinnResidualLoss_corrected_eq_zero_of_modelDiscrepancy 𝒩_tilde P.forcing u D.fSample hf_val,
    mul_zero]

/-- Nonnegative squared-distance polynomial perturbation vanishing at every sample point of `S`. -/
noncomputable def sampleVanishingPerturbation (S : PointwiseSample d N)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i, ‖x - S.points i‖ ^ 2

/-- Definitional unfolding of `sampleVanishingPerturbation`. -/
theorem sampleVanishingPerturbation_def (S : PointwiseSample d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    sampleVanishingPerturbation S x = ∏ i, ‖x - S.points i‖ ^ 2 :=
  rfl

/-- The perturbation `sampleVanishingPerturbation S` vanishes at every sample point of `S`. -/
@[simp]
theorem sampleVanishingPerturbation_apply_point (S : PointwiseSample d N) (i : Fin N) :
    sampleVanishingPerturbation S (S.points i) = 0 := by
  rw [sampleVanishingPerturbation_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The perturbation `sampleVanishingPerturbation S` is strictly positive outside the sample set. -/
theorem sampleVanishingPerturbation_pos_of_notMem_range (S : PointwiseSample d N)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range S.points) :
    0 < sampleVanishingPerturbation S x := by
  rw [sampleVanishingPerturbation_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hne : x ≠ S.points i := fun h ↦ hx ⟨i, h.symm⟩
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))

/-- The perturbation `sampleVanishingPerturbation S` is continuous on `ℝ^d`. -/
theorem continuous_sampleVanishingPerturbation (S : PointwiseSample d N) :
    Continuous (sampleVanishingPerturbation S) := by
  unfold sampleVanishingPerturbation
  fun_prop

private lemma euclideanSpace_infinite (hd : 0 < d) : Infinite (EuclideanSpace ℝ (Fin d)) := by
  refine Infinite.of_injective (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin d ↦ t)) ?_
  intro t₁ t₂ h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
  exact h0

private lemma exists_notMem_range_sample (hd : 0 < d) (S : PointwiseSample d N) :
    ∃ x₀ : EuclideanSpace ℝ (Fin d), x₀ ∉ Set.range S.points := by
  classical
  have hinf : Infinite (EuclideanSpace ℝ (Fin d)) := euclideanSpace_infinite hd
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (Finset.univ.image S.points)
  refine ⟨x₀, ?_⟩
  rintro ⟨i, rfl⟩
  exact hx₀ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- Non-identifiability of additive discrepancy correction from finite data: for any positive
spatial dimension `d > 0`, finite observation set `D`, and additive correction `s`, there exists a
distinct correction `s' ≠ s` that agrees with `s` on all forcing collocation points and produces
the exact same total PINN loss for every candidate solution `u`. -/
theorem exists_distinct_corrections_same_pinnLoss (hd : 0 < d) (ω_f ω_b ω_u : ℝ)
    (𝒩_tilde ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ s' : EuclideanSpace ℝ (Fin d) → ℝ,
      s' ≠ s ∧
      (∀ i, s' (D.fSample.points i) = s (D.fSample.points i)) ∧
      ∀ u, pinnTotalLoss ω_f ω_b ω_u (correctedOperator 𝒩_tilde (fun _ ↦ s')) ℬ D u =
        pinnTotalLoss ω_f ω_b ω_u (correctedOperator 𝒩_tilde (fun _ ↦ s)) ℬ D u := by
  let s' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ s x + sampleVanishingPerturbation D.fSample x
  obtain ⟨x₀, hx₀⟩ := exists_notMem_range_sample hd D.fSample
  refine ⟨s', ?_, ?_, ?_⟩
  · intro heq
    have hpos := sampleVanishingPerturbation_pos_of_notMem_range D.fSample hx₀
    have hx := congrFun heq x₀
    dsimp [s'] at hx
    linarith
  · intro i
    simp [s']
  · intro u
    have hres :
        pinnResidualLoss (correctedOperator 𝒩_tilde (fun _ ↦ s')) D.fSample u =
          pinnResidualLoss (correctedOperator 𝒩_tilde (fun _ ↦ s)) D.fSample u := by
      rw [pinnResidualLoss_def, pinnResidualLoss_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [correctedOperator_def, s']
    rw [pinnTotalLoss_def, pinnTotalLoss_def, hres]

/-- Non-identifiability of operator-level correction from finite data: for any `d > 0`, finite
observation set `D`, and correction operator `𝒞`, there exists a distinct correction operator
`𝒞' ≠ 𝒞` agreeing with `𝒞` at every forcing collocation point and yielding the exact same total
PINN loss for every candidate solution `u`. -/
theorem exists_distinct_operator_corrections_same_pinnLoss (hd : 0 < d) (ω_f ω_b ω_u : ℝ)
    (𝒩_tilde ℬ 𝒞 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : ObservationSet d N_u N_f N_b) :
    ∃ 𝒞' : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
      𝒞' ≠ 𝒞 ∧
      (∀ u i, 𝒞' u (D.fSample.points i) = 𝒞 u (D.fSample.points i)) ∧
      ∀ u, pinnTotalLoss ω_f ω_b ω_u (correctedOperator 𝒩_tilde 𝒞') ℬ D u =
        pinnTotalLoss ω_f ω_b ω_u (correctedOperator 𝒩_tilde 𝒞) ℬ D u := by
  let 𝒞' : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ 𝒞 u x + sampleVanishingPerturbation D.fSample x
  obtain ⟨x₀, hx₀⟩ := exists_notMem_range_sample hd D.fSample
  refine ⟨𝒞', ?_, ?_, ?_⟩
  · intro heq
    have hpos := sampleVanishingPerturbation_pos_of_notMem_range D.fSample hx₀
    have hx := congrFun (congrFun heq (fun _ ↦ 0)) x₀
    dsimp [𝒞'] at hx
    linarith
  · intro u i
    simp [𝒞']
  · intro u
    have hres :
        pinnResidualLoss (correctedOperator 𝒩_tilde 𝒞') D.fSample u =
          pinnResidualLoss (correctedOperator 𝒩_tilde 𝒞) D.fSample u := by
      rw [pinnResidualLoss_def, pinnResidualLoss_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [correctedOperator_def, 𝒞']
    rw [pinnTotalLoss_def, pinnTotalLoss_def, hres]

end ModelCorrection

/-! ### Operator-Level Correction as a Special Case of Latent-Space Correction -/

section LatentCorrectionSpecialCase

variable {d M : ℕ} {Ω : Type*}

/-- Latent-space corrected forcing mean
`μ_f(x, ω) = 𝒩_tilde[μ_u(·, ω)](x) + S_ψ(z₁)(x, ω)` combining a misspecified differential
operator applied to the decoded solution mean `μ_u` with a latent-conditioned correction `S_ψ`. -/
def latentCorrectedForcing
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ_u : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (S_ψ : (EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin M)) →
      EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (z₁ : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  𝒩_tilde (fun y ↦ μ_u y ω) x + S_ψ z₁ x ω

/-- Definitional unfolding of `latentCorrectedForcing`. -/
theorem latentCorrectedForcing_def
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ_u : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (S_ψ : (EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin M)) →
      EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (z₁ : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    latentCorrectedForcing 𝒩_tilde μ_u S_ψ z₁ x ω =
      𝒩_tilde (fun y ↦ μ_u y ω) x + S_ψ z₁ x ω :=
  rfl

/-- Operator-level correction is a special case of latent-space correction: when the latent
correction `S_ψ z₁ x ω` depends on `z₁` solely through `𝒞 (fun y ↦ μ_u y ω) x`, the latent
corrected forcing mean reduces to `correctedOperator 𝒩_tilde 𝒞 (fun y ↦ μ_u y ω) x`. -/
theorem remark_operator_correction_special_case
    (𝒩_tilde 𝒞 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ_u : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (S_ψ : (EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin M)) →
      EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (z₁ : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω)
    (hS : S_ψ z₁ x ω = 𝒞 (fun y ↦ μ_u y ω) x) :
    latentCorrectedForcing 𝒩_tilde μ_u S_ψ z₁ x ω =
      correctedOperator 𝒩_tilde 𝒞 (fun y ↦ μ_u y ω) x := by
  rw [latentCorrectedForcing_def, correctedOperator_def, hS]

/-- When `S_ψ z₁ x ω` specializes to the operator correction `𝒞 (fun y ↦ μ_u y ω) x`, the
induced conditional Gaussian forcing distribution coincides with the Gaussian law centered at
`correctedOperator 𝒩_tilde 𝒞 (fun y ↦ μ_u y ω) x` with the same variance `σ_f_sq x`. -/
theorem remark_operator_correction_forcing_law_eq
    (𝒩_tilde 𝒞 : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ_u : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (S_ψ : (EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin M)) →
      EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (z₁ : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin M))
    (σ_f_sq : EuclideanSpace ℝ (Fin d) → NNReal)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω)
    (hS : S_ψ z₁ x ω = 𝒞 (fun y ↦ μ_u y ω) x) :
    noisyObservationLaw (fun y ↦ latentCorrectedForcing 𝒩_tilde μ_u S_ψ z₁ y ω) x (σ_f_sq x) =
      noisyObservationLaw (correctedOperator 𝒩_tilde 𝒞 (fun y ↦ μ_u y ω)) x (σ_f_sq x) := by
  rw [noisyObservationLaw_def, noisyObservationLaw_def,
    remark_operator_correction_special_case 𝒩_tilde 𝒞 μ_u S_ψ z₁ x ω hS]

end LatentCorrectionSpecialCase

end Papers.arxiv_2603_24948
