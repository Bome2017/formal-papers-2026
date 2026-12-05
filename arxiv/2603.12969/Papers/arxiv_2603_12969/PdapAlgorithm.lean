module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mattuschka, Jacopo Bonari, Max von
   Danwitz, Alexander Popp, "Rapid Identification of Moving Contaminant Sources Through
   Physics-Based Modelling", arXiv:2603.12969, https://arxiv.org/abs/2603.12969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12969.Calibration
public import Papers.arxiv_2603_12969.SparseObjective
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Primal-Dual-Active-Point (PDAP) Source-Tracking Algorithm, Convergence, and Campus Pipeline

This module formalizes the Primal-Dual-Active-Point (PDAP) algorithm for time-varying contaminant
source identification, its Galerkin and SUPG adjoint dual-field correspondence, active-point
augmentation and negligible-weight pruning, global optimality certificates, strict single-step
descent, finite-iteration termination bounds, and an end-to-end two-dimensional campus
moving-source pipeline witness for `arXiv:2603.12969` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12969.pdapMisfit`, `pdapDualField`, `pdapDualFieldSupg`, `pdapNodalScore`,
  `pdapDualFieldLiteral`, `campusDomain2D_pdapDualFieldLiteral_discrepancy`.
* `Papers.arxiv_2603_12969.pdapArgmax`, `PdapTerminates`, `pdapNextCount`,
  `pdapAugmentCandidates`, `embedAugmentedIntensity`, `pdapKeptIndices`, `pdapPruneCount`,
  `pdapPruneIndex`, `pdapPruneCandidates`, `pdapPruneIntensity`.
* `Papers.arxiv_2603_12969.pdap_termination_suboptimality_bound`,
  `pdap_termination_global_nodal_min_of_tol_zero`, `pdapLipBound`,
  `pdap_strict_descent_of_not_terminates`, `pdap_finite_iteration_bound`, `PdapState`,
  `pdapInitState`, `IsPdapStep`, `IsPdapRun`, `isPdapRun_exists_termination`,
  `isPdapRun_terminated_suboptimality`.
* `Papers.arxiv_2603_12969.exists_campus_moving_source_pipeline_witness`.

## Source correspondence

* Section 2.3, Equation `\label{eq:dual}` and Algorithm 1 (`\label{alg:pdap}`, lines 342--396):
  `pdapMisfit`, `pdapDualField`, `pdapNodalScore`, `pdapDualFieldLiteral`, `pdapArgmax`,
  `PdapTerminates`, `pdapAugmentCandidates`, `pdapPruneIntensity`, `IsPdapStep`, `IsPdapRun`.
* Section 3 (lines 459--472) and Section 6 (lines 557--561):
  `pdap_termination_suboptimality_bound`, `pdap_strict_descent_of_not_terminates`,
  `isPdapRun_exists_termination`, `exists_campus_moving_source_pipeline_witness`.

## Formalization Notes

* In Algorithm 1 (`\label{alg:pdap}`, Section 2.3, lines 366--372 of `arXiv:2603.12969`), Step 2
  writes `-((M S^h(p_0))^T Q_0^h(y_k), ..., (M S^h(p_{n_dof}))^T Q_{N_T}^h(y_k))` coupling node and
  time indices (`n_dof = N_T + 1`, omitting `n`), and Step 3 ranges over `n ∈ {1, ..., N_T}` while
  Step 5 iterates over `n = 0, ..., N_T`. On `campusDomain2D` (`d = 2`, `n_dof = 2`, `N_T = 1`,
  `dt = 1`, `τ = 0`), `pdapDualFieldLiteral` vanishes at `(n = 0, i = 1)` whereas `pdapDualField`
  equals `pdapNodalScore > 0` (`campusDomain2D_pdapDualFieldLiteral_discrepancy`).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_12969

open Matrix MeasureTheory Metric Set
open scoped Gradient InnerProductSpace Laplacian Topology

/-! ### 1. PDAP Steps 1--2: Misfit, Dual Field, Nodal Sensitivity, and Diagonal Separation -/

section PdapMisfitAndDualField

variable {α : Type*} {ndof NT Nobs : ℕ}

/-- Step 1 of PDAP: noise-weighted sensor misfit `y_k = (1 / σ ^ 2) • (pto (m[cand, lam]) - dMeas)`.
-/
def pdapMisfit (σ : ℝ) (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    EuclideanSpace ℝ (Fin Nobs) := misfitVec σ (pto (paramToSourceLM N Svec cand lam)) dMeas
theorem pdapMisfit_def (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    pdapMisfit σ pto dMeas N Svec cand lam =
      misfitVec σ (pto (paramToSourceLM N Svec cand lam)) dMeas := by rfl
@[simp, grind =]
theorem pdapMisfit_apply (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (i : Fin Nobs) : pdapMisfit σ pto dMeas N Svec cand lam i =
      (1 / σ ^ 2) * (pto (paramToSourceTerm N Svec cand lam) i - dMeas i) := by
  rw [pdapMisfit_def, misfitVec_apply, paramToSourceLM_apply]

/-- Step 2 Galerkin dual convolution field `-((M *ᵥ Svec (nodes i)) ⬝ᵥ q n)` at `(n, i)`. -/
def pdapDualField (M : Matrix (Fin ndof) (Fin ndof) ℝ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (q : Fin (NT + 1) → Fin ndof → ℝ) (n : Fin (NT + 1)) (i : Fin ndof) :
    ℝ := -((M *ᵥ Svec (nodes i)) ⬝ᵥ q n)
theorem pdapDualField_def (M : Matrix (Fin ndof) (Fin ndof) ℝ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (q : Fin (NT + 1) → Fin ndof → ℝ) (n : Fin (NT + 1)) (i : Fin ndof) :
    pdapDualField M Svec nodes q n i = -((M *ᵥ Svec (nodes i)) ⬝ᵥ q n) := by rfl
@[simp, grind =]
theorem pdapDualField_apply (M : Matrix (Fin ndof) (Fin ndof) ℝ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (q : Fin (NT + 1) → Fin ndof → ℝ) (n : Fin (NT + 1)) (i : Fin ndof) :
    pdapDualField M Svec nodes q n i = -((M *ᵥ Svec (nodes i)) ⬝ᵥ q n) := by rfl

/-- SUPG-weighted adjoint dual field `-(Svec (nodes i) ⬝ᵥ ((M + τ • V) *ᵥ q n))` at `(n, i)`. -/
def pdapDualFieldSupg (M V : Matrix (Fin ndof) (Fin ndof) ℝ) (τ : ℝ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (q : Fin (NT + 1) → Fin ndof → ℝ) (n : Fin (NT + 1)) (i : Fin ndof) :
    ℝ := -(Svec (nodes i) ⬝ᵥ ((M + τ • V) *ᵥ q n))
theorem pdapDualFieldSupg_def (M V : Matrix (Fin ndof) (Fin ndof) ℝ) (τ : ℝ)
    (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α) (q : Fin (NT + 1) → Fin ndof → ℝ)
    (n : Fin (NT + 1)) (i : Fin ndof) :
    pdapDualFieldSupg M V τ Svec nodes q n i = -(Svec (nodes i) ⬝ᵥ ((M + τ • V) *ᵥ q n)) := by rfl
@[simp, grind =]
theorem pdapDualFieldSupg_apply (M V : Matrix (Fin ndof) (Fin ndof) ℝ) (τ : ℝ)
    (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α) (q : Fin (NT + 1) → Fin ndof → ℝ)
    (n : Fin (NT + 1)) (i : Fin ndof) :
    pdapDualFieldSupg M V τ Svec nodes q n i = -(Svec (nodes i) ⬝ᵥ ((M + τ • V) *ᵥ q n)) := by rfl

/-- For symmetric `M` and `τ = 0`, `pdapDualFieldSupg` reduces identically to `pdapDualField`. -/
theorem pdapDualFieldSupg_zero_tau {M : Matrix (Fin ndof) (Fin ndof) ℝ} (hM : M.IsSymm)
    (V : Matrix (Fin ndof) (Fin ndof) ℝ) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (q : Fin (NT + 1) → Fin ndof → ℝ) (n : Fin (NT + 1)) (i : Fin ndof) :
    pdapDualFieldSupg M V 0 Svec nodes q n i = pdapDualField M Svec nodes q n i := by
  rw [pdapDualFieldSupg_def, pdapDualField_def, zero_smul, add_zero]
  congr 1; rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

/-- Exact nodal directional sensitivity `-⟪pdapMisfit ..., pto (m_full[e_{n,i}])⟫_ℝ` at `(n, i)`. -/
def pdapNodalScore (σ : ℝ) (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (n : Fin (NT + 1)) (i : Fin ndof) : ℝ :=
  -⟪pdapMisfit σ pto dMeas N Svec cand lam,
      pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes) (Pi.single n (Pi.single i 1)))⟫_ℝ
theorem pdapNodalScore_def (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (n : Fin (NT + 1)) (i : Fin ndof) :
    pdapNodalScore σ pto dMeas N Svec nodes cand lam n i =
      -⟪pdapMisfit σ pto dMeas N Svec cand lam,
          pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes)
            (Pi.single n (Pi.single i 1)))⟫_ℝ := by rfl
@[simp, grind =]
theorem pdapNodalScore_apply (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (n : Fin (NT + 1)) (i : Fin ndof) :
    pdapNodalScore σ pto dMeas N Svec nodes cand lam n i =
      -⟪pdapMisfit σ pto dMeas N Svec cand lam, pto (Pi.single n (Svec (nodes i)))⟫_ℝ := by
  rw [pdapNodalScore_def, paramToSourceLM_apply, paramToSourceTerm_single_one]

/-- Whenever `cand n j = nodes i`, `candidateDualScore` matches `pdapNodalScore`. -/
theorem candidateDualScore_eq_pdapNodalScore_of_eq (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) {n : Fin (NT + 1)} {j : Fin (N n)} {i : Fin ndof}
    (hcand : cand n j = nodes i) : candidateDualScore σ pto dMeas N Svec cand lam n j =
      pdapNodalScore σ pto dMeas N Svec nodes cand lam n i := by
  rw [candidateDualScore_def, pdapNodalScore_apply, pdapMisfit_def, misfitVec_def,
    paramToSourceLM_apply (lam := Pi.single n _), paramToSourceTerm_single_one, hcand]

/-- Exact Galerkin (`τ = 0`) adjoint dual-field identity `pdapNodalScore = dt * pdapDualField`. -/
theorem pdapNodalScore_galerkin_eq_dt_mul_pdapDualField
    {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {σ dt κ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ 0))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (dMeas : EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (i : Fin ndof) :
    pdapNodalScore σ (discretePtoLM M V K S dt κ 0 ηProj) dMeas N Svec nodes cand lam n i =
      dt * pdapDualField M Svec nodes (discreteAdjointLM M V K S dt κ 0 ηProj
        (pdapMisfit σ (discretePtoLM M V K S dt κ 0 ηProj) dMeas N Svec cand lam)) n i := by
  rw [pdapNodalScore_apply, pdapDualField_def, real_inner_comm,
    discretePtoLM_inner_single_eq_galerkin hM hK hA, discreteAdjointComponent_apply,
    discreteAdjointLM_apply]; ring

/-- Exact SUPG adjoint dual-field identity `pdapNodalScore = dt * pdapDualFieldSupg` for all `τ`. -/
theorem pdapNodalScore_supg_eq {M V K S : Matrix (Fin ndof) (Fin ndof) ℝ} {σ dt κ τ : ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (hA : IsUnit (forwardStepMatrix M V K S dt κ τ))
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (dMeas : EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (i : Fin ndof) :
    pdapNodalScore σ (discretePtoLM M V K S dt κ τ ηProj) dMeas N Svec nodes cand lam n i =
      dt * pdapDualFieldSupg M V τ Svec nodes (discreteAdjointLM M V K S dt κ τ ηProj
        (pdapMisfit σ (discretePtoLM M V K S dt κ τ ηProj) dMeas N Svec cand lam)) n i := by
  rw [pdapNodalScore_apply, pdapDualFieldSupg_def, real_inner_comm,
    discretePtoLM_inner_single_eq hM hK hA, discreteAdjointComponent_apply,
    discreteAdjointLM_apply]; ring

/-- Terminal-step vanishing `pdapNodalScore ... (Fin.last NT) i = 0` for `discretePtoLM`. -/
theorem pdapNodalScore_discretePtoLM_last (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ) (σ dt κ τ : ℝ)
    (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ) (dMeas : EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (i : Fin ndof) : pdapNodalScore σ (discretePtoLM M V K S dt κ τ ηProj) dMeas N Svec nodes
      cand lam (Fin.last NT) i = 0 := by
  rw [pdapNodalScore_apply, discretePtoLM_single_last, inner_zero_right, neg_zero]

/-- Terminal-step vanishing of `pdapDualField` on any `discreteAdjointLM` trajectory. -/
theorem pdapDualField_discreteAdjointLM_last (M V K S : Matrix (Fin ndof) (Fin ndof) ℝ)
    (dtBar κ τ : ℝ) (ηProj : Fin Nobs → Fin NT → Fin ndof → ℝ)
    (yMisfit : EuclideanSpace ℝ (Fin Nobs)) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (i : Fin ndof) : pdapDualField M Svec nodes (discreteAdjointLM M V K S dtBar κ τ ηProj yMisfit)
      (Fin.last NT) i = 0 := by
  rw [pdapDualField_def, discreteAdjointLM_apply, discreteAdjointTrajectory_last,
    dotProduct_zero, neg_zero]

/-- Literal diagonal Step 2 formula pairing spatial node `m` with adjoint time index `q m`. -/
def pdapDualFieldLiteral (M : Matrix (Fin (NT + 1)) (Fin (NT + 1)) ℝ)
    (Svec : α → Fin (NT + 1) → ℝ) (nodes : Fin (NT + 1) → α)
    (q : Fin (NT + 1) → Fin (NT + 1) → ℝ) (_n m : Fin (NT + 1)) : ℝ :=
  -((M *ᵥ Svec (nodes m)) ⬝ᵥ q m)
theorem pdapDualFieldLiteral_def (M : Matrix (Fin (NT + 1)) (Fin (NT + 1)) ℝ)
    (Svec : α → Fin (NT + 1) → ℝ) (nodes : Fin (NT + 1) → α)
    (q : Fin (NT + 1) → Fin (NT + 1) → ℝ) (n m : Fin (NT + 1)) :
    pdapDualFieldLiteral M Svec nodes q n m = -((M *ᵥ Svec (nodes m)) ⬝ᵥ q m) := by rfl
@[simp, grind =]
theorem pdapDualFieldLiteral_apply (M : Matrix (Fin (NT + 1)) (Fin (NT + 1)) ℝ)
    (Svec : α → Fin (NT + 1) → ℝ) (nodes : Fin (NT + 1) → α)
    (q : Fin (NT + 1) → Fin (NT + 1) → ℝ) (n m : Fin (NT + 1)) :
    pdapDualFieldLiteral M Svec nodes q n m = -((M *ᵥ Svec (nodes m)) ⬝ᵥ q m) := by rfl
/-- Time-step independence of `pdapDualFieldLiteral`. -/
theorem pdapDualFieldLiteral_indep_step (M : Matrix (Fin (NT + 1)) (Fin (NT + 1)) ℝ)
    (Svec : α → Fin (NT + 1) → ℝ) (nodes : Fin (NT + 1) → α)
    (q : Fin (NT + 1) → Fin (NT + 1) → ℝ) (n₁ n₂ : Fin (NT + 1)) :
    pdapDualFieldLiteral M Svec nodes q n₁ = pdapDualFieldLiteral M Svec nodes q n₂ := by
  funext m; rfl

end PdapMisfitAndDualField

private theorem exists_campus_two_node_basis_with_nonzero_proj :
    ∃ φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsNodalLagrangeBasis campusDomain2D ![campusCenter1, campusCenter2] φ ∧
      (massMatrix campusDomain2D φ).PosDef ∧ (stiffnessMatrix campusDomain2D φ).PosSemidef ∧
      (advectionMatrix campusDomain2D unitBoxWind2D φ)ᵀ =
        -advectionMatrix campusDomain2D unitBoxWind2D φ ∧
      IsUnit (forwardStepMatrix (massMatrix campusDomain2D φ)
        (advectionMatrix campusDomain2D unitBoxWind2D φ) (stiffnessMatrix campusDomain2D φ)
        (supgMatrix campusDomain2D (calibrationKappa 3) unitBoxWind2D φ)
        1 (calibrationKappa 3) 0) ∧
      (∀ xs, ansatzSourceDiscrete campusDomain2D φ campusSourceRadius campusSourceThreshold xs ≠
        0) ∧
      (∀ (NT : ℕ) (m : Fin (NT + 2) → Fin 2 → ℝ),
        (∀ i : Fin 2, discreteForwardTrajectory (massMatrix campusDomain2D φ)
          (advectionMatrix campusDomain2D unitBoxWind2D φ) (stiffnessMatrix campusDomain2D φ)
          (supgMatrix campusDomain2D (calibrationKappa 3) unitBoxWind2D φ)
          1 (calibrationKappa 3) 0 m 1 ⬝ᵥ
          (massMatrix campusDomain2D φ *ᵥ Pi.single i 1) = 0) → m 0 = 0) := by
  let nodes : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![campusCenter1, campusCenter2]
  let κ : ℝ := calibrationKappa 3
  have hcamp := campusDomain2D_literal_collapse_and_repaired_sep
  obtain ⟨η, hη⟩ := exists_isSensorBump (EuclideanSpace ℝ (Fin 2)) (σ := 1 / 2)
    (by norm_num) (by norm_num)
  rcases isSensorBump_iff.mp hη with ⟨hη_smooth, -, hη_one, hη_tsupp, hη_Icc⟩
  let δ : ℝ := 10
  have hδ_pos : 0 < δ := by norm_num [δ]
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ η (δ⁻¹ • (x - nodes i))
  have hφ_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i) := fun i ↦
    hη_smooth.comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)
  have hφ_zero_out : ∀ i x, x ∉ Metric.ball (nodes i) δ → φ i x = 0 := fun i x hx ↦ by
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hx
    have hnot : δ⁻¹ • (x - nodes i) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, not_lt, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le), ← div_eq_inv_mul, one_le_div hδ_pos]
      exact hx
    change η (δ⁻¹ • (x - nodes i)) = 0
    exact image_eq_zero_of_notMem_tsupport fun hts ↦ hnot (hη_tsupp hts)
  have hφ_supp : ∀ i, Function.support (φ i) ⊆ Metric.closedBall (nodes i) δ := fun i x hx ↦ by
    apply Metric.ball_subset_closedBall; by_contra hnot; exact hx (hφ_zero_out i x hnot)
  have hφ_csupp : ∀ i, HasCompactSupport (φ i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact
      (ProperSpace.isCompact_closedBall (nodes i) δ) (hφ_supp i)
  have hsqrt900 : Real.sqrt 900 = 30 := by
    rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnode_norm : ∀ i : Fin 2, ‖nodes i‖ ≤ 30 := fun i ↦ by
    fin_cases i <;> [change ‖campusCenter1‖ ≤ 30; change ‖campusCenter2‖ ≤ 30]
    · rw [campusCenter1_val, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    · rw [campusCenter2_val, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [hsqrt900]
  have hball_sub : ∀ i : Fin 2, Metric.closedBall (nodes i) δ ⊆ campusDomain2D := fun i x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx; rw [mem_campusDomain2D_iff]
    linarith [norm_le_insert' x (nodes i), hnode_norm i]
  have hφ_tsupp : ∀ i, tsupport (φ i) ⊆ campusDomain2D := fun i ↦
    (closure_minimal (hφ_supp i) Metric.isClosed_closedBall).trans (hball_sub i)
  have hdist01 : dist (nodes 0) (nodes 1) = 30 := by
    change ‖campusCenter1 - campusCenter2‖ = 30
    rw [campusCenter1_val, campusCenter2_val, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change √(‖(0 : ℝ) - 30‖ ^ 2 + ‖(0 : ℝ) - 0‖ ^ 2) = 30; norm_num [hsqrt900]
  have hφ_lp : ∀ i, MemLp (φ i) 2 (volume.restrict campusDomain2D) :=
    fun i ↦ ((hφ_smooth i).continuous.memLp_of_hasCompactSupport (hφ_csupp i)).restrict _
  have hbasis : IsNodalLagrangeBasis campusDomain2D nodes φ := by
    rw [isNodalLagrangeBasis_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ (hφ_smooth i).continuous.continuousOn, hφ_lp, fun i j ↦ ?_⟩
    · fin_cases i <;> [exact hcamp.2.2.1; exact hcamp.2.2.2.1]
    · split_ifs with hij
      · subst hij; change η (δ⁻¹ • (nodes i - nodes i)) = 1
        rw [sub_self, smul_zero]; exact hη_one 0 (Metric.mem_ball_self (by norm_num))
      · refine hφ_zero_out i (nodes j) ?_; rw [Metric.mem_ball, not_lt]
        fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
        · change δ ≤ dist (nodes 1) (nodes 0); rw [dist_comm, hdist01]; norm_num [δ]
        · change δ ≤ dist (nodes 0) (nodes 1); rw [hdist01]; norm_num [δ]
  have hM : (massMatrix campusDomain2D φ).PosDef := massMatrix_posDef hcamp.1 hbasis
  have hφ_c1 : ∀ i, ContDiff ℝ 1 (φ i) := fun i ↦ (hφ_smooth i).of_le (by simp)
  have hgrad : ∀ i, MemLp (fun x ↦ ∇ (φ i) x) 2 (volume.restrict campusDomain2D) :=
    fun i ↦ ((hφ_csupp i).memLp_gradient (hφ_c1 i)).restrict campusDomain2D
  have hwind := contDiff_and_isDivergenceFree_unitBoxWind2D
  have hV_skew : (advectionMatrix campusDomain2D unitBoxWind2D φ)ᵀ =
      -advectionMatrix campusDomain2D unitBoxWind2D φ :=
    advectionMatrix_transpose_eq_neg (hwind.1.of_le (by simp)) hwind.2 hφ_c1 hφ_csupp hφ_tsupp
  have hA : IsUnit (forwardStepMatrix (massMatrix campusDomain2D φ)
      (advectionMatrix campusDomain2D unitBoxWind2D φ) (stiffnessMatrix campusDomain2D φ)
      (supgMatrix campusDomain2D κ unitBoxWind2D φ) 1 κ 0) :=
    isUnit_fem_forwardStepMatrix_zero_tau hcamp.1 hbasis hgrad
      (isAccretiveMatrix_of_skewSymm hV_skew) zero_le_one
      (by rw [show κ = calibrationKappa 3 from rfl, calibrationKappa_three]; norm_num)
  refine ⟨φ, hbasis, hM, stiffnessMatrix_posSemidef hgrad, hV_skew, hA, fun xs hzero ↦ ?_,
    fun NT m hdot ↦ ?_⟩
  · let g := ansatzSource xs campusSourceRadius campusSourceThreshold
    have hprod_int : IntegrableOn (fun x ↦ φ 0 x * g x) campusDomain2D volume :=
      (hφ_lp 0).integrable_mul (memLp_ansatzSource xs _ _ hcamp.2.1)
    have hB5_sub : Metric.ball (nodes 0) 5 ⊆ campusDomain2D :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
        (by norm_num [δ]))).trans (hball_sub 0)
    obtain ⟨x₀, -, hx₀_min⟩ := (ProperSpace.isCompact_closedBall (nodes 0) 5).exists_isMinOn
      (Metric.nonempty_closedBall.mpr (by norm_num))
      (continuous_ansatzSource xs campusSourceRadius campusSourceThreshold).continuousOn
    have hle_B5 : (∫ _ in Metric.ball (nodes 0) 5, g x₀) ≤
        ∫ x in Metric.ball (nodes 0) 5, φ 0 x * g x := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hprod_int.mono_set hB5_sub) Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
      have hφ1 : φ 0 x = 1 := by
        apply hη_one; rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le), ← div_eq_inv_mul, div_lt_iff₀ hδ_pos]
        rw [Metric.mem_ball, dist_eq_norm] at hx; dsimp [δ]; linarith
      rw [hφ1, one_mul]; exact hx₀_min (Metric.ball_subset_closedBall hx)
    have hle_dom : (∫ x in Metric.ball (nodes 0) 5, φ 0 x * g x) ≤
        ∫ x in campusDomain2D, φ 0 x * g x :=
      setIntegral_mono_set hprod_int (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (hη_Icc _).1 (ansatzSource_nonneg _ _ _ x))
        (Filter.Eventually.of_forall hB5_sub)
    have hpos : 0 < l2ProjRhs campusDomain2D φ g 0 := by
      rw [l2ProjRhs_apply]
      have hpos0 : 0 < ∫ _ in Metric.ball (nodes 0) 5, g x₀ := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume (nodes 0)
          (by norm_num)).ne' measure_ball_lt_top.ne) (ansatzSource_pos xs _ _ x₀)
      exact hpos0.trans_le (hle_B5.trans hle_dom)
    have hMmul := massMatrix_mulVec_ansatzSourceDiscrete hcamp.1 hbasis
      campusSourceRadius campusSourceThreshold xs
    rw [hzero, mulVec_zero] at hMmul
    have h0 : 0 = l2ProjRhs campusDomain2D φ g 0 := congrFun hMmul 0
    linarith
  · have hMu1 : massMatrix campusDomain2D φ *ᵥ discreteForwardTrajectory
        (massMatrix campusDomain2D φ) (advectionMatrix campusDomain2D unitBoxWind2D φ)
        (stiffnessMatrix campusDomain2D φ) (supgMatrix campusDomain2D κ unitBoxWind2D φ)
        1 κ 0 m 1 = 0 := by
      ext i; have hi := hdot i
      rwa [dotProduct_mulVec, ← mulVec_transpose, (massMatrix_isSymm _ _).eq,
        dotProduct_single, mul_one] at hi
    have hu1_zero := hM.mulVec_injective (hMu1.trans (mulVec_zero _).symm)
    rcases isDiscreteForwardSolution_iff.mp
      (isDiscreteForwardSolution_discreteForwardTrajectory (NT := NT + 1) hA m) with ⟨hu0, hstep⟩
    have h0 := hstep 0
    rw [show (0 : Fin (NT + 1)).castSucc = (0 : Fin (NT + 2)) from rfl,
      show (0 : Fin (NT + 1)).succ = (1 : Fin (NT + 2)) from rfl, hu0, zero_add, one_smul,
      supgTestMass_zero_tau, hu1_zero, mulVec_zero] at h0
    exact hM.mulVec_injective (h0.symm.trans (mulVec_zero _).symm)

/-- Two-dimensional campus separation witness for the literal Step 2 diagonal formula and Step 3
time-index omission on `campusDomain2D = B(0, 100)` (`d = 2`, `ndof = 2`, `NT = 1`, `dt = 1`,
`κ = calibrationKappa 3`, `τ = 0`): `pdapDualFieldLiteral` is independent of `n` and vanishes at
`(n = 0, i = 1)` because `q (Fin.last 1) = 0`, whereas `pdapDualField` equals
`pdapNodalScore ... 0 1 > 0` at `(n = 0, i = 1)` and vanishes across `n = Fin.last 1`. -/
theorem campusDomain2D_pdapDualFieldLiteral_discrepancy :
    let dt : ℝ := 1
    let κ : ℝ := calibrationKappa 3
    let σ : ℝ := 1
    let nodes : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![campusCenter1, campusCenter2]
    let ηProj : Fin 2 → Fin 1 → Fin 2 → ℝ := fun i _ ↦ Pi.single i 1
    let N0 : Fin 2 → ℕ := 0
    let cand0 : ∀ n : Fin 2, Fin (N0 n) → EuclideanSpace ℝ (Fin 2) := fun _ j ↦ Fin.elim0 j
    let lam0 : ∀ n : Fin 2, Fin (N0 n) → ℝ := 0
    ∃ (φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (dMeas : EuclideanSpace ℝ (Fin 2)),
      IsNodalLagrangeBasis campusDomain2D nodes φ ∧
      let M := massMatrix campusDomain2D φ
      let V := advectionMatrix campusDomain2D unitBoxWind2D φ
      let K := stiffnessMatrix campusDomain2D φ
      let S := supgMatrix campusDomain2D κ unitBoxWind2D φ
      let Svec := ansatzSourceDiscrete campusDomain2D φ campusSourceRadius campusSourceThreshold
      let pto := discretePtoLM M V K S dt κ 0 ηProj
      let yMisfit := pdapMisfit σ pto dMeas N0 Svec cand0 lam0
      let q := discreteAdjointLM M V K S dt κ 0 ηProj yMisfit
      M.PosDef ∧ K.PosSemidef ∧ Vᵀ = -V ∧
      pdapDualFieldLiteral M Svec nodes q 0 = pdapDualFieldLiteral M Svec nodes q 1 ∧
      pdapDualFieldLiteral M Svec nodes q 0 1 = 0 ∧
      pdapDualField M Svec nodes q 0 1 = pdapNodalScore σ pto dMeas N0 Svec nodes cand0 lam0 0 1 ∧
      0 < pdapDualField M Svec nodes q 0 1 ∧
      ∀ i : Fin 2, pdapDualField M Svec nodes q (Fin.last 1) i = 0 := by
  intro dt κ σ nodes ηProj N0 cand0 lam0
  obtain ⟨φ, hbasis, hM, hK, hV_skew, hA, hSvec_ne, hstep0_zero⟩ :=
    exists_campus_two_node_basis_with_nonzero_proj
  let Svec := ansatzSourceDiscrete campusDomain2D φ campusSourceRadius campusSourceThreshold
  let pto := discretePtoLM (massMatrix campusDomain2D φ)
    (advectionMatrix campusDomain2D unitBoxWind2D φ) (stiffnessMatrix campusDomain2D φ)
    (supgMatrix campusDomain2D κ unitBoxWind2D φ) dt κ 0 ηProj
  let dMeas : EuclideanSpace ℝ (Fin 2) := pto (Pi.single (0 : Fin 2) (Svec (nodes 1)))
  have hdMeas_ne : dMeas ≠ 0 := fun hzero ↦ by
    have hm0 := hstep0_zero 0 (Pi.single (0 : Fin 2) (Svec (nodes 1))) fun i ↦ by
      have hi : dMeas i = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hzero
      change (pto (Pi.single (0 : Fin 2) (Svec (nodes 1)))) i = 0 at hi
      rwa [discretePtoLM_apply, Fin.sum_univ_one] at hi
    rw [Pi.single_eq_same] at hm0; exact hSvec_ne (nodes 1) hm0
  have hm0_zero : paramToSourceLM N0 Svec cand0 lam0 = 0 := by ext n i; simp [N0]
  have hy_eq : pdapMisfit σ pto dMeas N0 Svec cand0 lam0 = -dMeas := by
    rw [pdapMisfit_def, misfitVec_def, hm0_zero, map_zero, zero_sub]; simp [σ]
  have hscore_eq : pdapNodalScore σ pto dMeas N0 Svec nodes cand0 lam0 0 1 = ‖dMeas‖ ^ 2 := by
    rw [pdapNodalScore_apply, hy_eq, inner_neg_left, neg_neg, real_inner_self_eq_norm_sq]
  let q := discreteAdjointLM (massMatrix campusDomain2D φ)
    (advectionMatrix campusDomain2D unitBoxWind2D φ) (stiffnessMatrix campusDomain2D φ)
    (supgMatrix campusDomain2D κ unitBoxWind2D φ) dt κ 0 ηProj
    (pdapMisfit σ pto dMeas N0 Svec cand0 lam0)
  have hdual_eq : pdapDualField (massMatrix campusDomain2D φ) Svec nodes q 0 1 =
      pdapNodalScore σ pto dMeas N0 Svec nodes cand0 lam0 0 1 := by
    dsimp [q]; rw [pdapNodalScore_galerkin_eq_dt_mul_pdapDualField (massMatrix_isSymm _ _)
      (stiffnessMatrix_isSymm _ _) hA, show dt = 1 from rfl, one_mul]
  refine ⟨φ, dMeas, hbasis, hM, hK, hV_skew,
    pdapDualFieldLiteral_indep_step _ Svec nodes q 0 1, ?_, hdual_eq, ?_, fun i ↦ ?_⟩
  · rw [pdapDualFieldLiteral_apply]; dsimp [q]; rw [show (1 : Fin 2) = Fin.last 1 from rfl,
      discreteAdjointLM_apply, discreteAdjointTrajectory_last, dotProduct_zero, neg_zero]
  · rw [hdual_eq, hscore_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hdMeas_ne)
  · rw [pdapDualField_apply, discreteAdjointLM_apply, discreteAdjointTrajectory_last,
      dotProduct_zero, neg_zero]

/-! ### 2. PDAP Steps 3--8: Spatial Argmax, Termination, Candidate Augmentation, and Pruning -/

section PdapSteps

variable {α : Type*} {ndof NT Nobs : ℕ}

private theorem paramToSourceLM_eq_sum (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    paramToSourceLM N Svec cand lam =
      ∑ n : Fin (NT + 1), ∑ j : Fin (N n), lam n j • Pi.single n (Svec (cand n j)) := by
  ext n i
  simp only [paramToSourceLM_apply, paramToSourceTerm_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single n]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp
  · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hk.symm]
  · intro hn; exact (hn (Finset.mem_univ n)).elim

/-- Step 3 of PDAP: spatial node index maximizing `i ↦ φDual n i` at time step `n`. -/
def pdapArgmax [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ) (n : Fin (NT + 1)) : Fin ndof :=
  Classical.choose (Finset.exists_max_image Finset.univ (φDual n) Finset.univ_nonempty)
theorem pdapArgmax_def [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ) (n : Fin (NT + 1)) :
    pdapArgmax φDual n =
      Classical.choose (Finset.exists_max_image Finset.univ (φDual n) Finset.univ_nonempty) := by
  rfl

/-- Optimality `φDual n i ≤ φDual n (pdapArgmax φDual n)` for every spatial node `i`. -/
theorem le_pdapArgmax [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ)
    (n : Fin (NT + 1)) (i : Fin ndof) : φDual n i ≤ φDual n (pdapArgmax φDual n) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (φDual n) Finset.univ_nonempty)).2 i (Finset.mem_univ i)
theorem pdapArgmax_le_iff [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ)
    (n : Fin (NT + 1)) (c : ℝ) : φDual n (pdapArgmax φDual n) ≤ c ↔ ∀ i : Fin ndof, φDual n i ≤ c :=
  ⟨fun h i ↦ (le_pdapArgmax φDual n i).trans h, fun h ↦ h (pdapArgmax φDual n)⟩

/-- Step 5 termination predicate: no space-time nodal dual value strictly exceeds `αReg + tol`. -/
def PdapTerminates (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ) : Prop :=
  ∀ n : Fin (NT + 1), ∀ i : Fin ndof, φDual n i ≤ αReg + tol
theorem pdapTerminates_def (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ) :
    PdapTerminates φDual αReg tol =
      ∀ n : Fin (NT + 1), ∀ i : Fin ndof, φDual n i ≤ αReg + tol := by rfl
@[simp, grind =]
theorem pdapTerminates_iff {φDual : Fin (NT + 1) → Fin ndof → ℝ} {αReg tol : ℝ} :
    PdapTerminates φDual αReg tol ↔
      ∀ n : Fin (NT + 1), ∀ i : Fin ndof, φDual n i ≤ αReg + tol := by rfl

/-- `PdapTerminates` holds iff `φDual n (pdapArgmax φDual n) ≤ αReg + tol` for all `n`. -/
theorem pdapTerminates_iff_forall_pdapArgmax [NeZero ndof]
    (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ) : PdapTerminates φDual αReg tol ↔
      ∀ n : Fin (NT + 1), φDual n (pdapArgmax φDual n) ≤ αReg + tol := by
  simp_rw [pdapTerminates_iff, pdapArgmax_le_iff]

/-- `¬ PdapTerminates` holds iff some `n` satisfies `αReg + tol < φDual n (pdapArgmax φDual n)`. -/
theorem not_pdapTerminates_iff_exists_pdapArgmax [NeZero ndof]
    (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ) : ¬ PdapTerminates φDual αReg tol ↔
      ∃ n : Fin (NT + 1), αReg + tol < φDual n (pdapArgmax φDual n) := by
  rw [pdapTerminates_iff_forall_pdapArgmax]; push Not; rfl

/-- Updated per-step candidate count after Step 5 active-point insertion. -/
def pdapNextCount [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ)
    (N : Fin (NT + 1) → ℕ) (n : Fin (NT + 1)) : ℕ :=
  if αReg + tol < φDual n (pdapArgmax φDual n) then N n + 1 else N n
theorem pdapNextCount_def [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ)
    (N : Fin (NT + 1) → ℕ) (n : Fin (NT + 1)) : pdapNextCount φDual αReg tol N n =
      if αReg + tol < φDual n (pdapArgmax φDual n) then N n + 1 else N n := by rfl
@[simp, grind =]
theorem pdapNextCount_apply [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ)
    (N : Fin (NT + 1) → ℕ) (n : Fin (NT + 1)) : pdapNextCount φDual αReg tol N n =
      if αReg + tol < φDual n (pdapArgmax φDual n) then N n + 1 else N n := by rfl
theorem le_pdapNextCount [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ)
    (N : Fin (NT + 1) → ℕ) (n : Fin (NT + 1)) : N n ≤ pdapNextCount φDual αReg tol N n := by
  rw [pdapNextCount_def]; split_ifs <;> omega

/-- Step 4--5 augmented candidate tuple appending `nodes (pdapArgmax φDual n)` when active. -/
def pdapAugmentCandidates [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ)
    (nodes : Fin ndof → α) (N : Fin (NT + 1) → ℕ) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (n : Fin (NT + 1)) (j : Fin (pdapNextCount φDual αReg tol N n)) : α :=
  if h : j.1 < N n then cand n ⟨j.1, h⟩ else nodes (pdapArgmax φDual n)
theorem pdapAugmentCandidates_def [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ)
    (αReg tol : ℝ) (nodes : Fin ndof → α) (N : Fin (NT + 1) → ℕ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (n : Fin (NT + 1)) (j : Fin (pdapNextCount φDual αReg tol N n)) :
    pdapAugmentCandidates φDual αReg tol nodes N cand n j =
      if h : j.1 < N n then cand n ⟨j.1, h⟩ else nodes (pdapArgmax φDual n) := by rfl

/-- Zero-padded intensity embedding from `N` into `pdapNextCount φDual αReg tol N`. -/
def embedAugmentedIntensity [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ) (αReg tol : ℝ)
    (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (j : Fin (pdapNextCount φDual αReg tol N n)) : ℝ :=
  if h : j.1 < N n then lam n ⟨j.1, h⟩ else 0
theorem embedAugmentedIntensity_def [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ)
    (αReg tol : ℝ) (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (n : Fin (NT + 1)) (j : Fin (pdapNextCount φDual αReg tol N n)) :
    embedAugmentedIntensity φDual αReg tol N lam n j =
      if h : j.1 < N n then lam n ⟨j.1, h⟩ else 0 := by rfl

/-- Zero-padded intensity embedding preserves membership in `nonnegIntensityCone`. -/
theorem embedAugmentedIntensity_mem_nonneg [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ)
    (αReg tol : ℝ) (N : Fin (NT + 1) → ℕ) {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ}
    (hlam : lam ∈ nonnegIntensityCone N) : embedAugmentedIntensity φDual αReg tol N lam ∈
      nonnegIntensityCone (pdapNextCount φDual αReg tol N) := by
  rw [mem_nonnegIntensityCone_iff]; intro n j; rw [embedAugmentedIntensity_def]
  split_ifs with h <;> [exact mem_nonnegIntensityCone_iff.mp hlam n ⟨j.1, h⟩; exact le_rfl]

private theorem sum_fin_augment [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ)
    (αReg tol : ℝ) (N : Fin (NT + 1) → ℕ) (n : Fin (NT + 1))
    (f : Fin (pdapNextCount φDual αReg tol N n) → ℝ) (g : Fin (N n) → ℝ)
    (hlt : ∀ (j : Fin (pdapNextCount φDual αReg tol N n)) (h : j.1 < N n), f j = g ⟨j.1, h⟩)
    (hge : ∀ (j : Fin (pdapNextCount φDual αReg tol N n)), ¬ j.1 < N n → f j = 0) :
    (∑ j, f j) = ∑ j, g j := by
  have hk : pdapNextCount φDual αReg tol N n = N n ∨
      pdapNextCount φDual αReg tol N n = N n + 1 := by
    rw [pdapNextCount_def]; split_ifs <;> [right; left] <;> rfl
  rcases hk with heq | heq
  · revert f hlt hge; rw [heq]; intro f hlt _; exact Finset.sum_congr rfl fun j _ ↦ hlt j j.isLt
  · revert f hlt hge; rw [heq]; intro f hlt hge
    rw [Fin.sum_univ_castSucc, hge (Fin.last _) (by simp), add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa [Fin.val_castSucc] using hlt j.castSucc (by simp [Fin.val_castSucc])
/-- Exact invariance of `paramToSourceTerm` under Step 5 augmentation with zero-padded weights. -/
theorem paramToSourceTerm_augment_embed_eq [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ)
    (αReg tol : ℝ) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α) (N : Fin (NT + 1) → ℕ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    paramToSourceTerm (pdapNextCount φDual αReg tol N) Svec
        (pdapAugmentCandidates φDual αReg tol nodes N cand)
        (embedAugmentedIntensity φDual αReg tol N lam) = paramToSourceTerm N Svec cand lam := by
  ext n i; rw [paramToSourceTerm_apply, paramToSourceTerm_apply]
  refine sum_fin_augment φDual αReg tol N n _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [embedAugmentedIntensity_def, pdapAugmentCandidates_def]; split_ifs; rfl
  · rw [embedAugmentedIntensity_def]; split_ifs; exact zero_mul _
/-- Exact invariance of `totalL1Penalty` under zero-padded Step 5 intensity embedding. -/
theorem totalL1Penalty_augment_embed_eq [NeZero ndof] (φDual : Fin (NT + 1) → Fin ndof → ℝ)
    (αReg tol : ℝ) (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    totalL1Penalty (pdapNextCount φDual αReg tol N)
        (embedAugmentedIntensity φDual αReg tol N lam) = totalL1Penalty N lam := by
  rw [totalL1Penalty_apply, totalL1Penalty_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  refine sum_fin_augment φDual αReg tol N n _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [embedAugmentedIntensity_def]; split_ifs; rfl
  · rw [embedAugmentedIntensity_def]; split_ifs; exact abs_zero

/-- Exact invariance of `finiteSubproblemObj` under Step 5 augmentation with zero-padded weights. -/
theorem finiteSubproblemObj_augment_embed_eq [NeZero ndof] (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (φDual : Fin (NT + 1) → Fin ndof → ℝ) (tol : ℝ)
    (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α) (N : Fin (NT + 1) → ℕ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) :
    finiteSubproblemObj σ αReg pto dMeas (pdapNextCount φDual αReg tol N) Svec
        (pdapAugmentCandidates φDual αReg tol nodes N cand)
        (embedAugmentedIntensity φDual αReg tol N lam) =
      finiteSubproblemObj σ αReg pto dMeas N Svec cand lam := by
  rw [finiteSubproblemObj_def, finiteSubproblemObj_def, paramToSourceLM_apply,
    paramToSourceLM_apply, paramToSourceTerm_augment_embed_eq, totalL1Penalty_augment_embed_eq]

/-- Step 8 retained index set at step `n`: candidate indices with intensity `> τPrune`. -/
def pdapKeptIndices (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) : Finset (Fin (N n)) :=
  Finset.univ.filter fun j ↦ τPrune < lam n j
theorem pdapKeptIndices_def (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) :
    pdapKeptIndices N lam τPrune n = Finset.univ.filter fun j ↦ τPrune < lam n j := by rfl
@[simp, grind =]
theorem mem_pdapKeptIndices_iff {N : Fin (NT + 1) → ℕ}
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} {τPrune : ℝ} {n : Fin (NT + 1)} {j : Fin (N n)} :
    j ∈ pdapKeptIndices N lam τPrune n ↔ τPrune < lam n j := by simp [pdapKeptIndices_def]

/-- Step 8 pruned candidate count `(pdapKeptIndices N lam τPrune n).card` at time step `n`. -/
def pdapPruneCount (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) : ℕ := (pdapKeptIndices N lam τPrune n).card
theorem pdapPruneCount_def (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) :
    pdapPruneCount N lam τPrune n = (pdapKeptIndices N lam τPrune n).card := by rfl
theorem pdapPruneCount_le (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) : pdapPruneCount N lam τPrune n ≤ N n := by
  rw [pdapPruneCount_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (N n))

/-- Order-preserving index embedding of pruned indices into `Fin (N n)`. -/
def pdapPruneIndex (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) : Fin (pdapPruneCount N lam τPrune n) ↪o Fin (N n) :=
  (pdapKeptIndices N lam τPrune n).orderEmbOfFin (pdapPruneCount_def N lam τPrune n).symm
theorem pdapPruneIndex_def (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) : pdapPruneIndex N lam τPrune n =
      (pdapKeptIndices N lam τPrune n).orderEmbOfFin (pdapPruneCount_def N lam τPrune n).symm := by
  rfl
private theorem pdapPruneIndex_mem (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) (k : Fin (pdapPruneCount N lam τPrune n)) :
    pdapPruneIndex N lam τPrune n k ∈ pdapKeptIndices N lam τPrune n :=
  Finset.orderEmbOfFin_mem _ (pdapPruneCount_def N lam τPrune n).symm k

/-- Step 8 pruned candidate locations retaining only candidates with intensity `> τPrune`. -/
def pdapPruneCandidates (N : Fin (NT + 1) → ℕ) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (τPrune : ℝ)
    (n : Fin (NT + 1)) (k : Fin (pdapPruneCount N lam τPrune n)) : α :=
  cand n (pdapPruneIndex N lam τPrune n k)
theorem pdapPruneCandidates_def (N : Fin (NT + 1) → ℕ) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (τPrune : ℝ)
    (n : Fin (NT + 1)) (k : Fin (pdapPruneCount N lam τPrune n)) :
    pdapPruneCandidates N cand lam τPrune n k = cand n (pdapPruneIndex N lam τPrune n k) := by rfl
@[simp, grind =]
theorem pdapPruneCandidates_apply (N : Fin (NT + 1) → ℕ) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (τPrune : ℝ)
    (n : Fin (NT + 1)) (k : Fin (pdapPruneCount N lam τPrune n)) :
    pdapPruneCandidates N cand lam τPrune n k = cand n (pdapPruneIndex N lam τPrune n k) := by rfl

/-- Step 8 pruned source intensities retaining only entries strictly exceeding `τPrune`. -/
def pdapPruneIntensity (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) (k : Fin (pdapPruneCount N lam τPrune n)) : ℝ :=
  lam n (pdapPruneIndex N lam τPrune n k)
theorem pdapPruneIntensity_def (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) (k : Fin (pdapPruneCount N lam τPrune n)) :
    pdapPruneIntensity N lam τPrune n k = lam n (pdapPruneIndex N lam τPrune n k) := by rfl
@[simp, grind =]
theorem pdapPruneIntensity_apply (N : Fin (NT + 1) → ℕ) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) (n : Fin (NT + 1)) (k : Fin (pdapPruneCount N lam τPrune n)) :
    pdapPruneIntensity N lam τPrune n k = lam n (pdapPruneIndex N lam τPrune n k) := by rfl

theorem pdapPruneIntensity_pos {N : Fin (NT + 1) → ℕ}
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} {τPrune : ℝ} (hτ : 0 ≤ τPrune)
    (n : Fin (NT + 1)) (k : Fin (pdapPruneCount N lam τPrune n)) :
    0 < pdapPruneIntensity N lam τPrune n k := by
  rw [pdapPruneIntensity_def]
  exact hτ.trans_lt (mem_pdapKeptIndices_iff.mp (pdapPruneIndex_mem N lam τPrune n k))

theorem pdapPruneIntensity_mem_nonneg {N : Fin (NT + 1) → ℕ}
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} {τPrune : ℝ} (hτ : 0 ≤ τPrune) :
    pdapPruneIntensity N lam τPrune ∈ nonnegIntensityCone (pdapPruneCount N lam τPrune) :=
  mem_nonnegIntensityCone_iff.mpr fun n k ↦ (pdapPruneIntensity_pos hτ n k).le

private theorem sum_pdapPruneIndex_eq (N : Fin (NT + 1) → ℕ)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (τPrune : ℝ) (n : Fin (NT + 1))
    (g : Fin (N n) → ℝ) :
    (∑ k : Fin (pdapPruneCount N lam τPrune n), g (pdapPruneIndex N lam τPrune n k)) =
      ∑ j ∈ pdapKeptIndices N lam τPrune n, g j := by
  classical
  refine Finset.sum_nbij (fun k ↦ pdapPruneIndex N lam τPrune n k)
    (fun k _ ↦ pdapPruneIndex_mem N lam τPrune n k)
    (fun _ _ _ _ h ↦ (pdapPruneIndex N lam τPrune n).injective h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  have hmem : j ∈ Set.range (pdapPruneIndex N lam τPrune n) := by
    rw [pdapPruneIndex_def, Finset.range_orderEmbOfFin]; exact hj
  obtain ⟨k, hk⟩ := hmem; exact ⟨k, Finset.mem_univ k, hk⟩

private theorem paramToSourceTerm_prune_eq_masked (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ)
    (τPrune : ℝ) : paramToSourceTerm (pdapPruneCount N lam τPrune) Svec
        (pdapPruneCandidates N cand lam τPrune) (pdapPruneIntensity N lam τPrune) =
      paramToSourceTerm N Svec cand (fun n j ↦ if τPrune < lam n j then lam n j else 0) := by
  classical
  ext n i; rw [paramToSourceTerm_apply, paramToSourceTerm_apply]
  simp_rw [pdapPruneIntensity_apply, pdapPruneCandidates_apply]
  rw [sum_pdapPruneIndex_eq N lam τPrune n (fun j ↦ lam n j * Svec (cand n j) i),
    pdapKeptIndices_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

private theorem totalL1Penalty_prune_eq_masked (N : Fin (NT + 1) → ℕ)
    (lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ) (τPrune : ℝ) :
    totalL1Penalty (pdapPruneCount N lam τPrune) (pdapPruneIntensity N lam τPrune) =
      totalL1Penalty N (fun n j ↦ if τPrune < lam n j then lam n j else 0) := by
  classical
  rw [totalL1Penalty_apply, totalL1Penalty_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp_rw [pdapPruneIntensity_apply]
  rw [sum_pdapPruneIndex_eq N lam τPrune n (fun j ↦ |lam n j|),
    pdapKeptIndices_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- Exact zero-threshold pruning invariance of `paramToSourceTerm` on `nonnegIntensityCone N`. -/
theorem paramToSourceTerm_prune_zero_eq (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N) :
    paramToSourceTerm (pdapPruneCount N lam 0) Svec (pdapPruneCandidates N cand lam 0)
        (pdapPruneIntensity N lam 0) = paramToSourceTerm N Svec cand lam := by
  rw [paramToSourceTerm_prune_eq_masked]; congr 1; ext n j; split_ifs with hpos
  · rfl
  · push Not at hpos; exact (le_antisymm hpos (mem_nonnegIntensityCone_iff.mp hlam n j)).symm
/-- Exact zero-threshold pruning invariance of `totalL1Penalty` on `nonnegIntensityCone N`. -/
theorem totalL1Penalty_prune_zero_eq (N : Fin (NT + 1) → ℕ)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N) :
    totalL1Penalty (pdapPruneCount N lam 0) (pdapPruneIntensity N lam 0) =
      totalL1Penalty N lam := by
  rw [totalL1Penalty_prune_eq_masked]; congr 1; ext n j; split_ifs with hpos
  · rfl
  · push Not at hpos; exact (le_antisymm hpos (mem_nonnegIntensityCone_iff.mp hlam n j)).symm
/-- Exact zero-threshold pruning invariance of `finiteSubproblemObj` on `nonnegIntensityCone N`. -/
theorem finiteSubproblemObj_prune_zero_eq (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N) :
    finiteSubproblemObj σ αReg pto dMeas (pdapPruneCount N lam 0) Svec
        (pdapPruneCandidates N cand lam 0) (pdapPruneIntensity N lam 0) =
      finiteSubproblemObj σ αReg pto dMeas N Svec cand lam := by
  rw [finiteSubproblemObj_def, finiteSubproblemObj_def, paramToSourceLM_apply,
    paramToSourceLM_apply, paramToSourceTerm_prune_zero_eq N Svec cand hlam,
    totalL1Penalty_prune_zero_eq N hlam]

/-- Exact zero-threshold pruning preserves optimality on `nonnegIntensityCone`. -/
theorem isMinOn_prune_zero_of_isMinOn (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α) {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ}
    (hlam : lam ∈ nonnegIntensityCone N) (hmin : IsMinOn
      (finiteSubproblemObj σ αReg pto dMeas N Svec cand) (nonnegIntensityCone N) lam) :
    IsMinOn (finiteSubproblemObj σ αReg pto dMeas (pdapPruneCount N lam 0) Svec
      (pdapPruneCandidates N cand lam 0)) (nonnegIntensityCone (pdapPruneCount N lam 0))
      (pdapPruneIntensity N lam 0) := by
  classical
  intro lam' hlam'
  change finiteSubproblemObj σ αReg pto dMeas (pdapPruneCount N lam 0) Svec
      (pdapPruneCandidates N cand lam 0) (pdapPruneIntensity N lam 0) ≤
    finiteSubproblemObj σ αReg pto dMeas (pdapPruneCount N lam 0) Svec
      (pdapPruneCandidates N cand lam 0) lam'
  rw [finiteSubproblemObj_prune_zero_eq σ αReg pto dMeas N Svec cand hlam]
  let lamLift : ∀ n : Fin (NT + 1), Fin (N n) → ℝ := fun n j ↦
    if h : ∃ k : Fin (pdapPruneCount N lam 0 n), pdapPruneIndex N lam 0 n k = j then
      lam' n (Classical.choose h) else 0
  have hlift_mem : lamLift ∈ nonnegIntensityCone N := by
    rw [mem_nonnegIntensityCone_iff]; intro n j; dsimp [lamLift]; split_ifs with h
    · exact mem_nonnegIntensityCone_iff.mp hlam' n (Classical.choose h)
    · exact le_rfl
  have hlift_at : ∀ n k, lamLift n (pdapPruneIndex N lam 0 n k) = lam' n k := fun n k ↦ by
    dsimp [lamLift]; split_ifs with hex
    · exact congrArg (lam' n) ((pdapPruneIndex N lam 0 n).injective (Classical.choose_spec hex))
    · exact (hex ⟨k, rfl⟩).elim
  have hlift_out : ∀ n j, j ∉ pdapKeptIndices N lam 0 n → lamLift n j = 0 := fun n j hj ↦ by
    dsimp [lamLift]; split_ifs with hex
    · exact (hj (Classical.choose_spec hex ▸ pdapPruneIndex_mem N lam 0 n _)).elim
    · rfl
  have hsrc : paramToSourceTerm N Svec cand lamLift =
      paramToSourceTerm (pdapPruneCount N lam 0) Svec (pdapPruneCandidates N cand lam 0) lam' := by
    ext n i; rw [paramToSourceTerm_apply, paramToSourceTerm_apply]
    simp_rw [pdapPruneCandidates_apply]
    have hsub := Finset.sum_subset (Finset.subset_univ (pdapKeptIndices N lam 0 n))
      (f := fun j ↦ lamLift n j * Svec (cand n j) i) fun j _ hj ↦ by rw [hlift_out n j hj, zero_mul]
    rw [← hsub, ← sum_pdapPruneIndex_eq N lam 0 n (fun j ↦ lamLift n j * Svec (cand n j) i)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hlift_at n k]
  have hl1 : totalL1Penalty N lamLift = totalL1Penalty (pdapPruneCount N lam 0) lam' := by
    rw [totalL1Penalty_apply, totalL1Penalty_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsub := Finset.sum_subset (Finset.subset_univ (pdapKeptIndices N lam 0 n))
      (f := fun j ↦ |lamLift n j|) fun j _ hj ↦ by rw [hlift_out n j hj, abs_zero]
    rw [← hsub, ← sum_pdapPruneIndex_eq N lam 0 n (fun j ↦ |lamLift n j|)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hlift_at n k]
  have hobj : finiteSubproblemObj σ αReg pto dMeas N Svec cand lamLift =
      finiteSubproblemObj σ αReg pto dMeas (pdapPruneCount N lam 0) Svec
        (pdapPruneCandidates N cand lam 0) lam' := by
    rw [finiteSubproblemObj_def, finiteSubproblemObj_def, paramToSourceLM_apply,
      paramToSourceLM_apply, hsrc, hl1]
  rw [← hobj]; exact hmin hlift_mem

/-- Sharp `ℓ₁` perturbation bounds for positive-threshold Step 8 pruning (`0 ≤ τPrune`). -/
theorem totalL1Penalty_sub_prune_bounds (N : Fin (NT + 1) → ℕ)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N)
    {τPrune : ℝ} (hτ : 0 ≤ τPrune) :
    0 ≤ totalL1Penalty N lam -
        totalL1Penalty (pdapPruneCount N lam τPrune) (pdapPruneIntensity N lam τPrune) ∧
      totalL1Penalty N lam -
          totalL1Penalty (pdapPruneCount N lam τPrune) (pdapPruneIntensity N lam τPrune) ≤
        τPrune * ∑ n : Fin (NT + 1), (N n : ℝ) := by
  have hlam' := mem_nonnegIntensityCone_iff.mp hlam
  rw [totalL1Penalty_prune_eq_masked, totalL1Penalty_apply, totalL1Penalty_apply,
    ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
  · split_ifs <;> simp [abs_of_nonneg (hlam' n j), hlam' n j]
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [show τPrune * (N n : ℝ) = ∑ _j : Fin (N n), τPrune by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]]
    refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs with hgt
    · rw [sub_self]; exact hτ
    · push Not at hgt; rw [abs_zero, sub_zero, abs_of_nonneg (hlam' n j)]; exact hgt

/-- Sharp Lipschitz observable perturbation bound for Step 8 pruning at threshold `0 ≤ τPrune`. -/
theorem norm_pto_sub_prune_le
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N)
    {τPrune : ℝ} (hτ : 0 ≤ τPrune) :
    ‖pto (paramToSourceLM N Svec cand lam) - pto (paramToSourceLM (pdapPruneCount N lam τPrune)
        Svec (pdapPruneCandidates N cand lam τPrune) (pdapPruneIntensity N lam τPrune))‖ ≤
      τPrune * ∑ n : Fin (NT + 1), ∑ j : Fin (N n),
        ‖pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))‖ := by
  have hlam' := mem_nonnegIntensityCone_iff.mp hlam
  let lamDrop : ∀ n : Fin (NT + 1), Fin (N n) → ℝ :=
    fun n j ↦ if τPrune < lam n j then 0 else lam n j
  have hdiff_src : paramToSourceLM N Svec cand lam - paramToSourceLM (pdapPruneCount N lam τPrune)
      Svec (pdapPruneCandidates N cand lam τPrune) (pdapPruneIntensity N lam τPrune) =
      ∑ n : Fin (NT + 1), ∑ j : Fin (N n),
        lamDrop n j • paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)) := by
    rw [paramToSourceLM_apply, paramToSourceLM_apply, paramToSourceTerm_prune_eq_masked]
    ext n i; simp only [Pi.sub_apply, paramToSourceTerm_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, paramToSourceLM_apply, paramToSourceTerm_single_one]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.single_eq_same]; dsimp [lamDrop]; split_ifs <;> ring
    · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hk.symm]
    · intro hn; exact (hn (Finset.mem_univ n)).elim
  rw [← map_sub, hdiff_src, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [map_sum, Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  have hle : |lamDrop n j| ≤ τPrune := by
    dsimp [lamDrop]; split_ifs with hgt
    · simpa using hτ
    · push Not at hgt; rwa [abs_of_nonneg (hlam' n j)]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Sharp quadratic objective perturbation bound for Step 8 pruning at a KKT minimizer. -/
theorem finiteSubproblemObj_prune_le_of_isMinOn (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N)
    (hmin : IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand)
      (nonnegIntensityCone N) lam) {τPrune : ℝ} (hτ : 0 ≤ τPrune) :
    finiteSubproblemObj σ αReg pto dMeas (pdapPruneCount N lam τPrune) Svec
        (pdapPruneCandidates N cand lam τPrune) (pdapPruneIntensity N lam τPrune) ≤
      finiteSubproblemObj σ αReg pto dMeas N Svec cand lam + (1 / (2 * σ ^ 2)) *
        (τPrune * ∑ n : Fin (NT + 1), ∑ j : Fin (N n),
          ‖pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))‖) ^ 2 := by
  have hlam' := mem_nonnegIntensityCone_iff.mp hlam
  let lamKept : ∀ n : Fin (NT + 1), Fin (N n) → ℝ :=
    fun n j ↦ if τPrune < lam n j then lam n j else 0
  have hkept_mem : lamKept ∈ nonnegIntensityCone N := by
    rw [mem_nonnegIntensityCone_iff]
    intro n j; dsimp [lamKept]; split_ifs <;> [exact hlam' n j; exact le_rfl]
  have hobj_eq : finiteSubproblemObj σ αReg pto dMeas (pdapPruneCount N lam τPrune) Svec
      (pdapPruneCandidates N cand lam τPrune) (pdapPruneIntensity N lam τPrune) =
      finiteSubproblemObj σ αReg pto dMeas N Svec cand lamKept := by
    rw [finiteSubproblemObj_def, finiteSubproblemObj_def, paramToSourceLM_apply,
      paramToSourceLM_apply, paramToSourceTerm_prune_eq_masked, totalL1Penalty_prune_eq_masked]
  have hnorm_eq : ‖pto (paramToSourceLM N Svec cand (lamKept - lam))‖ =
      ‖pto (paramToSourceLM N Svec cand lam) - pto (paramToSourceLM (pdapPruneCount N lam τPrune)
        Svec (pdapPruneCandidates N cand lam τPrune) (pdapPruneIntensity N lam τPrune))‖ := by
    rw [map_sub, map_sub, norm_sub_rev, paramToSourceLM_apply (N := pdapPruneCount _ _ _),
      paramToSourceTerm_prune_eq_masked, paramToSourceLM_apply, paramToSourceLM_apply]
  have hkkt :=
    (isMinOn_nonneg_finiteSubproblemObj_iff_kkt σ αReg pto dMeas N Svec cand hlam).mp hmin
  have htaylor := finiteSubproblemObj_sub_eq_taylor σ αReg pto dMeas N Svec cand lam lamKept
  have hlin_zero : (∑ n : Fin (NT + 1), ∑ j : Fin (N n),
      (lamKept n j - lam n j) * (-candidateDualScore σ pto dMeas N Svec cand lam n j)) +
      αReg * (totalL1Penalty N lamKept - totalL1Penalty N lam) = 0 := by
    rw [totalL1Penalty_of_mem_nonnegIntensityCone hkept_mem,
      totalL1Penalty_of_mem_nonnegIntensityCone hlam, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases (hlam' n j).eq_or_lt with hzero | hpos
    · have hkept0 : lamKept n j = 0 := by
        dsimp [lamKept]; rw [← hzero]; split_ifs with hgt <;> [linarith; rfl]
      rw [← hzero, hkept0]; ring
    · rw [hkkt.2 n j hpos]; ring
  have hle_norm := norm_pto_sub_prune_le pto N Svec cand hlam hτ
  have hnn_norm : 0 ≤ ‖pto (paramToSourceLM N Svec cand lam) - pto (paramToSourceLM
      (pdapPruneCount N lam τPrune) Svec (pdapPruneCandidates N cand lam τPrune)
      (pdapPruneIntensity N lam τPrune))‖ := norm_nonneg _
  have hsq_le : ‖pto (paramToSourceLM N Svec cand (lamKept - lam))‖ ^ 2 ≤
      (τPrune * ∑ n : Fin (NT + 1), ∑ j : Fin (N n),
        ‖pto (paramToSourceLM N Svec cand (Pi.single n (Pi.single j 1)))‖) ^ 2 := by
    rw [hnorm_eq]; exact sq_le_sq' (by linarith) hle_norm
  have hc_nonneg : 0 ≤ (1 / (2 * σ ^ 2)) := one_div_nonneg.mpr (by positivity)
  rw [hobj_eq]; linarith [htaylor, hlin_zero, mul_le_mul_of_nonneg_left hsq_le hc_nonneg]

end PdapSteps

/-! ### 3. Optimality Certificate, Strict Descent, and Finite-Iteration Termination Bound -/

section PdapConvergence

variable {α : Type*} {ndof NT Nobs : ℕ}

/-- Global `tol`-suboptimality certificate upon PDAP termination: if `lam ∈ nonnegIntensityCone N`
minimizes `finiteSubproblemObj` over `cand` and `PdapTerminates` holds at tolerance `tol`, then for
every `lamFull ∈ nonnegIntensityCone (fun _ ↦ ndof)` over `fun _ ↦ nodes`,
`finiteSubproblemObj ... lam - finiteSubproblemObj ... lamFull ≤ tol * totalL1Penalty ... lamFull`.
-/
theorem pdap_termination_suboptimality_bound (σ αReg tol : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N)
    (hmin : IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand)
      (nonnegIntensityCone N) lam)
    (hterm : PdapTerminates (pdapNodalScore σ pto dMeas N Svec nodes cand lam) αReg tol)
    {lamFull : Fin (NT + 1) → Fin ndof → ℝ}
    (hfull : lamFull ∈ nonnegIntensityCone (fun _ ↦ ndof)) :
    finiteSubproblemObj σ αReg pto dMeas N Svec cand lam -
        finiteSubproblemObj σ αReg pto dMeas (fun _ ↦ ndof) Svec (fun _ ↦ nodes) lamFull ≤
      tol * totalL1Penalty (fun _ ↦ ndof) lamFull := by
  have hlam' := mem_nonnegIntensityCone_iff.mp hlam
  have hfull' := mem_nonnegIntensityCone_iff.mp hfull
  have hterm' := pdapTerminates_iff.mp hterm
  have hkkt :=
    (isMinOn_nonneg_finiteSubproblemObj_iff_kkt σ αReg pto dMeas N Svec cand hlam).mp hmin
  let m := paramToSourceLM N Svec cand lam
  let mFull := paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes) lamFull
  let r := pto m - dMeas
  let y := pdapMisfit σ pto dMeas N Svec cand lam
  have hy_eq : y = (1 / σ ^ 2) • r := by dsimp [y, r]; rw [pdapMisfit_def, misfitVec_def]
  have hshift : pto mFull - dMeas = r + (pto mFull - pto m) := by dsimp [r]; abel
  have h2 : (1 / (2 * σ ^ 2)) * 2 = 1 / σ ^ 2 := by
    rw [one_div, one_div, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
  have hquad : (1 / (2 * σ ^ 2)) * ‖pto mFull - dMeas‖ ^ 2 - (1 / (2 * σ ^ 2)) * ‖r‖ ^ 2 =
      (1 / (2 * σ ^ 2)) * ‖pto mFull - pto m‖ ^ 2 + ⟪y, pto mFull⟫_ℝ - ⟪y, pto m⟫_ℝ := by
    rw [hshift, norm_add_sq_real, hy_eq, real_inner_smul_left, real_inner_smul_left,
      inner_sub_right, ← h2]; ring
  have hcand_kkt : ⟪y, pto m⟫_ℝ + αReg * totalL1Penalty N lam = 0 := by
    rw [show m = _ from paramToSourceLM_eq_sum N Svec cand lam, map_sum, inner_sum,
      totalL1Penalty_of_mem_nonnegIntensityCone hlam, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [map_sum, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
    have hsc : ⟪y, pto (Pi.single n (Svec (cand n j)))⟫_ℝ =
        -candidateDualScore σ pto dMeas N Svec cand lam n j := by
      dsimp [y]; rw [candidateDualScore_def, ← misfitVec_def, ← pdapMisfit_def,
        paramToSourceLM_apply (lam := Pi.single n _), paramToSourceTerm_single_one, neg_neg]
    rw [hsc]
    rcases (hlam' n j).eq_or_lt with hzero | hpos
    · rw [← hzero]; ring
    · rw [hkkt.2 n j hpos]; ring
  have hfull_lb : -(tol * totalL1Penalty (fun _ ↦ ndof) lamFull) ≤
      ⟪y, pto mFull⟫_ℝ + αReg * totalL1Penalty (fun _ ↦ ndof) lamFull := by
    rw [show mFull = _ from paramToSourceLM_eq_sum (fun _ ↦ ndof) Svec (fun _ ↦ nodes) lamFull,
      map_sum, inner_sum, totalL1Penalty_of_mem_nonnegIntensityCone hfull, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [map_sum, inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsc : ⟪y, pto (Pi.single n (Svec (nodes i)))⟫_ℝ =
        -pdapNodalScore σ pto dMeas N Svec nodes cand lam n i := by
      dsimp [y]; rw [pdapNodalScore_apply, neg_neg]
    rw [map_smul, real_inner_smul_right, hsc]; nlinarith [hfull' n i, hterm' n i]
  have hq_nonneg : 0 ≤ (1 / (2 * σ ^ 2)) * ‖pto mFull - pto m‖ ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (by positivity)) (sq_nonneg _)
  rw [finiteSubproblemObj_def, finiteSubproblemObj_def]
  change ((1 / (2 * σ ^ 2)) * ‖r‖ ^ 2 + αReg * totalL1Penalty N lam) -
      ((1 / (2 * σ ^ 2)) * ‖pto mFull - dMeas‖ ^ 2 +
        αReg * totalL1Penalty (fun _ ↦ ndof) lamFull) ≤ _
  linarith [hquad, hcand_kkt, hfull_lb, hq_nonneg]

/-- Exact global optimality at `tol = 0` relative to the full space-time nodal dictionary. -/
theorem pdap_termination_global_nodal_min_of_tol_zero (σ αReg : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (N : Fin (NT + 1) → ℕ) (Svec : α → Fin ndof → ℝ)
    (nodes : Fin ndof → α) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N)
    (hmin : IsMinOn (finiteSubproblemObj σ αReg pto dMeas N Svec cand)
      (nonnegIntensityCone N) lam)
    (hterm : PdapTerminates (pdapNodalScore σ pto dMeas N Svec nodes cand lam) αReg 0)
    {lamFull : Fin (NT + 1) → Fin ndof → ℝ}
    (hfull : lamFull ∈ nonnegIntensityCone (fun _ ↦ ndof)) :
    finiteSubproblemObj σ αReg pto dMeas N Svec cand lam ≤
      finiteSubproblemObj σ αReg pto dMeas (fun _ ↦ ndof) Svec (fun _ ↦ nodes) lamFull := by
  linarith [pdap_termination_suboptimality_bound σ αReg 0 pto dMeas N Svec nodes cand
    hlam hmin hterm hfull]

/-- Canonical positive nodal Lipschitz bound `1 + ∑ n, ∑ i, (1 / σ ^ 2) * ‖pto (e_{n,i})‖ ^ 2`. -/
def pdapLipBound (σ : ℝ) (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α) : ℝ :=
  1 + ∑ n : Fin (NT + 1), ∑ i : Fin ndof, (1 / σ ^ 2) *
    ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes) (Pi.single n (Pi.single i 1)))‖ ^ 2
theorem pdapLipBound_def (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α) : pdapLipBound σ pto Svec nodes =
      1 + ∑ n : Fin (NT + 1), ∑ i : Fin ndof, (1 / σ ^ 2) *
        ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes)
          (Pi.single n (Pi.single i 1)))‖ ^ 2 := by rfl
theorem pdapLipBound_pos (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α) : 0 < pdapLipBound σ pto Svec nodes := by
  rw [pdapLipBound_def]
  have hsum : 0 ≤ ∑ n : Fin (NT + 1), ∑ i : Fin ndof, (1 / σ ^ 2) *
      ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes)
        (Pi.single n (Pi.single i 1)))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg σ)) (sq_nonneg _)
  linarith
theorem le_pdapLipBound (σ : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α) (n : Fin (NT + 1)) (i : Fin ndof) :
    (1 / σ ^ 2) * ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes)
        (Pi.single n (Pi.single i 1)))‖ ^ 2 ≤ pdapLipBound σ pto Svec nodes := by
  rw [pdapLipBound_def]
  let term : Fin (NT + 1) → Fin ndof → ℝ := fun k j ↦ (1 / σ ^ 2) *
    ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes) (Pi.single k (Pi.single j 1)))‖ ^ 2
  have hnn : ∀ k j, 0 ≤ term k j := fun _ _ ↦
    mul_nonneg (one_div_nonneg.mpr (sq_nonneg σ)) (sq_nonneg _)
  have h1 := Finset.single_le_sum (f := term n) (fun j _ ↦ hnn n j) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun k ↦ ∑ j : Fin ndof, term k j)
    (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hnn k j) (Finset.mem_univ n)
  dsimp [term] at h1 h2; linarith

/-- Quantitative strict single-step objective descent of PDAP: whenever `¬ PdapTerminates` holds at
`lam ∈ nonnegIntensityCone N` with `0 ≤ tol` and `0 < Lmax`, every Step 6 minimizer `lamHalf` on
the Step 5 augmented dictionary reduces `finiteSubproblemObj` by at least `tol ^ 2 / (2 * Lmax)`. -/
theorem pdap_strict_descent_of_not_terminates [NeZero ndof] (σ αReg : ℝ)
    {tol Lmax : ℝ} (htol : 0 ≤ tol) (hLmax : 0 < Lmax)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (hLbound : ∀ n i, (1 / σ ^ 2) * ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes)
      (Pi.single n (Pi.single i 1)))‖ ^ 2 ≤ Lmax)
    (N : Fin (NT + 1) → ℕ) (cand : ∀ n : Fin (NT + 1), Fin (N n) → α)
    {lam : ∀ n : Fin (NT + 1), Fin (N n) → ℝ} (hlam : lam ∈ nonnegIntensityCone N)
    (hnot : ¬ PdapTerminates (pdapNodalScore σ pto dMeas N Svec nodes cand lam) αReg tol)
    {lamHalf : ∀ n : Fin (NT + 1),
      Fin (pdapNextCount (pdapNodalScore σ pto dMeas N Svec nodes cand lam) αReg tol N n) → ℝ}
    (hmin' : IsMinOn (finiteSubproblemObj σ αReg pto dMeas
      (pdapNextCount (pdapNodalScore σ pto dMeas N Svec nodes cand lam) αReg tol N) Svec
      (pdapAugmentCandidates (pdapNodalScore σ pto dMeas N Svec nodes cand lam) αReg tol
        nodes N cand))
      (nonnegIntensityCone
        (pdapNextCount (pdapNodalScore σ pto dMeas N Svec nodes cand lam) αReg tol N)) lamHalf) :
    finiteSubproblemObj σ αReg pto dMeas
        (pdapNextCount (pdapNodalScore σ pto dMeas N Svec nodes cand lam) αReg tol N) Svec
        (pdapAugmentCandidates (pdapNodalScore σ pto dMeas N Svec nodes cand lam) αReg tol
          nodes N cand) lamHalf ≤
      finiteSubproblemObj σ αReg pto dMeas N Svec cand lam - tol ^ 2 / (2 * Lmax) := by
  let φDual := pdapNodalScore σ pto dMeas N Svec nodes cand lam
  let N' := pdapNextCount φDual αReg tol N
  let cand' := pdapAugmentCandidates φDual αReg tol nodes N cand
  let lamEmb := embedAugmentedIntensity φDual αReg tol N lam
  obtain ⟨n₀, hgt⟩ := (not_pdapTerminates_iff_exists_pdapArgmax φDual αReg tol).mp hnot
  let i₀ := pdapArgmax φDual n₀
  let s := φDual n₀ i₀
  have hs_sub : tol < s - αReg := by dsimp [s, i₀]; linarith
  let t : ℝ := (s - αReg) / Lmax
  have ht_pos : 0 < t := div_pos (htol.trans_lt hs_sub) hLmax
  have hN'_eq : N' n₀ = N n₀ + 1 := by dsimp [N']; rw [pdapNextCount_def]; split_ifs; rfl
  let j₀ : Fin (N' n₀) := ⟨N n₀, by omega⟩
  have hcand_j₀ : cand' n₀ j₀ = nodes i₀ := by
    dsimp [cand', j₀]; rw [pdapAugmentCandidates_def]; split_ifs with hlt
    · exact (Nat.lt_irrefl _ hlt).elim
    · rfl
  let e₀ : ∀ n : Fin (NT + 1), Fin (N' n) → ℝ := Pi.single n₀ (Pi.single j₀ 1)
  let lamComp := lamEmb + t • e₀
  have hemb_mem : lamEmb ∈ nonnegIntensityCone N' :=
    embedAugmentedIntensity_mem_nonneg φDual αReg tol N hlam
  have hcomp_mem : lamComp ∈ nonnegIntensityCone N' := by
    rw [mem_nonnegIntensityCone_iff]; intro n j
    exact add_nonneg (mem_nonnegIntensityCone_iff.mp hemb_mem n j)
      (mul_nonneg ht_pos.le (mem_nonnegIntensityCone_iff.mp
        (single_mem_nonnegIntensityCone N' n₀ j₀ zero_le_one) n j))
  have hle_comp : finiteSubproblemObj σ αReg pto dMeas N' Svec cand' lamHalf ≤
      finiteSubproblemObj σ αReg pto dMeas N' Svec cand' lamComp := hmin' hcomp_mem
  have he₀_src : paramToSourceLM N' Svec cand' e₀ =
      paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes) (Pi.single n₀ (Pi.single i₀ 1)) := by
    rw [paramToSourceLM_apply, paramToSourceLM_apply, paramToSourceTerm_single_one,
      paramToSourceTerm_single_one, hcand_j₀]
  have hscore_j₀ : candidateDualScore σ pto dMeas N' Svec cand' lamEmb n₀ j₀ = s := by
    rw [candidateDualScore_eq_pdapNodalScore_of_eq σ pto dMeas N' Svec nodes cand' lamEmb hcand_j₀,
      pdapNodalScore_apply, pdapMisfit_def, paramToSourceLM_apply,
      paramToSourceTerm_augment_embed_eq, ← paramToSourceLM_apply, ← pdapMisfit_def,
      ← pdapNodalScore_apply]
  have hsum_single : ∀ g : ∀ n : Fin (NT + 1), Fin (N' n) → ℝ,
      (∑ n : Fin (NT + 1), ∑ j : Fin (N' n), e₀ n j * g n j) = g n₀ j₀ := fun g ↦ by
    rw [Finset.sum_eq_single n₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [e₀]
      · intro j _ hj; simp [e₀, Pi.single_eq_of_ne hj]
      · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
    · intro n _ hn; exact Finset.sum_eq_zero fun j _ ↦ by simp [e₀, Pi.single_eq_of_ne hn]
    · intro hn₀; exact (hn₀ (Finset.mem_univ n₀)).elim
  have htaylor := finiteSubproblemObj_sub_eq_taylor σ αReg pto dMeas N' Svec cand' lamEmb lamComp
  have hlin_eq : (∑ n : Fin (NT + 1), ∑ j : Fin (N' n),
        (lamComp n j - lamEmb n j) * (-candidateDualScore σ pto dMeas N' Svec cand' lamEmb n j)) =
      t * (-s) := by
    have hpt : ∀ n j, (lamComp n j - lamEmb n j) *
        (-candidateDualScore σ pto dMeas N' Svec cand' lamEmb n j) =
        t * (e₀ n j * (-candidateDualScore σ pto dMeas N' Svec cand' lamEmb n j)) := fun n j ↦ by
      simp [lamComp, mul_assoc]
    simp_rw [hpt, ← Finset.mul_sum]; rw [hsum_single, hscore_j₀]
  have hl1_eq : totalL1Penalty N' lamComp - totalL1Penalty N' lamEmb = t := by
    rw [totalL1Penalty_of_mem_nonnegIntensityCone hcomp_mem,
      totalL1Penalty_of_mem_nonnegIntensityCone hemb_mem, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib,
      show ∀ n j, lamComp n j - lamEmb n j = t * (e₀ n j * 1) from fun n j ↦ by simp [lamComp],
      ← Finset.mul_sum]
    rw [hsum_single, mul_one]
  have hquad_le : (1 / (2 * σ ^ 2)) * ‖pto (paramToSourceLM N' Svec cand' (lamComp - lamEmb))‖ ^ 2 ≤
      (t ^ 2 / 2) * Lmax := by
    rw [add_sub_cancel_left lamEmb (t • e₀), map_smul, map_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, he₀_src]
    have hrew : (1 / (2 * σ ^ 2)) * (t ^ 2 * ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec
        (fun _ ↦ nodes) (Pi.single n₀ (Pi.single i₀ 1)))‖ ^ 2) = (t ^ 2 / 2) * ((1 / σ ^ 2) *
          ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes)
            (Pi.single n₀ (Pi.single i₀ 1)))‖ ^ 2) := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left (hLbound n₀ i₀) (by positivity)
  have hstep_val : (t ^ 2 / 2) * Lmax + t * (-s) + αReg * t = -((s - αReg) ^ 2 / (2 * Lmax)) := by
    dsimp [t]; field_simp [hLmax.ne']; ring
  have hsq_tol : tol ^ 2 / (2 * Lmax) ≤ (s - αReg) ^ 2 / (2 * Lmax) :=
    div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hs_sub.le) (by positivity)
  have hemb_obj := finiteSubproblemObj_augment_embed_eq σ αReg pto dMeas φDual tol Svec nodes N
    cand lam
  change finiteSubproblemObj σ αReg pto dMeas N' Svec cand' lamEmb = _ at hemb_obj
  rw [hlin_eq, hl1_eq] at htaylor
  change finiteSubproblemObj σ αReg pto dMeas N' Svec cand' lamHalf ≤ _
  linarith [hle_comp, htaylor, hquad_le, hstep_val, hsq_tol, hemb_obj]

/-- Unconditional finite-iteration bound `(K : ℝ) ≤ (Lmax * ‖dMeas‖ ^ 2) / (σ ^ 2 * tol ^ 2)`
for non-negative objectives decreasing by at least `tol ^ 2 / (2 * Lmax)` per step. -/
theorem pdap_finite_iteration_bound {σ tol Lmax : ℝ} (hσ : 0 < σ) (htol : 0 < tol)
    (hLmax : 0 < Lmax) (dMeas : EuclideanSpace ℝ (Fin Nobs)) {J : ℕ → ℝ} {K : ℕ}
    (hJ0 : J 0 ≤ (1 / (2 * σ ^ 2)) * ‖dMeas‖ ^ 2) (hJK : 0 ≤ J K)
    (hstep : ∀ k < K, J (k + 1) ≤ J k - tol ^ 2 / (2 * Lmax)) :
    (K : ℝ) ≤ (Lmax * ‖dMeas‖ ^ 2) / (σ ^ 2 * tol ^ 2) := by
  have htele : ∀ m ≤ K, J m ≤ J 0 - (m : ℝ) * (tol ^ 2 / (2 * Lmax)) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < K := Nat.lt_of_succ_le hm
      have hprev := ih hk_lt.le; have hcur := hstep k hk_lt; push_cast; linarith
  have hmul : (K : ℝ) * (tol ^ 2 / (2 * Lmax)) ≤ (1 / (2 * σ ^ 2)) * ‖dMeas‖ ^ 2 := by
    linarith [hJK, htele K le_rfl, hJ0]
  rw [le_div_iff₀ (mul_pos (pow_pos hσ 2) (pow_pos htol 2))]
  have hscale := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * Lmax * σ ^ 2)
  have hlhs : (2 * Lmax * σ ^ 2) * ((K : ℝ) * (tol ^ 2 / (2 * Lmax))) =
      (K : ℝ) * (σ ^ 2 * tol ^ 2) := by field_simp [hLmax.ne']
  have hrhs : (2 * Lmax * σ ^ 2) * ((1 / (2 * σ ^ 2)) * ‖dMeas‖ ^ 2) = Lmax * ‖dMeas‖ ^ 2 := by
    field_simp [hσ.ne']
  linarith

/-- Pure-data iterate state `(count, cand, lam)` of the Primal-Dual-Active-Point algorithm. -/
structure PdapState (α : Type*) (NT : ℕ) where
  /-- Number of active candidate source locations at each discrete time step. -/
  count : Fin (NT + 1) → ℕ
  /-- Active candidate source locations at each discrete time step. -/
  cand : ∀ n : Fin (NT + 1), Fin (count n) → α
  /-- Active source intensities associated with `cand` at each discrete time step. -/
  lam : ∀ n : Fin (NT + 1), Fin (count n) → ℝ
/-- Empty initial state `(N_0 = 0, lam_0 = 0)` of PDAP. -/
def pdapInitState (NT : ℕ) : PdapState α NT := ⟨0, fun _ j ↦ Fin.elim0 j, 0⟩

/-- Active single-step PDAP transition predicate combining Step 5 augmentation, Step 6 minimization
over `nonnegIntensityCone`, and Step 8 zero-threshold pruning. -/
def IsPdapStep [NeZero ndof] (σ αReg tol : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (s sNext : PdapState α NT) : Prop :=
  let φDual := pdapNodalScore σ pto dMeas s.count Svec nodes s.cand s.lam
  let N' := pdapNextCount φDual αReg tol s.count
  let cand' := pdapAugmentCandidates φDual αReg tol nodes s.count s.cand
  ¬ PdapTerminates φDual αReg tol ∧ ∃ lamHalf : ∀ n : Fin (NT + 1), Fin (N' n) → ℝ,
    lamHalf ∈ nonnegIntensityCone N' ∧
    IsMinOn (finiteSubproblemObj σ αReg pto dMeas N' Svec cand') (nonnegIntensityCone N') lamHalf ∧
    sNext = ⟨pdapPruneCount N' lamHalf 0, pdapPruneCandidates N' cand' lamHalf 0,
      pdapPruneIntensity N' lamHalf 0⟩
theorem isPdapStep_def [NeZero ndof] (σ αReg tol : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (s sNext : PdapState α NT) : IsPdapStep σ αReg tol pto dMeas Svec nodes s sNext =
      (let φDual := pdapNodalScore σ pto dMeas s.count Svec nodes s.cand s.lam
       let N' := pdapNextCount φDual αReg tol s.count
       let cand' := pdapAugmentCandidates φDual αReg tol nodes s.count s.cand
       ¬ PdapTerminates φDual αReg tol ∧ ∃ lamHalf : ∀ n : Fin (NT + 1), Fin (N' n) → ℝ,
         lamHalf ∈ nonnegIntensityCone N' ∧ IsMinOn
           (finiteSubproblemObj σ αReg pto dMeas N' Svec cand') (nonnegIntensityCone N') lamHalf ∧
         sNext = ⟨pdapPruneCount N' lamHalf 0, pdapPruneCandidates N' cand' lamHalf 0,
           pdapPruneIntensity N' lamHalf 0⟩) := by rfl
@[simp, grind =]
theorem isPdapStep_iff [NeZero ndof] {σ αReg tol : ℝ}
    {pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs)}
    {dMeas : EuclideanSpace ℝ (Fin Nobs)} {Svec : α → Fin ndof → ℝ} {nodes : Fin ndof → α}
    {s sNext : PdapState α NT} : IsPdapStep σ αReg tol pto dMeas Svec nodes s sNext ↔
      let φDual := pdapNodalScore σ pto dMeas s.count Svec nodes s.cand s.lam
      let N' := pdapNextCount φDual αReg tol s.count
      let cand' := pdapAugmentCandidates φDual αReg tol nodes s.count s.cand
      ¬ PdapTerminates φDual αReg tol ∧ ∃ lamHalf : ∀ n : Fin (NT + 1), Fin (N' n) → ℝ,
        lamHalf ∈ nonnegIntensityCone N' ∧ IsMinOn
          (finiteSubproblemObj σ αReg pto dMeas N' Svec cand') (nonnegIntensityCone N') lamHalf ∧
        sNext = ⟨pdapPruneCount N' lamHalf 0, pdapPruneCandidates N' cand' lamHalf 0,
          pdapPruneIntensity N' lamHalf 0⟩ := by rfl

/-- Existence of an active PDAP step whenever `0 < αReg` and `¬ PdapTerminates`. -/
theorem exists_isPdapStep [NeZero ndof] (σ : ℝ) {αReg : ℝ} (hα : 0 < αReg) (tol : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    {s : PdapState α NT}
    (hnot : ¬ PdapTerminates (pdapNodalScore σ pto dMeas s.count Svec nodes s.cand s.lam)
      αReg tol) : ∃ sNext : PdapState α NT, IsPdapStep σ αReg tol pto dMeas Svec nodes s sNext := by
  let φDual := pdapNodalScore σ pto dMeas s.count Svec nodes s.cand s.lam
  let N' := pdapNextCount φDual αReg tol s.count
  let cand' := pdapAugmentCandidates φDual αReg tol nodes s.count s.cand
  obtain ⟨lamHalf, hmem, hmin⟩ :=
    exists_isMinOn_nonneg_finiteSubproblemObj σ hα pto dMeas N' Svec cand'
  exact ⟨⟨pdapPruneCount N' lamHalf 0, pdapPruneCandidates N' cand' lamHalf 0,
    pdapPruneIntensity N' lamHalf 0⟩, hnot, lamHalf, hmem, hmin, rfl⟩

/-- Complete PDAP execution trajectory `st : ℕ → PdapState α NT` initialized at `pdapInitState NT`,
remaining stationary once `PdapTerminates` holds and advancing via `IsPdapStep` otherwise. -/
def IsPdapRun [NeZero ndof] (σ αReg tol : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (st : ℕ → PdapState α NT) : Prop :=
  st 0 = pdapInitState NT ∧ ∀ k : ℕ,
    (PdapTerminates (pdapNodalScore σ pto dMeas (st k).count Svec nodes (st k).cand
      (st k).lam) αReg tol ∧ st (k + 1) = st k) ∨
      IsPdapStep σ αReg tol pto dMeas Svec nodes (st k) (st (k + 1))
theorem isPdapRun_def [NeZero ndof] (σ αReg tol : ℝ)
    (pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs))
    (dMeas : EuclideanSpace ℝ (Fin Nobs)) (Svec : α → Fin ndof → ℝ) (nodes : Fin ndof → α)
    (st : ℕ → PdapState α NT) : IsPdapRun σ αReg tol pto dMeas Svec nodes st =
      (st 0 = pdapInitState NT ∧ ∀ k : ℕ,
        (PdapTerminates (pdapNodalScore σ pto dMeas (st k).count Svec nodes (st k).cand
          (st k).lam) αReg tol ∧ st (k + 1) = st k) ∨
          IsPdapStep σ αReg tol pto dMeas Svec nodes (st k) (st (k + 1))) := by rfl
@[simp, grind =]
theorem isPdapRun_iff [NeZero ndof] {σ αReg tol : ℝ}
    {pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs)}
    {dMeas : EuclideanSpace ℝ (Fin Nobs)} {Svec : α → Fin ndof → ℝ} {nodes : Fin ndof → α}
    {st : ℕ → PdapState α NT} : IsPdapRun σ αReg tol pto dMeas Svec nodes st ↔
      st 0 = pdapInitState NT ∧ ∀ k : ℕ,
        (PdapTerminates (pdapNodalScore σ pto dMeas (st k).count Svec nodes (st k).cand
          (st k).lam) αReg tol ∧ st (k + 1) = st k) ∨
          IsPdapStep σ αReg tol pto dMeas Svec nodes (st k) (st (k + 1)) := by rfl

/-- Every iterate in an `IsPdapRun` belongs to `nonnegIntensityCone` and globally minimizes
`finiteSubproblemObj` over its current candidate dictionary. -/
theorem isPdapRun_mem_nonneg_and_isMinOn [NeZero ndof] {σ αReg tol : ℝ}
    {pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs)}
    {dMeas : EuclideanSpace ℝ (Fin Nobs)} {Svec : α → Fin ndof → ℝ} {nodes : Fin ndof → α}
    {st : ℕ → PdapState α NT} (hrun : IsPdapRun σ αReg tol pto dMeas Svec nodes st) (k : ℕ) :
    (st k).lam ∈ nonnegIntensityCone (st k).count ∧
      IsMinOn (finiteSubproblemObj σ αReg pto dMeas (st k).count Svec (st k).cand)
        (nonnegIntensityCone (st k).count) (st k).lam := by
  rcases isPdapRun_iff.mp hrun with ⟨h0, hstep⟩
  induction k with
  | zero =>
    rw [h0]; refine ⟨zero_mem_nonnegIntensityCone 0, fun lam' _ ↦ ?_⟩
    have heq : lam' = (pdapInitState (α := α) NT).lam := by ext n j; exact Fin.elim0 j
    rw [heq]; exact le_rfl
  | succ m ih =>
    rcases hstep m with ⟨_, hm_eq⟩ | hm_step
    · rwa [hm_eq]
    · rcases (isPdapStep_iff.mp hm_step).2 with ⟨lamHalf, hmemHalf, hminHalf, hnext⟩
      rw [hnext]; exact ⟨pdapPruneIntensity_mem_nonneg le_rfl,
        isMinOn_prune_zero_of_isMinOn σ αReg pto dMeas _ Svec _ hmemHalf hminHalf⟩

/-- Bound on the number of active iterations before termination along any `IsPdapRun`. -/
theorem isPdapRun_finite_termination_bound [NeZero ndof]
    {σ αReg tol Lmax : ℝ} (hσ : 0 < σ) (hα : 0 ≤ αReg) (htol : 0 < tol) (hLmax : 0 < Lmax)
    {pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs)}
    {dMeas : EuclideanSpace ℝ (Fin Nobs)} {Svec : α → Fin ndof → ℝ} {nodes : Fin ndof → α}
    (hLbound : ∀ n i, (1 / σ ^ 2) * ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes)
      (Pi.single n (Pi.single i 1)))‖ ^ 2 ≤ Lmax)
    {st : ℕ → PdapState α NT} (hrun : IsPdapRun σ αReg tol pto dMeas Svec nodes st) {K : ℕ}
    (hactive : ∀ k < K, ¬ PdapTerminates (pdapNodalScore σ pto dMeas (st k).count Svec nodes
      (st k).cand (st k).lam) αReg tol) : (K : ℝ) ≤ (Lmax * ‖dMeas‖ ^ 2) / (σ ^ 2 * tol ^ 2) := by
  let J : ℕ → ℝ := fun k ↦
    finiteSubproblemObj σ αReg pto dMeas (st k).count Svec (st k).cand (st k).lam
  rcases isPdapRun_iff.mp hrun with ⟨h0, hstep⟩
  have hJ0 : J 0 ≤ (1 / (2 * σ ^ 2)) * ‖dMeas‖ ^ 2 := by
    dsimp [J]; rw [h0, finiteSubproblemObj_def]
    have hm0 : paramToSourceLM (pdapInitState (α := α) NT).count Svec
        (pdapInitState NT).cand (pdapInitState NT).lam = 0 := by
      ext n i; rw [paramToSourceLM_apply, paramToSourceTerm_apply]; simp [pdapInitState]
    rw [hm0, map_zero, zero_sub, norm_neg,
      show (pdapInitState (α := α) NT).lam = 0 from rfl, totalL1Penalty_zero, mul_zero, add_zero]
  have hJK : 0 ≤ J K := finiteSubproblemObj_nonneg σ hα pto dMeas _ Svec _ _
  refine pdap_finite_iteration_bound hσ htol hLmax dMeas hJ0 hJK fun k hk ↦ ?_
  have hnot := hactive k hk
  rcases hstep k with ⟨hterm, _⟩ | hk_step
  · exact (hnot hterm).elim
  · rcases (isPdapStep_iff.mp hk_step).2 with ⟨lamHalf, hmemHalf, hminHalf, hnext⟩
    let φDual := pdapNodalScore σ pto dMeas (st k).count Svec nodes (st k).cand (st k).lam
    let cand' := pdapAugmentCandidates φDual αReg tol nodes (st k).count (st k).cand
    have hprune_eq : J (k + 1) = finiteSubproblemObj σ αReg pto dMeas _ Svec cand' lamHalf := by
      dsimp [J]; rw [hnext]
      exact finiteSubproblemObj_prune_zero_eq σ αReg pto dMeas _ Svec cand' hmemHalf
    rw [hprune_eq]
    exact pdap_strict_descent_of_not_terminates σ αReg htol.le hLmax pto dMeas Svec nodes hLbound
      (st k).count (st k).cand (isPdapRun_mem_nonneg_and_isMinOn hrun k).1 hnot hminHalf

/-- Unconditional finite termination of every `IsPdapRun` within
`⌊(Lmax * ‖dMeas‖ ^ 2) / (σ ^ 2 * tol ^ 2)⌋` iterations. -/
theorem isPdapRun_exists_termination [NeZero ndof]
    {σ αReg tol Lmax : ℝ} (hσ : 0 < σ) (hα : 0 ≤ αReg) (htol : 0 < tol) (hLmax : 0 < Lmax)
    {pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs)}
    {dMeas : EuclideanSpace ℝ (Fin Nobs)} {Svec : α → Fin ndof → ℝ} {nodes : Fin ndof → α}
    (hLbound : ∀ n i, (1 / σ ^ 2) * ‖pto (paramToSourceLM (fun _ ↦ ndof) Svec (fun _ ↦ nodes)
      (Pi.single n (Pi.single i 1)))‖ ^ 2 ≤ Lmax)
    {st : ℕ → PdapState α NT} (hrun : IsPdapRun σ αReg tol pto dMeas Svec nodes st) :
    ∃ k : ℕ, (k : ℝ) ≤ (Lmax * ‖dMeas‖ ^ 2) / (σ ^ 2 * tol ^ 2) ∧
      PdapTerminates (pdapNodalScore σ pto dMeas (st k).count Svec nodes (st k).cand
        (st k).lam) αReg tol := by
  let B : ℝ := (Lmax * ‖dMeas‖ ^ 2) / (σ ^ 2 * tol ^ 2)
  have hB_nonneg : 0 ≤ B := by positivity
  let K : ℕ := Nat.floor B + 1
  by_contra hnone; push Not at hnone
  have hactive : ∀ k < K, ¬ PdapTerminates (pdapNodalScore σ pto dMeas (st k).count Svec nodes
      (st k).cand (st k).lam) αReg tol := fun k hk ↦
    hnone k ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)).trans (Nat.floor_le hB_nonneg))
  have hbound := isPdapRun_finite_termination_bound hσ hα htol hLmax hLbound hrun hactive
  have hgt : B < (K : ℝ) := by simpa [K, B] using Nat.lt_floor_add_one B
  linarith

/-- Any terminated iterate `st k` of an `IsPdapRun` satisfies the global nodal `tol`-suboptimality
certificate against every `lamFull ∈ nonnegIntensityCone (fun _ ↦ ndof)`. -/
theorem isPdapRun_terminated_suboptimality [NeZero ndof] {σ αReg tol : ℝ}
    {pto : (Fin (NT + 1) → Fin ndof → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Nobs)}
    {dMeas : EuclideanSpace ℝ (Fin Nobs)} {Svec : α → Fin ndof → ℝ} {nodes : Fin ndof → α}
    {st : ℕ → PdapState α NT} (hrun : IsPdapRun σ αReg tol pto dMeas Svec nodes st) {k : ℕ}
    (hterm : PdapTerminates (pdapNodalScore σ pto dMeas (st k).count Svec nodes (st k).cand
      (st k).lam) αReg tol) {lamFull : Fin (NT + 1) → Fin ndof → ℝ}
    (hfull : lamFull ∈ nonnegIntensityCone (fun _ ↦ ndof)) :
    finiteSubproblemObj σ αReg pto dMeas (st k).count Svec (st k).cand (st k).lam -
        finiteSubproblemObj σ αReg pto dMeas (fun _ ↦ ndof) Svec (fun _ ↦ nodes) lamFull ≤
      tol * totalL1Penalty (fun _ ↦ ndof) lamFull := by
  rcases isPdapRun_mem_nonneg_and_isMinOn hrun k with ⟨hmem, hmin⟩
  exact pdap_termination_suboptimality_bound σ αReg tol pto dMeas _ Svec nodes _ hmem hmin
    hterm hfull

end PdapConvergence

/-! ### 4. End-to-End Two-Dimensional Campus Moving-Source Pipeline Non-Vacuity Theorem -/

section CampusPipelineWitness

/-- Joint intended-domain witness on `campusDomain2D = B(0, 100) ⊆ ℝ²` simultaneously
instantiating `κ = calibrationKappa 3` (`1 / 100`), smooth divergence-free `unitBoxWind2D`,
`ansatzSource` with `campusSourceRadius` (`25`) and `campusSourceThreshold` (`1 / 1000`),
`IsSensorBump (1 / 2) η` and bounded `spaceTimeObsCLM`, two-node Lagrange finite-element matrices
(`M.PosDef`, `K.PosSemidef`, `Vᵀ = -V`), invertible implicit-Euler forward/adjoint operators
(`NT = 2`, `dt = 1`, `τ = 0`), and a moving source at `campusCenter1` (step `0`) and
`campusCenter2` (step `1`) generating `dMeas ≠ 0` so PDAP from `pdapInitState 2` does not
terminate at `k = 0` and in one `IsPdapStep` produces a nonzero source strictly decreasing
`finiteSubproblemObj` by at least `tol ^ 2 / (2 * Lmax) > 0`. -/
theorem exists_campus_moving_source_pipeline_witness :
    let κ : ℝ := calibrationKappa 3
    let dt : ℝ := 1
    let nodes : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![campusCenter1, campusCenter2]
    let obsPts : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) := ![(1, campusCenter1), (2, campusCenter2)]
    let ηProj : Fin 4 → Fin 2 → Fin 2 → ℝ := fun idx t ↦
      if idx.1 / 2 = t.1 then Pi.single ⟨idx.1 % 2, Nat.mod_lt _ (by decide)⟩ 1 else 0
    let s0 : PdapState (EuclideanSpace ℝ (Fin 2)) 2 := pdapInitState 2
    κ = 1 / 100 ∧ ContDiff ℝ (⊤ : ℕ∞) unitBoxWind2D ∧ IsDivergenceFree unitBoxWind2D ∧
      campusCenter1 ≠ campusCenter2 ∧
      ansatzSource campusCenter1 campusSourceRadius campusSourceThreshold ≠
        ansatzSource campusCenter2 campusSourceRadius campusSourceThreshold ∧
      ∃ (hΩ_bdd : Bornology.IsBounded campusDomain2D) (hΩ_meas : MeasurableSet campusDomain2D)
        (η : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ) (hη_cont : Continuous η)
        (φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (dMeas : EuclideanSpace ℝ (Fin 4))
        (σ αReg tol : ℝ) (s1 : PdapState (EuclideanSpace ℝ (Fin 2)) 2),
        IsSensorBump (1 / 2) η ∧ ‖spaceTimeObsCLM 2 hΩ_bdd hΩ_meas hη_cont obsPts‖ ≤
          Real.sqrt (∑ i : Fin 2, ‖sensorKernelLp 2 hΩ_bdd hΩ_meas hη_cont (obsPts i)‖ ^ 2) ∧
        IsNodalLagrangeBasis campusDomain2D nodes φ ∧
        let M := massMatrix campusDomain2D φ
        let V := advectionMatrix campusDomain2D unitBoxWind2D φ
        let K := stiffnessMatrix campusDomain2D φ
        let S := supgMatrix campusDomain2D κ unitBoxWind2D φ
        let Svec := ansatzSourceDiscrete campusDomain2D φ campusSourceRadius campusSourceThreshold
        let pto := discretePtoLM M V K S dt κ 0 ηProj
        let mTrue : Fin 3 → Fin 2 → ℝ :=
          Pi.single 0 (Svec campusCenter1) + Pi.single 1 (Svec campusCenter2)
        let Lmax := pdapLipBound σ pto Svec nodes
        M.PosDef ∧ K.PosSemidef ∧ Vᵀ = -V ∧ IsUnit (forwardStepMatrix M V K S dt κ 0) ∧
        IsUnit (adjointStepMatrix M V K S dt κ 0) ∧ dMeas = pto mTrue ∧ dMeas ≠ 0 ∧
        0 < σ ∧ 0 < αReg ∧ 0 < tol ∧ 0 < tol ^ 2 / (2 * Lmax) ∧
        ¬ PdapTerminates (pdapNodalScore σ pto dMeas s0.count Svec nodes s0.cand s0.lam)
          αReg tol ∧ IsPdapStep σ αReg tol pto dMeas Svec nodes s0 s1 ∧
        s1.lam ∈ nonnegIntensityCone s1.count ∧
        paramToSourceTerm s1.count Svec s1.cand s1.lam ≠ 0 ∧
        finiteSubproblemObj σ αReg pto dMeas s1.count Svec s1.cand s1.lam ≤
          finiteSubproblemObj σ αReg pto dMeas s0.count Svec s0.cand s0.lam -
            tol ^ 2 / (2 * Lmax) := by
  intro κ dt nodes obsPts ηProj s0
  have hcamp := campusDomain2D_literal_collapse_and_repaired_sep
  have hwind := contDiff_and_isDivergenceFree_unitBoxWind2D
  obtain ⟨η, hη⟩ := exists_isSensorBump (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))
    (σ := 1 / 2) (by norm_num) (by norm_num)
  have hη_cont : Continuous η := (isSensorBump_iff.mp hη).1.continuous
  obtain ⟨φ, hbasis, hM, hK, hV_skew, hA, hSvec_ne, hstep0_zero⟩ :=
    exists_campus_two_node_basis_with_nonzero_proj
  let Svec := ansatzSourceDiscrete campusDomain2D φ campusSourceRadius campusSourceThreshold
  let pto := discretePtoLM (massMatrix campusDomain2D φ)
    (advectionMatrix campusDomain2D unitBoxWind2D φ) (stiffnessMatrix campusDomain2D φ)
    (supgMatrix campusDomain2D κ unitBoxWind2D φ) dt κ 0 ηProj
  have hAdj := isUnit_adjointStepMatrix_of_isUnit_forwardStepMatrix (massMatrix_isSymm _ _)
    (stiffnessMatrix_isSymm _ _) hA
  let mTrue : Fin 3 → Fin 2 → ℝ :=
    Pi.single 0 (Svec campusCenter1) + Pi.single 1 (Svec campusCenter2)
  let dMeas : EuclideanSpace ℝ (Fin 4) := pto mTrue
  have hdMeas_ne : dMeas ≠ 0 := fun hzero ↦ by
    have hm0 := hstep0_zero 1 mTrue fun i ↦ by
      have hi : dMeas ⟨i.1, by omega⟩ = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v ⟨i.1, by omega⟩) hzero
      change (pto mTrue) ⟨i.1, by omega⟩ = 0 at hi
      rw [discretePtoLM_apply, Fin.sum_univ_two] at hi
      have h0 : ηProj ⟨i.1, by omega⟩ 0 = Pi.single i 1 := by fin_cases i <;> rfl
      have h1 : ηProj ⟨i.1, by omega⟩ 1 = 0 := by fin_cases i <;> rfl
      rwa [h0, h1, mulVec_zero, dotProduct_zero, add_zero] at hi
    have hmTrue0 : mTrue 0 = Svec campusCenter1 := by
      dsimp [mTrue]; rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), add_zero]
    rw [hmTrue0] at hm0; exact hSvec_ne campusCenter1 hm0
  have hd_sq_pos : 0 < ‖dMeas‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdMeas_ne)
  let σ : ℝ := 1
  let αReg : ℝ := ‖dMeas‖ ^ 2 / 8
  let tol : ℝ := ‖dMeas‖ ^ 2 / 8
  have hα_pos : 0 < αReg := div_pos hd_sq_pos (by norm_num)
  have hm0_zero : paramToSourceLM s0.count Svec s0.cand s0.lam = 0 := by
    ext n i; rw [paramToSourceLM_apply, paramToSourceTerm_apply]; simp [s0, pdapInitState]
  have hy0 : pdapMisfit σ pto dMeas s0.count Svec s0.cand s0.lam = -dMeas := by
    rw [pdapMisfit_def, misfitVec_def, hm0_zero, map_zero, zero_sub]; simp [σ]
  have hsum_scores : pdapNodalScore σ pto dMeas s0.count Svec nodes s0.cand s0.lam 0 0 +
      pdapNodalScore σ pto dMeas s0.count Svec nodes s0.cand s0.lam 1 1 = ‖dMeas‖ ^ 2 := by
    rw [pdapNodalScore_apply, pdapNodalScore_apply, hy0, inner_neg_left, inner_neg_left,
      neg_neg, neg_neg, ← inner_add_right, ← map_add]
    exact real_inner_self_eq_norm_sq dMeas
  have hnot_term : ¬ PdapTerminates (pdapNodalScore σ pto dMeas s0.count Svec nodes s0.cand s0.lam)
      αReg tol := fun hterm ↦ by
    have h00 := pdapTerminates_iff.mp hterm 0 0
    have h11 := pdapTerminates_iff.mp hterm 1 1
    dsimp [αReg, tol] at h00 h11; linarith
  obtain ⟨s1, hs1_step⟩ := exists_isPdapStep σ hα_pos tol pto dMeas Svec nodes hnot_term
  let Lmax := pdapLipBound σ pto Svec nodes
  have hL_pos : 0 < Lmax := pdapLipBound_pos σ pto Svec nodes
  rcases (isPdapStep_iff.mp hs1_step).2 with ⟨lamHalf, hmemHalf, hminHalf, hs1_eq⟩
  have hs1_nonneg : s1.lam ∈ nonnegIntensityCone s1.count := by
    rw [hs1_eq]; exact pdapPruneIntensity_mem_nonneg le_rfl
  have hdesc : finiteSubproblemObj σ αReg pto dMeas s1.count Svec s1.cand s1.lam ≤
      finiteSubproblemObj σ αReg pto dMeas s0.count Svec s0.cand s0.lam -
        tol ^ 2 / (2 * Lmax) := by
    rw [hs1_eq, finiteSubproblemObj_prune_zero_eq σ αReg pto dMeas _ Svec _ hmemHalf]
    exact pdap_strict_descent_of_not_terminates σ αReg hα_pos.le hL_pos pto dMeas Svec nodes
      (le_pdapLipBound σ pto Svec nodes) s0.count s0.cand (zero_mem_nonnegIntensityCone 0)
      hnot_term hminHalf
  have hm1_ne : paramToSourceTerm s1.count Svec s1.cand s1.lam ≠ 0 := fun hm1_zero ↦ by
    have hobj0 : finiteSubproblemObj σ αReg pto dMeas s0.count Svec s0.cand s0.lam =
        (1 / (2 * σ ^ 2)) * ‖dMeas‖ ^ 2 := by
      rw [finiteSubproblemObj_def, hm0_zero, map_zero, zero_sub, norm_neg,
        show s0.lam = 0 from rfl, totalL1Penalty_zero, mul_zero, add_zero]
    have hobj1 : (1 / (2 * σ ^ 2)) * ‖dMeas‖ ^ 2 ≤
        finiteSubproblemObj σ αReg pto dMeas s1.count Svec s1.cand s1.lam := by
      rw [finiteSubproblemObj_def, paramToSourceLM_apply, hm1_zero, map_zero, zero_sub, norm_neg]
      linarith [mul_nonneg hα_pos.le (totalL1Penalty_nonneg s1.count s1.lam)]
    have hstep_pos : 0 < tol ^ 2 / (2 * Lmax) := by dsimp [tol]; positivity
    linarith
  exact ⟨calibrationKappa_three, hwind.1, hwind.2, hcamp.2.2.2.2.1, hcamp.2.2.2.2.2.2.2,
    hcamp.2.1, hcamp.1.measurableSet, η, hη_cont, φ, dMeas, σ, αReg, tol, s1, hη,
    norm_spaceTimeObsCLM_le 2 hcamp.2.1 hcamp.1.measurableSet hη_cont obsPts,
    hbasis, hM, hK, hV_skew, hA, hAdj, rfl, hdMeas_ne, zero_lt_one, hα_pos, hα_pos,
    by dsimp [tol]; positivity, hnot_term, hs1_step, hs1_nonneg, hm1_ne, hdesc⟩
end CampusPipelineWitness
end Papers.arxiv_2603_12969
