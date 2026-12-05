module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu, "Latent representation learning based model
correction and uncertainty quantification for PDEs", arXiv:2603.24948 (v1),
https://arxiv.org/abs/2603.24948v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_24948/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Benchmark 1D ODE System and Reaction-Diffusion PDE Model Correction

Formalization of the first two benchmark systems in Wenwen Zhou, Xiaodong Feng, Ling Guo, and
Hao Wu, *Latent representation learning based model correction and uncertainty quantification for
PDEs* (`arXiv:2603.24948v1`), together with their three modeling scenarios (S1, S2, S3), exact
model-discrepancy formulas, uniqueness and reconstruction-stability bounds, structural
misspecification impossibility theorems, and concrete smooth solution witnesses.

## Main declarations

* **1D Reaction ODE System** (`eq:example_ode`):
  - `Papers.arxiv_2603_24948.odeForcing`, `Papers.arxiv_2603_24948.odeTrueLambda`,
    `Papers.arxiv_2603_24948.odeMisspecLambda`: prescribed forcing `sin (3 * π * t)` and true /
    misspecified reaction parameters `1.5` and `0.2`.
  - `Papers.arxiv_2603_24948.odeTrueReaction`, `Papers.arxiv_2603_24948.odeMisspecReaction`,
    `Papers.arxiv_2603_24948.odeCorrectedReaction`,
    `Papers.arxiv_2603_24948.odeExactDiscrepancy`:
    the S1, S2, and S3 reaction models and the exact discrepancy compensating S2.
  - `Papers.arxiv_2603_24948.IsODESolution`,
    `Papers.arxiv_2603_24948.IsMisspecifiedODESolution`:
    classical solution predicates on `[0, 1]` using `HasDerivAt`.
  - `Papers.arxiv_2603_24948.odeCorrectedReaction_exactDiscrepancy`:
    exact S3 cancellation identity.
  - `Papers.arxiv_2603_24948.not_exists_lambda_misspec_eq_true_solution`:
    structural misspecification impossibility showing no constant `lam : ℝ` reconciles S2 with
    any ground-truth ODE solution.
  - `Papers.arxiv_2603_24948.odeCosProfile`, `Papers.arxiv_2603_24948.odeCosForcing`,
    `Papers.arxiv_2603_24948.odeCosProfile_isODESolution`,
    `Papers.arxiv_2603_24948.not_exists_lambda_misspec_odeCosProfile`,
    `Papers.arxiv_2603_24948.exists_isODESolution_cos`:
    concrete smooth oscillatory solution witness inhabiting `IsODESolution` and rejecting all
    constant-parameter S2 fits.
  - `Papers.arxiv_2603_24948.ode_solution_unique`: unconditional uniqueness of solutions to
    `IsODESolution f lam u₀` on `[0, 1]` via Grönwall's inequality.
  - `Papers.arxiv_2603_24948.ode_reconstructed_stability`: stability bound
    `|u t - ũ t| ≤ (ε_f + ε_φ) * t` for reconstructed trajectories from inferred forcing and
    reaction fields.
* **1D Time-Dependent Reaction-Diffusion PDE** (`eq_dr`):
  - `Papers.arxiv_2603_24948.rdDiffusivity`, `Papers.arxiv_2603_24948.rdTrueLambda`,
    `Papers.arxiv_2603_24948.rdMisspecLambda`, `Papers.arxiv_2603_24948.rdInitialCond`:
    diffusivity `D = 0.01`, true/misspecified parameters `2` and `1`, and initial profile
    `0.5 * sin^2 (π * x)`.
  - `Papers.arxiv_2603_24948.rdTrueReaction`, `Papers.arxiv_2603_24948.rdMisspecReaction`,
    `Papers.arxiv_2603_24948.rdCorrectedReaction`, `Papers.arxiv_2603_24948.rdExactDiscrepancy`:
    the S1, S2, and S3 reaction models and exact discrepancy formula `u * (2 - 3 * u)`.
  - `Papers.arxiv_2603_24948.IsReactionDiffusionSolution`: classical solution predicate on
    `[0, 1] × [0, 1]` requiring joint continuity on `[0, 1]^2`, interior spatial regularity and
    `HasDerivWithinAt` on `(0, 1) × [0, 1]`, initial profile `rdInitialCond`, and homogeneous
    Dirichlet boundaries.
  - `Papers.arxiv_2603_24948.rdInitialCond_boundary_compatible`: Dirichlet boundary compatibility,
    range bounds `[0, 1/2]`, midpoint peak `1/2`, and reflection symmetry of `rdInitialCond`.
  - `Papers.arxiv_2603_24948.hasDerivAt_rdInitialCond`,
    `Papers.arxiv_2603_24948.hasDerivAt_deriv_rdInitialCond`,
    `Papers.arxiv_2603_24948.rd_initial_time_deriv`: exact first and second spatial derivatives of
    the initial profile and resulting right-hand initial time derivative within `[0, 1]` at `t = 0`.
  - `Papers.arxiv_2603_24948.not_exists_lambda_rd_misspec_eq_true_with_forcing`,
    `Papers.arxiv_2603_24948.not_exists_lambda_rd_misspec_eq_true`: structural misspecification
    impossibility showing no constant `lam : ℝ` reconciles S2 with any S1 solution for any
    forcing `f` (and specializing to `f = 0`).
  - `Papers.arxiv_2603_24948.rdDecayingProfile`, `Papers.arxiv_2603_24948.rdDecayingForcing`,
    `Papers.arxiv_2603_24948.rdDecayingProfile_isReactionDiffusionSolution`,
    `Papers.arxiv_2603_24948.exists_isReactionDiffusionSolution_decaying`: concrete exponentially
    decaying smooth witness inhabiting `IsReactionDiffusionSolution` and the general-forcing
    impossibility theorem.

## Source correspondence

* `LVM_GP_CM_modified_version.tex`:
  - §4.1 `ODE_System`, Eq. `eq:example_ode` (`450-470`, `477-480`, `584-586`) —
    `odeForcing`, `odeTrueLambda`, `odeMisspecLambda`, `odeTrueReaction`, `odeMisspecReaction`,
    `odeCorrectedReaction`, `odeExactDiscrepancy`, `IsODESolution`, `IsMisspecifiedODESolution`,
    `odeCorrectedReaction_exactDiscrepancy`, `not_exists_lambda_misspec_eq_true_solution`,
    `odeCosProfile`, `odeCosForcing`, `odeCosProfile_isODESolution`,
    `not_exists_lambda_misspec_odeCosProfile`, `exists_isODESolution_cos`,
    `ode_solution_unique`, `ode_reconstructed_stability`.
  - §4.2 `Reaction_diffusion_equation`, Eq. `eq_dr` (`660-677`) —
    `rdDiffusivity`, `rdTrueLambda`, `rdMisspecLambda`, `rdInitialCond`, `rdTrueReaction`,
    `rdMisspecReaction`, `rdCorrectedReaction`, `rdExactDiscrepancy`,
    `IsReactionDiffusionSolution`, `rdInitialCond_boundary_compatible`,
    `hasDerivAt_rdInitialCond`, `hasDerivAt_deriv_rdInitialCond`, `rd_initial_time_deriv`,
    `not_exists_lambda_rd_misspec_eq_true_with_forcing`, `not_exists_lambda_rd_misspec_eq_true`,
    `rdDecayingProfile`, `rdDecayingForcing`, `rdDecayingProfile_isReactionDiffusionSolution`,
    `exists_isReactionDiffusionSolution_decaying`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24948

/-! ### Section 4.1: 1D Reaction ODE System -/

/-- Prescribed oscillatory forcing function `f(t) = sin(3π t)` on `ℝ`. -/
noncomputable def odeForcing (t : ℝ) : ℝ :=
  Real.sin (3 * Real.pi * t)

lemma odeForcing_def (t : ℝ) : odeForcing t = Real.sin (3 * Real.pi * t) := rfl

@[simp]
lemma odeForcing_zero : odeForcing 0 = 0 := by
  simp [odeForcing]

/-- Evaluation of `odeForcing` at `t = 1 / 6`: `sin(3π / 6) = 1`. -/
lemma odeForcing_one_sixth : odeForcing (1 / 6) = 1 := by
  rw [odeForcing]
  have harg : 3 * Real.pi * (1 / 6 : ℝ) = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two]

/-- True logistic reaction parameter `λ* = 3 / 2`. -/
noncomputable def odeTrueLambda : ℝ :=
  3 / 2

lemma odeTrueLambda_def : odeTrueLambda = 3 / 2 := rfl

/-- Fixed reaction parameter `λ = 1 / 5` used in the misspecified cosine reaction term. -/
noncomputable def odeMisspecLambda : ℝ :=
  1 / 5

lemma odeMisspecLambda_def : odeMisspecLambda = 1 / 5 := rfl

/-- Logistic reaction term `λ u (1 - u)`. -/
def odeTrueReaction (lam u : ℝ) : ℝ :=
  lam * u * (1 - u)

lemma odeTrueReaction_def (lam u : ℝ) : odeTrueReaction lam u = lam * u * (1 - u) := rfl

@[simp]
lemma odeTrueReaction_zero_left (u : ℝ) : odeTrueReaction 0 u = 0 := by
  simp [odeTrueReaction]

@[simp]
lemma odeTrueReaction_zero_right (lam : ℝ) : odeTrueReaction lam 0 = 0 := by
  simp [odeTrueReaction]

@[simp]
lemma odeTrueReaction_one_right (lam : ℝ) : odeTrueReaction lam 1 = 0 := by
  simp [odeTrueReaction]

/-- Trigonometric reaction term `λ cos(u)`. -/
noncomputable def odeMisspecReaction (lam u : ℝ) : ℝ :=
  lam * Real.cos u

lemma odeMisspecReaction_def (lam u : ℝ) : odeMisspecReaction lam u = lam * Real.cos u := rfl

@[simp]
lemma odeMisspecReaction_zero_left (u : ℝ) : odeMisspecReaction 0 u = 0 := by
  simp [odeMisspecReaction]

@[simp]
lemma odeMisspecReaction_zero_right (lam : ℝ) : odeMisspecReaction lam 0 = lam := by
  simp [odeMisspecReaction]

/-- Corrected trigonometric reaction term `(1 / 5) cos(u) + S(t)` with discrepancy field `S`. -/
noncomputable def odeCorrectedReaction (S : ℝ → ℝ) (u t : ℝ) : ℝ :=
  odeMisspecLambda * Real.cos u + S t

lemma odeCorrectedReaction_def (S : ℝ → ℝ) (u t : ℝ) :
    odeCorrectedReaction S u t = odeMisspecLambda * Real.cos u + S t := rfl

/-- Exact discrepancy `S*(t) = (3 / 2) u(t) (1 - u(t)) - (1 / 5) cos(u(t))` compensating the
misspecified cosine reaction along a trajectory `u`. -/
noncomputable def odeExactDiscrepancy (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  odeTrueReaction odeTrueLambda (u t) - odeMisspecLambda * Real.cos (u t)

lemma odeExactDiscrepancy_def (u : ℝ → ℝ) (t : ℝ) :
    odeExactDiscrepancy u t =
      odeTrueReaction odeTrueLambda (u t) - odeMisspecLambda * Real.cos (u t) := rfl

/-- Classical solution predicate on `[0, 1]` for the logistic ODE
`du/dt = f(t) + λ u(1 - u)` with initial value `u(0) = u₀`. -/
def IsODESolution (f : ℝ → ℝ) (lam u₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (f t + odeTrueReaction lam (u t)) t

@[simp]
lemma isODESolution_iff (f : ℝ → ℝ) (lam u₀ : ℝ) (u : ℝ → ℝ) :
    IsODESolution f lam u₀ u ↔
      u 0 = u₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (f t + odeTrueReaction lam (u t)) t :=
  Iff.rfl

/-- Classical solution predicate on `[0, 1]` for the misspecified ODE
`du/dt = f(t) + λ cos(u)` with initial value `u(0) = u₀`. -/
def IsMisspecifiedODESolution (f : ℝ → ℝ) (lam u₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (f t + odeMisspecReaction lam (u t)) t

@[simp]
lemma isMisspecifiedODESolution_iff (f : ℝ → ℝ) (lam u₀ : ℝ) (u : ℝ → ℝ) :
    IsMisspecifiedODESolution f lam u₀ u ↔
      u 0 = u₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (f t + odeMisspecReaction lam (u t)) t :=
  Iff.rfl

/-- Augmenting `odeCorrectedReaction` with `odeExactDiscrepancy u` recovers the logistic reaction
`odeTrueReaction odeTrueLambda (u t)` pointwise along `u`. -/
@[simp]
theorem odeCorrectedReaction_exactDiscrepancy (u : ℝ → ℝ) (t : ℝ) :
    odeCorrectedReaction (odeExactDiscrepancy u) (u t) t =
      odeTrueReaction odeTrueLambda (u t) := by
  simp [odeCorrectedReaction, odeExactDiscrepancy]

/-- Structural misspecification impossibility: no constant parameter `lam : ℝ` allows the cosine
reaction ODE `du/dt = f(t) + lam cos(u)` to share any solution `u` on `[0, 1]` with the
logistic ODE (`λ* = 3 / 2`, `f(t) = sin(3π t)`, `u(0) = 0`). -/
theorem not_exists_lambda_misspec_eq_true_solution {u : ℝ → ℝ}
    (hu : IsODESolution odeForcing odeTrueLambda 0 u) :
    ¬ ∃ lam : ℝ, IsMisspecifiedODESolution odeForcing lam 0 u := by
  rintro ⟨lam, hmiss⟩
  have hreact : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      odeTrueReaction odeTrueLambda (u t) = odeMisspecReaction lam (u t) := by
    intro t ht
    have hderiv_eq :
        odeForcing t + odeTrueReaction odeTrueLambda (u t) =
          odeForcing t + odeMisspecReaction lam (u t) :=
      (hu.2 t ht).unique (hmiss.2 t ht)
    linarith
  have hlam : lam = 0 := by
    have h0 := hreact 0 (by norm_num)
    rw [hu.1, odeTrueReaction_zero_right, odeMisspecReaction_zero_right] at h0
    exact h0.symm
  have hzero_or_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = 0 ∨ u t = 1 := by
    intro t ht
    have ht_eq := hreact t ht
    rw [hlam, odeMisspecReaction_zero_left, odeTrueReaction, odeTrueLambda] at ht_eq
    have hprod : u t * (1 - u t) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hcont : ContinuousOn u (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hu.2 t ht).continuousAt.continuousWithinAt
  have hu_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = 0 := by
    intro t ht
    rcases hzero_or_one t ht with h0 | h1
    · exact h0
    · have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (u 0) (u t) := by
        rw [hu.1, h1]
        norm_num
      have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 :=
        Set.Icc_subset_Icc_right ht.2
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        intermediate_value_Icc ht.1 (hcont.mono hsub) hhalf_mem
      rcases hzero_or_one c (hsub hc_mem) with h0 | h1' <;> linarith
  have hnhds : u =ᶠ[nhds (1 / 6 : ℝ)] fun _ ↦ (0 : ℝ) := by
    have hopen : Set.Ioo (0 : ℝ) 1 ∈ nhds (1 / 6 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hopen] with s hs
    exact hu_zero s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hderiv_zero : HasDerivAt u 0 (1 / 6) :=
    (hasDerivAt_const (1 / 6 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hnhds
  have h16_mem : (1 / 6 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hderiv_true : HasDerivAt u 1 (1 / 6) := by
    have h := hu.2 (1 / 6) h16_mem
    rwa [odeForcing_one_sixth, hu_zero (1 / 6) h16_mem, odeTrueReaction_zero_right, add_zero] at h
  have hcontr : (0 : ℝ) = 1 := hderiv_zero.unique hderiv_true
  norm_num at hcontr

/-- Smooth oscillatory trajectory `u(t) = 1 - cos(π t)` satisfying `u(0) = 0`. -/
noncomputable def odeCosProfile (t : ℝ) : ℝ :=
  1 - Real.cos (Real.pi * t)

lemma odeCosProfile_def (t : ℝ) : odeCosProfile t = 1 - Real.cos (Real.pi * t) := rfl

@[simp]
lemma odeCosProfile_zero : odeCosProfile 0 = 0 := by
  simp [odeCosProfile]

/-- Smooth forcing term `f(t) = π sin(π t) - odeTrueReaction odeTrueLambda (1 - cos(π t))`
paired with `odeCosProfile`. -/
noncomputable def odeCosForcing (t : ℝ) : ℝ :=
  Real.pi * Real.sin (Real.pi * t) - odeTrueReaction odeTrueLambda (odeCosProfile t)

lemma odeCosForcing_def (t : ℝ) :
    odeCosForcing t =
      Real.pi * Real.sin (Real.pi * t) - odeTrueReaction odeTrueLambda (odeCosProfile t) := rfl

/-- Concrete non-vacuity witness: `odeCosProfile` satisfies `IsODESolution` with forcing
`odeCosForcing`, parameter `odeTrueLambda`, and initial value `0`. -/
theorem odeCosProfile_isODESolution :
    IsODESolution odeCosForcing odeTrueLambda 0 odeCosProfile := by
  refine ⟨odeCosProfile_zero, fun t _ ↦ ?_⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * t) * Real.pi) t :=
    (Real.hasDerivAt_cos (Real.pi * t)).comp t hlin
  have hprof : HasDerivAt odeCosProfile (Real.pi * Real.sin (Real.pi * t)) t := by
    have h : HasDerivAt odeCosProfile (0 - -Real.sin (Real.pi * t) * Real.pi) t :=
      (hasDerivAt_const t (1 : ℝ)).fun_sub hcos
    convert h using 1
    ring
  convert hprof using 1
  rw [odeCosForcing]
  ring

/-- No constant parameter `lam : ℝ` satisfies `IsMisspecifiedODESolution` for `odeCosForcing`
and `odeCosProfile` with initial value `0`. -/
theorem not_exists_lambda_misspec_odeCosProfile :
    ¬ ∃ lam : ℝ, IsMisspecifiedODESolution odeCosForcing lam 0 odeCosProfile := by
  rintro ⟨lam, hmiss⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h13_mem : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h0_eq :
      odeCosForcing 0 + odeTrueReaction odeTrueLambda (odeCosProfile 0) =
        odeCosForcing 0 + odeMisspecReaction lam (odeCosProfile 0) :=
    (odeCosProfile_isODESolution.2 0 h0_mem).unique (hmiss.2 0 h0_mem)
  have hlam : lam = 0 := by
    rw [odeCosProfile_zero, odeTrueReaction_zero_right, odeMisspecReaction_zero_right] at h0_eq
    linarith
  have h13_val : odeCosProfile (1 / 3) = 1 / 2 := by
    rw [odeCosProfile]
    have harg : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
    rw [harg, Real.cos_pi_div_three]
    norm_num
  have h13_eq :
      odeCosForcing (1 / 3) + odeTrueReaction odeTrueLambda (odeCosProfile (1 / 3)) =
        odeCosForcing (1 / 3) + odeMisspecReaction lam (odeCosProfile (1 / 3)) :=
    (odeCosProfile_isODESolution.2 (1 / 3) h13_mem).unique (hmiss.2 (1 / 3) h13_mem)
  rw [hlam, odeMisspecReaction_zero_left, h13_val, odeTrueReaction, odeTrueLambda] at h13_eq
  linarith

/-- Joint existence of a smooth solution `u` to the logistic ODE with forcing `odeCosForcing`
and initial value `0` that cannot solve the cosine-reaction ODE for any constant `lam : ℝ`. -/
theorem exists_isODESolution_cos :
    ∃ u : ℝ → ℝ,
      IsODESolution odeCosForcing odeTrueLambda 0 u ∧
        ¬ ∃ lam : ℝ, IsMisspecifiedODESolution odeCosForcing lam 0 u :=
  ⟨odeCosProfile, odeCosProfile_isODESolution, not_exists_lambda_misspec_odeCosProfile⟩

/-- Unconditional uniqueness of solutions to `du/dt = f(t) + λ u(1 - u)` on `[0, 1]`:
any two solutions sharing the same initial condition agree everywhere on `[0, 1]`. -/
theorem ode_solution_unique {f : ℝ → ℝ} {lam u₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (h₁ : IsODESolution f lam u₀ u₁) (h₂ : IsODESolution f lam u₀ u₂) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, u₁ t = u₂ t := by
  have hcont₁ : ContinuousOn u₁ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (h₁.2 t ht).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn u₂ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (h₂.2 t ht).continuousAt.continuousWithinAt
  obtain ⟨C₁, hC₁⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hcont₁
  obtain ⟨C₂, hC₂⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hcont₂
  let M : ℝ := max (max C₁ C₂) 0
  have hM₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |u₁ t| ≤ M := fun t ht ↦ by
    have hle : |u₁ t| ≤ C₁ := by simpa [Real.norm_eq_abs] using hC₁ t ht
    exact le_trans hle (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |u₂ t| ≤ M := fun t ht ↦ by
    have hle : |u₂ t| ≤ C₂ := by simpa [Real.norm_eq_abs] using hC₂ t ht
    exact le_trans hle (le_trans (le_max_right _ _) (le_max_left _ _))
  let K : ℝ := |lam| * (1 + 2 * M)
  have hdiff_cont : ContinuousOn (fun t ↦ u₁ t - u₂ t) (Set.Icc (0 : ℝ) 1) :=
    hcont₁.sub hcont₂
  have hdiff_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ u₁ s - u₂ s)
        (odeTrueReaction lam (u₁ t) - odeTrueReaction lam (u₂ t)) (Set.Ici t) t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    have hsub := ((h₁.2 t ht_icc).sub (h₂.2 t ht_icc)).hasDerivWithinAt (s := Set.Ici t)
    convert hsub using 1
    ring
  have hdiff_zero : (fun t ↦ u₁ t - u₂ t) 0 = 0 := by
    simp [h₁.1, h₂.1]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖odeTrueReaction lam (u₁ t) - odeTrueReaction lam (u₂ t)‖ ≤
        K * ‖u₁ t - u₂ t‖ := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hfac : odeTrueReaction lam (u₁ t) - odeTrueReaction lam (u₂ t) =
        lam * (1 - (u₁ t + u₂ t)) * (u₁ t - u₂ t) := by
      simp only [odeTrueReaction]
      ring
    rw [hfac, abs_mul, abs_mul]
    have h12 : |1 - (u₁ t + u₂ t)| ≤ 1 + 2 * M := by
      calc |1 - (u₁ t + u₂ t)|
        _ ≤ |1| + |u₁ t + u₂ t| := abs_sub 1 (u₁ t + u₂ t)
        _ ≤ 1 + (|u₁ t| + |u₂ t|) := by
          rw [abs_one]
          gcongr
          exact abs_add_le (u₁ t) (u₂ t)
        _ ≤ 1 + (M + M) := by
          gcongr
          · exact hM₁ t ht_icc
          · exact hM₂ t ht_icc
        _ = 1 + 2 * M := by ring
    calc |lam| * |1 - (u₁ t + u₂ t)| * |u₁ t - u₂ t|
      _ ≤ |lam| * (1 + 2 * M) * |u₁ t - u₂ t| := by
        gcongr
      _ = K * |u₁ t - u₂ t| := rfl
  intro t ht
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hdiff_cont hdiff_deriv hdiff_zero hbound t ht
  exact sub_eq_zero.mp hzero

/-- Trajectory reconstruction stability on `[0, 1]`: if `u` and `uTilde` share the same initial
value at `0` and have forcing and reaction terms uniformly within `ε_f` and `ε_φ` on `[0, 1]`,
then `|u(t) - uTilde(t)| ≤ (ε_f + ε_φ) * t` for all `t ∈ [0, 1]`. -/
theorem ode_reconstructed_stability {f fTilde φ φTilde u uTilde : ℝ → ℝ} {ε_f ε_φ : ℝ}
    (h0 : u 0 = uTilde 0)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (f t + φ t) t)
    (huTilde : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt uTilde (fTilde t + φTilde t) t)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - fTilde t| ≤ ε_f)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t - φTilde t| ≤ ε_φ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |u t - uTilde t| ≤ (ε_f + ε_φ) * t := by
  have hcont_u : ContinuousOn u (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have hcont_uTilde : ContinuousOn uTilde (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (huTilde t ht).continuousAt.continuousWithinAt
  have hdiff_cont : ContinuousOn (fun t ↦ u t - uTilde t) (Set.Icc (0 : ℝ) 1) :=
    hcont_u.sub hcont_uTilde
  have hdiff_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ u s - uTilde s)
        ((f t + φ t) - (fTilde t + φTilde t)) (Set.Ici t) t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    exact ((hu t ht_icc).sub (huTilde t ht_icc)).hasDerivWithinAt
  have hinit : ‖(fun t ↦ u t - uTilde t) 0‖ ≤ 0 := by
    simp [h0]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(f t + φ t) - (fTilde t + φTilde t)‖ ≤ 0 * ‖u t - uTilde t‖ + (ε_f + ε_φ) := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    rw [zero_mul, zero_add, Real.norm_eq_abs]
    have hsplit : (f t + φ t) - (fTilde t + φTilde t) = (f t - fTilde t) + (φ t - φTilde t) := by
      ring
    rw [hsplit]
    calc |(f t - fTilde t) + (φ t - φTilde t)|
      _ ≤ |f t - fTilde t| + |φ t - φTilde t| := abs_add_le _ _
      _ ≤ ε_f + ε_φ := add_le_add (hf t ht_icc) (hφ t ht_icc)
  intro t ht
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    hdiff_cont hdiff_deriv hinit hbound t ht
  simpa [Real.norm_eq_abs, gronwallBound_K0] using hgron

/-! ### Section 4.2: 1D Time-Dependent Reaction-Diffusion PDE -/

/-- Diffusivity constant `D = 1 / 100` for the 1D reaction-diffusion PDE. -/
noncomputable def rdDiffusivity : ℝ :=
  1 / 100

lemma rdDiffusivity_def : rdDiffusivity = 1 / 100 := rfl

/-- True logistic reaction parameter `λ = 2` for the 1D reaction-diffusion PDE. -/
def rdTrueLambda : ℝ :=
  2

lemma rdTrueLambda_def : rdTrueLambda = 2 := rfl

/-- Fixed reaction parameter `λ = 1` used in the misspecified quadratic reaction term. -/
def rdMisspecLambda : ℝ :=
  1

lemma rdMisspecLambda_def : rdMisspecLambda = 1 := rfl

/-- Prescribed initial spatial profile `u₀(x) = (1 / 2) sin^2(π x)`. -/
noncomputable def rdInitialCond (x : ℝ) : ℝ :=
  (1 / 2) * (Real.sin (Real.pi * x)) ^ 2

lemma rdInitialCond_def (x : ℝ) :
    rdInitialCond x = (1 / 2) * (Real.sin (Real.pi * x)) ^ 2 := rfl

@[simp]
lemma rdInitialCond_zero : rdInitialCond 0 = 0 := by
  simp [rdInitialCond]

@[simp]
lemma rdInitialCond_one : rdInitialCond 1 = 0 := by
  simp [rdInitialCond]

/-- Midpoint evaluation of `rdInitialCond` at `x = 1 / 2`: `(1 / 2) sin^2(π / 2) = 1 / 2`. -/
lemma rdInitialCond_half : rdInitialCond (1 / 2) = 1 / 2 := by
  rw [rdInitialCond]
  have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- Logistic reaction term `λ u (1 - u)` for the reaction-diffusion PDE. -/
def rdTrueReaction (lam u : ℝ) : ℝ :=
  lam * u * (1 - u)

lemma rdTrueReaction_def (lam u : ℝ) : rdTrueReaction lam u = lam * u * (1 - u) := rfl

@[simp]
lemma rdTrueReaction_zero_left (u : ℝ) : rdTrueReaction 0 u = 0 := by
  simp [rdTrueReaction]

@[simp]
lemma rdTrueReaction_zero_right (lam : ℝ) : rdTrueReaction lam 0 = 0 := by
  simp [rdTrueReaction]

@[simp]
lemma rdTrueReaction_one_right (lam : ℝ) : rdTrueReaction lam 1 = 0 := by
  simp [rdTrueReaction]

/-- Quadratic reaction term `λ u^2` for the reaction-diffusion PDE. -/
def rdMisspecReaction (lam u : ℝ) : ℝ :=
  lam * u ^ 2

lemma rdMisspecReaction_def (lam u : ℝ) : rdMisspecReaction lam u = lam * u ^ 2 := rfl

@[simp]
lemma rdMisspecReaction_zero_left (u : ℝ) : rdMisspecReaction 0 u = 0 := by
  simp [rdMisspecReaction]

@[simp]
lemma rdMisspecReaction_zero_right (lam : ℝ) : rdMisspecReaction lam 0 = 0 := by
  simp [rdMisspecReaction]

/-- Corrected quadratic reaction term `u^2 + S(x, t)` with discrepancy field `S`. -/
def rdCorrectedReaction (S : ℝ → ℝ → ℝ) (u : ℝ) (x t : ℝ) : ℝ :=
  rdMisspecReaction rdMisspecLambda u + S x t

lemma rdCorrectedReaction_def (S : ℝ → ℝ → ℝ) (u x t : ℝ) :
    rdCorrectedReaction S u x t = rdMisspecReaction rdMisspecLambda u + S x t := rfl

/-- Exact discrepancy `2 u(1 - u) - u^2` compensating the quadratic reaction term on `[0, 1]^2`. -/
def rdExactDiscrepancy (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  rdTrueReaction rdTrueLambda (u x t) - rdMisspecReaction rdMisspecLambda (u x t)

lemma rdExactDiscrepancy_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    rdExactDiscrepancy u x t =
      rdTrueReaction rdTrueLambda (u x t) - rdMisspecReaction rdMisspecLambda (u x t) := rfl

/-- Simplified algebraic form `rdExactDiscrepancy u x t = u(x, t) * (2 - 3 u(x, t))`. -/
theorem rdExactDiscrepancy_eq (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    rdExactDiscrepancy u x t = u x t * (2 - 3 * u x t) := by
  simp only [rdExactDiscrepancy, rdTrueReaction, rdMisspecReaction, rdTrueLambda, rdMisspecLambda]
  ring

/-- Adding `rdExactDiscrepancy u x t` to `rdMisspecReaction rdMisspecLambda (u x t)` recovers
the logistic reaction `rdTrueReaction rdTrueLambda (u x t)`. -/
@[simp]
theorem rdMisspecReaction_add_rdExactDiscrepancy (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    rdMisspecReaction rdMisspecLambda (u x t) + rdExactDiscrepancy u x t =
      rdTrueReaction rdTrueLambda (u x t) := by
  simp [rdExactDiscrepancy]

/-- Equivalently, `rdCorrectedReaction` evaluated with `rdExactDiscrepancy` equals the true
reaction term. -/
@[simp]
theorem rdCorrectedReaction_exactDiscrepancy (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    rdCorrectedReaction (rdExactDiscrepancy u) (u x t) x t =
      rdTrueReaction rdTrueLambda (u x t) := by
  simp [rdCorrectedReaction]

/-- Solution predicate on `[0, 1] × [0, 1]` for the reaction-diffusion PDE
`∂_t u = D ∂_{xx} u + λ g(u) + f(x, t)`: `u` is jointly continuous on `[0, 1] × [0, 1]`,
twice spatially differentiable and time-differentiable within `[0, 1]` satisfying the PDE
for all `(x, t) ∈ (0, 1) × [0, 1]`, equals `rdInitialCond` at `t = 0`, and vanishes at
`x = 0` and `x = 1` for `t ∈ [0, 1]`. -/
def IsReactionDiffusionSolution (D lam : ℝ) (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun z ↦ u z t) x ∧
        DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x ∧
        HasDerivWithinAt (fun s ↦ u x s)
          (D * deriv (deriv (fun z ↦ u z t)) x + lam * g (u x t) + f x t)
          (Set.Icc (0 : ℝ) 1) t) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, u x 0 = rdInitialCond x) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, u 0 t = 0 ∧ u 1 t = 0)

@[simp]
lemma isReactionDiffusionSolution_iff (D lam : ℝ) (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsReactionDiffusionSolution D lam g f u ↔
      ContinuousOn (Function.uncurry u) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          DifferentiableAt ℝ (fun z ↦ u z t) x ∧
            DifferentiableAt ℝ (deriv (fun z ↦ u z t)) x ∧
            HasDerivWithinAt (fun s ↦ u x s)
              (D * deriv (deriv (fun z ↦ u z t)) x + lam * g (u x t) + f x t)
              (Set.Icc (0 : ℝ) 1) t) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, u x 0 = rdInitialCond x) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, u 0 t = 0 ∧ u 1 t = 0) :=
  Iff.rfl

/-- Boundary compatibility, bounds, midpoint maximum, and reflection symmetry of the initial
profile `rdInitialCond x = (1 / 2) * sin(π x)^2`. -/
theorem rdInitialCond_boundary_compatible :
    rdInitialCond 0 = 0 ∧
      rdInitialCond 1 = 0 ∧
      (∀ x : ℝ, 0 ≤ rdInitialCond x ∧ rdInitialCond x ≤ 1 / 2) ∧
      rdInitialCond (1 / 2) = 1 / 2 ∧
      (∀ x : ℝ, rdInitialCond (1 - x) = rdInitialCond x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [rdInitialCond]
  · simp [rdInitialCond]
  · intro x
    rw [rdInitialCond]
    constructor
    · positivity
    · have hsin_sq : (Real.sin (Real.pi * x)) ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x), sq_nonneg (Real.cos (Real.pi * x))]
      linarith
  · rw [rdInitialCond]
    have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    norm_num
  · intro x
    rw [rdInitialCond, rdInitialCond]
    have harg : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
    rw [harg, Real.sin_pi_sub]

/-- Exact first spatial derivative of the reaction-diffusion initial profile:
`d/dx [(1/2) sin^2(π x)] = (π / 2) sin(2π x)`. -/
theorem hasDerivAt_rdInitialCond (x : ℝ) :
    HasDerivAt rdInitialCond ((Real.pi / 2) * Real.sin (2 * Real.pi * x)) x := by
  have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (Real.pi * z))
      (Real.cos (Real.pi * x) * Real.pi) x :=
    (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
  have hpow : HasDerivAt (fun z : ℝ ↦ (Real.sin (Real.pi * z)) ^ 2)
      (Real.cos (Real.pi * x) * Real.pi * Real.sin (Real.pi * x) +
        Real.sin (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi)) x := by
    simp_rw [sq]
    exact hsin.fun_mul hsin
  have hfull : HasDerivAt rdInitialCond
      ((1 / 2) * (Real.cos (Real.pi * x) * Real.pi * Real.sin (Real.pi * x) +
        Real.sin (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi))) x :=
    hpow.const_mul (1 / 2)
  convert hfull using 1
  have hdouble :
      Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
  rw [hdouble]
  ring

/-- Exact second spatial derivative (spatial curvature) of the reaction-diffusion initial profile:
`d^2/dx^2 [(1/2) sin^2(π x)] = π^2 cos(2π x)`. -/
theorem hasDerivAt_deriv_rdInitialCond (x : ℝ) :
    HasDerivAt (deriv rdInitialCond) (Real.pi ^ 2 * Real.cos (2 * Real.pi * x)) x := by
  have hderiv_eq : deriv rdInitialCond = fun z ↦ (Real.pi / 2) * Real.sin (2 * Real.pi * z) :=
    funext fun z ↦ (hasDerivAt_rdInitialCond z).deriv
  rw [hderiv_eq]
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * z) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (2 * Real.pi * z))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin
  have hfull := hsin.const_mul (Real.pi / 2)
  convert hfull using 1
  ring

/-- For any solution `u` satisfying `IsReactionDiffusionSolution D lam g f u` and any interior
point `x ∈ (0, 1)`, the right-hand time derivative within `[0, 1]` at `t = 0` equals
`D * (π^2 * cos(2π x)) + λ * g(u(x, 0)) + f(x, 0)`. -/
theorem rd_initial_time_deriv {D lam : ℝ} {g : ℝ → ℝ} {f u : ℝ → ℝ → ℝ}
    (hu : IsReactionDiffusionSolution D lam g f u) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun s ↦ u x s)
      (D * (Real.pi ^ 2 * Real.cos (2 * Real.pi * x)) + lam * g (u x 0) + f x 0)
      (Set.Icc (0 : ℝ) 1) 0 := by
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have htime := (hu.2.1 x hx 0 h0_icc).2.2
  have heq0 : (fun z ↦ u z 0) =ᶠ[nhds x] rdInitialCond := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact hu.2.2.1 z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  have hderiv1_eq : deriv (fun z ↦ u z 0) =ᶠ[nhds x] deriv rdInitialCond :=
    heq0.deriv
  have hderiv2_eq : deriv (deriv (fun z ↦ u z 0)) x = deriv (deriv rdInitialCond) x :=
    hderiv1_eq.deriv.eq_of_nhds
  rwa [hderiv2_eq, (hasDerivAt_deriv_rdInitialCond x).deriv] at htime

/-- Structural misspecification impossibility for arbitrary forcing `f`: no constant parameter
`lam : ℝ` allows the quadratic-reaction PDE with `g(r) = r^2` and forcing `f` to share any
solution `u` on `[0, 1] × [0, 1]` with the logistic-reaction PDE (`D = 1 / 100`, `λ = 2`,
`g(r) = r (1 - r)`, forcing `f`). -/
theorem not_exists_lambda_rd_misspec_eq_true_with_forcing {f u : ℝ → ℝ → ℝ}
    (hu : IsReactionDiffusionSolution rdDiffusivity rdTrueLambda
      (fun r ↦ r * (1 - r)) f u) :
    ¬ ∃ lam : ℝ,
      IsReactionDiffusionSolution rdDiffusivity lam (fun r ↦ r ^ 2) f u := by
  rintro ⟨lam, hmiss⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hhalf_ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hquarter_ioo : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hhalf_icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hquarter_icc : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hu_half : u (1 / 2) 0 = 1 / 2 := by
    rw [hu.2.2.1 (1 / 2) hhalf_icc, rdInitialCond_half]
  have hu_quarter : u (1 / 4) 0 = 1 / 4 := by
    rw [hu.2.2.1 (1 / 4) hquarter_icc, rdInitialCond]
    have harg : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
    (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)) 0 h0_mem
  have h_eq_half := huniq.eq_deriv (Set.Icc (0 : ℝ) 1)
    (hu.2.1 (1 / 2) hhalf_ioo 0 h0_mem).2.2
    (hmiss.2.1 (1 / 2) hhalf_ioo 0 h0_mem).2.2
  have h_eq_quarter := huniq.eq_deriv (Set.Icc (0 : ℝ) 1)
    (hu.2.1 (1 / 4) hquarter_ioo 0 h0_mem).2.2
    (hmiss.2.1 (1 / 4) hquarter_ioo 0 h0_mem).2.2
  simp only [rdTrueLambda, hu_half, hu_quarter] at h_eq_half h_eq_quarter
  linarith

/-- Zero-forcing specialization of `not_exists_lambda_rd_misspec_eq_true_with_forcing`: no
constant parameter `lam : ℝ` allows the quadratic-reaction PDE (`g(r) = r^2`, `f = 0`) to
share any solution `u` on `[0, 1] × [0, 1]` with the logistic-reaction PDE (`D = 1 / 100`,
`λ = 2`, `g(r) = r (1 - r)`, `f = 0`). -/
theorem not_exists_lambda_rd_misspec_eq_true {u : ℝ → ℝ → ℝ}
    (hu : IsReactionDiffusionSolution rdDiffusivity rdTrueLambda
      (fun r ↦ r * (1 - r)) (fun _ _ ↦ 0) u) :
    ¬ ∃ lam : ℝ,
      IsReactionDiffusionSolution rdDiffusivity lam (fun r ↦ r ^ 2) (fun _ _ ↦ 0) u :=
  not_exists_lambda_rd_misspec_eq_true_with_forcing hu

/-- Smooth exponentially decaying profile `u(x, t) = exp(-t) * rdInitialCond x` matching the
initial profile at `t = 0` and vanishing at `x = 0` and `x = 1`. -/
noncomputable def rdDecayingProfile (x t : ℝ) : ℝ :=
  Real.exp (-t) * rdInitialCond x

lemma rdDecayingProfile_def (x t : ℝ) :
    rdDecayingProfile x t = Real.exp (-t) * rdInitialCond x := rfl

/-- Smooth forcing field `f(x, t)` calibrated so that `rdDecayingProfile` solves the logistic
reaction-diffusion PDE with diffusivity `rdDiffusivity` and parameter `rdTrueLambda`. -/
noncomputable def rdDecayingForcing (x t : ℝ) : ℝ :=
  -(Real.exp (-t) * rdInitialCond x) -
    rdDiffusivity * (Real.exp (-t) * (Real.pi ^ 2 * Real.cos (2 * Real.pi * x))) -
    rdTrueLambda * ((Real.exp (-t) * rdInitialCond x) * (1 - Real.exp (-t) * rdInitialCond x))

lemma rdDecayingForcing_def (x t : ℝ) :
    rdDecayingForcing x t =
      -(Real.exp (-t) * rdInitialCond x) -
        rdDiffusivity * (Real.exp (-t) * (Real.pi ^ 2 * Real.cos (2 * Real.pi * x))) -
        rdTrueLambda *
          ((Real.exp (-t) * rdInitialCond x) * (1 - Real.exp (-t) * rdInitialCond x)) := rfl

/-- Concrete non-vacuity witness: `rdDecayingProfile` satisfies `IsReactionDiffusionSolution`
with `D = rdDiffusivity`, `λ = rdTrueLambda`, logistic reaction `r (1 - r)`, and forcing
`rdDecayingForcing`. -/
theorem rdDecayingProfile_isReactionDiffusionSolution :
    IsReactionDiffusionSolution rdDiffusivity rdTrueLambda
      (fun r ↦ r * (1 - r)) rdDecayingForcing rdDecayingProfile := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont_init : Continuous rdInitialCond :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_rdInitialCond x).continuousAt
    have hcont : Continuous (Function.uncurry rdDecayingProfile) := by
      change Continuous fun p : ℝ × ℝ ↦ Real.exp (-p.2) * rdInitialCond p.1
      exact (Real.continuous_exp.comp continuous_snd.neg).mul (hcont_init.comp continuous_fst)
    exact hcont.continuousOn
  · intro x _ t _
    have hx_diff1 : DifferentiableAt ℝ (fun z ↦ rdDecayingProfile z t) x :=
      ((hasDerivAt_rdInitialCond x).const_mul (Real.exp (-t))).differentiableAt
    have hderiv1_eq :
        deriv (fun z ↦ rdDecayingProfile z t) = fun z ↦ Real.exp (-t) * deriv rdInitialCond z := by
      ext z
      have hdz : HasDerivAt (fun y ↦ rdDecayingProfile y t)
          (Real.exp (-t) * ((Real.pi / 2) * Real.sin (2 * Real.pi * z))) z :=
        (hasDerivAt_rdInitialCond z).const_mul (Real.exp (-t))
      rw [hdz.deriv, (hasDerivAt_rdInitialCond z).deriv]
    have hx_deriv2 :
        HasDerivAt (deriv (fun z ↦ rdDecayingProfile z t))
          (Real.exp (-t) * (Real.pi ^ 2 * Real.cos (2 * Real.pi * x))) x := by
      rw [hderiv1_eq]
      exact (hasDerivAt_deriv_rdInitialCond x).const_mul (Real.exp (-t))
    have hx_diff2 : DifferentiableAt ℝ (deriv (fun z ↦ rdDecayingProfile z t)) x :=
      hx_deriv2.differentiableAt
    have ht_deriv :
        HasDerivAt (fun s ↦ rdDecayingProfile x s) (-(Real.exp (-t) * rdInitialCond x)) t := by
      have h : HasDerivAt (fun s ↦ rdDecayingProfile x s)
          (Real.exp (-t) * -1 * rdInitialCond x) t :=
        ((hasDerivAt_neg t).exp).mul_const (rdInitialCond x)
      convert h using 1
      ring
    refine ⟨hx_diff1, hx_diff2, ?_⟩
    convert ht_deriv.hasDerivWithinAt using 1
    rw [hx_deriv2.deriv, rdDecayingProfile, rdDecayingForcing]
    ring
  · intro x _
    simp [rdDecayingProfile]
  · intro t _
    simp [rdDecayingProfile]

/-- Joint existence of a smooth solution `u` to the logistic reaction-diffusion PDE with
forcing `rdDecayingForcing` that cannot satisfy the quadratic-reaction PDE for any constant
parameter `lam : ℝ`. -/
theorem exists_isReactionDiffusionSolution_decaying :
    ∃ u : ℝ → ℝ → ℝ,
      IsReactionDiffusionSolution rdDiffusivity rdTrueLambda
        (fun r ↦ r * (1 - r)) rdDecayingForcing u ∧
        ¬ ∃ lam : ℝ,
          IsReactionDiffusionSolution rdDiffusivity lam
            (fun r ↦ r ^ 2) rdDecayingForcing u :=
  ⟨rdDecayingProfile, rdDecayingProfile_isReactionDiffusionSolution,
    not_exists_lambda_rd_misspec_eq_true_with_forcing
      rdDecayingProfile_isReactionDiffusionSolution⟩

end Papers.arxiv_2603_24948
