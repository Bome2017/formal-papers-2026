module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Ye, Xue-Xin Wei, "A Flow Matching
   Framework for Neural Representational Dissimilarity", arXiv:2609.31544 (v1),
   https://arxiv.org/abs/2609.31544v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Flow Matching Framework for Neural Representational Dissimilarity: Core Definitions

This module formalizes the core mathematical objects, flow-matching objectives, velocity
parameterizations, and dissimilarity functionals of Zeyuan Ye and Xue-Xin Wei, *A Flow Matching
Framework for Neural Representational Dissimilarity* (`arXiv:2609.31544v1`), under standard Lean
axioms.

All definitions are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
response vectors live in `EuclideanSpace ℝ ι`, Gaussian laws are represented by
`ProbabilityTheory.multivariateGaussian`, response covariances by `TauCeti.covMatrix`, and
representational dissimilarities by `InformationTheory.jeffreysDiv`.

## Main declarations

- `Papers.arxiv_2609_31544.stdGaussianSource`: shared standard Gaussian source distribution
  $\rho_0 = \mathcal{N}(0, I)$ on `EuclideanSpace ℝ ι`.
- `Papers.arxiv_2609_31544.IsInterpSchedule`, `scheduleEnergy`, `interpPath`, `interpVel`,
  `interpLaw`: continuously differentiable interpolation schedules $(\alpha_t, \beta_t)$,
  schedule derivative energy $K_\beta = \int_0^1 \dot\beta_t^2 \, dt$, linear stochastic
  interpolant paths, target velocities, and marginal probability paths.
- `Papers.arxiv_2609_31544.condFmLoss`, `fmLoss`, `fmLoss_eq_sum`,
  `fmLoss_le_iff_forall_cond`: condition-specific and population flow-matching objectives and
  categorical conditionwise minimization equivalence.
- `Papers.arxiv_2609_31544.flowJeffreys`, `flowJeffreysReal`, `mcJeffreys`: population and
  Monte Carlo Jeffreys representational dissimilarities.
- `Papers.arxiv_2609_31544.transVel`, `centeringMatrix`, `IsCenteredVec`, `cosineDist`,
  `corrDist`, `pooledCov`, `centeredAffineVel`, `affineMeanGram`, `similarityVel`,
  `geomTemplateSource`: constrained velocity classes, feature-centering projector, pooled
  within-condition covariance, mean-identification Gram matrix, similarity generator velocity, and
  geometric-template source law.

## Source correspondence

- `representational_flow_matching_arxiv.tex`:
  - Section 3: `\label{eq:flow-ode}`,
    `\label{eq:mc-jeffreys}`.
  - Section 4: `\label{tab:constraints}`.
  - Appendix A: `\label{eq:fm-loss-condition-decomposition}`,
    `\label{prop:app-fm-geometric}`.
  - Appendix C: `\label{eq:geom-source}`, `\label{eq:similarity}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability InformationTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

/-! ### 1. Source distribution, interpolation schedules, and stochastic interpolants -/

section StandardGaussianSource

/-- The shared standard Gaussian source distribution $\rho_0 = \mathcal{N}(0, I)$ on
`EuclideanSpace ℝ ι`. -/
def stdGaussianSource (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian 0 (1 : Matrix ι ι ℝ)

lemma stdGaussianSource_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    stdGaussianSource ι = multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `stdGaussianSource ι` coincides with `ProbabilityTheory.stdGaussian`. -/
theorem stdGaussianSource_eq_stdGaussian :
    stdGaussianSource ι = stdGaussian (EuclideanSpace ℝ ι) :=
  multivariateGaussian_zero_one

instance instIsProbabilityMeasureStdGaussianSource :
    IsProbabilityMeasure (stdGaussianSource ι) := by
  rw [stdGaussianSource_eq_stdGaussian]
  infer_instance

/-- The standard Gaussian source has zero mean. -/
@[simp]
theorem integral_id_stdGaussianSource :
    ∫ x, x ∂stdGaussianSource ι = 0 := by
  rw [stdGaussianSource_def, integral_id_multivariateGaussian]

/-- The standard Gaussian source has finite second moments (`MemLp id 2`). -/
theorem memLp_two_id_stdGaussianSource :
    MemLp id 2 (stdGaussianSource ι) := by
  rw [stdGaussianSource_def]
  exact IsGaussian.memLp_two_id

/-- The standard Gaussian source has identity covariance matrix. -/
@[simp]
theorem covMatrix_stdGaussianSource :
    TauCeti.covMatrix (stdGaussianSource ι) = (1 : Matrix ι ι ℝ) := by
  ext i j
  rw [TauCeti.covMatrix_apply, stdGaussianSource_def]
  exact covariance_eval_multivariateGaussian (μ := 0)
    (Matrix.PosDef.one (n := ι) (R := ℝ)).posSemidef i j

end StandardGaussianSource

section Schedules

/-- Predicate for a continuously differentiable flow-matching interpolation schedule pair
$(\alpha_t, \beta_t)$ satisfying $(\alpha_0, \beta_0) = (1, 0)$ and
$(\alpha_1, \beta_1) = (0, 1)$. -/
def IsInterpSchedule (α β : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 α ∧ ContDiff ℝ 1 β ∧ α 0 = 1 ∧ α 1 = 0 ∧ β 0 = 0 ∧ β 1 = 1

lemma isInterpSchedule_def (α β : ℝ → ℝ) :
    IsInterpSchedule α β =
      (ContDiff ℝ 1 α ∧ ContDiff ℝ 1 β ∧ α 0 = 1 ∧ α 1 = 0 ∧ β 0 = 0 ∧ β 1 = 1) := by rfl

@[simp, grind =]
theorem isInterpSchedule_iff {α β : ℝ → ℝ} :
    IsInterpSchedule α β ↔
      ContDiff ℝ 1 α ∧ ContDiff ℝ 1 β ∧ α 0 = 1 ∧ α 1 = 0 ∧ β 0 = 0 ∧ β 1 = 1 := by rfl

/-- Left component smoothness of an interpolation schedule. -/
theorem IsInterpSchedule.contDiff_left {α β : ℝ → ℝ} (h : IsInterpSchedule α β) :
    ContDiff ℝ 1 α := h.1

/-- Right component smoothness of an interpolation schedule. -/
theorem IsInterpSchedule.contDiff_right {α β : ℝ → ℝ} (h : IsInterpSchedule α β) :
    ContDiff ℝ 1 β := h.2.1

/-- Continuity of the source schedule $\alpha$. -/
theorem IsInterpSchedule.continuous_left {α β : ℝ → ℝ} (h : IsInterpSchedule α β) :
    Continuous α := h.1.continuous

/-- Continuity of the target schedule $\beta$. -/
theorem IsInterpSchedule.continuous_right {α β : ℝ → ℝ} (h : IsInterpSchedule α β) :
    Continuous β := h.2.1.continuous

/-- Continuity of $\dot\alpha_t$. -/
theorem IsInterpSchedule.continuous_deriv_left {α β : ℝ → ℝ} (h : IsInterpSchedule α β) :
    Continuous (deriv α) := h.1.continuous_deriv le_rfl

/-- Continuity of $\dot\beta_t$. -/
theorem IsInterpSchedule.continuous_deriv_right {α β : ℝ → ℝ} (h : IsInterpSchedule α β) :
    Continuous (deriv β) := h.2.1.continuous_deriv le_rfl

/-- The linear interpolation schedule $\alpha_t = 1 - t$, $\beta_t = t$ satisfies
`IsInterpSchedule`. -/
theorem isInterpSchedule_linear :
    IsInterpSchedule (fun t : ℝ ↦ 1 - t) (fun t : ℝ ↦ t) :=
  ⟨contDiff_const.sub contDiff_id, contDiff_id, by norm_num, by norm_num, rfl, rfl⟩

/-- The cosine interpolation schedule $\alpha_t = \cos(\pi t / 2)$, $\beta_t = \sin(\pi t / 2)$
satisfies `IsInterpSchedule`. -/
theorem isInterpSchedule_cosine :
    IsInterpSchedule (fun t : ℝ ↦ Real.cos (Real.pi / 2 * t))
      (fun t : ℝ ↦ Real.sin (Real.pi / 2 * t)) := by
  refine ⟨Real.contDiff_cos.comp (contDiff_const.mul contDiff_id),
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), ?_, ?_, ?_, ?_⟩
  · simp
  · simp [Real.cos_pi_div_two]
  · simp
  · simp [Real.sin_pi_div_two]

/-- Schedule derivative energy $K_\beta = \int_0^1 \dot\beta_t^2 \, dt$. -/
def scheduleEnergy (β : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv β t ^ 2

lemma scheduleEnergy_def (β : ℝ → ℝ) :
    scheduleEnergy β = ∫ t in (0 : ℝ)..1, deriv β t ^ 2 := by rfl

/-- Schedule derivative energy is always nonnegative. -/
theorem scheduleEnergy_nonneg (β : ℝ → ℝ) : 0 ≤ scheduleEnergy β :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- The linear schedule $\beta_t = t$ has unit schedule energy $K_\beta = 1$. -/
@[simp]
theorem scheduleEnergy_id : scheduleEnergy (fun t : ℝ ↦ t) = 1 := by
  simp [scheduleEnergy_def]

/-- Every continuously differentiable schedule with $\beta_0 = 0$ and $\beta_1 = 1$ satisfies
$1 \le K_\beta$. -/
theorem one_le_scheduleEnergy {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (hβ0 : β 0 = 0)
    (hβ1 : β 1 = 1) : 1 ≤ scheduleEnergy β := by
  have hcont : Continuous (deriv β) := hβ.continuous_deriv le_rfl
  have hint_sq : IntervalIntegrable (fun t ↦ deriv β t ^ 2) volume 0 1 :=
    (hcont.pow 2).intervalIntegrable 0 1
  have hint_d : IntervalIntegrable (deriv β) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, deriv β t = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ (hβ.differentiable one_ne_zero).differentiableAt) hint_d, hβ1, hβ0, sub_zero]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (deriv β t - 1) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : (∫ t in (0 : ℝ)..1, (deriv β t - 1) ^ 2) = scheduleEnergy β - 1 := by
    have hfun : (fun t : ℝ ↦ (deriv β t - 1) ^ 2) =
        fun t ↦ (deriv β t ^ 2 - 2 * deriv β t) + 1 := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_add (hint_sq.sub (hint_d.const_mul 2))
      intervalIntegrable_const, intervalIntegral.integral_sub hint_sq (hint_d.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hftc,
      scheduleEnergy_def]
    simp only [sub_zero, one_smul]
    ring
  linarith

/-- Under `IsInterpSchedule α β`, the schedule derivative energy is strictly positive. -/
theorem IsInterpSchedule.scheduleEnergy_pos {α β : ℝ → ℝ} (h : IsInterpSchedule α β) :
    0 < scheduleEnergy β :=
  lt_of_lt_of_le zero_lt_one (one_le_scheduleEnergy h.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

end Schedules

section InterpolantPaths

variable {ι : Type*}

/-- Linear stochastic interpolant path $X_t = \alpha_t x_0 + \beta_t x_1$. -/
def interpPath (α β : ℝ → ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  α t • x₀ + β t • x₁

lemma interpPath_def (α β : ℝ → ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) (t : ℝ) :
    interpPath α β x₀ x₁ t = α t • x₀ + β t • x₁ := by rfl

@[simp, grind =]
theorem interpPath_apply (α β : ℝ → ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) (t : ℝ) :
    interpPath α β x₀ x₁ t = α t • x₀ + β t • x₁ := by rfl

/-- Target instantaneous velocity $U_t = \dot\alpha_t x_0 + \dot\beta_t x_1$ along the linear
interpolant path. -/
def interpVel (α β : ℝ → ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  deriv α t • x₀ + deriv β t • x₁

lemma interpVel_def (α β : ℝ → ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) (t : ℝ) :
    interpVel α β x₀ x₁ t = deriv α t • x₀ + deriv β t • x₁ := by rfl

@[simp, grind =]
theorem interpVel_apply (α β : ℝ → ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) (t : ℝ) :
    interpVel α β x₀ x₁ t = deriv α t • x₀ + deriv β t • x₁ := by rfl

/-- Marginal probability law $p_{c, t} = (\phi_t)_\# (\rho_0 \otimes p_c)$ of $X_t^{(c)}$ under
independent draws $X_0 \sim \rho_0$ and $X_1^{(c)} \sim p_c$. -/
def interpLaw (ρ₀ p_c : Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ) (t : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  (ρ₀.prod p_c).map (fun z ↦ interpPath α β z.1 z.2 t)

lemma interpLaw_def (ρ₀ p_c : Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ) (t : ℝ) :
    interpLaw ρ₀ p_c α β t = (ρ₀.prod p_c).map (fun z ↦ interpPath α β z.1 z.2 t) := by rfl

/-- Under an interpolation schedule and probability law $p_c$, the marginal path law at
$t = 0$ equals $\rho_0$. -/
theorem interpLaw_zero {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p_c]
    {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β) :
    interpLaw ρ₀ p_c α β 0 = ρ₀ := by
  rcases hsched with ⟨_, _, hα0, _, hβ0, _⟩
  have hfun : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ interpPath α β z.1 z.2 0) =
      Prod.fst := by
    ext z i
    simp [interpPath_apply, hα0, hβ0]
  rw [interpLaw_def, hfun, Measure.map_fst_prod, measure_univ, one_smul]

/-- Under an interpolation schedule, probability law $\rho_0$, and `SFinite` law $p_c$, the
marginal path law at $t = 1$ equals $p_c$. -/
theorem interpLaw_one {ρ₀ p_c : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ₀]
    [SFinite p_c] {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β) :
    interpLaw ρ₀ p_c α β 1 = p_c := by
  rcases hsched with ⟨_, _, _, hα1, _, hβ1⟩
  have hfun : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ interpPath α β z.1 z.2 1) =
      Prod.snd := by
    ext z i
    simp [interpPath_apply, hα1, hβ1]
  rw [interpLaw_def, hfun, Measure.map_snd_prod, measure_univ, one_smul]

end InterpolantPaths

/-! ### 2. Population Flow-Matching Objective and Conditionwise Decomposition -/

section FlowMatchingObjective

variable {C ι : Type*} [Fintype ι]

/-- Condition-specific population flow-matching regression loss $\mathcal{L}_{\mathrm{FM}, c}(v_c)$
under independent source $X_0 \sim \rho_0$, response $X_1^{(c)} \sim p_c$, and uniform flow time
$t \in [0, 1]$. Here `v_c t x` denotes the velocity at flow time `t` and state `x`. -/
def condFmLoss (ρ₀ p_c : Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ)
    (v_c : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    ∫ z, ‖v_c t (interpPath α β z.1 z.2 t) - interpVel α β z.1 z.2 t‖ ^ 2 ∂(ρ₀.prod p_c)

lemma condFmLoss_def (ρ₀ p_c : Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ)
    (v_c : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    condFmLoss ρ₀ p_c α β v_c =
      ∫ t in (0 : ℝ)..1,
        ∫ z, ‖v_c t (interpPath α β z.1 z.2 t) - interpVel α β z.1 z.2 t‖ ^ 2 ∂(ρ₀.prod p_c) :=
  by rfl

/-- Global population flow-matching regression objective $\mathcal{L}_{\mathrm{FM}}(v) =
\mathbb{E}_{C \sim \pi}[\mathcal{L}_{\mathrm{FM}, C}(v_C)]$. -/
def fmLoss [MeasurableSpace C] (π : Measure C) (ρ₀ : Measure (EuclideanSpace ℝ ι))
    (p : C → Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ)
    (v : C → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  ∫ c, condFmLoss ρ₀ (p c) α β (v c) ∂π

lemma fmLoss_def [MeasurableSpace C] (π : Measure C) (ρ₀ : Measure (EuclideanSpace ℝ ι))
    (p : C → Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ)
    (v : C → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    fmLoss π ρ₀ p α β v = ∫ c, condFmLoss ρ₀ (p c) α β (v c) ∂π := by rfl

/-- Categorical condition decomposition of the population flow-matching objective. -/
theorem fmLoss_eq_sum [Fintype C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (ρ₀ : Measure (EuclideanSpace ℝ ι))
    (p : C → Measure (EuclideanSpace ℝ ι)) (α β : ℝ → ℝ)
    (v : C → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    fmLoss π ρ₀ p α β v = ∑ c : C, π.real {c} * condFmLoss ρ₀ (p c) α β (v c) := by
  rw [fmLoss_def, integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

/-- Conditionwise separation of global flow-matching minimization for decoupled condition-specific
parameter classes under positive condition weights $\pi(\{c\}) > 0$. -/
theorem fmLoss_le_iff_forall_cond [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsFiniteMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {P : C → Type*} {S : ∀ c, Set (P c)}
    (vel : ∀ c, P c → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {ρ₀ : Measure (EuclideanSpace ℝ ι)} {p : C → Measure (EuclideanSpace ℝ ι)} {α β : ℝ → ℝ}
    {θ₀ : ∀ c, P c} (hθ₀ : ∀ c, θ₀ c ∈ S c) :
    (∀ θ : ∀ c, P c, (∀ c, θ c ∈ S c) →
      fmLoss π ρ₀ p α β (fun c ↦ vel c (θ₀ c)) ≤ fmLoss π ρ₀ p α β (fun c ↦ vel c (θ c))) ↔
    (∀ c : C, ∀ η ∈ S c,
      condFmLoss ρ₀ (p c) α β (vel c (θ₀ c)) ≤ condFmLoss ρ₀ (p c) α β (vel c η)) := by
  classical
  cases nonempty_fintype C
  constructor
  · intro hmin c η hη
    let θ : ∀ d, P d := Function.update θ₀ c η
    have hθ : ∀ d, θ d ∈ S d := fun d ↦ by
      by_cases hd : d = c
      · subst hd; simpa [θ] using hη
      · simpa [θ, hd] using hθ₀ d
    have hle := hmin θ hθ
    rw [fmLoss_eq_sum, fmLoss_eq_sum] at hle
    have hsub : 0 ≤ ∑ d : C, π.real {d} *
        (condFmLoss ρ₀ (p d) α β (vel d (θ d)) - condFmLoss ρ₀ (p d) α β (vel d (θ₀ d))) := by
      simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] using hle
    have hsingle : (∑ d : C, π.real {d} *
        (condFmLoss ρ₀ (p d) α β (vel d (θ d)) - condFmLoss ρ₀ (p d) α β (vel d (θ₀ d)))) =
        π.real {c} *
          (condFmLoss ρ₀ (p c) α β (vel c η) - condFmLoss ρ₀ (p c) α β (vel c (θ₀ c))) := by
      rw [Finset.sum_eq_single c]
      · simp [θ]
      · intro d _ hdc; simp [θ, hdc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [hsingle] at hsub
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsub (hπ c))
  · intro hcond θ hθ
    rw [fmLoss_eq_sum, fmLoss_eq_sum]
    exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hcond c (θ c) (hθ c)) (hπ c).le

end FlowMatchingObjective

/-! ### 3. Jeffreys Representational Dissimilarity and Monte Carlo Estimator -/

section JeffreysDissimilarity

variable {C Ω : Type*}

/-- Extended-nonnegative representational distance $D_{\mathcal{V}}(a, b) =
D_{\mathrm{KL}}(q_a \Vert q_b) + D_{\mathrm{KL}}(q_b \Vert q_a)$ between fitted distributions. -/
def flowJeffreys [MeasurableSpace Ω] (q : C → Measure Ω) (a b : C) : ℝ≥0∞ :=
  jeffreysDiv (q a) (q b)

lemma flowJeffreys_def [MeasurableSpace Ω] (q : C → Measure Ω) (a b : C) :
    flowJeffreys q a b = jeffreysDiv (q a) (q b) := by rfl

@[simp, grind =]
theorem flowJeffreys_apply [MeasurableSpace Ω] (q : C → Measure Ω) (a b : C) :
    flowJeffreys q a b = jeffreysDiv (q a) (q b) := by rfl

/-- Real-valued representational distance $(D_{\mathcal{V}}(a, b)).\mathrm{toReal}$ between fitted
distributions. -/
def flowJeffreysReal [MeasurableSpace Ω] (q : C → Measure Ω) (a b : C) : ℝ :=
  (jeffreysDiv (q a) (q b)).toReal

lemma flowJeffreysReal_def [MeasurableSpace Ω] (q : C → Measure Ω) (a b : C) :
    flowJeffreysReal q a b = (jeffreysDiv (q a) (q b)).toReal := by rfl

@[simp, grind =]
theorem flowJeffreysReal_apply [MeasurableSpace Ω] (q : C → Measure Ω) (a b : C) :
    flowJeffreysReal q a b = (jeffreysDiv (q a) (q b)).toReal := by rfl

/-- Symmetry of the representational distance: $D_{\mathcal{V}}(a, b) = D_{\mathcal{V}}(b, a)$. -/
theorem flowJeffreysReal_symm [MeasurableSpace Ω] (q : C → Measure Ω) (a b : C) :
    flowJeffreysReal q a b = flowJeffreysReal q b a := by
  rw [flowJeffreysReal_def, flowJeffreysReal_def, jeffreysDiv_comm]

/-- Nonnegativity of the real-valued representational distance. -/
theorem flowJeffreysReal_nonneg [MeasurableSpace Ω] (q : C → Measure Ω) (a b : C) :
    0 ≤ flowJeffreysReal q a b :=
  ENNReal.toReal_nonneg

/-- Vanishing on identical conditions: $D_{\mathcal{V}}(a, a) = 0$. -/
theorem flowJeffreysReal_self [MeasurableSpace Ω] (q : C → Measure Ω) (a : C)
    [SigmaFinite (q a)] :
    flowJeffreysReal q a a = 0 := by
  rw [flowJeffreysReal_def, jeffreysDiv_self, ENNReal.toReal_zero]

/-- Empirical `M`-sample Monte Carlo Jeffreys divergence estimator $\widehat{D}_{\mathcal{V}}(a, b)$
constructed from log-densities `logqa`, `logqb` and endpoint draws `xa`, `xb : Fin M → Ω`. -/
def mcJeffreys {M : ℕ} (logqa logqb : Ω → ℝ) (xa xb : Fin M → Ω) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, (logqa (xa i) - logqb (xa i)) +
    (M : ℝ)⁻¹ * ∑ i : Fin M, (logqb (xb i) - logqa (xb i))

lemma mcJeffreys_def {M : ℕ} (logqa logqb : Ω → ℝ) (xa xb : Fin M → Ω) :
    mcJeffreys logqa logqb xa xb =
      (M : ℝ)⁻¹ * ∑ i : Fin M, (logqa (xa i) - logqb (xa i)) +
        (M : ℝ)⁻¹ * ∑ i : Fin M, (logqb (xb i) - logqa (xb i)) := by rfl

end JeffreysDissimilarity

/-! ### 4. Constrained Velocity Classes, Projectors, and Geometric Templates -/

section TranslationAndCosine

variable {ι : Type*}

/-- State-independent translation velocity $v_c(x, t) = \dot\beta_t b_c$. -/
def transVel (β : ℝ → ℝ) (b_c : EuclideanSpace ℝ ι) (t : ℝ) (_x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  deriv β t • b_c

lemma transVel_def (β : ℝ → ℝ) (b_c : EuclideanSpace ℝ ι) :
    transVel β b_c = fun t _x ↦ deriv β t • b_c := by rfl

@[simp, grind =]
theorem transVel_apply (β : ℝ → ℝ) (b_c : EuclideanSpace ℝ ι) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    transVel β b_c t x = deriv β t • b_c := by rfl

/-- Predicate $\mathbf{1}^\top b = \sum_i b_i = 0$ defining centered vectors in
`EuclideanSpace ℝ ι`. -/
def IsCenteredVec [Fintype ι] (b : EuclideanSpace ℝ ι) : Prop :=
  ∑ i : ι, b i = 0

lemma isCenteredVec_def [Fintype ι] (b : EuclideanSpace ℝ ι) :
    IsCenteredVec b = (∑ i : ι, b i = 0) := by rfl

@[simp, grind =]
theorem isCenteredVec_iff [Fintype ι] {b : EuclideanSpace ℝ ι} :
    IsCenteredVec b ↔ ∑ i : ι, b i = 0 := by rfl

/-- Cosine distance $1 - \frac{\langle u, v \rangle}{\|u\| \|v\|}$ on `EuclideanSpace ℝ ι`. -/
def cosineDist [Fintype ι] (u v : EuclideanSpace ℝ ι) : ℝ :=
  1 - ⟪u, v⟫ / (‖u‖ * ‖v‖)

lemma cosineDist_def [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    cosineDist u v = 1 - ⟪u, v⟫ / (‖u‖ * ‖v‖) := by rfl

end TranslationAndCosine

section VelocityClasses

/-- Feature-centering orthogonal projector matrix $H = I - \mathbf{1}\mathbf{1}^\top / d$ on `ι`. -/
def centeringMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ : ι ↦ (1 : ℝ))

lemma centeringMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    centeringMatrix ι = 1 - (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp]
theorem centeringMatrix_transpose : (centeringMatrix ι)ᵀ = centeringMatrix ι := by
  ext i j
  by_cases h : i = j <;> simp [centeringMatrix_def, h, eq_comm]

/-- The centering matrix $H$ is symmetric. -/
theorem isSymm_centeringMatrix : (centeringMatrix ι).IsSymm :=
  centeringMatrix_transpose

/-- Over `ℝ`, the centering matrix $H$ is Hermitian. -/
theorem isHermitian_centeringMatrix : (centeringMatrix ι).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_centeringMatrix (ι := ι)

/-- On any nonempty coordinate index type `ι`, $H^2 = H$. -/
theorem centeringMatrix_mul_self [Nonempty ι] :
    centeringMatrix ι * centeringMatrix ι = centeringMatrix ι := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [centeringMatrix_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (∑ x : ι, (1 : Matrix ι ι ℝ) i x * (1 : Matrix ι ι ℝ) x j) =
      (1 : Matrix ι ι ℝ) i j := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (Matrix.one_mul (1 : Matrix ι ι ℝ)) i) j
  have hrow : (∑ x : ι, (1 : Matrix ι ι ℝ) i x) = 1 := by simp [Matrix.one_apply]
  have hcol : (∑ x : ι, (1 : Matrix ι ι ℝ) x j) = 1 := by simp [Matrix.one_apply]
  rw [h1, hrow, hcol]
  field_simp [hd]
  ring

/-- Action of `(centeringMatrix ι).toEuclideanLin` on coordinates: $(H x)_i = x_i - \bar x$. -/
theorem centeringMatrix_toEuclideanLin_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    (centeringMatrix ι).toEuclideanLin x i =
      x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, x j := by
  simp only [centeringMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (∑ j : ι, (1 : Matrix ι ι ℝ) i j * x.ofLp j) = x.ofLp i := by
    simp [Matrix.one_apply]
  rw [h1]

/-- Self-adjointness of `(centeringMatrix ι).toEuclideanLin` with respect to the Euclidean inner
product. -/
theorem inner_centeringMatrix_toEuclideanLin (u v : EuclideanSpace ℝ ι) :
    ⟪(centeringMatrix ι).toEuclideanLin u, v⟫ =
      ⟪u, (centeringMatrix ι).toEuclideanLin v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsymm : centeringMatrix ι j i = centeringMatrix ι i j :=
    congr_fun (congr_fun centeringMatrix_transpose i) j
  rw [hsymm]
  ring

/-- For `[Nonempty ι]`, `H x` is always a centered vector ($\mathbf{1}^\top H x = 0$). -/
theorem isCenteredVec_centeringMatrix_apply [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    IsCenteredVec ((centeringMatrix ι).toEuclideanLin x) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isCenteredVec_iff]
  simp_rw [centeringMatrix_toEuclideanLin_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, sub_self]

/-- Characterization: for `[Nonempty ι]`, a vector `b` satisfies `IsCenteredVec b` iff `H b = b`. -/
theorem centeringMatrix_toEuclideanLin_eq_self_iff [Nonempty ι] {b : EuclideanSpace ℝ ι} :
    (centeringMatrix ι).toEuclideanLin b = b ↔ IsCenteredVec b := by
  constructor
  · intro hb; rw [← hb]; exact isCenteredVec_centeringMatrix_apply b
  · intro hb; ext i; rw [centeringMatrix_toEuclideanLin_apply, isCenteredVec_iff.mp hb]
    ring

/-- Pearson correlation distance $1 - \frac{\langle H u, H v \rangle}{\|H u\| \|H v\|}$ on
`EuclideanSpace ℝ ι`. -/
def corrDist (u v : EuclideanSpace ℝ ι) : ℝ :=
  cosineDist ((centeringMatrix ι).toEuclideanLin u) ((centeringMatrix ι).toEuclideanLin v)

lemma corrDist_def (u v : EuclideanSpace ℝ ι) :
    corrDist u v =
      cosineDist ((centeringMatrix ι).toEuclideanLin u) ((centeringMatrix ι).toEuclideanLin v) :=
  by rfl

end VelocityClasses

section PooledCovariance

/-- Pooled within-condition covariance matrix $\Sigma_{\mathrm{pool}} =
\mathbb{E}_{C \sim \pi}[\Sigma_C]$. -/
def pooledCov {C ι : Type*} [MeasurableSpace C] (π : Measure C)
    (p : C → Measure (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ c, TauCeti.covMatrix (p c) i j ∂π

lemma pooledCov_def {C ι : Type*} [MeasurableSpace C] (π : Measure C)
    (p : C → Measure (EuclideanSpace ℝ ι)) :
    pooledCov π p = Matrix.of fun i j ↦ ∫ c, TauCeti.covMatrix (p c) i j ∂π := by rfl

@[simp, grind =]
theorem pooledCov_apply {C ι : Type*} [MeasurableSpace C] (π : Measure C)
    (p : C → Measure (EuclideanSpace ℝ ι)) (i j : ι) :
    pooledCov π p i j = ∫ c, TauCeti.covMatrix (p c) i j ∂π := by rfl

/-- Finite-categorical expansion $\Sigma_{\mathrm{pool}} = \sum_c \pi(c) \Sigma_c$. -/
theorem pooledCov_eq_sum {C ι : Type*} [Fintype C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (π : Measure C) [IsFiniteMeasure π] (p : C → Measure (EuclideanSpace ℝ ι)) :
    pooledCov π p = ∑ c : C, π.real {c} • TauCeti.covMatrix (p c) := by
  ext i j
  rw [pooledCov_apply, integral_fintype Integrable.of_finite]
  simp [Matrix.sum_apply, smul_eq_mul]

/-- The pooled covariance matrix is symmetric / Hermitian. -/
theorem isHermitian_pooledCov {C ι : Type*} [MeasurableSpace C] (π : Measure C)
    (p : C → Measure (EuclideanSpace ℝ ι)) :
    (pooledCov π p).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, pooledCov_apply]
  exact integral_congr_ae (.of_forall fun c ↦ TauCeti.covMatrix_apply_comm (p c) j i)

/-- Under integrable entrywise covariances and `∀ c, MemLp id 2 (p c)` on finite measures,
`pooledCov π p` is positive semidefinite. -/
theorem posSemidef_pooledCov {C ι : Type*} [Fintype ι] [MeasurableSpace C] (π : Measure C)
    (p : C → Measure (EuclideanSpace ℝ ι)) [∀ c, IsFiniteMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c))
    (hint : ∀ i j, Integrable (fun c ↦ TauCeti.covMatrix (p c) i j) π) :
    (pooledCov π p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_pooledCov π p, fun v ↦ ?_⟩
  have hfun : ∀ c, 0 ≤ star v ⬝ᵥ (TauCeti.covMatrix (p c)).mulVec v := fun c ↦
    (TauCeti.posSemidef_covMatrix (p c) (hp c)).dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hfun ⊢
  have heq : v ⬝ᵥ (pooledCov π p).mulVec v =
      ∫ c, v ⬝ᵥ (TauCeti.covMatrix (p c)).mulVec v ∂π := by
    simp only [dotProduct, Matrix.mulVec, pooledCov_apply, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun x _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun y _ ↦
        ((hint x y).mul_const (v y)).const_mul (v x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun y _ ↦
      ((hint x y).mul_const (v y)).const_mul (v x)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_const_mul, integral_mul_const]
  rw [heq]
  exact integral_nonneg hfun

end PooledCovariance

section AffineAndTemplateVelocities

variable {U ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Centered affine velocity field $v_c(x, t) = \dot\beta_t b_c + A_t (x - \beta_t b_c)$. -/
def centeredAffineVel (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ) (b_c : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  deriv β t • b_c + (A t).toEuclideanLin (x - β t • b_c)

lemma centeredAffineVel_def (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ) (b_c : EuclideanSpace ℝ ι) :
    centeredAffineVel β A b_c =
      fun t x ↦ deriv β t • b_c + (A t).toEuclideanLin (x - β t • b_c) := by rfl

@[simp, grind =]
theorem centeredAffineVel_apply (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ) (b_c : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    centeredAffineVel β A b_c t x =
      deriv β t • b_c + (A t).toEuclideanLin (x - β t • b_c) := by rfl

/-- Mean-identification Gram matrix $G(A) = \int_0^1 (\dot\beta_t I - \beta_t A_t)^\top
(\dot\beta_t I - \beta_t A_t) \, dt$. -/
def affineMeanGram (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ t in (0 : ℝ)..1,
      ((deriv β t • (1 : Matrix ι ι ℝ) - β t • A t)ᵀ *
        (deriv β t • (1 : Matrix ι ι ℝ) - β t • A t)) i j

lemma affineMeanGram_def (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ) :
    affineMeanGram β A = Matrix.of fun i j ↦
      ∫ t in (0 : ℝ)..1,
        ((deriv β t • (1 : Matrix ι ι ℝ) - β t • A t)ᵀ *
          (deriv β t • (1 : Matrix ι ι ℝ) - β t • A t)) i j := by rfl

@[simp, grind =]
theorem affineMeanGram_apply (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ) (i j : ι) :
    affineMeanGram β A i j =
      ∫ t in (0 : ℝ)..1,
        ((deriv β t • (1 : Matrix ι ι ℝ) - β t • A t)ᵀ *
          (deriv β t • (1 : Matrix ι ι ℝ) - β t • A t)) i j := by rfl

/-- `affineMeanGram β A` is symmetric / Hermitian. -/
theorem isHermitian_affineMeanGram (β : ℝ → ℝ) (A : ℝ → Matrix ι ι ℝ) :
    (affineMeanGram β A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, affineMeanGram_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Quadratic form identity $v^\top G(A) v = \int_0^1 \|(\dot\beta_t I - \beta_t A_t) v\|^2 \, dt$
for continuously differentiable `β` and continuous `A` on $[0, 1]$. -/
theorem inner_affineMeanGram_self {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) (v : EuclideanSpace ℝ ι) :
    ⟪v, (affineMeanGram β A).toEuclideanLin v⟫ =
      ∫ t in (0 : ℝ)..1,
        ‖(deriv β t • (1 : Matrix ι ι ℝ) - β t • A t).toEuclideanLin v‖ ^ 2 := by
  set M : ℝ → Matrix ι ι ℝ := fun t ↦ deriv β t • (1 : Matrix ι ι ℝ) - β t • A t
  have hM_entry : ∀ i j, ContinuousOn (fun t ↦ M t i j) (Icc 0 1) := fun i j ↦ by
    have hAij : ContinuousOn (fun t ↦ A t i j) (Icc 0 1) :=
      ((continuous_apply j).comp
        (continuous_apply (A := fun _ : ι ↦ ι → ℝ) i)).comp_continuousOn hA
    exact (((hβ.continuous_deriv le_rfl).continuousOn).mul continuousOn_const).sub
      (hβ.continuous.continuousOn.mul hAij)
  have hprod_int : ∀ i j, Integrable (fun t ↦ ((M t)ᵀ * M t) i j) (volume.restrict (Ioc 0 1)) := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
      (((hM_entry k i).mul (hM_entry k j)).intervalIntegrable_of_Icc zero_le_one).1
  have hnorm : ∀ t, ‖(M t).toEuclideanLin v‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ((M t)ᵀ * M t) i j * v.ofLp j * v.ofLp i := fun t ↦ by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcongr : (∫ t in (0 : ℝ)..1,
      ‖(deriv β t • (1 : Matrix ι ι ℝ) - β t • A t).toEuclideanLin v‖ ^ 2) =
      ∫ t in Ioc (0 : ℝ) 1, ∑ i : ι, ∑ j : ι, ((M t)ᵀ * M t) i j * v.ofLp j * v.ofLp i := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (.of_forall hnorm)
  rw [hcongr, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
      ((hprod_int i j).mul_const (v.ofLp j)).mul_const (v.ofLp i)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, affineMeanGram_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
    ((hprod_int i j).mul_const (v.ofLp j)).mul_const (v.ofLp i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const, integral_mul_const]

/-- Similarity-group Lie-algebra velocity field
$v(x, t) = a_t + \Omega_t (x - o_t) + \lambda_t (x - o_t)$. -/
def similarityVel (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  a t + (Ω t).toEuclideanLin (x - o t) + lam t • (x - o t)

lemma similarityVel_def (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ) (lam : ℝ → ℝ) :
    similarityVel a o Ω lam =
      fun t x ↦ a t + (Ω t).toEuclideanLin (x - o t) + lam t • (x - o t) := by rfl

@[simp, grind =]
theorem similarityVel_apply (a o : ℝ → EuclideanSpace ℝ ι) (Ω : ℝ → Matrix ι ι ℝ)
    (lam : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    similarityVel a o Ω lam t x =
      a t + (Ω t).toEuclideanLin (x - o t) + lam t • (x - o t) := by rfl

/-- Geometric-template source distribution $\rho_{\mathrm{geom}, c}$ defined as the law of
$Z_c = f(U) + \varepsilon_c$ for independent $U \sim \mu_U$ and
$\varepsilon_c \sim \mathcal{N}(0, \sigma^2 I)$. -/
def geomTemplateSource [MeasurableSpace U] (μU : Measure U) (f : U → EuclideanSpace ℝ ι)
    (σ : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (μU.prod (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix ι ι ℝ)))).map (fun z ↦ f z.1 + z.2)

lemma geomTemplateSource_def [MeasurableSpace U] (μU : Measure U) (f : U → EuclideanSpace ℝ ι)
    (σ : ℝ) :
    geomTemplateSource μU f σ =
      (μU.prod (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix ι ι ℝ)))).map
        (fun z ↦ f z.1 + z.2) := by rfl

end AffineAndTemplateVelocities

end Papers.arxiv_2609_31544
