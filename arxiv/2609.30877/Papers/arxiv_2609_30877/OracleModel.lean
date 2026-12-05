module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/


public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_30877.ProblemClass

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stochastic First-Order Oracle Model, Zero-Respecting Algorithms, and Oracle Complexity

Formalizes the stochastic first-order oracle model, randomized zero-respecting algorithm class,
product trajectory measure, stationarity complexity measures, and intended-domain witnesses from
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization" (`arXiv:2609.30877v1`):

1. **Stochastic first-order oracles**: `StochOracle` with unbiasedness
   and joint variance bound `σ^2`, component variance bounds, primal-deterministic predicate
   `StochOracle.IsPrimalDeterministic`, and deterministic exact-gradient oracle `exactStochOracle`.
2. **Zero-respecting algorithms and trajectory runner**: `ZeroRespectingAlg`
   enforcing coordinate-support inclusions and dual feasibility, product
   probability measure `trajMeasure`, prefix/full trajectory runners `runTrajPrefix` and `runTraj`,
   trajectory queries/outputs `trajQueryX`, `trajQueryY`, `trajOutput`, and causal
   non-anticipation.
3. **Stationarity criteria and oracle complexities**: `expectedEnvGradNorm`, `expectedGradNorm`,
   `worstCaseEnvComplexity`, `worstCaseGradComplexity`, and `pairComplexity`, together with upper
   and hard-instance lower-bound introduction rules and subclass monotonicity.
4. **Intended-domain witnesses and gap separation**: coupled
   two-dimensional witness `coupled_witness_inClassC` inhabiting `InClassC`, `InClassM`,
   `InClassF`, `StochOracle`, and `ZeroRespectingAlg`, plus the one-dimensional separation witness
   `exists_inClassF_zero_gap_pdGap_eq` with zero primal gap and initial primal-dual gap
   `b^2 / (2μ)`.

## Main declarations

* `Papers.arxiv_2609_30877.StochOracle`,
  `Papers.arxiv_2609_30877.StochOracle.IsPrimalDeterministic`,
  `Papers.arxiv_2609_30877.exactStochOracle`
* `Papers.arxiv_2609_30877.ZeroRespectingAlg`, `Papers.arxiv_2609_30877.trajMeasure`,
  `Papers.arxiv_2609_30877.runTraj`, `Papers.arxiv_2609_30877.trajQueryX`,
  `Papers.arxiv_2609_30877.trajQueryY`,
  `Papers.arxiv_2609_30877.trajOutput`
* `Papers.arxiv_2609_30877.expectedEnvGradNorm`, `Papers.arxiv_2609_30877.expectedGradNorm`,
  `Papers.arxiv_2609_30877.worstCaseEnvComplexity`,
  `Papers.arxiv_2609_30877.worstCaseGradComplexity`,
  `Papers.arxiv_2609_30877.pairComplexity`
* `Papers.arxiv_2609_30877.coupledQuadraticProblem`,
  `Papers.arxiv_2609_30877.coupled_witness_inClassC`,
  `Papers.arxiv_2609_30877.exists_inClassF_zero_gap_pdGap_eq`

## Source correspondence

* `\label{def:oracle-model}`, `\label{eq:oracle-model}`: `StochOracle`,
  `StochOracle.IsPrimalDeterministic`, `exactStochOracle`.
* `\label{def:zero}`, `\label{eq:zero}`: `ZeroRespectingAlg`, `trajMeasure`, `runTrajPrefix`,
  `runTraj`, `trajQueryX`, `trajQueryY`, `trajOutput`.
* `\label{eq:env-criterion}`, `\label{eq:criterion}`: `expectedEnvGradNorm`, `expectedGradNorm`,
  `IsAchievableEnvBudget`, `worstCaseEnvComplexity`, `IsAchievableGradBudget`,
  `worstCaseGradComplexity`.
* `\label{sec:matching}`: `IsAchievablePairBudget`, `pairComplexity`,
  `pairComplexity_le_worstCaseGradComplexity`.
* `\label{app:gradient-tight}`: `coupledQuadraticProblem`, `coupled_witness_inClassC`,
  `exists_inClassF_zero_gap_pdGap_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2609_30877

/-! ### 1. Stochastic First-Order Oracle, Zero-Respecting Algorithms, and Trajectories -/

section OracleAndAlgorithms

/-- A stochastic first-order oracle `𝒪` for `P : MinimaxProblem dx dy` with variance at most
`σ ^ 2` on feasible queries `(x, y) ∈ ℝ^{dx} × P.Y`. -/
structure StochOracle {dx dy : ℕ} (P : MinimaxProblem dx dy) (σ : ℝ) where
  /-- Random sample space `Ξ` for a single oracle call. -/
  Ξ : Type
  /-- Measurable-space structure on `Ξ`. -/
  [instMeasurableSpace : MeasurableSpace Ξ]
  /-- Probability distribution `μΞ` of a single fresh oracle draw. -/
  μΞ : Measure Ξ
  /-- `μΞ` is a probability measure. -/
  [instIsProbabilityMeasure : IsProbabilityMeasure μΞ]
  /-- Stochastic gradient estimator `eval x y ξ = (g_x, g_y)`. -/
  eval : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → Ξ →
    EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)
  /-- Joint measurability of `(x, y, ξ) ↦ eval x y ξ`. -/
  measurable_eval :
    Measurable (fun p : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × Ξ ↦
      eval p.1.1 p.1.2 p.2)
  /-- Bochner integrability of the primal oracle component on feasible queries. -/
  integrable_fst : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y,
    Integrable (fun ξ ↦ (eval x y ξ).1) μΞ
  /-- Bochner integrability of the dual oracle component on feasible queries. -/
  integrable_snd : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y,
    Integrable (fun ξ ↦ (eval x y ξ).2) μΞ
  /-- Bochner integrability of the squared Euclidean estimation error on feasible queries. -/
  integrable_err_sq : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y,
    Integrable (fun ξ ↦ ‖(eval x y ξ).1 - gradX P.f x y‖ ^ 2 +
      ‖(eval x y ξ).2 - gradY P.f x y‖ ^ 2) μΞ
  /-- Primal unbiasedness `∫ ξ, (eval x y ξ).1 ∂μΞ = gradX P.f x y` on feasible queries. -/
  unbiased_fst : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y,
    ∫ ξ, (eval x y ξ).1 ∂μΞ = gradX P.f x y
  /-- Dual unbiasedness `∫ ξ, (eval x y ξ).2 ∂μΞ = gradY P.f x y` on feasible queries. -/
  unbiased_snd : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y,
    ∫ ξ, (eval x y ξ).2 ∂μΞ = gradY P.f x y
  /-- Joint variance bound `∫ ξ, (‖g_x - ∇_x f‖^2 + ‖g_y - ∇_y f‖^2) ∂μΞ ≤ σ ^ 2` on feasible
  queries. -/
  variance_le : ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y,
    (∫ ξ, (‖(eval x y ξ).1 - gradX P.f x y‖ ^ 2 +
      ‖(eval x y ξ).2 - gradY P.f x y‖ ^ 2) ∂μΞ) ≤ σ ^ 2

attribute [instance] StochOracle.instMeasurableSpace StochOracle.instIsProbabilityMeasure

/-- Measurability of `ξ ↦ O.eval x y ξ` at any fixed query `(x, y)`. -/
theorem StochOracle.measurable_eval_apply {dx dy : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    Measurable (O.eval x y) := by
  have h : O.eval x y =
      (fun p : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × O.Ξ ↦
        O.eval p.1.1 p.1.2 p.2) ∘ fun ξ ↦ ((x, y), ξ) := rfl
  rw [h]
  exact O.measurable_eval.comp (measurable_const.prodMk measurable_id)

/-- Predicate stating that the primal component of `O` is deterministic (`= gradX P.f x y`) on all
feasible queries. -/
def StochOracle.IsPrimalDeterministic {dx dy : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y, ∀ ξ : O.Ξ,
    (O.eval x y ξ).1 = gradX P.f x y

/-- Definitional unfolding of `StochOracle.IsPrimalDeterministic`. -/
theorem StochOracle.isPrimalDeterministic_def {dx dy : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) :
    O.IsPrimalDeterministic =
      (∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y, ∀ ξ : O.Ξ,
        (O.eval x y ξ).1 = gradX P.f x y) := rfl

@[simp, grind =]
theorem StochOracle.isPrimalDeterministic_iff {dx dy : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    {O : StochOracle P σ} :
    O.IsPrimalDeterministic ↔
      ∀ (x : EuclideanSpace ℝ (Fin dx)), ∀ y ∈ P.Y, ∀ ξ : O.Ξ,
        (O.eval x y ξ).1 = gradX P.f x y := Iff.rfl

/-- Primal partial-gradient variance bound `∫ ξ, ‖(O.eval x y ξ).1 - gradX P.f x y‖^2 ∂O.μΞ ≤ σ^2`.
-/
theorem StochOracle.variance_fst_le {dx dy : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (x : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)}
    (hy : y ∈ P.Y) :
    (∫ ξ, ‖(O.eval x y ξ).1 - gradX P.f x y‖ ^ 2 ∂O.μΞ) ≤ σ ^ 2 := by
  have hm1 : Measurable (fun ξ ↦ ‖(O.eval x y ξ).1 - gradX P.f x y‖ ^ 2) :=
    (((O.measurable_eval_apply x y).fst.sub measurable_const).norm).pow_const 2
  have hint1 : Integrable (fun ξ ↦ ‖(O.eval x y ξ).1 - gradX P.f x y‖ ^ 2) O.μΞ :=
    (O.integrable_err_sq x y hy).mono' hm1.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        linarith [sq_nonneg ‖(O.eval x y ξ).2 - gradY P.f x y‖])
  exact (integral_mono hint1 (O.integrable_err_sq x y hy) fun ξ ↦
    le_add_of_nonneg_right (sq_nonneg _)).trans (O.variance_le x y hy)

/-- Dual partial-gradient variance bound `∫ ξ, ‖(O.eval x y ξ).2 - gradY P.f x y‖^2 ∂O.μΞ ≤ σ^2`.
-/
theorem StochOracle.variance_snd_le {dx dy : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (x : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)}
    (hy : y ∈ P.Y) :
    (∫ ξ, ‖(O.eval x y ξ).2 - gradY P.f x y‖ ^ 2 ∂O.μΞ) ≤ σ ^ 2 := by
  have hm2 : Measurable (fun ξ ↦ ‖(O.eval x y ξ).2 - gradY P.f x y‖ ^ 2) :=
    (((O.measurable_eval_apply x y).snd.sub measurable_const).norm).pow_const 2
  have hint2 : Integrable (fun ξ ↦ ‖(O.eval x y ξ).2 - gradY P.f x y‖ ^ 2) O.μΞ :=
    (O.integrable_err_sq x y hy).mono' hm2.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        linarith [sq_nonneg ‖(O.eval x y ξ).1 - gradX P.f x y‖])
  exact (integral_mono hint2 (O.integrable_err_sq x y hy) fun ξ ↦
    le_add_of_nonneg_left (sq_nonneg _)).trans (O.variance_le x y hy)

/-- Zero-variance deterministic exact-gradient oracle for any problem `P` satisfying
`IsAdmissibleDomain P.Y` and `IsJointlySmoothOn P.f P.Y L`, admissible for every `σ : ℝ`. -/
def exactStochOracle {dx dy : ℕ} (P : MinimaxProblem dx dy) {L : ℝ}
    (hdom : IsAdmissibleDomain P.Y) (hsmooth : IsJointlySmoothOn P.f P.Y L) (σ : ℝ) :
    StochOracle P σ where
  Ξ := Unit
  μΞ := Measure.dirac ()
  eval x y _ :=
    @ite _ (y ∈ P.Y) (Classical.propDecidable _) (gradX P.f x y, gradY P.f x y) (0, 0)
  measurable_eval := by
    classical
    let s : Set ((EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × Unit) :=
      (Set.univ ×ˢ P.Y) ×ˢ Set.univ
    have hs_meas : MeasurableSet s :=
      ((isClosed_univ.prod hdom.isClosed).prod isClosed_univ).measurableSet
    let g : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × Unit →
        EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
      fun p ↦ (gradX P.f p.1.1 p.1.2, gradY P.f p.1.1 p.1.2)
    have hcont : ContinuousOn g s :=
      ((continuousOn_gradX_of_isJointlySmoothOn hsmooth).prodMk
        (continuousOn_gradY_of_isJointlySmoothOn hsmooth)).comp continuous_fst.continuousOn
        (fun _ hp ↦ hp.1)
    have hfun : (fun p : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × Unit ↦
        @ite _ (p.1.2 ∈ P.Y) (Classical.propDecidable _) (g p) (0, 0)) =
        fun p ↦ @ite _ (p ∈ s) (Classical.propDecidable _) (g p) (0, 0) := by
      funext p
      by_cases hy : p.1.2 ∈ P.Y <;> simp [s, hy]
    rw [hfun]
    refine measurable_of_isOpen fun V hV ↦ ?_
    obtain ⟨W, hW_open, hW_eq⟩ := continuousOn_iff'.mp hcont V hV
    have hpre : (fun p ↦ @ite _ (p ∈ s) (Classical.propDecidable _) (g p) (0, 0)) ⁻¹' V =
        (W ∩ s) ∪ (if (0, 0) ∈ V then sᶜ else ∅) := by
      ext p
      by_cases hp : p ∈ s
      · have hiff : p ∈ g ⁻¹' V ∩ s ↔ p ∈ W ∩ s := by rw [hW_eq]
        by_cases hz : (0, 0) ∈ V <;> simpa [hp, hz] using hiff
      · by_cases hz : (0, 0) ∈ V <;> simp [hp, hz]
    rw [hpre]
    refine (hW_open.measurableSet.inter hs_meas).union ?_
    split_ifs
    · exact hs_meas.compl
    · exact MeasurableSet.empty
  integrable_fst _ _ _ := Integrable.of_finite
  integrable_snd _ _ _ := Integrable.of_finite
  integrable_err_sq _ _ _ := Integrable.of_finite
  unbiased_fst x y hy := by simp [hy]
  unbiased_snd x y hy := by simp [hy]
  variance_le x y hy := by simp [hy, sq_nonneg σ]

/-- `exactStochOracle` has a deterministic primal component. -/
theorem isPrimalDeterministic_exactStochOracle {dx dy : ℕ} (P : MinimaxProblem dx dy) {L : ℝ}
    (hdom : IsAdmissibleDomain P.Y) (hsmooth : IsJointlySmoothOn P.f P.Y L) (σ : ℝ) :
    (exactStochOracle P hdom hsmooth σ).IsPrimalDeterministic := by
  intro x y hy _
  simp [exactStochOracle, hy]

/-- A randomized zero-respecting first-order algorithm with deterministic call budget `N` over
dual domain `Y ⊆ ℝ^{dy}`. -/
structure ZeroRespectingAlg (dx dy N : ℕ) (Y : Set (EuclideanSpace ℝ (Fin dy))) where
  /-- Internal randomness sample space `Ω₀`. -/
  Ω₀ : Type
  /-- Measurable-space structure on `Ω₀`. -/
  [instMeasurableSpace : MeasurableSpace Ω₀]
  /-- Probability distribution `μ₀` of internal randomness. -/
  μ₀ : Measure Ω₀
  /-- `μ₀` is a probability measure. -/
  [instIsProbabilityMeasure : IsProbabilityMeasure μ₀]
  /-- Adaptive primal query map `x^t` at call `t : Fin N`. -/
  queryX : (t : Fin N) → Ω₀ →
    (Fin t → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →
    EuclideanSpace ℝ (Fin dx)
  /-- Adaptive dual query map `y^t` at call `t : Fin N`. -/
  queryY : (t : Fin N) → Ω₀ →
    (Fin t → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →
    EuclideanSpace ℝ (Fin dy)
  /-- Final primal output map `x̂^N` after `N` oracle calls. -/
  out : Ω₀ →
    (Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →
    EuclideanSpace ℝ (Fin dx)
  /-- Joint measurability of `queryX t`. -/
  measurable_queryX : ∀ t : Fin N,
    Measurable (fun p : Ω₀ × (Fin t → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ↦
      queryX t p.1 p.2)
  /-- Joint measurability of `queryY t`. -/
  measurable_queryY : ∀ t : Fin N,
    Measurable (fun p : Ω₀ × (Fin t → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ↦
      queryY t p.1 p.2)
  /-- Joint measurability of `out`. -/
  measurable_out :
    Measurable (fun p : Ω₀ × (Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ↦
      out p.1 p.2)
  /-- Dual feasibility `y^t ∈ Y` for every call `t : Fin N`. -/
  queryY_mem : ∀ (t : Fin N) (ω₀ : Ω₀)
    (hist : Fin t → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
    queryY t ω₀ hist ∈ Y
  /-- Zero-respecting primal query support condition `supp(x^t) ⊆ ⋃_{s < t} supp(g_x^s)`. -/
  supp_queryX_subset : ∀ (t : Fin N) (ω₀ : Ω₀)
    (hist : Fin t → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
    vecSupp (queryX t ω₀ hist) ⊆ ⋃ s : Fin t, vecSupp (hist s).1
  /-- Zero-respecting dual query support condition `supp(y^t) ⊆ ⋃_{s < t} supp(g_y^s)`. -/
  supp_queryY_subset : ∀ (t : Fin N) (ω₀ : Ω₀)
    (hist : Fin t → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
    vecSupp (queryY t ω₀ hist) ⊆ ⋃ s : Fin t, vecSupp (hist s).2
  /-- Zero-respecting output support condition `supp(x̂^N) ⊆ ⋃_{s < N} supp(g_x^s)`. -/
  supp_out_subset : ∀ (ω₀ : Ω₀)
    (hist : Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)),
    vecSupp (out ω₀ hist) ⊆ ⋃ s : Fin N, vecSupp (hist s).1

attribute [instance] ZeroRespectingAlg.instMeasurableSpace
  ZeroRespectingAlg.instIsProbabilityMeasure

/-- At step `t = 0`, every zero-respecting algorithm queries `x^0 = 0`. -/
@[simp]
theorem ZeroRespectingAlg.queryX_zero {dx dy N : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (A : ZeroRespectingAlg dx dy N Y) (hN : 0 < N) (ω₀ : A.Ω₀)
    (hist : Fin (⟨0, hN⟩ : Fin N) → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    A.queryX ⟨0, hN⟩ ω₀ hist = 0 := by
  rw [← vecSupp_eq_empty_iff, ← subset_empty_iff]
  refine (A.supp_queryX_subset ⟨0, hN⟩ ω₀ hist).trans ?_
  rintro _ ⟨_, ⟨s, rfl⟩, _⟩
  exact Fin.elim0 s

/-- At step `t = 0`, every zero-respecting algorithm queries `y^0 = 0`. -/
@[simp]
theorem ZeroRespectingAlg.queryY_zero {dx dy N : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (A : ZeroRespectingAlg dx dy N Y) (hN : 0 < N) (ω₀ : A.Ω₀)
    (hist : Fin (⟨0, hN⟩ : Fin N) → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    A.queryY ⟨0, hN⟩ ω₀ hist = 0 := by
  rw [← vecSupp_eq_empty_iff, ← subset_empty_iff]
  refine (A.supp_queryY_subset ⟨0, hN⟩ ω₀ hist).trans ?_
  rintro _ ⟨_, ⟨s, rfl⟩, _⟩
  exact Fin.elim0 s

/-- With `N = 0` oracle calls, every zero-respecting algorithm outputs `x̂^0 = 0`. -/
@[simp]
theorem ZeroRespectingAlg.out_zero_calls {dx dy : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (A : ZeroRespectingAlg dx dy 0 Y) (ω₀ : A.Ω₀)
    (hist : Fin 0 → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    A.out ω₀ hist = 0 := by
  rw [← vecSupp_eq_empty_iff, ← subset_empty_iff]
  refine (A.supp_out_subset ω₀ hist).trans ?_
  rintro _ ⟨_, ⟨s, rfl⟩, _⟩
  exact Fin.elim0 s

/-- Constructor for deterministic zero-respecting algorithms (`Ω₀ = Unit`, `μ₀ = Measure.dirac ()`).
-/
def ZeroRespectingAlg.ofDeterministic {dx dy N : ℕ} {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (qX : (t : Fin N) →
      (Fin t → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →
      EuclideanSpace ℝ (Fin dx))
    (qY : (t : Fin N) →
      (Fin t → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →
      EuclideanSpace ℝ (Fin dy))
    (outFn : (Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) →
      EuclideanSpace ℝ (Fin dx))
    (hmX : ∀ t : Fin N, Measurable (qX t))
    (hmY : ∀ t : Fin N, Measurable (qY t))
    (hmOut : Measurable outFn)
    (hYmem : ∀ (t : Fin N) hist, qY t hist ∈ Y)
    (hsuppX : ∀ (t : Fin N) hist, vecSupp (qX t hist) ⊆ ⋃ s : Fin t, vecSupp (hist s).1)
    (hsuppY : ∀ (t : Fin N) hist, vecSupp (qY t hist) ⊆ ⋃ s : Fin t, vecSupp (hist s).2)
    (hsuppOut : ∀ hist, vecSupp (outFn hist) ⊆ ⋃ s : Fin N, vecSupp (hist s).1) :
    ZeroRespectingAlg dx dy N Y where
  Ω₀ := Unit
  μ₀ := Measure.dirac ()
  queryX t _ hist := qX t hist
  queryY t _ hist := qY t hist
  out _ hist := outFn hist
  measurable_queryX t := (hmX t).comp measurable_snd
  measurable_queryY t := (hmY t).comp measurable_snd
  measurable_out := hmOut.comp measurable_snd
  queryY_mem t _ hist := hYmem t hist
  supp_queryX_subset t _ hist := hsuppX t hist
  supp_queryY_subset t _ hist := hsuppY t hist
  supp_out_subset _ hist := hsuppOut hist

/-- Trivial zero-query / origin-query algorithm on any domain `Y` containing `0`. -/
def zeroAlg {dx dy : ℕ} (N : ℕ) {Y : Set (EuclideanSpace ℝ (Fin dy))}
    (h0 : (0 : EuclideanSpace ℝ (Fin dy)) ∈ Y) : ZeroRespectingAlg dx dy N Y :=
  ZeroRespectingAlg.ofDeterministic
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) measurable_const
    (fun _ _ ↦ h0)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp)

/-- Canonical product probability measure `μ₀ ⊗ (⨂_{t : Fin N} μΞ)` on the joint trajectory space
`A.Ω₀ × (Fin N → O.Ξ)`. -/
def trajMeasure {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    Measure (A.Ω₀ × (Fin N → O.Ξ)) :=
  A.μ₀.prod (Measure.pi fun _ : Fin N ↦ O.μΞ)

/-- Definitional unfolding of `trajMeasure`. -/
theorem trajMeasure_def {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    trajMeasure O A = A.μ₀.prod (Measure.pi fun _ : Fin N ↦ O.μΞ) := rfl

/-- `trajMeasure O A` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasure {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    IsProbabilityMeasure (trajMeasure O A) := by
  rw [trajMeasure_def]
  infer_instance

/-- Length-`k` prefix `(g^0, ..., g^{k-1})` of the `N`-step oracle response trajectory (`k ≤ N`). -/
def runTrajPrefix {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    (k : ℕ) → k ≤ N → A.Ω₀ × (Fin N → O.Ξ) →
      Fin k → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)
  | 0, _, _ => Fin.elim0
  | k + 1, hk, ω =>
    let prev := runTrajPrefix O A k (Nat.le_of_succ_le hk) ω
    let t : Fin N := ⟨k, hk⟩
    Fin.snoc prev (O.eval (A.queryX t ω.1 prev) (A.queryY t ω.1 prev) (ω.2 t))

private lemma runTrajPrefix_le_eq {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ N) (ω : A.Ω₀ × (Fin N → O.Ξ)) (i : Fin k₁) :
    runTrajPrefix O A k₂ hk₂ ω ⟨i.1, i.2.trans_le h12⟩ =
      runTrajPrefix O A k₁ (h12.trans hk₂) ω i := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    exact Fin.elim0 i
  | succ m ih =>
    rcases Nat.of_le_succ h12 with hle | rfl
    · have hcast : (⟨i.1, i.2.trans_le h12⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨i.1, i.2.trans_le hle⟩ := rfl
      rw [hcast, runTrajPrefix, Fin.snoc_castSucc]
      exact ih hle (Nat.le_of_succ_le hk₂)
    · rfl

private lemma measurable_runTrajPrefix {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) (k : ℕ) (hk : k ≤ N) :
    Measurable (runTrajPrefix O A k hk) := by
  induction k with
  | zero =>
    rw [measurable_pi_iff]
    intro i; exact Fin.elim0 i
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hk)
    let t : Fin N := ⟨m, hk⟩
    have hqx : Measurable (fun ω : A.Ω₀ × (Fin N → O.Ξ) ↦
        A.queryX t ω.1 (runTrajPrefix O A m (Nat.le_of_succ_le hk) ω)) :=
      (A.measurable_queryX t).comp (measurable_fst.prodMk ihm)
    have hqy : Measurable (fun ω : A.Ω₀ × (Fin N → O.Ξ) ↦
        A.queryY t ω.1 (runTrajPrefix O A m (Nat.le_of_succ_le hk) ω)) :=
      (A.measurable_queryY t).comp (measurable_fst.prodMk ihm)
    have hξ : Measurable (fun ω : A.Ω₀ × (Fin N → O.Ξ) ↦ ω.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have hg : Measurable (fun ω : A.Ω₀ × (Fin N → O.Ξ) ↦
        O.eval (A.queryX t ω.1 (runTrajPrefix O A m (Nat.le_of_succ_le hk) ω))
          (A.queryY t ω.1 (runTrajPrefix O A m (Nat.le_of_succ_le hk) ω)) (ω.2 t)) :=
      O.measurable_eval.comp ((hqx.prodMk hqy).prodMk hξ)
    rw [measurable_pi_iff]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [runTrajPrefix, Fin.snoc_last]
      exact hg
    · intro j
      simp only [runTrajPrefix, Fin.snoc_castSucc]
      exact measurable_pi_iff.mp ihm j

/-- Canonical `N`-step oracle response trajectory `(g^0, ..., g^{N-1})` generated by running `A`
against `O` on sample `ω = (ω₀, ξ)`. -/
def runTraj {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) :
    Fin N → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
  runTrajPrefix O A N le_rfl ω

/-- Measurability of the full `N`-step oracle trajectory `runTraj O A`. -/
theorem measurable_runTraj {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    Measurable (runTraj O A) :=
  measurable_runTrajPrefix O A N le_rfl

/-- Primal query `x^t(ω)` issued at step `t : Fin N` along sample `ω`. -/
def trajQueryX {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) (t : Fin N) : EuclideanSpace ℝ (Fin dx) :=
  A.queryX t ω.1 (fun s : Fin t ↦ runTraj O A ω ⟨s.1, s.2.trans t.2⟩)

/-- Definitional unfolding of `trajQueryX`. -/
theorem trajQueryX_def {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) (t : Fin N) :
    trajQueryX O A ω t =
      A.queryX t ω.1 (fun s : Fin t ↦ runTraj O A ω ⟨s.1, s.2.trans t.2⟩) := rfl

/-- Dual query `y^t(ω)` issued at step `t : Fin N` along sample `ω`. -/
def trajQueryY {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) (t : Fin N) : EuclideanSpace ℝ (Fin dy) :=
  A.queryY t ω.1 (fun s : Fin t ↦ runTraj O A ω ⟨s.1, s.2.trans t.2⟩)

/-- Definitional unfolding of `trajQueryY`. -/
theorem trajQueryY_def {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) (t : Fin N) :
    trajQueryY O A ω t =
      A.queryY t ω.1 (fun s : Fin t ↦ runTraj O A ω ⟨s.1, s.2.trans t.2⟩) := rfl

/-- Final output iterate `x̂^N(ω)` returned after `N` oracle calls along sample `ω`. -/
def trajOutput {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) : EuclideanSpace ℝ (Fin dx) :=
  A.out ω.1 (runTraj O A ω)

/-- Definitional unfolding of `trajOutput`. -/
theorem trajOutput_def {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) :
    trajOutput O A ω = A.out ω.1 (runTraj O A ω) := rfl

/-- Exact step equation `(g_x^t, g_y^t) = O.eval (x^t) (y^t) (ξ^t)` along every trajectory. -/
@[simp, grind =]
theorem runTraj_apply {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) (t : Fin N) :
    runTraj O A ω t = O.eval (trajQueryX O A ω t) (trajQueryY O A ω t) (ω.2 t) := by
  have hpref : (fun s : Fin t ↦ runTraj O A ω ⟨s.1, s.2.trans t.2⟩) =
      runTrajPrefix O A t.1 t.2.le ω := by
    funext s
    exact runTrajPrefix_le_eq O A t.2.le le_rfl ω s
  have hstep : runTraj O A ω t =
      runTrajPrefix O A (t.1 + 1) t.2 ω (Fin.last t.1) := by
    change runTrajPrefix O A N le_rfl ω ⟨(Fin.last t.1).1, (Fin.last t.1).2.trans_le t.2⟩ = _
    exact runTrajPrefix_le_eq O A t.2 le_rfl ω (Fin.last t.1)
  rw [hstep, trajQueryX_def, trajQueryY_def, hpref]
  simp [runTrajPrefix]

@[simp]
theorem trajQueryX_zero {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (hN : 0 < N) (ω : A.Ω₀ × (Fin N → O.Ξ)) :
    trajQueryX O A ω ⟨0, hN⟩ = 0 := by
  rw [trajQueryX_def, A.queryX_zero hN]

@[simp]
theorem trajQueryY_zero {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (hN : 0 < N) (ω : A.Ω₀ × (Fin N → O.Ξ)) :
    trajQueryY O A ω ⟨0, hN⟩ = 0 := by
  rw [trajQueryY_def, A.queryY_zero hN]

@[simp]
theorem trajOutput_zero {dx dy : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy 0 P.Y)
    (ω : A.Ω₀ × (Fin 0 → O.Ξ)) :
    trajOutput O A ω = 0 := by
  rw [trajOutput_def, A.out_zero_calls]

/-- Every trajectory dual query `trajQueryY O A ω t` lies in `P.Y`. -/
theorem trajQueryY_mem {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) (t : Fin N) :
    trajQueryY O A ω t ∈ P.Y :=
  A.queryY_mem t ω.1 _

/-- Trajectory primal query support bound:
`vecSupp (trajQueryX O A ω t) ⊆ ⋃_{s < t} vecSupp (runTraj O A ω s).1`. -/
theorem supp_trajQueryX_subset {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) (t : Fin N) :
    vecSupp (trajQueryX O A ω t) ⊆
      ⋃ (s : Fin N) (_ : s < t), vecSupp (runTraj O A ω s).1 := by
  intro i hi
  rcases mem_iUnion.mp (A.supp_queryX_subset t ω.1 _ hi) with ⟨s, hs⟩
  let s' : Fin N := ⟨s.1, s.2.trans t.2⟩
  exact mem_iUnion.mpr ⟨s', mem_iUnion.mpr ⟨s.2, hs⟩⟩

/-- Trajectory dual query support bound:
`vecSupp (trajQueryY O A ω t) ⊆ ⋃_{s < t} vecSupp (runTraj O A ω s).2`. -/
theorem supp_trajQueryY_subset {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) (t : Fin N) :
    vecSupp (trajQueryY O A ω t) ⊆
      ⋃ (s : Fin N) (_ : s < t), vecSupp (runTraj O A ω s).2 := by
  intro i hi
  rcases mem_iUnion.mp (A.supp_queryY_subset t ω.1 _ hi) with ⟨s, hs⟩
  let s' : Fin N := ⟨s.1, s.2.trans t.2⟩
  exact mem_iUnion.mpr ⟨s', mem_iUnion.mpr ⟨s.2, hs⟩⟩

/-- Trajectory output support bound:
`vecSupp (trajOutput O A ω) ⊆ ⋃_{s < N} vecSupp (runTraj O A ω s).1`. -/
theorem supp_trajOutput_subset {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    (ω : A.Ω₀ × (Fin N → O.Ξ)) :
    vecSupp (trajOutput O A ω) ⊆ ⋃ s : Fin N, vecSupp (runTraj O A ω s).1 :=
  A.supp_out_subset ω.1 (runTraj O A ω)

/-- Measurability of `ω ↦ trajQueryX O A ω t`. -/
theorem measurable_trajQueryX {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) (t : Fin N) :
    Measurable (fun ω ↦ trajQueryX O A ω t) := by
  refine (A.measurable_queryX t).comp (measurable_fst.prodMk ?_)
  rw [measurable_pi_iff]
  intro s
  exact (measurable_pi_apply ⟨s.1, s.2.trans t.2⟩).comp (measurable_runTraj O A)

/-- Measurability of `ω ↦ trajQueryY O A ω t`. -/
theorem measurable_trajQueryY {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) (t : Fin N) :
    Measurable (fun ω ↦ trajQueryY O A ω t) := by
  refine (A.measurable_queryY t).comp (measurable_fst.prodMk ?_)
  rw [measurable_pi_iff]
  intro s
  exact (measurable_pi_apply ⟨s.1, s.2.trans t.2⟩).comp (measurable_runTraj O A)

/-- Measurability of `trajOutput O A`. -/
theorem measurable_trajOutput {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    Measurable (trajOutput O A) :=
  A.measurable_out.comp (measurable_fst.prodMk (measurable_runTraj O A))

/-- Causal non-anticipation of `runTraj`: the first `k` oracle responses depend only on `ω.1` and
the first `k` oracle samples `ω.2 s` (`s.1 < k`). -/
theorem runTraj_eq_of_lt {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    {ω₁ ω₂ : A.Ω₀ × (Fin N → O.Ξ)} {t : Fin N}
    (h₀ : ω₁.1 = ω₂.1) (hξ : ∀ s : Fin N, s ≤ t → ω₁.2 s = ω₂.2 s) :
    runTraj O A ω₁ t = runTraj O A ω₂ t := by
  suffices hpref : ∀ (k : ℕ) (hk : k ≤ N),
      (∀ s : Fin N, s.1 < k → ω₁.2 s = ω₂.2 s) →
      runTrajPrefix O A k hk ω₁ = runTrajPrefix O A k hk ω₂ by
    have heq := hpref (t.1 + 1) t.2 fun s hs ↦ hξ s (Nat.lt_succ_iff.mp hs)
    have h1 : runTraj O A ω₁ t = runTrajPrefix O A (t.1 + 1) t.2 ω₁ (Fin.last t.1) :=
      runTrajPrefix_le_eq O A t.2 le_rfl ω₁ (Fin.last t.1)
    have h2 : runTraj O A ω₂ t = runTrajPrefix O A (t.1 + 1) t.2 ω₂ (Fin.last t.1) :=
      runTrajPrefix_le_eq O A t.2 le_rfl ω₂ (Fin.last t.1)
    rw [h1, h2, heq]
  intro k hk hlt
  induction k with
  | zero =>
    funext i; exact Fin.elim0 i
  | succ m ih =>
    have hm := ih (Nat.le_of_succ_le hk) fun s hs ↦ hlt s (Nat.lt_succ_of_lt hs)
    have htm : ω₁.2 ⟨m, hk⟩ = ω₂.2 ⟨m, hk⟩ := hlt ⟨m, hk⟩ (Nat.lt_succ_self m)
    simp only [runTrajPrefix, hm, h₀, htm]

/-- Causal non-anticipation of queries `(trajQueryX, trajQueryY)`: step-`t` queries depend only on
`ω.1` and strictly earlier oracle samples `ω.2 s` (`s < t`). -/
theorem trajQuery_eq_of_lt {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y)
    {ω₁ ω₂ : A.Ω₀ × (Fin N → O.Ξ)} {t : Fin N}
    (h₀ : ω₁.1 = ω₂.1) (hξ : ∀ s : Fin N, s < t → ω₁.2 s = ω₂.2 s) :
    trajQueryX O A ω₁ t = trajQueryX O A ω₂ t ∧
      trajQueryY O A ω₁ t = trajQueryY O A ω₂ t := by
  have hhist : (fun s : Fin t ↦ runTraj O A ω₁ ⟨s.1, s.2.trans t.2⟩) =
      (fun s : Fin t ↦ runTraj O A ω₂ ⟨s.1, s.2.trans t.2⟩) := by
    funext s
    exact runTraj_eq_of_lt O A h₀ fun r hr ↦ hξ r (lt_of_le_of_lt hr s.2)
  rw [trajQueryX_def, trajQueryX_def, trajQueryY_def, trajQueryY_def, h₀, hhist]
  exact ⟨rfl, rfl⟩

end OracleAndAlgorithms

/-! ### 2. Expected Stationarity Measures and Worst-Case / Pair Oracle Complexities -/

section Complexity

/-- Expected primal-gradient norm `𝔼[‖∇Φ(x̂^N)‖] ∈ ℝ≥0∞` under `trajMeasure O A`. -/
def expectedGradNorm {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ ∂(trajMeasure O A)

/-- Definitional unfolding of `expectedGradNorm`. -/
theorem expectedGradNorm_def {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    expectedGradNorm O A =
      ∫⁻ ω, ENNReal.ofReal ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ ∂(trajMeasure O A) := rfl

/-- Expected Moreau-envelope gradient norm `𝔼[‖∇Φ_{1/(2L)}(x̂^N)‖] ∈ ℝ≥0∞` under `trajMeasure O A`.
-/
def expectedEnvGradNorm {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (L : ℝ) (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ‖∇ (moreauEnvPhi P L) (trajOutput O A ω)‖ ∂(trajMeasure O A)

/-- Definitional unfolding of `expectedEnvGradNorm`. -/
theorem expectedEnvGradNorm_def {dx dy N : ℕ} {P : MinimaxProblem dx dy} {σ : ℝ}
    (L : ℝ) (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    expectedEnvGradNorm L O A =
      ∫⁻ ω, ENNReal.ofReal ‖∇ (moreauEnvPhi P L) (trajOutput O A ω)‖ ∂(trajMeasure O A) := rfl

private lemma lintegral_ofReal_norm_le_iff {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {g : Ω → E} (hg : Measurable (fun ω ↦ ‖g ω‖))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∫⁻ ω, ENNReal.ofReal ‖g ω‖ ∂μ) ≤ ENNReal.ofReal ε ↔
      Integrable (fun ω ↦ ‖g ω‖) μ ∧ (∫ ω, ‖g ω‖ ∂μ) ≤ ε := by
  constructor
  · intro hle
    have hfin : HasFiniteIntegral (fun ω ↦ ‖g ω‖) μ := by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have hint : Integrable (fun ω ↦ ‖g ω‖) μ := ⟨hg.aestronglyMeasurable, hfin⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ norm_nonneg _), ENNReal.ofReal_le_ofReal_iff hε] at hle
    exact ⟨hint, hle⟩
  · rintro ⟨hint, hle⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle

/-- Equivalence between `expectedGradNorm O A ≤ ENNReal.ofReal ε` and guarded Bochner expectation
`Integrable ... ∧ ∫ ω, ‖∇Φ(x̂^N(ω))‖ ∂(trajMeasure O A) ≤ ε` for `0 ≤ ε`. -/
theorem expectedGradNorm_le_ofReal_iff {dx dy N : ℕ} {P : MinimaxProblem dx dy}
    {L μ σ ε : ℝ} (hdom : IsAdmissibleDomain P.Y) (hsmooth : IsJointlySmoothOn P.f P.Y L)
    (hconc : IsStronglyConcaveInY P.f P.Y μ) (hε : 0 ≤ ε)
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    expectedGradNorm O A ≤ ENNReal.ofReal ε ↔
      Integrable (fun ω ↦ ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖) (trajMeasure O A) ∧
        (∫ ω, ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ ∂(trajMeasure O A)) ≤ ε := by
  have hm : Measurable (fun ω ↦ ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖) :=
    ((continuous_gradient_primalFun hdom hsmooth hconc).measurable.comp
      (measurable_trajOutput O A)).norm
  exact lintegral_ofReal_norm_le_iff hm hε

/-- Equivalence between `expectedEnvGradNorm L O A ≤ ENNReal.ofReal ε` and guarded Bochner
expectation `Integrable ... ∧ ∫ ω, ‖∇Φ_{1/(2L)}(x̂^N(ω))‖ ∂(trajMeasure O A) ≤ ε` for `0 ≤ ε`. -/
theorem expectedEnvGradNorm_le_ofReal_iff {dx dy N : ℕ} {P : MinimaxProblem dx dy}
    {L μ σ ε : ℝ} (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ) (hε : 0 ≤ ε)
    (O : StochOracle P σ) (A : ZeroRespectingAlg dx dy N P.Y) :
    expectedEnvGradNorm L O A ≤ ENNReal.ofReal ε ↔
      Integrable (fun ω ↦ ‖∇ (moreauEnvPhi P L) (trajOutput O A ω)‖) (trajMeasure O A) ∧
        (∫ ω, ‖∇ (moreauEnvPhi P L) (trajOutput O A ω)‖ ∂(trajMeasure O A)) ≤ ε := by
  have hm : Measurable (fun ω ↦ ‖∇ (moreauEnvPhi P L) (trajOutput O A ω)‖) :=
    ((continuous_gradient_moreauEnvPhi hL hdom hsmooth hconc).measurable.comp
      (measurable_trajOutput O A)).norm
  exact lintegral_ofReal_norm_le_iff hm hε

/-- Whether a deterministic call budget `N` suffices for zero-respecting algorithms (given the
dimensions and feasible dual domain `Y`) to guarantee `𝔼[‖∇Φ_{1/(2L)}(x̂^N)‖] ≤ ε` across a
problem class `C_class` and all variance-`σ^2` oracles. -/
def IsAchievableEnvBudget
    (C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop)
    (L σ ε : ℝ) (N : ℕ) : Prop :=
  ∀ (dx dy : ℕ) (Y : Set (EuclideanSpace ℝ (Fin dy))),
    (∃ f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ, C_class ⟨Y, f⟩) →
    ∃ A : ZeroRespectingAlg dx dy N Y,
      ∀ (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ),
        C_class ⟨Y, f⟩ →
        ∀ O : StochOracle ⟨Y, f⟩ σ,
          expectedEnvGradNorm L O A ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsAchievableEnvBudget`. -/
theorem isAchievableEnvBudget_def
    (C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop)
    (L σ ε : ℝ) (N : ℕ) :
    IsAchievableEnvBudget C_class L σ ε N =
      (∀ (dx dy : ℕ) (Y : Set (EuclideanSpace ℝ (Fin dy))),
        (∃ f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ, C_class ⟨Y, f⟩) →
        ∃ A : ZeroRespectingAlg dx dy N Y,
          ∀ (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ),
            C_class ⟨Y, f⟩ →
            ∀ O : StochOracle ⟨Y, f⟩ σ,
              expectedEnvGradNorm L O A ≤ ENNReal.ofReal ε) := rfl

/-- Worst-case stochastic first-order oracle complexity `𝔑_env(C_class, σ, ε) ∈ ℕ∞` under the
Moreau-envelope stationarity criterion `𝔼[‖∇Φ_{1/(2L)}(x̂)‖] ≤ ε`. -/
def worstCaseEnvComplexity
    (C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop)
    (L σ ε : ℝ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : IsAchievableEnvBudget C_class L σ ε N), (N : ℕ∞)

/-- Definitional unfolding of `worstCaseEnvComplexity`. -/
theorem worstCaseEnvComplexity_def
    (C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop)
    (L σ ε : ℝ) :
    worstCaseEnvComplexity C_class L σ ε =
      ⨅ (N : ℕ) (_ : IsAchievableEnvBudget C_class L σ ε N), (N : ℕ∞) := rfl

/-- Whether a deterministic call budget `N` suffices for zero-respecting algorithms (given the
dimensions and feasible dual domain `Y`) to guarantee `𝔼[‖∇Φ(x̂^N)‖] ≤ ε` across `C_class` and all
variance-`σ^2` oracles. -/
def IsAchievableGradBudget
    (C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop)
    (σ ε : ℝ) (N : ℕ) : Prop :=
  ∀ (dx dy : ℕ) (Y : Set (EuclideanSpace ℝ (Fin dy))),
    (∃ f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ, C_class ⟨Y, f⟩) →
    ∃ A : ZeroRespectingAlg dx dy N Y,
      ∀ (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ),
        C_class ⟨Y, f⟩ →
        ∀ O : StochOracle ⟨Y, f⟩ σ,
          expectedGradNorm O A ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsAchievableGradBudget`. -/
theorem isAchievableGradBudget_def
    (C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop)
    (σ ε : ℝ) (N : ℕ) :
    IsAchievableGradBudget C_class σ ε N =
      (∀ (dx dy : ℕ) (Y : Set (EuclideanSpace ℝ (Fin dy))),
        (∃ f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ, C_class ⟨Y, f⟩) →
        ∃ A : ZeroRespectingAlg dx dy N Y,
          ∀ (f : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy) → ℝ),
            C_class ⟨Y, f⟩ →
            ∀ O : StochOracle ⟨Y, f⟩ σ,
              expectedGradNorm O A ≤ ENNReal.ofReal ε) := rfl

/-- Worst-case stochastic first-order oracle complexity in `ℕ∞` under the primal-gradient
stationarity criterion `𝔼[‖∇Φ(x̂)‖] ≤ ε`. -/
def worstCaseGradComplexity
    (C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop)
    (σ ε : ℝ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : IsAchievableGradBudget C_class σ ε N), (N : ℕ∞)

/-- Definitional unfolding of `worstCaseGradComplexity`. -/
theorem worstCaseGradComplexity_def
    (C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop)
    (σ ε : ℝ) :
    worstCaseGradComplexity C_class σ ε =
      ⨅ (N : ℕ) (_ : IsAchievableGradBudget C_class σ ε N), (N : ℕ∞) := rfl

/-- Whether a deterministic call budget `N` suffices for some zero-respecting algorithm (given the
specific instance `(P, O)`) to achieve `𝔼[‖∇Φ(x̂^N)‖] ≤ ε`. -/
def IsAchievablePairBudget {dx dy : ℕ} (P : MinimaxProblem dx dy) {σ : ℝ}
    (O : StochOracle P σ) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ A : ZeroRespectingAlg dx dy N P.Y, expectedGradNorm O A ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsAchievablePairBudget`. -/
theorem isAchievablePairBudget_def {dx dy : ℕ} (P : MinimaxProblem dx dy) {σ : ℝ}
    (O : StochOracle P σ) (ε : ℝ) (N : ℕ) :
    IsAchievablePairBudget P O ε N =
      (∃ A : ZeroRespectingAlg dx dy N P.Y, expectedGradNorm O A ≤ ENNReal.ofReal ε) := rfl

/-- Instance-pair oracle complexity `N_*(f, O; ε) ∈ ℕ∞`: the smallest deterministic call budget
with which a zero-respecting algorithm satisfies `𝔼[‖∇Φ(x̂^N)‖] ≤ ε` on `(P, O)`. -/
def pairComplexity {dx dy : ℕ} (P : MinimaxProblem dx dy) {σ : ℝ}
    (O : StochOracle P σ) (ε : ℝ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : IsAchievablePairBudget P O ε N), (N : ℕ∞)

/-- Definitional unfolding of `pairComplexity`. -/
theorem pairComplexity_def {dx dy : ℕ} (P : MinimaxProblem dx dy) {σ : ℝ}
    (O : StochOracle P σ) (ε : ℝ) :
    pairComplexity P O ε =
      ⨅ (N : ℕ) (_ : IsAchievablePairBudget P O ε N), (N : ℕ∞) := rfl

/-- Upper-bound introduction rule for `worstCaseEnvComplexity`. -/
theorem worstCaseEnvComplexity_le_of_achievable
    {C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop} {L σ ε : ℝ} {N : ℕ}
    (h : IsAchievableEnvBudget C_class L σ ε N) :
    worstCaseEnvComplexity C_class L σ ε ≤ (N : ℕ∞) :=
  iInf₂_le N h

/-- Strict lower-bound introduction rule for `worstCaseEnvComplexity` from a hard instance `(P, O)`
in `C_class` obstructing all zero-respecting algorithms with `N ≤ M` calls. -/
theorem lt_worstCaseEnvComplexity_of_hard_instance
    {C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop} {L σ ε : ℝ} {M dx dy : ℕ}
    {P : MinimaxProblem dx dy} (hP : C_class P) (O : StochOracle P σ)
    (hhard : ∀ N : ℕ, N ≤ M → ∀ A : ZeroRespectingAlg dx dy N P.Y,
      ENNReal.ofReal ε < expectedEnvGradNorm L O A) :
    (M : ℕ∞) < worstCaseEnvComplexity C_class L σ ε := by
  have hle : ((M + 1 : ℕ) : ℕ∞) ≤ worstCaseEnvComplexity C_class L σ ε := by
    refine le_iInf₂ fun N hN ↦ ?_
    by_contra hlt
    have hNM : N ≤ M := by
      have hlt' : (N : ℕ∞) < ((M + 1 : ℕ) : ℕ∞) := not_le.mp hlt
      exact Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hlt')
    obtain ⟨A, hA⟩ := hN dx dy P.Y ⟨P.f, hP⟩
    exact not_lt_of_ge (hA P.f hP O) (hhard N hNM A)
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self M)) hle

/-- Upper-bound introduction rule for `worstCaseGradComplexity`. -/
theorem worstCaseGradComplexity_le_of_achievable
    {C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop} {σ ε : ℝ} {N : ℕ}
    (h : IsAchievableGradBudget C_class σ ε N) :
    worstCaseGradComplexity C_class σ ε ≤ (N : ℕ∞) :=
  iInf₂_le N h

/-- Strict lower-bound introduction rule for `worstCaseGradComplexity` from a hard instance
`(P, O)` in `C_class`. -/
theorem lt_worstCaseGradComplexity_of_hard_instance
    {C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop} {σ ε : ℝ} {M dx dy : ℕ}
    {P : MinimaxProblem dx dy} (hP : C_class P) (O : StochOracle P σ)
    (hhard : ∀ N : ℕ, N ≤ M → ∀ A : ZeroRespectingAlg dx dy N P.Y,
      ENNReal.ofReal ε < expectedGradNorm O A) :
    (M : ℕ∞) < worstCaseGradComplexity C_class σ ε := by
  have hle : ((M + 1 : ℕ) : ℕ∞) ≤ worstCaseGradComplexity C_class σ ε := by
    refine le_iInf₂ fun N hN ↦ ?_
    by_contra hlt
    have hNM : N ≤ M := by
      have hlt' : (N : ℕ∞) < ((M + 1 : ℕ) : ℕ∞) := not_le.mp hlt
      exact Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hlt')
    obtain ⟨A, hA⟩ := hN dx dy P.Y ⟨P.f, hP⟩
    exact not_lt_of_ge (hA P.f hP O) (hhard N hNM A)
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self M)) hle

/-- Upper-bound introduction rule for `pairComplexity`. -/
theorem pairComplexity_le_of_achievable {dx dy : ℕ} {P : MinimaxProblem dx dy} {σ ε : ℝ} {N : ℕ}
    {O : StochOracle P σ} (h : IsAchievablePairBudget P O ε N) :
    pairComplexity P O ε ≤ (N : ℕ∞) :=
  iInf₂_le N h

/-- Strict lower-bound introduction rule for `pairComplexity`. -/
theorem lt_pairComplexity_of_forall_le {dx dy M : ℕ} {P : MinimaxProblem dx dy} {σ ε : ℝ}
    {O : StochOracle P σ}
    (hhard : ∀ N : ℕ, N ≤ M → ∀ A : ZeroRespectingAlg dx dy N P.Y,
      ENNReal.ofReal ε < expectedGradNorm O A) :
    (M : ℕ∞) < pairComplexity P O ε := by
  have hle : ((M + 1 : ℕ) : ℕ∞) ≤ pairComplexity P O ε := by
    refine le_iInf₂ fun N ⟨A, hA⟩ ↦ ?_
    by_contra hlt
    have hNM : N ≤ M :=
      Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp (not_le.mp hlt))
    exact not_lt_of_ge hA (hhard N hNM A)
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self M)) hle

/-- Instance-pair complexity is bounded above by worst-case complexity over any class containing
`P`. -/
theorem pairComplexity_le_worstCaseGradComplexity
    {C_class : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop} {σ ε : ℝ} {dx dy : ℕ}
    {P : MinimaxProblem dx dy} (hP : C_class P) (O : StochOracle P σ) :
    pairComplexity P O ε ≤ worstCaseGradComplexity C_class σ ε := by
  refine le_iInf₂ fun N hN ↦ ?_
  obtain ⟨A, hA⟩ := hN dx dy P.Y ⟨P.f, hP⟩
  exact pairComplexity_le_of_achievable ⟨A, hA P.f hP O⟩

/-- Subclass monotonicity of `worstCaseEnvComplexity`. -/
theorem worstCaseEnvComplexity_mono
    {C₁ C₂ : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop} {L σ ε : ℝ}
    (hsub : ∀ {dx dy : ℕ} (P : MinimaxProblem dx dy), C₁ P → C₂ P) :
    worstCaseEnvComplexity C₁ L σ ε ≤ worstCaseEnvComplexity C₂ L σ ε := by
  refine le_iInf₂ fun N hN ↦ worstCaseEnvComplexity_le_of_achievable ?_
  intro dx dy Y ⟨f₀, hf₀⟩
  obtain ⟨A, hA⟩ := hN dx dy Y ⟨f₀, hsub ⟨Y, f₀⟩ hf₀⟩
  exact ⟨A, fun f hf O ↦ hA f (hsub ⟨Y, f⟩ hf) O⟩

/-- Subclass monotonicity of `worstCaseGradComplexity`. -/
theorem worstCaseGradComplexity_mono
    {C₁ C₂ : ∀ ⦃dx dy : ℕ⦄, MinimaxProblem dx dy → Prop} {σ ε : ℝ}
    (hsub : ∀ {dx dy : ℕ} (P : MinimaxProblem dx dy), C₁ P → C₂ P) :
    worstCaseGradComplexity C₁ σ ε ≤ worstCaseGradComplexity C₂ σ ε := by
  refine le_iInf₂ fun N hN ↦ worstCaseGradComplexity_le_of_achievable ?_
  intro dx dy Y ⟨f₀, hf₀⟩
  obtain ⟨A, hA⟩ := hN dx dy Y ⟨f₀, hsub ⟨Y, f₀⟩ hf₀⟩
  exact ⟨A, fun f hf O ↦ hA f (hsub ⟨Y, f⟩ hf) O⟩

end Complexity

/-! ### 3. Intended-Domain Witnesses and Primal vs. Primal-Dual Gap Separation -/

section Witnesses

/-- Coupled two-dimensional minimax benchmark problem on `ℝ^2 × [-1, 1]^2` with objective
`f(x, y) = (μ / 2) * (‖x‖^2 + ⟪x, y⟫_ℝ - ‖y‖^2)`. -/
def coupledQuadraticProblem (μ : ℝ) : MinimaxProblem 2 2 where
  Y := BoxProjection.extendedBox (fun _ : Fin 2 ↦ (-1 : EReal)) (fun _ : Fin 2 ↦ (1 : EReal))
  f x y := (μ / 2) * (‖x‖ ^ 2 + ⟪x, y⟫_ℝ - ‖y‖ ^ 2)

private lemma hasGradientAt_coupled_x (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun w ↦ (coupledQuadraticProblem μ).f w y) (μ • x + (μ / 2) • y) x := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • x)) x := by
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv ?_
    ext u; simp
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪w, y⟫_ℝ) (innerSL ℝ y) x := by
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪w, y⟫_ℝ) = innerSL ℝ y :=
      funext fun w ↦ real_inner_comm y w
    rw [heq]; exact (innerSL ℝ y).hasFDerivAt
  have htot := ((hsq.fun_add hlin).sub_const (‖y‖ ^ 2)).const_mul (μ / 2)
  refine htot.congr_fderiv ?_
  ext u
  simp only [smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply, inner_add_left,
    real_inner_smul_left]
  ring

private lemma hasGradientAt_coupled_y (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ((coupledQuadraticProblem μ).f x) ((μ / 2) • x - μ • y) y := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • y)) y := by
    refine (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv ?_
    ext v; simp
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, w⟫_ℝ) (innerSL ℝ x) y :=
    (innerSL ℝ x).hasFDerivAt
  have htot := ((hlin.const_add (‖x‖ ^ 2)).fun_sub hsq).const_mul (μ / 2)
  refine htot.congr_fderiv ?_
  ext v
  simp only [smul_apply, sub_apply, smul_eq_mul, innerSL_apply_apply, inner_sub_left,
    real_inner_smul_left]
  ring

/-- **Positive intended-domain witness**: for any `0 < μ`, `2 * μ ≤ L`, and `0 ≤ G`,
`coupledQuadraticProblem μ` on `Fin 2 × Fin 2` belongs to `InClassC L μ G` (hence also
`InClassM L μ G` and `InClassF L μ G`), has nonzero cross derivative `crossSecondDeriv ≠ 0`,
and admits inhabited `StochOracle` and `ZeroRespectingAlg` structures. -/
theorem coupled_witness_inClassC {L μ G : ℝ} (hμ : 0 < μ) (hL : 2 * μ ≤ L) (hG : 0 ≤ G) :
    InClassC L μ G (coupledQuadraticProblem μ) ∧
      InClassM L μ G (coupledQuadraticProblem μ) ∧
      InClassF L μ G (coupledQuadraticProblem μ) ∧
      crossSecondDeriv (coupledQuadraticProblem μ).f 0 0 ≠ 0 ∧
      Nonempty (StochOracle (coupledQuadraticProblem μ) 0) ∧
      Nonempty (ZeroRespectingAlg 2 2 1 (coupledQuadraticProblem μ).Y) := by
  set P := coupledQuadraticProblem μ
  have hμL : μ ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hbox : IsBoundedBox P.Y := isBoundedBox_symmetricCube (by norm_num : (0 : ℝ) ≤ 1)
  have hdom : IsAdmissibleDomain P.Y := hbox.isAdmissibleDomain
  have hcont_diff : ContDiff ℝ ⊤ (Function.uncurry P.f) := by
    have h1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖p.1‖ ^ 2) := contDiff_norm_sq ℝ |>.comp contDiff_fst
    have h2 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ⟪p.1, p.2⟫_ℝ) := contDiff_inner (𝕜 := ℝ)
    have h3 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖p.2‖ ^ 2) := contDiff_norm_sq ℝ |>.comp contDiff_snd
    exact contDiff_const.mul ((h1.add h2).sub h3)
  have hgx_eq : ∀ x y, gradX P.f x y = μ • x + (μ / 2) • y :=
    fun x y ↦ HasGradientAt.gradX_eq (hasGradientAt_coupled_x μ x y)
  have hgy_eq : ∀ x y, gradY P.f x y = (μ / 2) • x - μ • y :=
    fun x y ↦ HasGradientAt.gradY_eq (hasGradientAt_coupled_y μ x y)
  have hsmooth : IsJointlySmoothOn P.f P.Y L := by
    refine ⟨hL0.le, ⟨Set.univ, isOpen_univ, subset_univ _,
      (hcont_diff.of_le le_top).contDiffOn⟩, fun x x' y _ y' _ ↦ ?_⟩
    set u := x - x'; set v := y - y'
    have hdx : gradX P.f x y - gradX P.f x' y' = μ • u + (μ / 2) • v := by
      rw [hgx_eq, hgx_eq]; simp only [u, v]; module
    have hdy : gradY P.f x y - gradY P.f x' y' = (μ / 2) • u - μ • v := by
      rw [hgy_eq, hgy_eq]; simp only [u, v]; module
    refine le_of_sq_le_sq ?_ (mul_nonneg hL0.le (norm_nonneg _))
    simp only [norm_toLp_prod_sq, hdx, hdy, norm_add_sq_real, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg hμ.le, Real.norm_of_nonneg (half_pos hμ).le,
      real_inner_smul_left, real_inner_smul_right, mul_pow]
    have h54 : (5 / 4 : ℝ) * μ ^ 2 ≤ L ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
  have hconc : IsStronglyConcaveInY P.f P.Y μ := by
    rw [isStronglyConcaveInY_iff_grad_ineq hdom.convex hsmooth]
    refine ⟨hμ, fun x y _ y' _ ↦ ?_⟩
    rw [hgy_eq]
    have hnorm : ‖y - y'‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, y'⟫_ℝ + ‖y'‖ ^ 2 := norm_sub_sq_real y y'
    have hin : ⟪(μ / 2) • x - μ • y', y - y'⟫_ℝ =
        (μ / 2) * (⟪x, y⟫_ℝ - ⟪x, y'⟫_ℝ) - μ * (⟪y', y⟫_ℝ - ‖y'‖ ^ 2) := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq]
    have hcomm : ⟪y', y⟫_ℝ = ⟪y, y'⟫_ℝ := real_inner_comm y y'
    change (μ / 2) * (‖x‖ ^ 2 + ⟪x, y⟫_ℝ - ‖y‖ ^ 2) ≤
      (μ / 2) * (‖x‖ ^ 2 + ⟪x, y'⟫_ℝ - ‖y'‖ ^ 2) +
        ⟪(μ / 2) • x - μ • y', y - y'⟫_ℝ - (μ / 2) * ‖y - y'‖ ^ 2
    rw [hin, hcomm, hnorm]
    exact le_of_eq (by ring)
  have hbdd_slice : ∀ y ∈ P.Y, BddBelow (Set.range fun x ↦ P.f x y) := by
    intro y _
    refine ⟨-(5 * μ / 8) * ‖y‖ ^ 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hcs : 0 ≤ ‖x + (1 / 2 : ℝ) • y‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      real_inner_smul_right] at hcs
    change -(5 * μ / 8) * ‖y‖ ^ 2 ≤ (μ / 2) * (‖x‖ ^ 2 + ⟪x, y⟫_ℝ - ‖y‖ ^ 2)
    nlinarith
  have hsup0 : sSup ((P.f 0) '' P.Y) = 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hdom.nonempty.image _) ?_
      rintro _ ⟨y, _, rfl⟩
      change (μ / 2) * (‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + ⟪0, y⟫_ℝ - ‖y‖ ^ 2) ≤ 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        inner_zero_left, add_zero, zero_sub]
      nlinarith [sq_nonneg ‖y‖]
    · have h0val : P.f 0 0 = 0 := by simp [P, coupledQuadraticProblem]
      rw [← h0val]
      exact le_csSup (bddAbove_image_dual hsmooth hconc 0) ⟨0, hdom.zero_mem, rfl⟩
  have hinf0 : sInf (Set.range fun x ↦ P.f x 0) = 0 := by
    refine le_antisymm ?_ ?_
    · have h0val : P.f 0 0 = 0 := by simp [P, coupledQuadraticProblem]
      rw [← h0val]
      exact csInf_le (hbdd_slice 0 hdom.zero_mem) ⟨0, rfl⟩
    · refine le_csInf ⟨P.f 0 0, 0, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩
      dsimp only
      have hx0 : P.f x 0 = (μ / 2) * ‖x‖ ^ 2 := by simp [P, coupledQuadraticProblem]
      rw [hx0]
      positivity
  have hM : InClassM L μ G P :=
    ⟨hμ, hμL, hdom, hsmooth, hconc, hbox,
      ⟨Set.univ, isOpen_univ, subset_univ _, (hcont_diff.of_le le_top).contDiffOn⟩,
      hbdd_slice, by rw [pdGap_def, hsup0, hinf0, sub_zero]; exact hG⟩
  have hcross_eq : ∀ x y,
      crossSecondDeriv P.f x y = (μ / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    intro x y
    rw [crossSecondDeriv_def]
    have hfun : (fun y' ↦ gradX P.f x y') = fun y' ↦ μ • x + (μ / 2) • y' :=
      funext (hgx_eq x)
    rw [hfun]
    have hd : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ μ • x + (μ / 2) • y')
        ((μ / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y := by
      simpa using ((hasFDerivAt_id y).const_smul (μ / 2)).const_add (μ • x)
    exact hd.fderiv
  have hC : InClassC L μ G P := by
    refine ⟨hM, fun x y _ ↦ ?_⟩
    rw [hcross_eq x y, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ μ / 2)]
    have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have hμ_sqrt : μ ≤ Real.sqrt (μ * L) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))]
  have hcross_ne : crossSecondDeriv P.f 0 0 ≠ 0 := by
    rw [hcross_eq 0 0]
    intro h0
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have happ := DFunLike.congr_fun h0 v
    simp only [smul_apply, ContinuousLinearMap.id_apply, zero_apply] at happ
    have h0coord : ((μ / 2) • v).ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 :=
      congrFun (congrArg WithLp.ofLp happ) 0
    change (μ / 2) * 1 = 0 at h0coord
    linarith
  exact ⟨hC, hM, hM.inClassF, hcross_ne, ⟨exactStochOracle P hdom hsmooth 0⟩,
    ⟨zeroAlg 1 hdom.zero_mem⟩⟩

/-- **Separation between primal gap and primal-dual gap**: for any `0 < μ ≤ L` and `0 < b`,
the one-dimensional problem `f(x, y) = (L / 2) x^2 + b y - (μ / 2) y^2` on `Y = [-b / μ, b / μ]`
belongs to `InClassF L μ 0` (zero primal gap) and has `IsBoundedBox Y`, yet its initial
primal-dual gap equals `pdGap P.f P.Y = b ^ 2 / (2 * μ) > 0`. -/
theorem exists_inClassF_zero_gap_pdGap_eq {L μ b : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hb : 0 < b) :
    ∃ P : MinimaxProblem 1 1,
      IsBoundedBox P.Y ∧ InClassF L μ 0 P ∧ pdGap P.f P.Y = b ^ 2 / (2 * μ) := by
  have hL0 : 0 < L := hμ.trans_le hμL
  let R : ℝ := b / μ
  have hR : 0 < R := div_pos hb hμ
  let P : MinimaxProblem 1 1 := {
    Y := BoxProjection.extendedBox (fun _ : Fin 1 ↦ (-R : EReal)) (fun _ : Fin 1 ↦ (R : EReal))
    f := fun x y ↦ (L / 2) * ‖x‖ ^ 2 + b * y 0 - (μ / 2) * ‖y‖ ^ 2
  }
  have hbox : IsBoundedBox P.Y := isBoundedBox_symmetricCube hR.le
  have hdom : IsAdmissibleDomain P.Y := hbox.isAdmissibleDomain
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hy_inner : ∀ y : EuclideanSpace ℝ (Fin 1), b * y 0 = ⟪b • e0, y⟫_ℝ := by
    intro y
    simp [e0, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hcont_diff : ContDiff ℝ ⊤ (Function.uncurry P.f) := by
    have hfun : Function.uncurry P.f =
        fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (L / 2) * ‖p.1‖ ^ 2 + ⟪b • e0, p.2⟫_ℝ - (μ / 2) * ‖p.2‖ ^ 2 := by
      funext ⟨x, y⟩; simp [P, hy_inner]
    rw [hfun]
    have h1 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (L / 2) * ‖p.1‖ ^ 2) := contDiff_const.mul (contDiff_norm_sq ℝ |>.comp contDiff_fst)
    have h2 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ⟪b • e0, p.2⟫_ℝ) := contDiff_inner (𝕜 := ℝ) |>.comp (contDiff_const.prodMk contDiff_snd)
    have h3 : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (μ / 2) * ‖p.2‖ ^ 2) := contDiff_const.mul (contDiff_norm_sq ℝ |>.comp contDiff_snd)
    exact (h1.add h2).sub h3
  have hgx : ∀ x y, HasGradientAt (fun w ↦ P.f w y) (L • x) x := by
    intro x y
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (L / 2) * ‖w‖ ^ 2)
        (innerSL ℝ (L • x)) x := by
      refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (L / 2)).congr_fderiv ?_
      ext u
      simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply,
        real_inner_smul_left]
      ring
    simpa [P] using (hsq.add_const (b * y 0)).sub_const ((μ / 2) * ‖y‖ ^ 2)
  have hgy : ∀ x y, HasGradientAt (P.f x) (b • e0 - μ • y) y := by
    intro x y
    rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
    have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (μ / 2) * ‖w‖ ^ 2)
        (innerSL ℝ (μ • y)) y := by
      refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (μ / 2)).congr_fderiv ?_
      ext v
      simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply,
        real_inner_smul_left]
      ring
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ b * w 0)
        (innerSL ℝ (b • e0)) y := by
      have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦ b * w 0) = innerSL ℝ (b • e0) :=
        funext hy_inner
      rw [heq]; exact (innerSL ℝ (b • e0)).hasFDerivAt
    have htot := (hlin.const_add ((L / 2) * ‖x‖ ^ 2)).fun_sub hsq
    refine htot.congr_fderiv ?_
    ext v; simp
  have hsmooth : IsJointlySmoothOn P.f P.Y L := by
    refine ⟨hL0.le, ⟨Set.univ, isOpen_univ, subset_univ _,
      (hcont_diff.of_le le_top).contDiffOn⟩, fun x x' y _ y' _ ↦ ?_⟩
    rw [HasGradientAt.gradX_eq (hgx x y), HasGradientAt.gradX_eq (hgx x' y'),
      HasGradientAt.gradY_eq (hgy x y), HasGradientAt.gradY_eq (hgy x' y')]
    refine le_of_sq_le_sq ?_ (mul_nonneg hL0.le (norm_nonneg _))
    simp only [norm_toLp_prod_sq, mul_pow,
      show L • x - L • x' = L • (x - x') by module,
      show (b • e0 - μ • y) - (b • e0 - μ • y') = -(μ • (y - y')) by module,
      norm_neg, norm_smul, Real.norm_of_nonneg hL0.le, Real.norm_of_nonneg hμ.le]
    have hμ2 : μ ^ 2 ≤ L ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖y - y'‖]
  have hconc : IsStronglyConcaveInY P.f P.Y μ := by
    rw [isStronglyConcaveInY_iff_grad_ineq hdom.convex hsmooth]
    refine ⟨hμ, fun x y _ y' _ ↦ ?_⟩
    rw [HasGradientAt.gradY_eq (hgy x y')]
    have hnorm : ‖y - y'‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, y'⟫_ℝ + ‖y'‖ ^ 2 := norm_sub_sq_real y y'
    have hin : ⟪b • e0 - μ • y', y - y'⟫_ℝ = b * y 0 - b * y' 0 - μ * (⟪y', y⟫_ℝ - ‖y'‖ ^ 2) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, ← hy_inner y, ← hy_inner y',
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hcomm : ⟪y', y⟫_ℝ = ⟪y, y'⟫_ℝ := real_inner_comm y y'
    change (L / 2) * ‖x‖ ^ 2 + b * y 0 - (μ / 2) * ‖y‖ ^ 2 ≤
      ((L / 2) * ‖x‖ ^ 2 + b * y' 0 - (μ / 2) * ‖y'‖ ^ 2) +
        ⟪b • e0 - μ • y', y - y'⟫_ℝ - (μ / 2) * ‖y - y'‖ ^ 2
    rw [hin, hcomm, hnorm]
    exact le_of_eq (by ring)
  let yStar : EuclideanSpace ℝ (Fin 1) := R • e0
  have hyStar_coord : yStar 0 = R := by
    simp [yStar, e0]
  have hyStar_mem : yStar ∈ P.Y := by
    intro i
    rw [Subsingleton.elim i 0, hyStar_coord]
    exact ⟨by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith), le_rfl⟩
  have hyStar_norm : ‖yStar‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [hyStar_coord]
  have hyStar_max : ∀ x, IsMaxOn (P.f x) P.Y yStar := by
    intro x y _
    have hnorm_y : ‖y‖ ^ 2 = (y 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp
    change (L / 2) * ‖x‖ ^ 2 + b * y 0 - (μ / 2) * ‖y‖ ^ 2 ≤
      (L / 2) * ‖x‖ ^ 2 + b * yStar 0 - (μ / 2) * ‖yStar‖ ^ 2
    rw [hnorm_y, hyStar_norm, hyStar_coord]
    dsimp only [R]
    have hident : b * (b / μ) - (μ / 2) * (b / μ) ^ 2 - (b * y 0 - (μ / 2) * (y 0) ^ 2) =
        (μ * y 0 - b) ^ 2 / (2 * μ) := by
      field_simp; ring
    have hnn : 0 ≤ (μ * y 0 - b) ^ 2 / (2 * μ) := by positivity
    linarith
  have hphi_eq : ∀ x, primalFun P.f P.Y x = (L / 2) * ‖x‖ ^ 2 + b ^ 2 / (2 * μ) := by
    intro x
    rw [primalFun_def, Optimization.sSup_image_eq_of_isMaxOn hyStar_mem (hyStar_max x)]
    change (L / 2) * ‖x‖ ^ 2 + b * yStar 0 - (μ / 2) * ‖yStar‖ ^ 2 =
      (L / 2) * ‖x‖ ^ 2 + b ^ 2 / (2 * μ)
    rw [hyStar_norm, hyStar_coord]
    dsimp only [R]
    field_simp; ring
  have hbdd_phi : BddBelow (Set.range (primalFun P.f P.Y)) := by
    refine ⟨b ^ 2 / (2 * μ), ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hphi_eq x]
    have : 0 ≤ (L / 2) * ‖x‖ ^ 2 := by positivity
    linarith
  have hinf_phi : sInf (Set.range (primalFun P.f P.Y)) = b ^ 2 / (2 * μ) := by
    refine le_antisymm ?_ ?_
    · have h0 : primalFun P.f P.Y 0 = b ^ 2 / (2 * μ) := by simp [hphi_eq 0]
      rw [← h0]
      exact csInf_le hbdd_phi ⟨0, rfl⟩
    · refine le_csInf ⟨primalFun P.f P.Y 0, 0, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩
      rw [hphi_eq x]
      have : 0 ≤ (L / 2) * ‖x‖ ^ 2 := by positivity
      linarith
  have hgap : HasPrimalGapBound P.f P.Y 0 := by
    refine ⟨hbdd_phi, ?_⟩
    rw [hphi_eq 0, hinf_phi]
    simp
  have hinf_f0 : sInf (Set.range fun x ↦ P.f x 0) = 0 := by
    have hf0 : ∀ x, P.f x 0 = (L / 2) * ‖x‖ ^ 2 := fun x ↦ by simp [P]
    refine le_antisymm ?_ ?_
    · have h00 : P.f 0 0 = 0 := by simp [P]
      rw [← h00]
      refine csInf_le ⟨0, ?_⟩ ⟨0, rfl⟩
      rintro _ ⟨x, rfl⟩; dsimp only; rw [hf0 x]
      positivity
    · refine le_csInf ⟨P.f 0 0, 0, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩; dsimp only; rw [hf0 x]
      positivity
  refine ⟨P, hbox, ⟨hμ, hμL, hdom, hsmooth, hconc, hgap⟩, ?_⟩
  rw [pdGap_def, ← primalFun_def, hphi_eq 0, hinf_f0]
  simp

end Witnesses


end Papers.arxiv_2609_30877

end

end
