module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Sub-optimality bounds for certainty equivalent policies in partially
   observed systems", arXiv:2602.02814, https://arxiv.org/abs/2602.02814. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02814.ExamplesBasic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Illustrative Examples II: Event-Triggered Control, Multi-Particle Systems, and Non-Vacuity

This module formalizes Sections 3.5, 3.6, and Appendix A of Bozkurt, Mahajan, Nayyar, and Ouyang
(`arXiv:2602.02814`), together with a concrete non-vacuity witness for the main theorem:

- **Section 3.5 (`eventTriggeredEst`, `example_5_event_triggered_control`)**: recursive
  controller state estimator `x̂_{t|t}` (eqs. `eq:X-t-t`, `eq:X-t-t-1`), event-triggered sensor
  transmission guarantee `d_X(X_t, x̂_{t|t}) ≤ r`, and sub-optimality bound via Theorem 2.
- **Section 3.6 & Appendix A (`lemma_4_mean_field`, `example_6_mean_field_bound`)**:
  `n`-particle system with weighted mean abstraction `φ(x) = ∑_i α_i x_i`, unconditional proof
  of Lemma 1 (`lem:mean_field`) via identical-noise coupling in `W_1`, and explicit sub-optimality
  bound (eq. `eq:lemma1_bound`).
- **Joint Non-Vacuity Witness (`joint_nonvacuity_witness`)**: explicit 2-stage continuous-state
  POMDP satisfying all hypotheses of `theorem_1_main` and `example_1_bounded_obs_noise` jointly.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_02814

universe u₁ u₂ u₃

/-! ### 1. Section 3.5: Control with event-triggered communication -/

/-- Recursive remote-controller state prediction `x̂_{t|t-1}` and filtered estimate `x̂_{t|t}`
for event-triggered communication (`Y_t = Option X`, `none = 𝔈`, `some x = x`; eqs. `eq:X-t-t`
and `eq:X-t-t-1`). -/
def eventTriggeredEstPair {X : Type u₁} {A : Type u₂} (x0 : X) (g : X → A → X) :
    {t : ℕ} → History (Option X) A t → X × X
  | 0, History.init y => (x0, y.getD x0)
  | _ + 1, History.step h a y' =>
      let prev := (eventTriggeredEstPair x0 g h).2
      let pred := g prev a
      (pred, y'.getD pred)

/-- Controller state estimate `ℰ_t(h_t) = x̂_{t|t}` (eq. `eq:X-t-t`). -/
def eventTriggeredEst {X : Type u₁} {A : Type u₂} (x0 : X) (g : X → A → X)
    (t : ℕ) (h : History (Option X) A t) : X :=
  (eventTriggeredEstPair x0 g h).2

theorem measurable_eventTriggeredEstPair {X : Type u₁} {A : Type u₂}
    [MeasurableSpace X] {mOpt : MeasurableSpace (Option X)} [MeasurableSpace A]
    (x0 : X) {g : X → A → X}
    (hg : Measurable (fun p : X × A ↦ g p.1 p.2))
    (hGetD : Measurable (fun p : Option X × X ↦ p.1.getD p.2)) :
    ∀ t : ℕ, Measurable (eventTriggeredEstPair x0 g (t := t))
  | 0 => by
      have h0 : Measurable (fun y : Option X ↦ (x0, y.getD x0)) :=
        measurable_const.prodMk (hGetD.comp (measurable_id.prodMk measurable_const))
      have heq : eventTriggeredEstPair x0 g (t := 0) =
          (fun y : Option X ↦ (x0, y.getD x0)) ∘ historyObs := by
        funext h; cases h; simp [eventTriggeredEstPair]
      rw [heq]
      exact h0.comp measurable_historyObs
  | t + 1 => by
      let prevMeas : Measurable (fun h : History (Option X) A t ↦
          (eventTriggeredEstPair x0 g h).2) :=
        measurable_snd.comp (measurable_eventTriggeredEstPair x0 hg hGetD t)
      have hpred : Measurable (fun q : (History (Option X) A t × A) × Option X ↦
          g (eventTriggeredEstPair x0 g q.1.1).2 q.1.2) :=
        hg.comp ((prevMeas.comp measurable_fst.fst).prodMk measurable_fst.snd)
      have hest : Measurable (fun q : (History (Option X) A t × A) × Option X ↦
          q.2.getD (g (eventTriggeredEstPair x0 g q.1.1).2 q.1.2)) :=
        hGetD.comp (measurable_snd.prodMk hpred)
      have heq : eventTriggeredEstPair x0 g (t := t + 1) =
          (fun q : (History (Option X) A t × A) × Option X ↦
            (g (eventTriggeredEstPair x0 g q.1.1).2 q.1.2,
              q.2.getD (g (eventTriggeredEstPair x0 g q.1.1).2 q.1.2))) ∘
            historySuccProj (Option X) A t := by
        funext h; cases h
        simp [eventTriggeredEstPair]
      rw [heq]
      exact (hpred.prodMk hest).comp (measurable_historySuccProj (Option X) A t)

theorem measurable_eventTriggeredEst {X : Type u₁} {A : Type u₂}
    [MeasurableSpace X] {mOpt : MeasurableSpace (Option X)} [MeasurableSpace A]
    (x0 : X) {g : X → A → X}
    (hg : Measurable (fun p : X × A ↦ g p.1 p.2))
    (hGetD : Measurable (fun p : Option X × X ↦ p.1.getD p.2)) (t : ℕ) :
    Measurable (eventTriggeredEst x0 g t) :=
  measurable_snd.comp (measurable_eventTriggeredEstPair x0 hg hGetD t)

/-- State abstraction `φ(x, x̂) = x` onto the plant state space `X` with Dirac lifting kernels
`λ^P_t(· | x) = λ^c_t(· | x) = δ_{(x, x)}` (Section 3.5, line 594). -/
def plantProjectionAbstraction (X : Type u₁) [MeasurableSpace X] [MeasurableSingletonClass X] :
    StateAbstraction (X × X) X where
  phi := Prod.fst
  phiMeasurable := measurable_fst
  liftKernelP := fun _ ↦ Kernel.deterministic (fun x : X ↦ (x, x))
    (measurable_id.prodMk measurable_id)
  isMarkovLiftKernelP := fun _ ↦ inferInstance
  liftKernelP_fiber := fun _ x ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton x))]
    simp
  liftKernelC := fun _ ↦ Kernel.deterministic (fun x : X ↦ (x, x))
    (measurable_id.prodMk measurable_id)
  isMarkovLiftKernelC := fun _ ↦ inferInstance
  liftKernelC_fiber := fun _ x ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton x))]
    simp

/-- Event-triggered sensor guarantee (`d_X(X_t, x̂_{t|t}) ≤ r` almost surely given `h_t`,
line 590). -/
def EventTriggeredSensor {X : Type u₁} {A : Type u₂}
    [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {mOpt : MeasurableSpace (Option X)} [StandardBorelSpace (Option X)]
    [MeasurableSpace A] (P : POMDPModel (X × X) (Option X) A) (x0 : X) (g : X → A → X)
    (r : ℝ) : Prop :=
  ∀ t < P.horizon, ∀ h : History (Option X) A t,
    ∀ᵐ s ∂beliefState P t h, dist s.1 (eventTriggeredEst x0 g t h) ≤ r

/-- **Section 3.5 (Control with event-triggered communication, eqs. 616–624)**:
With event-triggered threshold `r ≥ 0` (`d_X(X_t, x̂_{t|t}) ≤ r`) and smooth plant dynamics and
cost (`F^P_t, F^c_t`), the abstract estimation error satisfies `η_t ≤ r`, `ε_t ≤ F^c_t(r)`, and
`δ_t ≤ F^P_t(r) + r`, yielding the sub-optimality bound of Theorem 2. -/
theorem example_5_event_triggered_control {X : Type u₁} {A : Type u₂}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] [Nonempty X]
    {mOpt : MeasurableSpace (Option X)} [StandardBorelSpace (Option X)]
    [MeasurableSpace A] [Nonempty A]
    (P : POMDPModel (X × X) (Option X) A) (x0 : X) {g : X → A → X}
    (hg : Measurable (fun p : X × A ↦ g p.1 p.2))
    (hGetD : Measurable (fun p : Option X × X ↦ p.1.getD p.2))
    {r : ℝ} (hr : 0 ≤ r) (hTrig : EventTriggeredSensor P x0 g r)
    {FP Fc : ℕ → ℝ → ℝ}
    (hSmooth : AbstractSmoothnessAssumption P (plantProjectionAbstraction X) FP Fc)
    (hSel : SatisfiesMeasurableSelection (abstractMDP P (plantProjectionAbstraction X)))
    (hLip : ∀ τ, τ + 1 < P.horizon →
      FP τ (abstractEstError P (plantProjectionAbstraction X) (eventTriggeredEst x0 g) τ) +
          abstractEstError P (plantProjectionAbstraction X) (eventTriggeredEst x0 g) (τ + 1) = 0 ∨
        MeasureTheory.lipENorm
          (mdpOptimalValue (abstractMDP P (plantProjectionAbstraction X)) hSel (τ + 1)) ≠ ⊤)
    {t : ℕ} (ht : t < P.horizon) (h : History (Option X) A t) :
    let φ := plantProjectionAbstraction X
    let E := eventTriggeredEst x0 g
    let ε : ℕ → ℝ := fun τ ↦ Fc τ (abstractEstError P φ E τ)
    let δ : ℕ → ℝ := fun τ ↦ FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1)
    abstractEstError P φ E t ≤ r ∧
      Fc t (abstractEstError P φ E t) ≤ Fc t r ∧
      (∀ (_ht1 : t + 1 < P.horizon),
        FP t (abstractEstError P φ E t) + abstractEstError P φ E (t + 1) ≤ FP t r + r) ∧
      pomdpPolicyValue P (abstractCEPolicy P φ E hSel) t h - pomdpOptimalValue P t h ≤
        2 * aisBound P.horizon ε δ (mdpOptimalValue (abstractMDP P φ) hSel) t := by
  let φ := plantProjectionAbstraction X
  let E := eventTriggeredEst x0 g
  have hbound_h : ∀ τ < P.horizon, ∀ h' : History (Option X) A τ,
      Integrable (fun s : X × X ↦ dist (φ.phi s) (E τ h')) (beliefState P τ h') ∧
        condExpState P τ (fun s : X × X ↦ dist (φ.phi s) (E τ h')) h' ≤ r := by
    intro τ hτ h'
    have hmeas : Measurable (fun s : X × X ↦ dist s.1 (E τ h')) :=
      Continuous.measurable (continuous_fst.dist continuous_const)
    have hint : Integrable (fun s : X × X ↦ dist s.1 (E τ h')) (beliefState P τ h') := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable r ?_
      filter_upwards [hTrig τ hτ h'] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hs
    refine ⟨hint, ?_⟩
    calc condExpState P τ (fun s : X × X ↦ dist s.1 (E τ h')) h'
        ≤ ∫ _ : X × X, r ∂beliefState P τ h' := by
          refine integral_mono_ae hint (integrable_const r) ?_
          filter_upwards [hTrig τ hτ h'] with s hs
          exact hs
      _ = r := by simp
  have hFin : FiniteAbstractEstimationError P φ E :=
    ⟨fun τ hτ h' ↦ (hbound_h τ hτ h').1, fun τ hτ ↦ ⟨r, by
      rintro _ ⟨h', rfl⟩; exact (hbound_h τ hτ h').2⟩⟩
  have heta : ∀ τ < P.horizon, abstractEstError P φ E τ ≤ r :=
    fun τ _ ↦ abstractEstError_le P φ hr fun h' ↦ (hbound_h τ (by assumption) h').2
  have hthm := theorem_2_main_abstract P φ (measurable_eventTriggeredEst x0 hg hGetD)
    hSel hSmooth hFin hLip ht h
  refine ⟨heta t ht, ?_, fun ht1 ↦ ?_, hthm⟩
  · exact hSmooth.mono_Fc t ht (abstractEstError_nonneg P φ hFin ht) hr (heta t ht)
  · have h1 := hSmooth.mono_FP t ht1 (abstractEstError_nonneg P φ hFin ht) hr (heta t ht)
    have h2 := heta (t + 1) ht1
    linarith

/-! ### 2. Section 3.6 & Appendix A: Control of non-homogeneous multi-particle systems -/

/-- Weighted mean abstraction `φ(x) = ∑_{i=1}^n α_i x_i : (Fin n → ℝ) → ℝ`
(Section 3.6, line 672). -/
def meanFieldPhi {n : ℕ} (α : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, α i * x i

theorem measurable_meanFieldPhi {n : ℕ} (α : Fin n → ℝ) :
    Measurable (meanFieldPhi α) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_pi_apply i)

/-- State abstraction `(ℝ, φ, δ_{m 1_n}, δ_{m 1_n})` onto the weighted mean `m ∈ ℝ`
(Section 3.6, eqs. 671–681). -/
def meanFieldAbstraction {n : ℕ} (α : Fin n → ℝ) (hSum : ∑ i : Fin n, α i = 1) :
    StateAbstraction (Fin n → ℝ) ℝ where
  phi := meanFieldPhi α
  phiMeasurable := measurable_meanFieldPhi α
  liftKernelP := fun _ ↦ Kernel.deterministic (fun m : ℝ ↦ fun _ : Fin n ↦ m)
    (Measurable.of_eval fun _ ↦ measurable_id)
  isMarkovLiftKernelP := fun _ ↦ inferInstance
  liftKernelP_fiber := fun _ m ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ ((measurable_meanFieldPhi α) (measurableSet_singleton m))]
    have hmem : (fun _ : Fin n ↦ m) ∈ meanFieldPhi α ⁻¹' {m} := by
      simp [meanFieldPhi, ← Finset.sum_mul, hSum]
    simp [hmem]
  liftKernelC := fun _ ↦ Kernel.deterministic (fun m : ℝ ↦ fun _ : Fin n ↦ m)
    (Measurable.of_eval fun _ ↦ measurable_id)
  isMarkovLiftKernelC := fun _ ↦ inferInstance
  liftKernelC_fiber := fun _ m ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ ((measurable_meanFieldPhi α) (measurableSet_singleton m))]
    have hmem : (fun _ : Fin n ↦ m) ∈ meanFieldPhi α ⁻¹' {m} := by
      simp [meanFieldPhi, ← Finset.sum_mul, hSum]
    simp [hmem]

/-- Non-homogeneous `n`-particle system dynamics and cost parameters (Assumptions 7 & 8,
eqs. `eq:mean-field-dynamics` and `eq:mean-field-cost`). -/
structure MeanFieldSystem (n : ℕ) (A : Type u₁) (W : Type u₂)
    [MeasurableSpace A] [MeasurableSpace W] where
  /-- Convex particle weights `α_i ≥ 0`, `∑_i α_i = 1`. -/
  weights : Fin n → ℝ
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_sum : ∑ i : Fin n, weights i = 1
  /-- I.i.d. disturbance distribution `P_W ∈ Δ(W)`. -/
  noiseDist : Measure W
  isProbNoise : IsProbabilityMeasure noiseDist
  /-- Shared mean-field drift `f̄(m, a, w)`. -/
  meanDrift : ℝ → A → W → ℝ
  meanDriftMeasurable : ∀ a : A, Measurable (fun q : ℝ × W ↦ meanDrift q.1 a q.2)
  /-- Lipschitz constant `L^{f̄} ≥ 0` of `f̄` in `m`. -/
  lipMeanDrift : ℝ≥0
  meanDrift_lip : ∀ m m' a w, |meanDrift m a w - meanDrift m' a w| ≤ (lipMeanDrift : ℝ) * |m - m'|
  /-- Heterogeneous particle-specific dynamics `f^i(x, a, w)`. -/
  pertDrift : Fin n → (Fin n → ℝ) → A → W → ℝ
  pertDriftMeasurable : ∀ i a, Measurable (fun q : (Fin n → ℝ) × W ↦ pertDrift i q.1 a q.2)
  /-- Uniform bounds `γ^i ≥ 0` on `|f^i(x, a, w)|`. -/
  pertDriftBound : Fin n → ℝ
  pertDriftBound_nonneg : ∀ i, 0 ≤ pertDriftBound i
  pertDrift_abs_le : ∀ i x a w, |pertDrift i x a w| ≤ pertDriftBound i
  /-- Shared mean-field cost `ℓ̄(m, a)`. -/
  meanCost : ℝ → A → ℝ
  /-- Lipschitz constant `L^{ℓ̄} ≥ 0` of `ℓ̄` in `m`. -/
  lipMeanCost : ℝ≥0
  meanCost_lip : ∀ m m' a, |meanCost m a - meanCost m' a| ≤ (lipMeanCost : ℝ) * |m - m'|
  /-- Heterogeneous state-dependent cost `ℓ(x, a)`. -/
  pertCost : (Fin n → ℝ) → A → ℝ
  /-- Uniform bound `β ≥ 0` on `|ℓ(x, a)|`. -/
  pertCostBound : ℝ
  pertCostBound_nonneg : 0 ≤ pertCostBound
  pertCost_abs_le : ∀ x a, |pertCost x a| ≤ pertCostBound

/-- One-step particle transition map `X_{t+1}^i = f̄(M_t, a, w) + f^i(X_t, a, w)` (eq. 637). -/
def MeanFieldSystem.stepMap {n : ℕ} {A : Type u₁} {W : Type u₂}
    [MeasurableSpace A] [MeasurableSpace W] (sys : MeanFieldSystem n A W)
    (x : Fin n → ℝ) (a : A) (w : W) (i : Fin n) : ℝ :=
  sys.meanDrift (meanFieldPhi sys.weights x) a w + sys.pertDrift i x a w

/-- Total per-step particle cost `c(x, a) = ℓ̄(M, a) + ℓ(x, a)` (eq. 654). -/
def MeanFieldSystem.totalCost {n : ℕ} {A : Type u₁} {W : Type u₂}
    [MeasurableSpace A] [MeasurableSpace W] (sys : MeanFieldSystem n A W)
    (x : Fin n → ℝ) (a : A) : ℝ :=
  sys.meanCost (meanFieldPhi sys.weights x) a + sys.pertCost x a

/-- **Lemma 1 (`lem:mean_field`, Appendix A)**:
Under Assumptions 7 and 8 (`MeanFieldSystem`), any POMDP `P` whose state kernel and cost match
`sys.stepMap` and `sys.totalCost` satisfies `AbstractSmoothnessAssumption` with respect to
`meanFieldAbstraction` with
`F^c_t(r) = L^{ℓ̄} r + 2 β` and `F^P_t(r) = L^{f̄} r + 2 ∑_{i=1}^n α_i γ^i`. -/
theorem lemma_4_mean_field {n : ℕ} {Y : Type u₁} {A : Type u₂} {W : Type u₃}
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace W]
    (P : POMDPModel (Fin n → ℝ) Y A) (sys : MeanFieldSystem n A W)
    (hStateKer : ∀ t, t + 1 < P.horizon → ∀ (x : Fin n → ℝ) (a : A),
      stateKernel P t (x, a) = sys.noiseDist.map (fun w ↦ sys.stepMap x a w))
    (hCostEq : ∀ t < P.horizon, ∀ (x : Fin n → ℝ) (a : A),
      P.cost t x a = sys.totalCost x a) :
    let φ := meanFieldAbstraction sys.weights sys.weights_sum
    let γBar : ℝ := ∑ i : Fin n, sys.weights i * sys.pertDriftBound i
    let Fc : ℕ → ℝ → ℝ := fun _ r ↦ (sys.lipMeanCost : ℝ) * r + 2 * sys.pertCostBound
    let FP : ℕ → ℝ → ℝ := fun _ r ↦ (sys.lipMeanDrift : ℝ) * r + 2 * γBar
    AbstractSmoothnessAssumption P φ FP Fc := by
  intro φ γBar Fc FP
  have _ : IsProbabilityMeasure sys.noiseDist := sys.isProbNoise
  have hγ_nonneg : 0 ≤ γBar :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (sys.pertDriftBound_nonneg i)
  refine
    { concave_FP := fun _ _ ↦
        ((LinearMap.mulLeft ℝ (sys.lipMeanDrift : ℝ)).concaveOn (convex_Ici 0)).add
          (concaveOn_const (2 * γBar) (convex_Ici 0))
      mono_FP := fun _ _ _ _ _ _ hxy ↦ by
        dsimp only [FP]
        nlinarith [(sys.lipMeanDrift).coe_nonneg]
      nonneg_FP := fun _ _ r hr ↦ by
        dsimp only [FP]
        nlinarith [(sys.lipMeanDrift).coe_nonneg]
      concave_Fc := fun _ _ ↦
        ((LinearMap.mulLeft ℝ (sys.lipMeanCost : ℝ)).concaveOn (convex_Ici 0)).add
          (concaveOn_const (2 * sys.pertCostBound) (convex_Ici 0))
      mono_Fc := fun _ _ _ _ _ _ hxy ↦ by
        dsimp only [Fc]
        nlinarith [(sys.lipMeanCost).coe_nonneg]
      nonneg_Fc := fun _ _ r hr ↦ by
        dsimp only [Fc]
        nlinarith [(sys.lipMeanCost).coe_nonneg, sys.pertCostBound_nonneg]
      lip_P := fun t ht x x' a ↦ ?_
      lip_c := fun t ht x x' a ↦ ?_ }
  · -- Proof of eq. (335) via identical-noise coupling `W = W'` (Appendix A, eqs. 990–1008)
    let M : W → ℝ := fun w ↦ meanFieldPhi sys.weights (sys.stepMap x a w)
    let M' : W → ℝ := fun w ↦ meanFieldPhi sys.weights (sys.stepMap x' a w)
    have hstep_meas : Measurable (fun w : W ↦ sys.stepMap x a w) :=
      Measurable.of_eval fun i ↦
        ((sys.meanDriftMeasurable a).comp (measurable_const.prodMk measurable_id)).add
          ((sys.pertDriftMeasurable i a).comp (measurable_const.prodMk measurable_id))
    have hstep'_meas : Measurable (fun w : W ↦ sys.stepMap x' a w) :=
      Measurable.of_eval fun i ↦
        ((sys.meanDriftMeasurable a).comp (measurable_const.prodMk measurable_id)).add
          ((sys.pertDriftMeasurable i a).comp (measurable_const.prodMk measurable_id))
    have hM_meas : Measurable M := (measurable_meanFieldPhi sys.weights).comp hstep_meas
    have hM'_meas : Measurable M' := (measurable_meanFieldPhi sys.weights).comp hstep'_meas
    have habs_step : ∀ w : W,
        |M w - M' w| ≤ (sys.lipMeanDrift : ℝ) * |meanFieldPhi sys.weights x -
          meanFieldPhi sys.weights x'| + 2 * γBar := by
      intro w
      have hMw : M w = sys.meanDrift (meanFieldPhi sys.weights x) a w +
          ∑ i : Fin n, sys.weights i * sys.pertDrift i x a w := by
        simp [M, meanFieldPhi, MeanFieldSystem.stepMap, mul_add, Finset.sum_add_distrib,
          ← Finset.sum_mul, sys.weights_sum]
      have hM'w : M' w = sys.meanDrift (meanFieldPhi sys.weights x') a w +
          ∑ i : Fin n, sys.weights i * sys.pertDrift i x' a w := by
        simp [M', meanFieldPhi, MeanFieldSystem.stepMap, mul_add, Finset.sum_add_distrib,
          ← Finset.sum_mul, sys.weights_sum]
      have hpert_sum : |∑ i : Fin n, sys.weights i * (sys.pertDrift i x a w -
          sys.pertDrift i x' a w)| ≤ 2 * γBar := by
        calc |∑ i : Fin n, sys.weights i * (sys.pertDrift i x a w - sys.pertDrift i x' a w)|
            ≤ ∑ i : Fin n, |sys.weights i * (sys.pertDrift i x a w - sys.pertDrift i x' a w)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, sys.weights i * (2 * sys.pertDriftBound i) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (sys.weights_nonneg i)]
              refine mul_le_mul_of_nonneg_left ?_ (sys.weights_nonneg i)
              have h1 := sys.pertDrift_abs_le i x a w
              have h2 := sys.pertDrift_abs_le i x' a w
              have htri := abs_sub_le (sys.pertDrift i x a w) 0 (sys.pertDrift i x' a w)
              simp only [sub_zero, zero_sub, abs_neg] at htri
              linarith
          _ = 2 * γBar := by
              dsimp only [γBar]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hdiff : M w - M' w =
          (sys.meanDrift (meanFieldPhi sys.weights x) a w -
            sys.meanDrift (meanFieldPhi sys.weights x') a w) +
          ∑ i : Fin n, sys.weights i * (sys.pertDrift i x a w - sys.pertDrift i x' a w) := by
        rw [hMw, hM'w]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      calc |M w - M' w|
          ≤ |sys.meanDrift (meanFieldPhi sys.weights x) a w -
              sys.meanDrift (meanFieldPhi sys.weights x') a w| +
            |∑ i : Fin n, sys.weights i * (sys.pertDrift i x a w - sys.pertDrift i x' a w)| := by
              rw [hdiff]; exact abs_add_le _ _
        _ ≤ (sys.lipMeanDrift : ℝ) * |meanFieldPhi sys.weights x -
              meanFieldPhi sys.weights x'| + 2 * γBar :=
              add_le_add (sys.meanDrift_lip _ _ a w) hpert_sum
    have hlaw1 : abstractedStateKernel P φ t (x, a) = sys.noiseDist.map M := by
      rw [abstractedStateKernel_apply, hStateKer t ht x a,
        Measure.map_map φ.phiMeasurable hstep_meas]
      rfl
    have hlaw2 : abstractedStateKernel P φ t (x', a) = sys.noiseDist.map M' := by
      rw [abstractedStateKernel_apply, hStateKer t ht x' a,
        Measure.map_map φ.phiMeasurable hstep'_meas]
      rfl
    let π : Measure (ℝ × ℝ) := sys.noiseDist.map (fun w ↦ (M w, M' w))
    have hπ : TauCeti.IsCoupling π (sys.noiseDist.map M) (sys.noiseDist.map M') :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hM_meas.prodMk hM'_meas)]; rfl,
       by rw [Measure.snd, Measure.map_map measurable_snd (hM_meas.prodMk hM'_meas)]; rfl⟩
    rw [hlaw1, hlaw2]
    have hB_nonneg : 0 ≤ (sys.lipMeanDrift : ℝ) *
        |meanFieldPhi sys.weights x - meanFieldPhi sys.weights x'| + 2 * γBar :=
      add_nonneg (mul_nonneg (sys.lipMeanDrift).coe_nonneg (abs_nonneg _))
        (mul_nonneg (by norm_num) hγ_nonneg)
    calc TauCeti.wassersteinEDist 1 (sys.noiseDist.map M) (sys.noiseDist.map M')
        ≤ eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π := TauCeti.wassersteinEDist_le hπ 1
      _ = ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂π := by
          rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
          simp only [eNorm_eq_self]
      _ = ∫⁻ w : W, edist (M w) (M' w) ∂sys.noiseDist :=
          lintegral_map measurable_edist (hM_meas.prodMk hM'_meas)
      _ ≤ ∫⁻ _ : W, ENNReal.ofReal ((sys.lipMeanDrift : ℝ) *
            |meanFieldPhi sys.weights x - meanFieldPhi sys.weights x'| + 2 * γBar)
            ∂sys.noiseDist := by
          refine lintegral_mono fun w ↦ ?_
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (habs_step w)
      _ = ENNReal.ofReal ((sys.lipMeanDrift : ℝ) *
            |meanFieldPhi sys.weights x - meanFieldPhi sys.weights x'| + 2 * γBar) := by
          simp
      _ = ENNReal.ofReal (FP t (dist (φ.phi x) (φ.phi x'))) := by
          simp [FP, φ, meanFieldAbstraction, Real.dist_eq]
  · -- Proof of eq. (339) via triangle inequality (Appendix A, eqs. 983–987)
    rw [hCostEq t ht x a, hCostEq t ht x' a]
    dsimp only [MeanFieldSystem.totalCost, Fc, φ, meanFieldAbstraction]
    rw [Real.dist_eq]
    have hdiff : (sys.meanCost (meanFieldPhi sys.weights x) a + sys.pertCost x a) -
        (sys.meanCost (meanFieldPhi sys.weights x') a + sys.pertCost x' a) =
        (sys.meanCost (meanFieldPhi sys.weights x) a -
          sys.meanCost (meanFieldPhi sys.weights x') a) +
        (sys.pertCost x a - sys.pertCost x' a) := by ring
    have hpert_c : |sys.pertCost x a - sys.pertCost x' a| ≤ 2 * sys.pertCostBound := by
      have h1 := sys.pertCost_abs_le x a
      have h2 := sys.pertCost_abs_le x' a
      have htri := abs_sub_le (sys.pertCost x a) 0 (sys.pertCost x' a)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith
    calc |(sys.meanCost (meanFieldPhi sys.weights x) a + sys.pertCost x a) -
            (sys.meanCost (meanFieldPhi sys.weights x') a + sys.pertCost x' a)|
        ≤ |sys.meanCost (meanFieldPhi sys.weights x) a -
            sys.meanCost (meanFieldPhi sys.weights x') a| +
          |sys.pertCost x a - sys.pertCost x' a| := by
            rw [hdiff]; exact abs_add_le _ _
      _ ≤ (sys.lipMeanCost : ℝ) * |meanFieldPhi sys.weights x - meanFieldPhi sys.weights x'| +
            2 * sys.pertCostBound :=
            add_le_add (sys.meanCost_lip _ _ a) hpert_c

/-- **Section 3.6 (eq. `eq:lemma1_bound`)**:
Under coordinatewise bounded observation noise `|X^i_t - Y^i_t| ≤ r^i` a.s. and weighted-mean
estimator `ℰ_t(h_t) = ∑_i α_i y^i_t`, we have `η_t ≤ r̄ := ∑_i α_i r^i`,
`ε_t ≤ L^{ℓ̄} r̄ + 2 β`, `δ_t ≤ (L^{f̄} + 1) r̄ + 2 γ̄`, and if `Lip(V^{M̃}_{τ+1}) ≤ L_V`
for all `τ`, then `W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t)` is bounded by
`2 [(T - t) (L^{ℓ̄} r̄ + 2 β) + (T - 1 - t) ((L^{f̄} + 1) r̄ + 2 γ̄) L_V]`. -/
theorem example_6_mean_field_bound {n : ℕ} {A : Type u₁} {W : Type u₂}
    [MeasurableSpace A] [Nonempty A] [MeasurableSpace W]
    (P : POMDPModel (Fin n → ℝ) (Fin n → ℝ) A) (sys : MeanFieldSystem n A W)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hNoise : ∀ t < P.horizon, ∀ h : History (Fin n → ℝ) A t,
      ∀ᵐ x ∂beliefState P t h, ∀ i : Fin n, |x i - lastObs h i| ≤ r i)
    (hStateKer : ∀ t, t + 1 < P.horizon → ∀ (x : Fin n → ℝ) (a : A),
      stateKernel P t (x, a) = sys.noiseDist.map (fun w ↦ sys.stepMap x a w))
    (hCostEq : ∀ t < P.horizon, ∀ (x : Fin n → ℝ) (a : A),
      P.cost t x a = sys.totalCost x a)
    (hSel : SatisfiesMeasurableSelection
      (abstractMDP P (meanFieldAbstraction sys.weights sys.weights_sum)))
    {LV : ℝ}
    (hLV : ∀ τ, τ + 1 < P.horizon →
      MeasureTheory.lipENorm
          (mdpOptimalValue (abstractMDP P (meanFieldAbstraction sys.weights sys.weights_sum))
            hSel (τ + 1)) ≠ ⊤ ∧
        lipConst
          (mdpOptimalValue (abstractMDP P (meanFieldAbstraction sys.weights sys.weights_sum))
            hSel (τ + 1)) ≤ LV)
    {t : ℕ} (ht : t < P.horizon) (h : History (Fin n → ℝ) A t) :
    let φ := meanFieldAbstraction sys.weights sys.weights_sum
    let E : (τ : ℕ) → History (Fin n → ℝ) A τ → ℝ :=
      fun _ h' ↦ meanFieldPhi sys.weights (lastObs h')
    let rBar : ℝ := ∑ i : Fin n, sys.weights i * r i
    let γBar : ℝ := ∑ i : Fin n, sys.weights i * sys.pertDriftBound i
    pomdpPolicyValue P (abstractCEPolicy P φ E hSel) t h - pomdpOptimalValue P t h ≤
      2 * (((P.horizon - t : ℕ) : ℝ) * ((sys.lipMeanCost : ℝ) * rBar + 2 * sys.pertCostBound) +
        ((P.horizon - 1 - t : ℕ) : ℝ) *
          (((sys.lipMeanDrift : ℝ) + 1) * rBar + 2 * γBar) * LV) := by
  intro φ E rBar γBar
  have hrBar_nonneg : 0 ≤ rBar :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (hr i)
  have hγBar_nonneg : 0 ≤ γBar :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (sys.pertDriftBound_nonneg i)
  have hpt : ∀ τ < P.horizon, ∀ h' : History (Fin n → ℝ) A τ,
      ∀ᵐ x ∂beliefState P τ h', dist (φ.phi x) (E τ h') ≤ rBar := by
    intro τ hτ h'
    filter_upwards [hNoise τ hτ h'] with x hx
    change |meanFieldPhi sys.weights x - meanFieldPhi sys.weights (lastObs h')| ≤ rBar
    have hdiff : meanFieldPhi sys.weights x - meanFieldPhi sys.weights (lastObs h') =
        ∑ i : Fin n, sys.weights i * (x i - lastObs h' i) := by
      simp [meanFieldPhi, ← Finset.sum_sub_distrib, mul_sub]
    calc |meanFieldPhi sys.weights x - meanFieldPhi sys.weights (lastObs h')|
        ≤ ∑ i : Fin n, |sys.weights i * (x i - lastObs h' i)| := by
            rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, sys.weights i * r i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (sys.weights_nonneg i)]
            exact mul_le_mul_of_nonneg_left (hx i) (sys.weights_nonneg i)
  have hbound_h : ∀ τ < P.horizon, ∀ h' : History (Fin n → ℝ) A τ,
      Integrable (fun x ↦ dist (φ.phi x) (E τ h')) (beliefState P τ h') ∧
        condExpState P τ (fun x ↦ dist (φ.phi x) (E τ h')) h' ≤ rBar := by
    intro τ hτ h'
    have hmeas : Measurable (fun x : Fin n → ℝ ↦ dist (φ.phi x) (E τ h')) :=
      φ.phiMeasurable.dist measurable_const
    have hint : Integrable (fun x ↦ dist (φ.phi x) (E τ h')) (beliefState P τ h') := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable rBar ?_
      filter_upwards [hpt τ hτ h'] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hx
    refine ⟨hint, ?_⟩
    calc condExpState P τ (fun x ↦ dist (φ.phi x) (E τ h')) h'
        ≤ ∫ _ : Fin n → ℝ, rBar ∂beliefState P τ h' := by
          refine integral_mono_ae hint (integrable_const rBar) ?_
          filter_upwards [hpt τ hτ h'] with x hx
          exact hx
      _ = rBar := by simp
  have hFin : FiniteAbstractEstimationError P φ E :=
    ⟨fun τ hτ h' ↦ (hbound_h τ hτ h').1, fun τ hτ ↦ ⟨rBar, by
      rintro _ ⟨h', rfl⟩; exact (hbound_h τ hτ h').2⟩⟩
  have heta : ∀ τ < P.horizon, abstractEstError P φ E τ ≤ rBar :=
    fun τ _ ↦ abstractEstError_le P φ hrBar_nonneg fun h' ↦ (hbound_h τ (by assumption) h').2
  have hSmooth := lemma_4_mean_field P sys hStateKer hCostEq
  have hEMeas : ∀ τ : ℕ, Measurable (E τ) := fun τ ↦
    (measurable_meanFieldPhi sys.weights).comp (measurable_lastObs τ)
  have hthm := theorem_2_main_abstract P φ hEMeas hSel hSmooth hFin
    (fun τ hτ ↦ Or.inr (hLV τ hτ).1) ht h
  let C1 : ℝ := (sys.lipMeanCost : ℝ) * rBar + 2 * sys.pertCostBound
  let C2 : ℝ := ((sys.lipMeanDrift : ℝ) + 1) * rBar + 2 * γBar
  have hC1_nonneg : 0 ≤ C1 := add_nonneg
    (mul_nonneg (sys.lipMeanCost).coe_nonneg hrBar_nonneg)
    (mul_nonneg (by norm_num) sys.pertCostBound_nonneg)
  have hC2_nonneg : 0 ≤ C2 := add_nonneg
    (mul_nonneg (by linarith [(sys.lipMeanDrift).coe_nonneg]) hrBar_nonneg)
    (mul_nonneg (by norm_num) hγBar_nonneg)
  have hbnd : aisBound P.horizon
      (fun τ ↦ (sys.lipMeanCost : ℝ) * abstractEstError P φ E τ + 2 * sys.pertCostBound)
      (fun τ ↦ ((sys.lipMeanDrift : ℝ) * abstractEstError P φ E τ + 2 * γBar) +
        abstractEstError P φ E (τ + 1))
      (mdpOptimalValue (abstractMDP P φ) hSel) t ≤
      ((P.horizon - t : ℕ) : ℝ) * C1 + ((P.horizon - 1 - t : ℕ) : ℝ) * C2 * LV := by
    rw [aisBound_of_lt _ _ _ ht]
    have hfirst :
        (sys.lipMeanCost : ℝ) * abstractEstError P φ E t + 2 * sys.pertCostBound ≤ C1 := by
      dsimp only [C1]
      gcongr
      exact heta t ht
    have hsum : ∑ τ ∈ Finset.Ico t (P.horizon - 1),
        (((sys.lipMeanDrift : ℝ) * abstractEstError P φ E τ + 2 * γBar +
          abstractEstError P φ E (τ + 1)) *
          lipConst (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1)) +
          ((sys.lipMeanCost : ℝ) * abstractEstError P φ E (τ + 1) + 2 * sys.pertCostBound)) ≤
        ((P.horizon - 1 - t : ℕ) : ℝ) * (C2 * LV + C1) := by
      calc ∑ τ ∈ Finset.Ico t (P.horizon - 1), _
          ≤ ∑ _ ∈ Finset.Ico t (P.horizon - 1), (C2 * LV + C1) := by
            refine Finset.sum_le_sum fun τ hτ ↦ ?_
            rw [Finset.mem_Ico] at hτ
            have hτ1 : τ + 1 < P.horizon := by omega
            have hd1 : (sys.lipMeanDrift : ℝ) * abstractEstError P φ E τ + 2 * γBar +
                abstractEstError P φ E (τ + 1) ≤ C2 := by
              dsimp only [C2]
              have h_a :=
                mul_le_mul_of_nonneg_left (heta τ (by omega)) (sys.lipMeanDrift).coe_nonneg
              have h_b := heta (τ + 1) hτ1
              linarith
            have hc1 : (sys.lipMeanCost : ℝ) * abstractEstError P φ E (τ + 1) +
                2 * sys.pertCostBound ≤ C1 := by
              dsimp only [C1]
              gcongr
              exact heta (τ + 1) hτ1
            have hprod : ((sys.lipMeanDrift : ℝ) * abstractEstError P φ E τ + 2 * γBar +
                abstractEstError P φ E (τ + 1)) *
                lipConst (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1)) ≤ C2 * LV :=
              mul_le_mul hd1 (hLV τ hτ1).2 (lipConst_nonneg _) hC2_nonneg
            linarith
        _ = ((P.horizon - 1 - t : ℕ) : ℝ) * (C2 * LV + C1) := by
            simp [Nat.card_Ico]; ring
    have hcount : ((P.horizon - t : ℕ) : ℝ) = 1 + ((P.horizon - 1 - t : ℕ) : ℝ) := by
      have hnat : P.horizon - t = 1 + (P.horizon - 1 - t) := by omega
      exact_mod_cast hnat
    rw [hcount]
    linarith
  dsimp only [C1, C2] at hbnd
  linarith

private def trivialMeanFieldSys : MeanFieldSystem 1 Unit Unit where
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  weights_sum := by simp
  noiseDist := Measure.dirac ()
  isProbNoise := inferInstance
  meanDrift := fun _ _ _ ↦ 0
  meanDriftMeasurable := fun _ ↦ measurable_const
  lipMeanDrift := 0
  meanDrift_lip := fun _ _ _ _ ↦ by simp
  pertDrift := fun _ _ _ _ ↦ 0
  pertDriftMeasurable := fun _ _ ↦ measurable_const
  pertDriftBound := fun _ ↦ 0
  pertDriftBound_nonneg := fun _ ↦ le_rfl
  pertDrift_abs_le := fun _ _ _ _ ↦ by simp
  meanCost := fun _ _ ↦ 0
  lipMeanCost := 0
  meanCost_lip := fun _ _ _ ↦ by simp
  pertCost := fun _ _ ↦ 0
  pertCostBound := 0
  pertCostBound_nonneg := le_rfl
  pertCost_abs_le := fun _ _ ↦ by simp

private def trivialMeanFieldPOMDP : POMDPModel (Fin 1 → ℝ) Unit Unit where
  horizon := 2
  initDist := Measure.dirac ((fun _ ↦ (0 : ℝ)), ())
  isProbInit := inferInstance
  kernel := fun _ ↦
    Kernel.deterministic (fun _ : (Fin 1 → ℝ) × Unit ↦ ((fun _ ↦ (0 : ℝ)), ()))
      measurable_const
  isMarkovKernel := fun _ ↦ inferInstance
  cost := fun _ _ _ ↦ 0
  costMeasurable := fun _ ↦ measurable_const
  costBound := 0
  costBound_nonneg := le_rfl
  cost_abs_le := fun _ _ _ _ ↦ by simp

private lemma trivialMeanField_stateKer :
    ∀ t, t + 1 < trivialMeanFieldPOMDP.horizon → ∀ (x : Fin 1 → ℝ) (a : Unit),
      stateKernel trivialMeanFieldPOMDP t (x, a) =
        trivialMeanFieldSys.noiseDist.map (fun w ↦ trivialMeanFieldSys.stepMap x a w) := by
  intro t _ x a
  rw [stateKernel_apply]
  dsimp [trivialMeanFieldPOMDP, trivialMeanFieldSys]
  rw [Kernel.deterministic_apply, Measure.fst, Measure.map_dirac, Measure.map_dirac]
  congr 1
  funext i
  dsimp [MeanFieldSystem.stepMap, trivialMeanFieldSys]
  simp

private lemma trivialMeanField_costEq :
    ∀ t < trivialMeanFieldPOMDP.horizon, ∀ (x : Fin 1 → ℝ) (a : Unit),
      trivialMeanFieldPOMDP.cost t x a = trivialMeanFieldSys.totalCost x a := by
  intro t _ x a
  simp [trivialMeanFieldPOMDP, trivialMeanFieldSys, MeanFieldSystem.totalCost]

/-- **Section 3.6 Counterexample (`README.md#formalization-notes`)**:
In Section 3.6 (eq. 722), the paper writes `δ_t ≤ L^{f̄} r̄ + 2 γ̄`, omitting the `+ η_{t+1} ≤ r̄`
term from Theorem 2's `δ_t = F^P_t(η_t) + η_{t+1}`. On a 1-particle (`n = 1`), 2-stage (`T = 2`)
system with `L^{f̄} = 0`, `γ̄ = 0`, `r̄ = 1`, `η_0 = 0 ≤ r̄`, and `η_1 = 1 ≤ r̄`, all standing
assumptions of Section 3.6 hold while `δ_0 = F^P_0(η_0) + η_1 = 1 > 0 = L^{f̄} r̄ + 2 γ̄`. -/
theorem example_6_delta_typo_counterexample :
    ∃ (P : POMDPModel (Fin 1 → ℝ) Unit Unit) (sys : MeanFieldSystem 1 Unit Unit)
      (E : (τ : ℕ) → History Unit Unit τ → ℝ) (rBar : ℝ),
      P.horizon = 2 ∧
      0 ≤ rBar ∧
      (∀ t, t + 1 < P.horizon → ∀ (x : Fin 1 → ℝ) (a : Unit),
        stateKernel P t (x, a) = sys.noiseDist.map (fun w ↦ sys.stepMap x a w)) ∧
      (∀ t < P.horizon, ∀ (x : Fin 1 → ℝ) (a : Unit),
        P.cost t x a = sys.totalCost x a) ∧
      let φ := meanFieldAbstraction sys.weights sys.weights_sum
      let γBar : ℝ := ∑ i : Fin 1, sys.weights i * sys.pertDriftBound i
      FiniteAbstractEstimationError P φ E ∧
      (∀ t < P.horizon, abstractEstError P φ E t ≤ rBar) ∧
      (sys.lipMeanDrift : ℝ) * rBar + 2 * γBar <
        ((sys.lipMeanDrift : ℝ) * abstractEstError P φ E 0 + 2 * γBar) +
          abstractEstError P φ E 1 := by
  let xZero : Fin 1 → ℝ := fun _ ↦ 0
  let sys := trivialMeanFieldSys
  let P := trivialMeanFieldPOMDP
  let E : (τ : ℕ) → History Unit Unit τ → ℝ := fun τ _ ↦ if τ = 0 then 0 else 1
  refine ⟨P, sys, E, 1, rfl, zero_le_one, trivialMeanField_stateKer, trivialMeanField_costEq, ?_⟩
  intro φ γBar
  have hbel0 : ∀ h : History Unit Unit 0, beliefState P 0 h = Measure.dirac xZero := by
    intro h
    cases h with
    | init y =>
      cases y
      have hdis :=
        beliefState_disintegrates_trajMeasure P (fun _ _ ↦ ()) (fun _ ↦ measurable_const) 0
      have hswap : ((trajMeasure P (fun _ _ ↦ ()) (fun _ ↦ measurable_const) 0).map Prod.swap) =
          Measure.dirac (History.init (), xZero) := by
        ext M hM
        rw [trajMeasure_zero]
        dsimp [P, trivialMeanFieldPOMDP]
        have hf0 : Measurable (fun p : (Fin 1 → ℝ) × Unit ↦ (p.1, History.init (A := Unit) p.2)) :=
          measurable_fst.prodMk (measurable_historyInit.comp measurable_snd)
        rw [Measure.map_apply measurable_swap hM, Measure.map_apply hf0 (measurable_swap hM),
          Measure.dirac_apply' _ (hf0 (measurable_swap hM)), Measure.dirac_apply' _ hM]
        rfl
      have hfst : (Measure.dirac (History.init (A := Unit) (), xZero)).fst =
          Measure.dirac (History.init (A := Unit) ()) := by
        ext M hM
        rw [Measure.fst, Measure.map_apply measurable_fst hM,
          Measure.dirac_apply' _ (measurable_fst hM), Measure.dirac_apply' _ hM]
        rfl
      rw [hswap, hfst] at hdis
      let U : Set (History Unit Unit 0 × (Fin 1 → ℝ)) := Prod.snd ⁻¹' {xZero}ᶜ
      have hU : MeasurableSet U := measurable_snd (measurableSet_singleton xZero).compl
      have hU0 : (Measure.dirac (History.init ()) ⊗ₘ beliefState P 0) U = 0 := by
        rw [hdis, Measure.dirac_apply' _ hU]
        simp [U]
      rw [Measure.compProd_apply hU,
        lintegral_dirac' (History.init (A := Unit) ()) (Kernel.measurable_kernel_prodMk_left hU)]
        at hU0
      have hpreU : Prod.mk (History.init (A := Unit) ()) ⁻¹' U = {xZero}ᶜ := by
        ext x; simp [U]
      have hcompl0 : beliefState P 0 (History.init ()) {xZero}ᶜ = 0 := by
        simpa [hpreU] using hU0
      have hsing1 : beliefState P 0 (History.init ()) {xZero} = 1 :=
        (prob_compl_eq_zero_iff (measurableSet_singleton xZero)).1 hcompl0
      ext M hM
      rw [Measure.dirac_apply' _ hM]
      by_cases hx : xZero ∈ M
      · simp only [Set.indicator_of_mem hx, Pi.one_apply]
        apply le_antisymm prob_le_one
        calc (1 : ℝ≥0∞) = beliefState P 0 (History.init ()) {xZero} := hsing1.symm
          _ ≤ beliefState P 0 (History.init ()) M :=
              measure_mono (Set.singleton_subset_iff.2 hx)
      · simp only [Set.indicator_of_notMem hx]
        exact measure_mono_null (Set.subset_compl_singleton_iff.2 hx) hcompl0
  have hbel1 : ∀ h : History Unit Unit 1, beliefState P 1 h = Measure.dirac xZero := by
    intro h
    cases h with
    | step h0 a y1 =>
      cases h0 with
      | init y0 =>
        cases y0; cases a; cases y1
        have hpred : predBelief P 0 (History.init (), ()) = Measure.dirac (xZero, ()) := by
          rw [predBelief_apply]
          ext M hM
          rw [Measure.bind_apply hM (Kernel.aemeasurable _), hbel0 (History.init ()),
            lintegral_dirac' _ (Kernel.measurable_coe _ hM), Kernel.comap_apply]
          dsimp [P, trivialMeanFieldPOMDP]
          rw [Kernel.deterministic_apply, Measure.dirac_apply' _ hM]
        have hpredObs : predObsBelief P 0 (History.init (), ()) = Measure.dirac () := by
          ext M hM
          rw [predObsBelief_apply, hpred, Measure.snd, Measure.map_apply measurable_snd hM,
            Measure.dirac_apply' _ (measurable_snd hM), Measure.dirac_apply' _ hM]
          rfl
        have h_int := integral_predBelief_eq P 0 (History.init ()) ()
          (g := fun q : (Fin 1 → ℝ) × Unit ↦ if q.1 = xZero then (0 : ℝ) else 1)
          (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
            measurable_const measurable_const)
          (B := 1) (fun q ↦ by split_ifs <;> norm_num)
        rw [hpred, hpredObs, integral_dirac, integral_dirac] at h_int
        simp only [↓reduceIte] at h_int
        have hzero_ae : ∀ᵐ s' ∂beliefState P 1 (History.step (History.init ()) () ()),
            (if s' = xZero then (0 : ℝ) else 1) = 0 := by
          have hint_g : Integrable (fun s' : Fin 1 → ℝ ↦ if s' = xZero then (0 : ℝ) else 1)
              (beliefState P 1 (History.step (History.init ()) () ())) :=
            Integrable.of_bound
              (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
                measurable_const measurable_const).aestronglyMeasurable 1
              (.of_forall fun s' ↦ by split_ifs <;> norm_num)
          exact (integral_eq_zero_iff_of_nonneg
            (fun s' ↦ by split_ifs <;> norm_num) hint_g).1 h_int.symm
        ext M hM
        rw [Measure.dirac_apply' _ hM]
        have h1 : ∀ᵐ s' ∂beliefState P 1 (History.step (History.init ()) () ()),
            M.indicator (fun _ ↦ (1 : ℝ≥0∞)) s' = M.indicator (fun _ ↦ (1 : ℝ≥0∞)) xZero := by
          filter_upwards [hzero_ae] with s' hs'
          have hsq : s' = xZero := by by_contra hne; simp [hne] at hs'
          rw [hsq]
        calc beliefState P 1 (History.step (History.init ()) () ()) M
            = ∫⁻ s', M.indicator 1 s'
                ∂beliefState P 1 (History.step (History.init ()) () ()) :=
              (lintegral_indicator_one hM).symm
          _ = ∫⁻ _ : Fin 1 → ℝ, M.indicator (fun _ ↦ (1 : ℝ≥0∞)) xZero
                ∂beliefState P 1 (History.step (History.init ()) () ()) :=
              lintegral_congr_ae h1
          _ = M.indicator (fun _ ↦ (1 : ℝ≥0∞)) xZero := by simp
  have hcond : ∀ t < P.horizon, ∀ h : History Unit Unit t,
      Integrable (fun x ↦ dist (φ.phi x) (E t h)) (beliefState P t h) ∧
        condExpState P t (fun x ↦ dist (φ.phi x) (E t h)) h = if t = 0 then 0 else 1 := by
    intro t ht h
    cases t with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [hbel0 h]; exact integrable_dirac (by norm_num)
      · rw [condExpState_apply, hbel0 h, integral_dirac]
        simp [φ, meanFieldAbstraction, meanFieldPhi, sys, trivialMeanFieldSys, E, xZero]
    | succ m =>
      have hm0 : m = 0 := by dsimp [P, trivialMeanFieldPOMDP] at ht; omega
      subst hm0
      refine ⟨?_, ?_⟩
      · rw [hbel1 h]; exact integrable_dirac (by norm_num)
      · rw [condExpState_apply, hbel1 h, integral_dirac]
        simp [φ, meanFieldAbstraction, meanFieldPhi, sys, trivialMeanFieldSys, E, xZero]
  have hFin : FiniteAbstractEstimationError P φ E :=
    ⟨fun t ht h ↦ (hcond t ht h).1, fun t ht ↦ ⟨1, by
      rintro _ ⟨h, rfl⟩
      dsimp only
      rw [(hcond t ht h).2]
      split_ifs <;> norm_num⟩⟩
  have h0_eq : abstractEstError P φ E 0 = 0 := by
    apply le_antisymm
    · refine abstractEstError_le P φ le_rfl fun h ↦ ?_
      change condExpState P 0 (fun x ↦ dist (φ.phi x) (E 0 h)) h ≤ 0
      rw [(hcond 0 (by dsimp [P, trivialMeanFieldPOMDP]; omega) h).2]
      simp
    · exact abstractEstError_nonneg P φ hFin (by dsimp [P, trivialMeanFieldPOMDP]; omega)
  have h1_eq : abstractEstError P φ E 1 = 1 := by
    apply le_antisymm
    · refine abstractEstError_le P φ zero_le_one fun h ↦ ?_
      change condExpState P 1 (fun x ↦ dist (φ.phi x) (E 1 h)) h ≤ 1
      rw [(hcond 1 (by dsimp [P, trivialMeanFieldPOMDP]; omega) h).2]
      simp
    · have hle := condExpState_dist_le_abstractEstError P φ hFin
        (by dsimp [P, trivialMeanFieldPOMDP]; omega) (History.step (History.init ()) () ())
      have h1val := (hcond 1 (by dsimp [P, trivialMeanFieldPOMDP]; omega)
        (History.step (History.init ()) () ())).2
      change condExpState P 1 (fun x ↦ dist (φ.phi x) (E 1 (History.step (History.init ()) () ())))
        (History.step (History.init ()) () ()) ≤ abstractEstError P φ E 1 at hle
      rw [h1val] at hle
      simpa using hle
  refine ⟨hFin, fun t ht ↦ ?_, ?_⟩
  · cases t with
    | zero => rw [h0_eq]; exact zero_le_one
    | succ m =>
      have hm0 : m = 0 := by dsimp [P, trivialMeanFieldPOMDP] at ht; omega
      subst hm0; rw [h1_eq]
  · rw [h0_eq, h1_eq]
    simp [γBar, sys, trivialMeanFieldSys]

/-! ### 3. Joint non-vacuity witness for `theorem_1_main` and `example_1_bounded_obs_noise` -/

/-- **Non-vacuity witness**: a non-degenerate 2-stage continuous-state POMDP on the compact
interval `S = Y = [0, 1/2]` (`A = Unit`, `T = 2`) with genuinely partial initial observation
`(S_0, Y_0) = (0, 1/2)`, bounded observation noise `|Y_t - S_t| ≤ 1/2`, Lipschitz dynamics
(`L^P = 1/2`), and Lipschitz cost (`L^c = 1`), where every hypothesis of `theorem_1_main` and
`example_1_bounded_obs_noise` holds jointly and yields a finite sub-optimality bound. -/
theorem joint_nonvacuity_witness :
    ∃ (_ : Nonempty (Set.Icc (0 : ℝ) (1 / 2)))
      (P : POMDPModel (Set.Icc (0 : ℝ) (1 / 2)) (Set.Icc (0 : ℝ) (1 / 2)) Unit)
      (hSel : SatisfiesMeasurableSelection P.toMDP)
      (LP Lc : ℕ → ℝ≥0),
      P.horizon = 2 ∧
      BoundedObsNoise P (1 / 2) ∧
      (∀ t, t + 1 < P.horizon → ∀ (s s' : Set.Icc (0 : ℝ) (1 / 2)) (a : Unit),
        TauCeti.wassersteinEDist 1 (stateKernel P t (s, a)) (stateKernel P t (s', a)) ≤
          ENNReal.ofReal ((LP t : ℝ) * dist s s')) ∧
      (∀ t < P.horizon, ∀ (s s' : Set.Icc (0 : ℝ) (1 / 2)) (a : Unit),
        |P.cost t s a - P.cost t s' a| ≤ (Lc t : ℝ) * dist s s') ∧
      (∀ (h : History (Set.Icc (0 : ℝ) (1 / 2)) Unit 0),
        pomdpPolicyValue P (cePolicy P (fun _ h' ↦ lastObs h') hSel) 0 h -
          pomdpOptimalValue P 0 h ≤ 2 * (1 / 2 : ℝ) * mdpLipConst P.toMDP hSel LP Lc 0) := by
  have hNe : Nonempty (Set.Icc (0 : ℝ) (1 / 2)) := ⟨⟨0, by norm_num⟩⟩
  let sZero : Set.Icc (0 : ℝ) (1 / 2) := ⟨0, by norm_num⟩
  let sHalf : Set.Icc (0 : ℝ) (1 / 2) := ⟨1 / 2, by norm_num⟩
  let halfStep : Set.Icc (0 : ℝ) (1 / 2) → Set.Icc (0 : ℝ) (1 / 2) :=
    fun s ↦ ⟨s.1 / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  have hHalfStep_meas : Measurable halfStep :=
    (measurable_subtype_coe.div_const 2).subtype_mk
  let P : POMDPModel (Set.Icc (0 : ℝ) (1 / 2)) (Set.Icc (0 : ℝ) (1 / 2)) Unit :=
    { horizon := 2
      initDist := Measure.dirac (sZero, sHalf)
      isProbInit := inferInstance
      kernel := fun _ ↦ Kernel.deterministic
        (fun p : Set.Icc (0 : ℝ) (1 / 2) × Unit ↦ (halfStep p.1, halfStep p.1))
        ((hHalfStep_meas.comp measurable_fst).prodMk (hHalfStep_meas.comp measurable_fst))
      isMarkovKernel := fun _ ↦ inferInstance
      cost := fun _ s _ ↦ s.1
      costMeasurable := fun _ ↦ measurable_subtype_coe.comp measurable_fst
      costBound := 1 / 2
      costBound_nonneg := by norm_num
      cost_abs_le := fun _ _ s _ ↦ by
        rw [abs_of_nonneg s.2.1]
        exact s.2.2 }
  have hSel : SatisfiesMeasurableSelection P.toMDP := by
    intro t _ V hV _
    refine ⟨fun _ ↦ (), measurable_const, ?_, fun s ↦ ?_⟩
    · simp only [POMDPModel.toMDP_kernel, stateKernel_apply, P, Kernel.deterministic_apply,
        Measure.fst, Measure.map_dirac, integral_dirac]
      exact measurable_subtype_coe.add (hV.comp hHalfStep_meas)
    · have hrange : (Set.range fun a : Unit ↦
          P.toMDP.cost t s a + ∫ s', V s' ∂P.toMDP.kernel t (s, a)) =
          {P.toMDP.cost t s () + ∫ s', V s' ∂P.toMDP.kernel t (s, ())} := by
        ext x
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨⟩, rfl⟩; rfl
        · rintro rfl; exact ⟨(), rfl⟩
      rw [hrange]
      exact isGLB_singleton
  let LP : ℕ → ℝ≥0 := fun _ ↦ 1 / 2
  let Lc : ℕ → ℝ≥0 := fun _ ↦ 1
  have hNoise : BoundedObsNoise P (1 / 2) :=
    boundedObsNoise_mk P fun _ _ h ↦ Filter.Eventually.of_forall fun s ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [s.2.1, (lastObs h).2.2], by linarith [s.2.2, (lastObs h).2.1]⟩
  have hLipP : ∀ t, t + 1 < P.horizon →
      ∀ (s s' : Set.Icc (0 : ℝ) (1 / 2)) (a : Unit),
        TauCeti.wassersteinEDist 1 (stateKernel P t (s, a)) (stateKernel P t (s', a)) ≤
          ENNReal.ofReal ((LP t : ℝ) * dist s s') := by
    intro t _ s s' a
    rw [stateKernel_apply, stateKernel_apply]
    dsimp only [P, LP]
    simp only [Kernel.deterministic_apply, Measure.fst, Measure.map_dirac, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Subtype.dist_eq,
      Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only [halfStep]
    have habs : |s.1 / 2 - s'.1 / 2| = (1 / 2 : ℝ) * |s.1 - s'.1| := by
      have : s.1 / 2 - s'.1 / 2 = (1 / 2 : ℝ) * (s.1 - s'.1) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [habs]
  have hLipC : ∀ t < P.horizon, ∀ (s s' : Set.Icc (0 : ℝ) (1 / 2)) (a : Unit),
      |P.cost t s a - P.cost t s' a| ≤ (Lc t : ℝ) * dist s s' := by
    intro t _ s s' a
    simp [P, Lc, Subtype.dist_eq, Real.dist_eq]
  refine ⟨hNe, P, hSel, LP, Lc, rfl, hNoise, hLipP, hLipC, fun h ↦ ?_⟩
  exact example_1_bounded_obs_noise P (by norm_num) hNoise LP Lc hLipP hLipC hSel
    (by dsimp [P]; omega) h

/-- Kernel witness test for `corollary_1_eta_zero`. -/
theorem corollary_1_eta_zero_witness :
    ∃ (M : MDPModel ℝ Unit) (φ : StateAbstraction ℝ ℝ) (FP Fc : ℕ → ℝ → ℝ)
      (hSelM : SatisfiesMeasurableSelection M)
      (hSelAbs : SatisfiesMeasurableSelection (mdpAbstractMDP M φ)),
      M.horizon = 1 ∧
      let πbar : MarkovPolicy ℝ Unit :=
        fun τ s' ↦ mdpOptimalPolicy (mdpAbstractMDP M φ) hSelAbs τ (φ.phi s')
      mdpPolicyValue M πbar 0 0 - mdpOptimalValue M hSelM 0 0 ≤
        2 * aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ FP τ 0)
          (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) 0 := by
  let M : MDPModel ℝ Unit :=
    { horizon := 1
      kernel := fun _ ↦ Kernel.deterministic (fun _ : ℝ × Unit ↦ (0 : ℝ)) measurable_const
      isMarkovKernel := fun _ ↦ inferInstance
      cost := fun _ _ _ ↦ 0
      costMeasurable := fun _ ↦ measurable_const
      costBound := 0
      costBound_nonneg := le_rfl
      cost_abs_le := fun _ _ _ _ ↦ by simp }
  let φ := StateAbstraction.id ℝ
  let FP : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  let Fc : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  have hSelM : SatisfiesMeasurableSelection M := by
    intro t _ V _ _
    refine ⟨fun _ ↦ (), measurable_const, ?_, fun s ↦ ?_⟩
    · simp only [M, Kernel.deterministic_apply, integral_dirac, zero_add]
      exact measurable_const
    · have hrange : (Set.range fun a : Unit ↦
          M.cost t s a + ∫ s', V s' ∂M.kernel t (s, a)) =
          {M.cost t s () + ∫ s', V s' ∂M.kernel t (s, ())} := by
        ext x
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨⟩, rfl⟩; rfl
        · rintro rfl; exact ⟨(), rfl⟩
      rw [hrange]
      exact isGLB_singleton
  have hSelAbs : SatisfiesMeasurableSelection (mdpAbstractMDP M φ) := by
    intro t _ V hV _
    refine ⟨fun _ ↦ (), measurable_const, ?_, fun z ↦ ?_⟩
    · have hV_kern : StronglyMeasurable
          (Function.uncurry fun (_ : ℝ × Unit) (z' : ℝ) ↦ V z') :=
        (hV.comp measurable_snd).stronglyMeasurable
      have hint_meas : Measurable (fun z : ℝ ↦
          ∫ z', V z' ∂(mdpAbstractMDP M φ).kernel t (z, ())) :=
        hV_kern.integral_kernel_prod_right.measurable.comp (measurable_id.prodMk measurable_const)
      have hc_meas : Measurable (fun z : ℝ ↦ (mdpAbstractMDP M φ).cost t z ()) :=
        ((mdpAbstractMDP M φ).costMeasurable t).comp (measurable_id.prodMk measurable_const)
      exact hc_meas.add hint_meas
    · have hrange : (Set.range fun a : Unit ↦
          (mdpAbstractMDP M φ).cost t z a +
            ∫ z', V z' ∂(mdpAbstractMDP M φ).kernel t (z, a)) =
          {(mdpAbstractMDP M φ).cost t z () +
            ∫ z', V z' ∂(mdpAbstractMDP M φ).kernel t (z, ())} := by
        ext x
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨⟩, rfl⟩; rfl
        · rintro rfl; exact ⟨(), rfl⟩
      rw [hrange]
      exact isGLB_singleton
  exact ⟨M, φ, FP, Fc, hSelM, hSelAbs, rfl,
    corollary_1_eta_zero M φ
      (fun _ _ _ _ _ ↦ by simp [M, Fc])
      (fun τ hτ ↦ by dsimp [M] at hτ; omega)
      (fun τ hτ ↦ by dsimp [M] at hτ; omega)
      hSelM hSelAbs
      (fun τ hτ ↦ by dsimp [M] at hτ; omega)
      (by dsimp [M]; omega) 0⟩

/-- Kernel witness test for `lemma_4_mean_field` (Lemma 1). -/
theorem lemma_4_mean_field_witness :
    ∃ (P : POMDPModel (Fin 1 → ℝ) Unit Unit) (sys : MeanFieldSystem 1 Unit Unit),
      AbstractSmoothnessAssumption P (meanFieldAbstraction sys.weights sys.weights_sum)
        (fun _ r ↦ (sys.lipMeanDrift : ℝ) * r +
          2 * ∑ i : Fin 1, sys.weights i * sys.pertDriftBound i)
        (fun _ r ↦ (sys.lipMeanCost : ℝ) * r + 2 * sys.pertCostBound) :=
  ⟨trivialMeanFieldPOMDP, trivialMeanFieldSys,
    lemma_4_mean_field trivialMeanFieldPOMDP trivialMeanFieldSys
      trivialMeanField_stateKer trivialMeanField_costEq⟩

end Papers.arxiv_2602_02814

