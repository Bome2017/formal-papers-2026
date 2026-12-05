module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Rizwana Ahmad, Iman
   Tavakkolnia, Harald Haas, "Q-Learning for 3D Coverage in VCSEL-based Optical Wireless
   Systems", arXiv:2602.03526, https://arxiv.org/abs/2602.03526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_03526.Optimization
public import Papers.arxiv_2602_03526.QLearning
public import Papers.arxiv_2602_03526.StochasticQLearning

/-!
# VCSEL Coverage-to-MDP Bridge and Parameterized Simulation Benchmark

Formalization in Lean with standard axioms of the end-to-end coverage-to-MDP bridge and the
parameterized `15 × 15 = 225`-VCSEL simulation benchmark from Sections III–V of Safi, Ahmad,
Tavakkolnia, and Haas, *Q-Learning for 3D Coverage in VCSEL-based Optical Wireless Systems*
(`arXiv:2602.03526`).

## Main declarations

- `Papers.arxiv_2602_03526.vcselHole`, `Papers.arxiv_2602_03526.vcselReward`,
  `Papers.arxiv_2602_03526.vcselReward_eq_coveragePct`,
  `Papers.arxiv_2602_03526.vcselReward_eq_hundred_mul_coverageFrac`: coverage-hole and reward
  bridge connecting `Optimization` and `QLearning`.
- `Papers.arxiv_2602_03526.vcsel_qLearning_solves_coverage_opt`,
  `Papers.arxiv_2602_03526.isOptimalDivergence_greedyFromQ_vcselOptQValue`,
  `Papers.arxiv_2602_03526.isOptimalDivergence_greedyFromQ_detVcselOptQValue`,
  `Papers.arxiv_2602_03526.tendsto_iterate_applyDetSweep_vcselOptQValue`,
  `Papers.arxiv_2602_03526.eventually_isOptimalDivergence_greedyFromQ_iterate_applyDetSweep`:
  optimality equivalence under exogenous height transitions and finite-time greedy optimality
  along deterministic Q-learning sweeps.
- `Papers.arxiv_2602_03526.ae_tendsto_continuingStochasticQ_vcselOptQValue`,
  `Papers.arxiv_2602_03526.ae_tendsto_alg1Train_finEpisodeEnv_vcsel_stochastic`,
  `Papers.arxiv_2602_03526.ae_tendsto_alg1Train_finEpisodeEnv_vcsel_of_condLaw_epsGreedyPMF`,
  `Papers.arxiv_2602_03526.ae_tendsto_watkins_vcselOptQValue`: probability-space almost-sure
  stochastic $\epsilon$-greedy (`epsGreedyPMF`, `alg1SampleMeasure`, `alg1Filtration`) and
  general stochastic-transition Watkins–Dayan Q-learning convergence to `optQValue` /
  `finEpisodicOptQ` and eventual `IsOptimalDivergence` at every receiver height.
- `Papers.arxiv_2602_03526.table1VCSELArray`, `Papers.arxiv_2602_03526.table1RxOpt`,
  `Papers.arxiv_2602_03526.table1Grids`, `Papers.arxiv_2602_03526.table1NextHeight`,
  `Papers.arxiv_2602_03526.table1Trans`, `Papers.arxiv_2602_03526.table1VCSELEnv`,
  `Papers.arxiv_2602_03526.table1VCSELEnv_eq_finEpisodeEnv`,
  `Papers.arxiv_2602_03526.table1_joint_hypotheses_satisfied`,
  `Papers.arxiv_2602_03526.table1_greedy_optQValue_isOptimalDivergence`,
  `Papers.arxiv_2602_03526.ae_tendsto_alg1Train_table1VCSELEnv_stochastic`: full
  `225`-emitter, `1681`-grid-point, `4`-height parameterized simulation benchmark, episodic
  `DetEpisodeEnv` instantiation, joint intended-domain non-vacuity verification, and almost-sure
  stochastic $\epsilon$-greedy convergence on `table1VCSELEnv`.

## Source correspondence

Corresponds to `Div_Angle_VCSEL_Final.tex`, Sections III–V
(lines 205–481):
- Sections III.A and IV.A–C: `vcselHole`, `vcselReward`, `vcsel_qLearning_solves_coverage_opt`,
  `isOptimalDivergence_greedyFromQ_vcselOptQValue`,
  `tendsto_iterate_applyDetSweep_vcselOptQValue`,
  `eventually_isOptimalDivergence_greedyFromQ_iterate_applyDetSweep`,
  `ae_tendsto_continuingStochasticQ_vcselOptQValue`,
  `ae_tendsto_alg1Train_finEpisodeEnv_vcsel_stochastic`,
  `ae_tendsto_alg1Train_finEpisodeEnv_vcsel_of_condLaw_epsGreedyPMF`,
  `ae_tendsto_watkins_vcselOptQValue`.
- Section V (, Fig. 1 , Table I  /
  , Table II , lines 377–481): `table1RoomL`,
  `table1RoomW`, `table1RoomH`, `table1GridRes`, `table1TxPower`, `table1DetectorArea`,
  `table1FovAngle`, `table1RefractiveIndex`, `table1SinrThresh`, `table1Heights`, `table1Alpha`,
  `table1Gamma`, `table1Episodes`, `table1EpsMax`, `table1EpsMin`, `table1Lam`,
  `table1VCSELArray`, `table1RxOpt`, `table1Grids`, `table1NextHeight`, `table1Trans`,
  `table1VCSELEnv`, `table1VCSELEnv_eq_finEpisodeEnv`, `table1_joint_hypotheses_satisfied`,
  `table1_greedy_optQValue_isOptimalDivergence`,
  `ae_tendsto_alg1Train_table1VCSELEnv_stochastic`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2602_03526

/-! ### 1. End-to-End VCSEL Coverage-to-MDP Bridge -/

section CoverageMDPBridge

/-- Percentage of uncovered grid points at state `s` under beam divergence action `a`. -/
noncomputable def vcselHole {S A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (s : S) (a : A) : ℝ :=
  holePct arr rxOpt N0 Γth (grids s) (actions a)

/-- Definitional unfolding of `vcselHole`. -/
theorem vcselHole_def {S A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (s : S) (a : A) :
    vcselHole arr rxOpt N0 Γth grids actions s a =
      holePct arr rxOpt N0 Γth (grids s) (actions a) :=
  rfl

/-- Evaluation formula for `vcselHole`. -/
@[simp, grind =]
theorem vcselHole_apply {S A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (s : S) (a : A) :
    vcselHole arr rxOpt N0 Γth grids actions s a =
      holePct arr rxOpt N0 Γth (grids s) (actions a) :=
  rfl

/-- Instantaneous MDP coverage reward `100 - vcselHole s a` at state `s` and action `a`. -/
noncomputable def vcselReward {S A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (s : S) (a : A) : ℝ :=
  coverageReward (vcselHole arr rxOpt N0 Γth grids actions) s a

/-- Definitional unfolding of `vcselReward`. -/
theorem vcselReward_def {S A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (s : S) (a : A) :
    vcselReward arr rxOpt N0 Γth grids actions s a =
      coverageReward (vcselHole arr rxOpt N0 Γth grids actions) s a :=
  rfl

/-- Evaluation formula for `vcselReward`. -/
@[simp, grind =]
theorem vcselReward_apply {S A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (s : S) (a : A) :
    vcselReward arr rxOpt N0 Γth grids actions s a =
      coverageReward (vcselHole arr rxOpt N0 Γth grids actions) s a :=
  rfl

/-- `vcselReward` equals `100 * coverageFrac` at `(grids s, actions a)`. -/
theorem vcselReward_eq_hundred_mul_coverageFrac {S A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (s : S) (a : A) :
    vcselReward arr rxOpt N0 Γth grids actions s a =
      100 * coverageFrac arr rxOpt N0 Γth (grids s) (actions a) := by
  rw [vcselReward_def, coverageReward_def, vcselHole_def, hundred_sub_holePct_eq_coveragePct]

/-- `vcselReward` equals the spatial coverage percentage `coveragePct` at `(grids s, actions a)`. -/
theorem vcselReward_eq_coveragePct {S A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (s : S) (a : A) :
    vcselReward arr rxOpt N0 Γth grids actions s a =
      coveragePct arr rxOpt N0 Γth (grids s) (actions a) := by
  rw [vcselReward_eq_hundred_mul_coverageFrac, coveragePct_def]

/-- For a nonempty spatial grid, `vcselReward` always lies in `[0, 100]`. -/
theorem vcselReward_mem_Icc {S A : Type*} {nGrid nTx : ℕ} [NeZero nGrid] [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (s : S) (a : A) :
    vcselReward arr rxOpt N0 Γth grids actions s a ∈ Set.Icc 0 100 := by
  rw [vcselReward_eq_coveragePct]
  exact coveragePct_mem_Icc arr rxOpt N0 Γth (grids s) (actions a)

private lemma forall_vcselReward_le_iff_isOptimalDivergence {S A : Type*} {nGrid nTx : ℕ}
    [NeZero nTx] (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) (d : S → A) :
    (∀ s a, vcselReward arr rxOpt N0 Γth grids actions s a ≤
        vcselReward arr rxOpt N0 Γth grids actions s (d s)) ↔
      ∀ s, IsOptimalDivergence (Set.range actions)
        (coverageFrac arr rxOpt N0 Γth (grids s)) (actions (d s)) := by
  simp only [vcselReward_eq_hundred_mul_coverageFrac, isOptimalDivergence_iff]
  constructor
  · intro h s
    refine ⟨⟨d s, rfl⟩, ?_⟩
    rintro θ ⟨a, rfl⟩
    have hmul := h s a
    linarith
  · intro h s a
    have hopt := (h s).2 (actions a) ⟨a, rfl⟩
    linarith

/-- VCSEL Q-learning optimality theorem: under exogenous state transitions `P s a = P₀ s`,
`0 ≤ γ < 1`, and strictly positive initial state weights `μ`, a deterministic policy `d`
maximizes the expected discounted VCSEL coverage return over all deterministic policies if and
only if `actions (d s)` solves the spatial coverage optimization problem over `Set.range actions`
at every state `s`. -/
theorem vcsel_qLearning_solves_coverage_opt {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    {nGrid nTx : ℕ} [NeZero nTx] (P : S → A → PMF S) (P₀ : S → PMF S)
    (hP : ∀ s a, P s a = P₀ s) (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 < μ s) (d : S → A) :
    (∀ d' : S → A,
        discountedReturn P (vcselReward arr rxOpt N0 Γth grids actions) γ d' μ ≤
          discountedReturn P (vcselReward arr rxOpt N0 Γth grids actions) γ d μ) ↔
      ∀ s, IsOptimalDivergence (Set.range actions)
        (coverageFrac arr rxOpt N0 Γth (grids s)) (actions (d s)) := by
  rw [discountedReturn_isMax_iff_myopic P P₀ (vcselReward arr rxOpt N0 Γth grids actions)
    hP hγ₀ hγ₁ hμ d]
  exact forall_vcselReward_le_iff_isOptimalDivergence arr rxOpt N0 Γth grids actions d

/-- Under exogenous transitions `P s a = P₀ s` and `0 ≤ γ < 1`, the greedy policy extracted from
`optQValue` achieves `IsOptimalDivergence` over `Set.range actions` at every state `s`. -/
theorem isOptimalDivergence_greedyFromQ_vcselOptQValue {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {nGrid nTx : ℕ} [NeZero nTx] (P : S → A → PMF S) (P₀ : S → PMF S)
    (hP : ∀ s a, P s a = P₀ s) (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S) :
    IsOptimalDivergence (Set.range actions) (coverageFrac arr rxOpt N0 Γth (grids s))
      (actions (greedyFromQ
        (optQValue P (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁) s)) := by
  let R := vcselReward arr rxOpt N0 Γth grids actions
  let d := greedyFromQ (optQValue P R hγ₀ hγ₁)
  have hgreedy := isGreedyPolicy_greedyFromQ_optQValue P R hγ₀ hγ₁
  have hmyo := (isGreedyPolicy_iff_myopic P P₀ R hP γ _ d).mp hgreedy
  exact (forall_vcselReward_le_iff_isOptimalDivergence arr rxOpt N0 Γth grids actions d).mp hmyo s

/-- For deterministic exogenous state transitions `nextState : S → S`, repeated full sweeps of
tabular Q-learning updates with `vcselReward` converge geometrically to `optQValue`. -/
theorem tendsto_iterate_applyDetSweep_vcselOptQValue {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [DecidableEq S] [DecidableEq A] {nGrid nTx : ℕ} [NeZero nTx]
    (nextState : S → S) (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    {α γ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {seq : List (S × A)} (hcov : ∀ sa : S × A, sa ∈ seq) (Q₀ : S × A → ℝ) :
    Tendsto
      (fun n =>
        (applyDetSweep nextState (vcselReward arr rxOpt N0 Γth grids actions) α γ seq)^[n] Q₀)
      atTop
      (𝓝 (optQValue (fun s _ => PMF.pure (nextState s))
        (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁)) :=
  tendsto_iterate_applyDetSweep_optQValue nextState
    (vcselReward arr rxOpt N0 Γth grids actions) hα₀ hα₁ hγ₀ hγ₁ hcov Q₀

/-- Any sequence of Q-tables converging to `optQValue` on a finite MDP eventually yields exact
greedy optimal policies with respect to `optValue`. -/
theorem eventually_isGreedyPolicy_greedyFromQ_of_tendsto {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (R : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : ℕ → S × A → ℝ} (hQ : Tendsto Q atTop (𝓝 (optQValue P R hγ₀ hγ₁))) :
    ∀ᶠ n in atTop,
      ProbabilityTheory.IsGreedyPolicy P R γ (ProbabilityTheory.optValue P R hγ₀ hγ₁)
        (greedyFromQ (Q n)) := by
  let Qstar := optQValue P R hγ₀ hγ₁
  have hpair : ∀ s : S, ∀ a : A, Qstar (s, a) < Qstar (s, greedyFromQ Qstar s) →
      ∀ᶠ n in atTop, Q n (s, a) < Q n (s, greedyFromQ Qstar s) := by
    intro s a hlt
    have ht1 : Tendsto (fun n => Q n (s, a)) atTop (𝓝 (Qstar (s, a))) :=
      ((continuous_apply (s, a)).tendsto Qstar).comp hQ
    have ht2 : Tendsto (fun n => Q n (s, greedyFromQ Qstar s)) atTop
        (𝓝 (Qstar (s, greedyFromQ Qstar s))) :=
      ((continuous_apply (s, greedyFromQ Qstar s)).tendsto Qstar).comp hQ
    have hdiff : Tendsto (fun n => Q n (s, greedyFromQ Qstar s) - Q n (s, a)) atTop
        (𝓝 (Qstar (s, greedyFromQ Qstar s) - Qstar (s, a))) :=
      ht2.sub ht1
    exact (hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).mono fun n hn => sub_pos.mp hn
  have hall : ∀ᶠ n in atTop, ∀ s : S, ∀ a : A,
      Qstar (s, a) < Qstar (s, greedyFromQ Qstar s) →
        Q n (s, a) < Q n (s, greedyFromQ Qstar s) :=
    Filter.eventually_all.mpr fun s => Filter.eventually_all.mpr fun a => by
      by_cases hlt : Qstar (s, a) < Qstar (s, greedyFromQ Qstar s)
      · exact (hpair s a hlt).mono fun _ hn _ => hn
      · exact Eventually.of_forall fun _ h => absurd h hlt
  refine hall.mono fun n hn => ?_
  rw [ProbabilityTheory.isGreedyPolicy_iff_forall]
  intro s a
  have hge : Qstar (s, greedyFromQ Qstar s) ≤ Qstar (s, greedyFromQ (Q n) s) := by
    by_contra! hlt
    have hlt_n := hn s (greedyFromQ (Q n) s) hlt
    have hmax_n := le_greedyFromQ (Q n) s (greedyFromQ Qstar s)
    linarith
  have hle_star : Qstar (s, a) ≤ Qstar (s, greedyFromQ Qstar s) :=
    le_greedyFromQ Qstar s a
  simpa only [Qstar, optQValue_apply] using hle_star.trans hge

/-- Along repeated deterministic full sweeps of tabular Q-learning, the extracted greedy policy
`greedyFromQ Q_n` eventually achieves exact `IsOptimalDivergence` at every height state and attains
the exact optimal value function `optValue`. -/
theorem eventually_isOptimalDivergence_greedyFromQ_iterate_applyDetSweep {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A] {nGrid nTx : ℕ} [NeZero nTx]
    (nextState : S → S) (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    {α γ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {seq : List (S × A)} (hcov : ∀ sa : S × A, sa ∈ seq) (Q₀ : S × A → ℝ) :
    ∀ᶠ n in atTop,
      (∀ s : S, IsOptimalDivergence (Set.range actions)
        (coverageFrac arr rxOpt N0 Γth (grids s))
        (actions (greedyFromQ ((applyDetSweep nextState
          (vcselReward arr rxOpt N0 Γth grids actions) α γ seq)^[n] Q₀) s))) ∧
      ProbabilityTheory.policyValue (fun s _ => PMF.pure (nextState s))
        (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁
        (greedyFromQ ((applyDetSweep nextState
          (vcselReward arr rxOpt N0 Γth grids actions) α γ seq)^[n] Q₀)) =
        ProbabilityTheory.optValue (fun s _ => PMF.pure (nextState s))
          (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁ := by
  let P : S → A → PMF S := fun s _ => PMF.pure (nextState s)
  let P₀ : S → PMF S := fun s => PMF.pure (nextState s)
  let R := vcselReward arr rxOpt N0 Γth grids actions
  have hconv := tendsto_iterate_applyDetSweep_vcselOptQValue nextState arr rxOpt N0 Γth grids
    actions hα₀ hα₁ hγ₀ hγ₁ hcov Q₀
  have hev := eventually_isGreedyPolicy_greedyFromQ_of_tendsto P R hγ₀ hγ₁ hconv
  refine hev.mono fun n hn => ?_
  have hmyo := (isGreedyPolicy_iff_myopic P P₀ R (fun _ _ => rfl) γ _ _).mp hn
  have hopt := (forall_vcselReward_le_iff_isOptimalDivergence arr rxOpt N0 Γth grids actions _).mp
    hmyo
  exact ⟨hopt, ProbabilityTheory.policyValue_eq_optValue_of_isGreedyPolicy P R hγ₀ hγ₁ hn⟩

/-- For deterministic exogenous transitions `nextState : S → S`, the greedy policy extracted
from the limit `optQValue` achieves `IsOptimalDivergence` at every height state and attains the
optimal value function `optValue`. -/
theorem isOptimalDivergence_greedyFromQ_detVcselOptQValue {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {nGrid nTx : ℕ} [NeZero nTx] (nextState : S → S) (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (∀ s : S, IsOptimalDivergence (Set.range actions)
      (coverageFrac arr rxOpt N0 Γth (grids s))
      (actions (greedyFromQ (optQValue (fun s _ => PMF.pure (nextState s))
        (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁) s))) ∧
    ProbabilityTheory.policyValue (fun s _ => PMF.pure (nextState s))
      (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁
      (greedyFromQ (optQValue (fun s _ => PMF.pure (nextState s))
        (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁)) =
      ProbabilityTheory.optValue (fun s _ => PMF.pure (nextState s))
        (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁ := by
  let P : S → A → PMF S := fun s _ => PMF.pure (nextState s)
  let P₀ : S → PMF S := fun s => PMF.pure (nextState s)
  let R := vcselReward arr rxOpt N0 Γth grids actions
  refine ⟨fun s => isOptimalDivergence_greedyFromQ_vcselOptQValue P P₀ (fun _ _ => rfl) arr
    rxOpt N0 Γth grids actions hγ₀ hγ₁ s, ?_⟩
  exact policyValue_greedyFromQ_optQValue_eq_optValue P R hγ₀ hγ₁

private lemma eventually_isOptimalDivergence_greedyFromQ_of_tendsto {S A : Type*} [Fintype S]
    [Fintype A] [Nonempty A] {nGrid nTx : ℕ} [NeZero nTx] (P : S → A → PMF S) (P₀ : S → PMF S)
    (hP : ∀ s a, P s a = P₀ s) (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : ℕ → S × A → ℝ}
    (hQ : Tendsto Q atTop
      (𝓝 (optQValue P (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁))) :
    ∀ᶠ n in atTop, ∀ s : S,
      IsOptimalDivergence (Set.range actions) (coverageFrac arr rxOpt N0 Γth (grids s))
        (actions (greedyFromQ (Q n) s)) := by
  let R := vcselReward arr rxOpt N0 Γth grids actions
  have hev := eventually_isGreedyPolicy_greedyFromQ_of_tendsto P R hγ₀ hγ₁ hQ
  refine hev.mono fun n hn => ?_
  have hmyo := (isGreedyPolicy_iff_myopic P P₀ R hP γ _ _).mp hn
  exact (forall_vcselReward_le_iff_isOptimalDivergence arr rxOpt N0 Γth grids actions _).mp hmyo

/-! ### 1B. Stochastic Epsilon-Greedy Almost-Sure VCSEL Q-Learning Convergence -/

/-- Almost-sure convergence of continuing stochastic $\epsilon$-greedy Q-learning on
`alg1SampleMeasure A` for VCSEL coverage optimization along any periodic deterministic height
trajectory covering `S`, with eventual `IsOptimalDivergence` at every height. -/
theorem ae_tendsto_continuingStochasticQ_vcselOptQValue {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [DecidableEq S] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {nGrid nTx : ℕ} [NeZero nTx] (nextState : S → S) (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    {α γ εMin εMax lam : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hεMin : 0 < εMin) (hε : εMin ≤ εMax) (hεMax : εMax ≤ 1) (hlam : 0 ≤ lam)
    (sSeq : ℕ → S) {m : ℕ} (hm : 1 ≤ m)
    (hper : ∀ s : S, ∃ k < m, ∀ n : ℕ, sSeq (n * m + k) = s) (Q₀ : S × A → ℝ) :
    ∀ᵐ ω ∂alg1SampleMeasure A,
      Tendsto
        (fun t => continuingStochasticQ nextState
          (vcselReward arr rxOpt N0 Γth grids actions) α γ εMin εMax lam sSeq Q₀ t ω)
        atTop
        (𝓝 (optQValue (fun s _ => PMF.pure (nextState s))
          (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁)) ∧
      ∀ᶠ t in atTop, ∀ s : S,
        IsOptimalDivergence (Set.range actions) (coverageFrac arr rxOpt N0 Γth (grids s))
          (actions (greedyFromQ (continuingStochasticQ nextState
            (vcselReward arr rxOpt N0 Γth grids actions) α γ εMin εMax lam sSeq Q₀ t ω) s)) := by
  let P : S → A → PMF S := fun s _ => PMF.pure (nextState s)
  let P₀ : S → PMF S := fun s => PMF.pure (nextState s)
  let R := vcselReward arr rxOpt N0 Γth grids actions
  filter_upwards [ae_tendsto_continuingStochasticQ nextState R hα₀ hα₁ hγ₀ hγ₁ hεMin hε hεMax hlam
    sSeq hm hper Q₀] with ω hconv
  exact ⟨hconv, eventually_isOptimalDivergence_greedyFromQ_of_tendsto P P₀ (fun _ _ => rfl) arr
    rxOpt N0 Γth grids actions hγ₀ hγ₁ hconv⟩

/-- Almost-sure convergence of episodic Algorithm 1 (`alg1Train`) on `finEpisodeEnv` for VCSEL
coverage optimization under canonical i.i.d. $\epsilon$-greedy sampling (`alg1SampleMeasure A`):
`alg1Train` converges almost surely to `finEpisodicOptQ` and `alg1Policy` eventually achieves
`IsOptimalDivergence` at every height `s : Fin (L + 1)`. -/
theorem ae_tendsto_alg1Train_finEpisodeEnv_vcsel_stochastic {L : ℕ} {A : Type*} [Fintype A]
    [Nonempty A] [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {nGrid nTx : ℕ} [NeZero nTx] (arr : VCSELArray nTx) (rxOpt : ReceiverOptics)
    (N0 Γth : ℝ) (grids : Fin (L + 1) → Fin nGrid → EuclideanSpace ℝ (Fin 3))
    (actions : A → ℝ) {α γ εMin εMax lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hεMin : 0 < εMin) (hε : εMin ≤ εMax) (hεMax : εMax ≤ 1) (hlam : 0 ≤ lam) :
    ∀ᵐ ω ∂alg1SampleMeasure A,
      Tendsto
        (alg1Train (finEpisodeEnv (vcselReward arr rxOpt N0 Γth grids actions))
          α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) (L + 1))
        atTop (𝓝 (finEpisodicOptQ (vcselReward arr rxOpt N0 Γth grids actions) γ)) ∧
      ∀ᶠ nEp in atTop, ∀ s : Fin (L + 1),
        IsOptimalDivergence (Set.range actions) (coverageFrac arr rxOpt N0 Γth (grids s))
          (actions (alg1Policy (finEpisodeEnv (vcselReward arr rxOpt N0 Γth grids actions))
            α γ εMin εMax lam (alg1StochasticAct (L + 1) ω) (L + 1) nEp s)) := by
  let R := vcselReward arr rxOpt N0 Γth grids actions
  filter_upwards [ae_tendsto_alg1Train_finEpisodeEnv_stochastic R hα₀ hα₁ hγ₀ hγ₁ hεMin hε
    hεMax hlam] with ω ⟨htend, hpol⟩
  refine ⟨htend, hpol.mono fun nEp hn => ?_⟩
  exact (forall_vcselReward_le_iff_isOptimalDivergence arr rxOpt N0 Γth grids actions _).mp hn

/-- General filtered probability-space convergence of episodic Algorithm 1 on `finEpisodeEnv` for
VCSEL coverage optimization: for any `ℱ`-adapted action process `A_ep` whose conditional law
given `ℱ (n * (L + 1) + k.val)` is `epsGreedyPMF`, `alg1Train` converges almost surely to
`finEpisodicOptQ` and `alg1Policy` eventually yields `IsOptimalDivergence` at every height. -/
theorem ae_tendsto_alg1Train_finEpisodeEnv_vcsel_of_condLaw_epsGreedyPMF
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ} {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {nGrid nTx : ℕ} [NeZero nTx] (arr : VCSELArray nTx) (rxOpt : ReceiverOptics)
    (N0 Γth : ℝ) (grids : Fin (L + 1) → Fin nGrid → EuclideanSpace ℝ (Fin 3))
    (actions : A → ℝ) {α γ εMin εMax lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hεMin : 0 < εMin) (hε : εMin ≤ εMax) (hεMax : εMax ≤ 1) (hlam : 0 ≤ lam)
    (ℱ : Filtration ℕ mΩ) (A_ep : ℕ → Fin (L + 1) → Ω → A)
    (hmeas : ∀ n (k : Fin (L + 1)) (a : A),
      MeasurableSet[ℱ (n * (L + 1) + k.val + 1)] {ω | A_ep n k ω = a})
    (hcond : ∀ n (k : Fin (L + 1)) (a : A),
      μ[{ω | A_ep n k ω = a}.indicator (1 : Ω → ℝ) | ℱ (n * (L + 1) + k.val)] =ᵐ[μ]
        fun ω => (epsGreedyPMF (epsSchedule εMin εMax lam (n + 1))
          (hεMin.le.trans (epsSchedule_mem_Icc hε hlam (n + 1)).1)
          ((epsSchedule_mem_Icc hε hlam (n + 1)).2.trans hεMax)
          (alg1FinPreQ (vcselReward arr rxOpt N0 Γth grids actions) α γ εMin εMax lam
            (fun m _ _ s _ => A_ep (m - 1) s ω) n k) k a).toReal) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (alg1Train (finEpisodeEnv (vcselReward arr rxOpt N0 Γth grids actions))
          α γ εMin εMax lam (fun m _ _ s _ => A_ep (m - 1) s ω) (L + 1))
        atTop (𝓝 (finEpisodicOptQ (vcselReward arr rxOpt N0 Γth grids actions) γ)) ∧
      ∀ᶠ nEp in atTop, ∀ s : Fin (L + 1),
        IsOptimalDivergence (Set.range actions) (coverageFrac arr rxOpt N0 Γth (grids s))
          (actions (alg1Policy (finEpisodeEnv (vcselReward arr rxOpt N0 Γth grids actions))
            α γ εMin εMax lam (fun m _ _ s _ => A_ep (m - 1) s ω) (L + 1) nEp s)) := by
  let R := vcselReward arr rxOpt N0 Γth grids actions
  filter_upwards [ae_tendsto_alg1Train_finEpisodeEnv_of_condLaw_epsGreedyPMF R hα₀ hα₁ hγ₀ hγ₁
    hεMin hε hεMax hlam ℱ A_ep hmeas hcond] with ω ⟨htend, hpol⟩
  refine ⟨htend, hpol.mono fun nEp hn => ?_⟩
  exact (forall_vcselReward_le_iff_isOptimalDivergence arr rxOpt N0 Γth grids actions _).mp hn

/-- General stochastic-transition Watkins–Dayan Q-learning convergence for VCSEL coverage
optimization: under exogenous stochastic height transitions `P s a = P₀ s` and Robbins–Monro
learning-rate and conditional-expectation hypotheses, `Q n ω` converges almost surely to
`optQValue` and `greedyFromQ (Q n ω)` eventually achieves `IsOptimalDivergence` at every height. -/
theorem ae_tendsto_watkins_vcselOptQValue
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {nGrid nTx : ℕ} [NeZero nTx]
    (P : S → A → PMF S) (P₀ : S → PMF S) (hP : ∀ s a, P s a = P₀ s)
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : ℕ → Ω → S × A → ℝ} {α : ℕ → Ω → S × A → ℝ}
    {nextState : ℕ → S → A → Ω → S} {rewardSample : ℕ → S → A → Ω → ℝ}
    (hQ_meas : StronglyAdapted ℱ Q) (hα_meas : StronglyAdapted ℱ α)
    (hS'_meas : ∀ n s a, Measurable[ℱ (n + 1)] (nextState n s a))
    (hR_meas : ∀ n s a, StronglyMeasurable[ℱ (n + 1)] (rewardSample n s a))
    (hQ_upd : ∀ n ω (sa : S × A),
      Q (n + 1) ω sa = (1 - α n ω sa) * Q n ω sa +
        α n ω sa * (rewardSample n sa.1 sa.2 ω +
          γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' => Q n ω (nextState n sa.1 sa.2 ω, a'))))
    (hα₀ : ∀ n ω sa, 0 ≤ α n ω sa) (hα₁ : ∀ n ω sa, α n ω sa ≤ 1)
    {Q_max R_max : ℝ} (hQ₀ : ∀ ω sa, |Q 0 ω sa| ≤ Q_max)
    (hR_bdd : ∀ n s a ω, |rewardSample n s a ω| ≤ R_max)
    (hR_mean : ∀ n s a,
      μ[rewardSample n s a | ℱ n] =ᵐ[μ] fun _ =>
        vcselReward arr rxOpt N0 Γth grids actions s a)
    (hP_law : ∀ n s a s',
      μ[Set.indicator {ω | nextState n s a ω = s'} (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
        fun _ => (P s a s').toReal)
    (hα_ns : ∀ sa, ∀ᵐ ω ∂μ, ¬ Summable (fun n => α n ω sa))
    (hα_sq : ∀ sa, ∀ᵐ ω ∂μ, Summable (fun n => α n ω sa ^ 2)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => Q n ω) atTop
        (𝓝 (optQValue P (vcselReward arr rxOpt N0 Γth grids actions) hγ₀ hγ₁)) ∧
      ∀ᶠ n in atTop, ∀ s : S,
        IsOptimalDivergence (Set.range actions) (coverageFrac arr rxOpt N0 Γth (grids s))
          (actions (greedyFromQ (Q n ω) s)) := by
  let R := vcselReward arr rxOpt N0 Γth grids actions
  filter_upwards [ae_tendsto_watkins_optQValue P R hγ₀ hγ₁ hQ_meas hα_meas hS'_meas hR_meas
    hQ_upd hα₀ hα₁ hQ₀ hR_bdd hR_mean hP_law hα_ns hα_sq] with ω hconv
  exact ⟨hconv, eventually_isOptimalDivergence_greedyFromQ_of_tendsto P P₀ hP arr rxOpt N0 Γth
    grids actions hγ₀ hγ₁ hconv⟩

end CoverageMDPBridge

/-! ### 2. Concrete 225-VCSEL Simulation Benchmark and Joint Non-Vacuity -/

section Table1Benchmark

/-- Room length along the `x`-axis in meters. -/
def table1RoomL : ℝ := 8

/-- Definitional unfolding of `table1RoomL`. -/
theorem table1RoomL_def : table1RoomL = 8 := rfl

/-- Room width along the `y`-axis in meters. -/
def table1RoomW : ℝ := 8

/-- Definitional unfolding of `table1RoomW`. -/
theorem table1RoomW_def : table1RoomW = 8 := rfl

/-- Room ceiling height along the `z`-axis in meters. -/
def table1RoomH : ℝ := 3

/-- Definitional unfolding of `table1RoomH`. -/
theorem table1RoomH_def : table1RoomH = 3 := rfl

/-- Receiver plane discretization spacing in meters. -/
noncomputable def table1GridRes : ℝ := 1 / 5

/-- Definitional unfolding of `table1GridRes`. -/
theorem table1GridRes_def : table1GridRes = 1 / 5 := rfl

/-- Optical transmit power per VCSEL element in watts (`10` mW). -/
noncomputable def table1TxPower : ℝ := 1 / 100

/-- Definitional unfolding of `table1TxPower`. -/
theorem table1TxPower_def : table1TxPower = 1 / 100 := rfl

/-- Effective photodetector area in square meters (`10⁻⁴` m²). -/
noncomputable def table1DetectorArea : ℝ := 10⁻¹ ^ 4

/-- Definitional unfolding of `table1DetectorArea`. -/
theorem table1DetectorArea_def : table1DetectorArea = 10⁻¹ ^ 4 := rfl

/-- Receiver field-of-view half-angle in radians (`75°`). -/
noncomputable def table1FovAngle : ℝ := 75 * Real.pi / 180

/-- Definitional unfolding of `table1FovAngle`. -/
theorem table1FovAngle_def : table1FovAngle = 75 * Real.pi / 180 := rfl

/-- Optical concentrator refractive index (`1.5`). -/
noncomputable def table1RefractiveIndex : ℝ := 3 / 2

/-- Definitional unfolding of `table1RefractiveIndex`. -/
theorem table1RefractiveIndex_def : table1RefractiveIndex = 3 / 2 := rfl

/-- Linear SINR threshold corresponding to `5` dB (`10^(5/10) = 10^(1/2)`). -/
noncomputable def table1SinrThresh : ℝ := (10 : ℝ) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `table1SinrThresh`. -/
theorem table1SinrThresh_def : table1SinrThresh = (10 : ℝ) ^ (1 / 2 : ℝ) := rfl

/-- Four discrete receiver plane heights (`0.5, 1.0, 1.5, 2.0` m). -/
noncomputable def table1Heights : Fin 4 → ℝ := ![1 / 2, 1, 3 / 2, 2]

/-- Definitional unfolding of `table1Heights`. -/
theorem table1Heights_def : table1Heights = ![1 / 2, 1, 3 / 2, 2] := rfl

/-- Q-learning step size `α = 0.1`. -/
noncomputable def table1Alpha : ℝ := 1 / 10

/-- Definitional unfolding of `table1Alpha`. -/
theorem table1Alpha_def : table1Alpha = 1 / 10 := rfl

/-- Q-learning discount factor `γ = 0.9`. -/
noncomputable def table1Gamma : ℝ := 9 / 10

/-- Definitional unfolding of `table1Gamma`. -/
theorem table1Gamma_def : table1Gamma = 9 / 10 := rfl

/-- Number of Q-learning training episodes (`2000`). -/
def table1Episodes : ℕ := 2000

/-- Definitional unfolding of `table1Episodes`. -/
theorem table1Episodes_def : table1Episodes = 2000 := rfl

/-- Initial exploration rate `ε_max = 1`. -/
def table1EpsMax : ℝ := 1

/-- Definitional unfolding of `table1EpsMax`. -/
theorem table1EpsMax_def : table1EpsMax = 1 := rfl

/-- Minimum exploration rate `ε_min = 0.01`. -/
noncomputable def table1EpsMin : ℝ := 1 / 100

/-- Definitional unfolding of `table1EpsMin`. -/
theorem table1EpsMin_def : table1EpsMin = 1 / 100 := rfl

/-- Exponential exploration decay rate `λ = 0.005`. -/
noncomputable def table1Lam : ℝ := 5 / 1000

/-- Definitional unfolding of `table1Lam`. -/
theorem table1Lam_def : table1Lam = 5 / 1000 := rfl

/-- Ceiling coordinates of the `15 × 15 = 225` VCSEL array centered in the `8 × 8 × 3` m room. -/
noncomputable def table1TxPos (k : Fin 225) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(((k.val / 15 : ℕ) : ℝ) - 7) * (table1RoomL / 15),
      (((k.val % 15 : ℕ) : ℝ) - 7) * (table1RoomW / 15),
      table1RoomH]

/-- Definitional unfolding of `table1TxPos`. -/
theorem table1TxPos_def (k : Fin 225) :
    table1TxPos k =
      WithLp.toLp 2
        ![(((k.val / 15 : ℕ) : ℝ) - 7) * (table1RoomL / 15),
          (((k.val % 15 : ℕ) : ℝ) - 7) * (table1RoomW / 15),
          table1RoomH] :=
  rfl

/-- Downward-pointing `15 × 15 = 225`-element VCSEL ceiling array for the simulation setup. -/
noncomputable def table1VCSELArray : VCSELArray 225 where
  roomL := table1RoomL
  roomW := table1RoomW
  roomH := table1RoomH
  txPos := table1TxPos
  θMain := fun _ => Real.pi
  φMain := fun _ => 0
  txPower := table1TxPower

/-- Ceiling polar tilt of `table1VCSELArray` (pointing straight downward, `θMain = π`). -/
@[simp, grind =]
theorem table1VCSELArray_θMain (k : Fin 225) : table1VCSELArray.θMain k = Real.pi := rfl

/-- Ceiling azimuth angle of `table1VCSELArray` (`φMain = 0`). -/
@[simp, grind =]
theorem table1VCSELArray_φMain (k : Fin 225) : table1VCSELArray.φMain k = 0 := rfl

/-- Transmitter position map of `table1VCSELArray`. -/
@[simp, grind =]
theorem table1VCSELArray_txPos (k : Fin 225) : table1VCSELArray.txPos k = table1TxPos k := rfl

/-- Per-emitter optical transmit power of `table1VCSELArray`. -/
@[simp, grind =]
theorem table1VCSELArray_txPower : table1VCSELArray.txPower = table1TxPower := rfl

/-- Receiver optical front-end parameters (`Ad = 10⁻⁴` m², `ψFoV = 75°`, `n = 1.5`). -/
noncomputable def table1RxOpt : ReceiverOptics where
  detectorArea := table1DetectorArea
  concentratorGain := concentratorGain table1RefractiveIndex table1FovAngle
  fovAngle := table1FovAngle

/-- Receiver grid family on `[-4, 4] × [-4, 4]` with `41 × 41 = 1681` points at spacing `0.2` m
for each of the four heights `table1Heights s`. -/
noncomputable def table1Grids (s : Fin 4) (g : Fin 1681) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(((g.val / 41 : ℕ) : ℝ) - 20) * table1GridRes,
      (((g.val % 41 : ℕ) : ℝ) - 20) * table1GridRes,
      table1Heights s]

/-- Definitional unfolding of `table1Grids`. -/
theorem table1Grids_def (s : Fin 4) (g : Fin 1681) :
    table1Grids s g =
      WithLp.toLp 2
        ![(((g.val / 41 : ℕ) : ℝ) - 20) * table1GridRes,
          (((g.val % 41 : ℕ) : ℝ) - 20) * table1GridRes,
          table1Heights s] :=
  rfl

/-- Cyclic deterministic height transition across the four benchmark receiver heights. -/
def table1NextHeight (s : Fin 4) : Fin 4 :=
  s + 1

/-- Definitional unfolding of `table1NextHeight`. -/
theorem table1NextHeight_def (s : Fin 4) : table1NextHeight s = s + 1 :=
  rfl

/-- Exogenous deterministic MDP transition kernel over the four benchmark heights. -/
noncomputable def table1Trans {A : Type*} (s : Fin 4) (_ : A) : PMF (Fin 4) :=
  PMF.pure (table1NextHeight s)

/-- Definitional unfolding of `table1Trans`. -/
theorem table1Trans_def {A : Type*} (s : Fin 4) (a : A) :
    table1Trans s a = PMF.pure (table1NextHeight s) :=
  rfl

/-- Episodic VCSEL RL environment (`DetEpisodeEnv (Fin 4) A`) parameterized by noise power `N0`
and candidate divergence action map `actions : A → ℝ`: resets to `0` (`0.5` m), steps cyclically
across the four heights observing `vcselReward`, and signals `done = true` after `s = 3`
(`2.0` m). -/
noncomputable def table1VCSELEnv {A : Type*} (N0 : ℝ) (actions : A → ℝ) :
    DetEpisodeEnv (Fin 4) A where
  initState := 0
  step s a :=
    (table1NextHeight s,
      vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions s a,
      decide (s = 3))

/-- Nonnegativity of the benchmark discount factor `table1Gamma = 0.9`. -/
theorem table1Gamma_nonneg : 0 ≤ table1Gamma := by
  rw [table1Gamma_def]
  norm_num

/-- Strict sub-unit bound `table1Gamma < 1` for the benchmark discount factor `0.9`. -/
theorem table1Gamma_lt_one : table1Gamma < 1 := by
  rw [table1Gamma_def]
  norm_num

/-- Multi-step episode decomposition for `table1VCSELEnv`: running a `4`-step episode executes
three non-terminal (`done = false`) Bellman updates across states `0, 1, 2` via `applyDetSweep`
followed by one terminal (`done = true`) update `qUpdateTerminal` at state `3`. -/
theorem table1VCSELEnv_episode_eq {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (N0 : ℝ) (actions : A → ℝ) (act : ℕ → Fin 4 → (Fin 4 × A → ℝ) → A)
    (Q₀ : Fin 4 × A → ℝ) :
    let env := table1VCSELEnv N0 actions
    let R := vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions
    let mid := alg1Run env table1Alpha table1Gamma act 0 3 0 Q₀ false
    let prefixQ := applyDetSweep table1NextHeight R table1Alpha table1Gamma
      (alg1Trace env table1Alpha table1Gamma act 0 3 0 Q₀ false) Q₀
    let aTerm := act 3 mid.1 prefixQ
    alg1Episode env table1Alpha table1Gamma act 4 Q₀ =
      qUpdateTerminal prefixQ table1Alpha (R mid.1 aTerm) mid.1 aTerm := by
  dsimp only
  let env := table1VCSELEnv N0 actions
  let R := vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions
  have henv : ∀ s a, (env.step s a).2.2 = false →
      (env.step s a).1 = table1NextHeight s ∧ (env.step s a).2.1 = R s a := by
    intro s a _
    exact ⟨rfl, rfl⟩
  have h0 : (env.step 0 (act 0 0 Q₀)).2.2 = false := rfl
  let Q1 := qUpdate Q₀ table1Alpha (R 0 (act 0 0 Q₀)) table1Gamma 0 (act 0 0 Q₀) 1
  have h1 : (env.step 1 (act 1 1 Q1)).2.2 = false := rfl
  let Q2 := qUpdate Q1 table1Alpha (R 1 (act 1 1 Q1)) table1Gamma 1 (act 1 1 Q1) 2
  have h2 : (env.step 2 (act 2 2 Q2)).2.2 = false := rfl
  have hmid : alg1Run env table1Alpha table1Gamma act 0 3 0 Q₀ false =
      (3, qUpdate Q2 table1Alpha (R 2 (act 2 2 Q2)) table1Gamma 2 (act 2 2 Q2) 3, false) := by
    change alg1Run env table1Alpha table1Gamma act 0 (1 + 1 + 1) 0 Q₀ false = _
    rw [alg1Run_step_false env table1Alpha table1Gamma act 0 2 0 Q₀ h0]
    have hs0 : (env.step 0 (act 0 0 Q₀)).1 = 1 := rfl
    have hr0 : (env.step 0 (act 0 0 Q₀)).2.1 = R 0 (act 0 0 Q₀) := rfl
    rw [hs0, hr0]
    change alg1Run env table1Alpha table1Gamma act 1 2 1 Q1 false = _
    rw [alg1Run_step_false env table1Alpha table1Gamma act 1 1 1 Q1 h1]
    have hs1 : (env.step 1 (act 1 1 Q1)).1 = 2 := rfl
    have hr1 : (env.step 1 (act 1 1 Q1)).2.1 = R 1 (act 1 1 Q1) := rfl
    rw [hs1, hr1]
    change alg1Run env table1Alpha table1Gamma act 2 1 2 Q2 false = _
    rw [alg1Run_step_false env table1Alpha table1Gamma act 2 0 2 Q2 h2]
    rfl
  have hpre : (alg1Run env table1Alpha table1Gamma act 0 3 0 Q₀ false).2.2 = false := by
    rw [hmid]
  have hterm : (env.step (alg1Run env table1Alpha table1Gamma act 0 3 0 Q₀ false).1
      (act 3 (alg1Run env table1Alpha table1Gamma act 0 3 0 Q₀ false).1
        (alg1Run env table1Alpha table1Gamma act 0 3 0 Q₀ false).2.1)).2.2 = true := by
    rw [hmid]
    rfl
  have hdecomp := alg1Episode_prefix_then_done env table1Alpha table1Gamma table1NextHeight R act 3
    0 Q₀ henv hpre hterm
  exact hdecomp

/-- Every `4`-step episode of `table1VCSELEnv` records a trace of exact length `4`. -/
theorem table1VCSELEnv_trace_length {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (N0 : ℝ) (actions : A → ℝ) (act : ℕ → Fin 4 → (Fin 4 × A → ℝ) → A)
    (Q₀ : Fin 4 × A → ℝ) :
    (alg1Trace (table1VCSELEnv N0 actions) table1Alpha table1Gamma act 0 4 0 Q₀ false).length =
      4 := by
  let env := table1VCSELEnv N0 actions
  have hstep0 : (alg1Step env table1Alpha table1Gamma (0, Q₀) (act 0 0 Q₀)).2.2 = false := rfl
  have hs0 : (alg1Step env table1Alpha table1Gamma (0, Q₀) (act 0 0 Q₀)).1 = 1 := rfl
  let s1 := alg1Step env table1Alpha table1Gamma (0, Q₀) (act 0 0 Q₀)
  have hstep1 : (alg1Step env table1Alpha table1Gamma (1, s1.2.1) (act 1 1 s1.2.1)).2.2 =
      false := rfl
  let s2 := alg1Step env table1Alpha table1Gamma (1, s1.2.1) (act 1 1 s1.2.1)
  have hstep2 : (alg1Step env table1Alpha table1Gamma (2, s2.2.1) (act 2 2 s2.2.1)).2.2 =
      false := rfl
  let s3 := alg1Step env table1Alpha table1Gamma (2, s2.2.1) (act 2 2 s2.2.1)
  rw [alg1Trace_succ_false]
  change 1 + (alg1Trace env table1Alpha table1Gamma act 1 3 s1.1 s1.2.1 s1.2.2).length = 4
  rw [show s1.1 = 1 from hs0, hstep0, alg1Trace_succ_false]
  have hs1 : s2.1 = 2 := rfl
  change 1 + (1 + (alg1Trace env table1Alpha table1Gamma act 2 2 s2.1 s2.2.1 s2.2.2).length) = 4
  rw [hs1, hstep1, alg1Trace_succ_false]
  have hs2 : s3.1 = 3 := rfl
  change 1 + (1 + (1 +
    (alg1Trace env table1Alpha table1Gamma act 3 1 s3.1 s3.2.1 s3.2.2).length)) = 4
  rw [hs2, hstep2, alg1Trace_succ_false, alg1Trace_zero]
  simp only [List.length_cons, List.length_nil]

/-- Cumulative Q-update count across `nEp` `4`-step episodes on `table1VCSELEnv` equals
`4 * nEp` (`= nEp * Fintype.card (Fin 4)`). -/
theorem table1VCSELEnv_trainSteps_eq {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (N0 : ℝ) (actions : A → ℝ) (act : ℕ → ℝ → ℕ → Fin 4 → (Fin 4 × A → ℝ) → A) (nEp : ℕ) :
    alg1TrainSteps (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin
      table1EpsMax table1Lam act 4 nEp = 4 * nEp := by
  induction nEp with
  | zero => rfl
  | succ n ih =>
      rw [alg1TrainSteps_succ, ih]
      have hlen := table1VCSELEnv_trace_length N0 actions
        (act (n + 1) (epsSchedule table1EpsMin table1EpsMax table1Lam (n + 1)))
        (alg1Train (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin
          table1EpsMax table1Lam act 4 n)
      change 4 * n + _ = 4 * (n + 1)
      rw [show (table1VCSELEnv N0 actions).initState = 0 from rfl, hlen]
      omega

/-- The center emitter (`k = 112`) is located at `(0, 0, 3)` on the ceiling. -/
theorem table1_center_txPos :
    table1VCSELArray.txPos ⟨112, by decide⟩ = WithLp.toLp 2 ![0, 0, 3] := by
  ext i
  fin_cases i <;>
    simp [table1VCSELArray, table1TxPos, table1RoomL, table1RoomW, table1RoomH]

/-- The center grid point at height `s = 1` (`h_r = 1.0` m, `g = 840`) equals `(0, 0, 1)`. -/
theorem table1_center_gridPos :
    table1Grids 1 ⟨840, by decide⟩ = WithLp.toLp 2 ![0, 0, 1] := by
  ext i
  fin_cases i <;>
    simp [table1Grids, table1GridRes, table1Heights]

/-- At receiver position `(0, 0, 1)`, the center ceiling emitter (`k = 112`) delivers strictly
positive far-field received optical power for every nonzero divergence angle `θDiv`. -/
theorem table1_center_receivedPowerFarField_pos {θDiv : ℝ} (hθ : θDiv ≠ 0) :
    0 < receivedPowerFarField table1VCSELArray table1RxOpt
      (WithLp.toLp 2 ![0, 0, 1]) θDiv ⟨112, by decide⟩ := by
  let rxPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let txPos : EuclideanSpace ℝ (Fin 3) := table1VCSELArray.txPos ⟨112, by decide⟩
  have htx : txPos = WithLp.toLp 2 ![0, 0, 3] := table1_center_txPos
  have hd : gridDist rxPos txPos ≠ 0 := by
    refine ne_of_gt ((gridDist_pos_iff _ _).mpr ?_)
    intro heq
    have h2 : rxPos 2 = txPos 2 := by rw [heq]
    simp [rxPos, htx] at h2
  have hPt : 0 < table1VCSELArray.txPower := by
    change 0 < table1TxPower
    rw [table1TxPower_def]
    norm_num
  have hI : 0 < farFieldIrradiance table1VCSELArray.txPower θDiv (gridDist rxPos txPos)
      (angularDiff (table1VCSELArray.θMain ⟨112, by decide⟩)
        (table1VCSELArray.φMain ⟨112, by decide⟩) rxPos txPos) :=
    farFieldIrradiance_pos hPt hθ hd _
  have hinc : incidenceAngle rxPos txPos = 0 := by
    have hvec : txPos - rxPos = (2 : ℝ) • upwardNormal := by
      ext i
      fin_cases i <;>
        simp [htx, rxPos, upwardNormal_apply_zero, upwardNormal_apply_one, upwardNormal_apply_two]
      norm_num
    rw [incidenceAngle_def, hvec, InnerProductGeometry.angle_smul_right_of_pos _ _ zero_lt_two,
      InnerProductGeometry.angle_self upwardNormal_ne_zero]
  have hG : 0 < table1RxOpt.concentratorGain := by
    change 0 < concentratorGain table1RefractiveIndex table1FovAngle
    refine concentratorGain_pos ?_ ?_ ?_
    · rw [table1RefractiveIndex_def]; norm_num
    · rw [table1FovAngle_def]; positivity
    · rw [table1FovAngle_def]; linarith [Real.pi_pos]
  have hFoV : 0 ≤ table1RxOpt.fovAngle := by
    change 0 ≤ table1FovAngle
    rw [table1FovAngle_def]
    positivity
  have hAd : 0 < table1RxOpt.detectorArea := by
    change 0 < table1DetectorArea
    rw [table1DetectorArea_def]
    positivity
  rw [receivedPowerFarField_def, receivedPower_def, hinc, Real.cos_zero,
    fovGate_of_abs_le (by rw [abs_zero]; exact hFoV), mul_one, mul_one]
  exact mul_pos (mul_pos hI hAd) hG

/-- Joint intended-domain non-vacuity theorem for the `225`-VCSEL, `1681`-grid-point,
`4`-height benchmark, parameterized over any positive noise power `N0 > 0` and any finite nonempty
discrete action map `actions : A → ℝ`: all physical, optical, reward, exploration-schedule,
episodic `DetEpisodeEnv` step-count, Q-learning sweep convergence, and center-beam positivity
hypotheses are simultaneously satisfied. -/
theorem table1_joint_hypotheses_satisfied {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (N0 : ℝ) (hN0 : 0 < N0) (actions : A → ℝ) :
    0 < table1VCSELArray.roomL ∧
    0 < table1VCSELArray.roomW ∧
    0 < table1VCSELArray.roomH ∧
    0 < table1VCSELArray.txPower ∧
    0 < table1RxOpt.detectorArea ∧
    0 < table1RxOpt.concentratorGain ∧
    0 < table1RxOpt.fovAngle ∧
    table1RxOpt.fovAngle ≤ Real.pi / 2 ∧
    0 < N0 ∧
    0 < table1SinrThresh ∧
    (∀ s a,
      0 ≤ vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh
        table1Grids actions s a ∧
      vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh
        table1Grids actions s a ≤ 100) ∧
    (0 ≤ table1Gamma ∧ table1Gamma < 1) ∧
    (0 < table1Alpha ∧ table1Alpha ≤ 1) ∧
    (0 < table1EpsMin ∧ table1EpsMin < table1EpsMax ∧ table1EpsMax ≤ 1 ∧ 0 < table1Lam) ∧
    (epsSchedule table1EpsMin table1EpsMax table1Lam 0 = 1 ∧
      ∀ n, table1EpsMin < epsSchedule table1EpsMin table1EpsMax table1Lam n) ∧
    (∀ (act : ℕ → ℝ → ℕ → Fin 4 → (Fin 4 × A → ℝ) → A),
      alg1TrainSteps (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin
        table1EpsMax table1Lam act 4 table1Episodes = 8000) ∧
    (∀ (seq : List (Fin 4 × A)), (∀ sa : Fin 4 × A, sa ∈ seq) →
      ∀ Q₀ : Fin 4 × A → ℝ,
        Tendsto
          (fun n =>
            (applyDetSweep table1NextHeight
              (vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh
                table1Grids actions)
              table1Alpha table1Gamma seq)^[n] Q₀)
          atTop
          (𝓝 (optQValue table1Trans
            (vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh
              table1Grids actions)
            table1Gamma_nonneg table1Gamma_lt_one))) ∧
    (∀ θDiv : ℝ, θDiv ≠ 0 →
      0 < receivedPowerFarField table1VCSELArray table1RxOpt
        (WithLp.toLp 2 ![0, 0, 1]) θDiv ⟨112, by decide⟩) := by
  have hL : 0 < table1VCSELArray.roomL := by
    change 0 < table1RoomL; rw [table1RoomL_def]; norm_num
  have hW : 0 < table1VCSELArray.roomW := by
    change 0 < table1RoomW; rw [table1RoomW_def]; norm_num
  have hH : 0 < table1VCSELArray.roomH := by
    change 0 < table1RoomH; rw [table1RoomH_def]; norm_num
  have hPt : 0 < table1VCSELArray.txPower := by
    change 0 < table1TxPower; rw [table1TxPower_def]; norm_num
  have hAd : 0 < table1RxOpt.detectorArea := by
    change 0 < table1DetectorArea; rw [table1DetectorArea_def]; positivity
  have hFovPos : 0 < table1RxOpt.fovAngle := by
    change 0 < table1FovAngle; rw [table1FovAngle_def]; positivity
  have hFovLe : table1RxOpt.fovAngle ≤ Real.pi / 2 := by
    change table1FovAngle ≤ Real.pi / 2; rw [table1FovAngle_def]; linarith [Real.pi_pos]
  have hG : 0 < table1RxOpt.concentratorGain := by
    change 0 < concentratorGain table1RefractiveIndex table1FovAngle
    refine concentratorGain_pos ?_ hFovPos ?_
    · rw [table1RefractiveIndex_def]; norm_num
    · rw [table1FovAngle_def]; linarith [Real.pi_pos]
  have hGammaTh : 0 < table1SinrThresh := by
    rw [table1SinrThresh_def]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hRew : ∀ s a,
      0 ≤ vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh
        table1Grids actions s a ∧
      vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh
        table1Grids actions s a ≤ 100 := fun s a =>
    vcselReward_mem_Icc table1VCSELArray table1RxOpt N0 table1SinrThresh
      table1Grids actions s a
  have hAlpha0 : 0 < table1Alpha := by rw [table1Alpha_def]; norm_num
  have hAlpha1 : table1Alpha ≤ 1 := by rw [table1Alpha_def]; norm_num
  have hEpsMin0 : 0 < table1EpsMin := by rw [table1EpsMin_def]; norm_num
  have hEpsLt : table1EpsMin < table1EpsMax := by
    rw [table1EpsMin_def, table1EpsMax_def]; norm_num
  have hEpsMax1 : table1EpsMax ≤ 1 := by rw [table1EpsMax_def]
  have hLam0 : 0 < table1Lam := by rw [table1Lam_def]; norm_num
  refine ⟨hL, hW, hH, hPt, hAd, hG, hFovPos, hFovLe, hN0, hGammaTh, hRew,
    ⟨table1Gamma_nonneg, table1Gamma_lt_one⟩, ⟨hAlpha0, hAlpha1⟩,
    ⟨hEpsMin0, hEpsLt, hEpsMax1, hLam0⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [epsSchedule_zero, table1EpsMax_def]
  · intro n; exact epsSchedule_gt_epsMin hEpsLt n
  · intro act
    rw [table1VCSELEnv_trainSteps_eq, table1Episodes_def]
  · intro seq hcov Q₀
    have htrans : (fun s _ => PMF.pure (table1NextHeight s)) =
        (table1Trans : Fin 4 → A → PMF (Fin 4)) := by
      ext s a s'; rw [table1Trans_def]
    simpa only [htrans] using
      tendsto_iterate_applyDetSweep_vcselOptQValue table1NextHeight table1VCSELArray table1RxOpt
        N0 table1SinrThresh table1Grids actions hAlpha0 hAlpha1
        table1Gamma_nonneg table1Gamma_lt_one hcov Q₀
  · intro θDiv hθ; exact table1_center_receivedPowerFarField_pos hθ

/-- At every benchmark height `s`, there exists an optimal divergence angle in `Set.range actions`,
realized in particular by `greedyFromQ` applied to `optQValue`. -/
theorem table1_greedy_optQValue_isOptimalDivergence {A : Type*} [Fintype A] [Nonempty A]
    (N0 : ℝ) (actions : A → ℝ) (s : Fin 4) :
    IsOptimalDivergence (Set.range actions)
      (coverageFrac table1VCSELArray table1RxOpt N0 table1SinrThresh (table1Grids s))
      (actions (greedyFromQ
        (optQValue table1Trans
          (vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions)
          table1Gamma_nonneg table1Gamma_lt_one)
        s)) :=
  isOptimalDivergence_greedyFromQ_vcselOptQValue table1Trans
    (fun s => PMF.pure (table1NextHeight s))
    (fun s a => table1Trans_def s a) table1VCSELArray table1RxOpt N0
    table1SinrThresh table1Grids actions table1Gamma_nonneg table1Gamma_lt_one s

/-- `table1VCSELEnv N0 actions` coincides definitionally with `finEpisodeEnv` instantiated at the
Table I `vcselReward` table. -/
theorem table1VCSELEnv_eq_finEpisodeEnv {A : Type*} (N0 : ℝ) (actions : A → ℝ) :
    table1VCSELEnv N0 actions =
      finEpisodeEnv
        (vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions) :=
  rfl

/-- Almost-sure convergence of episodic Algorithm 1 (`alg1Train`) directly on `table1VCSELEnv`
under canonical i.i.d. $\epsilon$-greedy sampling (`alg1SampleMeasure A`): `alg1Train` converges
almost surely to `finEpisodicOptQ` and `alg1Policy` eventually yields exact
`IsOptimalDivergence` at every benchmark receiver height `s : Fin 4`. -/
theorem ae_tendsto_alg1Train_table1VCSELEnv_stochastic {A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (N0 : ℝ) (actions : A → ℝ) :
    ∀ᵐ ω ∂alg1SampleMeasure A,
      Tendsto
        (alg1Train (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin table1EpsMax
          table1Lam (alg1StochasticAct 4 ω) 4)
        atTop
        (𝓝 (finEpisodicOptQ
          (vcselReward table1VCSELArray table1RxOpt N0 table1SinrThresh table1Grids actions)
          table1Gamma)) ∧
      ∀ᶠ nEp in atTop, ∀ s : Fin 4,
        IsOptimalDivergence (Set.range actions)
          (coverageFrac table1VCSELArray table1RxOpt N0 table1SinrThresh (table1Grids s))
          (actions (alg1Policy (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin
            table1EpsMax table1Lam (alg1StochasticAct 4 ω) 4 nEp s)) := by
  have hα₀ : 0 < table1Alpha := by rw [table1Alpha_def]; norm_num
  have hα₁ : table1Alpha ≤ 1 := by rw [table1Alpha_def]; norm_num
  have hεMin : 0 < table1EpsMin := by rw [table1EpsMin_def]; norm_num
  have hε : table1EpsMin ≤ table1EpsMax := by
    rw [table1EpsMin_def, table1EpsMax_def]; norm_num
  have hεMax : table1EpsMax ≤ 1 := by rw [table1EpsMax_def]
  have hlam : 0 ≤ table1Lam := by rw [table1Lam_def]; norm_num
  rw [table1VCSELEnv_eq_finEpisodeEnv]
  exact ae_tendsto_alg1Train_finEpisodeEnv_vcsel_stochastic (L := 3) table1VCSELArray table1RxOpt
    N0 table1SinrThresh table1Grids actions hα₀ hα₁ table1Gamma_nonneg table1Gamma_lt_one
    hεMin hε hεMax hlam

end Table1Benchmark

end Papers.arxiv_2602_03526
