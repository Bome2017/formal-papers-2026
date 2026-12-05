module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Dadlani, John S. McAlister, Tahra L.
   Eissa, Nina H. Fefferman, "Classification of dynamics for a two person model of planned
   behavior", arXiv:2601.11804, https://arxiv.org/abs/2601.11804, DOI:
   https://doi.org/10.1103/l3vx-x5yf. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11804.Model

/-!
# Section 2 Preliminary Results and Action-Time Bounds

This module formalizes trajectory uniqueness, action event predicates, the three asymptotic
dynamical regimes (no action, partial action, full action), and all preliminary results of
Section 2 of Dadlani, McAlister, Eissa, and Fefferman (`arXiv:2601.11804`).

## Main declarations

- `tanh_strictMono`: Strict monotonicity of `Real.tanh`.
- `TPBParams.IsHybridTrajectory.eq_hybridTrajectory`: Uniqueness of global hybrid trajectories.
- `TPBParams.ActsAtStep`, `TPBParams.ActsAtTime`, `TPBParams.NeverActs`,
  `TPBParams.ActsInfinitelyOften`: Action event predicates and countability of action times.
- `TPBParams.IsNoAction`, `TPBParams.IsPartialAction`, `TPBParams.IsFullAction`: Classification
  regimes from Section 3.
- `TPBParams.freeFlowX_of_perceivedControl_zero`: Proposition 2 (`PROP:beforeNudgeSolution`).
- `TPBParams.firstActionTime_beforeNudge`: Corollary 1 (`period`).
- `TPBParams.exists_gt_of_eq_of_hasDerivAt_gt`: Lemma 1 (`LEMMA:derivativeDef`).
- `TPBParams.firstActionTime_le_autonomousPeriod`: Corollary 2 (`periodBound`).
- `TPBParams.interActionTime_ge_minBound` and `TPBParams.actsInfinitelyOften_of_autonomousRate_pos`:
  Corollary 3 (`Cor:countablyInfinite`).
- `TPBParams.not_isPartialAction_of_actsAtStep`: Partial-action exclusion helper.
- `TPBParams.smallestAlpha_implies_all_act`: Proposition 3 (`smallestAlpha`).
- `preliminary_hypotheses_nonempty`: Non-vacuity witness for Section 2 hypotheses.

## Source correspondence

- Section 2 (`sec:PreliminaryResults`): Proposition 2 (`PROP:beforeNudgeSolution`), Corollary 1
  (`period`), Lemma 1 (`LEMMA:derivativeDef`), Corollary 2 (`periodBound`), Corollary 3
  (`Cor:countablyInfinite`), Proposition 3 (`smallestAlpha`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11804

open Set Filter Topology

/-- Strict monotonicity of `Real.tanh` on `ℝ`. -/
theorem tanh_strictMono : StrictMono Real.tanh := Real.tanh_strictMono

private lemma tanh_le_tanh {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b :=
  tanh_strictMono.monotone hab

namespace TPBParams

/-! ### Uniqueness and Markov Shift of Global Hybrid Trajectories -/

/-- Any global hybrid trajectory satisfying `IsHybridTrajectory p s₀` agrees with the constructive
`p.hybridTrajectory s₀` at every time $t \ge 0$. -/
theorem IsHybridTrajectory.eq_hybridTrajectory {n : ℕ} {p : TPBParams n} {s₀ : TPBState n}
    {traj : ℝ → TPBState n} (htraj : p.IsHybridTrajectory s₀ traj) {t : ℝ} (ht : 0 ≤ t) :
    traj t = p.hybridTrajectory s₀ t := by
  obtain ⟨T, hT0, hT_mono, _, htraj0, hstep⟩ := htraj
  have hstep_eq : ∀ k : ℕ, T k = (p.eventStep s₀ k).1 ∧ traj (T k) = (p.eventStep s₀ k).2 := by
    intro k
    induction k with
    | zero => exact ⟨hT0, by rw [hT0]; exact htraj0⟩
    | succ k ih =>
      obtain ⟨hk_time, hk_state⟩ := ih
      obtain ⟨h_on, h_jump, h_trig⟩ := hstep k
      have hk_lt : T k < T (k + 1) := hT_mono (Nat.lt_succ_self k)
      have h_no_early : ∀ δ : ℝ, 0 ≤ δ → δ < T (k + 1) - T k →
          ∀ i, p.freeFlowX (p.eventStep s₀ k).2 δ i < p.τ := by
        intro δ hδ0 hδ_lt i
        have hmem1 : T k ≤ T k + δ := by linarith
        have hmem2 : T k + δ < T (k + 1) := by linarith
        obtain ⟨_, hflow, hlt⟩ := h_on (T k + δ) hmem1 hmem2
        have hδ_eq : T k + δ - T k = δ := by ring
        have hxi := hlt i
        rw [hflow, hk_state] at hxi
        simpa [hδ_eq] using hxi
      have h_delta_eq : T (k + 1) - T k = p.nextStepDelta (p.eventStep s₀ k).2 := by
        have hspec := p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ k)
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          rcases hspec.2 with ⟨i, hi⟩ | ⟨_, hnever⟩
          · exact not_lt_of_ge hi
              (h_no_early _ (le_of_lt (p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k))) hgt i)
          · rcases h_trig with ⟨i, hi⟩ | ⟨hT1, _⟩
            · rw [hk_state] at hi
              exact not_lt_of_ge hi (hnever i _ (sub_nonneg.mpr (le_of_lt hk_lt)))
            · linarith
        · by_contra hlt
          push Not at hlt
          rcases h_trig with ⟨i, hi⟩ | ⟨_, hnever⟩
          · rw [hk_state] at hi
            exact not_lt_of_ge hi (hspec.1 _ (sub_nonneg.mpr (le_of_lt hk_lt)) hlt i)
          · rcases hspec.2 with ⟨i, hi⟩ | ⟨_, _⟩
            · exact not_lt_of_ge hi (by
                have hge : T k ≤ T k + p.nextStepDelta (p.eventStep s₀ k).2 := by
                  linarith [p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)]
                have := hnever i (T k + p.nextStepDelta (p.eventStep s₀ k).2) hge
                rw [hk_state] at this
                simpa using this)
            · linarith
      have hT_succ : T (k + 1) = (p.eventStep s₀ (k + 1)).1 := by
        rw [p.eventStep_succ s₀ k, ← hk_time]
        linarith
      have h_state_succ : traj (T (k + 1)) = (p.eventStep s₀ (k + 1)).2 := by
        rw [h_jump, p.eventStep_succ s₀ k]
        dsimp only
        congr 2
      exact ⟨hT_succ, h_state_succ⟩
  obtain ⟨k, hk1, hk2⟩ := p.exists_eventStep_bracket s₀ ht
  rw [p.hybridTrajectory_on_interval s₀ ht hk1 hk2]
  have htk1 : T k ≤ t := by rw [(hstep_eq k).1]; exact hk1
  have htk2 : t < T (k + 1) := by rw [(hstep_eq (k + 1)).1]; exact hk2
  obtain ⟨_, hflow, _⟩ := (hstep k).1 t htk1 htk2
  rw [hflow]
  congr 1
  · exact (hstep_eq k).2
  · rw [(hstep_eq k).1]

/-- Semigroup / Markov shift of `eventStep` after `m` event checkpoints. -/
lemma eventStep_shift {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (m k : ℕ) :
    (p.eventStep s₀ (m + k)).1 =
      (p.eventStep s₀ m).1 + (p.eventStep (p.eventStep s₀ m).2 k).1 ∧
    (p.eventStep s₀ (m + k)).2 = (p.eventStep (p.eventStep s₀ m).2 k).2 := by
  induction k with
  | zero =>
    simp [eventStep_zero, p.resetState_eventStep_snd s₀ m]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hidx : m + (k + 1) = (m + k) + 1 := by omega
    rw [hidx, p.eventStep_succ s₀ (m + k), p.eventStep_succ _ k]
    dsimp only
    refine ⟨by rw [ih1, ih2]; ring, ?_⟩
    congr 2
    exact congrArg p.nextStepDelta ih2

/-! ### Action Events and Asymptotic Dynamical Regimes -/

/-- Individual `i` triggers an action event at the end of step `k`
(time `(p.eventStep s₀ (k + 1)).1`). -/
def ActsAtStep {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) (k : ℕ) : Prop :=
  p.τ ≤ p.freeFlowX (p.eventStep s₀ k).2 (p.nextStepDelta (p.eventStep s₀ k).2) i

theorem ActsAtStep_iff {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) (k : ℕ) :
    p.ActsAtStep s₀ i k ↔
      p.τ ≤ p.freeFlowX (p.eventStep s₀ k).2 (p.nextStepDelta (p.eventStep s₀ k).2) i :=
  Iff.rfl

lemma actsAtStep_shift {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) (m k : ℕ) :
    p.ActsAtStep s₀ i (m + k) ↔ p.ActsAtStep (p.eventStep s₀ m).2 i k := by
  unfold ActsAtStep
  rw [(p.eventStep_shift s₀ m k).2]

/-- Individual `i` acts at time $t > 0$. -/
def ActsAtTime {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) (t : ℝ) : Prop :=
  ∃ k : ℕ, (p.eventStep s₀ (k + 1)).1 = t ∧ p.ActsAtStep s₀ i k

/-- Individual `i` never crosses the threshold $\tau$ for $t > 0$. -/
def NeverActs {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) : Prop :=
  ∀ k : ℕ, ¬ p.ActsAtStep s₀ i k

/-- Individual `i` acts infinitely many times after any fixed start time
$t_{\text{start}} \ge 0$. -/
def ActsInfinitelyOften {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) : Prop :=
  ∀ tStart : ℝ, 0 ≤ tStart → ∃ t ≥ tStart, p.ActsAtTime s₀ i t

/-- Equivalent characterization of `ActsInfinitelyOften` via an infinite set of action steps. -/
theorem actsInfinitelyOften_iff_infinite_steps {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (i : Fin n) :
    p.ActsInfinitelyOften s₀ i ↔ Set.Infinite {k : ℕ | p.ActsAtStep s₀ i k} := by
  constructor
  · intro hinf
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨_, ht_ge, k, rfl, hk⟩ := hinf ((p.eventStep s₀ (N + 1)).1 + 1)
      (by
        have h0 : (p.eventStep s₀ 0).1 ≤ (p.eventStep s₀ (N + 1)).1 :=
          (p.eventStep_time_strictMono s₀).monotone (Nat.zero_le _)
        rw [eventStep_zero] at h0
        linarith)
    refine ⟨k, hk, ?_⟩
    by_contra hle
    push Not at hle
    have hmono := (p.eventStep_time_strictMono s₀).monotone (Nat.succ_le_succ hle)
    linarith
  · intro hinf tStart _
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (p.tendsto_eventStep_time s₀)) tStart
    obtain ⟨k, hk, hk_gt⟩ := (Set.infinite_iff_exists_gt.mp hinf) m
    refine ⟨(p.eventStep s₀ (k + 1)).1, ?_, k, rfl, hk⟩
    exact le_trans (hm m le_rfl) ((p.eventStep_time_strictMono s₀).monotone (by omega))

/-- The set of all action times of individual `i` is always countable. -/
theorem countable_action_times {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n) :
    Set.Countable {t : ℝ | p.ActsAtTime s₀ i t} := by
  have hsub : {t : ℝ | p.ActsAtTime s₀ i t} ⊆
      Set.range (fun k : ℕ ↦ (p.eventStep s₀ (k + 1)).1) := by
    rintro t ⟨k, rfl, _⟩
    exact ⟨k, rfl⟩
  exact (Set.countable_range _).mono hsub

/-- **No action** regime (Section 3): no individual ever acts. -/
def IsNoAction {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) : Prop :=
  ∀ i : Fin n, p.NeverActs s₀ i

/-- **Partial action** regime (Section 3): some individual acts infinitely often, some individual
does not, and every individual either never acts or acts infinitely often. -/
def IsPartialAction {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) : Prop :=
  (∃ i : Fin n, p.ActsInfinitelyOften s₀ i) ∧
  (∃ j : Fin n, ¬ p.ActsInfinitelyOften s₀ j) ∧
  (∀ i : Fin n, p.NeverActs s₀ i ∨ p.ActsInfinitelyOften s₀ i)

/-- **Full action** regime (Section 3): every individual acts countably infinitely many times
after any fixed start time. -/
def IsFullAction {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) : Prop :=
  ∀ i : Fin n, p.ActsInfinitelyOften s₀ i

lemma isNoAction_not_isPartialAction {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (h : p.IsNoAction s₀) : ¬ p.IsPartialAction s₀ := by
  rintro ⟨⟨i, hinf⟩, _, _⟩
  obtain ⟨_, _, k, _, hk⟩ := hinf 0 le_rfl
  exact h i k hk

lemma isNoAction_not_isFullAction {n : ℕ} [NeZero n] (p : TPBParams n) (s₀ : TPBState n)
    (h : p.IsNoAction s₀) : ¬ p.IsFullAction s₀ := by
  intro hfull
  obtain ⟨_, _, k, _, hk⟩ := hfull 0 0 le_rfl
  exact h 0 k hk

lemma isPartialAction_not_isFullAction {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (h : p.IsPartialAction s₀) : ¬ p.IsFullAction s₀ := by
  intro hfull
  obtain ⟨_, ⟨j, hj⟩, _⟩ := h
  exact hj (hfull j)

/-! ### Section 2: Before-Nudge Solution, Comparison Lemma, and Action-Time Bounds -/

/-- **Proposition 2** (`PROP:beforeNudgeSolution`): when $\gamma_i(0) = 0$ (no active nudge seen by
individual $i$), the action-free trajectory $x_i(t)$ equals
$\tanh(A_i t + \mathrm{artanh}(x_i(0)))$. -/
theorem freeFlowX_of_perceivedControl_zero {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n)
    (hγ : p.perceivedControl s₀.y i = 0) (t : ℝ) :
    p.freeFlowX s₀ t i = Real.tanh (p.autonomousRate i * t + Real.artanh (s₀.x i)) := by
  rw [freeFlowX_def, freePhase_def, hγ]
  split_ifs
  · simp [rateFactor_def, autonomousRate_def, sub_eq_add_neg]
  · simp

/-- Autonomous first-action time
$T_i(u_0) = \frac{1}{A_i}(\mathrm{artanh}(\tau) - \mathrm{artanh}(u_0))$
in the absence of nudges (Corollary 1). -/
noncomputable def autonomousPeriod {n : ℕ} (p : TPBParams n) (i : Fin n) (u₀ : ℝ) : ℝ :=
  (Real.artanh p.τ - Real.artanh u₀) / p.autonomousRate i

theorem autonomousPeriod_def {n : ℕ} (p : TPBParams n) (i : Fin n) (u₀ : ℝ) :
    p.autonomousPeriod i u₀ = (Real.artanh p.τ - Real.artanh u₀) / p.autonomousRate i := rfl

lemma autonomousRate_pos_iff {n : ℕ} (p : TPBParams n) (i : Fin n) :
    0 < p.autonomousRate i ↔ 0 < p.σC ∧ 0 < p.μC ∧ 0 < p.σA * p.α i - p.σS * p.μS := by
  rw [autonomousRate_def]
  constructor
  · intro h
    have hσC_ne : p.σC ≠ 0 := by intro h0; simp [h0] at h
    have hμC_ne : p.μC ≠ 0 := by intro h0; simp [h0] at h
    have hσC : 0 < p.σC := lt_of_le_of_ne p.hσC (Ne.symm hσC_ne)
    have hμC : 0 < p.μC := lt_of_le_of_ne p.hμC (Ne.symm hμC_ne)
    refine ⟨hσC, hμC, ?_⟩
    by_contra hle
    push Not at hle
    have hσμ : 0 ≤ p.σC * p.μC := mul_nonneg p.hσC p.hμC
    nlinarith
  · rintro ⟨hσC, hμC, hα⟩
    exact mul_pos hα (mul_pos hσC hμC)

lemma autonomousRate_pos_iff_of_pos {n : ℕ} (p : TPBParams n) (i : Fin n)
    (hσC : 0 < p.σC) (hμC : 0 < p.μC) :
    0 < p.autonomousRate i ↔ 0 < p.σA * p.α i - p.σS * p.μS := by
  rw [p.autonomousRate_pos_iff i]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hσC, hμC, h⟩⟩

lemma autonomousPeriod_pos {n : ℕ} (p : TPBParams n) (i : Fin n) {u₀ : ℝ}
    (hu₀_gt : -1 < u₀) (hu₀_lt : u₀ < p.τ) (hA : 0 < p.autonomousRate i) :
    0 < p.autonomousPeriod i u₀ := by
  unfold autonomousPeriod
  refine div_pos (sub_pos.mpr ?_) hA
  exact Real.artanh_lt_artanh hu₀_gt p.hτ_lt_one hu₀_lt

/-- **Corollary 1** (`period`): if $\gamma_i(0) = 0$, $x_i(0) = u_0 < \tau$,
$\sigma_A \alpha_i - \sigma_S \mu_S > 0$, $\sigma_C > 0$, $\mu_C > 0$, and no individual acts before
$T = \frac{1}{A_i}(\mathrm{artanh}(\tau) - \mathrm{artanh}(u_0))$,
then $x_i(T) = \tau$ and $T$ is the exact first-action time of individual $i$. -/
theorem firstActionTime_beforeNudge {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n)
    (hγ : p.perceivedControl s₀.y i = 0) (hx_lt : s₀.x i < p.τ)
    (hα : 0 < p.σA * p.α i - p.σS * p.μS) (hσC : 0 < p.σC) (hμC : 0 < p.μC)
    (hno_early : ∀ j : Fin n, ∀ t : ℝ, 0 ≤ t → t < p.autonomousPeriod i (s₀.x i) →
      p.freeFlowX s₀ t j < p.τ) :
    p.freeFlowX s₀ (p.autonomousPeriod i (s₀.x i)) i = p.τ ∧
    p.nextStepDelta s₀ = p.autonomousPeriod i (s₀.x i) ∧
    p.ActsAtStep s₀ i 0 := by
  have hA : 0 < p.autonomousRate i := (p.autonomousRate_pos_iff_of_pos i hσC hμC).mpr hα
  have hT_pos : 0 < p.autonomousPeriod i (s₀.x i) :=
    p.autonomousPeriod_pos i (s₀.hx_gt i) hx_lt hA
  have hx_at_T : p.freeFlowX s₀ (p.autonomousPeriod i (s₀.x i)) i = p.τ := by
    rw [p.freeFlowX_of_perceivedControl_zero s₀ i hγ, autonomousPeriod,
      mul_div_cancel₀ _ (ne_of_gt hA), sub_add_cancel]
    exact Real.tanh_artanh (mem_Ioo.mpr ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩)
  have hs₀_lt : ∀ j : Fin n, s₀.x j < p.τ := fun j ↦ by
    simpa using hno_early j 0 le_rfl hT_pos
  have hspec := p.nextStepDelta_spec hs₀_lt
  have hδ_le : p.nextStepDelta s₀ ≤ p.autonomousPeriod i (s₀.x i) := by
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge (le_of_eq hx_at_T.symm) (hspec.1 _ (le_of_lt hT_pos) hgt i)
  have hδ_ge : p.autonomousPeriod i (s₀.x i) ≤ p.nextStepDelta s₀ := by
    by_contra hlt
    push Not at hlt
    rcases hspec.2 with ⟨j, hj⟩ | ⟨_, hnever⟩
    · exact not_lt_of_ge hj (hno_early j _ (le_of_lt (p.nextStepDelta_pos hs₀_lt)) hlt)
    · have := hnever i (p.autonomousPeriod i (s₀.x i)) (le_of_lt hT_pos)
      linarith [hx_at_T]
  have hδ_eq : p.nextStepDelta s₀ = p.autonomousPeriod i (s₀.x i) := le_antisymm hδ_le hδ_ge
  refine ⟨hx_at_T, hδ_eq, ?_⟩
  unfold ActsAtStep
  rw [eventStep_zero]
  dsimp only
  rw [p.resetState_eq_self hs₀_lt, hδ_eq, hx_at_T]

/-- **Lemma 1** (`LEMMA:derivativeDef`): if two differentiable functions satisfy $f(t_0) = g(t_0)$
and $f'(t_0) > g'(t_0)$, then there exists $\delta > 0$ such that $f(t) > g(t)$ for all
$t \in (t_0, t_0 + \delta)$. -/
theorem exists_gt_of_eq_of_hasDerivAt_gt {f g : ℝ → ℝ} {t₀ df dg : ℝ}
    (heq : f t₀ = g t₀) (hf : HasDerivAt f df t₀) (hg : HasDerivAt g dg t₀) (hgt : dg < df) :
    ∃ δ > 0, ∀ t ∈ Ioo t₀ (t₀ + δ), g t < f t := by
  have hdiff : HasDerivAt (fun t ↦ f t - g t) (df - dg) t₀ := hf.sub hg
  have hlim := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hdiff)
  have hc : 0 < (df - dg) / 2 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim ((df - dg) / 2) hc
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hne : t ≠ t₀ := ne_of_gt ht.1
  have hdist : dist t t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]
  have hsl := hδ (Set.mem_compl_singleton_iff.mpr hne) hdist
  rw [slope_def_field, heq, sub_self, sub_zero, Real.dist_eq, abs_lt] at hsl
  have hpos_slope : (df - dg) / 2 < (f t - g t) / (t - t₀) := by linarith [hsl.1]
  have hsub_pos : 0 < t - t₀ := sub_pos.mpr ht.1
  have hmul : ((df - dg) / 2) * (t - t₀) < f t - g t := (lt_div_iff₀ hsub_pos).mp hpos_slope
  linarith [mul_pos hc hsub_pos]

/-- Helper: on any action-free interval starting from `s`, the perceived-control contribution
only increases `rateFactor` relative to `autonomousRate` whenever `0 ≤ σ_A α_i - σ_S μ_S`. -/
lemma autonomousRate_le_rateFactor {n : ℕ} (p : TPBParams n) (s : TPBState n) (i : Fin n)
    (hα : 0 ≤ p.σA * p.α i - p.σS * p.μS) (t : ℝ) :
    p.autonomousRate i ≤ p.rateFactor i (p.perceivedControl s.y i) t := by
  have hγ : 0 ≤ p.perceivedControl s.y i * Real.exp (-p.r * t) :=
    mul_nonneg (p.perceivedControl_nonneg s.hy_nonneg i) (Real.exp_nonneg _)
  have h1 : p.σA * p.α i - p.σS * p.μS ≤
      p.σA * p.α i + p.σS * (p.perceivedControl s.y i * Real.exp (-p.r * t) - p.μS) := by
    nlinarith [p.hσS]
  have h2 : p.σC * p.μC ≤ p.σC * (p.perceivedControl s.y i * Real.exp (-p.r * t) + p.μC) := by
    nlinarith [p.hσC]
  rw [autonomousRate_def, rateFactor_def]
  exact mul_le_mul h1 h2 (mul_nonneg p.hσC p.hμC) (by linarith [p.hσA, p.hσS])

/-- Comparison of action-free trajectory $x_i(t)$ against the autonomous solution
$\tanh(A_i t + \mathrm{artanh}(u_0))$ when $\sigma_A \alpha_i - \sigma_S \mu_S \ge 0$. -/
lemma autonomous_le_freeFlowX {n : ℕ} (p : TPBParams n) (s : TPBState n) (i : Fin n)
    (hα : 0 ≤ p.σA * p.α i - p.σS * p.μS) {u₀ : ℝ} (hu₀_gt : -1 < u₀) (hu₀_le : u₀ ≤ s.x i)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.tanh (p.autonomousRate i * t + Real.artanh u₀) ≤ p.freeFlowX s t i := by
  apply tanh_le_tanh
  have hφ : p.autonomousRate i * t ≤ p.freePhase s.y i t := by
    have hderiv : ∀ u ∈ Icc 0 t,
        HasDerivWithinAt (fun v ↦ p.freePhase s.y i v - p.autonomousRate i * v)
          (p.rateFactor i (p.perceivedControl s.y i) u - p.autonomousRate i) (Icc 0 t) u := by
      intro u _
      have hd1 := p.hasDerivAt_freePhase s.y i u
      have hd2 : HasDerivAt (fun v ↦ p.autonomousRate i * v) (p.autonomousRate i) u := by
        simpa using (hasDerivAt_id u).const_mul (p.autonomousRate i)
      exact (hd1.sub hd2).hasDerivWithinAt
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      ((p.contDiff_freePhase s.y i).continuous.sub
        (continuous_const.mul continuous_id)).continuousOn
      (fun u hu ↦ (hderiv u (interior_subset hu)).mono interior_subset)
      (fun u _ ↦ sub_nonneg.mpr (p.autonomousRate_le_rateFactor s i hα u))
    have hle := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hle
    rw [freePhase_zero] at hle
    linarith
  have hartanh : Real.artanh u₀ ≤ Real.artanh (s.x i) :=
    Real.artanh_le_artanh hu₀_gt (s.hx_lt i) hu₀_le
  linarith

/-- General first-action upper bound: starting from any state $s_0$ with $s_0.x_i < \tau$,
$\sigma_A \alpha_i - \sigma_S \mu_S > 0$, $\sigma_C > 0$, and $\mu_C > 0$, individual $i$ acts at
some time $t^* \le T_i(s_0.x_i) =
\frac{1}{A_i}(\mathrm{artanh}(\tau) - \mathrm{artanh}(s_0.x_i))$. -/
theorem firstActionTime_le_autonomousPeriod_of_lt_τ {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (i : Fin n) (hx₀_lt : s₀.x i < p.τ) (hα : 0 < p.σA * p.α i - p.σS * p.μS)
    (hσC : 0 < p.σC) (hμC : 0 < p.μC) :
    ∃ t : ℝ, 0 < t ∧ t ≤ p.autonomousPeriod i (s₀.x i) ∧ p.ActsAtTime s₀ i t := by
  by_contra hnone
  push Not at hnone
  have hA : 0 < p.autonomousRate i := (p.autonomousRate_pos_iff_of_pos i hσC hμC).mpr hα
  have hT_pos : 0 < p.autonomousPeriod i (s₀.x i) :=
    p.autonomousPeriod_pos i (s₀.hx_gt i) hx₀_lt hA
  have h0_time : (p.eventStep s₀ 0).1 = 0 := rfl
  have hno_step : ∀ k : ℕ, (p.eventStep s₀ (k + 1)).1 ≤ p.autonomousPeriod i (s₀.x i) →
      ¬ p.ActsAtStep s₀ i k := fun k hk hact ↦
    hnone (p.eventStep s₀ (k + 1)).1
      (by linarith [p.eventStep_time_strictMono s₀ (Nat.zero_lt_succ k)])
      hk ⟨k, rfl, hact⟩
  have h_invariant : ∀ k : ℕ, (p.eventStep s₀ k).1 ≤ p.autonomousPeriod i (s₀.x i) →
      Real.tanh (p.autonomousRate i * (p.eventStep s₀ k).1 + Real.artanh (s₀.x i)) ≤
        (p.eventStep s₀ k).2.x i := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [eventStep_zero, not_le.mpr hx₀_lt,
        Real.tanh_artanh (mem_Ioo.mpr ⟨s₀.hx_gt i, s₀.hx_lt i⟩)]
    | succ k ih =>
      intro hk1
      have hmono := (p.eventStep_time_strictMono s₀).monotone (Nat.le_succ k)
      have ihk := ih (le_trans hmono hk1)
      have hnot_act : ¬ p.ActsAtStep s₀ i k := hno_step k hk1
      have hδ_pos : 0 < p.nextStepDelta (p.eventStep s₀ k).2 :=
        p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k)
      have hreset_eq : (p.eventStep s₀ (k + 1)).2.x i =
          p.freeFlowX (p.eventStep s₀ k).2 (p.nextStepDelta (p.eventStep s₀ k).2) i := by
        rw [p.eventStep_succ s₀ k]
        rw [ActsAtStep_iff] at hnot_act
        simp [hnot_act]
      have htime_eq : (p.eventStep s₀ (k + 1)).1 =
          (p.eventStep s₀ k).1 + p.nextStepDelta (p.eventStep s₀ k).2 := by
        rw [p.eventStep_succ s₀ k]
      rw [hreset_eq, htime_eq]
      have hcomp := p.autonomous_le_freeFlowX (p.eventStep s₀ k).2 i (le_of_lt hα)
        (u₀ := Real.tanh (p.autonomousRate i * (p.eventStep s₀ k).1 + Real.artanh (s₀.x i)))
        (Real.neg_one_lt_tanh _) ihk (le_of_lt hδ_pos)
      rw [Real.artanh_tanh] at hcomp
      convert hcomp using 2
      ring
  obtain ⟨k, hk1, hk2⟩ := p.exists_eventStep_bracket s₀ (le_of_lt hT_pos)
  let u_k : ℝ := Real.tanh (p.autonomousRate i * (p.eventStep s₀ k).1 + Real.artanh (s₀.x i))
  have hcomp := p.autonomous_le_freeFlowX (p.eventStep s₀ k).2 i (le_of_lt hα)
    (Real.neg_one_lt_tanh _) (h_invariant k hk1) (sub_nonneg.mpr hk1)
  rw [Real.artanh_tanh] at hcomp
  have harg : p.autonomousRate i * (p.autonomousPeriod i (s₀.x i) - (p.eventStep s₀ k).1) +
      (p.autonomousRate i * (p.eventStep s₀ k).1 + Real.artanh (s₀.x i)) = Real.artanh p.τ := by
    unfold autonomousPeriod
    have : p.autonomousRate i *
        ((Real.artanh p.τ - Real.artanh (s₀.x i)) / p.autonomousRate i) =
        Real.artanh p.τ - Real.artanh (s₀.x i) := mul_div_cancel₀ _ (ne_of_gt hA)
    linarith
  rw [harg, Real.tanh_artanh (mem_Ioo.mpr ⟨by linarith [p.hτ_pos], p.hτ_lt_one⟩)] at hcomp
  have hspec := p.nextStepDelta_spec (p.eventStep_state_lt_τ s₀ k)
  have htime_eq : (p.eventStep s₀ (k + 1)).1 =
      (p.eventStep s₀ k).1 + p.nextStepDelta (p.eventStep s₀ k).2 := by
    rw [p.eventStep_succ s₀ k]
  have hlt_at_T := hspec.1 (p.autonomousPeriod i (s₀.x i) - (p.eventStep s₀ k).1)
    (sub_nonneg.mpr hk1) (by linarith) i
  linarith

/-- **Corollary 2** (`periodBound`): suppose $x_i(0) = 0$,
$\sigma_A \alpha_i - \sigma_S \mu_S > 0$, $\sigma_C > 0$, and $\mu_C > 0$. Then individual $i$'s
first action occurs at some time $t^* \le T_i = \frac{1}{A_i}\mathrm{artanh}(\tau)$. -/
theorem firstActionTime_le_autonomousPeriod {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n)
    (hx₀ : s₀.x i = 0) (hα : 0 < p.σA * p.α i - p.σS * p.μS)
    (hσC : 0 < p.σC) (hμC : 0 < p.μC) :
    ∃ t : ℝ, 0 < t ∧ t ≤ p.autonomousPeriod i 0 ∧ p.ActsAtTime s₀ i t := by
  have h := p.firstActionTime_le_autonomousPeriod_of_lt_τ s₀ i
    (by rw [hx₀]; exact p.hτ_pos) hα hσC hμC
  rwa [hx₀] at h

/-- Minimum inter-action time lower bound
$T_{\text{var}} \ge \frac{\tau}{(\sigma_A \alpha_i + \sigma_S(1 - \mu_S))\sigma_C(1 + \mu_C)}$
from Corollary 3 (`Cor:countablyInfinite`). -/
noncomputable def minInterActionTime {n : ℕ} (p : TPBParams n) (i : Fin n) : ℝ :=
  p.τ / ((p.σA * p.α i + p.σS * (1 - p.μS)) * (p.σC * (1 + p.μC)))

lemma minInterActionTime_pos {n : ℕ} (p : TPBParams n) (i : Fin n)
    (hα : 0 < p.σA * p.α i - p.σS * p.μS) (hσC : 0 < p.σC) :
    0 < p.minInterActionTime i := by
  have h1 : 0 < p.σA * p.α i + p.σS * (1 - p.μS) := by nlinarith [p.hσS]
  have h2 : 0 < p.σC * (1 + p.μC) := mul_pos hσC (by linarith [p.hμC])
  unfold minInterActionTime
  exact div_pos p.hτ_pos (mul_pos h1 h2)

/-- **Corollary 3 (Part 1, `Cor:countablyInfinite`)**: if $\sigma_A \alpha_i - \sigma_S \mu_S > 0$,
$\sigma_C > 0$, and individual $i$ acts at step $k_1$ and acts again at step $k_2 > k_1$, then the
elapsed time between those two actions is at least
$T_{\text{min},i} = \frac{\tau}{(\sigma_A \alpha_i + \sigma_S(1 - \mu_S))\sigma_C(1 + \mu_C)}$. -/
theorem interActionTime_ge_minBound {n : ℕ} (p : TPBParams n) (s₀ : TPBState n) (i : Fin n)
    (hα : 0 < p.σA * p.α i - p.σS * p.μS) (hσC : 0 < p.σC) {k₁ k₂ : ℕ} (hk : k₁ < k₂)
    (hact₁ : p.ActsAtStep s₀ i k₁) (hact₂ : p.ActsAtStep s₀ i k₂) :
    p.minInterActionTime i ≤ (p.eventStep s₀ (k₂ + 1)).1 - (p.eventStep s₀ (k₁ + 1)).1 := by
  let V_i : ℝ := (p.σA * p.α i + p.σS * (1 - p.μS)) * (p.σC * (1 + p.μC))
  have hV_pos : 0 < V_i := by
    have h1 : 0 < p.σA * p.α i + p.σS * (1 - p.μS) := by nlinarith [p.hσS]
    have h2 : 0 < p.σC * (1 + p.μC) := mul_pos hσC (by linarith [p.hμC])
    exact mul_pos h1 h2
  have hdrift_i : ∀ s : TPBState n, p.intentionDrift s.x s.y i ≤ V_i := by
    intro s
    have hγ0 : 0 ≤ p.perceivedControl s.y i := p.perceivedControl_nonneg s.hy_nonneg i
    have hγ1 : p.perceivedControl s.y i ≤ 1 := p.perceivedControl_le_one s.hy_le_one i
    have h1 : 0 ≤ p.σA * p.α i + p.σS * (p.perceivedControl s.y i - p.μS) := by
      nlinarith [p.hσS]
    have h1_le : p.σA * p.α i + p.σS * (p.perceivedControl s.y i - p.μS) ≤
        p.σA * p.α i + p.σS * (1 - p.μS) := by
      nlinarith [p.hσS]
    have h2 : 0 ≤ p.σC * (p.perceivedControl s.y i + p.μC) :=
      mul_nonneg p.hσC (by linarith [p.hμC])
    have h2_le : p.σC * (p.perceivedControl s.y i + p.μC) ≤ p.σC * (1 + p.μC) :=
      mul_le_mul_of_nonneg_left (by linarith) p.hσC
    have hlog0 : 0 ≤ (1 - s.x i) * (1 + s.x i) := by
      have := s.hx_gt i; have := s.hx_lt i; nlinarith
    have hlog1 : (1 - s.x i) * (1 + s.x i) ≤ 1 := by
      nlinarith [sq_nonneg (s.x i)]
    rw [intentionDrift_def]
    calc (p.σA * p.α i + p.σS * (p.perceivedControl s.y i - p.μS)) *
          (p.σC * (p.perceivedControl s.y i + p.μC)) * ((1 - s.x i) * (1 + s.x i))
        ≤ (p.σA * p.α i + p.σS * (1 - p.μS)) * (p.σC * (1 + p.μC)) * 1 :=
          mul_le_mul (mul_le_mul h1_le h2_le h2 (by linarith)) hlog1 hlog0
            (mul_nonneg (by linarith) (by linarith))
      _ = V_i := mul_one _
  have hseg : ∀ (s : TPBState n) {δ : ℝ}, 0 ≤ δ → p.freeFlowX s δ i - s.x i ≤ V_i * δ := by
    intro s δ hδ
    by_cases hδ0 : δ = 0
    · subst hδ0; simp
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ p.freeFlowX s t i)
        (fun t ↦ p.intentionDrift (p.freeFlowX s t) (p.freeFlowY s t) i) hδ_pos
        (p.contDiff_freeFlowX s i).continuous.continuousOn
        (fun t _ ↦ p.hasDerivAt_freeFlowX s i t)
      rw [sub_zero, eq_div_iff (ne_of_gt hδ_pos), freeFlowX_zero] at hslope
      have hbd := hdrift_i (p.freeFlowState s (le_of_lt hc.1))
      rw [← hslope]
      exact mul_le_mul_of_nonneg_right hbd hδ
  have hxi_zero : (p.eventStep s₀ (k₁ + 1)).2.x i = 0 := by
    rw [p.eventStep_succ s₀ k₁]
    rw [ActsAtStep_iff] at hact₁
    simp [hact₁]
  have hgrowth : ∀ m : ℕ,
      (p.eventStep s₀ (k₁ + 1 + m)).2.x i - (p.eventStep s₀ (k₁ + 1)).2.x i ≤
        V_i * ((p.eventStep s₀ (k₁ + 1 + m)).1 - (p.eventStep s₀ (k₁ + 1)).1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      set idx := k₁ + 1 + m
      set δ := p.nextStepDelta (p.eventStep s₀ idx).2
      have hδ_pos : 0 < δ := p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ idx)
      have hstep_seg := hseg (p.eventStep s₀ idx).2 (le_of_lt hδ_pos)
      have hreset_le : (p.eventStep s₀ (idx + 1)).2.x i ≤
          p.freeFlowX (p.eventStep s₀ idx).2 δ i := by
        rw [p.eventStep_succ s₀ idx]
        dsimp only [δ]
        rw [resetState_x, freeFlowState_x]
        split_ifs with hge
        · linarith [p.hτ_pos]
        · exact le_rfl
      have ht_step : (p.eventStep s₀ (idx + 1)).1 = (p.eventStep s₀ idx).1 + δ := by
        rw [p.eventStep_succ s₀ idx]
      have hidx_succ : k₁ + 1 + (m + 1) = idx + 1 := by omega
      rw [hidx_succ, ht_step]
      linarith
  set m := k₂ - (k₁ + 1)
  have hm_eq : k₁ + 1 + m = k₂ := by omega
  have hgm := hgrowth m
  rw [hm_eq, hxi_zero, sub_zero] at hgm
  set δ₂ := p.nextStepDelta (p.eventStep s₀ k₂).2
  have hδ₂_pos : 0 < δ₂ := p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ k₂)
  have hseg₂ := hseg (p.eventStep s₀ k₂).2 (le_of_lt hδ₂_pos)
  have ht₂ : (p.eventStep s₀ (k₂ + 1)).1 = (p.eventStep s₀ k₂).1 + δ₂ := by
    rw [p.eventStep_succ s₀ k₂]
  unfold minInterActionTime
  rw [div_le_iff₀ hV_pos, ht₂]
  have hact₂' : p.τ ≤ p.freeFlowX (p.eventStep s₀ k₂).2 δ₂ i := hact₂
  nlinarith

/-- **Corollary 3 (Part 2, `Cor:countablyInfinite`)**: if $\sigma_A \alpha_i - \sigma_S \mu_S > 0$,
$\sigma_C > 0$, and $\mu_C > 0$, then individual $i$ acts countably infinitely many times after any
fixed start time $t_{\text{start}} \ge 0$. -/
theorem actsInfinitelyOften_of_autonomousRate_pos {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (i : Fin n) (hα : 0 < p.σA * p.α i - p.σS * p.μS) (hσC : 0 < p.σC) (hμC : 0 < p.μC) :
    p.ActsInfinitelyOften s₀ i := by
  intro tStart htStart
  obtain ⟨k₀, _, hk₀_gt⟩ := p.exists_eventStep_bracket s₀ htStart
  let s₁ := (p.eventStep s₀ (k₀ + 1)).2
  obtain ⟨_, _, _, k_rel, rfl, hact_rel⟩ :=
    p.firstActionTime_le_autonomousPeriod_of_lt_τ s₁ i
      (p.eventStep_state_lt_τ s₀ (k₀ + 1) i) hα hσC hμC
  have hshift := p.eventStep_shift s₀ (k₀ + 1) (k_rel + 1)
  have hidx : k₀ + 1 + (k_rel + 1) = k₀ + 1 + k_rel + 1 := by omega
  refine ⟨(p.eventStep s₀ (k₀ + 1 + k_rel + 1)).1, ?_, k₀ + 1 + k_rel, rfl, ?_⟩
  · rw [← hidx, hshift.1]
    linarith
  · exact (p.actsAtStep_shift s₀ i (k₀ + 1) k_rel).mpr hact_rel

/-- In the two-person system, if individual 1 has positive autonomous rate ($\sigma_A \alpha_1 -
\sigma_S \mu_S > 0$, $\sigma_C > 0$, $\mu_C > 0$) and individual 2 acts at some step `k`, then the
system cannot be in the partial-action regime. -/
lemma not_isPartialAction_of_actsAtStep {p : TPBParams 2} {s₀ : TPBState 2}
    (hσC : 0 < p.σC) (hμC : 0 < p.μC) (h₁ : 0 < p.σA * p.α 0 - p.σS * p.μS)
    {k : ℕ} (hact : p.ActsAtStep s₀ 1 k) : ¬ p.IsPartialAction s₀ := by
  intro hpart
  have h0 : p.ActsInfinitelyOften s₀ 0 :=
    p.actsInfinitelyOften_of_autonomousRate_pos s₀ 0 h₁ hσC hμC
  obtain ⟨j, hj⟩ := hpart.2.1
  fin_cases j
  · exact hj h0
  · rcases hpart.2.2 1 with hnever | hinf
    · exact hnever k hact
    · exact hj hinf

/-- Comparison of action-free flows between two individuals $i, j$ with $\alpha_i \le \alpha_j$,
$x_i(0) \le x_j(0)$, and equal perceived-control coefficients $\gamma_i(0) = \gamma_j(0)$. -/
lemma freeFlowX_le_of_eq_perceivedControl {n : ℕ} (p : TPBParams n) (s : TPBState n) {i j : Fin n}
    (hα_le : p.α i ≤ p.α j) (hx_le : s.x i ≤ s.x j)
    (hγ_eq : p.perceivedControl s.y i = p.perceivedControl s.y j) {t : ℝ} (ht : 0 ≤ t) :
    p.freeFlowX s t i ≤ p.freeFlowX s t j := by
  apply tanh_le_tanh
  have hrate : ∀ u : ℝ,
      p.rateFactor i (p.perceivedControl s.y i) u ≤
        p.rateFactor j (p.perceivedControl s.y j) u := by
    intro u
    rw [hγ_eq]
    have h1 : p.σA * p.α i + p.σS * (p.perceivedControl s.y j * Real.exp (-p.r * u) - p.μS) ≤
        p.σA * p.α j + p.σS * (p.perceivedControl s.y j * Real.exp (-p.r * u) - p.μS) := by
      nlinarith [p.hσA]
    have h2 : 0 ≤ p.σC * (p.perceivedControl s.y j * Real.exp (-p.r * u) + p.μC) :=
      mul_nonneg p.hσC (by
        have := mul_nonneg (p.perceivedControl_nonneg s.hy_nonneg j) (Real.exp_nonneg (-p.r * u))
        linarith [p.hμC])
    rw [rateFactor_def, rateFactor_def]
    exact mul_le_mul_of_nonneg_right h1 h2
  have hφ : p.freePhase s.y i t ≤ p.freePhase s.y j t := by
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      ((p.contDiff_freePhase s.y j).continuous.sub
        (p.contDiff_freePhase s.y i).continuous).continuousOn
      (fun u hu ↦ ((p.hasDerivAt_freePhase s.y j u).sub
        (p.hasDerivAt_freePhase s.y i u)).hasDerivWithinAt.mono interior_subset)
      (fun u _ ↦ sub_nonneg.mpr (hrate u))
    have hle := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    dsimp only [Pi.sub_apply] at hle
    rw [freePhase_zero, freePhase_zero] at hle
    linarith
  have hartanh : Real.artanh (s.x i) ≤ Real.artanh (s.x j) :=
    Real.artanh_le_artanh (s.hx_gt i) (s.hx_lt j) hx_le
  linarith

lemma perceivedControl_eq_of_y_eq_zero {n : ℕ} (p : TPBParams n) (y : Fin n → ℝ) {i j : Fin n}
    (hyi : y i = 0) (hyj : y j = 0) :
    p.perceivedControl y i = p.perceivedControl y j := by
  rw [perceivedControl_def, perceivedControl_def]
  split_ifs with hn
  · rfl
  · congr 1
    have hsum_i : ∑ l ∈ Finset.univ.erase i, y l + y i = ∑ l : Fin n, y l :=
      Finset.sum_erase_add Finset.univ y (Finset.mem_univ i)
    have hsum_j : ∑ l ∈ Finset.univ.erase j, y l + y j = ∑ l : Fin n, y l :=
      Finset.sum_erase_add Finset.univ y (Finset.mem_univ j)
    linarith

/-- **Proposition 3** (`smallestAlpha`): suppose $x(0) = y(0) = 0$ for all individuals. If the
individual $i$ with the smallest $\alpha_i$ acts at time $t$, then every individual $j$ must also
act at some time $t' \le t$. -/
theorem smallestAlpha_implies_all_act {n : ℕ} (p : TPBParams n) (s₀ : TPBState n)
    (hx₀ : ∀ l : Fin n, s₀.x l = 0) (hy₀ : ∀ l : Fin n, s₀.y l = 0)
    {i : Fin n} (hi_min : ∀ j : Fin n, p.α i ≤ p.α j) {t : ℝ} (ht : p.ActsAtTime s₀ i t) :
    ∀ j : Fin n, ∃ t' : ℝ, t' ≤ t ∧ p.ActsAtTime s₀ j t' := by
  classical
  intro j
  obtain ⟨k_act, rfl, hact_i⟩ := ht
  have hex_i : ∃ m : ℕ, p.ActsAtStep s₀ i m := ⟨k_act, hact_i⟩
  let m₀ := Nat.find hex_i
  have hm₀_act : p.ActsAtStep s₀ i m₀ := Nat.find_spec hex_i
  have hm₀_le : m₀ ≤ k_act := Nat.find_min' hex_i hact_i
  by_contra hnone
  push Not at hnone
  have hno_j : ∀ m ≤ m₀, ¬ p.ActsAtStep s₀ j m := fun m hm hact_j ↦
    hnone (p.eventStep s₀ (m + 1)).1
      ((p.eventStep_time_strictMono s₀).monotone (Nat.succ_le_succ (le_trans hm hm₀_le)))
      ⟨m, rfl, hact_j⟩
  have hinv : ∀ m ≤ m₀,
      (p.eventStep s₀ m).2.x i ≤ (p.eventStep s₀ m).2.x j ∧
      (p.eventStep s₀ m).2.y i = 0 ∧ (p.eventStep s₀ m).2.y j = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [eventStep_zero, hx₀, hy₀, not_le.mpr p.hτ_pos]
    | succ m ih =>
      intro hm1
      obtain ⟨ihx, ihyi, ihyj⟩ := ih (Nat.le_of_succ_le hm1)
      have hm_lt : m < m₀ := Nat.lt_of_succ_le hm1
      have hno_im : ¬ p.ActsAtStep s₀ i m := Nat.find_min hex_i hm_lt
      have hno_jm : ¬ p.ActsAtStep s₀ j m := hno_j m (le_of_lt hm_lt)
      have hδ_pos : 0 < p.nextStepDelta (p.eventStep s₀ m).2 :=
        p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ m)
      have hγ_eq : p.perceivedControl (p.eventStep s₀ m).2.y i =
          p.perceivedControl (p.eventStep s₀ m).2.y j :=
        p.perceivedControl_eq_of_y_eq_zero _ ihyi ihyj
      have hflow_le := p.freeFlowX_le_of_eq_perceivedControl (p.eventStep s₀ m).2
        (hi_min j) ihx hγ_eq (le_of_lt hδ_pos)
      rw [p.eventStep_succ s₀ m]
      rw [ActsAtStep_iff] at hno_im hno_jm
      simp [hno_im, hno_jm, freeFlowY_def, ihyi, ihyj, hflow_le]
  obtain ⟨hx_m₀, hyi_m₀, hyj_m₀⟩ := hinv m₀ le_rfl
  have hδ_pos : 0 < p.nextStepDelta (p.eventStep s₀ m₀).2 :=
    p.nextStepDelta_pos (p.eventStep_state_lt_τ s₀ m₀)
  have hγ_eq : p.perceivedControl (p.eventStep s₀ m₀).2.y i =
      p.perceivedControl (p.eventStep s₀ m₀).2.y j :=
    p.perceivedControl_eq_of_y_eq_zero _ hyi_m₀ hyj_m₀
  have hflow_le := p.freeFlowX_le_of_eq_perceivedControl (p.eventStep s₀ m₀).2
    (hi_min j) hx_m₀ hγ_eq (le_of_lt hδ_pos)
  exact hno_j m₀ le_rfl (le_trans hm₀_act hflow_le)

end TPBParams

/-- Non-vacuity witness showing the Section 2 preliminary hypotheses are jointly satisfiable. -/
theorem preliminary_hypotheses_nonempty :
    ∃ (p : TPBParams 2) (s₀ : TPBState 2),
      0 < p.r ∧ 0 < p.σA ∧ 0 < p.σS ∧ 0 < p.σC ∧ 0 < p.μS ∧ p.μS < 1 ∧ 0 < p.μC ∧
      p.α 0 < p.α 1 ∧ 0 < p.σA * p.α 0 - p.σS * p.μS ∧
      (∀ l : Fin 2, s₀.x l = 0) ∧ (∀ l : Fin 2, s₀.y l = 0) := by
  refine ⟨{
    r := 1, hr := by norm_num, τ := 1 / 2, hτ_pos := by norm_num, hτ_lt_one := by norm_num,
    α := ![1 / 2, 3 / 4],
    hα_gt := fun i ↦ by fin_cases i <;> norm_num,
    hα_lt := fun i ↦ by fin_cases i <;> norm_num,
    σA := 2, hσA := by norm_num, σS := 1, hσS := by norm_num, σC := 1, hσC := by norm_num,
    μS := 1 / 2, hμS_nonneg := by norm_num, hμS_le_one := by norm_num,
    μC := 1 / 2, hμC := by norm_num
  }, {
    x := ![0, 0],
    hx_gt := fun i ↦ by fin_cases i <;> norm_num,
    hx_lt := fun i ↦ by fin_cases i <;> norm_num,
    y := ![0, 0],
    hy_nonneg := fun i ↦ by fin_cases i <;> norm_num,
    hy_le_one := fun i ↦ by fin_cases i <;> norm_num
  }, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    fun l ↦ by fin_cases l <;> norm_num, fun l ↦ by fin_cases l <;> norm_num⟩

end Papers.arxiv_2601_11804
