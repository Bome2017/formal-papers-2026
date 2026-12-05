module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2609_06881.ConcentrationAndExcursion
public import Papers.arxiv_2609_06881.SystemSpace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Episode LASED Automaton, Estimator Updates, and Exploration Guarantees

Formalizes the single-episode state machine of the Learning Adaptive Shortest Expected Delay
($\mathrm{LASED}$) algorithm on `(SystemSample, systemMeasure lam μ₁ μ₂)`, the pre-episode
estimator summary and clipped empirical service-rate ratio updates, the FCFS service-duration
telescoping identity equating summed customer service durations to server busy time, and the
exploitation-only and forced-exploration episode decompositions from `arXiv:2609.06881v1`,
verified under standard Lean axioms.

## Main declarations

`queueCoord`, `serverRate`, `serviceMark`, `routeArrival`, `applyMarkWithDecision`, `exploitStep`,
`exploitChain`, `LasedSummary`, `initLasedSummary`, `updateLasedSummary`, `EpisodePhase`,
`initEpisodePhase`, `phaseDecision`, `ServerEpAcc`, `initServerEpAcc`, `stepServerEpAcc`,
`nextActivePhase`, `SingleEpPhase`, `SingleEpState`, `initSingleEpState`, `singleEpisodeStep`,
`singleEpisodeRun`, `singleEpisodeEndEpoch`, `episodeDepartures`, `episodeBusyTime`,
`episodeServiceDuration`, `sum_episodeServiceDuration_eq_episodeBusyTime`,
`measurable_singleEpisodeRun_discrete`, `measurable_episodeDepartures_uncurry`,
`singleEpisodeRun_from_exploit`, `singleEpisodeRun_of_exploitOnly`,
`singleEpisodeEndEpoch_of_exploitOnly`, `singleEpisodeRun_after_firstArrival_of_exploitOnly`,
`forcedExplEndEpoch`, `singleEpisodeRun_of_forcedExploration`, `forcedExploration_departures_ge`,
`queueCoord_le_episodeDepartures`.

## Source correspondence

* `\label{alg:LASED}`, `\label{eq:dep_geq_alpha}` (`RegretBound.tex`):
  `LasedSummary`, `initLasedSummary`, `updateLasedSummary`, `EpisodePhase`, `initEpisodePhase`,
  `phaseDecision`, `singleEpisodeRun`, `singleEpisodeEndEpoch`, `episodeDepartures`,
  `episodeBusyTime`, `episodeServiceDuration`, `sum_episodeServiceDuration_eq_episodeBusyTime`,
  `singleEpisodeRun_of_exploitOnly`, `singleEpisodeRun_of_forcedExploration`,
  `forcedExploration_departures_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Server coordinates, single-step routing, and pure exploitation chain -/

/-- Discrete measurable space on `Server`. -/
instance instMeasurableSpaceServer : MeasurableSpace Server := ⊤

/-- Queue length at server $i \in \{1, 2\}$ for queue-length vector $q = (q_1, q_2)$. -/
@[expose] def queueCoord (i : Server) (q : ℕ × ℕ) : ℕ :=
  match i with | .one => q.1 | .two => q.2
lemma queueCoord_def : queueCoord = fun i q ↦ match i with | .one => q.1 | .two => q.2 := by rfl
@[simp, grind =] lemma queueCoord_one (q : ℕ × ℕ) : queueCoord .one q = q.1 := by rfl
@[simp, grind =] lemma queueCoord_two (q : ℕ × ℕ) : queueCoord .two q = q.2 := by rfl

/-- Service rate $\mu_i$ of server $i \in \{1, 2\}$. -/
@[expose] def serverRate (μ₁ μ₂ : ℝ) (i : Server) : ℝ :=
  match i with | .one => μ₁ | .two => μ₂
lemma serverRate_def (μ₁ μ₂ : ℝ) :
    serverRate μ₁ μ₂ = fun i ↦ match i with | .one => μ₁ | .two => μ₂ := by rfl
@[simp, grind =] lemma serverRate_one (μ₁ μ₂ : ℝ) : serverRate μ₁ μ₂ .one = μ₁ := by rfl
@[simp, grind =] lemma serverRate_two (μ₁ μ₂ : ℝ) : serverRate μ₁ μ₂ .two = μ₂ := by rfl

/-- Uniformization service mark associated with server $i \in \{1, 2\}$. -/
@[expose] def serviceMark (i : Server) : EventMark :=
  match i with | .one => .serviceOne | .two => .serviceTwo
lemma serviceMark_def :
    serviceMark = fun i ↦ match i with | .one => .serviceOne | .two => .serviceTwo := by rfl
@[simp, grind =] lemma serviceMark_one : serviceMark .one = .serviceOne := by rfl
@[simp, grind =] lemma serviceMark_two : serviceMark .two = .serviceTwo := by rfl

/-- Queue-length vector obtained by routing an arriving customer to server `d`. -/
@[expose] def routeArrival (d : Server) (q : ℕ × ℕ) : ℕ × ℕ :=
  match d with | .one => (q.1 + 1, q.2) | .two => (q.1, q.2 + 1)
@[simp, grind =] lemma routeArrival_one (q : ℕ × ℕ) :
    routeArrival .one q = (q.1 + 1, q.2) := by rfl
@[simp, grind =] lemma routeArrival_two (q : ℕ × ℕ) :
    routeArrival .two q = (q.1, q.2 + 1) := by rfl
lemma routeArrival_ne_zero (d : Server) (q : ℕ × ℕ) : routeArrival d q ≠ (0, 0) := by
  cases d <;> simp

/-- Queue-length transition at a uniformization mark when arrivals route to server `d`. -/
@[expose] def applyMarkWithDecision (d : Server) (q : ℕ × ℕ) (m : EventMark) : ℕ × ℕ :=
  match m with
  | .arrival => routeArrival d q
  | .serviceOne => (q.1 - 1, q.2)
  | .serviceTwo => (q.1, q.2 - 1)
@[simp, grind =] lemma applyMarkWithDecision_arrival (d : Server) (q : ℕ × ℕ) :
    applyMarkWithDecision d q .arrival = routeArrival d q := by rfl
@[simp, grind =] lemma applyMarkWithDecision_serviceOne (d : Server) (q : ℕ × ℕ) :
    applyMarkWithDecision d q .serviceOne = (q.1 - 1, q.2) := by rfl
@[simp, grind =] lemma applyMarkWithDecision_serviceTwo (d : Server) (q : ℕ × ℕ) :
    applyMarkWithDecision d q .serviceTwo = (q.1, q.2 - 1) := by rfl

/-- One-epoch transition of the pure $\mathrm{SED}(r)$ queue under mark `m`. -/
@[expose] noncomputable def exploitStep (r : ℝ) (q : ℕ × ℕ) (m : EventMark) : ℕ × ℕ :=
  applyMarkWithDecision (sedDecision r q) q m
@[simp, grind =] lemma exploitStep_apply (r : ℝ) (q : ℕ × ℕ) (m : EventMark) :
    exploitStep r q m = applyMarkWithDecision (sedDecision r q) q m := by rfl

/-- Discrete-epoch trajectory of the pure $\mathrm{SED}(r)$ policy from initial state `q₀`. -/
noncomputable def exploitChain (r : ℝ) (q₀ : ℕ × ℕ) : ℕ → SystemSample → ℕ × ℕ
  | 0, _ => q₀
  | n + 1, ω => exploitStep r (exploitChain r q₀ n ω) (epochMark n ω)
@[simp, grind =] lemma exploitChain_zero (r : ℝ) (q₀ : ℕ × ℕ) (ω : SystemSample) :
    exploitChain r q₀ 0 ω = q₀ := by rfl
@[simp, grind =] lemma exploitChain_succ (r : ℝ) (q₀ : ℕ × ℕ) (n : ℕ) (ω : SystemSample) :
    exploitChain r q₀ (n + 1) ω = exploitStep r (exploitChain r q₀ n ω) (epochMark n ω) := by rfl
lemma exploitChain_add (r : ℝ) (q₀ : ℕ × ℕ) (k n : ℕ) (ω : SystemSample) :
    exploitChain r q₀ (k + n) ω = exploitChain r (exploitChain r q₀ k ω) n (shiftSample k ω) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, exploitChain_succ, ih, exploitChain_succ, epochMark_shiftSample]

private lemma measurable_of_countable_fst {D X Y : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] [MeasurableSpace X] [MeasurableSpace Y] {f : D × X → Y}
    (hf : ∀ d : D, Measurable fun x ↦ f (d, x)) : Measurable f := fun S hS ↦ by
  rw [show f ⁻¹' S = ⋃ d : D, ({d} : Set D) ×ˢ ((fun x ↦ f (d, x)) ⁻¹' S) by ext ⟨d, x⟩; simp]
  exact MeasurableSet.iUnion fun d ↦ (measurableSet_singleton d).prod (hf d hS)

lemma adapted_exploitChain (r : ℝ) (q₀ : ℕ × ℕ) : Adapted epochFiltration (exploitChain r q₀) := by
  intro n; induction n with
  | zero => exact (show exploitChain r q₀ 0 = fun _ ↦ q₀ from funext (exploitChain_zero r q₀)) ▸
      measurable_const
  | succ n ih =>
    rw [show exploitChain r q₀ (n + 1) = (fun p : (ℕ × ℕ) × EventMark ↦ exploitStep r p.1 p.2) ∘
        fun ω ↦ (exploitChain r q₀ n ω, epochMark n ω) from funext (exploitChain_succ r q₀ n)]
    exact (measurable_of_countable _).comp ((ih.mono (epochFiltration.mono (Nat.le_succ n))
      le_rfl).prodMk (measurable_epochMark_epochFiltration n))

lemma isStoppingTime_hittingAfter_exploitChain (r : ℝ) (q₀ : ℕ × ℕ) (A : Set (ℕ × ℕ)) :
    IsStoppingTime epochFiltration (hittingAfter (exploitChain r q₀) A 0) :=
  (adapted_exploitChain r q₀).isStoppingTime_hittingAfter MeasurableSet.of_discrete

/-! ### 2. Pre-episode summary state, estimator updates, and episode phases -/

/-- Pre-episode estimator summary $(N_1, N_2, S_1, S_2, \hat{\mu}_1, \hat{\mu}_2, \hat{r},
\bar{r})$ maintained across episodes by $\mathrm{LASED}$. -/
structure LasedSummary where
  /-- Cumulative departures observed at server 1 prior to the episode. -/ N₁ : ℕ
  /-- Cumulative departures observed at server 2 prior to the episode. -/ N₂ : ℕ
  /-- Cumulative service durations observed at server 1 prior to the episode. -/ S₁ : ℝ
  /-- Cumulative service durations observed at server 2 prior to the episode. -/ S₂ : ℝ
  /-- Empirical service-rate estimator at server 1. -/ μHat₁ : ℝ
  /-- Empirical service-rate estimator at server 2. -/ μHat₂ : ℝ
  /-- Unclipped empirical service-rate ratio estimator $\hat{r} = \hat{\mu}_2 / \hat{\mu}_1$. -/
  rHat : ℝ
  /-- Clipped service-rate ratio estimator $\bar{r}$ used for $\mathrm{SED}(\bar{r})$ routing. -/
  rBar : ℝ

/-- Product Borel measurable structure on `LasedSummary`. -/
instance instMeasurableSpaceLasedSummary : MeasurableSpace LasedSummary :=
  MeasurableSpace.comap (fun st : LasedSummary ↦
    ((st.N₁, st.N₂), st.S₁, st.S₂, st.μHat₁, st.μHat₂, st.rHat, st.rBar)) inferInstance

lemma measurable_into_lasedSummary_iff {α : Type*} [MeasurableSpace α] {f : α → LasedSummary} :
    Measurable f ↔
      Measurable (fun x ↦ (f x).N₁) ∧ Measurable (fun x ↦ (f x).N₂) ∧
      Measurable (fun x ↦ (f x).S₁) ∧ Measurable (fun x ↦ (f x).S₂) ∧
      Measurable (fun x ↦ (f x).μHat₁) ∧ Measurable (fun x ↦ (f x).μHat₂) ∧
      Measurable (fun x ↦ (f x).rHat) ∧ Measurable (fun x ↦ (f x).rBar) := by
  change Measurable[_, MeasurableSpace.comap (fun st : LasedSummary ↦
    ((st.N₁, st.N₂), st.S₁, st.S₂, st.μHat₁, st.μHat₂, st.rHat, st.rBar)) inferInstance] f ↔ _
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  refine ⟨fun hf ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
    (h1.prodMk h2).prodMk (h3.prodMk (h4.prodMk (h5.prodMk (h6.prodMk (h7.prodMk h8)))))⟩
  have ha := measurable_fst.comp hf; have hb := measurable_snd.comp hf
  have hb2 := measurable_snd.comp hb; have hb3 := measurable_snd.comp hb2
  have hb4 := measurable_snd.comp hb3; have hb5 := measurable_snd.comp hb4
  exact ⟨measurable_fst.comp ha, measurable_snd.comp ha, measurable_fst.comp hb,
    measurable_fst.comp hb2, measurable_fst.comp hb3, measurable_fst.comp hb4,
    measurable_fst.comp hb5, measurable_snd.comp hb5⟩

lemma measurable_lasedSummary_N₁ : Measurable LasedSummary.N₁ :=
  (measurable_into_lasedSummary_iff.mp measurable_id).1
lemma measurable_lasedSummary_N₂ : Measurable LasedSummary.N₂ :=
  (measurable_into_lasedSummary_iff.mp measurable_id).2.1
lemma measurable_lasedSummary_S₁ : Measurable LasedSummary.S₁ :=
  (measurable_into_lasedSummary_iff.mp measurable_id).2.2.1
lemma measurable_lasedSummary_S₂ : Measurable LasedSummary.S₂ :=
  (measurable_into_lasedSummary_iff.mp measurable_id).2.2.2.1
lemma measurable_lasedSummary_μHat₁ : Measurable LasedSummary.μHat₁ :=
  (measurable_into_lasedSummary_iff.mp measurable_id).2.2.2.2.1
lemma measurable_lasedSummary_μHat₂ : Measurable LasedSummary.μHat₂ :=
  (measurable_into_lasedSummary_iff.mp measurable_id).2.2.2.2.2.1
lemma measurable_lasedSummary_rHat : Measurable LasedSummary.rHat :=
  (measurable_into_lasedSummary_iff.mp measurable_id).2.2.2.2.2.2.1
lemma measurable_lasedSummary_rBar : Measurable LasedSummary.rBar :=
  (measurable_into_lasedSummary_iff.mp measurable_id).2.2.2.2.2.2.2

/-- Episode-1 initialization of $\mathrm{LASED}$ estimators: $N_i^{(1)} = 0$, $S_i^{(1)} = 0$,
$\hat{\mu}_i^{(1)} = 1$, $\hat{r}_1 = 1$, and $\bar{r}_1 = (r_{\max} - r_{\min}) / 2$. -/
@[expose] noncomputable def initLasedSummary (μMin μMax : ℝ) : LasedSummary :=
  { N₁ := 0, N₂ := 0, S₁ := 0, S₂ := 0, μHat₁ := 1, μHat₂ := 1, rHat := 1,
    rBar := (rMaxParam μMin μMax - rMinParam μMin μMax) / 2 }
lemma initLasedSummary_def (μMin μMax : ℝ) : initLasedSummary μMin μMax =
    { N₁ := 0, N₂ := 0, S₁ := 0, S₂ := 0, μHat₁ := 1, μHat₂ := 1, rHat := 1,
      rBar := (rMaxParam μMin μMax - rMinParam μMin μMax) / 2 } := by rfl
@[simp, grind =] lemma initLasedSummary_N₁ (μMin μMax : ℝ) :
    (initLasedSummary μMin μMax).N₁ = 0 := by rfl
@[simp, grind =] lemma initLasedSummary_N₂ (μMin μMax : ℝ) :
    (initLasedSummary μMin μMax).N₂ = 0 := by rfl
@[simp, grind =] lemma initLasedSummary_S₁ (μMin μMax : ℝ) :
    (initLasedSummary μMin μMax).S₁ = 0 := by rfl
@[simp, grind =] lemma initLasedSummary_S₂ (μMin μMax : ℝ) :
    (initLasedSummary μMin μMax).S₂ = 0 := by rfl
@[simp, grind =] lemma initLasedSummary_μHat₁ (μMin μMax : ℝ) :
    (initLasedSummary μMin μMax).μHat₁ = 1 := by rfl
@[simp, grind =] lemma initLasedSummary_μHat₂ (μMin μMax : ℝ) :
    (initLasedSummary μMin μMax).μHat₂ = 1 := by rfl
@[simp, grind =] lemma initLasedSummary_rHat (μMin μMax : ℝ) :
    (initLasedSummary μMin μMax).rHat = 1 := by rfl
@[simp, grind =] lemma initLasedSummary_rBar (μMin μMax : ℝ) :
    (initLasedSummary μMin μMax).rBar = (rMaxParam μMin μMax - rMinParam μMin μMax) / 2 := by rfl

lemma rMinParam_lt_rMaxParam {μMin μMax : ℝ} (hMin : 0 < μMin) (hMinMax : μMin < μMax) :
    rMinParam μMin μMax < rMaxParam μMin μMax := by
  rw [rMinParam_apply, rMaxParam_apply, div_lt_div_iff₀ (hMin.trans hMinMax) hMin]; nlinarith

lemma initLasedSummary_rBar_pos {μMin μMax : ℝ} (hMin : 0 < μMin) (hMinMax : μMin < μMax) :
    0 < (initLasedSummary μMin μMax).rBar := by
  rw [initLasedSummary_rBar]; linarith [rMinParam_lt_rMaxParam hMin hMinMax]

/-- End-of-episode $\mathrm{LASED}$ estimator update from episode departures $(Z_1, Z_2)$ and
summed customer service durations $(\sum_j Y_{1, j}, \sum_j Y_{2, j})$. -/
@[expose] noncomputable def updateLasedSummary (μMin μMax : ℝ) (st : LasedSummary)
    (Z₁ Z₂ : ℕ) (sumY₁ sumY₂ : ℝ) : LasedSummary :=
  let N₁' := st.N₁ + Z₁; let N₂' := st.N₂ + Z₂
  let S₁' := st.S₁ + sumY₁; let S₂' := st.S₂ + sumY₂
  let μHat₁' := (N₁' : ℝ) / S₁'; let μHat₂' := (N₂' : ℝ) / S₂'; let rHat' := μHat₂' / μHat₁'
  { N₁ := N₁', N₂ := N₂', S₁ := S₁', S₂ := S₂', μHat₁ := μHat₁', μHat₂ := μHat₂',
    rHat := rHat', rBar := min (rMaxParam μMin μMax) (max (rMinParam μMin μMax) rHat') }
lemma updateLasedSummary_def (μMin μMax : ℝ) (st : LasedSummary) (Z₁ Z₂ : ℕ) (sumY₁ sumY₂ : ℝ) :
    updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂ =
      { N₁ := st.N₁ + Z₁, N₂ := st.N₂ + Z₂, S₁ := st.S₁ + sumY₁, S₂ := st.S₂ + sumY₂,
        μHat₁ := ((st.N₁ + Z₁ : ℕ) : ℝ) / (st.S₁ + sumY₁),
        μHat₂ := ((st.N₂ + Z₂ : ℕ) : ℝ) / (st.S₂ + sumY₂),
        rHat := (((st.N₂ + Z₂ : ℕ) : ℝ) / (st.S₂ + sumY₂)) /
          (((st.N₁ + Z₁ : ℕ) : ℝ) / (st.S₁ + sumY₁)),
        rBar := min (rMaxParam μMin μMax) (max (rMinParam μMin μMax)
          ((((st.N₂ + Z₂ : ℕ) : ℝ) / (st.S₂ + sumY₂)) /
            (((st.N₁ + Z₁ : ℕ) : ℝ) / (st.S₁ + sumY₁)))) } := by rfl
@[simp, grind =] lemma updateLasedSummary_N₁ (μMin μMax : ℝ) (st : LasedSummary) (Z₁ Z₂ : ℕ)
    (sumY₁ sumY₂ : ℝ) :
    (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).N₁ = st.N₁ + Z₁ := by rfl
@[simp, grind =] lemma updateLasedSummary_N₂ (μMin μMax : ℝ) (st : LasedSummary) (Z₁ Z₂ : ℕ)
    (sumY₁ sumY₂ : ℝ) :
    (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).N₂ = st.N₂ + Z₂ := by rfl
@[simp, grind =] lemma updateLasedSummary_S₁ (μMin μMax : ℝ) (st : LasedSummary) (Z₁ Z₂ : ℕ)
    (sumY₁ sumY₂ : ℝ) :
    (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).S₁ = st.S₁ + sumY₁ := by rfl
@[simp, grind =] lemma updateLasedSummary_S₂ (μMin μMax : ℝ) (st : LasedSummary) (Z₁ Z₂ : ℕ)
    (sumY₁ sumY₂ : ℝ) :
    (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).S₂ = st.S₂ + sumY₂ := by rfl
@[simp, grind =] lemma updateLasedSummary_μHat₁ (μMin μMax : ℝ) (st : LasedSummary) (Z₁ Z₂ : ℕ)
    (sumY₁ sumY₂ : ℝ) :
    (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).μHat₁ =
      ((st.N₁ + Z₁ : ℕ) : ℝ) / (st.S₁ + sumY₁) := by rfl
@[simp, grind =] lemma updateLasedSummary_μHat₂ (μMin μMax : ℝ) (st : LasedSummary) (Z₁ Z₂ : ℕ)
    (sumY₁ sumY₂ : ℝ) :
    (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).μHat₂ =
      ((st.N₂ + Z₂ : ℕ) : ℝ) / (st.S₂ + sumY₂) := by rfl
@[simp, grind =] lemma updateLasedSummary_rHat (μMin μMax : ℝ) (st : LasedSummary) (Z₁ Z₂ : ℕ)
    (sumY₁ sumY₂ : ℝ) :
    (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).rHat =
      (((st.N₂ + Z₂ : ℕ) : ℝ) / (st.S₂ + sumY₂)) /
        (((st.N₁ + Z₁ : ℕ) : ℝ) / (st.S₁ + sumY₁)) := by rfl
@[simp, grind =] lemma updateLasedSummary_rBar (μMin μMax : ℝ) (st : LasedSummary) (Z₁ Z₂ : ℕ)
    (sumY₁ sumY₂ : ℝ) :
    (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).rBar =
      min (rMaxParam μMin μMax) (max (rMinParam μMin μMax)
        (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).rHat) := by rfl

lemma updateLasedSummary_rBar_mem_Icc {μMin μMax : ℝ} (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) (st : LasedSummary) (Z₁ Z₂ : ℕ) (sumY₁ sumY₂ : ℝ) :
    (updateLasedSummary μMin μMax st Z₁ Z₂ sumY₁ sumY₂).rBar ∈
      Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) := by
  rw [updateLasedSummary_rBar]
  exact ⟨le_min (rMinParam_lt_rMaxParam hMin hMinMax).le (le_max_left _ _), min_le_left _ _⟩

/-- Control phase within an active episode of $\mathrm{LASED}$. -/
inductive EpisodePhase : Type
  | forcedOne (rem₁ rem₂ : ℕ) | forcedTwo (rem₂ : ℕ) | waitFirstArrival | exploit
  deriving DecidableEq, Repr

/-- Countability of `EpisodePhase`. -/
instance instCountableEpisodePhase : Countable EpisodePhase :=
  Function.Injective.countable (f := fun p : EpisodePhase ↦ match p with
    | .forcedOne r1 r2 => ((0 : Fin 4), r1, r2) | .forcedTwo r2 => ((1 : Fin 4), r2, 0)
    | .waitFirstArrival => ((2 : Fin 4), 0, 0) | .exploit => ((3 : Fin 4), 0, 0))
    fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl

/-- Discrete measurable space on `EpisodePhase`. -/
instance instMeasurableSpaceEpisodePhase : MeasurableSpace EpisodePhase := ⊤

/-- Initial phase of an episode given pre-episode summary `st` and exploration threshold
`α_ep`. -/
@[expose] def initEpisodePhase (st : LasedSummary) (α_ep : ℕ) : EpisodePhase :=
  if min st.N₁ st.N₂ < α_ep then .forcedOne (max (α_ep - st.N₁) 1) (max (α_ep - st.N₂) 1)
  else .waitFirstArrival
lemma initEpisodePhase_def (st : LasedSummary) (α_ep : ℕ) : initEpisodePhase st α_ep =
    if min st.N₁ st.N₂ < α_ep then .forcedOne (max (α_ep - st.N₁) 1) (max (α_ep - st.N₂) 1)
    else .waitFirstArrival := by rfl
lemma initEpisodePhase_of_lt {st : LasedSummary} {α_ep : ℕ} (h : min st.N₁ st.N₂ < α_ep) :
    initEpisodePhase st α_ep = .forcedOne (max (α_ep - st.N₁) 1) (max (α_ep - st.N₂) 1) := by
  rw [initEpisodePhase_def]; split_ifs; rfl
lemma initEpisodePhase_of_le {st : LasedSummary} {α_ep : ℕ} (h : α_ep ≤ min st.N₁ st.N₂) :
    initEpisodePhase st α_ep = .waitFirstArrival := by
  rw [initEpisodePhase_def]; split_ifs with hc; · omega
  · rfl

/-- Routing decision prescribed by `EpisodePhase` at queue state `q` under parameter `rBar`. -/
@[expose] noncomputable def phaseDecision (rBar : ℝ) (ph : EpisodePhase) (q : ℕ × ℕ) : Server :=
  match ph with
  | .forcedOne _ _ => .one
  | .forcedTwo _ => .two
  | .waitFirstArrival => sedDecision rBar q
  | .exploit => sedDecision rBar q
@[simp, grind =] lemma phaseDecision_forcedOne (rBar : ℝ) (r₁ r₂ : ℕ) (q : ℕ × ℕ) :
    phaseDecision rBar (.forcedOne r₁ r₂) q = .one := by rfl
@[simp, grind =] lemma phaseDecision_forcedTwo (rBar : ℝ) (r₂ : ℕ) (q : ℕ × ℕ) :
    phaseDecision rBar (.forcedTwo r₂) q = .two := by rfl
@[simp, grind =] lemma phaseDecision_waitFirstArrival (rBar : ℝ) (q : ℕ × ℕ) :
    phaseDecision rBar .waitFirstArrival q = sedDecision rBar q := by rfl
@[simp, grind =] lemma phaseDecision_exploit (rBar : ℝ) (q : ℕ × ℕ) :
    phaseDecision rBar .exploit q = sedDecision rBar q := by rfl

/-! ### 3. Single-episode automaton and FCFS service-duration telescoping -/

/-- Per-server accumulators within an active episode: departures `Z`, busy time `busy`, elapsed
head-of-line service `headService`, and summed completed durations `sumCompleted`. -/
structure ServerEpAcc where
  /-- Departures observed within the current episode. -/ Z : ℕ
  /-- Busy time accumulated within the current episode. -/ busy : ℝ
  /-- Elapsed service duration of the head-of-line customer ($0$ when idle). -/ headService : ℝ
  /-- Sum of completed customer service durations within the current episode. -/ sumCompleted : ℝ

/-- Zero-initialized per-server episode accumulator at the start of an episode. -/
@[expose] def initServerEpAcc : ServerEpAcc :=
  { Z := 0, busy := 0, headService := 0, sumCompleted := 0 }
@[simp, grind =] lemma initServerEpAcc_Z : initServerEpAcc.Z = 0 := by rfl
@[simp, grind =] lemma initServerEpAcc_busy : initServerEpAcc.busy = 0 := by rfl
@[simp, grind =] lemma initServerEpAcc_headService : initServerEpAcc.headService = 0 := by rfl
@[simp, grind =] lemma initServerEpAcc_sumCompleted : initServerEpAcc.sumCompleted = 0 := by rfl

/-- One-epoch update of `ServerEpAcc` given pre-epoch queue length `qi`, service-mark indicator
`isServ`, and inter-epoch duration `Δ`. -/
@[expose] def stepServerEpAcc (qi : ℕ) (isServ : Bool) (Δ : ℝ) (a : ServerEpAcc) : ServerEpAcc :=
  if 0 < qi then
    if isServ then
      { Z := a.Z + 1, busy := a.busy + Δ, headService := 0,
        sumCompleted := a.sumCompleted + (a.headService + Δ) }
    else
      { Z := a.Z, busy := a.busy + Δ, headService := a.headService + Δ,
        sumCompleted := a.sumCompleted }
  else { Z := a.Z, busy := a.busy, headService := 0, sumCompleted := a.sumCompleted }

lemma stepServerEpAcc_Z (qi : ℕ) (isServ : Bool) (Δ : ℝ) (a : ServerEpAcc) :
    (stepServerEpAcc qi isServ Δ a).Z = if 0 < qi ∧ isServ = true then a.Z + 1 else a.Z := by
  dsimp only [stepServerEpAcc]; by_cases h1 : 0 < qi <;> by_cases h2 : isServ = true <;>
    simp [h1, h2]

lemma stepServerEpAcc_busy (qi : ℕ) (isServ : Bool) (Δ : ℝ) (a : ServerEpAcc) :
    (stepServerEpAcc qi isServ Δ a).busy = if 0 < qi then a.busy + Δ else a.busy := by
  dsimp only [stepServerEpAcc]; by_cases h1 : 0 < qi <;> by_cases h2 : isServ = true <;>
    simp [h1, h2]

lemma stepServerEpAcc_headService (qi : ℕ) (isServ : Bool) (Δ : ℝ) (a : ServerEpAcc) :
    (stepServerEpAcc qi isServ Δ a).headService =
      if 0 < qi then (if isServ = true then 0 else a.headService + Δ) else 0 := by
  dsimp only [stepServerEpAcc]; by_cases h1 : 0 < qi <;> by_cases h2 : isServ = true <;>
    simp [h1, h2]

lemma stepServerEpAcc_sumCompleted (qi : ℕ) (isServ : Bool) (Δ : ℝ) (a : ServerEpAcc) :
    (stepServerEpAcc qi isServ Δ a).sumCompleted =
      if 0 < qi ∧ isServ = true then a.sumCompleted + (a.headService + Δ) else a.sumCompleted := by
  dsimp only [stepServerEpAcc]; by_cases h1 : 0 < qi <;> by_cases h2 : isServ = true <;>
    simp [h1, h2]

/-- Phase transition of an active episode after applying `mark` from `(ph, q)` to `q'`, returning
`none` precisely when `exploit` empties the system (`q' = (0, 0)`). -/
@[expose] def nextActivePhase (ph : EpisodePhase) (q' : ℕ × ℕ) (mark : EventMark) :
    Option EpisodePhase :=
  match ph with
  | .forcedOne rem₁ rem₂ =>
    if mark = .arrival then
      if rem₁ ≤ 1 then some (.forcedTwo rem₂) else some (.forcedOne (rem₁ - 1) rem₂)
    else some (.forcedOne rem₁ rem₂)
  | .forcedTwo rem₂ =>
    if mark = .arrival then if rem₂ ≤ 1 then some .exploit else some (.forcedTwo (rem₂ - 1))
    else some (.forcedTwo rem₂)
  | .waitFirstArrival => if mark = .arrival then some .exploit else some .waitFirstArrival
  | .exploit => if q' = (0, 0) then none else some .exploit

@[simp, grind =] lemma nextActivePhase_forcedOne (rem₁ rem₂ : ℕ) (q' : ℕ × ℕ) (mark : EventMark) :
    nextActivePhase (.forcedOne rem₁ rem₂) q' mark =
      if mark = .arrival then
        if rem₁ ≤ 1 then some (.forcedTwo rem₂) else some (.forcedOne (rem₁ - 1) rem₂)
      else some (.forcedOne rem₁ rem₂) := by rfl
@[simp, grind =] lemma nextActivePhase_forcedTwo (rem₂ : ℕ) (q' : ℕ × ℕ) (mark : EventMark) :
    nextActivePhase (.forcedTwo rem₂) q' mark =
      if mark = .arrival then if rem₂ ≤ 1 then some .exploit else some (.forcedTwo (rem₂ - 1))
      else some (.forcedTwo rem₂) := by rfl
@[simp, grind =] lemma nextActivePhase_waitFirstArrival (q' : ℕ × ℕ) (mark : EventMark) :
    nextActivePhase .waitFirstArrival q' mark =
      if mark = .arrival then some .exploit else some .waitFirstArrival := by rfl
@[simp, grind =] lemma nextActivePhase_exploit (q' : ℕ × ℕ) (mark : EventMark) :
    nextActivePhase .exploit q' mark = if q' = (0, 0) then none else some .exploit := by rfl

/-- Phase of the single-episode automaton, adjoining an absorbing `done` state once the episode
finishes. -/
inductive SingleEpPhase : Type | active (ph : EpisodePhase) | done deriving DecidableEq, Repr

/-- Countability of `SingleEpPhase`. -/
instance instCountableSingleEpPhase : Countable SingleEpPhase :=
  Function.Injective.countable (f := fun s : SingleEpPhase ↦ match s with
    | .active ph => some ph | .done => none) fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl

/-- Discrete measurable space on `SingleEpPhase`. -/
instance instMeasurableSpaceSingleEpPhase : MeasurableSpace SingleEpPhase := ⊤

/-- Full single-episode state recording active/done phase, queue vector, per-server accumulators,
and completed FCFS customer service durations. -/
structure SingleEpState where
  /-- Current active phase or absorbing `done` marker. -/ phase : SingleEpPhase
  /-- Current queue-length vector $(q_1, q_2)$. -/ q : ℕ × ℕ
  /-- Per-server departure, busy-time, and head-of-line accumulators. -/ acc : Server → ServerEpAcc
  /-- Completed FCFS customer service durations $Y_{i, j}$ at server `i`. -/
  completedDurations : Server → List ℝ

/-- Initial single-episode state for pre-episode summary `st` and threshold `α_k`. -/
@[expose] def initSingleEpState (st : LasedSummary) (α_k : ℕ) : SingleEpState :=
  { phase := .active (initEpisodePhase st α_k), q := (0, 0),
    acc := fun _ ↦ initServerEpAcc, completedDurations := fun _ ↦ [] }
@[simp, grind =] lemma initSingleEpState_phase (st : LasedSummary) (α_k : ℕ) :
    (initSingleEpState st α_k).phase = .active (initEpisodePhase st α_k) := by rfl
@[simp, grind =] lemma initSingleEpState_q (st : LasedSummary) (α_k : ℕ) :
    (initSingleEpState st α_k).q = (0, 0) := by rfl
@[simp, grind =] lemma initSingleEpState_acc (st : LasedSummary) (α_k : ℕ) :
    (initSingleEpState st α_k).acc = fun _ ↦ initServerEpAcc := by rfl
@[simp, grind =] lemma initSingleEpState_completedDurations (st : LasedSummary) (α_k : ℕ) :
    (initSingleEpState st α_k).completedDurations = fun _ ↦ [] := by rfl

/-- One-epoch transition of `SingleEpState` (absorbing once `SingleEpPhase.done` is reached). -/
@[expose] noncomputable def singleEpisodeStep (rBar : ℝ) (s : SingleEpState) (Δ : ℝ≥0)
    (mark : EventMark) : SingleEpState :=
  match s.phase with
  | .done => s
  | .active ph =>
    let q' := applyMarkWithDecision (phaseDecision rBar ph s.q) s.q mark
    { phase := match nextActivePhase ph q' mark with | some ph' => .active ph' | none => .done
      q := q'
      acc := fun i ↦ stepServerEpAcc (queueCoord i s.q) (decide (mark = serviceMark i))
        (Δ : ℝ) (s.acc i)
      completedDurations := fun i ↦
        if 0 < queueCoord i s.q ∧ mark = serviceMark i then
          s.completedDurations i ++ [(s.acc i).headService + (Δ : ℝ)]
        else s.completedDurations i }

lemma singleEpisodeStep_of_done {rBar : ℝ} {s : SingleEpState} (h : s.phase = .done) (Δ : ℝ≥0)
    (mark : EventMark) : singleEpisodeStep rBar s Δ mark = s := by
  dsimp only [singleEpisodeStep]; rw [h]

lemma singleEpisodeStep_phase_of_active {rBar : ℝ} {s : SingleEpState} {ph : EpisodePhase}
    (h : s.phase = .active ph) (Δ : ℝ≥0) (mark : EventMark) :
    (singleEpisodeStep rBar s Δ mark).phase =
      match nextActivePhase ph (applyMarkWithDecision (phaseDecision rBar ph s.q) s.q mark) mark
      with
      | some ph' => .active ph'
      | none => .done := by
  dsimp only [singleEpisodeStep]; rw [h]

lemma singleEpisodeStep_q_of_active {rBar : ℝ} {s : SingleEpState} {ph : EpisodePhase}
    (h : s.phase = .active ph) (Δ : ℝ≥0) (mark : EventMark) :
    (singleEpisodeStep rBar s Δ mark).q =
      applyMarkWithDecision (phaseDecision rBar ph s.q) s.q mark := by
  dsimp only [singleEpisodeStep]; rw [h]

lemma singleEpisodeStep_acc_of_active {rBar : ℝ} {s : SingleEpState} {ph : EpisodePhase}
    (h : s.phase = .active ph) (Δ : ℝ≥0) (mark : EventMark) :
    (singleEpisodeStep rBar s Δ mark).acc =
      fun i ↦ stepServerEpAcc (queueCoord i s.q) (decide (mark = serviceMark i))
        (Δ : ℝ) (s.acc i) := by
  dsimp only [singleEpisodeStep]; rw [h]

/-- Single-episode epoch-by-epoch execution from pre-episode summary `st` and threshold `α_k`. -/
noncomputable def singleEpisodeRun (st : LasedSummary) (α_k : ℕ) :
    ℕ → SystemSample → SingleEpState
  | 0, _ => initSingleEpState st α_k
  | m + 1, ω => singleEpisodeStep st.rBar (singleEpisodeRun st α_k m ω)
      (epochDelta m ω) (epochMark m ω)
@[simp, grind =] lemma singleEpisodeRun_zero (st : LasedSummary) (α_k : ℕ) (ω : SystemSample) :
    singleEpisodeRun st α_k 0 ω = initSingleEpState st α_k := by rfl
@[simp, grind =] lemma singleEpisodeRun_succ (st : LasedSummary) (α_k m : ℕ) (ω : SystemSample) :
    singleEpisodeRun st α_k (m + 1) ω = singleEpisodeStep st.rBar (singleEpisodeRun st α_k m ω)
      (epochDelta m ω) (epochMark m ω) := by rfl

/-- Completion epoch of a single episode started from pre-episode summary `st` and threshold
`α_k`. -/
noncomputable def singleEpisodeEndEpoch (st : LasedSummary) (α_k : ℕ) : SystemSample → WithTop ℕ :=
  hittingAfter (fun m ω ↦ (singleEpisodeRun st α_k m ω).phase) {SingleEpPhase.done} 0
lemma singleEpisodeEndEpoch_def (st : LasedSummary) (α_k : ℕ) : singleEpisodeEndEpoch st α_k =
    hittingAfter (fun m ω ↦ (singleEpisodeRun st α_k m ω).phase) {SingleEpPhase.done} 0 := by rfl

/-- Departures $Z_i$ recorded at server `i` at the completion epoch of a single episode. -/
noncomputable def episodeDepartures (st : LasedSummary) (α_k : ℕ) (i : Server)
    (ω : SystemSample) : ℕ :=
  ((singleEpisodeRun st α_k ((singleEpisodeEndEpoch st α_k ω).untopD 0) ω).acc i).Z
lemma episodeDepartures_def (st : LasedSummary) (α_k : ℕ) (i : Server) (ω : SystemSample) :
    episodeDepartures st α_k i ω =
      ((singleEpisodeRun st α_k ((singleEpisodeEndEpoch st α_k ω).untopD 0) ω).acc i).Z := by rfl

/-- Busy time accumulated at server `i` at the completion epoch of a single episode. -/
noncomputable def episodeBusyTime (st : LasedSummary) (α_k : ℕ) (i : Server)
    (ω : SystemSample) : ℝ :=
  ((singleEpisodeRun st α_k ((singleEpisodeEndEpoch st α_k ω).untopD 0) ω).acc i).busy
lemma episodeBusyTime_def (st : LasedSummary) (α_k : ℕ) (i : Server) (ω : SystemSample) :
    episodeBusyTime st α_k i ω =
      ((singleEpisodeRun st α_k ((singleEpisodeEndEpoch st α_k ω).untopD 0) ω).acc i).busy := by
  rfl

/-- Duration $Y_{i, j}$ of the $(j + 1)$-th completed customer service at server `i` during a
single episode ($0$-indexed for $0 \le j < Z_i$, defaulting to $0$ out of range). -/
noncomputable def episodeServiceDuration (st : LasedSummary) (α_k : ℕ) (i : Server) (j : ℕ)
    (ω : SystemSample) : ℝ :=
  ((singleEpisodeRun st α_k
    ((singleEpisodeEndEpoch st α_k ω).untopD 0) ω).completedDurations i).getD j 0
lemma episodeServiceDuration_def (st : LasedSummary) (α_k : ℕ) (i : Server) (j : ℕ)
    (ω : SystemSample) :
    episodeServiceDuration st α_k i j ω =
      ((singleEpisodeRun st α_k
        ((singleEpisodeEndEpoch st α_k ω).untopD 0) ω).completedDurations i).getD j 0 := by rfl

private lemma stepServerEpAcc_invariants (d : Server) (q : ℕ × ℕ) (mark : EventMark) (Δ : ℝ)
    (i : Server) (a : ServerEpAcc) (L : List ℝ)
    (h0 : queueCoord i q = 0 → a.headService = 0) (ht : a.sumCompleted + a.headService = a.busy)
    (hl : L.length = a.Z) (hs : L.sum = a.sumCompleted) :
    let a' := stepServerEpAcc (queueCoord i q) (decide (mark = serviceMark i)) Δ a
    let L' := if 0 < queueCoord i q ∧ mark = serviceMark i then L ++ [a.headService + Δ] else L
    (queueCoord i (applyMarkWithDecision d q mark) = 0 → a'.headService = 0) ∧
    a'.sumCompleted + a'.headService = a'.busy ∧ L'.length = a'.Z ∧ L'.sum = a'.sumCompleted := by
  dsimp only [stepServerEpAcc]
  by_cases hp : 0 < queueCoord i q
  · by_cases hm : mark = serviceMark i
    · simp only [hp, hm, decide_true, ↓reduceIte, and_self, List.length_append,
        List.length_singleton, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      exact ⟨fun _ ↦ trivial, by linarith, by omega, by linarith⟩
    · simp only [hp, hm, decide_false, Bool.false_eq_true, ↓reduceIte, and_false]
      refine ⟨fun hq' ↦ ?_, by linarith, hl, hs⟩
      exfalso; cases i <;> cases mark <;> cases d <;>
        simp [applyMarkWithDecision, serviceMark, queueCoord] at hp hm hq' <;> omega
  · have hz : queueCoord i q = 0 := by omega
    simp only [hp, ↓reduceIte, false_and]
    exact ⟨fun _ ↦ trivial, by linarith [h0 hz], hl, hs⟩

/-- FCFS invariants along `singleEpisodeRun`: idle head-of-line reset, busy-time decomposition
into completed plus head-of-line service, completed-duration list length/sum identities, and
empty system upon reaching `SingleEpPhase.done`. -/
lemma singleEpisodeRun_fcfs_invariants (st : LasedSummary) (α_k m : ℕ) (ω : SystemSample) :
    let s := singleEpisodeRun st α_k m ω
    (∀ i : Server, (queueCoord i s.q = 0 → (s.acc i).headService = 0) ∧
      (s.acc i).sumCompleted + (s.acc i).headService = (s.acc i).busy ∧
      (s.completedDurations i).length = (s.acc i).Z ∧
      (s.completedDurations i).sum = (s.acc i).sumCompleted) ∧
    (s.phase = SingleEpPhase.done → s.q = (0, 0)) := by
  induction m with
  | zero => exact ⟨fun _ ↦ by simp [initSingleEpState, initServerEpAcc],
      fun hd ↦ by simp [initSingleEpState] at hd⟩
  | succ m ih =>
    rcases ih with ⟨hserv, hdone⟩; rw [singleEpisodeRun_succ]; dsimp only [singleEpisodeStep]
    cases hph : (singleEpisodeRun st α_k m ω).phase with
    | done => exact ⟨hserv, fun _ ↦ hdone hph⟩
    | active ph =>
      refine ⟨fun i ↦ ?_, fun hd ↦ ?_⟩
      · rcases hserv i with ⟨h0, ht, hl, hs⟩
        exact stepServerEpAcc_invariants _ _ _ _ i _ _ h0 ht hl hs
      · cases ph <;> simp only [nextActivePhase] at hd <;> split_ifs at hd with hq0; exact hq0

private lemma sum_range_getD_eq_list_sum (L : List ℝ) :
    ∑ j ∈ Finset.range L.length, L.getD j 0 = L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← ih, add_comm]; simp

lemma singleEpisodeRun_done_stay (st : LasedSummary) (α_k : ℕ) {m n : ℕ} (hmn : m ≤ n)
    {ω : SystemSample} (hd : (singleEpisodeRun st α_k m ω).phase = SingleEpPhase.done) :
    singleEpisodeRun st α_k n ω = singleEpisodeRun st α_k m ω :=
  Nat.le_induction rfl (fun _ _ ih ↦ by rw [singleEpisodeRun_succ, ih, singleEpisodeStep, hd]) n hmn

lemma singleEpisodeRun_phase_at_endEpoch {st : LasedSummary} {α_k : ℕ} {ω : SystemSample}
    (hfin : singleEpisodeEndEpoch st α_k ω ≠ ⊤) :
    (singleEpisodeRun st α_k ((singleEpisodeEndEpoch st α_k ω).untopD 0) ω).phase = .done := by
  have hmem := hittingAfter_mem_set_of_ne_top (u := fun m ω ↦ (singleEpisodeRun st α_k m ω).phase)
    (s := {SingleEpPhase.done}) (n := 0) hfin
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hfin
  rw [← hM, WithTop.untopD_coe]
  rw [singleEpisodeEndEpoch_def] at hM; rw [← hM] at hmem; exact Set.mem_singleton_iff.mp hmem

lemma singleEpisodeEndEpoch_pos (st : LasedSummary) (α_k : ℕ) (ω : SystemSample) :
    ((1 : ℕ) : WithTop ℕ) ≤ singleEpisodeEndEpoch st α_k ω := by
  by_contra hlt; rw [not_le] at hlt
  rcases (hittingAfter_lt_iff (u := fun m ω ↦ (singleEpisodeRun st α_k m ω).phase)
    (s := {SingleEpPhase.done}) (n := 0) (i := 1) (ω := ω)).mp hlt with ⟨j, ⟨_, hj1⟩, hdone⟩
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj1; subst hj0; simp [initSingleEpState] at hdone

/-- **FCFS Customer Service-Duration Telescoping Identity**: whenever a single episode terminates
(`singleEpisodeEndEpoch st α_k ω ≠ ⊤`), the sum of the $Z_i$ individual customer service durations
$Y_{i, j}$ at server $i$ equals the total server-$i$ busy time during the episode. -/
theorem sum_episodeServiceDuration_eq_episodeBusyTime {st : LasedSummary} {α_k : ℕ}
    (i : Server) {ω : SystemSample} (hfin : singleEpisodeEndEpoch st α_k ω ≠ ⊤) :
    ∑ j ∈ Finset.range (episodeDepartures st α_k i ω),
      episodeServiceDuration st α_k i j ω = episodeBusyTime st α_k i ω := by
  set M := (singleEpisodeEndEpoch st α_k ω).untopD 0
  rcases singleEpisodeRun_fcfs_invariants st α_k M ω with ⟨hserv, hdone⟩
  rcases hserv i with ⟨h0, ht, hl, hs⟩
  have hqi : queueCoord i (singleEpisodeRun st α_k M ω).q = 0 := by
    rw [hdone (singleEpisodeRun_phase_at_endEpoch hfin)]; cases i <;> rfl
  rw [episodeDepartures_def, episodeBusyTime_def]; simp only [episodeServiceDuration_def]
  rw [← hl, sum_range_getD_eq_list_sum, hs]; linarith [h0 hqi]

lemma episodeBusyTime_and_departures_eq_sum {st : LasedSummary} {α_k M : ℕ} {ω : SystemSample}
    (hM : singleEpisodeEndEpoch st α_k ω = (M : WithTop ℕ)) (i : Server) :
    episodeBusyTime st α_k i ω =
      (∑ m ∈ Finset.range M,
        if 0 < queueCoord i (singleEpisodeRun st α_k m ω).q then (epochDelta m ω : ℝ) else 0) ∧
    episodeDepartures st α_k i ω =
      ∑ m ∈ Finset.range M,
        if 0 < queueCoord i (singleEpisodeRun st α_k m ω).q ∧
            epochMark m ω = serviceMark i then 1 else 0 := by
  have hlt : ∀ m < M, (singleEpisodeRun st α_k m ω).phase ≠ .done := fun m hm hd ↦ by
    have hle := hittingAfter_le_of_mem (u := fun u ω ↦ (singleEpisodeRun st α_k u ω).phase)
      (s := {SingleEpPhase.done}) (Nat.zero_le m) (Set.mem_singleton_iff.mpr hd)
    rw [← singleEpisodeEndEpoch_def, hM] at hle
    have : M ≤ m := WithTop.coe_le_coe.mp hle; omega
  have hind : ∀ m ≤ M,
      ((singleEpisodeRun st α_k m ω).acc i).busy =
        (∑ u ∈ Finset.range m,
          if 0 < queueCoord i (singleEpisodeRun st α_k u ω).q then (epochDelta u ω : ℝ) else 0) ∧
      ((singleEpisodeRun st α_k m ω).acc i).Z =
        ∑ u ∈ Finset.range m,
          if 0 < queueCoord i (singleEpisodeRun st α_k u ω).q ∧
              epochMark u ω = serviceMark i then 1 else 0 := fun m hm ↦ by
    induction m with
    | zero => simp [initSingleEpState, initServerEpAcc]
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨hb, hz⟩
      cases hph : (singleEpisodeRun st α_k m ω).phase with
      | done => exact absurd hph (hlt m (Nat.lt_of_succ_le hm))
      | active ph =>
        rw [singleEpisodeRun_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [singleEpisodeStep, hph, stepServerEpAcc_busy, stepServerEpAcc_Z,
          decide_eq_true_eq, hb, hz]
        exact ⟨by split_ifs <;> ring, by split_ifs <;> omega⟩
  rw [episodeBusyTime_def, episodeDepartures_def, hM]; exact hind M le_rfl

private noncomputable def singleEpDiscreteStep (rBar : ℝ) :
    SingleEpPhase × (ℕ × ℕ) × ℕ × ℕ → EventMark → SingleEpPhase × (ℕ × ℕ) × ℕ × ℕ
  | (.done, q, z₁, z₂), _ => (.done, q, z₁, z₂)
  | (.active ph, q, z₁, z₂), mark =>
    let q' := applyMarkWithDecision (phaseDecision rBar ph q) q mark
    (match nextActivePhase ph q' mark with | some p => .active p | none => .done, q',
      if 0 < q.1 ∧ mark = .serviceOne then z₁ + 1 else z₁,
      if 0 < q.2 ∧ mark = .serviceTwo then z₂ + 1 else z₂)

private lemma singleEpisodeRun_discrete_succ (st : LasedSummary) (α_k m : ℕ) (ω : SystemSample) :
    ((singleEpisodeRun st α_k (m + 1) ω).phase, (singleEpisodeRun st α_k (m + 1) ω).q,
      ((singleEpisodeRun st α_k (m + 1) ω).acc .one).Z,
      ((singleEpisodeRun st α_k (m + 1) ω).acc .two).Z) =
    singleEpDiscreteStep st.rBar ((singleEpisodeRun st α_k m ω).phase,
      (singleEpisodeRun st α_k m ω).q, ((singleEpisodeRun st α_k m ω).acc .one).Z,
      ((singleEpisodeRun st α_k m ω).acc .two).Z) (epochMark m ω) := by
  rw [singleEpisodeRun_succ]; dsimp only [singleEpisodeStep]
  cases hph : (singleEpisodeRun st α_k m ω).phase with
  | done => simp [singleEpDiscreteStep, hph]
  | active ph => simp [singleEpDiscreteStep, stepServerEpAcc_Z]

lemma adapted_singleEpisodeRun_discrete (st : LasedSummary) (α_k : ℕ) :
    Adapted epochFiltration fun m ω ↦
      ((singleEpisodeRun st α_k m ω).phase, (singleEpisodeRun st α_k m ω).q,
        ((singleEpisodeRun st α_k m ω).acc .one).Z,
        ((singleEpisodeRun st α_k m ω).acc .two).Z) := by
  intro m; induction m with
  | zero => simp only [singleEpisodeRun_zero]; exact measurable_const
  | succ m ih =>
    change Measurable[epochFiltration (m + 1)] fun ω ↦ _; simp_rw [singleEpisodeRun_discrete_succ]
    exact (measurable_of_countable fun p : (SingleEpPhase × (ℕ × ℕ) × ℕ × ℕ) × EventMark ↦
      singleEpDiscreteStep st.rBar p.1 p.2).comp ((ih.mono (epochFiltration.mono (Nat.le_succ m))
      le_rfl).prodMk (measurable_epochMark_epochFiltration m))

/-- The completion epoch `singleEpisodeEndEpoch st α_k` of a single episode is an
`epochFiltration`-stopping time. -/
theorem isStoppingTime_singleEpisodeEndEpoch (st : LasedSummary) (α_k : ℕ) :
    IsStoppingTime epochFiltration (singleEpisodeEndEpoch st α_k) :=
  Adapted.isStoppingTime_hittingAfter
    (fun m ↦ measurable_fst.comp (adapted_singleEpisodeRun_discrete st α_k m))
    MeasurableSet.of_discrete

/-- Joint measurability of the discrete single-episode state `(phase, q, Z₁, Z₂)` on
`LasedSummary × SystemSample`. -/
theorem measurable_singleEpisodeRun_discrete (α_k m : ℕ) :
    Measurable fun p : LasedSummary × SystemSample ↦
      ((singleEpisodeRun p.1 α_k m p.2).phase, (singleEpisodeRun p.1 α_k m p.2).q,
        ((singleEpisodeRun p.1 α_k m p.2).acc .one).Z,
        ((singleEpisodeRun p.1 α_k m p.2).acc .two).Z) := by
  induction m with
  | zero =>
    have hph : Measurable fun p : LasedSummary × SystemSample ↦
        SingleEpPhase.active (initEpisodePhase p.1 α_k) :=
      (measurable_of_countable fun ab : ℕ × ℕ ↦
        SingleEpPhase.active (if min ab.1 ab.2 < α_k then
          .forcedOne (max (α_k - ab.1) 1) (max (α_k - ab.2) 1) else .waitFirstArrival)).comp
        ((measurable_lasedSummary_N₁.comp measurable_fst).prodMk
          (measurable_lasedSummary_N₂.comp measurable_fst))
    exact hph.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const))
  | succ m ih =>
    have hstep : Measurable fun x : ((SingleEpPhase × (ℕ × ℕ) × ℕ × ℕ) × EventMark) × ℝ ↦
        singleEpDiscreteStep x.2 x.1.1 x.1.2 := by
      refine measurable_of_countable_fst fun ⟨⟨sph, q, z₁, z₂⟩, mark⟩ ↦ ?_
      cases sph with
      | done => exact measurable_const
      | active ph =>
        have hdec : Measurable fun r : ℝ ↦ phaseDecision r ph q := by
          cases ph
          · exact measurable_const
          · exact measurable_const
          · simp only [phaseDecision_waitFirstArrival, sedDecision_def]
            exact Measurable.ite measurableSet_Iic measurable_const measurable_const
          · simp only [phaseDecision_exploit, sedDecision_def]
            exact Measurable.ite measurableSet_Iic measurable_const measurable_const
        exact (measurable_of_countable fun d : Server ↦
          let q' := applyMarkWithDecision d q mark
          (match nextActivePhase ph q' mark with | some p => SingleEpPhase.active p | none => .done,
            q', if 0 < q.1 ∧ mark = .serviceOne then z₁ + 1 else z₁,
            if 0 < q.2 ∧ mark = .serviceTwo then z₂ + 1 else z₂)).comp hdec
    have heq : (fun p : LasedSummary × SystemSample ↦
        ((singleEpisodeRun p.1 α_k (m + 1) p.2).phase, (singleEpisodeRun p.1 α_k (m + 1) p.2).q,
          ((singleEpisodeRun p.1 α_k (m + 1) p.2).acc .one).Z,
          ((singleEpisodeRun p.1 α_k (m + 1) p.2).acc .two).Z)) =
        (fun x : ((SingleEpPhase × (ℕ × ℕ) × ℕ × ℕ) × EventMark) × ℝ ↦
          singleEpDiscreteStep x.2 x.1.1 x.1.2) ∘
        fun p : LasedSummary × SystemSample ↦
          ((((singleEpisodeRun p.1 α_k m p.2).phase, (singleEpisodeRun p.1 α_k m p.2).q,
              ((singleEpisodeRun p.1 α_k m p.2).acc .one).Z,
              ((singleEpisodeRun p.1 α_k m p.2).acc .two).Z), epochMark m p.2), p.1.rBar) :=
      funext fun p ↦ singleEpisodeRun_discrete_succ p.1 α_k m p.2
    rw [heq]
    exact hstep.comp ((ih.prodMk ((measurable_epochMark m).comp measurable_snd)).prodMk
      (measurable_lasedSummary_rBar.comp measurable_fst))

lemma measurableSet_singleEpisodeEndEpoch_le (α_k n : ℕ) :
    MeasurableSet {p : LasedSummary × SystemSample |
      singleEpisodeEndEpoch p.1 α_k p.2 ≤ (n : WithTop ℕ)} := by
  have heq : {p : LasedSummary × SystemSample |
      singleEpisodeEndEpoch p.1 α_k p.2 ≤ (n : WithTop ℕ)} =
      ⋃ j ∈ Finset.Iic n, {p | (singleEpisodeRun p.1 α_k j p.2).phase = .done} := by
    ext p; simp only [mem_ofPred_eq, singleEpisodeEndEpoch_def, show (0 : ℕ) = ⊥ from rfl,
      show (n : WithTop ℕ) = WithTop.some n from rfl, hittingAfter_bot_le_iff,
      mem_singleton_iff, mem_iUnion, Finset.mem_Iic, exists_prop]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun j _ ↦
    (measurable_fst.comp (measurable_singleEpisodeRun_discrete α_k j)) (measurableSet_singleton _)

lemma measurableSet_singleEpisodeEndEpoch_eq (α_k n : ℕ) :
    MeasurableSet {p : LasedSummary × SystemSample |
      singleEpisodeEndEpoch p.1 α_k p.2 = (n : WithTop ℕ)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · convert measurableSet_singleEpisodeEndEpoch_le α_k 0 using 1
    ext p; simp
  · convert (measurableSet_singleEpisodeEndEpoch_le α_k n).diff
      (measurableSet_singleEpisodeEndEpoch_le α_k (n - 1)) using 1
    ext p; simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
    cases singleEpisodeEndEpoch p.1 α_k p.2 using WithTop.recTopCoe with
    | top =>
      exact ⟨fun h ↦ absurd h WithTop.top_ne_coe,
        fun h ↦ absurd h.1 (not_le_of_gt (WithTop.coe_lt_top n))⟩
    | coe k =>
      simp only [Nat.cast_withTop, WithTop.coe_inj, WithTop.coe_le_coe, WithTop.coe_lt_coe]
      omega

lemma measurableSet_singleEpisodeEndEpoch_ne_top (α_k : ℕ) :
    MeasurableSet {p : LasedSummary × SystemSample | singleEpisodeEndEpoch p.1 α_k p.2 ≠ ⊤} := by
  rw [show {p : LasedSummary × SystemSample | singleEpisodeEndEpoch p.1 α_k p.2 ≠ ⊤} =
    ⋃ n : ℕ, {p | singleEpisodeEndEpoch p.1 α_k p.2 = (n : WithTop ℕ)} by
    ext p; simp only [mem_ofPred_eq, mem_iUnion]
    exact WithTop.ne_top_iff_exists.trans (exists_congr fun _ ↦ eq_comm)]
  exact MeasurableSet.iUnion (measurableSet_singleEpisodeEndEpoch_eq α_k)

lemma measurable_singleEpisodeEndEpoch_untopD (α_k : ℕ) :
    Measurable fun p : LasedSummary × SystemSample ↦
      (singleEpisodeEndEpoch p.1 α_k p.2).untopD 0 := fun S _ ↦ by
  have hsingle : ∀ n : ℕ, MeasurableSet {p : LasedSummary × SystemSample |
      (singleEpisodeEndEpoch p.1 α_k p.2).untopD 0 = n} := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · convert (measurableSet_singleEpisodeEndEpoch_eq α_k 0).union
        (measurableSet_singleEpisodeEndEpoch_ne_top α_k).compl using 1
      ext p; simp
    · convert measurableSet_singleEpisodeEndEpoch_eq α_k n using 1
      ext p; simp only [mem_ofPred_eq]
      cases singleEpisodeEndEpoch p.1 α_k p.2 using WithTop.recTopCoe with
      | top =>
        rw [WithTop.untopD_top]
        exact ⟨fun h ↦ absurd h hn.ne, fun h ↦ absurd h WithTop.top_ne_coe⟩
      | coe k => simp only [Nat.cast_withTop, WithTop.untopD_coe, WithTop.coe_inj]
  rw [show (fun p : LasedSummary × SystemSample ↦
      (singleEpisodeEndEpoch p.1 α_k p.2).untopD 0) ⁻¹' S =
    ⋃ n ∈ S, {p | (singleEpisodeEndEpoch p.1 α_k p.2).untopD 0 = n} by ext p; simp]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hsingle n

/-- Joint measurability of `(st, ω) ↦ episodeDepartures st α_k i ω` on
`LasedSummary × SystemSample`. -/
theorem measurable_episodeDepartures_uncurry (α_k : ℕ) (i : Server) :
    Measurable fun p : LasedSummary × SystemSample ↦
      episodeDepartures p.1 α_k i p.2 := fun S hS ↦ by
  have hZ : ∀ m : ℕ, Measurable fun p : LasedSummary × SystemSample ↦
      ((singleEpisodeRun p.1 α_k m p.2).acc i).Z := fun m ↦ by
    cases i
    · exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_singleEpisodeRun_discrete α_k m)))
    · exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_singleEpisodeRun_discrete α_k m)))
  rw [show (fun p : LasedSummary × SystemSample ↦ episodeDepartures p.1 α_k i p.2) ⁻¹' S =
    ⋃ m : ℕ, {p | (singleEpisodeEndEpoch p.1 α_k p.2).untopD 0 = m} ∩
      (fun p : LasedSummary × SystemSample ↦
        ((singleEpisodeRun p.1 α_k m p.2).acc i).Z) ⁻¹' S by ext p; simp [episodeDepartures_def]]
  exact MeasurableSet.iUnion fun m ↦
    (measurable_singleEpisodeEndEpoch_untopD α_k (measurableSet_singleton m)).inter (hZ m hS)

/-! #### 3a. Exploitation-only and forced-exploration single-episode decompositions -/

/-- Once `singleEpisodeRun` enters `EpisodePhase.exploit` at epoch `m₀` with non-empty queue `q₀ ≠
(0, 0)`, its queue trajectory matches `exploitChain st.rBar q₀` on `shiftSample m₀ ω` until the
system empties at `m₀ + hittingAfter (exploitChain st.rBar q₀) {(0, 0)} 0 (shiftSample m₀ ω)`. -/
theorem singleEpisodeRun_from_exploit (st : LasedSummary) (α_k m₀ : ℕ) {ω : SystemSample}
    {q₀ : ℕ × ℕ} (hq₀ : q₀ ≠ (0, 0))
    (hph₀ : (singleEpisodeRun st α_k m₀ ω).phase = .active .exploit)
    (hq_eq : (singleEpisodeRun st α_k m₀ ω).q = q₀) :
    (∀ u : ℕ, (u : WithTop ℕ) ≤ hittingAfter (exploitChain st.rBar q₀) {(0, 0)} 0
        (shiftSample m₀ ω) →
      (singleEpisodeRun st α_k (m₀ + u) ω).q = exploitChain st.rBar q₀ u (shiftSample m₀ ω)) ∧
    (∀ u : ℕ, (u : WithTop ℕ) < hittingAfter (exploitChain st.rBar q₀) {(0, 0)} 0
        (shiftSample m₀ ω) →
      (singleEpisodeRun st α_k (m₀ + u) ω).phase = .active .exploit) ∧
    singleEpisodeEndEpoch st α_k ω =
      (m₀ : WithTop ℕ) + hittingAfter (exploitChain st.rBar q₀) {(0, 0)} 0 (shiftSample m₀ ω) := by
  set τ₀ := hittingAfter (exploitChain st.rBar q₀) {(0, 0)} 0 (shiftSample m₀ ω)
  have htau_pos : ((1 : ℕ) : WithTop ℕ) ≤ τ₀ := by
    by_contra hlt; rw [not_le] at hlt
    rcases (hittingAfter_lt_iff (u := exploitChain st.rBar q₀) (s := {(0, 0)}) (n := 0) (i := 1)
      (ω := shiftSample m₀ ω)).mp hlt with ⟨j, ⟨_, hj1⟩, hmem⟩
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj1; subst hj0; exact hq₀ (by simpa using hmem)
  have hmain : ∀ u : ℕ, ((u : WithTop ℕ) ≤ τ₀ →
      (singleEpisodeRun st α_k (m₀ + u) ω).q = exploitChain st.rBar q₀ u (shiftSample m₀ ω)) ∧
      ((u : WithTop ℕ) < τ₀ →
      (singleEpisodeRun st α_k (m₀ + u) ω).phase = .active .exploit) := by
    intro u; induction u with
    | zero => simp [hq_eq, hph₀]
    | succ u ih =>
      refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
      · have hlt_u : (u : WithTop ℕ) < τ₀ :=
          (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self u)).trans_le hle
        rw [Nat.add_succ, singleEpisodeRun_succ, exploitChain_succ, epochMark_shiftSample]
        simp [singleEpisodeStep, ih.2 hlt_u, ih.1 hlt_u.le]
      · have hlt_u : (u : WithTop ℕ) < τ₀ :=
          (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self u)).trans hlt
        have hne_succ : exploitChain st.rBar q₀ (u + 1) (shiftSample m₀ ω) ≠ (0, 0) :=
          notMem_of_lt_hittingAfter hlt (Nat.zero_le (u + 1))
        rw [exploitChain_succ, exploitStep_apply, epochMark_shiftSample] at hne_succ
        rw [Nat.add_succ, singleEpisodeRun_succ]
        simp only [singleEpisodeStep, ih.2 hlt_u, ih.1 hlt_u.le, phaseDecision_exploit,
          nextActivePhase, hne_succ, ↓reduceIte]
  refine ⟨fun u hu ↦ (hmain u).1 hu, fun u hu ↦ (hmain u).2 hu, ?_⟩
  have hnot_before : ∀ j < m₀, (singleEpisodeRun st α_k j ω).phase ≠ .done :=
    fun j hj hd ↦ by rw [singleEpisodeRun_done_stay st α_k hj.le hd, hd] at hph₀; simp at hph₀
  cases hτ : τ₀ with
  | top =>
    rw [WithTop.add_top, singleEpisodeEndEpoch_def, hittingAfter_eq_top_iff]; intro j _
    rcases lt_or_ge j m₀ with hj | hj
    · exact hnot_before j hj
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [(hmain u).2 (by rw [hτ]; exact WithTop.coe_lt_top u)]; simp
  | coe U =>
    have hU_pos : 1 ≤ U := WithTop.coe_le_coe.mp (hτ ▸ htau_pos)
    have hmemU : exploitChain st.rBar q₀ U (shiftSample m₀ ω) = (0, 0) := by
      have hm := hittingAfter_mem_set_of_ne_top (u := exploitChain st.rBar q₀) (s := {(0, 0)})
        (n := 0) (ω := shiftSample m₀ ω) (by dsimp [τ₀] at hτ; rw [hτ]; simp)
      change exploitChain st.rBar q₀ τ₀.untopA (shiftSample m₀ ω) ∈ {(0, 0)} at hm
      rw [hτ] at hm; exact Set.mem_singleton_iff.mp hm
    have hdone_at : (singleEpisodeRun st α_k (m₀ + U) ω).phase = .done := by
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hU_pos
      have hv_lt : (v : WithTop ℕ) < τ₀ := by
        rw [hτ]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self v)
      rw [exploitChain_succ, exploitStep_apply, epochMark_shiftSample] at hmemU
      rw [show m₀ + (v + 1) = (m₀ + v) + 1 by omega, singleEpisodeRun_succ]
      simp only [singleEpisodeStep, (hmain v).2 hv_lt, (hmain v).1 hv_lt.le,
        phaseDecision_exploit, nextActivePhase, hmemU, ↓reduceIte]
    change singleEpisodeEndEpoch st α_k ω = ((m₀ + U : ℕ) : WithTop ℕ)
    refine le_antisymm (hittingAfter_le_of_mem (u := fun m ω ↦ (singleEpisodeRun st α_k m ω).phase)
      (s := {SingleEpPhase.done}) (Nat.zero_le _) (Set.mem_singleton_iff.mpr hdone_at)) ?_
    by_contra hlt'; rw [not_le] at hlt'
    rcases (hittingAfter_lt_iff (u := fun m ω ↦ (singleEpisodeRun st α_k m ω).phase)
      (s := {SingleEpPhase.done}) (n := 0) (i := m₀ + U) (ω := ω)).mp hlt' with
      ⟨j, ⟨_, hj_nat⟩, hj_done⟩
    rcases lt_or_ge j m₀ with hj | hj
    · exact hnot_before j hj hj_done
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj
      have huU : u < U := by omega
      rw [(hmain u).2 (by rw [hτ]; exact WithTop.coe_lt_coe.mpr huU)] at hj_done; simp at hj_done

/-- On any exploitation-only episode (`α_k ≤ min st.N₁ st.N₂`), up to completion `singleEpisodeRun`
follows `exploitChain st.rBar (0, 0)` with routing decision `sedDecision st.rBar`. -/
theorem singleEpisodeRun_of_exploitOnly {st : LasedSummary} {α_k : ℕ}
    (hexpl : α_k ≤ min st.N₁ st.N₂) (ω : SystemSample) :
    (∀ m : ℕ, (m : WithTop ℕ) ≤ singleEpisodeEndEpoch st α_k ω →
      (singleEpisodeRun st α_k m ω).q = exploitChain st.rBar (0, 0) m ω) ∧
    (∀ m : ℕ, (m : WithTop ℕ) < singleEpisodeEndEpoch st α_k ω →
      ∃ ph : EpisodePhase, (singleEpisodeRun st α_k m ω).phase = .active ph ∧
        phaseDecision st.rBar ph (singleEpisodeRun st α_k m ω).q =
          sedDecision st.rBar (singleEpisodeRun st α_k m ω).q) := by
  have hall : ∀ m : ℕ,
      ((m : WithTop ℕ) ≤ singleEpisodeEndEpoch st α_k ω →
        (singleEpisodeRun st α_k m ω).q = exploitChain st.rBar (0, 0) m ω) ∧
      ((m : WithTop ℕ) < singleEpisodeEndEpoch st α_k ω →
        (singleEpisodeRun st α_k m ω).phase = .active .waitFirstArrival ∨
        (singleEpisodeRun st α_k m ω).phase = .active .exploit) := by
    intro m; induction m with
    | zero => simp [initSingleEpState, initEpisodePhase_of_le hexpl]
    | succ m ih =>
      refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
      · have hlt : (m : WithTop ℕ) < singleEpisodeEndEpoch st α_k ω :=
          (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)).trans_le hle
        rcases ih.2 hlt with hw | he <;>
          [ (rw [singleEpisodeRun_succ]; simp [singleEpisodeStep, hw, ih.1 hlt.le]);
            (rw [singleEpisodeRun_succ]; simp [singleEpisodeStep, he, ih.1 hlt.le]) ]
      · have hlt_m : (m : WithTop ℕ) < singleEpisodeEndEpoch st α_k ω :=
          (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)).trans hlt
        have hnd : (singleEpisodeRun st α_k (m + 1) ω).phase ≠ .done :=
          notMem_of_lt_hittingAfter hlt (Nat.zero_le _)
        rcases ih.2 hlt_m with hw | he
        · rw [singleEpisodeRun_succ]; simp only [singleEpisodeStep, hw, nextActivePhase]
          split_ifs <;> simp
        · rw [singleEpisodeRun_succ] at hnd ⊢
          simp only [singleEpisodeStep, he, nextActivePhase] at hnd ⊢
          split_ifs at hnd ⊢
          · exact absurd rfl hnd
          · exact Or.inr rfl
  refine ⟨fun m hm ↦ (hall m).1 hm, fun m hm ↦ ?_⟩
  rcases (hall m).2 hm with hw | he
  · exact ⟨.waitFirstArrival, hw, rfl⟩
  · exact ⟨.exploit, he, rfl⟩

/-- Complete trajectory and end-epoch decomposition of an exploitation-only episode (`α_k ≤ min
st.N₁ st.N₂`) around the first arrival epoch `hittingAfter epochMark {EventMark.arrival} 0 ω`. -/
theorem singleEpisodeRun_after_firstArrival_of_exploitOnly {st : LasedSummary} {α_k : ℕ}
    (hexpl : α_k ≤ min st.N₁ st.N₂) (ω : SystemSample) :
    let q₁ := routeArrival (sedDecision st.rBar (0, 0)) (0, 0)
    (hittingAfter epochMark {EventMark.arrival} 0 ω = ⊤ → singleEpisodeEndEpoch st α_k ω = ⊤) ∧
    (∀ m₀ : ℕ, hittingAfter epochMark {EventMark.arrival} 0 ω = (m₀ : WithTop ℕ) →
      (∀ m ≤ m₀, (singleEpisodeRun st α_k m ω).q = (0, 0)) ∧
      (∀ u : ℕ, (u : WithTop ℕ) ≤
          hittingAfter (exploitChain st.rBar q₁) {(0, 0)} 0 (shiftSample (m₀ + 1) ω) →
        (singleEpisodeRun st α_k (m₀ + 1 + u) ω).q =
          exploitChain st.rBar q₁ u (shiftSample (m₀ + 1) ω)) ∧
      singleEpisodeEndEpoch st α_k ω = ((m₀ + 1 : ℕ) : WithTop ℕ) +
        hittingAfter (exploitChain st.rBar q₁) {(0, 0)} 0 (shiftSample (m₀ + 1) ω)) := by
  intro q₁
  have hwait : ∀ m : ℕ, (m : WithTop ℕ) ≤ hittingAfter epochMark {EventMark.arrival} 0 ω →
      (singleEpisodeRun st α_k m ω).phase = .active .waitFirstArrival ∧
      (singleEpisodeRun st α_k m ω).q = (0, 0) := by
    intro m hm; induction m with
    | zero => simp [initSingleEpState, initEpisodePhase_of_le hexpl]
    | succ m ih =>
      have hlt : (m : WithTop ℕ) < hittingAfter epochMark {EventMark.arrival} 0 ω :=
        (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)).trans_le hm
      rcases ih hlt.le with ⟨hph, hq⟩
      have hna : epochMark m ω ≠ .arrival := notMem_of_lt_hittingAfter hlt (Nat.zero_le m)
      rw [singleEpisodeRun_succ]; cases hm_mark : epochMark m ω
      · exact absurd hm_mark hna
      · simp [singleEpisodeStep, hph, hq, nextActivePhase]
      · simp [singleEpisodeStep, hph, hq, nextActivePhase]
  refine ⟨fun htop ↦ ?_, fun m₀ hm₀ ↦ ?_⟩
  · rw [singleEpisodeEndEpoch_def, hittingAfter_eq_top_iff]; intro j _
    rw [(hwait j (by rw [htop]; exact le_top)).1]; simp
  · rcases hwait m₀ (le_of_eq hm₀.symm) with ⟨hph_m₀, hq_m₀⟩
    have hm_arr : epochMark m₀ ω = .arrival := by
      have hm := hittingAfter_mem_set_of_ne_top (u := epochMark) (s := {EventMark.arrival})
        (n := 0) (by rw [hm₀]; simp)
      rw [hm₀] at hm; exact Set.mem_singleton_iff.mp hm
    have hph_succ : (singleEpisodeRun st α_k (m₀ + 1) ω).phase = .active .exploit := by
      rw [singleEpisodeRun_succ, hm_arr]; simp [singleEpisodeStep, hph_m₀, hq_m₀, nextActivePhase]
    have hq_succ : (singleEpisodeRun st α_k (m₀ + 1) ω).q = q₁ := by
      rw [singleEpisodeRun_succ, hm_arr]; simp [singleEpisodeStep, hph_m₀, hq_m₀, q₁]
    rcases singleEpisodeRun_from_exploit st α_k (m₀ + 1) (routeArrival_ne_zero _ _) hph_succ
      hq_succ with ⟨hq_ch, _, hend⟩
    exact ⟨fun m hm ↦ (hwait m (hm₀ ▸ WithTop.coe_le_coe.mpr hm)).2, hq_ch, hend⟩

/-- Decomposition of `singleEpisodeEndEpoch` on an exploitation-only episode (`α_k ≤ min st.N₁
st.N₂`) into the first arrival epoch followed by the return time of `exploitChain` to `(0, 0)`. -/
theorem singleEpisodeEndEpoch_of_exploitOnly {st : LasedSummary} {α_k : ℕ}
    (hexpl : α_k ≤ min st.N₁ st.N₂) (ω : SystemSample) :
    singleEpisodeEndEpoch st α_k ω =
      match hittingAfter epochMark {EventMark.arrival} 0 ω with
      | ⊤ => ⊤
      | (m₀ : ℕ) => ((m₀ + 1 : ℕ) : WithTop ℕ) +
          hittingAfter (exploitChain st.rBar (routeArrival (sedDecision st.rBar (0, 0)) (0, 0)))
            {(0, 0)} 0 (shiftSample (m₀ + 1) ω) := by
  have hdec := singleEpisodeRun_after_firstArrival_of_exploitOnly hexpl ω
  cases harr : hittingAfter epochMark {EventMark.arrival} 0 ω with
  | top => exact hdec.1 harr
  | coe m₀ => exact (hdec.2 m₀ harr).2.2

/-- Stopping epoch at which the forced-exploration phase (`e₁ + e₂` arrivals) completes. -/
noncomputable def forcedExplEndEpoch (st : LasedSummary) (α_k : ℕ) : SystemSample → WithTop ℕ :=
  hittingAfter epochArrivals (Set.Ici (max (α_k - st.N₁) 1 + max (α_k - st.N₂) 1)) 0
lemma forcedExplEndEpoch_def (st : LasedSummary) (α_k : ℕ) : forcedExplEndEpoch st α_k =
    hittingAfter epochArrivals (Set.Ici (max (α_k - st.N₁) 1 + max (α_k - st.N₂) 1)) 0 := by rfl
lemma isStoppingTime_forcedExplEndEpoch (st : LasedSummary) (α_k : ℕ) :
    IsStoppingTime epochFiltration (forcedExplEndEpoch st α_k) :=
  Adapted.isStoppingTime_hittingAfter (fun n ↦ measurable_epochArrivals_epochFiltration n)
    MeasurableSet.of_discrete

private lemma step_q_add_Z_eq (d : Server) (q : ℕ × ℕ) (mark : EventMark) (Δ : ℝ)
    (a : Server → ServerEpAcc) :
    (applyMarkWithDecision d q mark).1 +
        (stepServerEpAcc q.1 (decide (mark = .serviceOne)) Δ (a .one)).Z =
      q.1 + (a .one).Z + (if mark = .arrival ∧ d = .one then 1 else 0) ∧
    (applyMarkWithDecision d q mark).2 +
        (stepServerEpAcc q.2 (decide (mark = .serviceTwo)) Δ (a .two)).Z =
      q.2 + (a .two).Z + (if mark = .arrival ∧ d = .two then 1 else 0) := by
  rw [stepServerEpAcc_Z, stepServerEpAcc_Z]
  cases mark <;> cases d <;> simp only [applyMarkWithDecision_arrival,
    applyMarkWithDecision_serviceOne, applyMarkWithDecision_serviceTwo, routeArrival_one,
    routeArrival_two, decide_true, decide_false, Bool.false_eq_true, reduceCtorEq, and_true,
    and_false, true_and, and_self, ↓reduceIte, add_zero] <;> (try split_ifs) <;> omega

/-- At each server `i`, the sum `q_i + Z_i` of current queue length and within-episode departures
is nondecreasing in the epoch index `m`. -/
lemma singleEpisodeRun_q_add_Z_mono (st : LasedSummary) (α_k : ℕ) (i : Server)
    (ω : SystemSample) :
    Monotone fun m ↦ queueCoord i (singleEpisodeRun st α_k m ω).q +
      ((singleEpisodeRun st α_k m ω).acc i).Z := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [singleEpisodeRun_succ]; dsimp only [singleEpisodeStep]
  cases (singleEpisodeRun st α_k m ω).phase with
  | done => exact le_rfl
  | active ph =>
    have h := step_q_add_Z_eq (phaseDecision st.rBar ph (singleEpisodeRun st α_k m ω).q)
      (singleEpisodeRun st α_k m ω).q (epochMark m ω) (epochDelta m ω : ℝ)
      (singleEpisodeRun st α_k m ω).acc
    cases i <;> simp only [queueCoord_one, queueCoord_two, serviceMark_one, serviceMark_two] <;>
      omega

/-- Whenever a single episode terminates (`singleEpisodeEndEpoch st α_k ω ≠ ⊤`), the queue length
at server `i` at any epoch `m ≤ singleEpisodeEndEpoch st α_k ω` is bounded by
`episodeDepartures`. -/
theorem queueCoord_le_episodeDepartures {st : LasedSummary} {α_k m : ℕ} (i : Server)
    {ω : SystemSample} (hfin : singleEpisodeEndEpoch st α_k ω ≠ ⊤)
    (hm : (m : WithTop ℕ) ≤ singleEpisodeEndEpoch st α_k ω) :
    queueCoord i (singleEpisodeRun st α_k m ω).q ≤ episodeDepartures st α_k i ω := by
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hmM : m ≤ M := WithTop.coe_le_coe.mp (hM ▸ hm)
  have hle : queueCoord i (singleEpisodeRun st α_k m ω).q +
      ((singleEpisodeRun st α_k m ω).acc i).Z ≤
      queueCoord i (singleEpisodeRun st α_k M ω).q +
        ((singleEpisodeRun st α_k M ω).acc i).Z :=
    singleEpisodeRun_q_add_Z_mono st α_k i ω hmM
  have hdone_M : (singleEpisodeRun st α_k M ω).q = (0, 0) := by
    have hd := singleEpisodeRun_phase_at_endEpoch hfin
    rw [← hM, WithTop.untopD_coe] at hd; exact (singleEpisodeRun_fcfs_invariants st α_k M ω).2 hd
  have hqM : queueCoord i (singleEpisodeRun st α_k M ω).q = 0 := by rw [hdone_M]; cases i <;> rfl
  rw [episodeDepartures_def, ← hM, WithTop.untopD_coe]
  omega

private lemma forcedExploration_prefix_invariant {st : LasedSummary} {α_k : ℕ}
    (hfor : min st.N₁ st.N₂ < α_k) (ω : SystemSample) :
    let e₁ := max (α_k - st.N₁) 1; let e₂ := max (α_k - st.N₂) 1
    ∀ m : ℕ, (m : WithTop ℕ) ≤ forcedExplEndEpoch st α_k ω →
      (epochArrivals m ω < e₁ →
        (singleEpisodeRun st α_k m ω).phase =
          .active (.forcedOne (e₁ - epochArrivals m ω) e₂) ∧
        (singleEpisodeRun st α_k m ω).q.1 + ((singleEpisodeRun st α_k m ω).acc .one).Z =
          epochArrivals m ω ∧
        (singleEpisodeRun st α_k m ω).q.2 + ((singleEpisodeRun st α_k m ω).acc .two).Z = 0) ∧
      (e₁ ≤ epochArrivals m ω → epochArrivals m ω < e₁ + e₂ →
        (singleEpisodeRun st α_k m ω).phase =
          .active (.forcedTwo (e₁ + e₂ - epochArrivals m ω)) ∧
        (singleEpisodeRun st α_k m ω).q.1 + ((singleEpisodeRun st α_k m ω).acc .one).Z = e₁ ∧
        (singleEpisodeRun st α_k m ω).q.2 + ((singleEpisodeRun st α_k m ω).acc .two).Z =
          epochArrivals m ω - e₁) ∧
      (epochArrivals m ω = e₁ + e₂ →
        (singleEpisodeRun st α_k m ω).phase = .active .exploit ∧
        1 ≤ (singleEpisodeRun st α_k m ω).q.2 ∧
        (singleEpisodeRun st α_k m ω).q.1 + ((singleEpisodeRun st α_k m ω).acc .one).Z = e₁ ∧
        (singleEpisodeRun st α_k m ω).q.2 + ((singleEpisodeRun st α_k m ω).acc .two).Z = e₂) := by
  intro e₁ e₂ m hm
  have he₁ : 1 ≤ e₁ := le_max_right _ _; have he₂ : 1 ≤ e₂ := le_max_right _ _
  induction m with
  | zero =>
    simp only [epochArrivals_zero, initSingleEpState, initServerEpAcc, singleEpisodeRun_zero,
      initEpisodePhase_of_lt hfor, tsub_zero, add_zero]
    exact ⟨fun _ ↦ ⟨rfl, trivial, trivial⟩, fun h _ ↦ by omega, fun h ↦ by omega⟩
  | succ m ih =>
    have hlt_m : (m : WithTop ℕ) < forcedExplEndEpoch st α_k ω :=
      (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)).trans_le hm
    have hAm_lt : epochArrivals m ω < e₁ + e₂ := by
      simpa [Set.mem_Ici] using notMem_of_lt_hittingAfter hlt_m (Nat.zero_le m)
    rcases ih hlt_m.le with ⟨ih1, ih2, _⟩
    rw [singleEpisodeRun_succ, epochArrivals_succ]
    set s := singleEpisodeRun st α_k m ω; set A := epochArrivals m ω
    rcases lt_or_ge A e₁ with hA1 | hA1
    · rcases ih1 hA1 with ⟨hph, hc1, hc2⟩
      have hcnt := step_q_add_Z_eq .one s.q (epochMark m ω) (epochDelta m ω : ℝ) s.acc
      by_cases hmark : epochMark m ω = .arrival
      · simp only [hmark, ↓reduceIte, singleEpisodeStep, hph, phaseDecision_forcedOne,
          nextActivePhase, queueCoord_one, queueCoord_two, serviceMark_one, serviceMark_two,
          and_true, reduceCtorEq, and_false, add_zero] at hcnt ⊢
        refine ⟨fun hlt ↦ ⟨?_, by omega, by omega⟩, fun hge _ ↦ ⟨?_, by omega, by omega⟩,
          fun heq ↦ by omega⟩
        · have hr : ¬ e₁ - A ≤ 1 := by omega
          simp only [hr, ↓reduceIte, SingleEpPhase.active.injEq, EpisodePhase.forcedOne.injEq,
            and_true]; omega
        · have hr : e₁ - A ≤ 1 := by omega
          simp only [hr, ↓reduceIte, SingleEpPhase.active.injEq, EpisodePhase.forcedTwo.injEq]
          omega
      · simp only [hmark, ↓reduceIte, add_zero, singleEpisodeStep, hph, phaseDecision_forcedOne,
          nextActivePhase, queueCoord_one, queueCoord_two, serviceMark_one, serviceMark_two,
          false_and] at hcnt ⊢
        exact ⟨fun _ ↦ ⟨trivial, by omega, by omega⟩, fun h _ ↦ by omega, fun h ↦ by omega⟩
    · rcases ih2 hA1 hAm_lt with ⟨hph, hc1, hc2⟩
      have hcnt := step_q_add_Z_eq .two s.q (epochMark m ω) (epochDelta m ω : ℝ) s.acc
      by_cases hmark : epochMark m ω = .arrival
      · simp only [hmark, ↓reduceIte, singleEpisodeStep, hph, phaseDecision_forcedTwo,
          nextActivePhase, queueCoord_one, queueCoord_two, serviceMark_one, serviceMark_two,
          applyMarkWithDecision_arrival, routeArrival_two, and_true, reduceCtorEq, and_false,
          add_zero] at hcnt ⊢
        refine ⟨fun hlt ↦ by omega, fun _ hlt ↦ ⟨?_, by omega, by omega⟩,
          fun heq ↦ ⟨?_, by omega, by omega, by omega⟩⟩
        · have hr : ¬ e₁ + e₂ - A ≤ 1 := by omega
          simp only [hr, ↓reduceIte, SingleEpPhase.active.injEq, EpisodePhase.forcedTwo.injEq]
          omega
        · have hr : e₁ + e₂ - A ≤ 1 := by omega
          simp only [hr, ↓reduceIte]
      · simp only [hmark, ↓reduceIte, add_zero, singleEpisodeStep, hph, phaseDecision_forcedTwo,
          nextActivePhase, queueCoord_one, queueCoord_two, serviceMark_one, serviceMark_two,
          false_and] at hcnt ⊢
        exact ⟨fun h ↦ by omega, fun _ _ ↦ ⟨trivial, by omega, by omega⟩, fun h ↦ by omega⟩

/-- Complete forced-exploration decomposition (`min st.N₁ st.N₂ < α_k`): at `forcedExplEndEpoch st
α_k = m₀`, exactly `e₁ + e₂` arrivals have occurred, `phase = exploit` with `q ≠ (0, 0)` and
`q.1 ≤ e₁, q.2 ≤ e₂`, and the remainder of the episode follows `exploitChain` on
`shiftSample m₀ ω`. -/
theorem singleEpisodeRun_of_forcedExploration {st : LasedSummary} {α_k : ℕ}
    (hfor : min st.N₁ st.N₂ < α_k) (ω : SystemSample) :
    let e₁ := max (α_k - st.N₁) 1; let e₂ := max (α_k - st.N₂) 1
    (forcedExplEndEpoch st α_k ω = ⊤ → singleEpisodeEndEpoch st α_k ω = ⊤) ∧
    (∀ m₀ : ℕ, forcedExplEndEpoch st α_k ω = (m₀ : WithTop ℕ) →
      epochArrivals m₀ ω = e₁ + e₂ ∧
      (singleEpisodeRun st α_k m₀ ω).phase = .active .exploit ∧
      (singleEpisodeRun st α_k m₀ ω).q ≠ (0, 0) ∧
      (singleEpisodeRun st α_k m₀ ω).q.1 ≤ e₁ ∧ (singleEpisodeRun st α_k m₀ ω).q.2 ≤ e₂ ∧
      (∀ u : ℕ, (u : WithTop ℕ) ≤
          hittingAfter (exploitChain st.rBar (singleEpisodeRun st α_k m₀ ω).q)
            {(0, 0)} 0 (shiftSample m₀ ω) →
        (singleEpisodeRun st α_k (m₀ + u) ω).q =
          exploitChain st.rBar (singleEpisodeRun st α_k m₀ ω).q u (shiftSample m₀ ω)) ∧
      singleEpisodeEndEpoch st α_k ω = (m₀ : WithTop ℕ) +
        hittingAfter (exploitChain st.rBar (singleEpisodeRun st α_k m₀ ω).q)
          {(0, 0)} 0 (shiftSample m₀ ω)) := by
  intro e₁ e₂; have hinv := forcedExploration_prefix_invariant hfor ω
  refine ⟨fun htop ↦ ?_, fun m₀ hm₀ ↦ ?_⟩
  · rw [singleEpisodeEndEpoch_def, hittingAfter_eq_top_iff]; intro j _
    have hltA : epochArrivals j ω < e₁ + e₂ := by
      have hn : epochArrivals j ω ∉ Set.Ici (e₁ + e₂) := by
        rw [forcedExplEndEpoch_def, hittingAfter_eq_top_iff] at htop; exact htop j (Nat.zero_le j)
      simpa [Set.mem_Ici] using hn
    have hj_le : (j : WithTop ℕ) ≤ forcedExplEndEpoch st α_k ω := by rw [htop]; exact le_top
    rcases lt_or_ge (epochArrivals j ω) e₁ with h1 | h2
    · rw [((hinv j hj_le).1 h1).1]; simp
    · rw [(((hinv j hj_le).2.1 h2 hltA)).1]; simp
  · have hge : e₁ + e₂ ≤ epochArrivals m₀ ω := by
      have hmem := hittingAfter_mem_set_of_ne_top (u := epochArrivals) (s := Set.Ici (e₁ + e₂))
        (n := 0) (by rw [← forcedExplEndEpoch_def, hm₀]; simp)
      rw [← forcedExplEndEpoch_def, hm₀] at hmem; exact Set.mem_Ici.mp hmem
    have hm₀_pos : 1 ≤ m₀ := by
      rcases eq_or_ne m₀ 0 with rfl | hne
      · rw [epochArrivals_zero] at hge
        have : 1 ≤ e₁ := le_max_right _ _; have : 1 ≤ e₂ := le_max_right _ _; omega
      · omega
    have hlt_prev : epochArrivals (m₀ - 1) ω < e₁ + e₂ := by
      have hlt_hit : ((m₀ - 1 : ℕ) : WithTop ℕ) < forcedExplEndEpoch st α_k ω := by
        rw [hm₀]; exact WithTop.coe_lt_coe.mpr (Nat.sub_lt hm₀_pos Nat.zero_lt_one)
      simpa [Set.mem_Ici] using notMem_of_lt_hittingAfter hlt_hit (Nat.zero_le _)
    have hAm₀ : epochArrivals m₀ ω = e₁ + e₂ := by
      have hstep := epochArrivals_succ (m₀ - 1) ω
      rw [Nat.sub_add_cancel hm₀_pos] at hstep; split_ifs at hstep <;> omega
    rcases (hinv m₀ (le_of_eq hm₀.symm)).2.2 hAm₀ with ⟨hph, hq2_pos, hc1, hc2⟩
    have hq_ne : (singleEpisodeRun st α_k m₀ ω).q ≠ (0, 0) :=
      fun h0 ↦ by rw [h0] at hq2_pos; simp at hq2_pos
    rcases singleEpisodeRun_from_exploit st α_k m₀ hq_ne hph rfl with ⟨hq_ch, _, hend⟩
    exact ⟨hAm₀, hph, hq_ne, by omega, by omega, hq_ch, hend⟩

/-- When forced exploration triggers (`min st.N₁ st.N₂ < α_k`) and the episode terminates, each
server observes at least `max (α_k - st.N_i) 1 ≥ 1` departures, so `α_k ≤ st.N_i + Z_i`. -/
theorem forcedExploration_departures_ge {st : LasedSummary} {α_k : ℕ}
    (hfor : min st.N₁ st.N₂ < α_k) {ω : SystemSample}
    (hfin : singleEpisodeEndEpoch st α_k ω ≠ ⊤) :
    max (α_k - st.N₁) 1 ≤ episodeDepartures st α_k .one ω ∧
    max (α_k - st.N₂) 1 ≤ episodeDepartures st α_k .two ω ∧
    1 ≤ episodeDepartures st α_k .one ω ∧ 1 ≤ episodeDepartures st α_k .two ω ∧
    α_k ≤ st.N₁ + episodeDepartures st α_k .one ω ∧
    α_k ≤ st.N₂ + episodeDepartures st α_k .two ω := by
  have hdec := singleEpisodeRun_of_forcedExploration hfor ω
  obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp (fun ht ↦ hfin (hdec.1 ht))
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hfin
  rcases hdec.2 m₀ hm₀.symm with ⟨hAm₀, _, _, _, _, _, hend⟩
  have hm₀_le_M : m₀ ≤ M := by
    rw [← hM] at hend
    cases h : hittingAfter (exploitChain st.rBar (singleEpisodeRun st α_k m₀ ω).q)
        {(0, 0)} 0 (shiftSample m₀ ω) with
    | top => rw [h, WithTop.add_top] at hend; exact absurd hend WithTop.coe_ne_top
    | coe U => rw [h] at hend; have hMU : M = m₀ + U := WithTop.coe_inj.mp hend; omega
  rcases (forcedExploration_prefix_invariant hfor ω m₀ (le_of_eq hm₀)).2.2 hAm₀ with
    ⟨_, _, hc1_m₀, hc2_m₀⟩
  have hle1 := singleEpisodeRun_q_add_Z_mono st α_k .one ω hm₀_le_M
  have hle2 := singleEpisodeRun_q_add_Z_mono st α_k .two ω hm₀_le_M
  have hdone_M : (singleEpisodeRun st α_k M ω).q = (0, 0) := by
    have hd := singleEpisodeRun_phase_at_endEpoch hfin
    rw [← hM, WithTop.untopD_coe] at hd; exact (singleEpisodeRun_fcfs_invariants st α_k M ω).2 hd
  simp only [queueCoord_one, hc1_m₀, hdone_M, zero_add] at hle1
  simp only [queueCoord_two, hc2_m₀, hdone_M, zero_add] at hle2
  have hz1 : max (α_k - st.N₁) 1 ≤ episodeDepartures st α_k .one ω := by
    rw [episodeDepartures_def, ← hM, WithTop.untopD_coe]; exact hle1
  have hz2 : max (α_k - st.N₂) 1 ≤ episodeDepartures st α_k .two ω := by
    rw [episodeDepartures_def, ← hM, WithTop.untopD_coe]; exact hle2
  exact ⟨hz1, hz2, (le_max_right _ _).trans hz1, (le_max_right _ _).trans hz2, by omega, by omega⟩

end Papers.arxiv_2609_06881
end
