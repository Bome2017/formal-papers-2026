module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.OptimalStopping.SecretaryProblem
public import Papers.arxiv_2609_31090.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Online Selection Models: Cardinal-Value Secretary and Prophet Inequalities

This module formalizes the sequential online selection models of `arXiv:2609.31090v3` under
standard Lean axioms:
1. The labeled random-order cardinal-value secretary problem under exact moment disclosure (both
   for independent per-label distributions and for i.i.d. distributions), built alongside the
   canonical finite-horizon classical secretary value `ProbabilityTheory.secretaryOptValue` from
   `PaperLib.Probability.OptimalStopping.SecretaryProblem`.
2. Decreasing order statistics `X_{(r)}` (built on `TauCeti.orderStatistic`) and the single-choice
   and `r`-selection prophet inequality models under exact per-coordinate moment disclosure.

## Main declarations

* `Papers.arxiv_2609_31090.secretaryHistory`, `Papers.arxiv_2609_31090.CardinalSecretaryRule`,
  `Papers.arxiv_2609_31090.secretaryStopProbAt`,
  `Papers.arxiv_2609_31090.cardinalSecretarySuccessOn`,
  `Papers.arxiv_2609_31090.cardinalSecretarySuccessProb`,
  `Papers.arxiv_2609_31090.IsAdmissibleProductInstance`,
  `Papers.arxiv_2609_31090.MomentBasedSecretaryPolicy`,
  `Papers.arxiv_2609_31090.momentSecretarySuccessProb`,
  `Papers.arxiv_2609_31090.robustSecretaryGuarantee`,
  `Papers.arxiv_2609_31090.optRobustSecretaryValue`,
  `Papers.arxiv_2609_31090.IsAdmissibleIIDInstance`,
  `Papers.arxiv_2609_31090.MomentBasedIIDSecretaryPolicy`,
  `Papers.arxiv_2609_31090.momentIIDSecretarySuccessProb`,
  `Papers.arxiv_2609_31090.robustIIDSecretaryGuarantee`,
  `Papers.arxiv_2609_31090.optRobustIIDSecretaryValue`: labeled random-order cardinal-value
  secretary policies, success probabilities, and robust guarantees under exact moment disclosure
  in both the independent and i.i.d. models.
* `Papers.arxiv_2609_31090.decreasingOrderStat`, `Papers.arxiv_2609_31090.OnlineStoppingRule`,
  `Papers.arxiv_2609_31090.MomentBasedStoppingPolicy`,
  `Papers.arxiv_2609_31090.orderStatBenchmark`,
  `Papers.arxiv_2609_31090.IsMomentProphetGuarantee`,
  `Papers.arxiv_2609_31090.momentProphetRatio`,
  `Papers.arxiv_2609_31090.OnlineMultiSelectRule`,
  `Papers.arxiv_2609_31090.thresholdMultiSelectRule`,
  `Papers.arxiv_2609_31090.MomentBasedMultiSelectPolicy`,
  `Papers.arxiv_2609_31090.momentMultiSelectReward`: decreasing order statistics `X_{(r)}` and
  single-choice and multi-selection prophet inequality models under exact moment disclosure.

## Source correspondence

* `sections/preliminaries.tex`, `sections/secretary.tex`, and `sections/prophet.tex` in
  `arXiv:2609.31090v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory Set

/-! ### Labeled Random-Order Cardinal-Value Secretary Problem -/

/-- Observed label-and-value prefix `((σ 0, x (σ 0)), ..., (σ t, x (σ t)))` up to `0`-based arrival
step `t : Fin m`. -/
def secretaryHistory (m : ℕ) (t : Fin m) (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) :
    Fin (t.1 + 1) → Fin m × ℝ :=
  fun s ↦ (σ ⟨s.1, by omega⟩, x (σ ⟨s.1, by omega⟩))

@[simp, grind =]
theorem secretaryHistory_apply (m : ℕ) (t : Fin m) (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ)
    (s : Fin (t.1 + 1)) :
    secretaryHistory m t σ x s = (σ ⟨s.1, by omega⟩, x (σ ⟨s.1, by omega⟩)) := by rfl

/-- Behavioral representation of a randomized cardinal-value secretary rule on `m` labeled items:
after each length-`(t + 1)` history of observed `(label, value)` pairs, it specifies a measurable
conditional stopping probability in `[0, 1]` (linked to the classical rank-based benchmark
`ProbabilityTheory.secretaryOptValue`). -/
structure CardinalSecretaryRule (m : ℕ) where
  /-- Conditional probability in `[0, 1]` of stopping at arrival step `t` given the observed
  `(label, value)` history up to step `t`. -/
  stopProb : (t : Fin m) → (Fin (t.1 + 1) → Fin m × ℝ) → ℝ
  /-- Measurability of the stopping probability map at each step `t`. -/
  measurable_stopProb : ∀ t : Fin m, Measurable (stopProb t)
  /-- Conditional stopping probabilities lie in `[0, 1]`. -/
  stopProb_mem_Icc : ∀ (t : Fin m) (h : Fin (t.1 + 1) → Fin m × ℝ), stopProb t h ∈ Icc 0 1

/-- Probability that behavioral rule `π` stops at step `t` on arrival permutation `σ` and realized
values `x`. -/
def secretaryStopProbAt {m : ℕ} (π : CardinalSecretaryRule m) (σ : Equiv.Perm (Fin m))
    (x : Fin m → ℝ) (t : Fin m) : ℝ :=
  (∏ s ∈ Finset.univ.filter (· < t), (1 - π.stopProb s (secretaryHistory m s σ x))) *
    π.stopProb t (secretaryHistory m t σ x)

theorem secretaryStopProbAt_def {m : ℕ} (π : CardinalSecretaryRule m) (σ : Equiv.Perm (Fin m))
    (x : Fin m → ℝ) :
    secretaryStopProbAt π σ x = fun t ↦
      (∏ s ∈ Finset.univ.filter (· < t), (1 - π.stopProb s (secretaryHistory m s σ x))) *
        π.stopProb t (secretaryHistory m t σ x) := by rfl

@[simp, grind =]
theorem secretaryStopProbAt_apply {m : ℕ} (π : CardinalSecretaryRule m) (σ : Equiv.Perm (Fin m))
    (x : Fin m → ℝ) (t : Fin m) :
    secretaryStopProbAt π σ x t =
      (∏ s ∈ Finset.univ.filter (· < t), (1 - π.stopProb s (secretaryHistory m s σ x))) *
        π.stopProb t (secretaryHistory m t σ x) := by rfl

/-- Success probability of behavioral rule `π` conditional on realized values `x : Fin m → ℝ`,
averaged over a uniformly random arrival order `σ : Equiv.Perm (Fin m)`, where success means
selecting any value maximizer. -/
noncomputable def cardinalSecretarySuccessOn {m : ℕ} (π : CardinalSecretaryRule m)
    (x : Fin m → ℝ) : ℝ := by
  classical
  exact ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin m), ∑ t : Fin m,
      if (∀ j : Fin m, x j ≤ x (σ t)) then secretaryStopProbAt π σ x t else 0

theorem cardinalSecretarySuccessOn_apply {m : ℕ} (π : CardinalSecretaryRule m)
    (x : Fin m → ℝ) :
    cardinalSecretarySuccessOn π x = by
      classical
      exact ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin m), ∑ t : Fin m,
          if (∀ j : Fin m, x j ≤ x (σ t)) then secretaryStopProbAt π σ x t else 0 := by rfl

/-- Expected success probability of behavioral rule `π` under independent per-label value
distributions `ψ : Fin m → Measure ℝ`. -/
noncomputable def cardinalSecretarySuccessProb {m : ℕ} (π : CardinalSecretaryRule m)
    (ψ : Fin m → Measure ℝ) : ℝ :=
  ∫ x, cardinalSecretarySuccessOn π x ∂Measure.pi ψ

theorem cardinalSecretarySuccessProb_def {m : ℕ} (π : CardinalSecretaryRule m) :
    cardinalSecretarySuccessProb π = fun ψ ↦ ∫ x, cardinalSecretarySuccessOn π x ∂Measure.pi ψ := by
  rfl

@[simp, grind =]
theorem cardinalSecretarySuccessProb_apply {m : ℕ} (π : CardinalSecretaryRule m)
    (ψ : Fin m → Measure ℝ) :
    cardinalSecretarySuccessProb π ψ = ∫ x, cardinalSecretarySuccessOn π x ∂Measure.pi ψ := by rfl

/-- An admissible independent per-label distribution profile on `Fin m`: each coordinate `ψ i` is a
probability distribution on `[0, ∞)` with finite moments of every order. -/
def IsAdmissibleProductInstance (m : ℕ) (ψ : Fin m → Measure ℝ) : Prop :=
  ∀ i : Fin m, IsNonnegDist (ψ i) ∧ HasAllMoments (ψ i)

lemma isAdmissibleProductInstance_def (m : ℕ) (ψ : Fin m → Measure ℝ) :
    IsAdmissibleProductInstance m ψ =
      ∀ i : Fin m, IsNonnegDist (ψ i) ∧ HasAllMoments (ψ i) := by rfl

@[simp, grind =]
theorem isAdmissibleProductInstance_iff {m : ℕ} {ψ : Fin m → Measure ℝ} :
    IsAdmissibleProductInstance m ψ ↔
      ∀ i : Fin m, IsNonnegDist (ψ i) ∧ HasAllMoments (ψ i) := by rfl

/-- For an admissible product instance `ψ`, the product measure `Measure.pi ψ` is a probability
measure. -/
theorem IsAdmissibleProductInstance.isProbabilityMeasure_pi {m : ℕ} {ψ : Fin m → Measure ℝ}
    (hψ : IsAdmissibleProductInstance m ψ) : IsProbabilityMeasure (Measure.pi ψ) := by
  have _ : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := fun i ↦ (hψ i).1.isProbabilityMeasure
  infer_instance

/-- A moment-based cardinal-value secretary policy on horizon `m`: it maps the disclosed per-label
moment profile `M : Fin m → ℕ → ℝ` to an online `CardinalSecretaryRule m`. -/
abbrev MomentBasedSecretaryPolicy (m : ℕ) : Type :=
  (Fin m → ℕ → ℝ) → CardinalSecretaryRule m

/-- Success probability of a moment-based secretary policy `pol` on distribution profile `ψ`,
where `pol` receives the disclosed moment sequence `momentSeq (ψ i)` for each label `i`. -/
noncomputable def momentSecretarySuccessProb {m : ℕ} (pol : MomentBasedSecretaryPolicy m)
    (ψ : Fin m → Measure ℝ) : ℝ :=
  cardinalSecretarySuccessProb (pol (fun i ↦ momentSeq (ψ i))) ψ

theorem momentSecretarySuccessProb_def {m : ℕ} (pol : MomentBasedSecretaryPolicy m) :
    momentSecretarySuccessProb pol =
      fun ψ ↦ cardinalSecretarySuccessProb (pol (fun i ↦ momentSeq (ψ i))) ψ := by rfl

@[simp, grind =]
theorem momentSecretarySuccessProb_apply {m : ℕ} (pol : MomentBasedSecretaryPolicy m)
    (ψ : Fin m → Measure ℝ) :
    momentSecretarySuccessProb pol ψ =
      cardinalSecretarySuccessProb (pol (fun i ↦ momentSeq (ψ i))) ψ := by rfl

/-- Robust success guarantee of `pol`: the infimum of its success probability over all admissible
independent per-label distributions with finite moments of every order. -/
noncomputable def robustSecretaryGuarantee {m : ℕ} (pol : MomentBasedSecretaryPolicy m) : ℝ :=
  sInf {momentSecretarySuccessProb pol ψ | (ψ : Fin m → Measure ℝ)
    (_ : IsAdmissibleProductInstance m ψ)}

theorem robustSecretaryGuarantee_def {m : ℕ} :
    robustSecretaryGuarantee (m := m) = fun pol ↦
      sInf {momentSecretarySuccessProb pol ψ | (ψ : Fin m → Measure ℝ)
        (_ : IsAdmissibleProductInstance m ψ)} := by rfl

@[simp, grind =]
theorem robustSecretaryGuarantee_apply {m : ℕ} (pol : MomentBasedSecretaryPolicy m) :
    robustSecretaryGuarantee pol =
      sInf {momentSecretarySuccessProb pol ψ | (ψ : Fin m → Measure ℝ)
        (_ : IsAdmissibleProductInstance m ψ)} := by rfl

/-- Optimal finite-horizon robust value in the labeled cardinal-value secretary problem under exact
moment disclosure (shown in `Secretary.lean` to equal `ProbabilityTheory.secretaryOptValue m` for
every `m ≥ 1`). -/
noncomputable def optRobustSecretaryValue (m : ℕ) : ℝ :=
  sSup (range (robustSecretaryGuarantee (m := m)))

theorem optRobustSecretaryValue_def :
    optRobustSecretaryValue = fun m ↦ sSup (range (robustSecretaryGuarantee (m := m))) := by rfl

@[simp, grind =]
theorem optRobustSecretaryValue_apply (m : ℕ) :
    optRobustSecretaryValue m = sSup (range (robustSecretaryGuarantee (m := m))) := by rfl

/-- An admissible common distribution `μ` for the i.i.d. labeled cardinal-value secretary model:
a probability distribution on `[0, ∞)` with finite moments of every order. -/
def IsAdmissibleIIDInstance (μ : Measure ℝ) : Prop :=
  IsNonnegDist μ ∧ HasAllMoments μ

lemma isAdmissibleIIDInstance_def (μ : Measure ℝ) :
    IsAdmissibleIIDInstance μ = (IsNonnegDist μ ∧ HasAllMoments μ) := by rfl

@[simp, grind =]
theorem isAdmissibleIIDInstance_iff {μ : Measure ℝ} :
    IsAdmissibleIIDInstance μ ↔ IsNonnegDist μ ∧ HasAllMoments μ := by rfl

/-- Extract the `IsProbabilityMeasure` instance from `IsAdmissibleIIDInstance`. -/
theorem IsAdmissibleIIDInstance.isProbabilityMeasure {μ : Measure ℝ}
    (hμ : IsAdmissibleIIDInstance μ) : IsProbabilityMeasure μ :=
  hμ.1.isProbabilityMeasure

/-- An admissible i.i.d. distribution `μ` induces an admissible constant product instance
`fun _ : Fin m ↦ μ`. -/
theorem IsAdmissibleIIDInstance.isAdmissibleProductInstance_const {μ : Measure ℝ}
    (hμ : IsAdmissibleIIDInstance μ) (m : ℕ) :
    IsAdmissibleProductInstance m (fun _ : Fin m ↦ μ) :=
  fun _ ↦ hμ

/-- An i.i.d. moment-based cardinal-value secretary policy on horizon `m`: it knows that the `m`
values are identically distributed and maps the disclosed common moment sequence `ℕ → ℝ` to an
online `CardinalSecretaryRule m`. -/
abbrev MomentBasedIIDSecretaryPolicy (m : ℕ) : Type :=
  (ℕ → ℝ) → CardinalSecretaryRule m

/-- Success probability of an i.i.d. moment-based secretary policy `pol` on common distribution
`μ`, where `pol` receives the disclosed common moment sequence `momentSeq μ`. -/
noncomputable def momentIIDSecretarySuccessProb {m : ℕ} (pol : MomentBasedIIDSecretaryPolicy m)
    (μ : Measure ℝ) : ℝ :=
  cardinalSecretarySuccessProb (pol (momentSeq μ)) (fun _ ↦ μ)

theorem momentIIDSecretarySuccessProb_def {m : ℕ} (pol : MomentBasedIIDSecretaryPolicy m) :
    momentIIDSecretarySuccessProb pol =
      fun μ ↦ cardinalSecretarySuccessProb (pol (momentSeq μ)) (fun _ ↦ μ) := by rfl

@[simp, grind =]
theorem momentIIDSecretarySuccessProb_apply {m : ℕ} (pol : MomentBasedIIDSecretaryPolicy m)
    (μ : Measure ℝ) :
    momentIIDSecretarySuccessProb pol μ =
      cardinalSecretarySuccessProb (pol (momentSeq μ)) (fun _ ↦ μ) := by rfl

/-- Robust success guarantee of an i.i.d. moment-based secretary policy `pol`: the infimum of its
success probability over all admissible common distributions with finite moments of every order. -/
noncomputable def robustIIDSecretaryGuarantee {m : ℕ}
    (pol : MomentBasedIIDSecretaryPolicy m) : ℝ :=
  sInf {momentIIDSecretarySuccessProb pol μ | (μ : Measure ℝ) (_ : IsAdmissibleIIDInstance μ)}

theorem robustIIDSecretaryGuarantee_def {m : ℕ} :
    robustIIDSecretaryGuarantee (m := m) = fun pol ↦
      sInf {momentIIDSecretarySuccessProb pol μ | (μ : Measure ℝ)
        (_ : IsAdmissibleIIDInstance μ)} := by rfl

@[simp, grind =]
theorem robustIIDSecretaryGuarantee_apply {m : ℕ} (pol : MomentBasedIIDSecretaryPolicy m) :
    robustIIDSecretaryGuarantee pol =
      sInf {momentIIDSecretarySuccessProb pol μ | (μ : Measure ℝ)
        (_ : IsAdmissibleIIDInstance μ)} := by rfl

/-- Optimal finite-horizon robust value in the i.i.d. labeled cardinal-value secretary problem
under exact moment disclosure (shown in `Secretary.lean` to equal
`ProbabilityTheory.secretaryOptValue m` for every `m ≥ 1`). -/
noncomputable def optRobustIIDSecretaryValue (m : ℕ) : ℝ :=
  sSup (range (robustIIDSecretaryGuarantee (m := m)))

theorem optRobustIIDSecretaryValue_def :
    optRobustIIDSecretaryValue =
      fun m ↦ sSup (range (robustIIDSecretaryGuarantee (m := m))) := by rfl

@[simp, grind =]
theorem optRobustIIDSecretaryValue_apply (m : ℕ) :
    optRobustIIDSecretaryValue m = sSup (range (robustIIDSecretaryGuarantee (m := m))) := by rfl

/-- Positivity recall for the canonical classical secretary benchmark `secretaryOptValue m`
(`1 ≤ m`). -/
theorem secretaryOptValue_pos_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    0 < secretaryOptValue m :=
  ProbabilityTheory.secretaryOptValue_pos hm

/-! ### Order Statistics and Moment-Based Prophet Inequalities -/

/-- The `r`-th largest coordinate `x_{(r)}` (`1 ≤ r ≤ m`) of a tuple `x : Fin m → ℝ`, defined via
`TauCeti.orderStatistic ⟨m - r, _⟩ x` (and `0` out of range). -/
noncomputable def decreasingOrderStat {m : ℕ} (r : ℕ) (x : Fin m → ℝ) : ℝ :=
  if hr : 1 ≤ r ∧ r ≤ m then TauCeti.orderStatistic ⟨m - r, by omega⟩ x else 0

theorem decreasingOrderStat_def {m : ℕ} (r : ℕ) :
    decreasingOrderStat (m := m) r = fun x ↦
      if hr : 1 ≤ r ∧ r ≤ m then TauCeti.orderStatistic ⟨m - r, by omega⟩ x else 0 := by rfl

theorem decreasingOrderStat_apply {m : ℕ} (r : ℕ) (x : Fin m → ℝ) :
    decreasingOrderStat r x =
      if hr : 1 ≤ r ∧ r ≤ m then TauCeti.orderStatistic ⟨m - r, by omega⟩ x else 0 := by rfl

/-- Measurability of `decreasingOrderStat r`. -/
theorem measurable_decreasingOrderStat {m : ℕ} (r : ℕ) :
    Measurable (decreasingOrderStat (m := m) r) := by
  unfold decreasingOrderStat
  split_ifs with hr
  · exact TauCeti.measurable_orderStatistic ⟨m - r, by omega⟩
  · exact measurable_const

/-- Characterization `t ≤ x_{(r)} ↔ r ≤ #{i : Fin m | t ≤ x i}` for `1 ≤ r ≤ m`. -/
theorem le_decreasingOrderStat_iff {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (x : Fin m → ℝ)
    (t : ℝ) : t ≤ decreasingOrderStat r x ↔ r ≤ (Finset.univ.filter (fun i ↦ t ≤ x i)).card := by
  have hr : 1 ≤ r ∧ r ≤ m := ⟨hr1, hrm⟩
  rw [decreasingOrderStat_apply]
  split_ifs
  rw [← not_lt, TauCeti.orderStatistic_lt_iff]
  have hpart : (Finset.univ.filter (fun i : Fin m ↦ x i < t)).card +
      (Finset.univ.filter (fun i : Fin m ↦ t ≤ x i)).card = m := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ x i < t)
    simpa [not_lt] using hcard
  have hval : (⟨m - r, by omega⟩ : Fin m).1 = m - r := rfl
  rw [hval]
  omega

/-- Monotonicity of decreasing order statistics in rank: for `1 ≤ r₁ ≤ r₂ ≤ m`,
`x_{(r₂)} ≤ x_{(r₁)}`. -/
theorem decreasingOrderStat_anti_rank {m r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : r₂ ≤ m) (x : Fin m → ℝ) :
    decreasingOrderStat r₂ x ≤ decreasingOrderStat r₁ x := by
  rw [le_decreasingOrderStat_iff hr₁ (hr₁₂.trans hr₂)]
  have hself : decreasingOrderStat r₂ x ≤ decreasingOrderStat r₂ x := le_rfl
  rw [le_decreasingOrderStat_iff (hr₁.trans hr₁₂) hr₂] at hself
  exact hr₁₂.trans hself

/-- Behavioral representation of a randomized online single-choice stopping rule on `m`
sequentially revealed values (allowing no selection, in which case the reward is `0`). -/
structure OnlineStoppingRule (m : ℕ) where
  /-- Conditional probability in `[0, 1]` of stopping at arrival `t` given observed values
  `(z 0, ..., z t)`. -/
  stopProb : (t : Fin m) → (Fin (t.1 + 1) → ℝ) → ℝ
  /-- Measurability of `stopProb t` at each step `t`. -/
  measurable_stopProb : ∀ t : Fin m, Measurable (stopProb t)
  /-- Conditional stopping probabilities lie in `[0, 1]`. -/
  stopProb_mem_Icc : ∀ (t : Fin m) (h : Fin (t.1 + 1) → ℝ), stopProb t h ∈ Icc 0 1

/-- Value prefix `(z 0, ..., z t)` up to index `t : Fin m`. -/
def valuePrefix {m : ℕ} (t : Fin m) (z : Fin m → ℝ) : Fin (t.1 + 1) → ℝ :=
  fun s ↦ z ⟨s.1, by omega⟩

@[simp, grind =]
theorem valuePrefix_apply {m : ℕ} (t : Fin m) (z : Fin m → ℝ) (s : Fin (t.1 + 1)) :
    valuePrefix t z s = z ⟨s.1, by omega⟩ := by rfl

/-- Probability that `OnlineStoppingRule` `τ` stops at coordinate `t` on realized tuple `z`. -/
def onlineStopProbAt {m : ℕ} (τ : OnlineStoppingRule m) (z : Fin m → ℝ) (t : Fin m) : ℝ :=
  (∏ s ∈ Finset.univ.filter (· < t), (1 - τ.stopProb s (valuePrefix s z))) *
    τ.stopProb t (valuePrefix t z)

theorem onlineStopProbAt_def {m : ℕ} (τ : OnlineStoppingRule m) (z : Fin m → ℝ) :
    onlineStopProbAt τ z = fun t ↦
      (∏ s ∈ Finset.univ.filter (· < t), (1 - τ.stopProb s (valuePrefix s z))) *
        τ.stopProb t (valuePrefix t z) := by rfl

@[simp, grind =]
theorem onlineStopProbAt_apply {m : ℕ} (τ : OnlineStoppingRule m) (z : Fin m → ℝ) (t : Fin m) :
    onlineStopProbAt τ z t =
      (∏ s ∈ Finset.univ.filter (· < t), (1 - τ.stopProb s (valuePrefix s z))) *
        τ.stopProb t (valuePrefix t z) := by rfl

/-- Expected stopped reward of `τ` conditional on realized values `z : Fin m → ℝ` (with reward `0`
if no coordinate is selected). -/
def onlineStoppedRewardOn {m : ℕ} (τ : OnlineStoppingRule m) (z : Fin m → ℝ) : ℝ :=
  ∑ t : Fin m, z t * onlineStopProbAt τ z t

theorem onlineStoppedRewardOn_def {m : ℕ} (τ : OnlineStoppingRule m) :
    onlineStoppedRewardOn τ = fun z ↦ ∑ t : Fin m, z t * onlineStopProbAt τ z t := by rfl

@[simp, grind =]
theorem onlineStoppedRewardOn_apply {m : ℕ} (τ : OnlineStoppingRule m) (z : Fin m → ℝ) :
    onlineStoppedRewardOn τ z = ∑ t : Fin m, z t * onlineStopProbAt τ z t := by rfl

/-- A moment-based online single-choice stopping policy on horizon `m`, mapping the disclosed
per-coordinate moment sequences `Fin m → ℕ → ℝ` to an `OnlineStoppingRule m`. -/
abbrev MomentBasedStoppingPolicy (m : ℕ) : Type :=
  (Fin m → ℕ → ℝ) → OnlineStoppingRule m

/-- Expected reward of a moment-based stopping policy `pol` on product distribution `ψ`. -/
noncomputable def momentStoppedReward {m : ℕ} (pol : MomentBasedStoppingPolicy m)
    (ψ : Fin m → Measure ℝ) : ℝ :=
  ∫ z, onlineStoppedRewardOn (pol (fun i ↦ momentSeq (ψ i))) z ∂Measure.pi ψ

theorem momentStoppedReward_def {m : ℕ} (pol : MomentBasedStoppingPolicy m) :
    momentStoppedReward pol =
      fun ψ ↦ ∫ z, onlineStoppedRewardOn (pol (fun i ↦ momentSeq (ψ i))) z ∂Measure.pi ψ := by
  rfl

@[simp, grind =]
theorem momentStoppedReward_apply {m : ℕ} (pol : MomentBasedStoppingPolicy m)
    (ψ : Fin m → Measure ℝ) :
    momentStoppedReward pol ψ =
      ∫ z, onlineStoppedRewardOn (pol (fun i ↦ momentSeq (ψ i))) z ∂Measure.pi ψ := by rfl

/-- Expected `r`-th order statistic benchmark `E[Z_{(r)}]` under `Measure.pi ψ`. -/
noncomputable def orderStatBenchmark {m : ℕ} (r : ℕ) (ψ : Fin m → Measure ℝ) : ℝ :=
  ∫ z, decreasingOrderStat r z ∂Measure.pi ψ

theorem orderStatBenchmark_def {m : ℕ} (r : ℕ) :
    orderStatBenchmark (m := m) r = fun ψ ↦ ∫ z, decreasingOrderStat r z ∂Measure.pi ψ := by rfl

@[simp, grind =]
theorem orderStatBenchmark_apply {m : ℕ} (r : ℕ) (ψ : Fin m → Measure ℝ) :
    orderStatBenchmark r ψ = ∫ z, decreasingOrderStat r z ∂Measure.pi ψ := by rfl

/-- A factor `α ≥ 0` is achievable in the moment-based `(m, r)`-prophet problem if some
moment-based single-choice stopping policy guarantees `E[Z_τ] ≥ α E[Z_{(r)}]` across every
independent nonnegative instance with finite moments of all orders. -/
def IsMomentProphetGuarantee (m r : ℕ) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∃ pol : MomentBasedStoppingPolicy m, ∀ ψ : Fin m → Measure ℝ,
    IsAdmissibleProductInstance m ψ → α * orderStatBenchmark r ψ ≤ momentStoppedReward pol ψ

lemma isMomentProphetGuarantee_def (m r : ℕ) (α : ℝ) :
    IsMomentProphetGuarantee m r α =
      (0 ≤ α ∧ ∃ pol : MomentBasedStoppingPolicy m, ∀ ψ : Fin m → Measure ℝ,
        IsAdmissibleProductInstance m ψ →
          α * orderStatBenchmark r ψ ≤ momentStoppedReward pol ψ) := by rfl

@[simp, grind =]
theorem isMomentProphetGuarantee_iff {m r : ℕ} {α : ℝ} :
    IsMomentProphetGuarantee m r α ↔
      0 ≤ α ∧ ∃ pol : MomentBasedStoppingPolicy m, ∀ ψ : Fin m → Measure ℝ,
        IsAdmissibleProductInstance m ψ →
          α * orderStatBenchmark r ψ ≤ momentStoppedReward pol ψ := by rfl

/-- The optimal moment-based prophet guarantee `ρ^{mom}_{m, r}`. -/
noncomputable def momentProphetRatio (m r : ℕ) : ℝ :=
  sSup {α : ℝ | IsMomentProphetGuarantee m r α}

theorem momentProphetRatio_def (m r : ℕ) :
    momentProphetRatio m r = sSup {α : ℝ | IsMomentProphetGuarantee m r α} := by rfl

@[simp, grind =]
theorem momentProphetRatio_apply (m r : ℕ) :
    momentProphetRatio m r = sSup {α : ℝ | IsMomentProphetGuarantee m r α} := by rfl

/-- Prior selection bit-prefix `(b 0, ..., b (t - 1))` before step `t : Fin m`. -/
def selectionPrefix {m : ℕ} (t : Fin m) (b : Fin m → Bool) : Fin t.1 → Bool :=
  fun s ↦ b ⟨s.1, by omega⟩

@[simp, grind =]
theorem selectionPrefix_apply {m : ℕ} (t : Fin m) (b : Fin m → Bool) (s : Fin t.1) :
    selectionPrefix t b s = b ⟨s.1, by omega⟩ := by rfl

/-- Behavioral representation of a randomized online multi-selection rule on horizon `m` that
selects at most `r` items sequentially and receives their total value. -/
structure OnlineMultiSelectRule (m r : ℕ) where
  /-- Conditional probability in `[0, 1]` of selecting coordinate `t` given observed values
  `(z 0, ..., z t)` and prior selection decisions `b : Fin t → Bool`. -/
  selectProb : (t : Fin m) → (Fin (t.1 + 1) → ℝ) → (Fin t.1 → Bool) → ℝ
  /-- Measurability of `selectProb t · b` for each `t` and prior selection vector `b`. -/
  measurable_selectProb : ∀ (t : Fin m) (b : Fin t.1 → Bool),
    Measurable (fun h ↦ selectProb t h b)
  /-- Conditional selection probabilities lie in `[0, 1]`. -/
  selectProb_mem_Icc : ∀ (t : Fin m) (h : Fin (t.1 + 1) → ℝ) (b : Fin t.1 → Bool),
    selectProb t h b ∈ Icc 0 1
  /-- Capacity constraint: once `r` items have already been selected, no further item may be
  selected. -/
  selectProb_eq_zero_of_card_ge : ∀ (t : Fin m) (h : Fin (t.1 + 1) → ℝ) (b : Fin t.1 → Bool),
    r ≤ (Finset.univ.filter (fun s : Fin t.1 ↦ b s = true)).card → selectProb t h b = 0

/-- Probability of selection bitstring `b : Fin m → Bool` on realized values `z` under `π`. -/
def multiSelectPathProb {m r : ℕ} (π : OnlineMultiSelectRule m r) (z : Fin m → ℝ)
    (b : Fin m → Bool) : ℝ :=
  ∏ t : Fin m,
    if b t then π.selectProb t (valuePrefix t z) (selectionPrefix t b)
    else 1 - π.selectProb t (valuePrefix t z) (selectionPrefix t b)

theorem multiSelectPathProb_def {m r : ℕ} (π : OnlineMultiSelectRule m r) (z : Fin m → ℝ) :
    multiSelectPathProb π z = fun b ↦
      ∏ t : Fin m,
        if b t then π.selectProb t (valuePrefix t z) (selectionPrefix t b)
        else 1 - π.selectProb t (valuePrefix t z) (selectionPrefix t b) := by rfl

@[simp, grind =]
theorem multiSelectPathProb_apply {m r : ℕ} (π : OnlineMultiSelectRule m r) (z : Fin m → ℝ)
    (b : Fin m → Bool) :
    multiSelectPathProb π z b =
      ∏ t : Fin m,
        if b t then π.selectProb t (valuePrefix t z) (selectionPrefix t b)
        else 1 - π.selectProb t (valuePrefix t z) (selectionPrefix t b) := by rfl

/-- Expected total selected value of `π` conditional on realized values `z : Fin m → ℝ`. -/
def multiSelectRewardOn {m r : ℕ} (π : OnlineMultiSelectRule m r) (z : Fin m → ℝ) : ℝ :=
  ∑ b : Fin m → Bool,
    multiSelectPathProb π z b * ∑ t : Fin m, if b t then z t else 0

theorem multiSelectRewardOn_def {m r : ℕ} (π : OnlineMultiSelectRule m r) :
    multiSelectRewardOn π = fun z ↦
      ∑ b : Fin m → Bool,
        multiSelectPathProb π z b * ∑ t : Fin m, if b t then z t else 0 := by rfl

@[simp, grind =]
theorem multiSelectRewardOn_apply {m r : ℕ} (π : OnlineMultiSelectRule m r) (z : Fin m → ℝ) :
    multiSelectRewardOn π z =
      ∑ b : Fin m → Bool,
        multiSelectPathProb π z b * ∑ t : Fin m, if b t then z t else 0 := by rfl

/-- A moment-based online `r`-selection policy on horizon `m`, mapping the disclosed per-coordinate
moment sequences `Fin m → ℕ → ℝ` to an `OnlineMultiSelectRule m r`. -/
abbrev MomentBasedMultiSelectPolicy (m r : ℕ) : Type :=
  (Fin m → ℕ → ℝ) → OnlineMultiSelectRule m r

/-- Expected total reward of a moment-based `r`-selection policy `pol` on product distribution
`ψ`. -/
noncomputable def momentMultiSelectReward {m r : ℕ} (pol : MomentBasedMultiSelectPolicy m r)
    (ψ : Fin m → Measure ℝ) : ℝ :=
  ∫ z, multiSelectRewardOn (pol (fun i ↦ momentSeq (ψ i))) z ∂Measure.pi ψ

theorem momentMultiSelectReward_def {m r : ℕ} (pol : MomentBasedMultiSelectPolicy m r) :
    momentMultiSelectReward pol = fun ψ ↦
      ∫ z, multiSelectRewardOn (pol (fun i ↦ momentSeq (ψ i))) z ∂Measure.pi ψ := by rfl

@[simp, grind =]
theorem momentMultiSelectReward_apply {m r : ℕ} (pol : MomentBasedMultiSelectPolicy m r)
    (ψ : Fin m → Measure ℝ) :
    momentMultiSelectReward pol ψ =
      ∫ z, multiSelectRewardOn (pol (fun i ↦ momentSeq (ψ i))) z ∂Measure.pi ψ := by rfl

/-- Canonical deterministic threshold `r`-selection rule: selects arriving coordinate `t` iff
fewer than `r` prior selections have occurred and the current value `h t` is at least `T`. -/
noncomputable def thresholdMultiSelectRule (m r : ℕ) (T : ℝ) : OnlineMultiSelectRule m r where
  selectProb t h b :=
    if (Finset.univ.filter (fun s : Fin t.1 ↦ b s = true)).card < r ∧
        T ≤ h ⟨t.1, Nat.lt_succ_self t.1⟩ then 1 else 0
  measurable_selectProb t b := by
    by_cases hcap : (Finset.univ.filter (fun s : Fin t.1 ↦ b s = true)).card < r
    · simp only [hcap, true_and]
      exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply _))
        measurable_const measurable_const
    · simp only [hcap, false_and, ↓reduceIte]
      exact measurable_const
  selectProb_mem_Icc _ _ _ := by split_ifs <;> norm_num
  selectProb_eq_zero_of_card_ge _ _ _ hle := by simp [not_lt.mpr hle]

/-- Pointwise evaluation of `thresholdMultiSelectRule`. -/
@[simp, grind =]
theorem thresholdMultiSelectRule_selectProb (m r : ℕ) (T : ℝ) (t : Fin m)
    (h : Fin (t.1 + 1) → ℝ) (b : Fin t.1 → Bool) :
    (thresholdMultiSelectRule m r T).selectProb t h b =
      if (Finset.univ.filter (fun s : Fin t.1 ↦ b s = true)).card < r ∧
          T ≤ h ⟨t.1, Nat.lt_succ_self t.1⟩ then 1 else 0 := by rfl

/-! ### Shared Product-Measure, Order-Statistic, and Stopping-Rule Helpers -/

/-- Almost-everywhere nonnegativity on a finite product of nonnegative distributions. -/
theorem ae_nonneg_pi {ι : Type*} [Fintype ι] {ψ : ι → Measure ℝ}
    (hψ : ∀ i : ι, IsNonnegDist (ψ i)) :
    ∀ᵐ x ∂Measure.pi ψ, ∀ i : ι, 0 ≤ x i := by
  have _ : ∀ i : ι, IsProbabilityMeasure (ψ i) := fun i ↦ (hψ i).isProbabilityMeasure
  have hnull : (Measure.pi ψ) {x : ι → ℝ | ¬ ∀ i : ι, 0 ≤ x i} = 0 := by
    have hset : {x : ι → ℝ | ¬ ∀ i : ι, 0 ≤ x i} = ⋃ i : ι, (Function.eval i) ⁻¹' Iio 0 := by
      ext x; simp [not_le]
    rw [hset]
    refine measure_iUnion_null fun i ↦ ?_
    rw [(measurePreserving_eval ψ i).measure_preimage measurableSet_Iio.nullMeasurableSet]
    exact (hψ i).measure_Iio_zero
  exact ae_iff.mpr (by simpa using hnull)

/-- Coordinate expectation formula on a finite product of probability measures. -/
theorem integral_eval_pi {ι : Type*} [Fintype ι] {ψ : ι → Measure ℝ}
    (hψ_prob : ∀ i : ι, IsProbabilityMeasure (ψ i)) {f : ℝ → ℝ} (hf : Measurable f) (i : ι) :
    ∫ x : ι → ℝ, f (x i) ∂Measure.pi ψ = ∫ y : ℝ, f y ∂ψ i := by
  have hmp := measurePreserving_eval ψ i
  have himg := integral_map (μ := Measure.pi ψ) (φ := Function.eval i)
    (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable
  rw [hmp.map_eq] at himg
  exact himg.symm

/-- Integrability of a single coordinate projection on a product measure. -/
theorem integrable_eval_pi {m : ℕ} {ψ : Fin m → Measure ℝ}
    (hψ_prob : ∀ i : Fin m, IsProbabilityMeasure (ψ i))
    (hψ_int : ∀ i : Fin m, Integrable id (ψ i)) (i : Fin m) :
    Integrable (fun x : Fin m → ℝ ↦ x i) (Measure.pi ψ) :=
  (measurePreserving_eval ψ i).integrable_comp_of_integrable (hψ_int i)

/-- Nonnegativity of `decreasingOrderStat r x` whenever all coordinates are nonnegative. -/
theorem decreasingOrderStat_nonneg_of_forall {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {x : Fin m → ℝ} (hx : ∀ i : Fin m, 0 ≤ x i) : 0 ≤ decreasingOrderStat r x := by
  rw [le_decreasingOrderStat_iff hr1 hrm]
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ (0 : ℝ) ≤ x i) = Finset.univ := by
    ext i; simp [hx i]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]; exact hrm

/-- Sum upper bound `decreasingOrderStat r x ≤ ∑ i, x i` for nonnegative coordinate tuples. -/
theorem decreasingOrderStat_le_sum_of_forall {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {x : Fin m → ℝ} (hx : ∀ i : Fin m, 0 ≤ x i) :
    decreasingOrderStat r x ≤ ∑ i : Fin m, x i := by
  refine (decreasingOrderStat_anti_rank le_rfl hr1 hrm x).trans ?_
  by_contra hlt; push Not at hlt
  have hle : decreasingOrderStat 1 x ≤ decreasingOrderStat 1 x := le_rfl
  rw [le_decreasingOrderStat_iff le_rfl (hr1.trans hrm)] at hle
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hle)
  rw [Finset.mem_filter] at hi
  linarith [Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)]

/-- Integrability of `decreasingOrderStat r` under an admissible product instance. -/
theorem integrable_decreasingOrderStat_pi {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    {ψ : Fin m → Measure ℝ} (hψ : IsAdmissibleProductInstance m ψ) :
    Integrable (decreasingOrderStat r) (Measure.pi ψ) := by
  have hψ' := isAdmissibleProductInstance_iff.mp hψ
  have hprob : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := fun i ↦ (hψ' i).1.isProbabilityMeasure
  have hint_sum : Integrable (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i) (Measure.pi ψ) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi hprob (fun j ↦ (hψ' j).2.integrable_id) i
  refine hint_sum.mono' (measurable_decreasingOrderStat r).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (decreasingOrderStat_nonneg_of_forall hr1 hrm hx)]
  exact decreasingOrderStat_le_sum_of_forall hr1 hrm hx

/-- Measurability of `z ↦ onlineStopProbAt τ z t`. -/
theorem measurable_onlineStopProbAt {m : ℕ} (τ : OnlineStoppingRule m) (t : Fin m) :
    Measurable (fun z : Fin m → ℝ ↦ onlineStopProbAt τ z t) := by
  simp_rw [onlineStopProbAt_apply]
  have hvp : ∀ s : Fin m, Measurable (valuePrefix s) := fun s ↦
    Measurable.of_eval fun _ ↦ by simp_rw [valuePrefix_apply]; exact measurable_pi_apply _
  refine (Finset.measurable_prod _ fun s _ ↦
    measurable_const.sub ((τ.measurable_stopProb s).comp (hvp s))).mul
    ((τ.measurable_stopProb t).comp (hvp t))

/-- Nonnegativity of `onlineStopProbAt τ z t`. -/
theorem onlineStopProbAt_nonneg {m : ℕ} (τ : OnlineStoppingRule m) (z : Fin m → ℝ)
    (t : Fin m) : 0 ≤ onlineStopProbAt τ z t := by
  rw [onlineStopProbAt_apply]
  exact mul_nonneg (Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (τ.stopProb_mem_Icc s _).2)
    (τ.stopProb_mem_Icc t _).1

/-- Total stopping probability `∑ t, onlineStopProbAt τ z t ≤ 1`. -/
theorem sum_onlineStopProbAt_le_one {m : ℕ} (τ : OnlineStoppingRule m) (z : Fin m → ℝ) :
    ∑ t : Fin m, onlineStopProbAt τ z t ≤ 1 := by
  have hpref : ∀ k : ℕ, k ≤ m →
      ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.1 < k), onlineStopProbAt τ z t =
        1 - ∏ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.1 < k),
          (1 - τ.stopProb t (valuePrefix t z)) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk; let t₀ : Fin m := ⟨k, hk⟩
        have hfilt_eq : Finset.univ.filter (fun t : Fin m ↦ t.1 < k + 1) =
            insert t₀ (Finset.univ.filter (fun t : Fin m ↦ t.1 < k)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, t₀]; omega
        have ht₀_not : t₀ ∉ Finset.univ.filter (fun t : Fin m ↦ t.1 < k) := by simp [t₀]
        have hlt_eq :
            Finset.univ.filter (· < t₀) = Finset.univ.filter (fun t : Fin m ↦ t.1 < k) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, t₀]
        rw [hfilt_eq, Finset.sum_insert ht₀_not, Finset.prod_insert ht₀_not, ih (by omega),
          onlineStopProbAt_apply, hlt_eq]; ring
  have hall : Finset.univ.filter (fun t : Fin m ↦ t.1 < m) = Finset.univ := by
    ext t; exact ⟨fun _ ↦ Finset.mem_univ t, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, t.2⟩⟩
  have hsum_eq : ∑ t : Fin m, onlineStopProbAt τ z t =
      1 - ∏ t : Fin m, (1 - τ.stopProb t (valuePrefix t z)) := by
    simpa only [hall] using hpref m le_rfl
  rw [hsum_eq]
  have hprod_nn : 0 ≤ ∏ t : Fin m, (1 - τ.stopProb t (valuePrefix t z)) :=
    Finset.prod_nonneg fun t _ ↦ sub_nonneg.mpr (τ.stopProb_mem_Icc t _).2
  linarith

/-- Pointwise bound `onlineStopProbAt τ z t ≤ 1`. -/
theorem onlineStopProbAt_le_one {m : ℕ} (τ : OnlineStoppingRule m) (z : Fin m → ℝ)
    (t : Fin m) : onlineStopProbAt τ z t ≤ 1 :=
  (Finset.single_le_sum (fun s _ ↦ onlineStopProbAt_nonneg τ z s) (Finset.mem_univ t)).trans
    (sum_onlineStopProbAt_le_one τ z)

/-- Integrability of `onlineStoppedRewardOn τ` under an admissible product instance. -/
theorem integrable_onlineStoppedRewardOn {m : ℕ} (τ : OnlineStoppingRule m)
    {ψ : Fin m → Measure ℝ} (hψ : IsAdmissibleProductInstance m ψ) :
    Integrable (onlineStoppedRewardOn τ) (Measure.pi ψ) := by
  have hψ' := isAdmissibleProductInstance_iff.mp hψ
  have hprob : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := fun i ↦ (hψ' i).1.isProbabilityMeasure
  have hmeas : Measurable (onlineStoppedRewardOn τ) := by
    simp_rw [onlineStoppedRewardOn_def]
    exact Finset.measurable_sum _ fun t _ ↦
      (measurable_pi_apply t).mul (measurable_onlineStopProbAt τ t)
  have hint_sum : Integrable (fun z : Fin m → ℝ ↦ ∑ t : Fin m, z t) (Measure.pi ψ) :=
    integrable_finsetSum Finset.univ fun t _ ↦
      integrable_eval_pi hprob (fun j ↦ (hψ' j).2.integrable_id) t
  refine hint_sum.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_pi (fun i ↦ (hψ' i).1)] with z hz
  rw [Real.norm_eq_abs, onlineStoppedRewardOn_apply,
    abs_of_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hz t) (onlineStopProbAt_nonneg _ z t))]
  exact Finset.sum_le_sum fun t _ ↦ mul_le_of_le_one_right (hz t) (onlineStopProbAt_le_one _ z t)

/-! ### Cardinal Secretary Bounds and Robust Guarantee Helpers -/

/-- Measurability of `x ↦ secretaryStopProbAt π σ x t`. -/
theorem measurable_secretaryStopProbAt {m : ℕ} (π : CardinalSecretaryRule m)
    (σ : Equiv.Perm (Fin m)) (t : Fin m) :
    Measurable (fun x : Fin m → ℝ ↦ secretaryStopProbAt π σ x t) := by
  have hhist (s : Fin m) : Measurable (fun x : Fin m → ℝ ↦ secretaryHistory m s σ x) :=
    Measurable.of_eval fun _ ↦ measurable_const.prodMk (measurable_pi_apply _)
  simp_rw [secretaryStopProbAt_apply]
  refine (Finset.measurable_prod _ fun s _ ↦
    measurable_const.sub ((π.measurable_stopProb s).comp (hhist s))).mul
    ((π.measurable_stopProb t).comp (hhist t))

/-- Nonnegativity of `secretaryStopProbAt π σ x t`. -/
theorem secretaryStopProbAt_nonneg {m : ℕ} (π : CardinalSecretaryRule m)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) (t : Fin m) :
    0 ≤ secretaryStopProbAt π σ x t := by
  rw [secretaryStopProbAt_apply]
  exact mul_nonneg (Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (π.stopProb_mem_Icc s _).2)
    (π.stopProb_mem_Icc t _).1

/-- Total stopping probability `∑ t, secretaryStopProbAt π σ x t ≤ 1`. -/
theorem sum_secretaryStopProbAt_le_one {m : ℕ} (π : CardinalSecretaryRule m)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) :
    ∑ t : Fin m, secretaryStopProbAt π σ x t ≤ 1 := by
  have hpref : ∀ k : ℕ, k ≤ m →
      ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.1 < k), secretaryStopProbAt π σ x t =
        1 - ∏ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.1 < k),
          (1 - π.stopProb t (secretaryHistory m t σ x)) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk; let t₀ : Fin m := ⟨k, hk⟩
        have hfilt_eq : Finset.univ.filter (fun t : Fin m ↦ t.1 < k + 1) =
            insert t₀ (Finset.univ.filter (fun t : Fin m ↦ t.1 < k)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, t₀]; omega
        have ht₀_not : t₀ ∉ Finset.univ.filter (fun t : Fin m ↦ t.1 < k) := by simp [t₀]
        have hlt_eq :
            Finset.univ.filter (· < t₀) = Finset.univ.filter (fun t : Fin m ↦ t.1 < k) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, t₀]
        rw [hfilt_eq, Finset.sum_insert ht₀_not, Finset.prod_insert ht₀_not, ih (by omega),
          secretaryStopProbAt_apply, hlt_eq]; ring
  have hall : Finset.univ.filter (fun t : Fin m ↦ t.1 < m) = Finset.univ := by
    ext t; exact ⟨fun _ ↦ Finset.mem_univ t, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, t.2⟩⟩
  have hsum_eq : ∑ t : Fin m, secretaryStopProbAt π σ x t =
      1 - ∏ t : Fin m, (1 - π.stopProb t (secretaryHistory m t σ x)) := by
    simpa only [hall] using hpref m le_rfl
  rw [hsum_eq]
  have hprod_nn : 0 ≤ ∏ t : Fin m, (1 - π.stopProb t (secretaryHistory m t σ x)) :=
    Finset.prod_nonneg fun t _ ↦ sub_nonneg.mpr (π.stopProb_mem_Icc t _).2
  linarith

/-- Pointwise upper bound `secretaryStopProbAt π σ x t ≤ 1`. -/
theorem secretaryStopProbAt_le_one {m : ℕ} (π : CardinalSecretaryRule m)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) (t : Fin m) :
    secretaryStopProbAt π σ x t ≤ 1 :=
  (Finset.single_le_sum (fun s _ ↦ secretaryStopProbAt_nonneg π σ x s)
    (Finset.mem_univ t)).trans (sum_secretaryStopProbAt_le_one π σ x)

/-- Pointwise `[0, 1]` membership `secretaryStopProbAt π σ x t ∈ [0, 1]`. -/
theorem secretaryStopProbAt_mem_Icc {m : ℕ} (π : CardinalSecretaryRule m)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) (t : Fin m) :
    secretaryStopProbAt π σ x t ∈ Icc 0 1 :=
  ⟨secretaryStopProbAt_nonneg π σ x t, secretaryStopProbAt_le_one π σ x t⟩

/-- Measurability of `cardinalSecretarySuccessOn π`. -/
theorem cardinalSecretarySuccessOn_measurable {m : ℕ} (π : CardinalSecretaryRule m) :
    Measurable (cardinalSecretarySuccessOn π) := by
  have happly : cardinalSecretarySuccessOn π = fun x ↦
      ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin m), ∑ t : Fin m,
          if (∀ j : Fin m, x j ≤ x (σ t)) then secretaryStopProbAt π σ x t else 0 :=
    funext (cardinalSecretarySuccessOn_apply π)
  rw [happly]
  refine Measurable.const_mul (Finset.measurable_sum _ fun σ _ ↦
    Finset.measurable_sum _ fun t _ ↦ ?_) _
  have hset : MeasurableSet {x : Fin m → ℝ | ∀ j : Fin m, x j ≤ x (σ t)} := by
    have heq : {x : Fin m → ℝ | ∀ j : Fin m, x j ≤ x (σ t)} =
        ⋂ j : Fin m, {x : Fin m → ℝ | x j ≤ x (σ t)} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply (σ t))
  exact Measurable.ite hset (measurable_secretaryStopProbAt π σ t) measurable_const

/-- Pointwise `[0, 1]` membership `cardinalSecretarySuccessOn π x ∈ [0, 1]`. -/
theorem cardinalSecretarySuccessOn_mem_Icc {m : ℕ} (π : CardinalSecretaryRule m)
    (x : Fin m → ℝ) : cardinalSecretarySuccessOn π x ∈ Icc 0 1 := by
  rw [cardinalSecretarySuccessOn_apply]
  let K : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  constructor
  · refine mul_nonneg (inv_nonneg.mpr hK_pos.le)
      (Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun t _ ↦ ?_)
    split_ifs
    · exact secretaryStopProbAt_nonneg π σ x t
    · exact le_rfl
  · have hsum : ∑ σ : Equiv.Perm (Fin m), ∑ t : Fin m,
        (if (∀ j : Fin m, x j ≤ x (σ t)) then secretaryStopProbAt π σ x t else 0) ≤ K := by
      calc ∑ σ : Equiv.Perm (Fin m), ∑ t : Fin m,
            (if (∀ j : Fin m, x j ≤ x (σ t)) then secretaryStopProbAt π σ x t else 0)
          ≤ ∑ σ : Equiv.Perm (Fin m), ∑ t : Fin m, secretaryStopProbAt π σ x t :=
            Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun t _ ↦ by
              split_ifs
              · exact le_rfl
              · exact secretaryStopProbAt_nonneg π σ x t
        _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℝ) :=
            Finset.sum_le_sum fun σ _ ↦ sum_secretaryStopProbAt_le_one π σ x
        _ = K := by simp [K]
    calc K⁻¹ * ∑ σ : Equiv.Perm (Fin m), ∑ t : Fin m,
          (if (∀ j : Fin m, x j ≤ x (σ t)) then secretaryStopProbAt π σ x t else 0)
        ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)
      _ = 1 := inv_mul_cancel₀ hK_pos.ne'

/-- Integrability of `cardinalSecretarySuccessOn π` on any product of probability measures. -/
theorem integrable_cardinalSecretarySuccessOn_pi {m : ℕ} (π : CardinalSecretaryRule m)
    {ψ : Fin m → Measure ℝ} (hψ : ∀ i : Fin m, IsProbabilityMeasure (ψ i)) :
    Integrable (cardinalSecretarySuccessOn π) (Measure.pi ψ) := by
  have _ : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := hψ
  refine Integrable.of_bound (cardinalSecretarySuccessOn_measurable π).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hmem := cardinalSecretarySuccessOn_mem_Icc π x
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- Nonnegativity `0 ≤ cardinalSecretarySuccessProb π ψ`. -/
theorem cardinalSecretarySuccessProb_nonneg {m : ℕ} (π : CardinalSecretaryRule m)
    (ψ : Fin m → Measure ℝ) : 0 ≤ cardinalSecretarySuccessProb π ψ := by
  rw [cardinalSecretarySuccessProb_apply]
  exact integral_nonneg fun x ↦ (cardinalSecretarySuccessOn_mem_Icc π x).1

/-- Upper bound `cardinalSecretarySuccessProb π ψ ≤ 1` for probability profiles `ψ`. -/
theorem cardinalSecretarySuccessProb_le_one {m : ℕ} (π : CardinalSecretaryRule m)
    {ψ : Fin m → Measure ℝ} (hψ : ∀ i : Fin m, IsProbabilityMeasure (ψ i)) :
    cardinalSecretarySuccessProb π ψ ≤ 1 := by
  have _ : ∀ i : Fin m, IsProbabilityMeasure (ψ i) := hψ
  rw [cardinalSecretarySuccessProb_apply]
  calc ∫ x, cardinalSecretarySuccessOn π x ∂Measure.pi ψ
      ≤ ∫ _ : Fin m → ℝ, (1 : ℝ) ∂Measure.pi ψ :=
        integral_mono (integrable_cardinalSecretarySuccessOn_pi π hψ) (integrable_const _)
          fun x ↦ (cardinalSecretarySuccessOn_mem_Icc π x).2
    _ = 1 := by simp

/-- Bounds `cardinalSecretarySuccessProb π ψ ∈ [0, 1]` for probability profiles `ψ`. -/
theorem cardinalSecretarySuccessProb_mem_Icc {m : ℕ} (π : CardinalSecretaryRule m)
    {ψ : Fin m → Measure ℝ} (hψ : ∀ i : Fin m, IsProbabilityMeasure (ψ i)) :
    cardinalSecretarySuccessProb π ψ ∈ Icc 0 1 :=
  ⟨cardinalSecretarySuccessProb_nonneg π ψ, cardinalSecretarySuccessProb_le_one π hψ⟩

/-- The Dirac measure at `0` is an admissible i.i.d. distribution. -/
theorem isAdmissibleIIDInstance_dirac_zero : IsAdmissibleIIDInstance (Measure.dirac 0) := by
  refine isAdmissibleIIDInstance_iff.mpr ⟨isNonnegDist_iff.mpr ⟨inferInstance, ?_⟩,
    hasAllMoments_iff.mpr fun _ ↦ integrable_dirac (by simp)⟩
  simp [Measure.dirac_apply' _ measurableSet_Iio]

/-- The constant Dirac-at-`0` profile is an admissible product instance on `Fin m`. -/
theorem isAdmissibleProductInstance_dirac_zero (m : ℕ) :
    IsAdmissibleProductInstance m (fun _ : Fin m ↦ Measure.dirac 0) :=
  isAdmissibleIIDInstance_dirac_zero.isAdmissibleProductInstance_const m

/-- The set of moment-based secretary success probabilities over admissible product instances is
bounded below by `0`. -/
theorem bddBelow_momentSecretarySuccessProb_set {m : ℕ} (pol : MomentBasedSecretaryPolicy m) :
    BddBelow {momentSecretarySuccessProb pol ψ | (ψ : Fin m → Measure ℝ)
      (_ : IsAdmissibleProductInstance m ψ)} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ψ, _, rfl⟩
  exact cardinalSecretarySuccessProb_nonneg _ _

/-- The set of i.i.d. moment-based secretary success probabilities over admissible common
distributions is bounded below by `0`. -/
theorem bddBelow_momentIIDSecretarySuccessProb_set {m : ℕ}
    (pol : MomentBasedIIDSecretaryPolicy m) :
    BddBelow {momentIIDSecretarySuccessProb pol μ | (μ : Measure ℝ)
      (_ : IsAdmissibleIIDInstance μ)} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨μ, _, rfl⟩
  exact cardinalSecretarySuccessProb_nonneg _ _

/-- Any admissible product instance upper-bounds `robustSecretaryGuarantee pol`. -/
theorem robustSecretaryGuarantee_le_momentSecretarySuccessProb {m : ℕ}
    (pol : MomentBasedSecretaryPolicy m) {ψ : Fin m → Measure ℝ}
    (hψ : IsAdmissibleProductInstance m ψ) :
    robustSecretaryGuarantee pol ≤ momentSecretarySuccessProb pol ψ := by
  rw [robustSecretaryGuarantee_apply]
  exact csInf_le (bddBelow_momentSecretarySuccessProb_set pol) ⟨ψ, hψ, rfl⟩

/-- Any admissible common distribution upper-bounds `robustIIDSecretaryGuarantee pol`. -/
theorem robustIIDSecretaryGuarantee_le_momentIIDSecretarySuccessProb {m : ℕ}
    (pol : MomentBasedIIDSecretaryPolicy m) {μ : Measure ℝ}
    (hμ : IsAdmissibleIIDInstance μ) :
    robustIIDSecretaryGuarantee pol ≤ momentIIDSecretarySuccessProb pol μ := by
  rw [robustIIDSecretaryGuarantee_apply]
  exact csInf_le (bddBelow_momentIIDSecretarySuccessProb_set pol) ⟨μ, hμ, rfl⟩

/-- Nonnegativity `0 ≤ robustSecretaryGuarantee pol`. -/
theorem robustSecretaryGuarantee_nonneg {m : ℕ} (pol : MomentBasedSecretaryPolicy m) :
    0 ≤ robustSecretaryGuarantee pol := by
  rw [robustSecretaryGuarantee_apply]
  refine le_csInf ⟨_, _, isAdmissibleProductInstance_dirac_zero m, rfl⟩ ?_
  rintro _ ⟨ψ, _, rfl⟩
  exact cardinalSecretarySuccessProb_nonneg _ _

/-- Upper bound `robustSecretaryGuarantee pol ≤ 1`. -/
theorem robustSecretaryGuarantee_le_one {m : ℕ} (pol : MomentBasedSecretaryPolicy m) :
    robustSecretaryGuarantee pol ≤ 1 :=
  (robustSecretaryGuarantee_le_momentSecretarySuccessProb pol
    (isAdmissibleProductInstance_dirac_zero m)).trans
    (cardinalSecretarySuccessProb_le_one _ fun _ ↦
      isAdmissibleIIDInstance_dirac_zero.isProbabilityMeasure)

/-- Nonnegativity `0 ≤ robustIIDSecretaryGuarantee pol`. -/
theorem robustIIDSecretaryGuarantee_nonneg {m : ℕ} (pol : MomentBasedIIDSecretaryPolicy m) :
    0 ≤ robustIIDSecretaryGuarantee pol := by
  rw [robustIIDSecretaryGuarantee_apply]
  refine le_csInf ⟨_, _, isAdmissibleIIDInstance_dirac_zero, rfl⟩ ?_
  rintro _ ⟨μ, _, rfl⟩
  exact cardinalSecretarySuccessProb_nonneg _ _

/-- Upper bound `robustIIDSecretaryGuarantee pol ≤ 1`. -/
theorem robustIIDSecretaryGuarantee_le_one {m : ℕ} (pol : MomentBasedIIDSecretaryPolicy m) :
    robustIIDSecretaryGuarantee pol ≤ 1 :=
  (robustIIDSecretaryGuarantee_le_momentIIDSecretarySuccessProb pol
    isAdmissibleIIDInstance_dirac_zero).trans
    (cardinalSecretarySuccessProb_le_one _ fun _ ↦
      isAdmissibleIIDInstance_dirac_zero.isProbabilityMeasure)

/-- `range (robustSecretaryGuarantee (m := m))` is bounded above by `1`. -/
theorem bddAbove_range_robustSecretaryGuarantee (m : ℕ) :
    BddAbove (range (robustSecretaryGuarantee (m := m))) :=
  ⟨1, by rintro _ ⟨pol, rfl⟩; exact robustSecretaryGuarantee_le_one pol⟩

/-- `range (robustIIDSecretaryGuarantee (m := m))` is bounded above by `1`. -/
theorem bddAbove_range_robustIIDSecretaryGuarantee (m : ℕ) :
    BddAbove (range (robustIIDSecretaryGuarantee (m := m))) :=
  ⟨1, by rintro _ ⟨pol, rfl⟩; exact robustIIDSecretaryGuarantee_le_one pol⟩

/-- Pointwise lower bound `robustSecretaryGuarantee pol ≤ optRobustSecretaryValue m`. -/
theorem robustSecretaryGuarantee_le_optRobustSecretaryValue {m : ℕ}
    (pol : MomentBasedSecretaryPolicy m) :
    robustSecretaryGuarantee pol ≤ optRobustSecretaryValue m := by
  rw [optRobustSecretaryValue_apply]
  exact le_csSup (bddAbove_range_robustSecretaryGuarantee m) ⟨pol, rfl⟩

/-- Pointwise lower bound `robustIIDSecretaryGuarantee pol ≤ optRobustIIDSecretaryValue m`. -/
theorem robustIIDSecretaryGuarantee_le_optRobustIIDSecretaryValue {m : ℕ}
    (pol : MomentBasedIIDSecretaryPolicy m) :
    robustIIDSecretaryGuarantee pol ≤ optRobustIIDSecretaryValue m := by
  rw [optRobustIIDSecretaryValue_apply]
  exact le_csSup (bddAbove_range_robustIIDSecretaryGuarantee m) ⟨pol, rfl⟩

/-- Restricting a general moment-based secretary policy `pol` to constant moment profiles yields
an i.i.d. policy whose robust guarantee upper-bounds `robustSecretaryGuarantee pol`. -/
theorem robustSecretaryGuarantee_le_robustIID {m : ℕ}
    (pol : MomentBasedSecretaryPolicy m) :
    robustSecretaryGuarantee pol ≤ robustIIDSecretaryGuarantee (fun s ↦ pol (fun _ ↦ s)) := by
  rw [robustIIDSecretaryGuarantee_apply]
  refine le_csInf ⟨_, _, isAdmissibleIIDInstance_dirac_zero, rfl⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  rw [momentIIDSecretarySuccessProb_apply]
  exact (robustSecretaryGuarantee_le_momentSecretarySuccessProb pol
    (hμ.isAdmissibleProductInstance_const m)).trans_eq (by rw [momentSecretarySuccessProb_apply])

/-- The optimal robust secretary value in the independent model is at most the optimal robust
value in the i.i.d. model. -/
theorem optRobustSecretaryValue_le_optRobustIIDSecretaryValue (m : ℕ) :
    optRobustSecretaryValue m ≤ optRobustIIDSecretaryValue m := by
  rw [optRobustSecretaryValue_apply]
  refine csSup_le ⟨_, ⟨fun _ ↦ ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const,
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩, rfl⟩⟩ ?_
  rintro _ ⟨pol, rfl⟩
  exact (robustSecretaryGuarantee_le_robustIID pol).trans
    (robustIIDSecretaryGuarantee_le_optRobustIIDSecretaryValue _)

end Papers.arxiv_2609_31090
