module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Vincent Lubenia, Taposh Banerjee,
   "Robust Quickest Change Detection with Cost-Efficient Experiment Design and Unknown
   Post-Change Model", arXiv:2610.16055 (v1), https://arxiv.org/abs/2610.16055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Stopping
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Problem Formulation for Robust Multi-Experiment Quickest Change Detection

This module formalizes the problem setup from Section 2 and the opening of Section 3 of
Lubenia and Banerjee, *Robust Quickest Change Detection with Cost-Efficient Experiment Design
and Unknown Post-Change Model* (`arXiv:2610.16055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16055».StochBounded`, `Papers.«arxiv-2610.16055».StochBoundedRV`,
  `Papers.«arxiv-2610.16055».HasLeastFavorableLaw` — stochastic lower boundedness and least
  favorable laws (LFLs) for unknown post-change uncertainty sets (`\label{def:stoch-bdd}`,
  `\label{def:stoch-bdd-law}`).
* `Papers.«arxiv-2610.16055».ExpSample`, `Papers.«arxiv-2610.16055».ExpAction`,
  `Papers.«arxiv-2610.16055».obsAt`, `Papers.«arxiv-2610.16055».infoFiltrationSeq`,
  `Papers.«arxiv-2610.16055».infoFiltration`, `Papers.«arxiv-2610.16055».Policy` — sequential
  multi-experiment sample space, causal observation filtration, and admissible stopping/control
  policies.
* `Papers.«arxiv-2610.16055».preStepMeasure`, `Papers.«arxiv-2610.16055».preLaw`,
  `Papers.«arxiv-2610.16055».changeLaw`, `Papers.«arxiv-2610.16055».changeLaw_trim_eq_preLaw`,
  `Papers.«arxiv-2610.16055».indep_tail_infoFiltration` — pre-change and change-point product
  measures, pre-change agreement on the causal history, and post-change tail independence.
* `Papers.«arxiv-2610.16055».arlfa`, `Papers.«arxiv-2610.16055».essSupCondLIntegral`,
  `Papers.«arxiv-2610.16055».wadd`, `Papers.«arxiv-2610.16055».por`,
  `Papers.«arxiv-2610.16055».IsAdmissible`, `Papers.«arxiv-2610.16055».RobustQCDModel` — Lorden's
  WADD, ARLFA, pre-change observation ratio (POR), constrained minimax problem, and standing
  assumptions.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2610_16055

/-! ### Stochastic Boundedness and Least Favorable Laws -/

section StochasticBoundedness

/-- A Borel measure `ν` on `ℝ` is stochastically bounded below by `μ` (`μ ≺ ν`) when
`μ [t, ∞) ≤ ν [t, ∞)` for every `t : ℝ`. -/
def StochBounded (μ ν : Measure ℝ) : Prop :=
  ∀ t : ℝ, μ (Set.Ici t) ≤ ν (Set.Ici t)

/-- Definitional unfolding of `StochBounded`. -/
theorem stochBounded_def (μ ν : Measure ℝ) :
    StochBounded μ ν = ∀ t : ℝ, μ (Set.Ici t) ≤ ν (Set.Ici t) := by
  rw [StochBounded]

/-- Characterization of `StochBounded` via upper-tail inequalities. -/
@[simp]
theorem stochBounded_iff (μ ν : Measure ℝ) :
    StochBounded μ ν ↔ ∀ t : ℝ, μ (Set.Ici t) ≤ ν (Set.Ici t) := by
  rw [StochBounded]

/-- Upper-tail inequality extracted from `StochBounded`. -/
theorem StochBounded.measure_Ici_le {μ ν : Measure ℝ} (h : StochBounded μ ν) (t : ℝ) :
    μ (Set.Ici t) ≤ ν (Set.Ici t) :=
  (stochBounded_iff μ ν).mp h t

/-- Reflexivity of `StochBounded`. -/
theorem StochBounded.refl (μ : Measure ℝ) : StochBounded μ μ :=
  (stochBounded_iff μ μ).mpr fun _ ↦ le_rfl

/-- Transitivity of `StochBounded`. -/
theorem StochBounded.trans {μ ν ρ : Measure ℝ}
    (h₁ : StochBounded μ ν) (h₂ : StochBounded ν ρ) : StochBounded μ ρ :=
  (stochBounded_iff μ ρ).mpr fun t ↦ (h₁.measure_Ici_le t).trans (h₂.measure_Ici_le t)

/-- For Borel probability measures on `ℝ`, `StochBounded` coincides with first-order stochastic
dominance `IsStochasticallyDominated`. -/
theorem stochBounded_iff_isStochasticallyDominated (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    StochBounded μ ν ↔ ProbabilityTheory.IsStochasticallyDominated μ ν :=
  (stochBounded_iff μ ν).trans (ProbabilityTheory.isStochasticallyDominated_iff_Ici_le μ ν).symm

/-- Conversion from `StochBounded` to `IsStochasticallyDominated` for probability measures. -/
theorem StochBounded.isStochasticallyDominated {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : StochBounded μ ν) :
    ProbabilityTheory.IsStochasticallyDominated μ ν :=
  (stochBounded_iff_isStochasticallyDominated μ ν).mp h

/-- Real-valued random variable `Z₂` under `P₂` is stochastically bounded below by `Z₁` under
`P₁` (`Z₁ ≺ Z₂`) when the pushforward law `P₁.map Z₁` is stochastically bounded below by
`P₂.map Z₂`. -/
def StochBoundedRV {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (Z₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Z₂ : Ω₂ → ℝ) : Prop :=
  StochBounded (P₁.map Z₁) (P₂.map Z₂)

/-- Definitional unfolding of `StochBoundedRV`. -/
theorem stochBoundedRV_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (Z₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Z₂ : Ω₂ → ℝ) :
    StochBoundedRV P₁ Z₁ P₂ Z₂ = StochBounded (P₁.map Z₁) (P₂.map Z₂) := by
  rw [StochBoundedRV]

/-- Characterization of `StochBoundedRV` via upper-tail pushforward measures. -/
@[simp]
theorem stochBoundedRV_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (Z₁ : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Z₂ : Ω₂ → ℝ) :
    StochBoundedRV P₁ Z₁ P₂ Z₂ ↔ ∀ t : ℝ, (P₁.map Z₁) (Set.Ici t) ≤ (P₂.map Z₂) (Set.Ici t) := by
  rw [StochBoundedRV, stochBounded_iff]

/-- Characterization of `StochBoundedRV` via event probabilities `P₁ {ω | t ≤ Z₁ ω}`. -/
theorem stochBoundedRV_iff_preimage {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {Z₁ : Ω₁ → ℝ} {P₂ : Measure Ω₂} {Z₂ : Ω₂ → ℝ}
    (hZ₁ : AEMeasurable Z₁ P₁) (hZ₂ : AEMeasurable Z₂ P₂) :
    StochBoundedRV P₁ Z₁ P₂ Z₂ ↔ ∀ t : ℝ, P₁ {ω | t ≤ Z₁ ω} ≤ P₂ {ω | t ≤ Z₂ ω} := by
  simp only [stochBoundedRV_iff, Measure.map_apply_of_aemeasurable hZ₁ measurableSet_Ici,
    Measure.map_apply_of_aemeasurable hZ₂ measurableSet_Ici]
  rfl

/-- A family of probability laws `𝒢` has a least favorable law (LFL) `Gbar` with respect to a
statistic `φ : α → ℝ` (instantiated in the paper as the LFL log-likelihood ratio
`MeasureTheory.llr Gbar F`) when `Gbar ∈ 𝒢`, every member of `𝒢` is a probability measure, and
`Gbar.map φ` is stochastically dominated by `G.map φ` for all `G ∈ 𝒢`. -/
def HasLeastFavorableLaw {α : Type*} [MeasurableSpace α]
    (𝒢 : Set (Measure α)) (Gbar : Measure α) (φ : α → ℝ) : Prop :=
  Gbar ∈ 𝒢 ∧ IsProbabilityMeasure Gbar ∧ (∀ G ∈ 𝒢, IsProbabilityMeasure G) ∧
    ∀ G ∈ 𝒢, ProbabilityTheory.IsStochasticallyDominated (Gbar.map φ) (G.map φ)

/-- Definitional unfolding of `HasLeastFavorableLaw`. -/
theorem hasLeastFavorableLaw_def {α : Type*} [MeasurableSpace α]
    (𝒢 : Set (Measure α)) (Gbar : Measure α) (φ : α → ℝ) :
    HasLeastFavorableLaw 𝒢 Gbar φ =
      (Gbar ∈ 𝒢 ∧ IsProbabilityMeasure Gbar ∧ (∀ G ∈ 𝒢, IsProbabilityMeasure G) ∧
        ∀ G ∈ 𝒢, ProbabilityTheory.IsStochasticallyDominated (Gbar.map φ) (G.map φ)) := by
  rw [HasLeastFavorableLaw]

/-- Characterization of `HasLeastFavorableLaw`. -/
@[simp]
theorem hasLeastFavorableLaw_iff {α : Type*} [MeasurableSpace α]
    (𝒢 : Set (Measure α)) (Gbar : Measure α) (φ : α → ℝ) :
    HasLeastFavorableLaw 𝒢 Gbar φ ↔
      Gbar ∈ 𝒢 ∧ IsProbabilityMeasure Gbar ∧ (∀ G ∈ 𝒢, IsProbabilityMeasure G) ∧
        ∀ G ∈ 𝒢, ProbabilityTheory.IsStochasticallyDominated (Gbar.map φ) (G.map φ) := by
  rw [HasLeastFavorableLaw]

/-- Membership of the LFL in the uncertainty set. -/
theorem HasLeastFavorableLaw.mem {α : Type*} [MeasurableSpace α]
    {𝒢 : Set (Measure α)} {Gbar : Measure α} {φ : α → ℝ}
    (h : HasLeastFavorableLaw 𝒢 Gbar φ) : Gbar ∈ 𝒢 :=
  ((hasLeastFavorableLaw_iff 𝒢 Gbar φ).mp h).1

/-- The LFL is a probability measure. -/
theorem HasLeastFavorableLaw.isProbabilityMeasure_lfl {α : Type*} [MeasurableSpace α]
    {𝒢 : Set (Measure α)} {Gbar : Measure α} {φ : α → ℝ}
    (h : HasLeastFavorableLaw 𝒢 Gbar φ) : IsProbabilityMeasure Gbar :=
  ((hasLeastFavorableLaw_iff 𝒢 Gbar φ).mp h).2.1

/-- Every law in `𝒢` is a probability measure. -/
theorem HasLeastFavorableLaw.isProbabilityMeasure_mem {α : Type*} [MeasurableSpace α]
    {𝒢 : Set (Measure α)} {Gbar : Measure α} {φ : α → ℝ}
    (h : HasLeastFavorableLaw 𝒢 Gbar φ) {G : Measure α} (hG : G ∈ 𝒢) :
    IsProbabilityMeasure G :=
  ((hasLeastFavorableLaw_iff 𝒢 Gbar φ).mp h).2.2.1 G hG

/-- Stochastic dominance of `Gbar.map φ` by `G.map φ` for every `G ∈ 𝒢`. -/
theorem HasLeastFavorableLaw.isStochasticallyDominated {α : Type*} [MeasurableSpace α]
    {𝒢 : Set (Measure α)} {Gbar : Measure α} {φ : α → ℝ}
    (h : HasLeastFavorableLaw 𝒢 Gbar φ) {G : Measure α} (hG : G ∈ 𝒢) :
    ProbabilityTheory.IsStochasticallyDominated (Gbar.map φ) (G.map φ) :=
  ((hasLeastFavorableLaw_iff 𝒢 Gbar φ).mp h).2.2.2 G hG

/-- Upper-tail dominance `StochBounded (Gbar.map φ) (G.map φ)` for every `G ∈ 𝒢`. -/
theorem HasLeastFavorableLaw.stochBounded {α : Type*} [MeasurableSpace α]
    {𝒢 : Set (Measure α)} {Gbar : Measure α} {φ : α → ℝ}
    (h : HasLeastFavorableLaw 𝒢 Gbar φ) {G : Measure α} (hG : G ∈ 𝒢) :
    StochBounded (Gbar.map φ) (G.map φ) :=
  (stochBounded_iff _ _).mpr fun t ↦ (h.isStochasticallyDominated hG).measure_upperSet_le
    measurableSet_Ici (IsUpperSet.Ici t)

end StochasticBoundedness

/-! ### Multi-Experiment Sample Space, Causal Filtration, and Policies -/

section FiltrationAndPolicy

/-- Canonical sample space `ℕ → ∀ i : Fin m, 𝓧 i` of potential observations across all `m`
experiments, where 0-based index `k` corresponds to 1-based time `k + 1`. -/
abbrev ExpSample (m : ℕ) (𝓧 : Fin m → Type*) : Type _ :=
  ℕ → ∀ i : Fin m, 𝓧 i

/-- Definitional unfolding of `ExpSample`. -/
theorem expSample_def (m : ℕ) (𝓧 : Fin m → Type*) :
    ExpSample m 𝓧 = (ℕ → ∀ i : Fin m, 𝓧 i) :=
  rfl

/-- Experiment-selection action at a single step: `none` performs no experiment, and `some i`
performs experiment `i : Fin m`. -/
abbrev ExpAction (m : ℕ) : Type :=
  Option (Fin m)

/-- Definitional unfolding of `ExpAction`. -/
theorem expAction_def (m : ℕ) : ExpAction m = Option (Fin m) :=
  rfl

/-- Partial observation obtained at 0-based step `k` under control law `act`: `none` if no
experiment is chosen (`act k ω = none`), and `some ⟨i, ω k i⟩` if `act k ω = some i`. -/
def obsAt {m : ℕ} {𝓧 : Fin m → Type*}
    (act : ℕ → ExpSample m 𝓧 → ExpAction m) (k : ℕ) (ω : ExpSample m 𝓧) :
    Option ((i : Fin m) × 𝓧 i) :=
  match act k ω with
  | none => none
  | some i => some ⟨i, ω k i⟩

/-- Definitional unfolding of `obsAt`. -/
theorem obsAt_def {m : ℕ} {𝓧 : Fin m → Type*}
    (act : ℕ → ExpSample m 𝓧 → ExpAction m) (k : ℕ) (ω : ExpSample m 𝓧) :
    obsAt act k ω = match act k ω with
      | none => none
      | some i => some ⟨i, ω k i⟩ := by
  rw [obsAt]
  rfl

/-- Pointwise evaluation of `obsAt`. -/
@[simp]
theorem obsAt_apply {m : ℕ} {𝓧 : Fin m → Type*}
    (act : ℕ → ExpSample m 𝓧 → ExpAction m) (k : ℕ) (ω : ExpSample m 𝓧) :
    obsAt act k ω = match act k ω with
      | none => none
      | some i => some ⟨i, ω k i⟩ := by
  rw [obsAt]
  rfl

/-- When no experiment is selected at step `k`, `obsAt` returns `none`. -/
theorem obsAt_eq_none {m : ℕ} {𝓧 : Fin m → Type*}
    {act : ℕ → ExpSample m 𝓧 → ExpAction m} {k : ℕ} {ω : ExpSample m 𝓧}
    (h : act k ω = none) : obsAt act k ω = none := by
  simp [obsAt_apply, h]

/-- When experiment `i` is selected at step `k`, `obsAt` returns `some ⟨i, ω k i⟩`. -/
theorem obsAt_eq_some {m : ℕ} {𝓧 : Fin m → Type*}
    {act : ℕ → ExpSample m 𝓧 → ExpAction m} {k : ℕ} {ω : ExpSample m 𝓧} {i : Fin m}
    (h : act k ω = some i) : obsAt act k ω = some ⟨i, ω k i⟩ := by
  simp [obsAt_apply, h]

/-- Sequence of causal information σ-algebras `ℐₙ`: `ℐ₀ = ⊥` and
`ℐ_{n+1} = ℐₙ ⊔ σ(obsAt act n)`. -/
@[instance_reducible]
def infoFiltrationSeq {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (act : ℕ → ExpSample m 𝓧 → ExpAction m) :
    ℕ → MeasurableSpace (ExpSample m 𝓧) :=
  Nat.rec ⊥ fun n prev ↦
    prev ⊔ MeasurableSpace.comap (obsAt act n) inferInstance

/-- At time `0`, `infoFiltrationSeq act 0` is the trivial σ-algebra `⊥`. -/
@[simp]
theorem infoFiltrationSeq_zero {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (act : ℕ → ExpSample m 𝓧 → ExpAction m) :
    infoFiltrationSeq act 0 = ⊥ := by
  rw [infoFiltrationSeq]
  rfl

/-- Recursive step `infoFiltrationSeq act (n + 1) = infoFiltrationSeq act n ⊔ σ(obsAt act n)`. -/
@[simp]
theorem infoFiltrationSeq_succ {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (act : ℕ → ExpSample m 𝓧 → ExpAction m) (n : ℕ) :
    infoFiltrationSeq act (n + 1) =
      infoFiltrationSeq act n ⊔ MeasurableSpace.comap (obsAt act n) inferInstance := by
  rw [infoFiltrationSeq]
  rfl

/-- Definitional unfolding of `infoFiltrationSeq`. -/
theorem infoFiltrationSeq_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (act : ℕ → ExpSample m 𝓧 → ExpAction m) :
    infoFiltrationSeq act = Nat.rec ⊥ (fun n prev ↦
      prev ⊔ MeasurableSpace.comap (obsAt act n) inferInstance) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [infoFiltrationSeq_succ, ih]

private lemma measurable_sigmaMk_fin {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (i : Fin m) : Measurable (Sigma.mk i : 𝓧 i → (j : Fin m) × 𝓧 j) :=
  Measurable.of_le_map (iInf_le (fun j : Fin m ↦ MeasurableSpace.map (Sigma.mk j) inferInstance) i)

private lemma measurable_obsAt_of_measurable {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] {ℳ : MeasurableSpace (ExpSample m 𝓧)}
    {act : ℕ → ExpSample m 𝓧 → ExpAction m} {n : ℕ}
    (hact : Measurable[ℳ] (act n))
    (hcoord : ∀ i : Fin m, Measurable[ℳ] (fun ω : ExpSample m 𝓧 ↦ ω n i)) :
    Measurable[ℳ] (obsAt act n) := by
  classical
  intro S hS
  have hpre : (obsAt act n) ⁻¹' S =
      (if none ∈ S then (act n) ⁻¹' {none} else ∅) ∪
        ⋃ i : Fin m, (act n) ⁻¹' {some i} ∩
          (fun ω : ExpSample m 𝓧 ↦ ω n i) ⁻¹'
            ((fun x : 𝓧 i ↦ (some ⟨i, x⟩ : Option ((j : Fin m) × 𝓧 j))) ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage, obsAt_apply, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    cases h : act n ω with
    | none =>
      by_cases hnone : none ∈ S <;> simp [h, hnone]
    | some i =>
      by_cases hnone : none ∈ S <;> simp [h, hnone]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hact Option.measurableSet_none
    · exact MeasurableSet.empty
  · refine MeasurableSet.iUnion fun i ↦ ?_
    have hsome_i : MeasurableSet ({some i} : Set (ExpAction m)) := by
      simpa using
        Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton i)
    exact MeasurableSet.inter (hact hsome_i)
      (hcoord i ((Option.measurable_some.comp (measurable_sigmaMk_fin i)) hS))

/-- Under a causal control law `act`, the information σ-algebra `infoFiltrationSeq act n` is
contained in the cylinder σ-algebra generated by coordinates strictly before step `n`. -/
theorem infoFiltrationSeq_le_prefix {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    {act : ℕ → ExpSample m 𝓧 → ExpAction m}
    (hact : ∀ k, Measurable[infoFiltrationSeq act k] (act k)) (n : ℕ) :
    infoFiltrationSeq act n ≤
      ⨆ (k : ℕ) (_ : k < n),
        MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance := by
  induction n with
  | zero =>
    rw [infoFiltrationSeq_zero]
    exact bot_le
  | succ n ih =>
    rw [infoFiltrationSeq_succ]
    have hprefix_mono :
        (⨆ (k : ℕ) (_ : k < n),
          MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance) ≤
        (⨆ (k : ℕ) (_ : k < n + 1),
          MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance) :=
      iSup₂_mono' fun k hk ↦ ⟨k, Nat.lt_succ_of_lt hk, le_rfl⟩
    refine sup_le (ih.trans hprefix_mono) ?_
    have hcoord_n :
        Measurable[⨆ (k : ℕ) (_ : k < n + 1),
          MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance]
          (fun ω : ExpSample m 𝓧 ↦ ω n) := by
      refine Measurable.of_comap_le ?_
      exact le_iSup₂ (f := fun (k : ℕ) (_ : k < n + 1) ↦
        MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance) n (Nat.lt_succ_self n)
    have hobs :
        Measurable[⨆ (k : ℕ) (_ : k < n + 1),
          MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance]
          (obsAt act n) :=
      measurable_obsAt_of_measurable ((hact n).mono (ih.trans hprefix_mono) le_rfl)
        fun i ↦ (measurable_pi_apply i).comp hcoord_n
    exact hobs.comap_le

/-- Causal information filtration `Filtration ℕ (MeasurableSpace (ExpSample m 𝓧))` generated by
a causal experiment-selection rule `act`. -/
def infoFiltration {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (act : ℕ → ExpSample m 𝓧 → ExpAction m)
    (hact : ∀ k, Measurable[infoFiltrationSeq act k] (act k)) :
    Filtration ℕ (inferInstance : MeasurableSpace (ExpSample m 𝓧)) where
  seq := infoFiltrationSeq act
  mono' := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  le' n := (infoFiltrationSeq_le_prefix hact n).trans <| iSup₂_le fun k _ ↦
    (measurable_pi_apply k).comap_le

/-- Evaluation of `infoFiltration` at time `n`. -/
@[simp]
theorem infoFiltration_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (act : ℕ → ExpSample m 𝓧 → ExpAction m)
    (hact : ∀ k, Measurable[infoFiltrationSeq act k] (act k)) (n : ℕ) :
    infoFiltration act hact n = infoFiltrationSeq act n := by
  rw [infoFiltration]

/-- Prefix measurability bound for `infoFiltration`. -/
theorem infoFiltration_le_prefix {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (act : ℕ → ExpSample m 𝓧 → ExpAction m)
    (hact : ∀ k, Measurable[infoFiltrationSeq act k] (act k)) (n : ℕ) :
    infoFiltration act hact n ≤
      ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance := by
  rw [infoFiltration_apply]
  exact infoFiltrationSeq_le_prefix hact n

/-- A sequential experiment-selection and stopping policy `Ψ = (τ, φ₀, φ₁, ...)` taking at least
one observation (`1 ≤ τ`). -/
structure Policy (m : ℕ) (𝓧 : Fin m → Type*) [∀ i, MeasurableSpace (𝓧 i)] where
  /-- Experiment-selection control law `φ_k` at 0-based step `k`. -/
  act : ℕ → ExpSample m 𝓧 → ExpAction m
  /-- Causality: `act k` is measurable with respect to the information available before step `k`. -/
  act_measurable : ∀ k, Measurable[infoFiltrationSeq act k] (act k)
  /-- Change-declaration stopping time `τ : ExpSample m 𝓧 → WithTop ℕ`. -/
  stopTime : ExpSample m 𝓧 → WithTop ℕ
  /-- At least one step elapses before stopping (`τ ≥ 1`). -/
  one_le_stopTime : ∀ ω, 1 ≤ stopTime ω
  /-- `stopTime` is a stopping time with respect to the causal information filtration. -/
  isStoppingTime : IsStoppingTime (infoFiltration act act_measurable) stopTime

/-- Causal information filtration attached to a policy `ψ`. -/
def Policy.infoFiltration {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) : Filtration ℕ (inferInstance : MeasurableSpace (ExpSample m 𝓧)) :=
  Papers.arxiv_2610_16055.infoFiltration ψ.act ψ.act_measurable

/-- Evaluation of `ψ.infoFiltration` at step `n`. -/
@[simp]
theorem Policy.infoFiltration_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (n : ℕ) :
    ψ.infoFiltration n = infoFiltrationSeq ψ.act n := by
  rw [Policy.infoFiltration, Papers.arxiv_2610_16055.infoFiltration_apply]

/-- `ψ.stopTime` is a stopping time with respect to `ψ.infoFiltration`. -/
@[simp]
theorem Policy.isStoppingTime_infoFiltration {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (ψ : Policy m 𝓧) :
    IsStoppingTime ψ.infoFiltration ψ.stopTime :=
  ψ.isStoppingTime

/-- Prefix bound for `ψ.infoFiltration`. -/
theorem Policy.infoFiltration_le_prefix {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (ψ : Policy m 𝓧) (n : ℕ) :
    ψ.infoFiltration n ≤
      ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (fun ω : ExpSample m 𝓧 ↦ ω k) inferInstance := by
  rw [Policy.infoFiltration_apply]
  exact infoFiltrationSeq_le_prefix ψ.act_measurable n

/-- Decision indicator `S_{k+1}^i ∈ {0, 1}` equal to `1` if `ψ` selects experiment `i` at 0-based
step `k`, and `0` otherwise. -/
def indicatorAt {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (k : ℕ) (i : Fin m) (ω : ExpSample m 𝓧) : ℝ :=
  if ψ.act k ω = some i then 1 else 0

/-- Definitional unfolding of `indicatorAt`. -/
theorem indicatorAt_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (k : ℕ) (i : Fin m) (ω : ExpSample m 𝓧) :
    indicatorAt ψ k i ω = if ψ.act k ω = some i then 1 else 0 := by
  rw [indicatorAt]

/-- Pointwise evaluation of `indicatorAt`. -/
@[simp]
theorem indicatorAt_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (k : ℕ) (i : Fin m) (ω : ExpSample m 𝓧) :
    indicatorAt ψ k i ω = if ψ.act k ω = some i then 1 else 0 := by
  rw [indicatorAt]

/-- Nonnegativity of `indicatorAt`. -/
theorem indicatorAt_nonneg {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (k : ℕ) (i : Fin m) (ω : ExpSample m 𝓧) :
    0 ≤ indicatorAt ψ k i ω := by
  simp only [indicatorAt_apply]
  split_ifs <;> norm_num

/-- Upper bound `indicatorAt ≤ 1`. -/
theorem indicatorAt_le_one {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (k : ℕ) (i : Fin m) (ω : ExpSample m 𝓧) :
    indicatorAt ψ k i ω ≤ 1 := by
  simp only [indicatorAt_apply]
  split_ifs <;> norm_num

/-- At most one experiment is performed at any step: `∑ i, S_{k+1}^i ≤ 1`. -/
theorem sum_indicatorAt_le_one {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (k : ℕ) (ω : ExpSample m 𝓧) :
    ∑ i : Fin m, indicatorAt ψ k i ω ≤ 1 := by
  simp only [indicatorAt_apply]
  cases h : ψ.act k ω with
  | none => simp
  | some j => simp

/-- `indicatorAt ψ k i` is measurable with respect to `ψ.infoFiltration k`. -/
theorem measurable_indicatorAt {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (k : ℕ) (i : Fin m) :
    Measurable[ψ.infoFiltration k] (indicatorAt ψ k i) := by
  have hsome_i : MeasurableSet ({some i} : Set (ExpAction m)) := by
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton i)
  have hfun : indicatorAt ψ k i = fun ω ↦ if ψ.act k ω = some i then (1 : ℝ) else 0 :=
    funext fun ω ↦ indicatorAt_def ψ k i ω
  rw [hfun]
  exact Measurable.ite (ψ.act_measurable k hsome_i) measurable_const measurable_const

/-- `indicatorAt ψ k i` is measurable with respect to the ambient sample σ-algebra. -/
theorem measurable_indicatorAt_ambient {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (k : ℕ) (i : Fin m) :
    Measurable (indicatorAt ψ k i) :=
  (measurable_indicatorAt ψ k i).mono (ψ.infoFiltration.le k) le_rfl

end FiltrationAndPolicy

/-! ### Pre-Change and Post-Change Probability Laws -/

section Laws

/-- Single-step product distribution across the `m` experiments under `F`. -/
noncomputable def preStepMeasure {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) : Measure (∀ i : Fin m, 𝓧 i) :=
  Measure.pi F

/-- Definitional unfolding of `preStepMeasure`. -/
theorem preStepMeasure_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) :
    preStepMeasure F = Measure.pi F := by
  rw [preStepMeasure]

/-- Evaluation of `preStepMeasure`. -/
@[simp]
theorem preStepMeasure_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) :
    preStepMeasure F = Measure.pi F := by
  rw [preStepMeasure]

instance instIsProbabilityMeasurePreStepMeasure {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] :
    IsProbabilityMeasure (preStepMeasure F) := by
  rw [preStepMeasure_def]
  infer_instance

/-- Pre-change product law `ℙ_∞` on `ExpSample m 𝓧` where no change ever occurs. -/
noncomputable def preLaw {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) : Measure (ExpSample m 𝓧) :=
  Measure.infinitePi fun _ ↦ preStepMeasure F

/-- Definitional unfolding of `preLaw`. -/
theorem preLaw_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) :
    preLaw F = Measure.infinitePi fun _ ↦ preStepMeasure F := by
  rw [preLaw]

/-- Evaluation of `preLaw`. -/
@[simp]
theorem preLaw_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) :
    preLaw F = Measure.infinitePi fun _ ↦ preStepMeasure F := by
  rw [preLaw]

instance instIsProbabilityMeasurePreLaw {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] :
    IsProbabilityMeasure (preLaw F) := by
  rw [preLaw_def]
  infer_instance

/-- Change-point product law `ℙ_ν^G` on `ExpSample m 𝓧` with pre-change law `F` for 1-based times
`k + 1 < ν` and post-change law `G` for `k + 1 ≥ ν`. -/
noncomputable def changeLaw {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i)) (ν : ℕ) : Measure (ExpSample m 𝓧) :=
  Measure.infinitePi fun k ↦ preStepMeasure (if k + 1 < ν then F else G)

/-- Definitional unfolding of `changeLaw`. -/
theorem changeLaw_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i)) (ν : ℕ) :
    changeLaw F G ν = Measure.infinitePi fun k ↦ preStepMeasure (if k + 1 < ν then F else G) := by
  rw [changeLaw]

/-- Evaluation of `changeLaw`. -/
@[simp]
theorem changeLaw_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i)) (ν : ℕ) :
    changeLaw F G ν = Measure.infinitePi fun k ↦ preStepMeasure (if k + 1 < ν then F else G) := by
  rw [changeLaw]

instance instIsProbabilityMeasureChangeLaw {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (F G : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (G i)] (ν : ℕ) :
    IsProbabilityMeasure (changeLaw F G ν) := by
  rw [changeLaw_def]
  let _ : ∀ k : ℕ, IsProbabilityMeasure (preStepMeasure (if k + 1 < ν then F else G)) :=
    fun k ↦ by split_ifs <;> infer_instance
  infer_instance

/-- When `ν = 1`, the change occurs immediately at time 1, so `changeLaw F G 1 = preLaw G`. -/
theorem changeLaw_one {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i)) :
    changeLaw F G 1 = preLaw G := by
  rw [changeLaw_def, preLaw_def]
  simp

/-- When `G = F`, `changeLaw F F ν = preLaw F`. -/
theorem changeLaw_same {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (ν : ℕ) :
    changeLaw F F ν = preLaw F := by
  rw [changeLaw_def, preLaw_def]
  simp

/-- For `ν ≥ 1`, `changeLaw F G ν` and `preLaw F` assign the same probability to every event `E`
measurable with respect to the causal information `ψ.infoFiltration (ν - 1)` available before
time `ν`. -/
theorem changeLaw_trim_eq_preLaw {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (G i)]
    (ψ : Policy m 𝓧) {ν : ℕ} (hν : 1 ≤ ν)
    {E : Set (ExpSample m 𝓧)} (hE : MeasurableSet[ψ.infoFiltration (ν - 1)] E) :
    changeLaw F G ν E = preLaw F E := by
  let Z : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
  have hprefix_le :
      ψ.infoFiltration (ν - 1) ≤ TauCeti.Probability.blockSigma Z (Set.Iio (ν - 1)) :=
    (ψ.infoFiltration_le_prefix (ν - 1)).trans <| iSup₂_le fun k hk ↦
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_Iio.mpr hk)).comap_le
  have hE_block : MeasurableSet[TauCeti.Probability.blockSigma Z (Set.Iio (ν - 1))] E :=
    hprefix_le E hE
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict] at hE_block
  rcases hE_block with ⟨B, hB, rfl⟩
  dsimp [Z]
  change (changeLaw F G ν) ((Set.Iio (ν - 1)).domRestrict ⁻¹' B) =
    (preLaw F) ((Set.Iio (ν - 1)).domRestrict ⁻¹' B)
  have hmeas_res :
      Measurable ((Set.Iio (ν - 1)).domRestrict :
        ExpSample m 𝓧 → ∀ k : Set.Iio (ν - 1), ∀ i : Fin m, 𝓧 i) :=
    Set.measurable_restrict (Set.Iio (ν - 1))
  let _ : ∀ k : ℕ, IsProbabilityMeasure (preStepMeasure (if k + 1 < ν then F else G)) :=
    fun k ↦ by split_ifs <;> infer_instance
  rw [← Measure.map_apply hmeas_res hB, ← Measure.map_apply hmeas_res hB,
    changeLaw_def, preLaw_def, Measure.infinitePi_map_restrict', Measure.infinitePi_map_restrict']
  congr 2
  funext k
  have hk : k.1 + 1 < ν := by
    have hk' : k.1 < ν - 1 := k.2
    omega
  simp [hk]

/-- Under `changeLaw F G ν` (`ν ≥ 1`), the post-change tail trajectory `ω ↦ (k ↦ ω (ν - 1 + k))`
is independent of the pre-change information σ-algebra `ψ.infoFiltration (ν - 1)` and has
distribution `preLaw G`. -/
theorem indep_tail_infoFiltration {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i))
    [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (G i)]
    (ψ : Policy m 𝓧) {ν : ℕ} (hν : 1 ≤ ν) :
    ProbabilityTheory.Indep (ψ.infoFiltration (ν - 1))
        (MeasurableSpace.comap (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (ν - 1 + k)) inferInstance)
        (changeLaw F G ν) ∧
      (changeLaw F G ν).map (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (ν - 1 + k)) = preLaw G := by
  let Z : ℕ → ExpSample m 𝓧 → ∀ i : Fin m, 𝓧 i := fun k ω ↦ ω k
  let Pstep : ℕ → Measure (∀ i : Fin m, 𝓧 i) :=
    fun k ↦ preStepMeasure (if k + 1 < ν then F else G)
  let _ : ∀ k, IsProbabilityMeasure (Pstep k) := fun k ↦ by
    dsimp [Pstep]
    split_ifs <;> infer_instance
  refine ⟨?_, ?_⟩
  · have hi : iIndepFun Z (changeLaw F G ν) := by
      rw [changeLaw_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi Pstep
    have hdisj : Disjoint (Set.Iio (ν - 1)) (Set.Ici (ν - 1)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1)
    have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint
      hi (fun k ↦ measurable_pi_apply k) hdisj
    have hleft :
        ψ.infoFiltration (ν - 1) ≤ TauCeti.Probability.blockSigma Z (Set.Iio (ν - 1)) :=
      (ψ.infoFiltration_le_prefix (ν - 1)).trans <| iSup₂_le fun k hk ↦
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_Iio.mpr hk)).comap_le
    have hright :
        MeasurableSpace.comap (fun (ω : ExpSample m 𝓧) (k : ℕ) ↦ ω (ν - 1 + k)) inferInstance ≤
          TauCeti.Probability.blockSigma Z (Set.Ici (ν - 1)) := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun k ↦ ?_
      rw [MeasurableSpace.comap_comp]
      exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
        (Set.mem_Ici.mpr (Nat.le_add_right (ν - 1) k))).comap_le
    exact ProbabilityTheory.indep_of_indep_of_le_left
      (ProbabilityTheory.indep_of_indep_of_le_right hind_block hright) hleft
  · rw [changeLaw_def, preLaw_def,
      Measure.map_infinitePi_infinitePi_of_inj (add_right_injective (ν - 1))]
    congr 1
    funext k
    have hk : ¬ (ν - 1 + k + 1 < ν) := by omega
    simp [hk]

end Laws

/-! ### Performance Metrics (`ARLFA`, `WADD`, `POR`) and Standing Model -/

section MetricsAndModel

/-- Average run length to false alarm `ARLFA(Ψ) = 𝔼_∞[τ]` under the pre-change law `preLaw F`. -/
noncomputable def arlfa {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (ψ.stopTime ω) ∂(preLaw F)

/-- Definitional unfolding of `arlfa`. -/
theorem arlfa_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) :
    arlfa F ψ = ∫⁻ ω, ENat.toENNReal (ψ.stopTime ω) ∂(preLaw F) := by
  rw [arlfa]

/-- Evaluation of `arlfa`. -/
@[simp]
theorem arlfa_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) :
    arlfa F ψ = ∫⁻ ω, ENat.toENNReal (ψ.stopTime ω) ∂(preLaw F) := by
  rw [arlfa]

/-- Since `1 ≤ ψ.stopTime ω` everywhere, `1 ≤ arlfa F ψ` under any pre-change probability law. -/
theorem one_le_arlfa {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (ψ : Policy m 𝓧) :
    1 ≤ arlfa F ψ := by
  rw [arlfa_apply]
  have h1 : ∀ ω : ExpSample m 𝓧, (1 : ℝ≥0∞) ≤ ENat.toENNReal (ψ.stopTime ω) := fun ω ↦ by
    have h := ψ.one_le_stopTime ω
    cases hτ : ψ.stopTime ω with
    | top => exact le_top
    | coe n =>
      rw [hτ] at h
      exact Nat.one_le_cast.mpr (WithTop.coe_le_coe.mp h)
  calc
    (1 : ℝ≥0∞) = ∫⁻ _ : ExpSample m 𝓧, 1 ∂(preLaw F) := by simp
    _ ≤ ∫⁻ ω, ENat.toENNReal (ψ.stopTime ω) ∂(preLaw F) := lintegral_mono h1

/-- Essential supremum of conditional Lebesgue expectation `esssup 𝔼_P[f | ℳ]`, defined as the
infimum of `c : ℝ≥0∞` such that `∫⁻ ω in E, f ω ∂P ≤ c * P E` for every `ℳ`-measurable event `E`. -/
noncomputable def essSupCondLIntegral {α : Type*} {m₀ : MeasurableSpace α}
    (P : Measure α) (ℳ : MeasurableSpace α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∀ E : Set α, MeasurableSet[ℳ] E → ∫⁻ ω in E, f ω ∂P ≤ c * P E}

/-- Definitional unfolding of `essSupCondLIntegral`. -/
theorem essSupCondLIntegral_def {α : Type*} {m₀ : MeasurableSpace α}
    (P : Measure α) (ℳ : MeasurableSpace α) (f : α → ℝ≥0∞) :
    essSupCondLIntegral P ℳ f =
      sInf {c : ℝ≥0∞ | ∀ E : Set α, MeasurableSet[ℳ] E → ∫⁻ ω in E, f ω ∂P ≤ c * P E} := by
  rw [essSupCondLIntegral]

/-- Characterization of upper bounds `essSupCondLIntegral P ℳ f ≤ c` over a finite measure `P`. -/
theorem essSupCondLIntegral_le_iff {α : Type*} {m₀ : MeasurableSpace α}
    {P : Measure α} [IsFiniteMeasure P] {ℳ : MeasurableSpace α} {f : α → ℝ≥0∞} {c : ℝ≥0∞} :
    essSupCondLIntegral P ℳ f ≤ c ↔
      ∀ E : Set α, MeasurableSet[ℳ] E → ∫⁻ ω in E, f ω ∂P ≤ c * P E := by
  rw [essSupCondLIntegral_def]
  refine ⟨fun h E hE ↦ ?_, fun h ↦ sInf_le h⟩
  by_cases hP : P E = 0
  · rw [Measure.restrict_eq_zero.mpr hP]
    simp
  · by_cases hc : c = ⊤
    · subst hc
      simp [hP]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let mE : ℝ≥0 := (P E).toNNReal
      let ε' : ℝ≥0 := ε / (mE + 1)
      have hmE_pos : (0 : ℝ≥0) < mE + 1 :=
        add_pos_of_nonneg_of_pos (zero_le : (0 : ℝ≥0) ≤ mE) zero_lt_one
      have hε' : 0 < ε' := div_pos hε hmE_pos
      have hc_lt : c < c + (ε' : ℝ≥0∞) :=
        ENNReal.lt_add_right hc (ENNReal.coe_ne_zero.mpr hε'.ne')
      obtain ⟨d, hd, hdc⟩ := sInf_lt_iff.mp (h.trans_lt hc_lt)
      calc
        ∫⁻ ω in E, f ω ∂P ≤ d * P E := hd E hE
        _ ≤ (c + (ε' : ℝ≥0∞)) * P E := by gcongr
        _ = c * P E + (ε' : ℝ≥0∞) * P E := add_mul c (ε' : ℝ≥0∞) (P E)
        _ ≤ c * P E + (ε : ℝ≥0∞) := by
          gcongr
          have hPE_eq : P E = (mE : ℝ≥0∞) := (ENNReal.coe_toNNReal (measure_ne_top P E)).symm
          rw [hPE_eq, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
          calc
            ε' * mE ≤ ε' * (mE + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
                (zero_le : (0 : ℝ≥0) ≤ ε')
            _ = ε := div_mul_cancel₀ ε hmE_pos.ne'

/-- Set-integral upper bound `∫⁻ ω in E, f ω ∂P ≤ essSupCondLIntegral P ℳ f * P E`. -/
theorem setLIntegral_le_essSupCondLIntegral_mul {α : Type*} {m₀ : MeasurableSpace α}
    {P : Measure α} [IsFiniteMeasure P] (ℳ : MeasurableSpace α) (f : α → ℝ≥0∞)
    {E : Set α} (hE : MeasurableSet[ℳ] E) :
    ∫⁻ ω in E, f ω ∂P ≤ essSupCondLIntegral P ℳ f * P E :=
  essSupCondLIntegral_le_iff.mp le_rfl E hE

/-- Lower bound on `essSupCondLIntegral` witnessed by a positive-probability `ℳ`-measurable
event `E`. -/
theorem le_essSupCondLIntegral_of_setLIntegral {α : Type*} {m₀ : MeasurableSpace α}
    {P : Measure α} {ℳ : MeasurableSpace α} {f : α → ℝ≥0∞}
    {E : Set α} (hE : MeasurableSet[ℳ] E) (hP : P E ≠ 0) (hP_top : P E ≠ ⊤)
    {b : ℝ≥0∞} (hb : b * P E ≤ ∫⁻ ω in E, f ω ∂P) :
    b ≤ essSupCondLIntegral P ℳ f := by
  rw [essSupCondLIntegral_def]
  exact le_sInf fun _ hc ↦ (ENNReal.mul_le_mul_iff_left hP hP_top).mp (hb.trans (hc E hE))

/-- Monotonicity of `essSupCondLIntegral` in the integrand. -/
theorem essSupCondLIntegral_mono {α : Type*} {m₀ : MeasurableSpace α}
    {P : Measure α} {ℳ : MeasurableSpace α} {f g : α → ℝ≥0∞} (hfg : ∀ ω, f ω ≤ g ω) :
    essSupCondLIntegral P ℳ f ≤ essSupCondLIntegral P ℳ g := by
  rw [essSupCondLIntegral_def, essSupCondLIntegral_def]
  exact le_sInf fun c hc ↦ sInf_le fun E hE ↦
    (MeasureTheory.lintegral_mono fun ω ↦ hfg ω).trans (hc E hE)

/-- `essSupCondLIntegral` over the trivial σ-algebra `⊥` equals the unconditional integral. -/
theorem essSupCondLIntegral_bot {α : Type*} {m₀ : MeasurableSpace α}
    (P : Measure α) [IsProbabilityMeasure P] (f : α → ℝ≥0∞) :
    essSupCondLIntegral P ⊥ f = ∫⁻ ω, f ω ∂P := by
  refine le_antisymm ?_ ?_
  · rw [essSupCondLIntegral_def]
    refine sInf_le fun E hE ↦ ?_
    rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl <;> simp
  · have h := setLIntegral_le_essSupCondLIntegral_mul (P := P) ⊥ f MeasurableSet.univ
    simpa using h

/-- Post-change detection delay `(τ - ν + 1)^+` at change-point `ν ≥ 1` (0-based `ν - 1`). -/
def delayAt {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (ν : ℕ) (ω : ExpSample m 𝓧) : ℝ≥0∞ :=
  ENat.toENNReal (ψ.stopTime ω - ((ν - 1 : ℕ) : WithTop ℕ))

/-- Definitional unfolding of `delayAt`. -/
theorem delayAt_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (ν : ℕ) (ω : ExpSample m 𝓧) :
    delayAt ψ ν ω = ENat.toENNReal (ψ.stopTime ω - ((ν - 1 : ℕ) : WithTop ℕ)) := by
  rw [delayAt]

/-- Pointwise evaluation of `delayAt`. -/
@[simp]
theorem delayAt_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (ν : ℕ) (ω : ExpSample m 𝓧) :
    delayAt ψ ν ω = ENat.toENNReal (ψ.stopTime ω - ((ν - 1 : ℕ) : WithTop ℕ)) := by
  rw [delayAt]

/-- At `ν = 1`, `delayAt ψ 1 ω` equals `ENat.toENNReal (ψ.stopTime ω)`. -/
theorem delayAt_one {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (ψ : Policy m 𝓧) (ω : ExpSample m 𝓧) :
    delayAt ψ 1 ω = ENat.toENNReal (ψ.stopTime ω) := by
  simp [delayAt_apply]

/-- Lorden's worst-case average detection delay
`WADD_G(Ψ) = sup_{ν ≥ 1} esssup 𝔼_ν^G[(τ - ν + 1)^+ | ℐ_{ν-1}]`. -/
noncomputable def wadd {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) : ℝ≥0∞ :=
  ⨆ (ν : ℕ) (_ : 1 ≤ ν),
    essSupCondLIntegral (changeLaw F G ν) (ψ.infoFiltration (ν - 1)) (delayAt ψ ν)

/-- Definitional unfolding of `wadd`. -/
theorem wadd_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) :
    wadd F G ψ = ⨆ (ν : ℕ) (_ : 1 ≤ ν),
      essSupCondLIntegral (changeLaw F G ν) (ψ.infoFiltration (ν - 1)) (delayAt ψ ν) := by
  rw [wadd]

/-- Evaluation of `wadd`. -/
@[simp]
theorem wadd_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) :
    wadd F G ψ = ⨆ (ν : ℕ) (_ : 1 ≤ ν),
      essSupCondLIntegral (changeLaw F G ν) (ψ.infoFiltration (ν - 1)) (delayAt ψ ν) := by
  rw [wadd]

/-- Each change-point `ν ≥ 1` term is bounded above by `wadd F G ψ`. -/
theorem le_wadd {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F G : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) {ν : ℕ} (hν : 1 ≤ ν) :
    essSupCondLIntegral (changeLaw F G ν) (ψ.infoFiltration (ν - 1)) (delayAt ψ ν) ≤
      wadd F G ψ := by
  rw [wadd_apply]
  exact le_iSup₂ (f := fun (ν : ℕ) (_ : 1 ≤ ν) ↦
    essSupCondLIntegral (changeLaw F G ν) (ψ.infoFiltration (ν - 1)) (delayAt ψ ν)) ν hν

/-- Characterization of `wadd F G ψ ≤ c`. -/
theorem wadd_le_iff {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    {F G : ∀ i : Fin m, Measure (𝓧 i)} {ψ : Policy m 𝓧} {c : ℝ≥0∞} :
    wadd F G ψ ≤ c ↔
      ∀ ν : ℕ, 1 ≤ ν →
        essSupCondLIntegral (changeLaw F G ν) (ψ.infoFiltration (ν - 1)) (delayAt ψ ν) ≤ c := by
  rw [wadd_apply]
  exact iSup₂_le_iff

/-- Pre-change observation ratio `POR_i(Ψ) = limsup_{n → ∞} 𝔼_∞[n⁻¹ ∑_{k=0}^{n-2} S_{k+1}^i]`
for experiment `i : Fin m`. -/
noncomputable def por {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) (i : Fin m) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦
      ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F))
    Filter.atTop

/-- Definitional unfolding of `por`. -/
theorem por_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) (i : Fin m) :
    por F ψ i = Filter.limsup
      (fun n : ℕ ↦
        ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F))
      Filter.atTop := by
  rw [por]

/-- Evaluation of `por`. -/
@[simp]
theorem por_apply {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) (i : Fin m) :
    por F ψ i = Filter.limsup
      (fun n : ℕ ↦
        ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F))
      Filter.atTop := by
  rw [por]

private lemma integrable_indicatorAt {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (ψ : Policy m 𝓧) (k : ℕ) (i : Fin m) :
    Integrable (indicatorAt ψ k i) (preLaw F) := by
  refine Integrable.of_bound (measurable_indicatorAt_ambient ψ k i).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (indicatorAt_nonneg ψ k i ω)]
    exact indicatorAt_le_one ψ k i ω

private lemma por_term_nonneg {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) (i : Fin m) (n : ℕ) :
    0 ≤ ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F) := by
  refine integral_nonneg fun ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
  exact Finset.sum_nonneg fun k _ ↦ indicatorAt_nonneg ψ k i ω

private lemma por_term_le_one {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (ψ : Policy m 𝓧) (i : Fin m) (n : ℕ) :
    ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F) ≤ 1 := by
  have hpt : ∀ ω : ExpSample m 𝓧,
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω ≤ 1 := by
    intro ω
    have hsum : ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω ≤ (n : ℝ) := by
      calc
        ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω ≤
            ∑ _ ∈ Finset.range (n - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ indicatorAt_le_one ψ k i ω
        _ = ((n - 1 : ℕ) : ℝ) := by simp
        _ ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    by_cases hn : n = 0
    · simp [hn]
    · calc
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn)
  calc
    ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F) ≤
        ∫ _ : ExpSample m 𝓧, (1 : ℝ) ∂(preLaw F) := by
      refine integral_mono ?_ (integrable_const 1) hpt
      exact (MeasureTheory.integrable_finsetSum _
        fun k _ ↦ integrable_indicatorAt F ψ k i).const_mul _
    _ = 1 := by simp

private lemma sum_por_term_le_one {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (ψ : Policy m 𝓧) (n : ℕ) :
    ∑ i : Fin m,
      ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F) ≤ 1 := by
  have hint : ∀ i : Fin m,
      Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω)
        (preLaw F) := fun i ↦
    (MeasureTheory.integrable_finsetSum _ fun k _ ↦ integrable_indicatorAt F ψ k i).const_mul _
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  have hpt : ∀ ω : ExpSample m 𝓧,
      ∑ i : Fin m, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ≤ 1 := by
    intro ω
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum :
        ∑ k ∈ Finset.range (n - 1), ∑ i : Fin m, indicatorAt ψ k i ω ≤ (n : ℝ) := by
      calc
        ∑ k ∈ Finset.range (n - 1), ∑ i : Fin m, indicatorAt ψ k i ω ≤
            ∑ _ ∈ Finset.range (n - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ sum_indicatorAt_le_one ψ k ω
        _ = ((n - 1 : ℕ) : ℝ) := by simp
        _ ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    by_cases hn : n = 0
    · simp [hn]
    · calc
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), ∑ i : Fin m, indicatorAt ψ k i ω ≤
            (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn)
  calc
    ∫ ω, ∑ i : Fin m, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F) ≤
        ∫ _ : ExpSample m 𝓧, (1 : ℝ) ∂(preLaw F) :=
      integral_mono (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint i) (integrable_const 1) hpt
    _ = 1 := by simp

private lemma por_term_isBoundedUnder {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (ψ : Policy m 𝓧) (i : Fin m) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦
        ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F)) :=
  ⟨1, Filter.Eventually.of_forall (f := Filter.atTop) (por_term_le_one F ψ i)⟩

private lemma por_term_isCoboundedUnder {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (ψ : Policy m 𝓧) (i : Fin m) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦
        ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F)) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Filter.Eventually.of_forall (f := Filter.atTop) (por_term_nonneg F ψ i))

/-- Nonnegativity `0 ≤ por F ψ i`. -/
theorem por_nonneg {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (ψ : Policy m 𝓧) (i : Fin m) :
    0 ≤ por F ψ i := by
  rw [por_apply]
  exact Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall (f := Filter.atTop) (por_term_nonneg F ψ i))
    (por_term_isBoundedUnder F ψ i)

/-- Upper bound `por F ψ i ≤ 1`. -/
theorem por_le_one {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (ψ : Policy m 𝓧) (i : Fin m) :
    por F ψ i ≤ 1 := by
  rw [por_apply]
  exact Filter.limsup_le_of_le (por_term_isCoboundedUnder F ψ i)
    (Filter.Eventually.of_forall (f := Filter.atTop) (por_term_le_one F ψ i))

/-- The `limsup` of the sum of finite-horizon experiment-selection frequencies across all `m`
experiments is at most `1`. -/
theorem limsup_sum_por_term_le_one {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (ψ : Policy m 𝓧) :
    Filter.limsup
      (fun n : ℕ ↦ ∑ i : Fin m,
        ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F))
      Filter.atTop ≤ 1 := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ∑ i : Fin m,
        ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F)) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall (f := Filter.atTop) fun (n : ℕ) ↦
        Finset.sum_nonneg fun i _ ↦ por_term_nonneg F ψ i n)
  exact Filter.limsup_le_of_le hcob
    (Filter.Eventually.of_forall (f := Filter.atTop) (sum_por_term_le_one F ψ))

/-- When the finite-horizon experiment frequencies converge to `por F ψ i` for each `i : Fin m`,
the sum of pre-change observation ratios satisfies `∑ i, por F ψ i ≤ 1`. -/
theorem sum_por_le_one_of_tendsto {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (F i)]
    (ψ : Policy m 𝓧)
    (htend : ∀ i : Fin m,
      Filter.Tendsto
        (fun n : ℕ ↦
          ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F))
        Filter.atTop (nhds (por F ψ i))) :
    ∑ i : Fin m, por F ψ i ≤ 1 := by
  have hsum :
      Filter.Tendsto
        (fun n : ℕ ↦ ∑ i ∈ (Finset.univ : Finset (Fin m)),
          ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n - 1), indicatorAt ψ k i ω) ∂(preLaw F))
        Filter.atTop (nhds (∑ i ∈ (Finset.univ : Finset (Fin m)), por F ψ i)) := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (htend a).add ih
  exact le_of_tendsto' hsum (sum_por_term_le_one F ψ)

/-- Constraint admissibility in the constrained minimax problem (`\eqref{eq:prob-formulation}`):
`ARLFA(Ψ) ≥ γ` and `POR_i(Ψ) ≤ β_i` for every experiment `i : Fin m`. -/
def IsAdmissible {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (γ : ℝ≥0∞) (β : Fin m → ℝ)
    (ψ : Policy m 𝓧) : Prop :=
  γ ≤ arlfa F ψ ∧ ∀ i : Fin m, por F ψ i ≤ β i

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (γ : ℝ≥0∞) (β : Fin m → ℝ)
    (ψ : Policy m 𝓧) :
    IsAdmissible F γ β ψ = (γ ≤ arlfa F ψ ∧ ∀ i : Fin m, por F ψ i ≤ β i) := by
  rw [IsAdmissible]

/-- Characterization of `IsAdmissible`. -/
@[simp]
theorem isAdmissible_iff {m : ℕ} {𝓧 : Fin m → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    (F : ∀ i : Fin m, Measure (𝓧 i)) (γ : ℝ≥0∞) (β : Fin m → ℝ)
    (ψ : Policy m 𝓧) :
    IsAdmissible F γ β ψ ↔ γ ≤ arlfa F ψ ∧ ∀ i : Fin m, por F ψ i ≤ β i := by
  rw [IsAdmissible]

/-- Standing model for robust multi-experiment quickest change detection (`\eqref{eq:kl}` and
Assumptions 1 and 2 of Section 3): `m ≥ 2` experiments ordered by increasing LFL
Kullback-Leibler divergence `0 < D(Gbar_0 ‖ F_0) ≤ ... ≤ D(Gbar_{m-1} ‖ F_{m-1}) < ∞`, mutual
absolute continuity `F_i ≪ Gbar_i` and `Gbar_i ≪ F_i`, and finite positive second moment of each
LFL log-likelihood ratio under `Gbar_i`. -/
structure RobustQCDModel (m : ℕ) (𝓧 : Fin m → Type*) [∀ i, MeasurableSpace (𝓧 i)] where
  /-- Known pre-change probability law `F_i` for each experiment `i : Fin m`. -/
  F : ∀ i : Fin m, Measure (𝓧 i)
  /-- Each `F_i` is a probability measure. -/
  isProb_F : ∀ i : Fin m, IsProbabilityMeasure (F i)
  /-- Known uncertainty family `𝒢_i` of candidate post-change laws for each experiment `i`. -/
  𝒢 : ∀ i : Fin m, Set (Measure (𝓧 i))
  /-- Least favorable post-change law `Gbar_i ∈ 𝒢_i` for each experiment `i`. -/
  Gbar : ∀ i : Fin m, Measure (𝓧 i)
  /-- Each `Gbar_i` is a probability measure. -/
  isProb_Gbar : ∀ i : Fin m, IsProbabilityMeasure (Gbar i)
  /-- At least two experiments are available (`m ≥ 2`). -/
  hm : 2 ≤ m
  /-- Assumption 1: `Gbar_i` is an LFL for `𝒢_i` with respect to `llr (Gbar_i) (F_i)`. -/
  hasLFL : ∀ i : Fin m,
    HasLeastFavorableLaw (𝒢 i) (Gbar i) (MeasureTheory.llr (Gbar i) (F i))
  /-- Mutual absolute continuity `F_i ≪ Gbar_i`. -/
  ac_pre : ∀ i : Fin m, F i ≪ Gbar i
  /-- Mutual absolute continuity `Gbar_i ≪ F_i`. -/
  ac_lfl : ∀ i : Fin m, Gbar i ≪ F i
  /-- Strict positivity `0 < D(Gbar_i ‖ F_i)` (`\eqref{eq:kl}`). -/
  kl_pos : ∀ i : Fin m, 0 < InformationTheory.klDiv (Gbar i) (F i)
  /-- Finiteness `D(Gbar_i ‖ F_i) < ∞` (`\eqref{eq:kl}`). -/
  kl_lt_top : ∀ i : Fin m, InformationTheory.klDiv (Gbar i) (F i) ≠ ⊤
  /-- Monotone ordering `D(Gbar_i ‖ F_i) ≤ D(Gbar_j ‖ F_j)` for `i ≤ j` (`\eqref{eq:kl}`). -/
  kl_mono : Monotone (fun i : Fin m ↦ InformationTheory.klDiv (Gbar i) (F i))
  /-- Assumption 2: finite second moment of the positive part `(llr (Gbar_i) (F_i))^+` under
  `Gbar_i`. -/
  posSecondMoment : ∀ i : Fin m,
    Integrable (fun x ↦ (max (MeasureTheory.llr (Gbar i) (F i) x) 0) ^ 2) (Gbar i)

instance RobustQCDModel.instIsProbabilityMeasureF {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) :
    IsProbabilityMeasure (M.F i) :=
  M.isProb_F i

instance RobustQCDModel.instIsProbabilityMeasureGbar {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) :
    IsProbabilityMeasure (M.Gbar i) :=
  M.isProb_Gbar i

/-- Real-valued LFL Kullback-Leibler divergence `(klDiv (M.Gbar i) (M.F i)).toReal`. -/
noncomputable def RobustQCDModel.klReal {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) : ℝ :=
  (InformationTheory.klDiv (M.Gbar i) (M.F i)).toReal

/-- Definitional unfolding of `RobustQCDModel.klReal`. -/
theorem RobustQCDModel.klReal_def {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) :
    M.klReal i = (InformationTheory.klDiv (M.Gbar i) (M.F i)).toReal := by
  rw [RobustQCDModel.klReal]

/-- Evaluation of `RobustQCDModel.klReal`. -/
@[simp]
theorem RobustQCDModel.klReal_apply {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) :
    M.klReal i = (InformationTheory.klDiv (M.Gbar i) (M.F i)).toReal := by
  rw [RobustQCDModel.klReal]

/-- Integrability of the LFL log-likelihood ratio `llr (M.Gbar i) (M.F i)` under `M.Gbar i`. -/
theorem RobustQCDModel.integrable_llr {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) :
    Integrable (MeasureTheory.llr (M.Gbar i) (M.F i)) (M.Gbar i) :=
  (InformationTheory.klDiv_ne_top_iff.mp (M.kl_lt_top i)).2

/-- Strict positivity `0 < M.klReal i`. -/
theorem RobustQCDModel.klReal_pos {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) :
    0 < M.klReal i :=
  ENNReal.toReal_pos (M.kl_pos i).ne' (M.kl_lt_top i)

/-- Monotonicity `M.klReal i ≤ M.klReal j` for `i ≤ j`. -/
theorem RobustQCDModel.klReal_mono {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) :
    Monotone M.klReal :=
  fun _ j hij ↦ ENNReal.toReal_mono (M.kl_lt_top j) (M.kl_mono hij)

/-- The expectation of `llr (M.Gbar i) (M.F i)` under `M.Gbar i` equals `M.klReal i`. -/
theorem RobustQCDModel.integral_llr_eq_klReal {m : ℕ} {𝓧 : Fin m → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] (M : RobustQCDModel m 𝓧) (i : Fin m) :
    ∫ x, MeasureTheory.llr (M.Gbar i) (M.F i) x ∂(M.Gbar i) = M.klReal i :=
  (InformationTheory.toReal_klDiv_of_measure_eq (M.ac_lfl i) (by simp)).symm

end MetricsAndModel

end Papers.arxiv_2610_16055
