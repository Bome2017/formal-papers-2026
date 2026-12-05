module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_10031.Defs

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithm 1: Kernel `α`-Point Rounding Probability Space and Surrogates

This module formalizes Algorithm 1 (`KERNEL α-point Rounding`) from
Section 2.2 of Amey Bhangale and Yezhou Zhang, *"A 4.509-Approximation Algorithm for Generalized
Min Sum Set Cover"* (`arXiv:2605.10031`), on the product probability space
`RoundingSpace V = (V → ℝ) × (V → ℝ)` equipped with independent `Uniform(0, 1]` draws `α_v` and
independent `Uniform(0, 1]` random tie-breakers `r_v`, together with the tentative slots `τ(v)`,
tentative edge cover times `Cov_τ(e)`, uncovered probabilities `p_t(e)`, and rounded edge cost
surrogates `c_z(e)`.
-/

public section

namespace Papers.arxiv_2605_10031

open MeasureTheory Set
open scoped BigOperators ENNReal

/-! ### Product Probability Space for Algorithm 1 -/

/-- Uniform probability measure on `(0, 1] ⊂ ℝ`. -/
@[expose]
noncomputable def unitUniform : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- `unitUniform` is a probability measure. -/
theorem isProbabilityMeasure_unitUniform : IsProbabilityMeasure unitUniform := by
  refine ⟨?_⟩
  simp [unitUniform, Real.volume_Ioc]

/-- Almost every sample under `unitUniform` lies in `(0, 1]`. -/
theorem ae_mem_unitUniform : ∀ᵐ a : ℝ ∂unitUniform, a ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [unitUniform]
  exact ae_restrict_mem measurableSet_Ioc

/-- Independent `Uniform(0, 1]` product measure on vertex threshold draws `α : V → ℝ`. -/
@[expose]
noncomputable def alphaMeasure (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  let _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  Measure.pi fun _ : V ↦ unitUniform

/-- `alphaMeasure V` is a probability measure. -/
theorem isProbabilityMeasure_alphaMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (alphaMeasure V) := by
  let _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  exact Measure.pi.instIsProbabilityMeasure _

/-- Each coordinate marginal of `alphaMeasure V` is `unitUniform`. -/
theorem alphaMeasure_map_eval {V : Type*} [Fintype V] (v : V) :
    (alphaMeasure V).map (Function.eval v) = unitUniform := by
  let _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  exact (measurePreserving_eval (fun _ : V ↦ unitUniform) v).map_eq

/-- Sample space `(V → ℝ) × (V → ℝ)` for Algorithm 1, pairing independent
`α_v ~ Uniform(0, 1]` thresholds with independent `r_v ~ Uniform(0, 1]` tie-breakers. -/
abbrev RoundingSpace (V : Type*) := (V → ℝ) × (V → ℝ)

/-- Product probability measure on `RoundingSpace V` combining independent `α_v ~ Uniform(0, 1]`
and independent `r_v ~ Uniform(0, 1]` random tie-breakers. -/
@[expose]
noncomputable def roundingMeasure (V : Type*) [Fintype V] : Measure (RoundingSpace V) :=
  (alphaMeasure V).prod (alphaMeasure V)

/-- Product characterization of `roundingMeasure V`. -/
theorem roundingMeasure_eq_prod (V : Type*) [Fintype V] :
    roundingMeasure V = (alphaMeasure V).prod (alphaMeasure V) := rfl

/-- `roundingMeasure V` is a probability measure. -/
theorem isProbabilityMeasure_roundingMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (roundingMeasure V) := by
  let _ : IsProbabilityMeasure (alphaMeasure V) := isProbabilityMeasure_alphaMeasure V
  exact Measure.prod.instIsProbabilityMeasure (alphaMeasure V) (alphaMeasure V)

/-! ### Tentative Rounding Slots `τ(v)` and Algorithm 1 Schedule `σ` -/

/-- The tentative rounding slot `τ(v) ∈ WithTop ℕ`: the earliest `t ≥ 1` with `z_{v,≤t} ≥ α`
(or `⊤` if never reached). -/
noncomputable def tauSlot (z : ℕ → ℝ) (α : ℝ) : WithTop ℕ := by
  classical
  exact if h : ∃ t : ℕ, 1 ≤ t ∧ α ≤ prefixLe z t then (Nat.find h : ℕ) else ⊤

/-- `τ(v)` is never `0` (it is either `≥ 1` or `⊤`). -/
theorem tauSlot_ne_zero (z : ℕ → ℝ) (α : ℝ) : tauSlot z α ≠ ((0 : ℕ) : WithTop ℕ) := by
  classical
  simp only [tauSlot]
  split_ifs with h
  · intro heq
    have h0 : Nat.find h = 0 := WithTop.coe_eq_coe.mp heq
    have h1 := (Nat.find_spec h).1
    omega
  · exact WithTop.top_ne_coe

/-- `τ(v) ≤ t` iff `α ≤ z_{v,≤t}` (for nonnegative `z` and `t ≥ 1`). -/
theorem tauSlot_le_coe_iff {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) (α : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    tauSlot z α ≤ (t : WithTop ℕ) ↔ α ≤ prefixLe z t := by
  classical
  simp only [tauSlot]
  split_ifs with h
  · constructor
    · intro hle
      have hnat : Nat.find h ≤ t := WithTop.coe_le_coe.mp hle
      exact le_trans (Nat.find_spec h).2 (prefixLe_mono hz hnat)
    · intro hα
      exact WithTop.coe_le_coe.mpr (Nat.find_min' h ⟨ht, hα⟩)
  · constructor
    · intro htop; exact absurd htop (not_le_of_gt (WithTop.coe_lt_top _))
    · intro hα; exact absurd ⟨t, ht, hα⟩ h

/-- `τ(v) < t` iff `α ≤ z_{v,<t}` (for nonnegative `z`, `α > 0`, and `t ≥ 1`). -/
theorem tauSlot_lt_coe_iff {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {α : ℝ} (hα : 0 < α)
    {t : ℕ} (ht : 1 ≤ t) :
    tauSlot z α < (t : WithTop ℕ) ↔ α ≤ prefixLt z t := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp only [prefixLt_one]
    constructor
    · intro hlt
      simp only [tauSlot] at hlt
      split_ifs at hlt with h
      · have hnat : Nat.find h < 1 := WithTop.coe_lt_coe.mp hlt
        have := (Nat.find_spec h).1
        omega
      · exact absurd hlt (not_lt_of_ge le_top)
    · intro hle; linarith
  · have ht1 : 1 ≤ t - 1 := by omega
    have hiff := tauSlot_le_coe_iff hz α ht1
    rw [prefixLe_eq_prefixLt_succ, show t - 1 + 1 = t by omega] at hiff
    rw [← hiff]
    cases hτ : tauSlot z α with
    | top =>
      exact ⟨fun h ↦ absurd h (not_lt_of_ge le_top),
        fun h ↦ absurd h (not_le_of_gt (WithTop.coe_lt_top _))⟩
    | coe m =>
      change (m : WithTop ℕ) < (t : WithTop ℕ) ↔ (m : WithTop ℕ) ≤ ((t - 1 : ℕ) : WithTop ℕ)
      rw [Nat.cast_lt, Nat.cast_le]
      omega

/-- Probability that `τ(v) ≤ t` equals `min 1 z_{v,≤t}`. -/
theorem unitUniform_real_tauSlot_le {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {t : ℕ} (ht : 1 ≤ t) :
    unitUniform.real {α | tauSlot z α ≤ (t : WithTop ℕ)} = min 1 (prefixLe z t) := by
  have hset : {α | tauSlot z α ≤ (t : WithTop ℕ)} = Set.Iic (prefixLe z t) := by
    ext α; exact tauSlot_le_coe_iff hz α ht
  have hinter : Set.Iic (prefixLe z t) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (min 1 (prefixLe z t)) := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]
    exact ⟨fun ⟨hle, h0, h1⟩ ↦ ⟨h0, h1, hle⟩, fun ⟨h0, h1, hle⟩ ↦ ⟨hle, h0, h1⟩⟩
  rw [hset, unitUniform, Measure.real, Measure.restrict_apply measurableSet_Iic,
    hinter, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min zero_le_one (prefixLe_nonneg hz t))]

/-- Measurability of `{α | τ(v) < t}`. -/
theorem measurableSet_tauSlot_lt {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {t : ℕ} (ht : 1 ≤ t) :
    MeasurableSet {α | tauSlot z α < (t : WithTop ℕ)} := by
  have hsplit : {α | tauSlot z α < (t : WithTop ℕ)} =
      ({α | tauSlot z α < (t : WithTop ℕ)} ∩ Set.Ioi 0) ∪
        ({α | tauSlot z α < (t : WithTop ℕ)} ∩ Set.Iic 0) := by
    ext α
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
    by_cases h0 : 0 < α
    · simp [h0]
    · push Not at h0; simp [h0, not_lt.mpr h0]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have heq : {α | tauSlot z α < (t : WithTop ℕ)} ∩ Set.Ioi 0 = Set.Ioc 0 (prefixLt z t) := by
      ext α
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨hlt, h0⟩ ↦ ⟨h0, (tauSlot_lt_coe_iff hz h0 ht).mp hlt⟩,
        fun ⟨h0, hle⟩ ↦ ⟨(tauSlot_lt_coe_iff hz h0 ht).mpr hle, h0⟩⟩
    rw [heq]; exact measurableSet_Ioc
  · rcases eq_or_lt_of_le ht with rfl | ht2
    · have heq : {α | tauSlot z α < ((1 : ℕ) : WithTop ℕ)} ∩ Set.Iic 0 = ∅ := by
        ext α
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hlt
        classical
        simp only [tauSlot] at hlt
        split_ifs at hlt with h
        · have hnat : Nat.find h < 1 := WithTop.coe_lt_coe.mp hlt
          have := (Nat.find_spec h).1
          omega
        · exact absurd hlt (not_lt_of_ge le_top)
      rw [heq]; exact MeasurableSet.empty
    · have heq : {α | tauSlot z α < (t : WithTop ℕ)} ∩ Set.Iic 0 = Set.Iic 0 := by
        ext α
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic, and_iff_right_iff_imp]
        intro hα0
        have hle : tauSlot z α ≤ ((t - 1 : ℕ) : WithTop ℕ) :=
          (tauSlot_le_coe_iff hz α (by omega)).mpr (le_trans hα0 (prefixLe_nonneg hz _))
        cases hτ : tauSlot z α with
        | top => rw [hτ] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
        | coe m =>
          rw [hτ] at hle
          have hm : m ≤ t - 1 := WithTop.coe_le_coe.mp hle
          have hlt : m < t := by omega
          exact WithTop.coe_lt_coe.mpr hlt
      rw [heq]; exact measurableSet_Iic

/-- Probability that `τ(v) < t` equals `min 1 z_{v,<t}`. -/
theorem unitUniform_real_tauSlot_lt {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {t : ℕ} (ht : 1 ≤ t) :
    unitUniform.real {α | tauSlot z α < (t : WithTop ℕ)} = min 1 (prefixLt z t) := by
  have hset : {α | tauSlot z α < (t : WithTop ℕ)} ∩ Set.Ioc 0 1 =
      Set.Ioc 0 (min 1 (prefixLt z t)) := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, le_min_iff]
    constructor
    · intro ⟨hlt, h0, h1⟩
      exact ⟨h0, h1, (tauSlot_lt_coe_iff hz h0 ht).mp hlt⟩
    · intro ⟨h0, h1, hle⟩
      exact ⟨(tauSlot_lt_coe_iff hz h0 ht).mpr hle, h0, h1⟩
  rw [unitUniform, Measure.real, Measure.restrict_apply (measurableSet_tauSlot_lt hz ht),
    hset, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min zero_le_one (prefixLt_nonneg hz t))]

private noncomputable def roundingKey {V : Type*} [Fintype V]
    (z : V → ℕ → ℝ) (α r : V → ℝ) (v : V) : WithTop ℕ ×ₗ (ℝ ×ₗ ℕ) :=
  toLex (tauSlot (z v) (α v), toLex (r v, (Fintype.equivFin V v : ℕ)))

private lemma roundingKey_injective {V : Type*} [Fintype V]
    (z : V → ℕ → ℝ) (α r : V → ℝ) :
    Function.Injective (roundingKey z α r) := by
  intro u v h
  have h2 : (Fintype.equivFin V u : ℕ) = (Fintype.equivFin V v : ℕ) :=
    congrArg (fun p : WithTop ℕ ×ₗ (ℝ ×ₗ ℕ) ↦ (ofLex (ofLex p).2).2) h
  exact (Fintype.equivFin V).injective (Fin.ext h2)

/-- The integral schedule `σ` produced by Algorithm 1 (`KERNEL α-point Rounding`): vertices are
sorted in non-decreasing order of `τ(v)`, breaking ties via
the independent random tie-breakers `r_v`. -/
noncomputable def kernelAlphaPointRounding {V : Type*} [Fintype V]
    (z : V → ℕ → ℝ) (ω : RoundingSpace V) : Schedule V := by
  classical
  let key := roundingKey z ω.1 ω.2
  have hinj : Function.Injective key := roundingKey_injective z ω.1 ω.2
  let s : Finset (WithTop ℕ ×ₗ (ℝ ×ₗ ℕ)) := Finset.univ.image key
  have hcard : s.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  let e1 : V ≃ s := Equiv.ofBijective
    (fun v ↦ ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩)
    ⟨fun u v h ↦ hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨v, rfl⟩⟩
  exact e1.trans (s.orderIsoOfFin hcard).symm.toEquiv

/-- `kernelAlphaPointRounding` preserves the strict order of `τ(v)`: if `τ(u) < τ(v)` then
`schedTime σ u < schedTime σ v`. -/
theorem kernelAlphaPointRounding_strictMono_tau {V : Type*} [Fintype V]
    (z : V → ℕ → ℝ) (ω : RoundingSpace V) {u v : V}
    (h : tauSlot (z u) (ω.1 u) < tauSlot (z v) (ω.1 v)) :
    schedTime (kernelAlphaPointRounding z ω) u < schedTime (kernelAlphaPointRounding z ω) v := by
  classical
  let key := roundingKey z ω.1 ω.2
  have hinj : Function.Injective key := roundingKey_injective z ω.1 ω.2
  let s := Finset.univ.image key
  have hcard : s.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hkey : key u < key v := Prod.Lex.left _ _ h
  simp only [schedTime_eq_succ, kernelAlphaPointRounding, Equiv.trans_apply, OrderIso.toEquiv_symm]
  have hlt : (s.orderIsoOfFin hcard).symm
        ⟨key u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ <
      (s.orderIsoOfFin hcard).symm
        ⟨key v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩ :=
    (OrderIso.lt_iff_lt _).mpr (Subtype.mk_lt_mk.mpr hkey)
  exact Nat.succ_lt_succ hlt

/-- If `schedTime σ u ≤ schedTime σ v` under Algorithm 1, then `τ(u) ≤ τ(v)`. -/
theorem tauSlot_le_of_schedTime_le {V : Type*} [Fintype V]
    (z : V → ℕ → ℝ) (ω : RoundingSpace V) {u v : V}
    (h : schedTime (kernelAlphaPointRounding z ω) u ≤
      schedTime (kernelAlphaPointRounding z ω) v) :
    tauSlot (z u) (ω.1 u) ≤ tauSlot (z v) (ω.1 v) := by
  by_contra hlt
  push Not at hlt
  have := kernelAlphaPointRounding_strictMono_tau z ω hlt
  omega

/-- Exact lexicographic order characterization of `schedTime (kernelAlphaPointRounding z ω)`. -/
theorem schedTime_kernelAlphaPointRounding_lt_iff {V : Type*} [Fintype V]
    (z : V → ℕ → ℝ) (ω : RoundingSpace V) (u v : V) :
    schedTime (kernelAlphaPointRounding z ω) u < schedTime (kernelAlphaPointRounding z ω) v ↔
      tauSlot (z u) (ω.1 u) < tauSlot (z v) (ω.1 v) ∨
        (tauSlot (z u) (ω.1 u) = tauSlot (z v) (ω.1 v) ∧
          (ω.2 u < ω.2 v ∨
            (ω.2 u = ω.2 v ∧ (Fintype.equivFin V u : ℕ) < (Fintype.equivFin V v : ℕ)))) := by
  classical
  let key := roundingKey z ω.1 ω.2
  have hinj : Function.Injective key := roundingKey_injective z ω.1 ω.2
  let s := Finset.univ.image key
  have hcard : s.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hcomp : schedTime (kernelAlphaPointRounding z ω) u <
      schedTime (kernelAlphaPointRounding z ω) v ↔ key u < key v := by
    simp only [schedTime_eq_succ, kernelAlphaPointRounding, Equiv.trans_apply,
      OrderIso.toEquiv_symm]
    change ((s.orderIsoOfFin hcard).symm
          ⟨key u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ : ℕ) + 1 <
        ((s.orderIsoOfFin hcard).symm
          ⟨key v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩ : ℕ) + 1 ↔
      key u < key v
    constructor
    · intro h
      have h' : (s.orderIsoOfFin hcard).symm
            ⟨key u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ <
          (s.orderIsoOfFin hcard).symm
            ⟨key v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩ :=
        Nat.lt_of_succ_lt_succ h
      exact Subtype.mk_lt_mk.mp ((OrderIso.lt_iff_lt _).mp h')
    · intro h
      have hlt : (s.orderIsoOfFin hcard).symm
            ⟨key u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ <
          (s.orderIsoOfFin hcard).symm
            ⟨key v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩ :=
        (OrderIso.lt_iff_lt _).mpr (Subtype.mk_lt_mk.mpr h)
      exact Nat.succ_lt_succ hlt
  rw [hcomp]
  dsimp [key, roundingKey]
  rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]
  rfl

/-! ### Tentative Indicators, Cover Times `Cov_τ(e)`, `p_t(e)`, and `c_z(e)` -/

/-- Indicator random variable `Y_{v,t} = 1[τ(v) < t] ∈ {0, 1}` for vertex `v` being scheduled
strictly before time `t` in `τ`. -/
@[expose]
noncomputable def tauScheduledBefore (z : ℕ → ℝ) (t : ℕ) : ℝ → ℕ :=
  Set.indicator {a : ℝ | tauSlot z a < (t : WithTop ℕ)} (fun _ ↦ 1)

/-- Indicator representation of `tauScheduledBefore z t`. -/
theorem tauScheduledBefore_eq_indicator (z : ℕ → ℝ) (t : ℕ) :
    tauScheduledBefore z t = Set.indicator {a : ℝ | tauSlot z a < (t : WithTop ℕ)} (fun _ ↦ 1) :=
  rfl

/-- `tauScheduledBefore z t a = 1` whenever `τ(v) < t`. -/
theorem tauScheduledBefore_of_lt {z : ℕ → ℝ} {t : ℕ} {a : ℝ}
    (h : tauSlot z a < (t : WithTop ℕ)) :
    tauScheduledBefore z t a = 1 := by
  simp [tauScheduledBefore, h]

/-- No vertex is scheduled strictly before slot `1`: `tauScheduledBefore z 1 a = 0`. -/
theorem tauScheduledBefore_one (z : ℕ → ℝ) (a : ℝ) :
    tauScheduledBefore z 1 a = 0 := by
  simp only [tauScheduledBefore, Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right_iff]
  intro hlt
  cases hts : tauSlot z a with
  | top => rw [hts] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | coe n =>
    rw [hts] at hlt
    have hn0 : n = 0 := by have : n < 1 := WithTop.coe_lt_coe.mp hlt; omega
    exact False.elim (tauSlot_ne_zero z a (hts.trans (congrArg Nat.cast hn0)))

/-- Indicator random variable `1[τ(v) ≤ t] ∈ {0, 1}` for vertex `v` being scheduled at or before
time `t` in `τ`. -/
@[expose]
noncomputable def tauScheduledBy (z : ℕ → ℝ) (t : ℕ) : ℝ → ℕ :=
  Set.indicator {a : ℝ | tauSlot z a ≤ (t : WithTop ℕ)} (fun _ ↦ 1)

/-- Indicator representation of `tauScheduledBy z t`. -/
theorem tauScheduledBy_eq_indicator (z : ℕ → ℝ) (t : ℕ) :
    tauScheduledBy z t = Set.indicator {a : ℝ | tauSlot z a ≤ (t : WithTop ℕ)} (fun _ ↦ 1) :=
  rfl

/-- `tauScheduledBy z t a = 1` whenever `τ(v) ≤ t`. -/
theorem tauScheduledBy_of_le {z : ℕ → ℝ} {t : ℕ} {a : ℝ}
    (h : tauSlot z a ≤ (t : WithTop ℕ)) :
    tauScheduledBy z t a = 1 := by
  simp [tauScheduledBy, h]

/-- `tauScheduledBy z t a ≤ 1`. -/
theorem tauScheduledBy_le_one (z : ℕ → ℝ) (t : ℕ) (a : ℝ) :
    tauScheduledBy z t a ≤ 1 := by
  simp only [tauScheduledBy, Set.indicator_apply]
  split_ifs <;> omega

/-- The tentative cover time `Cov_τ(e) ∈ WithTop ℕ` of hyperedge `e`: the earliest `t ≥ 1` at
which at least `k_e` vertices of `e` have `τ(v) ≤ t`. -/
noncomputable def GMSSCInstance.tauCoverTime {V E : Type*}
    (H : GMSSCInstance V E) (z : V → ℕ → ℝ) (α : V → ℝ) (e : E) : WithTop ℕ :=
  let _ : Decidable (∃ t : ℕ, 1 ≤ t ∧ H.req e ≤ ∑ v ∈ H.edge e, tauScheduledBy (z v) t (α v)) :=
    Classical.dec _
  if h : ∃ t : ℕ, 1 ≤ t ∧ H.req e ≤ ∑ v ∈ H.edge e, tauScheduledBy (z v) t (α v)
    then (Nat.find h : ℕ) else ⊤

/-- Monotonicity of the indicator `tauScheduledBy z t a` in the time threshold `t`. -/
theorem tauScheduledBy_mono (z : ℕ → ℝ) (a : ℝ) {s t : ℕ} (hst : s ≤ t) :
    tauScheduledBy z s a ≤ tauScheduledBy z t a := by
  simp only [tauScheduledBy, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_trans h1 (Nat.cast_le.mpr hst)) h2
  · exact Nat.zero_le 1
  · exact le_rfl

/-- `Cov_τ(e) ≤ t` iff at least `k_e` vertices of `e` satisfy `τ(v) ≤ t` (for `t ≥ 1`). -/
theorem GMSSCInstance.tauCoverTime_le_coe_iff {V E : Type*}
    (H : GMSSCInstance V E) (z : V → ℕ → ℝ) (α : V → ℝ) (e : E) {t : ℕ} (ht : 1 ≤ t) :
    H.tauCoverTime z α e ≤ (t : WithTop ℕ) ↔
      H.req e ≤ ∑ v ∈ H.edge e, tauScheduledBy (z v) t (α v) := by
  simp only [GMSSCInstance.tauCoverTime]
  split_ifs with h
  · constructor
    · intro hle
      exact le_trans (Nat.find_spec h).2
        (Finset.sum_le_sum fun v _ ↦ tauScheduledBy_mono (z v) (α v) (Nat.cast_le.mp hle))
    · intro hcard
      exact Nat.cast_le.mpr (Nat.find_min' h ⟨ht, hcard⟩)
  · constructor
    · intro htop; exact absurd htop (not_le_of_gt (WithTop.coe_lt_top _))
    · intro hcard; exact absurd ⟨t, ht, hcard⟩ h

/-- `t ≤ Cov_τ(e)` iff strictly fewer than `k_e` vertices of `e` satisfy `τ(v) < t` (`t ≥ 1`). -/
theorem GMSSCInstance.coe_le_tauCoverTime_iff {V E : Type*}
    (H : GMSSCInstance V E) (z : V → ℕ → ℝ) (α : V → ℝ) (e : E) {t : ℕ} (ht : 1 ≤ t) :
    (t : WithTop ℕ) ≤ H.tauCoverTime z α e ↔
      ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) < H.req e := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hsum : ∑ v ∈ H.edge e, tauScheduledBefore (z v) 1 (α v) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ tauScheduledBefore_one (z v) (α v)
    rw [hsum]
    have hpos : 0 < H.req e := by have := H.req_pos e; omega
    simp only [hpos, iff_true, GMSSCInstance.tauCoverTime]
    split_ifs with h
    · exact WithTop.coe_le_coe.mpr (Nat.find_spec h).1
    · exact le_top
  · have ht1 : 1 ≤ t - 1 := by omega
    have hiff := H.tauCoverTime_le_coe_iff z α e ht1
    have hsum : ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) =
        ∑ v ∈ H.edge e, tauScheduledBy (z v) (t - 1) (α v) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [tauScheduledBefore, tauScheduledBy, Set.indicator_apply, Set.mem_ofPred_eq]
      refine if_congr ?_ rfl rfl
      cases tauSlot (z v) (α v) with
      | top =>
        exact ⟨fun h ↦ absurd h (not_lt_of_ge le_top),
          fun h ↦ absurd h (not_le_of_gt (WithTop.coe_lt_top _))⟩
      | coe m =>
        change (m : WithTop ℕ) < (t : WithTop ℕ) ↔ (m : WithTop ℕ) ≤ ((t - 1 : ℕ) : WithTop ℕ)
        rw [Nat.cast_lt, Nat.cast_le]
        omega
    rw [hsum]
    cases hτ : H.tauCoverTime z α e with
    | top =>
      simp only [le_top, true_iff]
      by_contra hge
      push Not at hge
      have := hiff.mpr hge
      rw [hτ] at this
      exact absurd this (not_le_of_gt (WithTop.coe_lt_top _))
    | coe m =>
      rw [hτ] at hiff
      change (t : WithTop ℕ) ≤ (m : WithTop ℕ) ↔ _
      rw [Nat.cast_le]
      change (m : WithTop ℕ) ≤ ((t - 1 : ℕ) : WithTop ℕ) ↔ _ at hiff
      rw [Nat.cast_le] at hiff
      omega

/-- Key pointwise bound connecting `Cov_σ(e)` to `Cov_τ(e)`: whenever `Cov_τ(e) ≤ T`,
`Cov_σ(e) ≤ k_e + ∑_{w ∉ e} 1[τ(w) ≤ T]`. -/
theorem GMSSCInstance.coverTime_rounding_le {V E : Type*} [Fintype V] [DecidableEq V]
    (H : GMSSCInstance V E) (z : V → ℕ → ℝ) (ω : RoundingSpace V) (e : E)
    {T : ℕ} (hT1 : 1 ≤ T) (hT : H.tauCoverTime z ω.1 e ≤ (T : WithTop ℕ)) :
    H.coverTime (kernelAlphaPointRounding z ω) e ≤
      H.req e + ∑ w ∈ Finset.univ \ H.edge e, tauScheduledBy (z w) T (ω.1 w) := by
  classical
  let σ := kernelAlphaPointRounding z ω
  let t₀ := H.coverTime σ e
  have ht₀1 : 1 ≤ t₀ := H.one_le_coverTime σ e
  have ht₀_card : t₀ ≤ Fintype.card V := H.coverTime_le_card σ e
  let v₀ : V := σ.symm ⟨t₀ - 1, by omega⟩
  have hv₀_time : schedTime σ v₀ = t₀ := by
    simp [v₀, schedTime_eq_succ]; omega
  have hcard_le : ((H.edge e).filter fun v ↦ schedTime σ v ≤ t₀).card = H.req e := by
    have hge : H.req e ≤ ((H.edge e).filter fun v ↦ schedTime σ v ≤ t₀).card :=
      H.req_le_card_coverTime σ e
    have hlt := (H.le_coverTime_iff σ e ht₀1).mp le_rfl
    have hsplit : (H.edge e).filter (fun v ↦ schedTime σ v ≤ t₀) ⊆
        ((H.edge e).filter (fun v ↦ schedTime σ v < t₀)) ∪ {v₀} := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hv ⊢
      rcases lt_or_eq_of_le hv.2 with hlt' | heq
      · exact Or.inl ⟨hv.1, hlt'⟩
      · exact Or.inr (schedTime_injective σ (heq.trans hv₀_time.symm))
    have hcu := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hcu
    omega
  have hv₀_tau : tauSlot (z v₀) (ω.1 v₀) ≤ T := by
    by_contra hgt
    push Not at hgt
    have hsub : (H.edge e).filter (fun v ↦ tauSlot (z v) (ω.1 v) ≤ T) ⊆
        (H.edge e).filter (fun v ↦ schedTime σ v < t₀) := by
      intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      refine ⟨hv.1, ?_⟩
      rw [← hv₀_time]
      exact kernelAlphaPointRounding_strictMono_tau z ω (lt_of_le_of_lt hv.2 hgt)
    have h1 := (H.tauCoverTime_le_coe_iff z ω.1 e hT1).mp hT
    have h1' : ∑ v ∈ H.edge e, tauScheduledBy (z v) T (ω.1 v) =
        ((H.edge e).filter fun v ↦ tauSlot (z v) (ω.1 v) ≤ T).card := by
      simp [tauScheduledBy, Set.indicator_apply]
    have h2 := (H.le_coverTime_iff σ e ht₀1).mp le_rfl
    have h3 := Finset.card_le_card hsub
    omega
  have htot : (Finset.univ.filter fun w : V ↦ schedTime σ w ≤ t₀).card = t₀ := by
    have hbij : (Finset.univ.filter fun w : V ↦ schedTime σ w ≤ t₀).card =
        (Finset.Icc 1 t₀).card := by
      refine Finset.card_bij (fun w _ ↦ schedTime σ w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_Icc.mpr ⟨schedTime_pos σ w, hw⟩
      · intro u _ v _ h; exact schedTime_injective σ h
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        refine ⟨σ.symm ⟨s - 1, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [schedTime_eq_succ, Equiv.apply_symm_apply]
          dsimp only; omega
        · rw [schedTime_eq_succ, Equiv.apply_symm_apply]
          dsimp only; omega
    rw [hbij, Nat.card_Icc]; omega
  have hsub_all : Finset.univ.filter (fun w : V ↦ schedTime σ w ≤ t₀) ⊆
      ((H.edge e).filter fun v ↦ schedTime σ v ≤ t₀) ∪
        ((Finset.univ \ H.edge e).filter fun w : V ↦ tauSlot (z w) (ω.1 w) ≤ T) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff] at hw ⊢
    by_cases hwe : w ∈ H.edge e
    · exact Or.inl ⟨hwe, hw⟩
    · refine Or.inr ⟨hwe, le_trans ?_ hv₀_tau⟩
      rw [← hv₀_time] at hw
      exact tauSlot_le_of_schedTime_le z ω hw
  have hcard_tot := le_trans (Finset.card_le_card hsub_all) (Finset.card_union_le _ _)
  have hsum_out : ∑ w ∈ Finset.univ \ H.edge e, tauScheduledBy (z w) T (ω.1 w) =
      ((Finset.univ \ H.edge e).filter fun w : V ↦ tauSlot (z w) (ω.1 w) ≤ T).card := by
    simp [tauScheduledBy, Set.indicator_apply]
  rw [htot, hcard_le, ← hsum_out] at hcard_tot
  exact hcard_tot

/-- The probability `p_t(e) = Pr[∑_{v ∈ e} Y_{v,t} ≤ k_e - 1]` that edge `e` is not covered
strictly before time `t` in `τ` (Section 2.3, equation `(7)`). -/
@[expose]
noncomputable def GMSSCInstance.uncoveredProb {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (z : V → ℕ → ℝ) (e : E) (t : ℕ) : ℝ :=
  (alphaMeasure V).real {α | ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) < H.req e}

/-- Measure-theoretic characterization of `H.uncoveredProb z e t`. -/
theorem GMSSCInstance.uncoveredProb_eq_real {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (z : V → ℕ → ℝ) (e : E) (t : ℕ) :
    H.uncoveredProb z e t =
      (alphaMeasure V).real {α | ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) < H.req e} :=
  rfl

/-- `H.uncoveredProb z e t ≤ 1`. -/
theorem GMSSCInstance.uncoveredProb_le_one {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (z : V → ℕ → ℝ) (e : E) (t : ℕ) :
    H.uncoveredProb z e t ≤ 1 := by
  let _ : IsProbabilityMeasure (alphaMeasure V) := isProbabilityMeasure_alphaMeasure V
  unfold GMSSCInstance.uncoveredProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- The upper-bound surrogate `c_z(e) = t_e + ∑_{t > t_e} p_t(e)` for `E[Cov_τ(e)]`
(Section 2.3 of `arXiv:2605.10031`). -/
@[expose]
noncomputable def GMSSCInstance.roundedEdgeCost {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (K : ℕ → ℕ → ℝ) (x : V → ℕ → ℝ) (u : E → ℕ → ℝ) (e : E) : ℝ :=
  (thresholdTime K u e : ℝ) +
    ∑' t : ℕ, if thresholdTime K u e < t then H.uncoveredProb (zV K x) e t else 0

/-- Series decomposition `c_z(e) = t_e + ∑'_{t > t_e} p_t(e)`. -/
theorem GMSSCInstance.roundedEdgeCost_eq_add_tsum {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) (K : ℕ → ℕ → ℝ) (x : V → ℕ → ℝ) (u : E → ℕ → ℝ) (e : E) :
    H.roundedEdgeCost K x u e =
      (thresholdTime K u e : ℝ) +
        ∑' t : ℕ, if thresholdTime K u e < t then H.uncoveredProb (zV K x) e t else 0 :=
  rfl

end Papers.arxiv_2605_10031
