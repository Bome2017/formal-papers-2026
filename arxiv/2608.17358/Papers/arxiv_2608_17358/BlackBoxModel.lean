module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indraveni Chebolu, Arnab Mallick, Ch A S
   Murty, Seema Pangal, B S Rajpurohit, Harmesh Rana, "Adaptive Black-Box Exactness Barriers for
   Nearest-Source Girth Estimation in CONGEST", arXiv:2608.17358,
   https://arxiv.org/abs/2608.17358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2608_17358.RankBound

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Black-Box Exactification Model and Closure Proposition

This module formalizes Section 2.2 of arXiv:2608.17358:

- **Definition 1 (`def:layer`)**: `FreshExchangeableCall`, a single fresh exchangeable
  nearest-source estimator call given a pre-sampling `σ`-field `𝒢`, together with its equivalence
  to conditional permutation-invariance and its `MeasureTheory.condExp` characterization.
- **Definition 2 (`def:blackbox`)**: `AdaptiveExactification`, an adaptive sequence of black-box
  calls with transcript filtration `(ℱ_j)_{j ≥ 0}`, stopping time `T ≥ 1`, per-call retained-source
  workload `B_j = min Q_j k_j` (Eq. (3)), and total workload `W = ∑_{j=1}^T B_j` (Eq. (4)).
- **Proposition 1 (`prop:closure`)**: `RetunedMultiScaleSpec` and its canonical Ionescu–Tulcea
  realization `RetunedMultiScaleSpec.toAdaptiveExactification`, proving that any retuning of the
  multi-scale nearest-source template via scale count/order, Bernoulli or fixed-cardinality
  sampling, adaptive capacities, and scalar-output stopping rules yields an
  `AdaptiveExactification`.
-/

public section

namespace Papers.arxiv_2608_17358

open SimpleGraph MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section MeasurabilityHelpers

private lemma measurableSet_finset_of_fintype {V : Type*} [Finite V] (E : Set (Finset V)) :
    MeasurableSet E := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hsing : ∀ S : Finset V, MeasurableSet ({S} : Set (Finset V)) := by
    intro S
    have hEq : ({S} : Set (Finset V)) =
        (⋂ a ∈ S, {T : Finset V | a ∈ T}) ∩ (⋂ a ∈ Sᶜ, {T : Finset V | a ∉ T}) := by
      ext T
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Finset.mem_compl]
      constructor
      · rintro rfl
        exact ⟨fun _ ha ↦ ha, fun _ ha ↦ ha⟩
      · rintro ⟨h1, h2⟩
        ext a
        by_cases ha : a ∈ S
        · exact ⟨fun _ ↦ ha, fun _ ↦ h1 a ha⟩
        · exact ⟨fun hT ↦ absurd hT (h2 a ha), fun hS ↦ absurd hS ha⟩
    rw [hEq]
    refine MeasurableSet.inter ?_ ?_
    · exact Finset.measurableSet_biInter S fun a _ ↦ measurableSet_mem_finset a
    · exact Finset.measurableSet_biInter Sᶜ fun a _ ↦ measurableSet_notMem_finset a
  have hE : E = ⋃ S ∈ (Finset.univ.filter fun S : Finset V ↦ S ∈ E), ({S} : Set (Finset V)) := by
    ext S
    simp
  rw [hE]
  exact Finset.measurableSet_biUnion _ fun S _ ↦ hsing S

private lemma measurable_of_fintype_finset {V α : Type*} [Finite V] [MeasurableSpace α]
    (f : Finset V → α) : Measurable f :=
  fun s _ ↦ measurableSet_finset_of_fintype (f ⁻¹' s)

private lemma measurableSet_enat (s : Set ℕ∞) : MeasurableSet s :=
  (Set.to_countable s).measurableSet

end MeasurabilityHelpers

/-! ### Definition 1 (`def:layer`): Fresh exchangeable nearest-source call -/

section FreshCall

/-- **Definition 1 (`def:layer`)**: A fresh exchangeable nearest-source call on graph `G` with
pre-sampling `σ`-field `𝒢 ≤ mΩ`, `𝒢`-measurable cardinality `Q ∈ {0, ..., |V|}` and capacity
`k ≥ 1`, and a source set `S` that is uniform among all `Q`-subsets conditional on `𝒢`. -/
structure FreshExchangeableCall {V Ω : Type*} [Fintype V] [LinearOrder V]
    (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (G : SimpleGraph V) (p : BFSParents G)
    (μ : Measure Ω) where
  /-- The pre-sampling σ-field is contained in the ambient σ-field. -/
  sub_le : 𝒢 ≤ mΩ
  /-- Pre-sampling source-set cardinality `Q ∈ {0, ..., |V|}`. -/
  card : Ω → ℕ
  /-- Pre-sampling nearest-source capacity `k ≥ 1`. -/
  cap : Ω → ℕ
  /-- Fresh sampled source set `S ⊆ V`. -/
  sample : Ω → Finset V
  /-- `Q` is `𝒢`-measurable. -/
  measurable_card : Measurable[𝒢] card
  /-- `k` is `𝒢`-measurable. -/
  measurable_cap : Measurable[𝒢] cap
  /-- `S` is measurable with respect to the ambient `σ`-field `mΩ`. -/
  measurable_sample : Measurable[mΩ] sample
  /-- `Q ≤ |V|`. -/
  card_le : ∀ ω, card ω ≤ Fintype.card V
  /-- `k ≥ 1`. -/
  one_le_cap : ∀ ω, 1 ≤ cap ω
  /-- Conditional on `𝒢`, `S` is uniform among all `Q`-subsets of `V`. -/
  cond_uniform : ∀ (A : Set Ω), MeasurableSet[𝒢] A →
    ∀ (q : ℕ), q ≤ Fintype.card V → ∀ (s : Finset V), s.card = q →
      μ (A ∩ {ω | card ω = q} ∩ {ω | sample ω = s}) =
        (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) * μ (A ∩ {ω | card ω = q})

namespace FreshExchangeableCall

variable {V Ω : Type*} [Fintype V] [LinearOrder V] {𝒢 : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] {G : SimpleGraph V} {p : BFSParents G} {μ : Measure Ω}

/-- Scalar estimator output `Estimate(G, S, k)` of the call. -/
noncomputable def output (c : FreshExchangeableCall 𝒢 G p μ) (ω : Ω) : ℕ∞ :=
  estimate G p (c.sample ω) (c.cap ω)

lemma output_eq (c : FreshExchangeableCall 𝒢 G p μ) (ω : Ω) :
    c.output ω = estimate G p (c.sample ω) (c.cap ω) := by
  unfold output; rfl

/-- Retained-source workload `B = min Q k` of the call (Equation (2)). -/
def workload (c : FreshExchangeableCall 𝒢 G p μ) (ω : Ω) : ℕ :=
  min (c.card ω) (c.cap ω)

lemma workload_eq (c : FreshExchangeableCall 𝒢 G p μ) (ω : Ω) :
    c.workload ω = min (c.card ω) (c.cap ω) := by
  unfold workload; rfl

lemma measurable_workload_pre (c : FreshExchangeableCall 𝒢 G p μ) :
    Measurable[𝒢] c.workload :=
  c.measurable_card.min c.measurable_cap

lemma measurable_workload (c : FreshExchangeableCall 𝒢 G p μ) :
    Measurable c.workload :=
  c.measurable_workload_pre.mono c.sub_le le_rfl

lemma measure_inter_event (c : FreshExchangeableCall 𝒢 G p μ) [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet[𝒢] A) {q : ℕ} (hq : q ≤ Fintype.card V)
    (E : Set (Finset V)) :
    μ (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E}) =
      (uniformSubsetPMF V q hq).toOuterMeasure E * μ (A ∩ {ω | c.card ω = q}) := by
  classical
  have hAq_meas : MeasurableSet (A ∩ {ω | c.card ω = q}) :=
    c.sub_le _ (hA.inter (c.measurable_card (measurableSet_singleton q)))
  -- First show `sample.card = q` almost everywhere on `A ∩ {card = q}`.
  have hcard_full : μ (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card = q}) =
      μ (A ∩ {ω | c.card ω = q}) := by
    have hunion : A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card = q} =
        ⋃ s ∈ (Finset.univ : Finset V).powersetCard q,
          (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω = s}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨c.sample ω, h2, h1, rfl⟩
      · rintro ⟨s, hsq, h1, hs⟩
        exact ⟨h1, hs ▸ hsq⟩
    rw [hunion, measure_biUnion_finset]
    · have hterm : ∀ s ∈ (Finset.univ : Finset V).powersetCard q,
          μ (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω = s}) =
          (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) * μ (A ∩ {ω | c.card ω = q}) := fun s hs ↦
        c.cond_uniform A hA q hq s (Finset.mem_powersetCard.mp hs).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      have hpos : ((Fintype.card V).choose q : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hq).ne'
      have htop : ((Fintype.card V).choose q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.mul_inv_cancel hpos htop, one_mul]
    · intro s₁ _ s₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    · intro s _
      exact hAq_meas.inter (c.measurable_sample (measurableSet_finset_of_fintype {s}))
  have hzero_off : μ (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card ≠ q}) = 0 := by
    have hdisj : Disjoint (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card = q})
        (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card ≠ q}) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ h2.2 h1.2
    have hunion : (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card = q}) ∪
        (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card ≠ q}) =
        A ∩ {ω | c.card ω = q} := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    have hmeas_ne : MeasurableSet (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card ≠ q}) :=
      hAq_meas.inter
        (c.measurable_sample (measurableSet_finset_of_fintype {S : Finset V | S.card ≠ q}))
    have hsum : μ (A ∩ {ω | c.card ω = q}) =
        μ (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card = q}) +
        μ (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card ≠ q}) := by
      rw [← measure_union hdisj hmeas_ne, hunion]
    rw [hcard_full] at hsum
    have hfin : μ (A ∩ {ω | c.card ω = q}) ≠ ⊤ := measure_ne_top μ _
    by_contra hb
    have hlt := ENNReal.lt_add_right hfin hb
    rw [← hsum] at hlt
    exact lt_irrefl _ hlt
  -- Split the event `sample ∈ E` by `(sample).card = q` vs `≠ q`.
  have hsplit : μ (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E}) =
      μ (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E ∧ (c.sample ω).card = q}) := by
    refine le_antisymm ?_ (measure_mono fun ω hω ↦ ⟨hω.1, hω.2.1⟩)
    calc
      μ (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E})
          ≤ μ ((A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E ∧ (c.sample ω).card = q}) ∪
              (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card ≠ q})) :=
            measure_mono fun ω hω ↦ by
              by_cases hcq : (c.sample ω).card = q
              · exact Or.inl ⟨hω.1, hω.2, hcq⟩
              · exact Or.inr ⟨hω.1, hcq⟩
      _ ≤ μ (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E ∧ (c.sample ω).card = q}) +
            μ (A ∩ {ω | c.card ω = q} ∩ {ω | (c.sample ω).card ≠ q}) := measure_union_le _ _
      _ = μ (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E ∧ (c.sample ω).card = q}) := by
            rw [hzero_off, add_zero]
  rw [hsplit]
  have hunionE : A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E ∧ (c.sample ω).card = q} =
      ⋃ s ∈ ((Finset.univ : Finset V).powersetCard q).filter (· ∈ E),
        (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω = s}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨h1, hE, hcq⟩
      exact ⟨c.sample ω, ⟨hcq, hE⟩, h1, rfl⟩
    · rintro ⟨s, ⟨hsq, hsE⟩, h1, rfl⟩
      exact ⟨h1, hsE, hsq⟩
  rw [hunionE, measure_biUnion_finset]
  · have hterm : ∀ s ∈ ((Finset.univ : Finset V).powersetCard q).filter (· ∈ E),
        μ (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω = s}) =
        (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) * μ (A ∩ {ω | c.card ω = q}) := fun s hs ↦
      c.cond_uniform A hA q hq s (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      uniformSubsetPMF_toOuterMeasure hq E, div_eq_mul_inv]
  · intro s₁ _ s₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  · intro s _
    exact hAq_meas.inter (c.measurable_sample (measurableSet_finset_of_fintype {s}))

lemma ae_sample_card_eq (c : FreshExchangeableCall 𝒢 G p μ) [IsFiniteMeasure μ] :
    ∀ᵐ ω ∂μ, (c.sample ω).card = c.card ω := by
  classical
  rw [ae_iff]
  have hsub : {ω | ¬ (c.sample ω).card = c.card ω} ⊆
      ⋃ q ∈ Finset.range (Fintype.card V + 1),
        (Set.univ ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ {S : Finset V | S.card ≠ q}}) := by
    intro ω hω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.univ_inter, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨c.card ω, Nat.lt_succ_of_le (c.card_le ω), rfl, hω⟩
  refine measure_mono_null hsub ?_
  have hnull : μ (⋃ q ∈ ((Finset.range (Fintype.card V + 1) : Finset ℕ) : Set ℕ),
      (Set.univ ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ {S : Finset V | S.card ≠ q}})) = 0 := by
    rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
    intro q hq
    have hqle : q ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [c.measure_inter_event MeasurableSet.univ hqle {S : Finset V | S.card ≠ q},
      uniformSubsetPMF_toOuterMeasure hqle]
    simp
  simpa using hnull

omit [LinearOrder V] in
/-- **Definition 1 equivalence**: given `|S| = Q` a.e., conditional uniformity among `Q`-subsets
given `𝒢` is equivalent to conditional permutation-invariance given `𝒢` and `Q`. -/
theorem cond_uniform_iff_perm_invariant
    {card : Ω → ℕ} {sample : Ω → Finset V}
    (hsub : 𝒢 ≤ mΩ) (hcard_meas : Measurable[𝒢] card) (hsample_meas : Measurable[mΩ] sample)
    (hae : ∀ᵐ ω ∂μ, (sample ω).card = card ω) :
    (∀ (A : Set Ω), MeasurableSet[𝒢] A →
      ∀ (q : ℕ), q ≤ Fintype.card V → ∀ (s : Finset V), s.card = q →
        μ (A ∩ {ω | card ω = q} ∩ {ω | sample ω = s}) =
          (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) * μ (A ∩ {ω | card ω = q})) ↔
    (∀ (τ : Equiv.Perm V) (A : Set Ω), MeasurableSet[𝒢] A →
      ∀ (q : ℕ), q ≤ Fintype.card V → ∀ (s : Finset V),
        μ (A ∩ {ω | card ω = q} ∩ {ω | sample ω = s.map τ.toEmbedding}) =
          μ (A ∩ {ω | card ω = q} ∩ {ω | sample ω = s})) := by
  classical
  constructor
  · intro hunif τ A hA q hq s
    by_cases hsq : s.card = q
    · have hmap : (s.map τ.toEmbedding).card = q := by rw [Finset.card_map, hsq]
      rw [hunif A hA q hq _ hmap, hunif A hA q hq _ hsq]
    · have hzero : ∀ t : Finset V, t.card ≠ q →
          μ (A ∩ {ω | card ω = q} ∩ {ω | sample ω = t}) = 0 := fun t ht ↦
        measure_mono_null (fun ω hω ↦ by
          change ¬ (sample ω).card = card ω
          rw [hω.2, hω.1.2]; exact ht) hae
      rw [hzero _ (by rw [Finset.card_map]; exact hsq), hzero _ hsq]
  · intro hinv A hA q hq s hsq
    have hAq_meas : MeasurableSet (A ∩ {ω | card ω = q}) :=
      hsub _ (hA.inter (hcard_meas (measurableSet_singleton q)))
    have hconst : ∀ t ∈ (Finset.univ : Finset V).powersetCard q,
        μ (A ∩ {ω | card ω = q} ∩ {ω | sample ω = t}) =
        μ (A ∩ {ω | card ω = q} ∩ {ω | sample ω = s}) := by
      intro t ht
      have htc : t.card = s.card := (Finset.mem_powersetCard.mp ht).2.trans hsq.symm
      obtain ⟨τ, hτ⟩ := exists_perm_map_eq htc
      have hmap : t.map τ.toEmbedding = s := by
        ext v
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact (hτ u).mpr hu
        · intro hv; exact ⟨τ.symm v, (hτ (τ.symm v)).mp (by simpa using hv), by simp⟩
      rw [← hmap, hinv τ A hA q hq t]
    have hunion : μ (A ∩ {ω | card ω = q}) =
        μ (A ∩ {ω | card ω = q} ∩ {ω | (sample ω).card = q}) := by
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      have hnull : μ (A ∩ {ω | card ω = q} ∩ {ω | (sample ω).card ≠ q}) = 0 :=
        measure_mono_null (fun ω hω ↦ by
          change ¬ (sample ω).card = card ω
          rw [hω.1.2]; exact hω.2) hae
      calc
        μ (A ∩ {ω | card ω = q})
            ≤ μ ((A ∩ {ω | card ω = q} ∩ {ω | (sample ω).card = q}) ∪
                (A ∩ {ω | card ω = q} ∩ {ω | (sample ω).card ≠ q})) :=
              measure_mono fun ω hω ↦ by
                by_cases h : (sample ω).card = q
                · exact Or.inl ⟨hω, h⟩
                · exact Or.inr ⟨hω, h⟩
        _ ≤ μ (A ∩ {ω | card ω = q} ∩ {ω | (sample ω).card = q}) +
              μ (A ∩ {ω | card ω = q} ∩ {ω | (sample ω).card ≠ q}) := measure_union_le _ _
        _ = μ (A ∩ {ω | card ω = q} ∩ {ω | (sample ω).card = q}) := by rw [hnull, add_zero]
    have hbi : A ∩ {ω | card ω = q} ∩ {ω | (sample ω).card = q} =
        ⋃ t ∈ (Finset.univ : Finset V).powersetCard q,
          (A ∩ {ω | card ω = q} ∩ {ω | sample ω = t}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨sample ω, h2, h1, rfl⟩
      · rintro ⟨t, htq, h1, rfl⟩; exact ⟨h1, htq⟩
    have hsum : μ (A ∩ {ω | card ω = q}) =
        ((Fintype.card V).choose q : ℝ≥0∞) *
          μ (A ∩ {ω | card ω = q} ∩ {ω | sample ω = s}) := by
      rw [hunion, hbi, measure_biUnion_finset]
      · rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, nsmul_eq_mul]
      · intro s₁ _ s₂ _ hne
        exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
      · intro t _
        exact hAq_meas.inter (hsample_meas (measurableSet_finset_of_fintype {t}))
    rw [hsum, ← mul_assoc]
    have hpos : ((Fintype.card V).choose q : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hq).ne'
    have htop : ((Fintype.card V).choose q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.inv_mul_cancel hpos htop, one_mul]

/-- Conditional expectation characterization of a `FreshExchangeableCall` in terms of
`MeasureTheory.condExp`. -/
theorem condExp_event_ae_eq (c : FreshExchangeableCall 𝒢 G p μ) [IsFiniteMeasure μ]
    (E : Set (Finset V)) :
    μ[(fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) (c.sample ω)) | 𝒢] =ᵐ[μ]
      fun ω ↦ ((uniformSubsetPMF V (c.card ω) (c.card_le ω)).toOuterMeasure E).toReal := by
  classical
  let g : Ω → ℝ := fun ω ↦
    ((uniformSubsetPMF V (c.card ω) (c.card_le ω)).toOuterMeasure E).toReal
  have hg_meas : StronglyMeasurable[𝒢] g := by
    let φ : ℕ → ℝ := fun q ↦
      if hq : q ≤ Fintype.card V then ((uniformSubsetPMF V q hq).toOuterMeasure E).toReal else 0
    have hEq : g = φ ∘ c.card := by
      ext ω
      simp [g, φ, c.card_le ω]
    rw [hEq]
    exact ((measurable_of_countable φ).comp c.measurable_card).stronglyMeasurable
  have hg_bdd : ∀ ω, ‖g ω‖ ≤ 1 := by
    intro ω
    have hle1 : (uniformSubsetPMF V (c.card ω) (c.card_le ω)).toOuterMeasure E ≤ 1 := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_finset_of_fintype E)]
      exact prob_le_one
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
  have hf_int : Integrable (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) (c.sample ω)) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · exact ((measurable_of_fintype_finset (E.indicator (fun _ ↦ (1 : ℝ)))).comp
        c.measurable_sample).aestronglyMeasurable
    · by_cases h : c.sample ω ∈ E <;> simp [h]
  have hg_int : Integrable g μ :=
    Integrable.of_bound (hg_meas.mono c.sub_le).aestronglyMeasurable 1 (ae_of_all _ hg_bdd)
  have _ : SigmaFinite (μ.trim c.sub_le) := (isFiniteMeasure_trim c.sub_le).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq c.sub_le hf_int
    (fun s _ _ ↦ hg_int.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
  intro A hA _
  -- Partition `A` by `c.card ω = q` (`q ≤ |V|`).
  have hpart : A = ⋃ q ∈ Finset.range (Fintype.card V + 1), (A ∩ {ω | c.card ω = q}) := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω; exact ⟨c.card ω, Nat.lt_succ_of_le (c.card_le ω), hω, rfl⟩
    · rintro ⟨_, _, hω, _⟩; exact hω
  have hdisj : Set.Pairwise (Finset.range (Fintype.card V + 1) : Set ℕ)
      (Function.onFun Disjoint fun q ↦ A ∩ {ω | c.card ω = q}) := by
    intro q₁ _ q₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hmeas_q : ∀ q ∈ Finset.range (Fintype.card V + 1),
      MeasurableSet (A ∩ {ω | c.card ω = q}) :=
    fun q _ ↦ c.sub_le _ (hA.inter (c.measurable_card (measurableSet_singleton q)))
  rw [hpart, integral_biUnion_finset _ hmeas_q hdisj (fun _ _ ↦ hg_int.integrableOn),
      integral_biUnion_finset _ hmeas_q hdisj (fun _ _ ↦ hf_int.integrableOn)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqle : q ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  set cval : ℝ := ((uniformSubsetPMF V q hqle).toOuterMeasure E).toReal
  have hLHS : ∫ ω in A ∩ {ω | c.card ω = q}, g ω ∂μ = cval * μ.real (A ∩ {ω | c.card ω = q}) := by
    have heq : Set.EqOn g (fun _ ↦ cval) (A ∩ {ω | c.card ω = q}) := by
      intro ω hω
      have hcq : c.card ω = q := hω.2
      simp only [g, cval]
      congr 2
      subst hcq
      rfl
    rw [setIntegral_congr_fun (hmeas_q q hq) heq, setIntegral_const, smul_eq_mul, mul_comm]
  have hRHS : ∫ ω in A ∩ {ω | c.card ω = q}, E.indicator (fun _ ↦ (1 : ℝ)) (c.sample ω) ∂μ =
      μ.real (A ∩ {ω | c.card ω = q} ∩ {ω | c.sample ω ∈ E}) := by
    have hind : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) (c.sample ω)) =
        (c.sample ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    rw [hind, setIntegral_indicator (c.measurable_sample (measurableSet_finset_of_fintype E)),
      setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [hLHS, hRHS]
  have hmeas := c.measure_inter_event hA hqle E
  have hreal := congrArg ENNReal.toReal hmeas
  simp only [measureReal_def, ENNReal.toReal_mul] at hreal ⊢
  exact hreal.symm

end FreshExchangeableCall

end FreshCall

/-! ### Definition 2 (`def:blackbox`): Black-box exactification with adaptive stopping -/

section AdaptiveModel

/-- **Definition 2 (`def:blackbox`)**: An adaptive black-box exactification on graph `G` over a
probability space `(Ω, mΩ, μ)`, consisting of a controller-visible transcript filtration
`(ℱ_j)_{j ≥ 0}`, pre-sampling `σ`-fields `𝒢_j ≥ ℱ_j`, an `ℱ`-stopping time `T ≥ 1` (`T < ∞` a.s.),
and a sequence of `FreshExchangeableCall`s (Definition 1) on each continuation event
`L_{j+1} = {T ≥ j + 1}` whose scalar outputs `M_{j+1}` enter `ℱ_{j+1}`. (Calls are 0-indexed:
index `j` represents call `j + 1`.) -/
structure AdaptiveExactification {V Ω : Type*} [Fintype V] [LinearOrder V]
    [mΩ : MeasurableSpace Ω] (G : SimpleGraph V) (p : BFSParents G)
    (μ : Measure Ω) where
  /-- Controller-visible transcript filtration `(ℱ_j)_{j ≥ 0}`. -/
  transcript : Filtration ℕ mΩ
  /-- Pre-sampling `σ`-field `𝒢_j` immediately before call `j + 1`. -/
  preSampling : ℕ → MeasurableSpace Ω
  /-- `ℱ_j ≤ 𝒢_j` for every `j`. -/
  transcript_le_preSampling : ∀ j, transcript j ≤ preSampling j
  /-- Adaptive stopping time `T ≥ 1` (`WithTop ℕ`). -/
  stopTime : Ω → WithTop ℕ
  /-- `T` is a stopping time with respect to `transcript`. -/
  isStoppingTime : IsStoppingTime transcript stopTime
  /-- At least one call is executed (`1 ≤ T`). -/
  one_le_stopTime : ∀ ω, (1 : WithTop ℕ) ≤ stopTime ω
  /-- `T < ∞` almost surely. -/
  stopTime_lt_top_ae : ∀ᵐ ω ∂μ, stopTime ω ≠ ⊤
  /-- Call `j + 1`, restricted to the continuation event `L_{j+1} = {T ≥ j + 1}`, is a
  `FreshExchangeableCall` (Definition 1) with respect to `𝒢_j`. -/
  call : ∀ j : ℕ, FreshExchangeableCall (preSampling j) G p
    (μ.restrict {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ stopTime ω})
  /-- Scalar estimator output `M_{j+1}` enters `ℱ_{j+1}`. -/
  measurable_callOutput : ∀ j : ℕ, Measurable[transcript (j + 1)] (call j).output

namespace AdaptiveExactification

variable {V Ω : Type*} [Fintype V] [LinearOrder V] [mΩ : MeasurableSpace Ω]
  {G : SimpleGraph V} {p : BFSParents G} {μ : Measure Ω}

/-- `𝒢_j ≤ mΩ` for every `j`. -/
lemma preSampling_le (𝒜 : AdaptiveExactification G p μ) (j : ℕ) : 𝒜.preSampling j ≤ mΩ :=
  (𝒜.call j).sub_le

/-- Source cardinality `Q_{j+1}` of call `j + 1`. -/
def card (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) : ℕ :=
  (𝒜.call j).card ω

/-- Nearest-source capacity `k_{j+1}` of call `j + 1`. -/
def cap (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) : ℕ :=
  (𝒜.call j).cap ω

/-- Fresh sampled source set `S_{j+1}` of call `j + 1`. -/
def sample (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) : Finset V :=
  (𝒜.call j).sample ω

lemma measurable_card (𝒜 : AdaptiveExactification G p μ) (j : ℕ) :
    Measurable[𝒜.preSampling j] (𝒜.card j) :=
  (𝒜.call j).measurable_card

lemma measurable_cap (𝒜 : AdaptiveExactification G p μ) (j : ℕ) :
    Measurable[𝒜.preSampling j] (𝒜.cap j) :=
  (𝒜.call j).measurable_cap

lemma measurable_sample (𝒜 : AdaptiveExactification G p μ) (j : ℕ) :
    Measurable (𝒜.sample j) :=
  (𝒜.call j).measurable_sample

lemma card_le (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) :
    𝒜.card j ω ≤ Fintype.card V :=
  (𝒜.call j).card_le ω

lemma one_le_cap (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) :
    1 ≤ 𝒜.cap j ω :=
  (𝒜.call j).one_le_cap ω

/-- Scalar output `M_{j+1} = Estimate(G, S_{j+1}, k_{j+1})` of call `j + 1`. -/
noncomputable def callOutput (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) : ℕ∞ :=
  (𝒜.call j).output ω

lemma callOutput_eq (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) :
    𝒜.callOutput j ω = estimate G p (𝒜.sample j ω) (𝒜.cap j ω) := by
  unfold callOutput FreshExchangeableCall.output sample cap; rfl

/-- Continuation event `L_{j+1} = {T ≥ j + 1}` that call `j + 1` is executed. -/
def continueEvent (𝒜 : AdaptiveExactification G p μ) (j : ℕ) : Set Ω :=
  {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ 𝒜.stopTime ω}

lemma mem_continueEvent_iff (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) :
    ω ∈ 𝒜.continueEvent j ↔ ((j + 1 : ℕ) : WithTop ℕ) ≤ 𝒜.stopTime ω := by
  unfold continueEvent; rfl

lemma continueEvent_eq_compl_le (𝒜 : AdaptiveExactification G p μ) (j : ℕ) :
    𝒜.continueEvent j = {ω | 𝒜.stopTime ω ≤ (j : WithTop ℕ)}ᶜ := by
  ext ω
  simp only [continueEvent, Set.mem_ofPred_eq, Set.mem_compl_iff]
  cases h : 𝒜.stopTime ω with
  | top => simp
  | coe m =>
    change (WithTop.some (j + 1) ≤ WithTop.some m) ↔ ¬(WithTop.some m ≤ WithTop.some j)
    simp only [WithTop.coe_le_coe, not_le]
    omega

lemma measurableSet_continueEvent (𝒜 : AdaptiveExactification G p μ) (j : ℕ) :
    MeasurableSet[𝒜.preSampling j] (𝒜.continueEvent j) := by
  rw [𝒜.continueEvent_eq_compl_le j]
  exact 𝒜.transcript_le_preSampling j _ (𝒜.isStoppingTime j).compl

/-- Final returned value `min_{1 ≤ j ≤ T} M_j ∈ ℕ∞` of the black-box exactification. -/
noncomputable def output (𝒜 : AdaptiveExactification G p μ) (ω : Ω) : ℕ∞ :=
  ⨅ (j : ℕ) (_ : ω ∈ 𝒜.continueEvent j), 𝒜.callOutput j ω

/-- Retained-source workload `B_{j+1} = min Q_{j+1} k_{j+1}` of call `j + 1` (Equation (3)). -/
noncomputable def callWorkload (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) : ℕ :=
  (𝒜.call j).workload ω

lemma callWorkload_eq (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) :
    𝒜.callWorkload j ω = min (𝒜.card j ω) (𝒜.cap j ω) := by
  unfold callWorkload FreshExchangeableCall.workload card cap; rfl

lemma measurable_callWorkload (𝒜 : AdaptiveExactification G p μ) (j : ℕ) :
    Measurable (𝒜.callWorkload j) :=
  (𝒜.call j).measurable_workload

/-- Extended total retained-source workload `W = ∑_{j=1}^T B_j` in `ℝ≥0∞` (Equation (4)). -/
noncomputable def totalWorkloadENNReal (𝒜 : AdaptiveExactification G p μ) (ω : Ω) : ℝ≥0∞ :=
  ∑' j : ℕ, (𝒜.continueEvent j).indicator (fun ω' ↦ (𝒜.callWorkload j ω' : ℝ≥0∞)) ω

/-- Real-valued total retained-source workload `W = ∑_{j=1}^T B_j` (Equation (4)). -/
noncomputable def totalWorkload (𝒜 : AdaptiveExactification G p μ) (ω : Ω) : ℝ :=
  (𝒜.totalWorkloadENNReal ω).toReal

lemma totalWorkload_eq_toReal (𝒜 : AdaptiveExactification G p μ) (ω : Ω) :
    𝒜.totalWorkload ω = (𝒜.totalWorkloadENNReal ω).toReal := by
  unfold totalWorkload; rfl

lemma totalWorkload_nonneg (𝒜 : AdaptiveExactification G p μ) (ω : Ω) :
    0 ≤ 𝒜.totalWorkload ω := by
  rw [𝒜.totalWorkload_eq_toReal]
  exact ENNReal.toReal_nonneg

lemma totalWorkloadENNReal_eq_tsum (𝒜 : AdaptiveExactification G p μ) (ω : Ω) :
    𝒜.totalWorkloadENNReal ω =
      ∑' j : ℕ, (𝒜.continueEvent j).indicator (fun ω' ↦ (𝒜.callWorkload j ω' : ℝ≥0∞)) ω := by
  unfold totalWorkloadENNReal
  rfl

lemma totalWorkloadENNReal_of_stopTime_eq (𝒜 : AdaptiveExactification G p μ) {ω : Ω} {m : ℕ}
    (hT : 𝒜.stopTime ω = (m : WithTop ℕ)) :
    𝒜.totalWorkloadENNReal ω = ∑ j ∈ Finset.range m, (𝒜.callWorkload j ω : ℝ≥0∞) := by
  unfold totalWorkloadENNReal
  rw [tsum_eq_sum (s := Finset.range m)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hmem : ω ∈ 𝒜.continueEvent j := by
      simp only [continueEvent, Set.mem_ofPred_eq, hT]
      exact WithTop.coe_le_coe.mpr hj_lt
    exact Set.indicator_of_mem hmem _
  · intro j hj
    have hge : m ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
    have hnot : ω ∉ 𝒜.continueEvent j := by
      simp only [continueEvent, Set.mem_ofPred_eq, hT, not_le]
      exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hge)
    exact Set.indicator_of_notMem hnot _

lemma totalWorkload_of_stopTime_eq (𝒜 : AdaptiveExactification G p μ) {ω : Ω} {m : ℕ}
    (hT : 𝒜.stopTime ω = (m : WithTop ℕ)) :
    𝒜.totalWorkload ω = ∑ j ∈ Finset.range m, (𝒜.callWorkload j ω : ℝ) := by
  unfold totalWorkload
  rw [𝒜.totalWorkloadENNReal_of_stopTime_eq hT,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.natCast_ne_top _)]
  simp

lemma totalWorkloadENNReal_ne_top_ae (𝒜 : AdaptiveExactification G p μ) :
    ∀ᵐ ω ∂μ, 𝒜.totalWorkloadENNReal ω ≠ ⊤ := by
  filter_upwards [𝒜.stopTime_lt_top_ae] with ω hT
  cases hm : 𝒜.stopTime ω with
  | top => exact absurd hm hT
  | coe m =>
    rw [𝒜.totalWorkloadENNReal_of_stopTime_eq hm]
    exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.natCast_ne_top _

lemma measurable_totalWorkloadENNReal (𝒜 : AdaptiveExactification G p μ) :
    Measurable 𝒜.totalWorkloadENNReal := by
  unfold totalWorkloadENNReal
  refine Measurable.tsum fun j ↦ ?_
  have hB : Measurable (fun ω ↦ (𝒜.callWorkload j ω : ℝ≥0∞)) := by
    have hm1 := (𝒜.measurable_card j).mono (𝒜.preSampling_le j) le_rfl
    have hm2 := (𝒜.measurable_cap j).mono (𝒜.preSampling_le j) le_rfl
    exact measurable_from_top.comp (hm1.min hm2)
  have hL : MeasurableSet (𝒜.continueEvent j) :=
    𝒜.preSampling_le j _ (𝒜.measurableSet_continueEvent j)
  exact hB.indicator hL

lemma measurable_totalWorkload (𝒜 : AdaptiveExactification G p μ) :
    Measurable 𝒜.totalWorkload :=
  𝒜.measurable_totalWorkloadENNReal.ennreal_toReal

/-- Because `Estimate(G, S, k) ≥ G.egirth` on every call, when `T ω < ∞` the final minimum equals
`G.egirth` (assumed finite) only if at least one executed call outputs `G.egirth`. -/
lemma exists_callOutput_eq_egirth_of_output_eq {𝒜 : AdaptiveExactification G p μ} {ω : Ω}
    (hg : G.egirth ≠ ⊤) (hT : 𝒜.stopTime ω ≠ ⊤) (hout : 𝒜.output ω = G.egirth) :
    ∃ j : ℕ, ω ∈ 𝒜.continueEvent j ∧ 𝒜.callOutput j ω = G.egirth := by
  cases hm : 𝒜.stopTime ω with
  | top => exact absurd hm hT
  | coe m =>
    by_contra hno
    push Not at hno
    have hgt : ∀ j : ℕ, ω ∈ 𝒜.continueEvent j → G.egirth < 𝒜.callOutput j ω := fun j hj ↦
      lt_of_le_of_ne (egirth_le_estimate G p (𝒜.sample j ω) (𝒜.cap j ω)) (Ne.symm (hno j hj))
    have hsucc : ∀ j : ℕ, ω ∈ 𝒜.continueEvent j → G.egirth + 1 ≤ 𝒜.callOutput j ω := fun j hj ↦
      Order.add_one_le_of_lt (hgt j hj)
    have hle : G.egirth + 1 ≤ 𝒜.output ω := le_iInf fun j ↦ le_iInf fun hj ↦ hsucc j hj
    rw [hout] at hle
    have hcoe : (G.egirth.toNat : ℕ∞) = G.egirth := ENat.natCast_toNat hg
    rw [← hcoe] at hle
    have hnat : G.egirth.toNat + 1 ≤ G.egirth.toNat := by exact_mod_cast hle
    omega

/-- Restricting `μ` to the continuation event `L_{j+1} = {T ≥ j + 1}` yields call `j + 1` as a
`FreshExchangeableCall` with respect to `𝒢_j`. -/
noncomputable def callOnContinue (𝒜 : AdaptiveExactification G p μ) (j : ℕ) :
    FreshExchangeableCall (𝒜.preSampling j) G p (μ.restrict (𝒜.continueEvent j)) :=
  𝒜.call j

lemma callOnContinue_card (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) :
    (𝒜.callOnContinue j).card ω = 𝒜.card j ω := by
  unfold callOnContinue card; rfl

lemma callOnContinue_sample (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) :
    (𝒜.callOnContinue j).sample ω = 𝒜.sample j ω := by
  unfold callOnContinue sample; rfl

lemma callOnContinue_output (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) :
    (𝒜.callOnContinue j).output ω = 𝒜.callOutput j ω := by
  unfold callOnContinue callOutput; rfl

lemma callOnContinue_workload (𝒜 : AdaptiveExactification G p μ) (j : ℕ) (ω : Ω) :
    (𝒜.callOnContinue j).workload ω = 𝒜.callWorkload j ω := by
  unfold callOnContinue callWorkload; rfl

end AdaptiveExactification

end AdaptiveModel

/-! ### Proposition 1 (`prop:closure`): Closure under direct retuning of the multi-scale template -/

section ClosureProposition

/-- Per-call sampling mode allowed when retuning the multi-scale template: either fixed uniform
source-set cardinality `q ∈ {0, ..., n}` or independent Bernoulli(`p`) vertex sampling. -/
inductive SamplingMode (n : ℕ) where
  /-- Fixed uniform source-set cardinality `q ∈ {0, ..., n}`. -/
  | fixedCard (q : Fin (n + 1)) : SamplingMode n
  /-- Independent Bernoulli(`prob`) vertex inclusion. -/
  | bernoulli (prob : Set.Icc (0 : ℝ) 1) : SamplingMode n

/-- Discrete distribution on `Finset V` induced by a `SamplingMode`. -/
noncomputable def samplingModePMF (V : Type*) [Fintype V] :
    SamplingMode (Fintype.card V) → PMF (Finset V)
  | .fixedCard q => uniformSubsetPMF V q.val (Nat.lt_succ_iff.mp q.isLt)
  | .bernoulli prob => bernoulliSubsetPMF V prob

/-- Every `SamplingMode` (fixed-cardinality or Bernoulli) is conditionally uniform on `q`-subsets
given its realized cardinality `q`. -/
theorem samplingModePMF_cond_card {V : Type*} [Fintype V]
    (m : SamplingMode (Fintype.card V)) {q : ℕ} (hq : q ≤ Fintype.card V)
    {s : Finset V} (hs : s.card = q) :
    samplingModePMF V m s =
      (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) *
        (samplingModePMF V m).toOuterMeasure {T : Finset V | T.card = q} := by
  cases m with
  | bernoulli prob =>
    exact bernoulliSubsetPMF_cond_card prob hq hs
  | fixedCard q₀ =>
    exact uniformSubsetPMF_cond_card (Nat.lt_succ_iff.mp q₀.isLt) hq hs

/-- Specification of an algorithm obtained by retuning the multi-scale nearest-source template
solely through: (i) number/order of calls, (ii) per-call Bernoulli or fixed-cardinality sampling
modes, (iii) per-call capacities `≥ 1`, and (iv) adaptive parameter and continuation/stopping
decisions depending only on previous scalar estimator outputs. -/
structure RetunedMultiScaleSpec {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) where
  /-- Continuation decision after observing the first `j` scalar outputs (`true` = execute call
  `j + 1`, `false` = stop). -/
  continueStep : (j : ℕ) → (Fin j → ℕ∞) → Bool
  /-- At least one call is executed (`continueStep 0 = true`). -/
  continueStep_zero : ∀ h, continueStep 0 h = true
  /-- Sampling mode (Bernoulli or fixed cardinality) chosen for call `j + 1`. -/
  mode : (j : ℕ) → (Fin j → ℕ∞) → SamplingMode (Fintype.card V)
  /-- Nearest-source capacity `k_{j+1} ≥ 1` chosen for call `j + 1`. -/
  cap : (j : ℕ) → (Fin j → ℕ∞) → ℕ+

namespace RetunedMultiScaleSpec

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

/-- Scalar transcript `(M_0, ..., M_{j-1}) : Fin j → ℕ∞` observed by the controller before
call `j + 1`, computed solely from the prefix of fresh source samples `(S_0, ..., S_{j-1})`. -/
noncomputable def transcript (spec : RetunedMultiScaleSpec G) (p : BFSParents G) :
    (j : ℕ) → (ℕ → Finset V) → (Fin j → ℕ∞)
  | 0, _ => Fin.elim0
  | j + 1, ω =>
    let prev := spec.transcript p j ω
    Fin.snoc prev (estimate G p (ω j) (spec.cap j prev).val)

lemma transcript_depends_prefix (spec : RetunedMultiScaleSpec G) (p : BFSParents G) :
    ∀ (j : ℕ) {ω₁ ω₂ : ℕ → Finset V}, (∀ i < j, ω₁ i = ω₂ i) →
      spec.transcript p j ω₁ = spec.transcript p j ω₂
  | 0, _, _, _ => Subsingleton.elim _ _
  | j + 1, ω₁, ω₂, h => by
    simp only [transcript]
    have hprev := spec.transcript_depends_prefix p j (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    rw [hprev, h j (Nat.lt_succ_self j)]

/-- Prefix evaluation of `transcript (j + 1)` on `(Π i : Finset.Iic j, Finset V)`. -/
noncomputable def prefixTranscript (spec : RetunedMultiScaleSpec G) (p : BFSParents G)
    (j : ℕ) (x : Π _ : Finset.Iic j, Finset V) : Fin (j + 1) → ℕ∞ :=
  spec.transcript p (j + 1) (fun i ↦ if h : i ≤ j then x ⟨i, Finset.mem_Iic.mpr h⟩ else ∅)

lemma prefixTranscript_frestrictLe (spec : RetunedMultiScaleSpec G) (p : BFSParents G)
    (j : ℕ) (ω : ℕ → Finset V) :
    spec.prefixTranscript p j (Preorder.frestrictLe j ω) = spec.transcript p (j + 1) ω := by
  apply spec.transcript_depends_prefix p (j + 1)
  intro i hi
  have hle : i ≤ j := Nat.lt_succ_iff.mp hi
  simp [hle, Preorder.frestrictLe]

/-- Initial fresh-sample distribution `μ₀` for call 1. -/
noncomputable def initMeasure (spec : RetunedMultiScaleSpec G) : Measure (Finset V) :=
  (samplingModePMF V (spec.mode 0 Fin.elim0)).toMeasure

instance instIsProbabilityMeasureInit (spec : RetunedMultiScaleSpec G) :
    IsProbabilityMeasure spec.initMeasure := by
  unfold initMeasure
  infer_instance

/-- Step `j` Markov transition kernel sampling `S_{j+1}` freshly from `spec.mode (j + 1)`
evaluated on the scalar transcript `(M_0, ..., M_j)`. -/
noncomputable def stepKernel (spec : RetunedMultiScaleSpec G) (p : BFSParents G) (j : ℕ) :
    Kernel (Π _ : Finset.Iic j, Finset V) (Finset V) :=
  Kernel.mk
    (fun x ↦ (samplingModePMF V (spec.mode (j + 1) (spec.prefixTranscript p j x))).toMeasure)
    (by
      classical
      intro s _
      have hfin_meas : ∀ A : Set (Π _ : Finset.Iic j, Finset V), MeasurableSet A := by
        intro A
        have hsing : ∀ x : (Π _ : Finset.Iic j, Finset V), MeasurableSet ({x} : Set _) := by
          intro x
          have hEq : ({x} : Set (Π _ : Finset.Iic j, Finset V)) =
              ⋂ i : Finset.Iic j, (fun y : Π _ : Finset.Iic j, Finset V ↦ y i) ⁻¹' {x i} := by
            ext y; simp [funext_iff]
          rw [hEq]
          exact MeasurableSet.iInter fun i ↦
            (measurable_pi_apply i) (measurableSet_finset_of_fintype {x i})
        have hA : A = ⋃ x ∈ (Finset.univ.filter fun x ↦ x ∈ A), ({x} : Set _) := by
          ext x; simp
        rw [hA]
        exact Finset.measurableSet_biUnion _ fun x _ ↦ hsing x
      exact hfin_meas _)

instance instIsMarkovKernelStep (spec : RetunedMultiScaleSpec G) (p : BFSParents G) (j : ℕ) :
    IsMarkovKernel (spec.stepKernel p j) := by
  refine ⟨fun x ↦ ?_⟩
  change IsProbabilityMeasure
    (samplingModePMF V (spec.mode (j + 1) (spec.prefixTranscript p j x))).toMeasure
  infer_instance

/-- Canonical Ionescu–Tulcea trajectory probability measure on `ℕ → Finset V` induced by `spec`. -/
noncomputable def trajMeasure (spec : RetunedMultiScaleSpec G) (p : BFSParents G) :
    Measure (ℕ → Finset V) :=
  ProbabilityTheory.Kernel.trajMeasure spec.initMeasure (spec.stepKernel p)

instance instIsProbabilityMeasureTraj (spec : RetunedMultiScaleSpec G) (p : BFSParents G) :
    IsProbabilityMeasure (spec.trajMeasure p) := by
  unfold trajMeasure
  infer_instance

/-- Adaptive stopping time `T` induced by `spec.continueStep`: the first index `n` where
`continueStep n (transcript n ω) = false`, or `⊤` if the algorithm never stops. -/
noncomputable def stopTime (spec : RetunedMultiScaleSpec G) (p : BFSParents G)
    (ω : ℕ → Finset V) : WithTop ℕ :=
  ⨅ (n : ℕ) (_ : spec.continueStep n (spec.transcript p n ω) = false), (n : WithTop ℕ)

lemma one_le_stopTime (spec : RetunedMultiScaleSpec G) (p : BFSParents G)
    (ω : ℕ → Finset V) : (1 : WithTop ℕ) ≤ spec.stopTime p ω := by
  refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
  cases n with
  | zero =>
    rw [spec.continueStep_zero] at hn
    cases hn
  | succ m =>
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)

lemma stopTime_le_iff (spec : RetunedMultiScaleSpec G) (p : BFSParents G)
    (ω : ℕ → Finset V) (n : ℕ) :
    spec.stopTime p ω ≤ (n : WithTop ℕ) ↔
      ∃ m ≤ n, spec.continueStep m (spec.transcript p m ω) = false := by
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hgt : ∀ m : ℕ, spec.continueStep m (spec.transcript p m ω) = false →
        ((n + 1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) := by
      intro m hm
      have hlt : n < m := by
        by_contra hnm
        exact hno m (Nat.le_of_not_lt hnm) hm
      exact WithTop.coe_le_coe.mpr hlt
    have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤ spec.stopTime p ω :=
      le_iInf fun m ↦ le_iInf fun hm ↦ hgt m hm
    have hcontra : ((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := le_trans hge hle
    have : n + 1 ≤ n := WithTop.coe_le_coe.mp hcontra
    omega
  · rintro ⟨m, hmn, hm⟩
    exact le_trans (iInf_le_of_le m (iInf_le_of_le hm le_rfl)) (WithTop.coe_le_coe.mpr hmn)

lemma stopTime_le_of_continueStep_false (spec : RetunedMultiScaleSpec G) (p : BFSParents G)
    {N : ℕ} (hN : ∀ h, spec.continueStep N h = false) (ω : ℕ → Finset V) :
    spec.stopTime p ω ≤ (N : WithTop ℕ) :=
  (spec.stopTime_le_iff p ω N).mpr ⟨N, le_rfl, hN _⟩

lemma measurable_transcript (spec : RetunedMultiScaleSpec G) (p : BFSParents G) :
    ∀ j, Measurable (spec.transcript p j)
  | 0 => measurable_const
  | j + 1 => by
    have hprev := spec.measurable_transcript p j
    have hstep : Measurable (fun ω : ℕ → Finset V ↦
        estimate G p (ω j) (spec.cap j (spec.transcript p j ω)).val) := by
      have hpair : Measurable (fun ω : ℕ → Finset V ↦ (ω j, spec.transcript p j ω)) :=
        (measurable_pi_apply j).prodMk hprev
      have hdisc : Measurable (fun z : Finset V × (Fin j → ℕ∞) ↦
          estimate G p z.1 (spec.cap j z.2).val) := by
        intro s _
        have hsing : ∀ z : Finset V × (Fin j → ℕ∞), MeasurableSet ({z} : Set _) := by
          rintro ⟨S, h⟩
          have h1 : MeasurableSet ({S} : Set (Finset V)) := measurableSet_finset_of_fintype {S}
          have h2 : MeasurableSet ({h} : Set (Fin j → ℕ∞)) := by
            have hEq : ({h} : Set (Fin j → ℕ∞)) = ⋂ i : Fin j, (fun f ↦ f i) ⁻¹' {h i} := by
              ext f; simp [funext_iff]
            rw [hEq]
            exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_enat {h i})
          have hEq : ({(S, h)} : Set (Finset V × (Fin j → ℕ∞))) =
              ({S} : Set _) ×ˢ ({h} : Set _) := by
            ext ⟨a, b⟩; simp
          rw [hEq]
          exact h1.prod h2
        have _ : Countable (Finset V × (Fin j → ℕ∞)) := inferInstance
        exact (Set.to_countable _).measurableSet
      exact hdisc.comp hpair
    refine measurable_pi_iff.mpr fun i ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa [transcript] using hstep
    · simp only [transcript, Fin.snoc_castSucc]
      exact (measurable_pi_apply k).comp hprev

/-- The controller-visible transcript filtration `(ℱ_j)_{j ≥ 0}` of a retuned multi-scale spec. -/
noncomputable def transcriptFiltration (spec : RetunedMultiScaleSpec G) (p : BFSParents G) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Finset V)) where
  seq j := MeasurableSpace.comap (spec.transcript p j) ⊤
  mono' := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    intro s hs
    rcases hs with ⟨t, _, rfl⟩
    let initFn : (Fin (j + 1) → ℕ∞) → (Fin j → ℕ∞) := fun f k ↦ f k.castSucc
    refine ⟨initFn ⁻¹' t, trivial, ?_⟩
    ext ω
    simp only [Set.mem_preimage, initFn]
    have heq : (fun k : Fin j ↦ spec.transcript p (j + 1) ω k.castSucc) =
        spec.transcript p j ω := by
      ext k
      simp [transcript]
    rw [heq]
  le' j := by
    intro s hs
    rcases hs with ⟨t, _, rfl⟩
    have _ : Countable (Fin j → ℕ∞) := inferInstance
    have ht_meas : MeasurableSet t := by
      have hsing : ∀ h : Fin j → ℕ∞, MeasurableSet ({h} : Set (Fin j → ℕ∞)) := by
        intro h
        have hEq : ({h} : Set (Fin j → ℕ∞)) = ⋂ i : Fin j, (fun f ↦ f i) ⁻¹' {h i} := by
          ext f; simp [funext_iff]
        rw [hEq]
        exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_enat {h i})
      exact (Set.to_countable t).measurableSet
    exact spec.measurable_transcript p j ht_meas

private lemma isStoppingTime_stopTime (spec : RetunedMultiScaleSpec G) (p : BFSParents G) :
    IsStoppingTime (spec.transcriptFiltration p) (spec.stopTime p) := by
  intro n
  change MeasurableSet[spec.transcriptFiltration p n] {ω | spec.stopTime p ω ≤ (n : WithTop ℕ)}
  have hEq : {ω | spec.stopTime p ω ≤ (n : WithTop ℕ)} =
      ⋃ m ∈ Finset.range (n + 1),
        {ω | spec.continueStep m (spec.transcript p m ω) = false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, spec.stopTime_le_iff, Set.mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop]
  rw [hEq]
  refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine (spec.transcriptFiltration p).mono hmn _ ?_
  exact ⟨{h : Fin m → ℕ∞ | spec.continueStep m h = false}, trivial, rfl⟩

private lemma cond_uniform_traj (spec : RetunedMultiScaleSpec G) (p : BFSParents G) (j : ℕ)
    {A : Set (ℕ → Finset V)}
    (hA : MeasurableSet[spec.transcriptFiltration p j ⊔
      MeasurableSpace.comap (fun ω : ℕ → Finset V ↦ (ω j).card) ⊤] A)
    {q : ℕ} (hq : q ≤ Fintype.card V) {s : Finset V} (hs : s.card = q) :
    spec.trajMeasure p (A ∩ {ω | (ω j).card = q} ∩ {ω | ω j = s}) =
      (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) *
        spec.trajMeasure p (A ∩ {ω | (ω j).card = q}) := by
  -- Every `A ∈ transcriptFiltration j ⊔ comap (card j) ⊤`, once intersected with `{card j = q}`,
  -- agrees with `A' ∩ {card j = q}` for some `A' ∈ transcriptFiltration j`.
  have hfactor : ∃ A' : Set (ℕ → Finset V), MeasurableSet[spec.transcriptFiltration p j] A' ∧
      A ∩ {ω | (ω j).card = q} = A' ∩ {ω | (ω j).card = q} := by
    let mPair : MeasurableSpace (ℕ → Finset V) :=
      MeasurableSpace.comap (fun ω ↦ (spec.transcript p j ω, (ω j).card)) ⊤
    have hle : spec.transcriptFiltration p j ⊔
        MeasurableSpace.comap (fun ω : ℕ → Finset V ↦ (ω j).card) ⊤ ≤ mPair := by
      refine sup_le ?_ ?_
      · intro B hB
        rcases hB with ⟨U, _, rfl⟩
        exact ⟨Prod.fst ⁻¹' U, trivial, rfl⟩
      · intro B hB
        rcases hB with ⟨U, _, rfl⟩
        exact ⟨Prod.snd ⁻¹' U, trivial, rfl⟩
    rcases hle _ hA with ⟨W, _, rfl⟩
    refine ⟨spec.transcript p j ⁻¹' {h | (h, q) ∈ W}, ⟨{h | (h, q) ∈ W}, trivial, rfl⟩, ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hW, hq'⟩; exact ⟨hq' ▸ hW, hq'⟩
    · rintro ⟨hW, hq'⟩; exact ⟨hq'.symm ▸ hW, hq'⟩
  rcases hfactor with ⟨A', hA', hAeq⟩
  rw [hAeq]
  have hinter_eq : A' ∩ {ω | (ω j).card = q} ∩ {ω | ω j = s} = A' ∩ {ω | ω j = s} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hs⟩, h2⟩
  rw [hinter_eq]
  cases j with
  | zero =>
    rcases hA' with ⟨U, _, rfl⟩
    by_cases hU : Fin.elim0 ∈ U
    · have hAuniv : spec.transcript p 0 ⁻¹' U = Set.univ := by
        ext ω; simp [transcript, hU]
      rw [hAuniv, Set.univ_inter, Set.univ_inter]
      have hmap0 : (spec.trajMeasure p).map (fun ω : ℕ → Finset V ↦ ω 0) = spec.initMeasure := by
        unfold trajMeasure
        have hproj : (fun ω : ℕ → Finset V ↦ ω 0) =
            (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ Finset V) ∘
              Preorder.frestrictLe 0 := by
          ext ω; rfl
        rw [hproj, ← Measure.map_map (by fun_prop) (by fun_prop),
          Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
          Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
          Kernel.id, Measure.deterministic_comp_eq_map, Measure.map_id,
          Measure.map_map (by fun_prop) (by fun_prop)]
        have hid :
            (⇑(MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ Finset V) ∘
              ⇑(MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ Finset V).symm) = id := by
          ext x; simp
        rw [hid, Measure.map_id]
      have h1 : spec.trajMeasure p {ω | ω 0 = s} =
          (samplingModePMF V (spec.mode 0 Fin.elim0)) s := by
        have h0 := congrArg (fun ν : Measure (Finset V) ↦ ν {s}) hmap0
        rw [Measure.map_apply (measurable_pi_apply (a := (0 : ℕ)))
          (measurableSet_finset_of_fintype {s})] at h0
        change (spec.trajMeasure p) ((fun ω : ℕ → Finset V ↦ ω 0) ⁻¹' {s}) = _
        simpa [initMeasure, PMF.toMeasure_apply_singleton _ _
          (measurableSet_finset_of_fintype {s})] using h0
      have h2 : spec.trajMeasure p {ω | (ω 0).card = q} =
          (samplingModePMF V (spec.mode 0 Fin.elim0)).toOuterMeasure
            {T : Finset V | T.card = q} := by
        have h0 := congrArg (fun ν : Measure (Finset V) ↦ ν {T : Finset V | T.card = q}) hmap0
        rw [Measure.map_apply (measurable_pi_apply (a := (0 : ℕ)))
          (measurableSet_finset_of_fintype _)] at h0
        change (spec.trajMeasure p)
          ((fun ω : ℕ → Finset V ↦ ω 0) ⁻¹' {T : Finset V | T.card = q}) = _
        simpa [initMeasure, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
          (measurableSet_finset_of_fintype _)] using h0
      rw [h1, h2]
      exact samplingModePMF_cond_card _ hq hs
    · have hAemp : spec.transcript p 0 ⁻¹' U = ∅ := by
        ext ω; simp [transcript, hU]
      simp [hAemp]
  | succ a =>
    classical
    rcases hA' with ⟨U, _, rfl⟩
    let B : Set (Π _ : Finset.Iic a, Finset V) :=
      {x | spec.prefixTranscript p a x ∈ U}
    have hA_pre : spec.transcript p (a + 1) ⁻¹' U = Preorder.frestrictLe a ⁻¹' B := by
      ext ω
      simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, spec.prefixTranscript_frestrictLe]
    have hB_meas : MeasurableSet B := by
      have hsing : ∀ x : (Π _ : Finset.Iic a, Finset V), MeasurableSet ({x} : Set _) := by
        intro x
        have hEq : ({x} : Set (Π _ : Finset.Iic a, Finset V)) =
            ⋂ i : Finset.Iic a, (fun y : Π _ : Finset.Iic a, Finset V ↦ y i) ⁻¹' {x i} := by
          ext y; simp [funext_iff]
        rw [hEq]
        exact MeasurableSet.iInter fun i ↦
          (measurable_pi_apply i) (measurableSet_finset_of_fintype {x i})
      have hB : B = ⋃ x ∈ (Finset.univ.filter fun x ↦ x ∈ B), ({x} : Set _) := by
        ext x; simp
      rw [hB]
      exact Finset.measurableSet_biUnion _ fun x _ ↦ hsing x
    have hcompProd := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ Finset V) (μ₀ := spec.initMeasure) (κ := spec.stepKernel p) (a := a)
    have hprod_apply : ∀ E : Set (Finset V),
        spec.trajMeasure p (Preorder.frestrictLe a ⁻¹' B ∩ {ω | ω (a + 1) ∈ E}) =
        ∫⁻ x in B, (spec.stepKernel p a x E)
          ∂((spec.trajMeasure p).map (Preorder.frestrictLe a)) := by
      intro E
      have hE : MeasurableSet E := measurableSet_finset_of_fintype E
      have hpair : Preorder.frestrictLe a ⁻¹' B ∩ {ω : ℕ → Finset V | ω (a + 1) ∈ E} =
          (fun ω : ℕ → Finset V ↦ (Preorder.frestrictLe a ω, ω (a + 1))) ⁻¹' (B ×ˢ E) := by
        ext ω; simp
      rw [hpair, ← Measure.map_apply (by fun_prop) (hB_meas.prod hE)]
      change ((spec.trajMeasure p).map
        (fun x ↦ (Preorder.frestrictLe a x, x (a + 1)))) (B ×ˢ E) = _
      unfold trajMeasure
      rw [← hcompProd, Measure.compProd_apply_prod hB_meas hE]
    rw [hA_pre]
    have hL := hprod_apply {s}
    have hR := hprod_apply {T : Finset V | T.card = q}
    change spec.trajMeasure p (Preorder.frestrictLe a ⁻¹' B ∩ {ω | ω (a + 1) ∈ ({s} : Set _)}) =
      (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) *
      spec.trajMeasure p
        (Preorder.frestrictLe a ⁻¹' B ∩ {ω | ω (a + 1) ∈ {T : Finset V | T.card = q}})
    rw [hL, hR, ← lintegral_const_mul _ (Kernel.measurable_coe (spec.stepKernel p a)
      (measurableSet_finset_of_fintype _))]
    refine setLIntegral_congr_fun hB_meas fun x _ ↦ ?_
    change (samplingModePMF V (spec.mode (a + 1) (spec.prefixTranscript p a x))).toMeasure {s} =
      (((Fintype.card V).choose q : ℝ≥0∞)⁻¹) *
      (samplingModePMF V (spec.mode (a + 1) (spec.prefixTranscript p a x))).toMeasure
        {T : Finset V | T.card = q}
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_finset_of_fintype {s}),
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_finset_of_fintype _)]
    exact samplingModePMF_cond_card _ hq hs

/-- **Proposition 1 (`prop:closure`)**: Any algorithm obtained by retuning the multi-scale
nearest-source template via scale count/order, Bernoulli or fixed-cardinality sampling modes,
adaptive capacities, and a scalar-output stopping rule (with `T < ∞` a.s.) is a
`AdaptiveExactification` in the sense of Definition 2. -/
noncomputable def toAdaptiveExactification (spec : RetunedMultiScaleSpec G) (p : BFSParents G)
    (hfin : ∀ᵐ ω ∂(spec.trajMeasure p), spec.stopTime p ω ≠ ⊤) :
    AdaptiveExactification G p (spec.trajMeasure p) where
  transcript := spec.transcriptFiltration p
  preSampling j := spec.transcriptFiltration p j ⊔
    MeasurableSpace.comap (fun ω : ℕ → Finset V ↦ (ω j).card) ⊤
  transcript_le_preSampling j := le_sup_left
  stopTime := spec.stopTime p
  isStoppingTime := spec.isStoppingTime_stopTime p
  one_le_stopTime := spec.one_le_stopTime p
  stopTime_lt_top_ae := hfin
  call j :=
    { sub_le := sup_le ((spec.transcriptFiltration p).le j) (by
        intro s hs
        rcases hs with ⟨t, _, rfl⟩
        exact ((measurable_of_fintype_finset Finset.card).comp (measurable_pi_apply j))
          (Set.to_countable t).measurableSet)
      card ω := (ω j).card
      cap ω := (spec.cap j (spec.transcript p j ω)).val
      sample ω := ω j
      measurable_card :=
        (@comap_measurable (ℕ → Finset V) ℕ ⊤ (fun ω ↦ (ω j).card)).mono le_sup_right le_top
      measurable_cap := by
        have h1 : @Measurable (ℕ → Finset V) (Fin j → ℕ∞) (spec.transcriptFiltration p j) ⊤
            (spec.transcript p j) := comap_measurable _
        have h2 : @Measurable (Fin j → ℕ∞) ℕ ⊤ _ (fun h ↦ (spec.cap j h).val) :=
          fun _ _ ↦ trivial
        exact (h2.comp h1).mono le_sup_left le_rfl
      measurable_sample := measurable_pi_apply j
      card_le ω := Finset.card_le_univ (ω j)
      one_le_cap ω := (spec.cap j (spec.transcript p j ω)).pos
      cond_uniform := by
        intro A hA q hq s hs
        have hL_eq : {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ spec.stopTime p ω} =
            {ω | spec.stopTime p ω ≤ (j : WithTop ℕ)}ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
          cases h : spec.stopTime p ω with
          | top => simp
          | coe m =>
            change (WithTop.some (j + 1) ≤ WithTop.some m) ↔ ¬(WithTop.some m ≤ WithTop.some j)
            simp only [WithTop.coe_le_coe, not_le]
            omega
        have hL_pre : MeasurableSet[spec.transcriptFiltration p j ⊔
            MeasurableSpace.comap (fun ω : ℕ → Finset V ↦ (ω j).card) ⊤]
            {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ spec.stopTime p ω} := by
          rw [hL_eq]
          exact (le_sup_left : spec.transcriptFiltration p j ≤ _) _
            (spec.isStoppingTime_stopTime p j).compl
        have hL_meas : MeasurableSet {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ spec.stopTime p ω} := by
          rw [hL_eq]
          exact (spec.transcriptFiltration p).le j _ (spec.isStoppingTime_stopTime p j).compl
        rw [Measure.restrict_apply' hL_meas, Measure.restrict_apply' hL_meas]
        have h1 : A ∩ {ω | (ω j).card = q} ∩ {ω | ω j = s} ∩
              {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ spec.stopTime p ω} =
            (A ∩ {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ spec.stopTime p ω}) ∩
              {ω | (ω j).card = q} ∩ {ω | ω j = s} := by
          ext ω; simp only [Set.mem_inter_iff]; tauto
        have h2 : A ∩ {ω | (ω j).card = q} ∩
              {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ spec.stopTime p ω} =
            (A ∩ {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ spec.stopTime p ω}) ∩
              {ω | (ω j).card = q} := by
          ext ω; simp only [Set.mem_inter_iff]; tauto
        rw [h1, h2]
        exact spec.cond_uniform_traj p j (hA.inter hL_pre) hq hs }
  measurable_callOutput j := by
    intro s _
    refine ⟨{f : Fin (j + 1) → ℕ∞ | f (Fin.last j) ∈ s}, trivial, ?_⟩
    ext ω
    simp [transcript, FreshExchangeableCall.output]

lemma toAdaptiveExactification_stopTime (spec : RetunedMultiScaleSpec G) (p : BFSParents G)
    (hfin : ∀ᵐ ω ∂(spec.trajMeasure p), spec.stopTime p ω ≠ ⊤) :
    (spec.toAdaptiveExactification p hfin).stopTime = spec.stopTime p := by
  unfold toAdaptiveExactification; rfl

/-- For any retuned multi-scale specification with a bounded maximum number of calls `N`, the
stopping time is bounded by `N` everywhere and the total workload is integrable. -/
theorem toAdaptiveExactification_integrable_of_bounded (spec : RetunedMultiScaleSpec G)
    (p : BFSParents G) {N : ℕ} (hN : ∀ h, spec.continueStep N h = false) :
    let hfin : ∀ᵐ ω ∂(spec.trajMeasure p), spec.stopTime p ω ≠ ⊤ :=
      ae_of_all _ fun ω ↦ ne_of_lt (lt_of_le_of_lt
        (spec.stopTime_le_of_continueStep_false p hN ω) (WithTop.coe_lt_top N))
    Integrable (spec.toAdaptiveExactification p hfin).totalWorkload (spec.trajMeasure p) := by
  intro hfin
  let 𝒜 := spec.toAdaptiveExactification p hfin
  refine Integrable.of_bound 𝒜.measurable_totalWorkload.aestronglyMeasurable
    ((N * Fintype.card V : ℕ) : ℝ) (ae_of_all _ fun ω ↦ ?_)
  have hleN : 𝒜.stopTime ω ≤ (N : WithTop ℕ) := spec.stopTime_le_of_continueStep_false p hN ω
  cases hm : 𝒜.stopTime ω with
  | top =>
    rw [hm] at hleN
    exact absurd hleN (not_le_of_gt (WithTop.coe_lt_top N))
  | coe m =>
    have hmN : m ≤ N := by
      rw [hm] at hleN
      exact WithTop.coe_le_coe.mp hleN
    rw [𝒜.totalWorkload_of_stopTime_eq hm]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    calc
      ∑ j ∈ Finset.range m, (𝒜.callWorkload j ω : ℝ)
          ≤ ∑ _j ∈ Finset.range m, (Fintype.card V : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hle : 𝒜.callWorkload j ω ≤ Fintype.card V :=
              le_trans (min_le_left _ _) (𝒜.card_le j ω)
            exact_mod_cast hle
      _ = (m : ℝ) * (Fintype.card V : ℝ) := by simp
      _ ≤ (N : ℝ) * (Fintype.card V : ℝ) := by
            have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
            gcongr
      _ = ((N * Fintype.card V : ℕ) : ℝ) := by push_cast; rfl

end RetunedMultiScaleSpec

/-- Concrete zero-hypothesis instantiation of `AdaptiveExactification` on the triangle `K_3` via a
1-call fixed-cardinality (`q = 2, k = 1`) retuned multi-scale specification. -/
private noncomputable def triangleSpec : RetunedMultiScaleSpec (⊤ : SimpleGraph (Fin 3)) where
  continueStep
    | 0, _ => true
    | _ + 1, _ => false
  continueStep_zero _ := rfl
  mode _ _ := SamplingMode.fixedCard ⟨2, by simp⟩
  cap _ _ := ⟨1, by omega⟩

private noncomputable def triangleParents : BFSParents (⊤ : SimpleGraph (Fin 3)) :=
  Classical.choice (BFSParents.exists_bfsParents (⊤ : SimpleGraph (Fin 3)))

private noncomputable def triangleExactification : AdaptiveExactification (⊤ : SimpleGraph (Fin 3))
    triangleParents (triangleSpec.trajMeasure triangleParents) :=
  triangleSpec.toAdaptiveExactification triangleParents
    (ae_of_all _ fun ω ↦ ne_of_lt (lt_of_le_of_lt
      (triangleSpec.stopTime_le_of_continueStep_false triangleParents (fun _ ↦ rfl) ω)
      (WithTop.coe_lt_top 1)))

end ClosureProposition

end Papers.arxiv_2608_17358

end
