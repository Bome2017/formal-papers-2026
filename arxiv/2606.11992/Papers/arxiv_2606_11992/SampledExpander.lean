module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Papers.arxiv_2606_11992.HittingTimeWindow
import Papers.arxiv_2606_11992.Inequalities
import Papers.arxiv_2606_11992.RandomModels
import Papers.arxiv_2606_11992.SmallProperties
import Papers.arxiv_2606_11992.SmallPropertiesWindow
import Papers.arxiv_2606_11992.TwoFactors
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Sampled Star Subgraph and 4-Expansion Outside Low-Degree Vertices

This module formalizes the random star-sampling construction `G₁ ⊆ G_τ` and Claim 3.6
in the proof of Lemma 3.5 of arXiv:2606.11992v1 (*On the hitting time
of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang).

## Main declarations

* `Papers.«arxiv-2606.11992».starDegreeTarget`, `Papers.«arxiv-2606.11992».incEdges`,
  `Papers.«arxiv-2606.11992».vertexStarChoices`, `Papers.«arxiv-2606.11992».validStarChoices`,
  `Papers.«arxiv-2606.11992».sampledStarGraph`: incident-edge star sampling and subgraph bounds.
* `Papers.«arxiv-2606.11992».starConditionalMeasure`, `Papers.«arxiv-2606.11992».starJointMeasure`,
  `Papers.«arxiv-2606.11992».isProbabilityMeasure_starJointMeasure`,
  `Papers.«arxiv-2606.11992».starJointMeasure_real_apply`: conditional and joint star measures.
* `Papers.«arxiv-2606.11992».IsFourExpanderOutsideSmall`: `4`-expansion outside `SMALL(H)`.
* `Papers.«arxiv-2606.11992».sampled_star_four_expander`: Claim 3.6.
* `Papers.«arxiv-2606.11992».exists_sampled_four_expander`: projection to `edgeOrderMeasure`.

## Source correspondence

* `arxiv__1_.tex` (Section 3.3, lines 497–537, Claim 3.6).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinSampled {V : Type*} [Fintype V]
    (G : SimpleGraph V) : MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-- Discrete measurable space on star selection functions. -/
local instance instMeasurableSpaceStarChoices (V : Type*) :
    MeasurableSpace (V → Finset (Sym2 V)) := ⊤

/-! ### 1. Star-Sampling Construction and Deterministic Subgraph Bounds -/

/-- Target number `⌊ξ log n⌋ + 1` of incident edges sampled at each vertex outside `SMALL(H)`. -/
noncomputable def starDegreeTarget (ξ : ℝ) (n : ℕ) : ℕ := Nat.floor (ξ * Real.log (n : ℝ)) + 1

/-- Definitional expansion of `starDegreeTarget`. -/
theorem starDegreeTarget_def (ξ : ℝ) (n : ℕ) :
    starDegreeTarget ξ n = Nat.floor (ξ * Real.log (n : ℝ)) + 1 := by rfl

/-- The spanning subgraph `G₁` formed by the union of sampled incident-edge stars `⋃ v, c v`. -/
def sampledStarGraph {V : Type*} (c : V → Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (⋃ v : V, (c v : Set (Sym2 V)))

/-- Definitional expansion of `sampledStarGraph`. -/
theorem sampledStarGraph_def {V : Type*} (c : V → Finset (Sym2 V)) :
    sampledStarGraph c = SimpleGraph.fromEdgeSet (⋃ v : V, (c v : Set (Sym2 V))) := by rfl

section StarSamplingFixedV
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of edges of `H` incident to vertex `v`. -/
noncomputable def incEdges (H : SimpleGraph V) (v : V) : Finset (Sym2 V) :=
  (edgeFin H).filter fun e ↦ v ∈ e

/-- Definitional expansion of `incEdges`. -/
theorem incEdges_def (H : SimpleGraph V) (v : V) :
    incEdges H v = (edgeFin H).filter fun e ↦ v ∈ e := by rfl

/-- Valid sampled incident-edge subsets at `v`: `{∅}` when `v ∈ SMALL(H)` and subsets of
`incEdges H v` of cardinality `starDegreeTarget ξ n` when `v ∉ SMALL(H)`. -/
noncomputable def vertexStarChoices (H : SimpleGraph V) (ξ : ℝ) (n : ℕ) (v : V) :
    Finset (Finset (Sym2 V)) :=
  if v ∈ smallVertices H ξ n then {∅} else (incEdges H v).powersetCard (starDegreeTarget ξ n)

/-- Definitional expansion of `vertexStarChoices`. -/
theorem vertexStarChoices_def (H : SimpleGraph V) (ξ : ℝ) (n : ℕ) (v : V) :
    vertexStarChoices H ξ n v = if v ∈ smallVertices H ξ n then {∅}
      else (incEdges H v).powersetCard (starDegreeTarget ξ n) := by rfl

/-- The set of valid per-vertex star selections `c : V → Finset (Sym2 V)` in `H`. -/
def validStarChoices (H : SimpleGraph V) (ξ : ℝ) (n : ℕ) : Set (V → Finset (Sym2 V)) :=
  {c | ∀ v, c v ∈ vertexStarChoices H ξ n v}

/-- Definitional expansion of `validStarChoices`. -/
theorem validStarChoices_def (H : SimpleGraph V) (ξ : ℝ) (n : ℕ) :
    validStarChoices H ξ n = {c | ∀ v, c v ∈ vertexStarChoices H ξ n v} := by rfl

private lemma card_incEdges (H : SimpleGraph V) (v : V) : #(incEdges H v) = deg H v := by
  rw [incEdges_def, ← card_incidentEdges_eq_deg H v]; congr 1; ext e; simp

private lemma subset_incEdges_and_card_le {H : SimpleGraph V} {ξ : ℝ} {n : ℕ} {v : V}
    {s : Finset (Sym2 V)} (hs : s ∈ vertexStarChoices H ξ n v) :
    s ⊆ incEdges H v ∧ #s ≤ starDegreeTarget ξ n := by
  rw [vertexStarChoices_def] at hs; split_ifs at hs
  · rw [mem_singleton.mp hs]; exact ⟨empty_subset _, Nat.zero_le _⟩
  · exact ⟨(mem_powersetCard.mp hs).1, (mem_powersetCard.mp hs).2.le⟩

omit [DecidableEq V] in
private lemma starDegreeTarget_le_deg_of_not_small {H : SimpleGraph V} {ξ : ℝ} {n : ℕ}
    (hξn : 0 ≤ ξ * log n) {v : V} (hv : v ∉ smallVertices H ξ n) :
    starDegreeTarget ξ n ≤ deg H v := by
  rw [mem_smallVertices_iff, not_le] at hv
  have hlt := (Nat.floor_lt hξn).mpr hv; rw [starDegreeTarget_def]; omega

private lemma vertexStarChoices_nonempty (H : SimpleGraph V) {ξ : ℝ} {n : ℕ}
    (hξn : 0 ≤ ξ * log n) (v : V) : (vertexStarChoices H ξ n v).Nonempty := by
  rw [vertexStarChoices_def]; split_ifs with hv
  · exact singleton_nonempty _
  · rw [powersetCard_nonempty, card_incEdges]; exact starDegreeTarget_le_deg_of_not_small hξn hv

/-- Every valid star selection `c ∈ validStarChoices H ξ n` defines a spanning subgraph of `H`. -/
theorem sampledStarGraph_le {H : SimpleGraph V} {ξ : ℝ} {n : ℕ} {c : V → Finset (Sym2 V)}
    (hc : c ∈ validStarChoices H ξ n) : sampledStarGraph c ≤ H := by
  rw [validStarChoices_def] at hc; intro u w hadj
  rw [sampledStarGraph_def, fromEdgeSet_adj] at hadj
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hadj.1
  have hsub := (subset_incEdges_and_card_le (hc v)).1 hv
  rw [incEdges_def, mem_filter] at hsub; exact mem_edgeFin_iff.mp hsub.1

/-- The sampled star subgraph `G₁` has at most `|V| * starDegreeTarget ξ n` edges. -/
theorem edgeCount_sampledStarGraph_le {H : SimpleGraph V} {ξ : ℝ} {n : ℕ} {c : V → Finset (Sym2 V)}
    (hc : c ∈ validStarChoices H ξ n) :
    edgeCount (sampledStarGraph c) ≤ Fintype.card V * starDegreeTarget ξ n := by
  rw [validStarChoices_def] at hc
  have hsub : edgeFin (sampledStarGraph c) ⊆ univ.biUnion c := fun e he ↦ by
    rw [mem_edgeFin_iff, sampledStarGraph_def, edgeSet_fromEdgeSet] at he
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp he.1; exact mem_biUnion.mpr ⟨v, mem_univ v, hv⟩
  exact (edgeCount_def _).trans_le (((card_le_card hsub).trans card_biUnion_le).trans
    ((sum_le_sum fun v _ ↦ (subset_incEdges_and_card_le (hc v)).2).trans_eq (by simp)))

private lemma mem_sampledStarGraph_incEdges_of_mem {H : SimpleGraph V} {ξ : ℝ} {n : ℕ}
    {c : V → Finset (Sym2 V)} (hc : c ∈ validStarChoices H ξ n) {v : V} {e : Sym2 V}
    (he : e ∈ c v) : e ∈ incEdges (sampledStarGraph c) v := by
  have he_inc := (subset_incEdges_and_card_le ((validStarChoices_def H ξ n ▸ hc) v)).1 he
  rw [incEdges_def, mem_filter] at he_inc ⊢; rw [mem_edgeFin_iff, sampledStarGraph_def,
    edgeSet_fromEdgeSet]
  exact ⟨⟨Set.mem_iUnion.mpr ⟨v, he⟩,
    H.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp he_inc.1)⟩, he_inc.2⟩

private lemma starDegreeTarget_le_deg_sampledStarGraph {H : SimpleGraph V} {ξ : ℝ} {n : ℕ}
    {c : V → Finset (Sym2 V)} (hc : c ∈ validStarChoices H ξ n) {v : V}
    (hv : v ∉ smallVertices H ξ n) : starDegreeTarget ξ n ≤ deg (sampledStarGraph c) v := by
  have hcv : c v ∈ vertexStarChoices H ξ n v := (validStarChoices_def H ξ n ▸ hc) v
  rw [vertexStarChoices_def, ite_eq_right_iff.mpr (fun h ↦ (hv h).elim), mem_powersetCard] at hcv
  exact hcv.2.symm.trans_le ((card_le_card fun _ he ↦
    mem_sampledStarGraph_incEdges_of_mem hc he).trans_eq (card_incEdges _ _))

/-! ### 2. Conditional and Joint Star-Sampling Measures -/

/-- Uniform conditional probability measure on `validStarChoices H ξ n`. -/
noncomputable def starConditionalMeasure (H : SimpleGraph V) (ξ : ℝ) (n : ℕ) :
    Measure (V → Finset (Sym2 V)) := ProbabilityTheory.uniformOn (validStarChoices H ξ n)

/-- Definitional expansion of `starConditionalMeasure`. -/
theorem starConditionalMeasure_def (H : SimpleGraph V) (ξ : ℝ) (n : ℕ) :
    starConditionalMeasure H ξ n = ProbabilityTheory.uniformOn (validStarChoices H ξ n) := by rfl

/-- Joint probability measure on `Equiv.Perm (edgeFin G) × (V → Finset (Sym2 V))` coupling a
uniform edge ordering `σ` with a uniform star choice in `processGraph G σ (tauTwo G σ)`. -/
noncomputable def starJointMeasure (G : SimpleGraph V) (ξ : ℝ) (n : ℕ) :
    Measure (Equiv.Perm (edgeFin G) × (V → Finset (Sym2 V))) :=
  (Finset.univ : Finset (Equiv.Perm (edgeFin G))).sum fun σ ↦
    ((Fintype.card (Equiv.Perm (edgeFin G)) : ℝ≥0∞)⁻¹) •
      ((Measure.dirac σ).prod (starConditionalMeasure (processGraph G σ (tauTwo G σ)) ξ n))

/-- Definitional expansion of `starJointMeasure`. -/
theorem starJointMeasure_def (G : SimpleGraph V) (ξ : ℝ) (n : ℕ) :
    starJointMeasure G ξ n = (Finset.univ : Finset (Equiv.Perm (edgeFin G))).sum fun σ ↦
      ((Fintype.card (Equiv.Perm (edgeFin G)) : ℝ≥0∞)⁻¹) •
        ((Measure.dirac σ).prod
          (starConditionalMeasure (processGraph G σ (tauTwo G σ)) ξ n)) := by rfl

/-- `G₁` is a `4`-expander outside `SMALL(H)` at scale `α n` with respect to `(A, B)`. -/
def IsFourExpanderOutsideSmall (H G₁ : SimpleGraph V) (A B : Finset V) (α ξ : ℝ) (n : ℕ) : Prop :=
  (∀ S ⊆ A \ smallVertices H ξ n, (#S : ℝ) ≤ α * (n : ℝ) → 4 * #S ≤ #(extNeighbors G₁ S)) ∧
    (∀ S ⊆ B \ smallVertices H ξ n, (#S : ℝ) ≤ α * (n : ℝ) → 4 * #S ≤ #(extNeighbors G₁ S))

/-- Definitional expansion of `IsFourExpanderOutsideSmall`. -/
theorem isFourExpanderOutsideSmall_def (H G₁ : SimpleGraph V) (A B : Finset V) (α ξ : ℝ) (n : ℕ) :
    IsFourExpanderOutsideSmall H G₁ A B α ξ n =
      ((∀ S ⊆ A \ smallVertices H ξ n, (#S : ℝ) ≤ α * (n : ℝ) → 4 * #S ≤ #(extNeighbors G₁ S)) ∧
        (∀ S ⊆ B \ smallVertices H ξ n,
          (#S : ℝ) ≤ α * (n : ℝ) → 4 * #S ≤ #(extNeighbors G₁ S))) := by rfl

private lemma validStarChoices_nonempty (H : SimpleGraph V) {ξ : ℝ} {n : ℕ}
    (hξn : 0 ≤ ξ * log n) : (validStarChoices H ξ n).Nonempty := by
  have heq : ((Fintype.piFinset fun v ↦ vertexStarChoices H ξ n v :
      Finset (V → Finset (Sym2 V))) : Set (V → Finset (Sym2 V))) = validStarChoices H ξ n := by
    ext c; simp [validStarChoices_def]
  rw [← heq, coe_nonempty, Fintype.piFinset_nonempty]; exact vertexStarChoices_nonempty H hξn

private lemma isProbabilityMeasure_starConditionalMeasure (H : SimpleGraph V) {ξ : ℝ} {n : ℕ}
    (hξn : 0 ≤ ξ * log n) : IsProbabilityMeasure (starConditionalMeasure H ξ n) :=
  starConditionalMeasure_def H ξ n ▸
    isProbabilityMeasure_uniformOn (Set.toFinite _) (validStarChoices_nonempty H hξn)

/-- When `0 ≤ ξ * log n`, `starJointMeasure G ξ n` is a probability measure. -/
theorem isProbabilityMeasure_starJointMeasure (G : SimpleGraph V) {ξ : ℝ} {n : ℕ}
    (hξn : 0 ≤ ξ * Real.log (n : ℝ)) : IsProbabilityMeasure (starJointMeasure G ξ n) := by
  refine ⟨?_⟩; rw [starJointMeasure_def, sum_apply, sum_congr rfl
    (g := fun _ ↦ (Fintype.card (Equiv.Perm (edgeFin G)) : ℝ≥0∞)⁻¹) fun σ _ ↦ by
      have _ := isProbabilityMeasure_starConditionalMeasure (processGraph G σ (tauTwo G σ)) hξn
      rw [smul_apply, smul_eq_mul, Measure.prod_apply MeasurableSet.univ, lintegral_dirac]; simp,
    sum_const, card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Real-measure evaluation of `starJointMeasure G ξ n` as the uniform average over `σ` of
conditional probabilities under `starConditionalMeasure`. -/
theorem starJointMeasure_real_apply (G : SimpleGraph V) {ξ : ℝ} {n : ℕ}
    (hξn : 0 ≤ ξ * Real.log (n : ℝ))
    (E : Set (Equiv.Perm (edgeFin G) × (V → Finset (Sym2 V)))) :
    (starJointMeasure G ξ n).real E = (Fintype.card (Equiv.Perm (edgeFin G)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (edgeFin G),
        (starConditionalMeasure (processGraph G σ (tauTwo G σ)) ξ n).real {c | (σ, c) ∈ E} := by
  rw [measureReal_def, starJointMeasure_def, sum_apply, sum_congr rfl
    (g := fun σ ↦ (Fintype.card (Equiv.Perm (edgeFin G)) : ℝ≥0∞)⁻¹ *
      (starConditionalMeasure (processGraph G σ (tauTwo G σ)) ξ n) {c | (σ, c) ∈ E}) fun σ _ ↦ by
      have _ := isProbabilityMeasure_starConditionalMeasure (processGraph G σ (tauTwo G σ)) hξn
      rw [smul_apply, smul_eq_mul, Measure.prod_apply (Set.toFinite E).measurableSet,
        lintegral_dirac]; rfl,
    ENNReal.toReal_sum fun σ _ ↦ by
      have _ := isProbabilityMeasure_starConditionalMeasure (processGraph G σ (tauTwo G σ)) hξn
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (measure_ne_top _ _), mul_sum]
  exact sum_congr rfl fun σ _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, measureReal_def]

private lemma edgeOrderMeasure_real_apply (G : SimpleGraph V) (S : Set (Equiv.Perm (edgeFin G))) :
    (edgeOrderMeasure G).real S = (Fintype.card (Equiv.Perm (edgeFin G)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (edgeFin G), S.indicator (1 : Equiv.Perm (edgeFin G) → ℝ) σ := by
  have hSfin : S.Finite := Set.toFinite S
  rw [edgeOrderMeasure_def, measureReal_def, uniformOn_univ, Measure.count_apply_finite _ hSfin,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]
  congr 1; apply Eq.symm
  rw [← sum_subset (subset_univ hSfin.toFinset)
    (fun σ _ hσ ↦ Set.indicator_of_notMem (mt hSfin.mem_toFinset.mpr hσ) _),
    sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun σ hσ ↦
      Set.indicator_of_mem (hSfin.mem_toFinset.mp hσ) _, sum_const, nsmul_eq_mul, mul_one]

private lemma starJointMeasure_real_le_edgeOrderMeasure_add (G : SimpleGraph V) {ξ δ : ℝ} {n : ℕ}
    (hξn : 0 ≤ ξ * log n) (hδ : 0 ≤ δ) (S : Set (Equiv.Perm (edgeFin G)))
    (E : Set (Equiv.Perm (edgeFin G) × (V → Finset (Sym2 V))))
    (hcond : ∀ σ ∈ S,
      (starConditionalMeasure (processGraph G σ (tauTwo G σ)) ξ n).real {c | (σ, c) ∈ E} ≤ δ) :
    (starJointMeasure G ξ n).real E ≤ (edgeOrderMeasure G).real Sᶜ + δ := by
  rw [starJointMeasure_real_apply G hξn E, edgeOrderMeasure_real_apply G Sᶜ]
  have hterm : ∀ σ : Equiv.Perm (edgeFin G),
      (starConditionalMeasure (processGraph G σ (tauTwo G σ)) ξ n).real {c | (σ, c) ∈ E} ≤
      Sᶜ.indicator (1 : Equiv.Perm (edgeFin G) → ℝ) σ + δ := fun σ ↦ by
    have _ := isProbabilityMeasure_starConditionalMeasure (processGraph G σ (tauTwo G σ)) hξn
    by_cases hσ : σ ∈ S
    · rw [Set.indicator_of_notMem (not_not.mpr hσ), zero_add]; exact hcond σ hσ
    · rw [Set.indicator_of_mem hσ, Pi.one_apply]
      have h1 := (measureReal_mono (μ := starConditionalMeasure (processGraph G σ (tauTwo G σ)) ξ n)
        (s₁ := {c | (σ, c) ∈ E}) (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
      linarith only [h1, hδ]
  have hsum := sum_le_sum fun σ (_ : σ ∈ univ) ↦ hterm σ
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hN : (Fintype.card (Equiv.Perm (edgeFin G)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hN])

private lemma starJointMeasure_real_le_edgeOrderMeasure (G : SimpleGraph V) {ξ : ℝ} {n : ℕ}
    (hξn : 0 ≤ ξ * log n) (E : Set (Equiv.Perm (edgeFin G) × (V → Finset (Sym2 V))))
    (S : Set (Equiv.Perm (edgeFin G))) (himp : ∀ σ c, (σ, c) ∈ E → σ ∈ S) :
    (starJointMeasure G ξ n).real E ≤ (edgeOrderMeasure G).real S := by
  rw [starJointMeasure_real_apply G hξn E, edgeOrderMeasure_real_apply G S]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ ↦ ?_) (by positivity)
  have _ := isProbabilityMeasure_starConditionalMeasure (processGraph G σ (tauTwo G σ)) hξn
  by_cases hσ : σ ∈ S
  · rw [Set.indicator_of_mem hσ, Pi.one_apply]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  · have hemp : {c | (σ, c) ∈ E} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hc ↦ hσ (himp σ c hc)
    rw [Set.indicator_of_notMem hσ, hemp, measureReal_empty]

private lemma starConditionalMeasure_real_pi_eq (H : SimpleGraph V) {ξ : ℝ} {n : ℕ}
    (g : V → Finset (Finset (Sym2 V))) (hg : ∀ v, g v ⊆ vertexStarChoices H ξ n v) :
    (starConditionalMeasure H ξ n).real {c | ∀ v, c v ∈ g v} =
      ∏ v : V, ((#(g v) : ℝ) / (#(vertexStarChoices H ξ n v) : ℝ)) := by
  classical
  let tot := Fintype.piFinset fun v ↦ vertexStarChoices H ξ n v; let sub := Fintype.piFinset g
  have htot : (tot : Set (V → Finset (Sym2 V))) = validStarChoices H ξ n := by
    ext c; simp [tot, validStarChoices_def]
  have hset : ({c | ∀ v, c v ∈ g v} : Set (V → Finset (Sym2 V))) = (sub : Set _) := by
    ext c; simp [sub]
  have hint : tot ∩ sub = sub := inter_eq_right.mpr fun c hc ↦
    Fintype.mem_piFinset.mpr fun v ↦ hg v (Fintype.mem_piFinset.mp hc v)
  rw [starConditionalMeasure_def, measureReal_def, ← htot, hset, uniformOn_apply_finset, hint,
    Fintype.card_piFinset, Fintype.card_piFinset, ENNReal.toReal_div]
  simp only [Nat.cast_prod, ENNReal.toReal_prod, ENNReal.toReal_natCast, prod_div_distrib]

/-! ### 3. Binomial Edge-Intersection Tail and Deterministic Helpers -/

omit [Fintype V] [DecidableEq V] in
private lemma exists_superset_subset_card_eq {U B : Finset V} {m : ℕ}
    (hUB : U ⊆ B) (hUm : #U ≤ m) (hmB : m ≤ #B) : ∃ T, U ⊆ T ∧ T ⊆ B ∧ #T = m := by
  classical
  obtain ⟨D, hDB, hDcard⟩ := exists_subset_card_eq (s := B \ U) (n := m - #U)
    (by rw [card_sdiff_of_subset hUB]; omega)
  exact ⟨U ∪ D, subset_union_left, union_subset hUB (hDB.trans sdiff_subset), by
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right hDB), hDcard]; omega⟩

private lemma extNeighbors_subset_right {G G₁ : SimpleGraph V} {A B S : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hG₁ : G₁ ≤ G) (hSA : S ⊆ A) :
    extNeighbors G₁ S ⊆ B := fun _ hw ↦ by
  obtain ⟨_, u, hu, hadj⟩ := mem_extNeighbors_iff.mp hw
  exact hbal.mem_right_of_adj_left (hSA hu) (hG₁ hadj)

private lemma incEdges_disjoint_of_subset_left {G H : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G) {v₁ v₂ : V} (hv₁ : v₁ ∈ A) (hv₂ : v₂ ∈ A)
    (hne : v₁ ≠ v₂) : Disjoint (incEdges H v₁) (incEdges H v₂) := by
  rw [Finset.disjoint_left]; intro e h1 h2; rw [incEdges_def, mem_filter] at h1 h2
  have heq : e = s(v₁, v₂) := (Sym2.mem_and_mem_iff hne).mp ⟨h1.2, h2.2⟩
  rw [heq, mem_edgeFin_iff] at h1; exact hbal.not_adj_left hv₁ hv₂ (hHG h1.1)

private lemma four_mul_card_le_extNeighbors_of_small_card {G H : SimpleGraph V} {A B S : Finset V}
    {ξ : ℝ} {n : ℕ} {c : V → Finset (Sym2 V)} (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G)
    (hc : c ∈ validStarChoices H ξ n) (hS : S ⊆ A \ smallVertices H ξ n)
    (hcard : (#S : ℝ) ≤ ξ * log n / 4) : 4 * #S ≤ #(extNeighbors (sampledStarGraph c) S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  · obtain ⟨hvA, hvSmall⟩ := mem_sdiff.mp (hS hv)
    have hdisj : Disjoint A B := disjoint_coe.mp hbal.1.disjoint; classical
    have hsub : (sampledStarGraph c).neighborFinset v ⊆ extNeighbors (sampledStarGraph c) S :=
      fun _ hw ↦ mem_extNeighbors_iff.mpr ⟨fun hwS ↦ Finset.disjoint_left.mp hdisj
        (mem_sdiff.mp (hS hwS)).1 (hbal.mem_right_of_adj_left hvA
          (((sampledStarGraph_le hc).trans hHG) ((mem_neighborFinset _ _ _).mp hw))),
        v, hv, (mem_neighborFinset _ _ _).mp hw⟩
    have htr : (starDegreeTarget ξ n : ℝ) ≤ (#(extNeighbors (sampledStarGraph c) S) : ℝ) :=
      Nat.cast_le.mpr ((starDegreeTarget_le_deg_sampledStarGraph hc hvSmall).trans
        (by rw [deg_eq_degree, ← card_neighborFinset_eq_degree]; exact card_le_card hsub))
    have hfl : ξ * log n < (starDegreeTarget ξ n : ℝ) := by
      rw [starDegreeTarget_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    exact (Nat.cast_lt.mp (by push_cast; linarith only [hcard, hfl, htr] :
      ((4 * #S : ℕ) : ℝ) < (#(extNeighbors (sampledStarGraph c) S) : ℝ))).le

omit [DecidableEq V] in
private lemma subgraphBinomial_real_subset_edgeFin (G : SimpleGraph V) (p : unitInterval)
    {F : Finset (Sym2 V)} (hFG : F ⊆ edgeFin G) :
    (subgraphBinomial G p).real {H : SimpleGraph V | F ⊆ edgeFin H} = (p : ℝ) ^ #F := by
  have : Countable V := inferInstance
  have hFG_set : (F : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦ mem_edgeFin_iff.mp (hFG he)
  rw [subgraphBinomial_def, measureReal_def,
    Measure.map_apply measurable_fromEdgeSet (Set.toFinite _).measurableSet, ← measureReal_def,
    show fromEdgeSet ⁻¹' {H : SimpleGraph V | F ⊆ edgeFin H} = {E | (F : Set (Sym2 V)) ⊆ E} from
      Set.ext fun E ↦ ⟨fun h _ he ↦ ((edgeSet_fromEdgeSet E) ▸ mem_edgeFin_iff.mp (h he)).1,
        fun h _ he ↦ mem_edgeFin_iff.mpr ((edgeSet_fromEdgeSet E).symm ▸
          ⟨h he, G.not_isDiag_of_mem_edgeSet (hFG_set he)⟩)⟩]
  exact setBernoulli_real_subset_finset p hFG_set

private lemma subgraphBinomial_real_card_inter_le (G : SimpleGraph V) (p : unitInterval)
    {F : Finset (Sym2 V)} (hFG : F ⊆ edgeFin G) (t : ℕ) :
    (subgraphBinomial G p).real {H : SimpleGraph V | #(edgeFin H ∩ F) ≤ t} =
      (Bin(#F, p)).real (Set.Iic t) := by
  classical
  have : Countable V := inferInstance
  have hFG_set : (F : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦ mem_edgeFin_iff.mp (hFG he)
  rw [subgraphBinomial_def, measureReal_def,
    Measure.map_apply measurable_fromEdgeSet (Set.toFinite _).measurableSet, ← measureReal_def]
  let Ps := F.powerset.filter fun J ↦ #J ≤ t
  let Ev : Finset (Sym2 V) → Set (Set (Sym2 V)) := fun J ↦
    {E | (J : Set (Sym2 V)) ⊆ E ∧ Disjoint ((F \ J : Finset (Sym2 V)) : Set _) E}
  have hEv : ∀ {J}, J ⊆ F → ∀ E, E ∈ Ev J ↔ F.filter (· ∈ E) = J := fun {J} hJF E ↦
    ⟨fun ⟨hJE, hd⟩ ↦ Finset.ext fun e ↦ ⟨fun h ↦ by_contra fun hn ↦ Set.disjoint_left.mp hd
      (mem_sdiff.mpr ⟨(mem_filter.mp h).1, hn⟩) (mem_filter.mp h).2,
      fun h ↦ mem_filter.mpr ⟨hJF h, hJE h⟩⟩,
     fun h ↦ h ▸ ⟨fun _ he ↦ (mem_filter.mp he).2, Set.disjoint_left.mpr fun _ he hE ↦
      (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1, hE⟩)⟩⟩
  have hpre : fromEdgeSet ⁻¹' {H : SimpleGraph V | #(edgeFin H ∩ F) ≤ t} = ⋃ J ∈ Ps, Ev J := by
    ext E; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Ps,
      mem_filter, mem_powerset]
    rw [show edgeFin (fromEdgeSet E) ∩ F = F.filter (· ∈ E) from Finset.ext fun e ↦ by
      simp only [mem_inter, mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_filter]
      exact ⟨fun ⟨⟨hE, _⟩, hF⟩ ↦ ⟨hF, hE⟩,
        fun ⟨hF, hE⟩ ↦ ⟨⟨hE, G.not_isDiag_of_mem_edgeSet (hFG_set hF)⟩, hF⟩⟩]
    exact ⟨fun hle ↦ ⟨F.filter (· ∈ E), ⟨filter_subset _ _, hle⟩,
        (hEv (filter_subset _ _) E).mpr rfl⟩,
      fun ⟨J, ⟨hJF, hJt⟩, hE⟩ ↦ (hEv hJF E).mp hE ▸ hJt⟩
  have hdisj : (Ps : Set (Finset (Sym2 V))).PairwiseDisjoint Ev := fun J₁ h₁ J₂ h₂ hne ↦
    Set.disjoint_left.mpr fun E e1 e2 ↦ hne <| ((hEv (mem_powerset.mp (mem_filter.mp h₁).1)
      E).mp e1).symm.trans ((hEv (mem_powerset.mp (mem_filter.mp h₂).1) E).mp e2)
  have _ : IsProbabilityMeasure (setBer(G.edgeSet, p)) := inferInstance
  rw [hpre, measureReal_biUnion_finset hdisj (fun J _ ↦
      (measurableSet_subset_finset J).inter (measurableSet_disjoint_finset (F \ J))),
    binomial_real_Iic_eq_sum #F t p, Nat.range_succ_eq_Iic,
    sum_congr rfl (g := fun J ↦ (p : ℝ) ^ #J * (1 - (p : ℝ)) ^ (#F - #J)) fun J hJ ↦ by
      have hJF := mem_powerset.mp (mem_filter.mp hJ).1
      rw [setBernoulli_real_subset_inter_disjoint_finset p (fun _ he ↦ hFG_set (hJF he))
        (fun _ he ↦ hFG_set (sdiff_subset he)) disjoint_sdiff, card_sdiff_of_subset hJF],
    ← sum_fiberwise_of_maps_to (s := Ps) (t := Iic t) (g := card)
      (fun _ hJ ↦ mem_Iic.mpr (mem_filter.mp hJ).2)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [show Ps.filter (fun J ↦ #J = k) = F.powersetCard k from Finset.ext fun J ↦ by
      simp only [mem_filter, Ps, mem_powerset, mem_powersetCard]
      exact ⟨fun ⟨⟨hJF, _⟩, hJk⟩ ↦ ⟨hJF, hJk⟩, fun ⟨hJF, hJk⟩ ↦ ⟨⟨hJF, hJk ▸ mem_Iic.mp hk⟩, hJk⟩⟩,
    sum_congr rfl (g := fun _ ↦ (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#F - k))
      fun _ hJ ↦ by rw [(mem_powersetCard.mp hJ).2], sum_const, card_powersetCard, nsmul_eq_mul]
  ring

end StarSamplingFixedV

/-! ### 4. Concentration of Medium and Large Vertex Subsets -/

private lemma eventually_le_log_natCast (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

private lemma eventually_le_sqrt_log_natCast (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ sqrt (log n) :=
  (eventually_le_log_natCast ((max 0 C) ^ 2)).mono fun _ hn ↦
    (le_max_right 0 C).trans ((sqrt_sq (le_max_left 0 C)).symm.le.trans (sqrt_le_sqrt hn))

private lemma four_pow_mul_exp_le {n : ℕ} {c : ℝ} (hc : 0 < c)
    (hsqrt : ((log 4 + 1) / c) ≤ sqrt (log n)) :
    (4 : ℝ) ^ n * exp (-c * (n : ℝ) * sqrt (log n)) ≤ exp (-(n : ℝ)) := by
  have h4 : (4 : ℝ) ^ n = exp ((n : ℝ) * log 4) := by
    calc (4 : ℝ) ^ n = (exp (log 4)) ^ n := by rw [exp_log (by norm_num)]
      _ = exp ((n : ℝ) * log 4) := (exp_nat_mul _ _).symm
  rw [h4, ← exp_add]; apply exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hsqrt) (Nat.cast_nonneg n)
  nlinarith only [hm]

private lemma card_filter_powerset_prod_le {V : Type*} {A B : Finset V} {n : ℕ}
    (hA : #A = n) (hB : #B = n) (P : Finset V × Finset V → Prop) [DecidablePred P] :
    (#((A.powerset ×ˢ B.powerset).filter P) : ℝ) ≤ (4 : ℝ) ^ n := by
  have hc := card_filter_le (A.powerset ×ˢ B.powerset) P
  rw [card_product, card_powerset, card_powerset, hA, hB, ← mul_pow] at hc; exact_mod_cast hc

private lemma whp_mono {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} {E₁ E₂ : ∀ n, Set (Ω n)}
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) (h₁ : Whp μ E₁)
    (hsub : ∀ᶠ n in atTop, E₁ n ⊆ E₂ n) : Whp μ E₂ := by
  rw [whp_def] at h₁ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    (by filter_upwards [hp, hsub] with n _ hs; exact measureReal_mono hs (measure_ne_top _ _)) ?_
  filter_upwards [hp] with n _
  exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

private lemma whp_and {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} {P Q : ∀ n, Ω n → Prop}
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) (hm : ∀ n, MeasurableSet {ω | Q n ω})
    (h₁ : Whp μ (fun n ↦ {ω | P n ω})) (h₂ : Whp μ (fun n ↦ {ω | Q n ω})) :
    Whp μ (fun n ↦ {ω | P n ω ∧ Q n ω}) := by
  rw [whp_def] at h₁ h₂ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n ↦ (μ n).real {ω | P n ω} + (μ n).real {ω | Q n ω} - 1)
    (by have := (h₁.add h₂).sub_const (1 : ℝ); norm_num at this; exact this)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hp] with n _
    have hadd := measureReal_inter_add_sdiff (μ := μ n) (s := {ω | P n ω}) (t := {ω | Q n ω}) (hm n)
    have hsdiff := measureReal_mono (μ := μ n) (s₁ := {ω | P n ω} \ {ω | Q n ω})
      (s₂ := {ω | Q n ω}ᶜ) (fun _ h ↦ h.2) (measure_ne_top _ _)
    have hc := measureReal_add_measureReal_compl (μ := μ n) (s := {ω | Q n ω}) (hm n)
    rw [probReal_univ] at hc; change _ ≤ (μ n).real ({ω | P n ω} ∩ {ω | Q n ω})
    linarith only [hadd, hsdiff, hc]
  · filter_upwards [hp] with n _
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

private lemma whp_of_compl_le_tendsto_zero {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} {E : ∀ n, Set (Ω n)} {b : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) (hm : ∀ n, MeasurableSet (E n))
    (hb : Tendsto b atTop (nhds 0)) (hle : ∀ᶠ n in atTop, (μ n).real (E n)ᶜ ≤ b n) : Whp μ E := by
  rw [whp_def]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n ↦ 1 - b n)
    (by simpa using tendsto_const_nhds.sub hb) tendsto_const_nhds ?_ ?_
  · filter_upwards [hp, hle] with n _ hbn
    have hc := measureReal_add_measureReal_compl (μ := μ n) (s := E n) (hm n)
    rw [probReal_univ] at hc; linarith only [hc, hbn]
  · filter_upwards [hp] with n _
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

private lemma eventually_window_ratios {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ∀ᶠ n : ℕ in atTop,
      (3 / 4) * (log n / (n : ℝ)) ≤
        (Nat.floor ((log n / (n : ℝ)) * (edgeCount (G n) : ℝ)) : ℝ) / (edgeCount (G n) : ℝ) ∧
      (Nat.ceil ((2 * log n / (n : ℝ)) * (edgeCount (G n) : ℝ)) : ℝ) / (edgeCount (G n) : ℝ) ≤
        3 * log n / (n : ℝ) := by
  filter_upwards [hbal, hdirac, eventually_le_log_natCast 2, eventually_ge_atTop 8]
    with n hbn hdn hlog2 hn8
  have he := (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
  have hn8r : (8 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn8
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, edgeCount (G n) = M := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ,
      Nat.floor ((log n / (n : ℝ)) * (edgeCount (G n) : ℝ)) = m₁ := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ,
      Nat.ceil ((2 * log n / (n : ℝ)) * (edgeCount (G n) : ℝ)) = m₂ := ⟨_, rfl⟩
  have hlb : (1 / 2) * (n : ℝ) ^ 2 ≤ (M : ℝ) := by rw [← hM]; nlinarith only [he, hε0]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by nlinarith only [hlb, hn8r]
  have hinv : 1 / (M : ℝ) ≤ (1 / 4) * (log n / (n : ℝ)) := by
    rw [div_le_iff₀ hM_pos]
    have heq : (1 / 4) * (log n / (n : ℝ)) * ((1 / 2) * (n : ℝ) ^ 2) =
        (1 / 8) * ((n : ℝ) * log n) := by field_simp [hn_pos.ne']; ring
    have hnn : 0 ≤ (1 / 4) * (log n / (n : ℝ)) := by positivity
    nlinarith only [hlb, heq, hnn, hlog2, hn8r]
  have hm1_lb : (log n / (n : ℝ)) * (M : ℝ) - 1 ≤ (m₁ : ℝ) := by
    have := (Nat.sub_one_lt_floor ((log n / (n : ℝ)) * (edgeCount (G n) : ℝ))).le
    rwa [hm₁, hM] at this
  have hm2_ub : (m₂ : ℝ) ≤ (2 * log n / (n : ℝ)) * (M : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ (2 * log n / (n : ℝ)) * (edgeCount (G n) : ℝ) := by
      rw [hM]; exact mul_nonneg (div_nonneg (by linarith only [hlog2]) hn_pos.le) hM_pos.le
    have := (Nat.ceil_lt_add_one hnn).le; rwa [hm₂, hM] at this
  rw [hm₁, hm₂, hM]
  have hd1 : (log n / (n : ℝ)) - 1 / (M : ℝ) ≤ (m₁ : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos, sub_mul, one_div_mul_cancel hM_pos.ne']; exact hm1_lb
  have hd2 : (m₂ : ℝ) / (M : ℝ) ≤ (2 * log n / (n : ℝ)) + 1 / (M : ℝ) := by
    rw [div_le_iff₀ hM_pos, add_mul, one_div_mul_cancel hM_pos.ne']; exact hm2_ub
  have hlnn : 0 ≤ log n / (n : ℝ) := by positivity
  have h3 : 3 * log n / (n : ℝ) = (2 * log n / (n : ℝ)) + log n / (n : ℝ) := by ring
  exact ⟨by linarith only [hd1, hinv], by linarith only [hd2, hinv, hlnn, h3]⟩

private def NoDenseSmallPair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (ξ : ℝ) (n : ℕ) (H : SimpleGraph V) : Prop :=
  ∀ S ⊆ A, ξ * log n / 4 < (#S : ℝ) → (#S : ℝ) ≤ (n : ℝ) / sqrt (log n) →
    ∀ T ⊆ B, #T = 4 * #S → #(edgeFin H ∩ edgeBetween G S T) < #S * starDegreeTarget ξ n

private lemma case2_term_bound {n s k : ℕ} {ξ p : ℝ}
    (hξ : 0 < ξ) (hn1 : 1 ≤ n) (hs_gt : ξ * log n / 4 < (s : ℝ))
    (hs_le : (s : ℝ) ≤ (n : ℝ) / sqrt (log n)) (hk_gt : ξ * log n < (k : ℝ))
    (hk10 : 10 ≤ k) (hlog10 : 10 ≤ ξ * log n) (hlog_sq : 16 / (ξ ^ 2 * log 2) ≤ log n)
    (hsqrt : 2 * (12 * exp 1 / ξ) * (max 1 (12 * exp 1 ^ 2 / ξ)) ^ 5 ≤ sqrt (log n))
    (hp0 : 0 ≤ p) (hp_ub : p ≤ 3 * log n / (n : ℝ)) :
    (n.choose s : ℝ) * (n.choose (4 * s) : ℝ) *
      ((4 * s ^ 2).choose (s * k) : ℝ) * p ^ (s * k) ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hlog_pos : 0 < log n := pos_of_mul_pos_right (by linarith only [hlog10]) hξ.le
  have hs_pos : 0 < (s : ℝ) := by
    have : 0 < ξ * log n / 4 := by positivity
    linarith only [this, hs_gt]
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hs_pos
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1; have hk_pos : 0 < (k : ℝ) := by positivity
  have hsqrt_pos : 0 < sqrt (log n) := sqrt_pos.mpr hlog_pos
  let K : ℝ := max 1 (12 * exp 1 ^ 2 / ξ)
  have hb2 : (n.choose (4 * s) : ℝ) ≤ (exp 1 * (n : ℝ) / (s : ℝ)) ^ (4 * s) :=
    (choose_le_exp_mul_div_pow n (by omega : 1 ≤ 4 * s)).trans
      (by gcongr; exact_mod_cast (show (s : ℝ) ≤ 4 * (s : ℝ) by linarith only [hs_pos]))
  have hb12 : (n.choose s : ℝ) * (n.choose (4 * s) : ℝ) ≤ ((exp 1 * (n : ℝ) / (s : ℝ)) ^ 5) ^ s :=
    (mul_le_mul (choose_le_exp_mul_div_pow n hs1) hb2 (by positivity) (by positivity)).trans_eq
      (by rw [← pow_add, ← pow_mul]; congr 1; omega)
  have hb3 : ((4 * s ^ 2).choose (s * k) : ℝ) * p ^ (s * k) ≤
      (((12 * exp 1 / ξ) * ((s : ℝ) / (n : ℝ))) ^ k) ^ s := by
    refine (mul_le_mul (choose_le_exp_mul_div_pow (4 * s ^ 2) (Nat.mul_pos hs1 (by omega)))
      (pow_le_pow_left₀ hp0 hp_ub _) (by positivity) (by positivity)).trans ?_
    rw [← mul_pow, ← pow_mul, mul_comm k s]; refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [show (exp 1 * ((4 * s ^ 2 : ℕ) : ℝ) / ((s * k : ℕ) : ℝ)) * (3 * log n / (n : ℝ)) =
        (12 * exp 1 * (log n / (k : ℝ))) * ((s : ℝ) / (n : ℝ)) by
      push_cast; field_simp [hs_pos.ne', hk_pos.ne', hn_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hk_pos hξ).mpr
      (by linarith only [hk_gt])) (by positivity)).trans_eq (mul_one_div _ _)) (by positivity)
  have hbase_le : (exp 1 * (n : ℝ) / (s : ℝ)) ^ 5 *
      ((12 * exp 1 / ξ) * ((s : ℝ) / (n : ℝ))) ^ k ≤ (1 / 2 : ℝ) ^ (k - 5) := by
    rw [show k = 5 + (1 + (k - 6)) by omega, pow_add, ← mul_assoc, ← mul_pow,
      show (exp 1 * (n : ℝ) / (s : ℝ)) * ((12 * exp 1 / ξ) * ((s : ℝ) / (n : ℝ))) =
        12 * exp 1 ^ 2 / ξ by field_simp [hs_pos.ne', hn_pos.ne']]
    have hsn : (12 * exp 1 / ξ) * ((s : ℝ) / (n : ℝ)) ≤ 1 / (2 * K ^ 5) := by
      have hs_div : (s : ℝ) / (n : ℝ) ≤ 1 / sqrt (log n) := by
        rw [div_le_div_iff₀ hn_pos hsqrt_pos, one_mul]; exact (le_div_iff₀ hsqrt_pos).mp hs_le
      refine ((mul_le_mul_of_nonneg_left hs_div (by positivity)).trans_eq (mul_one_div _ _)).trans
        ((div_le_div_iff₀ hsqrt_pos (by positivity)).mpr ?_)
      have : (12 * exp 1 / ξ) * (2 * K ^ 5) = 2 * (12 * exp 1 / ξ) * K ^ 5 := by ring
      linarith only [hsqrt, this]
    have hp1 : ((12 * exp 1 / ξ) * ((s : ℝ) / (n : ℝ))) ^ (1 + (k - 6)) ≤
        (1 / (2 * K ^ 5)) * (1 / 2 : ℝ) ^ (k - 6) := by
      rw [pow_add, pow_one]; refine mul_le_mul hsn (pow_le_pow_left₀ (by positivity)
        (hsn.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by
          have : 1 ≤ K ^ 5 := one_le_pow₀ (le_max_left 1 _); linarith only [this]))) _)
        (by positivity) (by positivity)
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right (1 : ℝ) _) 5) hp1
      (by positivity) (by positivity)).trans_eq ?_
    have hK_pos : 0 < K ^ 5 := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) 5
    have hcancel : K ^ 5 * (1 / (2 * K ^ 5)) = (1 / 2 : ℝ) ^ 1 := by
      rw [pow_one, mul_one_div, mul_comm 2, ← div_div, div_self hK_pos.ne']
    rw [← mul_assoc, hcancel, ← pow_add]; congr 1; omega
  have hprod : (n.choose s : ℝ) * (n.choose (4 * s) : ℝ) *
      ((4 * s ^ 2).choose (s * k) : ℝ) * p ^ (s * k) ≤ (1 / 2 : ℝ) ^ ((k - 5) * s) := by
    rw [mul_assoc ((n.choose s : ℝ) * (n.choose (4 * s) : ℝ))]
    exact (mul_le_mul hb12 hb3 (by positivity) (by positivity)).trans ((mul_pow _ _ s).symm.le.trans
      ((pow_le_pow_left₀ (by positivity) hbase_le s).trans_eq (pow_mul _ _ _).symm))
  refine hprod.trans ?_
  rw [show (1 / 2 : ℝ) = exp (-log 2) by rw [exp_neg, exp_log (by norm_num)]; norm_num,
    ← exp_nat_mul]
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  have hk5 : ξ * log n / 2 ≤ ((k - 5 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 5 ≤ k)]; push_cast; linarith only [hk_gt, hlog10]
  have hmul_lb : (ξ ^ 2 / 8) * log n ^ 2 ≤ (((k - 5) * s : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; have h1 := mul_le_mul hk5 hs_gt.le (by positivity) (by positivity)
    have : (ξ * log n / 2) * (ξ * log n / 4) = (ξ ^ 2 / 8) * log n ^ 2 := by ring
    linarith only [h1, this]
  have h3 := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (mul_pos (sq_pos_of_pos hξ) hlog2_pos)).mp hlog_sq) hlog_pos.le
  have heq : 16 * log n = 8 * (2 * log n) ∧
      log n * (ξ ^ 2 * log 2) * log n = 8 * ((ξ ^ 2 / 8) * log n ^ 2 * log 2) := ⟨by ring, by ring⟩
  have h5 := mul_le_mul_of_nonneg_right hmul_lb hlog2_pos.le
  have hneg : (((k - 5) * s : ℕ) : ℝ) * -log 2 = -((((k - 5) * s : ℕ) : ℝ) * log 2) := by ring
  have hexp_le : exp ((((k - 5) * s : ℕ) : ℝ) * -log 2) ≤ exp (-(2 * log n)) :=
    exp_le_exp.mpr (by linarith only [h3, heq.1, heq.2, h5, hneg])
  exact hexp_le.trans_eq (by
    rw [exp_neg, show (2 : ℝ) * log n = (2 : ℕ) * log n by norm_num, exp_nat_mul, exp_log hn_pos])

private lemma whp_noDenseSmallPair {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) {ε ξ : ℝ} (hε0 : 0 < ε) (hξ : 0 < ξ)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
      NoDenseSmallPair (G n) (A n) (B n) ξ n (processGraph (G n) σ (tauTwo (G n) σ))}) := by
  let mPlus : ℕ → ℕ := fun n ↦ Nat.ceil ((2 * log n / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let pPlus : ℕ → unitInterval := fun n ↦ ⟨min ((mPlus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
    Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  obtain ⟨hG_pos, _, hmPlus_le⟩ := eventually_edgeBounds_and_window_thresholds G A B hε0 hbal hdirac
  have hrat := eventually_window_ratios G A B hε0 hbal hdirac
  have hp_eq : ∀ᶠ n in atTop, (pPlus n : ℝ) = (mPlus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmPlus_le] with n hpos hmle
    exact min_eq_left ((div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr hmle))
  refine whp_processGraph_tauTwo_of_antitone G pPlus mPlus
    (fun n ↦ NoDenseSmallPair (G n) (A n) (B n) ξ n)
    (fun n _ _ h12 h2 S hSA hS1 hS2 T hTB hT ↦
      (card_le_card (inter_subset_inter_right (edgeFin_mono h12))).trans_lt
        (h2 S hSA hS1 hS2 T hTB hT))
    hG_pos hmPlus_le hp_eq
    (whp_mono (Eventually.of_forall fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n))
      (hitting_time_window_nat G A B hε0 hbal hdirac) (Eventually.of_forall fun _ _ h ↦ h.2)) ?_
  refine whp_of_compl_le_tendsto_zero
    (Eventually.of_forall fun n ↦ isProbabilityMeasure_subgraphBinomial (G n) (pPlus n))
    (fun _ ↦ (Set.toFinite _).measurableSet) (b := fun n : ℕ ↦ (n : ℝ)⁻¹)
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_
  filter_upwards [hbal, hrat, hp_eq, eventually_ge_atTop 2,
    eventually_le_log_natCast (max (10 / ξ) (16 / (ξ ^ 2 * log 2))),
    eventually_le_sqrt_log_natCast (2 * (12 * exp 1 / ξ) * (max 1 (12 * exp 1 ^ 2 / ξ)) ^ 5)]
    with n hbn ⟨_, hp_ub'⟩ hpeq hn2 hlog_big hsqrt
  have _ := isProbabilityMeasure_subgraphBinomial (G n) (pPlus n)
  have hlog10 : 10 ≤ ξ * log n :=
    ((div_le_iff₀ hξ).mp ((le_max_left _ _).trans hlog_big)).trans_eq (mul_comm _ _)
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, starDegreeTarget ξ n = k := ⟨_, rfl⟩
  have hk_gt : ξ * log n < (k : ℝ) := by
    rw [← hk_def, starDegreeTarget_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hk10 : 10 ≤ k := (Nat.cast_lt.mp (hlog10.trans_lt hk_gt)).le; classical
  obtain ⟨sRange, hsRange⟩ : ∃ sRange : Finset ℕ, ((Icc 1 n).filter fun s : ℕ ↦
    ξ * log n / 4 < (s : ℝ) ∧ (s : ℝ) ≤ (n : ℝ) / sqrt (log n)) = sRange := ⟨_, rfl⟩
  have hcov : {H : SimpleGraph (V n) | NoDenseSmallPair (G n) (A n) (B n) ξ n H}ᶜ ⊆
      ⋃ s ∈ sRange, ⋃ S ∈ (A n).powersetCard s, ⋃ T ∈ (B n).powersetCard (4 * s),
        ⋃ F ∈ (edgeBetween (G n) S T).powersetCard (s * k), {H | F ⊆ edgeFin H} := fun H hbad ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, NoDenseSmallPair] at hbad; push Not at hbad
    obtain ⟨S, hSA, hS_gt, hS_le, T, hTB, hT_eq, hcard⟩ := hbad; rw [hk_def] at hcard
    have hs_pos : 0 < (#S : ℝ) := by linarith only [hlog10, hS_gt]
    have hs1 : 1 ≤ #S := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hs_pos
    obtain ⟨F, hFsub, hFcard⟩ := exists_subset_card_eq hcard
    exact Set.mem_iUnion₂.mpr ⟨#S, hsRange ▸ mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hs1, (card_le_card hSA).trans_eq hbn.2.2.1⟩, hS_gt, hS_le⟩,
      Set.mem_iUnion₂.mpr ⟨S, mem_powersetCard.mpr ⟨hSA, rfl⟩,
      Set.mem_iUnion₂.mpr ⟨T, mem_powersetCard.mpr ⟨hTB, hT_eq⟩,
      Set.mem_iUnion₂.mpr ⟨F, mem_powersetCard.mpr ⟨hFsub.trans inter_subset_right, hFcard⟩,
        hFsub.trans inter_subset_left⟩⟩⟩⟩
  refine (measureReal_mono hcov (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum (g := fun _ ↦ ((n : ℝ) ^ 2)⁻¹) fun s hs ↦ ?_).trans ?_
  · obtain ⟨_, hs_gt, hs_le⟩ := mem_filter.mp (hsRange.symm ▸ hs)
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (g := fun _ ↦
      (n.choose (4 * s) : ℝ) * ((4 * s ^ 2).choose (s * k) : ℝ) * (pPlus n : ℝ) ^ (s * k))
      fun S hS ↦ ?_).trans ?_)
    · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (g := fun _ ↦
        ((4 * s ^ 2).choose (s * k) : ℝ) * (pPlus n : ℝ) ^ (s * k)) fun T hT ↦ ?_).trans ?_)
      · refine (measureReal_biUnion_finset_le _ _).trans ?_
        rw [sum_congr rfl (g := fun _ ↦ (pPlus n : ℝ) ^ (s * k)) fun F hF ↦ by
          obtain ⟨hFs, hFc⟩ := mem_powersetCard.mp hF
          rw [subgraphBinomial_real_subset_edgeFin (G n) (pPlus n)
            (hFs.trans (by rw [edgeBetween_def]; exact filter_subset _ _)), hFc],
          sum_const, card_powersetCard, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ ?_))
          (by positivity)
        have hsubp : edgeBetween (G n) S T ⊆ (S ×ˢ T).image fun p ↦ s(p.1, p.2) := fun _ he ↦ by
          obtain ⟨_, u, hu, v, hv, rfl⟩ := mem_edgeBetween_iff.mp he
          exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
        exact ((card_le_card hsubp).trans card_image_le).trans_eq (by
          rw [card_product, (mem_powersetCard.mp hS).2, (mem_powersetCard.mp hT).2]; ring)
      · rw [sum_const, card_powersetCard, hbn.2.2.2, nsmul_eq_mul, ← mul_assoc]
    · rw [sum_const, card_powersetCard, hbn.2.2.1, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
      exact case2_term_bound hξ (by omega) hs_gt hs_le hk_gt hk10 hlog10
        ((le_max_right _ _).trans hlog_big) hsqrt (pPlus n).2.1 (hpeq.trans_le hp_ub')
  · rw [sum_const, nsmul_eq_mul]
    have hc : (#sRange : ℝ) ≤ (n : ℝ) := by
      have hle_ic : #sRange ≤ #(Icc 1 n) := hsRange ▸ card_filter_le _ _
      rw [Nat.card_Icc] at hle_ic; exact Nat.cast_le.mpr (hle_ic.trans (by omega))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

private lemma four_mul_card_le_extNeighbors_of_medium_card {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {A B S : Finset V} {ξ : ℝ} {n : ℕ} {c : V → Finset (Sym2 V)}
    (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G) (hlog16 : 16 ≤ log n)
    (hc : c ∈ validStarChoices H ξ n) (hnodense : NoDenseSmallPair G A B ξ n H)
    (hS : S ⊆ A \ smallVertices H ξ n) (hgt : ξ * log n / 4 < (#S : ℝ))
    (hle : (#S : ℝ) ≤ (n : ℝ) / sqrt (log n)) :
    4 * #S ≤ #(extNeighbors (sampledStarGraph c) S) := by
  by_contra hlt; push Not at hlt
  have hSA : S ⊆ A := fun _ hx ↦ (mem_sdiff.mp (hS hx)).1
  have h4Sn : 4 * #S ≤ #B := by
    rw [hbal.2.2.2]
    have hsq4 : (4 : ℝ) ≤ sqrt (log n) := le_sqrt_of_sq_le (by linarith only [hlog16])
    have hm := (le_div_iff₀ (by positivity : 0 < sqrt (log n))).mp hle
    exact Nat.cast_le.mp (show ((4 * #S : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; nlinarith only [hm, hsq4])
  obtain ⟨T, hNT, hTB, hTcard⟩ := exists_superset_subset_card_eq
    (extNeighbors_subset_right hbal ((sampledStarGraph_le hc).trans hHG) hSA) hlt.le h4Sn
  have hdisjAB : Disjoint A B := disjoint_coe.mp hbal.1.disjoint
  have hc_def := validStarChoices_def H ξ n ▸ hc
  have hsub_eb : S.biUnion c ⊆ edgeFin H ∩ edgeBetween G S T := fun e he ↦ by
    obtain ⟨v, hvS, hev⟩ := mem_biUnion.mp he
    have he_inc := incEdges_def H v ▸ (subset_incEdges_and_card_le (hc_def v)).1 hev
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp (mem_filter.mp he_inc).2
    have hadjH : H.Adj v w := mem_edgeFin_iff.mp (mem_filter.mp he_inc).1
    have he_G₁ := incEdges_def (sampledStarGraph c) v ▸ mem_sampledStarGraph_incEdges_of_mem hc hev
    have hadjG₁ : (sampledStarGraph c).Adj v w := mem_edgeFin_iff.mp (mem_filter.mp he_G₁).1
    have hwS : w ∉ S := fun hwS ↦
      Finset.disjoint_left.mp hdisjAB (hSA hwS) (hbal.mem_right_of_adj_left (hSA hvS) (hHG hadjH))
    exact mem_inter.mpr ⟨mem_edgeFin_iff.mpr hadjH, mem_edgeBetween_iff.mpr
      ⟨hHG hadjH, v, hvS, w, hNT (mem_extNeighbors_iff.mpr ⟨hwS, v, hvS, hadjG₁⟩), rfl⟩⟩
  have hdisj_c : (S : Set V).PairwiseDisjoint c := fun v₁ hv₁ v₂ hv₂ hne ↦
    (incEdges_disjoint_of_subset_left hbal hHG (hSA hv₁) (hSA hv₂) hne).mono
      (subset_incEdges_and_card_le (hc_def v₁)).1 (subset_incEdges_and_card_le (hc_def v₂)).1
  have hce : ∀ v ∈ S, #(c v) = starDegreeTarget ξ n := fun v hv ↦ by
    have hvSmall := (mem_sdiff.mp (hS hv)).2; have hcv := hc_def v
    rw [vertexStarChoices_def, ite_eq_right_iff.mpr (fun h ↦ (hvSmall h).elim),
      mem_powersetCard] at hcv
    exact hcv.2
  have hcard_ge : #S * starDegreeTarget ξ n ≤ #(edgeFin H ∩ edgeBetween G S T) := by
    rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl hce, ← card_biUnion hdisj_c]
    exact card_le_card hsub_eb
  exact not_lt_of_ge hcard_ge (hnodense S hSA hgt hle T hTB hTcard)

private def DenseLargeComplement {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Finset V) (n : ℕ) (H : SimpleGraph V) : Prop :=
  ∀ S ⊆ A, (n : ℝ) / sqrt (log n) < (#S : ℝ) → (#S : ℝ) ≤ (1 / 10) * (n : ℝ) →
    ∀ T ⊆ B, #T = 4 * #S → (n : ℝ) * sqrt (log n) / 20 ≤ (#(edgeBetween H S (B \ T)) : ℝ)

private lemma edgeBetween_card_lb_of_dirac {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B S T : Finset V} {n : ℕ} {ε : ℝ}
    (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε) (hε0 : 0 < ε)
    (hSA : S ⊆ A) (hS_le : (#S : ℝ) ≤ (1 / 10) * (n : ℝ)) (hT : #T = 4 * #S) :
    (#S : ℝ) * ((1 / 10) * (n : ℝ)) ≤ (#(edgeBetween G S (B \ T)) : ℝ) := by
  classical
  have hdisjAB : Disjoint A B := disjoint_coe.mp hbal.1.disjoint
  let φ : V → Finset (Sym2 V) := fun u ↦ (G.neighborFinset u \ T).image fun w ↦ s(u, w)
  have hsub : S.biUnion φ ⊆ edgeBetween G S (B \ T) := fun e he ↦ by
    obtain ⟨u, huS, heφ⟩ := mem_biUnion.mp he; obtain ⟨w, hw, rfl⟩ := mem_image.mp heφ
    obtain ⟨hwN, hwT⟩ := mem_sdiff.mp hw; rw [mem_neighborFinset] at hwN
    exact mem_edgeBetween_iff.mpr ⟨hwN, u, huS, w,
      mem_sdiff.mpr ⟨hbal.mem_right_of_adj_left (hSA huS) hwN, hwT⟩, rfl⟩
  have hdisj_φ : (S : Set V).PairwiseDisjoint φ := fun u₁ hu₁ u₂ hu₂ hne ↦
    Finset.disjoint_left.mpr fun _ he1 he2 ↦ by
      obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp he1; obtain ⟨_, _, hsym⟩ := mem_image.mp he2
      have hw₁B := hbal.mem_right_of_adj_left (hSA hu₁)
        ((mem_neighborFinset G u₁ w₁).mp (mem_sdiff.mp hw₁).1)
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact Finset.disjoint_left.mp hdisjAB (hSA hu₂) hw₁B
  have hφ_lb : ∀ u ∈ S, (1 / 10) * (n : ℝ) ≤ (#(φ u) : ℝ) := fun u _ ↦ by
    have hinj : Set.InjOn (fun w ↦ s(u, w)) ↑(G.neighborFinset u \ T) := fun _ _ _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hcov_u : G.neighborFinset u ⊆ (G.neighborFinset u \ T) ∪ T := fun w hw ↦
      if hwT : w ∈ T then mem_union_right _ hwT else mem_union_left _ (mem_sdiff.mpr ⟨hw, hwT⟩)
    have hdeg_le : deg G u ≤ #(φ u) + #T := by
      rw [deg_eq_degree, ← card_neighborFinset_eq_degree, card_image_of_injOn hinj]
      exact (card_le_card hcov_u).trans (card_union_le _ _)
    have hdeg_ge := (hasBipartiteDiracMargin_def G n ε ▸ hdirac) u
    have hdeg_r : (deg G u : ℝ) ≤ (#(φ u) : ℝ) + (#T : ℝ) := by exact_mod_cast hdeg_le
    have hT_r : (#T : ℝ) = 4 * (#S : ℝ) := by exact_mod_cast hT
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hdeg_ge, hdeg_r, hT_r, hS_le, hε0, hn_nn]
  simpa [sum_const, nsmul_eq_mul] using (sum_le_sum hφ_lb).trans ((Nat.cast_sum _ _).symm.le.trans
    ((by rw [card_biUnion hdisj_φ] : ((∑ u ∈ S, #(φ u) : ℕ) : ℝ) = (#(S.biUnion φ) : ℝ)).le.trans
      (Nat.cast_le.mpr (card_le_card hsub))))

private lemma whp_denseLargeComplement {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
      DenseLargeComplement (A n) (B n) n (processGraph (G n) σ (tauTwo (G n) σ))}) := by
  let mMinus : ℕ → ℕ := fun n ↦ Nat.floor ((log n / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let pMinus : ℕ → unitInterval := fun n ↦ ⟨min ((mMinus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
    Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  obtain ⟨hG_pos, hmMinus_le, _⟩ :=
    eventually_edgeBounds_and_window_thresholds G A B hε0 hbal hdirac
  have hrat := eventually_window_ratios G A B hε0 hbal hdirac
  have hp_eq : ∀ᶠ n in atTop, (pMinus n : ℝ) = (mMinus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmMinus_le] with n hpos hmle
    exact min_eq_left ((div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr hmle))
  refine whp_processGraph_tauTwo_of_monotone G pMinus mMinus
    (fun n ↦ DenseLargeComplement (A n) (B n) n)
    (fun n _ _ h12 h1 S hSA hS1 hS2 T hTB hT ↦ (h1 S hSA hS1 hS2 T hTB hT).trans
      (Nat.cast_le.mpr (card_le_card fun _ he ↦ mem_edgeBetween_iff.mpr
        ⟨edgeSet_mono h12 (mem_edgeBetween_iff.mp he).1, (mem_edgeBetween_iff.mp he).2⟩)))
    hG_pos hmMinus_le hp_eq
    (whp_mono (Eventually.of_forall fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n))
      (hitting_time_window_nat G A B hε0 hbal hdirac) (Eventually.of_forall fun _ _ h ↦ h.1)) ?_
  refine whp_of_compl_le_tendsto_zero
    (Eventually.of_forall fun n ↦ isProbabilityMeasure_subgraphBinomial (G n) (pMinus n))
    (fun _ ↦ (Set.toFinite _).measurableSet) (b := fun n : ℕ ↦ exp (-(n : ℝ)))
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) ?_
  filter_upwards [hbal, hdirac, hrat, hp_eq, eventually_ge_atTop 2,
    eventually_le_sqrt_log_natCast ((log 4 + 1) / (1 / 240))]
    with n hbn hdn ⟨hp_lb', _⟩ hpeq hn2 hsqrt_big
  have _ := isProbabilityMeasure_subgraphBinomial (G n) (pMinus n)
  have hp_lb : (3 / 4) * (log n / (n : ℝ)) ≤ (pMinus n : ℝ) := hp_lb'.trans_eq hpeq.symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < log n := log_pos (by exact_mod_cast hn2)
  have hsqrt_pos : 0 < sqrt (log n) := sqrt_pos.mpr hlog_pos; classical
  obtain ⟨Pairs, hPairs⟩ : ∃ Pairs : Finset (Finset (V n) × Finset (V n)),
      (((A n).powerset ×ˢ (B n).powerset).filter fun P ↦ (n : ℝ) / sqrt (log n) < (#P.1 : ℝ) ∧
        (#P.1 : ℝ) ≤ (1 / 10) * (n : ℝ) ∧ #P.2 = 4 * #P.1) = Pairs := ⟨_, rfl⟩
  have hcov : {H : SimpleGraph (V n) | DenseLargeComplement (A n) (B n) n H}ᶜ ⊆
      ⋃ P ∈ Pairs, {H | (#(edgeFin H ∩ edgeBetween (G n) P.1 (B n \ P.2)) : ℝ) <
        (n : ℝ) * sqrt (log n) / 20} := fun H hbad ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, DenseLargeComplement] at hbad; push Not at hbad
    obtain ⟨S, hSA, hS1, hS2, T, hTB, hT, hlt⟩ := hbad
    exact Set.mem_iUnion₂.mpr ⟨(S, T), hPairs ▸ mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powerset.mpr hSA, mem_powerset.mpr hTB⟩, hS1, hS2, hT⟩,
      (Nat.cast_le.mpr (card_le_card fun _ he ↦ mem_edgeBetween_iff.mpr
        ⟨mem_edgeFin_iff.mp (mem_inter.mp he).1,
          (mem_edgeBetween_iff.mp (mem_inter.mp he).2).2⟩)).trans_lt hlt⟩
  refine (measureReal_mono hcov (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (g := fun _ ↦
      exp (-(1 / 240) * (n : ℝ) * sqrt (log n))) fun P hP ↦ ?_).trans ?_))
  · obtain ⟨hprod, hS1, hS2, hT⟩ := mem_filter.mp (hPairs.symm ▸ hP)
    obtain ⟨F, hF⟩ : ∃ F : Finset (Sym2 (V n)), edgeBetween (G n) P.1 (B n \ P.2) = F := ⟨_, rfl⟩
    rw [hF]; have hFG : F ⊆ edgeFin (G n) := by rw [← hF, edgeBetween_def]; exact filter_subset _ _
    have hF_lb : (n : ℝ) ^ 2 / (10 * sqrt (log n)) ≤ (#F : ℝ) := by
      rw [← hF]
      have h1 := edgeBetween_card_lb_of_dirac hbn hdn hε0
        (mem_powerset.mp (mem_product.mp hprod).1) hS2 hT
      have h2 := mul_le_mul_of_nonneg_right hS1.le (show (0 : ℝ) ≤ (1 / 10) * (n : ℝ) by positivity)
      have heq : ((n : ℝ) / sqrt (log n)) * ((1 / 10) * (n : ℝ)) =
          (n : ℝ) ^ 2 / (10 * sqrt (log n)) := by ring
      linarith only [h1, h2, heq]
    let μF : ℝ := (#F : ℝ) * (pMinus n : ℝ)
    have hμ_lb : (3 / 40) * (n : ℝ) * sqrt (log n) ≤ μF := by
      have hmul := mul_le_mul hF_lb hp_lb (by positivity) (by positivity)
      have hsim : ((n : ℝ) ^ 2 / (10 * sqrt (log n))) * ((3 / 4) * (log n / (n : ℝ))) =
          (3 / 40) * (n : ℝ) * sqrt (log n) := by
        field_simp [hn_pos.ne', hsqrt_pos.ne']; rw [sq_sqrt hlog_pos.le]; ring
      exact hsim ▸ hmul
    let t : ℕ := Nat.floor ((1 - 1 / 3) * μF)
    have hsub_t : {H : SimpleGraph (V n) | (#(edgeFin H ∩ F) : ℝ) < (n : ℝ) * sqrt (log n) / 20} ⊆
        {H | #(edgeFin H ∩ F) ≤ t} := fun H hH ↦
      Nat.le_floor (by linarith only [Set.mem_ofPred_eq.mp hH, hμ_lb])
    refine (measureReal_mono hsub_t (measure_ne_top _ _)).trans ?_
    rw [subgraphBinomial_real_card_inter_le (G n) (pMinus n) hFG t,
      show (Set.Iic t : Set ℕ) = {k : ℕ | (k : ℝ) ≤ (1 - 1 / 3) * μF} from
        Set.ext fun _ ↦ Nat.le_floor_iff (by positivity)]
    exact (binomial_chernoff_lower #F (pMinus n) (by norm_num)).trans
      (exp_le_exp.mpr (by linarith only [hμ_lb]))
  · rw [sum_const, nsmul_eq_mul, ← hPairs]
    exact (mul_le_mul_of_nonneg_right (card_filter_powerset_prod_le hbn.2.2.1 hbn.2.2.2 _)
      (by positivity)).trans (four_pow_mul_exp_le (by norm_num) hsqrt_big)

private lemma cond_bad_large_sets_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {A B : Finset V} {ξ : ℝ} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G) (hξ : 0 < ξ) (hn2 : 2 ≤ n)
    (hmax : (maxDeg H : ℝ) ≤ 20 * log n) (hdense : DenseLargeComplement A B n H) :
    (starConditionalMeasure H ξ n).real
      {c : V → Finset (Sym2 V) | c ∈ validStarChoices H ξ n ∧
        ∃ S ⊆ A \ smallVertices H ξ n, (n : ℝ) / sqrt (log n) < (#S : ℝ) ∧
          (#S : ℝ) ≤ (1 / 10) * (n : ℝ) ∧ #(extNeighbors (sampledStarGraph c) S) < 4 * #S} ≤
      (4 : ℝ) ^ n * exp (-(ξ / 400) * (n : ℝ) * sqrt (log n)) := by
  classical
  have hξn : 0 ≤ ξ * log n := mul_nonneg hξ.le (log_pos (by exact_mod_cast hn2)).le
  have _ := isProbabilityMeasure_starConditionalMeasure H hξn
  have hdisjAB : Disjoint A B := disjoint_coe.mp hbal.1.disjoint
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, starDegreeTarget ξ n = k := ⟨_, rfl⟩
  have hk_gt : ξ * log n < (k : ℝ) := by
    rw [← hk_def, starDegreeTarget_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  obtain ⟨Pairs, hPairs⟩ : ∃ Pairs : Finset (Finset V × Finset V),
      ((A.powerset ×ˢ B.powerset).filter fun P ↦ P.1 ⊆ A \ smallVertices H ξ n ∧
        (n : ℝ) / sqrt (log n) < (#P.1 : ℝ) ∧ (#P.1 : ℝ) ≤ (1 / 10) * (n : ℝ) ∧
        #P.2 = 4 * #P.1) = Pairs := ⟨_, rfl⟩
  let Fv : Finset V → Finset V → V → Finset (Sym2 V) := fun S T v ↦
    (incEdges H v).filter fun e ↦ e ∈ edgeBetween H S (B \ T)
  let g : Finset V → Finset V → V → Finset (Finset (Sym2 V)) := fun S T v ↦
    if v ∈ S then (incEdges H v \ Fv S T v).powersetCard k else vertexStarChoices H ξ n v
  have hcov : {c : V → Finset (Sym2 V) | c ∈ validStarChoices H ξ n ∧
      ∃ S ⊆ A \ smallVertices H ξ n, (n : ℝ) / sqrt (log n) < (#S : ℝ) ∧
        (#S : ℝ) ≤ (1 / 10) * (n : ℝ) ∧ #(extNeighbors (sampledStarGraph c) S) < 4 * #S} ⊆
      ⋃ P ∈ Pairs, {c | ∀ v, c v ∈ g P.1 P.2 v} := by
    rintro c ⟨hc, S, hS, hS1, hS2, hlt⟩
    have hSA : S ⊆ A := fun _ hx ↦ (mem_sdiff.mp (hS hx)).1
    have h4Sn : 4 * #S ≤ #B := hbal.2.2.2 ▸
      Nat.cast_le.mp (show ((4 * #S : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith only [hS2])
    obtain ⟨T, hNT, hTB, hT⟩ := exists_superset_subset_card_eq
      (extNeighbors_subset_right hbal ((sampledStarGraph_le hc).trans hHG) hSA) hlt.le h4Sn
    refine Set.mem_iUnion₂.mpr ⟨(S, T), hPairs ▸ mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powerset.mpr hSA, mem_powerset.mpr hTB⟩, hS, hS1, hS2, hT⟩, fun v ↦ ?_⟩
    have hc_v : c v ∈ vertexStarChoices H ξ n v := (validStarChoices_def H ξ n ▸ hc) v
    dsimp only [g]; split_ifs with hvS
    · have hvSmall := (mem_sdiff.mp (hS hvS)).2
      rw [vertexStarChoices_def, ite_eq_right_iff.mpr (fun h ↦ (hvSmall h).elim), hk_def,
        mem_powersetCard] at hc_v
      refine mem_powersetCard.mpr ⟨fun e he ↦ mem_sdiff.mpr ⟨hc_v.1 he, fun heF ↦ ?_⟩, hc_v.2⟩
      obtain ⟨_, u, _, w, hwBT, hsym⟩ := mem_edgeBetween_iff.mp (mem_filter.mp heF).2
      have he_inc : e ∈ (edgeFin H).filter (fun e ↦ v ∈ e) := incEdges_def H v ▸ hc_v.1 he
      have hvw : v = u := (Sym2.mem_iff.mp (hsym ▸ (mem_filter.mp he_inc).2)).elim id fun hvw' ↦
        (Finset.disjoint_left.mp hdisjAB (hSA hvS) (hvw' ▸ (mem_sdiff.mp hwBT).1)).elim
      subst hvw
      have he_G₁ : e ∈ (edgeFin (sampledStarGraph c)).filter (fun e ↦ v ∈ e) :=
        incEdges_def (sampledStarGraph c) v ▸ mem_sampledStarGraph_incEdges_of_mem hc he
      rw [mem_filter, hsym] at he_G₁
      exact (mem_sdiff.mp hwBT).2 (hNT (mem_extNeighbors_iff.mpr ⟨fun hwS ↦
        Finset.disjoint_left.mp hdisjAB (hSA hwS) (mem_sdiff.mp hwBT).1, v, hvS,
        mem_edgeFin_iff.mp he_G₁.1⟩))
    · exact hc_v
  refine (measureReal_mono hcov (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (g := fun _ ↦
      exp (-(ξ / 400) * (n : ℝ) * sqrt (log n))) fun P hP ↦ ?_).trans ?_))
  · obtain ⟨hprod, hS, hS1, hS2, hT⟩ := mem_filter.mp (hPairs.symm ▸ hP)
    have hSA := mem_powerset.mp (mem_product.mp hprod).1
    have hTB := mem_powerset.mp (mem_product.mp hprod).2
    have hg_sub : ∀ v, g P.1 P.2 v ⊆ vertexStarChoices H ξ n v := fun v ↦ by
      dsimp only [g]; split_ifs with hvS
      · rw [vertexStarChoices_def,
          ite_eq_right_iff.mpr (fun h ↦ ((mem_sdiff.mp (hS hvS)).2 h).elim), hk_def]
        exact fun _ hs ↦ mem_powersetCard.mpr
          ⟨(mem_powersetCard.mp hs).1.trans sdiff_subset, (mem_powersetCard.mp hs).2⟩
      · exact Finset.Subset.refl _
    rw [starConditionalMeasure_real_pi_eq H (g P.1 P.2) hg_sub,
      ← prod_subset (subset_univ P.1) fun v _ hv ↦ by
        dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
        exact div_self (Nat.cast_ne_zero.mpr
          (card_ne_zero.mpr (vertexStarChoices_nonempty H hξn v)))]
    refine (prod_le_prod₀ (g := fun v ↦ exp (-(ξ / 20) * (#(Fv P.1 P.2 v) : ℝ)))
      (fun _ _ ↦ by positivity) fun v hv ↦ ?_).trans ?_
    · have hvSmall := (mem_sdiff.mp (hS hv)).2; dsimp only [g]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hv).elim), vertexStarChoices_def,
        ite_eq_right_iff.mpr (fun h ↦ (hvSmall h).elim), hk_def, card_powersetCard,
        card_powersetCard, card_sdiff_of_subset (filter_subset _ _), card_incEdges]
      obtain ⟨dv, hdv_def⟩ : ∃ dv : ℕ, deg H v = dv := ⟨_, rfl⟩
      obtain ⟨qv, hqv_def⟩ : ∃ qv : ℕ, #(Fv P.1 P.2 v) = qv := ⟨_, rfl⟩
      rw [hdv_def, hqv_def]
      have hk1 : 1 ≤ k := by rw [← hk_def, starDegreeTarget_def]; omega
      have hdv_ge : k ≤ dv := hk_def ▸ hdv_def ▸ starDegreeTarget_le_deg_of_not_small hξn hvSmall
      have hdv1 : 1 ≤ dv := hk1.trans hdv_ge
      have hstep1 : (((dv - qv).choose k : ℝ) / (dv.choose k : ℝ)) ≤
          exp (-(qv : ℝ) * (k : ℝ) / (dv : ℝ)) := by
        by_cases hqk : qv + k ≤ dv
        · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hdv_ge))).mpr
            ((choose_sub_left_le_choose_mul_exp hdv1 hqk).trans_eq (mul_comm _ _))
        · rw [Nat.choose_eq_zero_of_lt (by omega : dv - qv < k), Nat.cast_zero, zero_div]
          exact exp_nonneg _
      refine hstep1.trans (exp_le_exp.mpr ?_)
      have hdv_ub : (dv : ℝ) ≤ 20 * log n := (Nat.cast_le.mpr (by
        rw [← hdv_def, deg_eq_degree, maxDeg_eq_maxDegree]; exact H.degree_le_maxDegree v)).trans
        hmax
      have hkd : ξ / 20 ≤ (k : ℝ) / (dv : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hdv1)]
        have := mul_le_mul_of_nonneg_left hdv_ub hξ.le; linarith only [this, hk_gt]
      have hmul := mul_le_mul_of_nonneg_right hkd (Nat.cast_nonneg qv)
      have heq : -(qv : ℝ) * (k : ℝ) / (dv : ℝ) = -((k : ℝ) / (dv : ℝ) * (qv : ℝ)) := by ring
      linarith only [hmul, heq]
    · rw [← exp_sum, ← mul_sum, ← Nat.cast_sum]; apply exp_le_exp.mpr
      have hdisj_Fv : (P.1 : Set V).PairwiseDisjoint (Fv P.1 P.2) := fun v₁ hv₁ v₂ hv₂ hne ↦
        (incEdges_disjoint_of_subset_left hbal hHG (hSA hv₁) (hSA hv₂) hne).mono
          (filter_subset _ _) (filter_subset _ _)
      have hbi : P.1.biUnion (Fv P.1 P.2) = edgeBetween H P.1 (B \ P.2) := Finset.ext fun e ↦ by
        simp only [mem_biUnion, Fv, mem_filter, incEdges_def]
        refine ⟨fun ⟨_, _, _, heb⟩ ↦ heb, fun heb ↦ ?_⟩
        obtain ⟨heH, u, huS, w, _, rfl⟩ := mem_edgeBetween_iff.mp heb
        exact ⟨u, huS, ⟨mem_edgeFin_iff.mpr heH, Sym2.mem_mk_left u w⟩, heb⟩
      rw [← card_biUnion hdisj_Fv, hbi]
      have hmul := mul_le_mul_of_nonneg_left (hdense P.1 hSA hS1 hS2 P.2 hTB hT)
        (show (0 : ℝ) ≤ ξ / 20 by positivity)
      linarith only [hmul]
  · rw [sum_const, nsmul_eq_mul, ← hPairs]
    exact mul_le_mul_of_nonneg_right (card_filter_powerset_prod_le hbal.2.2.1 hbal.2.2.2 _)
      (by positivity)

/-! ### 5. Main Theorems: Claim 3.6 and Marginal Existence -/

private lemma exists_large_bad_of_not_four_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {A B : Finset V} {ξ : ℝ} {n : ℕ} {c : V → Finset (Sym2 V)}
    (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G) (hlog16 : 16 ≤ log n)
    (hc : c ∈ validStarChoices H ξ n) (h2 : NoDenseSmallPair G A B ξ n H)
    (hnot : ¬ ∀ S ⊆ A \ smallVertices H ξ n, (#S : ℝ) ≤ (1 / 10) * (n : ℝ) →
      4 * #S ≤ #(extNeighbors (sampledStarGraph c) S)) :
    ∃ S ⊆ A \ smallVertices H ξ n, (n : ℝ) / sqrt (log n) < (#S : ℝ) ∧
      (#S : ℝ) ≤ (1 / 10) * (n : ℝ) ∧ #(extNeighbors (sampledStarGraph c) S) < 4 * #S := by
  push Not at hnot; obtain ⟨S, hS, hSub, hlt⟩ := hnot
  refine ⟨S, hS, ?_, hSub, hlt⟩; by_contra hle; push Not at hle
  by_cases hlog : (#S : ℝ) ≤ ξ * log n / 4
  · exact not_le_of_gt hlt (four_mul_card_le_extNeighbors_of_small_card hbal hHG hc hS hlog)
  · exact not_le_of_gt hlt (four_mul_card_le_extNeighbors_of_medium_card hbal hHG hlog16 hc h2 hS
      (lt_of_not_ge hlog) hle)

/-- **Claim 3.6**: For any balanced bipartite graph sequence `G n` on
`2n` vertices with `δ(G n) ≥ (1/2 + ε) n` (`0 < ε`), there exists `ξ₀ > 0` such that for all
`ξ ∈ (0, ξ₀)`, under `starJointMeasure (G n) ξ n`, with high probability `ω.2` is valid and
`sampledStarGraph ω.2` is a `4`-expander outside `SMALL(G_τ)` on subsets of size `≤ n / 10`. -/
theorem sampled_star_four_expander {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ∃ ξ₀ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₀,
      Whp (fun n ↦ starJointMeasure (G n) ξ n)
        (fun n ↦ {ω : Equiv.Perm (edgeFin (G n)) × (V n → Finset (Sym2 (V n))) |
          let H := processGraph (G n) ω.1 (tauTwo (G n) ω.1)
          ω.2 ∈ validStarChoices H ξ n ∧
          IsFourExpanderOutsideSmall H (sampledStarGraph ω.2) (A n) (B n) (1 / 10) ξ n}) := by
  classical
  obtain ⟨ξ₀, hξ₀_pos, hsmall⟩ := small_property G A B hε0 hbal hdirac
  refine ⟨ξ₀, hξ₀_pos, fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ξ := hξ.1; have hbal_symm := hbal.mono fun _ h ↦ h.symm
  have hpe : ∀ᶠ n in atTop, IsProbabilityMeasure (edgeOrderMeasure (G n)) :=
    Eventually.of_forall fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
  have hgood := whp_and hpe (fun _ ↦ (Set.toFinite _).measurableSet)
    (whp_and hpe (fun _ ↦ (Set.toFinite _).measurableSet)
      (whp_and hpe (fun _ ↦ (Set.toFinite _).measurableSet)
        (whp_and hpe (fun _ ↦ (Set.toFinite _).measurableSet) (hsmall ξ hξ)
          (whp_noDenseSmallPair G A B hε0 hξ_pos hbal hdirac))
        (whp_noDenseSmallPair G B A hε0 hξ_pos hbal_symm hdirac))
      (whp_denseLargeComplement G A B hε0 hbal hdirac))
    (whp_denseLargeComplement G B A hε0 hbal_symm hdirac)
  let GoodSigma : ∀ n, Set (Equiv.Perm (edgeFin (G n))) := fun n ↦
    {σ | let H := processGraph (G n) σ (tauTwo (G n) σ)
      (((HasSmallProperties H n ε ξ ∧ NoDenseSmallPair (G n) (A n) (B n) ξ n H) ∧
        NoDenseSmallPair (G n) (B n) (A n) ξ n H) ∧ DenseLargeComplement (A n) (B n) n H) ∧
        DenseLargeComplement (B n) (A n) n H}
  have hgood0 : Tendsto (fun n ↦ (edgeOrderMeasure (G n)).real (GoodSigma n)ᶜ) atTop (nhds 0) := by
    rw [whp_def] at hgood
    refine (show Tendsto (fun n ↦ (1 : ℝ) - (edgeOrderMeasure (G n)).real (GoodSigma n)) atTop
      (nhds 0) by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hgood).congr fun n ↦ ?_
    have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
    have hc := measureReal_add_measureReal_compl (μ := edgeOrderMeasure (G n)) (s := GoodSigma n)
      (Set.toFinite _).measurableSet
    rw [probReal_univ] at hc; linarith only [hc]
  have hpj : ∀ᶠ n in atTop, IsProbabilityMeasure (starJointMeasure (G n) ξ n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact isProbabilityMeasure_starJointMeasure (G n)
      (mul_nonneg hξ_pos.le (log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
  refine whp_of_compl_le_tendsto_zero hpj (fun _ ↦ (Set.toFinite _).measurableSet)
    (b := fun n ↦ (edgeOrderMeasure (G n)).real (GoodSigma n)ᶜ + 2 * exp (-(n : ℝ)))
    (by
      have hexp0 : Tendsto (fun n : ℕ ↦ 2 * exp (-(n : ℝ))) atTop (nhds 0) := by
        simpa using (tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul 2
      simpa using hgood0.add hexp0) ?_
  filter_upwards [hbal, eventually_ge_atTop 2, eventually_le_log_natCast 16,
    eventually_le_sqrt_log_natCast ((log 4 + 1) / (ξ / 400))] with n hbn hn2 hlog16 hsqrt_big
  have hξn : 0 ≤ ξ * log n :=
    mul_nonneg hξ_pos.le (log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  refine starJointMeasure_real_le_edgeOrderMeasure_add (G n) hξn (by positivity) (GoodSigma n) _
    fun σ ⟨⟨⟨⟨hsm, h2A⟩, h2B⟩, h3A⟩, h3B⟩ ↦ ?_
  let H := processGraph (G n) σ (tauTwo (G n) σ)
  have _ := isProbabilityMeasure_starConditionalMeasure H hξn
  have hHG := processGraph_le (G n) σ (tauTwo (G n) σ)
  have hnv0 : (starConditionalMeasure H ξ n).real (validStarChoices H ξ n)ᶜ = 0 := by
    have hself : (starConditionalMeasure H ξ n).real (validStarChoices H ξ n) = 1 := by
      rw [starConditionalMeasure_def, measureReal_def,
        uniformOn_self (Set.toFinite _) (validStarChoices_nonempty H hξn), ENNReal.toReal_one]
    have hc := measureReal_add_measureReal_compl (μ := starConditionalMeasure H ξ n)
      (s := validStarChoices H ξ n) (Set.toFinite _).measurableSet
    rw [hself, probReal_univ] at hc; linarith only [hc]
  let Bad3 := fun X : Finset (V n) ↦ {c : V n → Finset (Sym2 (V n)) |
    c ∈ validStarChoices H ξ n ∧ ∃ S ⊆ X \ smallVertices H ξ n,
      (n : ℝ) / sqrt (log n) < (#S : ℝ) ∧ (#S : ℝ) ≤ (1 / 10) * (n : ℝ) ∧
      #(extNeighbors (sampledStarGraph c) S) < 4 * #S}
  have hsub : {c | (σ, c) ∈ {ω : Equiv.Perm (edgeFin (G n)) × (V n → Finset (Sym2 (V n))) |
      let H' := processGraph (G n) ω.1 (tauTwo (G n) ω.1)
      ω.2 ∈ validStarChoices H' ξ n ∧
      IsFourExpanderOutsideSmall H' (sampledStarGraph ω.2) (A n) (B n) (1 / 10) ξ n}ᶜ} ⊆
      (validStarChoices H ξ n)ᶜ ∪ (Bad3 (A n) ∪ Bad3 (B n)) :=
    fun c hc_bad ↦ if hc_v : c ∈ validStarChoices H ξ n then Set.mem_union_right _ <| by
      have hne : ¬ IsFourExpanderOutsideSmall H (sampledStarGraph c) (A n) (B n) (1 / 10) ξ n :=
        fun he ↦ hc_bad ⟨hc_v, he⟩
      rw [isFourExpanderOutsideSmall_def, not_and_or] at hne
      exact hne.elim
        (fun hA ↦ Set.mem_union_left _
          ⟨hc_v, exists_large_bad_of_not_four_mul hbn hHG hlog16 hc_v h2A hA⟩)
        (fun hB ↦ Set.mem_union_right _
          ⟨hc_v, exists_large_bad_of_not_four_mul hbn.symm hHG hlog16 hc_v h2B hB⟩)
    else Set.mem_union_left _ hc_v
  have hbA := (cond_bad_large_sets_le hbn hHG hξ_pos hn2 hsm.1 h3A).trans
    (four_pow_mul_exp_le (by positivity) hsqrt_big)
  have hbB := (cond_bad_large_sets_le hbn.symm hHG hξ_pos hn2 hsm.1 h3B).trans
    (four_pow_mul_exp_le (by positivity) hsqrt_big)
  have hu1 := (measureReal_mono (μ := starConditionalMeasure H ξ n) hsub
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hu2 := measureReal_union_le (μ := starConditionalMeasure H ξ n) (Bad3 (A n)) (Bad3 (B n))
  rw [hnv0, zero_add] at hu1; linarith only [hu1, hu2, hbA, hbB]

/-- First-marginal projection of Claim 3.6 (`sampled_star_four_expander`): with high probability
under `edgeOrderMeasure (G n)`, `G_{τ_2}` contains a spanning subgraph `G₁` with positive degree
outside `SMALL(G_{τ_2})`, at most `2 ξ n log n + 2 n` edges, and `4`-expansion outside
`SMALL(G_{τ_2})` at scale `n / 10`. -/
theorem exists_sampled_four_expander {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ∃ ξ₀ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₀,
      Whp (fun n ↦ edgeOrderMeasure (G n))
        (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
          let H := processGraph (G n) σ (tauTwo (G n) σ)
          ∃ G₁ : SimpleGraph (V n), G₁ ≤ H ∧
            (∀ v ∉ smallVertices H ξ n, 1 ≤ deg G₁ v) ∧
            (edgeCount G₁ : ℝ) ≤ 2 * ξ * (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) ∧
            IsFourExpanderOutsideSmall H G₁ (A n) (B n) (1 / 10) ξ n}) := by
  obtain ⟨ξ₀, hξ₀_pos, hexp⟩ := sampled_star_four_expander G A B hε0 hbal hdirac
  refine ⟨ξ₀, hξ₀_pos, fun ξ hξ ↦ ?_⟩
  have hjoint := hexp ξ hξ; rw [whp_def] at hjoint ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hjoint tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hbal, eventually_ge_atTop 2] with n hbn hn2
  have hξn : 0 ≤ ξ * log n :=
    mul_nonneg hξ.1.le (log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  refine starJointMeasure_real_le_edgeOrderMeasure (G n) hξn _ _ fun σ c ⟨hc, hfour⟩ ↦
    ⟨sampledStarGraph c, sampledStarGraph_le hc, fun v hv ↦
      (by rw [starDegreeTarget_def]; omega : 1 ≤ starDegreeTarget ξ n).trans
        (starDegreeTarget_le_deg_sampledStarGraph hc hv), ?_, hfour⟩
  have hec_r : (edgeCount (sampledStarGraph c) : ℝ) ≤ (2 * (n : ℝ)) * (starDegreeTarget ξ n : ℝ) :=
    (Nat.cast_le.mpr (hbn.card_eq ▸ edgeCount_sampledStarGraph_le hc)).trans_eq (by push_cast; ring)
  have hfl : (starDegreeTarget ξ n : ℝ) ≤ ξ * log n + 1 := by
    rw [starDegreeTarget_def, Nat.cast_add, Nat.cast_one]; linarith only [Nat.floor_le hξn]
  have hmul := mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
  have hexp_eq : (2 * (n : ℝ)) * (ξ * log n + 1) = 2 * ξ * (n : ℝ) * log n + 2 * (n : ℝ) := by ring
  linarith only [hec_r, hmul, hexp_eq]

end Papers.arxiv_2606_11992
