module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Apollonio, Veronica Tora, Davide
   Vergni, "The Critical Patch Size Problem in Random Graphs", arXiv:2604.00624,
   https://arxiv.org/abs/2604.00624. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Papers.arxiv_2604_00624.DirichletBounds

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Concentration of Boundary Degrees in `G(n, p)` (Lemma 2)

This module formalizes Lemma 2 of Apollonio, Tora, and Vergni
(`arXiv:2604.00624`):

1. **Exact binomial laws for boundary edge counts and sink degrees**: under `G(Fin n, p)` with
   `s ≤ n`, `boundaryEdgeCount G (standardSinks n s)` has law `Bin(s * (n - s), p)` and each
   non-sink vertex's `sinkDegree G (standardSinks n s) u` has law `Bin(s, p)`.
2. **Finite-`n` symmetric Chernoff concentration**: exponential tail bounds for
   `|avgSinkDegree - s * p|` and `|minSinkDegree - s * p|` under `G(Fin n, p)`.
3. **Lemma 2 (`tendsto_ae_avgSinkDegree_div`, `tendsto_ae_minSinkDegree_div`)**: almost-sure
   convergence `\vartheta_n^{(s_n)} / (s_n p_n) → 1` under regime `(a)` (`\log n ≪ (n - s_n) p_n`)
   or regime `(b)` (`\lim_n s_n / n < 1` and `\log n ≪ s_n p_n`), and
   `\zeta_n^{(s_n)} / (s_n p_n) → 1` a.s. under regime `(b)`, on any probability space supporting
   a sequence of `G(n, p_n)` habitats.
-/

namespace Papers.arxiv_2604_00624

public section

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-- Totalized minimum sink degree returning `0` when all vertices are sinks. -/
noncomputable def minSinkDegreeOrZero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact if h : Nonempty (NonSink V S) then @minSinkDegree V _ G S h else 0

@[simp]
theorem minSinkDegreeOrZero_of_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [h : Nonempty (NonSink V S)] :
    minSinkDegreeOrZero G S = minSinkDegree G S := by
  classical
  simp [minSinkDegreeOrZero, h]

/-! ### 1. Exact binomial laws for boundary edge counts and sink degrees -/

section BinomialLaws

private def boundaryEdgeSet (n s : ℕ) : Set (Sym2 (Fin n)) :=
  Set.range fun p : standardSinks n s × NonSink (Fin n) (standardSinks n s) ↦ s(p.1.1, p.2.1)

private lemma boundaryEdgeSet_subset_compl_diagSet (n s : ℕ) :
    boundaryEdgeSet n s ⊆ Sym2.diagSetᶜ := by
  rintro _ ⟨⟨i, u⟩, rfl⟩
  simp only [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
  exact fun h ↦ u.2 (h ▸ i.2)

private lemma boundaryEdgeSet_injective (n s : ℕ) :
    Function.Injective
      (fun p : standardSinks n s × NonSink (Fin n) (standardSinks n s) ↦ s(p.1.1, p.2.1)) := by
  rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ h
  rcases Sym2.eq_iff.mp h with ⟨hi, hu⟩ | ⟨hiu, _⟩
  · exact Prod.ext (Subtype.ext hi) (Subtype.ext hu)
  · exact absurd (hiu ▸ i₁.2) u₂.2

private lemma boundaryEdgeSet_ncard {n s : ℕ} (hs : s ≤ n) :
    (boundaryEdgeSet n s).ncard = s * (n - s) := by
  rw [boundaryEdgeSet, Set.ncard_range_of_injective (boundaryEdgeSet_injective n s),
    Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, card_nonSink, Fintype.card_fin, card_standardSinks hs]

private lemma boundaryEdgeCount_fromEdgeSet {n s : ℕ} (T : Set (Sym2 (Fin n))) :
    boundaryEdgeCount (fromEdgeSet T) (standardSinks n s) = (T ∩ boundaryEdgeSet n s).ncard := by
  let _ : DecidablePred
      (fun p : standardSinks n s × NonSink (Fin n) (standardSinks n s) ↦ s(p.1.1, p.2.1) ∈ T) :=
    Classical.decPred _
  let _ : DecidableRel (fromEdgeSet T).Adj := Classical.decRel _
  rw [boundaryEdgeCount_def]
  have hsum : ∑ u : NonSink (Fin n) (standardSinks n s),
      sinkDegree (fromEdgeSet T) (standardSinks n s) u =
      #(Finset.univ.filter fun p : standardSinks n s × NonSink (Fin n) (standardSinks n s) ↦
        s(p.1.1, p.2.1) ∈ T) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sinkDegree_eq_card_filter, Finset.card_filter]
    have hsub_sum : ∑ i ∈ standardSinks n s,
        (if (fromEdgeSet T).Adj u.1 i then 1 else 0) =
        ∑ i : standardSinks n s, (if (fromEdgeSet T).Adj u.1 i.1 then 1 else 0) :=
      (Finset.sum_coe_sort (standardSinks n s)
        (fun i ↦ if (fromEdgeSet T).Adj u.1 i then 1 else 0)).symm
    rw [hsub_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : u.1 ≠ i.1 := fun h ↦ u.2 (h ▸ i.2)
    have hiff : (fromEdgeSet T).Adj u.1 i.1 ↔ s(i.1, u.1) ∈ T := by
      rw [fromEdgeSet_adj, Sym2.eq_swap]
      exact and_iff_left hne
    let _ : Decidable (s(i.1, u.1) ∈ T) := Classical.dec _
    by_cases hmem : s(i.1, u.1) ∈ T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hmem) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hmem,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
  have hfin_int : (T ∩ boundaryEdgeSet n s).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin_int]
  convert hsum.trans (Finset.card_bij (fun p _ ↦ s(p.1.1, p.2.1)) ?_ ?_ ?_)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (Set.Finite.mem_toFinset hfin_int).mpr ⟨hp, ⟨p, rfl⟩⟩
  · intro p₁ _ p₂ _ h
    exact boundaryEdgeSet_injective n s h
  · intro e he
    rcases (Set.Finite.mem_toFinset hfin_int).mp he with ⟨heT, ⟨p, rfl⟩⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, heT⟩, rfl⟩

/-- Under `G(Fin n, p)` with `s ≤ n`, the number of sink–non-sink boundary edges
`boundaryEdgeCount G (standardSinks n s)` follows `Bin(s * (n - s), p)`. -/
theorem hasLaw_boundaryEdgeCount_binomialRandom {n s : ℕ} (hs : s ≤ n) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ boundaryEdgeCount G (standardSinks n s))
      Bin(s * (n - s), p) G(Fin n, p) := by
  have hmG : Measurable (fun G : SimpleGraph (Fin n) ↦
      boundaryEdgeCount G (standardSinks n s)) :=
    SimpleGraph.measurable_of_fintype_simpleGraph _
  refine ⟨hmG.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply hmG (MeasurableSet.singleton k), binomialRandom_eq_map,
    Measure.map_apply measurable_fromEdgeSet (hmG (MeasurableSet.singleton k)),
    setBernoulli_apply_eq_apply_subsets]
  have hsub_eq : {t ∈ fromEdgeSet ⁻¹' ((fun G ↦ boundaryEdgeCount G (standardSinks n s)) ⁻¹' {k}) |
      t ⊆ Sym2.diagSetᶜ} =
      {t ∈ (fun T : Set (Sym2 (Fin n)) ↦ (T ∩ boundaryEdgeSet n s).ncard) ⁻¹' {k} |
        t ⊆ Sym2.diagSetᶜ} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [← boundaryEdgeCount_fromEdgeSet T], h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rwa [boundaryEdgeCount_fromEdgeSet T], h2⟩⟩
  have hmT : Measurable (fun T : Set (Sym2 (Fin n)) ↦ (T ∩ boundaryEdgeSet n s).ncard) :=
    Measurable.of_discrete
  rw [hsub_eq, ← setBernoulli_apply_eq_apply_subsets,
    ← Measure.map_apply hmT (MeasurableSet.singleton k), ← boundaryEdgeSet_ncard hs]
  have hcomp : (fun T : Set (Sym2 (Fin n)) ↦ (T ∩ boundaryEdgeSet n s).ncard) =
      Set.ncard ∘ (fun T : Set (Sym2 (Fin n)) ↦ T ∩ boundaryEdgeSet n s) := rfl
  have hfin : (boundaryEdgeSet n s).Finite := Set.toFinite _
  rw [hcomp, ← Measure.map_map Measurable.of_discrete (measurable_inter_const _),
    map_inter_setBernoulli,
    Set.inter_eq_right.mpr (boundaryEdgeSet_subset_compl_diagSet n s),
    map_ncard_setBernoulli_singleton hfin p k,
    ← ENNReal.ofReal_toReal (measure_ne_top Bin((boundaryEdgeSet n s).ncard, p) {k})]
  change _ = ENNReal.ofReal (Bin((boundaryEdgeSet n s).ncard, p).real {k})
  rw [binomial_real_singleton]

private def vertexSinkEdgeSet (n s : ℕ) (u : NonSink (Fin n) (standardSinks n s)) :
    Set (Sym2 (Fin n)) :=
  Set.range fun i : standardSinks n s ↦ s(u.1, i.1)

private lemma vertexSinkEdgeSet_subset_compl_diagSet (n s : ℕ)
    (u : NonSink (Fin n) (standardSinks n s)) :
    vertexSinkEdgeSet n s u ⊆ Sym2.diagSetᶜ := by
  rintro _ ⟨i, rfl⟩
  simp only [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
  exact fun h ↦ u.2 (h ▸ i.2)

private lemma vertexSinkEdgeSet_injective (n s : ℕ) (u : NonSink (Fin n) (standardSinks n s)) :
    Function.Injective (fun i : standardSinks n s ↦ s(u.1, i.1)) := by
  intro i₁ i₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, hi⟩ | ⟨hui, _⟩
  · exact Subtype.ext hi
  · exact absurd (hui ▸ i₂.2) u.2

private lemma vertexSinkEdgeSet_ncard {n s : ℕ} (hs : s ≤ n)
    (u : NonSink (Fin n) (standardSinks n s)) :
    (vertexSinkEdgeSet n s u).ncard = s := by
  rw [vertexSinkEdgeSet, Set.ncard_range_of_injective (vertexSinkEdgeSet_injective n s u),
    Nat.card_eq_fintype_card, Fintype.card_coe, card_standardSinks hs]

private lemma sinkDegree_fromEdgeSet {n s : ℕ} (T : Set (Sym2 (Fin n)))
    (u : NonSink (Fin n) (standardSinks n s)) :
    sinkDegree (fromEdgeSet T) (standardSinks n s) u = (T ∩ vertexSinkEdgeSet n s u).ncard := by
  let _ : DecidableRel (fromEdgeSet T).Adj := Classical.decRel _
  rw [sinkDegree_eq_card_filter]
  have hfin_int : (T ∩ vertexSinkEdgeSet n s u).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin_int]
  refine Finset.card_bij (fun j _ ↦ s(u.1, j)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter] at hj
    have hne : u.1 ≠ j := fun h ↦ u.2 (h ▸ hj.1)
    rw [fromEdgeSet_adj] at hj
    exact (Set.Finite.mem_toFinset hfin_int).mpr ⟨hj.2.1, ⟨⟨j, hj.1⟩, rfl⟩⟩
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_filter] at hj₁ hj₂
    have hsub := vertexSinkEdgeSet_injective n s u (a₁ := ⟨j₁, hj₁.1⟩) (a₂ := ⟨j₂, hj₂.1⟩) h
    exact congrArg Subtype.val hsub
  · intro e he
    rcases (Set.Finite.mem_toFinset hfin_int).mp he with ⟨heT, ⟨i, rfl⟩⟩
    have hne : u.1 ≠ i.1 := fun h ↦ u.2 (h ▸ i.2)
    have hadj : (fromEdgeSet T).Adj u.1 i.1 := by
      rw [fromEdgeSet_adj]; exact ⟨heT, hne⟩
    exact ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hadj⟩, rfl⟩

/-- Under `G(Fin n, p)` with `s ≤ n`, for each non-sink vertex `u`, the sink degree
`sinkDegree G (standardSinks n s) u` follows `Bin(s, p)`. -/
theorem hasLaw_sinkDegree_binomialRandom {n s : ℕ} (hs : s ≤ n) (p : unitInterval)
    (u : NonSink (Fin n) (standardSinks n s)) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ sinkDegree G (standardSinks n s) u)
      Bin(s, p) G(Fin n, p) := by
  have hmG : Measurable (fun G : SimpleGraph (Fin n) ↦
      sinkDegree G (standardSinks n s) u) :=
    SimpleGraph.measurable_of_fintype_simpleGraph _
  refine ⟨hmG.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply hmG (MeasurableSet.singleton k), binomialRandom_eq_map,
    Measure.map_apply measurable_fromEdgeSet (hmG (MeasurableSet.singleton k)),
    setBernoulli_apply_eq_apply_subsets]
  have hsub_eq : {t ∈ fromEdgeSet ⁻¹' ((fun G ↦ sinkDegree G (standardSinks n s) u) ⁻¹' {k}) |
      t ⊆ Sym2.diagSetᶜ} =
      {t ∈ (fun T : Set (Sym2 (Fin n)) ↦ (T ∩ vertexSinkEdgeSet n s u).ncard) ⁻¹' {k} |
        t ⊆ Sym2.diagSetᶜ} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [← sinkDegree_fromEdgeSet T u], h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rwa [sinkDegree_fromEdgeSet T u], h2⟩⟩
  have hmT : Measurable (fun T : Set (Sym2 (Fin n)) ↦ (T ∩ vertexSinkEdgeSet n s u).ncard) :=
    Measurable.of_discrete
  rw [hsub_eq, ← setBernoulli_apply_eq_apply_subsets,
    ← Measure.map_apply hmT (MeasurableSet.singleton k)]
  conv_rhs => rw [← vertexSinkEdgeSet_ncard hs u]
  have hcomp : (fun T : Set (Sym2 (Fin n)) ↦ (T ∩ vertexSinkEdgeSet n s u).ncard) =
      Set.ncard ∘ (fun T : Set (Sym2 (Fin n)) ↦ T ∩ vertexSinkEdgeSet n s u) := rfl
  have hfin : (vertexSinkEdgeSet n s u).Finite := Set.toFinite _
  rw [hcomp, ← Measure.map_map Measurable.of_discrete (measurable_inter_const _),
    map_inter_setBernoulli,
    Set.inter_eq_right.mpr (vertexSinkEdgeSet_subset_compl_diagSet n s u),
    map_ncard_setBernoulli_singleton hfin p k,
    ← ENNReal.ofReal_toReal (measure_ne_top Bin((vertexSinkEdgeSet n s u).ncard, p) {k})]
  change _ = ENNReal.ofReal (Bin((vertexSinkEdgeSet n s u).ncard, p).real {k})
  rw [binomial_real_singleton]

end BinomialLaws

/-! ### 2. Finite-`n` symmetric Chernoff concentration for `\vartheta` and `\zeta` -/

section FiniteChernoff

private lemma measureReal_abs_sub_ge_le_two_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {N : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(N, p) P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε * ((N : ℝ) * (p : ℝ)) ≤ |(X ω : ℝ) - (N : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-(min ε 1) ^ 2 * ((N : ℝ) * (p : ℝ)) / 3) := by
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le1 : ε₀ ≤ 1 := min_le_right ε 1
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  have hμ_nn : 0 ≤ (N : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg N) p.2.1
  have hsub : {ω | ε * ((N : ℝ) * (p : ℝ)) ≤ |(X ω : ℝ) - (N : ℝ) * (p : ℝ)|} ⊆
      {ω | (1 + ε₀) * ((p : ℝ) * (N : ℝ)) ≤ (X ω : ℝ)} ∪
        {ω | (X ω : ℝ) ≤ (1 - ε₀) * ((p : ℝ) * (N : ℝ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have h1 : ε₀ * ((N : ℝ) * (p : ℝ)) ≤ |(X ω : ℝ) - (N : ℝ) * (p : ℝ)| :=
      (mul_le_mul_of_nonneg_right hε₀_le hμ_nn).trans hω
    rcases le_abs.mp h1 with hpos | hneg
    · left; linarith
    · right; linarith
  have hup := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hX hε₀_pos.le hε₀_le1
  have hlo := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hε₀_pos.le
  have hexp_le : Real.exp (-((p : ℝ) * (N : ℝ)) * ε₀ ^ 2 / 2) ≤
      Real.exp (-ε₀ ^ 2 * ((N : ℝ) * (p : ℝ)) / 3) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ ε₀ ^ 2 * ((N : ℝ) * (p : ℝ)) := mul_nonneg (sq_nonneg ε₀) hμ_nn
    linarith [show -((p : ℝ) * (N : ℝ)) * ε₀ ^ 2 / 2 =
      -(ε₀ ^ 2 * ((N : ℝ) * (p : ℝ))) / 2 by ring,
      show -ε₀ ^ 2 * ((N : ℝ) * (p : ℝ)) / 3 =
      -(ε₀ ^ 2 * ((N : ℝ) * (p : ℝ))) / 3 by ring]
  have hup' : Real.exp (-((p : ℝ) * (N : ℝ)) * ε₀ ^ 2 / 3) =
      Real.exp (-ε₀ ^ 2 * ((N : ℝ) * (p : ℝ)) / 3) := by
    congr 1; ring
  calc P.real {ω | ε * ((N : ℝ) * (p : ℝ)) ≤ |(X ω : ℝ) - (N : ℝ) * (p : ℝ)|}
      ≤ P.real ({ω | (1 + ε₀) * ((p : ℝ) * (N : ℝ)) ≤ (X ω : ℝ)} ∪
          {ω | (X ω : ℝ) ≤ (1 - ε₀) * ((p : ℝ) * (N : ℝ))}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | (1 + ε₀) * ((p : ℝ) * (N : ℝ)) ≤ (X ω : ℝ)} +
          P.real {ω | (X ω : ℝ) ≤ (1 - ε₀) * ((p : ℝ) * (N : ℝ))} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-((p : ℝ) * (N : ℝ)) * ε₀ ^ 2 / 3) +
          Real.exp (-((p : ℝ) * (N : ℝ)) * ε₀ ^ 2 / 2) := add_le_add hup hlo
    _ ≤ Real.exp (-ε₀ ^ 2 * ((N : ℝ) * (p : ℝ)) / 3) +
          Real.exp (-ε₀ ^ 2 * ((N : ℝ) * (p : ℝ)) / 3) := by linarith
    _ = 2 * Real.exp (-ε₀ ^ 2 * ((N : ℝ) * (p : ℝ)) / 3) := by ring

/-- Symmetric Chernoff concentration bound for the average sink degree `\vartheta_n^{(s)}(G)`
under `G(Fin n, p)` when `s < n` and `ε > 0`. -/
theorem binomialRandom_real_abs_avgSinkDegree_sub_ge_le {n s : ℕ} (hs : s < n)
    (p : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ε * ((s : ℝ) * (p : ℝ)) ≤ |avgSinkDegree G (standardSinks n s) - (s : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-(min ε 1) ^ 2 * (((n - s : ℕ) : ℝ) * ((s : ℝ) * (p : ℝ))) / 3) := by
  have hn_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs)
  have hcard_ns : ∀ inst : Fintype (NonSink (Fin n) (standardSinks n s)),
      @Fintype.card _ inst = n - s := fun _ ↦ by
    convert card_nonSink (standardSinks n s)
    · exact (Fintype.card_fin n).symm
    · exact (card_standardSinks hs.le).symm
  have hev : {G : SimpleGraph (Fin n) |
      ε * ((s : ℝ) * (p : ℝ)) ≤ |avgSinkDegree G (standardSinks n s) - (s : ℝ) * (p : ℝ)|} =
      {G : SimpleGraph (Fin n) |
        ε * (((s * (n - s) : ℕ) : ℝ) * (p : ℝ)) ≤
          |(boundaryEdgeCount G (standardSinks n s) : ℝ) -
            ((s * (n - s) : ℕ) : ℝ) * (p : ℝ)|} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    rw [avgSinkDegree_def, hcard_ns _]
    have h1 : |((boundaryEdgeCount G (standardSinks n s) : ℝ) / ((n - s : ℕ) : ℝ)) -
        (s : ℝ) * (p : ℝ)| =
        |(boundaryEdgeCount G (standardSinks n s) : ℝ) -
          ((s * (n - s) : ℕ) : ℝ) * (p : ℝ)| / ((n - s : ℕ) : ℝ) := by
      have hdiv_eq : ((boundaryEdgeCount G (standardSinks n s) : ℝ) / ((n - s : ℕ) : ℝ)) -
          (s : ℝ) * (p : ℝ) =
          ((boundaryEdgeCount G (standardSinks n s) : ℝ) -
            ((s * (n - s) : ℕ) : ℝ) * (p : ℝ)) / ((n - s : ℕ) : ℝ) := by
        push_cast
        field_simp [hn_pos.ne']
      rw [hdiv_eq, abs_div, abs_of_pos hn_pos]
    rw [h1, le_div_iff₀ hn_pos]
    constructor <;> intro h <;> linarith [show ε * ((s : ℝ) * (p : ℝ)) * ((n - s : ℕ) : ℝ) =
      ε * (((s * (n - s) : ℕ) : ℝ) * (p : ℝ)) by push_cast; ring]
  rw [hev]
  have h := measureReal_abs_sub_ge_le_two_exp (hasLaw_boundaryEdgeCount_binomialRandom hs.le p) hε
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have heq : -(min ε 1) ^ 2 * (((s * (n - s) : ℕ) : ℝ) * (p : ℝ)) / 3 =
      -(min ε 1) ^ 2 * (((n - s : ℕ) : ℝ) * ((s : ℝ) * (p : ℝ))) / 3 := by
    push_cast; ring
  exact heq.le

/-- Symmetric Chernoff + union bound for the minimum sink degree `\zeta_n^{(s)}(G)` under
`G(Fin n, p)` when `s < n` and `ε > 0`. -/
theorem binomialRandom_real_abs_minSinkDegree_sub_ge_le {n s : ℕ} (hs : s < n)
    (p : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ε * ((s : ℝ) * (p : ℝ)) ≤
            |(minSinkDegreeOrZero G (standardSinks n s) : ℝ) - (s : ℝ) * (p : ℝ)|} ≤
      2 * ((n - s : ℕ) : ℝ) * Real.exp (-(min ε 1) ^ 2 * ((s : ℝ) * (p : ℝ)) / 3) := by
  classical
  have hne : Nonempty (NonSink (Fin n) (standardSinks n s)) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hs.le, Fintype.card_fin]; exact hs)
  have hsub : {G : SimpleGraph (Fin n) |
      ε * ((s : ℝ) * (p : ℝ)) ≤
        |(minSinkDegreeOrZero G (standardSinks n s) : ℝ) - (s : ℝ) * (p : ℝ)|} ⊆
      ⋃ u ∈ (Finset.univ : Finset (NonSink (Fin n) (standardSinks n s))),
        {G : SimpleGraph (Fin n) |
          ε * ((s : ℝ) * (p : ℝ)) ≤
            |(sinkDegree G (standardSinks n s) u : ℝ) - (s : ℝ) * (p : ℝ)|} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, minSinkDegreeOrZero_of_nonempty, Set.mem_iUnion,
      Finset.mem_univ] at hG ⊢
    obtain ⟨u₀, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u : NonSink (Fin n) (standardSinks n s) ↦ sinkDegree G (standardSinks n s) u)
    refine ⟨u₀, trivial, ?_⟩
    have hmin_eq : minSinkDegree G (standardSinks n s) = sinkDegree G (standardSinks n s) u₀ := by
      rw [minSinkDegree_def]
      convert hu₀.2
    rw [hmin_eq] at hG
    exact hG
  calc (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) |
          ε * ((s : ℝ) * (p : ℝ)) ≤
            |(minSinkDegreeOrZero G (standardSinks n s) : ℝ) - (s : ℝ) * (p : ℝ)|}
      ≤ (G(Fin n, p)).real
          (⋃ u ∈ (Finset.univ : Finset (NonSink (Fin n) (standardSinks n s))),
            {G : SimpleGraph (Fin n) |
              ε * ((s : ℝ) * (p : ℝ)) ≤
                |(sinkDegree G (standardSinks n s) u : ℝ) - (s : ℝ) * (p : ℝ)|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ u : NonSink (Fin n) (standardSinks n s),
          (G(Fin n, p)).real
            {G : SimpleGraph (Fin n) |
              ε * ((s : ℝ) * (p : ℝ)) ≤
                |(sinkDegree G (standardSinks n s) u : ℝ) - (s : ℝ) * (p : ℝ)|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u : NonSink (Fin n) (standardSinks n s),
          2 * Real.exp (-(min ε 1) ^ 2 * ((s : ℝ) * (p : ℝ)) / 3) :=
        Finset.sum_le_sum fun u _ ↦
          measureReal_abs_sub_ge_le_two_exp (hasLaw_sinkDegree_binomialRandom hs.le p u) hε
    _ = 2 * ((n - s : ℕ) : ℝ) * Real.exp (-(min ε 1) ^ 2 * ((s : ℝ) * (p : ℝ)) / 3) := by
        rw [Finset.sum_const, Finset.card_univ, card_nonSink, Fintype.card_fin,
          card_standardSinks hs.le, nsmul_eq_mul]
        ring

end FiniteChernoff

/-! ### 3. Almost-sure convergence of `\vartheta` and `\zeta` (Lemma 2) -/

section Lemma2

/-- Asymptotic regime `(a)` of Theorem 1 / Lemma 2: eventually `1 ≤ s n < n`, `0 < p n`, and
`\log n ≪ (n - s_n) p_n`. -/
def RegimeA (s : ℕ → ℕ) (p : ℕ → unitInterval) : Prop :=
  (∀ᶠ n in atTop, 1 ≤ s n ∧ s n < n ∧ 0 < (p n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (((n - s n : ℕ) : ℝ) * (p n : ℝ))) atTop (nhds 0)

/-- Asymptotic regime `(b)` of Theorem 1 / Lemma 2: eventually `1 ≤ s n < n`, `0 < p n`,
`\limsup s_n / n < 1`, and `\log n ≪ s_n p_n`. -/
def RegimeB (s : ℕ → ℕ) (p : ℕ → unitInterval) : Prop :=
  (∀ᶠ n in atTop, 1 ≤ s n ∧ s n < n ∧ 0 < (p n : ℝ)) ∧
    (∃ c < (1 : ℝ), ∀ᶠ n in atTop, (s n : ℝ) / (n : ℝ) ≤ c) ∧
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((s n : ℝ) * (p n : ℝ))) atTop (nhds 0)

theorem RegimeA.eventually_bounds {s : ℕ → ℕ} {p : ℕ → unitInterval} (ha : RegimeA s p) :
    ∀ᶠ n in atTop, 1 ≤ s n ∧ s n < n ∧ 0 < (p n : ℝ) := ha.1

theorem RegimeB.eventually_bounds {s : ℕ → ℕ} {p : ℕ → unitInterval} (hb : RegimeB s p) :
    ∀ᶠ n in atTop, 1 ≤ s n ∧ s n < n ∧ 0 < (p n : ℝ) := hb.1

/-- Regime `(b)` implies regime `(a)` because `(n - s_n) ≥ ((1 - c) / c) s_n` eventually. -/
theorem RegimeB.toRegimeA {s : ℕ → ℕ} {p : ℕ → unitInterval} (hb : RegimeB s p) :
    RegimeA s p := by
  refine ⟨hb.1, ?_⟩
  rcases hb.2 with ⟨⟨c, hc1, hsc⟩, hlim⟩
  have hmul_lim : Tendsto (fun n : ℕ ↦
      1 / (1 - c) * (Real.log (n : ℝ) / ((s n : ℝ) * (p n : ℝ)))) atTop (nhds 0) := by
    simpa using hlim.const_mul (1 / (1 - c))
  refine squeeze_zero_norm' ?_ hmul_lim
  filter_upwards [hb.1, hsc, eventually_ge_atTop (3 : ℕ)] with n ⟨hs1_n, hsn, hp_pos⟩ hsc_n hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hsn_le : (s n : ℝ) ≤ c * (n : ℝ) := (div_le_iff₀ hn_pos).mp hsc_n
  have hdiff : (1 - c) * (s n : ℝ) ≤ ((n - s n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsn.le]
    nlinarith [show (s n : ℝ) ≤ (n : ℝ) by exact_mod_cast hsn.le]
  rw [Real.norm_of_nonneg (div_nonneg hlog_pos.le (mul_nonneg (Nat.cast_nonneg _) (p n).2.1))]
  have hs_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hs1_n
  have hsp_pos : 0 < (s n : ℝ) * (p n : ℝ) := mul_pos hs_pos hp_pos
  have hden_pos : 0 < (1 - c) * ((s n : ℝ) * (p n : ℝ)) := mul_pos h1c_pos hsp_pos
  calc Real.log (n : ℝ) / (((n - s n : ℕ) : ℝ) * (p n : ℝ))
      ≤ Real.log (n : ℝ) / ((1 - c) * ((s n : ℝ) * (p n : ℝ))) := by
        refine div_le_div_of_nonneg_left hlog_pos.le hden_pos ?_
        calc (1 - c) * ((s n : ℝ) * (p n : ℝ)) = ((1 - c) * (s n : ℝ)) * (p n : ℝ) := by ring
          _ ≤ ((n - s n : ℕ) : ℝ) * (p n : ℝ) :=
            mul_le_mul_of_nonneg_right hdiff (p n).2.1
    _ = 1 / (1 - c) * (Real.log (n : ℝ) / ((s n : ℝ) * (p n : ℝ))) := by
        field_simp [h1c_pos.ne', hs_pos.ne', hp_pos.ne']

private lemma summable_exp_neg_of_tendsto_log_div {a : ℕ → ℝ} (ha_pos_ev : ∀ᶠ n in atTop, 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / a n) atTop (nhds 0)) {κ : ℝ} (hκ : 0 < κ) :
    Summable fun n : ℕ ↦ Real.exp (-κ * a n) := by
  have hln_ev : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / a n < κ / 2 :=
    tendsto_nhds.mp hlim (Set.Iio (κ / 2)) isOpen_Iio (half_pos hκ)
  have hev : ∀ᶠ n : ℕ in atTop, Real.exp (-κ * a n) ≤ ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
    filter_upwards [ha_pos_ev, hln_ev, eventually_ge_atTop (2 : ℕ)] with n ha_pos hln hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul : Real.log (n : ℝ) < (κ / 2) * a n := (div_lt_iff₀ ha_pos).mp hln
    have hpow2 : (n : ℝ) ^ (2 : ℕ) = Real.exp ((2 : ℕ) * Real.log (n : ℝ)) := by
      calc (n : ℝ) ^ (2 : ℕ) = (Real.exp (Real.log (n : ℝ))) ^ (2 : ℕ) := by
            rw [Real.exp_log hn_pos]
        _ = Real.exp ((2 : ℕ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ _).symm
    calc Real.exp (-κ * a n) ≤ Real.exp (-((2 : ℕ) * Real.log (n : ℝ))) :=
          Real.exp_le_exp.mpr (by push_cast; linarith)
      _ = ((n : ℝ) ^ (2 : ℕ))⁻¹ := by rw [Real.exp_neg, hpow2]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  have hsum_nat : Summable fun n : ℕ ↦ (((n + N : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ :=
    (summable_nat_add_iff N).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  exact hsum_nat.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _)
    (fun n ↦ hN (n + N) (Nat.le_add_left N n))

private lemma summable_avgSinkDegree_bad {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → ℕ} {p : ℕ → unitInterval} (ha : RegimeA s p)
    {G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)}
    (hG : ∀ n : ℕ, HasLaw (G n) G(Fin n, p n) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ,
      P {ω | ε * ((s n : ℝ) * (p n : ℝ)) ≤
        |avgSinkDegree (G n ω) (standardSinks n (s n)) - (s n : ℝ) * (p n : ℝ)|} ≠ ⊤ := by
  let B : ℕ → Set Ω := fun n ↦
    {ω | ε * ((s n : ℝ) * (p n : ℝ)) ≤
      |avgSinkDegree (G n ω) (standardSinks n (s n)) - (s n : ℝ) * (p n : ℝ)|}
  have hκ : 0 < (min ε 1) ^ 2 / 3 :=
    div_pos (sq_pos_of_pos (lt_min hε zero_lt_one)) (by norm_num)
  have ha_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < ((n - s n : ℕ) : ℝ) * (p n : ℝ) := by
    filter_upwards [ha.1] with n ⟨_, hsn, hp_pos⟩
    exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hsn)) hp_pos
  have hsum_real : Summable fun n : ℕ ↦ P.real (B n) := by
    have hsum_exp : Summable fun n : ℕ ↦
        2 * Real.exp (-((min ε 1) ^ 2 / 3) * (((n - s n : ℕ) : ℝ) * (p n : ℝ))) :=
      (summable_exp_neg_of_tendsto_log_div ha_pos_ev ha.2 hκ).mul_left 2
    obtain ⟨N, hN⟩ := eventually_atTop.mp ha.1
    rw [← summable_nat_add_iff N] at hsum_exp ⊢
    refine hsum_exp.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun m ↦ ?_
    let n : ℕ := m + N
    obtain ⟨hs1_n, hsn, _⟩ := hN n (Nat.le_add_left N m)
    let E : Set (SimpleGraph (Fin n)) :=
      {H | ε * ((s n : ℝ) * (p n : ℝ)) ≤
        |avgSinkDegree H (standardSinks n (s n)) - (s n : ℝ) * (p n : ℝ)|}
    have hlaw : P.real (B n) = (G(Fin n, p n)).real E :=
      (hG n).measureReal_eq (Set.toFinite E).measurableSet
    rw [hlaw]
    refine (binomialRandom_real_abs_avgSinkDegree_sub_ge_le hsn (p n) hε).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hs1 : (1 : ℝ) ≤ (s n : ℝ) := Nat.one_le_cast.mpr hs1_n
    have hnn : 0 ≤ (min ε 1) ^ 2 * (((n - s n : ℕ) : ℝ) * (p n : ℝ)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (p n).2.1)
    have hmul : (min ε 1) ^ 2 * (((n - s n : ℕ) : ℝ) * (p n : ℝ)) * 1 ≤
        (min ε 1) ^ 2 * (((n - s n : ℕ) : ℝ) * (p n : ℝ)) * (s n : ℝ) :=
      mul_le_mul_of_nonneg_left hs1 hnn
    linarith [show -(min ε 1) ^ 2 * (((n - s n : ℕ) : ℝ) * ((s n : ℝ) * (p n : ℝ))) / 3 =
      -((min ε 1) ^ 2 * (((n - s n : ℕ) : ℝ) * (p n : ℝ)) * (s n : ℝ)) / 3 by ring,
      show -((min ε 1) ^ 2 / 3) * (((n - s n : ℕ) : ℝ) * (p n : ℝ)) =
      -((min ε 1) ^ 2 * (((n - s n : ℕ) : ℝ) * (p n : ℝ))) / 3 by ring]
  have heq : (fun n : ℕ ↦ P (B n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (B n)) := by
    ext n; exact (ENNReal.ofReal_toReal (measure_ne_top P (B n))).symm
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
  exact ENNReal.ofReal_ne_top

private lemma summable_minSinkDegree_bad {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → ℕ} {p : ℕ → unitInterval} (hb : RegimeB s p)
    {G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)}
    (hG : ∀ n : ℕ, HasLaw (G n) G(Fin n, p n) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∑' n : ℕ,
      P {ω | ε * ((s n : ℝ) * (p n : ℝ)) ≤
        |(minSinkDegreeOrZero (G n ω) (standardSinks n (s n)) : ℝ) -
          (s n : ℝ) * (p n : ℝ)|} ≠ ⊤ := by
  let B : ℕ → Set Ω := fun n ↦
    {ω | ε * ((s n : ℝ) * (p n : ℝ)) ≤
      |(minSinkDegreeOrZero (G n ω) (standardSinks n (s n)) : ℝ) -
        (s n : ℝ) * (p n : ℝ)|}
  have hκ : 0 < (min ε 1) ^ 2 / 6 :=
    div_pos (sq_pos_of_pos (lt_min hε zero_lt_one)) (by norm_num)
  have hln_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) / ((s n : ℝ) * (p n : ℝ)) < (min ε 1) ^ 2 / 6 :=
    tendsto_nhds.mp hb.2.2 (Set.Iio ((min ε 1) ^ 2 / 6)) isOpen_Iio hκ
  have ha_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < (s n : ℝ) * (p n : ℝ) := by
    filter_upwards [hb.1] with n ⟨hs1_n, _, hp_pos⟩
    exact mul_pos (Nat.cast_pos.mpr hs1_n) hp_pos
  have hsum_real : Summable fun n : ℕ ↦ P.real (B n) := by
    have hsum_exp : Summable fun n : ℕ ↦
        2 * Real.exp (-((min ε 1) ^ 2 / 6) * ((s n : ℝ) * (p n : ℝ))) :=
      (summable_exp_neg_of_tendsto_log_div ha_pos_ev hb.2.2 hκ).mul_left 2
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hb.1.and (ha_pos_ev.and (hln_ev.and (eventually_ge_atTop (2 : ℕ)))))
    rw [← summable_nat_add_iff N] at hsum_exp ⊢
    refine hsum_exp.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun m ↦ ?_
    let n : ℕ := m + N
    have hall := hN n (Nat.le_add_left N m)
    have hsn : s n < n := hall.1.2.1
    have hsp_pos : 0 < (s n : ℝ) * (p n : ℝ) := hall.2.1
    have hln : Real.log (n : ℝ) / ((s n : ℝ) * (p n : ℝ)) < (min ε 1) ^ 2 / 6 := hall.2.2.1
    have hn2 : 2 ≤ n := hall.2.2.2
    let E : Set (SimpleGraph (Fin n)) :=
      {H | ε * ((s n : ℝ) * (p n : ℝ)) ≤
        |(minSinkDegreeOrZero H (standardSinks n (s n)) : ℝ) - (s n : ℝ) * (p n : ℝ)|}
    have hlaw : P.real (B n) = (G(Fin n, p n)).real E :=
      (hG n).measureReal_eq (Set.toFinite E).measurableSet
    rw [hlaw]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_lt : Real.log (n : ℝ) < ((min ε 1) ^ 2 / 6) * ((s n : ℝ) * (p n : ℝ)) :=
      (div_lt_iff₀ hsp_pos).mp hln
    have hn_le_exp : (n : ℝ) ≤ Real.exp (((min ε 1) ^ 2 / 6) * ((s n : ℝ) * (p n : ℝ))) := by
      calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
        _ ≤ Real.exp (((min ε 1) ^ 2 / 6) * ((s n : ℝ) * (p n : ℝ))) :=
            Real.exp_le_exp.mpr hlog_lt.le
    calc (G(Fin n, p n)).real E
        ≤ 2 * ((n - s n : ℕ) : ℝ) *
            Real.exp (-(min ε 1) ^ 2 * ((s n : ℝ) * (p n : ℝ)) / 3) :=
          binomialRandom_real_abs_minSinkDegree_sub_ge_le hsn (p n) hε
      _ ≤ 2 * (n : ℝ) * Real.exp (-(min ε 1) ^ 2 * ((s n : ℝ) * (p n : ℝ)) / 3) := by
          gcongr
          exact Nat.cast_le.mpr (Nat.sub_le n (s n))
      _ ≤ 2 * Real.exp (((min ε 1) ^ 2 / 6) * ((s n : ℝ) * (p n : ℝ))) *
            Real.exp (-(min ε 1) ^ 2 * ((s n : ℝ) * (p n : ℝ)) / 3) := by
          gcongr
      _ = 2 * Real.exp (-((min ε 1) ^ 2 / 6) * ((s n : ℝ) * (p n : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
  have heq : (fun n : ℕ ↦ P (B n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (B n)) := by
    ext n; exact (ENNReal.ofReal_toReal (measure_ne_top P (B n))).symm
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
  exact ENNReal.ofReal_ne_top

/-- **Lemma 2 (part 1)**: under assumption `(a)` (`\log n ≪ (n - s_n) p_n`) — and hence also
under assumption `(b)` — on any probability space `(Ω, P)` supporting a sequence of `G(n, p_n)`
random graphs `G n`, `\vartheta_n^{(s_n)}(G_n) / (s_n p_n) → 1` almost surely. -/
theorem tendsto_ae_avgSinkDegree_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → ℕ} {p : ℕ → unitInterval} (ha : RegimeA s p)
    {G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)}
    (hG : ∀ n : ℕ, HasLaw (G n) G(Fin n, p n) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
        avgSinkDegree (G n ω) (standardSinks n (s n)) / ((s n : ℝ) * (p n : ℝ)))
        atTop (nhds 1) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
  have hae : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ¬ (ε k * ((s n : ℝ) * (p n : ℝ)) ≤
        |avgSinkDegree (G n ω) (standardSinks n (s n)) - (s n : ℝ) * (p n : ℝ)|) :=
    ae_all_iff.mpr fun k ↦
      ae_eventually_notMem (summable_avgSinkDegree_bad ha hG (by dsimp [ε]; positivity))
  filter_upwards [hae] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hk' : 1 / ((k + 1 : ℕ) : ℝ) < δ := by push_cast; exact hk
  have hev : ∀ᶠ n : ℕ in atTop,
      |avgSinkDegree (G n ω) (standardSinks n (s n)) / ((s n : ℝ) * (p n : ℝ)) - 1| <
        1 / ((k + 1 : ℕ) : ℝ) := by
    filter_upwards [hω k, ha.1] with n hnB ⟨hs1_n, _, hp_pos⟩
    have hs_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hs1_n
    have hsp_pos : 0 < (s n : ℝ) * (p n : ℝ) := mul_pos hs_pos hp_pos
    have hlt : |avgSinkDegree (G n ω) (standardSinks n (s n)) - (s n : ℝ) * (p n : ℝ)| <
        (1 / ((k + 1 : ℕ) : ℝ)) * ((s n : ℝ) * (p n : ℝ)) := lt_of_not_ge hnB
    have hdiv_eq : avgSinkDegree (G n ω) (standardSinks n (s n)) / ((s n : ℝ) * (p n : ℝ)) - 1 =
        (avgSinkDegree (G n ω) (standardSinks n (s n)) - (s n : ℝ) * (p n : ℝ)) /
          ((s n : ℝ) * (p n : ℝ)) := by
      rw [sub_div, div_self hsp_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hsp_pos, div_lt_iff₀ hsp_pos]
    exact hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨N, fun n hn ↦ (hN n hn).trans hk'⟩

/-- **Lemma 2 (part 2)**: under assumption `(b)` (`\lim_n s_n / n < 1` and `\log n ≪ s_n p_n`), on
any probability space `(Ω, P)` supporting a sequence of `G(n, p_n)` random graphs `G n`,
`\zeta_n^{(s_n)}(G_n) / (s_n p_n) → 1` almost surely. -/
theorem tendsto_ae_minSinkDegree_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → ℕ} {p : ℕ → unitInterval} (hb : RegimeB s p)
    {G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)}
    (hG : ∀ n : ℕ, HasLaw (G n) G(Fin n, p n) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
        (minSinkDegreeOrZero (G n ω) (standardSinks n (s n)) : ℝ) / ((s n : ℝ) * (p n : ℝ)))
        atTop (nhds 1) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
  have hae : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ¬ (ε k * ((s n : ℝ) * (p n : ℝ)) ≤
        |(minSinkDegreeOrZero (G n ω) (standardSinks n (s n)) : ℝ) -
          (s n : ℝ) * (p n : ℝ)|) :=
    ae_all_iff.mpr fun k ↦
      ae_eventually_notMem (summable_minSinkDegree_bad hb hG (by dsimp [ε]; positivity))
  filter_upwards [hae] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hk' : 1 / ((k + 1 : ℕ) : ℝ) < δ := by push_cast; exact hk
  have hev : ∀ᶠ n : ℕ in atTop,
      |(minSinkDegreeOrZero (G n ω) (standardSinks n (s n)) : ℝ) /
        ((s n : ℝ) * (p n : ℝ)) - 1| < 1 / ((k + 1 : ℕ) : ℝ) := by
    filter_upwards [hω k, hb.1] with n hnB ⟨hs1_n, _, hp_pos⟩
    have hs_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hs1_n
    have hsp_pos : 0 < (s n : ℝ) * (p n : ℝ) := mul_pos hs_pos hp_pos
    have hlt : |(minSinkDegreeOrZero (G n ω) (standardSinks n (s n)) : ℝ) -
        (s n : ℝ) * (p n : ℝ)| < (1 / ((k + 1 : ℕ) : ℝ)) * ((s n : ℝ) * (p n : ℝ)) :=
      lt_of_not_ge hnB
    have hdiv_eq : (minSinkDegreeOrZero (G n ω) (standardSinks n (s n)) : ℝ) /
        ((s n : ℝ) * (p n : ℝ)) - 1 =
        ((minSinkDegreeOrZero (G n ω) (standardSinks n (s n)) : ℝ) -
          (s n : ℝ) * (p n : ℝ)) / ((s n : ℝ) * (p n : ℝ)) := by
      rw [sub_div, div_self hsp_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hsp_pos, div_lt_iff₀ hsp_pos]
    exact hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨N, fun n hn ↦ (hN n hn).trans hk'⟩

end Lemma2

end

end Papers.arxiv_2604_00624
