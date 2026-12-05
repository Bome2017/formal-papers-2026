module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "A rate for the average
   vacancy of uniformly random matchings in linear hypergraphs", arXiv:2609.26133,
   https://arxiv.org/abs/2609.26133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Matchings, Vacancy Probabilities, Disjoint Unions, and Section 2/8 Identities

Foundational definitions and exact identities for uniformly random matchings of finite uniform
hypergraphs (`TauCeti.UniformHypergraph`) and general finite-edge hypergraphs (`Hypergraph`),
covering Sections 1, 2, and the uncovered-edge identity of Section 8 of Gupta (arXiv:2609.26133).

## Main declarations

- `Papers.arxiv_2609_26133.matchingsFinset`, `matchingCount`, `matchingUniformPMF`,
  `matchingUniformMeasure`, `isCoveredBy`, `vacancyProb`, `avgVacancy`, `betaParam`,
  `supRegularAvgVacancy`.
- `Papers.arxiv_2609_26133.regular_mul_card_edges_eq`,
  `sum_vacancyProb_eq_sub_mul_expected_card`, `expected_card_matching_eq`,
  `vacancyProb_ge_inv_degree_add_one`, `avgVacancy_ge_inv_degree_add_one`,
  `supRegularAvgVacancy_ge_inv_add_one`.
- `Papers.arxiv_2609_26133.SetHypergraph.matchingsFinset`, `SetHypergraph.matchingCount`,
  `SetHypergraph.matchingUniformPMF`, `SetHypergraph.matchingUniformMeasure`,
  `SetHypergraph.isCoveredBy`, `SetHypergraph.vacancyProb`,
  `SetHypergraph.vacancyProb_ge_inv_degree_add_one`.
- `Papers.arxiv_2609_26133.matchingCount_fanoHypergraph`,
  `expected_card_matching_fanoHypergraph`, `vacancyProb_fanoHypergraph`,
  `avgVacancy_fanoHypergraph`.
- `Papers.arxiv_2609_26133.sigmaUniformHypergraph`, `sigmaMatchingsEquiv`,
  `matchingCount_sigmaUniformHypergraph`, `vacancyProb_sigmaUniformHypergraph`,
  `avgVacancy_sigmaUniformHypergraph`.
- `Papers.arxiv_2609_26133.sum_card_uncovered_edges_eq_sum_card_matching`,
  `expected_uncovered_edges_eq_expected_matching_card`.

## Source correspondence

- `main.tex`:
  - Section 1: `matchingsFinset`, `matchingCount`, `matchingUniformPMF`,
    `matchingUniformMeasure`, `isCoveredBy`, `vacancyProb`, `avgVacancy`, `betaParam`,
    `supRegularAvgVacancy`.
  - `\label{eq:edgecount}`: `TauCeti.UniformHypergraph.sum_degree_eq_mul_card_edges`,
    `regular_mul_card_edges_eq`.
  - `\label{prop:avgid}`: `sum_vacancyProb_eq_sub_mul_expected_card`,
    `expected_card_matching_eq`.
  - `\label{prop:pointlower}`: `SetHypergraph.vacancyProb_ge_inv_degree_add_one`,
    `vacancyProb_ge_inv_degree_add_one`, `avgVacancy_ge_inv_degree_add_one`,
    `supRegularAvgVacancy_ge_inv_add_one`.
  - Section 2 (Fano plane): `matchingCount_fanoHypergraph`,
    `expected_card_matching_fanoHypergraph`, `vacancyProb_fanoHypergraph`,
    `avgVacancy_fanoHypergraph`.
  - Section 2 (disjoint union): `sigmaUniformHypergraph`, `sigmaMatchingsEquiv`,
    `matchingCount_sigmaUniformHypergraph`, `vacancyProb_sigmaUniformHypergraph`,
    `avgVacancy_sigmaUniformHypergraph`.
  - Section 8: `sum_card_uncovered_edges_eq_sum_card_matching`,
    `expected_uncovered_edges_eq_expected_matching_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_26133

open Finset MeasureTheory TauCeti.UniformHypergraph
open TauCeti (UniformHypergraph)
open scoped ENNReal BigOperators

/-! ### 1. Private Counting and Uniform-Measure Helpers -/

section PrivateHelpers

private lemma card_matchings_le_deg_add_one_mul_uncovered {α : Type*}
    (E : Finset α) (ℳ : Finset (Finset α)) (P : α → Prop) [DecidablePred P] (disj : α → α → Prop)
    (hℳ : ∀ M, M ∈ ℳ ↔ M ⊆ E ∧ (M : Set α).Pairwise disj)
    (hnd : ∀ e f, P e → P f → ¬ disj e f) :
    #ℳ ≤ (#(E.filter P) + 1) * #(ℳ.filter fun M ↦ ∀ e ∈ M, ¬ P e) := by
  classical
  let ℳ₀ : Finset (Finset α) := ℳ.filter fun M ↦ ∀ e ∈ M, ¬ P e
  let I : Finset α := E.filter P
  have hpart : ℳ = ℳ₀ ∪ I.biUnion fun e ↦ ℳ.filter (e ∈ ·) := by
    ext M; simp only [ℳ₀, I, mem_union, mem_filter, mem_biUnion]
    refine ⟨fun hM ↦ ?_, ?_⟩
    · by_cases hunc : ∀ e ∈ M, ¬ P e
      · exact Or.inl ⟨hM, hunc⟩
      · push Not at hunc; obtain ⟨e, heM, heP⟩ := hunc
        exact Or.inr ⟨e, ⟨((hℳ M).mp hM).1 heM, heP⟩, hM, heM⟩
    · rintro (⟨hM, _⟩ | ⟨_, _, hM, _⟩) <;> exact hM
  have hdisj_part : Disjoint ℳ₀ (I.biUnion fun e ↦ ℳ.filter (e ∈ ·)) := by
    rw [disjoint_left]; rintro M hM₀ hM₁
    obtain ⟨_, hunc⟩ := mem_filter.mp hM₀; obtain ⟨e, heI, heM⟩ := mem_biUnion.mp hM₁
    exact hunc e (mem_filter.mp heM).2 (mem_filter.mp heI).2
  have hdisj_bi : (I : Set α).PairwiseDisjoint fun e ↦ ℳ.filter (e ∈ ·) := by
    intro e₁ he₁ e₂ he₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro M hM₁ hM₂
    exact hnd e₁ e₂ (mem_filter.mp he₁).2 (mem_filter.mp he₂).2
      (((hℳ M).mp (mem_filter.mp hM₁).1).2
        (mem_coe.mpr (mem_filter.mp hM₁).2) (mem_coe.mpr (mem_filter.mp hM₂).2) hne)
  have hle_each : ∀ e ∈ I, #(ℳ.filter (e ∈ ·)) ≤ #ℳ₀ := fun e heI ↦ by
    refine card_le_card_of_injOn (·.erase e) (fun M hM ↦ ?_) (fun M₁ hM₁ M₂ hM₂ hEq ↦ ?_)
    · obtain ⟨hMℳ, heM⟩ := mem_filter.mp hM; obtain ⟨hME, hdisj⟩ := (hℳ M).mp hMℳ
      rw [mem_coe, mem_filter]
      refine ⟨(hℳ _).mpr ⟨(erase_subset e M).trans hME,
        hdisj.mono (coe_subset.mpr (erase_subset e M))⟩, fun f hf hfP ↦ ?_⟩
      obtain ⟨hne, hfM⟩ := mem_erase.mp hf
      exact hnd e f (mem_filter.mp heI).2 hfP (hdisj heM hfM hne.symm)
    · dsimp only at hEq
      rw [← insert_erase (mem_filter.mp hM₁).2, ← insert_erase (mem_filter.mp hM₂).2, hEq]
  calc #ℳ = #ℳ₀ + #(I.biUnion fun e ↦ ℳ.filter (e ∈ ·)) := by
          conv_lhs => rw [hpart, card_union_of_disjoint hdisj_part]
    _ = #ℳ₀ + ∑ e ∈ I, #(ℳ.filter (e ∈ ·)) := by rw [card_biUnion hdisj_bi]
    _ ≤ #ℳ₀ + ∑ _e ∈ I, #ℳ₀ := Nat.add_le_add_left (sum_le_sum hle_each) #ℳ₀
    _ = (#I + 1) * #ℳ₀ := by rw [sum_const, smul_eq_mul]; ring

private lemma countable_finset_of_countable {α : Type*} [Countable α] : Countable (Finset α) := by
  classical have : Encodable α := (Encodable.nonempty_encodable.mpr ‹_›).some; infer_instance

private lemma uniformPMF_toMeasure_eq_of_superset {α : Type*} [MeasurableSpace α]
    (S : Finset α) (p : PMF α) (q : α → Prop) [DecidablePred q]
    (hp_mem : ∀ x ∈ S, p x = (#S : ℝ≥0∞)⁻¹) (hp_not : ∀ x ∉ S, p x = 0)
    (hp_supp : p.support = (S : Set α)) {t : Set α} (hst : {x | q x} ⊆ t)
    (ht : MeasurableSet t) (ht_supp : t ∩ (S : Set α) ⊆ {x | q x}) :
    p.toMeasure {x | q x} = (#(S.filter q) : ℝ≥0∞) / (#S : ℝ≥0∞) := by
  classical
  let s : Set α := {x | q x}
  have houter_eq : p.toOuterMeasure s = p.toOuterMeasure t := by
    refine p.toOuterMeasure_apply_eq_of_inter_support_eq ?_
    rw [hp_supp]; exact Set.Subset.antisymm (Set.inter_subset_inter_left _ hst)
      (Set.subset_inter ht_supp Set.inter_subset_right)
  have hmeas_eq : p.toMeasure s = p.toMeasure t := le_antisymm (measure_mono hst) <| calc
    p.toMeasure t = p.toOuterMeasure t := p.toMeasure_apply_eq_toOuterMeasure_apply ht
    _ = p.toOuterMeasure s := houter_eq.symm
    _ ≤ p.toMeasure s := p.toOuterMeasure_apply_le_toMeasure_apply s
  rw [show {x | q x} = s from rfl, hmeas_eq, p.toMeasure_apply ht]
  have htsum : (∑' x, t.indicator p x) = ∑ x ∈ S, if q x then (#S : ℝ≥0∞)⁻¹ else 0 := by
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxt : x ∈ t ↔ q x := ⟨fun h ↦ ht_supp ⟨h, Finset.mem_coe.mpr hx⟩, fun h ↦ hst h⟩
      by_cases hxq : q x
      · simp [Set.indicator_of_mem (hxt.mpr hxq), hp_mem x hx, hxq]
      · simp [Set.indicator_of_notMem (mt hxt.mp hxq), hxq]
    · intro x hx; by_cases hxt : x ∈ t <;> simp [hxt, hp_not x hx]
  rw [htsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
    Finset.filter_congr_decidable]

private lemma measurableSet_exact_subset_finset {α : Type*} [DecidableEq α] (M E : Finset α) :
    MeasurableSet {M' : Finset α | (∀ e ∈ M, e ∈ M') ∧ (∀ e ∈ E \ M, e ∉ M')} := by
  rw [show {M' : Finset α | (∀ e ∈ M, e ∈ M') ∧ (∀ e ∈ E \ M, e ∉ M')} =
      (⋂ e ∈ M, {M' | e ∈ M'}) ∩ ⋂ e ∈ E \ M, {M' | e ∉ M'} by ext M'; simp]
  exact (M.measurableSet_biInter fun e _ ↦ measurableSet_mem_finset e).inter
    ((E \ M).measurableSet_biInter fun e _ ↦ measurableSet_notMem_finset e)

end PrivateHelpers

/-! ### 2. Matchings, Uniform Law, Vacancy, and `U_k(d)` for `TauCeti.UniformHypergraph` -/

section MatchingsAndProbability

variable {k : ℕ} {U V : Type*}

/-- The finite set of all matchings `M ⊆ H.edges` of `H` (including `∅`). -/
noncomputable def matchingsFinset (H : UniformHypergraph k V) :
    Finset (Finset (Finset V)) := by
  classical exact H.edges.powerset.filter fun M ↦ (M : Set (Finset V)).PairwiseDisjoint id

/-- Definitional unfolding of `Papers.arxiv_2609_26133.matchingsFinset`. -/
lemma matchingsFinset_def (H : UniformHypergraph k V) :
    matchingsFinset H = by
      classical exact H.edges.powerset.filter fun M ↦ (M : Set (Finset V)).PairwiseDisjoint id :=
  rfl

/-- Membership characterization of `Papers.arxiv_2609_26133.matchingsFinset`. -/
@[simp, grind =] theorem mem_matchingsFinset_iff {H : UniformHypergraph k V}
    {M : Finset (Finset V)} :
    M ∈ matchingsFinset H ↔ M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id := by
  classical rw [matchingsFinset_def, Finset.mem_filter, Finset.mem_powerset]

/-- The empty matching `∅` belongs to `matchingsFinset H`. -/
theorem empty_mem_matchingsFinset (H : UniformHypergraph k V) :
    ∅ ∈ matchingsFinset H := mem_matchingsFinset_iff.mpr ⟨Finset.empty_subset _, by simp⟩

/-- `matchingsFinset H` is always nonempty. -/
theorem matchingsFinset_nonempty (H : UniformHypergraph k V) :
    (matchingsFinset H).Nonempty := ⟨∅, empty_mem_matchingsFinset H⟩

/-- A matching `M ∈ matchingsFinset H` covers `k * #M` vertices. -/
theorem card_biUnion_eq_mul_of_mem_matchingsFinset [DecidableEq V] {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : M ∈ matchingsFinset H) : #(M.biUnion id) = k * #M :=
  let ⟨hME, hdisj⟩ := mem_matchingsFinset_iff.mp hM
  card_biUnion_of_pairwiseDisjoint hME hdisj

/-- The **matching partition function** `Z(H) = |ℳ(H)|`. -/
noncomputable def matchingCount (H : UniformHypergraph k V) : ℕ := #(matchingsFinset H)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.matchingCount`. -/
lemma matchingCount_def (H : UniformHypergraph k V) :
    matchingCount H = #(matchingsFinset H) := rfl

/-- Every `k`-uniform hypergraph has `1 ≤ matchingCount H`. -/
theorem one_le_matchingCount (H : UniformHypergraph k V) : 1 ≤ matchingCount H := by
  rw [matchingCount_def]
  exact Finset.card_pos.mpr (matchingsFinset_nonempty H)

private lemma card_filter_matchings_mapEquiv (φ : U ≃ V)
    (H : UniformHypergraph k U) (P : Finset U → Prop) (Q : Finset V → Prop) [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ e : Finset U, Q (e.map φ.toEmbedding) ↔ P e) :
    #((matchingsFinset (H.mapEquiv φ)).filter fun N ↦ ∀ e ∈ N, Q e) =
      #((matchingsFinset H).filter fun M ↦ ∀ e ∈ M, P e) := by
  classical
  let emb : Finset U ↪ Finset V := (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  let embInv : Finset V ↪ Finset U := (Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding
  refine (Finset.card_bij (fun M _ ↦ M.map emb) ?_ ?_ ?_).symm
  · intro M hM; rcases Finset.mem_filter.mp hM with ⟨hMM, hMP⟩
    rcases mem_matchingsFinset_iff.mp hMM with ⟨hME, hdisj⟩
    refine Finset.mem_filter.mpr ⟨mem_matchingsFinset_iff.mpr ⟨fun e he ↦ ?_, ?_⟩, fun e he ↦ ?_⟩
    · rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩; exact map_mem_mapEquiv_edges_iff.mpr (hME hf)
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨f₂, hf₂, rfl⟩
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      rcases Finset.mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_map.mp hv₂ with ⟨u₂, hu₂, hu₂_eq⟩; obtain rfl := φ.injective hu₂_eq
      exact Finset.disjoint_left.mp (hdisj hf₁ hf₂ fun h ↦ hne (congrArg emb h)) hu₁ hu₂
    · rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩; exact (hPQ f).mpr (hMP f hf)
  · exact fun _ _ _ _ hEq ↦ (Finset.mapEmbedding emb).injective hEq
  · intro N hN; rcases Finset.mem_filter.mp hN with ⟨hNM, hNQ⟩
    rcases mem_matchingsFinset_iff.mp hNM with ⟨hNE, hdisj⟩
    refine ⟨N.map embInv, Finset.mem_filter.mpr ⟨mem_matchingsFinset_iff.mpr
      ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩, fun e he ↦ ?_⟩, ?_⟩
    · rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩; exact mem_mapEquiv_edges_iff.mp (hNE hf)
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨f₂, hf₂, rfl⟩
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
      rcases Finset.mem_map.mp hu₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_map.mp hu₂ with ⟨v₂, hv₂, hv₂_eq⟩; obtain rfl := φ.symm.injective hv₂_eq
      exact Finset.disjoint_left.mp (hdisj hf₁ hf₂ fun h ↦ hne (congrArg embInv h)) hv₁ hv₂
    · rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
      have hb : (embInv f).map φ.toEmbedding = f := Finset.ext fun x ↦ by simp [embInv]
      exact (hPQ _).mp (hb.symm ▸ hNQ f hf)
    · ext e; simp only [Finset.mem_map, emb, embInv]
      refine ⟨fun ⟨_, ⟨f, hf, rfl⟩, hfe⟩ ↦ ?_,
        fun he ↦ ⟨e.map φ.symm.toEmbedding, ⟨e, he, rfl⟩, by ext x; simp⟩⟩
      have hb : (Finset.mapEmbedding φ.toEmbedding).toEmbedding
          ((Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding f) = f := by ext x; simp
      rwa [← hfe, hb]

/-- Equivalence pushforward preserves the matching partition function `Z(H)`. -/
theorem matchingCount_mapEquiv (φ : U ≃ V) (H : UniformHypergraph k U) :
    matchingCount (H.mapEquiv φ) = matchingCount H := by
  classical
  rw [matchingCount_def, matchingCount_def]
  simpa using card_filter_matchings_mapEquiv φ H (fun _ ↦ True) (fun _ ↦ True) fun _ ↦ Iff.rfl

/-- The uniform probability mass function on `matchingsFinset H`. -/
noncomputable def matchingUniformPMF (H : UniformHypergraph k V) :
    PMF (Finset (Finset V)) := by
  classical
  exact PMF.ofFinset
    (fun M ↦ if M ∈ matchingsFinset H then (matchingCount H : ℝ≥0∞)⁻¹ else 0)
    (matchingsFinset H)
    (by
      have hpos : matchingCount H ≠ 0 := (Nat.succ_le_iff.mp (one_le_matchingCount H)).ne'
      trans ∑ _M ∈ matchingsFinset H, (matchingCount H : ℝ≥0∞)⁻¹
      · exact Finset.sum_congr rfl fun M hM ↦ by simp [hM]
      · rw [Finset.sum_const, nsmul_eq_mul, ← matchingCount_def]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _))
    (fun _ hM ↦ by simp [hM])

/-- Definitional unfolding of `Papers.arxiv_2609_26133.matchingUniformPMF`. -/
lemma matchingUniformPMF_def (H : UniformHypergraph k V) :
    matchingUniformPMF H = by
      classical
      exact PMF.ofFinset
        (fun M ↦ if M ∈ matchingsFinset H then (matchingCount H : ℝ≥0∞)⁻¹ else 0)
        (matchingsFinset H)
        (by
          have hpos : matchingCount H ≠ 0 := (Nat.succ_le_iff.mp (one_le_matchingCount H)).ne'
          trans ∑ _M ∈ matchingsFinset H, (matchingCount H : ℝ≥0∞)⁻¹
          · exact Finset.sum_congr rfl fun M hM ↦ by simp [hM]
          · rw [Finset.sum_const, nsmul_eq_mul, ← matchingCount_def]
            exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _))
        (fun _ hM ↦ by simp [hM]) := rfl

/-- Value of `matchingUniformPMF H` at `M ∈ matchingsFinset H`. -/
theorem matchingUniformPMF_apply_of_mem {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : M ∈ matchingsFinset H) :
    matchingUniformPMF H M = (matchingCount H : ℝ≥0∞)⁻¹ := by
  classical rw [matchingUniformPMF_def, PMF.ofFinset_apply]; simp [hM]

/-- Value of `matchingUniformPMF H` at `M ∉ matchingsFinset H`. -/
theorem matchingUniformPMF_apply_of_notMem {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : M ∉ matchingsFinset H) :
    matchingUniformPMF H M = 0 := by
  classical rw [matchingUniformPMF_def, PMF.ofFinset_apply]; simp [hM]

/-- Pointwise evaluation of `matchingUniformPMF H`. -/
@[simp, grind =] theorem matchingUniformPMF_apply (H : UniformHypergraph k V)
    (M : Finset (Finset V)) :
    matchingUniformPMF H M = by
      classical exact if M ∈ matchingsFinset H then (matchingCount H : ℝ≥0∞)⁻¹ else 0 := by
  classical rw [matchingUniformPMF_def, PMF.ofFinset_apply]

/-- Support of `matchingUniformPMF H`. -/
@[simp] theorem support_matchingUniformPMF (H : UniformHypergraph k V) :
    (matchingUniformPMF H).support = (matchingsFinset H : Set (Finset (Finset V))) := by
  classical
  ext M; simp only [PMF.mem_support_iff, Finset.mem_coe, matchingUniformPMF_apply]
  by_cases hM : M ∈ matchingsFinset H <;> simp [hM, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]

/-- The uniform probability measure on the matchings of `H`. -/
noncomputable def matchingUniformMeasure (H : UniformHypergraph k V) :
    Measure (Finset (Finset V)) := (matchingUniformPMF H).toMeasure

/-- Definitional unfolding of `Papers.arxiv_2609_26133.matchingUniformMeasure`. -/
lemma matchingUniformMeasure_def (H : UniformHypergraph k V) :
    matchingUniformMeasure H = (matchingUniformPMF H).toMeasure := rfl

/-- `matchingUniformMeasure H` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureMatchingUniformMeasure (H : UniformHypergraph k V) :
    IsProbabilityMeasure (matchingUniformMeasure H) := PMF.toMeasure.isProbabilityMeasure _

private lemma matchingUniformMeasure_eq_of_superset (H : UniformHypergraph k V)
    (q : Finset (Finset V) → Prop) [DecidablePred q] {t : Set (Finset (Finset V))}
    (hst : {M | q M} ⊆ t) (ht : MeasurableSet t)
    (ht_supp : t ∩ (matchingsFinset H : Set (Finset (Finset V))) ⊆ {M | q M}) :
    matchingUniformMeasure H {M | q M} =
      (#((matchingsFinset H).filter q) : ℝ≥0∞) / (matchingCount H : ℝ≥0∞) := by
  have h := uniformPMF_toMeasure_eq_of_superset (matchingsFinset H) (matchingUniformPMF H) q
    (fun _ hM ↦ matchingUniformPMF_apply_of_mem hM)
    (fun _ hM ↦ matchingUniformPMF_apply_of_notMem hM) (support_matchingUniformPMF H)
    hst ht ht_supp
  rwa [← matchingCount_def] at h

private lemma matchingUniformMeasure_singleton_of_subset (H : UniformHypergraph k V)
    (M : Finset (Finset V)) :
    matchingUniformMeasure H {M} =
      by classical exact
        (#((matchingsFinset H).filter (· = M)) : ℝ≥0∞) / (matchingCount H : ℝ≥0∞) := by
  classical
  let t : Set (Finset (Finset V)) :=
    {M' | (∀ e ∈ M, e ∈ M') ∧ (∀ e ∈ H.edges \ M, e ∉ M')}
  have hsub : {M' | M' = M} ⊆ t := fun M' h ↦
    h ▸ ⟨fun _ hm ↦ hm, fun _ he hmem ↦ (Finset.mem_sdiff.mp he).2 hmem⟩
  have hsupp : t ∩ (matchingsFinset H : Set (Finset (Finset V))) ⊆ {M' | M' = M} := by
    rintro M' ⟨⟨h1, h2⟩, hM'⟩
    have hM'E : M' ⊆ H.edges := (mem_matchingsFinset_iff.mp (Finset.mem_coe.mp hM')).1
    exact Finset.ext fun e ↦ ⟨fun heM' ↦ by_contra fun heM ↦
      h2 e (Finset.mem_sdiff.mpr ⟨hM'E heM', heM⟩) heM', fun heM ↦ h1 e heM⟩
  exact matchingUniformMeasure_eq_of_superset H (· = M) hsub
    (measurableSet_exact_subset_finset M H.edges) hsupp

/-- Every matching `M ∈ matchingsFinset H` has exact measure `(matchingCount H : ℝ≥0∞)⁻¹`. -/
theorem matchingUniformMeasure_singleton_of_mem {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : M ∈ matchingsFinset H) :
    matchingUniformMeasure H {M} = (matchingCount H : ℝ≥0∞)⁻¹ := by
  classical
  rw [matchingUniformMeasure_singleton_of_subset H M]
  have hfilt : (matchingsFinset H).filter (· = M) = {M} := by
    ext M'; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hM, h⟩⟩
  rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]

/-- Every non-matching `M ∉ matchingsFinset H` has measure `0`. -/
theorem matchingUniformMeasure_singleton_of_notMem {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : M ∉ matchingsFinset H) :
    matchingUniformMeasure H {M} = 0 := by
  classical
  have hfilt : (matchingsFinset H).filter (· = M) = ∅ := by
    ext M'; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    rintro hM' rfl; exact hM hM'
  rw [matchingUniformMeasure_singleton_of_subset H M, hfilt, Finset.card_empty, Nat.cast_zero,
    ENNReal.zero_div]

/-- Real singleton mass `(matchingUniformMeasure H).real {M}` equals `(matchingCount H : ℝ)⁻¹` on
`matchingsFinset H` and `0` outside. -/
theorem matchingUniformMeasure_real_singleton (H : UniformHypergraph k V)
    (M : Finset (Finset V)) :
    (matchingUniformMeasure H).real {M} =
      by classical exact if M ∈ matchingsFinset H then (matchingCount H : ℝ)⁻¹ else 0 := by
  classical
  rw [Measure.real]; split_ifs with hM
  · rw [matchingUniformMeasure_singleton_of_mem hM, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [matchingUniformMeasure_singleton_of_notMem hM, ENNReal.toReal_zero]

/-- A vertex `v` is **covered by** `M : Finset (Finset V)` if some `e ∈ M` contains `v`. -/
def isCoveredBy (M : Finset (Finset V)) (v : V) : Prop := ∃ e ∈ M, v ∈ e

/-- Definitional unfolding of `Papers.arxiv_2609_26133.isCoveredBy`. -/
lemma isCoveredBy_def (M : Finset (Finset V)) (v : V) :
    isCoveredBy M v ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

/-- Characterization of `Papers.arxiv_2609_26133.isCoveredBy`. -/
@[simp, grind =] theorem isCoveredBy_iff {M : Finset (Finset V)} {v : V} :
    isCoveredBy M v ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

/-- `isCoveredBy M v` is equivalent to `v ∈ M.biUnion id`. -/
theorem isCoveredBy_iff_mem_biUnion [DecidableEq V] {M : Finset (Finset V)} {v : V} :
    isCoveredBy M v ↔ v ∈ M.biUnion id := by simp [Finset.mem_biUnion]

/-- Decidability of `isCoveredBy M v` when `[DecidableEq V]` is available. -/
instance instDecidableIsCoveredBy [DecidableEq V] (M : Finset (Finset V)) (v : V) :
    Decidable (isCoveredBy M v) :=
  decidable_of_iff (v ∈ M.biUnion id) isCoveredBy_iff_mem_biUnion.symm

/-- The **vacancy probability** `q_H(v)` of vertex `v` in `H`. -/
noncomputable def vacancyProb (H : UniformHypergraph k V) (v : V) : ℝ :=
  (matchingUniformMeasure H).real {M | ¬ isCoveredBy M v}

/-- Definitional unfolding of `Papers.arxiv_2609_26133.vacancyProb`. -/
lemma vacancyProb_def (H : UniformHypergraph k V) (v : V) :
    vacancyProb H v = (matchingUniformMeasure H).real {M | ¬ isCoveredBy M v} := rfl

/-- Exact combinatorial formula for `vacancyProb H v`. -/
theorem vacancyProb_eq_card_div [DecidableEq V] (H : UniformHypergraph k V) (v : V) :
    vacancyProb H v =
      (#((matchingsFinset H).filter fun M ↦ ∀ e ∈ M, v ∉ e) : ℝ) / (matchingCount H : ℝ) := by
  let t : Set (Finset (Finset V)) := {M | ∀ e ∈ H.incEdges v, e ∉ M}
  have ht : MeasurableSet t := by
    rw [show t = ⋂ e ∈ H.incEdges v, {M | e ∉ M} by ext M; simp [t]]
    exact (H.incEdges v).measurableSet_biInter fun e _ ↦ measurableSet_notMem_finset e
  have hst : {M | ∀ e ∈ M, v ∉ e} ⊆ t := fun M hM e he heM ↦ hM e heM (mem_incEdges_iff.mp he).2
  have hsupp : t ∩ (matchingsFinset H : Set (Finset (Finset V))) ⊆
      {M | ∀ e ∈ M, v ∉ e} := by
    rintro M ⟨hMt, hMM⟩ e heM hve
    exact hMt e (mem_incEdges_iff.mpr
      ⟨(mem_matchingsFinset_iff.mp (Finset.mem_coe.mp hMM)).1 heM, hve⟩) heM
  rw [vacancyProb_def, show {M | ¬ isCoveredBy M v} = {M | ∀ e ∈ M, v ∉ e} by
      ext M; simp [isCoveredBy_iff],
    Measure.real, matchingUniformMeasure_eq_of_superset H (fun M ↦ ∀ e ∈ M, v ∉ e) hst ht hsupp,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Every vacancy probability is nonnegative. -/
theorem vacancyProb_nonneg (H : UniformHypergraph k V) (v : V) : 0 ≤ vacancyProb H v :=
  measureReal_nonneg

/-- Every vacancy probability is at most `1`. -/
theorem vacancyProb_le_one (H : UniformHypergraph k V) (v : V) : vacancyProb H v ≤ 1 := by
  rw [vacancyProb_def]; exact measureReal_le_one

/-- Equivalence pushforward preserves vacancy probabilities. -/
theorem vacancyProb_mapEquiv (φ : U ≃ V) (H : UniformHypergraph k U) (u : U) :
    vacancyProb (H.mapEquiv φ) (φ u) = vacancyProb H u := by
  classical
  rw [vacancyProb_eq_card_div, vacancyProb_eq_card_div, matchingCount_mapEquiv]
  congr 1; exact congrArg Nat.cast <|
    card_filter_matchings_mapEquiv φ H (fun e ↦ u ∉ e) (fun e ↦ φ u ∉ e) fun e ↦ by simp

/-- The **average vacancy** `\overline{q}(H)` on a finite vertex type `V`. -/
noncomputable def avgVacancy [Fintype V] (H : UniformHypergraph k V) : ℝ :=
  (∑ v : V, vacancyProb H v) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.avgVacancy`. -/
lemma avgVacancy_def [Fintype V] (H : UniformHypergraph k V) :
    avgVacancy H = (∑ v : V, vacancyProb H v) / (Fintype.card V : ℝ) := rfl

/-- The average vacancy is nonnegative. -/
theorem avgVacancy_nonneg [Fintype V] (H : UniformHypergraph k V) : 0 ≤ avgVacancy H :=
  div_nonneg (Finset.sum_nonneg fun v _ ↦ vacancyProb_nonneg H v) (Nat.cast_nonneg _)

/-- The average vacancy is at most `1`. -/
theorem avgVacancy_le_one [Fintype V] (H : UniformHypergraph k V) : avgVacancy H ≤ 1 := by
  rw [avgVacancy_def]
  exact div_le_one_of_le₀ (le_trans (Finset.sum_le_sum fun v _ ↦ vacancyProb_le_one H v)
    (by simp)) (Nat.cast_nonneg _)

/-- Equivalence pushforward preserves the average vacancy `\overline{q}(H)`. -/
theorem avgVacancy_mapEquiv [Fintype U] [Fintype V] (φ : U ≃ V) (H : UniformHypergraph k U) :
    avgVacancy (H.mapEquiv φ) = avgVacancy H := by
  rw [avgVacancy_def, avgVacancy_def, Fintype.card_congr φ]; congr 1
  rw [← Equiv.sum_comp φ]; exact Finset.sum_congr rfl fun u _ ↦ vacancyProb_mapEquiv φ H u

/-- The **normalized average degree** `\beta(H) = k |E(H)| / (|V| \Delta(H))`. -/
noncomputable def betaParam [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) : ℝ :=
  (k : ℝ) * (#H.edges : ℝ) / ((Fintype.card V : ℝ) * (H.maxDegree : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2609_26133.betaParam`. -/
lemma betaParam_def [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V) :
    betaParam H = (k : ℝ) * (#H.edges : ℝ) / ((Fintype.card V : ℝ) * (H.maxDegree : ℝ)) := rfl

/-- `0 ≤ betaParam H`. -/
theorem betaParam_nonneg [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V) :
    0 ≤ betaParam H := by rw [betaParam_def]; positivity

/-- When `H` has at least one edge and `1 ≤ k`, `0 < betaParam H`. -/
theorem betaParam_pos [Fintype V] [Nonempty V] [DecidableEq V] {H : UniformHypergraph k V}
    (hne : H.edges.Nonempty) (hk : 1 ≤ k) : 0 < betaParam H := by
  rw [betaParam_def]
  exact div_pos (mul_pos (by exact_mod_cast hk) (by exact_mod_cast Finset.card_pos.mpr hne))
    (mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast one_le_maxDegree hne hk))

/-- Always `betaParam H ≤ 1`. -/
theorem betaParam_le_one [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V) :
    betaParam H ≤ 1 := by
  rw [betaParam_def]
  exact div_le_one_of_le₀ (by exact_mod_cast H.mul_card_edges_le_card_mul_maxDegree) (by positivity)

/-- For a `d`-regular hypergraph (`1 ≤ d`) on a nonempty finite vertex type, `betaParam H = 1`. -/
theorem betaParam_eq_one_of_regular [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 1 ≤ d) :
    betaParam H = 1 := by
  rw [betaParam_def]
  have hmax : H.maxDegree = d := le_antisymm
    (H.maxDegree_le_of_forall_degree_le fun v ↦ (hreg v).le)
    ((hreg (Classical.arbitrary V)).symm.trans_le (H.degree_le_maxDegree _))
  have hhand : (k : ℝ) * (#H.edges : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    exact_mod_cast (show k * #H.edges = Fintype.card V * d by
      rw [← H.sum_degree_eq_mul_card_edges]; simp [hreg])
  rw [hmax, hhand]
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (by exact_mod_cast (by omega : d ≠ 0)))

/-- Equivalence pushforward preserves `betaParam`. -/
theorem betaParam_mapEquiv [Fintype U] [Nonempty U] [DecidableEq U]
    [Fintype V] [Nonempty V] [DecidableEq V] (φ : U ≃ V) (H : UniformHypergraph k U) :
    betaParam (H.mapEquiv φ) = betaParam H := by
  rw [betaParam_def, betaParam_def, card_edges_mapEquiv, Fintype.card_congr φ,
    (H.isoMapEquiv φ).maxDegree_eq]

/-- The extremal regular average vacancy `U_k(d)`. -/
noncomputable def supRegularAvgVacancy (k d : ℕ) : ℝ :=
  sSup {q : ℝ | ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
    H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧ q = avgVacancy H}

/-- Definitional unfolding of `Papers.arxiv_2609_26133.supRegularAvgVacancy`. -/
lemma supRegularAvgVacancy_def (k d : ℕ) :
    supRegularAvgVacancy k d =
      sSup {q : ℝ | ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
        H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧ q = avgVacancy H} := rfl

/-- The set of regular linear average vacancies is bounded above by `1`. -/
theorem bddAbove_regularAvgVacancy (k d : ℕ) :
    BddAbove {q : ℝ | ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧ q = avgVacancy H} :=
  ⟨1, by rintro _ ⟨_, H, _, _, _, rfl⟩; exact avgVacancy_le_one H⟩

/-- For `k ≥ 2` and `d ≥ 1`, the set defining `supRegularAvgVacancy k d` is nonempty. -/
theorem regularAvgVacancy_set_nonempty {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    {q : ℝ | ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧ q = avgVacancy H}.Nonempty :=
  let ⟨n, H, _, hne, hlin, hreg, _⟩ := exists_regular_linear_uniformHypergraph k d hk hd
  ⟨avgVacancy H, n, H, hne, hlin, hreg, rfl⟩

/-- Any finite nonempty `d`-regular linear `k`-uniform hypergraph satisfies
`avgVacancy H ≤ supRegularAvgVacancy k d`. -/
theorem avgVacancy_le_supRegularAvgVacancy [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {d : ℕ} (hne : H.edges.Nonempty) (hlin : H.IsLinear) (hreg : ∀ v, H.degree v = d) :
    avgVacancy H ≤ supRegularAvgVacancy k d := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hmem : avgVacancy (H.mapEquiv φ) ∈
      {q : ℝ | ∃ (n : ℕ) (G : UniformHypergraph k (Fin n)),
        G.edges.Nonempty ∧ G.IsLinear ∧ (∀ v : Fin n, G.degree v = d) ∧ q = avgVacancy G} := by
    refine ⟨Fintype.card V, H.mapEquiv φ, ?_, hlin.mapEquiv φ, fun v ↦ ?_, rfl⟩
    · rw [← Finset.card_pos, card_edges_mapEquiv]; exact Finset.card_pos.mpr hne
    · have hdeg := (H.isoMapEquiv φ).degree_eq (φ.symm v)
      simp only [isoMapEquiv_apply, Equiv.apply_symm_apply] at hdeg; rw [hdeg, hreg]
  rw [← avgVacancy_mapEquiv φ H, supRegularAvgVacancy_def]
  exact le_csSup (bddAbove_regularAvgVacancy k d) hmem

/-- `0 ≤ supRegularAvgVacancy k d`. -/
theorem supRegularAvgVacancy_nonneg (k d : ℕ) : 0 ≤ supRegularAvgVacancy k d := by
  rw [supRegularAvgVacancy_def]
  by_cases hne : {q : ℝ | ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧ q = avgVacancy H}.Nonempty
  · obtain ⟨_, n, H, hHne, hlin, hreg, -⟩ := hne
    exact (avgVacancy_nonneg H).trans
      (le_csSup (bddAbove_regularAvgVacancy k d) ⟨n, H, hHne, hlin, hreg, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- `supRegularAvgVacancy k d ≤ 1`. -/
theorem supRegularAvgVacancy_le_one (k d : ℕ) : supRegularAvgVacancy k d ≤ 1 := by
  rw [supRegularAvgVacancy_def]
  by_cases hne : {q : ℝ | ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧ q = avgVacancy H}.Nonempty
  · refine csSup_le hne ?_; rintro _ ⟨_, H, _, _, _, rfl⟩; exact avgVacancy_le_one H
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

end MatchingsAndProbability

/-! ### 3. Section 2 Identities and Universal Pointwise Lower Bound -/

section IdentitiesAndPointwiseBound

variable {k : ℕ} {V : Type*}

/-- Edge-counting identity for `d`-regular `k`-uniform hypergraphs (`k * #H.edges = |V| * d`). -/
theorem regular_mul_card_edges_eq [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {d : ℕ}
    (hreg : ∀ v, H.degree v = d) : k * #H.edges = Fintype.card V * d := by
  rw [← H.sum_degree_eq_mul_card_edges]; simp [hreg]

private lemma integrable_matchingUniformMeasure [Countable V] (H : UniformHypergraph k V)
    (f : Finset (Finset V) → ℝ) : Integrable f (matchingUniformMeasure H) := by
  classical
  have : Countable (Finset V) := countable_finset_of_countable
  have : Countable (Finset (Finset V)) := countable_finset_of_countable
  have hf_ae : f =ᵐ[matchingUniformMeasure H]
      (matchingsFinset H : Set (Finset (Finset V))).indicator f := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := (matchingsFinset H : Set (Finset (Finset V)))ᶜ)
      (fun M hM hmem ↦ hM (Set.indicator_of_mem hmem f).symm) ?_
    rw [matchingUniformMeasure_def, (matchingUniformPMF H).toMeasure_apply_eq_zero_iff
      (Finset.finite_toSet _).measurableSet.compl, support_matchingUniformPMF]
    exact disjoint_compl_right
  let C : ℝ := ∑ M ∈ matchingsFinset H, |f M|
  have hC : 0 ≤ C := Finset.sum_nonneg fun M _ ↦ abs_nonneg (f M)
  refine (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
    (ae_of_all _ fun M ↦ ?_)).congr hf_ae.symm
  by_cases hM : M ∈ matchingsFinset H
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hM), Real.norm_eq_abs]
    exact Finset.single_le_sum (fun M' _ ↦ abs_nonneg (f M')) hM
  · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hM), norm_zero]; exact hC

/-- When `V` is countable, `M ↦ (#M : ℝ)` is integrable for `matchingUniformMeasure H`. -/
theorem integrable_card_matchingUniformMeasure [Countable V] (H : UniformHypergraph k V) :
    Integrable (fun M : Finset (Finset V) ↦ (#M : ℝ)) (matchingUniformMeasure H) :=
  integrable_matchingUniformMeasure H _

private lemma integral_matchingUniformMeasure_eq_sum [Countable V]
    (H : UniformHypergraph k V) (f : Finset (Finset V) → ℝ) :
    ∫ M, f M ∂matchingUniformMeasure H =
      (∑ M ∈ matchingsFinset H, f M) / (matchingCount H : ℝ) := by
  classical
  have : Countable (Finset V) := countable_finset_of_countable
  have : Countable (Finset (Finset V)) := countable_finset_of_countable
  rw [matchingUniformMeasure_def, PMF.integral_eq_tsum _ _ (by
    rw [← matchingUniformMeasure_def]; exact integrable_matchingUniformMeasure H f),
    tsum_eq_sum (s := matchingsFinset H)]
  · have hsum : ∑ M ∈ matchingsFinset H, (matchingUniformPMF H M).toReal • f M =
        ∑ M ∈ matchingsFinset H, f M * (matchingCount H : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun M hM ↦ by
        simp [matchingUniformPMF_apply_of_mem hM, smul_eq_mul, mul_comm, ENNReal.toReal_inv]
    rw [hsum, ← Finset.sum_mul, div_eq_mul_inv]
  · intro M hM; simp [matchingUniformPMF_apply_of_notMem hM]

/-- When `V` is countable, the expected matching cardinality equals
`(∑ M ∈ matchingsFinset H, (#M : ℝ)) / (matchingCount H : ℝ)`. -/
theorem expected_card_matching_eq_sum [Countable V] (H : UniformHypergraph k V) :
    ∫ M, (#M : ℝ) ∂matchingUniformMeasure H =
      (∑ M ∈ matchingsFinset H, (#M : ℝ)) / (matchingCount H : ℝ) :=
  integral_matchingUniformMeasure_eq_sum H _

/-- Exact sum-of-vacancies identity. -/
theorem sum_vacancyProb_eq_sub_mul_expected_card [Fintype V] (H : UniformHypergraph k V) :
    ∑ v : V, vacancyProb H v =
      (Fintype.card V : ℝ) - (k : ℝ) * ∫ M, (#M : ℝ) ∂matchingUniformMeasure H := by
  classical
  have hvac : ∑ v : V, vacancyProb H v =
      (∑ M ∈ matchingsFinset H, (#(Finset.univ \ M.biUnion id) : ℝ)) /
        (matchingCount H : ℝ) := by
    simp_rw [vacancyProb_eq_card_div, ← Finset.sum_div]; congr 1
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg Nat.cast <| congrArg Finset.card <| Finset.ext fun v ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_biUnion, id_eq, not_exists, not_and]
  have hcard : ∀ M ∈ matchingsFinset H,
      (#(Finset.univ \ M.biUnion id) : ℝ) = (Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ) := by
    intro M hM; rcases mem_matchingsFinset_iff.mp hM with ⟨hME, hdisj⟩
    rw [card_sdiff_biUnion_of_pairwiseDisjoint hME hdisj,
      Nat.cast_sub (mul_card_le_card_of_pairwiseDisjoint hME hdisj), Nat.cast_mul]
  have hmc_ne : (matchingCount H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp (one_le_matchingCount H)).ne'
  rw [hvac, Finset.sum_congr rfl hcard, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← matchingCount_def, ← Finset.mul_sum, sub_div,
    mul_div_cancel_left₀ _ hmc_ne, mul_div_assoc, expected_card_matching_eq_sum H]

/-- Equivalent expected-matching-size formula. -/
theorem expected_card_matching_eq [Fintype V] (H : UniformHypergraph k V) (hk : 1 ≤ k)
    (hV : 1 ≤ Fintype.card V) :
    ∫ M, (#M : ℝ) ∂matchingUniformMeasure H =
      ((Fintype.card V : ℝ) / (k : ℝ)) * (1 - avgVacancy H) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hv_ne : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
  have hsum := sum_vacancyProb_eq_sub_mul_expected_card H
  rw [← show (Fintype.card V : ℝ) * avgVacancy H = ∑ v : V, vacancyProb H v by
    rw [avgVacancy_def, mul_div_cancel₀ _ hv_ne]] at hsum
  field_simp; linarith

/-- Universal pointwise lower bound for `k`-uniform hypergraphs. -/
theorem vacancyProb_ge_inv_degree_add_one [DecidableEq V] (H : UniformHypergraph k V) (v : V) :
    1 / ((H.degree v : ℝ) + 1) ≤ vacancyProb H v := by
  rw [vacancyProb_eq_card_div]
  have hle : matchingCount H ≤
      (H.degree v + 1) * #((matchingsFinset H).filter fun M ↦ ∀ e ∈ M, v ∉ e) := by
    rw [matchingCount_def, degree_def, incEdges_def]
    exact card_matchings_le_deg_add_one_mul_uncovered H.edges (matchingsFinset H)
      (fun e ↦ v ∈ e) Disjoint (fun M ↦ mem_matchingsFinset_iff) fun e f hve hvf hdisj ↦
        Finset.disjoint_left.mp hdisj hve hvf
  have hpos_m : (0 : ℝ) < (matchingCount H : ℝ) := by exact_mod_cast one_le_matchingCount H
  have hpos_d : (0 : ℝ) < (H.degree v : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hpos_d hpos_m, one_mul, mul_comm]; exact_mod_cast hle

/-- Lee's Corollary 5.1 (regular average form of `\label{prop:pointlower}`). -/
theorem avgVacancy_ge_inv_degree_add_one [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} {d : ℕ} (hreg : ∀ v, H.degree v = d) :
    1 / ((d : ℝ) + 1) ≤ avgVacancy H := by
  rw [avgVacancy_def, le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  calc 1 / ((d : ℝ) + 1) * (Fintype.card V : ℝ) = ∑ _v : V, 1 / ((d : ℝ) + 1) := by
        simp [mul_comm]
    _ ≤ ∑ v : V, vacancyProb H v := Finset.sum_le_sum fun v _ ↦ by
        rw [← hreg v]; exact vacancyProb_ge_inv_degree_add_one H v

/-- Regular extremal lower bound: `1 / (d + 1) ≤ supRegularAvgVacancy k d` for `k ≥ 2, d ≥ 1`. -/
theorem supRegularAvgVacancy_ge_inv_add_one {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    1 / ((d : ℝ) + 1) ≤ supRegularAvgVacancy k d := by
  obtain ⟨n, H, hn, hne, hlin, hreg, _⟩ := exists_regular_linear_uniformHypergraph k d hk hd
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact (avgVacancy_ge_inv_degree_add_one hreg).trans
    (avgVacancy_le_supRegularAvgVacancy hne hlin hreg)

end IdentitiesAndPointwiseBound

/-! ### 4. General `Hypergraph V` Matchings and Pointwise Lower Bound -/

namespace SetHypergraph

open _root_.Hypergraph

section GeneralHypergraphMatchings

variable {V : Type*}

/-- The finite set of all matchings `M ⊆ E(H)` of a hypergraph `H` with `hE : E(H).Finite`. -/
noncomputable def matchingsFinset (H : Hypergraph V) (hE : E(H).Finite) :
    Finset (Finset (Set V)) := by
  classical exact hE.toFinset.powerset.filter fun M ↦ (M : Set (Set V)).Pairwise Disjoint

/-- Definitional unfolding of `Papers.arxiv_2609_26133.SetHypergraph.matchingsFinset`. -/
lemma matchingsFinset_def (H : Hypergraph V) (hE : E(H).Finite) :
    matchingsFinset H hE = by
      classical exact hE.toFinset.powerset.filter fun M ↦ (M : Set (Set V)).Pairwise Disjoint :=
  rfl

/-- Membership in `matchingsFinset H hE` is equivalent to `H.IsMatching (M : Set (Set V))`. -/
@[simp, grind =] theorem mem_matchingsFinset_iff {H : Hypergraph V} {hE : E(H).Finite}
    {M : Finset (Set V)} : M ∈ matchingsFinset H hE ↔ H.IsMatching (M : Set (Set V)) := by
  classical
  rw [matchingsFinset_def, Finset.mem_filter, Finset.mem_powerset, isMatching_iff]
  refine and_congr_left fun _ ↦ ?_
  rw [Finset.subset_iff]; simp only [Set.subset_def, Finset.mem_coe, Set.Finite.mem_toFinset]

/-- The empty matching `∅` belongs to `matchingsFinset H hE`. -/
theorem empty_mem_matchingsFinset (H : Hypergraph V) (hE : E(H).Finite) :
    ∅ ∈ matchingsFinset H hE :=
  mem_matchingsFinset_iff.mpr (by simpa only [Finset.coe_empty] using isMatching_empty H)

/-- `matchingsFinset H hE` is nonempty. -/
theorem matchingsFinset_nonempty (H : Hypergraph V) (hE : E(H).Finite) :
    (matchingsFinset H hE).Nonempty := ⟨∅, empty_mem_matchingsFinset H hE⟩

/-- The matching count `Z(H) = #(matchingsFinset H hE)` of a finite-edge hypergraph `H`. -/
noncomputable def matchingCount (H : Hypergraph V) (hE : E(H).Finite) : ℕ :=
  #(matchingsFinset H hE)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.SetHypergraph.matchingCount`. -/
lemma matchingCount_def (H : Hypergraph V) (hE : E(H).Finite) :
    matchingCount H hE = #(matchingsFinset H hE) := rfl

/-- Every finite-edge hypergraph has `1 ≤ matchingCount H hE`. -/
theorem one_le_matchingCount (H : Hypergraph V) (hE : E(H).Finite) :
    1 ≤ matchingCount H hE := Finset.card_pos.mpr (matchingsFinset_nonempty H hE)

/-- The uniform probability mass function on `matchingsFinset H hE`. -/
noncomputable def matchingUniformPMF (H : Hypergraph V) (hE : E(H).Finite) :
    PMF (Finset (Set V)) := by
  classical
  exact PMF.ofFinset
    (fun M ↦ if M ∈ matchingsFinset H hE then (matchingCount H hE : ℝ≥0∞)⁻¹ else 0)
    (matchingsFinset H hE)
    (by
      have hpos : matchingCount H hE ≠ 0 :=
        (Nat.succ_le_iff.mp (one_le_matchingCount H hE)).ne'
      trans ∑ _M ∈ matchingsFinset H hE, (matchingCount H hE : ℝ≥0∞)⁻¹
      · exact Finset.sum_congr rfl fun M hM ↦ by simp [hM]
      · rw [Finset.sum_const, nsmul_eq_mul, ← matchingCount_def]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _))
    (fun _ hM ↦ by simp [hM])

/-- Definitional unfolding of `Papers.arxiv_2609_26133.SetHypergraph.matchingUniformPMF`. -/
lemma matchingUniformPMF_def (H : Hypergraph V) (hE : E(H).Finite) :
    matchingUniformPMF H hE = by
      classical
      exact PMF.ofFinset
        (fun M ↦ if M ∈ matchingsFinset H hE then (matchingCount H hE : ℝ≥0∞)⁻¹ else 0)
        (matchingsFinset H hE)
        (by
          have hpos : matchingCount H hE ≠ 0 :=
            (Nat.succ_le_iff.mp (one_le_matchingCount H hE)).ne'
          trans ∑ _M ∈ matchingsFinset H hE, (matchingCount H hE : ℝ≥0∞)⁻¹
          · exact Finset.sum_congr rfl fun M hM ↦ by simp [hM]
          · rw [Finset.sum_const, nsmul_eq_mul, ← matchingCount_def]
            exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _))
        (fun _ hM ↦ by simp [hM]) := rfl

/-- Pointwise evaluation of `SetHypergraph.matchingUniformPMF`. -/
@[simp, grind =] theorem matchingUniformPMF_apply (H : Hypergraph V) (hE : E(H).Finite)
    (M : Finset (Set V)) :
    matchingUniformPMF H hE M = by
      classical
      exact if M ∈ matchingsFinset H hE then (matchingCount H hE : ℝ≥0∞)⁻¹ else 0 := by
  classical rw [matchingUniformPMF_def, PMF.ofFinset_apply]

/-- The uniform probability measure on matchings of a finite-edge `Hypergraph V`. -/
noncomputable def matchingUniformMeasure (H : Hypergraph V) (hE : E(H).Finite) :
    Measure (Finset (Set V)) := (matchingUniformPMF H hE).toMeasure

/-- Definitional unfolding of `Papers.arxiv_2609_26133.SetHypergraph.matchingUniformMeasure`. -/
lemma matchingUniformMeasure_def (H : Hypergraph V) (hE : E(H).Finite) :
    matchingUniformMeasure H hE = (matchingUniformPMF H hE).toMeasure := rfl

/-- `matchingUniformMeasure H hE` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureMatchingUniformMeasure (H : Hypergraph V) (hE : E(H).Finite) :
    IsProbabilityMeasure (matchingUniformMeasure H hE) := PMF.toMeasure.isProbabilityMeasure _

/-- A vertex `v : V` is **covered by** `M : Finset (Set V)` if `v ∈ e` for some `e ∈ M`. -/
def isCoveredBy (M : Finset (Set V)) (v : V) : Prop := ∃ e ∈ M, v ∈ e

/-- Definitional unfolding of `Papers.arxiv_2609_26133.SetHypergraph.isCoveredBy`. -/
lemma isCoveredBy_def (M : Finset (Set V)) (v : V) :
    isCoveredBy M v ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

/-- Characterization of `Papers.arxiv_2609_26133.SetHypergraph.isCoveredBy`. -/
@[simp, grind =] theorem isCoveredBy_iff {M : Finset (Set V)} {v : V} :
    isCoveredBy M v ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

/-- The **vacancy probability** `q_H(v)` for a finite-edge `Hypergraph V`. -/
noncomputable def vacancyProb (H : Hypergraph V) (hE : E(H).Finite) (v : V) : ℝ :=
  (matchingUniformMeasure H hE).real {M | ¬ isCoveredBy M v}

/-- Definitional unfolding of `Papers.arxiv_2609_26133.SetHypergraph.vacancyProb`. -/
lemma vacancyProb_def (H : Hypergraph V) (hE : E(H).Finite) (v : V) :
    vacancyProb H hE v = (matchingUniformMeasure H hE).real {M | ¬ isCoveredBy M v} := rfl

/-- Combinatorial ratio formula for `SetHypergraph.vacancyProb`. -/
theorem vacancyProb_eq_card_div (H : Hypergraph V) (hE : E(H).Finite) (v : V) :
    vacancyProb H hE v =
      by classical exact
        (#((matchingsFinset H hE).filter fun M ↦ ∀ e ∈ M, v ∉ e) : ℝ) /
          (matchingCount H hE : ℝ) := by
  classical
  let inc : Finset (Set V) := hE.toFinset.filter (v ∈ ·)
  let t : Set (Finset (Set V)) := {M | ∀ e ∈ inc, e ∉ M}
  have ht : MeasurableSet t := by
    rw [show t = ⋂ e ∈ inc, {M | e ∉ M} by ext M; simp [t]]
    exact inc.measurableSet_biInter fun e _ ↦ measurableSet_notMem_finset e
  have hst : {M | ∀ e ∈ M, v ∉ e} ⊆ t := fun M hM e he heM ↦ hM e heM (Finset.mem_filter.mp he).2
  have hsupp :
      t ∩ (matchingsFinset H hE : Set (Finset (Set V))) ⊆ {M | ∀ e ∈ M, v ∉ e} := by
    rintro M ⟨hMt, hMM⟩ e heM hve
    have hMsub := (mem_matchingsFinset_iff.mp (Finset.mem_coe.mp hMM)).1
    exact hMt e (Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset hE).mpr (hMsub (Finset.mem_coe.mpr heM)), hve⟩) heM
  have hp_mem : ∀ M ∈ matchingsFinset H hE,
      matchingUniformPMF H hE M = (#(matchingsFinset H hE) : ℝ≥0∞)⁻¹ := fun M hM ↦ by
    rw [matchingUniformPMF_apply, ite_eq_left_iff.mpr fun h ↦ (h hM).elim, matchingCount_def]
  have hp_not : ∀ M ∉ matchingsFinset H hE, matchingUniformPMF H hE M = 0 := fun M hM ↦ by
    rw [matchingUniformPMF_apply, ite_eq_right_iff.mpr fun h ↦ (hM h).elim]
  have hsup_eq : (matchingUniformPMF H hE).support =
      (matchingsFinset H hE : Set (Finset (Set V))) := by
    ext M; simp only [PMF.mem_support_iff, Finset.mem_coe]
    by_cases hM : M ∈ matchingsFinset H hE
    · simp [hp_mem M hM, hM, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]
    · simp [hp_not M hM, hM]
  rw [vacancyProb_def, show {M | ¬ isCoveredBy M v} = {M | ∀ e ∈ M, v ∉ e} by
      ext M; simp [isCoveredBy_iff],
    Measure.real, matchingUniformMeasure_def,
    uniformPMF_toMeasure_eq_of_superset (matchingsFinset H hE) (matchingUniformPMF H hE)
      (fun M ↦ ∀ e ∈ M, v ∉ e) hp_mem hp_not hsup_eq hst ht hsupp,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, matchingCount_def]

/-- Every vacancy probability on a finite-edge hypergraph is nonnegative. -/
theorem vacancyProb_nonneg (H : Hypergraph V) (hE : E(H).Finite) (v : V) :
    0 ≤ vacancyProb H hE v := measureReal_nonneg

/-- Every vacancy probability on a finite-edge hypergraph is at most `1`. -/
theorem vacancyProb_le_one (H : Hypergraph V) (hE : E(H).Finite) (v : V) :
    vacancyProb H hE v ≤ 1 := measureReal_le_one

/-- **Universal pointwise lower bound** for any finite-edge
hypergraph `H : Hypergraph V` (no uniformity, regularity, or linearity assumed). -/
theorem vacancyProb_ge_inv_degree_add_one (H : Hypergraph V) (hE : E(H).Finite) (v : V) :
    1 / ((H.degree v : ℝ) + 1) ≤ vacancyProb H hE v := by
  classical
  rw [vacancyProb_eq_card_div]
  have hinc_fin : (H.incEdges v).Finite := hE.subset (H.incEdges_subset_edgeSet v)
  have hdeg_eq : #(hE.toFinset.filter (v ∈ ·)) = H.degree v := by
    rw [degree_def, Set.ncard_eq_toFinset_card _ hinc_fin]; congr 1; ext e; simp [incEdges_def]
  have hle : matchingCount H hE ≤
      (H.degree v + 1) * #((matchingsFinset H hE).filter fun M ↦ ∀ e ∈ M, v ∉ e) := by
    rw [matchingCount_def, ← hdeg_eq]
    refine card_matchings_le_deg_add_one_mul_uncovered hE.toFinset (matchingsFinset H hE)
      (fun e ↦ v ∈ e) Disjoint (fun M ↦ ?_) fun e f hve hvf hdisj ↦
        Set.disjoint_left.mp hdisj hve hvf
    rw [mem_matchingsFinset_iff, isMatching_iff, Finset.subset_iff]
    simp only [Set.subset_def, Finset.mem_coe, Set.Finite.mem_toFinset]
  have hpos_m : (0 : ℝ) < (matchingCount H hE : ℝ) := by
    exact_mod_cast one_le_matchingCount H hE
  have hpos_d : (0 : ℝ) < (H.degree v : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hpos_d hpos_m, one_mul, mul_comm]; exact_mod_cast hle

end GeneralHypergraphMatchings

end SetHypergraph

/-! ### 5. Concrete Fano Plane Example, Disjoint Unions, and Uncovered Edge Identity -/

section FanoExample

private lemma fanoHypergraph_not_disjoint_edges {e₁ e₂ : Finset (Fin 7)}
    (he₁ : e₁ ∈ fanoHypergraph.edges) (he₂ : e₂ ∈ fanoHypergraph.edges) : ¬ Disjoint e₁ e₂ := by
  intro hdisj; by_cases heq : e₁ = e₂
  · subst heq
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [fanoHypergraph.edge_card e₁ he₁]; decide)
    exact Finset.disjoint_left.mp hdisj hv hv
  · let rest : Finset (Finset (Fin 7)) := fanoHypergraph.edges \ {e₁, e₂}
    have hcard_rest : #rest = 5 := by
      have hsub : {e₁, e₂} ⊆ fanoHypergraph.edges := fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | h
        · exact he₁
        · rw [Finset.mem_singleton.mp h]; exact he₂
      rw [Finset.card_sdiff_of_subset hsub, card_edges_fanoHypergraph, Finset.card_pair heq]
    let φ : rest ≃ Fin 5 := rest.equivFinOfCardEq hcard_rest
    let c : Finset (Fin 7) → ℕ := fun e ↦ if he : e ∈ rest then (φ ⟨e, he⟩).1 + 1 else 0
    have hcol : fanoHypergraph.IsEdgeColorable 6 := by
      refine ⟨c, fun e he ↦ ?_, fun f₁ hf₁ f₂ hf₂ hne hnd hEq ↦ ?_⟩
      · dsimp only [c]; split_ifs with hr
        · exact Nat.succ_lt_succ (φ ⟨e, hr⟩).2
        · decide
      · dsimp only [c] at hEq
        by_cases hr₁ : f₁ ∈ rest <;> by_cases hr₂ : f₂ ∈ rest
        · simp only [hr₁, hr₂, ↓reduceDIte] at hEq
          exact hne (congrArg Subtype.val (φ.injective (Fin.ext (Nat.succ_inj.mp hEq))))
        · simp [hr₁, hr₂] at hEq
        · simp [hr₁, hr₂] at hEq
        · dsimp only [rest] at hr₁ hr₂
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_and,
            not_not] at hr₁ hr₂
          rcases hr₁ hf₁ with rfl | rfl <;> rcases hr₂ hf₂ with rfl | rfl
          · exact hne rfl
          · exact hnd hdisj
          · exact hnd hdisj.symm
          · exact hne rfl
    have hle6 : fanoHypergraph.chromaticIndex ≤ 6 := chromaticIndex_le_iff.mpr hcol
    rw [chromaticIndex_fanoHypergraph] at hle6; omega

private lemma matchingsFinset_fanoHypergraph :
    matchingsFinset fanoHypergraph = insert ∅ (fanoHypergraph.edges.image ({·})) := by
  ext M; simp only [mem_matchingsFinset_iff, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hME, hdisj⟩; by_cases hM : M = ∅
    · exact Or.inl hM
    · obtain ⟨e, heM⟩ := Finset.nonempty_iff_ne_empty.mpr hM
      have hMe : M = {e} := Finset.ext fun f ↦
        ⟨fun hfM ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦
          fanoHypergraph_not_disjoint_edges (hME hfM) (hME heM) (hdisj hfM heM hne)),
        fun hf ↦ by rw [Finset.mem_singleton.mp hf]; exact heM⟩
      exact Or.inr ⟨e, hME heM, hMe.symm⟩
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact ⟨Finset.empty_subset _, by simp⟩
    · exact ⟨Finset.singleton_subset_iff.mpr he, by simp⟩

/-- The Fano plane has `Z(fanoHypergraph) = 8` matchings. -/
theorem matchingCount_fanoHypergraph : matchingCount fanoHypergraph = 8 := by
  rw [matchingCount_def, matchingsFinset_fanoHypergraph,
    Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h),
    card_edges_fanoHypergraph]

/-- The expected matching cardinality of `fanoHypergraph` equals `7 / 8`. -/
theorem expected_card_matching_fanoHypergraph :
    ∫ M, (#M : ℝ) ∂matchingUniformMeasure fanoHypergraph = 7 / 8 := by
  rw [expected_card_matching_eq_sum, matchingsFinset_fanoHypergraph,
    Finset.sum_insert (by simp), Finset.card_empty, Nat.cast_zero, zero_add,
    Finset.sum_image (f := fun M ↦ (#M : ℝ)) (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  simp_rw [Finset.card_singleton, Nat.cast_one]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_edges_fanoHypergraph,
    matchingCount_fanoHypergraph]
  norm_num

/-- Every vertex of `fanoHypergraph` has vacancy probability `5 / 8`. -/
theorem vacancyProb_fanoHypergraph (v : Fin 7) : vacancyProb fanoHypergraph v = 5 / 8 := by
  rw [vacancyProb_eq_card_div, matchingCount_fanoHypergraph, Finset.filter_congr_decidable]
  have hfilt : (matchingsFinset fanoHypergraph).filter (fun M ↦ ∀ e ∈ M, v ∉ e) =
      insert ∅ ((fanoHypergraph.edges.filter (v ∉ ·)).image ({·})) := by
    ext M; rw [Finset.mem_filter, matchingsFinset_fanoHypergraph]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | ⟨e, he, rfl⟩, hunc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e, ⟨he, hunc e (Finset.mem_singleton_self e)⟩, rfl⟩
    · rintro (rfl | ⟨e, ⟨he, hv⟩, rfl⟩)
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr ⟨e, he, rfl⟩, fun f hf ↦ by rw [Finset.mem_singleton.mp hf]; exact hv⟩
  have hpart : #(fanoHypergraph.edges.filter (v ∈ ·)) +
      #(fanoHypergraph.edges.filter (v ∉ ·)) = #fanoHypergraph.edges :=
    Finset.card_filter_add_card_filter_not (v ∈ ·)
  have hinc : #(fanoHypergraph.edges.filter (v ∈ ·)) = 3 := by
    rw [← incEdges_def, ← degree_def]; exact degree_fanoHypergraph v
  rw [show (matchingsFinset fanoHypergraph).filter (fun M ↦ ∀ e ∈ M, v ∉ e) =
      insert ∅ ((fanoHypergraph.edges.filter (v ∉ ·)).image ({·})) from hfilt,
    Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h)]
  have h4 : #(fanoHypergraph.edges.filter (v ∉ ·)) = 4 := by
    rw [hinc, card_edges_fanoHypergraph] at hpart; omega
  rw [h4]; norm_num

/-- The average vacancy of `fanoHypergraph` equals `5 / 8`. -/
theorem avgVacancy_fanoHypergraph : avgVacancy fanoHypergraph = 5 / 8 := by
  rw [avgVacancy_def]
  simp_rw [vacancyProb_fanoHypergraph, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

end FanoExample

section DisjointUnion

variable {ι : Type*} [Fintype ι] {k : ℕ} {V : ι → Type*}

/-- Finite indexed disjoint union `\bigsqcup_{i ∈ ι} H_i` on `(i : ι) × V i`. -/
noncomputable def sigmaUniformHypergraph (k : ℕ) (H : ∀ i, UniformHypergraph k (V i)) :
    UniformHypergraph k ((i : ι) × V i) where
  edges := by
    classical exact Finset.univ.biUnion fun i ↦
      (H i).edges.map (Finset.mapEmbedding ⟨Sigma.mk i, sigma_mk_injective⟩).toEmbedding
  edge_card e he := by
    classical
    rcases Finset.mem_biUnion.mp he with ⟨i, _, he'⟩
    rcases Finset.mem_map.mp he' with ⟨e₀, he₀, rfl⟩
    simp [(H i).edge_card e₀ he₀]

/-- Definitional unfolding of `Papers.arxiv_2609_26133.sigmaUniformHypergraph`. -/
lemma sigmaUniformHypergraph_def (k : ℕ) (H : ∀ i, UniformHypergraph k (V i)) :
    sigmaUniformHypergraph k H =
      ⟨by classical exact Finset.univ.biUnion fun i ↦
        (H i).edges.map (Finset.mapEmbedding ⟨Sigma.mk i, sigma_mk_injective⟩).toEmbedding,
      fun e he ↦ by
        classical
        rcases Finset.mem_biUnion.mp he with ⟨i, _, he'⟩
        rcases Finset.mem_map.mp he' with ⟨e₀, he₀, rfl⟩
        simp [(H i).edge_card e₀ he₀]⟩ := rfl

/-- Membership characterization for `(sigmaUniformHypergraph k H).edges`. -/
@[simp, grind =] theorem mem_edges_sigmaUniformHypergraph_iff
    {H : ∀ i, UniformHypergraph k (V i)} {e : Finset ((i : ι) × V i)} :
    e ∈ (sigmaUniformHypergraph k H).edges ↔
      ∃ (i : ι) (e₀ : Finset (V i)), e₀ ∈ (H i).edges ∧
        e₀.map ⟨Sigma.mk i, sigma_mk_injective⟩ = e := by
  classical simp [sigmaUniformHypergraph_def]

/-- Disjoint unions of linear `k`-uniform hypergraphs are linear. -/
theorem isLinear_sigmaUniformHypergraph [DecidableEq ι] [∀ i, DecidableEq (V i)]
    {H : ∀ i, UniformHypergraph k (V i)} (hlin : ∀ i, (H i).IsLinear) :
    (sigmaUniformHypergraph k H).IsLinear := by
  rw [isLinear_iff]; intro e₁ he₁ e₂ he₂ hne
  obtain ⟨i₁, f₁, hf₁, rfl⟩ := mem_edges_sigmaUniformHypergraph_iff.mp he₁
  obtain ⟨i₂, f₂, hf₂, rfl⟩ := mem_edges_sigmaUniformHypergraph_iff.mp he₂
  by_cases hi : i₁ = i₂
  · subst hi
    have hne' : f₁ ≠ f₂ := fun h ↦ hne (congrArg (·.map ⟨Sigma.mk i₁, sigma_mk_injective⟩) h)
    have hinter : (f₁.map ⟨Sigma.mk i₁, sigma_mk_injective⟩) ∩
        (f₂.map ⟨Sigma.mk i₁, sigma_mk_injective⟩) =
        (f₁ ∩ f₂).map ⟨Sigma.mk i₁, sigma_mk_injective⟩ := by
      ext ⟨j, v⟩; simp only [Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨?_, fun ⟨a, ha, ha_eq⟩ ↦ ⟨⟨a, ha.1, ha_eq⟩, ⟨a, ha.2, ha_eq⟩⟩⟩
      rintro ⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩⟩; cases ha_eq; cases hb_eq; exact ⟨a, ⟨ha, hb⟩, rfl⟩
    rw [hinter, Finset.card_map]; exact hlin i₁ hf₁ hf₂ hne'
  · have hdisj : Disjoint (f₁.map ⟨Sigma.mk i₁, sigma_mk_injective⟩)
        (f₂.map ⟨Sigma.mk i₂, sigma_mk_injective⟩) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_map.mp h1 with ⟨a, _, ha⟩; rcases Finset.mem_map.mp h2 with ⟨b, _, hb⟩
      exact hi ((congrArg Sigma.fst ha).trans (congrArg Sigma.fst hb).symm)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]; omega

/-- Vertex degrees in `sigmaUniformHypergraph k H` equal the component degrees. -/
@[simp] theorem degree_sigmaUniformHypergraph [DecidableEq ι] [∀ i, DecidableEq (V i)]
    (H : ∀ i, UniformHypergraph k (V i)) (i : ι) (v : V i) :
    (sigmaUniformHypergraph k H).degree ⟨i, v⟩ = (H i).degree v := by
  rw [degree_def, degree_def]
  refine Finset.card_bij (fun e _ ↦
      Finset.preimage e (Sigma.mk i) (sigma_mk_injective.injOn)) ?_ ?_ ?_
  · intro e he; rcases mem_incEdges_iff.mp he with ⟨heE, hv⟩
    rcases mem_edges_sigmaUniformHypergraph_iff.mp heE with ⟨j, e₀, he₀, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨w, hw, hw_eq⟩; cases hw_eq
    rw [show (e₀.map ⟨Sigma.mk _, sigma_mk_injective⟩).preimage
      (Sigma.mk _) (sigma_mk_injective.injOn) = e₀ by ext x; simp]
    exact mem_incEdges_iff.mpr ⟨he₀, hw⟩
  · intro e₁ he₁ e₂ he₂ hEq
    rcases mem_edges_sigmaUniformHypergraph_iff.mp (mem_incEdges_iff.mp he₁).1 with
      ⟨j₁, e₀₁, _, rfl⟩
    rcases mem_edges_sigmaUniformHypergraph_iff.mp (mem_incEdges_iff.mp he₂).1 with
      ⟨j₂, e₀₂, _, rfl⟩
    rcases Finset.mem_map.mp (mem_incEdges_iff.mp he₁).2 with ⟨_, _, hw₁⟩
    rcases Finset.mem_map.mp (mem_incEdges_iff.mp he₂).2 with ⟨_, _, hw₂⟩
    cases hw₁; cases hw₂
    rw [show (e₀₁.map ⟨Sigma.mk i, sigma_mk_injective⟩).preimage
        (Sigma.mk i) (sigma_mk_injective.injOn) = e₀₁ by ext x; simp,
      show (e₀₂.map ⟨Sigma.mk i, sigma_mk_injective⟩).preimage
        (Sigma.mk i) (sigma_mk_injective.injOn) = e₀₂ by ext x; simp] at hEq
    rw [hEq]
  · intro e₀ he₀; rcases mem_incEdges_iff.mp he₀ with ⟨he₀E, hv⟩
    refine ⟨e₀.map ⟨Sigma.mk i, sigma_mk_injective⟩,
      mem_incEdges_iff.mpr ⟨mem_edges_sigmaUniformHypergraph_iff.mpr ⟨i, e₀, he₀E, rfl⟩,
        Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩, by ext x; simp⟩

/-- Disjoint unions of `d`-regular `k`-uniform hypergraphs are `d`-regular. -/
theorem forall_degree_eq_sigmaUniformHypergraph [DecidableEq ι] [∀ i, DecidableEq (V i)]
    {H : ∀ i, UniformHypergraph k (V i)} {d : ℕ} (hreg : ∀ i v, (H i).degree v = d) :
    ∀ p : (i : ι) × V i, (sigmaUniformHypergraph k H).degree p = d := fun ⟨i, v⟩ ↦ by
  rw [degree_sigmaUniformHypergraph, hreg]

/-- For `1 ≤ k`, matchings of `sigmaUniformHypergraph k H` biject with componentwise families of
matchings `Fintype.piFinset fun i ↦ matchingsFinset (H i)`. -/
noncomputable def sigmaMatchingsEquiv [DecidableEq ι] [∀ i, DecidableEq (V i)]
    (hk : 1 ≤ k) (H : ∀ i, UniformHypergraph k (V i)) :
    ↥(matchingsFinset (sigmaUniformHypergraph k H)) ≃
      ↥(Fintype.piFinset fun i ↦ matchingsFinset (H i)) where
  toFun M :=
    ⟨fun i ↦ (H i).edges.filter fun e₀ ↦ e₀.map ⟨Sigma.mk i, sigma_mk_injective⟩ ∈ M.1, by
      rw [Fintype.mem_piFinset]; intro i
      refine mem_matchingsFinset_iff.mpr ⟨Finset.filter_subset _ _, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      have hdisj := (mem_matchingsFinset_iff.mp M.2).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
        fun h ↦ hne ((Finset.mapEmbedding ⟨Sigma.mk i, sigma_mk_injective⟩).injective h)
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_map_of_mem _ hv₁)
          (Finset.mem_map_of_mem _ hv₂)⟩
  invFun g :=
    ⟨Finset.univ.biUnion fun i ↦
        (g.1 i).map (Finset.mapEmbedding ⟨Sigma.mk i, sigma_mk_injective⟩).toEmbedding, by
      have hg := Fintype.mem_piFinset.mp g.2
      refine mem_matchingsFinset_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · rcases Finset.mem_biUnion.mp he with ⟨i, _, he'⟩
        rcases Finset.mem_map.mp he' with ⟨e₀, he₀, rfl⟩
        exact mem_edges_sigmaUniformHypergraph_iff.mpr
          ⟨i, e₀, (mem_matchingsFinset_iff.mp (hg i)).1 he₀, rfl⟩
      · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp he₁) with ⟨i₁, _, he₁'⟩
        rcases Finset.mem_map.mp he₁' with ⟨f₁, hf₁, rfl⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp he₂) with ⟨i₂, _, he₂'⟩
        rcases Finset.mem_map.mp he₂' with ⟨f₂, hf₂, rfl⟩
        by_cases hi : i₁ = i₂
        · subst hi
          have hne' : f₁ ≠ f₂ := fun h ↦ hne (congrArg (·.map ⟨Sigma.mk i₁, sigma_mk_injective⟩) h)
          have hdisj := (mem_matchingsFinset_iff.mp (hg i₁)).2 hf₁ hf₂ hne'
          refine Finset.disjoint_left.mpr fun p hv₁ hv₂ ↦ ?_
          rcases Finset.mem_map.mp hv₁ with ⟨a, ha, ha_eq⟩
          rcases Finset.mem_map.mp hv₂ with ⟨b, hb, hb_eq⟩
          cases ha_eq; cases hb_eq; exact Finset.disjoint_left.mp hdisj ha hb
        · refine Finset.disjoint_left.mpr fun p hv₁ hv₂ ↦ ?_
          rcases Finset.mem_map.mp hv₁ with ⟨a, _, ha_eq⟩
          rcases Finset.mem_map.mp hv₂ with ⟨b, _, hb_eq⟩
          exact hi ((congrArg Sigma.fst ha_eq).trans (congrArg Sigma.fst hb_eq).symm)⟩
  left_inv M := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_filter]
    constructor
    · rintro ⟨i, e₀, ⟨_, he₀M⟩, he₀_eq⟩
      change e₀.map ⟨Sigma.mk i, sigma_mk_injective⟩ = e at he₀_eq
      exact he₀_eq ▸ he₀M
    · intro heM
      rcases mem_edges_sigmaUniformHypergraph_iff.mp ((mem_matchingsFinset_iff.mp M.2).1 heM) with
        ⟨i, e₀, he₀E, rfl⟩
      exact ⟨i, e₀, ⟨he₀E, heM⟩, rfl⟩
  right_inv g := by
    ext i e₀; have hg := Fintype.mem_piFinset.mp g.2
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨he₀E, j, f, hfg, hmap⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(H i).edge_card e₀ he₀E]; omega)
      have hv_mem : (⟨i, v⟩ : (l : ι) × V l) ∈ f.map ⟨Sigma.mk j, sigma_mk_injective⟩ := by
        change (⟨i, v⟩ : (l : ι) × V l) ∈
          (Finset.mapEmbedding ⟨Sigma.mk j, sigma_mk_injective⟩).toEmbedding f
        rw [hmap]; exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
      rcases Finset.mem_map.mp hv_mem with ⟨w, _, hw_eq⟩
      have hj : j = i := congrArg Sigma.fst hw_eq; subst hj
      exact ((Finset.mapEmbedding ⟨Sigma.mk j, sigma_mk_injective⟩).injective hmap) ▸ hfg
    · intro he₀g; exact ⟨(mem_matchingsFinset_iff.mp (hg i)).1 he₀g, i, e₀, he₀g, rfl⟩

/-- Forward evaluation of `sigmaMatchingsEquiv`. -/
@[simp] theorem sigmaMatchingsEquiv_apply [DecidableEq ι] [∀ i, DecidableEq (V i)]
    (hk : 1 ≤ k) (H : ∀ i, UniformHypergraph k (V i))
    (M : ↥(matchingsFinset (sigmaUniformHypergraph k H))) (i : ι) :
    (sigmaMatchingsEquiv hk H M).1 i =
      (H i).edges.filter fun e₀ ↦ e₀.map ⟨Sigma.mk i, sigma_mk_injective⟩ ∈ M.1 := rfl

/-- Inverse evaluation of `sigmaMatchingsEquiv`. -/
@[simp] theorem sigmaMatchingsEquiv_symm_apply [DecidableEq ι] [∀ i, DecidableEq (V i)]
    (hk : 1 ≤ k) (H : ∀ i, UniformHypergraph k (V i))
    (g : ↥(Fintype.piFinset fun i ↦ matchingsFinset (H i))) :
    ((sigmaMatchingsEquiv hk H).symm g).1 = Finset.univ.biUnion fun i ↦
      (g.1 i).map (Finset.mapEmbedding ⟨Sigma.mk i, sigma_mk_injective⟩).toEmbedding := rfl

/-- Multiplicativity of the matching partition function under finite disjoint union (`1 ≤ k`). -/
theorem matchingCount_sigmaUniformHypergraph (hk : 1 ≤ k) (H : ∀ i, UniformHypergraph k (V i)) :
    matchingCount (sigmaUniformHypergraph k H) = ∏ i : ι, matchingCount (H i) := by
  classical
  rw [matchingCount_def]
  have hcard := Fintype.card_congr (sigmaMatchingsEquiv hk H)
  rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_piFinset] at hcard
  refine hcard.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  exact (matchingCount_def (H i)).symm

/-- Vertex vacancy probabilities are invariant under finite disjoint union. -/
theorem vacancyProb_sigmaUniformHypergraph (H : ∀ i, UniformHypergraph k (V i)) (i : ι)
    (v : V i) :
    vacancyProb (sigmaUniformHypergraph k H) ⟨i, v⟩ = vacancyProb (H i) v := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hunc_sig : (matchingsFinset (sigmaUniformHypergraph 0 H)).filter
        (fun M ↦ ∀ e ∈ M, (⟨i, v⟩ : (j : ι) × V j) ∉ e) =
        matchingsFinset (sigmaUniformHypergraph 0 H) := by
      ext M; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hM e he hmem
      rw [Finset.card_eq_zero.mp ((sigmaUniformHypergraph 0 H).edge_card e
        ((mem_matchingsFinset_iff.mp hM).1 he))] at hmem
      exact Finset.notMem_empty _ hmem
    have hunc_i : (matchingsFinset (H i)).filter (fun M ↦ ∀ e ∈ M, v ∉ e) =
        matchingsFinset (H i) := by
      ext M; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hM e he hmem
      rw [Finset.card_eq_zero.mp ((H i).edge_card e ((mem_matchingsFinset_iff.mp hM).1 he))]
        at hmem
      exact Finset.notMem_empty _ hmem
    rw [vacancyProb_eq_card_div, vacancyProb_eq_card_div, hunc_sig, hunc_i,
      ← matchingCount_def, ← matchingCount_def,
      div_self (Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp
        (one_le_matchingCount (sigmaUniformHypergraph 0 H))).ne'),
      div_self (Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp (one_le_matchingCount (H i))).ne')]
  · rw [vacancyProb_eq_card_div, vacancyProb_eq_card_div,
      matchingCount_sigmaUniformHypergraph hk H, Nat.cast_prod]
    let ebij := sigmaMatchingsEquiv hk H
    let target := Function.update (fun j : ι ↦ matchingsFinset (H j)) i
      ((matchingsFinset (H i)).filter fun M ↦ ∀ e ∈ M, v ∉ e)
    have hfilt_card :
        #((matchingsFinset (sigmaUniformHypergraph k H)).filter
            fun M ↦ ∀ e ∈ M, (⟨i, v⟩ : (j : ι) × V j) ∉ e) = #(Fintype.piFinset target) := by
      refine Finset.card_bij (fun M hM ↦ (ebij ⟨M, (Finset.mem_filter.mp hM).1⟩).1)
        (fun M hM ↦ ?_) (fun M₁ hM₁ M₂ hM₂ hEq ↦ ?_) (fun g hg ↦ ?_)
      · rw [Fintype.mem_piFinset]; intro j; by_cases hj : j = i
        · subst hj; simp only [target, Function.update_self, Finset.mem_filter]
          exact ⟨(Fintype.mem_piFinset.mp (ebij ⟨M, (Finset.mem_filter.mp hM).1⟩).2) j,
            fun e he hve ↦ (Finset.mem_filter.mp hM).2 _ (Finset.mem_filter.mp he).2
              (Finset.mem_map.mpr ⟨v, hve, rfl⟩)⟩
        · simp only [target, Function.update_of_ne hj]
          exact Fintype.mem_piFinset.mp (ebij ⟨M, (Finset.mem_filter.mp hM).1⟩).2 j
      · exact congrArg Subtype.val (ebij.injective (Subtype.ext hEq))
      · have hg_pi : g ∈ Fintype.piFinset fun j ↦ matchingsFinset (H j) := by
          rw [Fintype.mem_piFinset] at hg ⊢; intro j; specialize hg j
          by_cases hj : j = i
          · subst hj; simp only [target, Function.update_self, Finset.mem_filter] at hg; exact hg.1
          · simpa [target, hj] using hg
        refine ⟨(ebij.symm ⟨g, hg_pi⟩).1, Finset.mem_filter.mpr
          ⟨(ebij.symm ⟨g, hg_pi⟩).2, fun e heM hve ↦ ?_⟩,
          congrArg Subtype.val (ebij.apply_symm_apply ⟨g, hg_pi⟩)⟩
        rcases Finset.mem_biUnion.mp heM with ⟨j, _, he'⟩
        rcases Finset.mem_map.mp he' with ⟨e₀, he₀g, rfl⟩
        rcases Finset.mem_map.mp hve with ⟨w, hw, hw_eq⟩
        obtain rfl : j = i := congrArg Sigma.fst hw_eq
        obtain rfl : w = v := sigma_mk_injective hw_eq
        have hgi := Fintype.mem_piFinset.mp hg j
        simp only [target, Function.update_self, Finset.mem_filter] at hgi
        exact hgi.2 e₀ he₀g hw
    rw [hfilt_card, Fintype.card_piFinset]
    have hprod_split : (∏ j : ι, #(target j)) =
        #((matchingsFinset (H i)).filter fun M ↦ ∀ e ∈ M, v ∉ e) *
          ∏ j : {j : ι // j ≠ i}, #(matchingsFinset (H j.1)) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]; simp only [target, Function.update_self]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.2])
    have hcount_split : (∏ j : ι, (matchingCount (H j) : ℝ)) =
        (matchingCount (H i) : ℝ) * ∏ j : {j : ι // j ≠ i}, (matchingCount (H j.1) : ℝ) :=
      Fintype.prod_eq_mul_prod_subtype_ne (fun j ↦ (matchingCount (H j) : ℝ)) i
    have hprod_ne : (∏ j : {j : ι // j ≠ i}, (matchingCount (H j.1) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp (one_le_matchingCount (H j.1))).ne'
    have hnat_eq : (∏ j : {j : ι // j ≠ i}, (#(matchingsFinset (H j.1)) : ℝ)) =
        ∏ j : {j : ι // j ≠ i}, (matchingCount (H j.1) : ℝ) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [matchingCount_def (H j.1)]
    rw [hprod_split, Nat.cast_mul, Nat.cast_prod, hnat_eq, hcount_split,
      mul_div_mul_right _ _ hprod_ne]

/-- Average vacancy of a finite disjoint union equals the vertex-weighted average of component
average vacancies. -/
theorem avgVacancy_sigmaUniformHypergraph [∀ i, Fintype (V i)]
    (H : ∀ i, UniformHypergraph k (V i)) :
    avgVacancy (sigmaUniformHypergraph k H) =
      (∑ i : ι, (Fintype.card (V i) : ℝ) * avgVacancy (H i)) /
        (∑ i : ι, (Fintype.card (V i) : ℝ)) := by
  rw [avgVacancy_def, Fintype.card_sigma, Nat.cast_sum, Fintype.sum_sigma]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum_i : ∑ v : V i, vacancyProb (sigmaUniformHypergraph k H) ⟨i, v⟩ =
      ∑ v : V i, vacancyProb (H i) v :=
    Finset.sum_congr rfl fun v _ ↦ vacancyProb_sigmaUniformHypergraph H i v
  rw [hsum_i, avgVacancy_def]
  by_cases hVi : Fintype.card (V i) = 0
  · have : IsEmpty (V i) := Fintype.card_eq_zero_iff.mp hVi; simp
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hVi)]

end DisjointUnion

section UncoveredInducedEdgeIdentity

variable {k : ℕ} {V : Type*}

/-- Combinatorial double-counting identity: for `1 ≤ k`, summing the number of
edges contained in the uncovered vertex set over all matchings `M ∈ matchingsFinset H` equals
`∑ M ∈ matchingsFinset H, #M`. -/
theorem sum_card_uncovered_edges_eq_sum_card_matching [DecidableEq V]
    (H : UniformHypergraph k V) (hk : 1 ≤ k) :
    ∑ M ∈ matchingsFinset H, #(H.edges.filter fun e ↦ ∀ v ∈ e, ∀ f ∈ M, v ∉ f) =
      ∑ M ∈ matchingsFinset H, #M := by
  have h1 : (∑ M ∈ matchingsFinset H,
        #(H.edges.filter fun e ↦ ∀ v ∈ e, ∀ f ∈ M, v ∉ f)) =
      #((matchingsFinset H ×ˢ H.edges).filter fun p ↦ ∀ v ∈ p.2, ∀ f ∈ p.1, v ∉ f) := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun M _ ↦ Finset.card_filter _ _
  have h2 : (∑ M ∈ matchingsFinset H, #M) =
      #((matchingsFinset H ×ˢ H.edges).filter fun p ↦ p.2 ∈ p.1) := by
    rw [Finset.card_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hME : M ⊆ H.edges := (mem_matchingsFinset_iff.mp hM).1
    rw [← Finset.card_filter]; exact congrArg Finset.card <| Finset.ext fun e ↦
      ⟨fun he ↦ Finset.mem_filter.mpr ⟨hME he, he⟩, fun he ↦ (Finset.mem_filter.mp he).2⟩
  rw [h1, h2]; refine Finset.card_bij (fun p _ ↦ (insert p.2 p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨M, e⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hp_prod, hunc⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hMM, heH⟩
    rcases mem_matchingsFinset_iff.mp hMM with ⟨hME, hdisj⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_matchingsFinset_iff.mpr
      ⟨Finset.insert_subset heH hME, ?_⟩, heH⟩, Finset.mem_insert_self e M⟩
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hdisj, fun f hf _ ↦ Finset.disjoint_left.mpr fun v hve hvf ↦ hunc v hve f hf hvf⟩
  · rintro ⟨M₁, e₁⟩ h₁ ⟨M₂, e₂⟩ h₂ hEq; obtain rfl : e₁ = e₂ := (Prod.mk.inj hEq).2
    have hnot₁ : e₁ ∉ M₁ := fun h ↦ by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp
        (by rw [H.edge_card e₁ (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2]; omega)
      exact (Finset.mem_filter.mp h₁).2 v hv e₁ h hv
    have hnot₂ : e₁ ∉ M₂ := fun h ↦ by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp
        (by rw [H.edge_card e₁ (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2]; omega)
      exact (Finset.mem_filter.mp h₂).2 v hv e₁ h hv
    have hM : M₁ = M₂ := by
      have := congrArg (·.erase e₁) (Prod.mk.inj hEq).1
      simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using this
    exact Prod.ext hM rfl
  · rintro ⟨N, e⟩ hN; rcases Finset.mem_filter.mp hN with ⟨hN_prod, heN⟩
    rcases Finset.mem_product.mp hN_prod with ⟨hNM, heH⟩
    rcases mem_matchingsFinset_iff.mp hNM with ⟨hNE, hdisj⟩
    refine ⟨(N.erase e, e), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_matchingsFinset_iff.mpr ⟨(Finset.erase_subset e N).trans hNE,
        hdisj.subset (Finset.coe_subset.mpr (Finset.erase_subset e N))⟩, heH⟩,
      fun v hve f hf hvf ↦ ?_⟩, Prod.ext (Finset.insert_erase heN) rfl⟩
    obtain ⟨hne, hfN⟩ := Finset.mem_erase.mp hf
    exact Finset.disjoint_left.mp (hdisj heN hfN hne.symm) hve hvf

/-- When `V` is countable, the count of edges contained in the uncovered vertex set is integrable
for `matchingUniformMeasure H`. -/
theorem integrable_uncoveredEdges_matchingUniformMeasure [Countable V] [DecidableEq V]
    (H : UniformHypergraph k V) :
    Integrable (fun M : Finset (Finset V) ↦
      (#(H.edges.filter fun e ↦ ∀ v ∈ e, ∀ f ∈ M, v ∉ f) : ℝ)) (matchingUniformMeasure H) :=
  integrable_matchingUniformMeasure H _

/-- **Uncovered induced edge identity** (Section 8): for `1 ≤ k` and a countable vertex type `V`,
`\mathbb{E}|\{e \in E(H) : e \subseteq U\}| = \mathbb{E}|M|`. -/
theorem expected_uncovered_edges_eq_expected_matching_card [Countable V] [DecidableEq V]
    (H : UniformHypergraph k V) (hk : 1 ≤ k) :
    ∫ M, (#(H.edges.filter fun e ↦ ∀ v ∈ e, ∀ f ∈ M, v ∉ f) : ℝ) ∂matchingUniformMeasure H =
      ∫ M, (#M : ℝ) ∂matchingUniformMeasure H := by
  rw [expected_card_matching_eq_sum, integral_matchingUniformMeasure_eq_sum]
  congr 1; exact_mod_cast sum_card_uncovered_edges_eq_sum_card_matching H hk

end UncoveredInducedEdgeIdentity

end Papers.arxiv_2609_26133
