module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanne Clelland, Kristopher Tapp, "Bonsai:
   A class of effective methods for independent sampling of graph partitions", arXiv:2603.18347,
   https://arxiv.org/abs/2603.18347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18347.BonsaiExact

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting Orders and the Exact Sampling Distribution of Algorithm 1 (Appendix A)

This module formalizes Appendix A (`S:A1`, lines 689–770) of Clelland and Tapp
(`arXiv:2603.18347`):

1. **Splitting orders (`IsSplittingOrder`, `splittingOrders`)**: represented canonically as
   laminar families of nonempty connected multi-districts from the root `P` down to singletons,
   automatically quotienting out the order of independent refinements (lines 716–718).
2. **Splits, collections, and quotient spanning tree counts** (`childrenOf`, `splitsOf`,
   `collectionsOf`, `nontrivialCollectionsOf`, `splitQuotientCount`).
3. **Proposition `P:P2`** (`bonsaiAllCutsProb_eq_splittingOrder_sum`, lines 732–738):
   for any exact-balance `k`-district plan `P` (`2 ≤ k`),
   `Prob(P) = (∏ D ∈ P, ST(D) / ST_+(G)) * ∑_{SO} (∏_A C(A)) (∏_S Ω(S))`.

## Main definitions

* `Papers.arxiv_2603_18347.IsSplittingOrder`, `Papers.arxiv_2603_18347.splittingOrders`
* `Papers.arxiv_2603_18347.childrenOf`, `Papers.arxiv_2603_18347.splitsOf`,
  `Papers.arxiv_2603_18347.collectionsOf`, `Papers.arxiv_2603_18347.nontrivialCollectionsOf`
* `Papers.arxiv_2603_18347.splitQuotientCount`

## Main results

* `Papers.arxiv_2603_18347.bonsaiAllCutsProb_eq_splittingOrder_sum` (Proposition `P:P2`)
-/

public section

namespace Papers.arxiv_2603_18347

/-! ### Laminar Splitting Orders, Splits, and Collections -/

section SplittingOrders

variable {V : Type*}

/-- A *splitting order* `F` of a district collection `P` (modulo the order in which independent
refinements occur, Appendix A lines 711–718) is a laminar family of nonempty subsets of `P`
containing the root `P` and every singleton `{D}` (`D ∈ P`), such that each collection induces a
connected subgraph of `G`. -/
structure IsSplittingOrder [DecidableEq V] (G : SimpleGraph V) (P : Finset (Finset V))
    (F : Finset (Finset (Finset V))) : Prop where
  /-- The root collection `P` belongs to `F`. -/
  mem_root : P ∈ F
  /-- Every collection in `F` is a subset of `P`. -/
  subset_root : ∀ S ∈ F, S ⊆ P
  /-- Every collection in `F` is nonempty. -/
  nonempty_mem : ∀ S ∈ F, S.Nonempty
  /-- Every singleton `{D}` (`D ∈ P`) belongs to `F`. -/
  singleton_mem : ∀ D ∈ P, ({D} : Finset (Finset V)) ∈ F
  /-- Every collection's union of districts induces a connected subgraph of `G`. -/
  connected_mem : ∀ S ∈ F, (G.induce ((S.biUnion id : Finset V) : Set V)).Connected
  /-- Laminarity: any two collections in `F` are comparable or disjoint. -/
  laminar : ∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ ∨ Disjoint S₁ S₂

/-- The finite set of all splitting orders of `P` in `G`. -/
noncomputable def splittingOrders [DecidableEq V] (G : SimpleGraph V) (P : Finset (Finset V)) :
    Finset (Finset (Finset (Finset V))) := by
  classical
  exact (P.powerset.powerset).filter (IsSplittingOrder G P)

/-- Membership in `splittingOrders`. -/
@[simp]
theorem mem_splittingOrders [DecidableEq V] {G : SimpleGraph V} {P : Finset (Finset V)}
    {F : Finset (Finset (Finset V))} :
    F ∈ splittingOrders G P ↔ IsSplittingOrder G P F := by
  classical
  simp only [splittingOrders, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro hF S hS
  exact Finset.mem_powerset.mpr (hF.subset_root S hS)

/-- The children (maximal strict sub-collections) of `S` in a splitting order `F`. -/
def childrenOf [DecidableEq V] (F : Finset (Finset (Finset V))) (S : Finset (Finset V)) :
    Finset (Finset (Finset V)) :=
  F.filter fun C ↦ C ⊂ S ∧ ∀ C' ∈ F, C ⊂ C' → ¬ C' ⊂ S

/-- The set of all splits `A = {A₁, ..., A_l}` of a splitting order `F` (Appendix A, line 712). -/
def splitsOf [DecidableEq V] (F : Finset (Finset (Finset V))) :
    Finset (Finset (Finset (Finset V))) :=
  (F.filter fun S ↦ 1 < S.card).image (childrenOf F)

/-- The collections of a splitting order `F` of `P`: every non-root piece `A_r` appearing in some
split of `F` (Appendix A, lines 712–713). -/
def collectionsOf [DecidableEq V] (F : Finset (Finset (Finset V))) (P : Finset (Finset V)) :
    Finset (Finset (Finset V)) :=
  F.erase P

/-- The collections of size `z > 1` of a splitting order `F` of `P`, over which `∏_S Ω(S)` is
taken (Appendix A, lines 728 and 735). -/
def nontrivialCollectionsOf [DecidableEq V] (F : Finset (Finset (Finset V)))
    (P : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  (collectionsOf F P).filter fun S ↦ 1 < S.card

/-- The quotient spanning-tree count `C(A) = C(A₁ | ⋯ | A_l)` of a split `A` (Appendix A,
lines 719–722), defined as `ST(G / {⋃ A₁, ..., ⋃ A_l})` when the merged vertex sets are pairwise
disjoint. -/
noncomputable def splitQuotientCount [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset (Finset (Finset V))) : ℕ := by
  classical
  let Q := A.image fun C ↦ C.biUnion id
  exact if h : (Q : Set (Finset V)).PairwiseDisjoint id then
    quotientSpanningTreeCount G Q h
  else 0

/-- Evaluation of `splitQuotientCount` when the merged vertex sets are pairwise disjoint. -/
theorem splitQuotientCount_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset (Finset (Finset V)))
    (hdisj : ((A.image fun C ↦ C.biUnion id : Finset (Finset V)) :
      Set (Finset V)).PairwiseDisjoint id) :
    splitQuotientCount G A =
      quotientSpanningTreeCount G (A.image fun C ↦ C.biUnion id) hdisj := by
  unfold splitQuotientCount
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hdisj)]

/-- The set of valid top-level splits `A` of `P` into `≥ 2` nonempty pairwise-disjoint connected
sub-collections covering `P`. -/
noncomputable def topSplits [DecidableEq V] (G : SimpleGraph V) (P : Finset (Finset V)) :
    Finset (Finset (Finset (Finset V))) := by
  classical
  exact (P.powerset.powerset).filter fun A ↦
    2 ≤ A.card ∧
    (∀ C ∈ A, C.Nonempty) ∧
    (A : Set (Finset (Finset V))).PairwiseDisjoint id ∧
    A.biUnion id = P ∧
    ∀ C ∈ A, (G.induce ((C.biUnion id : Finset V) : Set V)).Connected

/-- Membership characterization for `topSplits`. -/
theorem mem_topSplits [DecidableEq V] {G : SimpleGraph V} {P : Finset (Finset V)}
    {A : Finset (Finset (Finset V))} :
    A ∈ topSplits G P ↔
      2 ≤ A.card ∧
      (∀ C ∈ A, C.Nonempty) ∧
      (A : Set (Finset (Finset V))).PairwiseDisjoint id ∧
      A.biUnion id = P ∧
      ∀ C ∈ A, (G.induce ((C.biUnion id : Finset V) : Set V)).Connected := by
  classical
  simp only [topSplits, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun C hC ↦ Finset.mem_powerset.mpr ?_, h⟩
    rw [← h.2.2.2.1]
    exact Finset.subset_biUnion_of_mem id hC

/-- Every internal node `S ∈ F` (`1 < S.card`) of a splitting order `F` has `childrenOf F S`
forming a valid top-level split of `S`. -/
theorem childrenOf_mem_topSplits [DecidableEq V] {G : SimpleGraph V} {P : Finset (Finset V)}
    {F : Finset (Finset (Finset V))} (hF : IsSplittingOrder G P F) {S : Finset (Finset V)}
    (hSF : S ∈ F) (hcard : 1 < S.card) :
    childrenOf F S ∈ topSplits G S := by
  classical
  have hsub : ∀ C ∈ childrenOf F S, C ⊂ S := fun C hC ↦ (Finset.mem_filter.mp hC).2.1
  have hmemF : ∀ C ∈ childrenOf F S, C ∈ F := fun C hC ↦ (Finset.mem_filter.mp hC).1
  have hdisj : (childrenOf F S : Set (Finset (Finset V))).PairwiseDisjoint id := by
    intro C₁ h₁ C₂ h₂ hne
    have hf₁ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
    have hf₂ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
    rcases hF.laminar C₁ hf₁.1 C₂ hf₂.1 with h12 | h21 | hd
    · exact False.elim (hf₁.2.2 C₂ hf₂.1 (Finset.ssubset_iff_subset_ne.mpr ⟨h12, hne⟩) hf₂.2.1)
    · exact False.elim (hf₂.2.2 C₁ hf₁.1 (Finset.ssubset_iff_subset_ne.mpr ⟨h21, hne.symm⟩) hf₁.2.1)
    · exact hd
  have hcover : (childrenOf F S).biUnion id = S := by
    ext D
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, hDC⟩
      exact (hsub C hC).subset hDC
    · intro hDS
      let cand := F.filter fun C ↦ D ∈ C ∧ C ⊂ S
      have hcandNe : cand.Nonempty := by
        refine ⟨{D}, Finset.mem_filter.mpr ⟨hF.singleton_mem D (hF.subset_root S hSF hDS),
          Finset.mem_singleton_self D, ?_⟩⟩
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.singleton_subset_iff.mpr hDS, fun hEq ↦ ?_⟩
        rw [← hEq, Finset.card_singleton] at hcard
        omega
      obtain ⟨C, hCcand, hCmax⟩ := Finset.exists_max_image cand Finset.card hcandNe
      obtain ⟨hCF, hDC, hCS⟩ := Finset.mem_filter.mp hCcand
      refine ⟨C, Finset.mem_filter.mpr ⟨hCF, hCS, fun C' hC'F hCC' hC'S ↦ ?_⟩, hDC⟩
      have hC'cand : C' ∈ cand := Finset.mem_filter.mpr ⟨hC'F, hCC'.subset hDC, hC'S⟩
      have hle := hCmax C' hC'cand
      have hlt := Finset.card_lt_card hCC'
      omega
  have htwo : 2 ≤ (childrenOf F S).card := by
    by_contra hlt
    have h01 : (childrenOf F S).card = 0 ∨ (childrenOf F S).card = 1 := by omega
    rcases h01 with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.biUnion_empty] at hcover
      rw [← hcover, Finset.card_empty] at hcard
      omega
    · obtain ⟨C, hCEq⟩ := Finset.card_eq_one.mp h1
      have hCS : C ⊂ S := hsub C (hCEq ▸ Finset.mem_singleton_self C)
      rw [hCEq, Finset.singleton_biUnion, id_eq] at hcover
      exact hCS.ne hcover
  exact mem_topSplits.mpr ⟨htwo, fun C hC ↦ hF.nonempty_mem C (hmemF C hC), hdisj, hcover,
    fun C hC ↦ hF.connected_mem C (hmemF C hC)⟩

/-- On a singleton district collection `{D}` (connected), there is a unique splitting order,
namely `{{D}}`. -/
theorem splittingOrders_singleton [DecidableEq V] {G : SimpleGraph V} {D : Finset V}
    (hD : (G.induce (D : Set V)).Connected) :
    splittingOrders G {D} = {{{D}}} := by
  ext F
  simp only [mem_splittingOrders, Finset.mem_singleton]
  constructor
  · intro hF
    ext S
    simp only [Finset.mem_singleton]
    constructor
    · intro hSF
      have hsub := hF.subset_root S hSF
      have hne := hF.nonempty_mem S hSF
      rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
      · exact False.elim (Finset.not_nonempty_empty hne)
      · rfl
    · rintro rfl
      exact hF.mem_root
  · rintro rfl
    refine ⟨Finset.mem_singleton_self _, fun S hS ↦ (Finset.mem_singleton.mp hS).le,
      fun S hS ↦ (Finset.mem_singleton.mp hS) ▸ Finset.singleton_nonempty D,
      fun D' hD' ↦ Finset.mem_singleton.mpr (by rw [Finset.mem_singleton.mp hD']),
      fun S hS ↦ ?_, fun S₁ h₁ S₂ h₂ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hS, Finset.singleton_biUnion, id_eq]
      exact hD
    · rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂]
      exact Or.inl (Finset.Subset.refl _)

/-- Every proper subset `S ∈ F` (`S ≠ P`) of a splitting order `F` of `P` is contained in a
unique top-level child `C ∈ childrenOf F P`. -/
private lemma existsUnique_child_superset [DecidableEq V] {G : SimpleGraph V}
    {P : Finset (Finset V)} {F : Finset (Finset (Finset V))} (hF : IsSplittingOrder G P F)
    (hcard : 1 < P.card) {S : Finset (Finset V)} (hSF : S ∈ F) (hSP : S ≠ P) :
    ∃! C ∈ childrenOf F P, S ⊆ C := by
  classical
  have hSss : S ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hF.subset_root S hSF, hSP⟩
  let cand := F.filter fun C ↦ S ⊆ C ∧ C ⊂ P
  have hcandNe : cand.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hSF, Finset.Subset.refl S, hSss⟩⟩
  obtain ⟨C, hCcand, hCmax⟩ := Finset.exists_max_image cand Finset.card hcandNe
  obtain ⟨hCF, hSC, hCP⟩ := Finset.mem_filter.mp hCcand
  have hCchild : C ∈ childrenOf F P := by
    refine Finset.mem_filter.mpr ⟨hCF, hCP, fun C' hC'F hCC' hC'P ↦ ?_⟩
    have hC'cand : C' ∈ cand := Finset.mem_filter.mpr ⟨hC'F, hSC.trans hCC'.subset, hC'P⟩
    have hle := hCmax C' hC'cand
    have hlt := Finset.card_lt_card hCC'
    omega
  refine ⟨C, ⟨hCchild, hSC⟩, ?_⟩
  rintro C' ⟨hC'child, hSC'⟩
  have htop := mem_topSplits.mp (childrenOf_mem_topSplits hF hF.mem_root hcard)
  by_contra hne
  obtain ⟨D, hDS⟩ := hF.nonempty_mem S hSF
  exact Finset.disjoint_left.mp (htop.2.2.1 hC'child hCchild hne) (hSC' hDS) (hSC hDS)

/-- Restricting a splitting order `F` of `P` to a top-level child `C ∈ childrenOf F P` yields a
splitting order of `C`. -/
private lemma isSplittingOrder_filter_subset [DecidableEq V] {G : SimpleGraph V}
    {P : Finset (Finset V)} {F : Finset (Finset (Finset V))} (hF : IsSplittingOrder G P F)
    {C : Finset (Finset V)} (hCF : C ∈ F) :
    IsSplittingOrder G C (F.filter fun S ↦ S ⊆ C) where
  mem_root := Finset.mem_filter.mpr ⟨hCF, Finset.Subset.refl C⟩
  subset_root _ hS := (Finset.mem_filter.mp hS).2
  nonempty_mem S hS := hF.nonempty_mem S (Finset.mem_filter.mp hS).1
  singleton_mem D hDC := Finset.mem_filter.mpr
    ⟨hF.singleton_mem D (hF.subset_root C hCF hDC), Finset.singleton_subset_iff.mpr hDC⟩
  connected_mem S hS := hF.connected_mem S (Finset.mem_filter.mp hS).1
  laminar S₁ h₁ S₂ h₂ :=
    hF.laminar S₁ (Finset.mem_filter.mp h₁).1 S₂ (Finset.mem_filter.mp h₂).1

/-- Assembling a top-level split `A ∈ topSplits G P` with splitting orders `sub C` on each `C ∈ A`
produces a splitting order `insert P (A.attach.biUnion sub)` of `P`. -/
private lemma isSplittingOrder_assemble [DecidableEq V] {G : SimpleGraph V}
    {P : Finset (Finset V)} (hPconn : (G.induce ((P.biUnion id : Finset V) : Set V)).Connected)
    {A : Finset (Finset (Finset V))} (hA : A ∈ topSplits G P)
    (sub : (C : A) → Finset (Finset (Finset V)))
    (hsub : ∀ C : A, IsSplittingOrder G C.1 (sub C)) :
    IsSplittingOrder G P (insert P (A.attach.biUnion sub)) := by
  obtain ⟨hAcard, hAne, hAdisj, hAbi, hAconn⟩ := mem_topSplits.mp hA
  have hPne : P.Nonempty := by
    obtain ⟨C, hCA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨D, hDC⟩ := hAne C hCA
    exact ⟨D, hAbi ▸ Finset.mem_biUnion.mpr ⟨C, hCA, hDC⟩⟩
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact Finset.Subset.refl _
    · obtain ⟨C, _, hSC⟩ := Finset.mem_biUnion.mp hS
      exact ((hsub C).subset_root S hSC).trans (hAbi ▸ Finset.subset_biUnion_of_mem id C.2)
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hPne
    · obtain ⟨C, _, hSC⟩ := Finset.mem_biUnion.mp hS
      exact (hsub C).nonempty_mem S hSC
  · intro D hDP
    rw [← hAbi, Finset.mem_biUnion] at hDP
    obtain ⟨C, hCA, hDC⟩ := hDP
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨⟨C, hCA⟩, Finset.mem_attach _ _, (hsub ⟨C, hCA⟩).singleton_mem D hDC⟩)
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hPconn
    · obtain ⟨C, _, hSC⟩ := Finset.mem_biUnion.mp hS
      exact (hsub C).connected_mem S hSC
  · intro S₁ h₁ S₂ h₂
    rcases Finset.mem_insert.mp h₁ with rfl | h₁'
    · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact Or.inl (Finset.Subset.refl _)
      · obtain ⟨C, _, hSC⟩ := Finset.mem_biUnion.mp h₂'
        exact Or.inr (Or.inl (((hsub C).subset_root S₂ hSC).trans
          (hAbi ▸ Finset.subset_biUnion_of_mem id C.2)))
    · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · obtain ⟨C, _, hSC⟩ := Finset.mem_biUnion.mp h₁'
        exact Or.inl (((hsub C).subset_root S₁ hSC).trans
          (hAbi ▸ Finset.subset_biUnion_of_mem id C.2))
      · obtain ⟨C₁, _, hS₁⟩ := Finset.mem_biUnion.mp h₁'
        obtain ⟨C₂, _, hS₂⟩ := Finset.mem_biUnion.mp h₂'
        by_cases hEq : C₁ = C₂
        · subst hEq
          exact (hsub C₁).laminar S₁ hS₁ S₂ hS₂
        · right; right
          exact (hAdisj C₁.2 C₂.2 (fun h ↦ hEq (Subtype.ext h))).mono
            ((hsub C₁).subset_root S₁ hS₁) ((hsub C₂).subset_root S₂ hS₂)

/-- The `biUnion` of any split `A` recovers the parent node `S` uniquely, so `childrenOf F` is
injective on internal nodes of a splitting order `F`. -/
private lemma childrenOf_injOn_internal [DecidableEq V] {G : SimpleGraph V}
    {P : Finset (Finset V)} {F : Finset (Finset (Finset V))} (hF : IsSplittingOrder G P F) :
    Set.InjOn (childrenOf F) (F.filter fun S ↦ 1 < S.card : Set (Finset (Finset V))) := by
  intro S₁ h₁ S₂ h₂ hEq
  have hf₁ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
  have hf₂ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
  have hc₁ := (mem_topSplits.mp (childrenOf_mem_topSplits hF hf₁.1 hf₁.2)).2.2.2.1
  have hc₂ := (mem_topSplits.mp (childrenOf_mem_topSplits hF hf₂.1 hf₂.2)).2.2.2.1
  rw [← hc₁, hEq, hc₂]

/-- The splitting-order weight `(∏ A ∈ splitsOf F, C(A)) * (∏ S ∈ nontrivialCollectionsOf F P,
Ω(S))` attached to a single splitting order `F` of `P` (Appendix A, line 735). -/
noncomputable def splittingOrderWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (pop : V → ℝ) (I : ℝ) (P : Finset (Finset V)) (F : Finset (Finset (Finset V))) : ℝ :=
  (∏ A ∈ splitsOf F, (splitQuotientCount G A : ℝ)) *
    (∏ S ∈ nontrivialCollectionsOf F P, unsplittableOdds G pop I (S.biUnion id))

/-- Top-level recursive factorization of `∑ F ∈ splittingOrders G P, splittingOrderWeight ... F`
over `topSplits G P`. -/
private lemma sum_splittingOrderWeight_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {pop : V → ℝ} {I : ℝ} {P : Finset (Finset V)}
    (hPconn : (G.induce ((P.biUnion id : Finset V) : Set V)).Connected) (hcard : 2 ≤ P.card) :
    ∑ F ∈ splittingOrders G P, splittingOrderWeight G pop I P F =
      ∑ A ∈ topSplits G P,
        (splitQuotientCount G A : ℝ) *
          ∏ C ∈ A,
            (if 1 < C.card then unsplittableOdds G pop I (C.biUnion id) else 1) *
              ∑ F_C ∈ splittingOrders G C, splittingOrderWeight G pop I C F_C := by
  classical
  -- Group `splittingOrders G P` by `A := childrenOf F P ∈ topSplits G P`.
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun F ↦ childrenOf F P) (t := topSplits G P)
    (fun F hF ↦ childrenOf_mem_topSplits (mem_splittingOrders.mp hF)
      (mem_splittingOrders.mp hF).mem_root (by omega))]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  obtain ⟨hAcard, hAne, hAdisj, hAbi, hAconn⟩ := mem_topSplits.mp hA
  have hC_ss_P : ∀ C ∈ A, C ⊂ P := by
    intro C hCA
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨hAbi ▸ Finset.subset_biUnion_of_mem id hCA, fun hEq ↦ ?_⟩
    have hpos : 0 < (A.erase C).card := by rw [Finset.card_erase_of_mem hCA]; omega
    obtain ⟨C', hC'e⟩ := Finset.card_pos.mp hpos
    obtain ⟨hne, hC'A⟩ := Finset.mem_erase.mp hC'e
    obtain ⟨D, hDC'⟩ := hAne C' hC'A
    have hDP : D ∈ P := hAbi ▸ Finset.mem_biUnion.mpr ⟨C', hC'A, hDC'⟩
    exact Finset.disjoint_left.mp (hAdisj hC'A hCA hne) hDC' (hEq ▸ hDP)
  -- Expand the RHS product of sums via `Finset.prod_sum`.
  have hRHS :
      (splitQuotientCount G A : ℝ) *
        ∏ C ∈ A,
          (if 1 < C.card then unsplittableOdds G pop I (C.biUnion id) else 1) *
            ∑ F_C ∈ splittingOrders G C, splittingOrderWeight G pop I C F_C =
      ∑ sub ∈ A.pi (fun C ↦ splittingOrders G C),
        (splitQuotientCount G A : ℝ) *
          (∏ C ∈ A.attach,
            (if 1 < C.1.card then unsplittableOdds G pop I (C.1.biUnion id) else 1) *
              splittingOrderWeight G pop I C.1 (sub C.1 C.2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sub _ ↦ ?_
    rw [← Finset.prod_attach A (fun C ↦
      if 1 < C.card then unsplittableOdds G pop I (C.biUnion id) else 1),
      ← Finset.prod_mul_distrib]
  rw [hRHS]
  refine Finset.sum_bij (fun F _ ↦ fun C _ ↦ F.filter fun S ↦ S ⊆ C) ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hFso, hFch⟩ := Finset.mem_filter.mp hF
    rw [mem_splittingOrders] at hFso
    rw [Finset.mem_pi]
    intro C hCA
    have hCch : C ∈ childrenOf F P := hFch.symm ▸ hCA
    simp only [childrenOf, Finset.mem_filter] at hCch
    exact mem_splittingOrders.mpr (isSplittingOrder_filter_subset hFso hCch.1)
  · intro F₁ h₁ F₂ h₂ hEq
    obtain ⟨h₁so, h₁ch⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h₂so, h₂ch⟩ := Finset.mem_filter.mp h₂
    rw [mem_splittingOrders] at h₁so h₂so
    ext S
    by_cases hSP : S = P
    · subst hSP; exact ⟨fun _ ↦ h₂so.mem_root, fun _ ↦ h₁so.mem_root⟩
    · constructor
      · intro hS₁
        obtain ⟨C, ⟨hCA, hSC⟩, _⟩ := existsUnique_child_superset h₁so (by omega) hS₁ hSP
        rw [h₁ch] at hCA
        have hmem : S ∈ (F₁.filter fun X ↦ X ⊆ C) := Finset.mem_filter.mpr ⟨hS₁, hSC⟩
        have hcon := congrFun (congrFun hEq C) hCA
        rw [hcon] at hmem
        exact (Finset.mem_filter.mp hmem).1
      · intro hS₂
        obtain ⟨C, ⟨hCA, hSC⟩, _⟩ := existsUnique_child_superset h₂so (by omega) hS₂ hSP
        rw [h₂ch] at hCA
        have hmem : S ∈ (F₂.filter fun X ↦ X ⊆ C) := Finset.mem_filter.mpr ⟨hS₂, hSC⟩
        have hcon := congrFun (congrFun hEq C) hCA
        rw [← hcon] at hmem
        exact (Finset.mem_filter.mp hmem).1
  · intro sub hsub
    rw [Finset.mem_pi] at hsub
    have hsubSO : ∀ C : A, IsSplittingOrder G C.1 (sub C.1 C.2) :=
      fun C ↦ mem_splittingOrders.mp (hsub C.1 C.2)
    set F := insert P (A.attach.biUnion fun C ↦ sub C.1 C.2)
    have hFso : IsSplittingOrder G P F :=
      isSplittingOrder_assemble hPconn hA (fun C ↦ sub C.1 C.2) hsubSO
    have hFch : childrenOf F P = A := by
      ext C
      simp only [childrenOf, Finset.mem_filter]
      constructor
      · rintro ⟨hCF, hCP, hmax⟩
        rcases Finset.mem_insert.mp hCF with rfl | hCbi
        · exact False.elim (hCP.ne rfl)
        · obtain ⟨C', _, hCC'⟩ := Finset.mem_biUnion.mp hCbi
          have hsubC : C ⊆ C'.1 := (hsubSO C').subset_root C hCC'
          have hEq : C = C'.1 := by
            by_contra hne
            have hC'F : C'.1 ∈ F := Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨C', Finset.mem_attach _ _, (hsubSO C').mem_root⟩)
            exact hmax C'.1 hC'F (Finset.ssubset_iff_subset_ne.mpr ⟨hsubC, hne⟩)
              (hC_ss_P C'.1 C'.2)
          exact hEq ▸ C'.2
      · intro hCA
        have hCF : C ∈ F := Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨⟨C, hCA⟩, Finset.mem_attach _ _, (hsubSO ⟨C, hCA⟩).mem_root⟩)
        refine ⟨hCF, hC_ss_P C hCA, fun C' hC'F hCC' hC'P ↦ ?_⟩
        rcases Finset.mem_insert.mp hC'F with rfl | hC'bi
        · exact hC'P.ne rfl
        · obtain ⟨C₀, _, hC'sub⟩ := Finset.mem_biUnion.mp hC'bi
          have hCC₀ : C ⊆ C₀.1 := hCC'.subset.trans ((hsubSO C₀).subset_root C' hC'sub)
          have hEqC : C = C₀.1 := by
            by_contra hne
            obtain ⟨D, hDC⟩ := hAne C hCA
            exact Finset.disjoint_left.mp (hAdisj hCA C₀.2 hne) hDC (hCC₀ hDC)
          have hle := Finset.card_le_card ((hsubSO C₀).subset_root C' hC'sub)
          have hlt := Finset.card_lt_card hCC'
          rw [hEqC] at hlt
          omega
    refine ⟨F, Finset.mem_filter.mpr ⟨mem_splittingOrders.mpr hFso, hFch⟩, ?_⟩
    funext C hCA
    ext S
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hSF, hSC⟩
      rcases Finset.mem_insert.mp hSF with rfl | hSbi
      · exact False.elim ((hC_ss_P C hCA).not_subset hSC)
      · obtain ⟨C', _, hSC'⟩ := Finset.mem_biUnion.mp hSbi
        have hEqC : C' = ⟨C, hCA⟩ := by
          apply Subtype.ext
          by_contra hne
          obtain ⟨D, hDS⟩ := (hsubSO C').nonempty_mem S hSC'
          exact Finset.disjoint_left.mp (hAdisj C'.2 hCA hne)
            ((hsubSO C').subset_root S hSC' hDS) (hSC hDS)
        rw [hEqC] at hSC'
        exact hSC'
    · intro hS
      exact ⟨Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨⟨C, hCA⟩, Finset.mem_attach _ _, hS⟩),
        (hsubSO ⟨C, hCA⟩).subset_root S hS⟩
  · -- Verify the weight factorization on each `F ∈ fiber`.
    intro F hF
    obtain ⟨hFso, hFch⟩ := Finset.mem_filter.mp hF
    rw [mem_splittingOrders] at hFso
    let subF : (C : A) → Finset (Finset (Finset V)) := fun C ↦ F.filter fun S ↦ S ⊆ C.1
    have hsubSO : ∀ C : A, IsSplittingOrder G C.1 (subF C) := by
      intro C
      have hCch : C.1 ∈ childrenOf F P := hFch.symm ▸ C.2
      simp only [childrenOf, Finset.mem_filter] at hCch
      exact isSplittingOrder_filter_subset hFso hCch.1
    -- Split `splitsOf F` into `{A}` and disjoint union of `splitsOf (subF C)`.
    have hchildSub : ∀ (C : A) {S : Finset (Finset V)}, S ∈ subF C →
        childrenOf F S = childrenOf (subF C) S := by
      intro C S hSC
      ext X
      simp only [childrenOf, subF, Finset.mem_filter]
      constructor
      · rintro ⟨hXF, hXS, hmax⟩
        have hXsub : X ⊆ C.1 := hXS.subset.trans (Finset.mem_filter.mp hSC).2
        exact ⟨⟨hXF, hXsub⟩, hXS, fun C' hC' hXC' ↦ hmax C' hC'.1 hXC'⟩
      · rintro ⟨⟨hXF, _⟩, hXS, hmax⟩
        refine ⟨hXF, hXS, fun C' hC'F hXC' hC'S ↦ ?_⟩
        exact hmax C' ⟨hC'F, hC'S.subset.trans (Finset.mem_filter.mp hSC).2⟩ hXC' hC'S
    have hsplitsEq : splitsOf F = insert A (A.attach.biUnion fun C ↦ splitsOf (subF C)) := by
      ext B
      simp only [splitsOf, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨S, ⟨hSF, hScard⟩, rfl⟩
        by_cases hSP : S = P
        · subst hSP; exact Or.inl hFch
        · right
          obtain ⟨C, ⟨hCA, hSC⟩, _⟩ := existsUnique_child_superset hFso (by omega) hSF hSP
          rw [hFch] at hCA
          have hSsub : S ∈ subF ⟨C, hCA⟩ := Finset.mem_filter.mpr ⟨hSF, hSC⟩
          exact ⟨⟨C, hCA⟩, S, ⟨hSsub, hScard⟩, (hchildSub ⟨C, hCA⟩ hSsub).symm⟩
      · rintro (rfl | ⟨C, S, ⟨hSsub, hScard⟩, rfl⟩)
        · exact ⟨P, ⟨hFso.mem_root, by omega⟩, hFch⟩
        · exact ⟨S, ⟨(Finset.mem_filter.mp hSsub).1, hScard⟩, hchildSub C hSsub⟩
    have hAnotMem : A ∉ A.attach.biUnion fun C ↦ splitsOf (subF C) := by
      intro hmem
      obtain ⟨C, _, hB⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp hB
      have hSsub := Finset.mem_filter.mp hS
      have hSbi := (mem_topSplits.mp (childrenOf_mem_topSplits (hsubSO C) hSsub.1 hSsub.2)).2.2.2.1
      rw [hEq, hAbi] at hSbi
      exact (hC_ss_P C.1 C.2).ne (Finset.Subset.antisymm (hC_ss_P C.1 C.2).subset
        (hSbi ▸ (Finset.mem_filter.mp hSsub.1).2))
    have hsplitsDisj : (A.attach : Set A).PairwiseDisjoint fun C ↦ splitsOf (subF C) := by
      intro C₁ _ C₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro B hB₁ hB₂
      obtain ⟨S₁, hS₁, hEq₁⟩ := Finset.mem_image.mp hB₁
      obtain ⟨S₂, hS₂, hEq₂⟩ := Finset.mem_image.mp hB₂
      have hf₁ := Finset.mem_filter.mp hS₁
      have hf₂ := Finset.mem_filter.mp hS₂
      have hbi₁ := (mem_topSplits.mp (childrenOf_mem_topSplits (hsubSO C₁) hf₁.1 hf₁.2)).2.2.2.1
      have hbi₂ := (mem_topSplits.mp (childrenOf_mem_topSplits (hsubSO C₂) hf₂.1 hf₂.2)).2.2.2.1
      have hSEq : S₁ = S₂ := by rw [← hbi₁, hEq₁, ← hEq₂, hbi₂]
      obtain ⟨D, hDS⟩ := (hsubSO C₁).nonempty_mem S₁ hf₁.1
      exact Finset.disjoint_left.mp (hAdisj C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h)))
        ((hsubSO C₁).subset_root S₁ hf₁.1 hDS)
        ((hsubSO C₂).subset_root S₂ hf₂.1 (hSEq ▸ hDS))
    -- Split `nontrivialCollectionsOf F P` into `{C ∈ A | 1 < C.card}` and `biUnion` of sub-orders.
    have hcollEq : nontrivialCollectionsOf F P =
        (A.filter fun C ↦ 1 < C.card) ∪
          (A.attach.biUnion fun C ↦ nontrivialCollectionsOf (subF C) C.1) := by
      ext S
      simp only [nontrivialCollectionsOf, collectionsOf, Finset.mem_union, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_biUnion, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨hSP, hSF⟩, hScard⟩
        obtain ⟨C, ⟨hCA, hSC⟩, _⟩ := existsUnique_child_superset hFso (by omega) hSF hSP
        rw [hFch] at hCA
        by_cases hEqC : S = C
        · subst hEqC; exact Or.inl ⟨hCA, hScard⟩
        · right
          exact ⟨⟨C, hCA⟩, ⟨hEqC, Finset.mem_filter.mpr ⟨hSF, hSC⟩⟩, hScard⟩
      · rintro (⟨hCA, hScard⟩ | ⟨C, hScoll, hScard⟩)
        · have hSch : S ∈ childrenOf F P := hFch.symm ▸ hCA
          simp only [childrenOf, Finset.mem_filter] at hSch
          exact ⟨⟨(hC_ss_P S hCA).ne, hSch.1⟩, hScard⟩
        · obtain ⟨_, hSsub⟩ := hScoll
          obtain ⟨hSF, hSC⟩ := Finset.mem_filter.mp hSsub
          have hSP : S ≠ P := fun h ↦ (hC_ss_P C.1 C.2).not_subset (h ▸ hSC)
          exact ⟨⟨hSP, hSF⟩, hScard⟩
    have hcollDisj1 : Disjoint (A.filter fun C ↦ 1 < C.card)
        (A.attach.biUnion fun C ↦ nontrivialCollectionsOf (subF C) C.1) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      obtain ⟨hSA, _⟩ := Finset.mem_filter.mp h1
      obtain ⟨C, _, hSC⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨hScoll, _⟩ := Finset.mem_filter.mp hSC
      rw [collectionsOf] at hScoll
      obtain ⟨hSCne, hSsub⟩ := Finset.mem_erase.mp hScoll
      obtain ⟨_, hSCsub⟩ := Finset.mem_filter.mp hSsub
      obtain ⟨D, hDS⟩ := hAne S hSA
      exact Finset.disjoint_left.mp (hAdisj hSA C.2 hSCne) hDS (hSCsub hDS)
    have hcollDisj2 : (A.attach : Set A).PairwiseDisjoint
        fun C ↦ nontrivialCollectionsOf (subF C) C.1 := by
      intro C₁ _ C₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      have hf₁ := (Finset.mem_filter.mp h1).1
      have hf₂ := (Finset.mem_filter.mp h2).1
      have hS₁ := (Finset.mem_erase.mp hf₁).2
      have hS₂ := (Finset.mem_erase.mp hf₂).2
      obtain ⟨D, hDS⟩ := (hsubSO C₁).nonempty_mem S hS₁
      exact Finset.disjoint_left.mp (hAdisj C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h)))
        ((hsubSO C₁).subset_root S hS₁ hDS) ((hsubSO C₂).subset_root S hS₂ hDS)
    have hprodSplits : ∏ B ∈ splitsOf F, (splitQuotientCount G B : ℝ) =
        (splitQuotientCount G A : ℝ) *
          ∏ C ∈ A.attach, ∏ B ∈ splitsOf (subF C), (splitQuotientCount G B : ℝ) := by
      rw [hsplitsEq, Finset.prod_insert hAnotMem,
        Finset.prod_biUnion (fun a ha b hb h ↦ hsplitsDisj ha hb h)]
    have hprodColl : ∏ S ∈ nontrivialCollectionsOf F P, unsplittableOdds G pop I (S.biUnion id) =
        (∏ C ∈ A.attach,
          if 1 < C.1.card then unsplittableOdds G pop I (C.1.biUnion id) else 1) *
        (∏ C ∈ A.attach,
          ∏ S ∈ nontrivialCollectionsOf (subF C) C.1,
            unsplittableOdds G pop I (S.biUnion id)) := by
      rw [hcollEq, Finset.prod_union hcollDisj1,
        Finset.prod_biUnion (fun a ha b hb h ↦ hcollDisj2 ha hb h)]
      congr 1
      rw [Finset.prod_filter, ← Finset.prod_attach A]
    simp only [splittingOrderWeight, hprodSplits, hprodColl]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring

/-! ### Proposition `P:P2` (Appendix A, Lines 732–738) -/

/-- General inductive form of Proposition `P:P2` on any connected sub-collection `P` of exact
districts. -/
private lemma bonsaiAllCutsProb_eq_splittingOrder_sum_aux [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {pop : V → ℝ} {I : ℝ} (hpop : ∀ v, 0 < pop v) (hI : 0 < I) :
    ∀ (m : ℕ) (P : Finset (Finset V)),
      P.card = m →
      2 ≤ P.card →
      (∀ D ∈ P, D.Nonempty) →
      (P : Set (Finset V)).PairwiseDisjoint id →
      (∀ D ∈ P, (G.induce (D : Set V)).Connected) →
      (∀ D ∈ P, regionPop pop D = I) →
      (G.induce ((P.biUnion id : Finset V) : Set V)).Connected →
      bonsaiAllCutsProb G pop I (P.biUnion id) P =
        ((∏ D ∈ P, (inducedSpanningTreeCount G D : ℝ)) /
          (splittableSpanningTreeCount G pop I (P.biUnion id) : ℝ)) *
          ∑ F ∈ splittingOrders G P, splittingOrderWeight G pop I P F := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro P hPm hcard hPne hPdisj hPconn hPpop hUconn
    set U := P.biUnion id
    have hPpart : IsConnectedPartition G U P := ⟨hPne, hPdisj, rfl, hPconn⟩
    have hUpop : regionPop pop U = (P.card : ℝ) * I := by
      rw [hPpart.regionPop_eq_sum pop, Finset.sum_congr rfl fun D hD ↦ hPpop D hD,
        Finset.sum_const, nsmul_eq_mul]
    have hUne : regionPop pop U ≠ I := by
      rw [hUpop]
      intro hEq
      have h2 : (2 : ℝ) * I ≤ (P.card : ℝ) * I :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hI.le
      linarith
    have hSTpos : 0 < splittableSpanningTreeCount G pop I U :=
      splittableSpanningTreeCount_pos_of_partition hUconn hPpart hcard
        (fun D hD ↦ ⟨1, le_rfl, by rw [Nat.cast_one, one_mul]; exact hPpop D hD⟩)
    -- Step 1: Expand `bonsaiAllCutsProb` and group splittable spanning trees by their top split.
    rw [bonsaiAllCutsProb_of_ne G pop I hUne hSTpos P]
    -- Map each `A ∈ topSplits G P` to its vertex-set partition `Q_A := A.image (·.biUnion id)`.
    let toVertPart : Finset (Finset (Finset V)) → Finset (Finset V) :=
      fun A ↦ A.image fun C ↦ C.biUnion id
    have htoVert_inj : Set.InjOn toVertPart (topSplits G P : Set (Finset (Finset (Finset V)))) := by
      intro A₁ h₁ A₂ h₂ hEq
      have hA₁ := mem_topSplits.mp (Finset.mem_coe.mp h₁)
      have hA₂ := mem_topSplits.mp (Finset.mem_coe.mp h₂)
      have hrecover : ∀ {A : Finset (Finset (Finset V))},
          (∀ C ∈ A, C.Nonempty) → (A : Set (Finset (Finset V))).PairwiseDisjoint id →
          A.biUnion id = P →
          ∀ C ∈ A, P.filter (fun D ↦ D ⊆ C.biUnion id) = C := by
        intro A _ hAd hAbi C hCA
        ext D
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hDP, hDC⟩
          rw [← hAbi, Finset.mem_biUnion] at hDP
          obtain ⟨C', hC'A, hDC'⟩ := hDP
          have hEqC : C' = C := by
            by_contra hne
            obtain ⟨v, hvD⟩ := hPne D (hAbi ▸ Finset.mem_biUnion.mpr ⟨C', hC'A, hDC'⟩)
            have hvC : v ∈ C.biUnion id := hDC hvD
            obtain ⟨D', hD'C, hvD'⟩ := Finset.mem_biUnion.mp hvC
            have hDD' : D = D' := by
              by_contra hneD
              exact Finset.disjoint_left.mp
                (hPdisj (hAbi ▸ Finset.mem_biUnion.mpr ⟨C', hC'A, hDC'⟩)
                  (hAbi ▸ Finset.mem_biUnion.mpr ⟨C, hCA, hD'C⟩) hneD) hvD hvD'
            exact Finset.disjoint_left.mp (hAd hC'A hCA hne) hDC' (hDD' ▸ hD'C)
          exact hEqC ▸ hDC'
        · intro hDC
          exact ⟨hAbi ▸ Finset.mem_biUnion.mpr ⟨C, hCA, hDC⟩, Finset.subset_biUnion_of_mem id hDC⟩
      ext C
      constructor
      · intro hC₁
        have hmem : C.biUnion id ∈ toVertPart A₂ := hEq ▸ Finset.mem_image.mpr ⟨C, hC₁, rfl⟩
        obtain ⟨C₂, hC₂, hCeq⟩ := Finset.mem_image.mp hmem
        have h1 := hrecover hA₁.2.1 hA₁.2.2.1 hA₁.2.2.2.1 C hC₁
        have h2 := hrecover hA₂.2.1 hA₂.2.2.1 hA₂.2.2.2.1 C₂ hC₂
        rw [hCeq, h1] at h2
        exact h2 ▸ hC₂
      · intro hC₂
        have hmem : C.biUnion id ∈ toVertPart A₁ := hEq.symm ▸ Finset.mem_image.mpr ⟨C, hC₂, rfl⟩
        obtain ⟨C₁, hC₁, hCeq⟩ := Finset.mem_image.mp hmem
        have h1 := hrecover hA₁.2.1 hA₁.2.2.1 hA₁.2.2.2.1 C₁ hC₁
        have h2 := hrecover hA₂.2.1 hA₂.2.2.1 hA₂.2.2.2.1 C hC₂
        rw [hCeq, h2] at h1
        exact h1 ▸ hC₁
    -- For each `A ∈ topSplits G P`, `toVertPart A` is a connected partition of `U` into ≥ 2
    -- multi-districts.
    have htoVert_part : ∀ A ∈ topSplits G P,
        IsConnectedPartition G U (toVertPart A) ∧
        (toVertPart A).card = A.card ∧
        (∀ H ∈ toVertPart A, ∃ r : ℕ, 1 ≤ r ∧ regionPop pop H = (r : ℝ) * I) := by
      intro A hA
      obtain ⟨hAcard, hAne, hAdisj, hAbi, hAconn⟩ := mem_topSplits.mp hA
      have hbiInj : Set.InjOn (fun C : Finset (Finset V) ↦ C.biUnion id) (A : Set _) := by
        intro C₁ h₁ C₂ h₂ hEq
        dsimp only at hEq
        by_contra hne
        obtain ⟨D, hDC₁⟩ := hAne C₁ h₁
        obtain ⟨v, hvD⟩ := hPne D (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₁, h₁, hDC₁⟩)
        have hv₂ : v ∈ C₂.biUnion id := hEq ▸ Finset.mem_biUnion.mpr ⟨D, hDC₁, hvD⟩
        obtain ⟨D₂, hD₂C₂, hvD₂⟩ := Finset.mem_biUnion.mp hv₂
        have hDD₂ : D = D₂ := by
          by_contra hneD
          exact Finset.disjoint_left.mp
            (hPdisj (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₁, h₁, hDC₁⟩)
              (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₂, h₂, hD₂C₂⟩) hneD) hvD hvD₂
        exact Finset.disjoint_left.mp (hAdisj h₁ h₂ hne) hDC₁ (hDD₂ ▸ hD₂C₂)
      have hdisjVert : (toVertPart A : Set (Finset V)).PairwiseDisjoint id := by
        intro H₁ h₁ H₂ h₂ hne
        obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
        have hneC : C₁ ≠ C₂ := fun h ↦ hne (congrArg (fun C : Finset (Finset V) ↦ C.biUnion id) h)
        rw [Function.onFun, id_eq, Finset.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨D₁, hD₁C₁, hvD₁⟩ := Finset.mem_biUnion.mp hv₁
        obtain ⟨D₂, hD₂C₂, hvD₂⟩ := Finset.mem_biUnion.mp hv₂
        have hDD : D₁ = D₂ := by
          by_contra hneD
          exact Finset.disjoint_left.mp
            (hPdisj (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₁, hC₁, hD₁C₁⟩)
              (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₂, hC₂, hD₂C₂⟩) hneD) hvD₁ hvD₂
        exact Finset.disjoint_left.mp (hAdisj hC₁ hC₂ hneC) hD₁C₁ (hDD ▸ hD₂C₂)
      refine ⟨⟨?_, hdisjVert, ?_, ?_⟩, Finset.card_image_of_injOn hbiInj, ?_⟩
      · intro H hH
        obtain ⟨C, hCA, rfl⟩ := Finset.mem_image.mp hH
        obtain ⟨D, hDC⟩ := hAne C hCA
        obtain ⟨v, hvD⟩ := hPne D (hAbi ▸ Finset.mem_biUnion.mpr ⟨C, hCA, hDC⟩)
        exact ⟨v, Finset.mem_biUnion.mpr ⟨D, hDC, hvD⟩⟩
      · ext v
        simp only [toVertPart, Finset.mem_biUnion, Finset.mem_image, id_eq, U]
        constructor
        · rintro ⟨_, ⟨C, hCA, rfl⟩, hvC⟩
          obtain ⟨D, hDC, hvD⟩ := Finset.mem_biUnion.mp hvC
          exact ⟨D, hAbi ▸ Finset.mem_biUnion.mpr ⟨C, hCA, hDC⟩, hvD⟩
        · rintro ⟨D, hDP, hvD⟩
          rw [← hAbi, Finset.mem_biUnion] at hDP
          obtain ⟨C, hCA, hDC⟩ := hDP
          exact ⟨C.biUnion id, ⟨C, hCA, rfl⟩, Finset.mem_biUnion.mpr ⟨D, hDC, hvD⟩⟩
      · intro H hH
        obtain ⟨C, hCA, rfl⟩ := Finset.mem_image.mp hH
        exact hAconn C hCA
      · intro H hH
        obtain ⟨C, hCA, rfl⟩ := Finset.mem_image.mp hH
        refine ⟨C.card, Finset.card_pos.mpr (hAne C hCA), ?_⟩
        have hCdisj : (C : Set (Finset V)).PairwiseDisjoint id :=
          hPdisj.subset (Finset.coe_subset.mpr (hAbi ▸ Finset.subset_biUnion_of_mem id hCA))
        rw [regionPop_biUnion pop C id hCdisj]
        have hsum : ∑ D ∈ C, regionPop pop (id D) = ∑ _D ∈ C, I :=
          Finset.sum_congr rfl fun D hDC ↦ hPpop D (hAbi ▸ Finset.mem_biUnion.mpr ⟨C, hCA, hDC⟩)
        rw [hsum, Finset.sum_const, nsmul_eq_mul]
    -- Group the numerator sum over `T ∈ splittableSpanningTrees` by `Q = allValidCutsPartition T`.
    let goodTrees := (splittableSpanningTrees G pop I U).filter fun T ↦
      ∀ D ∈ P, ∃ H ∈ allValidCutsPartition pop I T, D ⊆ H
    have hsumGood :
        (∑ T ∈ splittableSpanningTrees G pop I U,
          let Q := allValidCutsPartition pop I T
          if P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q, D ⊆ H then
            ∏ H ∈ Q, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
          else 0) =
        ∑ T ∈ goodTrees,
          ∏ H ∈ allValidCutsPartition pop I T,
            bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext T; simp [goodTrees, U]) fun _ _ ↦ rfl
    have hmaps : ∀ T ∈ goodTrees,
        allValidCutsPartition pop I T ∈ (topSplits G P).image toVertPart := by
      intro T hT
      obtain ⟨hTmem, hcoarse⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTspan, hTspl⟩ := mem_splittableSpanningTrees.mp hTmem
      set Q := allValidCutsPartition pop I T
      have hQconn : IsConnectedPartition G U Q :=
        isConnectedPartition_allValidCutsPartition hTspan.1
      have hQcard : 2 ≤ Q.card := by
        have hc := card_liftedComponentPartition_eq_card_add_one hTspan.2
          (validExactCutEdges_subset_edgeSet pop I T)
        rw [← allValidCutsPartition_eq] at hc
        change Q.card = (validExactCutEdges pop I T).card + 1 at hc
        have hpos := Finset.card_pos.mpr (isSplittable_iff.mp hTspl)
        omega
      let A : Finset (Finset (Finset V)) := Q.image fun H ↦ P.filter fun D ↦ D ⊆ H
      have hHbi : ∀ H ∈ Q, (P.filter fun D ↦ D ⊆ H).biUnion id = H := by
        intro H hHQ
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
        constructor
        · rintro ⟨D, ⟨_, hDH⟩, hvD⟩; exact hDH hvD
        · intro hvH
          have hvU : v ∈ U := hQconn.subset_of_mem hHQ hvH
          obtain ⟨D, hDP, hvD⟩ := Finset.mem_biUnion.mp hvU
          obtain ⟨H', hH'Q, hDH'⟩ := hcoarse D hDP
          have hHH' : H' = H := by
            by_contra hne
            exact Finset.disjoint_left.mp (hQconn.pairwiseDisjoint hH'Q hHQ hne) (hDH' hvD) hvH
          exact ⟨D, ⟨hDP, hHH' ▸ hDH'⟩, hvD⟩
      have hfiltInj : Set.InjOn (fun H : Finset V ↦ P.filter fun D ↦ D ⊆ H)
          (Q : Set (Finset V)) := by
        intro H₁ h₁ H₂ h₂ hEq
        dsimp only at hEq
        rw [← hHbi H₁ h₁, ← hHbi H₂ h₂, hEq]
      have hAmem : A ∈ topSplits G P := by
        rw [mem_topSplits]
        refine ⟨by rw [Finset.card_image_of_injOn hfiltInj]; exact hQcard, ?_, ?_, ?_, ?_⟩
        · intro C hCA
          obtain ⟨H, hHQ, rfl⟩ := Finset.mem_image.mp hCA
          obtain ⟨v, hvH⟩ := hQconn.nonempty H hHQ
          rw [← hHbi H hHQ, Finset.mem_biUnion] at hvH
          obtain ⟨D, hDC, _⟩ := hvH
          exact ⟨D, hDC⟩
        · intro C₁ h₁ C₂ h₂ hne
          obtain ⟨H₁, hH₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
          obtain ⟨H₂, hH₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
          have hneH : H₁ ≠ H₂ :=
            fun h ↦ hne (congrArg (fun H : Finset V ↦ P.filter fun D ↦ D ⊆ H) h)
          rw [Function.onFun, id_eq, Finset.disjoint_left]
          intro D hD₁ hD₂
          obtain ⟨hDP, hDH₁⟩ := Finset.mem_filter.mp hD₁
          obtain ⟨_, hDH₂⟩ := Finset.mem_filter.mp hD₂
          obtain ⟨v, hvD⟩ := hPne D hDP
          exact Finset.disjoint_left.mp (hQconn.pairwiseDisjoint hH₁ hH₂ hneH)
            (hDH₁ hvD) (hDH₂ hvD)
        · ext D
          simp only [A, Finset.mem_biUnion, Finset.mem_image, id_eq]
          constructor
          · rintro ⟨_, ⟨_, _, rfl⟩, hD⟩; exact (Finset.mem_filter.mp hD).1
          · intro hDP
            obtain ⟨H, hHQ, hDH⟩ := hcoarse D hDP
            exact ⟨P.filter (fun D' ↦ D' ⊆ H), ⟨H, hHQ, rfl⟩, Finset.mem_filter.mpr ⟨hDP, hDH⟩⟩
        · intro C hCA
          obtain ⟨H, hHQ, rfl⟩ := Finset.mem_image.mp hCA
          rw [hHbi H hHQ]
          exact hQconn.connected H hHQ
      refine Finset.mem_image.mpr ⟨A, hAmem, ?_⟩
      ext H
      simp only [toVertPart, A, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨H', hH'Q, rfl⟩, rfl⟩
        rw [hHbi H' hH'Q]; exact hH'Q
      · intro hHQ
        exact ⟨P.filter (fun D ↦ D ⊆ H), ⟨H, hHQ, rfl⟩, hHbi H hHQ⟩
    -- Rewrite the sum via fiberwise grouping over `(topSplits G P).image toVertPart` and
    -- reindex over `topSplits G P`.
    have hstepSum :
        (∑ T ∈ goodTrees,
          ∏ H ∈ allValidCutsPartition pop I T,
            bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)) /
          (splittableSpanningTreeCount G pop I U : ℝ) =
        ∑ A ∈ topSplits G P,
          bonsaiStepProb G pop I U (toVertPart A) *
            ∏ C ∈ A, bonsaiAllCutsProb G pop I (C.biUnion id) C := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div,
        Finset.sum_image htoVert_inj]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      obtain ⟨hAcard, hAne, hAdisj, hAbi, hAconn⟩ := mem_topSplits.mp hA
      have hbiInj : Set.InjOn (fun C : Finset (Finset V) ↦ C.biUnion id) (A : Set _) := by
        intro C₁ h₁ C₂ h₂ hEq
        dsimp only at hEq
        by_contra hne
        obtain ⟨D, hDC₁⟩ := hAne C₁ h₁
        obtain ⟨v, hvD⟩ := hPne D (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₁, h₁, hDC₁⟩)
        have hv₂ : v ∈ C₂.biUnion id := hEq ▸ Finset.mem_biUnion.mpr ⟨D, hDC₁, hvD⟩
        obtain ⟨D₂, hD₂C₂, hvD₂⟩ := Finset.mem_biUnion.mp hv₂
        have hDD₂ : D = D₂ := by
          by_contra hneD
          exact Finset.disjoint_left.mp
            (hPdisj (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₁, h₁, hDC₁⟩)
              (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₂, h₂, hD₂C₂⟩) hneD) hvD hvD₂
        exact Finset.disjoint_left.mp (hAdisj h₁ h₂ hne) hDC₁ (hDD₂ ▸ hD₂C₂)
      have hfiltEq : goodTrees.filter (fun T ↦ allValidCutsPartition pop I T = toVertPart A) =
          (splittableSpanningTrees G pop I U).filter
            (fun T ↦ allValidCutsPartition pop I T = toVertPart A) := by
        ext T
        simp only [goodTrees, Finset.mem_filter]
        constructor
        · exact fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, fun D hDP ↦ ?_⟩, h2⟩
          rw [← hAbi, Finset.mem_biUnion] at hDP
          obtain ⟨C, hCA, hDC⟩ := hDP
          exact ⟨C.biUnion id, h2.symm ▸ Finset.mem_image.mpr ⟨C, hCA, rfl⟩,
            Finset.subset_biUnion_of_mem id hDC⟩
      have hprodEq : ∀ T ∈ goodTrees.filter (fun T ↦ allValidCutsPartition pop I T = toVertPart A),
          (∏ H ∈ allValidCutsPartition pop I T,
            bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)) =
          ∏ C ∈ A, bonsaiAllCutsProb G pop I (C.biUnion id) C := by
        intro T hT
        rw [(Finset.mem_filter.mp hT).2]
        dsimp only [toVertPart]
        rw [Finset.prod_image hbiInj]
        refine Finset.prod_congr rfl fun C hCA ↦ ?_
        congr 1
        ext D
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hDP, hDC⟩
          rw [← hAbi, Finset.mem_biUnion] at hDP
          obtain ⟨C', hC'A, hDC'⟩ := hDP
          have hEqC : C' = C := by
            by_contra hne
            obtain ⟨v, hvD⟩ := hPne D (hAbi ▸ Finset.mem_biUnion.mpr ⟨C', hC'A, hDC'⟩)
            obtain ⟨D', hD'C, hvD'⟩ := Finset.mem_biUnion.mp (hDC hvD)
            have hDD' : D = D' := by
              by_contra hneD
              exact Finset.disjoint_left.mp
                (hPdisj (hAbi ▸ Finset.mem_biUnion.mpr ⟨C', hC'A, hDC'⟩)
                  (hAbi ▸ Finset.mem_biUnion.mpr ⟨C, hCA, hD'C⟩) hneD) hvD hvD'
            exact Finset.disjoint_left.mp (hAdisj hC'A hCA hne) hDC' (hDD' ▸ hD'C)
          exact hEqC ▸ hDC'
        · intro hDC
          exact ⟨hAbi ▸ Finset.mem_biUnion.mpr ⟨C, hCA, hDC⟩, Finset.subset_biUnion_of_mem id hDC⟩
      rw [Finset.sum_congr rfl hprodEq, Finset.sum_const, nsmul_eq_mul, hfiltEq,
        bonsaiStepProb_of_pos G pop I hSTpos, mul_div_right_comm]
    have hsumGood' :
        (∑ T ∈ splittableSpanningTrees G pop I U,
          have Q := allValidCutsPartition pop I T
          if P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q, D ⊆ H then
            ∏ H ∈ Q, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
          else 0) / (splittableSpanningTreeCount G pop I U : ℝ) =
        ∑ A ∈ topSplits G P,
          bonsaiStepProb G pop I U (toVertPart A) *
            ∏ C ∈ A, bonsaiAllCutsProb G pop I (C.biUnion id) C := by
      have hcongr :
          (∑ T ∈ splittableSpanningTrees G pop I U,
            have Q := allValidCutsPartition pop I T
            if P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q, D ⊆ H then
              ∏ H ∈ Q, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
            else 0) =
          ∑ T ∈ splittableSpanningTrees G pop I U,
            let Q := allValidCutsPartition pop I T
            if P.biUnion id = U ∧ ∀ D ∈ P, ∃ H ∈ Q, D ⊆ H then
              ∏ H ∈ Q, bonsaiAllCutsProb G pop I H (P.filter fun D ↦ D ⊆ H)
            else 0 := Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hcongr, hsumGood, hstepSum]
    trans (∑ A ∈ topSplits G P,
      bonsaiStepProb G pop I U (toVertPart A) *
        ∏ C ∈ A, bonsaiAllCutsProb G pop I (C.biUnion id) C)
    · rw [← hsumGood']
      congr 1
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      dsimp only
      split_ifs
      · refine Finset.prod_congr rfl fun H _ ↦ congrArg _ (by ext D; simp)
      · rfl
    rw [sum_splittingOrderWeight_eq hUconn hcard, Finset.mul_sum]
    -- Step 2: Apply `bonsaiStepProb_eq_formula` and the IH on every `C ∈ A`.
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨hAcard, hAne, hAdisj, hAbi, hAconn⟩ := mem_topSplits.mp hA
    obtain ⟨hQAconn, hQAcard, hQAmul⟩ := htoVert_part A hA
    have hbiInj : Set.InjOn (fun C : Finset (Finset V) ↦ C.biUnion id) (A : Set _) := by
      intro C₁ h₁ C₂ h₂ hEq
      dsimp only at hEq
      by_contra hne
      obtain ⟨D, hDC₁⟩ := hAne C₁ h₁
      obtain ⟨v, hvD⟩ := hPne D (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₁, h₁, hDC₁⟩)
      have hv₂ : v ∈ C₂.biUnion id := hEq ▸ Finset.mem_biUnion.mpr ⟨D, hDC₁, hvD⟩
      obtain ⟨D₂, hD₂C₂, hvD₂⟩ := Finset.mem_biUnion.mp hv₂
      have hDD₂ : D = D₂ := by
        by_contra hneD
        exact Finset.disjoint_left.mp
          (hPdisj (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₁, h₁, hDC₁⟩)
            (hAbi ▸ Finset.mem_biUnion.mpr ⟨C₂, h₂, hD₂C₂⟩) hneD) hvD hvD₂
      exact Finset.disjoint_left.mp (hAdisj h₁ h₂ hne) hDC₁ (hDD₂ ▸ hD₂C₂)
    rw [bonsaiStepProb_eq_formula hpop hI hUconn hQAconn (by omega) hQAmul,
      ← splitQuotientCount_eq G A hQAconn.pairwiseDisjoint]
    dsimp only [toVertPart]
    rw [Finset.prod_image hbiInj]
    have hpiece : ∀ C ∈ A,
        (unsplittableSpanningTreeCount G pop I (C.biUnion id) : ℝ) *
          bonsaiAllCutsProb G pop I (C.biUnion id) C =
        (∏ D ∈ C, (inducedSpanningTreeCount G D : ℝ)) *
          ((if 1 < C.card then unsplittableOdds G pop I (C.biUnion id) else 1) *
            ∑ F_C ∈ splittingOrders G C, splittingOrderWeight G pop I C F_C) := by
      intro C hCA
      have hCsubP : C ⊆ P := hAbi ▸ Finset.subset_biUnion_of_mem id hCA
      by_cases hC1 : 1 < C.card
      · have hClt : C.card < m := by
          rw [← hPm]
          have hss : C ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hCsubP, fun hEq ↦ by
            have hpos : 0 < (A.erase C).card := by rw [Finset.card_erase_of_mem hCA]; omega
            obtain ⟨C', hC'e⟩ := Finset.card_pos.mp hpos
            obtain ⟨hne, hC'A⟩ := Finset.mem_erase.mp hC'e
            obtain ⟨D, hDC'⟩ := hAne C' hC'A
            exact Finset.disjoint_left.mp (hAdisj hC'A hCA hne) hDC'
              (hEq ▸ hAbi ▸ Finset.mem_biUnion.mpr ⟨C', hC'A, hDC'⟩)⟩
          exact Finset.card_lt_card hss
        have hIH := ih C.card hClt C rfl hC1
          (fun D hDC ↦ hPne D (hCsubP hDC))
          (hPdisj.subset (Finset.coe_subset.mpr hCsubP))
          (fun D hDC ↦ hPconn D (hCsubP hDC))
          (fun D hDC ↦ hPpop D (hCsubP hDC))
          (hAconn C hCA)
        rw [hIH, unsplittableOdds_eq]
        simp only [hC1, ite_true]
        ring
      · have hCcard1 : C.card = 1 := by
          have := Finset.card_pos.mpr (hAne C hCA); omega
        obtain ⟨D, rfl⟩ := Finset.card_eq_one.mp hCcard1
        have hDP : D ∈ P := hCsubP (Finset.mem_singleton_self D)
        simp only [hC1, ite_false, one_mul]
        rw [Finset.singleton_biUnion, id_eq,
          unsplittableSpanningTreeCount_eq_of_regionPop_eq hpop hI (hPpop D hDP),
          bonsaiAllCutsProb_of_regionPop_eq G pop I (hPpop D hDP),
          Finset.prod_singleton, splittingOrders_singleton (hPconn D hDP),
          Finset.sum_singleton, splittingOrderWeight]
        have hsp : splitsOf ({{D}} : Finset (Finset (Finset V))) = ∅ := by
          ext B
          simp [splitsOf]
        have hnc : nontrivialCollectionsOf ({{D}} : Finset (Finset (Finset V))) {D} = ∅ := by
          ext S
          simp [nontrivialCollectionsOf, collectionsOf]
        rw [hsp, hnc, Finset.prod_empty, Finset.prod_empty]
        simp
    have hprodPiece :
        (∏ C ∈ A, (unsplittableSpanningTreeCount G pop I (C.biUnion id) : ℝ)) *
          (∏ C ∈ A, bonsaiAllCutsProb G pop I (C.biUnion id) C) =
        (∏ D ∈ P, (inducedSpanningTreeCount G D : ℝ)) *
          ∏ C ∈ A,
            (if 1 < C.card then unsplittableOdds G pop I (C.biUnion id) else 1) *
              ∑ F_C ∈ splittingOrders G C, splittingOrderWeight G pop I C F_C := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hpiece, Finset.prod_mul_distrib]
      congr 1
      rw [← hAbi, Finset.prod_biUnion (fun a ha b hb h ↦ hAdisj ha hb h)]
      rfl
    have hcalc :
        ((splitQuotientCount G A : ℝ) *
          ∏ C ∈ A, (unsplittableSpanningTreeCount G pop I (C.biUnion id) : ℝ)) /
          (splittableSpanningTreeCount G pop I U : ℝ) *
          ∏ C ∈ A, bonsaiAllCutsProb G pop I (C.biUnion id) C =
        (splitQuotientCount G A : ℝ) *
          (((∏ C ∈ A, (unsplittableSpanningTreeCount G pop I (C.biUnion id) : ℝ)) *
            ∏ C ∈ A, bonsaiAllCutsProb G pop I (C.biUnion id) C) /
            (splittableSpanningTreeCount G pop I U : ℝ)) := by ring
    rw [hcalc, hprodPiece]
    ring

/-- **Proposition `P:P2` (Appendix A, lines 732–738)**: for any exact-balance `k`-district plan
`P` (`2 ≤ k`, positive node populations, `G` connected), the probability that Algorithm 1
(`alg:perfect-balance-1`) generates `P` equals
`(∏ D ∈ P, ST(D) / ST_+(G)) * ∑_{SO} (∏_A C(A)) (∏_S Ω(S))`. -/
theorem bonsaiAllCutsProb_eq_splittingOrder_sum [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {pop : V → ℝ} (hpop : ∀ v, 0 < pop v)
    {k : ℕ} (hk : 2 ≤ k) {P : Finset (Finset V)} (hP : IsExactPlan G pop k P) :
    bonsaiAllCutsProb G pop (idealPop pop k) Finset.univ P =
      ((∏ D ∈ P, (inducedSpanningTreeCount G D : ℝ)) /
        (splittableSpanningTreeCount G pop (idealPop pop k) Finset.univ : ℝ)) *
        ∑ F ∈ splittingOrders G P,
          (∏ A ∈ splitsOf F, (splitQuotientCount G A : ℝ)) *
            (∏ S ∈ nontrivialCollectionsOf F P,
              unsplittableOdds G pop (idealPop pop k) (S.biUnion id)) := by
  have : Nonempty V := hG.nonempty
  have hI : 0 < idealPop pop k := idealPop_pos hpop (by omega)
  have hUconn : (G.induce ((P.biUnion id : Finset V) : Set V)).Connected := by
    rw [hP.biUnion_eq, ← liftToUniv_eq_induce]
    exact (liftToUnivIso G).connected_iff.mp hG
  have haux := bonsaiAllCutsProb_eq_splittingOrder_sum_aux hpop hI P.card P rfl
    (hP.card_eq.symm ▸ hk) hP.nonempty hP.pairwiseDisjoint hP.connected hP.exact_pop hUconn
  rw [hP.biUnion_eq] at haux
  exact haux

end SplittingOrders

end Papers.arxiv_2603_18347
