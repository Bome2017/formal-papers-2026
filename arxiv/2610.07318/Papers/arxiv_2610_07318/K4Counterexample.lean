

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Garami, "A note on the list chromatic
   number of two matroids", arXiv:2610.07318v1, https://arxiv.org/abs/2610.07318v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidColoring.BaseOrderable
public import PaperLib.Combinatorics.MatroidColoring.GraphicReduction

/-!
# Separation of Common Chromatic and List Chromatic Numbers via $K_4$

Formalizes Theorem 1.1, Section 2.1, and the non-strong-base-orderability observation at the
beginning of Section 2.2 of Bence Garami, *A Note on the List Chromatic Number of Two Matroids*
(`arXiv:2610.07318`, `list_coloring.tex`).

Specifically, we characterize complementary spanning trees and cycle-matroid bases of `K₄` via
opposite edge pairs, construct the graphic matroid `M₁` (three disjoint copies of `M(K₄)`) and
the unit-capacity partition matroid `M₂` (nine two-element blocks), show that `M₁` is not strongly
base-orderable, prove `χ(M₁, M₂) = χ(M₁) = χ(M₂) = 2`, construct the explicit `2`-uniform list
assignment witnessing `χ_ℓ(M₁, M₂) > 2`, derive `χ_ℓ(M₁, M₂) ≤ 3` from the graphic
partition-matroid reduction theorem and Galvin's theorem, and conclude `χ_ℓ(M₁, M₂) = 3`.

## Main declarations

In namespace `Papers.arxiv_2610_07318`:
- `completeFourGraph`, `k4OppositePair`, `IsSplitPair`, `k4_complementary_spanningTrees_iff`,
  `k4_complementary_isBase_iff`.
- `threeK4Graph`, `counterexampleGraphic`, `counterexampleGraphic_isGraphic`,
  `counterexampleGraphic_finite`, `counterexampleGraphic_copy_isIso`,
  `counterexampleGraphic_indep_iff`, `not_isStronglyBaseOrderable_counterexampleGraphic`.
- `counterexamplePartBlocks`, `counterexamplePartBlocks_pairwiseDisjoint`,
  `counterexamplePartBlocks_cover`, `counterexamplePartition`, `counterexamplePartition_ground`,
  `counterexamplePartition_isUnitPartitionMatroid`, `counterexamplePartition_isPartitionMatroid`.
- `counterexample_commonColorable_two`, `counterexample_not_commonColorable_one`,
  `counterexample_commonChromaticNumber_eq_two`, `counterexampleGraphic_chromaticNumber_eq_two`,
  `counterexamplePartition_chromaticNumber_eq_two`.
- `counterexampleList`, `counterexample_not_isCommonListColorable`,
  `counterexample_not_isCommonChoosable_two`, `counterexample_isCommonChoosable_three`,
  `counterexample_commonListChromaticNumber_eq_three`,
  `exists_graphic_partition_commonChromaticNumber_two_commonListChromaticNumber_three`.

## Source correspondence

In `list_coloring.tex`:
- `\label{cla:k4}`: `k4OppositePair`, `IsSplitPair`, `k4_complementary_spanningTrees_iff`,
  `k4_complementary_isBase_iff`.
- `\label{fig:construction}` and `\label{sec:counterexample}`: `threeK4Graph`,
  `counterexampleGraphic`, `counterexamplePartBlocks`, `counterexamplePartition`,
  `counterexample_commonColorable_two`, `counterexample_not_commonColorable_one`,
  `counterexample_commonChromaticNumber_eq_two`, `counterexampleList`,
  `counterexample_not_isCommonListColorable`, `counterexample_not_isCommonChoosable_two`,
  `counterexample_isCommonChoosable_three`, `counterexample_commonListChromaticNumber_eq_three`.
- `\label{thm:counterintro}`:
  `exists_graphic_partition_commonChromaticNumber_two_commonListChromaticNumber_three`.
- Section 2.2 (`\label{sec:sbo}`, non-strong-base-orderability of `M₁`):
  `counterexampleGraphic_copy_isIso`, `not_isStronglyBaseOrderable_counterexampleGraphic`.
-/

@[expose] public section

open Set Function
open scoped Graph Matroid

namespace Papers.arxiv_2610_07318

/-! ### 1. Complementary Spanning Trees of `K₄` -/

section K4SpanningTrees

/-- The complete graph `K₄` on `Fin 4` represented as a `Graph`. -/
noncomputable def completeFourGraph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))

lemma completeFourGraph_def :
    completeFourGraph = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4)) := rfl

@[simp] lemma completeFourGraph_vertexSet : V(completeFourGraph) = Set.univ := rfl

@[simp] lemma completeFourGraph_edgeSet :
    E(completeFourGraph) = {e : Sym2 (Fin 4) | ¬ e.IsDiag} := by
  ext e; induction e using Sym2.ind with | _ a b => simp [completeFourGraph]

@[simp] lemma completeFourGraph_isLink {e : Sym2 (Fin 4)} {u v : Fin 4} :
    completeFourGraph.IsLink e u v ↔ u ≠ v ∧ e = s(u, v) := by
  simp only [completeFourGraph, Graph.ofSimpleGraph_isLink]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [h1] using h2, h1⟩,
    fun ⟨hne, h1⟩ ↦ ⟨h1, by simpa [h1] using hne⟩⟩

private lemma completeFourGraph_connected : completeFourGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨0, by simp⟩, fun x y _ _ ↦ ?_⟩
  obtain rfl | hne := eq_or_ne x y
  · exact Graph.Reachable.refl (by simp)
  · exact (completeFourGraph_isLink.mpr ⟨hne, rfl⟩).reachable

private lemma completeFourGraph_edgeSet_ncard : E(completeFourGraph).ncard = 6 := by
  rw [show E(completeFourGraph) = ((Finset.univ.filter fun e : Sym2 (Fin 4) ↦ ¬ e.IsDiag :
    Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) from by ext e; simp, ncard_coe_finset]; decide

private lemma completeFourGraph_cycleMatroid_rank : completeFourGraph.cycleMatroid.rank = 3 := by
  rw [Graph.cycleMatroid_rank_eq, completeFourGraph_vertexSet,
    Graph.componentCount_eq_one_iff.mpr completeFourGraph_connected, ncard_univ, Nat.card_fin]

private lemma completeFour_indep_ncard_le_three {A : Set (Sym2 (Fin 4))}
    (hA : completeFourGraph.cycleMatroid.Indep A) : A.ncard ≤ 3 := by
  have hle := hA.encard_le_eRank
  rw [← completeFourGraph.cycleMatroid.cast_rank_eq, completeFourGraph_cycleMatroid_rank,
    ← (Set.toFinite A).cast_ncard_eq, Nat.cast_le] at hle; exact hle

private lemma completeFour_isBase_of_indep_ncard_three {A : Set (Sym2 (Fin 4))}
    (hA : completeFourGraph.cycleMatroid.Indep A) (hA3 : A.ncard = 3) :
    completeFourGraph.cycleMatroid.IsBase A := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
  rwa [Set.eq_of_subset_of_ncard_le hAB (by
    rw [hA3, hB.ncard_eq_rank, completeFourGraph_cycleMatroid_rank]) (Set.toFinite _)]

private lemma completeFour_sdiff_ncard_three {S T : Set (Sym2 (Fin 4))}
    (hSE : S ⊆ E(completeFourGraph)) (hT : T = E(completeFourGraph) \ S) (hS3 : S.ncard = 3) :
    T.ncard = 3 := by
  have hadd := ncard_union_eq (by rw [hT]; exact disjoint_sdiff_self_right)
    (Set.toFinite S) (Set.toFinite T)
  rw [show S ∪ T = E(completeFourGraph) from hT ▸ union_sdiff_cancel hSE,
    completeFourGraph_edgeSet_ncard, hS3] at hadd; omega

private lemma completeFour_isBase_path {a b c d : Fin 4} (hnd : [a, b, c, d].Nodup) :
    completeFourGraph.cycleMatroid.IsBase {s(a, b), s(b, c), s(c, d)} := by
  have h1 := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  obtain ⟨⟨hab, _, _⟩, ⟨hbc, _⟩, hcd, -⟩ := h1
  let B : Set (Sym2 (Fin 4)) := {s(a, b), s(b, c), s(c, d)}
  have hBE : B ⊆ E(completeFourGraph) := fun e he ↦ by
    rcases he with rfl | rfl | rfl <;>
      exact (completeFourGraph_isLink.mpr ⟨by assumption, rfl⟩).edge_mem
  rw [completeFourGraph_connected.cycleMatroid_isBase_iff, Graph.isSpanningTree_def]
  refine ⟨hBE, completeFourGraph.restrict_isSpanningSubgraph B,
    Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨?_, ?_⟩⟩
  · rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨0, by simp⟩, fun x y _ _ ↦ ?_⟩
    have hlab : (completeFourGraph.restrict B).IsLink s(a, b) a b :=
      ⟨mem_insert _ _, completeFourGraph_isLink.mpr ⟨hab, rfl⟩⟩
    have hlbc : (completeFourGraph.restrict B).IsLink s(b, c) b c :=
      ⟨mem_insert_of_mem _ (mem_insert _ _), completeFourGraph_isLink.mpr ⟨hbc, rfl⟩⟩
    have hlcd : (completeFourGraph.restrict B).IsLink s(c, d) c d :=
      ⟨mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)),
        completeFourGraph_isLink.mpr ⟨hcd, rfl⟩⟩
    have hmem : ∀ z : Fin 4, (completeFourGraph.restrict B).Reachable z a := fun z ↦ by
      have huniv : ([a, b, c, d].toFinset : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd]; rfl)
      have hz := List.mem_toFinset.mp (huniv ▸ Finset.mem_univ z)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Graph.Reachable.refl (by simp)
      · exact hlab.symm.reachable
      · exact hlbc.symm.reachable.trans hlab.symm.reachable
      · exact hlcd.symm.reachable.trans (hlbc.symm.reachable.trans hlab.symm.reachable)
    exact (hmem x).trans (hmem y).symm
  · have hne : s(a, b) ≠ s(b, c) ∧ s(a, b) ≠ s(c, d) ∧ s(b, c) ≠ s(c, d) := by
      simp only [ne_eq, Sym2.eq_iff]; tauto
    rw [show V(completeFourGraph.restrict B).ncard = 4 by simp, Graph.edgeSet_restrict,
      inter_eq_right.mpr hBE, ncard_insert_of_notMem (by simp [hne.1, hne.2.1]),
      ncard_insert_of_notMem (by simp [hne.2.2]), ncard_singleton]

private lemma completeFour_not_indep_triangle {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) {C : Set (Sym2 (Fin 4))} (hsub : {s(a, b), s(b, c), s(c, a)} ⊆ C) :
    ¬ completeFourGraph.cycleMatroid.Indep C := by
  intro hI; rw [Graph.cycleMatroid_indep_iff] at hI
  have h₁ : (completeFourGraph.restrict C).IsLink s(a, b) a b :=
    ⟨hsub (mem_insert _ _), completeFourGraph_isLink.mpr ⟨hab, rfl⟩⟩
  have h₂ : (completeFourGraph.restrict C).IsLink s(b, c) b c :=
    ⟨hsub (mem_insert_of_mem _ (mem_insert _ _)), completeFourGraph_isLink.mpr ⟨hbc, rfl⟩⟩
  have h₃ : (completeFourGraph.restrict C).IsLink s(c, a) c a :=
    ⟨hsub (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))),
      completeFourGraph_isLink.mpr ⟨hca, rfl⟩⟩
  let q := Graph.Walk.cons s(b, c) h₂ (Graph.Walk.cons s(c, a) h₃ Graph.Walk.nil)
  exact Graph.isForest_def.mp hI.2 (Graph.Walk.cons s(a, b) h₁ q)
    ((Graph.Walk.cons_isCycle_iff s(a, b) h₁ q).mpr ⟨by
      simp [q, Graph.Walk.isPath_def, hbc, hca, hab.symm], by
      simp only [q, Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sym2.eq_iff]; exact ⟨by tauto, by tauto⟩⟩)

/-- The three opposite edge pairs of `K₄` on `Fin 4`: `0 ↦ {s(0, 1), s(2, 3)}`,
`1 ↦ {s(0, 2), s(1, 3)}`, and `2 ↦ {s(0, 3), s(1, 2)}`. -/
def k4OppositePair : Fin 3 → Set (Sym2 (Fin 4))
  | 0 => {s(0, 1), s(2, 3)} | 1 => {s(0, 2), s(1, 3)} | 2 => {s(0, 3), s(1, 2)}

lemma k4OppositePair_def (p : Fin 3) :
    k4OppositePair p = match p with
      | 0 => {s(0, 1), s(2, 3)} | 1 => {s(0, 2), s(1, 3)} | 2 => {s(0, 3), s(1, 2)} := by
  fin_cases p <;> rfl

/-- Two edge sets `S` and `T` *split* an edge set `P` if both `S ∩ P` and `T ∩ P` are
nonempty. -/
def IsSplitPair (P S T : Set (Sym2 (Fin 4))) : Prop :=
  (S ∩ P).Nonempty ∧ (T ∩ P).Nonempty

lemma isSplitPair_def (P S T : Set (Sym2 (Fin 4))) :
    IsSplitPair P S T = ((S ∩ P).Nonempty ∧ (T ∩ P).Nonempty) := rfl

@[grind =]
theorem isSplitPair_iff {P S T : Set (Sym2 (Fin 4))} :
    IsSplitPair P S T ↔ (S ∩ P).Nonempty ∧ (T ∩ P).Nonempty := Iff.rfl

private def k4PairLeft : Fin 3 → Sym2 (Fin 4) | 0 => s(0, 1) | 1 => s(0, 2) | 2 => s(0, 3)
private def k4PairRight : Fin 3 → Sym2 (Fin 4) | 0 => s(2, 3) | 1 => s(1, 3) | 2 => s(1, 2)
private def k4Pick (p : Fin 3) (b : Bool) : Sym2 (Fin 4) :=
  if b then k4PairLeft p else k4PairRight p
private def k4OppFinset (p : Fin 3) : Finset (Sym2 (Fin 4)) := {k4PairLeft p, k4PairRight p}

private lemma k4OppositePair_eq_finset (p : Fin 3) :
    k4OppositePair p = (k4OppFinset p : Set (Sym2 (Fin 4))) := by
  fin_cases p <;> simp [k4OppFinset, k4PairLeft, k4PairRight, k4OppositePair_def]

private lemma k4OppFinset_props :
    (∀ p : Fin 3, (k4OppFinset p).card = 2) ∧
    (∀ p : Fin 3, ∀ e ∈ k4OppFinset p, ¬ e.IsDiag) ∧
    (∀ p q : Fin 3, p ≠ q → Disjoint (k4OppFinset p) (k4OppFinset q)) ∧
    (∀ e : Sym2 (Fin 4), ¬ e.IsDiag → ∃ p : Fin 3, e ∈ k4OppFinset p) := by decide

private lemma k4OppositePair_ncard (p : Fin 3) : (k4OppositePair p).ncard = 2 := by
  rw [k4OppositePair_eq_finset, ncard_coe_finset, k4OppFinset_props.1]

private lemma k4OppositePair_subset (p : Fin 3) : k4OppositePair p ⊆ E(completeFourGraph) := by
  rw [k4OppositePair_eq_finset, completeFourGraph_edgeSet]
  exact fun e he ↦ k4OppFinset_props.2.1 p e he

private lemma k4OppositePair_pairwiseDisjoint : Pairwise (Disjoint on k4OppositePair) := by
  intro _ _ h
  simpa [Function.onFun, k4OppositePair_eq_finset, Finset.disjoint_coe] using
    k4OppFinset_props.2.2.1 _ _ h

private lemma k4OppositePair_iUnion : (⋃ p : Fin 3, k4OppositePair p) = E(completeFourGraph) := by
  refine subset_antisymm (iUnion_subset k4OppositePair_subset) fun e he ↦ ?_
  rw [completeFourGraph_edgeSet] at he; obtain ⟨p, hp⟩ := k4OppFinset_props.2.2.2 e he
  exact mem_iUnion.mpr ⟨p, by simpa [k4OppositePair_eq_finset] using hp⟩

private lemma k4OppositePair_eq_pick (p : Fin 3) (b : Bool) :
    k4OppositePair p = {k4Pick p b, k4Pick p (!b)} := by
  rw [k4OppositePair_eq_finset]; cases b <;> simp [k4OppFinset, k4Pick, pair_comm]

private lemma k4OppositePair_inter_ncard_add {S T : Set (Sym2 (Fin 4))}
    (hT : T = E(completeFourGraph) \ S) (p : Fin 3) :
    (S ∩ k4OppositePair p).ncard + (T ∩ k4OppositePair p).ncard = 2 := by
  have hunion : (S ∩ k4OppositePair p) ∪ (T ∩ k4OppositePair p) = k4OppositePair p := by
    ext e; simp only [mem_union, mem_inter_iff, hT, mem_sdiff]
    exact ⟨fun h ↦ h.elim And.right And.right, fun hp ↦ (em (e ∈ S)).elim
      (fun hs ↦ Or.inl ⟨hs, hp⟩) (fun hs ↦ Or.inr ⟨⟨k4OppositePair_subset p hp, hs⟩, hp⟩)⟩
  have hdisj : Disjoint (S ∩ k4OppositePair p) (T ∩ k4OppositePair p) := by
    rw [disjoint_left]; intro e h1 h2; rw [hT] at h2; exact h2.1.2 h1.1
  rw [← ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, k4OppositePair_ncard p]

private lemma isSplitPair_iff_ncard_eq_one {S T : Set (Sym2 (Fin 4))}
    (hT : T = E(completeFourGraph) \ S) (p : Fin 3) :
    IsSplitPair (k4OppositePair p) S T ↔ (S ∩ k4OppositePair p).ncard = 1 := by
  have hsum := k4OppositePair_inter_ncard_add hT p
  rw [isSplitPair_iff, ← ncard_pos (hs := Set.toFinite _), ← ncard_pos (hs := Set.toFinite _)]
  omega

private lemma sum_k4OppositePair_ncard {A : Set (Sym2 (Fin 4))} (hAE : A ⊆ E(completeFourGraph)) :
    (A ∩ k4OppositePair 0).ncard + (A ∩ k4OppositePair 1).ncard +
      (A ∩ k4OppositePair 2).ncard = A.ncard := by
  have hU : A = (A ∩ k4OppositePair 0) ∪ ((A ∩ k4OppositePair 1) ∪ (A ∩ k4OppositePair 2)) := by
    ext e; simp only [mem_union, mem_inter_iff]
    refine ⟨fun he ↦ ?_, fun h ↦ by rcases h with h | h | h <;> exact h.1⟩
    obtain ⟨p, hp⟩ := mem_iUnion.mp (k4OppositePair_iUnion.symm ▸ hAE he)
    fin_cases p <;> [exact Or.inl ⟨he, hp⟩; exact Or.inr (Or.inl ⟨he, hp⟩);
      exact Or.inr (Or.inr ⟨he, hp⟩)]
  have hd : ∀ a b : Fin 3, a ≠ b → Disjoint (A ∩ k4OppositePair a) (A ∩ k4OppositePair b) :=
    fun _ _ h ↦ (k4OppositePair_pairwiseDisjoint h).mono inter_subset_right inter_subset_right
  conv_rhs => rw [hU]
  rw [ncard_union_eq (disjoint_union_right.mpr ⟨hd 0 1 (by decide), hd 0 2 (by decide)⟩)
      (Set.toFinite _) (Set.toFinite _),
    ncard_union_eq (hd 1 2 (by decide)) (Set.toFinite _) (Set.toFinite _), add_assoc]

private lemma fin3_sum_shift (p : Fin 3) (f : Fin 3 → ℕ) :
    f p + f (p + 1) + f (p + 2) = f 0 + f 1 + f 2 := by
  fin_cases p <;> simp only [Fin.isValue]
  · change f 0 + f 1 + f 2 = _; rfl
  · change f 1 + f 2 + f 0 = _; omega
  · change f 2 + f 0 + f 1 = _; omega

private lemma fin3_shift_ne : ∀ p : Fin 3, p + 1 ≠ p ∧ p + 2 ≠ p ∧ p + 1 ≠ p + 2 := by decide

private def k4TriVertices : Bool → Bool → Bool → Fin 4 × Fin 4 × Fin 4
  | true, true, true => (1, 2, 3)   | true, true, false => (0, 1, 2)
  | true, false, true => (0, 1, 3)  | true, false, false => (0, 2, 3)
  | false, true, true => (0, 2, 3)  | false, true, false => (0, 1, 3)
  | false, false, true => (0, 1, 2) | false, false, false => (1, 2, 3)

private def k4TripleFinset (b₀ b₁ b₂ : Bool) : Finset (Sym2 (Fin 4)) :=
  {k4Pick 0 b₀, k4Pick 1 b₁, k4Pick 2 b₂}

private lemma k4TripleFinset_triangle : ∀ p : Bool × Bool × Bool,
    let (a, b, c) := k4TriVertices p.1 p.2.1 p.2.2
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      ((s(a, b) ∈ k4TripleFinset p.1 p.2.1 p.2.2 ∧ s(b, c) ∈ k4TripleFinset p.1 p.2.1 p.2.2 ∧
        s(c, a) ∈ k4TripleFinset p.1 p.2.1 p.2.2) ∨
       (s(a, b) ∈ k4TripleFinset (!p.1) (!p.2.1) (!p.2.2) ∧
        s(b, c) ∈ k4TripleFinset (!p.1) (!p.2.1) (!p.2.2) ∧
        s(c, a) ∈ k4TripleFinset (!p.1) (!p.2.1) (!p.2.2))) := by decide

private def pathOfOppEdge (q : Fin 3) (e : Sym2 (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  match q with
  | 0 => if e = s(0, 2) then (1, 0, 2, 3) else if e = s(0, 3) then (1, 0, 3, 2)
      else if e = s(1, 2) then (0, 1, 2, 3) else (0, 1, 3, 2)
  | 1 => if e = s(0, 1) then (2, 0, 1, 3) else if e = s(0, 3) then (2, 0, 3, 1)
      else if e = s(1, 2) then (0, 2, 1, 3) else (0, 2, 3, 1)
  | 2 => if e = s(0, 1) then (3, 0, 1, 2) else if e = s(0, 2) then (3, 0, 2, 1)
      else if e = s(1, 3) then (0, 3, 1, 2) else (0, 3, 2, 1)

private lemma pathOfOppEdge_spec : ∀ qe : Fin 3 × Sym2 (Fin 4),
    ¬ qe.2.IsDiag → qe.2 ∉ k4OppFinset qe.1 →
      let (a, b, c, d) := pathOfOppEdge qe.1 qe.2
      [a, b, c, d].Nodup ∧ ({s(a, b), s(b, c), s(c, d)} : Finset (Sym2 (Fin 4))) =
        insert qe.2 (k4OppFinset qe.1) := by decide

private lemma completeFour_isBase_of_oppositePair_insert (q : Fin 3) {e : Sym2 (Fin 4)}
    (heE : e ∈ E(completeFourGraph)) (heq : e ∉ k4OppositePair q) :
    completeFourGraph.cycleMatroid.IsBase (insert e (k4OppositePair q)) := by
  rw [completeFourGraph_edgeSet] at heE; rw [k4OppositePair_eq_finset] at heq ⊢
  obtain ⟨hnd, hset⟩ := pathOfOppEdge_spec (q, e) heE (by simpa using heq)
  have hcoe := congrArg (fun s : Finset (Sym2 (Fin 4)) ↦ (s : Set (Sym2 (Fin 4)))) hset
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hcoe
  rw [← hcoe]; exact completeFour_isBase_path hnd

private lemma completeFour_pair_subset_of_not_isSplitPair {S T : Set (Sym2 (Fin 4))}
    (hT : T = E(completeFourGraph) \ S) {q : Fin 3} (hn : ¬ IsSplitPair (k4OppositePair q) S T) :
    k4OppositePair q ⊆ S ∨ k4OppositePair q ⊆ T := by
  have hnc := k4OppositePair_inter_ncard_add hT q
  have hne1 : (S ∩ k4OppositePair q).ncard ≠ 1 :=
    fun h ↦ hn ((isSplitPair_iff_ncard_eq_one hT q).mpr h)
  rcases (by omega : (S ∩ k4OppositePair q).ncard = 2 ∨
      (T ∩ k4OppositePair q).ncard = 2) with h2 | h2
  · exact Or.inl ((Set.eq_of_subset_of_ncard_le inter_subset_right
      (by rw [h2, k4OppositePair_ncard]) (Set.toFinite _)).symm.trans_subset inter_subset_left)
  · exact Or.inr ((Set.eq_of_subset_of_ncard_le inter_subset_right
      (by rw [h2, k4OppositePair_ncard]) (Set.toFinite _)).symm.trans_subset inter_subset_left)

private lemma completeFour_isBase_of_unique_split {S T : Set (Sym2 (Fin 4))}
    (hSE : S ⊆ E(completeFourGraph)) (hT : T = E(completeFourGraph) \ S) (hS3 : S.ncard = 3)
    (huniq : ∃! p : Fin 3, IsSplitPair (k4OppositePair p) S T) :
    completeFourGraph.cycleMatroid.IsBase S ∧ completeFourGraph.cycleMatroid.IsBase T := by
  obtain ⟨p₀, hp₀, hp₀_uniq⟩ := huniq
  have hp₀_S1 := (isSplitPair_iff_ncard_eq_one hT p₀).mp hp₀
  have hother : ∀ q : Fin 3, q ≠ p₀ →
      (S ∩ k4OppositePair q).ncard = 0 ∨ (S ∩ k4OppositePair q).ncard = 2 := fun q hqp ↦ by
    have hne1 : (S ∩ k4OppositePair q).ncard ≠ 1 :=
      fun h ↦ hqp (hp₀_uniq q ((isSplitPair_iff_ncard_eq_one hT q).mpr h))
    have hle : (S ∩ k4OppositePair q).ncard ≤ 2 :=
      (ncard_le_ncard inter_subset_right (Set.toFinite _)).trans_eq (k4OppositePair_ncard q)
    omega
  have hex : ∃ qS qT : Fin 3, qS ≠ p₀ ∧ qT ≠ p₀ ∧
      (S ∩ k4OppositePair qS).ncard = 2 ∧ (S ∩ k4OppositePair qT).ncard = 0 := by
    have hsum : (S ∩ k4OppositePair p₀).ncard + (S ∩ k4OppositePair (p₀ + 1)).ncard +
        (S ∩ k4OppositePair (p₀ + 2)).ncard = 3 := by
      rw [fin3_sum_shift p₀ (fun p ↦ (S ∩ k4OppositePair p).ncard), sum_k4OppositePair_ncard hSE,
        hS3]
    rcases hother (p₀ + 1) (fin3_shift_ne p₀).1 with ha | ha <;>
      rcases hother (p₀ + 2) (fin3_shift_ne p₀).2.1 with hb | hb <;>
      first | omega | exact ⟨p₀ + 2, p₀ + 1, (fin3_shift_ne p₀).2.1, (fin3_shift_ne p₀).1, hb, ha⟩
            | exact ⟨p₀ + 1, p₀ + 2, (fin3_shift_ne p₀).1, (fin3_shift_ne p₀).2.1, ha, hb⟩
  obtain ⟨qS, qT, hqSp, hqTp, hqS2, hqT0⟩ := hex
  have hqSS : k4OppositePair qS ⊆ S := (Set.eq_of_subset_of_ncard_le inter_subset_right
    (by rw [hqS2, k4OppositePair_ncard]) (Set.toFinite _)).symm.trans_subset inter_subset_left
  have hqTT : k4OppositePair qT ⊆ T := (Set.eq_of_subset_of_ncard_le inter_subset_right (by
    have := k4OppositePair_inter_ncard_add hT qT; rw [k4OppositePair_ncard]; omega)
    (Set.toFinite _)).symm.trans_subset inter_subset_left
  obtain ⟨eS, heSS, heSp₀⟩ := hp₀.1; obtain ⟨eT, heTT, heTp₀⟩ := hp₀.2
  have heS_not : eS ∉ k4OppositePair qS := fun h ↦
    (k4OppositePair_pairwiseDisjoint hqSp.symm).le_bot ⟨heSp₀, h⟩
  have heT_not : eT ∉ k4OppositePair qT := fun h ↦
    (k4OppositePair_pairwiseDisjoint hqTp.symm).le_bot ⟨heTp₀, h⟩
  have hSeq : insert eS (k4OppositePair qS) = S := Set.eq_of_subset_of_ncard_le
    (insert_subset heSS hqSS) (by rw [ncard_insert_of_notMem heS_not, k4OppositePair_ncard, hS3])
    (Set.toFinite _)
  have hTeq : insert eT (k4OppositePair qT) = T := Set.eq_of_subset_of_ncard_le
    (insert_subset heTT hqTT) (by rw [ncard_insert_of_notMem heT_not, k4OppositePair_ncard,
      completeFour_sdiff_ncard_three hSE hT hS3]) (Set.toFinite _)
  rw [← hSeq, ← hTeq]
  exact ⟨completeFour_isBase_of_oppositePair_insert qS (hSE heSS) heS_not,
    completeFour_isBase_of_oppositePair_insert qT ((hT ▸ sdiff_subset) heTT) heT_not⟩

/-- Cycle-matroid characterization of complementary spanning trees of `K₄`: two complementary
`3`-edge sets `S` and `T` of `K₄` are both bases of `completeFourGraph.cycleMatroid` if and only
if exactly one of the three opposite edge pairs is split between `S` and `T`. -/
theorem k4_complementary_isBase_iff {S T : Set (Sym2 (Fin 4))}
    (hSE : S ⊆ E(completeFourGraph)) (hT : T = E(completeFourGraph) \ S) (hS3 : S.ncard = 3) :
    completeFourGraph.cycleMatroid.IsBase S ∧ completeFourGraph.cycleMatroid.IsBase T ↔
      (∃! p : Fin 3, IsSplitPair (k4OppositePair p) S T) := by
  refine ⟨fun ⟨hBS, hBT⟩ ↦ ?_, completeFour_isBase_of_unique_split hSE hT hS3⟩
  by_contra hnot
  let n : Fin 3 → ℕ := fun p ↦ (S ∩ k4OppositePair p).ncard
  have hn_le : ∀ p : Fin 3, n p ≤ 2 := fun p ↦
    (ncard_le_ncard inter_subset_right (Set.toFinite _)).trans_eq (k4OppositePair_ncard p)
  have hsum : n 0 + n 1 + n 2 = 3 := (sum_k4OppositePair_ncard hSE).trans hS3
  have hnot_u : ¬ ∃! p : Fin 3, n p = 1 := fun ⟨p, hp, hu⟩ ↦ hnot
    ⟨p, (isSplitPair_iff_ncard_eq_one hT p).mpr hp, fun q hq ↦
      hu q ((isSplitPair_iff_ncard_eq_one hT q).mp (by exact hq))⟩
  have hn_all : ∀ p : Fin 3, n p = 1 := by
    have h0 := hn_le 0; have h1 := hn_le 1; have h2 := hn_le 2
    rcases (by omega : (n 0 = 1 ∧ n 1 = 1 ∧ n 2 = 1) ∨ (n 0 = 1 ∧ n 1 ≠ 1 ∧ n 2 ≠ 1) ∨
        (n 1 = 1 ∧ n 0 ≠ 1 ∧ n 2 ≠ 1) ∨ (n 2 = 1 ∧ n 0 ≠ 1 ∧ n 1 ≠ 1)) with
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · intro p; fin_cases p <;> assumption
    · exact absurd ⟨0, ha, fun q hq ↦ by fin_cases q <;> first | rfl | exact absurd hq ‹_›⟩ hnot_u
    · exact absurd ⟨1, ha, fun q hq ↦ by fin_cases q <;> first | rfl | exact absurd hq ‹_›⟩ hnot_u
    · exact absurd ⟨2, ha, fun q hq ↦ by fin_cases q <;> first | rfl | exact absurd hq ‹_›⟩ hnot_u
  have hex_b : ∀ p : Fin 3, ∃ b : Bool, k4Pick p b ∈ S ∧ k4Pick p (!b) ∈ T := fun p ↦ by
    obtain ⟨⟨eS, heS, heSp⟩, ⟨eT, heT, heTp⟩⟩ := (isSplitPair_iff_ncard_eq_one hT p).mpr (hn_all p)
    rw [k4OppositePair_eq_pick p true] at heSp heTp
    rcases heSp with rfl | rfl
    · exact ⟨true, heS, heTp.elim (fun h ↦ False.elim ((hT ▸ heT).2 (h ▸ heS))) (· ▸ heT)⟩
    · exact ⟨false, heS, heTp.elim (· ▸ heT) (fun h ↦ False.elim ((hT ▸ heT).2 (h ▸ heS)))⟩
  obtain ⟨b₀, hb₀S, hb₀T⟩ := hex_b 0; obtain ⟨b₁, hb₁S, hb₁T⟩ := hex_b 1
  obtain ⟨b₂, hb₂S, hb₂T⟩ := hex_b 2
  obtain ⟨hab, hbc, hca, htri⟩ := k4TripleFinset_triangle (b₀, b₁, b₂)
  let a := (k4TriVertices b₀ b₁ b₂).1; let b := (k4TriVertices b₀ b₁ b₂).2.1
  let c := (k4TriVertices b₀ b₁ b₂).2.2
  have hmem : ∀ {X : Set (Sym2 (Fin 4))} {c₀ c₁ c₂ : Bool}, k4Pick 0 c₀ ∈ X → k4Pick 1 c₁ ∈ X →
      k4Pick 2 c₂ ∈ X → s(a, b) ∈ k4TripleFinset c₀ c₁ c₂ → s(b, c) ∈ k4TripleFinset c₀ c₁ c₂ →
      s(c, a) ∈ k4TripleFinset c₀ c₁ c₂ → {s(a, b), s(b, c), s(c, a)} ⊆ X := by
    intro X c₀ c₁ c₂ hc₀ hc₁ hc₂ h1 h2 h3 e he
    have heF : e ∈ k4TripleFinset c₀ c₁ c₂ := by rcases he with rfl | rfl | rfl <;> assumption
    simp only [k4TripleFinset, Finset.mem_insert, Finset.mem_singleton] at heF
    rcases heF with rfl | rfl | rfl <;> assumption
  rcases htri with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact completeFour_not_indep_triangle hab hbc hca (hmem hb₀S hb₁S hb₂S h1 h2 h3) hBS.indep
  · exact completeFour_not_indep_triangle hab hbc hca (hmem hb₀T hb₁T hb₂T h1 h2 h3) hBT.indep

/-- Spanning-tree characterization of complementary `3`-edge sets of `K₄`: two complementary
`3`-edge sets `S` and `T` of `K₄` both induce spanning trees of `completeFourGraph` if and only if
exactly one of the three opposite edge pairs is split between `S` and `T`. -/
theorem k4_complementary_spanningTrees_iff {S T : Set (Sym2 (Fin 4))}
    (hSE : S ⊆ E(completeFourGraph)) (hT : T = E(completeFourGraph) \ S) (hS3 : S.ncard = 3) :
    (completeFourGraph.restrict S).IsSpanningTree completeFourGraph ∧
      (completeFourGraph.restrict T).IsSpanningTree completeFourGraph ↔
      (∃! p : Fin 3, IsSplitPair (k4OppositePair p) S T) := by
  have hTE : T ⊆ E(completeFourGraph) := by rw [hT]; exact sdiff_subset
  have hS_iff := completeFourGraph_connected.cycleMatroid_isBase_iff (B := S)
  have hT_iff := completeFourGraph_connected.cycleMatroid_isBase_iff (B := T)
  rw [← k4_complementary_isBase_iff hSE hT hS3, hS_iff, hT_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hSE, h1⟩, ⟨hTE, h2⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.2, h2.2⟩⟩

end K4SpanningTrees

/-! ### 2. Construction of the Graphic and Partition Matroids `M₁` and `M₂` -/

section CounterexampleConstruction

/-- The disjoint union of three copies of `K₄`, on vertex carrier `Fin 3 × Fin 4` and edge
carrier `Fin 3 × Sym2 (Fin 4)`. -/
def threeK4Graph : Graph (Fin 3 × Fin 4) (Fin 3 × Sym2 (Fin 4)) where
  vertexSet := Set.univ
  edgeSet := {e | ¬ e.2.IsDiag}
  IsLink e u v := u.1 = e.1 ∧ v.1 = e.1 ∧ u.2 ≠ v.2 ∧ e.2 = s(u.2, v.2)
  isLink_symm _ _ := { symm := fun _ _ ⟨hu, hv, hne, he⟩ ↦
    ⟨hv, hu, hne.symm, he.trans Sym2.eq_swap⟩ }
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v x y ⟨hu, hv, -, he1⟩ ⟨hx, hy, -, he2⟩
    rcases Sym2.eq_iff.mp (he1.symm.trans he2) with ⟨hux, -⟩ | ⟨huy, -⟩
    · exact Or.inl (Prod.ext (hu.trans hx.symm) hux)
    · exact Or.inr (Prod.ext (hu.trans hy.symm) huy)
  edge_mem_iff_exists_isLink := fun ⟨i, d⟩ ↦ by
    induction d using Sym2.ind with | _ a b =>
    simp only [mem_ofPred_eq, Sym2.mk_isDiag_iff]
    exact ⟨fun hab ↦ ⟨(i, a), (i, b), rfl, rfl, hab, rfl⟩, fun ⟨_, _, _, _, huv, heq⟩ hab ↦
      huv (Sym2.mk_isDiag_iff.mp ((hab ▸ heq) ▸ Sym2.diag_isDiag b))⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ mem_univ _

@[simp] lemma threeK4Graph_vertexSet : V(threeK4Graph) = Set.univ := rfl
@[simp] lemma threeK4Graph_edgeSet :
    E(threeK4Graph) = {e : Fin 3 × Sym2 (Fin 4) | ¬ e.2.IsDiag} := rfl
@[simp] lemma threeK4Graph_isLink {e : Fin 3 × Sym2 (Fin 4)} {u v : Fin 3 × Fin 4} :
    threeK4Graph.IsLink e u v ↔
      u.1 = e.1 ∧ v.1 = e.1 ∧ u.2 ≠ v.2 ∧ e.2 = s(u.2, v.2) := Iff.rfl

/-- The graphic matroid `M₁` of `threeK4Graph` (direct sum of three copies of `M(K₄)`). -/
noncomputable def counterexampleGraphic : Matroid (Fin 3 × Sym2 (Fin 4)) :=
  threeK4Graph.cycleMatroid

lemma counterexampleGraphic_def : counterexampleGraphic = threeK4Graph.cycleMatroid := rfl

@[simp, grind =]
theorem counterexampleGraphic_ground : counterexampleGraphic.E = E(threeK4Graph) :=
  Graph.cycleMatroid_ground threeK4Graph

/-- `counterexampleGraphic` is a graphic matroid. -/
theorem counterexampleGraphic_isGraphic : counterexampleGraphic.IsGraphic :=
  Matroid.IsGraphic.of_cycleMatroid threeK4Graph

/-- `counterexampleGraphic` is a finite matroid. -/
theorem counterexampleGraphic_finite : counterexampleGraphic.Finite := ⟨Set.toFinite _⟩

private def mapSliceWalk (i : Fin 3) (I : Set (Fin 3 × Sym2 (Fin 4))) :
    ∀ {x y : Fin 4},
      (completeFourGraph.restrict {e : Sym2 (Fin 4) | (i, e) ∈ I}).Walk x y →
        (threeK4Graph.restrict I).Walk (i, x) (i, y)
  | _, _, .nil => .nil
  | _, _, .cons e h q =>
    .cons (i, e) (by
      rw [Graph.restrict_isLink]
      exact ⟨h.1, threeK4Graph_isLink.mpr ⟨rfl, rfl, (completeFourGraph_isLink.mp h.2).1,
        (completeFourGraph_isLink.mp h.2).2⟩⟩) (mapSliceWalk i I q)

private lemma mapSliceWalk_edges_support (i : Fin 3) (I : Set (Fin 3 × Sym2 (Fin 4))) :
    ∀ {x y : Fin 4} (p : (completeFourGraph.restrict {e | (i, e) ∈ I}).Walk x y),
      (mapSliceWalk i I p).edges = p.edges.map (Prod.mk i) ∧
      (mapSliceWalk i I p).support = p.support.map (Prod.mk i)
  | _, _, .nil => by simp [mapSliceWalk]
  | _, _, .cons _ _ q => by
    obtain ⟨he, hs⟩ := mapSliceWalk_edges_support i I q
    simp [mapSliceWalk, he, hs]

private def unmapSliceWalk (i : Fin 3) (I : Set (Fin 3 × Sym2 (Fin 4))) :
    ∀ {a b : Fin 3 × Fin 4}, a.1 = i → (threeK4Graph.restrict I).Walk a b →
      (completeFourGraph.restrict {e : Sym2 (Fin 4) | (i, e) ∈ I}).Walk a.2 b.2
  | _, _, _, .nil => .nil
  | _, _, ha, .cons e h q =>
    let hl := threeK4Graph_isLink.mp h.2
    let hei : e.1 = i := hl.1.symm.trans ha
    let hci : _ = i := hl.2.1.trans hei
    let heJ : e.2 ∈ {e' : Sym2 (Fin 4) | (i, e') ∈ I} := by
      change (i, e.2) ∈ I; rw [show (i, e.2) = e from Prod.ext hei.symm rfl]; exact h.1
    .cons e.2 (by rw [Graph.restrict_isLink]; exact ⟨heJ, completeFourGraph_isLink.mpr
      ⟨hl.2.2.1, hl.2.2.2⟩⟩) (unmapSliceWalk i I hci q)

private lemma unmapSliceWalk_edges_support (i : Fin 3) (I : Set (Fin 3 × Sym2 (Fin 4))) :
    ∀ {a b : Fin 3 × Fin 4} (ha : a.1 = i) (p : (threeK4Graph.restrict I).Walk a b),
      p.edges = (unmapSliceWalk i I ha p).edges.map (Prod.mk i) ∧
      p.support = (unmapSliceWalk i I ha p).support.map (Prod.mk i)
  | a, _, ha, .nil => by
    rw [unmapSliceWalk, Graph.Walk.edges_nil, Graph.Walk.edges_nil, List.map_nil,
      Graph.Walk.support_nil, Graph.Walk.support_nil, List.map_cons, List.map_nil,
      (Prod.ext ha.symm rfl : (i, a.2) = a)]
    exact ⟨rfl, rfl⟩
  | a, _, ha, .cons e h q => by
    have hl := threeK4Graph_isLink.mp h.2
    have hei : e.1 = i := hl.1.symm.trans ha; have hci : _ = i := hl.2.1.trans hei
    obtain ⟨he, hs⟩ := unmapSliceWalk_edges_support i I hci q
    refine ⟨?_, ?_⟩
    · rw [unmapSliceWalk, Graph.Walk.edges_cons, Graph.Walk.edges_cons, List.map_cons, he]
      congr 1; exact Prod.ext hei rfl
    · rw [unmapSliceWalk, Graph.Walk.support_cons, Graph.Walk.support_cons, List.map_cons, hs]
      congr 1; exact Prod.ext ha rfl

private lemma ne_nil_of_edges_ne_nil {α' β' : Type*} {G : Graph α' β'} {x : α'}
    {w : G.Walk x x} (hw : w.edges ≠ []) : w ≠ .nil := fun h ↦ hw (by simp [h])

/-- Independence in `counterexampleGraphic` holds if and only if `I ⊆ E(threeK4Graph)` and each
copy slice `{e | (i, e) ∈ I}` is independent in `completeFourGraph.cycleMatroid`. -/
theorem counterexampleGraphic_indep_iff {I : Set (Fin 3 × Sym2 (Fin 4))} :
    counterexampleGraphic.Indep I ↔
      I ⊆ E(threeK4Graph) ∧
        ∀ i : Fin 3, completeFourGraph.cycleMatroid.Indep {e : Sym2 (Fin 4) | (i, e) ∈ I} := by
  rw [counterexampleGraphic_def, Graph.cycleMatroid_indep_iff]
  simp only [Graph.cycleMatroid_indep_iff]
  refine ⟨fun ⟨hIE, hF⟩ ↦ ⟨hIE, fun i ↦ ⟨fun _ he ↦ by
      simpa [threeK4Graph_edgeSet, completeFourGraph_edgeSet] using hIE he,
    Graph.isForest_def.mpr fun u p hp ↦ ?_⟩⟩, fun ⟨hIE, hslices⟩ ↦
    ⟨hIE, Graph.isForest_def.mpr fun u p hp ↦ ?_⟩⟩
  · obtain ⟨hne, hed_nd, hsupp_nd⟩ := (Graph.Walk.isCycle_def p).mp hp
    obtain ⟨hedges, hsupp⟩ := mapSliceWalk_edges_support i I p
    have hne' : (mapSliceWalk i I p).edges ≠ [] := by
      rw [hedges]; cases p with | nil => exact absurd rfl hne | cons => simp
    refine Graph.isForest_def.mp hF (mapSliceWalk i I p)
      ((Graph.Walk.isCycle_def _).mpr ⟨ne_nil_of_edges_ne_nil hne', ?_, ?_⟩)
    · rw [hedges]; exact hed_nd.map fun _ _ h ↦ (Prod.mk.inj h).2
    · rw [hsupp, ← List.map_tail]; exact hsupp_nd.map fun _ _ h ↦ (Prod.mk.inj h).2
  · obtain ⟨hne, hed_nd, hsupp_nd⟩ := (Graph.Walk.isCycle_def p).mp hp
    obtain ⟨hedges, hsupp⟩ := unmapSliceWalk_edges_support u.1 I rfl p
    have hne' : (unmapSliceWalk u.1 I rfl p).edges ≠ [] := fun h0 ↦ by
      have hp0 : p.edges = [] := by rw [hedges, h0, List.map_nil]
      cases p with | nil => exact hne rfl | cons => simp at hp0
    refine Graph.isForest_def.mp (hslices u.1).2 (unmapSliceWalk u.1 I rfl p)
      ((Graph.Walk.isCycle_def _).mpr ⟨ne_nil_of_edges_ne_nil hne',
        List.Nodup.of_map (Prod.mk u.1) (hedges ▸ hed_nd), ?_⟩)
    have htail := congrArg List.tail hsupp
    rw [← List.map_tail] at htail; exact List.Nodup.of_map (Prod.mk u.1) (htail ▸ hsupp_nd)

/-- Each copy `i : Fin 3` of `counterexampleGraphic` is isomorphic to
`completeFourGraph.cycleMatroid`. -/
theorem counterexampleGraphic_copy_isIso (i : Fin 3) :
    (counterexampleGraphic ↾ {e ∈ counterexampleGraphic.E | e.1 = i}).IsIso
      completeFourGraph.cycleMatroid := by
  let R : Set (Fin 3 × Sym2 (Fin 4)) := {e ∈ counterexampleGraphic.E | e.1 = i}
  let M := counterexampleGraphic ↾ R
  let f : M.E ≃ completeFourGraph.cycleMatroid.E :=
    { toFun := fun x ↦ ⟨x.1.2, by simpa [R, counterexampleGraphic_ground] using (x.2 : x.1 ∈ R).1⟩
      invFun := fun y ↦ ⟨(i, y.1),
        ⟨by simpa [counterexampleGraphic_ground] using
          (Graph.cycleMatroid_ground completeFourGraph ▸ y.2 : y.1 ∈ E(completeFourGraph)), rfl⟩⟩
      left_inv := fun ⟨⟨j, e⟩, hx⟩ ↦ by
        have hj : j = i := (by simpa [M, R] using hx : _ ∧ j = i).2; subst hj; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨Matroid.Iso.ofForallIndep f fun J ↦ ?_⟩
  have hIR : ((↑) '' J : Set (Fin 3 × Sym2 (Fin 4))) ⊆ R := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hIE : ((↑) '' J : Set (Fin 3 × Sym2 (Fin 4))) ⊆ E(threeK4Graph) :=
    fun _ hx ↦ counterexampleGraphic_ground ▸ (hIR hx).1
  have hslice_eq :
      {e : Sym2 (Fin 4) | (i, e) ∈ ((↑) '' J : Set (Fin 3 × Sym2 (Fin 4)))} = (↑) '' (f '' J) := by
    ext e; simp only [f, Equiv.coe_fn_mk, mem_image, mem_ofPred_eq, Subtype.exists]
    refine ⟨fun ⟨⟨j, e'⟩, hmem, hj, heq⟩ ↦ ?_, fun ⟨_, _, ⟨⟨j, e'⟩, hmem, hj, hsub⟩, rfl⟩ ↦ ?_⟩
    · have hj' : j = i := (by simpa [M, R] using hmem : _ ∧ j = i).2
      have hee' : e' = e := congrArg Prod.snd heq
      exact ⟨e, (by rw [← hee']; simpa [M, R, counterexampleGraphic_ground] using hmem.1),
        ⟨(j, e'), hmem, hj, Subtype.ext hee'⟩, rfl⟩
    · have hj' : j = i := (by simpa [M, R] using hmem : _ ∧ j = i).2
      exact ⟨(j, e'), hmem, hj, Prod.ext hj' (congrArg Subtype.val hsub)⟩
  have hslice_ne : ∀ j : Fin 3, j ≠ i →
      {e : Sym2 (Fin 4) | (j, e) ∈ ((↑) '' J : Set (Fin 3 × Sym2 (Fin 4)))} = ∅ :=
    fun j hji ↦ eq_empty_of_forall_notMem fun _ he ↦ hji (hIR he).2
  rw [Matroid.restrict_indep_iff, and_iff_left hIR, counterexampleGraphic_indep_iff,
    and_iff_right hIE]
  exact ⟨fun h ↦ hslice_eq ▸ h i, fun h j ↦ by
    obtain rfl | hji := eq_or_ne j i
    · rwa [hslice_eq]
    · rw [hslice_ne j hji]; exact completeFourGraph.cycleMatroid.empty_indep⟩

/-- `counterexampleGraphic` is not strongly base-orderable (since copy `0` is isomorphic to
`M(K₄)`). -/
theorem not_isStronglyBaseOrderable_counterexampleGraphic :
    ¬ counterexampleGraphic.IsStronglyBaseOrderable := by
  intro h
  have h0 : (counterexampleGraphic ↾
      {e ∈ counterexampleGraphic.E | e.1 = 0}).IsStronglyBaseOrderable := h.restrict _
  rw [(counterexampleGraphic_copy_isIso 0).isStronglyBaseOrderable_iff] at h0
  exact Matroid.not_isStronglyBaseOrderable_cycleMatroid_completeFour h0

/-- The nine two-element partition blocks defining `counterexamplePartition`. -/
def counterexamplePartBlocks : Fin 9 → Set (Fin 3 × Sym2 (Fin 4))
  | 0 => {(0, s(0, 1)), (0, s(2, 3))} | 1 => {(1, s(0, 1)), (1, s(2, 3))}
  | 2 => {(2, s(0, 1)), (2, s(2, 3))} | 3 => {(0, s(0, 2)), (1, s(1, 2))}
  | 4 => {(1, s(0, 2)), (2, s(1, 2))} | 5 => {(2, s(0, 2)), (0, s(1, 2))}
  | 6 => {(0, s(0, 3)), (1, s(1, 3))} | 7 => {(1, s(0, 3)), (2, s(1, 3))}
  | 8 => {(2, s(0, 3)), (0, s(1, 3))}

lemma counterexamplePartBlocks_def (p : Fin 9) :
    counterexamplePartBlocks p = match p with
      | 0 => {(0, s(0, 1)), (0, s(2, 3))} | 1 => {(1, s(0, 1)), (1, s(2, 3))}
      | 2 => {(2, s(0, 1)), (2, s(2, 3))} | 3 => {(0, s(0, 2)), (1, s(1, 2))}
      | 4 => {(1, s(0, 2)), (2, s(1, 2))} | 5 => {(2, s(0, 2)), (0, s(1, 2))}
      | 6 => {(0, s(0, 3)), (1, s(1, 3))} | 7 => {(1, s(0, 3)), (2, s(1, 3))}
      | 8 => {(2, s(0, 3)), (0, s(1, 3))} := by fin_cases p <;> rfl

private def partBlockPair : Fin 9 → (Fin 3 × Sym2 (Fin 4)) × (Fin 3 × Sym2 (Fin 4))
  | 0 => ((0, s(0, 1)), (0, s(2, 3))) | 1 => ((1, s(0, 1)), (1, s(2, 3)))
  | 2 => ((2, s(0, 1)), (2, s(2, 3))) | 3 => ((0, s(0, 2)), (1, s(1, 2)))
  | 4 => ((1, s(0, 2)), (2, s(1, 2))) | 5 => ((2, s(0, 2)), (0, s(1, 2)))
  | 6 => ((0, s(0, 3)), (1, s(1, 3))) | 7 => ((1, s(0, 3)), (2, s(1, 3)))
  | 8 => ((2, s(0, 3)), (0, s(1, 3)))

private lemma counterexamplePartBlocks_eq_pair (p : Fin 9) :
    counterexamplePartBlocks p = {(partBlockPair p).1, (partBlockPair p).2} := by
  fin_cases p <;> rfl

private def edgeBlock (e : Fin 3 × Sym2 (Fin 4)) : Fin 9 :=
  if e.2 = s(0, 1) ∨ e.2 = s(2, 3) then match e.1 with | 0 => 0 | 1 => 1 | 2 => 2
  else if e.2 = s(0, 2) then match e.1 with | 0 => 3 | 1 => 4 | 2 => 5
  else if e.2 = s(1, 2) then match e.1 with | 0 => 5 | 1 => 3 | 2 => 4
  else if e.2 = s(0, 3) then match e.1 with | 0 => 6 | 1 => 7 | 2 => 8
  else match e.1 with | 0 => 8 | 1 => 6 | 2 => 7

private lemma edgeBlock_props :
    (∀ p : Fin 9, edgeBlock (partBlockPair p).1 = p ∧ edgeBlock (partBlockPair p).2 = p) ∧
    (∀ e : Fin 3 × Sym2 (Fin 4), ¬ e.2.IsDiag →
      e = (partBlockPair (edgeBlock e)).1 ∨ e = (partBlockPair (edgeBlock e)).2) ∧
    (∀ p : Fin 9, (partBlockPair p).1 ≠ (partBlockPair p).2 ∧
      ¬ (partBlockPair p).1.2.IsDiag ∧ ¬ (partBlockPair p).2.2.IsDiag) := by decide

/-- The nine partition blocks `counterexamplePartBlocks` are pairwise disjoint. -/
theorem counterexamplePartBlocks_pairwiseDisjoint :
    Pairwise (Disjoint on counterexamplePartBlocks) := by
  intro p q hpq; rw [Function.onFun, disjoint_left]; intro e hep heq
  rw [counterexamplePartBlocks_eq_pair p] at hep; rw [counterexamplePartBlocks_eq_pair q] at heq
  have hp := hep.elim (fun h ↦ h ▸ (edgeBlock_props.1 p).1) (fun h ↦ h ▸ (edgeBlock_props.1 p).2)
  have hq := heq.elim (fun h ↦ h ▸ (edgeBlock_props.1 q).1) (fun h ↦ h ▸ (edgeBlock_props.1 q).2)
  exact hpq (hp.symm.trans hq)

/-- The nine partition blocks `counterexamplePartBlocks` cover `E(threeK4Graph)`. -/
theorem counterexamplePartBlocks_cover :
    E(threeK4Graph) ⊆ ⋃ p, counterexamplePartBlocks p := fun e he ↦ by
  rw [threeK4Graph_edgeSet] at he; refine mem_iUnion.mpr ⟨edgeBlock e, ?_⟩
  rw [counterexamplePartBlocks_eq_pair]; exact edgeBlock_props.2.1 e he

/-- The unit-capacity partition matroid `M₂` on `E(threeK4Graph)` with partition blocks
`counterexamplePartBlocks`. -/
noncomputable def counterexamplePartition : Matroid (Fin 3 × Sym2 (Fin 4)) :=
  Matroid.partitionMatroid E(threeK4Graph) counterexamplePartBlocks (fun _ ↦ 1)
    counterexamplePartBlocks_pairwiseDisjoint

lemma counterexamplePartition_def :
    counterexamplePartition =
      Matroid.partitionMatroid E(threeK4Graph) counterexamplePartBlocks (fun _ ↦ 1)
        counterexamplePartBlocks_pairwiseDisjoint := rfl

/-- `counterexamplePartition` and `counterexampleGraphic` have the same ground set. -/
@[simp, grind =]
theorem counterexamplePartition_ground : counterexamplePartition.E = counterexampleGraphic.E := by
  rw [counterexamplePartition_def, Matroid.partitionMatroid_ground, counterexampleGraphic_ground]

theorem counterexamplePartition_indep_iff {I : Set (Fin 3 × Sym2 (Fin 4))} :
    counterexamplePartition.Indep I ↔
      I ⊆ E(threeK4Graph) ∧ ∀ p : Fin 9, (I ∩ counterexamplePartBlocks p).encard ≤ 1 := by
  rw [counterexamplePartition_def,
    Matroid.partitionMatroid_indep_iff_of_subset counterexamplePartBlocks_cover]; simp

/-- `counterexamplePartition` is a unit-capacity partition matroid. -/
theorem counterexamplePartition_isUnitPartitionMatroid :
    counterexamplePartition.IsUnitPartitionMatroid :=
  counterexamplePartition_def ▸ Matroid.isUnitPartitionMatroid_partitionMatroid_one
    E(threeK4Graph) counterexamplePartBlocks counterexamplePartBlocks_pairwiseDisjoint
    counterexamplePartBlocks_cover

/-- `counterexamplePartition` is a partition matroid. -/
theorem counterexamplePartition_isPartitionMatroid : counterexamplePartition.IsPartitionMatroid :=
  counterexamplePartition_isUnitPartitionMatroid.isPartitionMatroid

end CounterexampleConstruction

/-! ### 3. Chromatic Number, List Chromatic Number, and Main Separation Theorem -/

section ChromaticAndListChromatic

private def ceXFin : Finset (Fin 3 × Sym2 (Fin 4)) :=
  Finset.univ.filter fun e ↦ e.2 = s(0, 1) ∨ e.2 = s(0, 2) ∨ e.2 = s(1, 3)

private def ceYFin : Finset (Fin 3 × Sym2 (Fin 4)) :=
  Finset.univ.filter fun e ↦ e.2 = s(2, 3) ∨ e.2 = s(0, 3) ∨ e.2 = s(1, 2)

private lemma ceXY_props :
    (∀ e : Fin 3 × Sym2 (Fin 4), e ∈ ceXFin → ¬ e.2.IsDiag) ∧
    (∀ e : Fin 3 × Sym2 (Fin 4), e ∈ ceYFin → ¬ e.2.IsDiag) ∧
    (∀ e : Fin 3 × Sym2 (Fin 4), ¬ e.2.IsDiag → e ∈ ceXFin ∨ e ∈ ceYFin) ∧
    (∀ p : Fin 9, (ceXFin ∩ {(partBlockPair p).1, (partBlockPair p).2}).card ≤ 1 ∧
      (ceYFin ∩ {(partBlockPair p).1, (partBlockPair p).2}).card ≤ 1) := by decide

private lemma ceX_graphic_indep :
    counterexampleGraphic.Indep (ceXFin : Set (Fin 3 × Sym2 (Fin 4))) := by
  rw [counterexampleGraphic_indep_iff]; refine ⟨fun e he ↦ ceXY_props.1 e he, fun i ↦ ?_⟩
  rw [show {e : Sym2 (Fin 4) | (i, e) ∈ (ceXFin : Set (Fin 3 × Sym2 (Fin 4)))} =
      {s(2, 0), s(0, 1), s(1, 3)} from by
    ext e; simp only [ceXFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]; rw [Sym2.eq_swap (a := 2) (b := 0)]; tauto]
  exact (completeFour_isBase_path (by decide)).indep

private lemma ceY_graphic_indep :
    counterexampleGraphic.Indep (ceYFin : Set (Fin 3 × Sym2 (Fin 4))) := by
  rw [counterexampleGraphic_indep_iff]; refine ⟨fun e he ↦ ceXY_props.2.1 e he, fun i ↦ ?_⟩
  rw [show {e : Sym2 (Fin 4) | (i, e) ∈ (ceYFin : Set (Fin 3 × Sym2 (Fin 4)))} =
      {s(0, 3), s(3, 2), s(2, 1)} from by
    ext e; simp only [ceYFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    rw [Sym2.eq_swap (a := 3) (b := 2), Sym2.eq_swap (a := 2) (b := 1)]; tauto]
  exact (completeFour_isBase_path (by decide)).indep

private lemma ceFinset_partition_indep {F : Finset (Fin 3 × Sym2 (Fin 4))}
    (hFsub : (F : Set (Fin 3 × Sym2 (Fin 4))) ⊆ E(threeK4Graph))
    (hcard : ∀ p : Fin 9, (F ∩ {(partBlockPair p).1, (partBlockPair p).2}).card ≤ 1) :
    counterexamplePartition.Indep (F : Set (Fin 3 × Sym2 (Fin 4))) := by
  rw [counterexamplePartition_indep_iff]; refine ⟨hFsub, fun p ↦ ?_⟩
  rw [counterexamplePartBlocks_eq_pair p, show (F : Set (Fin 3 × Sym2 (Fin 4))) ∩
      {(partBlockPair p).1, (partBlockPair p).2} =
      ((F ∩ {(partBlockPair p).1, (partBlockPair p).2} : Finset (Fin 3 × Sym2 (Fin 4))) :
        Set (Fin 3 × Sym2 (Fin 4))) from by ext e; simp,
    encard_coe_eq_coe_finsetCard, ← Nat.cast_one, Nat.cast_le]
  exact hcard p

/-- `counterexampleGraphic` and `counterexamplePartition` are commonly `2`-colorable. -/
theorem counterexample_commonColorable_two :
    counterexampleGraphic.CommonColorable counterexamplePartition 2 := by
  rw [Matroid.commonColorable_iff]
  refine ⟨counterexamplePartition_ground.symm,
    fun j : Fin 2 ↦ match j with | 0 => ceXFin | 1 => ceYFin, fun j ↦ ?_, ?_⟩
  · fin_cases j <;> [exact ⟨ceX_graphic_indep, ceFinset_partition_indep (fun e he ↦
      ceXY_props.1 e he) fun p ↦ (ceXY_props.2.2.2 p).1⟩; exact ⟨ceY_graphic_indep,
      ceFinset_partition_indep (fun e he ↦ ceXY_props.2.1 e he) fun p ↦ (ceXY_props.2.2.2 p).2⟩]
  · ext e; rw [counterexampleGraphic_ground, threeK4Graph_edgeSet]
    simp only [mem_iUnion, Fin.exists_fin_two, Finset.mem_coe, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (ceXY_props.1 e) (ceXY_props.2.1 e), ceXY_props.2.2.1 e⟩

private lemma counterexampleGraphic_not_colorable_one : ¬ counterexampleGraphic.Colorable 1 := by
  intro h1
  rw [Matroid.colorable_one_iff, counterexampleGraphic_ground,
    counterexampleGraphic_indep_iff] at h1
  have h0 := h1.2 0
  rw [show {e : Sym2 (Fin 4) | (0, e) ∈ E(threeK4Graph)} = E(completeFourGraph) from by
    ext e; simp [threeK4Graph_edgeSet, completeFourGraph_edgeSet]] at h0
  exact completeFour_not_indep_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide) (by rintro e (rfl | rfl | rfl) <;> simp) h0

/-- `counterexampleGraphic` and `counterexamplePartition` are not commonly `1`-colorable. -/
theorem counterexample_not_commonColorable_one :
    ¬ counterexampleGraphic.CommonColorable counterexamplePartition 1 :=
  fun h ↦ counterexampleGraphic_not_colorable_one h.colorable_left

private lemma chromaticNumber_eq_two_of {α : Type*} {M : Matroid α}
    (h2 : M.Colorable 2) (hnot1 : ¬ M.Colorable 1) : M.chromaticNumber = 2 := by
  refine le_antisymm h2.chromaticNumber_le ((M.le_chromaticNumber_iff (k := 2)).mpr fun n hn ↦ ?_)
  by_contra! hlt; exact hnot1 (hn.mono (Nat.lt_succ_iff.mp (by exact_mod_cast hlt)))

/-- The chromatic number of `counterexampleGraphic` is `2`. -/
theorem counterexampleGraphic_chromaticNumber_eq_two : counterexampleGraphic.chromaticNumber = 2 :=
  chromaticNumber_eq_two_of counterexample_commonColorable_two.colorable_left
    counterexampleGraphic_not_colorable_one

/-- The chromatic number of `counterexamplePartition` is `2`. -/
theorem counterexamplePartition_chromaticNumber_eq_two :
    counterexamplePartition.chromaticNumber = 2 := by
  refine chromaticNumber_eq_two_of counterexample_commonColorable_two.colorable_right fun h1 ↦ ?_
  rw [Matroid.colorable_one_iff, counterexamplePartition_ground, counterexampleGraphic_ground,
    counterexamplePartition_indep_iff] at h1
  have hcap := h1.2 0
  have hinter : E(threeK4Graph) ∩ counterexamplePartBlocks 0 = {(0, s(0, 1)), (0, s(2, 3))} := by
    rw [counterexamplePartBlocks_def]; exact inter_eq_right.mpr (by rintro e (rfl | rfl) <;> simp)
  rw [hinter, encard_pair (by decide)] at hcap; exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) hcap

/-- The common chromatic number of `counterexampleGraphic` and `counterexamplePartition` is `2`.
-/
theorem counterexample_commonChromaticNumber_eq_two :
    counterexampleGraphic.commonChromaticNumber counterexamplePartition = 2 := by
  refine le_antisymm counterexample_commonColorable_two.commonChromaticNumber_le ?_
  rw [Matroid.commonChromaticNumber_def, le_iInf_iff]; intro n; rw [le_iInf_iff]; intro hn
  by_contra! hlt
  exact counterexample_not_commonColorable_one
    (hn.mono (Nat.lt_succ_iff.mp (by exact_mod_cast hlt)))

/-- The `2`-uniform list assignment assigning `{1, 2}` to copy `0`, `{2, 3}` to copy `1`, and
`{1, 3}` to copy `2`. -/
def counterexampleList (e : Fin 3 × Sym2 (Fin 4)) : Finset ℕ :=
  match e.1 with | 0 => {1, 2} | 1 => {2, 3} | 2 => {1, 3}

lemma counterexampleList_def (e : Fin 3 × Sym2 (Fin 4)) :
    counterexampleList e = match e.1 with | 0 => {1, 2} | 1 => {2, 3} | 2 => {1, 3} := rfl

@[simp]
lemma counterexampleList_card (e : Fin 3 × Sym2 (Fin 4)) : (counterexampleList e).card = 2 := by
  have h : ∀ i : Fin 3,
      (match i with | 0 => ({1, 2} : Finset ℕ) | 1 => {2, 3} | 2 => {1, 3}).card = 2 := by decide
  simpa only [counterexampleList_def] using h e.1

private lemma coloring_partBlockPair_ne {c : Fin 3 × Sym2 (Fin 4) → ℕ}
    (hc : counterexamplePartition.IsColoring c) (p : Fin 9) :
    c (partBlockPair p).1 ≠ c (partBlockPair p).2 := by
  intro heq; have hind := hc (c (partBlockPair p).1)
  rw [counterexamplePartition_indep_iff] at hind; obtain ⟨hne, hd1, hd2⟩ := edgeBlock_props.2.2 p
  have hsub : {(partBlockPair p).1, (partBlockPair p).2} ⊆
      {e ∈ counterexamplePartition.E | c e = c (partBlockPair p).1} ∩
        counterexamplePartBlocks p := by
    intro e he; rw [counterexamplePartition_ground, counterexampleGraphic_ground,
      counterexamplePartBlocks_eq_pair p]
    rcases he with rfl | rfl
    · exact ⟨⟨hd1, rfl⟩, mem_insert _ _⟩
    · exact ⟨⟨hd2, heq.symm⟩, mem_insert_of_mem _ (mem_singleton _)⟩
  have hle : (2 : ℕ∞) ≤ 1 := by
    calc (2 : ℕ∞) = ({(partBlockPair p).1, (partBlockPair p).2} :
          Set (Fin 3 × Sym2 (Fin 4))).encard := (encard_pair hne).symm
      _ ≤ ({e ∈ counterexamplePartition.E | c e = c (partBlockPair p).1} ∩
            counterexamplePartBlocks p).encard := encard_le_encard hsub
      _ ≤ 1 := by simpa using hind.2 p
  exact (by decide : ¬ ((2 : ℕ∞) ≤ 1)) hle

private lemma copy_b_c_monochromatic_ne {c : Fin 3 × Sym2 (Fin 4) → ℕ}
    (hc₁ : counterexampleGraphic.IsColoring c) (hc₂ : counterexamplePartition.IsColoring c)
    (i : Fin 3) {x y : ℕ} (hxy : x ≠ y)
    (hc_mem : ∀ e ∈ E(completeFourGraph), c (i, e) = x ∨ c (i, e) = y) :
    (c (i, s(0, 2)) = x ∨ c (i, s(0, 2)) = y) ∧ (c (i, s(0, 3)) = x ∨ c (i, s(0, 3)) = y) ∧
    c (i, s(0, 2)) = c (i, s(1, 3)) ∧ c (i, s(0, 3)) = c (i, s(1, 2)) ∧
    c (i, s(0, 2)) ≠ c (i, s(0, 3)) := by
  let S : Set (Sym2 (Fin 4)) := {e ∈ E(completeFourGraph) | c (i, e) = x}
  let T : Set (Sym2 (Fin 4)) := {e ∈ E(completeFourGraph) | c (i, e) = y}
  have hSE : S ⊆ E(completeFourGraph) := fun _ h ↦ h.1
  have hT : T = E(completeFourGraph) \ S := by
    ext e; simp only [S, T, mem_ofPred_eq, mem_sdiff, not_and]
    exact ⟨fun ⟨he, hey⟩ ↦ ⟨he, fun _ hex ↦ hxy (hex.symm.trans hey)⟩,
      fun ⟨he, hnx⟩ ↦ ⟨he, (hc_mem e he).resolve_left (hnx he)⟩⟩
  have hslice_ind : ∀ z : ℕ, completeFourGraph.cycleMatroid.Indep
      {e ∈ E(completeFourGraph) | c (i, e) = z} := fun z ↦ by
    have hcz := hc₁ z; rw [counterexampleGraphic_indep_iff] at hcz
    refine (hcz.2 i).subset fun e ⟨heE, hez⟩ ↦ ⟨?_, hez⟩
    simpa [counterexampleGraphic_ground, threeK4Graph_edgeSet] using heE
  have hS_ind : completeFourGraph.cycleMatroid.Indep S := hslice_ind x
  have hT_ind : completeFourGraph.cycleMatroid.Indep T := hslice_ind y
  have hS_le := completeFour_indep_ncard_le_three hS_ind
  have hT_le := completeFour_indep_ncard_le_three hT_ind
  have hS3 : S.ncard = 3 := by
    have hadd := ncard_union_eq (by rw [hT]; exact disjoint_sdiff_self_right)
      (Set.toFinite S) (Set.toFinite T)
    rw [show S ∪ T = E(completeFourGraph) from hT ▸ union_sdiff_cancel hSE,
      completeFourGraph_edgeSet_ncard] at hadd; omega
  have hT3 := completeFour_sdiff_ncard_three hSE hT hS3
  obtain ⟨p₀, -, huniq⟩ := (k4_complementary_isBase_iff hSE hT hS3).mp
    ⟨completeFour_isBase_of_indep_ncard_three hS_ind hS3,
     completeFour_isBase_of_indep_ncard_three hT_ind hT3⟩
  have ha_ne : c (i, s(0, 1)) ≠ c (i, s(2, 3)) := by
    fin_cases i <;> [exact coloring_partBlockPair_ne hc₂ 0; exact coloring_partBlockPair_ne hc₂ 1;
      exact coloring_partBlockPair_ne hc₂ 2]
  have h0_split : IsSplitPair (k4OppositePair 0) S T := by
    rw [isSplitPair_iff]; have hm1 : s(0, 1) ∈ E(completeFourGraph) := by simp
    have hm2 : s(2, 3) ∈ E(completeFourGraph) := by simp
    rcases hc_mem s(0, 1) hm1 with h01 | h01 <;> rcases hc_mem s(2, 3) hm2 with h23 | h23 <;>
      first | exact absurd (h01.trans h23.symm) ha_ne
            | exact ⟨⟨s(0, 1), ⟨hm1, h01⟩, by simp [k4OppositePair_def]⟩,
                ⟨s(2, 3), ⟨hm2, h23⟩, by simp [k4OppositePair_def]⟩⟩
            | exact ⟨⟨s(2, 3), ⟨hm2, h23⟩, by simp [k4OppositePair_def]⟩,
                ⟨s(0, 1), ⟨hm1, h01⟩, by simp [k4OppositePair_def]⟩⟩
  have hp₀0 : p₀ = 0 := (huniq 0 h0_split).symm
  have hns : ∀ q : Fin 3, q ≠ 0 → ¬ IsSplitPair (k4OppositePair q) S T :=
    fun q hq0 h ↦ hq0 (hp₀0 ▸ huniq q h)
  have hmono : ∀ q : Fin 3, q ≠ 0 → ∀ u v, u ∈ k4OppositePair q → v ∈ k4OppositePair q →
      c (i, u) = c (i, v) := fun q hq0 u v hu hv ↦
    (completeFour_pair_subset_of_not_isSplitPair hT (hns q hq0)).elim
      (fun hqS ↦ (hqS hu).2.trans (hqS hv).2.symm) (fun hqT ↦ (hqT hu).2.trans (hqT hv).2.symm)
  have hb_eq := hmono 1 (by decide) s(0, 2) s(1, 3) (by simp [k4OppositePair_def])
    (by simp [k4OppositePair_def])
  have hc_eq := hmono 2 (by decide) s(0, 3) s(1, 2) (by simp [k4OppositePair_def])
    (by simp [k4OppositePair_def])
  have hbc_ne : c (i, s(0, 2)) ≠ c (i, s(0, 3)) := by
    intro heq
    have hcard_contra : ∀ {X : Set (Sym2 (Fin 4))}, X.ncard = 3 →
        k4OppositePair 1 ⊆ X → k4OppositePair 2 ⊆ X → False := fun hX3 h1X h2X ↦ by
      have hunion := ncard_le_ncard (union_subset h1X h2X) (Set.toFinite _)
      rw [ncard_union_eq (k4OppositePair_pairwiseDisjoint (by decide : (1 : Fin 3) ≠ 2))
        (Set.toFinite _) (Set.toFinite _), k4OppositePair_ncard, k4OppositePair_ncard, hX3]
        at hunion; omega
    rcases completeFour_pair_subset_of_not_isSplitPair hT (hns 1 (by decide)) with h1S | h1T <;>
      rcases completeFour_pair_subset_of_not_isSplitPair hT (hns 2 (by decide)) with h2S | h2T <;>
      first | exact hcard_contra hS3 h1S h2S | exact hcard_contra hT3 h1T h2T
            | exact hxy ((h1S (by simp [k4OppositePair_def])).2.symm.trans
                (heq.trans (h2T (by simp [k4OppositePair_def])).2))
            | exact hxy ((h2S (by simp [k4OppositePair_def])).2.symm.trans
                (heq.symm.trans (h1T (by simp [k4OppositePair_def])).2))
  exact ⟨hc_mem s(0, 2) (by simp), hc_mem s(0, 3) (by simp), hb_eq, hc_eq, hbc_ne⟩

/-- The pair `(counterexampleGraphic, counterexamplePartition)` is not commonly
`counterexampleList`-list colorable. -/
theorem counterexample_not_isCommonListColorable :
    ¬ counterexampleGraphic.IsCommonListColorable counterexamplePartition counterexampleList := by
  intro h; rw [Matroid.isCommonListColorable_iff] at h; obtain ⟨-, c, hL⟩ := h
  rw [Matroid.isCommonListColoring_iff, Matroid.isCommonColoring_iff] at hL
  obtain ⟨hcL, hc₁, hc₂⟩ := hL
  have hcopy : ∀ (i : Fin 3) (e : Sym2 (Fin 4)), e ∈ E(completeFourGraph) →
      c (i, e) ∈ counterexampleList (i, e) := fun i e he ↦
    hcL (i, e) (by simpa [counterexampleGraphic_ground, completeFourGraph_edgeSet] using he)
  have h0 := copy_b_c_monochromatic_ne hc₁ hc₂ 0 (by decide : (1 : ℕ) ≠ 2)
    fun e he ↦ by simpa [counterexampleList_def] using hcopy 0 e he
  have h1 := copy_b_c_monochromatic_ne hc₁ hc₂ 1 (by decide : (2 : ℕ) ≠ 3)
    fun e he ↦ by simpa [counterexampleList_def] using hcopy 1 e he
  have h2 := copy_b_c_monochromatic_ne hc₁ hc₂ 2 (by decide : (1 : ℕ) ≠ 3)
    fun e he ↦ by simpa [counterexampleList_def] using hcopy 2 e he
  have h3 := coloring_partBlockPair_ne hc₂ 3; have h4 := coloring_partBlockPair_ne hc₂ 4
  have h5 := coloring_partBlockPair_ne hc₂ 5; have h6 := coloring_partBlockPair_ne hc₂ 6
  have h7 := coloring_partBlockPair_ne hc₂ 7; have h8 := coloring_partBlockPair_ne hc₂ 8
  dsimp only [partBlockPair] at h3 h4 h5 h6 h7 h8; omega

/-- The pair `(counterexampleGraphic, counterexamplePartition)` is not commonly `2`-choosable. -/
theorem counterexample_not_isCommonChoosable_two :
    ¬ counterexampleGraphic.IsCommonChoosable counterexamplePartition 2 := fun h ↦
  counterexample_not_isCommonListColorable
    ((Matroid.isCommonChoosable_iff.mp h).2 counterexampleList fun e _ ↦ counterexampleList_card e)

/-- The pair `(counterexampleGraphic, counterexamplePartition)` is commonly `3`-choosable, by
the graphic partition-matroid reduction theorem and Galvin's theorem. -/
theorem counterexample_isCommonChoosable_three :
    counterexampleGraphic.IsCommonChoosable counterexamplePartition 3 := by
  have hfin : counterexampleGraphic.Finite := counterexampleGraphic_finite
  have h := Matroid.IsGraphic.isCommonChoosable_of_isPartitionMatroid
    counterexampleGraphic_isGraphic counterexamplePartition_isPartitionMatroid
    counterexamplePartition_ground.symm counterexample_commonColorable_two.colorable_left
    counterexample_commonColorable_two.colorable_right
  have hmax : max (2 * 2 - 1) 2 = 3 := by decide
  rwa [hmax] at h

/-- The common list chromatic number of `counterexampleGraphic` and `counterexamplePartition` is
`3`. -/
theorem counterexample_commonListChromaticNumber_eq_three :
    counterexampleGraphic.commonListChromaticNumber counterexamplePartition = 3 := by
  refine le_antisymm counterexample_isCommonChoosable_three.commonListChromaticNumber_le ?_
  rw [Matroid.commonListChromaticNumber_def, le_iInf_iff]; intro n; rw [le_iInf_iff]; intro hn
  by_contra! hlt
  exact counterexample_not_isCommonChoosable_two
    (hn.mono (Nat.lt_succ_iff.mp (by exact_mod_cast hlt)))

/-- **Separation of Common Chromatic and List Chromatic Numbers**: there exist a finite graphic
matroid `M₁` and a partition matroid `M₂` on the same ground set with common chromatic number `2`
and common list chromatic number `3`. -/
theorem exists_graphic_partition_commonChromaticNumber_two_commonListChromaticNumber_three :
    ∃ (α : Type) (M₁ M₂ : Matroid α),
      M₁.Finite ∧ M₁.E = M₂.E ∧ M₁.IsGraphic ∧ M₂.IsPartitionMatroid ∧
        M₁.commonChromaticNumber M₂ = 2 ∧ M₁.commonListChromaticNumber M₂ = 3 :=
  ⟨Fin 3 × Sym2 (Fin 4), counterexampleGraphic, counterexamplePartition,
    counterexampleGraphic_finite, counterexamplePartition_ground.symm,
    counterexampleGraphic_isGraphic, counterexamplePartition_isPartitionMatroid,
    counterexample_commonChromaticNumber_eq_two, counterexample_commonListChromaticNumber_eq_three⟩

end ChromaticAndListChromatic

end Papers.arxiv_2610_07318
