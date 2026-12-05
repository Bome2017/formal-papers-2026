module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Wu, Stefan Grünewald, "On the maximum
   size of 2-weakly compatible split systems", arXiv:2608.23275,
   https://arxiv.org/abs/2608.23275. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SetFamily.SplitSystem

import Mathlib.Data.Fintype.Card

/-!
# Preliminaries: $x$-Pairs and Digraph Representation of Split Systems

This module formalizes Section 2 and the digraph representation of
Section 3 of Wu and Grünewald (`arXiv:2608.23275v1`):

* `Papers.arxiv_2608_23275.splitVertexSet`: the vertex set `A_r(S) = {a_r(s) : s ∈ S}` of
  root-avoiding parts for a chosen root `r ∈ X`.
* `Papers.arxiv_2608_23275.splitDigraph`: the directed graph `G_r(S)` on `A_r(S)` with an arc
  `(A₁, A₂)` iff `A₂ = A₁ ∪ {x}` for some `x ∈ X \ (A₁ ∪ {r})`.
* `Papers.arxiv_2608_23275.arcCount_splitDigraph_eq_sum_xPairs`: bijection between directed arcs
  of `G_r(S)` and the disjoint union of `x`-pairs over `x ∈ X \ {r}`.
* `card_sub_card_splitRestrict_erase`: Proposition 1, `#S - #(S|_{X - x}) = #∂_x S` for `#X ≥ 2`.
* `Papers.arxiv_2608_23275.not_four_vertices_of_mem_iff`: six-element forbidden-configuration
  refutation lemma on `A_r(S)` for $2$-weakly compatible split systems.

## Source correspondence

`2-wc_0726.tex`:

* Section 2, Proposition 1:
  `card_sub_card_splitRestrict_erase`, `card_splitSystem_eq_card_splitRestrict_add_card_xPairs`.
* Section 3, `A_r(S)` and `G_r(S)`: `splitVertexSet`, `splitDigraph`, `totalDegree`,
  `arcCount_splitDigraph_eq_sum_xPairs`.

## Formalization Notes

* Proposition 1: in the source, `#S - #(S|_{X - x}) = #∂_x S` is stated
  without requiring `#X ≥ 2`. When `#X = 1` (e.g. `X = {x}` and `S = {∅ | {x}}`), both `#S` and
  `#(S|_∅)` equal `1` so `#S - #(S|_∅) = 0`, whereas `∅ | ∅ ∈ ∂_x S` so `#∂_x S = 1`. Adding
  `(X.erase x).Nonempty` (`#X ≥ 2`) makes the identity hold universally.
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section SplitDigraphDefs

variable {α : Type*} [DecidableEq α]

/-- The set `A_r(S) := {a_r(s) : s ∈ S}` of root-avoiding parts of splits in `S`. -/
def splitVertexSet {X : Finset α} (r : α) (S : SplitSystem X) : Finset (Finset α) :=
  S.image (·.avoiding r)

/-- Definitional unfolding of `splitVertexSet`. -/
lemma splitVertexSet_def {X : Finset α} (r : α) (S : SplitSystem X) :
    splitVertexSet r S = S.image (·.avoiding r) := by rfl

@[simp]
theorem mem_splitVertexSet {X : Finset α} {r : α} {S : SplitSystem X} {A : Finset α} :
    A ∈ splitVertexSet r S ↔ ∃ s ∈ S, s.avoiding r = A := by
  simp [splitVertexSet_def]

/-- Every vertex in `splitVertexSet r S` avoids the root `r` when `r ∈ X`. -/
theorem notMem_of_mem_splitVertexSet {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} {A : Finset α} (hA : A ∈ splitVertexSet r S) : r ∉ A := by
  rcases mem_splitVertexSet.mp hA with ⟨s, _, rfl⟩
  exact Split.notMem_avoiding hr

/-- Every vertex in `splitVertexSet r S` is a subset of `X.erase r` when `r ∈ X`. -/
theorem subset_erase_of_mem_splitVertexSet {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} {A : Finset α} (hA : A ∈ splitVertexSet r S) : A ⊆ X.erase r := by
  rcases mem_splitVertexSet.mp hA with ⟨s, _, rfl⟩
  exact Split.avoiding_subset_erase hr

/-- Every vertex in `splitVertexSet r S` is a subset of `X` when `r ∈ X`. -/
theorem subset_of_mem_splitVertexSet {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} {A : Finset α} (hA : A ∈ splitVertexSet r S) : A ⊆ X :=
  (subset_erase_of_mem_splitVertexSet hr hA).trans (erase_subset r X)

/-- Reconstructing `A | (X \ A)` from a vertex `A ∈ splitVertexSet r S` yields a split in `S`. -/
theorem ofSubset_mem_of_mem_splitVertexSet {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} {A : Finset α} (hA : A ∈ splitVertexSet r S) :
    Split.ofSubset X A (subset_of_mem_splitVertexSet hr hA) ∈ S := by
  rcases mem_splitVertexSet.mp hA with ⟨s, hs, rfl⟩
  simpa only [Split.ofSubset_avoiding hr] using hs

/-- A subset `A ⊆ X.erase r` belongs to `splitVertexSet r S` iff `A | (X \ A) ∈ S`. -/
theorem mem_splitVertexSet_iff_ofSubset {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} {A : Finset α} (hA : A ⊆ X.erase r) :
    A ∈ splitVertexSet r S ↔ Split.ofSubset X A (hA.trans (erase_subset r X)) ∈ S := by
  constructor
  · intro hmem
    have h := ofSubset_mem_of_mem_splitVertexSet hr hmem
    convert h
  · intro hs
    exact mem_splitVertexSet.mpr ⟨_, hs, Split.avoiding_ofSubset_of_notMem _ hr
      (fun hrA ↦ (mem_erase.mp (hA hrA)).1 rfl)⟩

/-- When `r ∈ X`, `splitVertexSet r S` has the same cardinality as `S`. -/
@[simp]
theorem card_splitVertexSet {X : Finset α} {r : α} (hr : r ∈ X) (S : SplitSystem X) :
    #(splitVertexSet r S) = #S := by
  rw [splitVertexSet_def]
  exact card_image_of_injOn (fun s₁ _ s₂ _ h ↦ Split.avoiding_injective hr h)

/-- The directed graph `G_r(S)` representing a split system `S` on `X` with root `r`: vertices
are `A_r(S)`, and `(u, v)` is a directed edge iff `v = insert x u` for some `x ∈ X.erase r` with
`x ∉ u`. -/
def splitDigraph {X : Finset α} (r : α) (S : SplitSystem X) : Digraph ↥(splitVertexSet r S) where
  Adj u v := ∃ x ∈ X.erase r, x ∉ u.1 ∧ v.1 = insert x u.1

/-- Adjacency characterization of `splitDigraph`. -/
theorem splitDigraph_adj {X : Finset α} (r : α) (S : SplitSystem X)
    (u v : ↥(splitVertexSet r S)) :
    (splitDigraph r S).Adj u v ↔ ∃ x ∈ X.erase r, x ∉ u.1 ∧ v.1 = insert x u.1 := by rfl

/-- Decidable adjacency for `splitDigraph r S`. -/
instance instDecidableRelSplitDigraphAdj {X : Finset α} (r : α) (S : SplitSystem X) :
    DecidableRel (splitDigraph r S).Adj :=
  fun u v ↦ decidable_of_iff (∃ x ∈ X.erase r, x ∉ u.1 ∧ v.1 = insert x u.1)
    (splitDigraph_adj r S u v).symm

/-- `splitDigraph r S` is loopless. -/
theorem splitDigraph_isLoopless {X : Finset α} (r : α) (S : SplitSystem X) :
    (splitDigraph r S).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  rintro u ⟨x, _, hxu, heq⟩
  exact hxu (heq ▸ mem_insert_self x u.1)

/-- In-neighbour characterization of `splitDigraph r S`: `(u, v)` is an arc iff `u = v.erase a` for
some `a ∈ v`. -/
theorem splitDigraph_adj_iff_erase {X : Finset α} {r : α} (hr : r ∈ X) (S : SplitSystem X)
    (u v : ↥(splitVertexSet r S)) :
    (splitDigraph r S).Adj u v ↔ ∃ a ∈ v.1, u.1 = v.1.erase a := by
  rw [splitDigraph_adj]
  constructor
  · rintro ⟨x, _, hxu, heq⟩
    refine ⟨x, heq ▸ mem_insert_self x u.1, ?_⟩
    rw [heq, erase_insert hxu]
  · rintro ⟨a, hav, heq⟩
    have haX : a ∈ X.erase r := subset_erase_of_mem_splitVertexSet hr v.2 hav
    refine ⟨a, haX, ?_, ?_⟩
    · rw [heq]; exact notMem_erase a v.1
    · rw [heq, insert_erase hav]

/-- Out-degree of `u` in `splitDigraph r S` counts elements `x ∈ X.erase r \ u` with
`insert x u ∈ splitVertexSet r S`. -/
theorem outDegree_splitDigraph_eq_card_filter {X : Finset α} {r : α}
    (S : SplitSystem X) (u : ↥(splitVertexSet r S)) :
    (splitDigraph r S).outDegree u =
      #((X.erase r \ u.1).filter fun x ↦ insert x u.1 ∈ splitVertexSet r S) := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  refine card_bij (fun v hv ↦ (mem_filter.mp hv).2.choose)
    (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun x hx ↦ ?_)
  · have hadj : (splitDigraph r S).Adj u v := (mem_filter.mp hv).2
    rcases hadj.choose_spec with ⟨hxX, hxu, hv_eq⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxX, hxu⟩, hv_eq ▸ v.2⟩
  · have h1 := (mem_filter.mp hv₁).2.choose_spec.2.2
    have h2 := (mem_filter.mp hv₂).2.choose_spec.2.2
    exact Subtype.ext (by rw [h1, h2, heq])
  · rcases mem_filter.mp hx with ⟨hxs, hins⟩
    rcases mem_sdiff.mp hxs with ⟨hxX, hxu⟩
    let v : ↥(splitVertexSet r S) := ⟨insert x u.1, hins⟩
    have hadj : (splitDigraph r S).Adj u v := ⟨x, hxX, hxu, rfl⟩
    refine ⟨v, mem_filter.mpr ⟨mem_univ v, hadj⟩, ?_⟩
    have hspec := hadj.choose_spec
    have heq_ins : insert hadj.choose u.1 = insert x u.1 := hspec.2.2.symm
    by_contra hne
    have hmem : hadj.choose ∈ insert x u.1 := heq_ins ▸ mem_insert_self _ _
    rcases mem_insert.mp hmem with h | h
    · exact hne h
    · exact hspec.2.1 h

/-- In-degree of `v` in `splitDigraph r S` counts elements `a ∈ v` with
`v.erase a ∈ splitVertexSet r S`. -/
theorem inDegree_splitDigraph_eq_card_filter {X : Finset α} {r : α} (hr : r ∈ X)
    (S : SplitSystem X) (v : ↥(splitVertexSet r S)) :
    (splitDigraph r S).inDegree v =
      #(v.1.filter fun a ↦ v.1.erase a ∈ splitVertexSet r S) := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  refine card_bij
    (fun u hu ↦ ((splitDigraph_adj_iff_erase hr S u v).mp (mem_filter.mp hu).2).choose)
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun a ha ↦ ?_)
  · have hex := (splitDigraph_adj_iff_erase hr S u v).mp (mem_filter.mp hu).2
    rcases hex.choose_spec with ⟨hav, hu_eq⟩
    exact mem_filter.mpr ⟨hav, hu_eq ▸ u.2⟩
  · have h1 := ((splitDigraph_adj_iff_erase hr S u₁ v).mp (mem_filter.mp hu₁).2).choose_spec.2
    have h2 := ((splitDigraph_adj_iff_erase hr S u₂ v).mp (mem_filter.mp hu₂).2).choose_spec.2
    exact Subtype.ext (by rw [h1, h2, heq])
  · rcases mem_filter.mp ha with ⟨hav, herase⟩
    let u : ↥(splitVertexSet r S) := ⟨v.1.erase a, herase⟩
    have hadj : (splitDigraph r S).Adj u v :=
      (splitDigraph_adj_iff_erase hr S u v).mpr ⟨a, hav, rfl⟩
    refine ⟨u, mem_filter.mpr ⟨mem_univ u, hadj⟩, ?_⟩
    have hex := (splitDigraph_adj_iff_erase hr S u v).mp hadj
    have hspec := hex.choose_spec
    have heq_er : v.1.erase hex.choose = v.1.erase a := hspec.2.symm
    by_contra hne
    have hmem : a ∈ v.1.erase a :=
      heq_er ▸ (mem_erase.mpr ⟨fun h ↦ hne h.symm, hav⟩ : a ∈ v.1.erase hex.choose)
    exact (mem_erase.mp hmem).1 rfl

/-- Elementary upper bound `d^+(A) ≤ #X - 1 - #A`. -/
theorem outDegree_splitDigraph_le_card_sdiff {X : Finset α} {r : α} (hr : r ∈ X)
    (S : SplitSystem X) (u : ↥(splitVertexSet r S)) :
    (splitDigraph r S).outDegree u ≤ #X - 1 - #u.1 := by
  rw [outDegree_splitDigraph_eq_card_filter S u]
  have h1 : #((X.erase r \ u.1).filter fun x ↦ insert x u.1 ∈ splitVertexSet r S) ≤
      #(X.erase r \ u.1) := card_filter_le _ _
  have hsub : u.1 ⊆ X.erase r := subset_erase_of_mem_splitVertexSet hr u.2
  have h2 : #(X.erase r \ u.1) = #(X.erase r) - #u.1 := card_sdiff_of_subset hsub
  rw [card_erase_of_mem hr] at h2
  omega

/-- Elementary upper bound `d^-(A) ≤ #A`. -/
theorem inDegree_splitDigraph_le_card {X : Finset α} {r : α} (hr : r ∈ X)
    (S : SplitSystem X) (v : ↥(splitVertexSet r S)) :
    (splitDigraph r S).inDegree v ≤ #v.1 := by
  rw [inDegree_splitDigraph_eq_card_filter hr S v]
  exact card_filter_le _ _

/-- Total degree `d(v) = d^+(v) + d^-(v)` in a finite digraph. -/
noncomputable def totalDegree {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  D.outDegree v + D.inDegree v

/-- Definitional unfolding of `totalDegree`. -/
lemma totalDegree_def {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    totalDegree D v = D.outDegree v + D.inDegree v := by rfl

/-- Handshaking identity for total degrees: `∑ v, d(v) = 2 * |E|`. -/
theorem sum_totalDegree_eq_two_mul_arcCount {V : Type*} [Fintype V] (D : Digraph V) :
    ∑ v, totalDegree D v = 2 * D.arcCount := by
  simp_rw [totalDegree_def, Finset.sum_add_distrib, D.sum_outDegree_eq_arcCount,
    D.sum_inDegree_eq_arcCount]
  omega

private lemma subset_erase_of_notMem_of_subset_erase {X : Finset α} {r x : α} {A : Finset α}
    (hA : A ⊆ X.erase r) (hx : x ∉ A) : A ⊆ X.erase x := by
  intro y hy
  exact mem_erase.mpr ⟨fun hyx ↦ hx (hyx ▸ hy), (mem_erase.mp (hA hy)).2⟩

/-- The total number of directed arcs of `G_r(S)` equals `∑ x ∈ X.erase r, #(S.xPairs x)`. -/
theorem arcCount_splitDigraph_eq_sum_xPairs {X : Finset α} {r : α} (hr : r ∈ X)
    (S : SplitSystem X) :
    (splitDigraph r S).arcCount = ∑ x ∈ X.erase r, #(S.xPairs x) := by
  classical
  rw [Digraph.arcCount_eq_card_filter, ← card_sigma]
  refine card_bij
    (fun p hp ↦
      let h := (mem_filter.mp hp).2
      ⟨h.choose, Split.ofSubset (X.erase h.choose) p.1.1
        (subset_erase_of_notMem_of_subset_erase
          (subset_erase_of_mem_splitVertexSet hr p.1.2) h.choose_spec.2.1)⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
  · dsimp only
    have hadj : (splitDigraph r S).Adj p.1 p.2 := (mem_filter.mp hp).2
    rcases hadj.choose_spec with ⟨hxEr, hxu, hv_eq⟩
    have hxX : hadj.choose ∈ X := (mem_erase.mp hxEr).2
    rw [mem_sigma]
    refine ⟨hxEr, ?_⟩
    rw [SplitSystem.mem_xPairs_iff hxX]
    have hu_split : Split.ofSubset X p.1.1 (subset_of_mem_splitVertexSet hr p.1.2) ∈ S :=
      ofSubset_mem_of_mem_splitVertexSet hr p.1.2
    have hv_split : Split.ofSubset X p.2.1 (subset_of_mem_splitVertexSet hr p.2.2) ∈ S :=
      ofSubset_mem_of_mem_splitVertexSet hr p.2.2
    refine ⟨?_, hu_split⟩
    convert hv_split using 1
    apply Split.ext
    rw [Split.parts_ofSubset, Split.parts_ofSubset]
    exact congrArg (fun B ↦ s(B, X \ B)) hv_eq.symm
  · dsimp only at heq
    have hx_eq : ((mem_filter.mp hp₁).2).choose = ((mem_filter.mp hp₂).2).choose :=
      congrArg Sigma.fst heq
    have hadj₁ : (splitDigraph r S).Adj p₁.1 p₁.2 := (mem_filter.mp hp₁).2
    have hadj₂ : (splitDigraph r S).Adj p₂.1 p₂.2 := (mem_filter.mp hp₂).2
    let x := hadj₁.choose
    have hxEr : x ∈ X.erase r := hadj₁.choose_spec.1
    have hr_mem : r ∈ X.erase x := mem_erase.mpr ⟨(mem_erase.mp hxEr).1.symm, hr⟩
    have hr_notMem₁ : r ∉ p₁.1.1 := notMem_of_mem_splitVertexSet hr p₁.1.2
    have hr_notMem₂ : r ∉ p₂.1.1 := notMem_of_mem_splitVertexSet hr p₂.1.2
    have hx_not₂ : x ∉ p₂.1.1 := by
      change hadj₁.choose ∉ p₂.1.1
      rw [hx_eq]
      exact hadj₂.choose_spec.2.1
    have hs_eq : Split.ofSubset (X.erase x) p₁.1.1
        (subset_erase_of_notMem_of_subset_erase
          (subset_erase_of_mem_splitVertexSet hr p₁.1.2) hadj₁.choose_spec.2.1) =
        Split.ofSubset (X.erase x) p₂.1.1
          (subset_erase_of_notMem_of_subset_erase
            (subset_erase_of_mem_splitVertexSet hr p₂.1.2) hx_not₂) := by
      have hheq : HEq
          (Split.ofSubset (X.erase hadj₁.choose) p₁.1.1
            (subset_erase_of_notMem_of_subset_erase
              (subset_erase_of_mem_splitVertexSet hr p₁.1.2) hadj₁.choose_spec.2.1))
          (Split.ofSubset (X.erase hadj₂.choose) p₂.1.1
            (subset_erase_of_notMem_of_subset_erase
              (subset_erase_of_mem_splitVertexSet hr p₂.1.2) hadj₂.choose_spec.2.1)) :=
        (Sigma.mk.inj_iff.mp heq).2
      have h1 : ∀ (y : α) (hy : x = y) (hsub₁ : p₁.1.1 ⊆ X.erase x)
          (hsub₂ : p₂.1.1 ⊆ X.erase y)
          (hh : HEq (Split.ofSubset (X.erase x) p₁.1.1 hsub₁)
            (Split.ofSubset (X.erase y) p₂.1.1 hsub₂)),
          Split.ofSubset (X.erase x) p₁.1.1 hsub₁ =
            Split.ofSubset (X.erase x) p₂.1.1 (hy ▸ hsub₂) := by
        rintro y rfl hsub₁ hsub₂ hh
        exact eq_of_heq hh
      exact h1 hadj₂.choose hx_eq _ _ hheq
    have hu1_eq : p₁.1.1 = p₂.1.1 := by
      have := congrArg (fun s ↦ s.avoiding r) hs_eq
      rwa [Split.avoiding_ofSubset_of_notMem _ hr_mem hr_notMem₁,
        Split.avoiding_ofSubset_of_notMem _ hr_mem hr_notMem₂] at this
    have hu_eq : p₁.1 = p₂.1 := Subtype.ext hu1_eq
    have hv1_eq : p₁.2.1 = p₂.2.1 := by
      have h1 := hadj₁.choose_spec.2.2
      have h2 := hadj₂.choose_spec.2.2
      rw [h1, h2]
      exact congrArg₂ insert hx_eq hu1_eq
    exact Prod.ext hu_eq (Subtype.ext hv1_eq)
  · rcases mem_sigma.mp hq with ⟨hxEr, hq_pair⟩
    rcases mem_erase.mp hxEr with ⟨hxr, hxX⟩
    have hr_mem : r ∈ X.erase q.1 := mem_erase.mpr ⟨hxr.symm, hr⟩
    let A := q.2.avoiding r
    have hA_er : A ⊆ (X.erase q.1).erase r := Split.avoiding_subset_erase hr_mem
    have hA_q : A ⊆ X.erase q.1 := Split.avoiding_subset hr_mem
    have hA_r : A ⊆ X.erase r := by
      intro y hy
      have hy1 := mem_erase.mp (hA_er hy)
      exact mem_erase.mpr ⟨hy1.1, (mem_erase.mp hy1.2).2⟩
    have hq_eq : q.2 = Split.ofSubset (X.erase q.1) A hA_q :=
      (Split.ofSubset_avoiding hr_mem).symm
    have hq_pair' : Split.ofSubset (X.erase q.1) A hA_q ∈ S.xPairs q.1 := hq_eq ▸ hq_pair
    rcases (SplitSystem.mem_xPairs_iff hxX hA_q).mp hq_pair' with ⟨hIns, hNo⟩
    have hu_mem : A ∈ splitVertexSet r S := (mem_splitVertexSet_iff_ofSubset hr hA_r).mpr hNo
    have hIns_r : insert q.1 A ⊆ X.erase r := insert_subset hxEr hA_r
    have hv_mem : insert q.1 A ∈ splitVertexSet r S := by
      rw [mem_splitVertexSet_iff_ofSubset hr hIns_r]
      convert hIns
    let u : ↥(splitVertexSet r S) := ⟨A, hu_mem⟩
    let v : ↥(splitVertexSet r S) := ⟨insert q.1 A, hv_mem⟩
    have hqA : q.1 ∉ A := fun h ↦ (mem_erase.mp (hA_q h)).1 rfl
    have hadj : (splitDigraph r S).Adj u v := ⟨q.1, hxEr, hqA, rfl⟩
    refine ⟨(u, v), mem_filter.mpr ⟨mem_univ _, hadj⟩, ?_⟩
    have hx_eq : hadj.choose = q.1 := by
      have heq_ins : insert hadj.choose A = insert q.1 A := hadj.choose_spec.2.2.symm
      by_contra hne
      have hmem : hadj.choose ∈ insert q.1 A := heq_ins ▸ mem_insert_self _ _
      rcases mem_insert.mp hmem with h | h
      · exact hne h
      · exact hadj.choose_spec.2.1 h
    apply Sigma.ext hx_eq
    dsimp only
    have h1 : ∀ (y : α) (hy : y = q.1) (hsub : A ⊆ X.erase y),
        HEq (Split.ofSubset (X.erase y) A hsub) q.2 := by
      rintro y rfl hsub
      exact heq_of_eq hq_eq.symm
    exact h1 hadj.choose hx_eq _

/-- **Proposition 1**: for a split system `S` on `X` with `#X ≥ 2`
(equivalently `(X.erase x).Nonempty`) and `x ∈ X`,
`#S - #(S|_{X - x}) = #∂_x S`. -/
theorem card_sub_card_splitRestrict_erase {X : Finset α} (S : SplitSystem X) {x : α}
    (hx : x ∈ X) (hne : (X.erase x).Nonempty) :
    #S - #(S.restrict (erase_subset x X)) = #(S.xPairs x) := by
  classical
  have hpart : S = (S.restrict (erase_subset x X)).biUnion
      (fun s' ↦ S.filter (fun s ↦ s.restrict (erase_subset x X) = s')) := by
    ext s
    simp only [mem_biUnion, SplitSystem.mem_restrict, mem_filter]
    constructor
    · intro hs
      exact ⟨s.restrict (erase_subset x X), ⟨s, hs, rfl⟩, hs, rfl⟩
    · rintro ⟨_, _, hs, _⟩
      exact hs
  have hdisj : ((S.restrict (erase_subset x X)) : Set (Split (X.erase x))).PairwiseDisjoint
      (fun s' ↦ S.filter (fun s ↦ s.restrict (erase_subset x X) = s')) := by
    intro s₁ _ s₂ _ hne12
    simp only [Function.onFun, Finset.disjoint_left]
    intro s hs1 hs2
    exact hne12 ((mem_filter.mp hs1).2.symm.trans (mem_filter.mp hs2).2)
  have hcard : #S = ∑ s' ∈ S.restrict (erase_subset x X),
      #(S.filter (fun s ↦ s.restrict (erase_subset x X) = s')) := by
    conv_lhs => rw [hpart]
    exact card_biUnion hdisj
  have hfiber : ∀ s' ∈ S.restrict (erase_subset x X),
      #(S.filter (fun s ↦ s.restrict (erase_subset x X) = s')) =
        1 + if s' ∈ S.xPairs x then 1 else 0 := by
    intro s' hs'
    rcases s'.isSplit with ⟨A, hA, hsA⟩
    have hs'_eq : s' = Split.ofSubset (X.erase x) A hA :=
      Split.ext (hsA.trans (Split.parts_ofSubset (X.erase x) A hA).symm)
    subst hs'_eq
    let s₁ := Split.ofSubset X (insert x A) (insert_subset hx (hA.trans (erase_subset x X)))
    let s₂ := Split.ofSubset X A (hA.trans (erase_subset x X))
    have hne12 : s₁ ≠ s₂ := Split.ofSubset_insert_ne_ofSubset hx hne hA
    have hsub : S.filter (fun s ↦ s.restrict (erase_subset x X) =
        Split.ofSubset (X.erase x) A hA) ⊆ {s₁, s₂} := by
      intro s hs
      rw [mem_filter] at hs
      rw [Split.restrict_erase_eq_iff hx s hA] at hs
      simp only [mem_insert, mem_singleton]
      exact hs.2
    have hnonempty : (S.filter (fun s ↦ s.restrict (erase_subset x X) =
        Split.ofSubset (X.erase x) A hA)).Nonempty := by
      rcases SplitSystem.mem_restrict.mp hs' with ⟨s, hs, hres⟩
      exact ⟨s, mem_filter.mpr ⟨hs, hres⟩⟩
    simp only [SplitSystem.mem_xPairs_iff hx hA]
    split_ifs with hboth
    · have heq : S.filter (fun s ↦ s.restrict (erase_subset x X) =
          Split.ofSubset (X.erase x) A hA) = {s₁, s₂} := by
        apply Subset.antisymm hsub
        intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rw [mem_filter]
        rcases hs with rfl | rfl
        · exact ⟨hboth.1, (Split.restrict_erase_eq_iff hx s₁ hA).mpr (Or.inl rfl)⟩
        · exact ⟨hboth.2, (Split.restrict_erase_eq_iff hx s₂ hA).mpr (Or.inr rfl)⟩
      rw [heq, card_pair hne12]
    · have hle1 : #(S.filter (fun s ↦ s.restrict (erase_subset x X) =
          Split.ofSubset (X.erase x) A hA)) ≤ 1 := by
        rw [card_le_one]
        intro u hu v hv
        have hu' := mem_insert.mp (hsub hu)
        have hv' := mem_insert.mp (hsub hv)
        rcases hu' with rfl | hu' <;> rcases hv' with rfl | hv'
        · rfl
        · rw [mem_singleton.mp hv'] at hv
          exact absurd ⟨(mem_filter.mp hu).1, (mem_filter.mp hv).1⟩ hboth
        · rw [mem_singleton.mp hu'] at hu
          exact absurd ⟨(mem_filter.mp hv).1, (mem_filter.mp hu).1⟩ hboth
        · rw [mem_singleton.mp hu', mem_singleton.mp hv']
      have hge1 : 1 ≤ #(S.filter (fun s ↦ s.restrict (erase_subset x X) =
          Split.ofSubset (X.erase x) A hA)) := card_pos.mpr hnonempty
      omega
  rw [hcard, sum_congr rfl hfiber, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    sum_boole, Nat.cast_id]
  have hinter : (S.restrict (erase_subset x X)).filter (fun s' ↦ s' ∈ S.xPairs x) =
      S.xPairs x := by
    ext s'
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h ↦ SplitSystem.xPairs_subset_restrict S x h
  rw [hinter]
  omega

/-- Equivalent additive form of Proposition 1. -/
theorem card_splitSystem_eq_card_splitRestrict_add_card_xPairs {X : Finset α}
    (S : SplitSystem X) {x : α} (hx : x ∈ X) (hne : (X.erase x).Nonempty) :
    #S = #(S.restrict (erase_subset x X)) + #(S.xPairs x) := by
  have h := card_sub_card_splitRestrict_erase S hx hne
  have hle : #(S.restrict (erase_subset x X)) ≤ #S :=
    SplitSystem.card_restrict_le S (erase_subset x X)
  omega

private lemma mem_restrict_six_of_mem_splitVertexSet {X Y Z : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} {A : Finset α} (hA : A ∈ splitVertexSet r S)
    (hY : Y ⊆ X) (hZ : Z ⊆ Y)
    (hmatch : (∀ w ∈ Y, w ∈ A ↔ w ∈ Z) ∨ (∀ w ∈ Y, w ∈ A ↔ w ∉ Z)) :
    Split.ofSubset Y Z hZ ∈ S.restrict hY := by
  have hs : Split.ofSubset X A (subset_of_mem_splitVertexSet hr hA) ∈ S :=
    ofSubset_mem_of_mem_splitVertexSet hr hA
  rw [SplitSystem.mem_restrict]
  refine ⟨Split.ofSubset X A (subset_of_mem_splitVertexSet hr hA), hs, ?_⟩
  rw [Split.restrict_ofSubset]
  rcases hmatch with hpos | hneg
  · congr 1
    ext w
    simp only [mem_inter]
    exact ⟨fun ⟨hwA, hwY⟩ ↦ (hpos w hwY).mp hwA, fun hwZ ↦ ⟨(hpos w (hZ hwZ)).mpr hwZ, hZ hwZ⟩⟩
  · rw [← Split.ofSubset_sdiff Y Z hZ]
    congr 1
    ext w
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨hwA, hwY⟩ ↦ ⟨hwY, fun hwZ ↦ (hneg w hwY).mp hwA hwZ⟩,
      fun ⟨hwY, hnwZ⟩ ↦ ⟨(hneg w hwY).mpr hnwZ, hwY⟩⟩

/-- Refutation lemma for $2$-weak compatibility on `splitVertexSet r S`: if `S` is $2$-weakly
compatible and `u, v, z₁, z₂, z₃, z₄ ∈ X` are pairwise distinct, then no four vertices
`A₁, A₂, A₃, A₄ ∈ splitVertexSet r S` can each match `{u, v, zₖ}` or its complement on
`Y = {u, v, z₁, z₂, z₃, z₄}`. -/
theorem not_four_vertices_of_mem_iff {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A₁ A₂ A₃ A₄ : Finset α}
    (hA₁ : A₁ ∈ splitVertexSet r S) (hA₂ : A₂ ∈ splitVertexSet r S)
    (hA₃ : A₃ ∈ splitVertexSet r S) (hA₄ : A₄ ∈ splitVertexSet r S)
    {u v z₁ z₂ z₃ z₄ : α}
    (hu : u ∈ X) (hv : v ∈ X)
    (hz₁ : z₁ ∈ X) (hz₂ : z₂ ∈ X) (hz₃ : z₃ ∈ X) (hz₄ : z₄ ∈ X)
    (hnd : [u, v, z₁, z₂, z₃, z₄].Nodup)
    (hm₁ : (∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
        w ∈ A₁ ↔ w ∈ ({u, v, z₁} : Finset α)) ∨
      (∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
        w ∈ A₁ ↔ w ∉ ({u, v, z₁} : Finset α)))
    (hm₂ : (∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
        w ∈ A₂ ↔ w ∈ ({u, v, z₂} : Finset α)) ∨
      (∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
        w ∈ A₂ ↔ w ∉ ({u, v, z₂} : Finset α)))
    (hm₃ : (∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
        w ∈ A₃ ↔ w ∈ ({u, v, z₃} : Finset α)) ∨
      (∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
        w ∈ A₃ ↔ w ∉ ({u, v, z₃} : Finset α)))
    (hm₄ : (∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
        w ∈ A₄ ↔ w ∈ ({u, v, z₄} : Finset α)) ∨
      (∀ w ∈ ({u, v, z₁, z₂, z₃, z₄} : Finset α),
        w ∈ A₄ ↔ w ∉ ({u, v, z₄} : Finset α))) :
    False := by
  rw [SplitSystem.isTwoWeaklyCompatible_iff_not_exists_six] at hS
  apply hS
  let Y : Finset α := {u, v, z₁, z₂, z₃, z₄}
  have hY : Y ⊆ X := by
    intro w hw
    simp only [Y, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨u, v, z₁, z₂, z₃, z₄, hu, hv, hz₁, hz₂, hz₃, hz₄, hnd, ?_, ?_, ?_, ?_⟩
  · exact mem_restrict_six_of_mem_splitVertexSet hr hA₁ hY (by simp [Y]) hm₁
  · exact mem_restrict_six_of_mem_splitVertexSet hr hA₂ hY (by simp [Y]) hm₂
  · exact mem_restrict_six_of_mem_splitVertexSet hr hA₃ hY (by simp [Y]) hm₃
  · exact mem_restrict_six_of_mem_splitVertexSet hr hA₄ hY (by simp [Y]) hm₄

end SplitDigraphDefs

end

end Papers.arxiv_2608_23275
