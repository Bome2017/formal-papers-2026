/-
Formalization of "P-stable degree sequence regions for bipartite and directed graphs"
by Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Source: https://arxiv.org/abs/2610.35777
Copyright (c) 2026 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Modifications: adapted and formalized in Lean 4 (AI-generated formalization).
This formalization is provided without warranties of any kind, and no endorsement
by the original authors or copyright holders is implied.
-/

module

public import Papers.arxiv_2610_35777.Regions

import PaperLib.Combinatorics.Digraph.Eulerian

/-!
# Alternating Trails, Paths, Symmetric-Difference Reduction, and Bipartite Blocking

This module formalizes the alternating-trail and blocking-configuration machinery from Section 4
of `paper2-arXiv.tex`:

1. **Chords and non-edges**: `chords`, `IsNonEdge`.
2. **Edge-abundant alternating trails and paths**: `altTrailLength`, `IsEdgeAbundantAltTrail`,
   `IsEdgeAbundantAltPath`, `IsWitnessTrail`, `IsWitnessPath`, and trail-to-path reduction
   (`exists_isEdgeAbundantAltPath_of_trail`, `exists_isWitnessPath_of_trail`).
3. **Symmetric-difference alternating trails and `pr:find_trail`**: `exists_altTrail_of_perturbSeq`
   (constructed via an auxiliary symmetric-difference digraph and
   `Digraph.exists_open_isEulerianTrail_iff`), plus `exists_altTrail_and_path_of_realizations`.
4. **Bipartite blocking configurations and non-realizability**: `BipartiteBlockingConfig`,
   `HasBipartiteBlocking`, and `not_isFFreeGraphic_of_hasBipartiteBlocking`.

## Main declarations

In `namespace Papers.«arxiv-2610.35777»`:

- `chords`, `IsNonEdge`
- `altTrailLength`, `IsEdgeAbundantAltTrail`, `IsEdgeAbundantAltPath`, `IsWitnessTrail`,
  `IsWitnessPath`, `IsEdgeAbundantAltPath.isEdgeAbundantAltTrail`,
  `exists_isEdgeAbundantAltPath_of_trail`, `exists_isWitnessPath_of_trail`
- `exists_altTrail_of_perturbSeq`, `exists_altTrail_and_path_of_realizations`
- `BipartiteBlockingConfig`, `HasBipartiteBlocking`,
  `not_isFFreeGraphic_of_hasBipartiteBlocking`

## Source correspondence

- `paper2-arXiv.tex`, Section 4 (`\label{sec:forbid}`):
  - Chords and non-edges: `chords`, `IsNonEdge`.
  - `\label{df:spec-trails}`: `altTrailLength`, `IsEdgeAbundantAltTrail`, `IsEdgeAbundantAltPath`,
    `IsWitnessTrail`, `IsWitnessPath`.
  - Trail-to-path reduction: `exists_isEdgeAbundantAltPath_of_trail`,
    `exists_isWitnessPath_of_trail`.
  - `\label{pr:find_trail}`: `exists_altTrail_of_perturbSeq`,
    `exists_altTrail_and_path_of_realizations`.
  - `\label{def:bip-blocking}`: `BipartiteBlockingConfig`, `HasBipartiteBlocking`.
  - `\label{lem:bip-blocking-nonrealizable}`: `not_isFFreeGraphic_of_hasBipartiteBlocking`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_35777

open SimpleGraph

/-! ### 1. Chords and Non-Edges -/

section ChordsAndNonEdges
variable {U W : Type*}

/-- The set of *chords* `(U × W) \ F` of pairs permitted to occur as edges in an `F`-free
bipartite graph. -/
def chords (F : Set (U × W)) : Set (U × W) := {p | p ∉ F}

/-- Definitional unfolding of `chords`. -/
lemma chords_def (F : Set (U × W)) : chords F = {p | p ∉ F} := rfl

@[simp, grind =] theorem mem_chords_iff {F : Set (U × W)} {p : U × W} :
    p ∈ chords F ↔ p ∉ F := Iff.rfl

@[simp] theorem chords_empty : chords (∅ : Set (U × W)) = Set.univ := by
  ext; simp [chords_def]

/-- A pair `(u, w) : U × W` is a *non-edge* of `(G, F)` if it is a chord (`(u, w) ∉ F`) that is
not an edge of `G`. -/
def IsNonEdge (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (u : U) (w : W) : Prop :=
  (u, w) ∉ F ∧ ¬ G.Adj (.inl u) (.inr w)

/-- Definitional unfolding of `IsNonEdge`. -/
lemma isNonEdge_def (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (u : U) (w : W) :
    IsNonEdge G F u w ↔ (u, w) ∉ F ∧ ¬ G.Adj (.inl u) (.inr w) := Iff.rfl

@[simp, grind =] theorem isNonEdge_iff (G : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u : U) (w : W) :
    IsNonEdge G F u w ↔ (u, w) ∉ F ∧ ¬ G.Adj (.inl u) (.inr w) := Iff.rfl

/-- Every chord in `chords F` is either an edge of `G` or a non-edge of `(G, F)`, and never both.
-/
theorem adj_xor_isNonEdge_of_mem_chords {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u : U} {w : W} (hc : (u, w) ∈ chords F) :
    Xor (G.Adj (.inl u) (.inr w)) (IsNonEdge G F u w) := by
  by_cases hadj : G.Adj (.inl u) (.inr w)
  · exact .inl ⟨hadj, fun h ↦ h.2 hadj⟩
  · exact .inr ⟨⟨(mem_chords_iff).mp hc, hadj⟩, hadj⟩

/-- A non-edge of `(G, F)` is a chord in `chords F`. -/
theorem IsNonEdge.mem_chords {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u : U} {w : W}
    (h : IsNonEdge G F u w) : (u, w) ∈ chords F := h.1

/-- A non-edge of `(G, F)` does not belong to `F`. -/
theorem IsNonEdge.not_mem {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u : U} {w : W}
    (h : IsNonEdge G F u w) : (u, w) ∉ F := h.1

/-- A non-edge of `(G, F)` is not an edge of `G`. -/
theorem IsNonEdge.not_adj {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u : U} {w : W}
    (h : IsNonEdge G F u w) : ¬ G.Adj (.inl u) (.inr w) := h.2

/-- If `H` is `F`-free bipartite and `(u, w)` is an edge of `H` not adjacent in `G`, then `(u, w)`
is a non-edge of `(G, F)`. -/
theorem isNonEdge_of_isFFreeBipartite_adj {G H : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    (hH : IsFFreeBipartite H F) {u : U} {w : W}
    (hH_adj : H.Adj (.inl u) (.inr w)) (hG_nadj : ¬ G.Adj (.inl u) (.inr w)) :
    IsNonEdge G F u w :=
  ⟨fun hF ↦ hH.not_adj_of_mem hF hH_adj, hG_nadj⟩

end ChordsAndNonEdges

/-! ### 2. Alternating Trails, Alternating Paths, and Trail-to-Path Reduction -/

section AlternatingTrails
variable {U W : Type*}

/-- The edge/non-edge step length of an alternating walk encoded by `pairs : List (U × W)`:
`pairs` lists the `s + 1` edge steps `(uᵢ, wᵢ)`, separated by `s` non-edge steps `(uᵢ₊₁, wᵢ)`, for
a total of `2 * pairs.length - 1` steps. -/
def altTrailLength (pairs : List (U × W)) : ℕ := 2 * pairs.length - 1

/-- Definitional unfolding of `altTrailLength`. -/
lemma altTrailLength_def (pairs : List (U × W)) :
    altTrailLength pairs = 2 * pairs.length - 1 := rfl

@[simp] theorem altTrailLength_nil : altTrailLength ([] : List (U × W)) = 0 := rfl

@[simp] theorem altTrailLength_singleton (p : U × W) : altTrailLength [p] = 1 := rfl

@[simp] theorem altTrailLength_cons (p : U × W) (ps : List (U × W)) :
    altTrailLength (p :: ps) = 2 * ps.length + 1 := by
  simp [altTrailLength_def]; omega

/-- Shorter `pairs` lists give smaller or equal `altTrailLength`. -/
theorem altTrailLength_le_of_length_le {ps qs : List (U × W)} (h : ps.length ≤ qs.length) :
    altTrailLength ps ≤ altTrailLength qs := by
  simp only [altTrailLength_def]; omega

/-- Predicate encoding that `pairs : List (U × W)` is an *edge-abundant alternating trail* in
`(G, F)` from `u_p` to `w_q`:
`pairs` is nonempty, starts at `u_p`, ends at `w_q`, consists of edges of `G`, has non-edges of
`(G, F)` at consecutive reverse steps `(b.1, a.2)`, and repeats neither edge pairs nor non-edge
pairs. -/
def IsEdgeAbundantAltTrail (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (u_p : U) (w_q : W)
    (pairs : List (U × W)) : Prop :=
  pairs ≠ [] ∧
    pairs.head?.map Prod.fst = some u_p ∧
    pairs.getLast?.map Prod.snd = some w_q ∧
    (∀ p ∈ pairs, G.Adj (.inl p.1) (.inr p.2)) ∧
    pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) ∧
    pairs.Nodup ∧
    (pairs.zipWith (fun a b ↦ (b.1, a.2)) pairs.tail).Nodup

/-- Definitional unfolding of `IsEdgeAbundantAltTrail`. -/
lemma isEdgeAbundantAltTrail_def (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (u_p : U) (w_q : W)
    (pairs : List (U × W)) :
    IsEdgeAbundantAltTrail G F u_p w_q pairs ↔
      pairs ≠ [] ∧
        pairs.head?.map Prod.fst = some u_p ∧
        pairs.getLast?.map Prod.snd = some w_q ∧
        (∀ p ∈ pairs, G.Adj (.inl p.1) (.inr p.2)) ∧
        pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) ∧
        pairs.Nodup ∧
        (pairs.zipWith (fun a b ↦ (b.1, a.2)) pairs.tail).Nodup := Iff.rfl

@[grind =] theorem isEdgeAbundantAltTrail_iff (G : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) (pairs : List (U × W)) :
    IsEdgeAbundantAltTrail G F u_p w_q pairs ↔
      pairs ≠ [] ∧
        pairs.head?.map Prod.fst = some u_p ∧
        pairs.getLast?.map Prod.snd = some w_q ∧
        (∀ p ∈ pairs, G.Adj (.inl p.1) (.inr p.2)) ∧
        pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) ∧
        pairs.Nodup ∧
        (pairs.zipWith (fun a b ↦ (b.1, a.2)) pairs.tail).Nodup := Iff.rfl

@[simp] theorem not_isEdgeAbundantAltTrail_nil (G : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) : ¬ IsEdgeAbundantAltTrail G F u_p w_q [] := fun h ↦ h.1 rfl

@[simp] theorem isEdgeAbundantAltTrail_singleton_iff (G : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) (p : U × W) :
    IsEdgeAbundantAltTrail G F u_p w_q [p] ↔
      p.1 = u_p ∧ p.2 = w_q ∧ G.Adj (.inl p.1) (.inr p.2) := by
  simp only [isEdgeAbundantAltTrail_iff, ne_eq, List.cons_ne_self, not_false_eq_true,
    List.head?_cons, Option.map_some, Option.some.injEq, List.getLast?_singleton,
    List.mem_singleton, forall_eq, List.isChain_singleton, List.nodup_singleton, List.tail_cons,
    List.zipWith_nil_right, List.nodup_nil, true_and, and_true]

/-- Predicate encoding that `pairs : List (U × W)` is an *edge-abundant alternating path* in
`(G, F)` from `u_p` to `w_q`: an edge-abundant alternating walk whose visited `U`-vertices and
`W`-vertices are each pairwise distinct. -/
def IsEdgeAbundantAltPath (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (u_p : U) (w_q : W)
    (pairs : List (U × W)) : Prop :=
  pairs ≠ [] ∧
    pairs.head?.map Prod.fst = some u_p ∧
    pairs.getLast?.map Prod.snd = some w_q ∧
    (∀ p ∈ pairs, G.Adj (.inl p.1) (.inr p.2)) ∧
    pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) ∧
    (pairs.map Prod.fst).Nodup ∧
    (pairs.map Prod.snd).Nodup

/-- Definitional unfolding of `IsEdgeAbundantAltPath`. -/
lemma isEdgeAbundantAltPath_def (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (u_p : U) (w_q : W)
    (pairs : List (U × W)) :
    IsEdgeAbundantAltPath G F u_p w_q pairs ↔
      pairs ≠ [] ∧
        pairs.head?.map Prod.fst = some u_p ∧
        pairs.getLast?.map Prod.snd = some w_q ∧
        (∀ p ∈ pairs, G.Adj (.inl p.1) (.inr p.2)) ∧
        pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) ∧
        (pairs.map Prod.fst).Nodup ∧
        (pairs.map Prod.snd).Nodup := Iff.rfl

@[grind =] theorem isEdgeAbundantAltPath_iff (G : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) (pairs : List (U × W)) :
    IsEdgeAbundantAltPath G F u_p w_q pairs ↔
      pairs ≠ [] ∧
        pairs.head?.map Prod.fst = some u_p ∧
        pairs.getLast?.map Prod.snd = some w_q ∧
        (∀ p ∈ pairs, G.Adj (.inl p.1) (.inr p.2)) ∧
        pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) ∧
        (pairs.map Prod.fst).Nodup ∧
        (pairs.map Prod.snd).Nodup := Iff.rfl

@[simp] theorem not_isEdgeAbundantAltPath_nil (G : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) : ¬ IsEdgeAbundantAltPath G F u_p w_q [] := fun h ↦ h.1 rfl

@[simp] theorem isEdgeAbundantAltPath_singleton_iff (G : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) (p : U × W) :
    IsEdgeAbundantAltPath G F u_p w_q [p] ↔
      p.1 = u_p ∧ p.2 = w_q ∧ G.Adj (.inl p.1) (.inr p.2) := by
  simp only [isEdgeAbundantAltPath_iff, ne_eq, List.cons_ne_self, not_false_eq_true,
    List.head?_cons, Option.map_some, Option.some.injEq, List.getLast?_singleton,
    List.mem_singleton, forall_eq, List.isChain_singleton, List.map_cons, List.map_nil,
    List.nodup_singleton, true_and, and_true]

private lemma map_fst_zipWith_tail {α β : Type*} (l : List (α × β)) :
    (l.zipWith (fun a b ↦ (b.1, a.2)) l.tail).map Prod.fst = l.tail.map Prod.fst := by
  cases l with
  | nil => simp
  | cons a t =>
    induction t generalizing a with
    | nil => simp
    | cons b t ih =>
      simp only [List.tail_cons, List.zipWith_cons_cons, List.map_cons]
      exact congrArg (b.1 :: ·) (ih b)

/-- Every edge-abundant alternating path is an edge-abundant alternating trail. -/
theorem IsEdgeAbundantAltPath.isEdgeAbundantAltTrail {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    IsEdgeAbundantAltTrail G F u_p w_q pairs := by
  rcases h with ⟨hne, hhead, hlast, hadj, hchain, hfst, _⟩
  refine ⟨hne, hhead, hlast, hadj, hchain, List.Nodup.of_map Prod.fst hfst, ?_⟩
  have htail : (pairs.tail.map Prod.fst).Nodup := by
    cases pairs with
    | nil => simp
    | cons p ps =>
      rw [List.map_cons, List.nodup_cons] at hfst
      exact hfst.2
  exact List.Nodup.of_map Prod.fst ((map_fst_zipWith_tail pairs).symm ▸ htail)

/-- A `k`-*witness trail* in `(G, F)` from `u_p` to `w_q` is an edge-abundant alternating trail of
length at most `k`. -/
def IsWitnessTrail (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (k : ℕ) (u_p : U) (w_q : W)
    (pairs : List (U × W)) : Prop :=
  IsEdgeAbundantAltTrail G F u_p w_q pairs ∧ altTrailLength pairs ≤ k

/-- A `k`-*witness path* in `(G, F)` from `u_p` to `w_q` is an edge-abundant alternating path of
length at most `k`. -/
def IsWitnessPath (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (k : ℕ) (u_p : U) (w_q : W)
    (pairs : List (U × W)) : Prop :=
  IsEdgeAbundantAltPath G F u_p w_q pairs ∧ altTrailLength pairs ≤ k

/-- Definitional unfolding of `IsWitnessTrail`. -/
lemma isWitnessTrail_def (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (k : ℕ) (u_p : U) (w_q : W)
    (pairs : List (U × W)) :
    IsWitnessTrail G F k u_p w_q pairs ↔
      IsEdgeAbundantAltTrail G F u_p w_q pairs ∧ altTrailLength pairs ≤ k := Iff.rfl

@[simp, grind =] theorem isWitnessTrail_iff (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (k : ℕ)
    (u_p : U) (w_q : W) (pairs : List (U × W)) :
    IsWitnessTrail G F k u_p w_q pairs ↔
      IsEdgeAbundantAltTrail G F u_p w_q pairs ∧ altTrailLength pairs ≤ k := Iff.rfl

/-- Definitional unfolding of `IsWitnessPath`. -/
lemma isWitnessPath_def (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (k : ℕ) (u_p : U) (w_q : W)
    (pairs : List (U × W)) :
    IsWitnessPath G F k u_p w_q pairs ↔
      IsEdgeAbundantAltPath G F u_p w_q pairs ∧ altTrailLength pairs ≤ k := Iff.rfl

@[simp, grind =] theorem isWitnessPath_iff (G : SimpleGraph (U ⊕ W)) (F : Set (U × W)) (k : ℕ)
    (u_p : U) (w_q : W) (pairs : List (U × W)) :
    IsWitnessPath G F k u_p w_q pairs ↔
      IsEdgeAbundantAltPath G F u_p w_q pairs ∧ altTrailLength pairs ≤ k := Iff.rfl

/-- Every `k`-witness path is a `k`-witness trail. -/
theorem IsWitnessPath.isWitnessTrail {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {k : ℕ}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsWitnessPath G F k u_p w_q pairs) :
    IsWitnessTrail G F k u_p w_q pairs :=
  ⟨h.1.isEdgeAbundantAltTrail, h.2⟩

theorem IsEdgeAbundantAltTrail.ne_nil {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltTrail G F u_p w_q pairs) :
    pairs ≠ [] := h.1

theorem IsEdgeAbundantAltTrail.head_fst {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltTrail G F u_p w_q pairs) :
    (pairs.head h.ne_nil).1 = u_p := by
  have hh := h.2.1
  rw [List.head?_eq_some_head h.ne_nil, Option.map_some, Option.some.injEq] at hh
  exact hh

theorem IsEdgeAbundantAltTrail.getLast_snd {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltTrail G F u_p w_q pairs) :
    (pairs.getLast h.ne_nil).2 = w_q := by
  have hl := h.2.2.1
  rw [List.getLast?_eq_some_getLast h.ne_nil, Option.map_some, Option.some.injEq] at hl
  exact hl

theorem IsEdgeAbundantAltTrail.adj_of_mem {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltTrail G F u_p w_q pairs)
    {p : U × W} (hp : p ∈ pairs) : G.Adj (.inl p.1) (.inr p.2) := h.2.2.2.1 p hp

theorem IsEdgeAbundantAltTrail.isChain {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltTrail G F u_p w_q pairs) :
    pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) := h.2.2.2.2.1

theorem IsEdgeAbundantAltTrail.nodup {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltTrail G F u_p w_q pairs) :
    pairs.Nodup := h.2.2.2.2.2.1

theorem IsEdgeAbundantAltTrail.nodup_nonEdges {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltTrail G F u_p w_q pairs) :
    (pairs.zipWith (fun a b ↦ (b.1, a.2)) pairs.tail).Nodup := h.2.2.2.2.2.2

theorem IsEdgeAbundantAltTrail.length_pos {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltTrail G F u_p w_q pairs) :
    0 < altTrailLength pairs := by
  have hlen : 0 < pairs.length := List.length_pos_of_ne_nil h.ne_nil
  simp only [altTrailLength_def]; omega

theorem IsEdgeAbundantAltTrail.odd_length {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltTrail G F u_p w_q pairs) :
    Odd (altTrailLength pairs) := by
  have hlen : 0 < pairs.length := List.length_pos_of_ne_nil h.ne_nil
  refine ⟨pairs.length - 1, ?_⟩
  simp only [altTrailLength_def]; omega

theorem IsEdgeAbundantAltPath.ne_nil {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    pairs ≠ [] := h.1

theorem IsEdgeAbundantAltPath.head_fst {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    (pairs.head h.ne_nil).1 = u_p := h.isEdgeAbundantAltTrail.head_fst

theorem IsEdgeAbundantAltPath.getLast_snd {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    (pairs.getLast h.ne_nil).2 = w_q := h.isEdgeAbundantAltTrail.getLast_snd

theorem IsEdgeAbundantAltPath.adj_of_mem {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs)
    {p : U × W} (hp : p ∈ pairs) : G.Adj (.inl p.1) (.inr p.2) := h.2.2.2.1 p hp

theorem IsEdgeAbundantAltPath.isChain {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) := h.2.2.2.2.1

theorem IsEdgeAbundantAltPath.nodup_fst {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    (pairs.map Prod.fst).Nodup := h.2.2.2.2.2.1

theorem IsEdgeAbundantAltPath.nodup_snd {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    (pairs.map Prod.snd).Nodup := h.2.2.2.2.2.2

theorem IsEdgeAbundantAltPath.length_pos {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    0 < altTrailLength pairs := h.isEdgeAbundantAltTrail.length_pos

theorem IsEdgeAbundantAltPath.odd_length {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsEdgeAbundantAltPath G F u_p w_q pairs) :
    Odd (altTrailLength pairs) := h.isEdgeAbundantAltTrail.odd_length

theorem IsWitnessTrail.mono {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {k₁ k₂ : ℕ}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsWitnessTrail G F k₁ u_p w_q pairs)
    (hk : k₁ ≤ k₂) : IsWitnessTrail G F k₂ u_p w_q pairs :=
  ⟨h.1, h.2.trans hk⟩

theorem IsWitnessPath.mono {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {k₁ k₂ : ℕ}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsWitnessPath G F k₁ u_p w_q pairs)
    (hk : k₁ ≤ k₂) : IsWitnessPath G F k₂ u_p w_q pairs :=
  ⟨h.1, h.2.trans hk⟩

/-! #### Trail-to-path reduction (`\label{sec:forbid}`) -/

private lemma exists_split_of_not_nodup_map {α β : Type*} (f : α → β) :
    ∀ (l : List α), ¬ (l.map f).Nodup →
      ∃ (l₁ : List α) (a : α) (l₂ : List α) (b : α) (l₃ : List α),
        l = l₁ ++ a :: l₂ ++ b :: l₃ ∧ f a = f b
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    classical
    rw [List.map_cons, List.nodup_cons] at h
    by_cases ha : f a ∈ t.map f
    · rw [List.mem_map] at ha
      obtain ⟨b, hb_mem, hfab⟩ := ha
      obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hb_mem
      exact ⟨[], a, l₂, b, l₃, by simp, hfab.symm⟩
    · have ht : ¬ (t.map f).Nodup := fun hnodup ↦ h ⟨ha, hnodup⟩
      obtain ⟨l₁, x, l₂, y, l₃, rfl, hxy⟩ := exists_split_of_not_nodup_map f t ht
      exact ⟨a :: l₁, x, l₂, y, l₃, by simp [List.append_assoc], hxy⟩

private lemma getLast?_append_cons {α : Type*} (l₁ l₂ : List α) (a : α) (hne : l₂ ≠ []) :
    (l₁ ++ a :: l₂).getLast? = l₂.getLast? := by
  have heq : l₁ ++ a :: l₂ = (l₁ ++ [a]) ++ l₂ := by simp
  rw [heq, List.getLast?_append_of_ne_nil _ hne]

private lemma exists_path_of_altWalk_aux (G : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) :
    ∀ (n : ℕ) (pairs : List (U × W)), pairs.length = n →
      pairs ≠ [] →
      pairs.head?.map Prod.fst = some u_p →
      pairs.getLast?.map Prod.snd = some w_q →
      (∀ p ∈ pairs, G.Adj (.inl p.1) (.inr p.2)) →
      pairs.IsChain (fun a b ↦ IsNonEdge G F b.1 a.2) →
      ∃ pairs' : List (U × W), IsEdgeAbundantAltPath G F u_p w_q pairs' ∧
        pairs'.length ≤ pairs.length ∧ pairs' ⊆ pairs := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pairs hn hne hhead hlast hadj hchain
    by_cases hfst : (pairs.map Prod.fst).Nodup
    · by_cases hsnd : (pairs.map Prod.snd).Nodup
      · exact ⟨pairs, ⟨hne, hhead, hlast, hadj, hchain, hfst, hsnd⟩, le_rfl, fun _ h ↦ h⟩
      · obtain ⟨l₁, a, l₂, b, l₃, rfl, hsnd_eq⟩ :=
          exists_split_of_not_nodup_map Prod.snd pairs hsnd
        let pairs' : List (U × W) := l₁ ++ a :: l₃
        have hlen' : pairs'.length < n := by
          rw [← hn]; simp only [pairs', List.length_append, List.length_cons]; omega
        have hne' : pairs' ≠ [] := by simp [pairs']
        have hhead' : pairs'.head?.map Prod.fst = some u_p := by
          cases l₁ with
          | nil =>
            simpa [pairs'] using hhead
          | cons x xs =>
            simpa [pairs'] using hhead
        have hlast' : pairs'.getLast?.map Prod.snd = some w_q := by
          cases l₃ with
          | nil =>
            have hlast_b : (l₁ ++ a :: l₂ ++ [b]).getLast? = some b := by
              have heq : l₁ ++ a :: l₂ ++ [b] = (l₁ ++ a :: l₂) ++ [b] := by
                simp [List.append_assoc]
              rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton]
            rw [hlast_b] at hlast
            simp only [Option.map_some, Option.some.injEq] at hlast
            have hlast_a : pairs'.getLast? = some a := by
              simp only [pairs', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast?_singleton]
            rw [hlast_a]; simp [hsnd_eq, hlast]
          | cons z zs =>
            have hne3 : (z :: zs) ≠ [] := List.cons_ne_nil _ _
            have hlast_eq1 : (l₁ ++ a :: l₂ ++ b :: z :: zs).getLast? = (z :: zs).getLast? := by
              have heq : l₁ ++ a :: l₂ ++ b :: z :: zs = (l₁ ++ a :: l₂ ++ [b]) ++ (z :: zs) := by
                simp [List.append_assoc]
              rw [heq, List.getLast?_append_of_ne_nil _ hne3]
            have hlast_eq2 : pairs'.getLast? = (z :: zs).getLast? :=
              getLast?_append_cons l₁ (z :: zs) a hne3
            rw [hlast_eq2, ← hlast_eq1]; exact hlast
        have hsub' : pairs' ⊆ l₁ ++ a :: l₂ ++ b :: l₃ := by
          intro x hx
          simp only [pairs', List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with hx1 | rfl | hx3
          · exact .inl (.inl hx1)
          · exact .inl (.inr (.inl rfl))
          · exact .inr (.inr hx3)
        have hadj' : ∀ p ∈ pairs', G.Adj (.inl p.1) (.inr p.2) :=
          fun p hp ↦ hadj p (hsub' hp)
        have hchain' : pairs'.IsChain (fun x y ↦ IsNonEdge G F y.1 x.2) := by
          have hc12 : (l₁ ++ [a]).IsChain (fun x y ↦ IsNonEdge G F y.1 x.2) := by
            have hpref : l₁ ++ [a] <+: l₁ ++ a :: l₂ ++ b :: l₃ := by
              refine ⟨l₂ ++ b :: l₃, ?_⟩; simp [List.append_assoc]
            exact hchain.prefix hpref
          have hc3 : (b :: l₃).IsChain (fun x y ↦ IsNonEdge G F y.1 x.2) := by
            have hsuff : b :: l₃ <:+ l₁ ++ a :: l₂ ++ b :: l₃ := by
              refine ⟨l₁ ++ a :: l₂, ?_⟩; simp [List.append_assoc]
            exact hchain.suffix hsuff
          have hpairs'_eq : pairs' = (l₁ ++ [a]) ++ l₃ := by simp [pairs', List.append_assoc]
          rw [hpairs'_eq, List.isChain_append]
          refine ⟨hc12, (List.isChain_cons.mp hc3).2, ?_⟩
          intro x hx y hy
          rw [List.getLast?_concat, Option.mem_some_iff] at hx
          subst hx
          have hrel := (List.isChain_cons.mp hc3).1 y hy
          rw [hsnd_eq]; exact hrel
        obtain ⟨q, hq, hqlen, hqsub⟩ :=
          ih pairs'.length hlen' pairs' rfl hne' hhead' hlast' hadj' hchain'
        have hlen_le : pairs'.length ≤ (l₁ ++ a :: l₂ ++ b :: l₃).length := by
          rw [hn]; exact hlen'.le
        exact ⟨q, hq, hqlen.trans hlen_le, List.Subset.trans hqsub hsub'⟩
    · obtain ⟨l₁, a, l₂, b, l₃, rfl, hfst_eq⟩ :=
        exists_split_of_not_nodup_map Prod.fst pairs hfst
      let pairs' : List (U × W) := l₁ ++ b :: l₃
      have hlen' : pairs'.length < n := by
        rw [← hn]; simp only [pairs', List.length_append, List.length_cons]; omega
      have hne' : pairs' ≠ [] := by simp [pairs']
      have hhead' : pairs'.head?.map Prod.fst = some u_p := by
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.head?_cons, Option.map_some,
            Option.some.injEq] at hhead
          simp only [pairs', List.nil_append, List.head?_cons, Option.map_some, Option.some.injEq]
          exact hfst_eq.symm.trans hhead
        | cons x xs =>
          simpa [pairs'] using hhead
      have hlast' : pairs'.getLast?.map Prod.snd = some w_q := by
        have h1 : (l₁ ++ a :: l₂ ++ b :: l₃).getLast? = (b :: l₃).getLast? := by
          have heq : l₁ ++ a :: l₂ ++ b :: l₃ = (l₁ ++ a :: l₂) ++ (b :: l₃) := by
            simp [List.append_assoc]
          rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        have h2 : pairs'.getLast? = (b :: l₃).getLast? :=
          List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil b l₃)
        rw [h2, ← h1]; exact hlast
      have hsub' : pairs' ⊆ l₁ ++ a :: l₂ ++ b :: l₃ := by
        intro x hx
        simp only [pairs', List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with hx1 | rfl | hx3
        · exact .inl (.inl hx1)
        · exact .inr (.inl rfl)
        · exact .inr (.inr hx3)
      have hadj' : ∀ p ∈ pairs', G.Adj (.inl p.1) (.inr p.2) :=
        fun p hp ↦ hadj p (hsub' hp)
      have hchain' : pairs'.IsChain (fun x y ↦ IsNonEdge G F y.1 x.2) := by
        have hc1 : (l₁ ++ [a]).IsChain (fun x y ↦ IsNonEdge G F y.1 x.2) := by
          have hpref : l₁ ++ [a] <+: l₁ ++ a :: l₂ ++ b :: l₃ := by
            refine ⟨l₂ ++ b :: l₃, ?_⟩; simp [List.append_assoc]
          exact hchain.prefix hpref
        have hc23 : (b :: l₃).IsChain (fun x y ↦ IsNonEdge G F y.1 x.2) := by
          have hsuff : b :: l₃ <:+ l₁ ++ a :: l₂ ++ b :: l₃ := by
            refine ⟨l₁ ++ a :: l₂, ?_⟩; simp [List.append_assoc]
          exact hchain.suffix hsuff
        rw [List.isChain_append]
        have hdrop : l₁.IsChain (fun x y ↦ IsNonEdge G F y.1 x.2) := by
          simpa only [List.dropLast_concat] using hc1.dropLast
        refine ⟨hdrop, hc23, ?_⟩
        intro x hx y hy
        have hl1_ne : l₁ ≠ [] := by
          intro hl1_empty; subst hl1_empty; simp at hx
        rw [List.head?_cons, Option.mem_some_iff] at hy
        rw [List.getLast?_eq_some_getLast hl1_ne, Option.mem_some_iff] at hx
        subst hy; subst hx
        have hpair : IsNonEdge G F a.1 (l₁.getLast hl1_ne).2 := by
          have hc1' : ((l₁.dropLast ++ [l₁.getLast hl1_ne]) ++ [a]).IsChain
              (fun u v ↦ IsNonEdge G F v.1 u.2) := by
            simpa only [List.dropLast_append_getLast hl1_ne] using hc1
          have hrel := hc1'.rel_getLast_head_of_append
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
            (List.cons_ne_nil _ _)
          simp only [List.getLast_append_singleton, List.head_cons] at hrel
          exact hrel
        change IsNonEdge G F b.1 (l₁.getLast hl1_ne).2
        rw [← hfst_eq]; exact hpair
      obtain ⟨q, hq, hqlen, hqsub⟩ :=
        ih pairs'.length hlen' pairs' rfl hne' hhead' hlast' hadj' hchain'
      have hlen_le : pairs'.length ≤ (l₁ ++ a :: l₂ ++ b :: l₃).length := by
        rw [hn]; exact hlen'.le
      exact ⟨q, hq, hqlen.trans hlen_le, List.Subset.trans hqsub hsub'⟩

/-- **Trail-to-path reduction**: every edge-abundant alternating trail from `u_p` to `w_q` contains
an edge-abundant alternating path between the same vertices of no greater length. -/
theorem exists_isEdgeAbundantAltPath_of_trail {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    {u_p : U} {w_q : W} {pairs : List (U × W)}
    (h : IsEdgeAbundantAltTrail G F u_p w_q pairs) :
    ∃ pairs' : List (U × W), IsEdgeAbundantAltPath G F u_p w_q pairs' ∧
      pairs'.length ≤ pairs.length := by
  obtain ⟨pairs', hpath, hlen, -⟩ := exists_path_of_altWalk_aux G F u_p w_q pairs.length pairs rfl
    h.ne_nil h.2.1 h.2.2.1 h.2.2.2.1 h.isChain
  exact ⟨pairs', hpath, hlen⟩

/-- Every `k`-witness trail contains a `k`-witness path between the same endpoints. -/
theorem exists_isWitnessPath_of_trail {G : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {k : ℕ}
    {u_p : U} {w_q : W} {pairs : List (U × W)} (h : IsWitnessTrail G F k u_p w_q pairs) :
    ∃ pairs' : List (U × W), IsWitnessPath G F k u_p w_q pairs' := by
  obtain ⟨pairs', hpath, hlen⟩ := exists_isEdgeAbundantAltPath_of_trail h.1
  exact ⟨pairs', hpath, (altTrailLength_le_of_length_le hlen).trans h.2⟩

end AlternatingTrails

/-! ### 3. Symmetric-Difference Digraph and Proposition `pr:find_trail` -/

section SymmetricDifference
variable {U W : Type*}

private def symmDiffDigraph (H_pos H_neg : SimpleGraph (U ⊕ W)) : Digraph (U ⊕ W) where
  Adj x y := match x, y with
    | .inl u, .inr w => H_pos.Adj (.inl u) (.inr w) ∧ ¬ H_neg.Adj (.inl u) (.inr w)
    | .inr w, .inl u => H_neg.Adj (.inl u) (.inr w) ∧ ¬ H_pos.Adj (.inl u) (.inr w)
    | _, _ => False

@[simp] private lemma symmDiffDigraph_adj_inl_inr (H_pos H_neg : SimpleGraph (U ⊕ W))
    (u : U) (w : W) :
    (symmDiffDigraph H_pos H_neg).Adj (.inl u) (.inr w) ↔
      H_pos.Adj (.inl u) (.inr w) ∧ ¬ H_neg.Adj (.inl u) (.inr w) := Iff.rfl

@[simp] private lemma symmDiffDigraph_adj_inr_inl (H_pos H_neg : SimpleGraph (U ⊕ W))
    (w : W) (u : U) :
    (symmDiffDigraph H_pos H_neg).Adj (.inr w) (.inl u) ↔
      H_neg.Adj (.inl u) (.inr w) ∧ ¬ H_pos.Adj (.inl u) (.inr w) := Iff.rfl

@[simp] private lemma not_symmDiffDigraph_adj_inl_inl (H_pos H_neg : SimpleGraph (U ⊕ W))
    (u u' : U) : ¬ (symmDiffDigraph H_pos H_neg).Adj (.inl u) (.inl u') := id

@[simp] private lemma not_symmDiffDigraph_adj_inr_inr (H_pos H_neg : SimpleGraph (U ⊕ W))
    (w w' : W) : ¬ (symmDiffDigraph H_pos H_neg).Adj (.inr w) (.inr w') := id

private lemma card_filter_sum_inr [Fintype U] [Fintype W] (P : U ⊕ W → Prop) (Q : W → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hU : ∀ u : U, ¬ P (.inl u)) (hW : ∀ w : W, P (.inr w) ↔ Q w) :
    #(univ.filter P) = #(univ.filter Q) := by
  refine Finset.card_bij
    (fun (x : U ⊕ W) hx ↦ match x with
      | .inr w => w
      | .inl u => absurd (mem_filter.mp hx).2 (hU u))
    (fun x hx ↦ by
      cases x with
      | inl u => exact absurd (mem_filter.mp hx).2 (hU u)
      | inr w => exact mem_filter.mpr ⟨mem_univ w, (hW w).mp (mem_filter.mp hx).2⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      cases x₁ with
      | inl u₁ => exact absurd (mem_filter.mp hx₁).2 (hU u₁)
      | inr w₁ => cases x₂ with
        | inl u₂ => exact absurd (mem_filter.mp hx₂).2 (hU u₂)
        | inr w₂ => exact congrArg Sum.inr heq)
    (fun w hw ↦ ⟨.inr w, mem_filter.mpr ⟨mem_univ _, (hW w).mpr (mem_filter.mp hw).2⟩, rfl⟩)

private lemma card_filter_sum_inl [Fintype U] [Fintype W] (P : U ⊕ W → Prop) (Q : U → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hW : ∀ w : W, ¬ P (.inr w)) (hU : ∀ u : U, P (.inl u) ↔ Q u) :
    #(univ.filter P) = #(univ.filter Q) := by
  refine Finset.card_bij
    (fun (x : U ⊕ W) hx ↦ match x with
      | .inl u => u
      | .inr w => absurd (mem_filter.mp hx).2 (hW w))
    (fun x hx ↦ by
      cases x with
      | inr w => exact absurd (mem_filter.mp hx).2 (hW w)
      | inl u => exact mem_filter.mpr ⟨mem_univ u, (hU u).mp (mem_filter.mp hx).2⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      cases x₁ with
      | inr w₁ => exact absurd (mem_filter.mp hx₁).2 (hW w₁)
      | inl u₁ => cases x₂ with
        | inr w₂ => exact absurd (mem_filter.mp hx₂).2 (hW w₂)
        | inl u₂ => exact congrArg Sum.inl heq)
    (fun u hu ↦ ⟨.inl u, mem_filter.mpr ⟨mem_univ _, (hU u).mpr (mem_filter.mp hu).2⟩, rfl⟩)

private lemma card_filter_sdiff_add_inter {α : Type*} [Fintype α]
    (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    #(univ.filter fun x : α ↦ A x ∧ ¬ B x) + #(univ.filter fun x : α ↦ A x ∧ B x) =
      #(univ.filter A) := by
  classical
  have hdisj : Disjoint (univ.filter fun x : α ↦ A x ∧ ¬ B x)
      (univ.filter fun x : α ↦ A x ∧ B x) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.2 h₂.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto

private lemma outDegree_symmDiffDigraph_inl_add_inter [Fintype U] [Fintype W]
    (H_pos H_neg : SimpleGraph (U ⊕ W)) [DecidableRel H_pos.Adj] [DecidableRel H_neg.Adj]
    (u : U) :
    (symmDiffDigraph H_pos H_neg).outDegree (.inl u) +
        #(univ.filter fun w : W ↦ H_pos.Adj (.inl u) (.inr w) ∧ H_neg.Adj (.inl u) (.inr w)) =
      leftDeg H_pos u := by
  classical
  rw [Digraph.outDegree_eq_card_filter, leftDeg_eq_card_filter,
    card_filter_sum_inr _ (fun w ↦ H_pos.Adj (.inl u) (.inr w) ∧ ¬ H_neg.Adj (.inl u) (.inr w))
      (fun u' ↦ not_symmDiffDigraph_adj_inl_inl H_pos H_neg u u')
      (fun w ↦ symmDiffDigraph_adj_inl_inr H_pos H_neg u w)]
  exact card_filter_sdiff_add_inter (fun w ↦ H_pos.Adj (.inl u) (.inr w))
    (fun w ↦ H_neg.Adj (.inl u) (.inr w))

private lemma inDegree_symmDiffDigraph_inl_add_inter [Fintype U] [Fintype W]
    (H_pos H_neg : SimpleGraph (U ⊕ W)) [DecidableRel H_pos.Adj] [DecidableRel H_neg.Adj]
    (u : U) :
    (symmDiffDigraph H_pos H_neg).inDegree (.inl u) +
        #(univ.filter fun w : W ↦ H_pos.Adj (.inl u) (.inr w) ∧ H_neg.Adj (.inl u) (.inr w)) =
      leftDeg H_neg u := by
  classical
  rw [Digraph.inDegree_eq_card_filter, leftDeg_eq_card_filter,
    card_filter_sum_inr _ (fun w ↦ H_neg.Adj (.inl u) (.inr w) ∧ ¬ H_pos.Adj (.inl u) (.inr w))
      (fun u' ↦ not_symmDiffDigraph_adj_inl_inl H_pos H_neg u' u)
      (fun w ↦ symmDiffDigraph_adj_inr_inl H_pos H_neg w u)]
  have hinter : #(univ.filter fun w : W ↦ H_pos.Adj (.inl u) (.inr w) ∧
        H_neg.Adj (.inl u) (.inr w)) =
      #(univ.filter fun w : W ↦ H_neg.Adj (.inl u) (.inr w) ∧
        H_pos.Adj (.inl u) (.inr w)) := by
    congr 1; ext w; simp only [mem_filter, mem_univ, true_and]; exact and_comm
  rw [hinter]
  exact card_filter_sdiff_add_inter (fun w ↦ H_neg.Adj (.inl u) (.inr w))
    (fun w ↦ H_pos.Adj (.inl u) (.inr w))

private lemma outDegree_symmDiffDigraph_inr_add_inter [Fintype U] [Fintype W]
    (H_pos H_neg : SimpleGraph (U ⊕ W)) [DecidableRel H_pos.Adj] [DecidableRel H_neg.Adj]
    (w : W) :
    (symmDiffDigraph H_pos H_neg).outDegree (.inr w) +
        #(univ.filter fun u : U ↦ H_pos.Adj (.inl u) (.inr w) ∧ H_neg.Adj (.inl u) (.inr w)) =
      rightDeg H_neg w := by
  classical
  rw [Digraph.outDegree_eq_card_filter, rightDeg_eq_card_filter,
    card_filter_sum_inl _ (fun u ↦ H_neg.Adj (.inl u) (.inr w) ∧ ¬ H_pos.Adj (.inl u) (.inr w))
      (fun w' ↦ not_symmDiffDigraph_adj_inr_inr H_pos H_neg w w')
      (fun u ↦ symmDiffDigraph_adj_inr_inl H_pos H_neg w u)]
  have hinter : #(univ.filter fun u : U ↦ H_pos.Adj (.inl u) (.inr w) ∧
        H_neg.Adj (.inl u) (.inr w)) =
      #(univ.filter fun u : U ↦ H_neg.Adj (.inl u) (.inr w) ∧
        H_pos.Adj (.inl u) (.inr w)) := by
    congr 1; ext u; simp only [mem_filter, mem_univ, true_and]; exact and_comm
  rw [hinter]
  exact card_filter_sdiff_add_inter (fun u ↦ H_neg.Adj (.inl u) (.inr w))
    (fun u ↦ H_pos.Adj (.inl u) (.inr w))

private lemma inDegree_symmDiffDigraph_inr_add_inter [Fintype U] [Fintype W]
    (H_pos H_neg : SimpleGraph (U ⊕ W)) [DecidableRel H_pos.Adj] [DecidableRel H_neg.Adj]
    (w : W) :
    (symmDiffDigraph H_pos H_neg).inDegree (.inr w) +
        #(univ.filter fun u : U ↦ H_pos.Adj (.inl u) (.inr w) ∧ H_neg.Adj (.inl u) (.inr w)) =
      rightDeg H_pos w := by
  classical
  rw [Digraph.inDegree_eq_card_filter, rightDeg_eq_card_filter,
    card_filter_sum_inl _ (fun u ↦ H_pos.Adj (.inl u) (.inr w) ∧ ¬ H_neg.Adj (.inl u) (.inr w))
      (fun w' ↦ not_symmDiffDigraph_adj_inr_inr H_pos H_neg w' w)
      (fun u ↦ symmDiffDigraph_adj_inl_inr H_pos H_neg u w)]
  exact card_filter_sdiff_add_inter (fun u ↦ H_pos.Adj (.inl u) (.inr w))
    (fun u ↦ H_neg.Adj (.inl u) (.inr w))

private def arrowToPosPair (H_pos H_neg : SimpleGraph (U ⊕ W))
    (a : Σ x y, (symmDiffDigraph H_pos H_neg).AdjHom x y) : Option (U × W) :=
  match a with
  | ⟨.inl u, .inr w, _⟩ => some (u, w)
  | _ => none

private def arrowToNegPair (H_pos H_neg : SimpleGraph (U ⊕ W))
    (a : Σ x y, (symmDiffDigraph H_pos H_neg).AdjHom x y) : Option (U × W) :=
  match a with
  | ⟨.inr w, .inl u, _⟩ => some (u, w)
  | _ => none

private lemma arrowToPosPair_inj (H_pos H_neg : SimpleGraph (U ⊕ W))
    (a₁ a₂ : Σ x y, (symmDiffDigraph H_pos H_neg).AdjHom x y) (p : U × W)
    (h₁ : p ∈ arrowToPosPair H_pos H_neg a₁)
    (h₂ : p ∈ arrowToPosPair H_pos H_neg a₂) : a₁ = a₂ := by
  rcases a₁ with ⟨x₁, y₁, e₁⟩; rcases a₂ with ⟨x₂, y₂, e₂⟩
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;>
    simp only [arrowToPosPair, Option.mem_def, Option.some.injEq, reduceCtorEq] at h₁ h₂
  rcases Prod.ext_iff.mp (h₁.trans h₂.symm) with ⟨rfl, rfl⟩
  simp [Subsingleton.elim e₁ e₂]

private lemma arrowToNegPair_inj (H_pos H_neg : SimpleGraph (U ⊕ W))
    (a₁ a₂ : Σ x y, (symmDiffDigraph H_pos H_neg).AdjHom x y) (p : U × W)
    (h₁ : p ∈ arrowToNegPair H_pos H_neg a₁)
    (h₂ : p ∈ arrowToNegPair H_pos H_neg a₂) : a₁ = a₂ := by
  rcases a₁ with ⟨x₁, y₁, e₁⟩; rcases a₂ with ⟨x₂, y₂, e₂⟩
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;>
    simp only [arrowToNegPair, Option.mem_def, Option.some.injEq, reduceCtorEq] at h₁ h₂
  rcases Prod.ext_iff.mp (h₁.trans h₂.symm) with ⟨rfl, rfl⟩
  simp [Subsingleton.elim e₁ e₂]

private def extractAltWalk {H_pos H_neg : SimpleGraph (U ⊕ W)}
    {x y : U ⊕ W} (p : TauCeti.ArrowWalk (symmDiffDigraph H_pos H_neg).AdjHom x y) :
    List (U × W) :=
  p.arrows.filterMap (arrowToPosPair H_pos H_neg)

private def extractNegSteps {H_pos H_neg : SimpleGraph (U ⊕ W)}
    {x y : U ⊕ W} (p : TauCeti.ArrowWalk (symmDiffDigraph H_pos H_neg).AdjHom x y) :
    List (U × W) :=
  p.arrows.filterMap (arrowToNegPair H_pos H_neg)

@[simp] private lemma extractAltWalk_nil {H_pos H_neg : SimpleGraph (U ⊕ W)} (x : U ⊕ W) :
    extractAltWalk (TauCeti.ArrowWalk.nil x :
      TauCeti.ArrowWalk (symmDiffDigraph H_pos H_neg).AdjHom x x) = [] := by
  simp [extractAltWalk]

@[simp] private lemma extractNegSteps_nil {H_pos H_neg : SimpleGraph (U ⊕ W)} (x : U ⊕ W) :
    extractNegSteps (TauCeti.ArrowWalk.nil x :
      TauCeti.ArrowWalk (symmDiffDigraph H_pos H_neg).AdjHom x x) = [] := by
  simp [extractNegSteps]

private lemma extractAltWalk_cons {H_pos H_neg : SimpleGraph (U ⊕ W)}
    {x y z : U ⊕ W} (p : TauCeti.ArrowWalk (symmDiffDigraph H_pos H_neg).AdjHom x y)
    (e : (symmDiffDigraph H_pos H_neg).AdjHom y z) :
    extractAltWalk (TauCeti.ArrowWalk.cons p e) =
      extractAltWalk p ++ (arrowToPosPair H_pos H_neg ⟨y, z, e⟩).toList := by
  simp only [extractAltWalk, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil]
  cases arrowToPosPair H_pos H_neg ⟨y, z, e⟩ <;> simp

private lemma extractNegSteps_cons {H_pos H_neg : SimpleGraph (U ⊕ W)}
    {x y z : U ⊕ W} (p : TauCeti.ArrowWalk (symmDiffDigraph H_pos H_neg).AdjHom x y)
    (e : (symmDiffDigraph H_pos H_neg).AdjHom y z) :
    extractNegSteps (TauCeti.ArrowWalk.cons p e) =
      extractNegSteps p ++ (arrowToNegPair H_pos H_neg ⟨y, z, e⟩).toList := by
  simp only [extractNegSteps, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil]
  cases arrowToNegPair H_pos H_neg ⟨y, z, e⟩ <;> simp

private lemma zipWith_tail_append_singleton {α β : Type*} (f : α → α → β) :
    ∀ (l : List α) (hne : l ≠ []) (b : α),
      (l ++ [b]).zipWith f (l ++ [b]).tail =
        l.zipWith f l.tail ++ [f (l.getLast hne) b]
  | [], hne, _ => absurd rfl hne
  | [a], _, b => by simp
  | a :: c :: cs, _, b => by
    have hne' : (c :: cs) ≠ [] := List.cons_ne_nil _ _
    have ih := zipWith_tail_append_singleton f (c :: cs) hne' b
    simp only [List.cons_append, List.tail_cons, List.zipWith_cons_cons] at ih ⊢
    rw [ih]; rfl

private lemma extractAltWalk_props {H_pos H_neg : SimpleGraph (U ⊕ W)} {u₀ : U} :
    ∀ {y : U ⊕ W} (p : TauCeti.ArrowWalk (symmDiffDigraph H_pos H_neg).AdjHom (.inl u₀) y),
      (∀ pr ∈ extractAltWalk p,
        H_pos.Adj (.inl pr.1) (.inr pr.2) ∧ ¬ H_neg.Adj (.inl pr.1) (.inr pr.2)) ∧
      (∀ pr ∈ extractNegSteps p,
        H_neg.Adj (.inl pr.1) (.inr pr.2) ∧ ¬ H_pos.Adj (.inl pr.1) (.inr pr.2)) ∧
      (extractAltWalk p).IsChain
        (fun a b ↦ H_neg.Adj (.inl b.1) (.inr a.2) ∧ ¬ H_pos.Adj (.inl b.1) (.inr a.2)) ∧
      List.Sublist
        ((extractAltWalk p).zipWith (fun a b ↦ (b.1, a.2)) (extractAltWalk p).tail)
        (extractNegSteps p) ∧
      match y with
      | .inl u =>
        (extractAltWalk p = [] ∧ u = u₀) ∨
          (∃ w : W, extractAltWalk p ≠ [] ∧
            (extractAltWalk p).head?.map Prod.fst = some u₀ ∧
            (extractAltWalk p).getLast?.map Prod.snd = some w ∧
            H_neg.Adj (.inl u) (.inr w) ∧ ¬ H_pos.Adj (.inl u) (.inr w) ∧
            List.Sublist
              ((extractAltWalk p).zipWith (fun a b ↦ (b.1, a.2)) (extractAltWalk p).tail ++
                [(u, w)]) (extractNegSteps p))
      | .inr w =>
        extractAltWalk p ≠ [] ∧
          (extractAltWalk p).head?.map Prod.fst = some u₀ ∧
          (extractAltWalk p).getLast?.map Prod.snd = some w := by
  intro y p
  induction p with
  | nil =>
    simp
  | @cons x' y' q e ih =>
    rcases ih with ⟨ih_pos, ih_neg, ih_chain, ih_sub, ih_end⟩
    have he_adj := e.down
    have hew := extractAltWalk_cons q e
    have hen := extractNegSteps_cons q e
    change extractAltWalk (TauCeti.ArrowWalk.cons q e) = _ at hew
    change extractNegSteps (TauCeti.ArrowWalk.cons q e) = _ at hen
    cases x' with
    | inl u₁ =>
      cases y' with
      | inl u₂ => exact absurd he_adj (not_symmDiffDigraph_adj_inl_inl H_pos H_neg u₁ u₂)
      | inr w₂ =>
        rw [symmDiffDigraph_adj_inl_inr] at he_adj
        simp only [arrowToPosPair, arrowToNegPair, Option.toList_some, Option.toList_none,
          List.append_nil] at hew hen
        dsimp only
        change _ ∧ _ ∧ _ ∧ _ ∧ (extractAltWalk (TauCeti.ArrowWalk.cons q e) ≠ [] ∧
          Option.map Prod.fst (extractAltWalk (TauCeti.ArrowWalk.cons q e)).head? = some u₀ ∧
          Option.map Prod.snd (extractAltWalk (TauCeti.ArrowWalk.cons q e)).getLast? = some w₂)
        rw [hew, hen]
        refine ⟨fun pr hpr ↦ ?_, ih_neg, ?_, ?_, ?_⟩
        · rcases List.mem_append.mp hpr with hpr | hpr
          · exact ih_pos pr hpr
          · rw [List.mem_singleton] at hpr; subst hpr; exact he_adj
        · rw [List.isChain_append]
          refine ⟨ih_chain, List.isChain_singleton _, fun a ha b hb ↦ ?_⟩
          rw [List.head?_singleton, Option.mem_some_iff] at hb; subst hb
          rcases ih_end with ⟨heq_nil, rfl⟩ | ⟨w₁, hne, _, hlast, hneg, hnpos, _⟩
          · simp [heq_nil] at ha
          · rw [List.getLast?_eq_some_getLast hne, Option.map_some, Option.some.injEq] at hlast
            rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at ha
            have heq_snd : a.2 = w₁ := (congrArg Prod.snd ha.symm).trans hlast
            dsimp only; rw [heq_snd]; exact ⟨hneg, hnpos⟩
        · rcases ih_end with ⟨heq_nil, rfl⟩ | ⟨w₁, hne, _, hlast, _, _, hsub_last⟩
          · rw [heq_nil]; simp
          · rw [zipWith_tail_append_singleton _ (extractAltWalk q) hne (u₁, w₂)]
            rw [List.getLast?_eq_some_getLast hne, Option.map_some, Option.some.injEq] at hlast
            dsimp only; rw [hlast]; exact hsub_last
        · rcases ih_end with ⟨heq_nil, rfl⟩ | ⟨_, hne, hhead, _, _, _, _⟩
          · rw [heq_nil]; simp
          · refine ⟨by simp, ?_, by simp⟩
            rw [List.head?_append_of_ne_nil _ hne]; exact hhead
    | inr w₁ =>
      cases y' with
      | inr w₂ => exact absurd he_adj (not_symmDiffDigraph_adj_inr_inr H_pos H_neg w₁ w₂)
      | inl u₂ =>
        rw [symmDiffDigraph_adj_inr_inl] at he_adj
        simp only [arrowToPosPair, arrowToNegPair, Option.toList_some, Option.toList_none,
          List.append_nil] at hew hen
        dsimp only
        change _ ∧ _ ∧ _ ∧ _ ∧
          ((extractAltWalk (TauCeti.ArrowWalk.cons q e) = [] ∧ u₂ = u₀) ∨
            (∃ w : W, extractAltWalk (TauCeti.ArrowWalk.cons q e) ≠ [] ∧
              Option.map Prod.fst (extractAltWalk (TauCeti.ArrowWalk.cons q e)).head? = some u₀ ∧
              Option.map Prod.snd (extractAltWalk (TauCeti.ArrowWalk.cons q e)).getLast? =
                some w ∧
              H_neg.Adj (.inl u₂) (.inr w) ∧ ¬ H_pos.Adj (.inl u₂) (.inr w) ∧
              List.Sublist
                ((extractAltWalk (TauCeti.ArrowWalk.cons q e)).zipWith (fun a b ↦ (b.1, a.2))
                  (extractAltWalk (TauCeti.ArrowWalk.cons q e)).tail ++ [(u₂, w)])
                (extractNegSteps (TauCeti.ArrowWalk.cons q e))))
        rw [hew, hen]
        refine ⟨ih_pos, fun pr hpr ↦ ?_, ih_chain, ih_sub.trans (List.sublist_append_left _ _), ?_⟩
        · rcases List.mem_append.mp hpr with hpr | hpr
          · exact ih_neg pr hpr
          · rw [List.mem_singleton] at hpr; subst hpr; exact he_adj
        · rcases ih_end with ⟨hne, hhead, hlast⟩
          exact .inr ⟨w₁, hne, hhead, hlast, he_adj.1, he_adj.2,
            ih_sub.append (List.Sublist.refl [(u₂, w₁)])⟩

/-- **Shared Eulerian symmetric-difference trail theorem**: given finite `(U, W)` and `F`-free
bipartite graphs `H_pos`, `H_neg` whose bidegrees differ by `+e_{u_p}` and `+e_{w_q}`, the
symmetric difference contains an edge-abundant alternating trail in `(H_pos, F)` from `u_p` to `w_q`
whose edges lie in `E(H_pos) \ E(H_neg)` and whose non-edge steps lie in `E(H_neg) \ E(H_pos)`. -/
theorem exists_altTrail_of_perturbSeq [Finite U] [Finite W]
    [DecidableEq U] [DecidableEq W]
    {H_pos H_neg : SimpleGraph (U ⊕ W)} {F : Set (U × W)}
    (_hpos : IsFFreeBipartite H_pos F) (hneg : IsFFreeBipartite H_neg F)
    {u_p : U} {w_q : W}
    (hleft : leftDeg H_pos = perturbSeq (leftDeg H_neg) u_p)
    (hright : rightDeg H_pos = perturbSeq (rightDeg H_neg) w_q) :
    ∃ pairs : List (U × W),
      IsEdgeAbundantAltTrail H_pos F u_p w_q pairs ∧
      (∀ p ∈ pairs, H_pos.Adj (.inl p.1) (.inr p.2) ∧ ¬ H_neg.Adj (.inl p.1) (.inr p.2)) ∧
      (∀ p ∈ pairs.zipWith (fun a b ↦ (b.1, a.2)) pairs.tail,
        H_neg.Adj (.inl p.1) (.inr p.2) ∧ ¬ H_pos.Adj (.inl p.1) (.inr p.2)) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype W := Fintype.ofFinite W
  let DΔ := symmDiffDigraph H_pos H_neg
  have hinl_up : DΔ.outDegree (.inl u_p) = DΔ.inDegree (.inl u_p) + 1 := by
    have ho := outDegree_symmDiffDigraph_inl_add_inter H_pos H_neg u_p
    have hi := inDegree_symmDiffDigraph_inl_add_inter H_pos H_neg u_p
    have hl := congrFun hleft u_p
    rw [perturbSeq_self] at hl
    change DΔ.outDegree (.inl u_p) + _ = leftDeg H_pos u_p at ho
    change DΔ.inDegree (.inl u_p) + _ = leftDeg H_neg u_p at hi
    omega
  have hinl_ne : ∀ u : U, u ≠ u_p → DΔ.inDegree (.inl u) = DΔ.outDegree (.inl u) := by
    intro u hu
    have ho := outDegree_symmDiffDigraph_inl_add_inter H_pos H_neg u
    have hi := inDegree_symmDiffDigraph_inl_add_inter H_pos H_neg u
    have hl := congrFun hleft u
    rw [perturbSeq_of_ne _ hu] at hl
    change DΔ.outDegree (.inl u) + _ = leftDeg H_pos u at ho
    change DΔ.inDegree (.inl u) + _ = leftDeg H_neg u at hi
    omega
  have hinr_wq : DΔ.inDegree (.inr w_q) = DΔ.outDegree (.inr w_q) + 1 := by
    have ho := outDegree_symmDiffDigraph_inr_add_inter H_pos H_neg w_q
    have hi := inDegree_symmDiffDigraph_inr_add_inter H_pos H_neg w_q
    have hr := congrFun hright w_q
    rw [perturbSeq_self] at hr
    change DΔ.outDegree (.inr w_q) + _ = rightDeg H_neg w_q at ho
    change DΔ.inDegree (.inr w_q) + _ = rightDeg H_pos w_q at hi
    omega
  have hinr_ne : ∀ w : W, w ≠ w_q → DΔ.inDegree (.inr w) = DΔ.outDegree (.inr w) := by
    intro w hw
    have ho := outDegree_symmDiffDigraph_inr_add_inter H_pos H_neg w
    have hi := inDegree_symmDiffDigraph_inr_add_inter H_pos H_neg w
    have hr := congrFun hright w
    rw [perturbSeq_of_ne _ hw] at hr
    change DΔ.outDegree (.inr w) + _ = rightDeg H_neg w at ho
    change DΔ.inDegree (.inr w) + _ = rightDeg H_pos w at hi
    omega
  let S : Set (U ⊕ W) := {x | DΔ.toSimpleGraphInclusive.Reachable (.inl u_p) x}
  let S_fin : Finset (U ⊕ W) := univ.filter (· ∈ S)
  have hS_adj : ∀ {x y : U ⊕ W}, DΔ.Adj x y → (x ∈ S ↔ y ∈ S) := by
    intro x y hxy
    have hxy_reach : DΔ.toSimpleGraphInclusive.Reachable x y := by
      by_cases heq : x = y
      · subst heq; exact .refl _
      · exact SimpleGraph.Adj.reachable ⟨heq, .inl hxy⟩
    exact ⟨fun hx ↦ hx.trans hxy_reach, fun hy ↦ hy.trans hxy_reach.symm⟩
  have hout_cut : DΔ.outCutArcCount S_fin = 0 := by
    rw [Digraph.outCutArcCount_def, Set.ncard_eq_zero (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ ⟨hxS, hyS, hxy⟩
    simp only [mem_filter, mem_univ, true_and, S_fin] at hxS hyS
    exact hyS ((hS_adj hxy).mp hxS)
  have hin_cut : DΔ.inCutArcCount S_fin = 0 := by
    rw [Digraph.inCutArcCount_def, Set.ncard_eq_zero (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ ⟨hxS, hyS, hxy⟩
    simp only [mem_filter, mem_univ, true_and, S_fin] at hxS hyS
    exact hxS ((hS_adj hxy).mpr hyS)
  have hsum_deg : ∑ v ∈ S_fin, DΔ.outDegree v = ∑ v ∈ S_fin, DΔ.inDegree v := by
    have hcons := Digraph.sum_outDegree_add_inCutArcCount_eq DΔ S_fin
    omega
  have hs_mem : (.inl u_p : U ⊕ W) ∈ S := SimpleGraph.Reachable.refl _
  have ht_mem : (.inr w_q : U ⊕ W) ∈ S := by
    by_contra hnot
    have hs_fin : (.inl u_p : U ⊕ W) ∈ S_fin := mem_filter.mpr ⟨mem_univ _, hs_mem⟩
    have hrest : ∀ v ∈ S_fin.erase (.inl u_p), DΔ.outDegree v = DΔ.inDegree v := by
      intro v hv
      obtain ⟨hne, hvS⟩ := mem_erase.mp hv
      have hvw : v ≠ .inr w_q := fun heq ↦ hnot (heq ▸ (mem_filter.mp hvS).2)
      cases v with
      | inl u => exact (hinl_ne u fun h ↦ hne (congrArg Sum.inl h)).symm
      | inr w => exact (hinr_ne w fun h ↦ hvw (congrArg Sum.inr h)).symm
    have hsum_out := (Finset.add_sum_erase S_fin DΔ.outDegree hs_fin).symm
    have hsum_in := (Finset.add_sum_erase S_fin DΔ.inDegree hs_fin).symm
    have hsum_erase : ∑ v ∈ S_fin.erase (.inl u_p), DΔ.outDegree v =
        ∑ v ∈ S_fin.erase (.inl u_p), DΔ.inDegree v := Finset.sum_congr rfl hrest
    omega
  let D_S := DΔ.induce S
  let s : S := ⟨.inl u_p, hs_mem⟩
  let t : S := ⟨.inr w_q, ht_mem⟩
  have hst : s ≠ t := fun h ↦ by cases congrArg Subtype.val h
  have hD_S_out : ∀ x : S, D_S.outDegree x = DΔ.outDegree x.1 := by
    intro x
    rw [Digraph.outDegree_def, Digraph.outDegree_def]
    have heq : Subtype.val '' D_S.outNeighborSet x = DΔ.outNeighborSet x.1 := by
      ext y
      simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, D_S, Digraph.induce_adj,
        Subtype.exists]
      exact ⟨fun ⟨z, _, hxz, hzy⟩ ↦ hzy ▸ hxz,
        fun hxy ↦ ⟨y, (hS_adj hxy).mp x.2, hxy, rfl⟩⟩
    rw [← heq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hD_S_in : ∀ x : S, D_S.inDegree x = DΔ.inDegree x.1 := by
    intro x
    rw [Digraph.inDegree_def, Digraph.inDegree_def]
    have heq : Subtype.val '' D_S.inNeighborSet x = DΔ.inNeighborSet x.1 := by
      ext y
      simp only [Set.mem_image, Digraph.mem_inNeighborSet_iff, D_S, Digraph.induce_adj,
        Subtype.exists]
      exact ⟨fun ⟨z, _, hzx, hzy⟩ ↦ hzy ▸ hzx,
        fun hyx ↦ ⟨y, (hS_adj hyx).mpr x.2, hyx, rfl⟩⟩
    rw [← heq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hs_deg : D_S.outDegree s = D_S.inDegree s + 1 := by
    rw [hD_S_out, hD_S_in]; exact hinl_up
  have ht_deg : D_S.inDegree t = D_S.outDegree t + 1 := by
    rw [hD_S_out, hD_S_in]; exact hinr_wq
  have hv_deg : ∀ v : S, v ≠ s → v ≠ t → D_S.inDegree v = D_S.outDegree v := by
    intro v hvs hvt
    rw [hD_S_out, hD_S_in]
    rcases v with ⟨x, hx⟩
    cases x with
    | inl u => exact hinl_ne u fun h ↦ hvs (Subtype.ext (congrArg Sum.inl h))
    | inr w => exact hinr_ne w fun h ↦ hvt (Subtype.ext (congrArg Sum.inr h))
  have hreach_S : ∀ u : S, D_S.IsActive u → D_S.toSimpleGraphInclusive.Reachable s u := by
    intro u _
    obtain ⟨walk⟩ := u.2
    have hwalk : ∀ {x y : U ⊕ W} (w : DΔ.toSimpleGraphInclusive.Walk x y)
        (hx : x ∈ S) (hy : y ∈ S),
        D_S.toSimpleGraphInclusive.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y w
      induction w with
      | nil => intro hx _; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab hbc ih =>
        intro ha hc
        have hb : b ∈ S := by
          have hab_r : DΔ.toSimpleGraphInclusive.Reachable a b :=
            SimpleGraph.Adj.reachable hab
          exact ha.trans hab_r
        have hab_S : D_S.toSimpleGraphInclusive.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
          obtain ⟨hne, hdir | hrev⟩ := hab
          · refine ⟨fun heq ↦ hne (congrArg Subtype.val heq), Or.inl ?_⟩
            exact Digraph.induce_adj.mpr hdir
          · refine ⟨fun heq ↦ hne (congrArg Subtype.val heq), Or.inr ?_⟩
            exact Digraph.induce_adj.mpr hrev
        exact (SimpleGraph.Adj.reachable hab_S).trans (ih hb hc)
    exact hwalk walk hs_mem u.2
  obtain ⟨pS, hpS⟩ := (Digraph.exists_open_isEulerianTrail_iff D_S hst).mpr
    ⟨hs_deg, ht_deg, hv_deg, hreach_S⟩
  let φ : D_S.Hom DΔ := ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩
  let p : TauCeti.ArrowWalk DΔ.AdjHom (.inl u_p) (.inr w_q) := φ.mapArrowWalk pS
  have hp_nodup : p.arrows.Nodup := by
    rw [Digraph.Hom.arrows_mapArrowWalk]
    refine hpS.nodup_arrows.map ?_
    rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩, e₁⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩, e₂⟩ h
    obtain ⟨hx_eq, hrest⟩ := Sigma.mk.inj_iff.mp h
    have hx_sub : (⟨x₁, hx₁⟩ : S) = ⟨x₂, hx₂⟩ := Subtype.ext hx_eq
    cases hx_sub
    obtain ⟨hy_eq, hrest2⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hrest)
    have hy_sub : (⟨y₁, hy₁⟩ : S) = ⟨y₂, hy₂⟩ := Subtype.ext hy_eq
    cases hy_sub
    simp [Subsingleton.elim e₁ e₂]
  let pairs := extractAltWalk p
  obtain ⟨hpos_pairs, hneg_steps, hchain, hsub, hend⟩ := extractAltWalk_props p
  rcases hend with ⟨hne, hhead, hlast⟩
  have hpairs_nodup : pairs.Nodup :=
    hp_nodup.filterMap (arrowToPosPair_inj H_pos H_neg)
  have hneg_nodup : (extractNegSteps p).Nodup :=
    hp_nodup.filterMap (arrowToNegPair_inj H_pos H_neg)
  have hzw_nodup : (pairs.zipWith (fun a b ↦ (b.1, a.2)) pairs.tail).Nodup :=
    hneg_nodup.sublist hsub
  refine ⟨pairs, ⟨hne, hhead, hlast, fun pr hpr ↦ (hpos_pairs pr hpr).1, ?_, hpairs_nodup,
    hzw_nodup⟩, hpos_pairs, fun pr hpr ↦ hneg_steps pr (hsub.subset hpr)⟩
  exact hchain.imp fun a b hab ↦ isNonEdge_of_isFFreeBipartite_adj hneg hab.1 hab.2

/-- **Proposition `pr:find_trail`**: given `F`-free realizations `H₀ ∈ fFreeRealizations C D F`
and `H₁ ∈ fFreeRealizations (perturbSeq C u_p) (perturbSeq D w_q) F`, the symmetric difference
contains an edge-abundant alternating trail in `(H₁, F)` from `u_p` to `w_q` alternating between
`E(H₁) \ E(H₀)` and `E(H₀) \ E(H₁)`, and in particular `(H₁, F)` admits an edge-abundant
alternating path from `u_p` to `w_q`. -/
theorem exists_altTrail_and_path_of_realizations [Finite U] [Finite W]
    [DecidableEq U] [DecidableEq W]
    {C : U → ℕ} {D : W → ℕ} {F : Set (U × W)} {u_p : U} {w_q : W}
    {H₀ H₁ : SimpleGraph (U ⊕ W)}
    (hH₀ : H₀ ∈ fFreeRealizations C D F)
    (hH₁ : H₁ ∈ fFreeRealizations (perturbSeq C u_p) (perturbSeq D w_q) F) :
    (∃ pairs : List (U × W),
      IsEdgeAbundantAltTrail H₁ F u_p w_q pairs ∧
      (∀ p ∈ pairs, H₁.Adj (.inl p.1) (.inr p.2) ∧ ¬ H₀.Adj (.inl p.1) (.inr p.2)) ∧
      (∀ p ∈ pairs.zipWith (fun a b ↦ (b.1, a.2)) pairs.tail,
        H₀.Adj (.inl p.1) (.inr p.2) ∧ ¬ H₁.Adj (.inl p.1) (.inr p.2))) ∧
    (∃ path : List (U × W), IsEdgeAbundantAltPath H₁ F u_p w_q path) := by
  rw [mem_fFreeRealizations_iff] at hH₀ hH₁
  obtain ⟨hGF₀, hleft₀, hright₀⟩ := hH₀
  obtain ⟨hGF₁, hleft₁, hright₁⟩ := hH₁
  have hleft : leftDeg H₁ = perturbSeq (leftDeg H₀) u_p := by rw [hleft₀, hleft₁]
  have hright : rightDeg H₁ = perturbSeq (rightDeg H₀) w_q := by rw [hright₀, hright₁]
  obtain ⟨pairs, htrail, hpos_p, hneg_p⟩ :=
    exists_altTrail_of_perturbSeq hGF₁ hGF₀ hleft hright
  obtain ⟨path, hpath, -⟩ := exists_isEdgeAbundantAltPath_of_trail htrail
  exact ⟨⟨pairs, htrail, hpos_p, hneg_p⟩, ⟨path, hpath⟩⟩

end SymmetricDifference

/-! ### 4. Bipartite Blocking Configurations and Non-Realizability -/

section BipartiteBlocking

/-- A *bipartite blocking configuration* for `(G', F)` with respect to `(u_p, w_q)` consists of
partitions `U = {u_p} ⊔ XU ⊔ YU ⊔ RU` and
`W = {w_q} ⊔ XW ⊔ YW ⊔ RW` satisfying:
(a) every chord in `XU × XW` is an edge of `G'`;
(b) every chord in `(XU × RW) ∪ (RU × XW)` is an edge of `G'`;
(c) every chord in `YU × YW` is a non-edge of `G'`;
(d) every chord in `(YU × RW) ∪ (RU × YW)` is a non-edge of `G'`;
(e) `Γ_{G'}(u_p) ⊆ XW` and `Γ_{G'}(w_q) ⊆ XU`. -/
@[ext]
structure BipartiteBlockingConfig {U W : Type*} (G' : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) where
  /-- Left-class block `X'_U` adjacent to `w_q` and joined to `X'_W ∪ R'_W`. -/
  XU : Finset U
  /-- Left-class block `Y'_U` non-adjacent across `Y'_W ∪ R'_W`. -/
  YU : Finset U
  /-- Left-class remainder block `R'_U`. -/
  RU : Finset U
  /-- Right-class block `X'_W` adjacent to `u_p` and joined to `X'_U ∪ R'_U`. -/
  XW : Finset W
  /-- Right-class block `Y'_W` non-adjacent across `Y'_U ∪ R'_U`. -/
  YW : Finset W
  /-- Right-class remainder block `R'_W`. -/
  RW : Finset W
  /-- `u_p ∉ XU`. -/
  up_notMem_XU : u_p ∉ XU
  /-- `u_p ∉ YU`. -/
  up_notMem_YU : u_p ∉ YU
  /-- `u_p ∉ RU`. -/
  up_notMem_RU : u_p ∉ RU
  /-- `XU` and `YU` are disjoint. -/
  disjoint_XU_YU : Disjoint XU YU
  /-- `XU` and `RU` are disjoint. -/
  disjoint_XU_RU : Disjoint XU RU
  /-- `YU` and `RU` are disjoint. -/
  disjoint_YU_RU : Disjoint YU RU
  /-- Every `u : U` lies in `{u_p} ∪ XU ∪ YU ∪ RU`. -/
  cover_U : ∀ u : U, u = u_p ∨ u ∈ XU ∨ u ∈ YU ∨ u ∈ RU
  /-- `w_q ∉ XW`. -/
  wq_notMem_XW : w_q ∉ XW
  /-- `w_q ∉ YW`. -/
  wq_notMem_YW : w_q ∉ YW
  /-- `w_q ∉ RW`. -/
  wq_notMem_RW : w_q ∉ RW
  /-- `XW` and `YW` are disjoint. -/
  disjoint_XW_YW : Disjoint XW YW
  /-- `XW` and `RW` are disjoint. -/
  disjoint_XW_RW : Disjoint XW RW
  /-- `YW` and `RW` are disjoint. -/
  disjoint_YW_RW : Disjoint YW RW
  /-- Every `w : W` lies in `{w_q} ∪ XW ∪ YW ∪ RW`. -/
  cover_W : ∀ w : W, w = w_q ∨ w ∈ XW ∨ w ∈ YW ∨ w ∈ RW
  /-- Condition (a): every chord in `XU × XW` is an edge of `G'`. -/
  adj_XU_XW : ∀ ⦃u : U⦄ ⦃w : W⦄, u ∈ XU → w ∈ XW → (u, w) ∈ chords F → G'.Adj (.inl u) (.inr w)
  /-- Condition (b), first part: every chord in `XU × RW` is an edge of `G'`. -/
  adj_XU_RW : ∀ ⦃u : U⦄ ⦃w : W⦄, u ∈ XU → w ∈ RW → (u, w) ∈ chords F → G'.Adj (.inl u) (.inr w)
  /-- Condition (b), second part: every chord in `RU × XW` is an edge of `G'`. -/
  adj_RU_XW : ∀ ⦃u : U⦄ ⦃w : W⦄, u ∈ RU → w ∈ XW → (u, w) ∈ chords F → G'.Adj (.inl u) (.inr w)
  /-- Condition (c): every chord in `YU × YW` is a non-edge of `G'`. -/
  nonEdge_YU_YW : ∀ ⦃u : U⦄ ⦃w : W⦄, u ∈ YU → w ∈ YW → (u, w) ∈ chords F → IsNonEdge G' F u w
  /-- Condition (d), first part: every chord in `YU × RW` is a non-edge of `G'`. -/
  nonEdge_YU_RW : ∀ ⦃u : U⦄ ⦃w : W⦄, u ∈ YU → w ∈ RW → (u, w) ∈ chords F → IsNonEdge G' F u w
  /-- Condition (d), second part: every chord in `RU × YW` is a non-edge of `G'`. -/
  nonEdge_RU_YW : ∀ ⦃u : U⦄ ⦃w : W⦄, u ∈ RU → w ∈ YW → (u, w) ∈ chords F → IsNonEdge G' F u w
  /-- Condition (e), first part: `Γ_{G'}(u_p) ⊆ XW`. -/
  neighbor_up_subset_XW : ∀ ⦃w : W⦄, G'.Adj (.inl u_p) (.inr w) → w ∈ XW
  /-- Condition (e), second part: `Γ_{G'}(w_q) ⊆ XU`. -/
  neighbor_wq_subset_XU : ∀ ⦃u : U⦄, G'.Adj (.inl u) (.inr w_q) → u ∈ XU

/-- Predicate asserting that `(G', F)` admits a bipartite blocking configuration with respect to
`(u_p, w_q)`. -/
def HasBipartiteBlocking {U W : Type*} (G' : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) : Prop :=
  Nonempty (BipartiteBlockingConfig G' F u_p w_q)

/-- Definitional unfolding of `HasBipartiteBlocking`. -/
lemma hasBipartiteBlocking_def {U W : Type*} (G' : SimpleGraph (U ⊕ W)) (F : Set (U × W))
    (u_p : U) (w_q : W) :
    HasBipartiteBlocking G' F u_p w_q ↔ Nonempty (BipartiteBlockingConfig G' F u_p w_q) :=
  Iff.rfl

namespace BipartiteBlockingConfig
section Helpers
variable {U W : Type*} {G' : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q : W}

theorem ne_up_of_mem_XU (cfg : BipartiteBlockingConfig G' F u_p w_q) {u : U}
    (hu : u ∈ cfg.XU) : u ≠ u_p :=
  fun h ↦ cfg.up_notMem_XU (h ▸ hu)

theorem ne_up_of_mem_YU (cfg : BipartiteBlockingConfig G' F u_p w_q) {u : U}
    (hu : u ∈ cfg.YU) : u ≠ u_p :=
  fun h ↦ cfg.up_notMem_YU (h ▸ hu)

theorem ne_up_of_mem_RU (cfg : BipartiteBlockingConfig G' F u_p w_q) {u : U}
    (hu : u ∈ cfg.RU) : u ≠ u_p :=
  fun h ↦ cfg.up_notMem_RU (h ▸ hu)

theorem ne_wq_of_mem_XW (cfg : BipartiteBlockingConfig G' F u_p w_q) {w : W}
    (hw : w ∈ cfg.XW) : w ≠ w_q :=
  fun h ↦ cfg.wq_notMem_XW (h ▸ hw)

theorem ne_wq_of_mem_YW (cfg : BipartiteBlockingConfig G' F u_p w_q) {w : W}
    (hw : w ∈ cfg.YW) : w ≠ w_q :=
  fun h ↦ cfg.wq_notMem_YW (h ▸ hw)

theorem ne_wq_of_mem_RW (cfg : BipartiteBlockingConfig G' F u_p w_q) {w : W}
    (hw : w ∈ cfg.RW) : w ≠ w_q :=
  fun h ↦ cfg.wq_notMem_RW (h ▸ hw)

theorem notMem_YU_of_mem_XU (cfg : BipartiteBlockingConfig G' F u_p w_q) {u : U}
    (hu : u ∈ cfg.XU) : u ∉ cfg.YU :=
  Finset.disjoint_left.mp cfg.disjoint_XU_YU hu

theorem notMem_RU_of_mem_XU (cfg : BipartiteBlockingConfig G' F u_p w_q) {u : U}
    (hu : u ∈ cfg.XU) : u ∉ cfg.RU :=
  Finset.disjoint_left.mp cfg.disjoint_XU_RU hu

theorem notMem_XU_of_mem_YU (cfg : BipartiteBlockingConfig G' F u_p w_q) {u : U}
    (hu : u ∈ cfg.YU) : u ∉ cfg.XU :=
  Finset.disjoint_right.mp cfg.disjoint_XU_YU hu

theorem notMem_RU_of_mem_YU (cfg : BipartiteBlockingConfig G' F u_p w_q) {u : U}
    (hu : u ∈ cfg.YU) : u ∉ cfg.RU :=
  Finset.disjoint_left.mp cfg.disjoint_YU_RU hu

theorem notMem_XW_of_mem_YW (cfg : BipartiteBlockingConfig G' F u_p w_q) {w : W}
    (hw : w ∈ cfg.YW) : w ∉ cfg.XW :=
  Finset.disjoint_right.mp cfg.disjoint_XW_YW hw

theorem notMem_XW_of_mem_RW (cfg : BipartiteBlockingConfig G' F u_p w_q) {w : W}
    (hw : w ∈ cfg.RW) : w ∉ cfg.XW :=
  Finset.disjoint_right.mp cfg.disjoint_XW_RW hw

theorem not_adj_YU_YW (cfg : BipartiteBlockingConfig G' F u_p w_q)
    (hG' : IsFFreeBipartite G' F) {u : U} {w : W}
    (hu : u ∈ cfg.YU) (hw : w ∈ cfg.YW) : ¬ G'.Adj (.inl u) (.inr w) := by
  by_cases hF : (u, w) ∈ F
  · exact hG'.not_adj_of_mem hF
  · exact (cfg.nonEdge_YU_YW hu hw ((mem_chords_iff).mpr hF)).not_adj

theorem not_adj_YU_RW (cfg : BipartiteBlockingConfig G' F u_p w_q)
    (hG' : IsFFreeBipartite G' F) {u : U} {w : W}
    (hu : u ∈ cfg.YU) (hw : w ∈ cfg.RW) : ¬ G'.Adj (.inl u) (.inr w) := by
  by_cases hF : (u, w) ∈ F
  · exact hG'.not_adj_of_mem hF
  · exact (cfg.nonEdge_YU_RW hu hw ((mem_chords_iff).mpr hF)).not_adj

theorem not_adj_RU_YW (cfg : BipartiteBlockingConfig G' F u_p w_q)
    (hG' : IsFFreeBipartite G' F) {u : U} {w : W}
    (hu : u ∈ cfg.RU) (hw : w ∈ cfg.YW) : ¬ G'.Adj (.inl u) (.inr w) := by
  by_cases hF : (u, w) ∈ F
  · exact hG'.not_adj_of_mem hF
  · exact (cfg.nonEdge_RU_YW hu hw ((mem_chords_iff).mpr hF)).not_adj

/-- Key forward blocking invariant: if `u ∈ {u_p} ∪ YU` and
`G'.Adj (.inl u) (.inr w)`, then `w ∈ XW`. -/
theorem mem_XW_of_adj_of_mem_up_or_YU (cfg : BipartiteBlockingConfig G' F u_p w_q)
    (hG' : IsFFreeBipartite G' F) {u : U} {w : W}
    (hu : u = u_p ∨ u ∈ cfg.YU) (hadj : G'.Adj (.inl u) (.inr w)) : w ∈ cfg.XW := by
  rcases hu with rfl | hu_YU
  · exact cfg.neighbor_up_subset_XW hadj
  · rcases cfg.cover_W w with rfl | hw_XW | hw_YW | hw_RW
    · exact absurd (cfg.neighbor_wq_subset_XU hadj) (cfg.notMem_XU_of_mem_YU hu_YU)
    · exact hw_XW
    · exact absurd hadj (cfg.not_adj_YU_YW hG' hu_YU hw_YW)
    · exact absurd hadj (cfg.not_adj_YU_RW hG' hu_YU hw_RW)

/-- Key backward blocking invariant: if `w ∈ XW` and
`IsNonEdge G' F u w`, then `u ∈ {u_p} ∪ YU`. -/
theorem mem_up_or_YU_of_isNonEdge_of_mem_XW (cfg : BipartiteBlockingConfig G' F u_p w_q)
    {u : U} {w : W} (hw : w ∈ cfg.XW) (hne : IsNonEdge G' F u w) : u = u_p ∨ u ∈ cfg.YU := by
  rcases cfg.cover_U u with rfl | hu_XU | hu_YU | hu_RU
  · exact .inl rfl
  · exact absurd (cfg.adj_XU_XW hu_XU hw hne.mem_chords) hne.not_adj
  · exact .inr hu_YU
  · exact absurd (cfg.adj_RU_XW hu_RU hw hne.mem_chords) hne.not_adj

/-- Along any edge-abundant alternating walk starting at `{u_p} ∪ YU`, every edge step lands in
`XW`, and hence no edge-abundant alternating trail in `(G', F)` can run from `u_p` to `w_q`. -/
theorem not_isEdgeAbundantAltTrail (cfg : BipartiteBlockingConfig G' F u_p w_q)
    (hG' : IsFFreeBipartite G' F) (pairs : List (U × W)) :
    ¬ IsEdgeAbundantAltTrail G' F u_p w_q pairs := by
  intro htrail
  have hind : ∀ (l : List (U × W)), l ≠ [] →
      (∀ p ∈ l, G'.Adj (.inl p.1) (.inr p.2)) →
      l.IsChain (fun a b ↦ IsNonEdge G' F b.1 a.2) →
      ((l.head?.map Prod.fst).elim False fun u ↦ u = u_p ∨ u ∈ cfg.YU) →
      (l.getLast?.map Prod.snd).elim False fun w ↦ w ∈ cfg.XW := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons a t ih =>
      intro _ hadj hchain hstart
      simp only [List.head?_cons, Option.map_some, Option.elim_some] at hstart
      have ha_adj : G'.Adj (.inl a.1) (.inr a.2) := hadj a List.mem_cons_self
      have ha_XW : a.2 ∈ cfg.XW := cfg.mem_XW_of_adj_of_mem_up_or_YU hG' hstart ha_adj
      cases t with
      | nil =>
        simpa using ha_XW
      | cons b t' =>
        have hne_t : b :: t' ≠ [] := List.cons_ne_nil _ _
        have hlast_eq : (a :: b :: t').getLast? = (b :: t').getLast? := by simp
        rw [hlast_eq]
        refine ih hne_t (fun p hp ↦ hadj p (List.mem_cons_of_mem a hp))
          (List.isChain_cons.mp hchain).2 ?_
        have hnon : IsNonEdge G' F b.1 a.2 := (List.isChain_cons_cons.mp hchain).1
        simpa using cfg.mem_up_or_YU_of_isNonEdge_of_mem_XW ha_XW hnon
  have hstart : (pairs.head?.map Prod.fst).elim False fun u ↦ u = u_p ∨ u ∈ cfg.YU := by
    rw [htrail.2.1]; exact .inl rfl
  have hend := hind pairs htrail.ne_nil htrail.2.2.2.1 htrail.isChain hstart
  rw [htrail.2.2.1] at hend
  exact cfg.wq_notMem_XW hend

end Helpers
end BipartiteBlockingConfig

/-- **Non-realizability from a bipartite blocking configuration**: if `(G', F)` is an `F`-free
bipartite graph on finite vertex classes `(U, W)` with bidegree `(perturbSeq C u_p, perturbSeq D
w_q)` admitting a bipartite blocking configuration with respect to `u_p` and `w_q`, then `(C, D,
F)` has no `F`-free bipartite realization. -/
theorem not_isFFreeGraphic_of_hasBipartiteBlocking {U W : Type*} [Finite U] [Finite W]
    [DecidableEq U] [DecidableEq W]
    {G' : SimpleGraph (U ⊕ W)} {F : Set (U × W)} {u_p : U} {w_q : W}
    {C : U → ℕ} {D : W → ℕ}
    (hG' : IsFFreeBipartite G' F)
    (hblock : HasBipartiteBlocking G' F u_p w_q)
    (hleft : leftDeg G' = perturbSeq C u_p)
    (hright : rightDeg G' = perturbSeq D w_q) :
    ¬ IsFFreeGraphic C D F := by
  intro hCD
  rw [isFFreeGraphic_iff] at hCD
  obtain ⟨H, hH, hH_left, hH_right⟩ := hCD
  have hl : leftDeg G' = perturbSeq (leftDeg H) u_p := by rw [hleft, hH_left]
  have hr : rightDeg G' = perturbSeq (rightDeg H) w_q := by rw [hright, hH_right]
  obtain ⟨pairs, htrail, -, -⟩ := exists_altTrail_of_perturbSeq hG' hH hl hr
  obtain ⟨cfg⟩ := hblock
  exact cfg.not_isEdgeAbundantAltTrail hG' pairs htrail

end BipartiteBlocking

end Papers.arxiv_2610_35777
