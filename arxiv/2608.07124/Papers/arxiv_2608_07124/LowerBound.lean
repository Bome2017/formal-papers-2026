module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Martin Schirneck, "Near-Optimal Replacement Path Coverings", arXiv:2608.07124,
   https://arxiv.org/abs/2608.07124. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Layered
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2608_07124.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacement Path Coverings: Layered Graph Lower Bound

Formalization of Section 3 and Subsection 3.1 (Lemmas 4, 5, and 6: `\label{lemma:weight-order}`)
of Bilò, Choudhary, Cohen, and Schirneck,
*Near-Optimal Replacement Path Coverings* (`arXiv:2608.07124`).

For integers `L ≥ 2` and `f ≥ 1`, we construct the `(L + 1)`-layer weighted directed graph `G`
using `Cslib.LayeredDigraph` from `CslibFrontier.Foundations.Combinatorics.Digraph.Layered`:
* layer `0`: source `s`;
* internal layers `1, ..., L - 1`: `f + 1` vertices `a_{i, 0}, ..., a_{i, f}` each;
* layer `L`: target `t`;
* edges connect `s` to layer `1`, `a_{i, j}` to `a_{i + 1, k}` for `j ≤ k`, and layer `L - 1`
  to `t`, with in-edges of `a_{i, j}` weighted `j · (f + 1)^(L - 1 - i)` and edges into `t`
  weighted `0`.

## Main definitions

* `Papers.arxiv_2608_07124.LowerVertex`: vertex type of the layered lower-bound graph.
* `Papers.arxiv_2608_07124.lowerLayeredDigraph`: the layered graph as a `Cslib.LayeredDigraph`.
* `Papers.arxiv_2608_07124.lowerWeightedDigraph`: the weighted directed graph `G`.
* `Papers.arxiv_2608_07124.LevelSeq`: non-decreasing level sequences `Fin (L - 1) →o Fin (f + 1)`.
* `Papers.arxiv_2608_07124.PathLexLt`: strict lexicographic order on `s`-`t` paths.
* `Papers.arxiv_2608_07124.failureSet`: the failure set `F_P` of size at most `f` isolating `P`.

## Main results

* `Papers.arxiv_2608_07124.stPathEquivLevelSeq`: bijection between `s`-`t` paths and
  non-decreasing level sequences.
* `Papers.arxiv_2608_07124.weight_strictMono_lex`: Lemma 4.
* `Papers.arxiv_2608_07124.unique_shortest_path_in_deleteEdges`: Lemma 5.
* `Papers.arxiv_2608_07124.card_stPaths`,
  `Papers.arxiv_2608_07124.rpc_distinct_paths_distinct_subgraphs`,
  `Papers.arxiv_2608_07124.rpc_card_ge_choose`: Lemma 6.
-/

public section

namespace Papers.arxiv_2608_07124

section LayeredGraphConstruction

/-- Vertices of the `(L + 1)`-layer lower-bound graph: source `s` at layer `0`,
internal vertices `a_{i, j}` (`0 ≤ i < L - 1`, `0 ≤ j ≤ f`) at layer `i + 1`,
and target `t` at layer `L`. -/
inductive LowerVertex (L f : ℕ) : Type
  | source : LowerVertex L f
  | inner : Fin (L - 1) → Fin (f + 1) → LowerVertex L f
  | target : LowerVertex L f
  deriving DecidableEq

/-- Equivalence classifying `LowerVertex L f` into source, internal grid, and target. -/
def lowerVertexEquiv (L f : ℕ) :
    LowerVertex L f ≃ Unit ⊕ (Fin (L - 1) × Fin (f + 1)) ⊕ Unit where
  toFun
    | .source => Sum.inl ()
    | .inner i j => Sum.inr (Sum.inl (i, j))
    | .target => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl () => .source
    | Sum.inr (Sum.inl (i, j)) => .inner i j
    | Sum.inr (Sum.inr ()) => .target
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨i, j⟩ | ⟨⟩ <;> rfl

/-- Finite type instance on `LowerVertex L f`. -/
instance instFintypeLowerVertex (L f : ℕ) : Fintype (LowerVertex L f) :=
  Fintype.ofEquiv _ (lowerVertexEquiv L f).symm

/-- Number of vertices in the lower-bound graph is `2 + (L - 1) * (f + 1)`. -/
theorem card_lowerVertex (L f : ℕ) :
    Fintype.card (LowerVertex L f) = 2 + (L - 1) * (f + 1) := by
  rw [Fintype.card_congr (lowerVertexEquiv L f)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Layer index of each vertex in `LowerVertex L f`. -/
@[expose] def lowerLayer (L f : ℕ) : LowerVertex L f → ℕ
  | .source => 0
  | .inner i _ => i.val + 1
  | .target => L

/-- Directed adjacency relation of the Section 3 lower-bound graph. -/
@[expose] def lowerAdj (L f : ℕ) : LowerVertex L f → LowerVertex L f → Prop
  | .source, .inner i _ => i.val = 0
  | .inner i j, .inner i' k => i'.val = i.val + 1 ∧ j ≤ k
  | .inner i _, .target => i.val + 2 = L
  | _, _ => False

/-- Decidability of `lowerAdj L f`. -/
instance instDecidableRelLowerAdj (L f : ℕ) : DecidableRel (lowerAdj L f) := by
  intro u v
  cases u <;> cases v <;> unfold lowerAdj <;> infer_instance

/-- The Section 3 lower-bound graph as a `Cslib.LayeredDigraph`. -/
@[expose] def lowerLayeredDigraph (L f : ℕ) :
    Cslib.LayeredDigraph (LowerVertex L f) where
  Adj := lowerAdj L f
  layer := lowerLayer L f
  layer_adj := by
    intro a b hab
    cases a <;> cases b <;> simp only [lowerAdj, lowerLayer] at hab ⊢ <;> omega

/-- Target-vertex weight `j · (f + 1)^(L - 1 - i_paper)` on internal vertices and `0` on `s, t`. -/
@[expose] noncomputable def lowerVertexWeight (L f : ℕ) : LowerVertex L f → ℝ
  | .source => 0
  | .inner i j => (j.val : ℝ) * ((f + 1 : ℝ) ^ (L - 2 - i.val))
  | .target => 0

/-- The Section 3 weighted directed graph `G`. -/
@[expose] noncomputable def lowerWeightedDigraph (L f : ℕ) :
    WeightedDigraph (LowerVertex L f) where
  toDigraph := (lowerLayeredDigraph L f).toDigraph
  weight _ v := lowerVertexWeight L f v

/-- Every edge weight in `lowerWeightedDigraph L f` is nonnegative. -/
theorem lowerWeightedDigraph_weight_nonneg (L f : ℕ)
    (u v : LowerVertex L f) : 0 ≤ (lowerWeightedDigraph L f).weight u v := by
  cases v with
  | source => exact le_rfl
  | inner i j =>
    change 0 ≤ (j.val : ℝ) * ((f + 1 : ℝ) ^ (L - 2 - i.val))
    positivity
  | target => exact le_rfl

/-- Every path in a `Cslib.LayeredDigraph` is simple (its vertex list has no duplicates). -/
theorem layeredPath_nodup {V : Type*} {G : Cslib.LayeredDigraph V} {a b : V}
    (p : G.Path a b) : p.vertices.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  ext
  have hlayer := congrArg G.layer hij
  dsimp only at hlayer
  rw [p.layer_getElem_vertices i hi, p.layer_getElem_vertices j hj] at hlayer
  change i = j
  omega

/-- Every `s`-`t` path in `lowerWeightedDigraph L f` has exactly `L` edges. -/
theorem lowerSTPath_length {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) :
    p.length = L := by
  have h := Cslib.LayeredDigraph.Path.layer_end (G := lowerLayeredDigraph L f) p
  change L = 0 + p.length at h
  omega

/-- Every `s`-`t` path in `lowerWeightedDigraph L f` has vertex list of length `L + 1`. -/
theorem lowerSTPath_vertices_length {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) :
    p.vertices.length = L + 1 := by
  have h : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length _ (digraphToQuiver (lowerWeightedDigraph L f).toDigraph) _ _ p
  rw [h, lowerSTPath_length p]

/-- Every `s`-`t` path in `lowerWeightedDigraph L f` is a simple path. -/
theorem lowerSTPath_nodup {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) :
    p.vertices.Nodup :=
  layeredPath_nodup (G := lowerLayeredDigraph L f) p

/-- For any quiver path with target-only edge weights `w _ v = g v`, total path weight equals the
sum of `g` over `p.vertices.tail`. -/
private theorem quiverPathWeight_target_eq_sum_tail {V : Type*} [Quiver V] (g : V → ℝ)
    {s t : V} (p : Quiver.Path s t) :
    quiverPathWeight (fun _ v => g v) p = (p.vertices.tail.map g).sum := by
  induction p with
  | nil => simp [Quiver.Path.vertices]
  | cons p e ih =>
    rename_i b c
    rw [quiverPathWeight_cons, ih, Quiver.Path.vertices_cons, List.concat_eq_append,
      List.tail_append_of_ne_nil p.vertices_ne_nil, List.map_append, List.sum_append]
    simp

/-- When the target vertex has weight `0`, the total weight of a nontrivial path in a layered
digraph equals `Cslib.LayeredDigraph.Path.internalWeight`. -/
private theorem layeredPath_weight_eq_internalWeight {V : Type*} {G : Cslib.LayeredDigraph V}
    (g : V → ℝ) {a b : V} (hb : g b = 0) (hab : G.layer a < G.layer b) (p : G.Path a b) :
    pathWeight (G := G.toDigraph) (fun _ v => g v) p = p.internalWeight g := by
  have hdl_ne : p.vertices.dropLast ≠ [] := by
    apply List.ne_nil_of_length_pos
    have hlen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V G.toQuiver a b p
    have hend := p.layer_end
    rw [List.length_dropLast, hlen]
    omega
  have happ : p.vertices = p.vertices.dropLast ++ [b] :=
    (@Quiver.Path.dropLast_append_end_eq V G.toQuiver a b p).symm
  have htail : pathWeight (G := G.toDigraph) (fun _ v => g v) p = (p.vertices.tail.map g).sum :=
    @quiverPathWeight_target_eq_sum_tail V G.toQuiver g a b p
  rw [htail, happ, List.tail_append_of_ne_nil hdl_ne, List.map_append, List.sum_append]
  simp [Cslib.LayeredDigraph.Path.internalWeight, Cslib.LayeredDigraph.Path.internalVertices, hb]

end LayeredGraphConstruction

section LevelSequences

/-- Non-decreasing level sequences `0 ≤ j_1 ≤ ... ≤ j_{L - 1} ≤ f`. -/
abbrev LevelSeq (L f : ℕ) := Fin (L - 1) →o Fin (f + 1)

/-- Finite type instance on non-decreasing level sequences `LevelSeq L f`. -/
noncomputable instance instFintypeLevelSeq (L f : ℕ) : Fintype (LevelSeq L f) := by
  classical
  let e : LevelSeq L f ≃ {g : Fin (L - 1) → Fin (f + 1) // Monotone g} :=
    { toFun := fun ℓ => ⟨ℓ.toFun, ℓ.monotone'⟩
      invFun := fun g => ⟨g.1, g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- At layer `i + 1`, the unique vertex visited by an `s`-`t` path `p` is an internal vertex at
layer index `i`. -/
private theorem vertexAtLayer_is_inner {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target)
    (i : Fin (L - 1)) :
    ∃ j : Fin (f + 1),
      Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f) p (i.val + 1) =
        .inner i j := by
  have hu := Cslib.LayeredDigraph.Path.existsUnique_vertex (G := lowerLayeredDigraph L f) p
    (k := i.val + 1) (by change 0 ≤ i.val + 1; omega) (by change i.val + 1 ≤ L; omega)
  obtain ⟨v, ⟨hvmem, hvlayer⟩, _⟩ := hu
  have hval : Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f) p
      (i.val + 1) = v :=
    Cslib.LayeredDigraph.Path.vertexAtLayer_eq (G := lowerLayeredDigraph L f) p hvmem hvlayer
  rw [hval]
  cases v with
  | source =>
    change 0 = i.val + 1 at hvlayer
    omega
  | target =>
    change L = i.val + 1 at hvlayer
    omega
  | inner i' j =>
    change i'.val + 1 = i.val + 1 at hvlayer
    have hi : i' = i := Fin.ext (by omega)
    subst hi
    exact ⟨j, rfl⟩

/-- Consecutive vertices in `p.vertices` are adjacent in `G`. -/
private theorem adj_getElem_vertices {V : Type*} {G : Digraph V} {s t : V}
    (p : DigraphPath G s t) {k : ℕ} (hk : k + 1 < p.vertices.length) :
    G.Adj (p.vertices[k]'(by omega)) (p.vertices[k + 1]'hk) := by
  let _ := digraphToQuiver G
  induction p with
  | nil => simp at hk
  | cons p e ih =>
    rename_i b c
    have hcons : (p.cons e).vertices = p.vertices ++ [c] := by
      rw [Quiver.Path.vertices_cons, List.concat_eq_append]
    have hlen : (p.cons e).vertices.length = p.vertices.length + 1 := by
      rw [hcons, List.length_append, List.length_singleton]
    have hk' : k + 1 < p.vertices.length + 1 := by simpa [hlen] using hk
    by_cases hlt : k + 1 < p.vertices.length
    · have h1 : (p.cons e).vertices[k]'(by omega) = p.vertices[k]'(by omega) := by
        rw [List.getElem_of_eq hcons (by omega), List.getElem_append_left (by omega)]
      have h2 : (p.cons e).vertices[k + 1]'hk = p.vertices[k + 1]'hlt := by
        rw [List.getElem_of_eq hcons (by omega), List.getElem_append_left hlt]
      rw [h1, h2]
      exact ih hlt
    · have hkeq : k + 1 = p.vertices.length := by omega
      have hk_last : k = p.vertices.length - 1 := by omega
      have hpos : 0 < p.vertices.length := List.length_pos_of_ne_nil p.vertices_ne_nil
      have h1 : (p.cons e).vertices[k]'(by omega) = b := by
        rw [List.getElem_of_eq hcons (by omega), List.getElem_append_left (by omega)]
        have hlast := quiverPath_vertices_getLast? p
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        simpa [hk_last] using Option.some.inj hlast
      have h2 : (p.cons e).vertices[k + 1]'hk = c := by
        rw [List.getElem_of_eq hcons (by omega), List.getElem_append_right (by omega)]
        simp [hkeq]
      rw [h1, h2]
      exact e.down

/-- Every edge between consecutive vertices of `p` belongs to `pathEdges p`. -/
private theorem getElem_pair_mem_pathEdges {V : Type*} {G : Digraph V} {s t : V}
    (p : DigraphPath G s t) {k : ℕ} (hk : k + 1 < p.vertices.length) :
    (p.vertices[k]'(by omega), p.vertices[k + 1]'hk) ∈ pathEdges p := by
  let _ := digraphToQuiver G
  induction p with
  | nil => simp at hk
  | cons p e ih =>
    rename_i b c
    have hcons : (p.cons e).vertices = p.vertices ++ [c] := by
      rw [Quiver.Path.vertices_cons, List.concat_eq_append]
    have hlen : (p.cons e).vertices.length = p.vertices.length + 1 := by
      rw [hcons, List.length_append, List.length_singleton]
    have hk' : k + 1 < p.vertices.length + 1 := by simpa [hlen] using hk
    by_cases hlt : k + 1 < p.vertices.length
    · have h1 : (p.cons e).vertices[k]'(by omega) = p.vertices[k]'(by omega) := by
        rw [List.getElem_of_eq hcons (by omega), List.getElem_append_left (by omega)]
      have h2 : (p.cons e).vertices[k + 1]'hk = p.vertices[k + 1]'hlt := by
        rw [List.getElem_of_eq hcons (by omega), List.getElem_append_left hlt]
      rw [h1, h2]
      exact List.mem_cons_of_mem _ (ih hlt)
    · have hkeq : k + 1 = p.vertices.length := by omega
      have hk_last : k = p.vertices.length - 1 := by omega
      have hpos : 0 < p.vertices.length := List.length_pos_of_ne_nil p.vertices_ne_nil
      have h1 : (p.cons e).vertices[k]'(by omega) = b := by
        rw [List.getElem_of_eq hcons (by omega), List.getElem_append_left (by omega)]
        have hlast := quiverPath_vertices_getLast? p
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        simpa [hk_last] using Option.some.inj hlast
      have h2 : (p.cons e).vertices[k + 1]'hk = c := by
        rw [List.getElem_of_eq hcons (by omega), List.getElem_append_right (by omega)]
        simp [hkeq]
      rw [h1, h2]
      exact List.mem_cons_self

/-- Extract the level at internal layer `i` from an `s`-`t` path `p`. -/
noncomputable def levelAt {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target)
    (i : Fin (L - 1)) : Fin (f + 1) :=
  (vertexAtLayer_is_inner p i).choose

/-- At layer `i + 1`, `p.vertexAtLayer (i + 1)` equals `.inner i (levelAt p i)`. -/
theorem vertexAtLayer_eq_inner_levelAt {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target)
    (i : Fin (L - 1)) :
    Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f) p (i.val + 1) =
      .inner i (levelAt p i) :=
  (vertexAtLayer_is_inner p i).choose_spec

/-- The `k`-th vertex of `p.vertices` equals `p.vertexAtLayer k` for `k ≤ L`. -/
private theorem getElem_vertices_eq_vertexAtLayer {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target)
    {k : ℕ} (hk : k < p.vertices.length) :
    p.vertices[k]'hk =
      Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f) p k := by
  change p.vertices[k]'hk = p.vertices[k - 0]?.getD LowerVertex.source
  simp only [Nat.sub_zero, List.getElem?_eq_getElem hk, Option.getD_some]

/-- The level sequence extracted from any `s`-`t` path `p` is non-decreasing. -/
noncomputable def levelSeqOfPath {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) : LevelSeq L f where
  toFun := levelAt p
  monotone' := by
    have hstep : ∀ i : ℕ, (hi : i + 1 < L - 1) →
        levelAt p ⟨i, by omega⟩ ≤ levelAt p ⟨i + 1, hi⟩ := by
      intro i hi
      have hlen : p.vertices.length = L + 1 := lowerSTPath_vertices_length p
      have hadj := adj_getElem_vertices p (k := i + 1) (by omega)
      rw [getElem_vertices_eq_vertexAtLayer p (k := i + 1) (by omega),
        getElem_vertices_eq_vertexAtLayer p (k := i + 2) (by omega)] at hadj
      have h1 := vertexAtLayer_eq_inner_levelAt p ⟨i, by omega⟩
      have h2 := vertexAtLayer_eq_inner_levelAt p ⟨i + 1, hi⟩
      rw [h1, h2] at hadj
      exact hadj.2
    intro a b hab
    have hind : ∀ d : ℕ, (hd : a.val + d < L - 1) →
        levelAt p a ≤ levelAt p ⟨a.val + d, hd⟩ := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hstep (a.val + d) hd)
    have hdiff : a.val + (b.val - a.val) = b.val := by omega
    have h := hind (b.val - a.val) (by omega)
    convert h using 2
    exact Fin.ext hdiff.symm

/-- Build the prefix path from `source` to `.inner ⟨k, hk⟩ (ℓ ⟨k, hk⟩)`. -/
def prefixPathOfLevelSeq {L f : ℕ} (ℓ : LevelSeq L f) :
    (k : ℕ) → (hk : k < L - 1) →
      DigraphPath (lowerWeightedDigraph L f).toDigraph
        LowerVertex.source (LowerVertex.inner ⟨k, hk⟩ (ℓ ⟨k, hk⟩))
  | 0, hk =>
    @Quiver.Path.cons _ (digraphToQuiver (lowerWeightedDigraph L f).toDigraph)
      LowerVertex.source LowerVertex.source (LowerVertex.inner ⟨0, hk⟩ (ℓ ⟨0, hk⟩))
      (@Quiver.Path.nil _ (digraphToQuiver (lowerWeightedDigraph L f).toDigraph) LowerVertex.source)
      ⟨rfl⟩
  | k + 1, hk =>
    @Quiver.Path.cons _ (digraphToQuiver (lowerWeightedDigraph L f).toDigraph)
      LowerVertex.source
      (LowerVertex.inner ⟨k, by omega⟩ (ℓ ⟨k, by omega⟩))
      (LowerVertex.inner ⟨k + 1, hk⟩ (ℓ ⟨k + 1, hk⟩))
      (prefixPathOfLevelSeq ℓ k (by omega))
      ⟨⟨rfl, ℓ.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))⟩⟩

/-- Construct the unique `s`-`t` path in `lowerWeightedDigraph L f` with level sequence `ℓ`. -/
def pathOfLevelSeq {L f : ℕ} (hL : 2 ≤ L) (ℓ : LevelSeq L f) :
    DigraphPath (lowerWeightedDigraph L f).toDigraph LowerVertex.source LowerVertex.target :=
  @Quiver.Path.cons _ (digraphToQuiver (lowerWeightedDigraph L f).toDigraph)
    LowerVertex.source
    (LowerVertex.inner ⟨L - 2, by omega⟩ (ℓ ⟨L - 2, by omega⟩))
    LowerVertex.target
    (prefixPathOfLevelSeq ℓ (L - 2) (by omega))
    ⟨by change (L - 2) + 2 = L; omega⟩

/-- The `m`-th internal vertex of `prefixPathOfLevelSeq ℓ k hk` (for `m ≤ k`) is
`.inner ⟨m, _⟩ (ℓ ⟨m, _⟩)`. -/
private theorem mem_vertices_prefixPath {L f : ℕ} (ℓ : LevelSeq L f) :
    ∀ (k : ℕ) (hk : k < L - 1) (m : ℕ) (hm : m ≤ k),
      LowerVertex.inner ⟨m, by omega⟩ (ℓ ⟨m, by omega⟩) ∈
        (prefixPathOfLevelSeq ℓ k hk).vertices
  | 0, hk, m, hm => by
    obtain rfl : m = 0 := by omega
    let _ := digraphToQuiver (lowerWeightedDigraph L f).toDigraph
    change LowerVertex.inner ⟨0, hk⟩ (ℓ ⟨0, hk⟩) ∈
      ((Quiver.Path.nil : Quiver.Path LowerVertex.source LowerVertex.source).cons
        (⟨rfl⟩ : LowerVertex.source ⟶ LowerVertex.inner ⟨0, hk⟩ (ℓ ⟨0, hk⟩))).vertices
    simp [Quiver.Path.vertices_cons]
  | k + 1, hk, m, hm => by
    let _ := digraphToQuiver (lowerWeightedDigraph L f).toDigraph
    by_cases hmk : m ≤ k
    · have hih := mem_vertices_prefixPath ℓ k (by omega) m hmk
      change LowerVertex.inner ⟨m, by omega⟩ (ℓ ⟨m, by omega⟩) ∈
        ((prefixPathOfLevelSeq ℓ k (by omega)).cons _).vertices
      rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl hih
    · obtain rfl : m = k + 1 := by omega
      change LowerVertex.inner ⟨k + 1, hk⟩ (ℓ ⟨k + 1, hk⟩) ∈
        ((prefixPathOfLevelSeq ℓ k (by omega)).cons _).vertices
      rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
      exact Or.inr rfl

/-- Extracting the level sequence of `pathOfLevelSeq hL ℓ` recovers `ℓ`. -/
@[simp] theorem levelSeqOfPath_pathOfLevelSeq {L f : ℕ} (hL : 2 ≤ L) (ℓ : LevelSeq L f) :
    levelSeqOfPath (pathOfLevelSeq hL ℓ) = ℓ := by
  ext i
  have hmem : LowerVertex.inner i (ℓ i) ∈ (pathOfLevelSeq hL ℓ).vertices := by
    let _ := digraphToQuiver (lowerWeightedDigraph L f).toDigraph
    have hpre := mem_vertices_prefixPath ℓ (L - 2) (by omega) i.val (by omega)
    change LowerVertex.inner i (ℓ i) ∈ ((prefixPathOfLevelSeq ℓ (L - 2) (by omega)).cons _).vertices
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.mem_append]
    exact Or.inl (by convert hpre)
  have hvl : Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f)
      (pathOfLevelSeq hL ℓ) (i.val + 1) = LowerVertex.inner i (ℓ i) :=
    Cslib.LayeredDigraph.Path.vertexAtLayer_eq (G := lowerLayeredDigraph L f)
      (pathOfLevelSeq hL ℓ) hmem rfl
  have h2 := vertexAtLayer_eq_inner_levelAt (pathOfLevelSeq hL ℓ) i
  rw [hvl] at h2
  injection h2 with _ hj
  exact congrArg Fin.val hj.symm

/-- Reconstructing a path from its level sequence recovers the original `s`-`t` path. -/
@[simp] theorem pathOfLevelSeq_levelSeqOfPath {L f : ℕ} (hL : 2 ≤ L)
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) :
    pathOfLevelSeq hL (levelSeqOfPath p) = p := by
  apply digraphPath_eq_of_vertices_eq
  have hlen1 : (pathOfLevelSeq hL (levelSeqOfPath p)).vertices.length = L + 1 :=
    lowerSTPath_vertices_length _
  have hlen2 : p.vertices.length = L + 1 := lowerSTPath_vertices_length p
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  rw [getElem_vertices_eq_vertexAtLayer (pathOfLevelSeq hL (levelSeqOfPath p)) hk1,
    getElem_vertices_eq_vertexAtLayer p hk2]
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f)
        (pathOfLevelSeq hL (levelSeqOfPath p)) 0 = LowerVertex.source :=
      Cslib.LayeredDigraph.Path.vertexAtLayer_eq (G := lowerLayeredDigraph L f)
        (pathOfLevelSeq hL (levelSeqOfPath p))
        (@Quiver.Path.start_mem_vertices _ (digraphToQuiver _) _ _ _) rfl
    have h2 : Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f)
        p 0 = LowerVertex.source :=
      Cslib.LayeredDigraph.Path.vertexAtLayer_eq (G := lowerLayeredDigraph L f)
        p (@Quiver.Path.start_mem_vertices _ (digraphToQuiver _) _ _ _) rfl
    rw [h1, h2]
  · by_cases hkL : k = L
    · rw [hkL]
      have h1 : Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f)
          (pathOfLevelSeq hL (levelSeqOfPath p)) L = LowerVertex.target :=
        Cslib.LayeredDigraph.Path.vertexAtLayer_eq (G := lowerLayeredDigraph L f)
          (pathOfLevelSeq hL (levelSeqOfPath p))
          (@Quiver.Path.end_mem_vertices _ (digraphToQuiver _) _ _ _) rfl
      have h2 : Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f)
          p L = LowerVertex.target :=
        Cslib.LayeredDigraph.Path.vertexAtLayer_eq (G := lowerLayeredDigraph L f)
          p (@Quiver.Path.end_mem_vertices _ (digraphToQuiver _) _ _ _) rfl
      rw [h1, h2]
    · have hk_mid : k - 1 < L - 1 := by omega
      let i : Fin (L - 1) := ⟨k - 1, hk_mid⟩
      have hi_eq : i.val + 1 = k := by dsimp [i]; omega
      rw [← hi_eq, vertexAtLayer_eq_inner_levelAt (pathOfLevelSeq hL (levelSeqOfPath p)) i,
        vertexAtLayer_eq_inner_levelAt p i]
      have hseq := congrArg (fun ℓ => ℓ i) (levelSeqOfPath_pathOfLevelSeq hL (levelSeqOfPath p))
      change levelAt (pathOfLevelSeq hL (levelSeqOfPath p)) i = levelAt p i at hseq
      rw [hseq]

/-- Bijection between `s`-`t` paths in `lowerWeightedDigraph L f` and non-decreasing level
sequences `LevelSeq L f`. -/
noncomputable def stPathEquivLevelSeq (L f : ℕ) (hL : 2 ≤ L) :
    DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target ≃ LevelSeq L f where
  toFun := levelSeqOfPath
  invFun := pathOfLevelSeq hL
  left_inv := pathOfLevelSeq_levelSeqOfPath hL
  right_inv := levelSeqOfPath_pathOfLevelSeq hL

/-- Natural-number weight `∑_{i=0}^{L-2} j_i · (f + 1)^(L - 2 - i)` of a level sequence (its
base-`(f + 1)` integer value). -/
@[expose] def levelSeqWeight (L f : ℕ) (ℓ : LevelSeq L f) : ℕ :=
  ∑ i : Fin (L - 1), (ℓ i).val * (f + 1) ^ (L - 2 - i.val)

/-- The total weight of any `s`-`t` path `p` in `lowerWeightedDigraph L f` equals the
base-`(f + 1)` integer value `levelSeqWeight L f (levelSeqOfPath p)`. -/
theorem pathWeight_eq_levelSeqWeight {L f : ℕ} (hL : 2 ≤ L)
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) :
    pathWeight (lowerWeightedDigraph L f).weight p =
      (levelSeqWeight L f (levelSeqOfPath p) : ℝ) := by
  have h1 := layeredPath_weight_eq_internalWeight (G := lowerLayeredDigraph L f)
    (lowerVertexWeight L f) rfl (by change 0 < L; omega) p
  have h2 := Cslib.LayeredDigraph.Path.internalWeight_eq_sum_layers
    (G := lowerLayeredDigraph L f) (lowerVertexWeight L f) p
  change pathWeight (G := (lowerLayeredDigraph L f).toDigraph)
    (fun _ v => lowerVertexWeight L f v) p = _
  rw [h1, h2]
  change ∑ k ∈ Finset.Icc 1 (L - 1),
      lowerVertexWeight L f
        (Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f) p k) = _
  rw [levelSeqWeight, Nat.cast_sum]
  symm
  refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro i _
    rw [vertexAtLayer_eq_inner_levelAt p i]
    simp only [lowerVertexWeight, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rfl

end LevelSequences

section WeightOrderLemma

/-- Strict lexicographic order on non-decreasing level sequences. -/
def LevelSeqLexLt {L f : ℕ} (ℓ₁ ℓ₂ : LevelSeq L f) : Prop :=
  ∃ i : Fin (L - 1), (∀ m : Fin (L - 1), m < i → ℓ₁ m = ℓ₂ m) ∧ ℓ₁ i < ℓ₂ i

/-- Strict lexicographic order `≺` on `s`-`t` paths in `lowerWeightedDigraph L f`. -/
def PathLexLt {L f : ℕ}
    (p q : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) : Prop :=
  LevelSeqLexLt (levelSeqOfPath p) (levelSeqOfPath q)

/-- Trichotomy of strict lexicographic order on distinct level sequences. -/
theorem levelSeqLexLt_or_of_ne {L f : ℕ} {ℓ₁ ℓ₂ : LevelSeq L f} (hne : ℓ₁ ≠ ℓ₂) :
    LevelSeqLexLt ℓ₁ ℓ₂ ∨ LevelSeqLexLt ℓ₂ ℓ₁ := by
  let diff : Finset (Fin (L - 1)) := Finset.univ.filter (fun i => ℓ₁ i ≠ ℓ₂ i)
  have hne_diff : diff.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext i
    have hi : i ∉ diff := by simp [h]
    simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact congrArg Fin.val hi
  let iStar := diff.min' hne_diff
  have hiStar_mem : iStar ∈ diff := Finset.min'_mem diff hne_diff
  have hiStar_ne : ℓ₁ iStar ≠ ℓ₂ iStar := (Finset.mem_filter.mp hiStar_mem).2
  have hbefore : ∀ m : Fin (L - 1), m < iStar → ℓ₁ m = ℓ₂ m := by
    intro m hm
    by_contra hne_m
    have hmem : m ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne_m⟩
    have hle : iStar ≤ m := Finset.min'_le diff m hmem
    exact not_lt_of_ge hle hm
  rcases lt_or_gt_of_ne hiStar_ne with hlt | hgt
  · exact Or.inl ⟨iStar, hbefore, hlt⟩
  · exact Or.inr ⟨iStar, fun m hm => (hbefore m hm).symm, hgt⟩

/-- Geometric sum identity `∑_{w < m} f · (f + 1)^w + 1 = (f + 1)^m` in `ℕ`. -/
private theorem sum_mul_succ_pow_add_one (f : ℕ) :
    ∀ m : ℕ, (∑ w ∈ Finset.range m, f * (f + 1) ^ w) + 1 = (f + 1) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_mul_succ_pow_add_one f m
    calc
      ∑ w ∈ Finset.range m, f * (f + 1) ^ w + f * (f + 1) ^ m + 1
          = (∑ w ∈ Finset.range m, f * (f + 1) ^ w + 1) + f * (f + 1) ^ m := by omega
      _ = (f + 1) ^ m + f * (f + 1) ^ m := by rw [ih]
      _ = (f + 1) ^ (m + 1) := by rw [pow_succ']; ring

/-- Base-`(f + 1)` gap lemma: `LevelSeqLexLt ℓ₁ ℓ₂` implies
`levelSeqWeight ℓ₁ + 1 ≤ levelSeqWeight ℓ₂`. -/
theorem levelSeqWeight_add_one_le_of_lexLt {L f : ℕ} {ℓ₁ ℓ₂ : LevelSeq L f}
    (hlex : LevelSeqLexLt ℓ₁ ℓ₂) :
    levelSeqWeight L f ℓ₁ + 1 ≤ levelSeqWeight L f ℓ₂ := by
  obtain ⟨iStar, hbefore, hlt⟩ := hlex
  let t₁ : Fin (L - 1) → ℕ := fun i => (ℓ₁ i).val * (f + 1) ^ (L - 2 - i.val)
  let t₂ : Fin (L - 1) → ℕ := fun i => (ℓ₂ i).val * (f + 1) ^ (L - 2 - i.val)
  have hsplit : ∀ t : Fin (L - 1) → ℕ,
      ∑ i : Fin (L - 1), t i =
        (∑ i ∈ Finset.univ.filter (· < iStar), t i) +
        t iStar +
        (∑ i ∈ Finset.univ.filter (iStar < ·), t i) := by
    intro t
    have hdisj1 : Disjoint (Finset.univ.filter (· < iStar)) ({iStar} : Finset (Fin (L - 1))) := by
      simp
    have hdisj2 : Disjoint (Finset.univ.filter (· < iStar) ∪ {iStar})
        (Finset.univ.filter (iStar < ·)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hi1 hi2
      rcases hi1 with h1 | rfl
      · exact lt_asymm h1 hi2
      · exact lt_irrefl _ hi2
    have hunion : (Finset.univ.filter (· < iStar) ∪ {iStar}) ∪ Finset.univ.filter (iStar < ·) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy i iStar with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h
    calc
      ∑ i : Fin (L - 1), t i
          = ∑ i ∈ (Finset.univ.filter (· < iStar) ∪ {iStar}) ∪
              Finset.univ.filter (iStar < ·), t i := by rw [hunion]
      _ = (∑ i ∈ Finset.univ.filter (· < iStar), t i) + t iStar +
            (∑ i ∈ Finset.univ.filter (iStar < ·), t i) := by
        rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hpre : ∑ i ∈ Finset.univ.filter (· < iStar), t₁ i =
      ∑ i ∈ Finset.univ.filter (· < iStar), t₂ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [t₁, t₂, hbefore i hi]
  have htail : (∑ i ∈ Finset.univ.filter (iStar < ·), t₁ i) + 1 ≤
      (f + 1) ^ (L - 2 - iStar.val) := by
    have hle_f : ∑ i ∈ Finset.univ.filter (iStar < ·), t₁ i ≤
        ∑ i ∈ Finset.univ.filter (iStar < ·), f * (f + 1) ^ (L - 2 - i.val) := by
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (ℓ₁ i).isLt)
    have hbij : ∑ i ∈ Finset.univ.filter (iStar < ·), f * (f + 1) ^ (L - 2 - i.val) =
        ∑ w ∈ Finset.range (L - 2 - iStar.val), f * (f + 1) ^ w := by
      refine Finset.sum_bij (fun i _ => L - 2 - i.val) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt_val : iStar.val < i.val := hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro w hw
        rw [Finset.mem_range] at hw
        refine ⟨⟨L - 2 - w, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.mk_lt_mk.mpr (by omega)
      · intro _ _; rfl
    have hgeom := sum_mul_succ_pow_add_one f (L - 2 - iStar.val)
    omega
  have hlead : t₁ iStar + (f + 1) ^ (L - 2 - iStar.val) ≤ t₂ iStar := by
    have hsucc : (ℓ₁ iStar).val + 1 ≤ (ℓ₂ iStar).val := hlt
    calc
      t₁ iStar + (f + 1) ^ (L - 2 - iStar.val)
          = ((ℓ₁ iStar).val + 1) * (f + 1) ^ (L - 2 - iStar.val) := by
            simp only [t₁]; ring
      _ ≤ (ℓ₂ iStar).val * (f + 1) ^ (L - 2 - iStar.val) :=
        Nat.mul_le_mul_right _ hsucc
  change (∑ i : Fin (L - 1), t₁ i) + 1 ≤ ∑ i : Fin (L - 1), t₂ i
  rw [hsplit t₁, hsplit t₂, hpre]
  omega

/-- **Lemma 4:** The total weight of an `s`-`t` path in
`lowerWeightedDigraph L f` is strictly increasing with respect to the lexicographic order on
level sequences: `PathLexLt P Q → pathWeight P < pathWeight Q`. -/
theorem weight_strictMono_lex {L f : ℕ} (hL : 2 ≤ L)
    {p q : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target}
    (hlex : PathLexLt p q) :
    pathWeight (lowerWeightedDigraph L f).weight p <
      pathWeight (lowerWeightedDigraph L f).weight q := by
  rw [pathWeight_eq_levelSeqWeight hL p, pathWeight_eq_levelSeqWeight hL q]
  have h := levelSeqWeight_add_one_le_of_lexLt hlex
  exact_mod_cast (by omega : levelSeqWeight L f (levelSeqOfPath p) <
    levelSeqWeight L f (levelSeqOfPath q))

end WeightOrderLemma

section FailureSetAndUniqueness

/-- Predicate characterizing the failing edges in `F_P` associated with a level sequence `ℓ`:
all edges `(s, a_{1, k})` with `k < j_1` and `(a_{i, j_i}, a_{i + 1, k})` with
`j_i ≤ k < j_{i + 1}`. -/
@[expose] def isFailureEdge {L f : ℕ} (ℓ : LevelSeq L f) :
    LowerVertex L f × LowerVertex L f → Prop
  | (.source, .inner i k) => i.val = 0 ∧ k < ℓ i
  | (.inner i j, .inner i' k) => i'.val = i.val + 1 ∧ j = ℓ i ∧ ℓ i ≤ k ∧ k < ℓ i'
  | _ => False

/-- Decidability of `isFailureEdge ℓ`. -/
instance instDecidablePredIsFailureEdge {L f : ℕ} (ℓ : LevelSeq L f) :
    DecidablePred (isFailureEdge ℓ) := by
  rintro ⟨u, v⟩
  cases u <;> cases v <;> unfold isFailureEdge <;> infer_instance

/-- The failure edge set `F_P` associated with a level sequence `ℓ`. -/
def failureSetOfSeq {L f : ℕ} (ℓ : LevelSeq L f) :
    Finset (LowerVertex L f × LowerVertex L f) :=
  Finset.univ.filter (isFailureEdge ℓ)

/-- The failure edge set `F_P` associated with an `s`-`t` path `p`. -/
noncomputable def failureSet {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) :
    Finset (LowerVertex L f × LowerVertex L f) :=
  failureSetOfSeq (levelSeqOfPath p)

/-- Every edge in `failureSetOfSeq ℓ` is an edge of `lowerWeightedDigraph L f`. -/
theorem failureSetOfSeq_subset_edges {L f : ℕ} (ℓ : LevelSeq L f)
    {e : LowerVertex L f × LowerVertex L f} (he : e ∈ failureSetOfSeq ℓ) :
    (lowerWeightedDigraph L f).Adj e.1 e.2 := by
  simp only [failureSetOfSeq, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases e with ⟨u, v⟩
  cases u <;> cases v <;> simp only [isFailureEdge] at he
  · exact he.1
  · exact ⟨he.1, he.2.1.symm ▸ he.2.2.1⟩

/-- Exact cardinality of `failureSetOfSeq ℓ`: `|F_P| = j_{L - 1}` (lines 542–543 of `main.tex`). -/
theorem card_failureSetOfSeq {L f : ℕ} (hL : 2 ≤ L) (ℓ : LevelSeq L f) :
    (failureSetOfSeq ℓ).card = (ℓ ⟨L - 2, by omega⟩).val := by
  classical
  let slice : Fin (L - 1) → Finset (LowerVertex L f × LowerVertex L f) := fun i =>
    (failureSetOfSeq ℓ).filter (fun e =>
      match e.2 with
      | .inner i' _ => i' = i
      | _ => False)
  have hpart : failureSetOfSeq ℓ = Finset.univ.biUnion slice := by
    ext e
    simp only [slice, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro he
      have hpred : isFailureEdge ℓ e := (Finset.mem_filter.mp he).2
      rcases e with ⟨u, v⟩
      cases u <;> cases v <;> simp only [isFailureEdge] at hpred
      · exact ⟨_, he, rfl⟩
      · exact ⟨_, he, rfl⟩
    · rintro ⟨_, he, _⟩
      exact he
  have hdisj : (↑(Finset.univ : Finset (Fin (L - 1))) : Set (Fin (L - 1))).PairwiseDisjoint
      slice := by
    intro i₁ _ i₂ _ hne
    change Disjoint (slice i₁) (slice i₂)
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [slice, Finset.mem_filter] at he1 he2
    rcases e with ⟨u, v⟩
    cases v with
    | source => exact he1.2
    | target => exact he1.2
    | inner i' k => exact hne (he1.2.symm.trans he2.2)
  have hsum : (failureSetOfSeq ℓ).card = ∑ i : Fin (L - 1), (slice i).card := by
    rw [hpart, Finset.card_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hdisj hi₁ hi₂ hne)]
  have hslice_zero : ∀ i : Fin (L - 1), i.val = 0 → (slice i).card = (ℓ i).val := by
    intro i hi0
    have hbij : (slice i).card = (Finset.range (ℓ i).val).card := by
      refine Finset.card_bij (fun e _ => match e.2 with | .inner _ k => k.val | _ => 0)
        ?_ ?_ ?_
      · intro e he
        simp only [slice, failureSetOfSeq, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases e with ⟨u, v⟩
        cases u with
        | target => exact False.elim he.1
        | source =>
          cases v with
          | source => exact False.elim he.1
          | target => exact False.elim he.1
          | inner i' k =>
            rcases he with ⟨⟨_, hk⟩, rfl⟩
            exact Finset.mem_range.mpr hk
        | inner a b =>
          cases v with
          | source => exact False.elim he.1
          | target => exact False.elim he.1
          | inner i' k =>
            rcases he with ⟨⟨hsucc, _, _, _⟩, rfl⟩
            omega
      · intro e₁ he₁ e₂ he₂ heq
        simp only [slice, failureSetOfSeq, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        rcases e₁ with ⟨u₁, v₁⟩
        rcases e₂ with ⟨u₂, v₂⟩
        have hv1 : ∃ k₁ : Fin (f + 1), u₁ = .source ∧ v₁ = .inner i k₁ := by
          cases u₁ with
          | target => exact False.elim he₁.1
          | source =>
            cases v₁ with
            | source => exact False.elim he₁.1
            | target => exact False.elim he₁.1
            | inner i' k =>
              rcases he₁ with ⟨_, rfl⟩
              exact ⟨k, rfl, rfl⟩
          | inner a b =>
            cases v₁ with
            | source => exact False.elim he₁.1
            | target => exact False.elim he₁.1
            | inner i' k =>
              rcases he₁ with ⟨⟨hsucc, _, _, _⟩, rfl⟩
              omega
        have hv2 : ∃ k₂ : Fin (f + 1), u₂ = .source ∧ v₂ = .inner i k₂ := by
          cases u₂ with
          | target => exact False.elim he₂.1
          | source =>
            cases v₂ with
            | source => exact False.elim he₂.1
            | target => exact False.elim he₂.1
            | inner i' k =>
              rcases he₂ with ⟨_, rfl⟩
              exact ⟨k, rfl, rfl⟩
          | inner a b =>
            cases v₂ with
            | source => exact False.elim he₂.1
            | target => exact False.elim he₂.1
            | inner i' k =>
              rcases he₂ with ⟨⟨hsucc, _, _, _⟩, rfl⟩
              omega
        obtain ⟨k₁, rfl, rfl⟩ := hv1
        obtain ⟨k₂, rfl, rfl⟩ := hv2
        exact Prod.ext rfl (congrArg (LowerVertex.inner i) (Fin.ext heq))
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨(.source, .inner i ⟨k, by omega⟩), ?_, rfl⟩
        simp only [slice, failureSetOfSeq, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hi0, Fin.mk_lt_mk.mpr hk⟩, trivial⟩
    rw [hbij, Finset.card_range]
  have hslice_succ : ∀ (m : ℕ) (hm : m + 1 < L - 1),
      (slice ⟨m + 1, hm⟩).card = (ℓ ⟨m + 1, hm⟩).val - (ℓ ⟨m, by omega⟩).val := by
    intro m hm
    let i' : Fin (L - 1) := ⟨m + 1, hm⟩
    let i : Fin (L - 1) := ⟨m, by omega⟩
    have hmem_form : ∀ e ∈ slice i',
        ∃ k : Fin (f + 1), e = (.inner i (ℓ i), .inner i' k) ∧ ℓ i ≤ k ∧ k < ℓ i' := by
      intro e he
      simp only [slice, failureSetOfSeq, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases e with ⟨u, v⟩
      cases u with
      | target => exact False.elim he.1
      | source =>
        cases v with
        | source => exact False.elim he.1
        | target => exact False.elim he.1
        | inner a k =>
          rcases he with ⟨⟨h0, _⟩, rfl⟩
          have : m + 1 = 0 := h0
          omega
      | inner a b =>
        cases v with
        | source => exact False.elim he.1
        | target => exact False.elim he.1
        | inner c k =>
          rcases he with ⟨⟨hsucc, hb, hlo, hhi⟩, rfl⟩
          have ha : a = i := Fin.ext (by dsimp only [i', i] at hsucc ⊢; omega)
          subst ha
          subst hb
          exact ⟨k, rfl, hlo, hhi⟩
    have hbij : (slice i').card = (Finset.Ico (ℓ i).val (ℓ i').val).card := by
      refine Finset.card_bij (fun e _ => match e.2 with | .inner _ k => k.val | _ => 0)
        ?_ ?_ ?_
      · intro e he
        obtain ⟨k, rfl, hlo, hhi⟩ := hmem_form e he
        exact Finset.mem_Ico.mpr ⟨hlo, hhi⟩
      · intro e₁ he₁ e₂ he₂ heq
        obtain ⟨k₁, rfl, _, _⟩ := hmem_form e₁ he₁
        obtain ⟨k₂, rfl, _, _⟩ := hmem_form e₂ he₂
        exact Prod.ext rfl (congrArg (LowerVertex.inner i') (Fin.ext heq))
      · intro k hk
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
        refine ⟨(.inner i (ℓ i), .inner i' ⟨k, by omega⟩), ?_, rfl⟩
        simp only [slice, failureSetOfSeq, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨rfl, rfl, Fin.mk_le_mk.mpr hlo, Fin.mk_lt_mk.mpr hhi⟩, trivial⟩
    rw [hbij, Nat.card_Ico]
  have htel : ∀ (n : ℕ) (hn : n < L - 1),
      (∑ k ∈ Finset.range (n + 1),
        if hk : k < L - 1 then (slice ⟨k, hk⟩).card else 0) = (ℓ ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [Nat.zero_add, Finset.sum_range_one]
      simp only [hn, dite_true]
      exact hslice_zero ⟨0, hn⟩ rfl
    | succ n ih =>
      intro hn
      simp only [Finset.sum_range_succ, ih (by omega), hn, dite_true, hslice_succ n hn]
      have hmono : (ℓ ⟨n, by omega⟩).val ≤ (ℓ ⟨n + 1, hn⟩).val :=
        ℓ.monotone (Fin.mk_le_mk.mpr (Nat.le_succ n))
      omega
  rw [hsum]
  have hsum_range : ∑ i : Fin (L - 1), (slice i).card =
      ∑ k ∈ Finset.range (L - 2 + 1),
        if hk : k < L - 1 then (slice ⟨k, hk⟩).card else 0 := by
    rw [show L - 2 + 1 = L - 1 by omega]
    rw [← Fin.sum_univ_eq_sum_range (fun k => if hk : k < L - 1 then (slice ⟨k, hk⟩).card else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hk
    · rfl
    · exact absurd i.isLt hk
  rw [hsum_range, htel (L - 2) (by omega)]

/-- Sensitivity bound: `|F_P| ≤ f` for every `s`-`t` path `p`. -/
theorem failureSet_card_le {L f : ℕ} (hL : 2 ≤ L)
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) :
    (failureSet p).card ≤ f := by
  rw [failureSet, card_failureSetOfSeq hL]
  exact Nat.le_of_lt_succ (levelSeqOfPath p ⟨L - 2, by omega⟩).isLt

/-- No edge of `p` lies in its own failure set `F_P`. -/
theorem path_avoids_failureSet {L f : ℕ}
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target)
    {e : LowerVertex L f × LowerVertex L f} (he : e ∈ pathEdges p) :
    e ∉ failureSet p := by
  intro hmem
  have hpred : isFailureEdge (levelSeqOfPath p) e := (Finset.mem_filter.mp hmem).2
  obtain ⟨_, hv⟩ := mem_vertices_of_mem_pathEdges he
  rcases e with ⟨u, v⟩
  cases u with
  | target => exact hpred
  | source =>
    cases v with
    | source => exact hpred
    | target => exact hpred
    | inner i k =>
      have hvl := Cslib.LayeredDigraph.Path.vertexAtLayer_eq (G := lowerLayeredDigraph L f) p hv
        (show (lowerLayeredDigraph L f).layer (.inner i k) = i.val + 1 from rfl)
      rw [vertexAtLayer_eq_inner_levelAt p i] at hvl
      injection hvl with _ hk_eq
      exact lt_irrefl _ (hk_eq ▸ hpred.2)
  | inner i j =>
    cases v with
    | source => exact hpred
    | target => exact hpred
    | inner i' k =>
      have hvl := Cslib.LayeredDigraph.Path.vertexAtLayer_eq (G := lowerLayeredDigraph L f) p hv
        (show (lowerLayeredDigraph L f).layer (.inner i' k) = i'.val + 1 from rfl)
      rw [vertexAtLayer_eq_inner_levelAt p i'] at hvl
      injection hvl with _ hk_eq
      exact lt_irrefl _ (hk_eq ▸ hpred.2.2.2)

/-- For any two distinct `s`-`t` paths `p, q` with `PathLexLt p q`, the diverging edge of `p`
belongs to `failureSet q`. -/
theorem exists_pathEdge_mem_failureSet_of_lexLt {L f : ℕ}
    {p q : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target}
    (hlex : PathLexLt p q) :
    ∃ e ∈ pathEdges p, e ∈ failureSet q := by
  obtain ⟨iStar, hbefore, hlt⟩ := hlex
  have hlen : p.vertices.length = L + 1 := lowerSTPath_vertices_length p
  have hedge := getElem_pair_mem_pathEdges p (k := iStar.val) (by omega)
  refine ⟨_, hedge, ?_⟩
  rw [getElem_vertices_eq_vertexAtLayer p (k := iStar.val) (by omega),
    getElem_vertices_eq_vertexAtLayer p (k := iStar.val + 1) (by omega),
    vertexAtLayer_eq_inner_levelAt p iStar]
  by_cases hi0 : iStar.val = 0
  · have hsrc : Cslib.LayeredDigraph.Path.vertexAtLayer (G := lowerLayeredDigraph L f) p 0 =
        LowerVertex.source :=
      Cslib.LayeredDigraph.Path.vertexAtLayer_eq (G := lowerLayeredDigraph L f) p
        (@Quiver.Path.start_mem_vertices _ (digraphToQuiver _) _ _ _) rfl
    rw [hi0, hsrc]
    simp only [failureSet, failureSetOfSeq, Finset.mem_filter, Finset.mem_univ, true_and,
      isFailureEdge]
    exact ⟨hi0, hlt⟩
  · let prev : Fin (L - 1) := ⟨iStar.val - 1, by omega⟩
    have hprev_eq : prev.val + 1 = iStar.val := by dsimp [prev]; omega
    rw [← hprev_eq, vertexAtLayer_eq_inner_levelAt p prev]
    have hprev_lt : prev < iStar := Fin.mk_lt_mk.mpr (by omega)
    have hprev_same : levelSeqOfPath p prev = levelSeqOfPath q prev := hbefore prev hprev_lt
    have hmono : levelSeqOfPath p prev ≤ levelSeqOfPath p iStar :=
      (levelSeqOfPath p).monotone (le_of_lt hprev_lt)
    simp only [failureSet, failureSetOfSeq, Finset.mem_filter, Finset.mem_univ, true_and,
      isFailureEdge]
    refine ⟨by omega, hprev_same, ?_, hlt⟩
    rwa [← hprev_same]

/-- **Lemma 5:** For every `s`-`t` path `p` in `lowerWeightedDigraph L f`,
the restriction of `p` to `G - F_p` is the unique shortest `s`-`t` path in `G - F_p` (every other
`s`-`t` path in `G - F_p` has strictly larger total weight). -/
theorem unique_shortest_path_in_deleteEdges {L f : ℕ} (hL : 2 ≤ L)
    (p : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) :
    let G := lowerWeightedDigraph L f
    let F : Set (LowerVertex L f × LowerVertex L f) := (failureSet p : Set _)
    let pDel : DigraphPath (G.deleteEdges F).toDigraph .source .target :=
      restrictPathOfEdges p (fun e he =>
        (WeightedDigraph.deleteEdges_adj G F e.1 e.2).mpr
          ⟨adj_of_mem_pathEdges he, path_avoids_failureSet p he⟩)
    IsShortestPath (G.deleteEdges F) .source .target pDel ∧
      ∀ q : DigraphPath (G.deleteEdges F).toDigraph .source .target,
        q ≠ pDel →
        pathWeight (G.deleteEdges F).weight pDel < pathWeight (G.deleteEdges F).weight q := by
  intro G F pDel
  have hstrict : ∀ q : DigraphPath (G.deleteEdges F).toDigraph .source .target,
      q ≠ pDel →
      pathWeight (G.deleteEdges F).weight pDel < pathWeight (G.deleteEdges F).weight q := by
    intro q hne
    let qG : DigraphPath G.toDigraph .source .target :=
      mapPathOfLE (WeightedDigraph.deleteEdges_le G F) q
    have hqG_ne : qG ≠ p := by
      intro heq
      apply hne
      apply mapPathOfLE_injective (WeightedDigraph.deleteEdges_le G F)
      dsimp only [pDel]
      rw [mapPathOfLE_restrictPathOfEdges]
      exact heq
    have hseq_ne : levelSeqOfPath p ≠ levelSeqOfPath qG := by
      intro heq
      apply hqG_ne
      rw [← pathOfLevelSeq_levelSeqOfPath hL qG, ← pathOfLevelSeq_levelSeqOfPath hL p, heq]
    have hlex : PathLexLt p qG := by
      rcases levelSeqLexLt_or_of_ne hseq_ne with hlt | hgt
      · exact hlt
      · obtain ⟨e, heqG, heF⟩ := exists_pathEdge_mem_failureSet_of_lexLt hgt
        rw [pathEdges_mapPathOfLE] at heqG
        exact absurd heF (adj_of_mem_pathEdges heqG).2
    have hlt_w : pathWeight G.weight p < pathWeight G.weight qG := weight_strictMono_lex hL hlex
    dsimp only [pDel]
    rw [WeightedDigraph.deleteEdges_weight, pathWeight_restrictPathOfEdges,
      ← pathWeight_mapPathOfLE (WeightedDigraph.deleteEdges_le G F)]
    exact hlt_w
  refine ⟨(isShortestPath_iff _ _ _ _).mpr ⟨?_, ?_⟩, hstrict⟩
  · dsimp only [pDel]
    rw [vertices_restrictPathOfEdges]
    exact lowerSTPath_nodup p
  · intro q _
    by_cases h : q = pDel
    · subst h; exact le_rfl
    · exact le_of_lt (hstrict q h)

end FailureSetAndUniqueness

section CountingAndLowerBoundLemma

/-- Stars-and-bars bijection: the number of non-decreasing sequences
`0 ≤ j_1 ≤ ... ≤ j_{L - 1} ≤ f` equals `Nat.choose (L + f - 1) f`. -/
theorem card_levelSeq (L f : ℕ) (hL : 2 ≤ L) :
    Fintype.card (LevelSeq L f) = (L + f - 1).choose f := by
  let S := Finset.powersetCard (L - 1) (Finset.univ : Finset (Fin (L + f - 1)))
  have hbij : Fintype.card (LevelSeq L f) = S.card := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_of_bijective (f := fun ℓ : LevelSeq L f =>
      (⟨Finset.image (fun i : Fin (L - 1) => ⟨(ℓ i).val + i.val, by omega⟩) Finset.univ, by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective]
        · simp
        · intro i₁ i₂ h
          have hval := congrArg Fin.val h
          simp only at hval
          rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
          · have hle : (ℓ i₁).val ≤ (ℓ i₂).val := ℓ.monotone (le_of_lt hlt)
            omega
          · exact heq
          · have hle : (ℓ i₂).val ≤ (ℓ i₁).val := ℓ.monotone (le_of_lt hgt)
            omega⟩ : {T // T ∈ S})) ?_
    constructor
    · intro ℓ₁ ℓ₂ heq
      have hset : Finset.image (fun i : Fin (L - 1) =>
            (⟨(ℓ₁ i).val + i.val, by omega⟩ : Fin (L + f - 1))) Finset.univ =
          Finset.image (fun i : Fin (L - 1) =>
            (⟨(ℓ₂ i).val + i.val, by omega⟩ : Fin (L + f - 1))) Finset.univ :=
        congrArg Subtype.val heq
      let e₁ : Fin (L - 1) ↪o Fin (L + f - 1) :=
        OrderEmbedding.ofStrictMono (fun i => ⟨(ℓ₁ i).val + i.val, by omega⟩) (by
          intro i₁ i₂ hlt
          have hle : (ℓ₁ i₁).val ≤ (ℓ₁ i₂).val := ℓ₁.monotone (le_of_lt hlt)
          exact Fin.mk_lt_mk.mpr (by omega))
      let e₂ : Fin (L - 1) ↪o Fin (L + f - 1) :=
        OrderEmbedding.ofStrictMono (fun i => ⟨(ℓ₂ i).val + i.val, by omega⟩) (by
          intro i₁ i₂ hlt
          have hle : (ℓ₂ i₁).val ≤ (ℓ₂ i₂).val := ℓ₂.monotone (le_of_lt hlt)
          exact Fin.mk_lt_mk.mpr (by omega))
      have hrange : Set.range e₁ = Set.range e₂ := by
        have h1 : (Finset.image e₁ Finset.univ : Set (Fin (L + f - 1))) = Set.range e₁ := by
          ext x; simp
        have h2 : (Finset.image e₂ Finset.univ : Set (Fin (L + f - 1))) = Set.range e₂ := by
          ext x; simp
        rw [← h1, ← h2]
        exact congrArg (fun T : Finset (Fin (L + f - 1)) => (T : Set (Fin (L + f - 1)))) hset
      have he_eq : e₁ = e₂ := by
        have hcard : (Finset.image e₁ Finset.univ).card = L - 1 := by
          rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_fin]
        have h1 := Finset.orderEmbOfFin_unique hcard (f := e₁)
          (fun x => Finset.mem_image_of_mem e₁ (Finset.mem_univ x)) e₁.strictMono
        have h2 := Finset.orderEmbOfFin_unique hcard (f := e₂)
          (fun x => by
            have : e₂ x ∈ Set.range e₁ := hrange ▸ Set.mem_range_self x
            obtain ⟨y, hy⟩ := this
            rw [← hy]
            exact Finset.mem_image_of_mem e₁ (Finset.mem_univ y))
          e₂.strictMono
        exact DFunLike.coe_injective (h1.trans h2.symm)
      ext i
      have hi := congrArg (fun e : Fin (L - 1) ↪o Fin (L + f - 1) => (e i).val) he_eq
      change (ℓ₁ i).val + i.val = (ℓ₂ i).val + i.val at hi
      omega
    · rintro ⟨T, hT⟩
      rw [Finset.mem_powersetCard] at hT
      let e : Fin (L - 1) ↪o Fin (L + f - 1) := T.orderEmbOfFin hT.2
      have hge : ∀ i : Fin (L - 1), i.val ≤ (e i).val := by
        intro ⟨k, hk⟩
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hlt : (e ⟨k, by omega⟩).val < (e ⟨k + 1, hk⟩).val :=
            e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
          have hprev : k ≤ (e ⟨k, by omega⟩).val := ih (by omega)
          change k + 1 ≤ (e ⟨k + 1, hk⟩).val
          omega
      have hgap : ∀ i₁ i₂ : Fin (L - 1), i₁ ≤ i₂ →
          (e i₁).val + (i₂.val - i₁.val) ≤ (e i₂).val := by
        intro i₁ i₂ hle
        have hind : ∀ d : ℕ, (hd : i₁.val + d < L - 1) →
            (e i₁).val + d ≤ (e ⟨i₁.val + d, hd⟩).val := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have hlt : (e ⟨i₁.val + d, by omega⟩).val < (e ⟨i₁.val + (d + 1), hd⟩).val :=
              e.strictMono (Fin.mk_lt_mk.mpr (by omega))
            have hprev := ih (by omega)
            omega
        have h := hind (i₂.val - i₁.val) (by omega)
        have heq : (⟨i₁.val + (i₂.val - i₁.val), by omega⟩ : Fin (L - 1)) = i₂ :=
          Fin.ext (by dsimp only; omega)
        rwa [heq] at h
      have hlt_f : ∀ i : Fin (L - 1), (e i).val - i.val < f + 1 := by
        intro i
        have hlast := hgap i ⟨L - 2, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
        have hbound := (e ⟨L - 2, by omega⟩).isLt
        dsimp only at hlast
        omega
      let ℓ : LevelSeq L f :=
        { toFun := fun i => ⟨(e i).val - i.val, hlt_f i⟩
          monotone' := fun i₁ i₂ hle => by
            have hg := hgap i₁ i₂ hle
            have hg1 := hge i₁
            have hg2 := hge i₂
            exact Fin.mk_le_mk.mpr (by omega) }
      refine ⟨ℓ, Subtype.ext ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hsub : (⟨(ℓ i).val + i.val, by omega⟩ : Fin (L + f - 1)) = e i := by
          ext
          change ((e i).val - i.val) + i.val = (e i).val
          have := hge i
          omega
        rw [hsub]
        exact Finset.orderEmbOfFin_mem T hT.2 i
      · intro hx
        have hrange : Set.range e = (T : Set (Fin (L + f - 1))) :=
          Finset.range_orderEmbOfFin T hT.2
        have hx' : x ∈ Set.range e := hrange.symm ▸ hx
        obtain ⟨i, rfl⟩ := hx'
        refine ⟨i, Fin.ext ?_⟩
        change ((e i).val - i.val) + i.val = (e i).val
        have := hge i
        omega
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsymm : (L + f - 1).choose (L - 1) = (L + f - 1).choose f := by
    have h := Nat.choose_symm (n := L + f - 1) (k := L - 1) (by omega)
    rw [show L + f - 1 - (L - 1) = f by omega] at h
    exact h.symm
  exact hsymm

/-- The number of `s`-`t` paths in `lowerWeightedDigraph L f` equals `Nat.choose (L + f - 1) f`. -/
theorem card_stPaths (L f : ℕ) (hL : 2 ≤ L) :
    let _ : Fintype (DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) :=
      Fintype.ofEquiv (LevelSeq L f) (stPathEquivLevelSeq L f hL).symm
    Fintype.card (DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target) =
      (L + f - 1).choose f := by
  intro _
  rw [Fintype.card_congr (stPathEquivLevelSeq L f hL)]
  exact card_levelSeq L f hL

/-- **Lemma 6, Part 1:** No single subgraph `H` can simultaneously cover
two distinct `s`-`t` paths `p ≠ q` (containing `p` while avoiding `F_p`, and containing `q` while
avoiding `F_q`). -/
theorem rpc_distinct_paths_distinct_subgraphs {L f : ℕ} (hL : 2 ≤ L)
    {H : Digraph (LowerVertex L f)}
    {p q : DigraphPath (lowerWeightedDigraph L f).toDigraph .source .target}
    (hp_in : ∀ e ∈ pathEdges p, H.Adj e.1 e.2)
    (hp_avoid : ∀ e ∈ failureSet p, ¬ H.Adj e.1 e.2)
    (hq_in : ∀ e ∈ pathEdges q, H.Adj e.1 e.2)
    (hq_avoid : ∀ e ∈ failureSet q, ¬ H.Adj e.1 e.2) :
    p = q := by
  by_contra hne
  have hseq_ne : levelSeqOfPath p ≠ levelSeqOfPath q := by
    intro heq
    apply hne
    rw [← pathOfLevelSeq_levelSeqOfPath hL p, ← pathOfLevelSeq_levelSeqOfPath hL q, heq]
  rcases levelSeqLexLt_or_of_ne hseq_ne with hlt | hgt
  · obtain ⟨e, hep, heFq⟩ := exists_pathEdge_mem_failureSet_of_lexLt hlt
    exact hq_avoid e heFq (hp_in e hep)
  · obtain ⟨e, heq, heFp⟩ := exists_pathEdge_mem_failureSet_of_lexLt hgt
    exact hp_avoid e heFp (hq_in e heq)

/-- **Lemma 6, Part 2:** Any `(L, f)`-replacement path covering `𝒢` for
`lowerWeightedDigraph L f` must cover distinct `s`-`t` paths with distinct subgraphs, and
therefore has covering value at least `Nat.choose (L + f - 1) f`. -/
theorem rpc_card_ge_choose {L f : ℕ} (hL : 2 ≤ L)
    {𝒢 : Finset (Digraph (LowerVertex L f))}
    (h𝒢 : IsRPC (lowerWeightedDigraph L f) L f 𝒢) :
    (L + f - 1).choose f ≤ 𝒢.card := by
  classical
  have hcov := (isRPC_iff_forall_exists_avoiding _ L f 𝒢).mp h𝒢 |>.2
  have hex : ∀ ℓ : LevelSeq L f,
      ∃ H ∈ 𝒢,
        (∀ e ∈ failureSet (pathOfLevelSeq hL ℓ), ¬ H.Adj e.1 e.2) ∧
        (∀ e ∈ pathEdges (pathOfLevelSeq hL ℓ), H.Adj e.1 e.2) := by
    intro ℓ
    let p := pathOfLevelSeq hL ℓ
    let F := failureSet p
    have hFE : ∀ e ∈ F, (lowerWeightedDigraph L f).Adj e.1 e.2 :=
      fun e he => failureSetOfSeq_subset_edges (levelSeqOfPath p) he
    have hFf : F.card ≤ f := failureSet_card_le hL p
    obtain ⟨hp_short, hp_uniq⟩ := unique_shortest_path_in_deleteEdges hL p
    let pDel := restrictPathOfEdges
      (H := ((lowerWeightedDigraph L f).deleteEdges (F : Set _)).toDigraph)
      p (fun e he =>
        (WeightedDigraph.deleteEdges_adj (lowerWeightedDigraph L f) (F : Set _) e.1 e.2).mpr
          ⟨adj_of_mem_pathEdges he, path_avoids_failureSet p he⟩)
    have hpDel_len : pDel.length ≤ L := by
      dsimp only [pDel]
      rw [length_restrictPathOfEdges, lowerSTPath_length p]
    obtain ⟨H, hH, havoid, qDel, hqDel_short, _, hqDel_in⟩ :=
      hcov F hFE hFf .source .target ⟨pDel, hp_short, hpDel_len⟩
    have hq_eq : qDel = pDel := by
      by_contra hne
      have hlt := hp_uniq qDel hne
      have hle := ((isShortestPath_iff _ _ _ _).mp hqDel_short).2 pDel
        ((isShortestPath_iff _ _ _ _).mp hp_short).1
      linarith
    subst hq_eq
    refine ⟨H, hH, havoid, ?_⟩
    intro e he
    have he' : e ∈ pathEdges pDel := by
      dsimp only [pDel]
      rwa [pathEdges_restrictPathOfEdges]
    exact hqDel_in e he'
  let σ : LevelSeq L f → Digraph (LowerVertex L f) := fun ℓ => (hex ℓ).choose
  have hσ_mem : ∀ ℓ, σ ℓ ∈ 𝒢 := fun ℓ => (hex ℓ).choose_spec.1
  have hσ_inj : Function.Injective σ := by
    intro ℓ₁ ℓ₂ heq
    have h1 := (hex ℓ₁).choose_spec.2
    have h2 := (hex ℓ₂).choose_spec.2
    have h2' : (∀ e ∈ failureSet (pathOfLevelSeq hL ℓ₂), ¬ (σ ℓ₁).Adj e.1 e.2) ∧
        (∀ e ∈ pathEdges (pathOfLevelSeq hL ℓ₂), (σ ℓ₁).Adj e.1 e.2) := by
      change (∀ e ∈ failureSet (pathOfLevelSeq hL ℓ₂), ¬ (σ ℓ₂).Adj e.1 e.2) ∧
        (∀ e ∈ pathEdges (pathOfLevelSeq hL ℓ₂), (σ ℓ₂).Adj e.1 e.2) at h2
      rwa [heq]
    have hp_eq := rpc_distinct_paths_distinct_subgraphs hL
      (H := σ ℓ₁) h1.2 h1.1 h2'.2 h2'.1
    have h := congrArg levelSeqOfPath hp_eq
    simpa only [levelSeqOfPath_pathOfLevelSeq] using h
  have hle : Fintype.card (LevelSeq L f) ≤ 𝒢.card := by
    calc
      Fintype.card (LevelSeq L f) = (Finset.image σ Finset.univ).card := by
        rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_univ]
      _ ≤ 𝒢.card := Finset.card_le_card (by
        intro H hH
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hH
        obtain ⟨ℓ, rfl⟩ := hH
        exact hσ_mem ℓ)
  rwa [card_levelSeq L f hL] at hle

end CountingAndLowerBoundLemma

end Papers.arxiv_2608_07124
