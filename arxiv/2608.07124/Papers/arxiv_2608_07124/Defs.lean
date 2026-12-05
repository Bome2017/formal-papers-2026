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

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Replacement Path Coverings: Core Definitions

Core definitions for weighted directed (and undirected) graphs, directed paths, edge deletion,
shortest paths, and $(L, f)$-replacement path coverings (Definition 1, of
Bilò, Choudhary, Cohen, and Schirneck, *Near-Optimal Replacement Path Coverings*,
`arXiv:2608.07124`).

## Main definitions

* `Papers.arxiv_2608_07124.WeightedDigraph`: a `Digraph V` equipped with real edge weights.
* `Papers.arxiv_2608_07124.DigraphPath`: directed walks in a `Digraph V` via `Quiver.Path`.
* `Papers.arxiv_2608_07124.IsShortestPath`: a simple directed path of minimum total weight.
* `Papers.arxiv_2608_07124.IsRPC`: an $(L, f)$-replacement path covering for a weighted directed
  graph.
* `Papers.arxiv_2608_07124.WeightedSimpleGraph`, `Papers.arxiv_2608_07124.IsSimpleRPC`: the
  undirected weighted counterpart using `SimpleGraph` and `SimpleGraph.walkLength`.

## Main results

* `Papers.arxiv_2608_07124.isShortestPath_iff_le_all_walks`: under nonnegative weights, being
  shortest among simple paths is equivalent to being shortest among all directed walks.
* `Papers.arxiv_2608_07124.isRPC_iff_forall_exists_avoiding`: characterization of `(L, f)`-RPCs
  via the canonical `F`-avoiding subfamily.
* `Papers.arxiv_2608_07124.shortest_in_avoiding_subgraph`: a replacement path surviving in an
  `F`-avoiding spanning subgraph `H` is also a shortest path in `H`.
-/

public section

namespace Papers.arxiv_2608_07124

section QuiverHelpers

variable {V : Type*} [Quiver V]

/-- The list of directed vertex-pair edges traversed by a quiver path. -/
@[expose] def quiverPathEdges {s : V} : ∀ {t : V}, Quiver.Path s t → List (V × V)
  | _, .nil => []
  | _, .cons (b := b) (c := c) p _ => (b, c) :: quiverPathEdges p

/-- The number of edges in `quiverPathEdges p` equals `p.length`. -/
@[simp] theorem length_quiverPathEdges {s t : V} (p : Quiver.Path s t) :
    (quiverPathEdges p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p _ ih => simp [quiverPathEdges, ih]

/-- The edges of a path concatenation are the union of the edges of its pieces. -/
theorem mem_quiverPathEdges_comp {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c)
    {e : V × V} :
    e ∈ quiverPathEdges (p.comp q) ↔ e ∈ quiverPathEdges p ∨ e ∈ quiverPathEdges q := by
  induction q with
  | nil => simp [quiverPathEdges]
  | cons q _ ih =>
    simp only [Quiver.Path.comp_cons, quiverPathEdges, List.mem_cons, ih]
    tauto

/-- The total weight of a quiver path under a vertex-pair edge weight function `w`. -/
@[expose] def quiverPathWeight (w : V → V → ℝ) {s : V} : ∀ {t : V}, Quiver.Path s t → ℝ
  | _, .nil => 0
  | _, .cons (b := b) (c := c) p _ => quiverPathWeight w p + w b c

/-- The weight of a trivial quiver path is `0`. -/
@[simp] theorem quiverPathWeight_nil (w : V → V → ℝ) (s : V) :
    quiverPathWeight w (Quiver.Path.nil : Quiver.Path s s) = 0 := rfl

/-- The weight of a `cons` path adds the weight of the last edge. -/
@[simp] theorem quiverPathWeight_cons (w : V → V → ℝ) {s b c : V}
    (p : Quiver.Path s b) (e : b ⟶ c) :
    quiverPathWeight w (p.cons e) = quiverPathWeight w p + w b c := rfl

/-- The weight of a path concatenation is the sum of the weights of its pieces. -/
theorem quiverPathWeight_comp (w : V → V → ℝ) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    quiverPathWeight w (p.comp q) = quiverPathWeight w p + quiverPathWeight w q := by
  induction q with
  | nil => simp
  | cons q _ ih => simp [Quiver.Path.comp_cons, ih, add_assoc]

/-- Nonnegative edge weights yield nonnegative quiver path weights. -/
theorem quiverPathWeight_nonneg {w : V → V → ℝ}
    (hw : ∀ {u v : V}, Nonempty (u ⟶ v) → 0 ≤ w u v) {s t : V} (p : Quiver.Path s t) :
    0 ≤ quiverPathWeight w p := by
  induction p with
  | nil => exact le_rfl
  | cons p e ih => exact add_nonneg ih (hw ⟨e⟩)

/-- The last vertex of a quiver path is its target vertex. -/
theorem quiverPath_vertices_getLast? {s t : V} (p : Quiver.Path s t) :
    p.vertices.getLast? = some t := by
  cases p with
  | nil => rfl
  | cons p e => simp [Quiver.Path.vertices_cons]

/-- In a thin quiver (at most one arrow between any pair of vertices), a path is uniquely
determined by its vertex list. -/
theorem quiverPath_eq_of_vertices_eq (hsub : ∀ a b : V, Subsingleton (a ⟶ b))
    {s t : V} {p q : Quiver.Path s t} (hv : p.vertices = q.vertices) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q _ =>
      have hlen := congrArg List.length hv
      simp [Quiver.Path.vertices_length] at hlen
  | cons p e₁ ih =>
    cases q with
    | nil =>
      have hlen := congrArg List.length hv
      simp [Quiver.Path.vertices_length] at hlen
    | cons q e₂ =>
      simp only [Quiver.Path.vertices_cons, List.concat_eq_append] at hv
      have hpq : p.vertices = q.vertices := List.append_inj_left' hv rfl
      have hlast : p.vertices.getLast? = q.vertices.getLast? := congrArg List.getLast? hpq
      simp only [quiverPath_vertices_getLast?, Option.some.injEq] at hlast
      subst hlast
      have he : e₁ = e₂ := (hsub _ _).elim e₁ e₂
      rw [ih hpq, he]

/-- Loop erasure on any quiver with nonnegative edge weights: every walk contains a simple path
with the same endpoints and total weight at most that of the original walk. -/
theorem exists_simple_quiverPath_weight_le {w : V → V → ℝ}
    (hw : ∀ {u v : V}, Nonempty (u ⟶ v) → 0 ≤ w u v) {s t : V} (q : Quiver.Path s t) :
    ∃ p : Quiver.Path s t, p.vertices.Nodup ∧ quiverPathWeight w p ≤ quiverPathWeight w q := by
  classical
  induction hlen : q.length using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    by_cases hnd : q.vertices.Nodup
    · exact ⟨q, hnd, le_rfl⟩
    · have hdup : ∃ i j : ℕ, ∃ hij : i < j, ∃ hj : j < q.vertices.length,
          q.vertices[i]'(Nat.lt_trans hij hj) = q.vertices[j]'hj := by
        by_contra h
        push Not at h
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        ext
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact absurd hij (h i j hlt hj)
        · exact heq
        · exact absurd hij.symm (h j i hgt hi)
      obtain ⟨i, j, hij, hjlen, hveq⟩ := hdup
      have hvlen : q.vertices.length = q.length + 1 := q.vertices_length
      obtain ⟨v, q₁, q₂, hq₁₂, hq₁len, hv₁⟩ :=
        q.exists_eq_comp_and_length_eq_of_lt_length i (by omega)
      have hlen2 : q₁.length + q₂.length = q.length := by
        rw [← Quiver.Path.length_comp, ← hq₁₂]
      have hji : j - i < q₂.vertices.length := by
        have := q₂.vertices_length
        omega
      obtain ⟨u, qmid, q₃, hq₂₃, hqmidlen, hv₂⟩ :=
        q₂.exists_eq_comp_and_length_eq_of_lt_length (j - i) hji
      have huv : u = v := by
        have hcomp_v : q.vertices = q₁.vertices.dropLast ++ q₂.vertices := by
          rw [hq₁₂, Quiver.Path.vertices_comp]
        have hdl : q₁.vertices.dropLast.length = i := by
          rw [List.length_dropLast, q₁.vertices_length, hq₁len]
          omega
        have hget : q.vertices[j]'hjlen = q₂.vertices[j - i]'hji := by
          have hj' : j < (q₁.vertices.dropLast ++ q₂.vertices).length := by
            rwa [← hcomp_v]
          calc
            q.vertices[j]'hjlen = (q₁.vertices.dropLast ++ q₂.vertices)[j]'hj' := by
              simp [hcomp_v]
            _ = q₂.vertices[j - q₁.vertices.dropLast.length]'(by omega) :=
              List.getElem_append_right (by omega)
            _ = q₂.vertices[j - i]'hji := by simp [hdl]
        rw [hv₂, ← hget, ← hveq, ← hv₁]
      subst huv
      let q' : Quiver.Path s t := q₁.comp q₃
      have hq'len : q'.length < n := by
        have h1 : q.length = q₁.length + (qmid.length + q₃.length) := by
          rw [hq₁₂, hq₂₃, Quiver.Path.length_comp, Quiver.Path.length_comp]
        have h2 : q'.length = q₁.length + q₃.length := Quiver.Path.length_comp q₁ q₃
        omega
      have hq'w : quiverPathWeight w q' ≤ quiverPathWeight w q := by
        have h1 : quiverPathWeight w q =
            quiverPathWeight w q₁ + (quiverPathWeight w qmid + quiverPathWeight w q₃) := by
          rw [hq₁₂, hq₂₃, quiverPathWeight_comp, quiverPathWeight_comp]
        have h2 : quiverPathWeight w q' = quiverPathWeight w q₁ + quiverPathWeight w q₃ :=
          quiverPathWeight_comp w q₁ q₃
        have hmid : 0 ≤ quiverPathWeight w qmid := quiverPathWeight_nonneg hw qmid
        linarith
      obtain ⟨p, hpnd, hpw⟩ := ih q'.length hq'len q' rfl
      exact ⟨p, hpnd, hpw.trans hq'w⟩

end QuiverHelpers

section DigraphPaths

variable {V : Type*}

/-- The quiver induced by a `Digraph V`, with one arrow per directed edge. Matches
`Cslib.LayeredDigraph.toQuiver` definitionally on layered digraphs. -/
abbrev digraphToQuiver (G : Digraph V) : Quiver V where
  Hom a b := PLift (G.Adj a b)

/-- Directed walks from `s` to `t` in a `Digraph V`. -/
abbrev DigraphPath (G : Digraph V) (s t : V) :=
  @Quiver.Path V (digraphToQuiver G) s t

/-- The number of edges in a directed path. -/
abbrev DigraphPath.length {G : Digraph V} {s t : V} (p : DigraphPath G s t) : ℕ :=
  @Quiver.Path.length V (digraphToQuiver G) s t p

/-- The list of vertices visited by a directed path, from source to target. -/
abbrev DigraphPath.vertices {G : Digraph V} {s t : V} (p : DigraphPath G s t) : List V :=
  @Quiver.Path.vertices V (digraphToQuiver G) s t p

/-- Concatenation of directed paths. -/
abbrev DigraphPath.comp {G : Digraph V} {a b c : V}
    (p : DigraphPath G a b) (q : DigraphPath G b c) : DigraphPath G a c :=
  @Quiver.Path.comp V (digraphToQuiver G) a b c p q

/-- The list of directed edges traversed by a path in `G`. -/
abbrev pathEdges {G : Digraph V} {s t : V} (p : DigraphPath G s t) : List (V × V) :=
  @quiverPathEdges V (digraphToQuiver G) s t p

/-- The total edge weight of a directed path in `G` under weight function `w`. -/
abbrev pathWeight {G : Digraph V} (w : V → V → ℝ) {s t : V} (p : DigraphPath G s t) : ℝ :=
  @quiverPathWeight V (digraphToQuiver G) w s t p

/-- The number of edges in `pathEdges p` equals `p.length`. -/
theorem length_pathEdges {G : Digraph V} {s t : V} (p : DigraphPath G s t) :
    (pathEdges p).length = p.length :=
  @length_quiverPathEdges V (digraphToQuiver G) s t p

/-- Every edge in `pathEdges p` is an edge of `G`. -/
theorem adj_of_mem_pathEdges {G : Digraph V} {s t : V} {p : DigraphPath G s t}
    {e : V × V} (he : e ∈ pathEdges p) : G.Adj e.1 e.2 := by
  let _ := digraphToQuiver G
  induction p with
  | nil => simp [quiverPathEdges] at he
  | cons p h ih =>
    simp only [quiverPathEdges, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.down
    · exact ih he

/-- Both endpoints of any edge traversed by a directed path belong to its vertex list. -/
theorem mem_vertices_of_mem_pathEdges {G : Digraph V} {s t : V} {p : DigraphPath G s t}
    {e : V × V} (he : e ∈ pathEdges p) : e.1 ∈ p.vertices ∧ e.2 ∈ p.vertices := by
  let _ := digraphToQuiver G
  induction p with
  | nil => simp [quiverPathEdges] at he
  | cons p _ ih =>
    simp only [quiverPathEdges, List.mem_cons] at he
    rcases he with rfl | he
    · simp only [DigraphPath.vertices, Quiver.Path.vertices_cons, List.concat_eq_append,
        List.mem_append, List.mem_singleton]
      exact ⟨Or.inl p.end_mem_vertices, Or.inr trivial⟩
    · obtain ⟨h1, h2⟩ := ih he
      simp only [DigraphPath.vertices, Quiver.Path.vertices_cons, List.concat_eq_append,
        List.mem_append]
      exact ⟨Or.inl h1, Or.inl h2⟩

/-- The edges of a concatenation are the union of the edges of its pieces. -/
theorem mem_pathEdges_comp {G : Digraph V} {a b c : V}
    (p : DigraphPath G a b) (q : DigraphPath G b c) {e : V × V} :
    e ∈ pathEdges (p.comp q) ↔ e ∈ pathEdges p ∨ e ∈ pathEdges q :=
  @mem_quiverPathEdges_comp V (digraphToQuiver G) a b c p q e

/-- The weight of a path concatenation is the sum of the weights of its pieces. -/
theorem pathWeight_comp {G : Digraph V} (w : V → V → ℝ) {a b c : V}
    (p : DigraphPath G a b) (q : DigraphPath G b c) :
    pathWeight w (p.comp q) = pathWeight w p + pathWeight w q :=
  @quiverPathWeight_comp V (digraphToQuiver G) w a b c p q

/-- Nonnegative edge weights yield nonnegative path weights. -/
theorem pathWeight_nonneg {G : Digraph V} {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) {s t : V} (p : DigraphPath G s t) :
    0 ≤ pathWeight w p :=
  @quiverPathWeight_nonneg V (digraphToQuiver G) w (fun h => hw _ _ h.some.down) s t p

/-- Two directed paths in a `Digraph` with the same vertex list are equal. -/
theorem digraphPath_eq_of_vertices_eq {G : Digraph V} {s t : V}
    {p q : DigraphPath G s t} (hv : p.vertices = q.vertices) : p = q :=
  @quiverPath_eq_of_vertices_eq V (digraphToQuiver G)
    (fun a b => inferInstanceAs (Subsingleton (PLift (G.Adj a b)))) s t p q hv

/-- Lift a directed path along a spanning-subgraph inclusion `H ≤ G`. -/
@[expose] def mapPathOfLE {H G : Digraph V} (hHG : H ≤ G) {s t : V}
    (p : DigraphPath H s t) : DigraphPath G s t :=
  @Quiver.Path.rec V (digraphToQuiver H) s
    (fun t _ => DigraphPath G s t)
    (@Quiver.Path.nil V (digraphToQuiver G) s)
    (fun _ e ih => @Quiver.Path.cons V (digraphToQuiver G) s _ _ ih ⟨hHG e.down⟩)
    t p

/-- Lifting along `H ≤ G` preserves path length. -/
@[simp] theorem length_mapPathOfLE {H G : Digraph V} (hHG : H ≤ G)
    {s t : V} (p : DigraphPath H s t) :
    (mapPathOfLE hHG p).length = p.length := by
  let _ := digraphToQuiver H
  induction p with
  | nil => rfl
  | cons p _ ih => exact congrArg Nat.succ ih

/-- Lifting along `H ≤ G` preserves the vertex list. -/
@[simp] theorem vertices_mapPathOfLE {H G : Digraph V} (hHG : H ≤ G)
    {s t : V} (p : DigraphPath H s t) :
    (mapPathOfLE hHG p).vertices = p.vertices := by
  let _ := digraphToQuiver H
  induction p with
  | nil => rfl
  | cons p _ ih =>
    change (mapPathOfLE hHG p).vertices.concat _ = p.vertices.concat _
    rw [ih]
    rfl

/-- Lifting along `H ≤ G` preserves the edge list. -/
@[simp] theorem pathEdges_mapPathOfLE {H G : Digraph V} (hHG : H ≤ G)
    {s t : V} (p : DigraphPath H s t) :
    pathEdges (mapPathOfLE hHG p) = pathEdges p := by
  let _ := digraphToQuiver H
  induction p with
  | nil => rfl
  | cons p _ ih =>
    change (_, _) :: pathEdges (mapPathOfLE hHG p) = (_, _) :: pathEdges p
    rw [ih]

/-- Lifting along `H ≤ G` preserves path weight. -/
@[simp] theorem pathWeight_mapPathOfLE {H G : Digraph V} (hHG : H ≤ G)
    (w : V → V → ℝ) {s t : V} (p : DigraphPath H s t) :
    pathWeight w (mapPathOfLE hHG p) = pathWeight w p := by
  let _ := digraphToQuiver H
  induction p with
  | nil => rfl
  | cons p _ ih =>
    change pathWeight w (mapPathOfLE hHG p) + w _ _ = pathWeight w p + w _ _
    rw [ih]

/-- Lifting along `H ≤ G` is injective on paths. -/
theorem mapPathOfLE_injective {H G : Digraph V} (hHG : H ≤ G) {s t : V} :
    Function.Injective (mapPathOfLE hHG (s := s) (t := t)) := by
  intro p q hpq
  apply digraphPath_eq_of_vertices_eq
  rw [← vertices_mapPathOfLE hHG p, ← vertices_mapPathOfLE hHG q, hpq]

/-- Restrict a path in `G` whose edges all lie in `H` to a path in `H`. -/
def restrictPathOfEdges {G H : Digraph V} {s t : V}
    (p : DigraphPath G s t) (hp : ∀ e ∈ pathEdges p, H.Adj e.1 e.2) : DigraphPath H s t :=
  @Quiver.Path.rec V (digraphToQuiver G) s
    (fun t p => (∀ e ∈ pathEdges p, H.Adj e.1 e.2) → DigraphPath H s t)
    (fun _ => @Quiver.Path.nil V (digraphToQuiver H) s)
    (fun {b c} _ _ ih hp =>
      @Quiver.Path.cons V (digraphToQuiver H) s b c
        (ih (fun e he => hp e (List.mem_cons_of_mem (b, c) he)))
        ⟨hp (b, c) List.mem_cons_self⟩)
    t p hp

/-- Restricting a path preserves its edge list. -/
@[simp] theorem pathEdges_restrictPathOfEdges {G H : Digraph V} {s t : V}
    (p : DigraphPath G s t) (hp : ∀ e ∈ pathEdges p, H.Adj e.1 e.2) :
    pathEdges (restrictPathOfEdges p hp) = pathEdges p := by
  let _ := digraphToQuiver G
  induction p with
  | nil => rfl
  | cons p _ ih =>
    change (_, _) :: pathEdges (restrictPathOfEdges p _) = (_, _) :: pathEdges p
    rw [ih]

/-- Restricting a path preserves its length. -/
@[simp] theorem length_restrictPathOfEdges {G H : Digraph V} {s t : V}
    (p : DigraphPath G s t) (hp : ∀ e ∈ pathEdges p, H.Adj e.1 e.2) :
    (restrictPathOfEdges p hp).length = p.length := by
  rw [← length_pathEdges, pathEdges_restrictPathOfEdges, length_pathEdges]

/-- Restricting a path preserves its vertex list. -/
@[simp] theorem vertices_restrictPathOfEdges {G H : Digraph V} {s t : V}
    (p : DigraphPath G s t) (hp : ∀ e ∈ pathEdges p, H.Adj e.1 e.2) :
    (restrictPathOfEdges p hp).vertices = p.vertices := by
  let _ := digraphToQuiver G
  induction p with
  | nil => rfl
  | cons p _ ih =>
    change (restrictPathOfEdges p _).vertices.concat _ = p.vertices.concat _
    rw [ih]
    rfl

/-- Restricting a path preserves its weight. -/
@[simp] theorem pathWeight_restrictPathOfEdges {G H : Digraph V} (w : V → V → ℝ) {s t : V}
    (p : DigraphPath G s t) (hp : ∀ e ∈ pathEdges p, H.Adj e.1 e.2) :
    pathWeight w (restrictPathOfEdges p hp) = pathWeight w p := by
  let _ := digraphToQuiver G
  induction p with
  | nil => rfl
  | cons p _ ih =>
    change pathWeight w (restrictPathOfEdges p _) + w _ _ = pathWeight w p + w _ _
    rw [ih]

/-- Lifting a restricted path back along `H ≤ G` recovers the original path. -/
theorem mapPathOfLE_restrictPathOfEdges {H G : Digraph V} (hHG : H ≤ G) {s t : V}
    (p : DigraphPath G s t) (hp : ∀ e ∈ pathEdges p, H.Adj e.1 e.2) :
    mapPathOfLE hHG (restrictPathOfEdges p hp) = p := by
  apply digraphPath_eq_of_vertices_eq
  rw [vertices_mapPathOfLE, vertices_restrictPathOfEdges]

/-- Loop erasure for directed graphs with nonnegative edge weights. -/
theorem exists_simple_path_weight_le {G : Digraph V} {w : V → V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w u v) {s t : V} (q : DigraphPath G s t) :
    ∃ p : DigraphPath G s t, p.vertices.Nodup ∧ pathWeight w p ≤ pathWeight w q :=
  @exists_simple_quiverPath_weight_le V (digraphToQuiver G) w (fun h => hw _ _ h.some.down) s t q

end DigraphPaths

section WeightedDigraphAndRPC

variable {V : Type*}

/-- A directed graph equipped with real-valued edge weights. -/
@[ext]
structure WeightedDigraph (V : Type*) extends Digraph V where
  /-- Edge weight function on ordered vertex pairs. -/
  weight : V → V → ℝ

namespace WeightedDigraph

/-- Delete a set of directed edges `F` from a weighted directed graph `G`, yielding `G - F`. -/
@[expose] def deleteEdges (G : WeightedDigraph V) (F : Set (V × V)) : WeightedDigraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ F
  weight := G.weight

/-- Adjacency in `G - F`. -/
@[simp] theorem deleteEdges_adj (G : WeightedDigraph V) (F : Set (V × V)) (u v : V) :
    (G.deleteEdges F).Adj u v ↔ G.Adj u v ∧ (u, v) ∉ F := Iff.rfl

/-- Edge deletion preserves the edge weight function. -/
@[simp] theorem deleteEdges_weight (G : WeightedDigraph V) (F : Set (V × V)) :
    (G.deleteEdges F).weight = G.weight := rfl

/-- `G - F` is a spanning subgraph of `G`. -/
theorem deleteEdges_le (G : WeightedDigraph V) (F : Set (V × V)) :
    (G.deleteEdges F).toDigraph ≤ G.toDigraph :=
  fun _ _ h => h.1

/-- Deleting no edges leaves `G` unchanged. -/
@[simp] theorem deleteEdges_empty (G : WeightedDigraph V) :
    G.deleteEdges ∅ = G := by
  ext u v <;> simp [deleteEdges]

end WeightedDigraph

/-- A simple directed path `p` from `s` to `t` in `G` is a shortest `s`-`t` path if its total
weight is minimum among all simple `s`-`t` paths in `G`. -/
def IsShortestPath (G : WeightedDigraph V) (s t : V) (p : DigraphPath G.toDigraph s t) : Prop :=
  p.vertices.Nodup ∧
  ∀ q : DigraphPath G.toDigraph s t, q.vertices.Nodup →
    pathWeight G.weight p ≤ pathWeight G.weight q

/-- Characterization of `IsShortestPath`. -/
theorem isShortestPath_iff (G : WeightedDigraph V) (s t : V) (p : DigraphPath G.toDigraph s t) :
    IsShortestPath G s t p ↔
      p.vertices.Nodup ∧
      ∀ q : DigraphPath G.toDigraph s t, q.vertices.Nodup →
        pathWeight G.weight p ≤ pathWeight G.weight q := Iff.rfl

/-- Under nonnegative edge weights, a simple directed path is shortest among simple paths if and
only if it has minimum weight among all directed walks. -/
theorem isShortestPath_iff_le_all_walks {G : WeightedDigraph V}
    (hw : ∀ u v, G.Adj u v → 0 ≤ G.weight u v) {s t : V} (p : DigraphPath G.toDigraph s t) :
    IsShortestPath G s t p ↔
      p.vertices.Nodup ∧ ∀ q : DigraphPath G.toDigraph s t,
        pathWeight G.weight p ≤ pathWeight G.weight q := by
  constructor
  · rintro ⟨hnd, hmin⟩
    refine ⟨hnd, fun q => ?_⟩
    obtain ⟨q', hq'nd, hq'le⟩ := exists_simple_path_weight_le hw q
    exact (hmin q' hq'nd).trans hq'le
  · rintro ⟨hnd, hmin⟩
    exact ⟨hnd, fun q _ => hmin q⟩

/-- **Definition 1:** An `(L, f)`-replacement path covering (RPC) for a
weighted directed graph `G` is a finite family `𝒢` of spanning subgraphs of `G` such that for
every set `F` of at most `f` edges of `G`, there exists a subfamily `𝒢F ⊆ 𝒢` with:
1. no subgraph in `𝒢F` contains an edge of `F`;
2. for all vertices `s, t` admitting a shortest `s`-`t` path in `G - F` with at most `L` edges,
   at least one subgraph in `𝒢F` contains such a shortest `s`-`t` path of length at most `L`.

The covering value of `𝒢` is its cardinality `𝒢.card`. -/
def IsRPC (G : WeightedDigraph V) (L f : ℕ) (𝒢 : Finset (Digraph V)) : Prop :=
  (∀ H ∈ 𝒢, H ≤ G.toDigraph) ∧
  ∀ F : Finset (V × V), (∀ e ∈ F, G.Adj e.1 e.2) → F.card ≤ f →
    ∃ 𝒢F ⊆ 𝒢,
      (∀ H ∈ 𝒢F, ∀ e ∈ F, ¬ H.Adj e.1 e.2) ∧
      ∀ s t : V,
        (∃ p : DigraphPath (G.deleteEdges (F : Set (V × V))).toDigraph s t,
          IsShortestPath (G.deleteEdges (F : Set (V × V))) s t p ∧ p.length ≤ L) →
        ∃ H ∈ 𝒢F, ∃ p : DigraphPath (G.deleteEdges (F : Set (V × V))).toDigraph s t,
          IsShortestPath (G.deleteEdges (F : Set (V × V))) s t p ∧ p.length ≤ L ∧
          ∀ e ∈ pathEdges p, H.Adj e.1 e.2

/-- Characterization of `(L, f)`-RPCs without choosing `𝒢F` explicitly: `𝒢` is an `(L, f)`-RPC
iff every subgraph in `𝒢` is a spanning subgraph of `G` and every query `(s, t, F)` with a
hop-short replacement path is covered by some `F`-avoiding subgraph `H ∈ 𝒢`. -/
theorem isRPC_iff_forall_exists_avoiding (G : WeightedDigraph V) (L f : ℕ)
    (𝒢 : Finset (Digraph V)) :
    IsRPC G L f 𝒢 ↔
      (∀ H ∈ 𝒢, H ≤ G.toDigraph) ∧
      ∀ F : Finset (V × V), (∀ e ∈ F, G.Adj e.1 e.2) → F.card ≤ f →
        ∀ s t : V,
          (∃ p : DigraphPath (G.deleteEdges (F : Set (V × V))).toDigraph s t,
            IsShortestPath (G.deleteEdges (F : Set (V × V))) s t p ∧ p.length ≤ L) →
          ∃ H ∈ 𝒢, (∀ e ∈ F, ¬ H.Adj e.1 e.2) ∧
            ∃ p : DigraphPath (G.deleteEdges (F : Set (V × V))).toDigraph s t,
              IsShortestPath (G.deleteEdges (F : Set (V × V))) s t p ∧ p.length ≤ L ∧
              ∀ e ∈ pathEdges p, H.Adj e.1 e.2 := by
  classical
  constructor
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun F hFE hFf s t hst => ?_⟩
    obtain ⟨𝒢F, h𝒢Fsub, havoid, hstcov⟩ := hcov F hFE hFf
    obtain ⟨H, hH, p, hp, hplen, hpH⟩ := hstcov s t hst
    exact ⟨H, h𝒢Fsub hH, havoid H hH, p, hp, hplen, hpH⟩
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun F hFE hFf => ?_⟩
    refine ⟨𝒢.filter (fun H => ∀ e ∈ F, ¬ H.Adj e.1 e.2), Finset.filter_subset _ _, ?_, ?_⟩
    · intro H hH
      exact (Finset.mem_filter.mp hH).2
    · intro s t hst
      obtain ⟨H, hH, havoid, p, hp, hplen, hpH⟩ := hcov F hFE hFf s t hst
      exact ⟨H, Finset.mem_filter.mpr ⟨hH, havoid⟩, p, hp, hplen, hpH⟩

/-- Section 1 distance preservation property: if `H` is an `F`-avoiding spanning subgraph of `G`
containing a shortest `s`-`t` path `p` of `G - F`, then the restriction of `p` to `H` is a
shortest `s`-`t` path in `(H, G.weight)` of the exact same weight. -/
theorem shortest_in_avoiding_subgraph {G : WeightedDigraph V} {F : Set (V × V)}
    {H : Digraph V} (hHG : H ≤ G.toDigraph) (havoid : ∀ e ∈ F, ¬ H.Adj e.1 e.2)
    {s t : V} {p : DigraphPath (G.deleteEdges F).toDigraph s t}
    (hp : IsShortestPath (G.deleteEdges F) s t p) (hpH : ∀ e ∈ pathEdges p, H.Adj e.1 e.2) :
    IsShortestPath ⟨H, G.weight⟩ s t (restrictPathOfEdges p hpH) ∧
      pathWeight G.weight (restrictPathOfEdges p hpH) = pathWeight G.weight p := by
  have hHle : H ≤ (G.deleteEdges F).toDigraph :=
    fun u v huv => ⟨hHG huv, fun hmem => havoid (u, v) hmem huv⟩
  refine ⟨⟨?_, ?_⟩, pathWeight_restrictPathOfEdges G.weight p hpH⟩
  · rw [vertices_restrictPathOfEdges]
    exact hp.1
  · intro q hqnd
    rw [pathWeight_restrictPathOfEdges]
    have hqlift := hp.2 (mapPathOfLE hHle q) (by rwa [vertices_mapPathOfLE])
    simpa [pathWeight_mapPathOfLE] using hqlift

end WeightedDigraphAndRPC

section UndirectedRPC

variable {V : Type*}

/-- An undirected simple graph equipped with real-valued edge weights on `Sym2 V`. -/
@[ext]
structure WeightedSimpleGraph (V : Type*) extends SimpleGraph V where
  /-- Edge weight function on unordered vertex pairs. -/
  weight : Sym2 V → ℝ

namespace WeightedSimpleGraph

/-- Delete a set of undirected edges `F` from a weighted simple graph `G`. -/
@[expose] def deleteEdges (G : WeightedSimpleGraph V) (F : Set (Sym2 V)) :
    WeightedSimpleGraph V where
  toSimpleGraph := G.toSimpleGraph.deleteEdges F
  weight := G.weight

/-- Adjacency in `G - F` for an undirected graph. -/
@[simp] theorem deleteEdges_adj (G : WeightedSimpleGraph V) (F : Set (Sym2 V)) (u v : V) :
    (G.deleteEdges F).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ F := by
  simp [deleteEdges, SimpleGraph.deleteEdges_adj]

end WeightedSimpleGraph

/-- A shortest simple path between `s` and `t` in an undirected weighted simple graph `G`,
measuring total weight via `SimpleGraph.walkLength`. -/
def IsSimpleShortestPath (G : WeightedSimpleGraph V) (s t : V)
    (p : G.toSimpleGraph.Walk s t) : Prop :=
  p.IsPath ∧
  ∀ q : G.toSimpleGraph.Walk s t, q.IsPath →
    SimpleGraph.walkLength G.weight p ≤ SimpleGraph.walkLength G.weight q

/-- Undirected counterpart of Definition 1: an `(L, f)`-replacement path
covering for an undirected weighted simple graph `G`. -/
def IsSimpleRPC (G : WeightedSimpleGraph V) (L f : ℕ) (𝒢 : Finset (SimpleGraph V)) : Prop :=
  (∀ H ∈ 𝒢, H ≤ G.toSimpleGraph) ∧
  ∀ F : Finset (Sym2 V), (∀ e ∈ F, e ∈ G.edgeSet) → F.card ≤ f →
    ∃ 𝒢F ⊆ 𝒢,
      (∀ H ∈ 𝒢F, ∀ e ∈ F, e ∉ H.edgeSet) ∧
      ∀ s t : V,
        (∃ p : (G.deleteEdges (F : Set (Sym2 V))).toSimpleGraph.Walk s t,
          IsSimpleShortestPath (G.deleteEdges (F : Set (Sym2 V))) s t p ∧ p.length ≤ L) →
        ∃ H ∈ 𝒢F, ∃ p : (G.deleteEdges (F : Set (Sym2 V))).toSimpleGraph.Walk s t,
          IsSimpleShortestPath (G.deleteEdges (F : Set (Sym2 V))) s t p ∧ p.length ≤ L ∧
          ∀ e ∈ p.edges, e ∈ H.edgeSet

/-- Characterization of undirected `(L, f)`-RPCs without choosing `𝒢F` explicitly. -/
theorem isSimpleRPC_iff_forall_exists_avoiding (G : WeightedSimpleGraph V) (L f : ℕ)
    (𝒢 : Finset (SimpleGraph V)) :
    IsSimpleRPC G L f 𝒢 ↔
      (∀ H ∈ 𝒢, H ≤ G.toSimpleGraph) ∧
      ∀ F : Finset (Sym2 V), (∀ e ∈ F, e ∈ G.edgeSet) → F.card ≤ f →
        ∀ s t : V,
          (∃ p : (G.deleteEdges (F : Set (Sym2 V))).toSimpleGraph.Walk s t,
            IsSimpleShortestPath (G.deleteEdges (F : Set (Sym2 V))) s t p ∧ p.length ≤ L) →
          ∃ H ∈ 𝒢, (∀ e ∈ F, e ∉ H.edgeSet) ∧
            ∃ p : (G.deleteEdges (F : Set (Sym2 V))).toSimpleGraph.Walk s t,
              IsSimpleShortestPath (G.deleteEdges (F : Set (Sym2 V))) s t p ∧ p.length ≤ L ∧
              ∀ e ∈ p.edges, e ∈ H.edgeSet := by
  classical
  constructor
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun F hFE hFf s t hst => ?_⟩
    obtain ⟨𝒢F, h𝒢Fsub, havoid, hstcov⟩ := hcov F hFE hFf
    obtain ⟨H, hH, p, hp, hplen, hpH⟩ := hstcov s t hst
    exact ⟨H, h𝒢Fsub hH, havoid H hH, p, hp, hplen, hpH⟩
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun F hFE hFf => ?_⟩
    refine ⟨𝒢.filter (fun H => ∀ e ∈ F, e ∉ H.edgeSet), Finset.filter_subset _ _, ?_, ?_⟩
    · intro H hH
      exact (Finset.mem_filter.mp hH).2
    · intro s t hst
      obtain ⟨H, hH, havoid, p, hp, hplen, hpH⟩ := hcov F hFE hFf s t hst
      exact ⟨H, Finset.mem_filter.mpr ⟨hH, havoid⟩, p, hp, hplen, hpH⟩

end UndirectedRPC

end Papers.arxiv_2608_07124
