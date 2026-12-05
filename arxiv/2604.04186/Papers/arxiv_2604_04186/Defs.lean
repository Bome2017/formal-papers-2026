module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Hsien-Chih Chang, Jonathan
   Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng, "DAG Covers for Structured
   Graphs: The Steiner Point Effect", arXiv:2604.04186, https://arxiv.org/abs/2604.04186.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.ENNReal.Basic
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for DAG Covers and Steiner DAG Covers

Core weighted-digraph, shortest-path quasimetric, simple dipath, aspect ratio, DAG / topological
order, and `(t, g, μ)`-DAG cover definitions (Definition 1, `def:DagCover`, and Section 2
Preliminaries) for Bhore–Chang–Conroy–Filtser–Oh–Wein–Zheng,
*"DAG Covers for Structured Graphs: The Steiner Point Effect"* (`arXiv:2604.04186`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

open scoped ENNReal

universe u v w

/-- A loopless digraph on vertex type `V` equipped with nonnegative real edge weights.
Input digraphs additionally satisfy `IsPosWeighted` (strictly positive weights), whereas
Steiner DAGs in a DAG cover may use zero-weight auxiliary edges (cf. Lemma 1). -/
@[ext]
structure WeightedDigraph (V : Type u) extends Digraph V where
  /-- The digraph has no self-loops. -/
  loopless : ∀ v : V, ¬ Adj v v
  /-- Edge weight function (evaluated on edges `Adj u v`). -/
  weight : V → V → ℝ
  /-- All edge weights are nonnegative. -/
  weight_nonneg : ∀ {u v : V}, Adj u v → 0 ≤ weight u v

namespace WeightedDigraph

variable {V : Type u}

/-- A weighted digraph is positively weighted if every directed edge has strictly positive weight
(Preliminaries, Section 2). -/
def IsPosWeighted (G : WeightedDigraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → 0 < G.weight u v

lemma isPosWeighted_iff {G : WeightedDigraph V} :
    G.IsPosWeighted ↔ ∀ ⦃u v : V⦄, G.Adj u v → 0 < G.weight u v := Iff.rfl

/-- The empty weighted digraph on `V` with no edges and zero weights. -/
def empty (V : Type u) : WeightedDigraph V where
  Adj _ _ := False
  loopless _ h := h
  weight _ _ := 0
  weight_nonneg h := False.elim h

@[simp]
lemma empty_adj (u v : V) : (empty V).Adj u v ↔ False := by
  unfold empty; rfl

/-- Underlying undirected simple graph of a weighted digraph (ignoring edge directions). -/
def underlyingGraph (G : WeightedDigraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ G.Adj v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ h.elim (G.loopless v) (G.loopless v)⟩

@[simp]
lemma underlyingGraph_adj {G : WeightedDigraph V} {u v : V} :
    G.underlyingGraph.Adj u v ↔ G.Adj u v ∨ G.Adj v u := by
  unfold underlyingGraph; rfl

/-- Treewidth of a finite weighted digraph, defined as the treewidth of its underlying undirected
graph (Preliminaries, Section 2). -/
noncomputable def treewidth [Finite V] (G : WeightedDigraph V) : ℕ :=
  G.underlyingGraph.treewidth

lemma treewidth_eq [Finite V] (G : WeightedDigraph V) :
    G.treewidth = G.underlyingGraph.treewidth := by
  unfold treewidth; rfl

/-- Pathwidth of a finite weighted digraph, defined as the pathwidth of its underlying undirected
graph (Preliminaries, Section 2). -/
noncomputable def pathwidth [Finite V] (G : WeightedDigraph V) : ℕ :=
  G.underlyingGraph.pathwidth

lemma pathwidth_eq [Finite V] (G : WeightedDigraph V) :
    G.pathwidth = G.underlyingGraph.pathwidth := by
  unfold pathwidth; rfl

/-- A weighted digraph is planar if its underlying undirected simple graph is planar
(`SimpleGraph.IsWagnerPlanar`, equivalent for finite graphs to topological, straight-line, and
Kuratowski planarity). -/
def IsPlanar (G : WeightedDigraph V) : Prop :=
  G.underlyingGraph.IsWagnerPlanar

lemma isPlanar_iff {G : WeightedDigraph V} :
    G.IsPlanar ↔ G.underlyingGraph.IsWagnerPlanar := by
  unfold IsPlanar; rfl

/-- Induced weighted subdigraph on a subset `A ⊆ V` (Preliminaries, Section 2). -/
def induce (G : WeightedDigraph V) (A : Set V) : WeightedDigraph A where
  Adj u v := G.Adj u.1 v.1
  loopless u := G.loopless u.1
  weight u v := G.weight u.1 v.1
  weight_nonneg h := G.weight_nonneg h

@[simp]
lemma induce_adj {G : WeightedDigraph V} {A : Set V} {u v : A} :
    (G.induce A).Adj u v ↔ G.Adj u.1 v.1 := by
  unfold induce; rfl

@[simp]
lemma induce_weight {G : WeightedDigraph V} {A : Set V} (u v : A) :
    (G.induce A).weight u v = G.weight u.1 v.1 := by
  unfold induce; rfl

lemma induce_underlyingGraph (G : WeightedDigraph V) (A : Set V) :
    (G.induce A).underlyingGraph = G.underlyingGraph.induce A := by
  ext u v; simp [underlyingGraph_adj, induce_adj]

/-- Directed walk from `u` to `v` in a weighted digraph `G`. -/
inductive DWalk (G : WeightedDigraph V) : V → V → Type u
  | nil {u : V} : DWalk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : DWalk G v w) : DWalk G u w

namespace DWalk

variable {G : WeightedDigraph V}

/-- Number of directed edges in a walk. -/
def length : ∀ {u v : V}, G.DWalk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

@[simp]
lemma length_nil (u : V) : (DWalk.nil (G := G) (u := u)).length = 0 := by
  unfold length; rfl

@[simp]
lemma length_cons {u v w : V} (h : G.Adj u v) (p : G.DWalk v w) :
    (DWalk.cons h p).length = p.length + 1 := by
  simp [length]

/-- Ordered list of vertices visited by a directed walk. -/
def support : ∀ {u v : V}, G.DWalk u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

@[simp]
lemma support_nil (u : V) : (DWalk.nil (G := G) (u := u)).support = [u] := by
  unfold support; rfl

@[simp]
lemma support_cons {u v w : V} (h : G.Adj u v) (p : G.DWalk v w) :
    (DWalk.cons h p).support = u :: p.support := by
  simp [support]

lemma support_ne_nil {u v : V} (p : G.DWalk u v) : p.support ≠ [] := by
  cases p <;> simp

lemma start_mem_support {u v : V} (p : G.DWalk u v) : u ∈ p.support := by
  cases p <;> simp

lemma end_mem_support {u v : V} (p : G.DWalk u v) : v ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

lemma length_support {u v : V} (p : G.DWalk u v) : p.support.length = p.length + 1 := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

lemma isChain_support {u v : V} (p : G.DWalk u v) : p.support.IsChain G.Adj := by
  induction p with
  | nil => rw [support_nil]; exact List.isChain_singleton _
  | @cons a b c hab q ih =>
    rw [support_cons]
    cases q with
    | nil => rw [support_nil]; exact List.isChain_pair.mpr hab
    | cons hbc q' =>
      rw [support_cons] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨hab, ih⟩

/-- Concatenation of directed walks. -/
def append : ∀ {u v w : V}, G.DWalk u v → G.DWalk v w → G.DWalk u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

@[simp]
lemma append_nil {u v : V} (p : G.DWalk u v) : p.append .nil = p := by
  induction p with
  | nil => unfold append; rfl
  | cons h p ih => simp [append, ih]

@[simp]
lemma nil_append {u v : V} (p : G.DWalk u v) : DWalk.nil.append p = p := by
  unfold append; rfl

@[simp]
lemma cons_append {u v w z : V} (h : G.Adj u v) (p : G.DWalk v w) (q : G.DWalk w z) :
    (DWalk.cons h p).append q = .cons h (p.append q) := by
  simp [append]

@[simp]
lemma length_append {u v w : V} (p : G.DWalk u v) (q : G.DWalk v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp
  | cons h p ih => simp [append, ih]; omega

lemma mem_support_append_iff {u v w : V} {p : G.DWalk u v} {q : G.DWalk v w} {x : V} :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil =>
    simp only [nil_append, support_nil, List.mem_singleton]
    constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx)
      · exact q.start_mem_support
      · exact hx
  | cons h p ih =>
    simp only [append, support_cons, List.mem_cons, ih]
    tauto

/-- Total weight of a directed walk in `ℝ≥0∞`. -/
noncomputable def walkWeight : ∀ {u v : V}, G.DWalk u v → ℝ≥0∞
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => ENNReal.ofReal (G.weight u v) + p.walkWeight

@[simp]
lemma walkWeight_nil (u : V) : (DWalk.nil (G := G) (u := u)).walkWeight = 0 := by
  unfold walkWeight; rfl

@[simp]
lemma walkWeight_cons {u v w : V} (h : G.Adj u v) (p : G.DWalk v w) :
    (DWalk.cons h p).walkWeight = ENNReal.ofReal (G.weight u v) + p.walkWeight := by
  simp [walkWeight]

@[simp]
lemma walkWeight_append {u v w : V} (p : G.DWalk u v) (q : G.DWalk v w) :
    (p.append q).walkWeight = p.walkWeight + q.walkWeight := by
  induction p with
  | nil => simp
  | cons h p ih => simp [append, ih, add_assoc]

lemma walkWeight_ne_top {u v : V} (p : G.DWalk u v) : p.walkWeight ≠ ⊤ := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ih⟩

lemma walkWeight_pos_of_pos_length {u v : V} (hpos : G.IsPosWeighted)
    (p : G.DWalk u v) (hlen : 0 < p.length) : 0 < p.walkWeight := by
  cases p with
  | nil => simp at hlen
  | cons h q =>
    simp only [walkWeight_cons]
    have h1 : 0 < ENNReal.ofReal (G.weight _ _) := ENNReal.ofReal_pos.mpr (hpos h)
    exact lt_of_lt_of_le h1 le_self_add

/-- A directed walk is a simple path if it repeats no vertex. -/
def IsPath {u v : V} (p : G.DWalk u v) : Prop :=
  p.support.Nodup

lemma isPath_nil (u : V) : (DWalk.nil (G := G) (u := u)).IsPath := by
  simp [IsPath]

lemma isPath_cons_iff {u v w : V} {h : G.Adj u v} {p : G.DWalk v w} :
    (DWalk.cons h p).IsPath ↔ u ∉ p.support ∧ p.IsPath := by
  simp [IsPath]

/-- Splitting a walk at any vertex `x ∈ p.support` into a prefix and suffix whose supports are
sublists of `p.support`, with additive weight and length. -/
theorem exists_split_of_mem_support {u v x : V} (p : G.DWalk u v) (hx : x ∈ p.support) :
    ∃ (p₁ : G.DWalk u x) (p₂ : G.DWalk x v),
      p₁.walkWeight + p₂.walkWeight = p.walkWeight ∧
      p₁.length + p₂.length = p.length ∧
      p₁.support.Sublist p.support ∧
      p₂.support.Sublist p.support := by
  induction p with
  | nil =>
    simp only [support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, by simp, by simp, List.Sublist.refl _, List.Sublist.refl _⟩
  | @cons a b c hab q ih =>
    simp only [support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · refine ⟨.nil, .cons hab q, by simp, by simp, ?_, List.Sublist.refl _⟩
      rw [support_nil, support_cons]
      exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · obtain ⟨q₁, q₂, hw, hl, hs₁, hs₂⟩ := ih hx'
      refine ⟨.cons hab q₁, q₂, ?_, ?_, ?_, ?_⟩
      · simp only [walkWeight_cons, add_assoc, hw]
      · simp only [length_cons]; omega
      · rw [support_cons, support_cons]; exact List.Sublist.cons_cons _ hs₁
      · rw [support_cons]; exact List.Sublist.cons _ hs₂

/-- Splitting a walk at `x ∈ p.support` into prefix `p₁` and suffix `p₂` whose supports cover
`p.support`. -/
theorem exists_split_cover_of_mem_support {u v x : V} (p : G.DWalk u v) (hx : x ∈ p.support) :
    ∃ (p₁ : G.DWalk u x) (p₂ : G.DWalk x v),
      p₁.walkWeight + p₂.walkWeight = p.walkWeight ∧
      p₁.support.Sublist p.support ∧
      p₂.support.Sublist p.support ∧
      ∀ z ∈ p.support, z ∈ p₁.support ∨ z ∈ p₂.support := by
  induction p with
  | nil =>
    simp only [support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, by simp, List.Sublist.refl _, List.Sublist.refl _, fun _ h ↦ Or.inl h⟩
  | @cons a b c hab q ih =>
    simp only [support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · refine ⟨.nil, .cons hab q, by simp, ?_, List.Sublist.refl _, fun _ h ↦ Or.inr h⟩
      rw [support_nil, support_cons]
      exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · obtain ⟨q₁, q₂, hw, hs₁, hs₂, hcov⟩ := ih hx'
      refine ⟨.cons hab q₁, q₂, by simp only [walkWeight_cons, add_assoc, hw],
        by rw [support_cons, support_cons]; exact List.Sublist.cons_cons _ hs₁,
        by rw [support_cons]; exact List.Sublist.cons _ hs₂, fun z hz ↦ ?_⟩
      simp only [support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Or.inl (by simp)
      · rcases hcov z hz' with h1 | h2
        · exact Or.inl (by simp [h1])
        · exact Or.inr h2

/-- Every directed walk can be shortcut to a simple path of no greater weight and length,
whose support is a sublist of the original walk's support. -/
theorem exists_isPath_le {u v : V} (p : G.DWalk u v) :
    ∃ q : G.DWalk u v, q.IsPath ∧ q.walkWeight ≤ p.walkWeight ∧
      q.length ≤ p.length ∧ q.support.Sublist p.support := by
  induction p with
  | nil =>
    exact ⟨.nil, isPath_nil _, le_rfl, le_rfl, List.Sublist.refl _⟩
  | @cons a b c hab p ih =>
    obtain ⟨q, hq_path, hq_wt, hq_len, hq_sub⟩ := ih
    by_cases ha : a ∈ q.support
    · obtain ⟨q₁, q₂, hsplit_wt, hsplit_len, _, hsub₂⟩ := exists_split_of_mem_support q ha
      refine ⟨q₂, hq_path.sublist hsub₂, ?_, ?_, ?_⟩
      · calc q₂.walkWeight
            ≤ q₁.walkWeight + q₂.walkWeight := le_add_self
          _ = q.walkWeight := hsplit_wt
          _ ≤ p.walkWeight := hq_wt
          _ ≤ ENNReal.ofReal (G.weight a b) + p.walkWeight := le_add_self
      · simp only [length_cons]; omega
      · rw [support_cons]; exact List.Sublist.cons _ (hsub₂.trans hq_sub)
    · refine ⟨.cons hab q, isPath_cons_iff.mpr ⟨ha, hq_path⟩, ?_, ?_, ?_⟩
      · simp only [walkWeight_cons]
        exact add_le_add le_rfl hq_wt
      · simp only [length_cons]; omega
      · rw [support_cons, support_cons]; exact List.Sublist.cons_cons _ hq_sub

/-- Lift a directed walk into the underlying undirected simple graph. -/
def toUnderlyingWalk : ∀ {u v : V}, G.DWalk u v → G.underlyingGraph.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (underlyingGraph_adj.mpr (Or.inl h)) p.toUnderlyingWalk

lemma support_toUnderlyingWalk {u v : V} (p : G.DWalk u v) :
    p.toUnderlyingWalk.support = p.support := by
  induction p with
  | nil => simp [toUnderlyingWalk]
  | cons _ _ ih => simp [toUnderlyingWalk, ih]

/-- Restrict a directed walk whose vertices all lie in `A` to `G.induce A`. -/
def restrict {A : Set V} :
    ∀ {u v : V} (p : G.DWalk u v) (hA : ∀ z ∈ p.support, z ∈ A),
      (G.induce A).DWalk ⟨u, hA u p.start_mem_support⟩ ⟨v, hA v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons h p, hA =>
      .cons (induce_adj.mpr h) (p.restrict (fun z hz ↦ hA z (List.mem_cons_of_mem _ hz)))

lemma walkWeight_restrict {A : Set V} {u v : V} (p : G.DWalk u v)
    (hA : ∀ z ∈ p.support, z ∈ A) :
    (p.restrict hA).walkWeight = p.walkWeight := by
  induction p with
  | nil => simp [restrict]
  | cons h p ih => simp [restrict, ih]

/-- Map a directed walk along an edge-preserving function `f`. -/
def map {W : Type v} {H : WeightedDigraph W} (f : V → W)
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → H.Adj (f x) (f y)) :
    ∀ {u v : V}, G.DWalk u v → H.DWalk (f u) (f v)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (hf h) (p.map f hf)

lemma walkWeight_map_le {W : Type v} {H : WeightedDigraph W} (f : V → W)
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → H.Adj (f x) (f y))
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → H.weight (f x) (f y) ≤ G.weight x y)
    {u v : V} (p : G.DWalk u v) :
    (p.map f hf).walkWeight ≤ p.walkWeight := by
  induction p with
  | nil => simp [map]
  | cons h p ih =>
    simp only [map, walkWeight_cons]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hw h)) ih

lemma walkWeight_map_eq {W : Type v} {H : WeightedDigraph W} (f : V → W)
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → H.Adj (f x) (f y))
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → H.weight (f x) (f y) = G.weight x y)
    {u v : V} (p : G.DWalk u v) :
    (p.map f hf).walkWeight = p.walkWeight := by
  induction p with
  | nil => simp [map]
  | cons h p ih =>
    simp only [map, walkWeight_cons, hw h, ih]

end DWalk

/-- Directed reachability `u ⇝_G v`: there exists a directed walk from `u` to `v` in `G`. -/
def Reachable (G : WeightedDigraph V) (u v : V) : Prop :=
  Nonempty (G.DWalk u v)

lemma reachable_refl (G : WeightedDigraph V) (u : V) : G.Reachable u u := ⟨.nil⟩

lemma reachable_of_adj {G : WeightedDigraph V} {u v : V} (h : G.Adj u v) : G.Reachable u v :=
  ⟨.cons h .nil⟩

lemma Reachable.trans {G : WeightedDigraph V} {u v w : V}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) : G.Reachable u w :=
  h1.elim fun p ↦ h2.elim fun q ↦ ⟨p.append q⟩

lemma reachable_iff_reflTransGen {G : WeightedDigraph V} {u v : V} :
    G.Reachable u v ↔ Relation.ReflTransGen G.Adj u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl
    | cons h _ ih => exact Relation.ReflTransGen.head h ih
  · intro h
    induction h with
    | refl => exact ⟨.nil⟩
    | tail _ hbc ih => exact ih.trans (reachable_of_adj hbc)

lemma Reachable.toUnderlying {G : WeightedDigraph V} {u v : V} (h : G.Reachable u v) :
    G.underlyingGraph.Reachable u v :=
  h.elim fun p ↦ ⟨p.toUnderlyingWalk⟩

/-- Shortest-path quasimetric `d_G(u, v)` in `ℝ≥0∞`, equal to `⊤` when `u` cannot reach `v`
(Preliminaries, Section 2). -/
noncomputable def dist (G : WeightedDigraph V) (u v : V) : ℝ≥0∞ :=
  ⨅ (p : G.DWalk u v), p.walkWeight

lemma dist_le_walkWeight {G : WeightedDigraph V} {u v : V} (p : G.DWalk u v) :
    G.dist u v ≤ p.walkWeight :=
  iInf_le (fun q : G.DWalk u v ↦ q.walkWeight) p

lemma le_dist_iff {G : WeightedDigraph V} {u v : V} {d : ℝ≥0∞} :
    d ≤ G.dist u v ↔ ∀ p : G.DWalk u v, d ≤ p.walkWeight :=
  le_iInf_iff

@[simp]
lemma dist_self (G : WeightedDigraph V) (u : V) : G.dist u u = 0 :=
  le_antisymm (G.dist_le_walkWeight .nil) bot_le

lemma dist_le_edge {G : WeightedDigraph V} {u v : V} (h : G.Adj u v) :
    G.dist u v ≤ ENNReal.ofReal (G.weight u v) := by
  have h1 := G.dist_le_walkWeight (.cons h .nil)
  simpa using h1

lemma dist_triangle (G : WeightedDigraph V) (u v w : V) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  rw [dist, dist]
  calc G.dist u w
      ≤ ⨅ (p : G.DWalk u v), ⨅ (q : G.DWalk v w), (p.walkWeight + q.walkWeight) := by
        refine le_iInf fun p ↦ le_iInf fun q ↦ ?_
        rw [← DWalk.walkWeight_append]
        exact G.dist_le_walkWeight (p.append q)
    _ = ⨅ (p : G.DWalk u v), (p.walkWeight + ⨅ (q : G.DWalk v w), q.walkWeight) := by
        congr 1; ext p; rw [ENNReal.add_iInf]
    _ = (⨅ (p : G.DWalk u v), p.walkWeight) + (⨅ (q : G.DWalk v w), q.walkWeight) := by
        rw [ENNReal.iInf_add]

lemma dist_eq_top_iff {G : WeightedDigraph V} {u v : V} :
    G.dist u v = ⊤ ↔ ¬ G.Reachable u v := by
  constructor
  · intro htop ⟨p⟩
    have hle : G.dist u v ≤ p.walkWeight := G.dist_le_walkWeight p
    rw [htop] at hle
    exact p.walkWeight_ne_top (top_unique hle)
  · intro hnr
    rw [dist, eq_top_iff, le_iInf_iff]
    intro p
    exact False.elim (hnr ⟨p⟩)

lemma dist_ne_top_iff {G : WeightedDigraph V} {u v : V} :
    G.dist u v ≠ ⊤ ↔ G.Reachable u v := by
  rw [ne_eq, dist_eq_top_iff, not_not]

lemma dist_lt_top_iff {G : WeightedDigraph V} {u v : V} :
    G.dist u v < ⊤ ↔ G.Reachable u v := by
  rw [lt_top_iff_ne_top, dist_ne_top_iff]

lemma dist_induce_ge (G : WeightedDigraph V) (A : Set V) (u v : A) :
    G.dist u.1 v.1 ≤ (G.induce A).dist u v := by
  refine le_dist_iff.mpr fun p ↦ ?_
  let p' : G.DWalk u.1 v.1 := p.map Subtype.val (fun _ _ h ↦ induce_adj.mp h)
  have hwt : p'.walkWeight = p.walkWeight :=
    p.walkWeight_map_eq Subtype.val (fun _ _ h ↦ induce_adj.mp h) (fun _ _ _ ↦ rfl)
  rw [← hwt]
  exact G.dist_le_walkWeight p'

/-- Weight of a vertex list along consecutive edges in `G`. -/
noncomputable def listWeight (G : WeightedDigraph V) : List V → ℝ≥0∞
  | [] => 0
  | [_] => 0
  | a :: b :: rest => ENNReal.ofReal (G.weight a b) + listWeight G (b :: rest)

lemma listWeight_singleton (G : WeightedDigraph V) (v : V) :
    listWeight G [v] = 0 := by
  unfold listWeight; rfl

lemma listWeight_nil (G : WeightedDigraph V) :
    listWeight G [] = 0 := by
  unfold listWeight; rfl

lemma listWeight_cons_cons (G : WeightedDigraph V) (a b : V) (rest : List V) :
    listWeight G (a :: b :: rest) = ENNReal.ofReal (G.weight a b) + listWeight G (b :: rest) := by
  simp [listWeight]

lemma listWeight_ofDWalk {G : WeightedDigraph V} {u v : V} (p : G.DWalk u v) :
    listWeight G p.support = p.walkWeight := by
  induction p with
  | nil => simp [listWeight]
  | @cons a b c hab q ih =>
    cases q with
    | nil => simp [listWeight]
    | cons hbc q' =>
      rw [DWalk.support_cons, DWalk.support_cons, DWalk.walkWeight_cons]
      change ENNReal.ofReal (G.weight a b) + listWeight G (b :: q'.support) =
        ENNReal.ofReal (G.weight a b) + (DWalk.cons hbc q').walkWeight
      rw [← DWalk.support_cons hbc q', ih]

/-- On a finite digraph, every reachable pair `(u, v)` has a simple path attaining `G.dist u v`. -/
theorem exists_isPath_walkWeight_eq_dist [Finite V] {G : WeightedDigraph V} {u v : V}
    (hreach : G.Reachable u v) :
    ∃ p : G.DWalk u v, p.IsPath ∧ p.walkWeight = G.dist u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set ℝ≥0∞ := {w | ∃ p : G.DWalk u v, p.IsPath ∧ p.walkWeight = w}
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀⟩ := hreach
    obtain ⟨q, hq, _, _, _⟩ := p₀.exists_isPath_le
    exact ⟨q.walkWeight, q, hq, rfl⟩
  have hS_fin : S.Finite := by
    let L : Set (List V) := {l | l.length ≤ Fintype.card V}
    have hL_fin : L.Finite := by
      let f : L → Σ k : Fin (Fintype.card V + 1), Fin k.1 → V :=
        fun ⟨l, hl⟩ ↦ ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i ↦ l[i.1]'i.2⟩
      have hf_inj : Function.Injective f := by
        intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
        have hlen : l₁.length = l₂.length := congrArg (fun x ↦ x.1.1) heq
        apply Subtype.ext
        refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
        have hdep : (⟨⟨l₁.length, Nat.lt_succ_of_le hl₁⟩, fun j : Fin l₁.length ↦ l₁[j.1]'j.2⟩ :
            Σ k : Fin (Fintype.card V + 1), Fin k.1 → V) =
            ⟨⟨l₂.length, Nat.lt_succ_of_le hl₂⟩, fun j : Fin l₂.length ↦ l₂[j.1]'j.2⟩ := heq
        have hfun : HEq (fun j : Fin l₁.length ↦ l₁[j.1]'j.2)
            (fun j : Fin l₂.length ↦ l₂[j.1]'j.2) := (Sigma.mk.inj_iff.mp hdep).2
        have hfn : ∀ (k₁ k₂ : ℕ) (g₁ : Fin k₁ → V) (g₂ : Fin k₂ → V),
            k₁ = k₂ → HEq g₁ g₂ → ∀ (i : ℕ) (h₁ : i < k₁) (h₂ : i < k₂),
              g₁ ⟨i, h₁⟩ = g₂ ⟨i, h₂⟩ := by
          rintro k _ g₁ g₂ rfl hg i h₁ _
          cases eq_of_heq hg; rfl
        exact hfn l₁.length l₂.length _ _ hlen hfun i hi₁ hi₂
      have : Finite L := Finite.of_injective f hf_inj
      exact Set.toFinite L
    have hS_sub : S ⊆ listWeight G '' L := by
      rintro w ⟨p, hp, rfl⟩
      exact ⟨p.support, hp.length_le_card, listWeight_ofDWalk p⟩
    exact (hL_fin.image (listWeight G)).subset hS_sub
  obtain ⟨w_min, hw_mem, hw_le⟩ := hS_fin.exists_minimalFor id S hS_ne
  obtain ⟨p_min, hp_path, hp_wt⟩ := hw_mem
  refine ⟨p_min, hp_path, le_antisymm ?_ (G.dist_le_walkWeight p_min)⟩
  rw [hp_wt]
  refine le_dist_iff.mpr fun p ↦ ?_
  obtain ⟨q, hq_path, hq_wt, _, _⟩ := p.exists_isPath_le
  have hqw : q.walkWeight ∈ S := ⟨q, hq_path, rfl⟩
  have hle : w_min ≤ q.walkWeight := by
    by_contra hlt
    push Not at hlt
    have := hw_le hqw (le_of_lt hlt)
    exact not_lt_of_ge this hlt
  exact hle.trans hq_wt

lemma dist_pos_of_ne [Finite V] {G : WeightedDigraph V} (hpos : G.IsPosWeighted)
    {u v : V} (hne : u ≠ v) : 0 < G.dist u v := by
  by_cases hreach : G.Reachable u v
  · obtain ⟨p, _, hp⟩ := exists_isPath_walkWeight_eq_dist hreach
    rw [← hp]
    apply p.walkWeight_pos_of_pos_length hpos
    cases p with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  · rw [dist_eq_top_iff.mpr hreach]
    exact ENNReal.zero_lt_top

/-- Bellman optimality along a shortest walk: for every vertex `x` on a walk attaining
`G.dist u v`, `G.dist u x + G.dist x v = G.dist u v`. -/
theorem dist_add_dist_eq_of_mem_shortest {G : WeightedDigraph V} {u v x : V}
    (p : G.DWalk u v) (hp : p.walkWeight = G.dist u v) (hx : x ∈ p.support) :
    G.dist u x + G.dist x v = G.dist u v := by
  obtain ⟨p₁, p₂, hwt, _, _, _⟩ := p.exists_split_of_mem_support hx
  refine le_antisymm ?_ (G.dist_triangle u x v)
  calc G.dist u x + G.dist x v
      ≤ p₁.walkWeight + p₂.walkWeight :=
        add_le_add (G.dist_le_walkWeight p₁) (G.dist_le_walkWeight p₂)
    _ = p.walkWeight := hwt
    _ = G.dist u v := hp

/-- If a shortest walk `p` from `u` to `v` stays inside `A ⊆ V`, then
`(G.induce A).dist u v = G.dist u.1 v.1`. -/
theorem dist_induce_eq_of_mem_shortest {G : WeightedDigraph V} {A : Set V} {u v : A}
    (p : G.DWalk u.1 v.1) (hp : p.walkWeight = G.dist u.1 v.1)
    (hA : ∀ z ∈ p.support, z ∈ A) :
    (G.induce A).dist u v = G.dist u.1 v.1 := by
  refine le_antisymm ?_ (G.dist_induce_ge A u v)
  have h1 := (G.induce A).dist_le_walkWeight (p.restrict hA)
  simpa [DWalk.walkWeight_restrict, hp] using h1

/-- A simple directed path in `G`, represented as a nonempty duplicate-free list of vertices
forming a directed chain. -/
@[ext]
structure SimpleDipath (G : WeightedDigraph V) where
  /-- Ordered vertices of the directed path. -/
  verts : List V
  /-- The path has at least one vertex. -/
  nonempty : verts ≠ []
  /-- The path visits no vertex twice. -/
  nodup : verts.Nodup
  /-- Consecutive vertices form directed edges of `G`. -/
  isChain : verts.IsChain G.Adj

namespace SimpleDipath

variable {G : WeightedDigraph V}

/-- Singleton simple dipath consisting of a single vertex `v`. -/
def singleton (G : WeightedDigraph V) (v : V) : SimpleDipath G where
  verts := [v]
  nonempty := List.cons_ne_nil v []
  nodup := List.nodup_singleton v
  isChain := List.isChain_singleton v

@[simp]
lemma singleton_verts (G : WeightedDigraph V) (v : V) :
    (singleton G v).verts = [v] := by
  unfold singleton; rfl

/-- Construct a `SimpleDipath` from a simple `DWalk`. -/
def ofDWalk {u v : V} (p : G.DWalk u v) (hp : p.IsPath) : SimpleDipath G where
  verts := p.support
  nonempty := p.support_ne_nil
  nodup := hp
  isChain := p.isChain_support

@[simp]
lemma ofDWalk_verts {u v : V} (p : G.DWalk u v) (hp : p.IsPath) :
    (ofDWalk p hp).verts = p.support := by
  unfold ofDWalk; rfl

/-- Total weight of a simple dipath. -/
noncomputable def totalWeight (P : SimpleDipath G) : ℝ≥0∞ :=
  listWeight G P.verts

lemma totalWeight_eq (P : SimpleDipath G) :
    P.totalWeight = listWeight G P.verts := by
  unfold totalWeight; rfl

/-- Prefix weight from index `0` to index `k` along `P` (sum of edges `0..k-1`). -/
noncomputable def prefixWeight (P : SimpleDipath G) (k : ℕ) : ℝ≥0∞ :=
  listWeight G (P.verts.take (k + 1))

lemma listWeight_take_succ {l : List V} {k : ℕ} (hk : k + 1 < l.length) :
    listWeight G (l.take (k + 2)) =
      listWeight G (l.take (k + 1)) +
        ENNReal.ofReal (G.weight (l[k]'(by omega)) (l[k + 1]'hk)) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases rest with
    | nil => simp at hk
    | cons b tail =>
      cases k with
      | zero =>
        simp [listWeight]
      | succ k' =>
        simp only [List.length_cons] at hk
        have hk' : k' + 1 < (b :: tail).length := by simp; omega
        change ENNReal.ofReal (G.weight a b) + listWeight G ((b :: tail).take (k' + 2)) =
          (ENNReal.ofReal (G.weight a b) + listWeight G ((b :: tail).take (k' + 1))) +
          ENNReal.ofReal (G.weight ((b :: tail)[k']'(by simp; omega)) ((b :: tail)[k' + 1]'hk'))
        rw [ih hk', add_assoc]

lemma prefixWeight_zero (P : SimpleDipath G) : P.prefixWeight 0 = 0 := by
  cases h : P.verts with
  | nil => exact (P.nonempty h).elim
  | cons a rest => simp [prefixWeight, h, listWeight]

lemma prefixWeight_mono (P : SimpleDipath G) {i j : ℕ} (hij : i ≤ j)
    (hj : j < P.verts.length) : P.prefixWeight i ≤ P.prefixWeight j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi; exact le_rfl
  | succ j' ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hij' : i ≤ j' := Nat.lt_succ_iff.mp hlt
      have h1 := ih hij' (Nat.lt_of_succ_lt hj)
      have h2 : P.prefixWeight (j' + 1) = P.prefixWeight j' +
          ENNReal.ofReal (G.weight (P.verts[j']'(by omega)) (P.verts[j' + 1]'hj)) :=
        listWeight_take_succ hj
      rw [h2]
      exact h1.trans le_self_add

lemma prefixWeight_last (P : SimpleDipath G) :
    P.prefixWeight (P.verts.length - 1) = P.totalWeight := by
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil P.nonempty
  have heq : P.verts.length - 1 + 1 = P.verts.length := by omega
  simp [prefixWeight, totalWeight, heq]

lemma prefixWeight_ne_top (P : SimpleDipath G) (k : ℕ) : P.prefixWeight k ≠ ⊤ := by
  unfold prefixWeight
  generalize P.verts.take (k + 1) = l
  induction l with
  | nil => simp [listWeight]
  | cons a rest ih =>
    cases rest with
    | nil => simp [listWeight]
    | cons b tail =>
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ih⟩

lemma totalWeight_ne_top (P : SimpleDipath G) : P.totalWeight ≠ ⊤ := by
  rw [← P.prefixWeight_last]
  exact P.prefixWeight_ne_top _

/-- Distance from `u` to `v` along the simple dipath `P` (`⊤` if `u` or `v` is not on `P`
or if `v` precedes `u` on `P`). -/
noncomputable def pathDist (P : SimpleDipath G) (u v : V) : ℝ≥0∞ := by
  classical
  exact if u ∈ P.verts ∧ v ∈ P.verts ∧ P.verts.idxOf u ≤ P.verts.idxOf v then
    P.prefixWeight (P.verts.idxOf v) - P.prefixWeight (P.verts.idxOf u)
  else ⊤

lemma pathDist_getElem (P : SimpleDipath G) {i j : Fin P.verts.length} (hij : i ≤ j) :
    P.pathDist (P.verts[i.1]) (P.verts[j.1]) = P.prefixWeight j.1 - P.prefixWeight i.1 := by
  classical
  unfold pathDist
  have hi_mem : P.verts[i.1] ∈ P.verts := List.getElem_mem i.2
  have hj_mem : P.verts[j.1] ∈ P.verts := List.getElem_mem j.2
  have hi_idx : P.verts.idxOf P.verts[i.1] = i.1 := P.nodup.idxOf_getElem i.1 i.2
  have hj_idx : P.verts.idxOf P.verts[j.1] = j.1 := P.nodup.idxOf_getElem j.1 j.2
  rw [hi_idx, hj_idx]
  simp [hi_mem, hj_mem, hij]

lemma exists_indices_of_pathDist_ne_top (P : SimpleDipath G) {u v : V} (h : P.pathDist u v ≠ ⊤) :
    ∃ i j : Fin P.verts.length, i ≤ j ∧ P.verts[i.1] = u ∧ P.verts[j.1] = v := by
  classical
  unfold pathDist at h
  split_ifs at h with hcond
  · have hi : P.verts.idxOf u < P.verts.length := List.idxOf_lt_length_of_mem hcond.1
    have hj : P.verts.idxOf v < P.verts.length := List.idxOf_lt_length_of_mem hcond.2.1
    exact ⟨⟨P.verts.idxOf u, hi⟩, ⟨P.verts.idxOf v, hj⟩, hcond.2.2,
      List.getElem_idxOf hi, List.getElem_idxOf hj⟩
  · exact (h rfl).elim

lemma pathDist_self_of_mem (P : SimpleDipath G) {u : V} (hu : u ∈ P.verts) :
    P.pathDist u u = 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  have h := P.pathDist_getElem (i := ⟨i, hi⟩) (j := ⟨i, hi⟩) le_rfl
  simpa using h

lemma pathDist_add_eq (P : SimpleDipath G) {i m j : Fin P.verts.length}
    (him : i ≤ m) (hmj : m ≤ j) :
    P.pathDist P.verts[i.1] P.verts[m.1] + P.pathDist P.verts[m.1] P.verts[j.1] =
      P.pathDist P.verts[i.1] P.verts[j.1] := by
  rw [P.pathDist_getElem him, P.pathDist_getElem hmj, P.pathDist_getElem (him.trans hmj)]
  have h1 : P.prefixWeight i.1 ≤ P.prefixWeight m.1 := P.prefixWeight_mono him m.2
  have h2 : P.prefixWeight m.1 ≤ P.prefixWeight j.1 := P.prefixWeight_mono hmj j.2
  rw [add_comm (P.prefixWeight m.1 - P.prefixWeight i.1),
      tsub_add_tsub_cancel h2 h1]

/-- Extract the directed walk in `G` from `P.verts[i]` to `P.verts[j]` for `i ≤ j`. -/
lemma exists_dwalk_of_le (P : SimpleDipath G) {i j : Fin P.verts.length} (hij : i ≤ j) :
    ∃ p : G.DWalk P.verts[i.1] P.verts[j.1],
      p.walkWeight = P.pathDist P.verts[i.1] P.verts[j.1] := by
  rw [P.pathDist_getElem hij]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d := ⟨j.1 - i.1, by omega⟩
  induction d generalizing j with
  | zero =>
    have hij_eq : j = i := Fin.ext (by omega)
    subst hij_eq
    exact ⟨.nil, by simp⟩
  | succ d' ih =>
    have hj' : i.1 + d' < P.verts.length := by omega
    have hle' : i ≤ ⟨i.1 + d', hj'⟩ := by simp [Fin.le_def]
    obtain ⟨p, hp⟩ := ih hle' rfl
    have hj_eq : j.1 = (i.1 + d') + 1 := by omega
    have hadj : G.Adj P.verts[i.1 + d'] P.verts[j.1] := by
      have hch := List.isChain_iff_getElem.mp P.isChain (i.1 + d') (by omega)
      convert hch using 2
    refine ⟨p.append (.cons hadj .nil), ?_⟩
    rw [DWalk.walkWeight_append, hp, DWalk.walkWeight_cons, DWalk.walkWeight_nil, add_zero]
    have hstep : P.prefixWeight j.1 = P.prefixWeight (i.1 + d') +
        ENNReal.ofReal (G.weight P.verts[i.1 + d'] P.verts[j.1]) := by
      have h := listWeight_take_succ (G := G) (l := P.verts) (k := i.1 + d') (by omega)
      have h' : P.prefixWeight ((i.1 + d') + 1) = P.prefixWeight (i.1 + d') +
          ENNReal.ofReal (G.weight P.verts[i.1 + d'] P.verts[(i.1 + d') + 1]) := h
      simpa [hj_eq] using h'
    rw [hstep]
    have hmono : P.prefixWeight i.1 ≤ P.prefixWeight (i.1 + d') := P.prefixWeight_mono hle' hj'
    rw [ENNReal.sub_add_eq_add_sub hmono (P.prefixWeight_ne_top i.1)]

/-- Every path distance along `P` upper-bounds the shortest-path distance in `G`. -/
lemma dist_le_pathDist (P : SimpleDipath G) (u v : V) :
    G.dist u v ≤ P.pathDist u v := by
  classical
  by_cases h : u ∈ P.verts ∧ v ∈ P.verts ∧ P.verts.idxOf u ≤ P.verts.idxOf v
  · have hi : P.verts.idxOf u < P.verts.length := List.idxOf_lt_length_of_mem h.1
    have hj : P.verts.idxOf v < P.verts.length := List.idxOf_lt_length_of_mem h.2.1
    have hu_eq : P.verts[P.verts.idxOf u]'hi = u := List.getElem_idxOf hi
    have hv_eq : P.verts[P.verts.idxOf v]'hj = v := List.getElem_idxOf hj
    obtain ⟨p, hp⟩ := P.exists_dwalk_of_le
      (i := ⟨P.verts.idxOf u, hi⟩) (j := ⟨P.verts.idxOf v, hj⟩) h.2.2
    have hle := G.dist_le_walkWeight p
    rw [hp] at hle
    simpa [hu_eq, hv_eq] using hle
  · unfold pathDist
    simp [h]

lemma pathDist_le_totalWeight (P : SimpleDipath G) {i j : Fin P.verts.length} (hij : i ≤ j) :
    P.pathDist P.verts[i.1] P.verts[j.1] ≤ P.totalWeight := by
  rw [P.pathDist_getElem hij, ← P.prefixWeight_last]
  have hle : P.prefixWeight j.1 ≤ P.prefixWeight (P.verts.length - 1) :=
    P.prefixWeight_mono (by omega) (by have := List.length_pos_of_ne_nil P.nonempty; omega)
  exact tsub_le_self.trans hle

end SimpleDipath

section AspectRatio

variable [Fintype V]

/-- Set of ordered pairs of distinct reachable vertices in `G`. -/
noncomputable def posReachablePairs (G : WeightedDigraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ G.Reachable p.1 p.2

/-- Minimum strictly positive finite distance in `G` (defaults to `1` if `G` has no edges). -/
noncomputable def minPosDist (G : WeightedDigraph V) : ℝ :=
  if h : (G.posReachablePairs).Nonempty then
    (G.posReachablePairs.image fun p ↦ (G.dist p.1 p.2).toReal).min' (h.image _)
  else 1

/-- Maximum finite distance between distinct reachable vertices in `G` (defaults to `1` if `G`
has no edges). -/
noncomputable def maxFinDist (G : WeightedDigraph V) : ℝ :=
  if h : (G.posReachablePairs).Nonempty then
    (G.posReachablePairs.image fun p ↦ (G.dist p.1 p.2).toReal).max' (h.image _)
  else 1

/-- Aspect ratio `Φ` of `G`: ratio of maximum to minimum positive finite distance
(Preliminaries, Section 2; defaults to `1` when `G` has no edges). -/
noncomputable def aspectRatio (G : WeightedDigraph V) : ℝ :=
  G.maxFinDist / G.minPosDist

lemma aspectRatio_eq (G : WeightedDigraph V) :
    G.aspectRatio = G.maxFinDist / G.minPosDist := by
  unfold aspectRatio; rfl

lemma minPosDist_pos (G : WeightedDigraph V) (hpos : G.IsPosWeighted) :
    0 < G.minPosDist := by
  unfold minPosDist
  split_ifs with h
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    simp only [posReachablePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ENNReal.toReal_pos (ne_of_gt (dist_pos_of_ne hpos hp.1))
      (dist_ne_top_iff.mpr hp.2)
  · norm_num

lemma minPosDist_le_dist (G : WeightedDigraph V) {u v : V}
    (hne : u ≠ v) (hreach : G.Reachable u v) :
    G.minPosDist ≤ (G.dist u v).toReal := by
  have hmem : (u, v) ∈ G.posReachablePairs := by
    unfold posReachablePairs
    simp [hne, hreach]
  unfold minPosDist
  split_ifs with h
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩)
  · exact (h ⟨(u, v), hmem⟩).elim

lemma dist_le_maxFinDist (G : WeightedDigraph V) {u v : V}
    (hne : u ≠ v) (hreach : G.Reachable u v) :
    (G.dist u v).toReal ≤ G.maxFinDist := by
  have hmem : (u, v) ∈ G.posReachablePairs := by
    unfold posReachablePairs
    simp [hne, hreach]
  unfold maxFinDist
  split_ifs with h
  · exact Finset.le_max' (s := _) ((G.dist u v).toReal)
      (Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩)
  · exact (h ⟨(u, v), hmem⟩).elim

lemma one_le_aspectRatio (G : WeightedDigraph V) (hpos : G.IsPosWeighted) :
    1 ≤ G.aspectRatio := by
  unfold aspectRatio
  have hmin_pos : 0 < G.minPosDist := G.minPosDist_pos hpos
  rw [one_le_div hmin_pos]
  unfold minPosDist maxFinDist
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    have h1 := Finset.min'_le (G.posReachablePairs.image fun p ↦ (G.dist p.1 p.2).toReal)
      ((G.dist p.1 p.2).toReal) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have h2 := Finset.le_max' (G.posReachablePairs.image fun p ↦ (G.dist p.1 p.2).toReal)
      ((G.dist p.1 p.2).toReal) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    exact h1.trans h2
  · exact le_rfl

lemma aspectRatio_lt_two_imp_adj (G : WeightedDigraph V) (hpos : G.IsPosWeighted)
    (hΦ : G.aspectRatio < 2) {u v : V} (hne : u ≠ v) (hreach : G.Reachable u v) :
    G.Adj u v ∧ ENNReal.ofReal (G.weight u v) = G.dist u v := by
  obtain ⟨p, hp_path, hp_wt⟩ := exists_isPath_walkWeight_eq_dist hreach
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ huw q =>
    cases q with
    | nil =>
      simp only [DWalk.walkWeight_cons, DWalk.walkWeight_nil, add_zero] at hp_wt
      exact ⟨huw, hp_wt⟩
    | @cons _ z _ hwz q' =>
      exfalso
      have hne1 : u ≠ w := fun h ↦ G.loopless u (h ▸ huw)
      have hne2 : w ≠ v := by
        intro h
        have hmem2 : w ∈ q'.support := by rw [h]; exact q'.end_mem_support
        have hnodup := (DWalk.isPath_cons_iff.mp (DWalk.isPath_cons_iff.mp hp_path).2).1
        exact hnodup hmem2
      have h1 : G.minPosDist ≤ (G.dist u w).toReal :=
        G.minPosDist_le_dist hne1 (reachable_of_adj huw)
      have h2 : G.minPosDist ≤ (G.dist w v).toReal :=
        G.minPosDist_le_dist hne2 ⟨.cons hwz q'⟩
      have hsum : G.dist u w + G.dist w v = G.dist u v :=
        dist_add_dist_eq_of_mem_shortest (.cons huw (.cons hwz q')) hp_wt
          (List.mem_cons_of_mem _ (DWalk.start_mem_support _))
      have hnt1 : G.dist u w ≠ ⊤ := dist_ne_top_iff.mpr (reachable_of_adj huw)
      have hnt2 : G.dist w v ≠ ⊤ := dist_ne_top_iff.mpr ⟨.cons hwz q'⟩
      have hsumR : (G.dist u w).toReal + (G.dist w v).toReal = (G.dist u v).toReal := by
        rw [← ENNReal.toReal_add hnt1 hnt2, hsum]
      have hmax : (G.dist u v).toReal ≤ G.maxFinDist := G.dist_le_maxFinDist hne hreach
      have hmin_pos : 0 < G.minPosDist := G.minPosDist_pos hpos
      have hlt : G.maxFinDist < 2 * G.minPosDist := by
        unfold aspectRatio at hΦ
        rwa [div_lt_iff₀ hmin_pos] at hΦ
      linarith

end AspectRatio

/-- A weighted digraph is a directed acyclic graph (DAG) if it contains no directed cycle
(Preliminaries, Section 2). -/
def IsDAG (G : WeightedDigraph V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen G.Adj v v

lemma isDAG_empty (V : Type u) : (empty V).IsDAG := by
  intro v h
  cases h with
  | single h' => exact (empty_adj _ _).mp h'
  | tail _ h' => exact (empty_adj _ _).mp h'

/-- Any digraph admitting a strictly increasing rank function into a preorder is a DAG. -/
theorem isDAG_of_rank {α : Type*} [Preorder α] {G : WeightedDigraph V} (f : V → α)
    (hf : ∀ ⦃u v : V⦄, G.Adj u v → f u < f v) : G.IsDAG := by
  have htrans : ∀ ⦃u v : V⦄, Relation.TransGen G.Adj u v → f u < f v := by
    intro u v h
    induction h with
    | single h' => exact hf h'
    | tail _ h' ih => exact lt_trans ih (hf h')
  intro v h
  exact lt_irrefl (f v) (htrans h)

/-- A bijection `ord : V ≃ Fin (Fintype.card V)` is a topological order of `G` if every edge
`(u, v)` satisfies `ord u < ord v` (Preliminaries, Section 2). -/
def IsTopologicalOrder [Fintype V] (G : WeightedDigraph V)
    (ord : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ord u < ord v

lemma isTopologicalOrder_iff [Fintype V] {G : WeightedDigraph V}
    {ord : V ≃ Fin (Fintype.card V)} :
    G.IsTopologicalOrder ord ↔ ∀ ⦃u v : V⦄, G.Adj u v → ord u < ord v := Iff.rfl

lemma IsTopologicalOrder.isDAG [Fintype V] {G : WeightedDigraph V}
    {ord : V ≃ Fin (Fintype.card V)} (h : G.IsTopologicalOrder ord) : G.IsDAG :=
  isDAG_of_rank ord h

lemma IsDAG.not_adj_of_adj {G : WeightedDigraph V} (h : G.IsDAG) {u v : V}
    (huv : G.Adj u v) : ¬ G.Adj v u := fun hvu ↦
  h u (Relation.TransGen.head huv (Relation.TransGen.single hvu))

lemma IsDAG.exists_source [Finite V] [Nonempty V] {G : WeightedDigraph V} (h : G.IsDAG) :
    ∃ s : V, ∀ u : V, ¬ G.Adj u s := by
  classical
  have : Std.Irrefl (Relation.TransGen G.Adj) := ⟨h⟩
  have hwf : WellFounded (Relation.TransGen G.Adj) :=
    Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.Adj)
  exact ⟨hwf.min Set.univ Set.univ_nonempty, fun u hu ↦
    hwf.not_lt_min Set.univ (Set.mem_univ u) (Relation.TransGen.single hu)⟩

/-- Every finite DAG admits a topological order `V ≃ Fin (Fintype.card V)`. -/
theorem IsDAG.exists_topologicalOrder [Fintype V] {G : WeightedDigraph V} (h : G.IsDAG) :
    ∃ ord : V ≃ Fin (Fintype.card V), G.IsTopologicalOrder ord := by
  classical
  suffices ∀ (n : ℕ) (W : Type u) [Fintype W] (H : WeightedDigraph W),
      Fintype.card W = n → H.IsDAG → ∃ ord : W ≃ Fin n, ∀ ⦃u v : W⦄, H.Adj u v → ord u < ord v by
    exact this (Fintype.card V) V G rfl h
  intro n
  induction n with
  | zero =>
    intro W _ H hcard _
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty W (Fin 0), fun u _ _ ↦ isEmptyElim u⟩
  | succ m ih =>
    intro W _ H hcard hDAG
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨s, hs⟩ := hDAG.exists_source
    let W' := {w : W // w ≠ s}
    have hcard' : Fintype.card W' = m := by
      have h1 : Fintype.card {w : W // ¬ w = s} = Fintype.card W - Fintype.card {w : W // w = s} :=
        Fintype.card_subtype_compl (fun w : W ↦ w = s)
      have h2 : Fintype.card {w : W // w = s} = 1 := Fintype.card_unique
      change Fintype.card {w : W // ¬ w = s} = m
      omega
    let H' : WeightedDigraph W' := H.induce {w : W | w ≠ s}
    have hDAG' : H'.IsDAG := by
      have hmap : ∀ ⦃x y : W'⦄, Relation.TransGen H'.Adj x y → Relation.TransGen H.Adj x.1 y.1 := by
        intro x y hxy
        induction hxy with
        | single h' => exact Relation.TransGen.single (induce_adj.mp h')
        | tail _ h' ih' => exact Relation.TransGen.tail ih' (induce_adj.mp h')
      intro x hx
      exact hDAG x.1 (hmap hx)
    obtain ⟨ord', hord'⟩ := ih W' H' hcard' hDAG'
    let e : W ≃ Fin (m + 1) :=
      { toFun := fun w ↦ if hw : w = s then 0 else (ord' ⟨w, hw⟩).succ
        invFun := fun i ↦ if hi : i = 0 then s else (ord'.symm (i.pred hi)).1
        left_inv := fun w ↦ by
          by_cases hw : w = s
          · simp [hw]
          · simp [hw, Fin.succ_ne_zero]
        right_inv := fun i ↦ by
          by_cases hi : i = 0
          · simp [hi]
          · have hne : (ord'.symm (i.pred hi)).1 ≠ s := (ord'.symm (i.pred hi)).2
            simp [hi, hne] }
    refine ⟨e, fun u v huv ↦ ?_⟩
    have hv_ne : v ≠ s := fun hvs ↦ hs u (hvs ▸ huv)
    by_cases hu : u = s
    · simp only [e, Equiv.coe_fn_mk, hu, ↓reduceDIte, hv_ne]
      exact Fin.succ_pos _
    · simp only [e, Equiv.coe_fn_mk, hu, hv_ne, ↓reduceDIte]
      exact Fin.succ_lt_succ_iff.mpr
        (hord' (induce_adj.mpr huv : H'.Adj ⟨u, hu⟩ ⟨v, hv_ne⟩))

/-- The set of extra edges in a collection of Steiner DAGs `D : Fin g → WeightedDigraph (V ⊕ S)`
not already present in `G` (Definition 1, Sparsity). -/
def extraEdgeSet (G : WeightedDigraph V) {g : ℕ} {S : Type v}
    (D : Fin g → WeightedDigraph (V ⊕ S)) : Set ((V ⊕ S) × (V ⊕ S)) :=
  {e | (∃ i : Fin g, (D i).Adj e.1 e.2) ∧
    ¬ (∃ u v : V, e = (Sum.inl u, Sum.inl v) ∧ G.Adj u v)}

lemma mem_extraEdgeSet_iff {G : WeightedDigraph V} {g : ℕ} {S : Type v}
    {D : Fin g → WeightedDigraph (V ⊕ S)} {e : (V ⊕ S) × (V ⊕ S)} :
    e ∈ extraEdgeSet G D ↔
      (∃ i : Fin g, (D i).Adj e.1 e.2) ∧
        ¬ (∃ u v : V, e = (Sum.inl u, Sum.inl v) ∧ G.Adj u v) := Iff.rfl

/-- The set of extra edges in a collection of non-Steiner DAGs `D : Fin g → WeightedDigraph V`
not already present in `G`. -/
def nonSteinerExtraEdgeSet (G : WeightedDigraph V) {g : ℕ}
    (D : Fin g → WeightedDigraph V) : Set (V × V) :=
  {e | (∃ i : Fin g, (D i).Adj e.1 e.2) ∧ ¬ G.Adj e.1 e.2}

lemma mem_nonSteinerExtraEdgeSet_iff {G : WeightedDigraph V} {g : ℕ}
    {D : Fin g → WeightedDigraph V} {e : V × V} :
    e ∈ nonSteinerExtraEdgeSet G D ↔ (∃ i : Fin g, (D i).Adj e.1 e.2) ∧ ¬ G.Adj e.1 e.2 := Iff.rfl

/-- **Definition 1 (`def:DagCover`, Steiner DAG Cover)**:
A collection `D` of `g` DAGs over `V ⊕ S` (with Steiner vertices `S`) is a `(t, g, μ)`-Steiner
DAG cover of `G` if:
1. every `D i` is a DAG;
2. (Dominating) for every `i` and `u, v ∈ V`, `G.dist u v ≤ (D i).dist (.inl u) (.inl v)`;
3. (Stretch) for every reachable `(u, v)`, some `D i` has distance at most `t · d_G(u, v)`;
4. (Sparsity) the total number of extra edges not in `G` is finite and at most `μ`. -/
def IsSteinerDAGCover (G : WeightedDigraph V) (t : ℝ) (g μ : ℕ) {S : Type v}
    (D : Fin g → WeightedDigraph (V ⊕ S)) : Prop :=
  (∀ i : Fin g, (D i).IsDAG) ∧
  (∀ i : Fin g, ∀ u v : V, G.dist u v ≤ (D i).dist (Sum.inl u) (Sum.inl v)) ∧
  (∀ u v : V, G.Reachable u v →
    ∃ i : Fin g, (D i).dist (Sum.inl u) (Sum.inl v) ≤ ENNReal.ofReal t * G.dist u v) ∧
  (extraEdgeSet G D).Finite ∧
  (extraEdgeSet G D).ncard ≤ μ

lemma isSteinerDAGCover_iff {G : WeightedDigraph V} {t : ℝ} {g μ : ℕ} {S : Type v}
    {D : Fin g → WeightedDigraph (V ⊕ S)} :
    G.IsSteinerDAGCover t g μ D ↔
      (∀ i : Fin g, (D i).IsDAG) ∧
      (∀ i : Fin g, ∀ u v : V, G.dist u v ≤ (D i).dist (Sum.inl u) (Sum.inl v)) ∧
      (∀ u v : V, G.Reachable u v →
        ∃ i : Fin g, (D i).dist (Sum.inl u) (Sum.inl v) ≤ ENNReal.ofReal t * G.dist u v) ∧
      (extraEdgeSet G D).Finite ∧
      (extraEdgeSet G D).ncard ≤ μ := Iff.rfl

/-- **Definition 1 (`def:DagCover`, Non-Steiner DAG Cover)**:
A collection `D` of `g` DAGs on the original vertex set `V` (without Steiner points) satisfying
Dominating, Stretch `t`, and Sparsity `≤ μ`. -/
def IsNonSteinerDAGCover (G : WeightedDigraph V) (t : ℝ) (g μ : ℕ)
    (D : Fin g → WeightedDigraph V) : Prop :=
  (∀ i : Fin g, (D i).IsDAG) ∧
  (∀ i : Fin g, ∀ u v : V, G.dist u v ≤ (D i).dist u v) ∧
  (∀ u v : V, G.Reachable u v →
    ∃ i : Fin g, (D i).dist u v ≤ ENNReal.ofReal t * G.dist u v) ∧
  (nonSteinerExtraEdgeSet G D).Finite ∧
  (nonSteinerExtraEdgeSet G D).ncard ≤ μ

lemma isNonSteinerDAGCover_iff {G : WeightedDigraph V} {t : ℝ} {g μ : ℕ}
    {D : Fin g → WeightedDigraph V} :
    G.IsNonSteinerDAGCover t g μ D ↔
      (∀ i : Fin g, (D i).IsDAG) ∧
      (∀ i : Fin g, ∀ u v : V, G.dist u v ≤ (D i).dist u v) ∧
      (∀ u v : V, G.Reachable u v →
        ∃ i : Fin g, (D i).dist u v ≤ ENNReal.ofReal t * G.dist u v) ∧
      (nonSteinerExtraEdgeSet G D).Finite ∧
      (nonSteinerExtraEdgeSet G D).ncard ≤ μ := Iff.rfl

/-- Lift a non-Steiner DAG on `V` to `V ⊕ PEmpty`. -/
def liftPEmpty (H : WeightedDigraph V) : WeightedDigraph (V ⊕ PEmpty.{u + 1}) where
  Adj x y := match x, y with
    | .inl u, .inl v => H.Adj u v
    | .inr e, _ => PEmpty.elim e
    | _, .inr e => PEmpty.elim e
  loopless x := match x with
    | .inl u => H.loopless u
    | .inr e => PEmpty.elim e
  weight x y := match x, y with
    | .inl u, .inl v => H.weight u v
    | .inr e, _ => PEmpty.elim e
    | _, .inr e => PEmpty.elim e
  weight_nonneg {x y} h := match x, y with
    | .inl _, .inl _ => H.weight_nonneg h
    | .inr e, _ => PEmpty.elim e
    | _, .inr e => PEmpty.elim e

/-- A non-Steiner `(t, g, μ)`-DAG cover is equivalently a Steiner `(t, g, μ)`-DAG cover with
empty Steiner set `PEmpty`. -/
theorem isNonSteinerDAGCover_iff_isSteinerDAGCover_pempty
    (G : WeightedDigraph V) (t : ℝ) (g μ : ℕ) (D : Fin g → WeightedDigraph V) :
    G.IsNonSteinerDAGCover t g μ D ↔
      G.IsSteinerDAGCover t g μ (fun i ↦ (D i).liftPEmpty) := by
  have hdist : ∀ (H : WeightedDigraph V) (u v : V),
      H.liftPEmpty.dist (Sum.inl u) (Sum.inl v) = H.dist u v := by
    intro H u v
    refine le_antisymm ?_ ?_
    · refine le_dist_iff.mpr fun p ↦ ?_
      have hw := H.liftPEmpty.dist_le_walkWeight
        (p.map Sum.inl (fun _ _ h ↦ h))
      rwa [p.walkWeight_map_eq Sum.inl (fun _ _ h ↦ h) (fun _ _ _ ↦ rfl)] at hw
    · refine le_dist_iff.mpr fun p ↦ ?_
      let unl : V ⊕ PEmpty → V := fun x ↦ match x with | .inl w => w | .inr e => PEmpty.elim e
      have hmap : ∀ ⦃x y : V ⊕ PEmpty⦄, H.liftPEmpty.Adj x y → H.Adj (unl x) (unl y) := by
        intro x y h
        cases x with
        | inl a => cases y with
          | inl b => exact h
          | inr e => exact PEmpty.elim e
        | inr e => exact PEmpty.elim e
      have hw : ∀ ⦃x y : V ⊕ PEmpty⦄, H.liftPEmpty.Adj x y →
          H.weight (unl x) (unl y) = H.liftPEmpty.weight x y := by
        intro x y _
        cases x with
        | inl a => cases y with
          | inl b => rfl
          | inr e => exact PEmpty.elim e
        | inr e => exact PEmpty.elim e
      have h1 := H.dist_le_walkWeight (p.map unl hmap)
      rwa [p.walkWeight_map_eq unl hmap hw] at h1
  have hdag : ∀ (H : WeightedDigraph V), H.liftPEmpty.IsDAG ↔ H.IsDAG := by
    intro H
    constructor
    · intro h u hu
      have hmap : ∀ ⦃a b : V⦄, Relation.TransGen H.Adj a b →
          Relation.TransGen H.liftPEmpty.Adj (Sum.inl a) (Sum.inl b) := by
        intro a b hab
        induction hab with
        | single h' => exact Relation.TransGen.single h'
        | tail _ h' ih => exact Relation.TransGen.tail ih h'
      exact h (Sum.inl u) (hmap hu)
    · intro h x hx
      cases x with
      | inr e => exact PEmpty.elim e
      | inl u =>
        let unl : V ⊕ PEmpty → V := fun y ↦ match y with | .inl w => w | .inr e => PEmpty.elim e
        have hlift : ∀ ⦃a b : V ⊕ PEmpty⦄, Relation.TransGen H.liftPEmpty.Adj a b →
            Relation.TransGen H.Adj (unl a) (unl b) := by
          intro a b hab
          induction hab with
          | @single y h' =>
            cases a with
            | inr e => exact PEmpty.elim e
            | inl a' => cases y with
              | inr e => exact PEmpty.elim e
              | inl b' => exact Relation.TransGen.single h'
          | @tail c d _ hcd ih =>
            cases c with
            | inr e => exact PEmpty.elim e
            | inl c' => cases d with
              | inr e => exact PEmpty.elim e
              | inl d' => exact Relation.TransGen.tail ih hcd
        exact h u (hlift hx)
  have hedge : extraEdgeSet G (fun i ↦ (D i).liftPEmpty) =
      (fun e : V × V ↦ (Sum.inl e.1, Sum.inl e.2)) '' nonSteinerExtraEdgeSet G D := by
    ext ⟨x, y⟩
    cases x with
    | inr e => exact PEmpty.elim e
    | inl a =>
      cases y with
      | inr e => exact PEmpty.elim e
      | inl b =>
        simp [extraEdgeSet, nonSteinerExtraEdgeSet, liftPEmpty]
  have hinj : Function.Injective (fun e : V × V ↦ (Sum.inl e.1, Sum.inl e.2) :
      V × V → (V ⊕ PEmpty) × (V ⊕ PEmpty)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  have hfin_iff : (extraEdgeSet G (fun i ↦ (D i).liftPEmpty)).Finite ↔
      (nonSteinerExtraEdgeSet G D).Finite := by
    rw [hedge, Set.finite_image_iff hinj.injOn]
  have hncard_eq : (extraEdgeSet G (fun i ↦ (D i).liftPEmpty)).ncard =
      (nonSteinerExtraEdgeSet G D).ncard := by
    rw [hedge, Set.ncard_image_of_injective _ hinj]
  simp only [IsNonSteinerDAGCover, IsSteinerDAGCover, hdag, hdist, hfin_iff, hncard_eq]

/-- Union of a family of dominating weighted digraphs on `V ⊕ S_k` (with disjoint Steiner blocks
`Σ k, S k`) into a single weighted digraph on `V ⊕ (Σ k, S k)`. -/
noncomputable def disjointSteinerUnion {ι : Type w} {S : ι → Type v}
    (H : (k : ι) → WeightedDigraph (V ⊕ S k)) :
    WeightedDigraph (V ⊕ Σ k : ι, S k) where
  Adj x y := match x, y with
    | .inl u, .inl v => ∃ k, (H k).Adj (.inl u) (.inl v)
    | .inl u, .inr ⟨k, s⟩ => (H k).Adj (.inl u) (.inr s)
    | .inr ⟨k, s⟩, .inl v => (H k).Adj (.inr s) (.inl v)
    | .inr ⟨k₁, s₁⟩, .inr ⟨k₂, s₂⟩ =>
        ∃ hk : k₁ = k₂, (H k₁).Adj (.inr s₁) (.inr (hk ▸ s₂))
  loopless x := match x with
    | .inl u => fun ⟨k, h⟩ ↦ (H k).loopless (.inl u) h
    | .inr ⟨k, s⟩ => fun ⟨_, h⟩ ↦ (H k).loopless (.inr s) h
  weight x y := by
    classical
    exact match x, y with
      | .inl u, .inl v =>
          sInf {r : ℝ | ∃ k, (H k).Adj (.inl u) (.inl v) ∧ r = (H k).weight (.inl u) (.inl v)}
      | .inl u, .inr ⟨k, s⟩ => (H k).weight (.inl u) (.inr s)
      | .inr ⟨k, s⟩, .inl v => (H k).weight (.inr s) (.inl v)
      | .inr ⟨k₁, s₁⟩, .inr ⟨k₂, s₂⟩ =>
          if hk : k₁ = k₂ then (H k₁).weight (.inr s₁) (.inr (hk ▸ s₂)) else 0
  weight_nonneg {x y} h := by
    classical
    cases x with
    | inl u => cases y with
      | inl v =>
        apply Real.sInf_nonneg
        rintro r ⟨k, hk, rfl⟩
        exact (H k).weight_nonneg hk
      | inr ks => exact (H ks.1).weight_nonneg h
    | inr ks => cases y with
      | inl v => exact (H ks.1).weight_nonneg h
      | inr ks' =>
        rcases ks with ⟨k₁, s₁⟩
        rcases ks' with ⟨k₂, s₂⟩
        rcases h with ⟨rfl, h'⟩
        simp only [↓reduceDIte]
        exact (H k₁).weight_nonneg h'

lemma disjointSteinerUnion_adj_inl_inl {ι : Type w} {S : ι → Type v}
    (H : (k : ι) → WeightedDigraph (V ⊕ S k)) (u v : V) :
    (disjointSteinerUnion H).Adj (.inl u) (.inl v) ↔ ∃ k, (H k).Adj (.inl u) (.inl v) := by
  unfold disjointSteinerUnion; rfl

lemma disjointSteinerUnion_adj_inl_inr {ι : Type w} {S : ι → Type v}
    (H : (k : ι) → WeightedDigraph (V ⊕ S k)) (u : V) (k : ι) (s : S k) :
    (disjointSteinerUnion H).Adj (.inl u) (.inr ⟨k, s⟩) ↔ (H k).Adj (.inl u) (.inr s) := by
  unfold disjointSteinerUnion; rfl

lemma disjointSteinerUnion_adj_inr_inl {ι : Type w} {S : ι → Type v}
    (H : (k : ι) → WeightedDigraph (V ⊕ S k)) (k : ι) (s : S k) (v : V) :
    (disjointSteinerUnion H).Adj (.inr ⟨k, s⟩) (.inl v) ↔ (H k).Adj (.inr s) (.inl v) := by
  unfold disjointSteinerUnion; rfl

lemma disjointSteinerUnion_adj_inr_inr {ι : Type w} {S : ι → Type v}
    (H : (k : ι) → WeightedDigraph (V ⊕ S k)) (k₁ k₂ : ι) (s₁ : S k₁) (s₂ : S k₂) :
    (disjointSteinerUnion H).Adj (.inr ⟨k₁, s₁⟩) (.inr ⟨k₂, s₂⟩) ↔
      ∃ hk : k₁ = k₂, (H k₁).Adj (.inr s₁) (.inr (hk ▸ s₂)) := by
  unfold disjointSteinerUnion; rfl

lemma disjointSteinerUnion_weight_inl_inr {ι : Type w} {S : ι → Type v}
    (H : (k : ι) → WeightedDigraph (V ⊕ S k)) (u : V) (k : ι) (s : S k) :
    (disjointSteinerUnion H).weight (.inl u) (.inr ⟨k, s⟩) = (H k).weight (.inl u) (.inr s) := by
  unfold disjointSteinerUnion; rfl

lemma disjointSteinerUnion_weight_inr_inl {ι : Type w} {S : ι → Type v}
    (H : (k : ι) → WeightedDigraph (V ⊕ S k)) (k : ι) (s : S k) (v : V) :
    (disjointSteinerUnion H).weight (.inr ⟨k, s⟩) (.inl v) = (H k).weight (.inr s) (.inl v) := by
  unfold disjointSteinerUnion; rfl

lemma disjointSteinerUnion_weight_inr_inr {ι : Type w} {S : ι → Type v}
    (H : (k : ι) → WeightedDigraph (V ⊕ S k)) (k : ι) (s₁ s₂ : S k) :
    (disjointSteinerUnion H).weight (.inr ⟨k, s₁⟩) (.inr ⟨k, s₂⟩) =
      (H k).weight (.inr s₁) (.inr s₂) := by
  unfold disjointSteinerUnion
  simp

/-- If every component `H k` dominates `G` and has no direct edges between original vertices
(as in our Steiner vertex-gadget unions), then `disjointSteinerUnion H` also dominates `G`
(cf. Section 4, proof of Theorem 3). -/
theorem dist_le_disjointSteinerUnion {ι : Type w} {S : ι → Type v}
    (G : WeightedDigraph V) (H : (k : ι) → WeightedDigraph (V ⊕ S k))
    (hdom : ∀ k u v, G.dist u v ≤ (H k).dist (.inl u) (.inl v))
    (hnoVV : ∀ k u v, ¬ (H k).Adj (.inl u) (.inl v))
    (u v : V) :
    G.dist u v ≤ (disjointSteinerUnion H).dist (.inl u) (.inl v) := by
  classical
  refine le_dist_iff.mpr fun p ↦ ?_
  suffices h : ∀ (n : ℕ) (a b : V) (q : (disjointSteinerUnion H).DWalk (.inl a) (.inl b)),
      q.length ≤ n → G.dist a b ≤ q.walkWeight from h p.length u v p le_rfl
  intro n
  induction n with
  | zero =>
    intro a b q hlen
    cases q with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro a b q hlen
    cases q with
    | nil => simp
    | @cons _ mid _ hstep rest =>
      cases mid with
      | inl w =>
        rcases (disjointSteinerUnion_adj_inl_inl H a w).mp hstep with ⟨k, hk⟩
        exact False.elim (hnoVV k a w hk)
      | inr ks =>
        rcases ks with ⟨k, s⟩
        have hstep' : (H k).Adj (.inl a) (.inr s) :=
          (disjointSteinerUnion_adj_inl_inr H a k s).mp hstep
        have hex : ∀ {x y : V ⊕ Σ j : ι, S j} (r : (disjointSteinerUnion H).DWalk x y)
            (s₀ : S k) (b₀ : V), x = .inr ⟨k, s₀⟩ → y = .inl b₀ →
            ∃ (w : V) (q₁ : (H k).DWalk (.inr s₀) (.inl w))
              (q₂ : (disjointSteinerUnion H).DWalk (.inl w) (.inl b₀)),
              q₁.walkWeight + q₂.walkWeight = r.walkWeight ∧ q₂.length ≤ r.length := by
          intro x y r
          induction r with
          | nil =>
            intro s₀ b₀ hx hy
            rw [hx] at hy; cases hy
          | @cons y₁ z y₂ hyz r' ihr =>
            intro s₀ b₀ hx hy
            subst hx hy
            cases z with
            | inl w =>
              have hyz' : (H k).Adj (.inr s₀) (.inl w) :=
                (disjointSteinerUnion_adj_inr_inl H k s₀ w).mp hyz
              refine ⟨w, .cons hyz' .nil, r', ?_, ?_⟩
              · rw [DWalk.walkWeight_cons, DWalk.walkWeight_nil, add_zero, DWalk.walkWeight_cons,
                  disjointSteinerUnion_weight_inr_inl]
              · simp only [DWalk.length_cons]; omega
            | inr ks' =>
              rcases ks' with ⟨k', s'⟩
              have hyz' := (disjointSteinerUnion_adj_inr_inr H k k' s₀ s').mp hyz
              rcases hyz' with ⟨rfl, hadj'⟩
              obtain ⟨w, q₁, q₂, hwt, hlen'⟩ := ihr s' b₀ rfl rfl
              refine ⟨w, .cons hadj' q₁, q₂, ?_, ?_⟩
              · rw [DWalk.walkWeight_cons, add_assoc, hwt, DWalk.walkWeight_cons,
                  disjointSteinerUnion_weight_inr_inr]
              · simp only [DWalk.length_cons]; omega
        obtain ⟨w, q₁, q₂, hwt, hlen₂⟩ := hex rest s b rfl rfl
        have hseg : G.dist a w ≤
            ENNReal.ofReal ((H k).weight (.inl a) (.inr s)) + q₁.walkWeight :=
          (hdom k a w).trans ((H k).dist_le_walkWeight (.cons hstep' q₁))
        have htail : G.dist w b ≤ q₂.walkWeight :=
          ih w b q₂ (by simp only [DWalk.length_cons] at hlen; omega)
        calc G.dist a b
            ≤ G.dist a w + G.dist w b := G.dist_triangle a w b
          _ ≤ (ENNReal.ofReal ((H k).weight (.inl a) (.inr s)) + q₁.walkWeight) +
                q₂.walkWeight := add_le_add hseg htail
          _ = ENNReal.ofReal ((disjointSteinerUnion H).weight (.inl a) (.inr ⟨k, s⟩)) +
                (q₁.walkWeight + q₂.walkWeight) := by
              rw [disjointSteinerUnion_weight_inl_inr, add_assoc]
          _ = (DWalk.cons hstep rest).walkWeight := by
              rw [hwt, DWalk.walkWeight_cons]

/-- Inclusion of each component `H k` into `disjointSteinerUnion H` does not increase distances. -/
theorem disjointSteinerUnion_dist_le {ι : Type w} {S : ι → Type v}
    (H : (k : ι) → WeightedDigraph (V ⊕ S k))
    (hnoVV : ∀ k u v, ¬ (H k).Adj (.inl u) (.inl v))
    (k : ι) (u v : V) :
    (disjointSteinerUnion H).dist (.inl u) (.inl v) ≤ (H k).dist (.inl u) (.inl v) := by
  classical
  refine le_dist_iff.mpr fun p ↦ ?_
  let f : V ⊕ S k → V ⊕ Σ j : ι, S j := Sum.map id (Sigma.mk k)
  have hf : ∀ ⦃x y : V ⊕ S k⦄, (H k).Adj x y → (disjointSteinerUnion H).Adj (f x) (f y) := by
    intro x y h
    cases x with
    | inl a => cases y with
      | inl b => exact (hnoVV k a b h).elim
      | inr s => exact (disjointSteinerUnion_adj_inl_inr H a k s).mpr h
    | inr s => cases y with
      | inl b => exact (disjointSteinerUnion_adj_inr_inl H k s b).mpr h
      | inr t => exact (disjointSteinerUnion_adj_inr_inr H k k s t).mpr ⟨rfl, h⟩
  have hw : ∀ ⦃x y : V ⊕ S k⦄, (H k).Adj x y →
      (disjointSteinerUnion H).weight (f x) (f y) = (H k).weight x y := by
    intro x y h
    cases x with
    | inl a => cases y with
      | inl b => exact (hnoVV k a b h).elim
      | inr s => exact disjointSteinerUnion_weight_inl_inr H a k s
    | inr s => cases y with
      | inl b => exact disjointSteinerUnion_weight_inr_inl H k s b
      | inr t => exact disjointSteinerUnion_weight_inr_inr H k s t
  have h1 := (disjointSteinerUnion H).dist_le_walkWeight (p.map f hf)
  rwa [p.walkWeight_map_eq f hf hw] at h1

end WeightedDigraph

end Papers.arxiv_2604_04186
