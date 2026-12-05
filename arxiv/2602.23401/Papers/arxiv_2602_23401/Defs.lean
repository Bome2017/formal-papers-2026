module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Languages.ChomskyNormalForm
public import CslibFrontier.Foundations.Computability.ContextFreeGrammar
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Core Definitions for Grammar-Constrained (CFL) Reachability (`arXiv:2602.23401`)

This module formalizes the foundational objects of Sections 1, 3, 4.3, and 5 of
*Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs,
and Structured Decoding Semantics* (`arXiv:2602.23401`, `main.tex:86-127, 276-287, 553-557,
581-587`):

* `LabeledDigraph` and `LabeledPath` with trace and length operations, backed by Mathlib's
  `Digraph` (`main.tex:89-95`).
* Context-free grammar helpers built directly on Mathlib's `ContextFreeGrammar` and bridged
  to `Cslib.ChomskyNormalFormGrammar`: `nonterminalLanguage`, `IsCNF`, `IsLinearCFG`,
  `IsTALNF`, step-indexed derivations `DerivesIn`, and grammar size measures.
* Validation-gated reachability `cfrQuery`, nonterminal relations `nonterminalRel`, and
  shortest accepted path distances `nonterminalDist` / `spCFR` in `ℕ∞`.
* The `k`-parenthesis grammar `dyckGrammar` and bidirected Dyck graphs `IsBidirectedDyck`.
-/

public section

namespace Papers.arxiv_2602_23401

/-! ### Labeled directed graphs and paths (`main.tex:89-95`) -/

/-- A directed graph whose edges `E ⊆ V × V` carry labels in `T`, represented by a partial
edge-labeling function `edgeLabel u v = some a` iff `(u, v) ∈ E` and `λ(u, v) = a`. -/
@[ext]
structure LabeledDigraph (V T : Type*) where
  /-- Partial edge-labeling function `λ : E → T` extended by `none` off `E`. -/
  edgeLabel : V → V → Option T

namespace LabeledDigraph

variable {V T : Type*}

/-- Underlying unlabeled `Digraph V` forgetting edge labels. -/
def toDigraph (G : LabeledDigraph V T) : Digraph V where
  Adj u v := (G.edgeLabel u v).isSome

@[simp]
theorem toDigraph_adj_iff (G : LabeledDigraph V T) (u v : V) :
    G.toDigraph.Adj u v ↔ (G.edgeLabel u v).isSome = true := by
  rfl

/-- Proposition that `(u, v)` is an edge of `G` with label `a`. -/
def HasEdge (G : LabeledDigraph V T) (u v : V) (a : T) : Prop :=
  G.edgeLabel u v = some a

theorem hasEdge_iff (G : LabeledDigraph V T) (u v : V) (a : T) :
    G.HasEdge u v a ↔ G.edgeLabel u v = some a := by
  rfl

section FiniteGraph

variable [Fintype V]

/-- Finite set of directed edges `E ⊆ V × V` of `G`. -/
def edges (G : LabeledDigraph V T) : Finset (V × V) :=
  Finset.univ.filter fun e ↦ (G.edgeLabel e.1 e.2).isSome

/-- Number of vertices `n = |V|`. -/
@[expose] def numVertices (_G : LabeledDigraph V T) : ℕ :=
  Fintype.card V

/-- Vertex count characterization `G.numVertices = Fintype.card V`. -/
theorem numVertices_eq_card (G : LabeledDigraph V T) :
    G.numVertices = Fintype.card V :=
  rfl

/-- Number of directed edges `m = |E|`. -/
@[expose] def numEdges (G : LabeledDigraph V T) : ℕ :=
  G.edges.card

/-- Edge count characterization `G.numEdges = G.edges.card`. -/
theorem numEdges_eq_card (G : LabeledDigraph V T) :
    G.numEdges = G.edges.card :=
  rfl

@[simp]
theorem mem_edges_iff (G : LabeledDigraph V T) (e : V × V) :
    e ∈ G.edges ↔ (G.edgeLabel e.1 e.2).isSome = true := by
  simp [edges]

/-- Total number of edges is at most `n ^ 2`. -/
theorem numEdges_le_sq (G : LabeledDigraph V T) :
    G.numEdges ≤ (Fintype.card V) ^ 2 := by
  calc
    G.numEdges = G.edges.card := rfl
    _ ≤ (Finset.univ : Finset (V × V)).card := Finset.card_le_univ _
    _ = Fintype.card V * Fintype.card V := by simp [Fintype.card_prod]
    _ = (Fintype.card V) ^ 2 := (Nat.pow_two _).symm

section LabeledFinsets

variable [DecidableEq T]

/-- Finite set of directed edges carrying label `a`. -/
def edgesWithLabel (G : LabeledDigraph V T) (a : T) : Finset (V × V) :=
  Finset.univ.filter fun e ↦ G.edgeLabel e.1 e.2 = some a

/-- Label-partitioned incoming neighbors `In_a(v) = {u ∈ V : (u, v) ∈ E ∧ λ(u, v) = a}`. -/
def inNeighbors (G : LabeledDigraph V T) (a : T) (v : V) : Finset V :=
  Finset.univ.filter fun u ↦ G.edgeLabel u v = some a

/-- Label-partitioned outgoing neighbors `Out_a(u) = {v ∈ V : (u, v) ∈ E ∧ λ(u, v) = a}`. -/
def outNeighbors (G : LabeledDigraph V T) (a : T) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ G.edgeLabel u v = some a

@[simp]
theorem mem_edgesWithLabel_iff (G : LabeledDigraph V T) (a : T) (e : V × V) :
    e ∈ G.edgesWithLabel a ↔ G.edgeLabel e.1 e.2 = some a := by
  simp [edgesWithLabel]

@[simp]
theorem mem_inNeighbors_iff (G : LabeledDigraph V T) (a : T) (v u : V) :
    u ∈ G.inNeighbors a v ↔ G.edgeLabel u v = some a := by
  simp [inNeighbors]

@[simp]
theorem mem_outNeighbors_iff (G : LabeledDigraph V T) (a : T) (u v : V) :
    v ∈ G.outNeighbors a u ↔ G.edgeLabel u v = some a := by
  simp [outNeighbors]

/-- Every `a`-labeled edge is an edge of `G`, so `|E_a| ≤ m`. -/
theorem edgesWithLabel_subset_edges (G : LabeledDigraph V T) (a : T) :
    G.edgesWithLabel a ⊆ G.edges := by
  intro e he
  rw [mem_edgesWithLabel_iff] at he
  rw [mem_edges_iff, he]
  rfl

/-- The number of `a`-labeled edges is at most `m = |E|`. -/
theorem card_edgesWithLabel_le_numEdges (G : LabeledDigraph V T) (a : T) :
    (G.edgesWithLabel a).card ≤ G.numEdges :=
  Finset.card_le_card (G.edgesWithLabel_subset_edges a)

/-- Summing `|In_a(v)|` over all vertices `v` yields the number of `a`-labeled edges `m_a`. -/
theorem sum_card_inNeighbors (G : LabeledDigraph V T) (a : T) :
    ∑ v : V, (G.inNeighbors a v).card = (G.edgesWithLabel a).card := by
  classical
  have h1 : (Finset.univ.sigma fun v : V ↦ G.inNeighbors a v).card =
      ∑ v : V, (G.inNeighbors a v).card := Finset.card_sigma _ _
  rw [← h1]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_inNeighbors_iff] at hp
    simpa [mem_edgesWithLabel_iff] using hp
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.2 (heq_of_eq h.1)
  · intro e he
    rw [mem_edgesWithLabel_iff] at he
    exact ⟨⟨e.2, e.1⟩, by simp [he], rfl⟩

/-- Summing `|Out_a(u)|` over all vertices `u` yields the number of `a`-labeled edges `m_a`. -/
theorem sum_card_outNeighbors (G : LabeledDigraph V T) (a : T) :
    ∑ u : V, (G.outNeighbors a u).card = (G.edgesWithLabel a).card := by
  classical
  have h1 : (Finset.univ.sigma fun u : V ↦ G.outNeighbors a u).card =
      ∑ u : V, (G.outNeighbors a u).card := Finset.card_sigma _ _
  rw [← h1]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_outNeighbors_iff] at hp
    simpa [mem_edgesWithLabel_iff] using hp
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.1 (heq_of_eq h.2)
  · intro e he
    rw [mem_edgesWithLabel_iff] at he
    exact ⟨⟨e.1, e.2⟩, by simp [he], rfl⟩

end LabeledFinsets

end FiniteGraph

end LabeledDigraph

/-- A directed walk (called a path in `arXiv:2602.23401`) from `u` to `v` in a labeled
directed graph `G`, carrying edge-label witnesses along each step. -/
inductive LabeledPath {V T : Type*} (G : LabeledDigraph V T) : V → V → Type _
  /-- Empty path of length `0` at vertex `u`. -/
  | nil (u : V) : LabeledPath G u u
  /-- Prepend a labeled directed edge `(u, v)` with label `a` to a path from `v` to `w`. -/
  | cons {u v w : V} {a : T} (h : G.edgeLabel u v = some a)
      (p : LabeledPath G v w) : LabeledPath G u w

namespace LabeledPath

variable {V T : Type*} {G : LabeledDigraph V T}

/-- Number of edges in a labeled path. -/
def length : ∀ {u v : V}, LabeledPath G u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

/-- Terminal trace `tr(π) ∈ T*` obtained by reading edge labels along the path. -/
def trace : ∀ {u v : V}, LabeledPath G u v → List T
  | _, _, .nil _ => []
  | _, _, .cons (a := a) _ p => a :: p.trace

/-- Single-edge path `(u, v)` with label `a`. -/
def single {u v : V} {a : T} (h : G.edgeLabel u v = some a) : LabeledPath G u v :=
  .cons h (.nil v)

/-- Concatenation of paths `π₁ : u ~> v` and `π₂ : v ~> w`. -/
def append : ∀ {u v w : V}, LabeledPath G u v → LabeledPath G v w → LabeledPath G u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

/-- Append a single labeled edge `(v, w)` to the right end of a path `u ~> v`. -/
def snoc {u v w : V} {a : T} (p : LabeledPath G u v) (h : G.edgeLabel v w = some a) :
    LabeledPath G u w :=
  p.append (.single h)

@[simp]
theorem length_nil (u : V) : (LabeledPath.nil (G := G) u).length = 0 := by rfl

@[simp]
theorem length_cons {u v w : V} {a : T} (h : G.edgeLabel u v = some a)
    (p : LabeledPath G v w) : (LabeledPath.cons h p).length = p.length + 1 := by rfl

@[simp]
theorem trace_nil (u : V) : (LabeledPath.nil (G := G) u).trace = [] := by rfl

@[simp]
theorem trace_cons {u v w : V} {a : T} (h : G.edgeLabel u v = some a)
    (p : LabeledPath G v w) : (LabeledPath.cons h p).trace = a :: p.trace := by rfl

@[simp]
theorem length_single {u v : V} {a : T} (h : G.edgeLabel u v = some a) :
    (LabeledPath.single h).length = 1 := by rfl

@[simp]
theorem trace_single {u v : V} {a : T} (h : G.edgeLabel u v = some a) :
    (LabeledPath.single h).trace = [a] := by rfl

@[simp]
theorem trace_length {u v : V} (p : LabeledPath G u v) : p.trace.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp [ih]

@[simp]
theorem length_append {u v w : V} (p : LabeledPath G u v) (q : LabeledPath G v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append]
  | cons _ _ ih => simp [append, ih, Nat.add_assoc, Nat.add_comm 1]

@[simp]
theorem trace_append {u v w : V} (p : LabeledPath G u v) (q : LabeledPath G v w) :
    (p.append q).trace = p.trace ++ q.trace := by
  induction p with
  | nil _ => simp [append]
  | cons _ _ ih => simp [append, ih]

@[simp]
theorem length_snoc {u v w : V} {a : T} (p : LabeledPath G u v)
    (h : G.edgeLabel v w = some a) : (p.snoc h).length = p.length + 1 := by
  simp [snoc]

@[simp]
theorem trace_snoc {u v w : V} {a : T} (p : LabeledPath G u v)
    (h : G.edgeLabel v w = some a) : (p.snoc h).trace = p.trace ++ [a] := by
  simp [snoc]

/-- A path with empty trace starts and ends at the same vertex. -/
theorem eq_of_trace_nil {u v : V} (p : LabeledPath G u v) (h : p.trace = []) : u = v := by
  cases p with
  | nil _ => rfl
  | cons _ _ => cases h

/-- A path whose trace is `[a]` consists of a single `a`-labeled edge. -/
theorem edgeLabel_of_trace_singleton {u v : V} {a : T} (p : LabeledPath G u v)
    (h : p.trace = [a]) : G.edgeLabel u v = some a := by
  cases p with
  | nil _ => cases h
  | cons he q =>
    simp only [trace_cons, List.cons.injEq] at h
    rcases h with ⟨rfl, hq⟩
    obtain rfl := eq_of_trace_nil q hq
    exact he

/-- Splitting a path whose trace factors as `w₁ ++ w₂` at the intermediate vertex `m`. -/
theorem split_of_trace_append {u v : V} (p : LabeledPath G u v) {w₁ w₂ : List T}
    (h : p.trace = w₁ ++ w₂) :
    ∃ (m : V) (p₁ : LabeledPath G u m) (p₂ : LabeledPath G m v),
      p₁.trace = w₁ ∧ p₂.trace = w₂ ∧ p₁.length + p₂.length = p.length := by
  induction p generalizing w₁ w₂ with
  | nil u =>
    simp only [trace_nil] at h
    have hw : w₁ = [] ∧ w₂ = [] := List.append_eq_nil_iff.mp h.symm
    exact ⟨u, .nil u, .nil u, hw.1.symm, hw.2.symm, rfl⟩
  | cons he q ih =>
    cases w₁ with
    | nil =>
      simp only [List.nil_append] at h
      exact ⟨_, .nil _, .cons he q, rfl, h, by simp⟩
    | cons b w₁' =>
      simp only [trace_cons, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, hq⟩
      obtain ⟨m, q₁, q₂, h₁, h₂, hlen⟩ := ih hq
      exact ⟨m, .cons he q₁, q₂, by simp [h₁], h₂, by simp [← hlen]; omega⟩

/-- Splitting off the first edge of a path whose trace begins with `a`. -/
theorem split_head_of_trace_cons {u v : V} {a : T} {w : List T}
    (p : LabeledPath G u v) (h : p.trace = a :: w) :
    ∃ (x : V), G.edgeLabel u x = some a ∧
      ∃ q : LabeledPath G x v, q.trace = w ∧ p.length = q.length + 1 := by
  cases p with
  | nil _ => cases h
  | cons he q =>
    simp only [trace_cons, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, he, q, rfl, rfl⟩

/-- Splitting off the last edge of a path whose trace ends with `a`. -/
theorem split_last_of_trace_concat {u v : V} {a : T} {w : List T}
    (p : LabeledPath G u v) (h : p.trace = w ++ [a]) :
    ∃ (x : V), (∃ q : LabeledPath G u x, q.trace = w ∧ p.length = q.length + 1) ∧
      G.edgeLabel x v = some a := by
  obtain ⟨x, p₁, p₂, h₁, h₂, hlen⟩ := split_of_trace_append p h
  have he : G.edgeLabel x v = some a := edgeLabel_of_trace_singleton p₂ h₂
  have hp₂ : p₂.length = 1 := by
    have := p₂.trace_length
    rw [h₂] at this
    simpa using this.symm
  exact ⟨x, ⟨p₁, h₁, by omega⟩, he⟩

end LabeledPath

/-! ### Context-free grammars, normal forms, and step-indexed derivations -/

section Grammars

variable {T : Type*}

/-- The language `L_G(A)` generated from a nonterminal `A` of a context-free grammar `g`. -/
def nonterminalLanguage (g : ContextFreeGrammar T) (A : g.NT) : Language T :=
  { w : List T | g.Derives [.nonterminal A] (w.map .terminal) }

@[simp]
theorem mem_nonterminalLanguage_iff (g : ContextFreeGrammar T) (A : g.NT) (w : List T) :
    w ∈ nonterminalLanguage g A ↔ g.Derives [.nonterminal A] (w.map .terminal) := by
  rfl

/-- For the start symbol `g.initial`, `nonterminalLanguage` coincides with `g.language`. -/
@[simp]
theorem nonterminalLanguage_initial (g : ContextFreeGrammar T) :
    nonterminalLanguage g g.initial = g.language := by
  rfl

/-- Step-indexed context-free derivation: `DerivesIn g k u v` means `u` rewrites to `v` in
exactly `k` applications of productions of `g`. -/
inductive DerivesIn (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  /-- Zero-step reflexive derivation. -/
  | refl (u : List (Symbol T g.NT)) : DerivesIn g 0 u u
  /-- Prepend one production step `u ⇒ v` to a `k`-step derivation `v ⇒^k w`. -/
  | head {k : ℕ} {u v w : List (Symbol T g.NT)}
      (h : g.Produces u v) (hvw : DerivesIn g k v w) : DerivesIn g (k + 1) u w

namespace DerivesIn

variable {g : ContextFreeGrammar T}

/-- Concatenating a `k₁`-step derivation with a `k₂`-step derivation yields `k₁ + k₂` steps. -/
theorem trans {k₁ k₂ : ℕ} {u v w : List (Symbol T g.NT)}
    (h₁ : DerivesIn g k₁ u v) (h₂ : DerivesIn g k₂ v w) : DerivesIn g (k₁ + k₂) u w := by
  induction h₁ with
  | refl _ => simpa using h₂
  | head hp _ ih =>
    rw [Nat.succ_add]
    exact .head hp (ih h₂)

/-- Appending one production step at the right end of a `k`-step derivation. -/
theorem tail {k : ℕ} {u v w : List (Symbol T g.NT)}
    (huv : DerivesIn g k u v) (hp : g.Produces v w) : DerivesIn g (k + 1) u w :=
  huv.trans (.head hp (.refl _))

/-- Step-indexed derivations imply `ContextFreeGrammar.Derives`. -/
theorem to_derives {k : ℕ} {u v : List (Symbol T g.NT)} (h : DerivesIn g k u v) :
    g.Derives u v := by
  induction h with
  | refl _ => exact .refl _
  | head hp _ ih => exact hp.trans_derives ih

/-- Every `ContextFreeGrammar.Derives` has some finite step count `k`. -/
theorem of_derives {u v : List (Symbol T g.NT)} (h : g.Derives u v) :
    ∃ k : ℕ, DerivesIn g k u v := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | tail _ hp ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, hk.tail hp⟩

/-- `g.Derives u v` holds iff `DerivesIn g k u v` holds for some `k : ℕ`. -/
theorem derives_iff_exists {u v : List (Symbol T g.NT)} :
    g.Derives u v ↔ ∃ k : ℕ, DerivesIn g k u v :=
  ⟨of_derives, fun ⟨_, h⟩ ↦ h.to_derives⟩

/-- Splitting a `k`-step derivation from a concatenation `u ++ v` preserves total step count. -/
theorem append_split {k : ℕ} {u v w : List (Symbol T g.NT)}
    (h : DerivesIn g k (u ++ v) w) :
    ∃ (k₁ k₂ : ℕ) (x y : List (Symbol T g.NT)),
      k₁ + k₂ = k ∧ DerivesIn g k₁ u x ∧ DerivesIn g k₂ v y ∧ w = x ++ y := by
  induction k generalizing u v with
  | zero =>
    cases h
    exact ⟨0, 0, u, v, rfl, .refl _, .refl _, rfl⟩
  | succ k ih =>
    cases h with
    | head hp hrest =>
      obtain ⟨r, hr, hrw⟩ := hp
      obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
      rw [List.append_assoc, List.singleton_append, List.append_eq_append_iff] at hpq
      rcases hpq with ⟨c, rfl, rfl⟩ | ⟨_ | ⟨d, c⟩, rfl, hc⟩
      · have hrew : g.Produces (c ++ Symbol.nonterminal r.input :: q) (c ++ r.output ++ q) :=
          ⟨r, hr, by simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r c q⟩
        have hrest' : DerivesIn g k (u ++ (c ++ r.output ++ q)) w := by
          simpa [List.append_assoc] using hrest
        obtain ⟨k₁, k₂, x, y, hsum, hx, hy, hw⟩ := ih hrest'
        exact ⟨k₁, k₂ + 1, x, y, by omega, hx, .head hrew hy, hw⟩
      · rw [List.nil_append] at hc
        subst hc
        have hrew : g.Produces (Symbol.nonterminal r.input :: q) (r.output ++ q) :=
          ⟨r, hr, by simpa using ContextFreeRule.rewrites_of_exists_parts r [] q⟩
        have hrest' : DerivesIn g k (p ++ (r.output ++ q)) w := by
          simpa [List.append_assoc] using hrest
        obtain ⟨k₁, k₂, x, y, hsum, hx, hy, hw⟩ := ih hrest'
        exact ⟨k₁, k₂ + 1, x, y, by omega, by simpa using hx, .head hrew hy, hw⟩
      · rw [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have hrew : g.Produces (p ++ Symbol.nonterminal r.input :: c) (p ++ r.output ++ c) :=
          ⟨r, hr, by simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r p c⟩
        have hrest' : DerivesIn g k ((p ++ r.output ++ c) ++ v) w := by
          simpa [List.append_assoc] using hrest
        obtain ⟨k₁, k₂, x, y, hsum, hx, hy, hw⟩ := ih hrest'
        exact ⟨k₁ + 1, k₂, x, y, by omega, .head hrew hx, hy, hw⟩

end DerivesIn

/-- Production-level Chomsky Normal Form predicate (`main.tex:104-106`):
each rule has the form `A → B C`, `A → a`, or `S → ε`. -/
def IsCNFRule {N : Type*} (initial : N) (r : ContextFreeRule T N) : Prop :=
  (∃ B C : N, r.output = [.nonterminal B, .nonterminal C]) ∨
  (∃ a : T, r.output = [.terminal a]) ∨
  (r.input = initial ∧ r.output = [])

/-- A context-free grammar is in Chomsky Normal Form (`main.tex:104-106`). -/
def IsCNF (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, IsCNFRule g.initial r

/-- Elimination principle for a rule of a CNF grammar (`main.tex:104-106`). -/
theorem IsCNF.rule {g : ContextFreeGrammar T} (h : IsCNF g) {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) :
    (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C]) ∨
    (∃ a : T, r.output = [.terminal a]) ∨
    (r.input = g.initial ∧ r.output = []) :=
  h r hr

/-- Introduction principle for `IsCNF`. -/
theorem isCNF_iff (g : ContextFreeGrammar T) :
    IsCNF g ↔ ∀ r ∈ g.rules,
      (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C]) ∨
      (∃ a : T, r.output = [.terminal a]) ∨
      (r.input = g.initial ∧ r.output = []) := by
  rfl

/-- Bridge from `Cslib.ChomskyNormalFormGrammar` to `IsCNF`. -/
theorem isCNF_of_cslibCNF (G : Cslib.ChomskyNormalFormGrammar T) : IsCNF G.toCFG := by
  intro r hr
  rcases G.mem_toCFG_rules.mp hr with ⟨r', -, rfl⟩ | ⟨-, rfl⟩
  · cases r' with
    | leaf A a => exact Or.inr (Or.inl ⟨a, rfl⟩)
    | node A B C => exact Or.inl ⟨B, C, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Number of nonterminal symbols on the right-hand side of a production. -/
def rhsNonterminalCount {N : Type*} (l : List (Symbol T N)) : ℕ :=
  (l.filter fun s ↦ match s with | .nonterminal _ => true | .terminal _ => false).length

/-- Production-level linearity (`main.tex:276-279`): at most one nonterminal on the RHS. -/
def IsLinearRule {N : Type*} (r : ContextFreeRule T N) : Prop :=
  rhsNonterminalCount r.output ≤ 1

/-- Equivalent structural characterization of a linear production: either `A → x` or
`A → x B y` with `x, y ∈ T*` (`main.tex:278`). -/
theorem isLinearRule_iff {N : Type*} (r : ContextFreeRule T N) :
    IsLinearRule r ↔
      (∃ x : List T, r.output = x.map .terminal) ∨
      (∃ (x y : List T) (B : N),
        r.output = x.map .terminal ++ [.nonterminal B] ++ y.map .terminal) := by
  unfold IsLinearRule rhsNonterminalCount
  suffices h : ∀ l : List (Symbol T N),
      (l.filter fun s ↦ match s with | .nonterminal _ => true | .terminal _ => false).length ≤ 1 ↔
      (∃ x : List T, l = x.map .terminal) ∨
      (∃ (x y : List T) (B : N),
        l = x.map .terminal ++ [.nonterminal B] ++ y.map .terminal) from h r.output
  intro l
  induction l with
  | nil =>
    constructor
    · intro _; exact Or.inl ⟨[], rfl⟩
    · intro _; simp
  | cons s l ih =>
    cases s with
    | terminal a =>
      simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro (⟨x, rfl⟩ | ⟨x, y, B, rfl⟩)
        · exact Or.inl ⟨a :: x, rfl⟩
        · exact Or.inr ⟨a :: x, y, B, rfl⟩
      · rintro (⟨x, hx⟩ | ⟨x, y, B, hx⟩)
        · cases x with
          | nil => cases hx
          | cons a' x' =>
            simp only [List.map_cons, List.cons.injEq, Symbol.terminal.injEq] at hx
            exact Or.inl ⟨x', hx.2⟩
        · cases x with
          | nil => cases hx
          | cons a' x' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq,
              Symbol.terminal.injEq] at hx
            exact Or.inr ⟨x', y, B, hx.2⟩
    | nonterminal B =>
      simp only [List.filter_cons, ↓reduceIte, List.length_cons, Nat.succ_le_succ_iff,
        Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      constructor
      · intro h
        have hterm : ∃ y : List T, l = y.map .terminal := by
          clear ih
          induction l with
          | nil => exact ⟨[], rfl⟩
          | cons t l' ihl =>
            cases t with
            | terminal a =>
              obtain ⟨y, hy⟩ := ihl fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
              exact ⟨a :: y, by simp [hy]⟩
            | nonterminal C =>
              exfalso
              exact h (.nonterminal C) List.mem_cons_self rfl
        obtain ⟨y, rfl⟩ := hterm
        exact Or.inr ⟨[], y, B, rfl⟩
      · rintro (⟨x, hx⟩ | ⟨x, y, B', hx⟩)
        · cases x <;> cases hx
        · cases x with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.singleton_append,
              List.cons.injEq] at hx
            rcases hx with ⟨-, rfl⟩
            intro z hz
            obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz
            simp
          | cons a' x' => cases hx

/-- A context-free grammar is linear if every production has at most one nonterminal on its
right-hand side (`main.tex:276-279`). -/
def IsLinearCFG (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, IsLinearRule r

/-- Elimination principle for rules of a linear CFG. -/
theorem IsLinearCFG.rule {g : ContextFreeGrammar T} (h : IsLinearCFG g)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) : IsLinearRule r :=
  h r hr

/-- Characterization of `IsLinearCFG`. -/
theorem isLinearCFG_iff (g : ContextFreeGrammar T) :
    IsLinearCFG g ↔ ∀ r ∈ g.rules, IsLinearRule r := by
  rfl

/-- Production-level Terminal-Anchored Linear Normal Form (`main.tex:281-287`):
each production is `A → a`, `A → a B`, `A → B a`, or `S → ε`. -/
def IsTALNFRule {N : Type*} (initial : N) (r : ContextFreeRule T N) : Prop :=
  (∃ a : T, r.output = [.terminal a]) ∨
  (∃ (a : T) (B : N), r.output = [.terminal a, .nonterminal B]) ∨
  (∃ (B : N) (a : T), r.output = [.nonterminal B, .terminal a]) ∨
  (r.input = initial ∧ r.output = [])

/-- A context-free grammar is in Terminal-Anchored Linear Normal Form (`main.tex:281-287`). -/
def IsTALNF (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, IsTALNFRule g.initial r

/-- Elimination principle for a rule of a TALNF grammar (`main.tex:281-287`). -/
theorem IsTALNF.rule {g : ContextFreeGrammar T} (h : IsTALNF g) {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) :
    (∃ a : T, r.output = [.terminal a]) ∨
    (∃ (a : T) (B : g.NT), r.output = [.terminal a, .nonterminal B]) ∨
    (∃ (B : g.NT) (a : T), r.output = [.nonterminal B, .terminal a]) ∨
    (r.input = g.initial ∧ r.output = []) :=
  h r hr

/-- Characterization of `IsTALNF`. -/
theorem isTALNF_iff (g : ContextFreeGrammar T) :
    IsTALNF g ↔ ∀ r ∈ g.rules,
      (∃ a : T, r.output = [.terminal a]) ∨
      (∃ (a : T) (B : g.NT), r.output = [.terminal a, .nonterminal B]) ∨
      (∃ (B : g.NT) (a : T), r.output = [.nonterminal B, .terminal a]) ∨
      (r.input = g.initial ∧ r.output = []) := by
  rfl

/-- Every TALNF grammar is linear. -/
theorem IsTALNF.isLinearCFG {g : ContextFreeGrammar T} (h : IsTALNF g) : IsLinearCFG g := by
  intro r hr
  rcases h r hr with ⟨a, hout⟩ | ⟨a, B, hout⟩ | ⟨B, a, hout⟩ | ⟨-, hout⟩ <;>
    simp [IsLinearRule, rhsNonterminalCount, hout]

/-- Number of productions `|P|` of a grammar `g`. -/
@[expose] def numProductions (g : ContextFreeGrammar T) : ℕ :=
  g.rules.card

/-- Production count equals `g.rules.card`. -/
theorem numProductions_eq_card (g : ContextFreeGrammar T) :
    numProductions g = g.rules.card :=
  rfl

/-- Sum of right-hand-side lengths `∑_{r ∈ P} |rhs(r)|`. -/
@[expose] def totalRhsLength (g : ContextFreeGrammar T) : ℕ :=
  ∑ r ∈ g.rules, r.output.length

/-- Characterization of `totalRhsLength` as a `Finset.sum` over `g.rules`. -/
theorem totalRhsLength_eq_sum (g : ContextFreeGrammar T) :
    totalRhsLength g = ∑ r ∈ g.rules, r.output.length :=
  rfl

/-- Standard grammar description size `∑_{r ∈ P} (1 + |rhs(r)|)`. -/
@[expose] def grammarSize (g : ContextFreeGrammar T) : ℕ :=
  ∑ r ∈ g.rules, (1 + r.output.length)

/-- Characterization of `grammarSize` as a `Finset.sum` over `g.rules`. -/
theorem grammarSize_eq_sum (g : ContextFreeGrammar T) :
    grammarSize g = ∑ r ∈ g.rules, (1 + r.output.length) :=
  rfl

theorem numProductions_le_grammarSize (g : ContextFreeGrammar T) :
    numProductions g ≤ grammarSize g := by
  calc
    numProductions g = ∑ _r ∈ g.rules, 1 := by simp [numProductions]
    _ ≤ ∑ r ∈ g.rules, (1 + r.output.length) :=
      Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right 1 _

theorem totalRhsLength_le_grammarSize (g : ContextFreeGrammar T) :
    totalRhsLength g ≤ grammarSize g :=
  Finset.sum_le_sum fun _ _ ↦ Nat.le_add_left _ 1

end Grammars

/-! ### Validation-gated (CFL) reachability and single-path distances (`main.tex:109-123`) -/

section Reachability

variable {V T : Type*}

/-- Nonterminal reachability relation `R_A ⊆ V × V` (`main.tex:117-123`):
`(u, v) ∈ R_A` iff there exists a path `π : u ~> v` with `tr(π) ∈ L_G(A)`. -/
def nonterminalRel (G : LabeledDigraph V T) (g : ContextFreeGrammar T) (A : g.NT) :
    Set (V × V) :=
  { p | ∃ π : LabeledPath G p.1 p.2, π.trace ∈ nonterminalLanguage g A }

/-- Boolean validation-gated reachability query `CFR_H(s, t)` (`main.tex:109-115`). -/
def cfrQuery (G : LabeledDigraph V T) (g : ContextFreeGrammar T) (s t : V) : Prop :=
  ∃ π : LabeledPath G s t, π.trace ∈ g.language

theorem mem_nonterminalRel_iff (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (A : g.NT) (u v : V) :
    (u, v) ∈ nonterminalRel G g A ↔
      ∃ π : LabeledPath G u v, π.trace ∈ nonterminalLanguage g A := by
  rfl

/-- `CFR_H(s, t)` holds iff `(s, t) ∈ R_S` (`main.tex:122`). -/
theorem cfrQuery_iff_mem_nonterminalRel (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (s t : V) : cfrQuery G g s t ↔ (s, t) ∈ nonterminalRel G g g.initial := by
  rfl

/-- Minimum path length `D_A[u, v] ∈ ℕ ∪ {∞}` for a path `u ~> v` whose trace belongs to
`L_G(A)` (`main.tex:594-597`). -/
noncomputable def nonterminalDist (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (A : g.NT) (u v : V) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ π : LabeledPath G u v, π.trace ∈ nonterminalLanguage g A ∧ d = π.length }

/-- Shortest accepted path problem `SP-CFR_H(s, t)` in `ℕ∞` (`main.tex:581-587`). -/
noncomputable def spCFR (G : LabeledDigraph V T) (g : ContextFreeGrammar T) (s t : V) : ℕ∞ :=
  nonterminalDist G g g.initial s t

/-- Characterization of `spCFR` as `nonterminalDist` from the start symbol. -/
theorem spCFR_eq_nonterminalDist (G : LabeledDigraph V T) (g : ContextFreeGrammar T) (s t : V) :
    spCFR G g s t = nonterminalDist G g g.initial s t := by
  rfl

/-- Any accepted `A`-path upper-bounds `nonterminalDist G g A u v`. -/
theorem nonterminalDist_le_of_path {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {A : g.NT} {u v : V} (π : LabeledPath G u v) (hπ : π.trace ∈ nonterminalLanguage g A) :
    nonterminalDist G g A u v ≤ π.length :=
  sInf_le ⟨π, hπ, rfl⟩

/-- `nonterminalDist G g A u v` is finite iff `(u, v) ∈ R_A`. -/
theorem nonterminalDist_ne_top_iff (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (A : g.NT) (u v : V) :
    nonterminalDist G g A u v ≠ ⊤ ↔ (u, v) ∈ nonterminalRel G g A := by
  constructor
  · intro hne
    by_contra hnot
    apply hne
    rw [nonterminalDist, sInf_eq_top]
    rintro d ⟨π, hπ, -⟩
    exact absurd ⟨π, hπ⟩ hnot
  · rintro ⟨π, hπ⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top π.length) (nonterminalDist_le_of_path π hπ)

/-- Every finite value `nonterminalDist G g A u v = d` is attained by a shortest path of
length `d`. -/
theorem exists_path_of_nonterminalDist_eq {G : LabeledDigraph V T} {g : ContextFreeGrammar T}
    {A : g.NT} {u v : V} {d : ℕ} (hd : nonterminalDist G g A u v = (d : ℕ∞)) :
    ∃ π : LabeledPath G u v, π.trace ∈ nonterminalLanguage g A ∧ π.length = d := by
  classical
  let S : Set ℕ := { k : ℕ | ∃ π : LabeledPath G u v,
    π.trace ∈ nonterminalLanguage g A ∧ π.length = k }
  have hne : S.Nonempty := by
    obtain ⟨π, hπ⟩ := (nonterminalDist_ne_top_iff G g A u v).mp (by simp [hd])
    exact ⟨π.length, π, hπ, rfl⟩
  let m := Nat.find hne
  have hm_mem : m ∈ S := Nat.find_spec hne
  obtain ⟨π, hπ, hlen⟩ := hm_mem
  have hm_le : nonterminalDist G g A u v ≤ (m : ℕ∞) := by
    rw [← hlen]
    exact nonterminalDist_le_of_path π hπ
  have hle_m : (m : ℕ∞) ≤ nonterminalDist G g A u v := by
    refine le_sInf ?_
    rintro _ ⟨q, hq, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.find_min' hne ⟨q, hq, rfl⟩)
  have hmeq : (m : ℕ∞) = (d : ℕ∞) := le_antisymm (hle_m.trans hd.le) (hd.ge.trans hm_le)
  have hmd : m = d := Nat.cast_injective hmeq
  exact ⟨π, hπ, hlen.trans hmd⟩

end Reachability

/-! ### Bidirected Dyck instances (`main.tex:553-557`) -/

section Dyck

/-- Alphabet `{L_i, M_i}_{i=1}^k` of `k` matched parenthesis types. -/
abbrev DyckSymbol (k : ℕ) : Type := Fin k ⊕ Fin k

/-- Opening parenthesis `L_i` of type `i`. -/
@[expose] def openParen {k : ℕ} (i : Fin k) : DyckSymbol k := Sum.inl i

/-- Closing parenthesis `M_i` of type `i`. -/
@[expose] def closeParen {k : ℕ} (i : Fin k) : DyckSymbol k := Sum.inr i

/-- Standard context-free grammar for `Dyck_k`: `S → ε | S S | L_i S M_i` for `i : Fin k`. -/
@[expose] def dyckGrammar (k : ℕ) : ContextFreeGrammar (DyckSymbol k) where
  NT := Unit
  initial := ()
  rules :=
    let epsRule : ContextFreeRule (DyckSymbol k) Unit := ⟨(), []⟩
    let concatRule : ContextFreeRule (DyckSymbol k) Unit :=
      ⟨(), [.nonterminal (), .nonterminal ()]⟩
    let parenRules : Finset (ContextFreeRule (DyckSymbol k) Unit) :=
      Finset.univ.image fun i : Fin k ↦
        ⟨(), [.terminal (openParen i), .nonterminal (), .terminal (closeParen i)]⟩
    insert epsRule (insert concatRule parenRules)

/-- Rule membership characterization for `dyckGrammar k`. -/
theorem mem_dyckGrammar_rules_iff (k : ℕ) (r : ContextFreeRule (DyckSymbol k) Unit) :
    r ∈ (dyckGrammar k).rules ↔
      r = ⟨(), []⟩ ∨ r = ⟨(), [.nonterminal (), .nonterminal ()]⟩ ∨
      ∃ i : Fin k,
        r = ⟨(), [.terminal (openParen i), .nonterminal (), .terminal (closeParen i)]⟩ := by
  change r ∈ insert ⟨(), []⟩ (insert ⟨(), [.nonterminal (), .nonterminal ()]⟩
    (Finset.univ.image fun i : Fin k ↦
      ⟨(), [.terminal (openParen i), .nonterminal (), .terminal (closeParen i)]⟩)) ↔ _
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact or_congr_right (or_congr_right (exists_congr fun _ ↦ eq_comm))

/-- A labeled directed graph over `DyckSymbol k` is bidirected Dyck iff every `L_i`-edge
`(u, v)` has the matched inverse `M_i`-edge `(v, u)` and vice versa (`main.tex:553-557`). -/
def IsBidirectedDyck {V : Type*} {k : ℕ} (G : LabeledDigraph V (DyckSymbol k)) : Prop :=
  ∀ (u v : V) (i : Fin k),
    G.edgeLabel u v = some (openParen i) ↔ G.edgeLabel v u = some (closeParen i)

/-- Characterization of `IsBidirectedDyck`. -/
theorem isBidirectedDyck_iff {V : Type*} {k : ℕ} (G : LabeledDigraph V (DyckSymbol k)) :
    IsBidirectedDyck G ↔
      ∀ (u v : V) (i : Fin k),
        G.edgeLabel u v = some (openParen i) ↔ G.edgeLabel v u = some (closeParen i) := by
  rfl

end Dyck

end Papers.arxiv_2602_23401
