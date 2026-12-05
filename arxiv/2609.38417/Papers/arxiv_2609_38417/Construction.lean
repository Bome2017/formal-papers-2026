module

public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Noel's 20-Vertex Cubic Graph and Explicit Total 4-Coloring

This module constructs the `20`-vertex simple cubic graph `SimpleGraph.noelGraph` that disproves
the List Total Colouring Conjecture, establishes its block decomposition into four vertex-disjoint
induced copies of `K_{2,3}` together with its degree, edge-count, and connectivity properties,
exhibits the explicit proper total `4`-coloring proving `χ''(G) = 4`, and constructs an explicit
induced `9`-cycle embedding `cycleGraph 9 ↪g noelGraph`.

The graph `noelGraph` is built on `NoelVertex`, consisting of four blocks indexed by `i : Fin 4`.
Block `i` has two private vertices `privA i`, `privB i` and three terminal vertices
`term i j hne` (`j ≠ i`), inducing a copy of `completeBipartiteGraph (Fin 2) (Fin 3)` via
`noelBlockEmb i`. For each unordered pair of distinct blocks `i ≠ j`, a single cross edge joins
`term i j hne` to `term j i hne.symm`.

## Main declarations

- `SimpleGraph.NoelVertex`, `SimpleGraph.noelVertexEquiv`, `SimpleGraph.card_noelVertex`,
  `SimpleGraph.natCard_noelVertex`: the `20`-element vertex type with `NoelVertex.block`,
  `NoelVertex.IsPrivate`, and `NoelVertex.IsTerminal`.
- `SimpleGraph.noelGraph`, `SimpleGraph.noelInternalEdgeA`, `SimpleGraph.noelInternalEdgeB`,
  `SimpleGraph.noelCrossEdge`, `SimpleGraph.IsNoelInternalEdge`, `SimpleGraph.IsNoelCrossEdge`,
  `SimpleGraph.noelGraph_edge_cases`, `SimpleGraph.noelGraph_edge_internal_or_cross`: the cubic
  counterexample graph and complete classification of its internal and cross edges.
- `SimpleGraph.noelBlockEmb`, `SimpleGraph.range_noelBlockEmb`,
  `SimpleGraph.pairwise_disjoint_range_noelBlockEmb`: induced `K_{2,3}` block embeddings with
  pairwise disjoint vertex sets.
- `SimpleGraph.noelGraph_degree`, `SimpleGraph.noelGraph_isRegularOfDegree_three`,
  `SimpleGraph.noelGraph_maxDegree`, `SimpleGraph.noelGraph_card_edgeFinset`,
  `SimpleGraph.noelGraph_connected`: regularity, maximum degree `3`, `30` edges, and connectivity.
- `SimpleGraph.noelTermColor`, `SimpleGraph.noelVertexColor`, `SimpleGraph.noelEdgeColor`,
  `SimpleGraph.noelTotalFourColoring`, `SimpleGraph.noelGraph_colorable_totalGraph_four`,
  `SimpleGraph.noelGraph_chromaticNumber_totalGraph`,
  `SimpleGraph.noelGraph_toNat_chromaticNumber_totalGraph`: explicit total `4`-coloring and proof
  that `noelGraph.totalGraph.chromaticNumber = 4`.
- `SimpleGraph.noelNineCycleVert`, `SimpleGraph.noelNineCycleEmb`: explicit induced `9`-cycle
  embedding `cycleGraph 9 ↪g noelGraph`.

## Source correspondence

- `th:main` (`LTCC.tex`, Section 2, first half, and
  `fig:total-colouring`): construction of the `20`-vertex cubic graph `G` from four copies of
  `K_{2,3}`, its regularity and size, and the explicit total `4`-coloring establishing
  `χ''(G) = 4`.
-/

@[expose] public section

namespace Papers.arxiv_2609_38417

open _root_.SimpleGraph

namespace SimpleGraph

/-! ### The 20-vertex carrier `NoelVertex` -/

/-- The `20` vertices of Noel's cubic graph: in each of the four blocks `i : Fin 4`, two private
vertices `privA i`, `privB i` and three terminal vertices `term i j hne` for `j ≠ i`. -/
inductive NoelVertex : Type
  /-- The first private vertex `a_i` of block `i`. -/
  | privA (i : Fin 4) : NoelVertex
  /-- The second private vertex `b_i` of block `i`. -/
  | privB (i : Fin 4) : NoelVertex
  /-- The terminal vertex `v_{i,j}` of block `i` joined across to block `j` (`j ≠ i`). -/
  | term (i j : Fin 4) (hne : j ≠ i) : NoelVertex
  deriving DecidableEq

/-- Canonical basepoint `privA 0` witnessing that `NoelVertex` is inhabited. -/
instance instInhabitedNoelVertex : Inhabited NoelVertex := ⟨.privA 0⟩

/-- Explicit equivalence between `NoelVertex` and
`(Fin 4 ⊕ Fin 4) ⊕ {p : Fin 4 × Fin 4 // p.2 ≠ p.1}`. -/
def noelVertexEquiv : NoelVertex ≃ (Fin 4 ⊕ Fin 4) ⊕ {p : Fin 4 × Fin 4 // p.2 ≠ p.1} where
  toFun | .privA i => Sum.inl (Sum.inl i) | .privB i => Sum.inl (Sum.inr i)
        | .term i j hne => Sum.inr ⟨(i, j), hne⟩
  invFun | Sum.inl (Sum.inl i) => .privA i | Sum.inl (Sum.inr i) => .privB i
         | Sum.inr ⟨⟨i, j⟩, hne⟩ => .term i j hne
  left_inv := by rintro (i | i | ⟨i, j, hne⟩) <;> rfl
  right_inv := by rintro ((i | i) | ⟨⟨i, j⟩, hne⟩) <;> rfl

/-- Definitional expansion of `SimpleGraph.noelVertexEquiv`. -/
lemma noelVertexEquiv_def (v : NoelVertex) :
    noelVertexEquiv v = match v with
      | .privA i => Sum.inl (Sum.inl i) | .privB i => Sum.inl (Sum.inr i)
      | .term i j hne => Sum.inr ⟨(i, j), hne⟩ := rfl

@[simp, grind =] theorem noelVertexEquiv_privA (i : Fin 4) :
    noelVertexEquiv (.privA i) = Sum.inl (Sum.inl i) := rfl
@[simp, grind =] theorem noelVertexEquiv_privB (i : Fin 4) :
    noelVertexEquiv (.privB i) = Sum.inl (Sum.inr i) := rfl
@[simp, grind =] theorem noelVertexEquiv_term (i j : Fin 4) (hne : j ≠ i) :
    noelVertexEquiv (.term i j hne) = Sum.inr ⟨(i, j), hne⟩ := rfl
@[simp, grind =] theorem noelVertexEquiv_symm_inl_inl (i : Fin 4) :
    noelVertexEquiv.symm (Sum.inl (Sum.inl i)) = .privA i := rfl
@[simp, grind =] theorem noelVertexEquiv_symm_inl_inr (i : Fin 4) :
    noelVertexEquiv.symm (Sum.inl (Sum.inr i)) = .privB i := rfl
@[simp, grind =] theorem noelVertexEquiv_symm_inr (p : {p : Fin 4 × Fin 4 // p.2 ≠ p.1}) :
    noelVertexEquiv.symm (Sum.inr p) = .term p.1.1 p.1.2 p.2 := rfl

/-- Finite enumeration of `NoelVertex` induced by `noelVertexEquiv`. -/
instance instFintypeNoelVertex : Fintype NoelVertex := Fintype.ofEquiv _ noelVertexEquiv.symm

/-- The vertex type `NoelVertex` has cardinality `20`. -/
@[simp] theorem card_noelVertex : Fintype.card NoelVertex = 20 := by
  rw [Fintype.card_congr noelVertexEquiv]; decide

/-- The `Nat.card` of `NoelVertex` is `20`. -/
theorem natCard_noelVertex : Nat.card NoelVertex = 20 := by
  rw [Nat.card_eq_fintype_card, card_noelVertex]

namespace NoelVertex

/-- The block index `i : Fin 4` containing a vertex of `NoelVertex`. -/
def block : NoelVertex → Fin 4 | privA i | privB i | term i _ _ => i
/-- Definitional expansion of `NoelVertex.block`. -/
lemma block_def (v : NoelVertex) :
    v.block = match v with | privA i | privB i | term i _ _ => i := rfl
@[simp, grind =] theorem block_privA (i : Fin 4) : (privA i).block = i := rfl
@[simp, grind =] theorem block_privB (i : Fin 4) : (privB i).block = i := rfl
@[simp, grind =] theorem block_term (i j : Fin 4) (hne : j ≠ i) : (term i j hne).block = i := rfl

/-- Predicate selecting the private vertices `privA i` and `privB i` of each block. -/
def IsPrivate : NoelVertex → Prop | privA _ | privB _ => True | term _ _ _ => False
/-- Definitional characterization of `NoelVertex.IsPrivate`. -/
lemma isPrivate_def (v : NoelVertex) :
    v.IsPrivate ↔ (∃ i, v = privA i) ∨ (∃ i, v = privB i) := by cases v <;> simp [IsPrivate]
/-- Decidability of `NoelVertex.IsPrivate`. -/
instance instDecidablePredIsPrivate : DecidablePred IsPrivate
  | privA _ | privB _ => isTrue trivial | term _ _ _ => isFalse not_false
@[simp] theorem isPrivate_privA (i : Fin 4) : (privA i).IsPrivate := trivial
@[simp] theorem isPrivate_privB (i : Fin 4) : (privB i).IsPrivate := trivial
@[simp] theorem not_isPrivate_term (i j : Fin 4) (hne : j ≠ i) :
    ¬(term i j hne).IsPrivate := not_false
/-- Characterization of private vertices in `NoelVertex`. -/
@[grind =] theorem isPrivate_iff {v : NoelVertex} :
    v.IsPrivate ↔ (∃ i, v = privA i) ∨ (∃ i, v = privB i) := isPrivate_def v

/-- Predicate selecting the terminal vertices `term i j hne` of each block. -/
def IsTerminal : NoelVertex → Prop | privA _ | privB _ => False | term _ _ _ => True
/-- Definitional characterization of `NoelVertex.IsTerminal`. -/
lemma isTerminal_def (v : NoelVertex) :
    v.IsTerminal ↔ ∃ (i j : Fin 4) (hne : j ≠ i), v = term i j hne := by
  cases v with
  | privA _ | privB _ => simp [IsTerminal]
  | term i j hne => exact ⟨fun _ ↦ ⟨i, j, hne, rfl⟩, fun _ ↦ trivial⟩
/-- Decidability of `NoelVertex.IsTerminal`. -/
instance instDecidablePredIsTerminal : DecidablePred IsTerminal
  | privA _ | privB _ => isFalse not_false | term _ _ _ => isTrue trivial
@[simp] theorem not_isTerminal_privA (i : Fin 4) : ¬(privA i).IsTerminal := not_false
@[simp] theorem not_isTerminal_privB (i : Fin 4) : ¬(privB i).IsTerminal := not_false
@[simp] theorem isTerminal_term (i j : Fin 4) (hne : j ≠ i) : (term i j hne).IsTerminal := trivial
/-- Characterization of terminal vertices in `NoelVertex`. -/
@[grind =] theorem isTerminal_iff {v : NoelVertex} :
    v.IsTerminal ↔ ∃ (i j : Fin 4) (hne : j ≠ i), v = term i j hne := isTerminal_def v
/-- A vertex of `NoelVertex` is terminal if and only if it is not private. -/
theorem isTerminal_iff_not_isPrivate {v : NoelVertex} : v.IsTerminal ↔ ¬v.IsPrivate := by
  cases v <;> simp

end NoelVertex

/-! ### The cubic counterexample graph `noelGraph` and edge classification -/

/-- Noel's `20`-vertex cubic graph: within each block `i : Fin 4`, the private vertices `privA i`
and `privB i` are adjacent to the three terminal vertices `term i j hne` (`j ≠ i`), and across
distinct blocks `i ≠ j`, `term i j hne` is adjacent to `term j i hne.symm`. -/
def noelGraph : SimpleGraph NoelVertex where
  Adj u v := match u, v with
    | .privA i, .term i' _ _ => i = i'
    | .term i' _ _, .privA i => i' = i
    | .privB i, .term i' _ _ => i = i'
    | .term i' _ _, .privB i => i' = i
    | .term i j _, .term i' j' _ => i = j' ∧ j = i'
    | _, _ => False
  symm := ⟨by
    rintro (i | i | ⟨i, j, _⟩) (i' | i' | ⟨i', j', _⟩) h
    all_goals first | exact False.elim h | exact h.symm | exact ⟨h.2.symm, h.1.symm⟩⟩
  loopless := ⟨by rintro (i | i | ⟨i, j, hne⟩) h <;> first | exact h | exact hne h.2⟩

/-- Definitional expansion of adjacency in `SimpleGraph.noelGraph`. -/
lemma noelGraph_adj_def (u v : NoelVertex) :
    noelGraph.Adj u v ↔ match u, v with
      | .privA i, .term i' _ _ => i = i'
      | .term i' _ _, .privA i => i' = i
      | .privB i, .term i' _ _ => i = i'
      | .term i' _ _, .privB i => i' = i
      | .term i j _, .term i' j' _ => i = j' ∧ j = i'
      | _, _ => False := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.noelGraph`. -/
instance instDecidableRelNoelGraphAdj : DecidableRel noelGraph.Adj
  | .privA i, .term i' _ _ => inferInstanceAs (Decidable (i = i'))
  | .term i' _ _, .privA i => inferInstanceAs (Decidable (i' = i))
  | .privB i, .term i' _ _ => inferInstanceAs (Decidable (i = i'))
  | .term i' _ _, .privB i => inferInstanceAs (Decidable (i' = i))
  | .term i j _, .term i' j' _ => inferInstanceAs (Decidable (i = j' ∧ j = i'))
  | .privA _, .privA _ | .privA _, .privB _
  | .privB _, .privA _ | .privB _, .privB _ => isFalse not_false

@[simp] theorem not_noelGraph_adj_privA_privA (i j : Fin 4) :
    ¬noelGraph.Adj (.privA i) (.privA j) := not_false
@[simp] theorem not_noelGraph_adj_privA_privB (i j : Fin 4) :
    ¬noelGraph.Adj (.privA i) (.privB j) := not_false
@[simp] theorem not_noelGraph_adj_privB_privA (i j : Fin 4) :
    ¬noelGraph.Adj (.privB i) (.privA j) := not_false
@[simp] theorem not_noelGraph_adj_privB_privB (i j : Fin 4) :
    ¬noelGraph.Adj (.privB i) (.privB j) := not_false

@[simp, grind =] theorem noelGraph_adj_privA_term (k i j : Fin 4) (hne : j ≠ i) :
    noelGraph.Adj (.privA k) (.term i j hne) ↔ k = i := Iff.rfl
@[simp, grind =] theorem noelGraph_adj_term_privA (i j : Fin 4) (hne : j ≠ i) (k : Fin 4) :
    noelGraph.Adj (.term i j hne) (.privA k) ↔ i = k := Iff.rfl
@[simp, grind =] theorem noelGraph_adj_privB_term (k i j : Fin 4) (hne : j ≠ i) :
    noelGraph.Adj (.privB k) (.term i j hne) ↔ k = i := Iff.rfl
@[simp, grind =] theorem noelGraph_adj_term_privB (i j : Fin 4) (hne : j ≠ i) (k : Fin 4) :
    noelGraph.Adj (.term i j hne) (.privB k) ↔ i = k := Iff.rfl
@[simp, grind =]
theorem noelGraph_adj_term_term (i j : Fin 4) (hne : j ≠ i) (i' j' : Fin 4) (hne' : j' ≠ i') :
    noelGraph.Adj (.term i j hne) (.term i' j' hne') ↔ i = j' ∧ j = i' := Iff.rfl

/-- In block `i`, `privA i` is adjacent to every terminal vertex `term i j hne`. -/
theorem noelGraph_adj_privA_term_self (i j : Fin 4) (hne : j ≠ i) :
    noelGraph.Adj (.privA i) (.term i j hne) := rfl
/-- In block `i`, `privB i` is adjacent to every terminal vertex `term i j hne`. -/
theorem noelGraph_adj_privB_term_self (i j : Fin 4) (hne : j ≠ i) :
    noelGraph.Adj (.privB i) (.term i j hne) := rfl
/-- Across distinct blocks `i ≠ j`, `term i j hne` is adjacent to `term j i hne.symm`. -/
theorem noelGraph_adj_cross (i j : Fin 4) (hne : j ≠ i) :
    noelGraph.Adj (.term i j hne) (.term j i hne.symm) := ⟨rfl, rfl⟩

/-- The internal edge of block `i` joining `privA i` and `term i j hne`. -/
def noelInternalEdgeA (i j : Fin 4) (hne : j ≠ i) : noelGraph.edgeSet :=
  ⟨s(.privA i, .term i j hne), noelGraph_adj_privA_term_self i j hne⟩
@[simp, grind =] theorem val_noelInternalEdgeA (i j : Fin 4) (hne : j ≠ i) :
    (noelInternalEdgeA i j hne : Sym2 NoelVertex) = s(.privA i, .term i j hne) := rfl

/-- The internal edge of block `i` joining `privB i` and `term i j hne`. -/
def noelInternalEdgeB (i j : Fin 4) (hne : j ≠ i) : noelGraph.edgeSet :=
  ⟨s(.privB i, .term i j hne), noelGraph_adj_privB_term_self i j hne⟩
@[simp, grind =] theorem val_noelInternalEdgeB (i j : Fin 4) (hne : j ≠ i) :
    (noelInternalEdgeB i j hne : Sym2 NoelVertex) = s(.privB i, .term i j hne) := rfl

/-- The cross edge joining `term i j hne` in block `i` to `term j i hne.symm` in block `j`. -/
def noelCrossEdge (i j : Fin 4) (hne : j ≠ i) : noelGraph.edgeSet :=
  ⟨s(.term i j hne, .term j i hne.symm), noelGraph_adj_cross i j hne⟩
@[simp, grind =] theorem val_noelCrossEdge (i j : Fin 4) (hne : j ≠ i) :
    (noelCrossEdge i j hne : Sym2 NoelVertex) = s(.term i j hne, .term j i hne.symm) := rfl

/-- Reversing `(i, j)` yields the same undirected cross edge. -/
theorem noelCrossEdge_symm (i j : Fin 4) (hne : j ≠ i) :
    noelCrossEdge j i hne.symm = noelCrossEdge i j hne := Subtype.ext Sym2.eq_swap

/-- Injectivity of `noelInternalEdgeA` in `(i, j)`. -/
theorem noelInternalEdgeA_inj {i j : Fin 4} {hne : j ≠ i} {i' j' : Fin 4} {hne' : j' ≠ i'}
    (h : noelInternalEdgeA i j hne = noelInternalEdgeA i' j' hne') : i = i' ∧ j = j' := by
  rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, _⟩
  · injection h1 with hi; injection h2 with _ hj; exact ⟨hi, hj⟩
  · cases h1

/-- Injectivity of `noelInternalEdgeB` in `(i, j)`. -/
theorem noelInternalEdgeB_inj {i j : Fin 4} {hne : j ≠ i} {i' j' : Fin 4} {hne' : j' ≠ i'}
    (h : noelInternalEdgeB i j hne = noelInternalEdgeB i' j' hne') : i = i' ∧ j = j' := by
  rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, _⟩
  · injection h1 with hi; injection h2 with _ hj; exact ⟨hi, hj⟩
  · cases h1

/-- An internal `privA` edge is never equal to an internal `privB` edge. -/
theorem noelInternalEdgeA_ne_noelInternalEdgeB (i j : Fin 4) (hne : j ≠ i)
    (i' j' : Fin 4) (hne' : j' ≠ i') : noelInternalEdgeA i j hne ≠ noelInternalEdgeB i' j' hne' :=
  fun h ↦ by rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

/-- An internal `privA` edge is never equal to a cross edge. -/
theorem noelInternalEdgeA_ne_noelCrossEdge (i j : Fin 4) (hne : j ≠ i)
    (i' j' : Fin 4) (hne' : j' ≠ i') : noelInternalEdgeA i j hne ≠ noelCrossEdge i' j' hne' :=
  fun h ↦ by rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

/-- An internal `privB` edge is never equal to a cross edge. -/
theorem noelInternalEdgeB_ne_noelCrossEdge (i j : Fin 4) (hne : j ≠ i)
    (i' j' : Fin 4) (hne' : j' ≠ i') : noelInternalEdgeB i j hne ≠ noelCrossEdge i' j' hne' :=
  fun h ↦ by rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

/-- Complete constructor-level classification of edges in `noelGraph`: every edge is an internal
`privA` edge, an internal `privB` edge, or a cross edge. -/
theorem noelGraph_edge_cases (e : noelGraph.edgeSet) :
    (∃ (i j : Fin 4) (hne : j ≠ i), e = noelInternalEdgeA i j hne) ∨
      (∃ (i j : Fin 4) (hne : j ≠ i), e = noelInternalEdgeB i j hne) ∨
      (∃ (i j : Fin 4) (hne : j ≠ i), e = noelCrossEdge i j hne) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    change noelGraph.Adj u v at he
    cases u with
    | privA k =>
      cases v with
      | privA _ | privB _ => exact False.elim he
      | term i j hne => change k = i at he; subst k; exact Or.inl ⟨i, j, hne, rfl⟩
    | privB k =>
      cases v with
      | privA _ | privB _ => exact False.elim he
      | term i j hne => change k = i at he; subst k; exact Or.inr (Or.inl ⟨i, j, hne, rfl⟩)
    | term i j hne =>
      cases v with
      | privA k => change i = k at he; subst k; exact Or.inl ⟨i, j, hne, Subtype.ext Sym2.eq_swap⟩
      | privB k =>
        change i = k at he; subst k; exact Or.inr (Or.inl ⟨i, j, hne, Subtype.ext Sym2.eq_swap⟩)
      | term i' j' _ => rcases he with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨i, j, hne, rfl⟩)

/-- Every edge of `noelGraph` incident to `privA i` has the form `noelInternalEdgeA i j hne`. -/
theorem mem_noelGraph_edge_privA_cases {e : noelGraph.edgeSet} {i : Fin 4}
    (hv : NoelVertex.privA i ∈ (e : Sym2 NoelVertex)) :
    ∃ (j : Fin 4) (hne : j ≠ i), e = noelInternalEdgeA i j hne := by
  rcases noelGraph_edge_cases e with ⟨i', j, hne, rfl⟩ | ⟨i', j, hne, rfl⟩ | ⟨i', j, hne, rfl⟩
  · simp only [val_noelInternalEdgeA, Sym2.mem_iff, NoelVertex.privA.injEq, reduceCtorEq,
      or_false] at hv
    subst i'; exact ⟨j, hne, rfl⟩
  · simp at hv
  · simp at hv

/-- Every edge of `noelGraph` incident to `privB i` has the form `noelInternalEdgeB i j hne`. -/
theorem mem_noelGraph_edge_privB_cases {e : noelGraph.edgeSet} {i : Fin 4}
    (hv : NoelVertex.privB i ∈ (e : Sym2 NoelVertex)) :
    ∃ (j : Fin 4) (hne : j ≠ i), e = noelInternalEdgeB i j hne := by
  rcases noelGraph_edge_cases e with ⟨i', j, hne, rfl⟩ | ⟨i', j, hne, rfl⟩ | ⟨i', j, hne, rfl⟩
  · simp at hv
  · simp only [val_noelInternalEdgeB, Sym2.mem_iff, NoelVertex.privB.injEq, reduceCtorEq,
      or_false] at hv
    subst i'; exact ⟨j, hne, rfl⟩
  · simp at hv

/-- Every edge of `noelGraph` incident to `term i j hne` is one of `noelInternalEdgeA i j hne`,
`noelInternalEdgeB i j hne`, or `noelCrossEdge i j hne`. -/
theorem mem_noelGraph_edge_term_cases {e : noelGraph.edgeSet} {i j : Fin 4} {hne : j ≠ i}
    (hv : NoelVertex.term i j hne ∈ (e : Sym2 NoelVertex)) :
    e = noelInternalEdgeA i j hne ∨
      e = noelInternalEdgeB i j hne ∨
      e = noelCrossEdge i j hne := by
  rcases noelGraph_edge_cases e with ⟨i', j', hne', rfl⟩ | ⟨i', j', hne', rfl⟩ | ⟨i', j', hne', rfl⟩
  · simp only [val_noelInternalEdgeA, Sym2.mem_iff, reduceCtorEq, false_or] at hv
    injection hv with hi hj; subst i' j'; exact Or.inl rfl
  · simp only [val_noelInternalEdgeB, Sym2.mem_iff, reduceCtorEq, false_or] at hv
    injection hv with hi hj; subst i' j'; exact Or.inr (Or.inl rfl)
  · simp only [val_noelCrossEdge, Sym2.mem_iff] at hv
    rcases hv with hv | hv
    · injection hv with hi hj; subst i' j'; exact Or.inr (Or.inr rfl)
    · injection hv with hi hj; subst i' j'; exact Or.inr (Or.inr (noelCrossEdge_symm i j hne))

/-- Predicate asserting that an edge `e : noelGraph.edgeSet` is an internal edge of block `i`. -/
def IsNoelInternalEdge (i : Fin 4) (e : noelGraph.edgeSet) : Prop :=
  ∀ v ∈ (e : Sym2 NoelVertex), v.block = i

/-- Definitional expansion of `SimpleGraph.IsNoelInternalEdge`. -/
lemma isNoelInternalEdge_def (i : Fin 4) (e : noelGraph.edgeSet) :
    IsNoelInternalEdge i e ↔ ∀ v ∈ (e : Sym2 NoelVertex), v.block = i := Iff.rfl

/-- Decidability of `SimpleGraph.IsNoelInternalEdge`. -/
instance instDecidablePredIsNoelInternalEdge (i : Fin 4) : DecidablePred (IsNoelInternalEdge i) :=
  fun e ↦ by unfold IsNoelInternalEdge; infer_instance

@[simp, grind =] theorem isNoelInternalEdge_noelInternalEdgeA (k i j : Fin 4) (hne : j ≠ i) :
    IsNoelInternalEdge k (noelInternalEdgeA i j hne) ↔ i = k := by simp [IsNoelInternalEdge]
@[simp, grind =] theorem isNoelInternalEdge_noelInternalEdgeB (k i j : Fin 4) (hne : j ≠ i) :
    IsNoelInternalEdge k (noelInternalEdgeB i j hne) ↔ i = k := by simp [IsNoelInternalEdge]
@[simp] theorem not_isNoelInternalEdge_noelCrossEdge (k i j : Fin 4) (hne : j ≠ i) :
    ¬IsNoelInternalEdge k (noelCrossEdge i j hne) := by
  simp only [IsNoelInternalEdge, val_noelCrossEdge, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
    NoelVertex.block_term]
  rintro ⟨rfl, hji⟩; exact hne hji

/-- Predicate asserting that an edge `e : noelGraph.edgeSet` is a cross edge. -/
def IsNoelCrossEdge (e : noelGraph.edgeSet) : Prop :=
  ∃ (i j : Fin 4) (hne : j ≠ i), e = noelCrossEdge i j hne

/-- Definitional expansion of `SimpleGraph.IsNoelCrossEdge`. -/
lemma isNoelCrossEdge_def (e : noelGraph.edgeSet) :
    IsNoelCrossEdge e ↔ ∃ (i j : Fin 4) (hne : j ≠ i), e = noelCrossEdge i j hne := Iff.rfl

/-- Decidability of `SimpleGraph.IsNoelCrossEdge`. -/
instance instDecidablePredIsNoelCrossEdge : DecidablePred IsNoelCrossEdge :=
  fun e ↦ by unfold IsNoelCrossEdge; infer_instance

@[simp] theorem not_isNoelCrossEdge_noelInternalEdgeA (i j : Fin 4) (hne : j ≠ i) :
    ¬IsNoelCrossEdge (noelInternalEdgeA i j hne) :=
  fun ⟨i', j', hne', h⟩ ↦ noelInternalEdgeA_ne_noelCrossEdge i j hne i' j' hne' h
@[simp] theorem not_isNoelCrossEdge_noelInternalEdgeB (i j : Fin 4) (hne : j ≠ i) :
    ¬IsNoelCrossEdge (noelInternalEdgeB i j hne) :=
  fun ⟨i', j', hne', h⟩ ↦ noelInternalEdgeB_ne_noelCrossEdge i j hne i' j' hne' h
@[simp] theorem isNoelCrossEdge_noelCrossEdge (i j : Fin 4) (hne : j ≠ i) :
    IsNoelCrossEdge (noelCrossEdge i j hne) := ⟨i, j, hne, rfl⟩

/-- Every edge of `noelGraph` is either an internal edge of a unique block `i : Fin 4` or a cross
edge. -/
theorem noelGraph_edge_internal_or_cross (e : noelGraph.edgeSet) :
    (∃! i : Fin 4, IsNoelInternalEdge i e) ∨ IsNoelCrossEdge e := by
  rcases noelGraph_edge_cases e with ⟨i, j, hne, rfl⟩ | ⟨i, j, hne, rfl⟩ | ⟨i, j, hne, rfl⟩
  · exact Or.inl ⟨i, by simp, fun k hk ↦ (by simpa using hk : i = k).symm⟩
  · exact Or.inl ⟨i, by simp, fun k hk ↦ (by simpa using hk : i = k).symm⟩
  · exact Or.inr (isNoelCrossEdge_noelCrossEdge i j hne)

/-! ### Induced `K_{2,3}` block embeddings -/

/-- Induced subgraph embedding of `K_{2,3}` (`completeBipartiteGraph (Fin 2) (Fin 3)`) onto block
`i` of `noelGraph`, sending `Sum.inl 0 ↦ privA i`, `Sum.inl 1 ↦ privB i`, and
`Sum.inr k ↦ term i (i.succAbove k) (Fin.succAbove_ne i k)`. -/
def noelBlockEmb (i : Fin 4) : completeBipartiteGraph (Fin 2) (Fin 3) ↪g noelGraph where
  toFun
    | Sum.inl a => if a = 0 then .privA i else .privB i
    | Sum.inr k => .term i (i.succAbove k) (Fin.succAbove_ne i k)
  inj' := by
    rintro (a₁ | k₁) (a₂ | k₂) h
    · by_cases h₁ : a₁ = 0 <;> by_cases h₂ : a₂ = 0
      · exact congrArg Sum.inl (h₁.trans h₂.symm)
      · simp only [h₁, h₂, ↓reduceIte] at h; cases h
      · simp only [h₁, h₂, ↓reduceIte] at h; cases h
      · have hv₁ : a₁.val ≠ 0 := fun hv ↦ h₁ (Fin.ext hv)
        have hv₂ : a₂.val ≠ 0 := fun hv ↦ h₂ (Fin.ext hv)
        exact congrArg Sum.inl (Fin.ext (by omega))
    · by_cases h₁ : a₁ = 0 <;> simp only [h₁, ↓reduceIte] at h <;> cases h
    · by_cases h₂ : a₂ = 0 <;> simp only [h₂, ↓reduceIte] at h <;> cases h
    · injection h with _ hk; exact congrArg Sum.inr (Fin.succAbove_right_injective hk)
  map_rel_iff' := by
    rintro (a₁ | k₁) (a₂ | k₂)
    · by_cases h₁ : a₁ = 0 <;> by_cases h₂ : a₂ = 0 <;> simp [h₁, h₂]
    · by_cases h₁ : a₁ = 0 <;> simp [h₁]
    · by_cases h₂ : a₂ = 0 <;> simp [h₂]
    · simp [Fin.succAbove_ne i k₁]

/-- Definitional expansion of `SimpleGraph.noelBlockEmb`. -/
lemma noelBlockEmb_def (i : Fin 4) (x : Fin 2 ⊕ Fin 3) :
    noelBlockEmb i x = match x with
      | Sum.inl a => if a = 0 then .privA i else .privB i
      | Sum.inr k => .term i (i.succAbove k) (Fin.succAbove_ne i k) := rfl

@[simp, grind =] theorem noelBlockEmb_inl_zero (i : Fin 4) :
    noelBlockEmb i (Sum.inl 0) = .privA i := rfl
@[simp, grind =] theorem noelBlockEmb_inl_one (i : Fin 4) :
    noelBlockEmb i (Sum.inl 1) = .privB i := rfl
@[simp, grind =] theorem noelBlockEmb_inr (i : Fin 4) (k : Fin 3) :
    noelBlockEmb i (Sum.inr k) = .term i (i.succAbove k) (Fin.succAbove_ne i k) := rfl
@[simp, grind =] theorem block_noelBlockEmb (i : Fin 4) (x : Fin 2 ⊕ Fin 3) :
    (noelBlockEmb i x).block = i := by
  rcases x with a | k
  · by_cases ha : a = 0 <;> simp [noelBlockEmb_def, ha]
  · rfl

/-- The image of `noelBlockEmb i` is precisely the set of vertices in block `i`. -/
theorem range_noelBlockEmb (i : Fin 4) :
    Set.range (noelBlockEmb i) = {v : NoelVertex | v.block = i} := by
  ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨x, rfl⟩; exact block_noelBlockEmb i x, fun hv ↦ ?_⟩
  cases v with
  | privA i' => subst hv; exact ⟨Sum.inl 0, rfl⟩
  | privB i' => subst hv; exact ⟨Sum.inl 1, rfl⟩
  | term i' j hne =>
    change i' = i at hv; subst i'
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
    exact ⟨Sum.inr k, by simp [hk]⟩

/-- The four induced `K_{2,3}` blocks `noelBlockEmb i` (`i : Fin 4`) are pairwise
vertex-disjoint. -/
theorem pairwise_disjoint_range_noelBlockEmb :
    Pairwise fun i j : Fin 4 ↦
      Disjoint (Set.range (noelBlockEmb i)) (Set.range (noelBlockEmb j)) := by
  intro i j hij
  rw [range_noelBlockEmb, range_noelBlockEmb, Set.disjoint_left]
  exact fun _ hvi hvj ↦ hij (hvi.symm.trans hvj)

/-! ### Degree, regularity, edge count, and connectivity of `noelGraph` -/

private def blockTermEmb (i : Fin 4) : Fin 3 ↪ NoelVertex where
  toFun k := .term i (i.succAbove k) (Fin.succAbove_ne i k)
  inj' k₁ k₂ h := by injection h with _ hk; exact Fin.succAbove_right_injective hk

private lemma neighborFinset_priv_eq {v : NoelVertex} {i : Fin 4}
    (hv : v = .privA i ∨ v = .privB i) :
    noelGraph.neighborFinset v = Finset.univ.map (blockTermEmb i) := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and, blockTermEmb]
  rcases hv with rfl | rfl <;> cases w with
    | privA _ | privB _ => simp
    | term i' j hne =>
      refine ⟨fun h ↦ ?_, fun ⟨_, hk⟩ ↦ congrArg NoelVertex.block hk⟩
      · change i = i' at h; subst i
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨k, rfl⟩

/-- The three neighbors of `term i j hne` in `noelGraph` are `privA i`, `privB i`, and
`term j i hne.symm`. -/
theorem noelGraph_neighborFinset_term (i j : Fin 4) (hne : j ≠ i) :
    noelGraph.neighborFinset (.term i j hne) = {.privA i, .privB i, .term j i hne.symm} := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  cases w with
  | privA k | privB k => simp [eq_comm]
  | term i' j' hne' =>
    simp only [noelGraph_adj_term_term, reduceCtorEq, false_or]
    exact ⟨by rintro ⟨rfl, rfl⟩; rfl, fun h ↦ by injection h with hi hj; exact ⟨hj.symm, hi.symm⟩⟩

/-- Every vertex of `noelGraph` has degree `3`. -/
@[simp] theorem noelGraph_degree (v : NoelVertex) : noelGraph.degree v = 3 := by
  rw [← card_neighborFinset_eq_degree]
  cases v with
  | privA i =>
    rw [neighborFinset_priv_eq (Or.inl rfl), Finset.card_map, Finset.card_univ, Fintype.card_fin]
  | privB i =>
    rw [neighborFinset_priv_eq (Or.inr rfl), Finset.card_map, Finset.card_univ, Fintype.card_fin]
  | term i j hne =>
    rw [noelGraph_neighborFinset_term, Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

/-- The graph `noelGraph` is `3`-regular (cubic). -/
theorem noelGraph_isRegularOfDegree_three : noelGraph.IsRegularOfDegree 3 := noelGraph_degree

/-- The maximum degree of `noelGraph` is `3`. -/
@[simp] theorem noelGraph_maxDegree : noelGraph.maxDegree = 3 :=
  noelGraph_isRegularOfDegree_three.maxDegree_eq

/-- The cubic `20`-vertex graph `noelGraph` has exactly `30` edges. -/
@[simp] theorem noelGraph_card_edgeFinset : noelGraph.edgeFinset.card = 30 := by
  have hsum := noelGraph.sum_degrees_eq_twice_card_edges
  simp only [noelGraph_degree, Finset.sum_const, Finset.card_univ, card_noelVertex, smul_eq_mul]
    at hsum
  omega

private lemma reachable_privA_block (v : NoelVertex) : noelGraph.Reachable v (.privA v.block) := by
  cases v with
  | privA _ => exact Reachable.refl _
  | privB i =>
    exact (noelGraph_adj_privB_term_self i (i.succAbove 0) (Fin.succAbove_ne i 0)).reachable.trans
      (noelGraph_adj_privA_term_self i (i.succAbove 0) (Fin.succAbove_ne i 0)).symm.reachable
  | term i j hne => exact (noelGraph_adj_privA_term_self i j hne).symm.reachable

private lemma reachable_privA_zero (i : Fin 4) : noelGraph.Reachable (.privA i) (.privA 0) := by
  by_cases hi : i = 0
  · exact hi ▸ Reachable.refl _
  · have hne : (0 : Fin 4) ≠ i := Ne.symm hi
    exact ((noelGraph_adj_privA_term_self i 0 hne).reachable.trans
      (noelGraph_adj_cross i 0 hne).reachable).trans
      (noelGraph_adj_privA_term_self 0 i hne.symm).symm.reachable

/-- The graph `noelGraph` is connected. -/
theorem noelGraph_connected : noelGraph.Connected :=
  ⟨fun u v ↦
    ((reachable_privA_block u).trans (reachable_privA_zero u.block)).trans
      ((reachable_privA_block v).trans (reachable_privA_zero v.block)).symm⟩

/-! ### Explicit total `4`-coloring and `χ''(noelGraph) = 4` -/

/-- Terminal color table in `Fin 3` (`{0, 1, 2}`) for `term i j hne`:
row `0` has `-, 1, 2, 0`; row `1` has `0, -, 2, 1`; row `2` has `0, 1, -, 2`;
and row `3` has `1, 2, 0, -`. -/
def noelTermColor (i j : Fin 4) : Fin 3 :=
  if hi : i.val < 3 then
    if hj : j.val < 3 then ⟨j.val, hj⟩ else ⟨i.val, hi⟩
  else
    if hj : j.val < 3 then ⟨j.val, hj⟩ + 1 else 0

/-- Definitional expansion of `SimpleGraph.noelTermColor`. -/
lemma noelTermColor_def (i j : Fin 4) :
    noelTermColor i j =
      if hi : i.val < 3 then
        if hj : j.val < 3 then ⟨j.val, hj⟩ else ⟨i.val, hi⟩
      else
        if hj : j.val < 3 then ⟨j.val, hj⟩ + 1 else 0 := rfl

/-- Within each block `i`, the three terminal vertices `term i j hne` (`j ≠ i`) receive pairwise
distinct colors in `Fin 3`. -/
theorem noelTermColor_injective {i j₁ j₂ : Fin 4} (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i)
    (heq : noelTermColor i j₁ = noelTermColor i j₂) : j₁ = j₂ := by
  revert i j₁ j₂; decide

/-- Across every cross edge (`j ≠ i`), the endpoints `term i j hne` and `term j i hne.symm`
receive distinct terminal colors. -/
theorem noelTermColor_ne_symm {i j : Fin 4} (hne : j ≠ i) :
    noelTermColor i j ≠ noelTermColor j i := by revert i j; decide

/-- Vertex palette of Noel's total `4`-coloring: private vertices receive `3 : Fin 4`, while
terminal vertices `term i j hne` receive `(noelTermColor i j).castSucc`. -/
def noelVertexColor : NoelVertex → Fin 4
  | .privA _ | .privB _ => 3
  | .term i j _ => (noelTermColor i j).castSucc

/-- Definitional expansion of `SimpleGraph.noelVertexColor`. -/
lemma noelVertexColor_def (v : NoelVertex) :
    noelVertexColor v = match v with
      | .privA _ | .privB _ => 3
      | .term i j _ => (noelTermColor i j).castSucc := rfl

@[simp, grind =] theorem noelVertexColor_privA (i : Fin 4) : noelVertexColor (.privA i) = 3 := rfl
@[simp, grind =] theorem noelVertexColor_privB (i : Fin 4) : noelVertexColor (.privB i) = 3 := rfl
@[simp, grind =] theorem noelVertexColor_term (i j : Fin 4) (hne : j ≠ i) :
    noelVertexColor (.term i j hne) = (noelTermColor i j).castSucc := rfl

/-- Symmetric pair function assigning edge colors in `Fin 4`: internal `privA` edges get
`(noelTermColor i j + 1).castSucc`, internal `privB` edges get
`(noelTermColor i j + 2).castSucc`, and cross edges get `3`. -/
def noelPairEdgeColor : NoelVertex → NoelVertex → Fin 4
  | .privA i, .term _ j _ | .term _ j _, .privA i => (noelTermColor i j + 1).castSucc
  | .privB i, .term _ j _ | .term _ j _, .privB i => (noelTermColor i j + 2).castSucc
  | _, _ => 3

/-- Symmetry of `SimpleGraph.noelPairEdgeColor` in its two vertex arguments. -/
lemma noelPairEdgeColor_symm (u v : NoelVertex) :
    noelPairEdgeColor u v = noelPairEdgeColor v u := by cases u <;> cases v <;> rfl

/-- Edge palette of Noel's total `4`-coloring lifted symmetrically to `noelGraph.edgeSet`. -/
def noelEdgeColor (e : noelGraph.edgeSet) : Fin 4 :=
  Sym2.lift ⟨noelPairEdgeColor, noelPairEdgeColor_symm⟩ e.1

/-- Definitional characterization of `SimpleGraph.noelEdgeColor` on unordered vertex pairs. -/
lemma noelEdgeColor_mk (u v : NoelVertex) (h : s(u, v) ∈ noelGraph.edgeSet) :
    noelEdgeColor ⟨s(u, v), h⟩ = noelPairEdgeColor u v := rfl

@[simp, grind =] theorem noelEdgeColor_noelInternalEdgeA (i j : Fin 4) (hne : j ≠ i) :
    noelEdgeColor (noelInternalEdgeA i j hne) = (noelTermColor i j + 1).castSucc := rfl
@[simp, grind =] theorem noelEdgeColor_noelInternalEdgeB (i j : Fin 4) (hne : j ≠ i) :
    noelEdgeColor (noelInternalEdgeB i j hne) = (noelTermColor i j + 2).castSucc := rfl
@[simp, grind =] theorem noelEdgeColor_noelCrossEdge (i j : Fin 4) (hne : j ≠ i) :
    noelEdgeColor (noelCrossEdge i j hne) = 3 := rfl

private lemma castSucc_ne_three (x : Fin 3) : x.castSucc ≠ (3 : Fin 4) := by revert x; decide
private lemma castSucc_ne_add_one (x : Fin 3) : x.castSucc ≠ (x + 1).castSucc := by revert x; decide
private lemma castSucc_ne_add_two (x : Fin 3) : x.castSucc ≠ (x + 2).castSucc := by revert x; decide
private lemma castSucc_add_one_ne_add_two (x : Fin 3) :
    (x + 1).castSucc ≠ (x + 2).castSucc := by revert x; decide

private lemma noelVertexColor_ne_of_adj {u v : NoelVertex} (hadj : noelGraph.Adj u v) :
    noelVertexColor u ≠ noelVertexColor v := by
  cases u with
  | privA _ | privB _ =>
    cases v with
    | privA _ | privB _ => exact False.elim hadj
    | term _ _ _ => exact (castSucc_ne_three _).symm
  | term i j hne =>
    cases v with
    | privA _ | privB _ => exact castSucc_ne_three _
    | term _ _ _ =>
      rcases hadj with ⟨rfl, rfl⟩
      exact fun h ↦ noelTermColor_ne_symm hne (Fin.castSucc_injective 3 h)

private lemma noelVertexColor_ne_noelEdgeColor {v : NoelVertex} {e : noelGraph.edgeSet}
    (hmem : v ∈ (e : Sym2 NoelVertex)) : noelVertexColor v ≠ noelEdgeColor e := by
  rcases noelGraph_edge_cases e with ⟨i, j, hne, rfl⟩ | ⟨i, j, hne, rfl⟩ | ⟨i, j, hne, rfl⟩
  · rcases Sym2.mem_iff.1 hmem with rfl | rfl
    · exact (castSucc_ne_three _).symm
    · exact castSucc_ne_add_one _
  · rcases Sym2.mem_iff.1 hmem with rfl | rfl
    · exact (castSucc_ne_three _).symm
    · exact castSucc_ne_add_two _
  · rcases Sym2.mem_iff.1 hmem with rfl | rfl <;> exact castSucc_ne_three _

private lemma noelEdgeColor_ne_of_incident {e₁ e₂ : noelGraph.edgeSet} (hne : e₁ ≠ e₂)
    {v : NoelVertex} (h₁ : v ∈ (e₁ : Sym2 NoelVertex)) (h₂ : v ∈ (e₂ : Sym2 NoelVertex)) :
    noelEdgeColor e₁ ≠ noelEdgeColor e₂ := by
  cases v with
  | privA i =>
    obtain ⟨j₁, hj₁, rfl⟩ := mem_noelGraph_edge_privA_cases h₁
    obtain ⟨j₂, hj₂, rfl⟩ := mem_noelGraph_edge_privA_cases h₂
    exact fun hcol ↦ hne <| by
      cases noelTermColor_injective hj₁ hj₂ (add_right_cancel (Fin.castSucc_injective 3 hcol)); rfl
  | privB i =>
    obtain ⟨j₁, hj₁, rfl⟩ := mem_noelGraph_edge_privB_cases h₁
    obtain ⟨j₂, hj₂, rfl⟩ := mem_noelGraph_edge_privB_cases h₂
    exact fun hcol ↦ hne <| by
      cases noelTermColor_injective hj₁ hj₂ (add_right_cancel (Fin.castSucc_injective 3 hcol)); rfl
  | term i j _ =>
    rcases mem_noelGraph_edge_term_cases h₁ with rfl | rfl | rfl <;>
      rcases mem_noelGraph_edge_term_cases h₂ with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact castSucc_add_one_ne_add_two _
    · exact castSucc_ne_three _
    · exact (castSucc_add_one_ne_add_two _).symm
    · exact False.elim (hne rfl)
    · exact castSucc_ne_three _
    · exact (castSucc_ne_three _).symm
    · exact (castSucc_ne_three _).symm
    · exact False.elim (hne rfl)

/-- Explicit proper `4`-coloring of `noelGraph.totalGraph`. -/
def noelTotalFourColoring : noelGraph.totalGraph.Coloring (Fin 4) :=
  Coloring.mk (fun | Sum.inl v => noelVertexColor v | Sum.inr e => noelEdgeColor e) (by
    rintro (u | e₁) (v | e₂) hadj
    · exact noelVertexColor_ne_of_adj (totalGraph_adj_inl_inl.1 hadj)
    · exact noelVertexColor_ne_noelEdgeColor (totalGraph_adj_inl_inr.1 hadj)
    · exact (noelVertexColor_ne_noelEdgeColor (totalGraph_adj_inr_inl.1 hadj)).symm
    · obtain ⟨hne, v, hv₁, hv₂⟩ := totalGraph_adj_inr_inr.1 hadj
      exact noelEdgeColor_ne_of_incident hne hv₁ hv₂)

/-- Definitional expansion of `SimpleGraph.noelTotalFourColoring`. -/
lemma noelTotalFourColoring_def (x : NoelVertex ⊕ noelGraph.edgeSet) :
    noelTotalFourColoring x = match x with
      | Sum.inl v => noelVertexColor v
      | Sum.inr e => noelEdgeColor e := rfl

@[simp, grind =] theorem noelTotalFourColoring_inl (v : NoelVertex) :
    noelTotalFourColoring (Sum.inl v) = noelVertexColor v := rfl
@[simp, grind =] theorem noelTotalFourColoring_inr (e : noelGraph.edgeSet) :
    noelTotalFourColoring (Sum.inr e) = noelEdgeColor e := rfl

/-- The total graph of `noelGraph` is `4`-colorable. -/
theorem noelGraph_colorable_totalGraph_four : noelGraph.totalGraph.Colorable 4 :=
  ⟨noelTotalFourColoring⟩

/-- The total chromatic number `χ''(noelGraph)` equals `4`. -/
@[simp]
theorem noelGraph_chromaticNumber_totalGraph : noelGraph.totalGraph.chromaticNumber = 4 := by
  refine le_antisymm noelGraph_colorable_totalGraph_four.chromaticNumber_le ?_
  have hlow := noelGraph.maxDegree_add_one_le_chromaticNumber_totalGraph
  rwa [noelGraph_maxDegree] at hlow

/-- The natural-number total chromatic number of `noelGraph` equals `4`. -/
theorem noelGraph_toNat_chromaticNumber_totalGraph :
    noelGraph.totalGraph.chromaticNumber.toNat = 4 := by
  rw [noelGraph_chromaticNumber_totalGraph]; rfl

/-! ### Explicit induced `9`-cycle embedding -/

/-- Vertex sequence of an induced `9`-cycle in `noelGraph` traversing blocks `0`, `1`, and `2`. -/
def noelNineCycleVert : Fin 9 → NoelVertex
  | ⟨0, _⟩ => .term 0 1 (by decide)
  | ⟨1, _⟩ => .term 1 0 (by decide)
  | ⟨2, _⟩ => .privA 1
  | ⟨3, _⟩ => .term 1 2 (by decide)
  | ⟨4, _⟩ => .term 2 1 (by decide)
  | ⟨5, _⟩ => .privA 2
  | ⟨6, _⟩ => .term 2 0 (by decide)
  | ⟨7, _⟩ => .term 0 2 (by decide)
  | ⟨8, _⟩ => .privA 0

/-- Explicit induced `9`-cycle embedding `cycleGraph 9 ↪g noelGraph` traversing blocks `0`, `1`,
and `2`. -/
def noelNineCycleEmb : cycleGraph 9 ↪g noelGraph where
  toFun := noelNineCycleVert
  inj' := by decide
  map_rel_iff' := by intro a b; revert a b; decide

/-- Definitional expansion of `SimpleGraph.noelNineCycleEmb`. -/
lemma noelNineCycleEmb_def (k : Fin 9) : noelNineCycleEmb k = noelNineCycleVert k := rfl

@[simp, grind =] theorem noelNineCycleEmb_apply (k : Fin 9) :
    noelNineCycleEmb k = noelNineCycleVert k := rfl

end SimpleGraph

end Papers.arxiv_2609_38417
