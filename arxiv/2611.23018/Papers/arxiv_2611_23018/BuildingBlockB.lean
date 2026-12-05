module

/- Source paper attribution (adapted work): Jorik Jooken, "An infinite family of bipartite
hypotraceable graphs", arXiv:2611.23018 (v1), https://arxiv.org/abs/2611.23018, Copyright (c) 2026
Jorik Jooken. Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the
original author has not reviewed this adaptation, and no endorsement is implied. -/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# The 18-Vertex Ellingham-Horton Graph B

This module formalizes the $18$-vertex cubic bipartite graph $B$ due to Ellingham and Horton,
which serves as the initial building block in Jorik Jooken's construction of an infinite family of
bipartite hypotraceable graphs.

## Main declarations

- `Papers.arxiv_2611_23018.BlockBVertex`: The 18-vertex type of the graph $B$.
- `Papers.arxiv_2611_23018.blockBVertexEquivFin`: Equivalence between `BlockBVertex` and `Fin 18`.
- `Papers.arxiv_2611_23018.card_blockBVertex`: Proof that `Fintype.card BlockBVertex = 18`.
- `Papers.arxiv_2611_23018.blockBNbrList`, `Papers.arxiv_2611_23018.graphBEdges`: Explicit
  neighbor lists and the 27 edges of `graphB`.
- `Papers.arxiv_2611_23018.graphB`: The 18-vertex cubic bipartite graph $B$ as a
  `SimpleGraph BlockBVertex`, with `graphB_def`, `graphB_adj`, `edgeFinset_graphB`, and
  `card_edgeFinset_graphB`.
- `Papers.arxiv_2611_23018.isRegularOfDegree_graphB`: Proof that `graphB` is 3-regular.
- `Papers.arxiv_2611_23018.blockBPartA`, `Papers.arxiv_2611_23018.blockBPartB`: The two 9-vertex
  partite sets of `graphB`.
- `Papers.arxiv_2611_23018.isBipartiteWith_graphB`, `Papers.arxiv_2611_23018.isBipartite_graphB`:
  Bipartiteness of `graphB`.
- `Papers.arxiv_2611_23018.blockBSymm`: Involutive graph automorphism of `graphB` swapping `w0`
  with `w1`, `c` with `d`, and exchanging `blockBPartA` and `blockBPartB`.
- `Papers.arxiv_2611_23018.no_hamiltonianCycle_graphB_w0w1_cd`: No Hamiltonian cycle of `graphB`
  contains both edges `s(w0, w1)` and `s(c, d)`.

## Source correspondence

Anchored to `main.tex` (arXiv:2611.23018v1, Section 2.1):

- Figure 1 (`fig:B`): `BlockBVertex`, `graphB`, `blockBPartA`, `blockBPartB`, `blockBSymm`.
- Observation 2 (`obs:B`): `no_hamiltonianCycle_graphB_w0w1_cd`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23018

open SimpleGraph Finset

/-- The 18 vertices of the Ellingham-Horton graph `B`. -/
inductive BlockBVertex : Type
  | u0 | u1 | u2 | u3 | u4 | u5
  | w0 | w1 | w2 | c | d | w5
  | v0 | v1 | v2 | v3 | v4 | v5
  deriving DecidableEq, Repr

/-- Equivalence between `BlockBVertex` and `Fin 18`. -/
def blockBVertexEquivFin : BlockBVertex ≃ Fin 18 where
  toFun
    | .u0 => 0  | .u1 => 1  | .u2 => 2  | .u3 => 3  | .u4 => 4  | .u5 => 5
    | .w0 => 6  | .w1 => 7  | .w2 => 8  | .c  => 9  | .d  => 10 | .w5 => 11
    | .v0 => 12 | .v1 => 13 | .v2 => 14 | .v3 => 15 | .v4 => 16 | .v5 => 17
  invFun i := match i.1 with
    | 0  => .u0 | 1  => .u1 | 2  => .u2 | 3  => .u3 | 4  => .u4 | 5  => .u5
    | 6  => .w0 | 7  => .w1 | 8  => .w2 | 9  => .c  | 10 => .d  | 11 => .w5
    | 12 => .v0 | 13 => .v1 | 14 => .v2 | 15 => .v3 | 16 => .v4 | _  => .v5
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit `Fintype` instance on `BlockBVertex` backed by the 18-constructor list. -/
instance : Fintype BlockBVertex where
  elems := ⟨([BlockBVertex.u0, .u1, .u2, .u3, .u4, .u5, .w0, .w1, .w2, .c, .d, .w5,
    .v0, .v1, .v2, .v3, .v4, .v5] : List BlockBVertex), by decide⟩
  complete x := by cases x <;> decide

/-- `BlockBVertex` has cardinality `18`. -/
theorem card_blockBVertex : Fintype.card BlockBVertex = 18 := rfl

/-- Explicit list of the three neighbors of each vertex in `graphB`. -/
def blockBNbrList : BlockBVertex → List BlockBVertex
  | .u0 => [.v1, .u5, .w0]
  | .u1 => [.w1, .u2, .v0]
  | .u2 => [.u1, .u3, .w2]
  | .u3 => [.u2, .c, .u4]
  | .u4 => [.u3, .d, .u5]
  | .u5 => [.u0, .u4, .w5]
  | .v0 => [.u1, .v5, .w0]
  | .v1 => [.w1, .v2, .u0]
  | .v2 => [.v1, .v3, .w2]
  | .v3 => [.v2, .c, .v4]
  | .v4 => [.v3, .d, .v5]
  | .v5 => [.v0, .v4, .w5]
  | .w0 => [.u0, .v0, .w1]
  | .w1 => [.v1, .u1, .w0]
  | .w2 => [.v2, .u2, .w5]
  | .c  => [.v3, .u3, .d]
  | .d  => [.v4, .u4, .c]
  | .w5 => [.v5, .u5, .w2]

/-- The 27 edges of the Ellingham-Horton graph `B`. -/
def graphBEdges : Finset (Sym2 BlockBVertex) :=
  { s(.w1, .v1), s(.w1, .u1), s(.v2, .v1), s(.v2, .v3), s(.v2, .w2),
    s(.u0, .v1), s(.u0, .u5), s(.u0, .w0), s(.u2, .u1), s(.u2, .u3),
    s(.u2, .w2), s(.v0, .u1), s(.v0, .v5), s(.v0, .w0), s(.c, .v3),
    s(.c, .u3), s(.v4, .v3), s(.v4, .d), s(.v4, .v5), s(.u4, .u3),
    s(.u4, .d), s(.u4, .u5), s(.w5, .v5), s(.w5, .u5), s(.w5, .w2),
    s(.w0, .w1), s(.c, .d) }

/-- The 18-vertex cubic bipartite Ellingham-Horton graph `B`. -/
def graphB : SimpleGraph BlockBVertex where
  Adj x y := y ∈ blockBNbrList x
  symm.symm x y := by cases x <;> revert y <;> decide
  loopless.irrefl x := by cases x <;> decide

/-- Decidability of adjacency in `graphB`. -/
instance : DecidableRel graphB.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (y ∈ blockBNbrList x))

/-- Definitional characterization of adjacency in `graphB` via `blockBNbrList`. -/
theorem graphB_def (x y : BlockBVertex) : graphB.Adj x y ↔ y ∈ blockBNbrList x := Iff.rfl

/-- Characterization of adjacency in `graphB` via membership in `graphBEdges`. -/
theorem graphB_adj (x y : BlockBVertex) : graphB.Adj x y ↔ s(x, y) ∈ graphBEdges := by
  cases x <;> revert y <;> decide

/-- The edge finset of `graphB` equals `graphBEdges`. -/
@[simp]
theorem edgeFinset_graphB : graphB.edgeFinset = graphBEdges := by
  ext e
  induction e with | h x y =>
  simp [graphB_adj]

/-- `graphB` has `27` edges. -/
theorem card_edgeFinset_graphB : #graphB.edgeFinset = 27 := by
  rw [edgeFinset_graphB]
  decide

/-- `graphB` is 3-regular. -/
theorem isRegularOfDegree_graphB : graphB.IsRegularOfDegree 3 := by
  intro x
  cases x <;> decide

/-- The first 9-vertex partite set of `graphB`. -/
def blockBPartA : Finset BlockBVertex :=
  {.u0, .u2, .u4, .w1, .c, .w5, .v0, .v2, .v4}

/-- The second 9-vertex partite set of `graphB`. -/
def blockBPartB : Finset BlockBVertex :=
  {.u1, .u3, .u5, .w0, .w2, .d, .v1, .v3, .v5}

/-- `blockBPartA` and `blockBPartB` form a bipartition of `graphB`. -/
theorem isBipartiteWith_graphB :
    graphB.IsBipartiteWith (blockBPartA : Set BlockBVertex) (blockBPartB : Set BlockBVertex) where
  disjoint := Finset.disjoint_coe.mpr (by decide)
  mem_of_adj x y h := by
    revert h
    cases x <;> revert y <;> decide

/-- `graphB` is bipartite. -/
theorem isBipartite_graphB : graphB.IsBipartite :=
  isBipartiteWith_graphB.isBipartite

/-- Involutive graph automorphism of `graphB` swapping `w0 ↔ w1`, `c ↔ d`, `w2 ↔ w5`,
`u0 ↔ v1`, `v0 ↔ u1`, `u5 ↔ v2`, `v5 ↔ u2`, `u4 ↔ v3`, and `v4 ↔ u3`. -/
def blockBSymm : graphB ≃g graphB where
  toFun
    | .w0 => .w1 | .w1 => .w0
    | .c  => .d  | .d  => .c
    | .w2 => .w5 | .w5 => .w2
    | .u0 => .v1 | .v1 => .u0
    | .v0 => .u1 | .u1 => .v0
    | .u5 => .v2 | .v2 => .u5
    | .v5 => .u2 | .u2 => .v5
    | .u4 => .v3 | .v3 => .u4
    | .v4 => .u3 | .u3 => .v4
  invFun
    | .w0 => .w1 | .w1 => .w0
    | .c  => .d  | .d  => .c
    | .w2 => .w5 | .w5 => .w2
    | .u0 => .v1 | .v1 => .u0
    | .v0 => .u1 | .u1 => .v0
    | .u5 => .v2 | .v2 => .u5
    | .v5 => .u2 | .u2 => .v5
    | .u4 => .v3 | .v3 => .u4
    | .v4 => .u3 | .u3 => .v4
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' {x y} := by cases x <;> revert y <;> decide

@[simp]
lemma blockBSymm_symm : blockBSymm.symm = blockBSymm := rfl

/-- `blockBSymm` is an involution on `BlockBVertex`. -/
theorem blockBSymm_involutive : Function.Involutive blockBSymm := by
  intro x
  cases x <;> rfl

@[simp]
lemma blockBSymm_apply_apply (x : BlockBVertex) : blockBSymm (blockBSymm x) = x :=
  blockBSymm_involutive x

@[simp]
lemma blockBSymm_mem_blockBPartB_iff (x : BlockBVertex) :
    blockBSymm x ∈ blockBPartB ↔ x ∈ blockBPartA := by
  cases x <;> decide

@[simp]
lemma blockBSymm_mem_blockBPartA_iff (x : BlockBVertex) :
    blockBSymm x ∈ blockBPartA ↔ x ∈ blockBPartB := by
  cases x <;> decide

private lemma walk_end_mem_of_closed {V : Type*} {G : SimpleGraph V}
    {A : Finset V} {u v : V} (q : G.Walk u v) (hu : u ∈ A)
    (hclosed : ∀ x ∈ A, ∀ y, s(x, y) ∈ q.edges → y ∈ A) : v ∈ A := by
  induction q with
  | nil => exact hu
  | cons _ q ih =>
    apply ih
    · exact hclosed _ hu _ (by simp)
    · intro x hx y hy
      exact hclosed x hx y (by simp [hy])

private lemma exists_edge_leaving_of_isHamiltonianCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsHamiltonianCycle)
    (A : Finset V) (hne : A.Nonempty) (hnsub : ∃ b, b ∉ A) :
    ∃ x ∈ A, ∃ y ∉ A, s(x, y) ∈ p.edges := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := hnsub
  let r := p.rotate a (hp.mem_support a)
  have hbr : b ∈ r.support := (Walk.mem_support_rotate_iff p a _).mpr (hp.mem_support b)
  let q := r.takeUntil b hbr
  by_contra! hclosed
  have hmem : b ∈ A := walk_end_mem_of_closed q ha fun x hx y hy ↦ by
    by_contra hyA
    have hyp : s(x, y) ∈ p.edges :=
      (p.rotate_edges a (hp.mem_support a)).mem_iff.mp (r.edges_takeUntil_subset_edges hbr hy)
    exact hclosed x hx y hyA hyp
  exact hb hmem

private lemma existsUnique_nonCycle_nbr {v : BlockBVertex} {p : graphB.Walk v v}
    (hp : p.IsHamiltonianCycle) (x : BlockBVertex) :
    ∃! z, graphB.Adj x z ∧ s(x, z) ∉ p.edges := by
  let r := p.rotate x (hp.mem_support x)
  have hr : r.IsHamiltonianCycle := hp.rotate (hp.mem_support x)
  have hnil : ¬r.Nil := hr.isCycle.not_nil
  let y₁ := r.snd
  let y₂ := r.penultimate
  have hy₁₂ : y₁ ≠ y₂ := hr.isCycle.snd_ne_penultimate
  have hadj₁ : graphB.Adj x y₁ := r.adj_snd hnil
  have hadj₂ : graphB.Adj x y₂ := (r.adj_penultimate hnil).symm
  have hedge (y : BlockBVertex) : s(x, y) ∈ p.edges ↔ y = y₁ ∨ y = y₂ := by
    rw [← (p.rotate_edges x (hp.mem_support x)).mem_iff]
    constructor
    · intro hy
      exact hr.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hy
    · rintro (rfl | rfl)
      · exact r.mk_start_snd_mem_edges hnil
      · rw [Sym2.eq_swap]
        exact r.mk_penultimate_end_mem_edges hnil
  let S := graphB.neighborFinset x \ {y₁, y₂}
  have hsub : {y₁, y₂} ⊆ graphB.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simpa [mem_neighborFinset]
  have hcardS : #S = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
      isRegularOfDegree_graphB.degree_eq x, Finset.card_pair hy₁₂]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcardS
  refine ⟨z, ?_, ?_⟩
  · have hmem : z ∈ S := by simp [hz]
    simp only [S, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hmem
    exact ⟨hmem.1, by simp [hedge, hmem.2]⟩
  · intro w hw
    have hwS : w ∈ S := by
      simp only [S, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hw.1, fun h ↦ hw.2 ((hedge w).mpr (.inl h)), fun h ↦ hw.2 ((hedge w).mpr (.inr h))⟩
    rw [hz, Finset.mem_singleton] at hwS
    exact hwS

private def candidateMatching (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    BlockBVertex → BlockBVertex :=
  let mw0 := if b0 then .u0 else .v0
  let mw1 := if b1 then .u1 else .v1
  let mc  := if b2 then .u3 else .v3
  let md  := if b3 then .u4 else .v4
  let mu0 := if b0 then .w0 else if b4 then .v1 else .u5
  let mv0 := if b0 then (if b4 then .u1 else .v5) else .w0
  let mu1 := if b1 then .w1 else if b5 then .v0 else .u2
  let mv1 := if b1 then (if b5 then .u0 else .v2) else .w1
  let mu3 := if b2 then .c else if b6 then .u2 else .u4
  let mv3 := if b2 then (if b6 then .v2 else .v4) else .c
  let mu4 := if b3 then .d else if b7 then .u3 else .u5
  let mv4 := if b3 then (if b7 then .v3 else .v5) else .d
  let mu2 := if mu1 == .u2 then .u1 else if mu3 == .u2 then .u3 else .w2
  let mv2 := if mv1 == .v2 then .v1 else if mv3 == .v2 then .v3 else .w2
  let mu5 := if mu0 == .u5 then .u0 else if mu4 == .u5 then .u4 else .w5
  let mv5 := if mv0 == .v5 then .v0 else if mv4 == .v5 then .v4 else .w5
  let mw2 := if mu2 == .w2 then .u2 else if mv2 == .w2 then .v2 else .w5
  let mw5 := if mu5 == .w5 then .u5 else if mv5 == .w5 then .v5 else .w2
  fun x ↦ match x with
    | .w0 => mw0 | .w1 => mw1 | .c  => mc  | .d  => md
    | .u0 => mu0 | .v0 => mv0 | .u1 => mu1 | .v1 => mv1
    | .u3 => mu3 | .v3 => mv3 | .u4 => mu4 | .v4 => mv4
    | .u2 => mu2 | .v2 => mv2 | .u5 => mu5 | .v5 => mv5
    | .w2 => mw2 | .w5 => mw5

private def closedSubsetLists : List (List BlockBVertex) :=
  [ [.c, .d, .v3, .v4],
    [.c, .d, .u3, .u4],
    [.u0, .v1, .w0, .w1],
    [.u1, .v0, .w0, .w1],
    [.u2, .u3, .u4, .u5, .w2, .w5],
    [.v2, .v3, .v4, .v5, .w2, .w5],
    [.u0, .u5, .v1, .v2, .w2, .w5],
    [.u1, .u2, .v0, .v5, .w2, .w5],
    [.c, .d, .u2, .u3, .u4, .u5, .w2, .w5],
    [.c, .d, .v2, .v3, .v4, .v5, .w2, .w5],
    [.u0, .u5, .v1, .v2, .w0, .w1, .w2, .w5],
    [.u1, .u2, .v0, .v5, .w0, .w1, .w2, .w5] ]

private lemma closedSubsetLists_proper :
    ∀ L ∈ closedSubsetLists, L ≠ [] ∧ ∃ b : BlockBVertex, b ∉ L := by
  decide

private def isValidCandidate (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  let f := candidateMatching b0 b1 b2 b3 b4 b5 b6 b7
  [BlockBVertex.u0, .u1, .u2, .u3, .u4, .u5, .w0, .w1, .w2,
   .c, .d, .w5, .v0, .v1, .v2, .v3, .v4, .v5].all fun x ↦ f (f x) == x

private def hasClosedSubset (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  let f := candidateMatching b0 b1 b2 b3 b4 b5 b6 b7
  closedSubsetLists.any fun L ↦
    L.all fun x ↦
      (blockBNbrList x).all fun y ↦ y == f x || L.contains y

private lemma candidate_killed (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (hv : isValidCandidate b0 b1 b2 b3 b4 b5 b6 b7 = true) :
    hasClosedSubset b0 b1 b2 b3 b4 b5 b6 b7 = true := by
  revert b2 b3 b4 b5 b6 b7 hv
  cases b0 <;> cases b1 <;> decide

private lemma exists_candidateMatching (M : BlockBVertex → BlockBVertex)
    (hadj : ∀ x, graphB.Adj x (M x)) (hinv : ∀ x, M (M x) = x)
    (hw : M .w0 ≠ .w1) (hcd : M .c ≠ .d) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, ∀ x, M x = candidateMatching b0 b1 b2 b3 b4 b5 b6 b7 x := by
  have hM_w0 : M .w0 = .u0 ∨ M .w0 = .v0 := by
    have h := hadj .w0
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact (hw h).elim
  have hw1_ne : M .w1 ≠ .w0 := fun h ↦ hw (by simpa [h] using hinv .w1)
  have hM_w1 : M .w1 = .u1 ∨ M .w1 = .v1 := by
    have h := hadj .w1
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact .inr h
    · exact .inl h
    · exact (hw1_ne h).elim
  have hM_c : M .c = .u3 ∨ M .c = .v3 := by
    have h := hadj .c
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact .inr h
    · exact .inl h
    · exact (hcd h).elim
  have hd_ne : M .d ≠ .c := fun h ↦ hcd (by simpa [h] using hinv .d)
  have hM_d : M .d = .u4 ∨ M .d = .v4 := by
    have h := hadj .d
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact .inr h
    · exact .inl h
    · exact (hd_ne h).elim
  let b0 := decide (M .w0 = .u0)
  let b1 := decide (M .w1 = .u1)
  let b2 := decide (M .c = .u3)
  let b3 := decide (M .d = .u4)
  have hw0_eq : M .w0 = if b0 then .u0 else .v0 := by
    rcases hM_w0 with h | h <;> simp [b0, h]
  have hw1_eq : M .w1 = if b1 then .u1 else .v1 := by
    rcases hM_w1 with h | h <;> simp [b1, h]
  have hc_eq : M .c = if b2 then .u3 else .v3 := by
    rcases hM_c with h | h <;> simp [b2, h]
  have hd_eq : M .d = if b3 then .u4 else .v4 := by
    rcases hM_d with h | h <;> simp [b3, h]
  have hu0_ne_w0 : ¬b0 = true → M .u0 ≠ .w0 := fun hb h ↦ by
    have := hinv .u0; rw [h, hw0_eq] at this; simp [hb] at this
  have hv0_ne_w0 : b0 = true → M .v0 ≠ .w0 := fun hb h ↦ by
    have := hinv .v0; rw [h, hw0_eq] at this; simp [hb] at this
  have hu1_ne_w1 : ¬b1 = true → M .u1 ≠ .w1 := fun hb h ↦ by
    have := hinv .u1; rw [h, hw1_eq] at this; simp [hb] at this
  have hv1_ne_w1 : b1 = true → M .v1 ≠ .w1 := fun hb h ↦ by
    have := hinv .v1; rw [h, hw1_eq] at this; simp [hb] at this
  have hu3_ne_c : ¬b2 = true → M .u3 ≠ .c := fun hb h ↦ by
    have := hinv .u3; rw [h, hc_eq] at this; simp [hb] at this
  have hv3_ne_c : b2 = true → M .v3 ≠ .c := fun hb h ↦ by
    have := hinv .v3; rw [h, hc_eq] at this; simp [hb] at this
  have hu4_ne_d : ¬b3 = true → M .u4 ≠ .d := fun hb h ↦ by
    have := hinv .u4; rw [h, hd_eq] at this; simp [hb] at this
  have hv4_ne_d : b3 = true → M .v4 ≠ .d := fun hb h ↦ by
    have := hinv .v4; rw [h, hd_eq] at this; simp [hb] at this
  let b4 := if b0 then decide (M .v0 = .u1) else decide (M .u0 = .v1)
  let b5 := if b1 then decide (M .v1 = .u0) else decide (M .u1 = .v0)
  let b6 := if b2 then decide (M .v3 = .v2) else decide (M .u3 = .u2)
  let b7 := if b3 then decide (M .v4 = .v3) else decide (M .u4 = .u3)
  have hu0_eq : M .u0 = if b0 then .w0 else if b4 then .v1 else .u5 := by
    by_cases hb : b0 = true
    · have h := hinv .w0; simp only [hw0_eq, hb, ↓reduceIte] at h ⊢; exact h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, b4]
      have hadj0 := hadj .u0
      simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj0
      rcases hadj0 with h | h | h
      · simp [h]
      · simp [h]
      · exact (hu0_ne_w0 hb h).elim
  have hv0_eq : M .v0 = if b0 then (if b4 then .u1 else .v5) else .w0 := by
    by_cases hb : b0 = true
    · simp only [hb, ↓reduceIte, b4]
      have hadj0 := hadj .v0
      simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj0
      rcases hadj0 with h | h | h
      · simp [h]
      · simp [h]
      · exact (hv0_ne_w0 hb h).elim
    · have h := hinv .w0; simp only [hw0_eq, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
  have hu1_eq : M .u1 = if b1 then .w1 else if b5 then .v0 else .u2 := by
    by_cases hb : b1 = true
    · have h := hinv .w1; simp only [hw1_eq, hb, ↓reduceIte] at h ⊢; exact h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, b5]
      have hadj1 := hadj .u1
      simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj1
      rcases hadj1 with h | h | h
      · exact (hu1_ne_w1 hb h).elim
      · simp [h]
      · simp [h]
  have hv1_eq : M .v1 = if b1 then (if b5 then .u0 else .v2) else .w1 := by
    by_cases hb : b1 = true
    · simp only [hb, ↓reduceIte, b5]
      have hadj1 := hadj .v1
      simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj1
      rcases hadj1 with h | h | h
      · exact (hv1_ne_w1 hb h).elim
      · simp [h]
      · simp [h]
    · have h := hinv .w1; simp only [hw1_eq, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
  have hu3_eq : M .u3 = if b2 then .c else if b6 then .u2 else .u4 := by
    by_cases hb : b2 = true
    · have h := hinv .c; simp only [hc_eq, hb, ↓reduceIte] at h ⊢; exact h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, b6]
      have hadj3 := hadj .u3
      simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj3
      rcases hadj3 with h | h | h
      · simp [h]
      · exact (hu3_ne_c hb h).elim
      · simp [h]
  have hv3_eq : M .v3 = if b2 then (if b6 then .v2 else .v4) else .c := by
    by_cases hb : b2 = true
    · simp only [hb, ↓reduceIte, b6]
      have hadj3 := hadj .v3
      simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj3
      rcases hadj3 with h | h | h
      · simp [h]
      · exact (hv3_ne_c hb h).elim
      · simp [h]
    · have h := hinv .c; simp only [hc_eq, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
  have hu4_eq : M .u4 = if b3 then .d else if b7 then .u3 else .u5 := by
    by_cases hb : b3 = true
    · have h := hinv .d; simp only [hd_eq, hb, ↓reduceIte] at h ⊢; exact h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, b7]
      have hadj4 := hadj .u4
      simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj4
      rcases hadj4 with h | h | h
      · simp [h]
      · exact (hu4_ne_d hb h).elim
      · simp [h]
  have hv4_eq : M .v4 = if b3 then (if b7 then .v3 else .v5) else .d := by
    by_cases hb : b3 = true
    · simp only [hb, ↓reduceIte, b7]
      have hadj4 := hadj .v4
      simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj4
      rcases hadj4 with h | h | h
      · simp [h]
      · exact (hv4_ne_d hb h).elim
      · simp [h]
    · have h := hinv .d; simp only [hd_eq, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
  have hinv_iff (x y : BlockBVertex) : M x = y ↔ M y = x :=
    ⟨fun h ↦ h ▸ hinv x, fun h ↦ h ▸ hinv y⟩
  have hu2_eq : M .u2 = if M .u1 == .u2 then .u1 else if M .u3 == .u2 then .u3 else .w2 := by
    have hadj2 := hadj .u2
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj2
    rcases hadj2 with h | h | h
    · simp [h, (hinv_iff .u2 .u1).mp h]
    · have hne : M .u1 ≠ .u2 := fun h1 ↦ by
        have := (hinv_iff .u2 .u1).mpr h1; rw [h] at this; cases this
      simp [h, hne, (hinv_iff .u2 .u3).mp h]
    · have hne1 : M .u1 ≠ .u2 := fun h1 ↦ by
        have := (hinv_iff .u2 .u1).mpr h1; rw [h] at this; cases this
      have hne3 : M .u3 ≠ .u2 := fun h3 ↦ by
        have := (hinv_iff .u2 .u3).mpr h3; rw [h] at this; cases this
      simp [h, hne1, hne3]
  have hv2_eq : M .v2 = if M .v1 == .v2 then .v1 else if M .v3 == .v2 then .v3 else .w2 := by
    have hadj2 := hadj .v2
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj2
    rcases hadj2 with h | h | h
    · simp [h, (hinv_iff .v2 .v1).mp h]
    · have hne : M .v1 ≠ .v2 := fun h1 ↦ by
        have := (hinv_iff .v2 .v1).mpr h1; rw [h] at this; cases this
      simp [h, hne, (hinv_iff .v2 .v3).mp h]
    · have hne1 : M .v1 ≠ .v2 := fun h1 ↦ by
        have := (hinv_iff .v2 .v1).mpr h1; rw [h] at this; cases this
      have hne3 : M .v3 ≠ .v2 := fun h3 ↦ by
        have := (hinv_iff .v2 .v3).mpr h3; rw [h] at this; cases this
      simp [h, hne1, hne3]
  have hu5_eq : M .u5 = if M .u0 == .u5 then .u0 else if M .u4 == .u5 then .u4 else .w5 := by
    have hadj5 := hadj .u5
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj5
    rcases hadj5 with h | h | h
    · simp [h, (hinv_iff .u5 .u0).mp h]
    · have hne : M .u0 ≠ .u5 := fun h0 ↦ by
        have := (hinv_iff .u5 .u0).mpr h0; rw [h] at this; cases this
      simp [h, hne, (hinv_iff .u5 .u4).mp h]
    · have hne0 : M .u0 ≠ .u5 := fun h0 ↦ by
        have := (hinv_iff .u5 .u0).mpr h0; rw [h] at this; cases this
      have hne4 : M .u4 ≠ .u5 := fun h4 ↦ by
        have := (hinv_iff .u5 .u4).mpr h4; rw [h] at this; cases this
      simp [h, hne0, hne4]
  have hv5_eq : M .v5 = if M .v0 == .v5 then .v0 else if M .v4 == .v5 then .v4 else .w5 := by
    have hadj5 := hadj .v5
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadj5
    rcases hadj5 with h | h | h
    · simp [h, (hinv_iff .v5 .v0).mp h]
    · have hne : M .v0 ≠ .v5 := fun h0 ↦ by
        have := (hinv_iff .v5 .v0).mpr h0; rw [h] at this; cases this
      simp [h, hne, (hinv_iff .v5 .v4).mp h]
    · have hne0 : M .v0 ≠ .v5 := fun h0 ↦ by
        have := (hinv_iff .v5 .v0).mpr h0; rw [h] at this; cases this
      have hne4 : M .v4 ≠ .v5 := fun h4 ↦ by
        have := (hinv_iff .v5 .v4).mpr h4; rw [h] at this; cases this
      simp [h, hne0, hne4]
  have hw2_eq : M .w2 = if M .u2 == .w2 then .u2 else if M .v2 == .w2 then .v2 else .w5 := by
    have hadjw2 := hadj .w2
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadjw2
    rcases hadjw2 with h | h | h
    · have hne : M .u2 ≠ .w2 := fun h2 ↦ by
        have := (hinv_iff .w2 .u2).mpr h2; rw [h] at this; cases this
      simp [h, hne, (hinv_iff .w2 .v2).mp h]
    · simp [h, (hinv_iff .w2 .u2).mp h]
    · have hne2 : M .u2 ≠ .w2 := fun h2 ↦ by
        have := (hinv_iff .w2 .u2).mpr h2; rw [h] at this; cases this
      have hnev : M .v2 ≠ .w2 := fun hv ↦ by
        have := (hinv_iff .w2 .v2).mpr hv; rw [h] at this; cases this
      simp [h, hne2, hnev]
  have hw5_eq : M .w5 = if M .u5 == .w5 then .u5 else if M .v5 == .w5 then .v5 else .w2 := by
    have hadjw5 := hadj .w5
    simp only [graphB_def, blockBNbrList, List.mem_cons, List.not_mem_nil, or_false] at hadjw5
    rcases hadjw5 with h | h | h
    · have hne : M .u5 ≠ .w5 := fun h5 ↦ by
        have := (hinv_iff .w5 .u5).mpr h5; rw [h] at this; cases this
      simp [h, hne, (hinv_iff .w5 .v5).mp h]
    · simp [h, (hinv_iff .w5 .u5).mp h]
    · have hne5 : M .u5 ≠ .w5 := fun h5 ↦ by
        have := (hinv_iff .w5 .u5).mpr h5; rw [h] at this; cases this
      have hnev : M .v5 ≠ .w5 := fun hv ↦ by
        have := (hinv_iff .w5 .v5).mpr hv; rw [h] at this; cases this
      simp [h, hne5, hnev]
  refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, fun x ↦ ?_⟩
  cases x
  · exact hu0_eq
  · exact hu1_eq
  · dsimp [candidateMatching]; rw [hu2_eq, hu1_eq, hu3_eq]
  · exact hu3_eq
  · exact hu4_eq
  · dsimp [candidateMatching]; rw [hu5_eq, hu0_eq, hu4_eq]
  · exact hw0_eq
  · exact hw1_eq
  · dsimp [candidateMatching]; rw [hw2_eq, hu2_eq, hv2_eq, hu1_eq, hu3_eq, hv1_eq, hv3_eq]
  · exact hc_eq
  · exact hd_eq
  · dsimp [candidateMatching]; rw [hw5_eq, hu5_eq, hv5_eq, hu0_eq, hu4_eq, hv0_eq, hv4_eq]
  · exact hv0_eq
  · exact hv1_eq
  · dsimp [candidateMatching]; rw [hv2_eq, hv1_eq, hv3_eq]
  · exact hv3_eq
  · exact hv4_eq
  · dsimp [candidateMatching]; rw [hv5_eq, hv0_eq, hv4_eq]

/-- Observation 1 (`obs:B`): No Hamiltonian cycle of `graphB` contains both `s(w0, w1)` and
`s(c, d)`. -/
theorem no_hamiltonianCycle_graphB_w0w1_cd {v : BlockBVertex} (p : graphB.Walk v v)
    (hp : p.IsHamiltonianCycle) (hw : s(BlockBVertex.w0, BlockBVertex.w1) ∈ p.edges)
    (hcd : s(BlockBVertex.c, BlockBVertex.d) ∈ p.edges) : False := by
  classical
  let nonNbr : BlockBVertex → BlockBVertex :=
    fun x ↦ (existsUnique_nonCycle_nbr hp x).choose
  have hspec (x : BlockBVertex) :
      graphB.Adj x (nonNbr x) ∧ s(x, nonNbr x) ∉ p.edges ∧
        ∀ y, graphB.Adj x y → s(x, y) ∉ p.edges → y = nonNbr x :=
    ⟨(existsUnique_nonCycle_nbr hp x).choose_spec.1.1,
     (existsUnique_nonCycle_nbr hp x).choose_spec.1.2,
     fun y hy1 hy2 ↦ (existsUnique_nonCycle_nbr hp x).choose_spec.2 y ⟨hy1, hy2⟩⟩
  have hadj (x : BlockBVertex) : graphB.Adj x (nonNbr x) := (hspec x).1
  have hnotMem (x : BlockBVertex) : s(x, nonNbr x) ∉ p.edges := (hspec x).2.1
  have hinv (x : BlockBVertex) : nonNbr (nonNbr x) = x := by
    symm
    refine (hspec (nonNbr x)).2.2 x (hadj x).symm ?_
    simpa [Sym2.eq_swap] using hnotMem x
  have hw0 : nonNbr .w0 ≠ .w1 := fun h ↦ hnotMem .w0 (h ▸ hw)
  have hc0 : nonNbr .c ≠ .d := fun h ↦ hnotMem .c (h ▸ hcd)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hM⟩ :=
    exists_candidateMatching nonNbr hadj hinv hw0 hc0
  have hvalid : isValidCandidate b0 b1 b2 b3 b4 b5 b6 b7 = true := by
    simp only [isValidCandidate, List.all_eq_true, beq_iff_eq]
    intro x _
    simp only [← hM]
    exact hinv x
  have hclosed := candidate_killed b0 b1 b2 b3 b4 b5 b6 b7 hvalid
  simp only [hasClosedSubset, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hclosed
  obtain ⟨L, hL_mem, hL_closed⟩ := hclosed
  obtain ⟨hLne, b, hb⟩ := closedSubsetLists_proper L hL_mem
  have hAne : L.toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil L hLne with ⟨a, ha⟩
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  have hAnsub : ∃ b : BlockBVertex, b ∉ L.toFinset :=
    ⟨b, fun h ↦ hb (List.mem_toFinset.mp h)⟩
  obtain ⟨x, hxA, y, hyA, hxy_edges⟩ :=
    exists_edge_leaving_of_isHamiltonianCycle hp L.toFinset hAne hAnsub
  have hxy_adj : graphB.Adj x y := p.adj_of_mem_edges hxy_edges
  have hxy_nbr : y ∈ blockBNbrList x := (graphB_def x y).mp hxy_adj
  rcases hL_closed x (List.mem_toFinset.mp hxA) y hxy_nbr with hy_eq | hy_in
  · rw [← hM] at hy_eq
    exact hnotMem x (hy_eq ▸ hxy_edges)
  · exact hyA (List.mem_toFinset.mpr hy_in)

end Papers.arxiv_2611_23018
