module

/- Source paper attribution (adapted work): Jorik Jooken, "An infinite family of bipartite
hypotraceable graphs", arXiv:2611.23018 (v1), https://arxiv.org/abs/2611.23018, Copyright (c) 2026
Jorik Jooken. Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; the
original author has not reviewed this adaptation (no endorsement implied). -/

public import Papers.arxiv_2611_23018.Basic
public import Papers.arxiv_2611_23018.BuildingBlockB

/-!
# The 20-Vertex Building Block D and Lemma 1

This module formalizes the $20$-vertex bipartite building block $D$ obtained from the $18$-vertex
Ellingham-Horton graph $B$ by subdividing the edge $w_0 w_1$ twice into $(w_0, a, b, w_1)$, together
with its bipartition, involutive symmetry, and all three parts of Lemma 1 (`lem:D`).

## Main declarations

* `Papers.arxiv_2611_23018.BlockDVertex`: The 20-vertex type of the building block $D$.
* `Papers.arxiv_2611_23018.blockDVertexEquivFin`, `Papers.arxiv_2611_23018.card_blockDVertex`:
  Equivalence with `Fin 20` and cardinality `20`.
* `Papers.arxiv_2611_23018.blockDNbrList`, `Papers.arxiv_2611_23018.graphDEdges`,
  `Papers.arxiv_2611_23018.graphD`: The 20-vertex 29-edge bipartite building block $D$ and its
  degree lemmas.
* `Papers.arxiv_2611_23018.blockDPartA`, `Papers.arxiv_2611_23018.blockDPartB`,
  `Papers.arxiv_2611_23018.isBipartiteWith_graphD`, `Papers.arxiv_2611_23018.isBipartite_graphD`:
  The balanced bipartition of `graphD`.
* `Papers.arxiv_2611_23018.blockDSymm`: Involutive graph automorphism of `graphD` swapping `a ↔ b`
  and extending `blockBSymm`.
* `Papers.arxiv_2611_23018.graphD_hasHamPathBetween_ab`,
  `Papers.arxiv_2611_23018.graphD_hasHamPathBetween_ad`,
  `Papers.arxiv_2611_23018.graphD_hasHamPathBetween_cb`,
  `Papers.arxiv_2611_23018.graphD_not_hasHamPathBetween_cd`:
  Hamiltonian path existence and nonexistence between terminals (Lemma 3(i)).
* `Papers.arxiv_2611_23018.graphD_not_hasDisjointTwoPathCover_ac_bd`,
  `Papers.arxiv_2611_23018.graphD_not_hasDisjointTwoPathCover_ad_bc`,
  `Papers.arxiv_2611_23018.graphD_disjointTwoPathCover_terminals`: Characterization of
  vertex-disjoint two-path covers on the four terminals (Lemma 3(ii)).
* `Papers.arxiv_2611_23018.graphD_induce_ne_hasHamPathBetween_bd`,
  `Papers.arxiv_2611_23018.graphD_induce_ne_hasHamPathBetween_ac`: Single-vertex deletion
  Hamiltonian paths in $D - z$ (Lemma 3(iii)).

## Source correspondence

Anchored to `main.tex` (`arXiv:2611.23018v1`, Section 2.1):

* Definition of $D$ and its bipartition $(\mathcal{A}, \mathcal{B})$: `BlockDVertex`, `graphD`,
  `blockDPartA`, `blockDPartB`, `isBipartiteWith_graphD`, `blockDSymm`.
* Lemma 3 (`lem:D`) part (i): `graphD_hasHamPathBetween_ab`, `graphD_hasHamPathBetween_ad`,
  `graphD_hasHamPathBetween_cb`, `graphD_not_hasHamPathBetween_cd`.
* Lemma 3 (`lem:D`) part (ii): `graphD_not_hasDisjointTwoPathCover_ac_bd`,
  `graphD_not_hasDisjointTwoPathCover_ad_bc`, `graphD_disjointTwoPathCover_terminals`.
* Lemma 3 (`lem:D`) part (iii) and Table 1 (`tab:deletedD`):
  `graphD_induce_ne_hasHamPathBetween_bd`, `graphD_induce_ne_hasHamPathBetween_ac`.
-/

@[expose] public section

namespace Papers.arxiv_2611_23018

open SimpleGraph Finset

section GraphDefinition

/-- The 20 vertices of the building block `D`, obtained from `BlockBVertex` by adding `a` and
`b`. -/
inductive BlockDVertex : Type
  | ofB (v : BlockBVertex)
  | a
  | b
  deriving DecidableEq, Repr

/-- Equivalence between `BlockDVertex` and `Fin 20`. -/
def blockDVertexEquivFin : BlockDVertex ≃ Fin 20 where
  toFun
    | .ofB v => ⟨(blockBVertexEquivFin v).1, by omega⟩
    | .a     => 18
    | .b     => 19
  invFun i :=
    if h : i.1 < 18 then .ofB (blockBVertexEquivFin.symm ⟨i.1, h⟩)
    else if i.1 = 18 then .a
    else .b
  left_inv x := by
    cases x with
    | ofB v => simp
    | a => rfl
    | b => rfl
  right_inv i := by
    fin_cases i <;> rfl

/-- Explicit `Fintype` instance on `BlockDVertex` backed by the 20-element vertex list. -/
instance : Fintype BlockDVertex where
  elems := ⟨([BlockDVertex.ofB .u0, .ofB .u1, .ofB .u2, .ofB .u3, .ofB .u4, .ofB .u5,
    .ofB .w0, .ofB .w1, .ofB .w2, .ofB .c, .ofB .d, .ofB .w5,
    .ofB .v0, .ofB .v1, .ofB .v2, .ofB .v3, .ofB .v4, .ofB .v5, .a, .b] : List BlockDVertex),
    by decide⟩
  complete x := by
    cases x with
    | ofB v => cases v <;> decide
    | a => decide
    | b => decide

/-- `BlockDVertex` has cardinality `20`. -/
theorem card_blockDVertex : Fintype.card BlockDVertex = 20 := rfl

/-- Explicit neighbor list for each vertex of `graphD`. -/
def blockDNbrList : BlockDVertex → List BlockDVertex
  | .a       => [.ofB .w0, .b]
  | .b       => [.a, .ofB .w1]
  | .ofB .w0 => [.ofB .u0, .ofB .v0, .a]
  | .ofB .w1 => [.ofB .v1, .ofB .u1, .b]
  | .ofB x   => (blockBNbrList x).map .ofB

/-- The 29 edges of the building block `D`. -/
def graphDEdges : Finset (Sym2 BlockDVertex) :=
  { s(.ofB .w1, .ofB .v1), s(.ofB .w1, .ofB .u1), s(.ofB .v2, .ofB .v1),
    s(.ofB .v2, .ofB .v3), s(.ofB .v2, .ofB .w2), s(.ofB .u0, .ofB .v1),
    s(.ofB .u0, .ofB .u5), s(.ofB .u0, .ofB .w0), s(.ofB .u2, .ofB .u1),
    s(.ofB .u2, .ofB .u3), s(.ofB .u2, .ofB .w2), s(.ofB .v0, .ofB .u1),
    s(.ofB .v0, .ofB .v5), s(.ofB .v0, .ofB .w0), s(.ofB .c, .ofB .v3),
    s(.ofB .c, .ofB .u3), s(.ofB .v4, .ofB .v3), s(.ofB .v4, .ofB .d),
    s(.ofB .v4, .ofB .v5), s(.ofB .u4, .ofB .u3), s(.ofB .u4, .ofB .d),
    s(.ofB .u4, .ofB .u5), s(.ofB .w5, .ofB .v5), s(.ofB .w5, .ofB .u5),
    s(.ofB .w5, .ofB .w2), s(.ofB .c, .ofB .d),
    s(.ofB .w0, .a), s(.a, .b), s(.b, .ofB .w1) }

/-- The 20-vertex bipartite building block `D` obtained from `graphB` by subdividing `s(w0, w1)`
twice into `(w0, a, b, w1)`. -/
def graphD : SimpleGraph BlockDVertex where
  Adj x y := y ∈ blockDNbrList x
  symm.symm x y := by revert x y; decide
  loopless.irrefl x := by revert x; decide

/-- Decidability of adjacency in `graphD`. -/
instance : DecidableRel graphD.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (y ∈ blockDNbrList x))

/-- Definitional characterization of adjacency in `graphD` via `blockDNbrList`. -/
theorem graphD_def (x y : BlockDVertex) : graphD.Adj x y ↔ y ∈ blockDNbrList x := Iff.rfl

/-- Characterization of adjacency in `graphD` via membership in `graphDEdges`. -/
theorem graphD_adj (x y : BlockDVertex) : graphD.Adj x y ↔ s(x, y) ∈ graphDEdges := by
  revert x y
  decide

/-- The edge finset of `graphD` equals `graphDEdges`. -/
@[simp]
theorem edgeFinset_graphD : graphD.edgeFinset = graphDEdges := by
  ext e
  induction e with | h x y =>
  simp [graphD_adj]

/-- `graphD` has `29` edges. -/
theorem card_edgeFinset_graphD : #graphD.edgeFinset = 29 := by
  rw [edgeFinset_graphD]
  decide

/-- Adjacency in `graphD` between images of `BlockBVertex` coincides with adjacency in `graphB`
except for the subdivided edge `s(w0, w1)`. -/
theorem graphD_adj_ofB (x y : BlockBVertex) :
    graphD.Adj (.ofB x) (.ofB y) ↔ graphB.Adj x y ∧ s(x, y) ≠ s(.w0, .w1) := by
  cases x <;> revert y <;> decide

/-- The vertex `a` has degree `2` in `graphD`. -/
theorem graphD_degree_a : graphD.degree .a = 2 := by decide

/-- The vertex `b` has degree `2` in `graphD`. -/
theorem graphD_degree_b : graphD.degree .b = 2 := by decide

/-- Every vertex `.ofB x` inherited from `B` has degree `3` in `graphD`. -/
theorem graphD_degree_ofB (x : BlockBVertex) : graphD.degree (.ofB x) = 3 := by
  cases x <;> decide

end GraphDefinition

section BipartitionAndSymmetry

/-- The first 10-vertex partite set of `graphD`. -/
def blockDPartA : Finset BlockDVertex :=
  {.a, .ofB .c, .ofB .u0, .ofB .u2, .ofB .u4, .ofB .v0, .ofB .v2, .ofB .v4, .ofB .w1, .ofB .w5}

/-- The second 10-vertex partite set of `graphD`. -/
def blockDPartB : Finset BlockDVertex :=
  {.b, .ofB .d, .ofB .u1, .ofB .u3, .ofB .u5, .ofB .v1, .ofB .v3, .ofB .v5, .ofB .w0, .ofB .w2}

/-- `blockDPartA` has `10` vertices. -/
theorem card_blockDPartA : #blockDPartA = 10 := by decide

/-- `blockDPartB` has `10` vertices. -/
theorem card_blockDPartB : #blockDPartB = 10 := by decide

/-- `blockDPartA` and `blockDPartB` cover all vertices of `BlockDVertex`. -/
theorem blockDPartA_union_blockDPartB : blockDPartA ∪ blockDPartB = Finset.univ := by decide

/-- `blockDPartA` and `blockDPartB` are disjoint. -/
theorem disjoint_blockDPartA_blockDPartB : Disjoint blockDPartA blockDPartB := by decide

/-- `blockDPartA` and `blockDPartB` form a bipartition of `graphD`. -/
theorem isBipartiteWith_graphD :
    graphD.IsBipartiteWith (blockDPartA : Set BlockDVertex) (blockDPartB : Set BlockDVertex) where
  disjoint := Finset.disjoint_coe.mpr disjoint_blockDPartA_blockDPartB
  mem_of_adj x y h := by
    revert x y h
    decide

/-- `graphD` is bipartite. -/
theorem isBipartite_graphD : graphD.IsBipartite :=
  isBipartiteWith_graphD.isBipartite

/-- Involutive graph automorphism of `graphD` swapping `a ↔ b` and acting as `blockBSymm` on
`.ofB x`. -/
def blockDSymm : graphD ≃g graphD where
  toFun
    | .ofB x => .ofB (blockBSymm x)
    | .a     => .b
    | .b     => .a
  invFun
    | .ofB x => .ofB (blockBSymm x)
    | .a     => .b
    | .b     => .a
  left_inv x := by
    cases x with
    | ofB v => simp
    | a => rfl
    | b => rfl
  right_inv x := by
    cases x with
    | ofB v => simp
    | a => rfl
    | b => rfl
  map_rel_iff' {x y} := by
    cases x with
    | ofB u => cases u <;> revert y <;> decide
    | a => revert y; decide
    | b => revert y; decide

@[simp]
lemma blockDSymm_ofB (x : BlockBVertex) : blockDSymm (.ofB x) = .ofB (blockBSymm x) := rfl

@[simp]
lemma blockDSymm_a : blockDSymm .a = .b := rfl

@[simp]
lemma blockDSymm_b : blockDSymm .b = .a := rfl

@[simp]
lemma blockDSymm_symm : blockDSymm.symm = blockDSymm := rfl

/-- `blockDSymm` is an involution on `BlockDVertex`. -/
theorem blockDSymm_involutive : Function.Involutive blockDSymm := by
  intro x
  cases x with
  | ofB v => simp
  | a => rfl
  | b => rfl

@[simp]
lemma blockDSymm_apply_apply (x : BlockDVertex) : blockDSymm (blockDSymm x) = x :=
  blockDSymm_involutive x

@[simp]
lemma blockDSymm_mem_blockDPartB_iff (x : BlockDVertex) :
    blockDSymm x ∈ blockDPartB ↔ x ∈ blockDPartA := by
  cases x with
  | ofB v => cases v <;> decide
  | a => decide
  | b => decide

@[simp]
lemma blockDSymm_mem_blockDPartA_iff (x : BlockDVertex) :
    blockDSymm x ∈ blockDPartA ↔ x ∈ blockDPartB := by
  cases x with
  | ofB v => cases v <;> decide
  | a => decide
  | b => decide

end BipartitionAndSymmetry

section WalkListHelpers

private def mkWalkOfList {V : Type*} (G : SimpleGraph V) (u v : V) :
    ∀ l : List V, (u :: l).IsChain G.Adj →
      (u :: l).getLast (List.cons_ne_nil u l) = v → G.Walk u v
  | [], _, hend => hend ▸ .nil
  | w :: t, hc, hend =>
    let hpair := List.isChain_cons_cons.mp hc
    .cons hpair.1 (mkWalkOfList G w v t hpair.2 hend)

private lemma support_mkWalkOfList {V : Type*} (G : SimpleGraph V) (u v : V) :
    ∀ (l : List V) (hc : (u :: l).IsChain G.Adj)
      (hend : (u :: l).getLast (List.cons_ne_nil u l) = v),
      (mkWalkOfList G u v l hc hend).support = u :: l
  | [], _, hend => by subst hend; rfl
  | w :: t, hc, hend => by
    simp only [mkWalkOfList, Walk.support_cons, List.cons.injEq, true_and]
    exact support_mkWalkOfList G w v t _ hend

private lemma hasHamPathBetween_of_list (u v : BlockDVertex) (l : List BlockDVertex)
    (hc : (u :: l).IsChain graphD.Adj)
    (hend : (u :: l).getLast (List.cons_ne_nil u l) = v)
    (hnodup : (u :: l).Nodup) (hmem : ∀ x : BlockDVertex, x ∈ u :: l) :
    HasHamPathBetween graphD u v := by
  refine ⟨mkWalkOfList graphD u v l hc hend, ?_, ?_⟩
  · rw [Walk.isPath_def, support_mkWalkOfList]
    exact hnodup
  · intro x
    rw [support_mkWalkOfList]
    exact hmem x

private lemma induce_hasHamPathBetween_of_list {z : BlockDVertex}
    (hzb : BlockDVertex.b ≠ z) (hzd : BlockDVertex.ofB .d ≠ z) (l : List BlockDVertex)
    (hc : (BlockDVertex.b :: l).IsChain graphD.Adj)
    (hend : (BlockDVertex.b :: l).getLast (List.cons_ne_nil BlockDVertex.b l) = .ofB .d)
    (hnodup : (BlockDVertex.b :: l).Nodup) (hz : z ∉ BlockDVertex.b :: l)
    (hcov : ∀ x : BlockDVertex, x ≠ z → x ∈ BlockDVertex.b :: l) :
    HasHamPathBetween (graphD.induce {v : BlockDVertex | v ≠ z})
      ⟨.b, hzb⟩ ⟨.ofB .d, hzd⟩ := by
  have hp : (mkWalkOfList graphD .b (.ofB .d) l hc hend).IsPath := by
    rw [Walk.isPath_def, support_mkWalkOfList]
    exact hnodup
  have hs : ∀ x ∈ (mkWalkOfList graphD .b (.ofB .d) l hc hend).support, x ≠ z := by
    intro x hx hxz
    rw [support_mkWalkOfList, hxz] at hx
    exact hz hx
  have hcov' : ∀ x : BlockDVertex, x ≠ z →
      x ∈ (mkWalkOfList graphD .b (.ofB .d) l hc hend).support := by
    intro x hx
    rw [support_mkWalkOfList]
    exact hcov x hx
  exact HasHamPathBetween.induce_of_walk hp hs hcov'

end WalkListHelpers

section LemmaDPartI

/-- Lemma 3(i): `graphD` contains a Hamiltonian `ab`-path. -/
theorem graphD_hasHamPathBetween_ab : HasHamPathBetween graphD .a .b :=
  hasHamPathBetween_of_list .a .b
    [.ofB .w0, .ofB .u0, .ofB .v1, .ofB .v2, .ofB .v3, .ofB .c, .ofB .u3, .ofB .u2, .ofB .w2,
     .ofB .w5, .ofB .u5, .ofB .u4, .ofB .d, .ofB .v4, .ofB .v5, .ofB .v0, .ofB .u1, .ofB .w1, .b]
    (by decide) rfl (by decide) (by decide)

/-- Lemma 3(i): `graphD` contains a Hamiltonian `ad`-path. -/
theorem graphD_hasHamPathBetween_ad : HasHamPathBetween graphD .a (.ofB .d) :=
  hasHamPathBetween_of_list .a (.ofB .d)
    [.b, .ofB .w1, .ofB .v1, .ofB .v2, .ofB .v3, .ofB .c, .ofB .u3, .ofB .u4, .ofB .u5, .ofB .u0,
     .ofB .w0, .ofB .v0, .ofB .u1, .ofB .u2, .ofB .w2, .ofB .w5, .ofB .v5, .ofB .v4, .ofB .d]
    (by decide) rfl (by decide) (by decide)

/-- Lemma 3(i): `graphD` contains a Hamiltonian `cb`-path. -/
theorem graphD_hasHamPathBetween_cb : HasHamPathBetween graphD (.ofB .c) .b :=
  hasHamPathBetween_of_list (.ofB .c) .b
    [.ofB .v3, .ofB .v2, .ofB .v1, .ofB .w1, .ofB .u1, .ofB .v0, .ofB .v5, .ofB .v4, .ofB .d,
     .ofB .u4, .ofB .u3, .ofB .u2, .ofB .w2, .ofB .w5, .ofB .u5, .ofB .u0, .ofB .w0, .a, .b]
    (by decide) rfl (by decide) (by decide)

private lemma graphD_adj_ofB_a_iff (u : BlockBVertex) :
    graphD.Adj (.ofB u) .a ↔ u = .w0 := by
  cases u <;> decide

private lemma graphD_adj_ofB_b_iff (u : BlockBVertex) :
    graphD.Adj (.ofB u) .b ↔ u = .w1 := by
  cases u <;> decide

private lemma adj_w0_w1_graphB : graphB.Adj .w0 .w1 := by decide

private lemma adj_w1_w0_graphB : graphB.Adj .w1 .w0 := by decide

private lemma contra_ofB_a_ofB {u w v : BlockBVertex}
    (hadj₁ : graphD.Adj (.ofB u) .a) (hadj₂ : graphD.Adj .a (.ofB w))
    {q₂ : graphD.Walk (.ofB w) (.ofB v)}
    (hp : (Walk.cons hadj₁ (Walk.cons hadj₂ q₂)).IsPath) : False := by
  have hEq : BlockDVertex.ofB u = .ofB w := by
    rw [(graphD_adj_ofB_a_iff u).mp hadj₁, (graphD_adj_ofB_a_iff w).mp hadj₂.symm]
  exact (List.nodup_cons.mp hp.support_nodup).1 (by simp [hEq, q₂.start_mem_support])

private lemma contra_ofB_b_ofB {u w v : BlockBVertex}
    (hadj₁ : graphD.Adj (.ofB u) .b) (hadj₂ : graphD.Adj .b (.ofB w))
    {q₂ : graphD.Walk (.ofB w) (.ofB v)}
    (hp : (Walk.cons hadj₁ (Walk.cons hadj₂ q₂)).IsPath) : False := by
  have hEq : BlockDVertex.ofB u = .ofB w := by
    rw [(graphD_adj_ofB_b_iff u).mp hadj₁, (graphD_adj_ofB_b_iff w).mp hadj₂.symm]
  exact (List.nodup_cons.mp hp.support_nodup).1 (by simp [hEq, q₂.start_mem_support])

private lemma contra_mid_repeat {w₀ x y z : BlockDVertex} {q : graphD.Walk x z}
    (hadj₁ : graphD.Adj x y) (hadj₂ : graphD.Adj y x) (hadj₀ : graphD.Adj w₀ x)
    (hp : (Walk.cons hadj₀ (Walk.cons hadj₁ (Walk.cons hadj₂ q))).IsPath) : False := by
  have hnodup : (x :: y :: q.support).Nodup := (List.nodup_cons.mp hp.support_nodup).2
  exact (List.nodup_cons.mp hnodup).1 (by simp [q.start_mem_support])

private def contractAB :
    ∀ {u v : BlockBVertex} (p : graphD.Walk (.ofB u) (.ofB v)), p.IsPath → graphB.Walk u v
  | _, _, .nil, _ => .nil
  | u, _, .cons (v := .ofB w) hadj q, hp =>
    .cons ((graphD_adj_ofB u w).mp hadj).1 (contractAB q hp.of_cons)
  | u, _, .cons (v := .a) hadj₁ (.cons (v := z) hadj₂ q₂), hp =>
    match z, hadj₂, q₂, hp with
    | .ofB _, hadj₂, _, hp => False.elim (contra_ofB_a_ofB hadj₁ hadj₂ hp)
    | .a, hadj₂, _, _ => False.elim (graphD.ne_of_adj hadj₂ rfl)
    | .b, hadj₂, .cons (v := w) hadj₃ q₃, hp =>
      match w, hadj₃, q₃, hp with
      | .ofB w', hadj₃, q₃, hp =>
        have hu : u = .w0 := (graphD_adj_ofB_a_iff u).mp hadj₁
        have hw' : w' = .w1 := (graphD_adj_ofB_b_iff w').mp hadj₃.symm
        .cons (hu ▸ hw' ▸ adj_w0_w1_graphB) (contractAB q₃ hp.of_cons.of_cons.of_cons)
      | .a, hadj₃, _, hp => False.elim (contra_mid_repeat hadj₂ hadj₃ hadj₁ hp)
      | .b, hadj₃, _, _ => False.elim (graphD.ne_of_adj hadj₃ rfl)
  | u, _, .cons (v := .b) hadj₁ (.cons (v := z) hadj₂ q₂), hp =>
    match z, hadj₂, q₂, hp with
    | .ofB _, hadj₂, _, hp => False.elim (contra_ofB_b_ofB hadj₁ hadj₂ hp)
    | .b, hadj₂, _, _ => False.elim (graphD.ne_of_adj hadj₂ rfl)
    | .a, hadj₂, .cons (v := w) hadj₃ q₃, hp =>
      match w, hadj₃, q₃, hp with
      | .ofB w', hadj₃, q₃, hp =>
        have hu : u = .w1 := (graphD_adj_ofB_b_iff u).mp hadj₁
        have hw' : w' = .w0 := (graphD_adj_ofB_a_iff w').mp hadj₃.symm
        .cons (hu ▸ hw' ▸ adj_w1_w0_graphB) (contractAB q₃ hp.of_cons.of_cons.of_cons)
      | .b, hadj₃, _, hp => False.elim (contra_mid_repeat hadj₂ hadj₃ hadj₁ hp)
      | .a, hadj₃, _, _ => False.elim (graphD.ne_of_adj hadj₃ rfl)

private lemma mem_support_contractAB :
    ∀ {u v : BlockBVertex} (p : graphD.Walk (.ofB u) (.ofB v)) (hp : p.IsPath)
      (x : BlockBVertex), x ∈ (contractAB p hp).support ↔ .ofB x ∈ p.support
  | _, _, .nil, _, x => by simp [contractAB]
  | _, _, .cons (v := .ofB _) _ q, hp, x => by
    simp [contractAB, mem_support_contractAB q hp.of_cons x]
  | _, _, .cons (v := .a) hadj₁ (.cons (v := z) hadj₂ q₂), hp, x => by
    match z, hadj₂, q₂, hp with
    | .ofB _, hadj₂, _, hp => exact False.elim (contra_ofB_a_ofB hadj₁ hadj₂ hp)
    | .a, hadj₂, _, _ => exact False.elim (graphD.ne_of_adj hadj₂ rfl)
    | .b, hadj₂, .cons (v := w) hadj₃ q₃, hp =>
      match w, hadj₃, q₃, hp with
      | .ofB _, hadj₃, q₃, hp =>
        simp [contractAB, mem_support_contractAB q₃ hp.of_cons.of_cons.of_cons x]
      | .a, hadj₃, _, hp => exact False.elim (contra_mid_repeat hadj₂ hadj₃ hadj₁ hp)
      | .b, hadj₃, _, _ => exact False.elim (graphD.ne_of_adj hadj₃ rfl)
  | _, _, .cons (v := .b) hadj₁ (.cons (v := z) hadj₂ q₂), hp, x => by
    match z, hadj₂, q₂, hp with
    | .ofB _, hadj₂, _, hp => exact False.elim (contra_ofB_b_ofB hadj₁ hadj₂ hp)
    | .b, hadj₂, _, _ => exact False.elim (graphD.ne_of_adj hadj₂ rfl)
    | .a, hadj₂, .cons (v := w) hadj₃ q₃, hp =>
      match w, hadj₃, q₃, hp with
      | .ofB _, hadj₃, q₃, hp =>
        simp [contractAB, mem_support_contractAB q₃ hp.of_cons.of_cons.of_cons x]
      | .b, hadj₃, _, hp => exact False.elim (contra_mid_repeat hadj₂ hadj₃ hadj₁ hp)
      | .a, hadj₃, _, _ => exact False.elim (graphD.ne_of_adj hadj₃ rfl)

private lemma contractAB_isPath :
    ∀ {u v : BlockBVertex} (p : graphD.Walk (.ofB u) (.ofB v)) (hp : p.IsPath),
      (contractAB p hp).IsPath
  | _, _, .nil, _ => by simp [contractAB]
  | u, _, .cons (v := .ofB _) _ q, hp => by
    have hq := contractAB_isPath q hp.of_cons
    rw [Walk.isPath_def] at hq ⊢
    simp only [contractAB, Walk.support_cons, List.nodup_cons]
    refine ⟨?_, hq⟩
    rw [mem_support_contractAB q hp.of_cons u]
    exact (List.nodup_cons.mp hp.support_nodup).1
  | u, _, .cons (v := .a) hadj₁ (.cons (v := z) hadj₂ q₂), hp => by
    match z, hadj₂, q₂, hp with
    | .ofB _, hadj₂, _, hp => exact False.elim (contra_ofB_a_ofB hadj₁ hadj₂ hp)
    | .a, hadj₂, _, _ => exact False.elim (graphD.ne_of_adj hadj₂ rfl)
    | .b, hadj₂, .cons (v := w) hadj₃ q₃, hp =>
      match w, hadj₃, q₃, hp with
      | .ofB _, hadj₃, q₃, hp =>
        have hq := contractAB_isPath q₃ hp.of_cons.of_cons.of_cons
        rw [Walk.isPath_def] at hq ⊢
        simp only [contractAB, Walk.support_cons, List.nodup_cons]
        refine ⟨?_, hq⟩
        rw [mem_support_contractAB q₃ hp.of_cons.of_cons.of_cons u]
        exact fun hmem ↦ (List.nodup_cons.mp hp.support_nodup).1 (by simp [hmem])
      | .a, hadj₃, _, hp => exact False.elim (contra_mid_repeat hadj₂ hadj₃ hadj₁ hp)
      | .b, hadj₃, _, _ => exact False.elim (graphD.ne_of_adj hadj₃ rfl)
  | u, _, .cons (v := .b) hadj₁ (.cons (v := z) hadj₂ q₂), hp => by
    match z, hadj₂, q₂, hp with
    | .ofB _, hadj₂, _, hp => exact False.elim (contra_ofB_b_ofB hadj₁ hadj₂ hp)
    | .b, hadj₂, _, _ => exact False.elim (graphD.ne_of_adj hadj₂ rfl)
    | .a, hadj₂, .cons (v := w) hadj₃ q₃, hp =>
      match w, hadj₃, q₃, hp with
      | .ofB _, hadj₃, q₃, hp =>
        have hq := contractAB_isPath q₃ hp.of_cons.of_cons.of_cons
        rw [Walk.isPath_def] at hq ⊢
        simp only [contractAB, Walk.support_cons, List.nodup_cons]
        refine ⟨?_, hq⟩
        rw [mem_support_contractAB q₃ hp.of_cons.of_cons.of_cons u]
        exact fun hmem ↦ (List.nodup_cons.mp hp.support_nodup).1 (by simp [hmem])
      | .b, hadj₃, _, hp => exact False.elim (contra_mid_repeat hadj₂ hadj₃ hadj₁ hp)
      | .a, hadj₃, _, _ => exact False.elim (graphD.ne_of_adj hadj₃ rfl)

private lemma w0w1_mem_edges_contractAB :
    ∀ {u v : BlockBVertex} (p : graphD.Walk (.ofB u) (.ofB v)) (hp : p.IsPath),
      .a ∈ p.support → s(BlockBVertex.w0, BlockBVertex.w1) ∈ (contractAB p hp).edges
  | _, _, .nil, _, ha => by simp at ha
  | _, _, .cons (v := .ofB _) _ q, hp, ha => by
    simp only [Walk.support_cons, List.mem_cons] at ha
    rcases ha with h | ha
    · cases h
    · simp [contractAB, w0w1_mem_edges_contractAB q hp.of_cons ha]
  | u, _, .cons (v := .a) hadj₁ (.cons (v := z) hadj₂ q₂), hp, _ => by
    match z, hadj₂, q₂, hp with
    | .ofB _, hadj₂, _, hp => exact False.elim (contra_ofB_a_ofB hadj₁ hadj₂ hp)
    | .a, hadj₂, _, _ => exact False.elim (graphD.ne_of_adj hadj₂ rfl)
    | .b, hadj₂, .cons (v := w) hadj₃ q₃, hp =>
      match w, hadj₃, q₃, hp with
      | .ofB w', hadj₃, q₃, hp =>
        have hu : u = .w0 := (graphD_adj_ofB_a_iff u).mp hadj₁
        have hw' : w' = .w1 := (graphD_adj_ofB_b_iff w').mp hadj₃.symm
        subst hu hw'
        simp [contractAB]
      | .a, hadj₃, _, hp => exact False.elim (contra_mid_repeat hadj₂ hadj₃ hadj₁ hp)
      | .b, hadj₃, _, _ => exact False.elim (graphD.ne_of_adj hadj₃ rfl)
  | u, _, .cons (v := .b) hadj₁ (.cons (v := z) hadj₂ q₂), hp, _ => by
    match z, hadj₂, q₂, hp with
    | .ofB _, hadj₂, _, hp => exact False.elim (contra_ofB_b_ofB hadj₁ hadj₂ hp)
    | .b, hadj₂, _, _ => exact False.elim (graphD.ne_of_adj hadj₂ rfl)
    | .a, hadj₂, .cons (v := w) hadj₃ q₃, hp =>
      match w, hadj₃, q₃, hp with
      | .ofB w', hadj₃, q₃, hp =>
        have hu : u = .w1 := (graphD_adj_ofB_b_iff u).mp hadj₁
        have hw' : w' = .w0 := (graphD_adj_ofB_a_iff w').mp hadj₃.symm
        subst hu hw'
        simp [contractAB, Sym2.eq_swap]
      | .b, hadj₃, _, hp => exact False.elim (contra_mid_repeat hadj₂ hadj₃ hadj₁ hp)
      | .a, hadj₃, _, _ => exact False.elim (graphD.ne_of_adj hadj₃ rfl)

private lemma not_mem_edges_of_isPath_cd {q : graphB.Walk .c .d} (hq : q.IsPath)
    (hw0 : BlockBVertex.w0 ∈ q.support) : s(BlockBVertex.d, BlockBVertex.c) ∉ q.edges := by
  intro hcd
  cases q with
  | @cons _ w _ hadj1 q1 =>
    simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hcd
    rcases hcd with (⟨h1, _⟩ | ⟨h1, _⟩) | hcd1
    · cases h1
    · have hw : w = .d := h1.symm
      subst hw
      have hq1 : q1.IsPath := hq.of_cons
      cases q1 with
      | nil =>
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw0
        rcases hw0 with h | h <;> cases h
      | cons hadj2 q2 =>
        have hnodup := hq1.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 q2.end_mem_support
    · have hc1 : BlockBVertex.c ∈ q1.support :=
        Walk.fst_mem_support_of_mem_edges _ (by rwa [Sym2.eq_swap])
      exact (List.nodup_cons.mp hq.support_nodup).1 hc1

/-- Lemma 3(i): `graphD` contains no Hamiltonian `cd`-path. -/
theorem graphD_not_hasHamPathBetween_cd : ¬ HasHamPathBetween graphD (.ofB .c) (.ofB .d) := by
  rintro ⟨p, hp, hmem⟩
  let q : graphB.Walk .c .d := contractAB p hp
  have hq : q.IsPath := contractAB_isPath p hp
  have hmemq : ∀ x : BlockBVertex, x ∈ q.support := fun x ↦
    (mem_support_contractAB p hp x).mpr (hmem (.ofB x))
  have hw0w1 : s(BlockBVertex.w0, BlockBVertex.w1) ∈ q.edges :=
    w0w1_mem_edges_contractAB p hp (hmem .a)
  have hadjdc : graphB.Adj .d .c := by decide
  have hnotmem : s(BlockBVertex.d, BlockBVertex.c) ∉ q.edges :=
    not_mem_edges_of_isPath_cd hq (hmemq .w0)
  let cyc : graphB.Walk .d .d := Walk.cons hadjdc q
  have hcyc_isCycle : cyc.IsCycle :=
    (Walk.cons_isCycle_iff q hadjdc).mpr ⟨hq, hnotmem⟩
  have hcyc : cyc.IsHamiltonianCycle :=
    ⟨hcyc_isCycle, by simpa [cyc] using hq.isHamiltonian_of_mem hmemq⟩
  exact no_hamiltonianCycle_graphB_w0w1_cd cyc hcyc
    (by simp [cyc, hw0w1]) (by simp [cyc, Sym2.eq_swap])

end LemmaDPartI

section LemmaDPartII

/-- Lemma 3(ii): `graphD` has no vertex-disjoint `(a,c)`-path and `(b,d)`-path covering all
vertices. -/
theorem graphD_not_hasDisjointTwoPathCover_ac_bd :
    ¬ HasDisjointTwoPathCover graphD .a (.ofB .c) .b (.ofB .d) := by
  intro h
  have hadj : graphD.Adj .a .b := by decide
  exact graphD_not_hasHamPathBetween_cd
    (HasHamPathBetween.of_hasDisjointTwoPathCover_adj h.symm_left hadj)

/-- Lemma 3(ii): `graphD` has no vertex-disjoint `(a,d)`-path and `(b,c)`-path covering all
vertices. -/
theorem graphD_not_hasDisjointTwoPathCover_ad_bc :
    ¬ HasDisjointTwoPathCover graphD .a (.ofB .d) .b (.ofB .c) := by
  intro h
  have hadj : graphD.Adj .a .b := by decide
  exact graphD_not_hasHamPathBetween_cd
    (HasHamPathBetween.of_hasDisjointTwoPathCover_adj h.symm_left hadj).symm


private lemma not_hasDisjointTwoPathCover_pair_ac_bd {u₁ u₂ v₁ v₂ : BlockDVertex}
    (hu : ({u₁, u₂} : Finset BlockDVertex) = {.a, .ofB .c})
    (hv : ({v₁, v₂} : Finset BlockDVertex) = {.b, .ofB .d}) :
    ¬ HasDisjointTwoPathCover graphD u₁ u₂ v₁ v₂ := by
  intro h
  have hu1 : u₁ ∈ ({.a, .ofB .c} : Finset BlockDVertex) := by rw [← hu]; simp
  have hu2 : u₂ ∈ ({.a, .ofB .c} : Finset BlockDVertex) := by rw [← hu]; simp
  have hv1 : v₁ ∈ ({.b, .ofB .d} : Finset BlockDVertex) := by rw [← hv]; simp
  have hv2 : v₂ ∈ ({.b, .ofB .d} : Finset BlockDVertex) := by rw [← hv]; simp
  have hune : u₁ ≠ u₂ := by
    intro heq
    have hcard : ({u₁, u₂} : Finset BlockDVertex).card = 2 := by rw [hu]; decide
    simp [heq] at hcard
  have hvne : v₁ ≠ v₂ := by
    intro heq
    have hcard : ({v₁, v₂} : Finset BlockDVertex).card = 2 := by rw [hv]; decide
    simp [heq] at hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2 hv1 hv2
  rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
  · exact hune rfl
  · rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
    · exact hvne rfl
    · exact graphD_not_hasDisjointTwoPathCover_ac_bd h
    · exact graphD_not_hasDisjointTwoPathCover_ac_bd h.symm_right
    · exact hvne rfl
  · rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
    · exact hvne rfl
    · exact graphD_not_hasDisjointTwoPathCover_ac_bd h.symm_left
    · exact graphD_not_hasDisjointTwoPathCover_ac_bd h.symm_left.symm_right
    · exact hvne rfl
  · exact hune rfl

private lemma not_hasDisjointTwoPathCover_pair_ad_bc {u₁ u₂ v₁ v₂ : BlockDVertex}
    (hu : ({u₁, u₂} : Finset BlockDVertex) = {.a, .ofB .d})
    (hv : ({v₁, v₂} : Finset BlockDVertex) = {.b, .ofB .c}) :
    ¬ HasDisjointTwoPathCover graphD u₁ u₂ v₁ v₂ := by
  intro h
  have hu1 : u₁ ∈ ({.a, .ofB .d} : Finset BlockDVertex) := by rw [← hu]; simp
  have hu2 : u₂ ∈ ({.a, .ofB .d} : Finset BlockDVertex) := by rw [← hu]; simp
  have hv1 : v₁ ∈ ({.b, .ofB .c} : Finset BlockDVertex) := by rw [← hv]; simp
  have hv2 : v₂ ∈ ({.b, .ofB .c} : Finset BlockDVertex) := by rw [← hv]; simp
  have hune : u₁ ≠ u₂ := by
    intro heq
    have hcard : ({u₁, u₂} : Finset BlockDVertex).card = 2 := by rw [hu]; decide
    simp [heq] at hcard
  have hvne : v₁ ≠ v₂ := by
    intro heq
    have hcard : ({v₁, v₂} : Finset BlockDVertex).card = 2 := by rw [hv]; decide
    simp [heq] at hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2 hv1 hv2
  rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
  · exact hune rfl
  · rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
    · exact hvne rfl
    · exact graphD_not_hasDisjointTwoPathCover_ad_bc h
    · exact graphD_not_hasDisjointTwoPathCover_ad_bc h.symm_right
    · exact hvne rfl
  · rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
    · exact hvne rfl
    · exact graphD_not_hasDisjointTwoPathCover_ad_bc h.symm_left
    · exact graphD_not_hasDisjointTwoPathCover_ad_bc h.symm_left.symm_right
    · exact hvne rfl
  · exact hune rfl

private lemma disjointTwoPathCover_terminals_aux {u₁ u₂ v₁ v₂ : BlockDVertex}
    (hset : ({u₁, u₂, v₁, v₂} : Finset BlockDVertex) = {.a, .b, .ofB .c, .ofB .d})
    (ha : BlockDVertex.a ∈ ({u₁, u₂} : Finset BlockDVertex))
    (hcov : HasDisjointTwoPathCover graphD u₁ u₂ v₁ v₂) :
    ({u₁, u₂} : Finset BlockDVertex) = {.a, .b} ∧
      ({v₁, v₂} : Finset BlockDVertex) = {.ofB .c, .ofB .d} := by
  have hcard : ({u₁, u₂, v₁, v₂} : Finset BlockDVertex).card = 4 := by
    rw [hset]; decide
  have hunion : ({u₁, u₂, v₁, v₂} : Finset BlockDVertex) =
      ({u₁, u₂} : Finset BlockDVertex) ∪ {v₁, v₂} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  have hdisj : Disjoint ({u₁, u₂} : Finset BlockDVertex) {v₁, v₂} := by
    by_contra hnot
    rw [Finset.not_disjoint_iff] at hnot
    obtain ⟨w, hwu, hwv⟩ := hnot
    have hcard_le : ({u₁, u₂, v₁, v₂} : Finset BlockDVertex).card ≤ 3 := by
      rw [hunion]
      have h1 : (({u₁, u₂} : Finset BlockDVertex) ∩ {v₁, v₂}).card ≥ 1 :=
        Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwu, hwv⟩⟩
      have h2 := Finset.card_union_add_card_inter ({u₁, u₂} : Finset BlockDVertex) {v₁, v₂}
      have h3 : ({u₁, u₂} : Finset BlockDVertex).card ≤ 2 := Finset.card_le_two
      have h4 : ({v₁, v₂} : Finset BlockDVertex).card ≤ 2 := Finset.card_le_two
      omega
    omega
  have hcardu : ({u₁, u₂} : Finset BlockDVertex).card = 2 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj] at hcard
    have h1 : ({u₁, u₂} : Finset BlockDVertex).card ≤ 2 := Finset.card_le_two
    have h2 : ({v₁, v₂} : Finset BlockDVertex).card ≤ 2 := Finset.card_le_two
    omega
  have hcardv : ({v₁, v₂} : Finset BlockDVertex).card = 2 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcardu] at hcard
    omega
  have hsubu : ({u₁, u₂} : Finset BlockDVertex) ⊆ {.a, .b, .ofB .c, .ofB .d} := by
    rw [← hset, hunion]
    exact Finset.subset_union_left
  have hsubv : ({v₁, v₂} : Finset BlockDVertex) ⊆ {.a, .b, .ofB .c, .ofB .d} := by
    rw [← hset, hunion]
    exact Finset.subset_union_right
  have hmem_pair {S : Finset BlockDVertex} (hS : S.card = 2) (hx : BlockDVertex.a ∈ S)
      (hsub : S ⊆ {.a, .b, .ofB .c, .ofB .d}) :
      BlockDVertex.b ∈ S ∨ BlockDVertex.ofB .c ∈ S ∨ BlockDVertex.ofB .d ∈ S := by
    by_contra hnot
    push Not at hnot
    have hsub1 : S ⊆ {.a} := by
      intro y hy
      have hy4 := hsub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy4
      rcases hy4 with rfl | rfl | rfl | rfl
      · simp
      · exact absurd hy hnot.1
      · exact absurd hy hnot.2.1
      · exact absurd hy hnot.2.2
    have := Finset.card_le_card hsub1
    simp [hS] at this
  have hrest_pair {S : Finset BlockDVertex} {x y : BlockDVertex}
      (hS : S.card = 2) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
      S = {x, y} := by
    have hsub : {x, y} ⊆ S := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, hS])).symm
  have other_pair {S T : Finset BlockDVertex} {x₁ x₂ y₁ y₂ : BlockDVertex}
      (hT : T.card = 2) (hdisjST : Disjoint S T) (hS : S = {x₁, x₂})
      (hsubT : T ⊆ {x₁, x₂, y₁, y₂}) (hy12 : y₁ ≠ y₂) :
      T = {y₁, y₂} := by
    have hsub : T ⊆ {y₁, y₂} := by
      intro t ht
      have ht4 := hsubT ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht4 ⊢
      rcases ht4 with rfl | rfl | rfl | rfl
      · exact absurd (by rw [hS]; simp) (Finset.disjoint_right.mp hdisjST ht)
      · exact absurd (by rw [hS]; simp) (Finset.disjoint_right.mp hdisjST ht)
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hT, Finset.card_pair hy12])).symm ▸ rfl
  rcases hmem_pair hcardu ha hsubu with hb | hc | hd
  · have hu_eq : ({u₁, u₂} : Finset BlockDVertex) = {.a, .b} :=
      hrest_pair hcardu ha hb (by decide)
    have hv_eq : ({v₁, v₂} : Finset BlockDVertex) = {.ofB .c, .ofB .d} := by
      have hsubT : ({v₁, v₂} : Finset BlockDVertex) ⊆ {.a, .b, .ofB .c, .ofB .d} := hsubv
      exact other_pair hcardv hdisj hu_eq hsubT (by decide)
    exact ⟨hu_eq, hv_eq⟩
  · have hu_eq : ({u₁, u₂} : Finset BlockDVertex) = {.a, .ofB .c} :=
      hrest_pair hcardu ha hc (by decide)
    have hv_eq : ({v₁, v₂} : Finset BlockDVertex) = {.b, .ofB .d} := by
      have hsubT : ({v₁, v₂} : Finset BlockDVertex) ⊆ {.a, .ofB .c, .b, .ofB .d} := by
        intro t ht
        have := hsubv ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl <;> simp
      exact other_pair hcardv hdisj hu_eq hsubT (by decide)
    exact False.elim (not_hasDisjointTwoPathCover_pair_ac_bd hu_eq hv_eq hcov)
  · have hu_eq : ({u₁, u₂} : Finset BlockDVertex) = {.a, .ofB .d} :=
      hrest_pair hcardu ha hd (by decide)
    have hv_eq : ({v₁, v₂} : Finset BlockDVertex) = {.b, .ofB .c} := by
      have hsubT : ({v₁, v₂} : Finset BlockDVertex) ⊆ {.a, .ofB .d, .b, .ofB .c} := by
        intro t ht
        have := hsubv ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl <;> simp
      exact other_pair hcardv hdisj hu_eq hsubT (by decide)
    exact False.elim (not_hasDisjointTwoPathCover_pair_ad_bc hu_eq hv_eq hcov)

/-- Lemma 3(ii): In any vertex-disjoint two-path cover of `graphD` whose four endpoints are
`a, b, c, d`, one path is an `ab`-path and the other is a `cd`-path. -/
theorem graphD_disjointTwoPathCover_terminals {u₁ u₂ v₁ v₂ : BlockDVertex}
    (hset : ({u₁, u₂, v₁, v₂} : Finset BlockDVertex) = {.a, .b, .ofB .c, .ofB .d})
    (hcov : HasDisjointTwoPathCover graphD u₁ u₂ v₁ v₂) :
    (({u₁, u₂} : Finset BlockDVertex) = {.a, .b} ∧
        ({v₁, v₂} : Finset BlockDVertex) = {.ofB .c, .ofB .d}) ∨
      (({u₁, u₂} : Finset BlockDVertex) = {.ofB .c, .ofB .d} ∧
        ({v₁, v₂} : Finset BlockDVertex) = {.a, .b}) := by
  have ha : BlockDVertex.a ∈ ({u₁, u₂, v₁, v₂} : Finset BlockDVertex) := by
    rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  by_cases hau : BlockDVertex.a ∈ ({u₁, u₂} : Finset BlockDVertex)
  · exact Or.inl (disjointTwoPathCover_terminals_aux hset hau hcov)
  · have hav : BlockDVertex.a ∈ ({v₁, v₂} : Finset BlockDVertex) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hau ⊢
      rcases ha with h | h | h | h
      · exact False.elim (hau (Or.inl h))
      · exact False.elim (hau (Or.inr h))
      · exact Or.inl h
      · exact Or.inr h
    have hset' : ({v₁, v₂, u₁, u₂} : Finset BlockDVertex) = {.a, .b, .ofB .c, .ofB .d} := by
      rw [← hset]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hres := disjointTwoPathCover_terminals_aux hset' hav hcov.swap
    exact Or.inr ⟨hres.2, hres.1⟩

end LemmaDPartII

section LemmaDPartIII

/-- Lemma 3(iii): For every vertex `z ∈ blockDPartA`, the deleted graph `graphD - z` contains a
Hamiltonian `bd`-path. -/
theorem graphD_induce_ne_hasHamPathBetween_bd {z : BlockDVertex} (hz : z ∈ blockDPartA) :
    HasHamPathBetween (graphD.induce {v : BlockDVertex | v ≠ z})
      ⟨.b, fun h ↦ absurd (h ▸ hz) (by decide)⟩
      ⟨.ofB .d, fun h ↦ absurd (h ▸ hz) (by decide)⟩ := by
  simp only [blockDPartA, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact induce_hasHamPathBetween_of_list _ _
      [.ofB .w1, .ofB .v1, .ofB .v2, .ofB .v3, .ofB .c, .ofB .u3, .ofB .u4, .ofB .u5, .ofB .u0,
       .ofB .w0, .ofB .v0, .ofB .u1, .ofB .u2, .ofB .w2, .ofB .w5, .ofB .v5, .ofB .v4, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)
  · exact induce_hasHamPathBetween_of_list _ _
      [.a, .ofB .w0, .ofB .u0, .ofB .v1, .ofB .w1, .ofB .u1, .ofB .v0, .ofB .v5, .ofB .w5,
       .ofB .u5, .ofB .u4, .ofB .u3, .ofB .u2, .ofB .w2, .ofB .v2, .ofB .v3, .ofB .v4, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)
  · exact induce_hasHamPathBetween_of_list _ _
      [.a, .ofB .w0, .ofB .v0, .ofB .u1, .ofB .w1, .ofB .v1, .ofB .v2, .ofB .w2, .ofB .u2,
       .ofB .u3, .ofB .c, .ofB .v3, .ofB .v4, .ofB .v5, .ofB .w5, .ofB .u5, .ofB .u4, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)
  · exact induce_hasHamPathBetween_of_list _ _
      [.a, .ofB .w0, .ofB .u0, .ofB .v1, .ofB .w1, .ofB .u1, .ofB .v0, .ofB .v5, .ofB .v4,
       .ofB .v3, .ofB .v2, .ofB .w2, .ofB .w5, .ofB .u5, .ofB .u4, .ofB .u3, .ofB .c, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)
  · exact induce_hasHamPathBetween_of_list _ _
      [.a, .ofB .w0, .ofB .u0, .ofB .u5, .ofB .w5, .ofB .w2, .ofB .u2, .ofB .u3, .ofB .c,
       .ofB .v3, .ofB .v2, .ofB .v1, .ofB .w1, .ofB .u1, .ofB .v0, .ofB .v5, .ofB .v4, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)
  · exact induce_hasHamPathBetween_of_list _ _
      [.a, .ofB .w0, .ofB .u0, .ofB .v1, .ofB .w1, .ofB .u1, .ofB .u2, .ofB .w2, .ofB .v2,
       .ofB .v3, .ofB .c, .ofB .u3, .ofB .u4, .ofB .u5, .ofB .w5, .ofB .v5, .ofB .v4, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)
  · exact induce_hasHamPathBetween_of_list _ _
      [.a, .ofB .w0, .ofB .u0, .ofB .v1, .ofB .w1, .ofB .u1, .ofB .v0, .ofB .v5, .ofB .v4,
       .ofB .v3, .ofB .c, .ofB .u3, .ofB .u2, .ofB .w2, .ofB .w5, .ofB .u5, .ofB .u4, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)
  · exact induce_hasHamPathBetween_of_list _ _
      [.a, .ofB .w0, .ofB .u0, .ofB .v1, .ofB .w1, .ofB .u1, .ofB .v0, .ofB .v5, .ofB .w5,
       .ofB .u5, .ofB .u4, .ofB .u3, .ofB .u2, .ofB .w2, .ofB .v2, .ofB .v3, .ofB .c, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)
  · exact induce_hasHamPathBetween_of_list _ _
      [.a, .ofB .w0, .ofB .u0, .ofB .v1, .ofB .v2, .ofB .v3, .ofB .c, .ofB .u3, .ofB .u4,
       .ofB .u5, .ofB .w5, .ofB .w2, .ofB .u2, .ofB .u1, .ofB .v0, .ofB .v5, .ofB .v4, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)
  · exact induce_hasHamPathBetween_of_list _ _
      [.a, .ofB .w0, .ofB .u0, .ofB .u5, .ofB .u4, .ofB .u3, .ofB .u2, .ofB .w2, .ofB .v2,
       .ofB .v1, .ofB .w1, .ofB .u1, .ofB .v0, .ofB .v5, .ofB .v4, .ofB .v3, .ofB .c, .ofB .d]
      (by decide) rfl (by decide) (by decide) (by decide)

private def blockDSymmInduceNe (z : BlockDVertex) :
    graphD.induce {v : BlockDVertex | v ≠ blockDSymm z} ≃g
      graphD.induce {v : BlockDVertex | v ≠ z} where
  toFun v := ⟨blockDSymm v.1, fun h ↦ v.2 (by simpa using congrArg blockDSymm h)⟩
  invFun v := ⟨blockDSymm v.1, fun h ↦ v.2 (by simpa using congrArg blockDSymm h)⟩
  left_inv v := Subtype.ext (blockDSymm_apply_apply v.1)
  right_inv v := Subtype.ext (blockDSymm_apply_apply v.1)
  map_rel_iff' := blockDSymm.map_rel_iff

/-- Lemma 3(iii): For every vertex `z ∈ blockDPartB`, the deleted graph `graphD - z` contains a
Hamiltonian `ac`-path. -/
theorem graphD_induce_ne_hasHamPathBetween_ac {z : BlockDVertex} (hz : z ∈ blockDPartB) :
    HasHamPathBetween (graphD.induce {v : BlockDVertex | v ≠ z})
      ⟨.a, fun h ↦ absurd (h ▸ hz) (by decide)⟩
      ⟨.ofB .c, fun h ↦ absurd (h ▸ hz) (by decide)⟩ := by
  have hsymm_z : blockDSymm z ∈ blockDPartA :=
    (blockDSymm_mem_blockDPartA_iff z).mpr hz
  have hbd := graphD_induce_ne_hasHamPathBetween_bd hsymm_z
  have hac := hbd.map_iso (blockDSymmInduceNe z)
  have ha_eq : (blockDSymmInduceNe z) ⟨.b, fun h ↦ absurd (h ▸ hsymm_z) (by decide)⟩ =
      ⟨.a, fun h ↦ absurd (h ▸ hz) (by decide)⟩ := by
    ext; rfl
  have hc_eq : (blockDSymmInduceNe z) ⟨.ofB .d, fun h ↦ absurd (h ▸ hsymm_z) (by decide)⟩ =
      ⟨.ofB .c, fun h ↦ absurd (h ▸ hz) (by decide)⟩ := by
    ext; rfl
  simpa only [ha_eq, hc_eq] using hac

end LemmaDPartIII

end Papers.arxiv_2611_23018
