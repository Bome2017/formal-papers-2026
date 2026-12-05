module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Cai, Hongying Lin, Bo Zhou,
   "Unbalanced signed bipartite graphs containing no negative $C_4$ with maximum spectral
   radius", arXiv:2604.14673, https://arxiv.org/abs/2604.14673. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14673.Defs

/-!
# Graph Modifications, Bipartite Sizes, and Extremal Signed Graphs $\Gamma_{r,s}$

Graph modification operations (`induce`, `deleteVerts`, `deleteEdges`, `deleteEdge`,
`addPosEdges`, `addPosEdge`, `flipEdges`, `flipEdge`), bipartite size invariants and
minimum-order lower bounds, the extremal signed bipartite graphs $\Gamma_{r,s}$, and the target
spectral-radius bound functions for `arXiv:2604.14673` under standard Lean axioms.

## Main declarations

* **Graph modification operations**: `SignedSimpleGraph.induce`, `SignedSimpleGraph.deleteVerts`,
  `SignedSimpleGraph.deleteEdges`, `SignedSimpleGraph.deleteEdge`, `SignedSimpleGraph.addPosEdges`,
  `SignedSimpleGraph.addPosEdge`, `SignedSimpleGraph.flipEdges`, `SignedSimpleGraph.flipEdge`.
* **Bipartite sizes and minimum-order bounds**: `SignedSimpleGraph.HasBipartiteSizes`,
  `SignedSimpleGraph.exists_hasBipartiteSizes_of_isBipartite`,
  `SignedSimpleGraph.half_length_le_card_left_of_isCycle`,
  `SignedSimpleGraph.three_le_left_of_unbalanced_bipartite_negC4Free`,
  `SignedSimpleGraph.six_le_card_of_unbalanced_bipartite_negC4Free`,
  `SignedSimpleGraph.exists_shortest_negCycle_isChordless_mem_left`.
* **Extremal graphs and spectral bounds**: `extremalBipartiteRel`, `extremalUnderlyingGraph`,
  `extremalGraph`, `hasBipartiteSizes_extremalGraph`, `isUnbalanced_extremalGraph`,
  `isNegC4Free_extremalGraph`, `extremalBound`, `orderExtremalBound`,
  `orderExtremalBound_eq_extremalBound`.

## Source correspondence

Corresponds to `signedbi-8.tex`:
* Section 1 (lines 151–263): bipartite sizes $(r, s)$ and extremal graphs $\Gamma_{r,s}$
  (Figure 1).
* Section 1 (lines 389–393): $r \ge 3$ (when $r \le s$) and $n \ge 6$ for unbalanced signed
  bipartite graphs containing no negative $C_4$.
* Section 1 (lines 397–417) and Section 2 (line 498): target bound formulas in Theorem 1.1,
  Theorem 1.2, and Lemma 2.7.
* Section 2 (lines 426–433): $\Gamma - U$, $\Gamma - E'$, $\Gamma - uv$, $\Gamma + E''$,
  $\Gamma + uv$, and edge-sign reversal.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_14673

namespace SignedSimpleGraph

/-! ### 1. Graph Modification Operations -/

section Modifications
variable {V : Type*}

/-- Induced signed subgraph `Γ[S]` on a vertex subset `S : Set V`. -/
def induce (Γ : SignedSimpleGraph V) (S : Set V) : SignedSimpleGraph S where
  graph := Γ.graph.induce S
  sign := SimpleGraph.EdgeLabeling.mk (fun _ _ h ↦ Γ.edgeSign h) (fun _ _ h ↦ Γ.edgeSign_symm h)

theorem induce_def (Γ : SignedSimpleGraph V) (S : Set V) :
    Γ.induce S = ⟨Γ.graph.induce S,
      SimpleGraph.EdgeLabeling.mk (fun _ _ h ↦ Γ.edgeSign h) (fun _ _ h ↦ Γ.edgeSign_symm h)⟩ := rfl
@[simp, grind =] theorem graph_induce (Γ : SignedSimpleGraph V) (S : Set V) :
    (Γ.induce S).graph = Γ.graph.induce S := rfl
@[simp, grind =] theorem edgeSign_induce (Γ : SignedSimpleGraph V) (S : Set V) {u v : S}
    (h : (Γ.induce S).graph.Adj u v) : (Γ.induce S).edgeSign h = Γ.edgeSign h := rfl
@[simp, grind =] theorem isPosEdge_induce_iff (Γ : SignedSimpleGraph V) (S : Set V) (u v : S) :
    (Γ.induce S).IsPosEdge u v ↔ Γ.IsPosEdge u.1 v.1 := Iff.rfl
@[simp, grind =] theorem isNegEdge_induce_iff (Γ : SignedSimpleGraph V) (S : Set V) (u v : S) :
    (Γ.induce S).IsNegEdge u v ↔ Γ.IsNegEdge u.1 v.1 := Iff.rfl

@[simp, grind =] theorem adjMatrix_induce_apply (Γ : SignedSimpleGraph V) (S : Set V) (u v : S) :
    (Γ.induce S).adjMatrix u v = Γ.adjMatrix u.1 v.1 := by
  by_cases h : Γ.graph.Adj u.1 v.1
  · have h' : (Γ.induce S).graph.Adj u v := h
    rw [adjMatrix_apply_of_adj (Γ.induce S) h', adjMatrix_apply_of_adj Γ h]; rfl
  · have h' : ¬ (Γ.induce S).graph.Adj u v := h
    rw [adjMatrix_apply_of_not_adj (Γ.induce S) h', adjMatrix_apply_of_not_adj Γ h]

/-- Vertex-deleted signed graph $\Gamma - U$, removing vertices in `U` and all incident edges. -/
def deleteVerts (Γ : SignedSimpleGraph V) (U : Set V) : SignedSimpleGraph {v : V // v ∉ U} :=
  Γ.induce Uᶜ
theorem deleteVerts_def (Γ : SignedSimpleGraph V) (U : Set V) : Γ.deleteVerts U = Γ.induce Uᶜ := rfl
@[simp, grind =] theorem graph_deleteVerts (Γ : SignedSimpleGraph V) (U : Set V) :
    (Γ.deleteVerts U).graph = Γ.graph.induce Uᶜ := rfl
@[simp, grind =] theorem edgeSign_deleteVerts (Γ : SignedSimpleGraph V) (U : Set V)
    {u v : {x : V // x ∉ U}} (h : (Γ.deleteVerts U).graph.Adj u v) :
    (Γ.deleteVerts U).edgeSign h = Γ.edgeSign h := rfl
@[simp, grind =] theorem isPosEdge_deleteVerts_iff (Γ : SignedSimpleGraph V) (U : Set V)
    (u v : {x : V // x ∉ U}) : (Γ.deleteVerts U).IsPosEdge u v ↔ Γ.IsPosEdge u.1 v.1 := Iff.rfl
@[simp, grind =] theorem isNegEdge_deleteVerts_iff (Γ : SignedSimpleGraph V) (U : Set V)
    (u v : {x : V // x ∉ U}) : (Γ.deleteVerts U).IsNegEdge u v ↔ Γ.IsNegEdge u.1 v.1 := Iff.rfl
@[simp, grind =] theorem adjMatrix_deleteVerts_apply (Γ : SignedSimpleGraph V) (U : Set V)
    (u v : {x : V // x ∉ U}) : (Γ.deleteVerts U).adjMatrix u v = Γ.adjMatrix u.1 v.1 :=
  Γ.adjMatrix_induce_apply Uᶜ u v

/-- Edge-deleted signed graph $\Gamma - E'$, removing all edges in `E'`. -/
def deleteEdges (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V)) : SignedSimpleGraph V where
  graph := Γ.graph.deleteEdges E'
  sign := SimpleGraph.EdgeLabeling.mk
    (fun _ _ h ↦ Γ.edgeSign (Γ.graph.deleteEdges_le E' h))
    (fun _ _ h ↦ Γ.edgeSign_symm (Γ.graph.deleteEdges_le E' h))

theorem deleteEdges_def (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V)) :
    Γ.deleteEdges E' = ⟨Γ.graph.deleteEdges E',
      SimpleGraph.EdgeLabeling.mk
        (fun _ _ h ↦ Γ.edgeSign (Γ.graph.deleteEdges_le E' h))
        (fun _ _ h ↦ Γ.edgeSign_symm (Γ.graph.deleteEdges_le E' h))⟩ := rfl
@[simp, grind =] theorem graph_deleteEdges (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V)) :
    (Γ.deleteEdges E').graph = Γ.graph.deleteEdges E' := rfl
@[simp, grind =] theorem edgeSign_deleteEdges (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V))
    {u v : V} (h : (Γ.deleteEdges E').graph.Adj u v) :
    (Γ.deleteEdges E').edgeSign h = Γ.edgeSign (Γ.graph.deleteEdges_le E' h) := rfl

@[simp, grind =] theorem isPosEdge_deleteEdges_iff (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V))
    (u v : V) : (Γ.deleteEdges E').IsPosEdge u v ↔ Γ.IsPosEdge u v ∧ s(u, v) ∉ E' := by
  simp only [isPosEdge_def, graph_deleteEdges, SimpleGraph.deleteEdges_adj, edgeSign_deleteEdges]
  exact ⟨fun ⟨⟨h, hne⟩, hs⟩ ↦ ⟨⟨h, hs⟩, hne⟩, fun ⟨⟨h, hs⟩, hne⟩ ↦ ⟨⟨h, hne⟩, hs⟩⟩
@[simp, grind =] theorem isNegEdge_deleteEdges_iff (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V))
    (u v : V) : (Γ.deleteEdges E').IsNegEdge u v ↔ Γ.IsNegEdge u v ∧ s(u, v) ∉ E' := by
  simp only [isNegEdge_def, graph_deleteEdges, SimpleGraph.deleteEdges_adj, edgeSign_deleteEdges]
  exact ⟨fun ⟨⟨h, hne⟩, hs⟩ ↦ ⟨⟨h, hs⟩, hne⟩, fun ⟨⟨h, hs⟩, hne⟩ ↦ ⟨⟨h, hne⟩, hs⟩⟩

theorem adjMatrix_deleteEdges_apply (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V)) (u v : V)
    [Decidable (s(u, v) ∈ E')] :
    (Γ.deleteEdges E').adjMatrix u v = if s(u, v) ∈ E' then 0 else Γ.adjMatrix u v := by
  split_ifs with he
  · exact adjMatrix_apply_of_not_adj _ (by simp [he])
  · by_cases h : Γ.graph.Adj u v
    · have h' : (Γ.deleteEdges E').graph.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨h, he⟩
      rw [adjMatrix_apply_of_adj _ h', adjMatrix_apply_of_adj _ h, edgeSign_deleteEdges]
    · rw [adjMatrix_apply_of_not_adj _ (by simp [h]), adjMatrix_apply_of_not_adj _ h]

/-- Single-edge deletion $\Gamma - uv$. -/
def deleteEdge (Γ : SignedSimpleGraph V) (u v : V) : SignedSimpleGraph V := Γ.deleteEdges {s(u, v)}
theorem deleteEdge_def (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.deleteEdge u v = Γ.deleteEdges {s(u, v)} := rfl
theorem deleteEdge_comm (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.deleteEdge u v = Γ.deleteEdge v u := by rw [deleteEdge_def, deleteEdge_def, Sym2.eq_swap]
@[simp, grind =] theorem graph_deleteEdge (Γ : SignedSimpleGraph V) (u v : V) :
    (Γ.deleteEdge u v).graph = Γ.graph.deleteEdges {s(u, v)} := rfl
@[simp, grind =] theorem isPosEdge_deleteEdge_iff (Γ : SignedSimpleGraph V) (u v x y : V) :
    (Γ.deleteEdge u v).IsPosEdge x y ↔ Γ.IsPosEdge x y ∧ s(x, y) ≠ s(u, v) := by
  simp [deleteEdge_def]
@[simp, grind =] theorem isNegEdge_deleteEdge_iff (Γ : SignedSimpleGraph V) (u v x y : V) :
    (Γ.deleteEdge u v).IsNegEdge x y ↔ Γ.IsNegEdge x y ∧ s(x, y) ≠ s(u, v) := by
  simp [deleteEdge_def]

/-- Positive edge addition $\Gamma + E''$, retaining existing signs of `Γ` and assigning `+1` to
newly added non-loop edges in `E''`. -/
noncomputable def addPosEdges (Γ : SignedSimpleGraph V) (E'' : Set (Sym2 V)) :
    SignedSimpleGraph V where
  graph := Γ.graph ⊔ SimpleGraph.fromEdgeSet E''
  sign := SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ by classical exact if h : Γ.graph.Adj x y then Γ.edgeSign h else 1)
    (fun x y _ ↦ by
      classical
      split_ifs with h₁ h₂ h₂
      · exact Γ.edgeSign_symm h₂
      · exact (h₂ h₁.symm).elim
      · exact (h₁ h₂.symm).elim
      · rfl)

theorem addPosEdges_def (Γ : SignedSimpleGraph V) (E'' : Set (Sym2 V)) :
    (Γ.addPosEdges E'').graph = Γ.graph ⊔ SimpleGraph.fromEdgeSet E'' := rfl
@[simp, grind =] theorem graph_addPosEdges (Γ : SignedSimpleGraph V) (E'' : Set (Sym2 V)) :
    (Γ.addPosEdges E'').graph = Γ.graph ⊔ SimpleGraph.fromEdgeSet E'' := rfl

theorem edgeSign_addPosEdges_of_adj (Γ : SignedSimpleGraph V) (E'' : Set (Sym2 V))
    {x y : V} (hG : Γ.graph.Adj x y) (h : (Γ.addPosEdges E'').graph.Adj x y) :
    (Γ.addPosEdges E'').edgeSign h = Γ.edgeSign hG := by
  classical
  change (if h0 : Γ.graph.Adj x y then Γ.edgeSign h0 else 1) = _
  split_ifs; · rfl

theorem edgeSign_addPosEdges_of_not_adj (Γ : SignedSimpleGraph V) (E'' : Set (Sym2 V))
    {x y : V} (hG : ¬ Γ.graph.Adj x y) (h : (Γ.addPosEdges E'').graph.Adj x y) :
    (Γ.addPosEdges E'').edgeSign h = 1 := by
  classical
  change (if h0 : Γ.graph.Adj x y then Γ.edgeSign h0 else 1) = _
  split_ifs; · rfl

@[simp, grind =] theorem isPosEdge_addPosEdges_iff (Γ : SignedSimpleGraph V) (E'' : Set (Sym2 V))
    (x y : V) :
    (Γ.addPosEdges E'').IsPosEdge x y ↔
      Γ.IsPosEdge x y ∨ (¬ Γ.graph.Adj x y ∧ s(x, y) ∈ E'' ∧ x ≠ y) := by
  constructor
  · rintro ⟨h, hs⟩; by_cases hG : Γ.graph.Adj x y
    · rw [edgeSign_addPosEdges_of_adj Γ E'' hG h] at hs; exact Or.inl ⟨hG, hs⟩
    · simp only [graph_addPosEdges, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, hG,
        false_or] at h
      exact Or.inr ⟨hG, h⟩
  · rintro (⟨hG, hs⟩ | ⟨hnG, he, hne⟩)
    · have h : (Γ.addPosEdges E'').graph.Adj x y := Or.inl hG
      exact ⟨h, (edgeSign_addPosEdges_of_adj Γ E'' hG h).trans hs⟩
    · have h : (Γ.addPosEdges E'').graph.Adj x y :=
        Or.inr ((SimpleGraph.fromEdgeSet_adj (s := E'')).mpr ⟨he, hne⟩)
      exact ⟨h, edgeSign_addPosEdges_of_not_adj Γ E'' hnG h⟩

@[simp, grind =] theorem isNegEdge_addPosEdges_iff (Γ : SignedSimpleGraph V) (E'' : Set (Sym2 V))
    (x y : V) : (Γ.addPosEdges E'').IsNegEdge x y ↔ Γ.IsNegEdge x y := by
  constructor
  · rintro ⟨h, hs⟩; by_cases hG : Γ.graph.Adj x y
    · rw [edgeSign_addPosEdges_of_adj Γ E'' hG h] at hs; exact ⟨hG, hs⟩
    · rw [edgeSign_addPosEdges_of_not_adj Γ E'' hG h] at hs; exact absurd hs (by decide)
  · rintro ⟨hG, hs⟩; have h : (Γ.addPosEdges E'').graph.Adj x y := Or.inl hG
    exact ⟨h, (edgeSign_addPosEdges_of_adj Γ E'' hG h).trans hs⟩

theorem adjMatrix_addPosEdges_apply (Γ : SignedSimpleGraph V) (E'' : Set (Sym2 V)) (x y : V)
    [Decidable (Γ.graph.Adj x y)] [Decidable (s(x, y) ∈ E'' ∧ x ≠ y)] :
    (Γ.addPosEdges E'').adjMatrix x y =
      if Γ.graph.Adj x y then Γ.adjMatrix x y else if s(x, y) ∈ E'' ∧ x ≠ y then 1 else 0 := by
  split_ifs with hG he
  · have h : (Γ.addPosEdges E'').graph.Adj x y := Or.inl hG
    rw [adjMatrix_apply_of_adj _ h, adjMatrix_apply_of_adj _ hG,
      edgeSign_addPosEdges_of_adj Γ E'' hG h]
  · have h : (Γ.addPosEdges E'').graph.Adj x y :=
      Or.inr ((SimpleGraph.fromEdgeSet_adj (s := E'')).mpr he)
    rw [adjMatrix_apply_of_adj _ h, edgeSign_addPosEdges_of_not_adj Γ E'' hG h]; norm_num
  · exact adjMatrix_apply_of_not_adj _ (by simp [hG, SimpleGraph.fromEdgeSet_adj, he])

/-- Single positive edge addition $\Gamma + uv$. -/
noncomputable def addPosEdge (Γ : SignedSimpleGraph V) (u v : V) : SignedSimpleGraph V :=
  Γ.addPosEdges {s(u, v)}
theorem addPosEdge_def (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.addPosEdge u v = Γ.addPosEdges {s(u, v)} := rfl
theorem addPosEdge_comm (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.addPosEdge u v = Γ.addPosEdge v u := by rw [addPosEdge_def, addPosEdge_def, Sym2.eq_swap]
@[simp, grind =] theorem graph_addPosEdge (Γ : SignedSimpleGraph V) (u v : V) :
    (Γ.addPosEdge u v).graph = Γ.graph ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := rfl
@[simp, grind =] theorem isPosEdge_addPosEdge_iff (Γ : SignedSimpleGraph V) (u v x y : V) :
    (Γ.addPosEdge u v).IsPosEdge x y ↔
      Γ.IsPosEdge x y ∨ (¬ Γ.graph.Adj x y ∧ s(x, y) = s(u, v) ∧ x ≠ y) := by simp [addPosEdge_def]
@[simp, grind =] theorem isNegEdge_addPosEdge_iff (Γ : SignedSimpleGraph V) (u v x y : V) :
    (Γ.addPosEdge u v).IsNegEdge x y ↔ Γ.IsNegEdge x y := by simp [addPosEdge_def]

/-- Edge-set sign reversal, negating the sign of every edge of `Γ` belonging to `E'`. -/
noncomputable def flipEdges (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V)) :
    SignedSimpleGraph V where
  graph := Γ.graph
  sign := fun e ↦ by classical exact if e.1 ∈ E' then -Γ.sign e else Γ.sign e

theorem flipEdges_def (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V)) :
    Γ.flipEdges E' = ⟨Γ.graph, fun e ↦ by
      classical exact if e.1 ∈ E' then -Γ.sign e else Γ.sign e⟩ := rfl
@[simp, grind =] theorem graph_flipEdges (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V)) :
    (Γ.flipEdges E').graph = Γ.graph := rfl

theorem sign_flipEdges_apply (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V))
    (e : Γ.graph.edgeSet) :
    (Γ.flipEdges E').sign e = by classical exact if e.1 ∈ E' then -Γ.sign e else Γ.sign e := rfl

theorem edgeSign_flipEdges (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V)) {x y : V}
    (h : Γ.graph.Adj x y) [Decidable (s(x, y) ∈ E')] :
    (Γ.flipEdges E').edgeSign h = if s(x, y) ∈ E' then -Γ.edgeSign h else Γ.edgeSign h := by
  have h1 : (Γ.flipEdges E').edgeSign h = (Γ.flipEdges E').sign ⟨s(x, y), h⟩ := by
    rw [edgeSign_def (Γ.flipEdges E') h]; rfl
  have h2 := sign_flipEdges_apply Γ E' ⟨s(x, y), h⟩
  have h3 : Γ.edgeSign h = Γ.sign ⟨s(x, y), h⟩ := by rw [edgeSign_def Γ h]; rfl
  rw [h1, h3]
  refine Eq.trans h2 ?_
  split_ifs <;> rfl

@[simp, grind =] theorem flipEdges_self (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V)) :
    (Γ.flipEdges E').flipEdges E' = Γ := by
  classical
  refine SignedSimpleGraph.ext rfl (heq_of_eq (SimpleGraph.EdgeLabeling.ext_get fun x y h ↦ ?_))
  have hG : Γ.graph.Adj x y := h; have hF : (Γ.flipEdges E').graph.Adj x y := h
  change ((Γ.flipEdges E').flipEdges E').edgeSign hF = Γ.edgeSign hG
  rw [edgeSign_flipEdges (Γ.flipEdges E') E' hF, edgeSign_flipEdges Γ E' hG]; split_ifs <;> simp

@[simp, grind =] theorem isPosEdge_flipEdges_iff (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V))
    (x y : V) :
    (Γ.flipEdges E').IsPosEdge x y ↔
      (Γ.IsPosEdge x y ∧ s(x, y) ∉ E') ∨ (Γ.IsNegEdge x y ∧ s(x, y) ∈ E') := by
  classical
  change (∃ h : Γ.graph.Adj x y, (Γ.flipEdges E').edgeSign h = 1) ↔ _
  simp only [isPosEdge_def, isNegEdge_def, edgeSign_flipEdges]
  by_cases he : s(x, y) ∈ E' <;> simp [he, neg_eq_iff_eq_neg]

@[simp, grind =] theorem isNegEdge_flipEdges_iff (Γ : SignedSimpleGraph V) (E' : Set (Sym2 V))
    (x y : V) :
    (Γ.flipEdges E').IsNegEdge x y ↔
      (Γ.IsNegEdge x y ∧ s(x, y) ∉ E') ∨ (Γ.IsPosEdge x y ∧ s(x, y) ∈ E') := by
  classical
  change (∃ h : Γ.graph.Adj x y, (Γ.flipEdges E').edgeSign h = -1) ↔ _
  simp only [isPosEdge_def, isNegEdge_def, edgeSign_flipEdges]
  by_cases he : s(x, y) ∈ E' <;> simp [he, neg_inj]

/-- Single-edge sign reversal on `s(u, v)`. -/
noncomputable def flipEdge (Γ : SignedSimpleGraph V) (u v : V) : SignedSimpleGraph V :=
  Γ.flipEdges {s(u, v)}
theorem flipEdge_def (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.flipEdge u v = Γ.flipEdges {s(u, v)} := rfl
theorem flipEdge_comm (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.flipEdge u v = Γ.flipEdge v u := by rw [flipEdge_def, flipEdge_def, Sym2.eq_swap]
@[simp, grind =] theorem graph_flipEdge (Γ : SignedSimpleGraph V) (u v : V) :
    (Γ.flipEdge u v).graph = Γ.graph := rfl
@[simp, grind =] theorem flipEdge_self (Γ : SignedSimpleGraph V) (u v : V) :
    (Γ.flipEdge u v).flipEdge u v = Γ := Γ.flipEdges_self {s(u, v)}
@[simp, grind =] theorem isPosEdge_flipEdge_iff (Γ : SignedSimpleGraph V) (u v x y : V) :
    (Γ.flipEdge u v).IsPosEdge x y ↔
      (Γ.IsPosEdge x y ∧ s(x, y) ≠ s(u, v)) ∨ (Γ.IsNegEdge x y ∧ s(x, y) = s(u, v)) := by
  simp [flipEdge_def]
@[simp, grind =] theorem isNegEdge_flipEdge_iff (Γ : SignedSimpleGraph V) (u v x y : V) :
    (Γ.flipEdge u v).IsNegEdge x y ↔
      (Γ.IsNegEdge x y ∧ s(x, y) ≠ s(u, v)) ∨ (Γ.IsPosEdge x y ∧ s(x, y) = s(u, v)) := by
  simp [flipEdge_def]

theorem adjMatrix_flipEdge_apply (Γ : SignedSimpleGraph V) (u v x y : V)
    [Decidable (s(x, y) = s(u, v))] :
    (Γ.flipEdge u v).adjMatrix x y =
      if s(x, y) = s(u, v) then -Γ.adjMatrix x y else Γ.adjMatrix x y := by
  by_cases hG : Γ.graph.Adj x y
  · have h' : (Γ.flipEdge u v).graph.Adj x y := hG
    rw [adjMatrix_apply_of_adj (Γ.flipEdge u v) h', adjMatrix_apply_of_adj Γ hG]
    change (((Γ.flipEdges {s(u, v)}).edgeSign hG : ℤ) : ℝ) = _
    rw [edgeSign_flipEdges]; simp only [Set.mem_singleton_iff]; split_ifs <;> simp
  · have h' : ¬ (Γ.flipEdge u v).graph.Adj x y := hG
    rw [adjMatrix_apply_of_not_adj (Γ.flipEdge u v) h', adjMatrix_apply_of_not_adj Γ hG]
    split_ifs <;> ring

end Modifications

/-! ### 2. Bipartite Sizes and Minimum-Order Bounds -/

section Bipartite
variable {V V₁ V₂ : Type*}

/-- Predicate that a signed graph `Γ` is an `(r, s)`-bipartite graph. -/
def HasBipartiteSizes (Γ : SignedSimpleGraph V) (r s : ℕ) : Prop :=
  ∃ X Y : Finset V,
    Disjoint X Y ∧ (X : Set V) ∪ (Y : Set V) = Set.univ ∧ X.card = r ∧ Y.card = s ∧
    Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V)

theorem hasBipartiteSizes_def (Γ : SignedSimpleGraph V) (r s : ℕ) :
    Γ.HasBipartiteSizes r s ↔
      ∃ X Y : Finset V,
        Disjoint X Y ∧ (X : Set V) ∪ (Y : Set V) = Set.univ ∧ X.card = r ∧ Y.card = s ∧
        Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V) := Iff.rfl

theorem hasBipartiteSizes_iff_finset_union [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) (r s : ℕ) :
    Γ.HasBipartiteSizes r s ↔
      ∃ X Y : Finset V,
        Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = r ∧ Y.card = s ∧
        Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V) := by
  simp only [hasBipartiteSizes_def, ← Finset.coe_union, ← Finset.coe_univ, Finset.coe_inj]

theorem HasBipartiteSizes.symm {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.HasBipartiteSizes r s) : Γ.HasBipartiteSizes s r := by
  obtain ⟨X, Y, hdisj, huniv, hX, hY, hbip⟩ := h
  exact ⟨Y, X, hdisj.symm, Set.union_comm (Y : Set V) (X : Set V) ▸ huniv, hY, hX, hbip.symm⟩

theorem HasBipartiteSizes.card_eq_add [Fintype V] {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.HasBipartiteSizes r s) : Fintype.card V = r + s := by
  classical
  obtain ⟨X, Y, hdisj, huniv, hX, hY, -⟩ := (hasBipartiteSizes_iff_finset_union Γ r s).mp h
  rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj, hX, hY]

theorem HasBipartiteSizes.isBipartite {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.HasBipartiteSizes r s) : Γ.graph.IsBipartite := by
  obtain ⟨_, _, -, -, -, -, hbip⟩ := h; exact hbip.isBipartite
theorem HasBipartiteSizes.isSignSymmetric {Γ : SignedSimpleGraph V} {r s : ℕ}
    (h : Γ.HasBipartiteSizes r s) : Γ.IsSignSymmetric :=
  isSignSymmetric_of_isBipartite h.isBipartite

@[simp, grind =] theorem hasBipartiteSizes_switch_iff (Γ : SignedSimpleGraph V)
    (U : Set V) (r s : ℕ) : (Γ.switch U).HasBipartiteSizes r s ↔ Γ.HasBipartiteSizes r s := by
  simp only [hasBipartiteSizes_def, graph_switch]

private lemma hasBipartiteSizes_mapEquiv_imp
    (Γ : SignedSimpleGraph V₁) (e : V₁ ≃ V₂) {r s : ℕ}
    (h : Γ.HasBipartiteSizes r s) : (Γ.mapEquiv e).HasBipartiteSizes r s := by
  obtain ⟨X, Y, hdisj, huniv, hX, hY, hbip⟩ := h
  let X' := X.map e.toEmbedding; let Y' := Y.map e.toEmbedding
  have hd' : Disjoint X' Y' := Finset.disjoint_left.mpr fun x hxX hxY ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxX; obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hxY
    exact Finset.disjoint_left.mp hdisj ha (e.injective hab ▸ hb)
  refine ⟨X', Y', hd', ?_, by rw [Finset.card_map, hX], by rw [Finset.card_map, hY], ?_⟩
  · ext b; simp only [X', Y', Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_union, Set.mem_image,
      Set.mem_univ, iff_true]
    have hmem : e.symm b ∈ (X : Set V₁) ∪ (Y : Set V₁) := huniv ▸ Set.mem_univ _
    exact hmem.imp (fun hm ↦ ⟨e.symm b, hm, e.apply_symm_apply b⟩)
      (fun hm ↦ ⟨e.symm b, hm, e.apply_symm_apply b⟩)
  · refine ⟨Finset.disjoint_coe.mpr hd', fun u v hadj ↦ ?_⟩
    simp only [X', Y', Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image]
    exact (hbip.mem_of_adj hadj).imp
      (fun ⟨hu, hv⟩ ↦ ⟨⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩)
      (fun ⟨hu, hv⟩ ↦ ⟨⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩)

theorem hasBipartiteSizes_mapEquiv_iff (Γ : SignedSimpleGraph V₁)
    (e : V₁ ≃ V₂) (r s : ℕ) :
    (Γ.mapEquiv e).HasBipartiteSizes r s ↔ Γ.HasBipartiteSizes r s :=
  ⟨fun h ↦ Γ.mapEquiv_symm_apply e ▸ hasBipartiteSizes_mapEquiv_imp (Γ.mapEquiv e) e.symm h,
    hasBipartiteSizes_mapEquiv_imp Γ e⟩

theorem IsSwitchingIso.hasBipartiteSizes_iff
    {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    (h : Γ₁.IsSwitchingIso Γ₂) (r s : ℕ) :
    Γ₁.HasBipartiteSizes r s ↔ Γ₂.HasBipartiteSizes r s := by
  obtain ⟨e, U, rfl⟩ := h; rw [hasBipartiteSizes_switch_iff, hasBipartiteSizes_mapEquiv_iff]

/-- Every finite signed graph whose underlying graph is bipartite has bipartite sizes `(r, s)`
with `r ≤ s` and `r + s = Fintype.card V`. -/
theorem exists_hasBipartiteSizes_of_isBipartite [Fintype V] {Γ : SignedSimpleGraph V}
    (h : Γ.graph.IsBipartite) :
    ∃ r s : ℕ, r ≤ s ∧ r + s = Fintype.card V ∧ Γ.HasBipartiteSizes r s := by
  classical
  obtain ⟨c⟩ := h
  let X : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let Y : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨x, hx⟩ ↦ by
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp
  have hdisj : Disjoint X Y := Finset.disjoint_left.mpr fun v hvX hvY ↦ by
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hvX hvY
    rw [hvX] at hvY; exact absurd hvY (by decide)
  have huniv : X ∪ Y = Finset.univ := by
    ext v; simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (h01 (c v)) trivial
  have hbip : Γ.graph.IsBipartiteWith (X : Set V) (Y : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj, fun u v hadj ↦ ?_⟩
    have hne : c u ≠ c v := c.valid hadj
    simp only [X, Y, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h01 (c u) with hu | hu <;> rcases h01 (c v) with hv | hv <;> simp_all
  have hsizes : Γ.HasBipartiteSizes X.card Y.card :=
    (hasBipartiteSizes_iff_finset_union Γ X.card Y.card).mpr ⟨X, Y, hdisj, huniv, rfl, rfl, hbip⟩
  have hsum : X.card + Y.card = Fintype.card V := hsizes.card_eq_add.symm
  by_cases hle : X.card ≤ Y.card
  · exact ⟨X.card, Y.card, hle, hsum, hsizes⟩
  · exact ⟨Y.card, X.card, Nat.le_of_not_le hle, Nat.add_comm Y.card X.card ▸ hsum, hsizes.symm⟩

private lemma getVert_mem_bipartite_even_odd {G : SimpleGraph V} {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) {u v : V} (p : G.Walk u v) (hu : u ∈ X) :
    ∀ k ≤ p.length, (Even k → p.getVert k ∈ X) ∧ (Odd k → p.getVert k ∈ Y) := by
  intro k hk; induction k with
  | zero => simp [hu]
  | succ m ih =>
    have hm_lt : m < p.length := hk
    have hadj : G.Adj (p.getVert m) (p.getVert (m + 1)) := p.adj_getVert_succ hm_lt
    obtain ⟨ihE, ihO⟩ := ih (Nat.le_of_lt hm_lt)
    refine ⟨fun hev ↦ hbip.symm.mem_of_mem_adj (ihO (by rwa [Nat.even_add_one,
      Nat.not_even_iff_odd] at hev)) hadj, fun hodd ↦ hbip.mem_of_mem_adj (ihE ?_) hadj⟩
    rw [← Nat.not_even_iff_odd, Nat.even_add_one, not_not] at hodd; exact hodd

/-- In a bipartite graph with finite partite sets `X, Y`, every cycle `c` has at least
`c.length / 2` vertices in `X`. -/
theorem half_length_le_card_left_of_isCycle {G : SimpleGraph V} {X Y : Finset V}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : c.length / 2 ≤ X.card := by
  have hge3 : 3 ≤ c.length := hc.three_le_length
  rcases hbip.mem_of_adj (c.adj_getVert_succ (i := 0) (by omega)) with ⟨huX, _⟩ | ⟨huY, _⟩
  · rw [SimpleGraph.Walk.getVert_zero] at huX
    let f : Fin (c.length / 2) ↪ V :=
      ⟨fun i ↦ c.getVert (2 * i.val), fun i j hij ↦ by
        have heq := hc.getVert_injOn' (by change 2 * i.val ≤ c.length - 1; omega)
          (by change 2 * j.val ≤ c.length - 1; omega) hij
        exact Fin.ext (by omega)⟩
    have hsub : (Finset.univ : Finset (Fin (c.length / 2))).map f ⊆ X := fun v hv ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
      exact (getVert_mem_bipartite_even_odd hbip c huX (2 * i.val) (by omega)).1 ⟨i.val, by ring⟩
    simpa using Finset.card_le_card hsub
  · rw [SimpleGraph.Walk.getVert_zero] at huY
    let f : Fin (c.length / 2) ↪ V :=
      ⟨fun i ↦ c.getVert (2 * i.val + 1), fun i j hij ↦ by
        have heq := hc.getVert_injOn
          (by change 1 ≤ 2 * i.val + 1 ∧ 2 * i.val + 1 ≤ c.length; omega)
          (by change 1 ≤ 2 * j.val + 1 ∧ 2 * j.val + 1 ≤ c.length; omega) hij
        exact Fin.ext (by omega)⟩
    have hsub : (Finset.univ : Finset (Fin (c.length / 2))).map f ⊆ X := fun v hv ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
      exact (getVert_mem_bipartite_even_odd hbip.symm c huY (2 * i.val + 1) (by omega)).2
        ⟨i.val, rfl⟩
    simpa using Finset.card_le_card hsub

/-- Every unbalanced signed `(r, s)`-bipartite graph containing no negative $C_4$ has `3 ≤ r`. -/
theorem three_le_left_of_unbalanced_bipartite_negC4Free {Γ : SignedSimpleGraph V}
    {r s : ℕ} (hunb : Γ.IsUnbalanced) (hbip : Γ.HasBipartiteSizes r s) (hc4 : Γ.IsNegC4Free) :
    3 ≤ r := by
  obtain ⟨u, c, hc⟩ := hunb
  obtain ⟨_, hge6⟩ := six_le_length_of_bipartite_negC4Free_isNegCycle hbip.isBipartite hc4 hc
  obtain ⟨X, Y, -, -, rfl, -, hXY⟩ := hbip
  have hle := half_length_le_card_left_of_isCycle hXY hc.1; omega

theorem three_le_right_of_unbalanced_bipartite_negC4Free {Γ : SignedSimpleGraph V}
    {r s : ℕ} (hunb : Γ.IsUnbalanced) (hbip : Γ.HasBipartiteSizes r s) (hc4 : Γ.IsNegC4Free) :
    3 ≤ s := three_le_left_of_unbalanced_bipartite_negC4Free hunb hbip.symm hc4

/-- Every finite unbalanced signed bipartite graph containing no negative $C_4$ has `6 ≤ |V|`. -/
theorem six_le_card_of_unbalanced_bipartite_negC4Free [Fintype V] {Γ : SignedSimpleGraph V}
    (hunb : Γ.IsUnbalanced) (hbip : Γ.graph.IsBipartite) (hc4 : Γ.IsNegC4Free) :
    6 ≤ Fintype.card V := by
  obtain ⟨r, s, -, hsum, hsizes⟩ := exists_hasBipartiteSizes_of_isBipartite hbip
  have hr := three_le_left_of_unbalanced_bipartite_negC4Free hunb hsizes hc4
  have hs := three_le_right_of_unbalanced_bipartite_negC4Free hunb hsizes hc4; omega

/-- In a bipartite unbalanced signed graph with partite sets `X, Y`, there exists a shortest
negative cycle that is chordless and based at a vertex in `X`. -/
theorem exists_shortest_negCycle_isChordless_mem_left {Γ : SignedSimpleGraph V} {X Y : Set V}
    (hbip : Γ.graph.IsBipartiteWith X Y) (hunb : Γ.IsUnbalanced) :
    ∃ (u : V) (_ : u ∈ X) (c : Γ.graph.Walk u u),
      Γ.IsNegCycle c ∧ c.IsChordless ∧
      ∀ (v : V) (c' : Γ.graph.Walk v v), Γ.IsNegCycle c' → c.length ≤ c'.length := by
  classical
  obtain ⟨w, c₀, hc₀_neg, hc₀_chord, hmin⟩ := exists_shortest_negCycle_isChordless hunb
  have hge3 := hc₀_neg.1.three_le_length
  rcases hbip.mem_of_adj (c₀.adj_getVert_succ (i := 0) (by omega)) with ⟨hwX, _⟩ | ⟨_, hv₁X⟩
  · rw [SimpleGraph.Walk.getVert_zero] at hwX; exact ⟨w, hwX, c₀, hc₀_neg, hc₀_chord, hmin⟩
  · let u := c₀.getVert 1
    have hu_mem : u ∈ c₀.support := c₀.getVert_mem_support 1
    let c := c₀.rotate u hu_mem
    have hc_neg : Γ.IsNegCycle c := hc₀_neg.rotate hu_mem
    have hmin' : ∀ (v : V) (c' : Γ.graph.Walk v v), Γ.IsNegCycle c' → c.length ≤ c'.length := by
      intro v c' hc'; rw [SimpleGraph.Walk.length_rotate]; exact hmin v c' hc'
    exact ⟨u, hv₁X, c, hc_neg, isChordless_of_minimal_isNegCycle hc_neg hmin', hmin'⟩

end Bipartite

end SignedSimpleGraph

/-! ### 3. Extremal Signed Bipartite Graph $\Gamma_{r,s}$ and Target Spectral Bounds -/

/-- Bipartite cross-part adjacency predicate for $\Gamma_{r,s}$ between `Fin r` and `Fin s`. -/
def extremalBipartiteRel {r s : ℕ} (i : Fin r) (j : Fin s) : Prop :=
  (1 ≤ i.val ∧ 1 ≤ j.val ∧ ¬ (i.val = 1 ∧ j.val = 1)) ∨
  (i.val = 0 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)

instance instDecidableExtremalBipartiteRel {r s : ℕ} (i : Fin r) (j : Fin s) :
    Decidable (extremalBipartiteRel i j) := by unfold extremalBipartiteRel; infer_instance
theorem extremalBipartiteRel_comm {r s : ℕ} (i : Fin r) (j : Fin s) :
    extremalBipartiteRel i j ↔ extremalBipartiteRel j i := by unfold extremalBipartiteRel; tauto

/-- Underlying simple graph of $\Gamma_{r,s}$ on `Fin r ⊕ Fin s`. -/
def extremalUnderlyingGraph (r s : ℕ) : SimpleGraph (Fin r ⊕ Fin s) where
  Adj
    | .inl i, .inr j => extremalBipartiteRel i j
    | .inr j, .inl i => extremalBipartiteRel i j
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

instance instDecidableRelExtremalUnderlyingGraph (r s : ℕ) :
    DecidableRel (extremalUnderlyingGraph r s).Adj
  | .inl i, .inr j => instDecidableExtremalBipartiteRel i j
  | .inr j, .inl i => instDecidableExtremalBipartiteRel i j
  | .inl _, .inl _ => isFalse not_false
  | .inr _, .inr _ => isFalse not_false

/-- The extremal signed bipartite graph $\Gamma_{r,s}$ on `Fin r ⊕ Fin s`, where `.inl 0` ($u_1$)
and `.inr 0` ($v_1$) form the unique negative edge, `.inl 1` ($u$) and `.inr 1` ($v$) are
non-adjacent with positive edges $u v_1$ and $u_1 v$, and $\{i \ge 1\} \times \{j \ge 1\} \setminus
\{(1, 1)\}$ carries all-positive edges. -/
def extremalGraph (r s : ℕ) : SignedSimpleGraph (Fin r ⊕ Fin s) where
  graph := extremalUnderlyingGraph r s
  sign := SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ match x, y with
      | .inl i, .inr j => if i.val = 0 ∧ j.val = 0 then -1 else 1
      | .inr j, .inl i => if i.val = 0 ∧ j.val = 0 then -1 else 1
      | .inl _, .inl _ => 1
      | .inr _, .inr _ => 1)
    (fun x y _ ↦ by cases x <;> cases y <;> rfl)

theorem extremalGraph_graph (r s : ℕ) : (extremalGraph r s).graph = extremalUnderlyingGraph r s :=
  rfl
instance instDecidableRelExtremalGraph (r s : ℕ) : DecidableRel (extremalGraph r s).graph.Adj :=
  instDecidableRelExtremalUnderlyingGraph r s

@[simp] theorem not_adj_extremalGraph_inl_inl (r s : ℕ) (i i' : Fin r) :
    ¬ (extremalGraph r s).graph.Adj (.inl i) (.inl i') := not_false
@[simp] theorem not_adj_extremalGraph_inr_inr (r s : ℕ) (j j' : Fin s) :
    ¬ (extremalGraph r s).graph.Adj (.inr j) (.inr j') := not_false
@[simp, grind =] theorem adj_extremalGraph_inl_inr_iff (r s : ℕ) (i : Fin r) (j : Fin s) :
    (extremalGraph r s).graph.Adj (.inl i) (.inr j) ↔
      ((1 ≤ i.val ∧ 1 ≤ j.val ∧ ¬ (i.val = 1 ∧ j.val = 1)) ∨
        (i.val = 0 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) := Iff.rfl
@[simp, grind =] theorem adj_extremalGraph_inr_inl_iff (r s : ℕ) (j : Fin s) (i : Fin r) :
    (extremalGraph r s).graph.Adj (.inr j) (.inl i) ↔
      ((1 ≤ i.val ∧ 1 ≤ j.val ∧ ¬ (i.val = 1 ∧ j.val = 1)) ∨
        (i.val = 0 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) := Iff.rfl
@[simp, grind =] theorem edgeSign_extremalGraph_inl_inr (r s : ℕ) {i : Fin r} {j : Fin s}
    (h : (extremalGraph r s).graph.Adj (.inl i) (.inr j)) :
    (extremalGraph r s).edgeSign h = if i.val = 0 ∧ j.val = 0 then -1 else 1 := rfl
@[simp, grind =] theorem edgeSign_extremalGraph_inr_inl (r s : ℕ) {j : Fin s} {i : Fin r}
    (h : (extremalGraph r s).graph.Adj (.inr j) (.inl i)) :
    (extremalGraph r s).edgeSign h = if i.val = 0 ∧ j.val = 0 then -1 else 1 := rfl

/-- Characterization of the unique negative edge (`i.val = 0` and `j.val = 0`) of
`extremalGraph r s`. -/
theorem isNegEdge_extremalGraph_iff (r s : ℕ) (x y : Fin r ⊕ Fin s) :
    (extremalGraph r s).IsNegEdge x y ↔
      ∃ (i : Fin r) (j : Fin s), i.val = 0 ∧ j.val = 0 ∧
        ((x = .inl i ∧ y = .inr j) ∨ (x = .inr j ∧ y = .inl i)) := by
  cases x with
  | inl i =>
    cases y with
    | inl _ => simp [SignedSimpleGraph.isNegEdge_def]
    | inr j =>
      simp only [SignedSimpleGraph.isNegEdge_def, edgeSign_extremalGraph_inl_inr]
      refine ⟨fun ⟨_, hs⟩ ↦ ?_, ?_⟩
      · by_cases h0 : i.val = 0 ∧ j.val = 0
        · exact ⟨i, j, h0.1, h0.2, Or.inl ⟨rfl, rfl⟩⟩
        · simp [h0] at hs
      · rintro ⟨i', j', hi', hj', (⟨h1, h2⟩ | ⟨h1, _⟩)⟩
        · injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'
          exact ⟨by simp [hi', hj'], by simp [hi', hj']⟩
        · cases h1
  | inr j =>
    cases y with
    | inr _ => simp [SignedSimpleGraph.isNegEdge_def]
    | inl i =>
      simp only [SignedSimpleGraph.isNegEdge_def, edgeSign_extremalGraph_inr_inl]
      refine ⟨fun ⟨_, hs⟩ ↦ ?_, ?_⟩
      · by_cases h0 : i.val = 0 ∧ j.val = 0
        · exact ⟨i, j, h0.1, h0.2, Or.inr ⟨rfl, rfl⟩⟩
        · simp [h0] at hs
      · rintro ⟨i', j', hi', hj', (⟨h1, _⟩ | ⟨h1, h2⟩)⟩
        · cases h1
        · injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'
          exact ⟨by simp [hi', hj'], by simp [hi', hj']⟩

/-- `extremalGraph r s` has bipartite sizes `(r, s)`. -/
theorem hasBipartiteSizes_extremalGraph (r s : ℕ) :
    (extremalGraph r s).HasBipartiteSizes r s := by
  rw [SignedSimpleGraph.hasBipartiteSizes_iff_finset_union]
  let X : Finset (Fin r ⊕ Fin s) := Finset.univ.map Function.Embedding.inl
  let Y : Finset (Fin r ⊕ Fin s) := Finset.univ.map Function.Embedding.inr
  have hd : Disjoint X Y := Finset.disjoint_left.mpr fun x hxX hxY ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hxX
    obtain ⟨j, -, h⟩ := Finset.mem_map.mp hxY; cases h
  refine ⟨X, Y, hd, ?_, by simp [X], by simp [Y], Finset.disjoint_coe.mpr hd, fun x y hadj ↦ ?_⟩
  · ext x; cases x <;> simp [X, Y]
  · cases x <;> cases y
    · exact (not_adj_extremalGraph_inl_inl r s _ _ hadj).elim
    · exact Or.inl ⟨by simp [X], by simp [Y]⟩
    · exact Or.inr ⟨by simp [Y], by simp [X]⟩
    · exact (not_adj_extremalGraph_inr_inr r s _ _ hadj).elim

theorem mapEquiv_sumComm_extremalGraph (r s : ℕ) :
    (extremalGraph r s).mapEquiv (Equiv.sumComm (Fin r) (Fin s)) = extremalGraph s r := by
  refine SignedSimpleGraph.ext_adj_isNegEdge (fun x y ↦ ?_) (fun x y ↦ ?_)
  · cases x with
    | inl j =>
      cases y with
      | inl _ => simp
      | inr i =>
        change extremalBipartiteRel i j ↔ extremalBipartiteRel j i
        exact extremalBipartiteRel_comm i j
    | inr i =>
      cases y with
      | inl j =>
        change extremalBipartiteRel i j ↔ extremalBipartiteRel j i
        exact extremalBipartiteRel_comm i j
      | inr _ => simp
  · rw [SignedSimpleGraph.isNegEdge_mapEquiv_iff, isNegEdge_extremalGraph_iff,
      isNegEdge_extremalGraph_iff]
    cases x with
    | inl j =>
      cases y with
      | inl _ => simp
      | inr i =>
        simp only [Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, false_or]
        exact ⟨fun ⟨a, b, ha, hb, h1, h2⟩ ↦ ⟨b, a, hb, ha, h1, h2⟩,
          fun ⟨b, a, hb, ha, h1, h2⟩ ↦ ⟨a, b, ha, hb, h1, h2⟩⟩
    | inr i =>
      cases y with
      | inl j =>
        simp only [Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, false_or]
        exact ⟨fun ⟨a, b, ha, hb, h1, h2⟩ ↦ ⟨b, a, hb, ha, h1, h2⟩,
          fun ⟨b, a, hb, ha, h1, h2⟩ ↦ ⟨a, b, ha, hb, h1, h2⟩⟩
      | inr _ => simp

theorem isSwitchingIso_extremalGraph_symm (r s : ℕ) :
    (extremalGraph r s).IsSwitchingIso (extremalGraph s r) :=
  SignedSimpleGraph.IsIso.isSwitchingIso ⟨Equiv.sumComm (Fin r) (Fin s),
    mapEquiv_sumComm_extremalGraph r s⟩

/-- When `3 ≤ r` and `3 ≤ s`, `extremalGraph r s` is unbalanced. -/
theorem isUnbalanced_extremalGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (extremalGraph r s).IsUnbalanced := by
  let i₀ : Fin r := ⟨0, by omega⟩; let i₁ : Fin r := ⟨1, by omega⟩; let i₂ : Fin r := ⟨2, by omega⟩
  let j₀ : Fin s := ⟨0, by omega⟩; let j₁ : Fin s := ⟨1, by omega⟩; let j₂ : Fin s := ⟨2, by omega⟩
  have h0 : (extremalGraph r s).graph.Adj (.inl i₀) (.inr j₀) := by simp [i₀, j₀]
  have h1 : (extremalGraph r s).graph.Adj (.inr j₀) (.inl i₁) := by simp [j₀, i₁]
  have h2 : (extremalGraph r s).graph.Adj (.inl i₁) (.inr j₂) := by simp [i₁, j₂]
  have h3 : (extremalGraph r s).graph.Adj (.inr j₂) (.inl i₂) := by simp [j₂, i₂]
  have h4 : (extremalGraph r s).graph.Adj (.inl i₂) (.inr j₁) := by simp [i₂, j₁]
  have h5 : (extremalGraph r s).graph.Adj (.inr j₁) (.inl i₀) := by simp [j₁, i₀]
  let p : (extremalGraph r s).graph.Walk (.inr j₀) (.inl i₀) :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))
  have hp_path : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]; simp [p, i₀, i₁, i₂, j₀, j₁, j₂, Fin.ext_iff]
  have hnot_mem : s(Sum.inl i₀, Sum.inr j₀) ∉ p.edges := by
    simp [p, i₀, i₁, i₂, j₀, j₁, j₂, Sym2.eq, Sym2.rel_iff', Fin.ext_iff]
  have hsign : (SimpleGraph.Walk.cons h0 p).sign (extremalGraph r s).sign = -1 := by
    simp only [p, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one,
      ← SignedSimpleGraph.edgeSign_def, edgeSign_extremalGraph_inl_inr,
      edgeSign_extremalGraph_inr_inl]
    simp [i₀, i₁, i₂, j₀, j₁, j₂]
  exact ⟨.inl i₀, .cons h0 p, (p.cons_isCycle_iff h0).mpr ⟨hp_path, hnot_mem⟩, hsign⟩

private lemma not_extremalGraph_neg_four_cycle_aux {r s : ℕ} {i₀ i₂ : Fin r} {j₀ j₂ : Fin s}
    (hi₀ : i₀.val = 0) (hj₀ : j₀.val = 0) (hi : i₀ ≠ i₂) (hj : j₀ ≠ j₂)
    (h₁ : (extremalGraph r s).graph.Adj (.inr j₀) (.inl i₂))
    (h₂ : (extremalGraph r s).graph.Adj (.inl i₂) (.inr j₂))
    (h₃ : (extremalGraph r s).graph.Adj (.inr j₂) (.inl i₀)) : False := by
  have hi₂_ne0 : i₂.val ≠ 0 := fun h ↦ hi (Fin.ext (hi₀.trans h.symm))
  have hj₂_ne0 : j₂.val ≠ 0 := fun h ↦ hj (Fin.ext (hj₀.trans h.symm))
  rw [adj_extremalGraph_inr_inl_iff] at h₁ h₃; rw [adj_extremalGraph_inl_inr_iff] at h₂; omega

/-- `extremalGraph r s` contains no negative 4-cycle ($C_4^-$) for all `r, s : ℕ`. -/
theorem isNegC4Free_extremalGraph (r s : ℕ) : (extremalGraph r s).IsNegC4Free := by
  rw [SignedSimpleGraph.isNegC4Free_def, SignedSimpleGraph.hasNegCycleOfLength_four_iff]
  rintro ⟨v₀, v₁, v₂, v₃, h₀₁, h₁₂, h₂₃, h₃₀, hv₀₂, hv₁₃, hprod⟩
  have hhas_neg :
      (extremalGraph r s).IsNegEdge v₀ v₁ ∨ (extremalGraph r s).IsNegEdge v₁ v₂ ∨
      (extremalGraph r s).IsNegEdge v₂ v₃ ∨ (extremalGraph r s).IsNegEdge v₃ v₀ := by
    by_contra hnone; push Not at hnone
    have hs₁ := ((extremalGraph r s).isPosEdge_iff_adj_and_not_isNegEdge v₀ v₁).mpr
      ⟨h₀₁, hnone.1⟩ |>.2
    have hs₂ := ((extremalGraph r s).isPosEdge_iff_adj_and_not_isNegEdge v₁ v₂).mpr
      ⟨h₁₂, hnone.2.1⟩ |>.2
    have hs₃ := ((extremalGraph r s).isPosEdge_iff_adj_and_not_isNegEdge v₂ v₃).mpr
      ⟨h₂₃, hnone.2.2.1⟩ |>.2
    have hs₄ := ((extremalGraph r s).isPosEdge_iff_adj_and_not_isNegEdge v₃ v₀).mpr
      ⟨h₃₀, hnone.2.2.2⟩ |>.2
    rw [hs₁, hs₂, hs₃, hs₄] at hprod; exact absurd hprod (by decide)
  have check_edge : ∀ {a b c d : Fin r ⊕ Fin s}
      (_ : (extremalGraph r s).IsNegEdge a b) (_ : (extremalGraph r s).graph.Adj b c)
      (_ : (extremalGraph r s).graph.Adj c d) (_ : (extremalGraph r s).graph.Adj d a)
      (_ : a ≠ c) (_ : b ≠ d), False := by
    intro a b c d hab hbc hcd hda hac hbd
    obtain ⟨i₀, j₀, hi₀, hj₀, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ :=
      (isNegEdge_extremalGraph_iff r s a b).mp hab
    · subst ha; subst hb
      cases c with
      | inr _ => exact not_adj_extremalGraph_inr_inr r s _ _ hbc
      | inl i₂ =>
        cases d with
        | inl _ => exact not_adj_extremalGraph_inl_inl r s _ _ hcd
        | inr j₂ =>
          exact not_extremalGraph_neg_four_cycle_aux hi₀ hj₀
            (fun h ↦ hac (congrArg Sum.inl h)) (fun h ↦ hbd (congrArg Sum.inr h)) hbc hcd hda
    · subst ha; subst hb
      cases c with
      | inl _ => exact not_adj_extremalGraph_inl_inl r s _ _ hbc
      | inr j₂ =>
        cases d with
        | inr _ => exact not_adj_extremalGraph_inr_inr r s _ _ hcd
        | inl i₂ =>
          exact not_extremalGraph_neg_four_cycle_aux hi₀ hj₀
            (fun h ↦ hbd (congrArg Sum.inl h)) (fun h ↦ hac (congrArg Sum.inr h))
            hda.symm hcd.symm hbc.symm
  rcases hhas_neg with h | h | h | h
  · exact check_edge h h₁₂ h₂₃ h₃₀ hv₀₂ hv₁₃
  · exact check_edge h h₂₃ h₃₀ h₀₁ hv₁₃ hv₀₂.symm
  · exact check_edge h h₃₀ h₀₁ h₁₂ hv₀₂.symm hv₁₃.symm
  · exact check_edge h h₀₁ h₁₂ h₂₃ hv₁₃.symm hv₀₂

/-- Target spectral-radius bound function $f(r, s)$ for unbalanced signed $(r, s)$-bipartite
graphs containing no negative $C_4$. -/
noncomputable def extremalBound (r s : ℕ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) *
    (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2 +
      Real.sqrt ((((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 -
        4 * (2 * (s : ℝ) - 3) * (2 * (r : ℝ) - 3))))

theorem extremalBound_def (r s : ℕ) :
    extremalBound r s =
      Real.sqrt ((1 / 2 : ℝ) *
        (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2 +
          Real.sqrt ((((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 -
            4 * (2 * (s : ℝ) - 3) * (2 * (r : ℝ) - 3)))) := rfl

theorem extremalBound_symm (r s : ℕ) : extremalBound r s = extremalBound s r := by
  rw [extremalBound_def, extremalBound_def]; congr 1
  have hrad : (((r : ℝ) - 1) * ((s : ℝ) - 1) + 2) ^ 2 -
      4 * (2 * (s : ℝ) - 3) * (2 * (r : ℝ) - 3) =
      (((s : ℝ) - 1) * ((r : ℝ) - 1) + 2) ^ 2 -
      4 * (2 * (r : ℝ) - 3) * (2 * (s : ℝ) - 3) := by ring
  rw [hrad]; ring

@[simp, grind =] theorem extremalBound_three_three : extremalBound 3 3 = Real.sqrt 3 := by
  rw [extremalBound_def]; norm_num

/-- Target spectral-radius bound function for unbalanced signed bipartite graphs of fixed order
$n$ containing no negative $C_4$, splitting into even and odd $n$. -/
noncomputable def orderExtremalBound (n : ℕ) : ℝ :=
  if Even n then ((n : ℝ) - 6 + Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) + 6))) / 4
  else
    Real.sqrt ((((n : ℝ) ^ 2 - 4 * (n : ℝ) + 11) +
      Real.sqrt (((n : ℝ) ^ 2 - 4 * (n : ℝ) + 11) ^ 2 -
        64 * ((n : ℝ) - 2) * ((n : ℝ) - 4))) / 8)

theorem orderExtremalBound_def (n : ℕ) :
    orderExtremalBound n =
      if Even n then ((n : ℝ) - 6 + Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) + 6))) / 4
      else
        Real.sqrt ((((n : ℝ) ^ 2 - 4 * (n : ℝ) + 11) +
          Real.sqrt (((n : ℝ) ^ 2 - 4 * (n : ℝ) + 11) ^ 2 -
            64 * ((n : ℝ) - 2) * ((n : ℝ) - 4))) / 8) := rfl

theorem orderExtremalBound_of_even {n : ℕ} (h : Even n) :
    orderExtremalBound n = ((n : ℝ) - 6 + Real.sqrt (((n : ℝ) - 2) * ((n : ℝ) + 6))) / 4 := by
  rw [orderExtremalBound_def, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]

theorem orderExtremalBound_of_odd {n : ℕ} (h : Odd n) :
    orderExtremalBound n =
      Real.sqrt ((((n : ℝ) ^ 2 - 4 * (n : ℝ) + 11) +
        Real.sqrt (((n : ℝ) ^ 2 - 4 * (n : ℝ) + 11) ^ 2 -
          64 * ((n : ℝ) - 2) * ((n : ℝ) - 4))) / 8) := by
  rw [orderExtremalBound_def, ite_eq_right_iff.mpr fun hev ↦ (Nat.not_even_iff_odd.mpr h hev).elim]

/-- For every order `n ≥ 6`, `orderExtremalBound n = extremalBound (n / 2) ((n + 1) / 2)`. -/
theorem orderExtremalBound_eq_extremalBound {n : ℕ} (hn : 6 ≤ n) :
    orderExtremalBound n = extremalBound (n / 2) ((n + 1) / 2) := by
  rcases Nat.even_or_odd n with hev | hodd
  · rw [orderExtremalBound_of_even hev]; obtain ⟨k, rfl⟩ := hev
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
    rw [show (k + k) / 2 = k by omega, show (k + k + 1) / 2 = k by omega, extremalBound_def]
    have hrad_eq :
        (((k : ℝ) - 1) * ((k : ℝ) - 1) + 2) ^ 2 - 4 * (2 * (k : ℝ) - 3) * (2 * (k : ℝ) - 3) =
          ((k : ℝ) - 3) ^ 2 * (((k : ℝ) - 1) * ((k : ℝ) + 3)) := by ring
    have hsqrt_rad :
        Real.sqrt ((((k : ℝ) - 1) * ((k : ℝ) - 1) + 2) ^ 2 -
          4 * (2 * (k : ℝ) - 3) * (2 * (k : ℝ) - 3)) =
          ((k : ℝ) - 3) * Real.sqrt (((k : ℝ) - 1) * ((k : ℝ) + 3)) := by
      rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hsqrt_2k :
        Real.sqrt ((((k + k : ℕ) : ℝ) - 2) * (((k + k : ℕ) : ℝ) + 6)) =
          2 * Real.sqrt (((k : ℝ) - 1) * ((k : ℝ) + 3)) := by
      push_cast
      rw [show (k + k - 2 : ℝ) * (k + k + 6) = 2 ^ 2 * (((k : ℝ) - 1) * ((k : ℝ) + 3)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsqrt_rad, hsqrt_2k]
    set S := Real.sqrt (((k : ℝ) - 1) * ((k : ℝ) + 3))
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hlhs_nn : 0 ≤ (((k + k : ℕ) : ℝ) - 6 + 2 * S) / 4 := by push_cast; linarith
    symm; refine (Real.sqrt_eq_iff_eq_sq (by nlinarith) hlhs_nn).mpr ?_; push_cast
    have hS2 : S ^ 2 = ((k : ℝ) - 1) * ((k : ℝ) + 3) := Real.sq_sqrt (by nlinarith)
    calc (1 / 2 : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) - 1) + 2 + ((k : ℝ) - 3) * S)
        = (4 * ((k : ℝ) - 3) ^ 2 + 4 * (((k : ℝ) - 1) * ((k : ℝ) + 3)) +
            8 * ((k : ℝ) - 3) * S) / 16 := by ring
      _ = (4 * ((k : ℝ) - 3) ^ 2 + 4 * S ^ 2 + 8 * ((k : ℝ) - 3) * S) / 16 := by rw [← hS2]
      _ = (((k : ℝ) + (k : ℝ) - 6 + 2 * S) / 4) ^ 2 := by ring
  · rw [orderExtremalBound_of_odd hodd]; obtain ⟨k, rfl⟩ := hodd
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      extremalBound_def]
    congr 1; push_cast
    have hrad :
        ((2 * (k : ℝ) + 1) ^ 2 - 4 * (2 * (k : ℝ) + 1) + 11) ^ 2 -
          64 * (2 * (k : ℝ) + 1 - 2) * (2 * (k : ℝ) + 1 - 4) =
          4 ^ 2 * ((((k : ℝ) - 1) * ((k : ℝ) + 1 - 1) + 2) ^ 2 -
            4 * (2 * ((k : ℝ) + 1) - 3) * (2 * (k : ℝ) - 3)) := by ring
    rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring

end Papers.arxiv_2604_14673
