/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Geelen, "OpenAI's proof of the Cycle
   Double Cover Theorem", arXiv:2607.15399 (v1), https://arxiv.org/abs/2607.15399v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15399.EdgeBicolouring

/-!
# Cubic Uncontraction Reduction for Cycle Double Covers

This module formalizes the Section 2 reduction of the Cycle Double Cover Theorem from arbitrary
finite bridgeless multigraphs to finite loopless bridgeless cubic multigraphs via explicit
loop removal and vertex-cycle uncontraction, following Jim Geelen's notes *OpenAI's proof of
the Cycle Double Cover Theorem* (`arXiv:2607.15399`, `v1`).

1. **Bridgelessness and cubic looplessness**:
   - `forall_not_isBridge_iff_forall_ncard_edgeCut_ne_one`: a multigraph is bridgeless if and
     only if no edge cut has cardinality `1`.
   - `loopless_of_cubic_of_forall_not_isBridge`: every finite-edge bridgeless cubic multigraph
     is automatically loopless.
2. **Loop deletion (`looplessCore`)**:
   - Deleting all loops preserves bridgelessness and lifts cycle double covers back to `G` by
     covering each loop twice with its length-1 cycle.
3. **Geometric cubic uncontraction (`cubicBlowup`)**:
   - Replacing each active vertex `v` of degree `d_v ≥ 2` by a `d_v`-cycle of incident ports
     `(v, e)` linked via `finRotate` yields a finite loopless bridgeless 3-regular multigraph
     from which any edge-bicolouring (or cycle double cover) descends to `G`.

## Main declarations

* `Papers.arxiv_2607_15399.forall_not_isBridge_iff_forall_ncard_edgeCut_ne_one`,
  `Papers.arxiv_2607_15399.loopless_of_cubic_of_forall_not_isBridge`.
* `Papers.arxiv_2607_15399.looplessCore`, `Papers.arxiv_2607_15399.looplessCore_def`,
  `Papers.arxiv_2607_15399.looplessCore_loopless`,
  `Papers.arxiv_2607_15399.looplessCore_not_isBridge`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_of_looplessCore`.
* `Papers.arxiv_2607_15399.cubicBlowup`,
  `Papers.arxiv_2607_15399.cubicBlowup_loopless`,
  `Papers.arxiv_2607_15399.cubicBlowup_degree_eq_three`,
  `Papers.arxiv_2607_15399.cubicBlowup_not_isBridge`,
  `Papers.arxiv_2607_15399.hasEdgeBicolouring_of_cubicBlowup`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_of_cubicBlowup`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_of_cubicBlowup_looplessCore`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_of_hasEdgeBicolouring_cubicBlowup_looplessCore`,
  `Papers.arxiv_2607_15399.cubicBlowup_banana_bool_fin2`.

## Source correspondence

Source file: `cycle_double_cover.tex`:

* Section 2, line 83 (reduction of the Cycle Double Cover Theorem to cubic graphs by
  uncontracting edges): `looplessCore`, `hasCycleDoubleCover_of_looplessCore`, `cubicBlowup`,
  `cubicBlowup_loopless`, `cubicBlowup_degree_eq_three`, `cubicBlowup_not_isBridge`,
  `hasEdgeBicolouring_of_cubicBlowup`, `hasCycleDoubleCover_of_cubicBlowup_looplessCore`,
  `hasCycleDoubleCover_of_hasEdgeBicolouring_cubicBlowup_looplessCore`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15399

open Set Function
open scoped Graph Sym2

universe u v

/-! ### Bridgelessness, Cubic Looplessness, and Loop Deletion (`looplessCore`) -/

section BridgelessAndLooplessCore

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem edgeCut_singleton_eq_incidenceSet_sdiff_loopSet (G : Graph α β) (v : α) :
    G.edgeCut {v} = G.incidenceSet v \ G.loopSet v := by
  ext e
  simp only [Graph.mem_edgeCut_iff, mem_singleton_iff, mem_sdiff, Graph.mem_incidenceSet,
    Graph.mem_loopSet]
  refine ⟨?_, fun ⟨⟨y, hvy⟩, hnloop⟩ ↦ ⟨v, y, hvy, rfl, fun hyv ↦ hnloop (hyv ▸ hvy)⟩⟩
  rintro ⟨x, y, hxy, rfl, hy⟩
  exact ⟨⟨y, hxy⟩, fun hloop ↦ hy (hxy.right_unique hloop)⟩

/-- A multigraph `G` has no bridges if and only if no edge cut `G.edgeCut S` has cardinality `1`.
-/
theorem forall_not_isBridge_iff_forall_ncard_edgeCut_ne_one :
    (∀ e, ¬ G.IsBridge e) ↔ ∀ S : Set α, (G.edgeCut S).ncard ≠ 1 := by
  refine ⟨fun hbr S h1 ↦ ?_, fun hcut e hb ↦ ?_⟩
  · obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
    exact hbr e (Graph.isEdgeCut_iff.mpr ⟨S, he⟩)
  · obtain ⟨S, hS⟩ := Graph.isEdgeCut_iff.mp hb.isEdgeCut_singleton
    exact hcut S (hS.symm ▸ Set.ncard_singleton e)

/-- Every finite-edge bridgeless cubic multigraph is loopless: a loop at `v` contributes `2` to
`G.degree v = 3`, forcing the single remaining incident edge at `v` to form a singleton cut
`G.edgeCut {v}` and hence a bridge. -/
theorem loopless_of_cubic_of_forall_not_isBridge [Finite E(G)]
    (hcub : ∀ v ∈ V(G), G.degree v = 3) (hbr : ∀ e, ¬ G.IsBridge e) : G.Loopless where
  not_isLoopAt e v hloop := by
    have hdeg : G.degree v = 3 := hcub v hloop.vertex_mem
    rw [G.degree_eq_nonloopIncidenceCount_add_two_mul (G.finite_incidenceSet v)] at hdeg
    have hpos : 0 < (G.loopSet v).ncard :=
      (Set.ncard_pos (G.finite_loopSet v)).mpr ⟨e, hloop⟩
    have hnonloop : G.nonloopIncidenceCount v = 1 := by omega
    rw [G.nonloopIncidenceCount_def,
      ← edgeCut_singleton_eq_incidenceSet_sdiff_loopSet] at hnonloop
    exact forall_not_isBridge_iff_forall_ncard_edgeCut_ne_one.mp hbr {v} hnonloop

variable (G) in
/-- The spanning loopless core obtained from `G` by deleting all loop edges. -/
def looplessCore : Graph α β :=
  G.deleteEdges {e ∈ E(G) | ∃ v, G.IsLoopAt e v}

variable (G) in
theorem looplessCore_def :
    looplessCore G = G.deleteEdges {e ∈ E(G) | ∃ v, G.IsLoopAt e v} := (rfl)

@[simp, grind =]
theorem vertexSet_looplessCore (G : Graph α β) : V(looplessCore G) = V(G) :=
  Graph.vertexSet_deleteEdges ..

/-- `looplessCore G` is a subgraph of `G`. -/
theorem looplessCore_le (G : Graph α β) : looplessCore G ≤ G := Graph.deleteEdges_le

/-- Finiteness of `V(G)` transfers to `V(looplessCore G)`. -/
scoped instance instFiniteVertexSetLooplessCore [Finite V(G)] : Finite V(looplessCore G) := by
  rw [vertexSet_looplessCore]; infer_instance

/-- Finiteness of `E(G)` transfers to `E(looplessCore G)`. -/
scoped instance instFiniteEdgeSetLooplessCore [Finite E(G)] : Finite E(looplessCore G) :=
  (Set.toFinite E(G)).subset (looplessCore_le G).edgeSet_mono

/-- Deleting all loops yields a loopless multigraph. -/
theorem looplessCore_loopless (G : Graph α β) : (looplessCore G).Loopless where
  not_isLoopAt e v h := by
    rw [looplessCore_def, Graph.deleteEdges_isLoopAt] at h; exact h.2 ⟨h.1.edge_mem, v, h.1⟩

/-- Scoped typeclass instance registering `(looplessCore G).Loopless`. -/
scoped instance instLooplessLooplessCore (G : Graph α β) : (looplessCore G).Loopless :=
  looplessCore_loopless G

/-- Removing loops leaves every edge cut unchanged. -/
@[simp]
theorem edgeCut_looplessCore (G : Graph α β) (S : Set α) :
    (looplessCore G).edgeCut S = G.edgeCut S := by
  rw [looplessCore_def, G.edgeCut_deleteEdges]
  exact sdiff_eq_left.mpr <| disjoint_left.mpr fun _ he ⟨_, _, hv⟩ ↦ hv.notMem_edgeCut he

/-- Deleting all loops from a bridgeless multigraph preserves bridgelessness. -/
theorem looplessCore_not_isBridge (hbr : ∀ e, ¬ G.IsBridge e) :
    ∀ e, ¬ (looplessCore G).IsBridge e := by
  rw [forall_not_isBridge_iff_forall_ncard_edgeCut_ne_one]
  intro S; rw [edgeCut_looplessCore]
  exact forall_not_isBridge_iff_forall_ncard_edgeCut_ne_one.mp hbr S

/-- Any cycle double cover of `looplessCore G` extends to a cycle double cover of `G` by adjoining
two copies of the length-1 cycle at `v` for each loop `e` of `G`. -/
theorem hasCycleDoubleCover_of_looplessCore [Finite E(G)]
    (h : HasCycleDoubleCover (looplessCore G)) : HasCycleDoubleCover G := by
  classical
  obtain ⟨ι₀, _, base₀, cyc₀, hcyc₀, hcov₀⟩ := (hasCycleDoubleCover_iff _).mp h
  let L : Set β := {e ∈ E(G) | ∃ v, G.IsLoopAt e v}
  have hL_fin : L.Finite := (Set.toFinite E(G)).subset fun _ he ↦ he.1
  let _ : Fintype L := hL_fin.fintype
  let vLoop : L → α := fun ℓ ↦ ℓ.2.2.choose
  have hvLoop : ∀ ℓ : L, G.IsLoopAt ℓ.1 (vLoop ℓ) := fun ℓ ↦ ℓ.2.2.choose_spec
  let ι₁ := ι₀ ⊕ (L × Fin 2)
  let base₁ : ι₁ → α := Sum.elim base₀ (fun p ↦ vLoop p.1)
  let cyc₁ : ∀ j : ι₁, G.Walk (base₁ j) (base₁ j) := fun j ↦
    match j with
    | .inl i => (cyc₀ i).mapLe (looplessCore_le G)
    | .inr p => (hvLoop p.1).toWalk
  have hcyc₁ : ∀ j : ι₁, (cyc₁ j).IsCycle := fun j ↦
    match j with
    | .inl i => (Graph.Walk.isCycle_mapLe (looplessCore_le G) (cyc₀ i)).mpr (hcyc₀ i)
    | .inr p => (hvLoop p.1).isCycle_toWalk
  have hedges_inl (i : ι₀) : (cyc₁ (.inl i)).edges = (cyc₀ i).edges :=
    Graph.Walk.edges_mapLe_eq_edges (looplessCore_le G) (cyc₀ i)
  have hedges_inr (p : L × Fin 2) : (cyc₁ (.inr p)).edges = [p.1.1] :=
    (hvLoop p.1).edges_toWalk
  refine hasCycleDoubleCover_of_finite base₁ cyc₁ hcyc₁ fun e he ↦ ?_
  by_cases heL : e ∈ L
  · have hnot_inl (i : ι₀) : e ∉ (cyc₁ (.inl i)).edges := fun hm ↦ by
      have heCore : e ∈ E(looplessCore G) :=
        (cyc₀ i).edges_subset_edgeSet ((hedges_inl i) ▸ hm)
      rw [looplessCore_def, Graph.edgeSet_deleteEdges] at heCore
      exact heCore.2 heL
    let eqv : {j : ι₁ // e ∈ (cyc₁ j).edges} ≃ Fin 2 :=
      { toFun := fun ⟨j, hj⟩ ↦ match j with
          | .inl i => absurd hj (hnot_inl i)
          | .inr (_, b) => b
        invFun := fun b ↦ ⟨.inr (⟨e, heL⟩, b), by rw [hedges_inr]; simp⟩
        left_inv := fun ⟨j, hj⟩ ↦ by
          rcases j with i | ⟨ℓ, b⟩
          · exact absurd hj (hnot_inl i)
          · rw [hedges_inr, List.mem_singleton] at hj
            have hℓ : ℓ = ⟨e, heL⟩ := Subtype.ext hj.symm
            subst hℓ; rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eqv, Nat.card_fin]
  · have hnot_inr (p : L × Fin 2) : e ∉ (cyc₁ (.inr p)).edges := by
      rw [hedges_inr, List.mem_singleton]; rintro rfl; exact heL p.1.2
    have heCore : e ∈ E(looplessCore G) := by
      rw [looplessCore_def, Graph.edgeSet_deleteEdges]; exact ⟨he, heL⟩
    let eqv : {j : ι₁ // e ∈ (cyc₁ j).edges} ≃ {i : ι₀ // e ∈ (cyc₀ i).edges} :=
      { toFun := fun ⟨j, hj⟩ ↦ match j with
          | .inl i => ⟨i, (hedges_inl i) ▸ hj⟩
          | .inr p => absurd hj (hnot_inr p)
        invFun := fun ⟨i, hi⟩ ↦ ⟨.inl i, (hedges_inl i).symm ▸ hi⟩
        left_inv := fun ⟨j, hj⟩ ↦ by
          rcases j with _ | p
          · rfl
          · exact absurd hj (hnot_inr p)
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr eqv).trans (hcov₀ e heCore)

end BridgelessAndLooplessCore

/-! ### Explicit Vertex-Cycle Uncontraction (`cubicBlowup`) -/

section CubicBlowup

variable {α : Type u} {β : Type v}

private theorem finRotate_ne_self_of_two_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    finRotate n i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro heq
  have hval : (finRotate (m + 1) i : ℕ) = (i : ℕ) := congrArg Fin.val heq
  rw [coe_finRotate] at hval
  split_ifs at hval with hlast
  · rw [hlast, Fin.val_last] at hval; omega
  · omega

private theorem finRotate_exists_iterate_eq {n : ℕ} (i j : Fin n) :
    ∃ t : ℕ, ((finRotate n)^[t]) i = j := by
  have _ : NeZero n := i.neZero
  exact ⟨(j - i : Fin n).1, by rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel]⟩

private theorem finRotate_exists_crossing {n : ℕ} {P : Fin n → Prop} {i j : Fin n}
    (hi : P i) (hj : ¬ P j) : ∃ a : Fin n, P a ∧ ¬ P (finRotate n a) := by
  obtain ⟨t, rfl⟩ := finRotate_exists_iterate_eq i j
  induction t generalizing i with
  | zero => exact absurd hi hj
  | succ t ih =>
    rw [Function.iterate_succ_apply] at hj
    exact (em (P (finRotate n i))).elim (fun hnext ↦ ih hnext hj) fun hnext ↦ ⟨i, hi, hnext⟩

private noncomputable def nextPort (G : Graph α β) (v : α) :
    G.incidenceSet v ≃ G.incidenceSet v := by
  classical
  exact if hfin : (G.incidenceSet v).Finite then
    let _ : Fintype (G.incidenceSet v) := hfin.fintype
    let σ := Fintype.equivFin (G.incidenceSet v)
    σ.trans ((finRotate (Fintype.card (G.incidenceSet v))).trans σ.symm)
  else Equiv.refl _

private noncomputable def nextPortPair (G : Graph α β) (r : α × β) (hr : G.Inc r.2 r.1) : α × β :=
  (r.1, (nextPort G r.1 ⟨r.2, hr⟩).1)

/-- Explicit geometric uncontraction of `G` replacing each active vertex `v` of degree `d_v` by a
`d_v`-cycle of incident-edge ports `(v, e)` (`G.Inc e v`) linked cyclically by `finRotate`, while
each original edge `e` links its endpoint ports `(u, e)` and `(w, e)`. On any finite-edge loopless
bridgeless multigraph, every active vertex has `d_v ≥ 2` (yielding two parallel gadget edges when
`d_v = 2`), so `cubicBlowup G` is finite, loopless, bridgeless, and 3-regular. -/
noncomputable def cubicBlowup (G : Graph α β) : Graph (α × β) (β ⊕ (α × β)) where
  vertexSet := {p : α × β | G.Inc p.2 p.1}
  edgeSet := (Sum.inl '' E(G)) ∪ (Sum.inr '' {p : α × β | G.Inc p.2 p.1})
  IsLink o p q := match o with
    | .inl e => p.2 = e ∧ q.2 = e ∧ G.IsLink e p.1 q.1
    | .inr r => ∃ hr : G.Inc r.2 r.1,
        (p = r ∧ q = nextPortPair G r hr) ∨ (p = nextPortPair G r hr ∧ q = r)
  isLink_symm o _ := match o with
    | .inl _ => { symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩ }
    | .inr _ =>
      { symm _ _ := fun ⟨hr, hpq⟩ ↦
          ⟨hr, hpq.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩)⟩ }
  eq_or_eq_of_isLink_of_isLink o := match o with
    | .inl _ => fun {_ _ _ _} hpq hvw ↦
        (hpq.2.2.left_eq_or_eq hvw.2.2).elim
          (fun h1 ↦ .inl (Prod.ext h1 (hpq.1.trans hvw.1.symm)))
          (fun h1 ↦ .inr (Prod.ext h1 (hpq.1.trans hvw.2.1.symm)))
    | .inr _ => by
        rintro p q v w ⟨_, hpq⟩ ⟨_, hvw⟩
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp
  edge_mem_iff_exists_isLink o := match o with
    | .inl e => by
        simp only [mem_union, mem_image, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
          or_false]
        refine ⟨?_, fun ⟨_, _, _, _, h⟩ ↦ ⟨e, h.edge_mem, rfl⟩⟩
        rintro ⟨_, he, heq⟩
        cases heq
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
        exact ⟨(x, e), (y, e), rfl, rfl, hxy⟩
    | .inr r => by
        simp only [mem_union, mem_image, Sum.inr.injEq, reduceCtorEq, and_false, exists_false,
          false_or, mem_ofPred_eq]
        refine ⟨?_, fun ⟨_, _, hr, _⟩ ↦ ⟨r, hr, rfl⟩⟩
        rintro ⟨_, hr, heq⟩
        cases heq
        exact ⟨r, nextPortPair G r hr, hr, .inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink o := match o with
    | .inl _ => by
        rintro ⟨x, f⟩ _ ⟨rfl, _, h⟩
        exact h.inc_left
    | .inr _ => by
        rintro p q ⟨hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hr
        · exact (nextPort G q.1 ⟨q.2, hr⟩).2

variable {G : Graph α β}

/-- The vertex set of `cubicBlowup G` consists of all incident vertex-edge pairs `(v, e)` with
`G.Inc e v`. -/
@[simp, grind =]
theorem vertexSet_cubicBlowup (G : Graph α β) :
    V(cubicBlowup G) = {p : α × β | G.Inc p.2 p.1} := by unfold cubicBlowup; rfl

/-- The edge set of `cubicBlowup G` is the disjoint union of original edges `Sum.inl '' E(G)` and
cycle gadget edges `Sum.inr '' {p | G.Inc p.2 p.1}`. -/
@[simp, grind =]
theorem edgeSet_cubicBlowup (G : Graph α β) :
    E(cubicBlowup G) = (Sum.inl '' E(G)) ∪ (Sum.inr '' {p : α × β | G.Inc p.2 p.1}) := by
  unfold cubicBlowup; rfl

/-- Membership characterization for `V(cubicBlowup G)`. -/
theorem mem_vertexSet_cubicBlowup {p : α × β} :
    p ∈ V(cubicBlowup G) ↔ G.Inc p.2 p.1 := by rw [vertexSet_cubicBlowup]; rfl

private theorem cubicBlowup_isLink_inl {e : β} {p q : α × β} :
    (cubicBlowup G).IsLink (.inl e) p q ↔ p.2 = e ∧ q.2 = e ∧ G.IsLink e p.1 q.1 := by
  unfold cubicBlowup; rfl

private theorem cubicBlowup_isLink_inr {r p q : α × β} :
    (cubicBlowup G).IsLink (.inr r) p q ↔
      ∃ hr : G.Inc r.2 r.1,
        (p = r ∧ q = nextPortPair G r hr) ∨ (p = nextPortPair G r hr ∧ q = r) := by
  unfold cubicBlowup; rfl

/-- Finiteness of `E(G)` implies finiteness of `V(cubicBlowup G)`, since each actual edge has at
most two incident vertices. -/
scoped instance instFiniteVertexSetCubicBlowup [Finite E(G)] : Finite V(cubicBlowup G) := by
  classical
  cases nonempty_fintype E(G)
  have hsub : V(cubicBlowup G) ⊆
      ⋃ e : E(G), (fun x ↦ (x, e.1)) '' {x : α | G.Inc e.1 x} := by
    rintro ⟨x, e⟩ hinc
    rw [mem_vertexSet_cubicBlowup] at hinc
    exact mem_iUnion.mpr ⟨⟨e, hinc.edge_mem⟩, x, hinc, rfl⟩
  refine (Set.finite_iUnion fun e : E(G) ↦ ?_).subset hsub |>.to_subtype
  obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet e.2
  have hpair : {x : α | G.Inc e.1 x} ⊆ {u, w} := fun x hx ↦ hx.eq_or_eq_of_isLink huw
  exact ((Set.finite_singleton w).insert u |>.subset hpair).image _

/-- Finiteness of `E(G)` implies finiteness of `E(cubicBlowup G)`. -/
scoped instance instFiniteEdgeSetCubicBlowup [Finite E(G)] : Finite E(cubicBlowup G) := by
  have hfinV : {p : α × β | G.Inc p.2 p.1}.Finite := by
    rw [← vertexSet_cubicBlowup]
    exact Set.toFinite V(cubicBlowup G)
  rw [edgeSet_cubicBlowup]
  exact (((Set.toFinite E(G)).image Sum.inl).union (hfinV.image Sum.inr)).to_subtype

private theorem two_le_ncard_incidenceSet_of_loopless_of_not_isBridge [Finite E(G)]
    (hloop : G.Loopless) (hbr : ∀ e, ¬ G.IsBridge e) {v : α}
    (hv : (G.incidenceSet v).Nonempty) : 2 ≤ (G.incidenceSet v).ncard := by
  have _ : G.Loopless := hloop
  have hpos : 0 < (G.incidenceSet v).ncard := (Set.ncard_pos (G.finite_incidenceSet v)).mpr hv
  have hcut : (G.edgeCut {v}).ncard = (G.incidenceSet v).ncard := by
    rw [edgeCut_singleton_eq_incidenceSet_sdiff_loopSet, G.loopSet_eq_empty, sdiff_empty]
  have hne1 : (G.incidenceSet v).ncard ≠ 1 :=
    hcut ▸ forall_not_isBridge_iff_forall_ncard_edgeCut_ne_one.mp hbr {v}
  omega

private theorem nextPort_ne_self [Finite E(G)] (hloop : G.Loopless)
    (hbr : ∀ e, ¬ G.IsBridge e) {v : α} (x : G.incidenceSet v) :
    nextPort G v x ≠ x := by
  have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
  simp only [nextPort, hfin, ↓reduceDIte]
  let _ : Fintype (G.incidenceSet v) := hfin.fintype
  have h2 : 2 ≤ Fintype.card (G.incidenceSet v) := by
    rw [Set.fintypeCard_eq_ncard]
    exact two_le_ncard_incidenceSet_of_loopless_of_not_isBridge hloop hbr ⟨x.1, x.2⟩
  intro heq
  let σ := Fintype.equivFin (G.incidenceSet v)
  have hrot : finRotate (Fintype.card (G.incidenceSet v)) (σ x) = σ x := by
    simpa [σ] using congrArg σ heq
  exact finRotate_ne_self_of_two_le h2 (σ x) hrot

/-- For any finite-edge loopless bridgeless multigraph `G`, the uncontracted multigraph
`cubicBlowup G` is loopless. -/
theorem cubicBlowup_loopless [Finite E(G)] (hloop : G.Loopless)
    (hbr : ∀ e, ¬ G.IsBridge e) : (cubicBlowup G).Loopless where
  not_isLoopAt o p hp := by
    have _ : G.Loopless := hloop
    rw [← Graph.isLink_self_iff] at hp
    rcases o with e | r
    · rw [cubicBlowup_isLink_inl] at hp
      exact G.not_isLoopAt e p.1 hp.2.2
    · rw [cubicBlowup_isLink_inr] at hp
      obtain ⟨hr, ⟨rfl, heq⟩ | ⟨heq, rfl⟩⟩ := hp
      · exact nextPort_ne_self hloop hbr ⟨p.2, hr⟩ (Subtype.ext (Prod.mk.inj heq).2.symm)
      · exact nextPort_ne_self hloop hbr ⟨p.2, hr⟩ (Subtype.ext (Prod.mk.inj heq).2.symm)

/-- For any finite-edge loopless bridgeless multigraph `G`, every vertex of `cubicBlowup G` has
degree `3` (one incident original edge and two incident gadget edges on the port cycle). -/
theorem cubicBlowup_degree_eq_three [Finite E(G)] (hloop : G.Loopless)
    (hbr : ∀ e, ¬ G.IsBridge e) :
    ∀ x ∈ V(cubicBlowup G), (cubicBlowup G).degree x = 3 := by
  have _ : (cubicBlowup G).Loopless := cubicBlowup_loopless hloop hbr
  rintro ⟨v, e⟩ hve
  rw [mem_vertexSet_cubicBlowup] at hve
  let prev : G.incidenceSet v := (nextPort G v).symm ⟨e, hve⟩
  have hinc_set : (cubicBlowup G).incidenceSet (v, e) =
      {.inl e, .inr (v, e), .inr (v, prev.1)} := by
    ext o
    simp only [Graph.mem_incidenceSet, mem_insert_iff, mem_singleton_iff]
    rcases o with f | ⟨u, f⟩
    · simp only [Graph.Inc, cubicBlowup_isLink_inl, Sum.inl.injEq, reduceCtorEq, or_false]
      refine ⟨fun ⟨_, hf, _, _⟩ ↦ hf.symm, ?_⟩
      rintro rfl
      obtain ⟨w, hvw⟩ := hve
      exact ⟨(w, f), rfl, rfl, hvw⟩
    · simp only [Graph.Inc, cubicBlowup_isLink_inr, nextPortPair, reduceCtorEq, false_or,
        Sum.inr.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨q, hf, ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, hnext⟩, _⟩⟩
        · exact .inl ⟨rfl, rfl⟩
        · have hsub : nextPort G v ⟨f, hf⟩ = ⟨e, hve⟩ := Subtype.ext hnext.symm
          have hprev : (⟨f, hf⟩ : G.incidenceSet v) = prev :=
            (Equiv.eq_symm_apply (nextPort G v)).mpr hsub
          exact .inr ⟨rfl, congrArg Subtype.val hprev⟩
      · rintro (⟨hu, hf⟩ | ⟨hu, hf⟩)
        · subst u; subst f
          exact ⟨(v, (nextPort G v ⟨e, hve⟩).1), hve, .inl ⟨⟨rfl, rfl⟩, rfl⟩⟩
        · subst u; subst f
          refine ⟨(v, prev.1), prev.2, .inr ⟨⟨rfl, ?_⟩, rfl⟩⟩
          simp [prev]
  have hne_prev : e ≠ prev.1 := by
    intro heq
    have hsub : (⟨e, hve⟩ : G.incidenceSet v) = prev := Subtype.ext heq
    have hfix : nextPort G v ⟨e, hve⟩ = ⟨e, hve⟩ :=
      (Equiv.eq_symm_apply (nextPort G v)).mp hsub
    exact nextPort_ne_self hloop hbr ⟨e, hve⟩ hfix
  rw [(cubicBlowup G).degree_eq_incidenceCount, (cubicBlowup G).incidenceCount_def, hinc_set,
    Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp [hne_prev]), Set.ncard_singleton]

/-- For any finite-edge bridgeless multigraph `G`, the uncontracted multigraph `cubicBlowup G` is
bridgeless: any cut splitting a port fiber crosses at least two cycle gadget edges, while any cut
constant on every port fiber has the same cardinality as the induced cut in `G`. -/
theorem cubicBlowup_not_isBridge [Finite E(G)] (hbr : ∀ e, ¬ G.IsBridge e) :
    ∀ e, ¬ (cubicBlowup G).IsBridge e := by
  rw [forall_not_isBridge_iff_forall_ncard_edgeCut_ne_one]
  intro S
  by_cases hsplit : ∃ (v : α) (e₁ e₂ : G.incidenceSet v), (v, e₁.1) ∈ S ∧ (v, e₂.1) ∉ S
  · obtain ⟨v, e₁, e₂, he₁S, he₂S⟩ := hsplit
    have hfin : (G.incidenceSet v).Finite := G.finite_incidenceSet v
    let _ : Fintype (G.incidenceSet v) := hfin.fintype
    let σ := Fintype.equivFin (G.incidenceSet v)
    let n := Fintype.card (G.incidenceSet v)
    have hnext_eq (x : G.incidenceSet v) :
        nextPort G v x = σ.symm (finRotate n (σ x)) := by
      simp only [nextPort, hfin, ↓reduceDIte]
      rfl
    let P : Fin n → Prop := fun i ↦ (v, (σ.symm i).1) ∈ S
    have hi₁ : P (σ e₁) := by simpa [P] using he₁S
    have hi₂ : ¬ P (σ e₂) := by simpa [P] using he₂S
    obtain ⟨a, ha, hRa⟩ := finRotate_exists_crossing hi₁ hi₂
    obtain ⟨b, hb, hRb⟩ := finRotate_exists_crossing (P := fun i ↦ ¬ P i) hi₂
      (fun h ↦ h hi₁)
    rw [not_not] at hRb
    have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    let ea := σ.symm a
    let eb := σ.symm b
    have heab : ea.1 ≠ eb.1 := fun h ↦ hab (σ.symm.injective (Subtype.ext h))
    have ha_cut : Sum.inr (v, ea.1) ∈ (cubicBlowup G).edgeCut S :=
      Graph.mem_edgeCut_iff.mpr ⟨(v, ea.1), (v, (nextPort G v ea).1),
        cubicBlowup_isLink_inr.mpr ⟨ea.2, .inl ⟨rfl, rfl⟩⟩, ha,
        by rw [hnext_eq ea, σ.apply_symm_apply]; exact hRa⟩
    have hb_cut : Sum.inr (v, eb.1) ∈ (cubicBlowup G).edgeCut S :=
      Graph.mem_edgeCut_iff.mpr ⟨(v, (nextPort G v eb).1), (v, eb.1),
        cubicBlowup_isLink_inr.mpr ⟨eb.2, .inr ⟨rfl, rfl⟩⟩,
        by rw [hnext_eq eb, σ.apply_symm_apply]; exact hRb, hb⟩
    have hsub : ({Sum.inr (v, ea.1), Sum.inr (v, eb.1)} : Set (β ⊕ (α × β))) ⊆
        (cubicBlowup G).edgeCut S :=
      pair_subset_iff.mpr ⟨ha_cut, hb_cut⟩
    have hfinCut : ((cubicBlowup G).edgeCut S).Finite :=
      (Set.toFinite E(cubicBlowup G)).subset (cubicBlowup G).edgeCut_subset_edgeSet
    have hle := Set.ncard_le_ncard hsub hfinCut
    rw [Set.ncard_pair (by simp [heab])] at hle
    omega
  · push Not at hsplit
    let S₀ : Set α := {v : α | ∃ e, G.Inc e v ∧ (v, e) ∈ S}
    have hmem_S₀ {v : α} {e : β} (hve : G.Inc e v) : (v, e) ∈ S ↔ v ∈ S₀ :=
      ⟨fun h ↦ ⟨e, hve, h⟩, fun ⟨e', hv', h'⟩ ↦ hsplit v ⟨e', hv'⟩ ⟨e, hve⟩ h'⟩
    have hcut_eq : (cubicBlowup G).edgeCut S = Sum.inl '' G.edgeCut S₀ := by
      ext o
      rcases o with e | ⟨v, e⟩
      · simp only [Graph.mem_edgeCut_iff, cubicBlowup_isLink_inl, mem_image, Sum.inl.injEq,
          exists_eq_right]
        refine ⟨?_, fun ⟨x, y, hxy, hxS, hyS⟩ ↦
            ⟨(x, e), (y, e), ⟨rfl, rfl, hxy⟩, (hmem_S₀ hxy.inc_left).mpr hxS,
              mt (hmem_S₀ hxy.inc_right).mp hyS⟩⟩
        rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩, ⟨rfl, rfl, hlink⟩, hpS, hqS⟩
        exact ⟨p₁, q₁, hlink, (hmem_S₀ hlink.inc_left).mp hpS,
          mt (hmem_S₀ hlink.inc_right).mpr hqS⟩
      · simp only [Graph.mem_edgeCut_iff, cubicBlowup_isLink_inr, nextPortPair, mem_image,
          reduceCtorEq, and_false, exists_false, iff_false, not_exists, not_and]
        rintro p q ⟨hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hpS hqS
        · exact hqS (hsplit v ⟨e, hr⟩ (nextPort G v ⟨e, hr⟩) hpS)
        · exact hqS (hsplit v (nextPort G v ⟨e, hr⟩) ⟨e, hr⟩ hpS)
    rw [hcut_eq, Set.ncard_image_of_injective _ Sum.inl_injective]
    exact forall_not_isBridge_iff_forall_ncard_edgeCut_ne_one.mp hbr S₀

/-- Any edge-bicolouring of `cubicBlowup G` restricts along `Sum.inl` to an edge-bicolouring of
a finite-edge loopless multigraph `G`: at each vertex `v ∈ V(G)`, the colour-`c` edges of `G`
incident with `v` correspond bijectively to the edge cut of the port fiber `{p | p.1 = v}` in the
even colour-`c` subgraph of `cubicBlowup G`. -/
theorem hasEdgeBicolouring_of_cubicBlowup [Finite E(G)] (hloop : G.Loopless)
    (h : HasEdgeBicolouring (cubicBlowup G)) : HasEdgeBicolouring G := by
  have _ : G.Loopless := hloop
  obtain ⟨γ, CH, hbic⟩ := (hasEdgeBicolouring_iff _).mp h
  obtain ⟨hcard, heven⟩ := (isEdgeBicolouring_iff _ _).mp hbic
  have hinl_mem {e : β} (he : e ∈ E(G)) : Sum.inl e ∈ E(cubicBlowup G) := by
    rw [edgeSet_cubicBlowup]
    exact Or.inl ⟨e, he, rfl⟩
  let CG : E(G) → Finset γ := fun e ↦ CH ⟨.inl e.1, hinl_mem e.2⟩
  refine (hasEdgeBicolouring_iff G).mpr
    ⟨γ, CG, (isEdgeBicolouring_iff_of_loopless hloop).mpr ⟨fun e ↦ hcard _, ?_⟩⟩
  intro c v _
  let FH : Set (β ⊕ (α × β)) := {o | ∃ ho : o ∈ E(cubicBlowup G), c ∈ CH ⟨o, ho⟩}
  let Hc := (cubicBlowup G).restrict FH
  have _ : Finite V(Hc) := inferInstanceAs (Finite V(cubicBlowup G))
  have _ : Finite E(Hc) :=
    (Set.toFinite E(cubicBlowup G)).subset Graph.restrict_le.edgeSet_mono
  let Sv : Set (α × β) := {p | p.1 = v}
  have hev_cut : Even (Hc.edgeCut Sv).ncard :=
    Hc.isEven_iff_forall_even_ncard_edgeCut.mp (heven c) Sv
  have hcut_eq :
      Hc.edgeCut Sv = (fun e : E(G) ↦ Sum.inl e.1) '' {e : E(G) | G.Inc e.1 v ∧ c ∈ CG e} := by
    ext o
    rcases o with e | ⟨u, f⟩
    · simp only [Graph.mem_edgeCut_iff, Hc, Graph.restrict_isLink, FH, cubicBlowup_isLink_inl,
        Sv, mem_ofPred_eq, mem_image, Sum.inl.injEq, Subtype.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨p₁, p₂⟩, q, ⟨⟨_, hc⟩, rfl, _, hlink⟩, rfl, _⟩
        exact ⟨p₂, hlink.edge_mem, ⟨hlink.inc_left, hc⟩, rfl⟩
      · rintro ⟨e', he, ⟨⟨w, hvw⟩, hc⟩, rfl⟩
        exact ⟨(v, e'), (w, e'), ⟨⟨hinl_mem he, hc⟩, rfl, rfl, hvw⟩, rfl, hvw.ne.symm⟩
    · simp only [Graph.mem_edgeCut_iff, Hc, Graph.restrict_isLink, cubicBlowup_isLink_inr,
        nextPortPair, Sv, mem_ofPred_eq, mem_image, reduceCtorEq, and_false, exists_false,
        iff_false, not_exists, not_and]
      rintro p q ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hp hq <;> exact hq hp
  have hinj : Injective (fun e : E(G) ↦ (Sum.inl e.1 : β ⊕ (α × β))) :=
    fun _ _ h ↦ Subtype.ext (Sum.inl.inj h)
  rwa [hcut_eq, Set.ncard_image_of_injective _ hinj] at hev_cut

/-- On a finite loopless multigraph `G`, any cycle double cover of `cubicBlowup G` yields a cycle
double cover of `G`. -/
theorem hasCycleDoubleCover_of_cubicBlowup [Finite V(G)] [Finite E(G)] (hloop : G.Loopless)
    (h : HasCycleDoubleCover (cubicBlowup G)) : HasCycleDoubleCover G :=
  (hasEdgeBicolouring_iff_hasCycleDoubleCover (G := G)).mp <|
    hasEdgeBicolouring_of_cubicBlowup hloop <|
      (hasEdgeBicolouring_iff_hasCycleDoubleCover (G := cubicBlowup G)).mpr h

/-- **Cubic Uncontraction Reduction (Cycle Double Cover Form)**: on any finite multigraph `G`, a
cycle double cover of the concrete cubic uncontraction `cubicBlowup (looplessCore G)` yields a
cycle double cover of `G`. -/
theorem hasCycleDoubleCover_of_cubicBlowup_looplessCore [Finite V(G)] [Finite E(G)]
    (h : HasCycleDoubleCover (cubicBlowup (looplessCore G))) : HasCycleDoubleCover G :=
  hasCycleDoubleCover_of_looplessCore <|
    hasCycleDoubleCover_of_cubicBlowup (looplessCore_loopless G) h

/-- **Cubic Uncontraction Reduction (Edge-Bicolouring Form)**: on any finite multigraph `G`, an
edge-bicolouring of `cubicBlowup (looplessCore G)` yields a cycle double cover of `G`. -/
theorem hasCycleDoubleCover_of_hasEdgeBicolouring_cubicBlowup_looplessCore
    [Finite V(G)] [Finite E(G)]
    (h : HasEdgeBicolouring (cubicBlowup (looplessCore G))) : HasCycleDoubleCover G :=
  hasCycleDoubleCover_of_looplessCore <|
    (hasEdgeBicolouring_iff_hasCycleDoubleCover (G := looplessCore G)).mp <|
      hasEdgeBicolouring_of_cubicBlowup (looplessCore_loopless G) h

end CubicBlowup

/-! ### Concrete Non-Vacuity Witness on the 2-Edge Digon -/

section Witness

/-- Explicit intended-domain witness for the parallel-edge (`d_v = 2`) regime of `cubicBlowup`:
blowing up the 2-edge digon `Graph.banana false true (Set.univ : Set (Fin 2))` produces a
nonempty finite loopless bridgeless 3-regular multigraph. -/
theorem cubicBlowup_banana_bool_fin2 :
    let G := Graph.banana false true (Set.univ : Set (Fin 2))
    V(cubicBlowup G).Nonempty ∧ (cubicBlowup G).Loopless ∧
      (∀ x ∈ V(cubicBlowup G), (cubicBlowup G).degree x = 3) ∧
      (∀ e, ¬ (cubicBlowup G).IsBridge e) := by
  dsimp only
  let G := Graph.banana false true (Set.univ : Set (Fin 2))
  have hloop : G.Loopless := ⟨fun e x hx ↦ by simp [G] at hx⟩
  have hbr : ∀ e, ¬ G.IsBridge e := by
    intro e
    have h0 : G.IsLink 0 false true := by simp [G]
    have h1 : G.IsLink 1 false true := by simp [G]
    fin_cases e
    · exact h0.not_isBridge_of_isLink_of_ne h1 (by decide)
    · exact h1.not_isBridge_of_isLink_of_ne h0 (by decide)
  refine ⟨⟨(false, 0), by rw [mem_vertexSet_cubicBlowup]; simp⟩,
    cubicBlowup_loopless hloop hbr, cubicBlowup_degree_eq_three hloop hbr,
    cubicBlowup_not_isBridge hbr⟩

end Witness

end Papers.arxiv_2607_15399
