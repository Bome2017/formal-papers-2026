module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.PolyTimeEDLoop
public import Papers.arxiv_2602_15015.PolyTimeEDComplexity
public import Papers.arxiv_2602_15015.AlgorithmAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Expander Decomposition with Almost Optimal Overhead

This module assembles the headline results of Nikhil Bansal, Arun Jambulapati, and
Thatchaphol Saranurak, *Expander Decomposition with Almost Optimal Overhead* (`arXiv:2602.15015`):

- **Theorem 3.1 (`thm_main_body`)**: the executable exact-integer
  algorithm `polyTimeED` is unconditionally computable in polynomial time on a multi-tape Turing
  machine (`Turing.MultiTapeTM.ComputableInPolyTime`), and for every graph `G`, integral vertex
  weights `A`, and rational `φ = p / q > 0`, returns a cut `C ⊆ E(G)` such that every connected
  component `U` of `G - C` has `A|_U` being `φ`-flow-expanding in `(G - C)[U]` (and hence in
  `G[U]`), with `|C| ≤ φ · |A| · log₂ |A| · exp(60 √(log₂ log₂ |A|))` for `|A| ≥ 3` (and
  `|C| = 0` for `|A| ≤ 1`).
- **Theorem 1.1 (`thm_main_intro`)**: setting `A = deg_G`, the
  executable algorithm `polyTimeFlowExpanderDecomp` is unconditionally computable in polynomial
  time (`Turing.MultiTapeTM.ComputableInPolyTime`), and for every `n`-vertex, `m`-edge graph `G`
  (`n ≥ 3`) and rational `φ = p / q > 0`, returns a cut `C ⊆ E(G)` such that every connected
  component of `G - C` is a `φ`-flow-expander and
  `|C| ≤ φ · (log₂ n · exp(115 √(log₂ log₂ n))) · m`.

Both theorems are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero new axioms or megatheorems.

## Main definitions

- `Papers.arxiv_2602_15015.edGraphIso`: graph isomorphism
  `indexedGraph G.distinctVertices.length (edGraphEdges G) ≃g G.induced`.
- `Papers.arxiv_2602_15015.nodeWeightOfList`: integral vertex weight function on
  `{v // v ∈ G.vertices}` decoded from `A_list`.
- `Papers.arxiv_2602_15015.decodedCutEdges`: finite set of undirected edges in
  `G.induced.edgeFinset` decoded from the output list `List (ℕ × ℕ)` of `polyTimeED`.

## Main results

- `Papers.arxiv_2602_15015.thm_main_body`: Theorem 3.1.
- `Papers.arxiv_2602_15015.thm_main_intro`: Theorem 1.1.
- `Papers.arxiv_2602_15015.completeGraph_fin4_isFlowExpander`,
  `Papers.arxiv_2602_15015.barbellGraph_expander_decomp`,
  `Papers.arxiv_2602_15015.barbellGraph_flow_expander_decomp`: unconditional non-degenerate
  witnesses on `K₄` and a 6-vertex barbell graph.
-/

public section

namespace Papers.arxiv_2602_15015

open Finset
open Turing.MultiTapeTM
open Cslib.Complexity

/-! ### Graph Isomorphism Between Indexed Representation and `Cslib.Complexity.Graph.induced` -/

section GraphIsoBridge

theorem edGraphEdges_valid (G : Cslib.Complexity.Graph) :
    EdgesValid G.distinctVertices.length (edGraphEdges G) := by
  refine EdgesValid.of_parts ?_ ((nodup_mwuPairs G.distinctVertices.length).filter _)
  intro e he
  exact mem_mwuPairs_iff.mp (List.mem_filter.mp he).1

/-- Canonical graph isomorphism between the 0-indexed edge list `edGraphEdges G` and the induced
simple graph `G.induced` on `{v // v ∈ G.vertices}`. -/
def edGraphIso (G : Cslib.Complexity.Graph) :
    indexedGraph G.distinctVertices.length (edGraphEdges G) ≃g G.induced where
  toEquiv := G.vertexEquiv
  map_rel_iff' := by
    intro i j
    rw [G.induced_adj, indexedGraph_adj_iff, G.vertexEquiv_apply, G.vertexEquiv_apply]
    simp only [mem_edGraphEdges_iff, G.adjBool_eq_true_iff]
    constructor
    · intro hadj
      have hne : i ≠ j := by
        intro heq; subst heq; exact G.toSimpleGraph.ne_of_adj hadj rfl
      refine ⟨hne, ?_⟩
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact Or.inl ⟨hlt, j.2, hadj⟩
      · exact Or.inr ⟨hgt, i.2, hadj.symm⟩
    · rintro ⟨_, ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩⟩
      · exact hadj
      · exact hadj.symm

theorem edGraphIso_apply (G : Cslib.Complexity.Graph) (i : Fin G.distinctVertices.length) :
    edGraphIso G i = G.vertexEquiv i := by rfl

private lemma walk_edges_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ →g G₂) : ∀ {u v : V₁} (w : G₁.Walk u v),
      (w.map f).edges = w.edges.map (Sym2.map f)
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by
    rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons,
      List.map_cons, walk_edges_map f rest]
    rfl

/-- Flow expansion is preserved under graph isomorphism. -/
theorem isFlowExpanding_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {A₁ : V₁ → ℝ} {A₂ : V₂ → ℝ} (hA : ∀ x, A₂ (e x) = A₁ x) {φ : ℝ}
    (h : IsFlowExpanding G₁ A₁ φ) : IsFlowExpanding G₂ A₂ φ := by
  classical
  rw [isFlowExpanding_iff] at h ⊢
  intro D₂ hD₂
  let D₁ : Demand V₁ :=
    { val := fun x y => D₂.val (e x) (e y)
      nonneg := fun x y => D₂.nonneg (e x) (e y)
      symm := fun x y => D₂.symm (e x) (e y)
      diag_zero := fun x => D₂.diag_zero (e x) }
  have hD₁_resp : D₁.Respects A₁ := by
    rw [Demand.respects_iff] at hD₂ ⊢
    intro x
    have hsum : ∑ y : V₁, D₁.val x y = ∑ y : V₂, D₂.val (e x) y :=
      Equiv.sum_comp e.toEquiv (fun y => D₂.val (e x) y)
    rw [hsum, ← hA x]
    exact hD₂ (e x)
  obtain ⟨hρ, F₁, hF₁⟩ := (routable_iff _ _ _).mp (h D₁ hD₁_resp)
  let routes₂ : List (FlowRoute G₂) :=
    F₁.routes.map fun r => ⟨e r.src, e r.dst, r.walk.map e.toHom, r.amount, r.amount_nonneg⟩
  rw [routable_iff]
  refine ⟨hρ, ⟨routes₂, ?_⟩, ?_⟩
  · intro u v huv
    let x := e.symm u
    let y := e.symm v
    have hxy : x ≠ y := fun h => huv (by simpa [x, y] using congrArg e h)
    have hD_eq : D₂.val u v = D₁.val x y := by simp [D₁, x, y]
    rw [hD_eq, ← F₁.routes_demand x y hxy]
    dsimp only [routes₂]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply]
    have hiff : s(e r.src, e r.dst) = s(u, v) ↔ s(r.src, r.dst) = s(x, y) := by
      rw [show u = e x from (e.apply_symm_apply u).symm,
        show v = e y from (e.apply_symm_apply v).symm, Sym2.eq_iff, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨e.injective h1, e.injective h2⟩
        · exact Or.inr ⟨e.injective h1, e.injective h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨congrArg e h1, congrArg e h2⟩
        · exact Or.inr ⟨congrArg e h1, congrArg e h2⟩
    by_cases heq : s(r.src, r.dst) = s(x, y)
    · simp [heq, hiff.mpr heq]
    · have heq' : ¬(s(e r.src, e r.dst) = s(u, v)) := fun hc => heq (hiff.mp hc)
      simp [heq, heq']
  · intro ed
    let ed₁ : Sym2 V₁ := ed.map e.symm
    have hed_eq : ed₁.map e = ed := by
      induction ed using Sym2.ind with
      | _ u v => simp [ed₁]
    refine le_trans ?_ (hF₁ ed₁)
    rw [MulticommodityFlow.edgeLoad_eq_sum, MulticommodityFlow.edgeLoad_eq_sum]
    dsimp only [routes₂]
    rw [List.map_map]
    apply le_of_eq
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply, walk_edges_map e.toHom]
    have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
    rw [← hed_eq, show (e.toHom : V₁ → V₂) = (e : V₁ → V₂) from rfl,
      List.count_map_of_injective _ _ hinj]

/-- Flow-expander status is preserved under graph isomorphism. -/
theorem isFlowExpander_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) {φ : ℝ}
    (h : IsFlowExpander G₁ φ) : IsFlowExpander G₂ φ := by
  rw [isFlowExpander_iff] at h ⊢
  refine isFlowExpanding_of_iso e (fun x => ?_) h
  rw [degWeight_apply, degWeight_apply]
  congr 1
  exact e.degree_eq x

/-- Transfer component-wise flow expansion across a graph isomorphism `e : G₁ ≃g G₂`. -/
private lemma transfer_components_of_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) {A₁ : V₁ → ℕ} {A₂ : V₂ → ℕ} (hA : ∀ x, A₂ (e x) = A₁ x)
    {C₁ : Finset (Sym2 V₁)} {φ : ℝ}
    (hcomp : ∀ U : (G₁.deleteEdges (C₁ : Set (Sym2 V₁))).ConnectedComponent,
      IsFlowExpanding ((G₁.deleteEdges (C₁ : Set (Sym2 V₁))).induce U.supp)
        (fun x => (A₁ x.1 : ℝ)) φ ∧
      IsFlowExpanding (G₁.induce U.supp) (fun x => (A₁ x.1 : ℝ)) φ) :
    let C₂ : Finset (Sym2 V₂) := C₁.image (Sym2.map e)
    ∀ U : (G₂.deleteEdges (C₂ : Set (Sym2 V₂))).ConnectedComponent,
      IsFlowExpanding ((G₂.deleteEdges (C₂ : Set (Sym2 V₂))).induce U.supp)
        (fun x => (A₂ x.1 : ℝ)) φ ∧
      IsFlowExpanding (G₂.induce U.supp) (fun x => (A₂ x.1 : ℝ)) φ := by
  intro C₂ U
  let G₁' := G₁.deleteEdges (C₁ : Set (Sym2 V₁))
  let G₂' := G₂.deleteEdges (C₂ : Set (Sym2 V₂))
  have hmemC : ∀ x y : V₁, s(e x, e y) ∈ C₂ ↔ s(x, y) ∈ C₁ := by
    intro x y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨ed, hed, heq⟩
      have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
      have : ed = s(x, y) := hinj heq
      rwa [← this]
    · intro hxy; exact ⟨s(x, y), hxy, rfl⟩
  let e' : G₁' ≃g G₂' :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro x y
        dsimp only [G₁', G₂']
        rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
          Finset.mem_coe]
        change G₂.Adj (e x) (e y) ∧ s(e x, e y) ∉ C₂ ↔ G₁.Adj x y ∧ s(x, y) ∉ C₁
        rw [hmemC]
        exact and_congr_left' e.map_rel_iff }
  obtain ⟨u0, hu0⟩ := U.nonempty_supp
  let U₁ : G₁'.ConnectedComponent := G₁'.connectedComponentMk (e'.symm u0)
  have hsupp_iff : ∀ x : V₁, x ∈ U₁.supp ↔ e x ∈ U.supp := by
    intro x
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hUeq : U = G₂'.connectedComponentMk u0 :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff U u0).mp hu0 |>.symm
    rw [hUeq, SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hreach
      have h1 : G₂'.Reachable (e' x) (e' (e'.symm u0)) := hreach.map e'.toHom
      have h2 : e' (e'.symm u0) = u0 := e'.apply_symm_apply u0
      rwa [h2] at h1
    · intro hreach
      have h1 : G₁'.Reachable (e'.symm (e' x)) (e'.symm u0) := hreach.map e'.symm.toHom
      have h2 : e'.symm (e' x) = x := e'.symm_apply_apply x
      rwa [h2] at h1
  let eqSupp : U₁.supp ≃ U.supp :=
    { toFun := fun x => ⟨e x.1, (hsupp_iff x.1).mp x.2⟩
      invFun := fun y => ⟨e.symm y.1, (hsupp_iff (e.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  let isoDel : G₁'.induce U₁.supp ≃g G₂'.induce U.supp :=
    { toEquiv := eqSupp
      map_rel_iff' := by
        intro x y
        change G₂'.Adj (e x.1) (e y.1) ↔ G₁'.Adj x.1 y.1
        exact e'.map_rel_iff }
  let isoOrig : G₁.induce U₁.supp ≃g G₂.induce U.supp :=
    { toEquiv := eqSupp
      map_rel_iff' := by
        intro x y
        change G₂.Adj (e x.1) (e y.1) ↔ G₁.Adj x.1 y.1
        exact e.map_rel_iff }
  have hA' : ∀ x : U₁.supp, (A₂ (isoDel x).1 : ℝ) = (A₁ x.1 : ℝ) := fun x => by
    change (A₂ (e x.1) : ℝ) = (A₁ x.1 : ℝ)
    exact_mod_cast hA x.1
  have h1 := hcomp U₁
  exact ⟨isFlowExpanding_of_iso isoDel hA' h1.1, isFlowExpanding_of_iso isoOrig hA' h1.2⟩

end GraphIsoBridge

/-! ### Decoding Weights, Cut Edges, and Degrees -/

section Decoding

/-- Integral vertex weight function on `{v // v ∈ G.vertices}` corresponding to `A_list`
(indexed by `G.distinctVertices`). -/
def nodeWeightOfList (G : Cslib.Complexity.Graph) (A_list : List ℕ)
    (v : {v // v ∈ G.vertices}) : ℕ :=
  A_list.getD (G.vertexEquiv.symm v).1 0

theorem nodeWeightOfList_vertexEquiv (G : Cslib.Complexity.Graph) (A_list : List ℕ)
    (i : Fin G.distinctVertices.length) :
    nodeWeightOfList G A_list (G.vertexEquiv i) = A_list.getD i.1 0 := by
  unfold nodeWeightOfList
  rw [Equiv.symm_apply_apply]

theorem nodeWeightOfList_eq_listWeight (G : Cslib.Complexity.Graph) (A_list : List ℕ)
    (i : Fin G.distinctVertices.length) :
    nodeWeightOfList G A_list (G.vertexEquiv i) =
      listWeight G.distinctVertices.length
        ((List.range G.distinctVertices.length).map fun j => A_list.getD j 0) i := by
  rw [nodeWeightOfList_vertexEquiv, listWeight_apply,
    List.getD_eq_getElem ((List.range G.distinctVertices.length).map fun j => A_list.getD j 0) 0
      (by rw [List.length_map, List.length_range]; exact i.2),
    List.getElem_map, List.getElem_range]

theorem totalNatWeight_nodeWeightOfList (G : Cslib.Complexity.Graph) (A_list : List ℕ) :
    totalNatWeight (nodeWeightOfList G A_list) =
      ((List.range G.distinctVertices.length).map fun i => A_list.getD i 0).sum := by
  set n := G.distinctVertices.length
  set A_idx := (List.range n).map fun i => A_list.getD i 0
  have hlen : A_idx.length = n := by dsimp only [A_idx]; simp
  have hsum : ∑ v : {v // v ∈ G.vertices}, nodeWeightOfList G A_list v =
      ∑ i : Fin n, listWeight n A_idx i := by
    rw [← Equiv.sum_comp G.vertexEquiv]
    apply Finset.sum_congr rfl
    intro i _
    exact nodeWeightOfList_eq_listWeight G A_list i
  rw [totalNatWeight_eq_sum, hsum]
  have hR := totalWeight_listWeight (k := n) hlen
  rw [totalWeight_natWeight, totalNatWeight_eq_sum] at hR
  exact_mod_cast hR

/-- Undirected edge subset of `G.induced.edgeFinset` decoded from an output edge list
`out : List (ℕ × ℕ)` in original vertex labels. -/
noncomputable def decodedCutEdges (G : Cslib.Complexity.Graph) (out : List (ℕ × ℕ)) :
    Finset (Sym2 {v // v ∈ G.vertices}) := by
  classical
  exact G.induced.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => (u.1, v.1) ∈ out ∨ (v.1, u.1) ∈ out,
      fun _ _ => propext or_comm⟩ e

theorem mem_decodedCutEdges_iff (G : Cslib.Complexity.Graph) (out : List (ℕ × ℕ))
    (u v : {v // v ∈ G.vertices}) :
    s(u, v) ∈ decodedCutEdges G out ↔
      G.induced.Adj u v ∧ ((u.1, v.1) ∈ out ∨ (v.1, u.1) ∈ out) := by
  classical
  simp [decodedCutEdges]

theorem decodedCutEdges_subset_edgeFinset (G : Cslib.Complexity.Graph) (out : List (ℕ × ℕ)) :
    decodedCutEdges G out ⊆ G.induced.edgeFinset := by
  classical
  exact Finset.filter_subset _ _

/-- Exact correspondence between the output edge list of `polyTimeED` and the image of the
0-indexed crossing edge set `cutEdgesOfParts` under `G.vertexEquiv`. -/
theorem decodedCutEdges_polyTimeED_eq (G : Cslib.Complexity.Graph) (A_list : List ℕ) (p q : ℕ) :
    let n := G.distinctVertices.length
    let edges_all := edGraphEdges G
    let A_idx := (List.range n).map fun i => A_list.getD i 0
    let parts := edRunParts n edges_all A_idx p q
    let C₀ := cutEdgesOfParts (indexedGraph n edges_all) parts
    decodedCutEdges G (polyTimeED G A_list p q) = C₀.image (Sym2.map G.vertexEquiv) ∧
    (polyTimeED G A_list p q).length = #(decodedCutEdges G (polyTimeED G A_list p q)) := by
  intro n edges_all A_idx parts C₀
  set vs := G.distinctVertices
  set cutIdx := edCutIndices edges_all parts
  have hv : EdgesValid n edges_all := edGraphEdges_valid G
  have hvs_nd : vs.Nodup := G.nodup_distinctVertices
  have hvs_inj : ∀ {i j : ℕ} (hi : i < n) (hj : j < n),
      vs.getD i 0 = vs.getD j 0 → i = j := by
    intro i j hi hj heq
    rw [List.getD_eq_getElem vs 0 hi, List.getD_eq_getElem vs 0 hj] at heq
    exact (List.Nodup.getElem_inj_iff hvs_nd).mp heq
  have hcutIdx_mem : ∀ e ∈ cutIdx,
      e ∈ edges_all ∧ ¬∃ P ∈ parts, e.1 ∈ P ∧ e.2 ∈ P := by
    intro e he
    dsimp only [cutIdx] at he
    rw [mem_edCutIndices_iff] at he
    refine ⟨he.1, ?_⟩
    rintro ⟨P, hP, h1, h2'⟩
    exact he.2 P hP ⟨edListMem_iff.mpr h1, edListMem_iff.mpr h2'⟩
  have hC_eq : decodedCutEdges G (polyTimeED G A_list p q) =
      C₀.image (Sym2.map G.vertexEquiv) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_decodedCutEdges_iff, Finset.mem_image]
      constructor
      · rintro ⟨hadj, hmem⟩
        let i := G.vertexEquiv.symm u
        let j := G.vertexEquiv.symm v
        have hi_eq : G.vertexEquiv i = u := G.vertexEquiv.apply_symm_apply u
        have hj_eq : G.vertexEquiv j = v := G.vertexEquiv.apply_symm_apply v
        have hadj₀ : (indexedGraph n edges_all).Adj i j := by
          rw [← (edGraphIso G).map_rel_iff, edGraphIso_apply, edGraphIso_apply, hi_eq, hj_eq]
          exact hadj
        refine ⟨s(i, j), ?_, by simp [hi_eq, hj_eq]⟩
        rw [mem_cutEdgesOfParts_iff]
        refine ⟨hadj₀, ?_⟩
        have hpair_cut : (i.1, j.1) ∈ cutIdx ∨ (j.1, i.1) ∈ cutIdx := by
          rcases hmem with h | h <;>
          · rcases List.mem_map.mp h with ⟨e', he', heq⟩
            have hord := hv.mem_lt (hcutIdx_mem e' he').1
            simp only [Prod.mk.injEq] at heq
            have hu_val : u.1 = vs.getD i.1 0 := by rw [← hi_eq, G.vertexEquiv_apply]
            have hv_val : v.1 = vs.getD j.1 0 := by rw [← hj_eq, G.vertexEquiv_apply]
            first
            | (have h1 : e'.1 = i.1 := hvs_inj (lt_trans hord.1 hord.2) i.2 (heq.1.trans hu_val)
               have h2 : e'.2 = j.1 := hvs_inj hord.2 j.2 (heq.2.trans hv_val)
               exact Or.inl (by convert he' using 1; exact Prod.ext h1.symm h2.symm))
            | (have h1 : e'.1 = j.1 := hvs_inj (lt_trans hord.1 hord.2) j.2 (heq.1.trans hv_val)
               have h2 : e'.2 = i.1 := hvs_inj hord.2 i.2 (heq.2.trans hu_val)
               exact Or.inr (by convert he' using 1; exact Prod.ext h1.symm h2.symm))
        rcases hpair_cut with h | h
        · exact (hcutIdx_mem _ h).2
        · rintro ⟨P, hP, hiP, hjP⟩; exact (hcutIdx_mem _ h).2 ⟨P, hP, hjP, hiP⟩
      · rintro ⟨e₀, he₀, heq⟩
        induction e₀ using Sym2.ind with
        | _ i j =>
          rw [mem_cutEdgesOfParts_iff] at he₀
          rcases he₀ with ⟨hadj₀, hnot⟩
          have hadj : G.induced.Adj u v := by
            have h1 : G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) := by
              rw [← edGraphIso_apply, ← edGraphIso_apply, (edGraphIso G).map_rel_iff]
              exact hadj₀
            rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rwa [← h1', ← h2']
            · rw [← h1', ← h2']; exact h1.symm
          refine ⟨hadj, ?_⟩
          have hmem_e := ((indexedGraph_adj_iff n edges_all i j).mp hadj₀).2
          have hin_cut : ∀ a b : Fin n, (a.1, b.1) ∈ edges_all →
              (¬∃ P ∈ parts, a.1 ∈ P ∧ b.1 ∈ P) → (a.1, b.1) ∈ cutIdx := by
            intro a b hab hno
            dsimp only [cutIdx]
            rw [mem_edCutIndices_iff]
            refine ⟨hab, fun P hP ⟨h1, h2⟩ => hno ⟨P, hP, edListMem_iff.mp h1, edListMem_iff.mp h2⟩⟩
          have hmap_mem : ∀ a b : Fin n, (a.1, b.1) ∈ cutIdx →
              ((G.vertexEquiv a : ℕ), (G.vertexEquiv b : ℕ)) ∈ polyTimeED G A_list p q := by
            intro a b hab
            rw [G.vertexEquiv_apply, G.vertexEquiv_apply]
            exact List.mem_map.mpr ⟨(a.1, b.1), hab, rfl⟩
          rcases hmem_e with h1 | h1
          · have hm := hmap_mem i j (hin_cut i j h1 hnot)
            rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inl (by rwa [← h1', ← h2'])
            · exact Or.inr (by rwa [← h1', ← h2'])
          · have hnot' : ¬∃ P ∈ parts, j.1 ∈ P ∧ i.1 ∈ P :=
              fun ⟨P, hP, h1', h2'⟩ => hnot ⟨P, hP, h2', h1'⟩
            have hm := hmap_mem j i (hin_cut j i h1 hnot')
            rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inr (by rwa [← h1', ← h2'])
            · exact Or.inl (by rwa [← h1', ← h2'])
  refine ⟨hC_eq, ?_⟩
  rw [hC_eq, Finset.card_image_of_injective _ (Sym2.map.injective G.vertexEquiv.injective)]
  change (cutIdx.map fun e => (vs.getD e.1 0, vs.getD e.2 0)).length = #C₀
  rw [List.length_map]
  have hnd : cutIdx.Nodup := hv.nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun e he =>
      let hord := hv.mem_lt (hcutIdx_mem e (List.mem_toFinset.mp he)).1
      s((⟨e.1, lt_trans hord.1 hord.2⟩ : Fin n), ⟨e.2, hord.2⟩)) ?_ ?_ ?_
  · intro e he
    have hmem := hcutIdx_mem e (List.mem_toFinset.mp he)
    have hord := hv.mem_lt hmem.1
    rw [mem_cutEdgesOfParts_iff, indexedGraph_adj_iff]
    exact ⟨⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl hmem.1⟩, hmem.2⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := hv.mem_lt (hcutIdx_mem e₁ (List.mem_toFinset.mp he₁)).1
    have h2 := hv.mem_lt (hcutIdx_mem e₂ (List.mem_toFinset.mp he₂)).1
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
    · have := congrArg Fin.val ha; have := congrArg Fin.val hb; dsimp at *; omega
  · intro ed hed
    induction ed using Sym2.ind with
    | _ i j =>
      rw [mem_cutEdgesOfParts_iff, indexedGraph_adj_iff] at hed
      rcases hed with ⟨⟨_, hmem | hmem⟩, hnot⟩
      · have hcut : (i.1, j.1) ∈ cutIdx := by
          dsimp only [cutIdx]
          rw [mem_edCutIndices_iff]
          exact ⟨hmem, fun P hP ⟨h1, h2⟩ => hnot ⟨P, hP, edListMem_iff.mp h1, edListMem_iff.mp h2⟩⟩
        exact ⟨(i.1, j.1), List.mem_toFinset.mpr hcut, by simp⟩
      · have hcut : (j.1, i.1) ∈ cutIdx := by
          dsimp only [cutIdx]
          rw [mem_edCutIndices_iff]
          exact ⟨hmem, fun P hP ⟨h1, h2⟩ => hnot ⟨P, hP, edListMem_iff.mp h2, edListMem_iff.mp h1⟩⟩
        exact ⟨(j.1, i.1), List.mem_toFinset.mpr hcut, by simp [Sym2.eq_swap]⟩

/-- The executable degree list `edDegWeights` matches the exact degrees of `G.induced`. -/
theorem edDegWeights_eq_degree (G : Cslib.Complexity.Graph) (i : Fin G.distinctVertices.length) :
    (edDegWeights G.distinctVertices.length (edGraphEdges G)).getD i.1 0 =
      G.induced.degree (G.vertexEquiv i) := by
  rw [← edGraphIso_apply, (edGraphIso G).degree_eq i, ← SimpleGraph.card_neighborFinset_eq_degree]
  let n := G.distinctVertices.length
  let edges := edGraphEdges G
  have hv : EdgesValid n edges := edGraphEdges_valid G
  rw [edDegWeights_getD n edges i.2]
  let filt := edges.filter fun e => decide (e.1 = i.1) || decide (e.2 = i.1)
  have hnd : filt.Nodup := hv.nodup.filter _
  change filt.length = #((indexedGraph n edges).neighborFinset i)
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun e he =>
      let hord := hv.mem_lt (List.mem_filter.mp (List.mem_toFinset.mp he)).1
      if e.1 = i.1 then ⟨e.2, hord.2⟩ else ⟨e.1, lt_trans hord.1 hord.2⟩) ?_ ?_ ?_
  · intro e he
    have hf := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hord := hv.mem_lt hf.1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hf
    rw [SimpleGraph.mem_neighborFinset, indexedGraph_adj_iff]
    split_ifs with h1
    · refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      exact Or.inl (by convert hf.1 using 1; exact Prod.ext h1.symm rfl)
    · have h2 : e.2 = i.1 := hf.2.resolve_left h1
      refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
      exact Or.inr (by convert hf.1 using 1; exact Prod.ext rfl h2.symm)
  · intro e₁ he₁ e₂ he₂ heq
    have hf₁ := List.mem_filter.mp (List.mem_toFinset.mp he₁)
    have hf₂ := List.mem_filter.mp (List.mem_toFinset.mp he₂)
    have hord₁ := hv.mem_lt hf₁.1
    have hord₂ := hv.mem_lt hf₂.1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hf₁ hf₂
    split_ifs at heq with h1 h2 h2
    · exact Prod.ext (h1.trans h2.symm) (congrArg Fin.val heq)
    · have hv' := congrArg Fin.val heq; dsimp at hv'
      have : e₂.2 = i.1 := hf₂.2.resolve_left h2; omega
    · have hv' := congrArg Fin.val heq; dsimp at hv'
      have : e₁.2 = i.1 := hf₁.2.resolve_left h1; omega
    · exact Prod.ext (congrArg Fin.val heq)
        ((hf₁.2.resolve_left h1).trans (hf₂.2.resolve_left h2).symm)
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset, indexedGraph_adj_iff] at hj
    rcases hj with ⟨hne, hmem | hmem⟩
    · refine ⟨(i.1, j.1), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem, by simp⟩), by simp⟩
    · have hne' : j.1 ≠ i.1 := fun h => hne (Fin.ext h.symm)
      refine ⟨(j.1, i.1), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem, by simp⟩),
        by simp [hne']⟩

theorem nodeWeightOfList_edDegWeights (G : Cslib.Complexity.Graph) (v : {v // v ∈ G.vertices}) :
    nodeWeightOfList G (edDegWeights G.distinctVertices.length (edGraphEdges G)) v =
      G.induced.degree v := by
  have h := edDegWeights_eq_degree G (G.vertexEquiv.symm v)
  rw [G.vertexEquiv.apply_symm_apply] at h
  exact h

end Decoding

/-! ### Headline Polynomial-Time Theorems (Theorem 3.1 and Theorem 1.1) -/

section HeadlineTheorems

private lemma edBetaPoly_two : edBetaPoly 2 = 2359296 := by
  have hk1 : edK1 2 = 3 := by decide
  have hk2 : edK2 2 = 3 := by decide
  have hs : edS 2 = 2 := by decide
  have hg : edGammaNat 2 = 4 := by decide
  have hL : edLNat 2 = 3 := by decide
  rw [edBetaPoly_eq, edBeta_eq, hg, hL]
  norm_num

/-- **Theorem 3.1**: Polynomial-time Algorithm 1 for arbitrary integral
vertex weights `A`.

1. `polyTimeED` is unconditionally computable in polynomial time on a multi-tape Turing machine
   (`Turing.MultiTapeTM.ComputableInPolyTime`).
2. For every graph `G`, vertex weight list `A_list`, and rational expansion parameter
   `φ = p / q > 0`, the decoded cut edge set `C = decodedCutEdges G (polyTimeED G A_list p q)`
   satisfies `out.length = #C`, `C ⊆ G.induced.edgeFinset`, `|A| ≤ 1 → #C = 0`,
   `#C ≤ edPolyPot φ |A|`, and for `|A| ≥ 3`:
   `#C ≤ φ · |A| · log₂ |A| · exp(60 √(log₂ log₂ |A|))`,
   while every connected component `U` of `G - C` has `A|_U` being `φ`-flow-expanding in
   `(G - C)[U]` (and hence in `G[U]`). -/
theorem thm_main_body :
    ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) =>
        polyTimeED x.1.1 x.1.2 x.2.1 x.2.2)
      encEDIn encEDOut ∧
    ∀ (G : Cslib.Complexity.Graph) (A_list : List ℕ) {p q : ℕ}, 0 < p → 0 < q →
      let φ : ℝ := (p : ℝ) / (q : ℝ)
      let A : {v // v ∈ G.vertices} → ℕ := nodeWeightOfList G A_list
      let out : List (ℕ × ℕ) := polyTimeED G A_list p q
      let C : Finset (Sym2 {v // v ∈ G.vertices}) := decodedCutEdges G out
      out.length = #C ∧
      C ⊆ G.induced.edgeFinset ∧
      (totalNatWeight A ≤ 1 → #C = 0) ∧
      (#C : ℝ) ≤ edPolyPot φ (totalNatWeight A) ∧
      (3 ≤ totalNatWeight A →
        (#C : ℝ) ≤
          φ * (totalNatWeight A : ℝ) * Real.logb 2 (totalNatWeight A : ℝ) *
            Real.exp (60 * Real.sqrt (Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ))))) ∧
      ∀ U : (G.induced.deleteEdges (C : Set (Sym2 {v // v ∈ G.vertices}))).ConnectedComponent,
        IsFlowExpanding
          ((G.induced.deleteEdges (C : Set (Sym2 {v // v ∈ G.vertices}))).induce U.supp)
          (fun x => (A x.1 : ℝ)) φ ∧
        IsFlowExpanding (G.induced.induce U.supp) (fun x => (A x.1 : ℝ)) φ := by
  refine ⟨computableInPolyTime_polyTimeED, ?_⟩
  intro G A_list p q hp hq φ A out C
  have hφ : 0 < φ := by positivity
  set n := G.distinctVertices.length
  set edges_all := edGraphEdges G
  set A_idx := (List.range n).map fun i => A_list.getD i 0
  have hA_len : A_idx.length = n := by simp [A_idx]
  have hAtot_eq : totalNatWeight A = A_idx.sum := totalNatWeight_nodeWeightOfList G A_list
  have hrun := edRunParts_spec (n := n) (edges_all := edges_all) hA_len hp hq
  dsimp only at hrun
  obtain ⟨_, _, _, hdec, hcut_pot⟩ := hrun
  have hdec_C := decodedCutEdges_polyTimeED_eq G A_list p q
  dsimp only at hdec_C
  obtain ⟨hC_img, hlen_eq⟩ := hdec_C
  set C₀ := cutEdgesOfParts (indexedGraph n edges_all) (edRunParts n edges_all A_idx p q)
  have hcard_eq : #C = #C₀ := by
    dsimp only [C, out]
    rw [hC_img, Finset.card_image_of_injective _ (Sym2.map.injective G.vertexEquiv.injective)]
  have hC_pot : (#C : ℝ) ≤ edPolyPot φ (totalNatWeight A) := by
    rw [hcard_eq, hAtot_eq]; exact hcut_pot
  refine ⟨hlen_eq, decodedCutEdges_subset_edgeFinset G out, ?_, hC_pot, ?_, ?_⟩
  · intro hle1
    have hpot0 : edPolyPot φ (totalNatWeight A) = 0 := by
      rw [edPolyPot_eq]; simp [hle1]
    have hle0 : (#C : ℝ) ≤ 0 := by linarith
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)
  · intro h3
    have hnot1 : ¬(totalNatWeight A ≤ 1) := by omega
    have hpot_val : edPolyPot φ (totalNatWeight A) =
        φ * edBetaPoly (totalNatWeight A) * (totalNatWeight A : ℝ) *
          Real.logb 2 (totalNatWeight A : ℝ) := by
      rw [edPolyPot_eq]; simp [hnot1]
    have hβ := edBetaPoly_le_exp h3
    have hlog_nn : 0 ≤ Real.logb 2 (totalNatWeight A : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ totalNatWeight A by omega))
    calc (#C : ℝ)
        ≤ edPolyPot φ (totalNatWeight A) := hC_pot
      _ = φ * edBetaPoly (totalNatWeight A) * (totalNatWeight A : ℝ) *
            Real.logb 2 (totalNatWeight A : ℝ) := hpot_val
      _ ≤ φ * Real.exp (60 * Real.sqrt (Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ)))) *
            (totalNatWeight A : ℝ) * Real.logb 2 (totalNatWeight A : ℝ) := by gcongr
      _ = φ * (totalNatWeight A : ℝ) * Real.logb 2 (totalNatWeight A : ℝ) *
            Real.exp (60 * Real.sqrt (Real.logb 2 (Real.logb 2 (totalNatWeight A : ℝ)))) := by
          ring
  · have hcomp₀ : ∀ U : ((indexedGraph n edges_all).deleteEdges (C₀ : Set _)).ConnectedComponent,
        IsFlowExpanding (((indexedGraph n edges_all).deleteEdges (C₀ : Set _)).induce U.supp)
          (fun x => (listWeight n A_idx x.1 : ℝ)) φ ∧
        IsFlowExpanding ((indexedGraph n edges_all).induce U.supp)
          (fun x => (listWeight n A_idx x.1 : ℝ)) φ := by
      intro U
      have h1 := isFlowExpanding_induce_of_isExpanderDecompOn (indexedGraph n edges_all)
        (listWeight n A_idx) hdec U
      simpa [natWeight_apply] using h1
    have htrans := transfer_components_of_iso (edGraphIso G)
      (fun i => nodeWeightOfList_eq_listWeight G A_list i) hcomp₀
    dsimp only at htrans
    have hC_img' : C = C₀.image (Sym2.map (edGraphIso G)) := hC_img
    rw [hC_img']
    exact htrans

private lemma flowExpander_of_deg_expanding {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) {φ : ℝ}
    (U : (G.deleteEdges (C : Set (Sym2 V))).ConnectedComponent)
    (hU : IsFlowExpanding ((G.deleteEdges (C : Set (Sym2 V))).induce U.supp)
      (fun x => (G.degree x.1 : ℝ)) φ) :
    IsFlowExpander ((G.deleteEdges (C : Set (Sym2 V))).induce U.supp) φ := by
  refine (isFlowExpander_iff _ _).mpr (hU.mono_weight fun x => ?_)
  rw [degWeight_apply]
  norm_cast
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let H := (G.deleteEdges (C : Set (Sym2 V))).induce U.supp
  calc #(H.neighborFinset x)
      = #((H.neighborFinset x).image Subtype.val) :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ #(G.neighborFinset x.1) := by
        apply Finset.card_le_card
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hw.1

/-- **Theorem 1.1**: Polynomial-time Flow-Expander Decomposition with
almost optimal overhead `log₂ n · exp(O(√(log₂ log₂ n)))`.

1. `polyTimeFlowExpanderDecomp` is unconditionally computable in polynomial time on a multi-tape
   Turing machine (`Turing.MultiTapeTM.ComputableInPolyTime`).
2. For every `n`-vertex, `m`-edge graph `G` (`n ≥ 3`) and rational `φ = p / q > 0`, the decoded
   cut edge set `C = decodedCutEdges G (polyTimeFlowExpanderDecomp G p q)` satisfies
   `out.length = #C`, `C ⊆ G.induced.edgeFinset`,
   `#C ≤ φ · (log₂ n · exp(115 √(log₂ log₂ n))) · m`,
   and every connected component of `G - C` is a `φ`-flow-expander. -/
theorem thm_main_intro :
    ComputableInPolyTime
      (fun x : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        polyTimeFlowExpanderDecomp x.1 x.2.1 x.2.2)
      encEDFlowIn encEDOut ∧
    ∀ (G : Cslib.Complexity.Graph) {p q : ℕ}, 0 < p → 0 < q →
      3 ≤ Fintype.card {v // v ∈ G.vertices} →
      let φ : ℝ := (p : ℝ) / (q : ℝ)
      let n : ℕ := Fintype.card {v // v ∈ G.vertices}
      let m : ℕ := #G.induced.edgeFinset
      let out : List (ℕ × ℕ) := polyTimeFlowExpanderDecomp G p q
      let C : Finset (Sym2 {v // v ∈ G.vertices}) := decodedCutEdges G out
      out.length = #C ∧
      C ⊆ G.induced.edgeFinset ∧
      (#C : ℝ) ≤
        φ * (Real.logb 2 (n : ℝ) *
          Real.exp (115 * Real.sqrt (Real.logb 2 (Real.logb 2 (n : ℝ))))) * (m : ℝ) ∧
      ∀ U : (G.induced.deleteEdges (C : Set (Sym2 {v // v ∈ G.vertices}))).ConnectedComponent,
        IsFlowExpander
          ((G.induced.deleteEdges (C : Set (Sym2 {v // v ∈ G.vertices}))).induce U.supp) φ := by
  refine ⟨computableInPolyTime_polyTimeFlowExpanderDecomp, ?_⟩
  intro G p q hp hq hn φ n m out C
  have hφ : 0 < φ := by positivity
  set A_deg := edDegWeights G.distinctVertices.length (edGraphEdges G)
  have hbody := thm_main_body.2 G A_deg hp hq
  dsimp only at hbody
  obtain ⟨hlen_eq, hC_sub, hle1, hC_pot, hge3, hexp⟩ := hbody
  have hA_eq : nodeWeightOfList G A_deg = fun v => G.induced.degree v :=
    funext (nodeWeightOfList_edDegWeights G)
  have hAtot : totalNatWeight (nodeWeightOfList G A_deg) = 2 * m := by
    rw [totalNatWeight_eq_sum, hA_eq]
    exact G.induced.sum_degrees_eq_twice_card_edges
  refine ⟨hlen_eq, hC_sub, ?_, ?_⟩
  · let u := Real.sqrt (Real.logb 2 (Real.logb 2 (n : ℝ)))
    have hu : 1 / 2 < u := half_lt_sqrt_logb_logb_of_three_le hn
    have hlogn_gt1 : (1 : ℝ) < Real.logb 2 (n : ℝ) := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [logb_three_gt_three_halves,
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn3]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    by_cases hm0 : m = 0
    · have hA0 : totalNatWeight (nodeWeightOfList G A_deg) ≤ 1 := by omega
      have hC0 : #C = 0 := hle1 hA0
      rw [hC0, Nat.cast_zero]
      have hm0R : (m : ℝ) = 0 := by exact_mod_cast hm0
      rw [hm0R, mul_zero]
    · by_cases hm1 : m = 1
      · have hA2 : totalNatWeight (nodeWeightOfList G A_deg) = 2 := by omega
        have hC_pot' : (#C : ℝ) ≤ edPolyPot φ 2 := hA2 ▸ hC_pot
        rw [edPolyPot_eq] at hC_pot'
        simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, edBetaPoly_two, Nat.cast_ofNat,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hC_pot'
        have hpow23 : (2 : ℝ) ^ 23 ≤ Real.exp 23 := by
          have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2e 23
          rw [← Real.exp_nat_mul] at this
          simpa using this
        have hconst : (4718592 : ℝ) ≤ Real.exp (115 * u) := by
          have h1 : (4718592 : ℝ) ≤ (2 : ℝ) ^ 23 := by norm_num
          exact (h1.trans hpow23).trans (Real.exp_le_exp.mpr (by linarith))
        have hm1R : (m : ℝ) = 1 := by exact_mod_cast hm1
        rw [hm1R, mul_one]
        have hexp_pos : 0 ≤ Real.exp (115 * u) := (Real.exp_pos _).le
        calc (#C : ℝ)
            ≤ φ * 4718592 := by linarith
          _ ≤ φ * (1 * Real.exp (115 * u)) := by nlinarith
          _ ≤ φ * (Real.logb 2 (n : ℝ) * Real.exp (115 * u)) := by gcongr
      · have hA3 : 3 ≤ totalNatWeight (nodeWeightOfList G A_deg) := by omega
        have hC_ge3 := hge3 hA3
        have h2m_le_n2 : (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hnat : totalNatWeight (nodeWeightOfList G A_deg) ≤ n * n := by
            rw [totalNatWeight_eq_sum, hA_eq]
            calc ∑ v : {v // v ∈ G.vertices}, G.induced.degree v
                ≤ ∑ _v : {v // v ∈ G.vertices}, n :=
                  Finset.sum_le_sum fun v _ => (G.induced.degree_lt_card_verts v).le
              _ = n * n := by simp [n]
          simpa [sq] using
            (show (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) ≤ (n * n : ℕ) by
              exact_mod_cast hnat)
        have hA_pos : (0 : ℝ) < (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) := by positivity
        have hlogA_le :
            Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) ≤
              2 * Real.logb 2 (n : ℝ) := by
          calc Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ)
              ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
                Real.logb_le_logb_of_le (by norm_num) hA_pos h2m_le_n2
            _ = 2 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; norm_num
        have hloglogA_le :
            Real.logb 2 (Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ)) ≤
              3 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
          have hlogA_pos : 0 < Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) := by
            have : (3 : ℝ) ≤ (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) := by
              exact_mod_cast hA3
            linarith [logb_three_gt_three_halves,
              Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) this]
          have h1 :
              Real.logb 2 (Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ)) ≤
                Real.logb 2 (2 * Real.logb 2 (n : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hlogA_pos hlogA_le
          rw [Real.logb_mul (by norm_num) (by linarith),
            Real.logb_self_eq_one (by norm_num)] at h1
          linarith [half_lt_logb_logb_of_three_le hn]
        have hsqrt_le :
            Real.sqrt (Real.logb 2 (Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ))) ≤
              (7 / 4) * u := by
          have h3 :
              Real.logb 2 (Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ)) ≤
                (7 / 4 : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
            have hll_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) :=
              lt_trans (by norm_num) (half_lt_logb_logb_of_three_le hn)
            nlinarith
          calc Real.sqrt
                (Real.logb 2 (Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ)))
              ≤ Real.sqrt ((7 / 4 : ℝ) ^ 2 * Real.logb 2 (Real.logb 2 (n : ℝ))) :=
                Real.sqrt_le_sqrt h3
            _ = Real.sqrt ((7 / 4 : ℝ) ^ 2) * u := Real.sqrt_mul (by norm_num) _
            _ = (7 / 4) * u := by rw [Real.sqrt_sq (by norm_num)]
        have h4e : (4 : ℝ) ≤ Real.exp (4 * u) := by
          have h2 : (4 : ℝ) ≤ Real.exp 2 := by
            have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2e 2
            rw [← Real.exp_nat_mul] at this
            norm_num at this; exact this
          exact h2.trans (Real.exp_le_exp.mpr (by linarith))
        have hA_cast : (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) = 2 * (m : ℝ) := by
          exact_mod_cast hAtot
        have hlogA_nn : 0 ≤ Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) :=
          Real.logb_nonneg (by norm_num)
            (by exact_mod_cast (show 1 ≤ totalNatWeight (nodeWeightOfList G A_deg) by omega))
        have hlogA_le' : Real.logb 2 (2 * (m : ℝ)) ≤ 2 * Real.logb 2 (n : ℝ) :=
          hA_cast ▸ hlogA_le
        have hsqrt_le' :
            Real.sqrt (Real.logb 2 (Real.logb 2 (2 * (m : ℝ)))) ≤ (7 / 4) * u :=
          hA_cast ▸ hsqrt_le
        have hlog2m_nn : 0 ≤ Real.logb 2 (2 * (m : ℝ)) := hA_cast ▸ hlogA_nn
        calc (#C : ℝ)
            ≤ φ * (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) *
                Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ) *
                Real.exp (60 * Real.sqrt
                  (Real.logb 2 (Real.logb 2 (totalNatWeight (nodeWeightOfList G A_deg) : ℝ)))) :=
              hC_ge3
          _ = φ * (2 * (m : ℝ)) * Real.logb 2 (2 * (m : ℝ)) *
                Real.exp (60 * Real.sqrt (Real.logb 2 (Real.logb 2 (2 * (m : ℝ))))) := by
              rw [hA_cast]
          _ ≤ φ * (2 * (m : ℝ)) * (2 * Real.logb 2 (n : ℝ)) *
                Real.exp (60 * ((7 / 4) * u)) := by gcongr
          _ = φ * (Real.logb 2 (n : ℝ) * (4 * Real.exp (60 * ((7 / 4) * u)))) * (m : ℝ) := by
              ring
          _ ≤ φ * (Real.logb 2 (n : ℝ) *
                (Real.exp (4 * u) * Real.exp (60 * ((7 / 4) * u)))) * (m : ℝ) := by gcongr
          _ ≤ φ * (Real.logb 2 (n : ℝ) * Real.exp (115 * u)) * (m : ℝ) := by
              rw [← Real.exp_add]
              have hexp_le : Real.exp (4 * u + 60 * ((7 / 4) * u)) ≤ Real.exp (115 * u) :=
                Real.exp_le_exp.mpr (by linarith)
              gcongr
  · intro U
    refine flowExpander_of_deg_expanding G.induced C U ?_
    have hU := (hexp U).1
    have hfun : (fun x : U.supp => (nodeWeightOfList G A_deg x.1 : ℝ)) =
        (fun x : U.supp => (G.induced.degree x.1 : ℝ)) := by
      funext x; rw [hA_eq]
    rw [← hfun]
    exact hU

end HeadlineTheorems

/-! ### Unconditional Non-Degenerate Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate 6-vertex barbell graph: two triangles `{0, 1, 2}` and `{3, 4, 5}` joined by the
bridge `{2, 3}` (6 vertices, 7 edges). -/
def barbellGraph : Cslib.Complexity.Graph where
  vertices := [0, 1, 2, 3, 4, 5]
  edges := [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5), (3, 5)]

theorem barbellGraph_card_vertices : Fintype.card {v // v ∈ barbellGraph.vertices} = 6 := by
  rw [Cslib.Complexity.Graph.card_vertexSubtype]
  decide

theorem barbellGraph_card_edges : #barbellGraph.induced.edgeFinset = 7 := by
  have h1 : #barbellGraph.induced.edgeFinset =
      #(indexedGraph barbellGraph.distinctVertices.length
        (edGraphEdges barbellGraph)).edgeFinset := by
    refine Finset.card_bij (fun e _ => e.map (edGraphIso barbellGraph).symm) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        change s((edGraphIso barbellGraph).symm u, (edGraphIso barbellGraph).symm v) ∈
          (indexedGraph barbellGraph.distinctVertices.length
            (edGraphEdges barbellGraph)).edgeFinset
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
        exact (edGraphIso barbellGraph).symm.map_rel_iff.mpr he
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective (edGraphIso barbellGraph).symm.injective h
    · intro e he
      refine ⟨e.map (edGraphIso barbellGraph), ?_, by
        induction e using Sym2.ind with | _ i j => simp⟩
      induction e using Sym2.ind with
      | _ i j =>
        change s(edGraphIso barbellGraph i, edGraphIso barbellGraph j) ∈
          barbellGraph.induced.edgeFinset
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
        exact (edGraphIso barbellGraph).map_rel_iff.mpr he
  rw [h1]
  have hv := edGraphEdges_valid barbellGraph
  have h2 : #(indexedGraph barbellGraph.distinctVertices.length
      (edGraphEdges barbellGraph)).edgeFinset = (edGraphEdges barbellGraph).length := by
    rw [← List.toFinset_card_of_nodup hv.nodup]
    symm
    refine Finset.card_bij
      (fun e he =>
        let hord := hv.mem_lt (List.mem_toFinset.mp he)
        s((⟨e.1, lt_trans hord.1 hord.2⟩ : Fin _), ⟨e.2, hord.2⟩)) ?_ ?_ ?_
    · intro e he
      have hmem := List.mem_toFinset.mp he
      have hord := hv.mem_lt hmem
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, indexedGraph_adj_iff]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl hmem⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1' := hv.mem_lt (List.mem_toFinset.mp he₁)
      have h2' := hv.mem_lt (List.mem_toFinset.mp he₂)
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; dsimp at *; omega
    · intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, indexedGraph_adj_iff] at he
        rcases he with ⟨_, hmem | hmem⟩
        · exact ⟨(i.1, j.1), List.mem_toFinset.mpr hmem, by simp⟩
        · exact ⟨(j.1, i.1), List.mem_toFinset.mpr hmem, by simp [Sym2.eq_swap]⟩
  rw [h2]
  decide

/-- Non-degenerate instantiation of Theorem 3.1 (`thm_main_body`) on the 6-vertex barbell graph
with total vertex weight `|A| = 14 ≥ 3` and `φ = 1 / 4`. -/
theorem barbellGraph_expander_decomp :
    let A_list : List ℕ := [2, 2, 3, 3, 2, 2]
    let A := nodeWeightOfList barbellGraph A_list
    let out := polyTimeED barbellGraph A_list 1 4
    let C := decodedCutEdges barbellGraph out
    totalNatWeight A = 14 ∧
    out.length = #C ∧
    C ⊆ barbellGraph.induced.edgeFinset ∧
    (#C : ℝ) ≤ (1 / 4 : ℝ) * 14 * Real.logb 2 14 *
      Real.exp (60 * Real.sqrt (Real.logb 2 (Real.logb 2 14))) ∧
    ∀ U : (barbellGraph.induced.deleteEdges (C : Set _)).ConnectedComponent,
      IsFlowExpanding ((barbellGraph.induced.deleteEdges (C : Set _)).induce U.supp)
        (fun x => (A x.1 : ℝ)) (1 / 4) := by
  intro A_list A out C
  have hAtot : totalNatWeight A = 14 := by
    dsimp only [A]
    rw [totalNatWeight_nodeWeightOfList]
    decide
  have hbody := thm_main_body.2 barbellGraph A_list (by decide : 0 < 1) (by decide : 0 < 4)
  dsimp only at hbody
  obtain ⟨hlen, hsub, _, _, hge3, hexp⟩ := hbody
  have hbd := hge3 (by omega : 3 ≤ totalNatWeight A)
  have hφ_eq : ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
  rw [hAtot, hφ_eq] at hbd
  push_cast at hbd
  exact ⟨hAtot, hlen, hsub, hbd, fun U => by rw [← hφ_eq]; exact (hexp U).1⟩

/-- Non-degenerate instantiation of Theorem 1.1 (`thm_main_intro`) on the 6-vertex, 7-edge barbell
graph with `φ = 1 / 4`. -/
theorem barbellGraph_flow_expander_decomp :
    let out := polyTimeFlowExpanderDecomp barbellGraph 1 4
    let C := decodedCutEdges barbellGraph out
    out.length = #C ∧
    C ⊆ barbellGraph.induced.edgeFinset ∧
    (#C : ℝ) ≤ (1 / 4 : ℝ) *
      (Real.logb 2 6 * Real.exp (115 * Real.sqrt (Real.logb 2 (Real.logb 2 6)))) * 7 ∧
    ∀ U : (barbellGraph.induced.deleteEdges (C : Set _)).ConnectedComponent,
      IsFlowExpander ((barbellGraph.induced.deleteEdges (C : Set _)).induce U.supp) (1 / 4) := by
  have hintro := thm_main_intro.2 barbellGraph (by decide : 0 < 1) (by decide : 0 < 4)
    (by rw [barbellGraph_card_vertices]; omega)
  dsimp only at hintro
  rw [barbellGraph_card_vertices, barbellGraph_card_edges] at hintro
  norm_num at hintro
  exact hintro

/-- Direct non-degenerate witness that the complete graph `K₄` is a `(1 / 3)`-flow-expander
(and hence also a `(1 / 3)`-cut-expander). -/
theorem completeGraph_fin4_isFlowExpander :
    IsFlowExpander (SimpleGraph.completeGraph (Fin 4)) (1 / 3) := by
  let K4 := SimpleGraph.completeGraph (Fin 4)
  rw [isFlowExpander_iff, isFlowExpanding_iff]
  intro D hD
  rw [Demand.respects_iff] at hD
  have hD_le : ∀ u v : Fin 4, D.val u v ≤ 3 := by
    intro u v
    have hdeg : K4.degree u = 3 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases u <;> decide
    have hsum := hD u
    rw [degWeight_apply, hdeg, Nat.cast_ofNat] at hsum
    have hsingle := Finset.single_le_sum (f := fun w => D.val u w)
      (fun w _ => D.nonneg u w) (Finset.mem_univ v)
    linarith
  -- Route each unordered pair `{u, v}` (`u < v`) directly along the single edge `(u, v)`.
  let pairs : List (Fin 4 × Fin 4) :=
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).toList
  have hpairs_nd : pairs.Nodup := Finset.nodup_toList _
  have hpairs_mem : ∀ p : Fin 4 × Fin 4, p ∈ pairs ↔ p.1 < p.2 := fun p => by
    simp [pairs]
  let mkRoute : Fin 4 × Fin 4 → Option (FlowRoute K4) := fun p =>
    if h : p.1 < p.2 then
      some ⟨p.1, p.2, SimpleGraph.Walk.cons (ne_of_lt h) .nil, D.val p.1 p.2, D.nonneg p.1 p.2⟩
    else none
  let routes : List (FlowRoute K4) := pairs.filterMap mkRoute
  rw [routable_iff]
  refine ⟨by norm_num, ⟨routes, ?_⟩, ?_⟩
  · intro u v huv
    let p0 : Fin 4 × Fin 4 := if u < v then (u, v) else (v, u)
    have hp0_lt : p0.1 < p0.2 := by
      dsimp only [p0]; split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.mp h) huv.symm
    have hp0_sym : s(p0.1, p0.2) = s(u, v) := by
      by_cases h : u < v <;> simp [p0, h, Sym2.eq_swap]
    have hp0_D : D.val p0.1 p0.2 = D.val u v := by
      by_cases h : u < v <;> simp [p0, h, D.symm]
    have haux : ∀ (ls : List (Fin 4 × Fin 4)), ls.Nodup →
        ((ls.filterMap mkRoute).map fun r =>
          if s(r.src, r.dst) = s(u, v) then r.amount else 0).sum =
        if p0 ∈ ls then D.val p0.1 p0.2 else 0 := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a t ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha_not, ht_nd⟩
        simp only [List.filterMap_cons]
        by_cases halt : a.1 < a.2
        · have hmk : mkRoute a = some ⟨a.1, a.2, SimpleGraph.Walk.cons (ne_of_lt halt) .nil,
              D.val a.1 a.2, D.nonneg a.1 a.2⟩ := by dsimp only [mkRoute]; simp [halt]
          rw [hmk]
          simp only [List.map_cons, List.sum_cons, ih ht_nd]
          by_cases hap : a = p0
          · subst hap
            simp [hp0_sym, ha_not]
          · have hne_s : s(a.1, a.2) ≠ s(u, v) := by
              intro hs; apply hap
              rw [← hp0_sym, Sym2.eq_iff] at hs
              rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Prod.ext h1 h2
              · exact absurd (lt_trans halt (h2 ▸ h1 ▸ hp0_lt)) (lt_irrefl _)
            simp [hne_s, Ne.symm hap]
        · have hmk : mkRoute a = none := by dsimp only [mkRoute]; simp [halt]
          rw [hmk]
          simp only [ih ht_nd]
          have hap : a ≠ p0 := fun h => halt (h ▸ hp0_lt)
          simp [Ne.symm hap]
    trans ((pairs.filterMap mkRoute).map fun r =>
        if s(r.src, r.dst) = s(u, v) then r.amount else 0).sum
    · congr 1
      apply List.map_congr_left
      intro r _
      by_cases hs : s(r.src, r.dst) = s(u, v) <;> simp [hs]
    · rw [haux pairs hpairs_nd]
      simp only [(hpairs_mem p0).mpr hp0_lt, ↓reduceIte, hp0_D]
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [MulticommodityFlow.edgeLoad_eq_sum]
      by_cases huv : u = v
      · subst huv
        have hz : (routes.map fun r => r.amount * (r.walk.edges.count s(u, u) : ℝ)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
          rcases List.mem_filterMap.mp hr with ⟨p, _, hp⟩
          dsimp only [mkRoute] at hp
          by_cases hlt : p.1 < p.2
          · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hp; subst hp
            have hne : s(p.1, p.2) ≠ s(u, u) := fun hs => by
              rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                exact (ne_of_lt hlt) (h1.trans h2.symm)
            simp [SimpleGraph.Walk.edges_cons, hne]
          · simp only [hlt, ↓reduceDIte] at hp; cases hp
        rw [hz]; norm_num
      · let p0 : Fin 4 × Fin 4 := if u < v then (u, v) else (v, u)
        have hp0_lt : p0.1 < p0.2 := by
          dsimp only [p0]; split_ifs with h
          · exact h
          · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm huv)
        have hp0_sym : s(p0.1, p0.2) = s(u, v) := by
          by_cases h : u < v <;> simp [p0, h, Sym2.eq_swap]
        have haux : ∀ (ls : List (Fin 4 × Fin 4)), ls.Nodup →
            ((ls.filterMap mkRoute).map fun r =>
              r.amount * (r.walk.edges.count s(u, v) : ℝ)).sum =
            if p0 ∈ ls then D.val p0.1 p0.2 else 0 := by
          intro ls; induction ls with
          | nil => intro _; simp
          | cons a t ih =>
            intro hnd
            rcases List.nodup_cons.mp hnd with ⟨ha_not, ht_nd⟩
            simp only [List.filterMap_cons]
            by_cases halt : a.1 < a.2
            · have hmk : mkRoute a = some ⟨a.1, a.2, SimpleGraph.Walk.cons (ne_of_lt halt) .nil,
                  D.val a.1 a.2, D.nonneg a.1 a.2⟩ := by dsimp only [mkRoute]; simp [halt]
              rw [hmk]
              simp only [List.map_cons, List.sum_cons, ih ht_nd]
              by_cases hap : a = p0
              · subst hap
                simp [SimpleGraph.Walk.edges_cons, hp0_sym, ha_not]
              · have hne_s : s(a.1, a.2) ≠ s(u, v) := by
                  intro hs; apply hap
                  rw [← hp0_sym, Sym2.eq_iff] at hs
                  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Prod.ext h1 h2
                  · exact absurd (lt_trans halt (h2 ▸ h1 ▸ hp0_lt)) (lt_irrefl _)
                simp [SimpleGraph.Walk.edges_cons, hne_s, Ne.symm hap]
            · have hmk : mkRoute a = none := by dsimp only [mkRoute]; simp [halt]
              rw [hmk]
              simp only [ih ht_nd]
              have hap : a ≠ p0 := fun h => halt (h ▸ hp0_lt)
              simp [Ne.symm hap]
        dsimp only
        rw [show routes = pairs.filterMap mkRoute from rfl, haux pairs hpairs_nd]
        simp only [(hpairs_mem p0).mpr hp0_lt, ↓reduceIte]
        have h3 := hD_le p0.1 p0.2
        linarith

theorem completeGraph_fin4_isCutExpander :
    IsCutExpander (SimpleGraph.completeGraph (Fin 4)) (1 / 3) :=
  completeGraph_fin4_isFlowExpander.isCutExpander (by norm_num)

/-- Positive unit edge-length witness on `K₄` with `totalLength = 6`. -/
theorem completeGraph_fin4_unitEdgeLength :
    ∃ ℓ : EdgeLength (SimpleGraph.completeGraph (Fin 4)), ℓ.totalLength = 6 := by
  refine ⟨⟨fun _ => 1, fun _ => by norm_num⟩, ?_⟩
  rw [EdgeLength.totalLength_eq_sum]
  have hcard : #(SimpleGraph.completeGraph (Fin 4)).edgeFinset = 6 := by decide
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  norm_num

end NonVacuityWitnesses

end Papers.arxiv_2602_15015
