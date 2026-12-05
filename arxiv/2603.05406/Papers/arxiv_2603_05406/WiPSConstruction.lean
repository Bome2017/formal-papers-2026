module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geevarghese Philip, Erlend Raa Vågset,
   "ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes",
   arXiv:2603.05406, https://arxiv.org/abs/2603.05406, DOI:
   https://doi.org/10.4230/LIPIcs.SoCG.2026.85. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05406.EdgeNiceTree
public import Papers.arxiv_2603_05406.WiPSGadgets
import Mathlib.Tactic

/-!
# Width-Preserving Strategy (WiPS) Simplicial Construction and Inductive Invariants

This module formalizes the inductive **Width-Preserving Strategy (WiPS)** construction of Section 4
(`00ARXIVmain.tex:617-755`) and Appendix B (`00ARXIVmain.tex:2100-2489`) of Geevarghese Philip and
Erlend Raa Vågset, *ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes*
(`arXiv:2603.05406`, SoCG 2026):

* `WipsState V base`, the interval disjointness helper `disjoint_of_lt_ge`, and the bag-by-bag
  constructors `stepLeaf`, `stepIntroVert`, `stepIntroEdge`, `stepForgetVert`, `stepJoin`, and
  `wipsBuild`: assembling vertex lock gadgets $\mathcal{L}(v)$, fuse gadgets $\mathcal{F}(v)$,
  marked detonators $\mathrm{det}(v)$, and edge cylinders $\mathrm{Cyl}_t(u, v)$ over any
  `EdgeNiceTree V`.
* `WipsInvariant`: inductive verification across `leaf`, `introduceVertex`, `introduceEdge`,
  `forgetVertex`, and `join` bags of the subcomplex partition, boundary identification
  $\mathcal{L}_B(u) = \mathcal{F}_B(u)$ on forgotten vertices, Crucial Properties (1)–(5), and
  top coface degree at most `3 ≤ 4`.
-/

public section

namespace Papers.arxiv_2603_05406

/-! ### Computable arc lookup on `EdgeNiceTree` and interval disjointness helpers -/

section Helpers

/-- Computable Boolean adjacency check for `EdgeNiceTree.processedGraph`. -/
@[expose] def EdgeNiceTree.hasArc {V : Type*} [DecidableEq V] : EdgeNiceTree V → V → V → Bool
  | .leaf, _, _ => false
  | .introduceVertex _ c, a, b => c.hasArc a b
  | .introduceEdge u v c, a, b => c.hasArc a b || (decide (a = u) && decide (b = v))
  | .forgetVertex _ c, a, b => c.hasArc a b
  | .join l r, a, b => l.hasArc a b || r.hasArc a b

@[simp]
theorem EdgeNiceTree.hasArc_eq_true_iff {V : Type*} [DecidableEq V]
    (t : EdgeNiceTree V) (a b : V) :
    t.hasArc a b = true ↔ t.processedGraph.Adj a b := by
  induction t with
  | leaf => simp [EdgeNiceTree.hasArc]
  | introduceVertex _ _ ih => exact ih
  | introduceEdge u v c ih =>
    simp [EdgeNiceTree.hasArc, ih]
  | forgetVertex _ _ ih => exact ih
  | join l r ihL ihR =>
    simp [EdgeNiceTree.hasArc, ihL, ihR]

theorem disjoint_of_lt_ge {S₁ S₂ : Finset ℕ} {m : ℕ}
    (h₁ : ∀ z ∈ S₁, z < m) (h₂ : ∀ z ∈ S₂, m ≤ z) : Disjoint S₁ S₂ :=
  Finset.disjoint_left.mpr fun z hz₁ hz₂ => Nat.not_le_of_lt (h₁ z hz₁) (h₂ z hz₂)

theorem disjoint_mkCircle3_of_add {a b : ℕ} (hab : a + 3 ≤ b) :
    Disjoint (mkCircle3 a).verts (mkCircle3 b).verts :=
  disjoint_of_lt_ge
    (fun _ hz => (mkCircle3_verts_bounds a hz).2)
    (fun _ hz => hab.trans (mkCircle3_verts_bounds b hz).1)

theorem disjoint_lt_mkCircle3 {S : Finset ℕ} {m k : ℕ}
    (hS : ∀ z ∈ S, z < m) (hmk : m ≤ k) :
    Disjoint S (mkCircle3 k).verts :=
  disjoint_of_lt_ge hS fun _ hz => hmk.trans (mkCircle3_verts_bounds k hz).1

theorem filter_union_card_le {α : Type*} [DecidableEq α] (T₁ T₂ : Finset α)
    (p : α → Prop) [DecidablePred p] :
    ((T₁ ∪ T₂).filter p).card ≤ (T₁.filter p).card + (T₂.filter p).card := by
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

theorem filter_biUnion_card_le {α β : Type*} [DecidableEq α] (I : Finset β) (f : β → Finset α)
    (p : α → Prop) [DecidablePred p] :
    ((I.biUnion f).filter p).card ≤ ∑ i ∈ I, ((f i).filter p).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    exact (filter_union_card_le _ _ p).trans (Nat.add_le_add_left ih _)

end Helpers

/-! ### `WipsState` and the inductive bag constructors -/

section Construction

/-- State of the WiPS simplicial construction rooted at vertex offset `base : ℕ`. -/
structure WipsState (V : Type*) (base : ℕ) where
  /-- Strict upper bound on all constructed vertices and active circles. -/
  top : ℕ
  /-- Lock subcomplex 2-simplices $\mathcal{L}_t(w)$ (`∅` outside `subtreeVerts`). -/
  lockTri : V → Finset (Finset ℕ)
  /-- Fuse subcomplex 2-simplices $\mathcal{F}_t(w)$ (`∅` outside `subtreeVerts`). -/
  fuseTri : V → Finset (Finset ℕ)
  /-- Active lock boundary 3-cycle $\mathcal{L}_B(w)$. -/
  lockBdry : V → Circle3
  /-- Active fuse boundary 3-cycle $\mathcal{F}_B(w)$. -/
  fuseBdry : V → Circle3
  /-- Marked detonator triangle $\mathrm{det}(w) \in \mathcal{L}_t(w)$. -/
  detonator : V → Finset ℕ
  /-- Cylindrical subcomplex $\mathrm{Cyl}_t(u, v) \subseteq \mathcal{F}_t(v)$ for processed arcs.
  -/
  edgeCyl : V → V → Finset (Finset ℕ)
  /-- Meridian pinch 3-cycle $P_{u, v}$ inside $\mathcal{L}_t(u)$ where $\mathrm{Cyl}_t(u, v)$
  attaches. -/
  pinchCircle : V → V → Circle3
  /-- Outgoing meridian pinch 3-cycles attached to $\mathcal{L}_t(w)$. -/
  lockOutCircles : V → Finset Circle3
  /-- Incoming `(u, P)` pinch attachments into $\mathcal{F}_t(w)$. -/
  fuseInPins : V → Finset (V × Circle3)
  /-- Nonempty range guard `base + 3 ≤ top`. -/
  base_le_top : base + 3 ≤ top
  /-- Every `lockBdry w` lies inside `[base, top)`. -/
  lockBdry_bounds : ∀ w z, z ∈ (lockBdry w).verts → base ≤ z ∧ z < top
  /-- Every `fuseBdry w` lies inside `[base, top)`. -/
  fuseBdry_bounds : ∀ w z, z ∈ (fuseBdry w).verts → base ≤ z ∧ z < top

namespace WipsState

variable {V : Type*} {base : ℕ}

/-- All 2-simplices of the vertex gadget $Y^w_t = \mathcal{L}_t(w) \cup \mathcal{F}_t(w)$. -/
@[expose] def vertexTris (S : WipsState V base) (w : V) : Finset (Finset ℕ) :=
  S.lockTri w ∪ S.fuseTri w

theorem vertexTris_eq (S : WipsState V base) (w : V) :
    S.vertexTris w = S.lockTri w ∪ S.fuseTri w := rfl

theorem mem_vertexTris {S : WipsState V base} {w : V} {τ : Finset ℕ} :
    τ ∈ S.vertexTris w ↔ τ ∈ S.lockTri w ∨ τ ∈ S.fuseTri w :=
  Finset.mem_union

/-- All 2-simplices of $Y_t = \bigcup_{w \in W} Y^w_t$. -/
@[expose] def allTris (S : WipsState V base) (W : Finset V) :
    Finset (Finset ℕ) :=
  W.biUnion S.vertexTris

theorem allTris_eq_biUnion (S : WipsState V base) (W : Finset V) :
    S.allTris W = W.biUnion S.vertexTris := rfl

theorem mem_allTris {S : WipsState V base} {W : Finset V} {τ : Finset ℕ} :
    τ ∈ S.allTris W ↔ ∃ w ∈ W, τ ∈ S.vertexTris w :=
  Finset.mem_biUnion

/-- All 1-simplices belonging to outgoing meridian pinch circles of $\mathcal{L}_t(w)$. -/
@[expose] def lockOutEdges (S : WipsState V base) (w : V) : Finset (Finset ℕ) :=
  (S.lockOutCircles w).biUnion Circle3.edges

theorem lockOutEdges_eq (S : WipsState V base) (w : V) :
    S.lockOutEdges w = (S.lockOutCircles w).biUnion Circle3.edges := rfl

theorem mem_lockOutEdges {S : WipsState V base} {w : V} {e : Finset ℕ} :
    e ∈ S.lockOutEdges w ↔ ∃ C ∈ S.lockOutCircles w, e ∈ C.edges :=
  Finset.mem_biUnion

/-- All vertices occurring in $\mathcal{L}_t(w)$ or its active boundary $\mathcal{L}_B(w)$. -/
@[expose] def lockVerts (S : WipsState V base) (w : V) : Finset ℕ :=
  (S.lockTri w).biUnion id ∪ (S.lockBdry w).verts

theorem lockVerts_eq (S : WipsState V base) (w : V) :
    S.lockVerts w = (S.lockTri w).biUnion id ∪ (S.lockBdry w).verts := rfl

theorem mem_lockVerts {S : WipsState V base} {w : V} {z : ℕ} :
    z ∈ S.lockVerts w ↔ (∃ τ ∈ S.lockTri w, z ∈ τ) ∨ z ∈ (S.lockBdry w).verts := by
  simp [lockVerts]

/-- All vertices occurring in $\mathcal{F}_t(w)$ or its active boundary $\mathcal{F}_B(w)$. -/
@[expose] def fuseVerts (S : WipsState V base) (w : V) : Finset ℕ :=
  (S.fuseTri w).biUnion id ∪ (S.fuseBdry w).verts

theorem fuseVerts_eq (S : WipsState V base) (w : V) :
    S.fuseVerts w = (S.fuseTri w).biUnion id ∪ (S.fuseBdry w).verts := rfl

theorem mem_fuseVerts {S : WipsState V base} {w : V} {z : ℕ} :
    z ∈ S.fuseVerts w ↔ (∃ τ ∈ S.fuseTri w, z ∈ τ) ∨ z ∈ (S.fuseBdry w).verts := by
  simp [fuseVerts]

end WipsState

/-- Initial empty WiPS state at a `.leaf` bag (`top = base + 3`). -/
@[expose, simps] def stepLeaf (V : Type*) (base : ℕ) : WipsState V base where
  top := base + 3
  lockTri _ := ∅
  fuseTri _ := ∅
  lockBdry _ := mkCircle3 base
  fuseBdry _ := mkCircle3 base
  detonator _ := ∅
  edgeCyl _ _ := ∅
  pinchCircle _ _ := mkCircle3 base
  lockOutCircles _ := ∅
  fuseInPins _ := ∅
  base_le_top := le_rfl
  lockBdry_bounds _ _ hz := mkCircle3_verts_bounds base hz
  fuseBdry_bounds _ _ hz := mkCircle3_verts_bounds base hz

/-- Unary `introduceVertex v` WiPS step (`top` advances by `16`). -/
@[expose, simps] def stepIntroVert {V : Type*} [DecidableEq V] {base : ℕ} (v : V)
    (sc : WipsState V base) : WipsState V base :=
  let m := sc.top
  let L0 := mkCircle3 (m + 1)
  let freeC := mkCircle3 (m + 4)
  let F0 := mkCircle3 (m + 7)
  have hapex : m ∉ L0.verts := fun h => by
    have := (mkCircle3_verts_bounds (m + 1) h).1; omega
  have hfreeF0 : Disjoint freeC.verts F0.verts := disjoint_mkCircle3_of_add (by omega)
  { top := m + 16
    lockTri := fun x => if x = v then capTriangles m L0 hapex else sc.lockTri x
    fuseTri := fun x => if x = v then prismTriangles freeC F0 hfreeF0 else sc.fuseTri x
    lockBdry := fun x => if x = v then L0 else sc.lockBdry x
    fuseBdry := fun x => if x = v then F0 else sc.fuseBdry x
    detonator := fun x => if x = v then capDetonator m L0 else sc.detonator x
    edgeCyl := sc.edgeCyl
    pinchCircle := sc.pinchCircle
    lockOutCircles := fun x => if x = v then ∅ else sc.lockOutCircles x
    fuseInPins := fun x => if x = v then ∅ else sc.fuseInPins x
    base_le_top := by have := sc.base_le_top; omega
    lockBdry_bounds := fun x z hz => by
      split_ifs at hz with hxv
      · have hb := mkCircle3_verts_bounds (m + 1) hz
        have hbt := sc.base_le_top
        omega
      · obtain ⟨h1, h2⟩ := sc.lockBdry_bounds x z hz
        exact ⟨h1, by omega⟩
    fuseBdry_bounds := fun x z hz => by
      split_ifs at hz with hxv
      · have hb := mkCircle3_verts_bounds (m + 7) hz
        have hbt := sc.base_le_top
        omega
      · obtain ⟨h1, h2⟩ := sc.fuseBdry_bounds x z hz
        exact ⟨h1, by omega⟩ }

/-- Unary `introduceEdge u v` WiPS step (`top` advances by `16`). -/
@[expose, simps] def stepIntroEdge {V : Type*} [DecidableEq V] {base : ℕ} (u v : V)
    (hasArcChild : V → V → Bool) (sc : WipsState V base) : WipsState V base :=
  let m := sc.top
  let L_new := mkCircle3 m
  let P := mkCircle3 (m + 3)
  let M := mkCircle3 (m + 6)
  let J := mkCircle3 (m + 9)
  let F_new := mkCircle3 (m + 12)
  have hLold_lt : ∀ z ∈ (sc.lockBdry u).verts, z < m := fun z hz => (sc.lockBdry_bounds u z hz).2
  have hFold_lt : ∀ z ∈ (sc.fuseBdry v).verts, z < m := fun z hz => (sc.fuseBdry_bounds v z hz).2
  let H := handleTriangles (sc.lockBdry u) L_new P M
    (disjoint_lt_mkCircle3 hLold_lt (by omega))
    (disjoint_lt_mkCircle3 hLold_lt (by omega))
    (disjoint_lt_mkCircle3 hLold_lt (by omega))
    (disjoint_mkCircle3_of_add (by omega))
    (disjoint_mkCircle3_of_add (by omega))
    (disjoint_mkCircle3_of_add (by omega))
  let C_PJ := prismTriangles P J (disjoint_mkCircle3_of_add (by omega))
  let C_FJ := prismTriangles (sc.fuseBdry v) J (disjoint_lt_mkCircle3 hFold_lt (by omega))
  let C_JN := prismTriangles J F_new (disjoint_mkCircle3_of_add (by omega))
  { top := m + 16
    lockTri := fun x => if x = u then sc.lockTri u ∪ H else sc.lockTri x
    fuseTri := fun x => if x = v then sc.fuseTri v ∪ C_PJ ∪ C_FJ ∪ C_JN else sc.fuseTri x
    lockBdry := fun x => if x = u then L_new else sc.lockBdry x
    fuseBdry := fun x => if x = v then F_new else sc.fuseBdry x
    detonator := sc.detonator
    edgeCyl := fun a b =>
      if a = u ∧ b = v then C_PJ ∪ C_JN
      else if b = v ∧ hasArcChild a v = true then sc.edgeCyl a v ∪ C_FJ ∪ C_JN
      else sc.edgeCyl a b
    pinchCircle := fun a b => if a = u ∧ b = v then P else sc.pinchCircle a b
    lockOutCircles := fun x => if x = u then insert P (sc.lockOutCircles u) else sc.lockOutCircles x
    fuseInPins := fun x => if x = v then insert (u, P) (sc.fuseInPins v) else sc.fuseInPins x
    base_le_top := by have := sc.base_le_top; omega
    lockBdry_bounds := fun x z hz => by
      split_ifs at hz with hxu
      · have hb := mkCircle3_verts_bounds m hz
        have hbt := sc.base_le_top
        omega
      · obtain ⟨h1, h2⟩ := sc.lockBdry_bounds x z hz
        exact ⟨h1, by omega⟩
    fuseBdry_bounds := fun x z hz => by
      split_ifs at hz with hxv
      · have hb := mkCircle3_verts_bounds (m + 12) hz
        have hbt := sc.base_le_top
        omega
      · obtain ⟨h1, h2⟩ := sc.fuseBdry_bounds x z hz
        exact ⟨h1, by omega⟩ }

/-- Unary `forgetVertex u` WiPS step (`top` advances by `16`, unifying `lockBdry u` and
`fuseBdry u` on `B_new = mkCircle3 sc.top`). -/
@[expose, simps] def stepForgetVert {V : Type*} [DecidableEq V] {base : ℕ} (u : V)
    (hasArcChild : V → V → Bool) (sc : WipsState V base) : WipsState V base :=
  let m := sc.top
  let B_new := mkCircle3 m
  have hLold_lt : ∀ z ∈ (sc.lockBdry u).verts, z < m := fun z hz => (sc.lockBdry_bounds u z hz).2
  have hFold_lt : ∀ z ∈ (sc.fuseBdry u).verts, z < m := fun z hz => (sc.fuseBdry_bounds u z hz).2
  let C_LB := prismTriangles (sc.lockBdry u) B_new (disjoint_lt_mkCircle3 hLold_lt le_rfl)
  let C_FB := prismTriangles (sc.fuseBdry u) B_new (disjoint_lt_mkCircle3 hFold_lt le_rfl)
  { top := m + 16
    lockTri := fun x => if x = u then sc.lockTri u ∪ C_LB else sc.lockTri x
    fuseTri := fun x => if x = u then sc.fuseTri u ∪ C_FB else sc.fuseTri x
    lockBdry := fun x => if x = u then B_new else sc.lockBdry x
    fuseBdry := fun x => if x = u then B_new else sc.fuseBdry x
    detonator := sc.detonator
    edgeCyl := fun a b =>
      if b = u ∧ hasArcChild a u = true then sc.edgeCyl a u ∪ C_FB else sc.edgeCyl a b
    pinchCircle := sc.pinchCircle
    lockOutCircles := sc.lockOutCircles
    fuseInPins := sc.fuseInPins
    base_le_top := by have := sc.base_le_top; omega
    lockBdry_bounds := fun x z hz => by
      split_ifs at hz with hxu
      · have hb := mkCircle3_verts_bounds m hz
        have hbt := sc.base_le_top
        omega
      · obtain ⟨h1, h2⟩ := sc.lockBdry_bounds x z hz
        exact ⟨h1, by omega⟩
    fuseBdry_bounds := fun x z hz => by
      split_ifs at hz with hxu
      · have hb := mkCircle3_verts_bounds m hz
        have hbt := sc.base_le_top
        omega
      · obtain ⟨h1, h2⟩ := sc.fuseBdry_bounds x z hz
        exact ⟨h1, by omega⟩ }

/-- Binary `join` WiPS step synchronizing `sl` (`[base, sl.top)`) and `sr` (`[sl.top, sr.top)`)
across `bagList` (allocating `9` vertices per vertex in `bagList` plus `3` guard vertices). -/
@[expose, simps] def stepJoin {V : Type*} [DecidableEq V] {base : ℕ} (bagList : List V)
    (subL : Finset V) (hasArcL hasArcR : V → V → Bool)
    (sl : WipsState V base) (sr : WipsState V sl.top) : WipsState V base :=
  let m := sr.top
  let jCircle (x : V) : Circle3 := mkCircle3 (m + 9 * bagList.idxOf x)
  let fNew (x : V) : Circle3 := mkCircle3 (m + 9 * bagList.idxOf x + 3)
  let lNew (x : V) : Circle3 := mkCircle3 (m + 9 * bagList.idxOf x + 6)
  have hLL_LR : ∀ x : V, Disjoint (sl.lockBdry x).verts (sr.lockBdry x).verts := fun x =>
    disjoint_of_lt_ge (fun z hz => (sl.lockBdry_bounds x z hz).2)
      (fun z hz => (sr.lockBdry_bounds x z hz).1)
  have hLR_LN : ∀ x : V, Disjoint (sr.lockBdry x).verts (lNew x).verts := fun x =>
    disjoint_lt_mkCircle3 (m := m) (k := m + 9 * bagList.idxOf x + 6)
      (fun z hz => (sr.lockBdry_bounds x z hz).2) (by omega)
  have hLN_LL : ∀ x : V, Disjoint (lNew x).verts (sl.lockBdry x).verts := fun x =>
    (disjoint_lt_mkCircle3 (m := m) (k := m + 9 * bagList.idxOf x + 6)
      (fun z hz => (sl.lockBdry_bounds x z hz).2.trans_le (by have := sr.base_le_top; omega))
      (by omega)).symm
  have hFL_J : ∀ x : V, Disjoint (sl.fuseBdry x).verts (jCircle x).verts := fun x =>
    disjoint_lt_mkCircle3 (m := m) (k := m + 9 * bagList.idxOf x)
      (fun z hz => (sl.fuseBdry_bounds x z hz).2.trans_le (by have := sr.base_le_top; omega))
      (by omega)
  have hFR_J : ∀ x : V, Disjoint (sr.fuseBdry x).verts (jCircle x).verts := fun x =>
    disjoint_lt_mkCircle3 (m := m) (k := m + 9 * bagList.idxOf x)
      (fun z hz => (sr.fuseBdry_bounds x z hz).2) (by omega)
  have hJ_FN : ∀ x : V, Disjoint (jCircle x).verts (fNew x).verts := fun x =>
    disjoint_mkCircle3_of_add (a := m + 9 * bagList.idxOf x) (b := m + 9 * bagList.idxOf x + 3)
      (by omega)
  { top := m + 9 * bagList.length + 3
    lockTri := fun x =>
      if x ∈ bagList then
        sl.lockTri x ∪ sr.lockTri x ∪
          pantsTriangles (sl.lockBdry x) (sr.lockBdry x) (lNew x)
            (hLL_LR x) (hLR_LN x) (hLN_LL x)
      else sl.lockTri x ∪ sr.lockTri x
    fuseTri := fun x =>
      if x ∈ bagList then
        sl.fuseTri x ∪ sr.fuseTri x ∪
          prismTriangles (sl.fuseBdry x) (jCircle x) (hFL_J x) ∪
          prismTriangles (sr.fuseBdry x) (jCircle x) (hFR_J x) ∪
          prismTriangles (jCircle x) (fNew x) (hJ_FN x)
      else sl.fuseTri x ∪ sr.fuseTri x
    lockBdry := fun x =>
      if x ∈ bagList then lNew x else if x ∈ subL then sl.lockBdry x else sr.lockBdry x
    fuseBdry := fun x =>
      if x ∈ bagList then fNew x else if x ∈ subL then sl.fuseBdry x else sr.fuseBdry x
    detonator := fun x => if x ∈ subL then sl.detonator x else sr.detonator x
    edgeCyl := fun a b =>
      if b ∈ bagList then
        if hasArcL a b = true then
          sl.edgeCyl a b ∪ prismTriangles (sl.fuseBdry b) (jCircle b) (hFL_J b) ∪
            prismTriangles (jCircle b) (fNew b) (hJ_FN b)
        else if hasArcR a b = true then
          sr.edgeCyl a b ∪ prismTriangles (sr.fuseBdry b) (jCircle b) (hFR_J b) ∪
            prismTriangles (jCircle b) (fNew b) (hJ_FN b)
        else ∅
      else if hasArcL a b = true then sl.edgeCyl a b
      else if hasArcR a b = true then sr.edgeCyl a b
      else ∅
    pinchCircle := fun a b => if hasArcL a b = true then sl.pinchCircle a b else sr.pinchCircle a b
    lockOutCircles := fun x => sl.lockOutCircles x ∪ sr.lockOutCircles x
    fuseInPins := fun x => sl.fuseInPins x ∪ sr.fuseInPins x
    base_le_top := by
      have h1 := sl.base_le_top
      have h2 := sr.base_le_top
      omega
    lockBdry_bounds := fun x z hz => by
      have h1 := sl.base_le_top
      have h2 := sr.base_le_top
      split_ifs at hz with hxb hxL
      · have hidx : bagList.idxOf x < bagList.length := List.idxOf_lt_length_of_mem hxb
        have hb := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x + 6) hz
        omega
      · obtain ⟨ha, hb⟩ := sl.lockBdry_bounds x z hz
        omega
      · obtain ⟨ha, hb⟩ := sr.lockBdry_bounds x z hz
        omega
    fuseBdry_bounds := fun x z hz => by
      have h1 := sl.base_le_top
      have h2 := sr.base_le_top
      split_ifs at hz with hxb hxL
      · have hidx : bagList.idxOf x < bagList.length := List.idxOf_lt_length_of_mem hxb
        have hb := mkCircle3_verts_bounds (m + 9 * bagList.idxOf x + 3) hz
        omega
      · obtain ⟨ha, hb⟩ := sl.fuseBdry_bounds x z hz
        omega
      · obtain ⟨ha, hb⟩ := sr.fuseBdry_bounds x z hz
        omega }

/-- Inductive WiPS state constructed over `t : EdgeNiceTree V` starting at `base : ℕ`
(`00ARXIVmain.tex:2163-2460`). -/
@[expose] noncomputable def wipsBuild {V : Type*} [DecidableEq V] :
    EdgeNiceTree V → (base : ℕ) → WipsState V base
  | .leaf, base => stepLeaf V base
  | .introduceVertex v c, base => stepIntroVert v (wipsBuild c base)
  | .introduceEdge u v c, base => stepIntroEdge u v c.hasArc (wipsBuild c base)
  | .forgetVertex u c, base => stepForgetVert u c.hasArc (wipsBuild c base)
  | .join l r, base =>
      let sl := wipsBuild l base
      let sr := wipsBuild r sl.top
      stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc sl sr

@[simp] theorem wipsBuild_leaf {V : Type*} [DecidableEq V] (base : ℕ) :
    wipsBuild (.leaf : EdgeNiceTree V) base = stepLeaf V base := rfl
@[simp] theorem wipsBuild_introduceVertex {V : Type*} [DecidableEq V] (v : V)
    (c : EdgeNiceTree V) (base : ℕ) :
    wipsBuild (.introduceVertex v c) base = stepIntroVert v (wipsBuild c base) := rfl
@[simp] theorem wipsBuild_introduceEdge {V : Type*} [DecidableEq V] (u v : V)
    (c : EdgeNiceTree V) (base : ℕ) :
    wipsBuild (.introduceEdge u v c) base = stepIntroEdge u v c.hasArc (wipsBuild c base) := rfl
@[simp] theorem wipsBuild_forgetVertex {V : Type*} [DecidableEq V] (u : V)
    (c : EdgeNiceTree V) (base : ℕ) :
    wipsBuild (.forgetVertex u c) base = stepForgetVert u c.hasArc (wipsBuild c base) := rfl
@[simp] theorem wipsBuild_join {V : Type*} [DecidableEq V] (l r : EdgeNiceTree V) (base : ℕ) :
    wipsBuild (.join l r) base =
      stepJoin l.bag.toList l.subtreeVerts l.hasArc r.hasArc
        (wipsBuild l base) (wipsBuild r (wipsBuild l base).top) := rfl

/-- Simplicial complex $Y_t$ constructed by WiPS at node `t : EdgeNiceTree V`. -/
@[expose] noncomputable def wipsComplex {V : Type*} [DecidableEq V]
    (t : EdgeNiceTree V) (base : ℕ) : _root_.PreAbstractSimplicialComplex ℕ :=
  triComplex ((wipsBuild t base).allTris t.subtreeVerts)

theorem wipsComplex_eq_triComplex {V : Type*} [DecidableEq V] (t : EdgeNiceTree V) (base : ℕ) :
    wipsComplex t base = triComplex ((wipsBuild t base).allTris t.subtreeVerts) := rfl

end Construction

/-! ### Full Inductive Invariant (`WipsInvariant`) and Preservation Proof -/

section Invariant

/-- Complete structural and topological induction hypothesis of the WiPS construction at node `t`
(`00ARXIVmain.tex:2119-2145`). -/
structure WipsInvariant {V : Type*} [DecidableEq V] (t : EdgeNiceTree V) (base : ℕ)
    (S : WipsState V base) : Prop where
  /-- Outside `t.subtreeVerts`, lock/fuse simplices and pinch records are empty. -/
  empty_outside : ∀ w, w ∉ t.subtreeVerts →
    S.lockTri w = ∅ ∧ S.fuseTri w = ∅ ∧ S.lockOutCircles w = ∅ ∧ S.fuseInPins w = ∅
  /-- Outside `t.processedGraph`, `edgeCyl` is empty. -/
  edgeCyl_outside : ∀ a b, ¬ t.processedGraph.Adj a b → S.edgeCyl a b = ∅
  /-- Every triangle in `vertexTris w` has cardinality `3` and vertices in `[base, S.top)`. -/
  tri_bounds : ∀ w τ, τ ∈ S.vertexTris w → τ.card = 3 ∧ ∀ z ∈ τ, base ≤ z ∧ z < S.top
  /-- Outgoing pinch circles lie in `[base, S.top)` and avoid the active boundary circles of `w`. -/
  outCircles_bounds : ∀ w P, P ∈ S.lockOutCircles w →
    (∀ z ∈ P.verts, base ≤ z ∧ z < S.top) ∧
    Disjoint P.verts (S.lockBdry w).verts ∧
    (w ∈ t.bag → Disjoint P.verts (S.fuseBdry w).verts)
  /-- Incoming fuse pinches arise from processed arcs and lie in the sender's `lockOutCircles`. -/
  inPins_valid : ∀ v p, p ∈ S.fuseInPins v →
    t.processedGraph.Adj p.1 v ∧ p.2 ∈ S.lockOutCircles p.1 ∧
    Disjoint p.2.verts (S.fuseBdry v).verts
  /-- Every introduced vertex `w ∈ t.subtreeVerts` has `detonator w ∈ lockTri w`. -/
  detonator_mem : ∀ w ∈ t.subtreeVerts, S.detonator w ∈ S.lockTri w
  /-- Forgotten vertices satisfy $\mathcal{L}_B(w) = \mathcal{F}_B(w)$. -/
  bdry_eq_forgotten : ∀ w ∈ t.subtreeVerts, w ∉ t.bag → S.lockBdry w = S.fuseBdry w
  /-- Distinct lock gadgets are completely vertex-disjoint on `t.subtreeVerts`. -/
  lockVerts_disj : ∀ w₁ ∈ t.subtreeVerts, ∀ w₂ ∈ t.subtreeVerts, w₁ ≠ w₂ →
    Disjoint (S.lockVerts w₁) (S.lockVerts w₂)
  /-- Distinct fuse gadgets are completely vertex-disjoint on `t.subtreeVerts`. -/
  fuseVerts_disj : ∀ w₁ ∈ t.subtreeVerts, ∀ w₂ ∈ t.subtreeVerts, w₁ ≠ w₂ →
    Disjoint (S.fuseVerts w₁) (S.fuseVerts w₂)
  /-- Active bag boundary circles are vertex-disjoint from all opposite-type gadgets. -/
  activeBdry_disj : ∀ w ∈ t.bag,
    (∀ v ∈ t.subtreeVerts, Disjoint (S.lockBdry w).verts (S.fuseVerts v)) ∧
    (∀ u ∈ t.subtreeVerts, Disjoint (S.fuseBdry w).verts (S.lockVerts u))
  /-- Lock and fuse 2-simplex sets are disjoint, and distinct vertex gadgets have disjoint
  2-simplices. -/
  pieces_disj : (∀ w, Disjoint (S.lockTri w) (S.fuseTri w)) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (S.vertexTris w₁) (S.vertexTris w₂))
  /-- Exact characterization of 2-element edges shared between `lockTri u` and `fuseTri v`. -/
  lock_fuse_shared : ∀ u v, ∀ τ₁ ∈ S.lockTri u, ∀ τ₂ ∈ S.fuseTri v, ∀ e : Finset ℕ,
    e.card = 2 → e ⊆ τ₁ → e ⊆ τ₂ →
      (u = v ∧ u ∉ t.bag ∧ e ∈ (S.lockBdry u).edges) ∨
      (u ≠ v ∧ ∃ P, (u, P) ∈ S.fuseInPins v ∧ P ∈ S.lockOutCircles u ∧ e ∈ P.edges)
  /-- **Crucial Property (1)**: deleting any 2-simplex of `lockTri w` peels `lockTri w` modulo
  `(lockBdry w).edges ∪ lockOutEdges w`. -/
  lock_peel_erase : ∀ w ∈ t.subtreeVerts, ∀ τ ∈ S.lockTri w,
    PeelsTo (↑((S.lockBdry w).edges ∪ S.lockOutEdges w)) ((S.lockTri w).erase τ) ∅
  /-- **Crucial Property (3)**: from an exposed `lockBdry w`, `lockTri w` peels modulo
  `lockOutEdges w`. -/
  lock_peel_bdry : ∀ w ∈ t.subtreeVerts, PeelsTo (↑(S.lockOutEdges w)) (S.lockTri w) ∅
  /-- **Crucial Property (2)**: once incoming locks release their pinches, `fuseTri w` peels modulo
  `(fuseBdry w).edges`. -/
  fuse_peel_bdry : ∀ w ∈ t.subtreeVerts, PeelsTo (↑(S.fuseBdry w).edges) (S.fuseTri w) ∅
  /-- **Crucial Property (4)**: `lockTri w` is a 2-core away from `(lockBdry w).edges` and covers
  every edge of `(lockBdry w).edges`. -/
  lock_twoCore : ∀ w ∈ t.subtreeVerts,
    (∀ τ ∈ S.lockTri w, ∀ z ∈ τ,
      τ.erase z ∈ (S.lockBdry w).edges ∨ ∃ τ' ∈ S.lockTri w, τ' ≠ τ ∧ τ.erase z ⊂ τ') ∧
    (∀ e ∈ (S.lockBdry w).edges, ∃ τ ∈ S.lockTri w, e ⊂ τ)
  /-- **Crucial Property (5)**: for every processed arc `(u, v)`, `edgeCyl u v ⊆ fuseTri v` is a
  nonempty cylinder 2-core connecting `pinchCircle u v` (covered inside `lockTri u`) to
  `fuseBdry v`. -/
  edgeCyl_props : ∀ u v, t.processedGraph.Adj u v →
    S.edgeCyl u v ⊆ S.fuseTri v ∧
    (S.edgeCyl u v).Nonempty ∧
    S.pinchCircle u v ∈ S.lockOutCircles u ∧
    (∀ e ∈ (S.pinchCircle u v).edges, ∃ τ ∈ S.lockTri u, e ⊂ τ) ∧
    (∀ e ∈ (S.fuseBdry v).edges, ∃ τ ∈ S.edgeCyl u v, e ⊂ τ) ∧
    (∀ τ ∈ S.edgeCyl u v, ∀ z ∈ τ,
      τ.erase z ∈ (S.pinchCircle u v).edges ∪ (S.fuseBdry v).edges ∨
        ∃ τ' ∈ S.edgeCyl u v, τ' ≠ τ ∧ τ.erase z ⊂ τ')
  /-- Every 1-simplex on an active bag boundary circle has coface degree `1`, and every 1-simplex
  anywhere in `Y_t` has top coface degree at most `3`. -/
  coface_deg : ∀ e : Finset ℕ, e.card = 2 →
    (∀ w ∈ t.bag, e ∈ (S.lockBdry w).edges ∪ (S.fuseBdry w).edges →
      ((S.allTris t.subtreeVerts).filter (e ⊆ ·)).card = 1) ∧
    ((S.allTris t.subtreeVerts).filter (e ⊆ ·)).card ≤ 3

/-! #### Reusable gluing lemmas for 2-cores, boundary coverage, and `PeelsTo` -/

theorem exists_ssubset_of_filter_pos {T : Finset (Finset ℕ)}
    (hT3 : ∀ τ ∈ T, τ.card = 3) {e : Finset ℕ} (he2 : e.card = 2)
    (hpos : 0 < (T.filter (e ⊆ ·)).card) :
    ∃ τ ∈ T, e ⊂ τ := by
  obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hpos
  obtain ⟨hτT, heτ⟩ := Finset.mem_filter.mp hτ
  have hτ3 := hT3 τ hτT
  exact ⟨τ, hτT, Finset.ssubset_iff_subset_ne.mpr ⟨heτ, fun h => by rw [h] at he2; omega⟩⟩

theorem twoCore_glue_along_circle {T₁ T₂ : Finset (Finset ℕ)} {B₁ C B₂ : Circle3}
    (hdisj : Disjoint T₁ T₂)
    (hc₁ : ∀ τ ∈ T₁, ∀ z ∈ τ,
      τ.erase z ∈ B₁.edges ∪ C.edges ∨ ∃ τ' ∈ T₁, τ' ≠ τ ∧ τ.erase z ⊂ τ')
    (hc₂ : ∀ τ ∈ T₂, ∀ z ∈ τ,
      τ.erase z ∈ C.edges ∪ B₂.edges ∨ ∃ τ' ∈ T₂, τ' ≠ τ ∧ τ.erase z ⊂ τ')
    (hcov₁ : ∀ e ∈ C.edges, ∃ τ ∈ T₁, e ⊂ τ)
    (hcov₂ : ∀ e ∈ C.edges, ∃ τ ∈ T₂, e ⊂ τ) :
    ∀ τ ∈ T₁ ∪ T₂, ∀ z ∈ τ,
      τ.erase z ∈ B₁.edges ∪ B₂.edges ∨ ∃ τ' ∈ T₁ ∪ T₂, τ' ≠ τ ∧ τ.erase z ⊂ τ' := by
  intro τ hτ z hz
  rcases Finset.mem_union.mp hτ with hτ₁ | hτ₂
  · rcases hc₁ τ hτ₁ z hz with he | ⟨τ', hτ'₁, hne, hss⟩
    · rcases Finset.mem_union.mp he with hB₁ | hC
      · exact Or.inl (Finset.mem_union_left _ hB₁)
      · obtain ⟨τ', hτ'₂, hss⟩ := hcov₂ _ hC
        exact Or.inr ⟨τ', Finset.mem_union_right _ hτ'₂,
          fun heq => Finset.disjoint_left.mp hdisj hτ₁ (heq ▸ hτ'₂), hss⟩
    · exact Or.inr ⟨τ', Finset.mem_union_left _ hτ'₁, hne, hss⟩
  · rcases hc₂ τ hτ₂ z hz with he | ⟨τ', hτ'₂, hne, hss⟩
    · rcases Finset.mem_union.mp he with hC | hB₂
      · obtain ⟨τ', hτ'₁, hss⟩ := hcov₁ _ hC
        exact Or.inr ⟨τ', Finset.mem_union_left _ hτ'₁,
          fun heq => Finset.disjoint_left.mp hdisj hτ'₁ (heq.symm ▸ hτ₂), hss⟩
      · exact Or.inl (Finset.mem_union_right _ hB₂)
    · exact Or.inr ⟨τ', Finset.mem_union_right _ hτ'₂, hne, hss⟩

theorem twoCore_lock_glue {T₁ T₂ : Finset (Finset ℕ)} {C B₂ : Circle3}
    (hdisj : Disjoint T₁ T₂)
    (hc₁ : ∀ τ ∈ T₁, ∀ z ∈ τ, τ.erase z ∈ C.edges ∨ ∃ τ' ∈ T₁, τ' ≠ τ ∧ τ.erase z ⊂ τ')
    (hc₂ : ∀ τ ∈ T₂, ∀ z ∈ τ,
      τ.erase z ∈ C.edges ∪ B₂.edges ∨ ∃ τ' ∈ T₂, τ' ≠ τ ∧ τ.erase z ⊂ τ')
    (hcov₁ : ∀ e ∈ C.edges, ∃ τ ∈ T₁, e ⊂ τ)
    (hcov₂ : ∀ e ∈ C.edges, ∃ τ ∈ T₂, e ⊂ τ) :
    ∀ τ ∈ T₁ ∪ T₂, ∀ z ∈ τ,
      τ.erase z ∈ B₂.edges ∨ ∃ τ' ∈ T₁ ∪ T₂, τ' ≠ τ ∧ τ.erase z ⊂ τ' := by
  intro τ hτ z hz
  rcases Finset.mem_union.mp hτ with hτ₁ | hτ₂
  · rcases hc₁ τ hτ₁ z hz with hC | ⟨τ', hτ'₁, hne, hss⟩
    · obtain ⟨τ', hτ'₂, hss⟩ := hcov₂ _ hC
      exact Or.inr ⟨τ', Finset.mem_union_right _ hτ'₂,
        fun heq => Finset.disjoint_left.mp hdisj hτ₁ (heq ▸ hτ'₂), hss⟩
    · exact Or.inr ⟨τ', Finset.mem_union_left _ hτ'₁, hne, hss⟩
  · rcases hc₂ τ hτ₂ z hz with he | ⟨τ', hτ'₂, hne, hss⟩
    · rcases Finset.mem_union.mp he with hC | hB₂
      · obtain ⟨τ', hτ'₁, hss⟩ := hcov₁ _ hC
        exact Or.inr ⟨τ', Finset.mem_union_left _ hτ'₁,
          fun heq => Finset.disjoint_left.mp hdisj hτ'₁ (heq.symm ▸ hτ₂), hss⟩
      · exact Or.inl hB₂
    · exact Or.inr ⟨τ', Finset.mem_union_right _ hτ'₂, hne, hss⟩

theorem lockVerts_bounds {V : Type*} [DecidableEq V] {t : EdgeNiceTree V} {base : ℕ}
    {S : WipsState V base} (hinv : WipsInvariant t base S) (w : V) {z : ℕ}
    (hz : z ∈ S.lockVerts w) : base ≤ z ∧ z < S.top := by
  rcases Finset.mem_union.mp hz with htri | hbd
  · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
    exact (hinv.tri_bounds w τ (Finset.mem_union_left _ hτ)).2 z hzτ
  · exact S.lockBdry_bounds w z hbd

theorem fuseVerts_bounds {V : Type*} [DecidableEq V] {t : EdgeNiceTree V} {base : ℕ}
    {S : WipsState V base} (hinv : WipsInvariant t base S) (w : V) {z : ℕ}
    (hz : z ∈ S.fuseVerts w) : base ≤ z ∧ z < S.top := by
  rcases Finset.mem_union.mp hz with htri | hbd
  · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
    exact (hinv.tri_bounds w τ (Finset.mem_union_right _ hτ)).2 z hzτ
  · exact S.fuseBdry_bounds w z hbd

theorem allTris_bounds {V : Type*} [DecidableEq V] {t : EdgeNiceTree V} {base : ℕ}
    {S : WipsState V base} (hinv : WipsInvariant t base S) {τ : Finset ℕ}
    (hτ : τ ∈ S.allTris t.subtreeVerts) :
    τ.card = 3 ∧ ∀ z ∈ τ, base ≤ z ∧ z < S.top := by
  obtain ⟨w, _, hτw⟩ := Finset.mem_biUnion.mp hτ
  exact hinv.tri_bounds w τ hτw

theorem filter_allTris_empty_of_not_bounds {V : Type*} [DecidableEq V]
    {t : EdgeNiceTree V} {base : ℕ} {S : WipsState V base} (hinv : WipsInvariant t base S)
    {e : Finset ℕ} (hnot : ¬ ∀ z ∈ e, base ≤ z ∧ z < S.top) :
    (S.allTris t.subtreeVerts).filter (e ⊆ ·) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro τ hτ heτ
  exact hnot fun z hz => (allTris_bounds hinv hτ).2 z (heτ hz)

/-! #### Preservation across `.leaf` and `.introduceVertex` -/

theorem wipsInvariant_leaf {V : Type*} [DecidableEq V] (base : ℕ) :
    WipsInvariant (.leaf : EdgeNiceTree V) base (stepLeaf V base) where
  empty_outside _ _ := ⟨rfl, rfl, rfl, rfl⟩
  edgeCyl_outside _ _ _ := rfl
  tri_bounds _ _ h := by simp [WipsState.vertexTris, stepLeaf] at h
  outCircles_bounds _ _ h := by simp [stepLeaf] at h
  inPins_valid _ _ h := by simp [stepLeaf] at h
  detonator_mem _ h := by simp at h
  bdry_eq_forgotten _ h := by simp at h
  lockVerts_disj _ h := by simp at h
  fuseVerts_disj _ h := by simp at h
  activeBdry_disj _ h := by simp at h
  pieces_disj := ⟨fun _ => Finset.disjoint_empty_left _,
    fun _ _ _ => Finset.disjoint_empty_left _⟩
  lock_fuse_shared _ _ _ h := by simp [stepLeaf] at h
  lock_peel_erase _ h := by simp at h
  lock_peel_bdry _ h := by simp at h
  fuse_peel_bdry _ h := by simp at h
  lock_twoCore _ h := by simp at h
  edgeCyl_props _ _ h := h.elim
  coface_deg _ _ := ⟨fun _ h => by simp at h,
    by simp [WipsState.allTris]⟩

theorem wipsInvariant_introduceVertex {V : Type*} [DecidableEq V]
    {v : V} {c : EdgeNiceTree V} {base : ℕ} {sc : WipsState V base}
    (hv_not : v ∉ c.subtreeVerts) (hc_val : c.Valid) (ih : WipsInvariant c base sc) :
    WipsInvariant (.introduceVertex v c) base (stepIntroVert v sc) := by
  let m := sc.top
  let L0 := mkCircle3 (m + 1)
  let freeC := mkCircle3 (m + 4)
  let F0 := mkCircle3 (m + 7)
  have hapex : m ∉ L0.verts := fun h => by have := (mkCircle3_verts_bounds (m + 1) h).1; omega
  have hfreeF0 : Disjoint freeC.verts F0.verts := disjoint_mkCircle3_of_add (by omega)
  let Cap := capTriangles m L0 hapex
  let Pr := prismTriangles freeC F0 hfreeF0
  let S := stepIntroVert v sc
  obtain ⟨hCap_bd, hCap_peel0, hCap_erase, hCap_core, hCap_deg⟩ := capTriangles_props m L0 hapex
  obtain ⟨hPr_bd, hPr_peelU, _, _, _, hPr_deg⟩ := prismTriangles_props freeC F0 hfreeF0
  have hbt := sc.base_le_top
  have hCap_range : ∀ z ∈ insert m L0.verts, m ≤ z ∧ z < m + 4 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzL
    · omega
    · have := mkCircle3_verts_bounds (m + 1) hzL; omega
  have hPr_range : ∀ z ∈ freeC.verts ∪ F0.verts, m + 4 ≤ z ∧ z < m + 10 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · have := mkCircle3_verts_bounds (m + 4) hz1; omega
    · have := mkCircle3_verts_bounds (m + 7) hz2; omega
  have hallTris_eq : S.allTris (EdgeNiceTree.introduceVertex v c).subtreeVerts =
      sc.allTris c.subtreeVerts ∪ (Cap ∪ Pr) := by
    ext τ
    simp only [WipsState.allTris, EdgeNiceTree.subtreeVerts_introduceVertex, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨w, rfl | hw, hτ⟩
      · right; simpa [S, stepIntroVert, WipsState.vertexTris, Cap, Pr] using hτ
      · have hwv : w ≠ v := fun h => hv_not (h ▸ hw)
        left; exact ⟨w, hw, by simpa [S, stepIntroVert, WipsState.vertexTris, hwv] using hτ⟩
    · rintro (⟨w, hw, hτ⟩ | hτ)
      · have hwv : w ≠ v := fun h => hv_not (h ▸ hw)
        exact ⟨w, Or.inr hw, by simpa [S, stepIntroVert, WipsState.vertexTris, hwv] using hτ⟩
      · exact ⟨v, Or.inl rfl, by simpa [S, stepIntroVert, WipsState.vertexTris, Cap, Pr] using hτ⟩
  refine
    { empty_outside := fun w hw => ?_
      edgeCyl_outside := fun a b hab => ih.edgeCyl_outside a b hab
      tri_bounds := fun w τ hτ => ?_
      outCircles_bounds := fun w P hP => ?_
      inPins_valid := fun w p hp => ?_
      detonator_mem := fun w hw => ?_
      bdry_eq_forgotten := fun w hw hnb => ?_
      lockVerts_disj := fun w₁ hw₁ w₂ hw₂ hne => ?_
      fuseVerts_disj := fun w₁ hw₁ w₂ hw₂ hne => ?_
      activeBdry_disj := fun w hw => ?_
      pieces_disj := ⟨fun w => ?_, fun w₁ w₂ hne => ?_⟩
      lock_fuse_shared := fun u w τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ => ?_
      lock_peel_erase := fun w hw τ hτ => ?_
      lock_peel_bdry := fun w hw => ?_
      fuse_peel_bdry := fun w hw => ?_
      lock_twoCore := fun w hw => ?_
      edgeCyl_props := fun u w hadj => ?_
      coface_deg := fun e he2 => ?_ }
  · simp only [EdgeNiceTree.subtreeVerts_introduceVertex, Finset.mem_insert, not_or] at hw
    simp [stepIntroVert, hw.1, ih.empty_outside w hw.2]
  · dsimp only [WipsState.vertexTris, S, stepIntroVert] at hτ ⊢
    split_ifs at hτ with hwv
    · rcases Finset.mem_union.mp hτ with hC | hP
      · obtain ⟨hc3, hsub⟩ := hCap_bd τ hC
        exact ⟨hc3, fun z hz => by have := hCap_range z (hsub hz); omega⟩
      · obtain ⟨hc3, hsub⟩ := hPr_bd τ hP
        exact ⟨hc3, fun z hz => by have := hPr_range z (hsub hz); omega⟩
    · obtain ⟨hc3, hbd⟩ := ih.tri_bounds w τ hτ
      exact ⟨hc3, fun z hz => ⟨(hbd z hz).1, (hbd z hz).2.trans_le (by omega)⟩⟩
  · dsimp only [S, stepIntroVert] at hP ⊢
    split_ifs at hP with hwv
    · exact (Finset.notMem_empty P hP).elim
    · obtain ⟨h1, h2, h3⟩ := ih.outCircles_bounds w P hP
      simp only [hwv, ↓reduceIte, EdgeNiceTree.bag_introduceVertex, Finset.mem_insert, false_or]
      exact ⟨fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.trans_le (by omega)⟩, h2, h3⟩
  · dsimp only [S, stepIntroVert] at hp ⊢
    split_ifs at hp with hwv
    · exact (Finset.notMem_empty p hp).elim
    · obtain ⟨hadj, hp_out, hdisj⟩ := ih.inPins_valid w p hp
      have hp1_ne : p.1 ≠ v := fun h => hv_not (h ▸ (hc_val.adj_mem_subtreeVerts hadj).1)
      simp only [EdgeNiceTree.processedGraph_introduceVertex, hp1_ne, hwv, ↓reduceIte]
      exact ⟨hadj, hp_out, hdisj⟩
  · rcases Finset.mem_insert.mp hw with rfl | hwc
    · simp [stepIntroVert, capDetonator_mem]
    · have hwv : w ≠ v := fun h => hv_not (h ▸ hwc)
      simpa [S, stepIntroVert, hwv] using ih.detonator_mem w hwc
  · simp only [EdgeNiceTree.subtreeVerts_introduceVertex, Finset.mem_insert] at hw
    simp only [EdgeNiceTree.bag_introduceVertex, Finset.mem_insert, not_or] at hnb
    have hwc := hw.resolve_left hnb.1
    simpa [S, stepIntroVert, hnb.1] using ih.bdry_eq_forgotten w hwc hnb.2
  · have hl_range : ∀ x ∈ (EdgeNiceTree.introduceVertex v c).subtreeVerts,
        (x = v → ∀ z ∈ S.lockVerts x, m ≤ z ∧ z < m + 4) ∧
        (x ≠ v → S.lockVerts x = sc.lockVerts x) := by
      intro x _
      refine ⟨fun hxv z hz => ?_, fun hxv => by simp [WipsState.lockVerts, S, stepIntroVert, hxv]⟩
      subst hxv
      simp only [WipsState.lockVerts, S, stepIntroVert, ↓reduceIte, Finset.mem_union,
        Finset.mem_biUnion, id_eq] at hz
      rcases hz with ⟨τ, hτ, hzτ⟩ | hzL
      · exact hCap_range z ((hCap_bd τ hτ).2 hzτ)
      · exact hCap_range z (Finset.mem_insert_of_mem hzL)
    by_cases h1 : w₁ = v
    · have h2 : w₂ ≠ v := h1 ▸ hne.symm
      have hw₂c := (Finset.mem_insert.mp hw₂).resolve_left h2
      rw [(hl_range w₂ hw₂).2 h2]
      exact (disjoint_of_lt_ge (fun z hz => (lockVerts_bounds ih w₂ hz).2)
        (fun z hz => ((hl_range w₁ hw₁).1 h1 z hz).1)).symm
    · by_cases h2 : w₂ = v
      · rw [(hl_range w₁ hw₁).2 h1]
        exact disjoint_of_lt_ge (fun z hz => (lockVerts_bounds ih w₁ hz).2)
          (fun z hz => ((hl_range w₂ hw₂).1 h2 z hz).1)
      · rw [(hl_range w₁ hw₁).2 h1, (hl_range w₂ hw₂).2 h2]
        exact ih.lockVerts_disj w₁ ((Finset.mem_insert.mp hw₁).resolve_left h1)
          w₂ ((Finset.mem_insert.mp hw₂).resolve_left h2) hne
  · have hf_range : ∀ x ∈ (EdgeNiceTree.introduceVertex v c).subtreeVerts,
        (x = v → ∀ z ∈ S.fuseVerts x, m + 4 ≤ z ∧ z < m + 10) ∧
        (x ≠ v → S.fuseVerts x = sc.fuseVerts x) := by
      intro x _
      refine ⟨fun hxv z hz => ?_, fun hxv => by simp [WipsState.fuseVerts, S, stepIntroVert, hxv]⟩
      subst hxv
      simp only [WipsState.fuseVerts, S, stepIntroVert, ↓reduceIte, Finset.mem_union,
        Finset.mem_biUnion, id_eq] at hz
      rcases hz with ⟨τ, hτ, hzτ⟩ | hzF
      · exact hPr_range z ((hPr_bd τ hτ).2 hzτ)
      · exact hPr_range z (Finset.mem_union_right _ hzF)
    by_cases h1 : w₁ = v
    · have h2 : w₂ ≠ v := h1 ▸ hne.symm
      rw [(hf_range w₂ hw₂).2 h2]
      exact (disjoint_of_lt_ge (fun z hz => (fuseVerts_bounds ih w₂ hz).2.trans_le (by omega))
        (fun z hz => ((hf_range w₁ hw₁).1 h1 z hz).1)).symm
    · by_cases h2 : w₂ = v
      · rw [(hf_range w₁ hw₁).2 h1]
        exact disjoint_of_lt_ge (fun z hz => (fuseVerts_bounds ih w₁ hz).2.trans_le (by omega))
          (fun z hz => ((hf_range w₂ hw₂).1 h2 z hz).1)
      · rw [(hf_range w₁ hw₁).2 h1, (hf_range w₂ hw₂).2 h2]
        exact ih.fuseVerts_disj w₁ ((Finset.mem_insert.mp hw₁).resolve_left h1)
          w₂ ((Finset.mem_insert.mp hw₂).resolve_left h2) hne
  · rcases Finset.mem_insert.mp hw with hwv | hwb
    · subst w
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.mp hx with hxv | hxc
        · subst x
          refine disjoint_of_lt_ge (m := m + 4) (fun z hz => ?_) (fun z hz => ?_)
          · simp only [stepIntroVert, ↓reduceIte] at hz
            exact (mkCircle3_verts_bounds (m + 1) hz).2
          · simp only [WipsState.fuseVerts, stepIntroVert, ↓reduceIte, Finset.mem_union,
              Finset.mem_biUnion, id_eq] at hz
            rcases hz with ⟨τ, hτ, hzτ⟩ | hzF
            · exact (hPr_range z ((hPr_bd τ hτ).2 hzτ)).1
            · exact (hPr_range z (Finset.mem_union_right _ hzF)).1
        · have hxv : x ≠ v := fun h => hv_not (h ▸ hxc)
          simp only [stepIntroVert, ↓reduceIte, WipsState.fuseVerts, hxv]
          exact (disjoint_of_lt_ge (fun z hz => (fuseVerts_bounds ih x hz).2)
            (fun z hz => by have := (mkCircle3_verts_bounds (m + 1) hz).1; omega)).symm
      · rcases Finset.mem_insert.mp hx with hxv | hxc
        · subst x
          refine (disjoint_of_lt_ge (m := m + 4) (fun z hz => ?_) (fun z hz => ?_)).symm
          · simp only [WipsState.lockVerts, stepIntroVert, ↓reduceIte, Finset.mem_union,
              Finset.mem_biUnion, id_eq] at hz
            rcases hz with ⟨τ, hτ, hzτ⟩ | hzL
            · exact (hCap_range z ((hCap_bd τ hτ).2 hzτ)).2
            · exact (hCap_range z (Finset.mem_insert_of_mem hzL)).2
          · simp only [stepIntroVert, ↓reduceIte] at hz
            have := (mkCircle3_verts_bounds (m + 7) hz).1; omega
        · have hxv : x ≠ v := fun h => hv_not (h ▸ hxc)
          simp only [stepIntroVert, ↓reduceIte, WipsState.lockVerts, hxv]
          exact (disjoint_of_lt_ge (fun z hz => (lockVerts_bounds ih x hz).2)
            (fun z hz => by have := (mkCircle3_verts_bounds (m + 7) hz).1; omega)).symm
    · have hwv : w ≠ v := fun h => hv_not (h ▸ c.bag_subset_subtreeVerts hwb)
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxc
        · simp only [stepIntroVert, hwv, ↓reduceIte, WipsState.fuseVerts]
          refine disjoint_of_lt_ge (fun z hz => (sc.lockBdry_bounds w z hz).2) (fun z hz => ?_)
          rcases Finset.mem_union.mp hz with htri | hzF
          · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
            have := (hPr_range z ((hPr_bd τ hτ).2 hzτ)).1; omega
          · have := (mkCircle3_verts_bounds (m + 7) hzF).1; omega
        · have hxv : x ≠ v := fun h => hv_not (h ▸ hxc)
          simpa [S, stepIntroVert, WipsState.fuseVerts, hwv, hxv] using
            (ih.activeBdry_disj w hwb).1 x hxc
      · rcases Finset.mem_insert.mp hx with rfl | hxc
        · simp only [stepIntroVert, hwv, ↓reduceIte, WipsState.lockVerts]
          refine disjoint_of_lt_ge (fun z hz => (sc.fuseBdry_bounds w z hz).2) (fun z hz => ?_)
          rcases Finset.mem_union.mp hz with htri | hzL
          · obtain ⟨τ, hτ, hzτ⟩ := Finset.mem_biUnion.mp htri
            exact (hCap_range z ((hCap_bd τ hτ).2 hzτ)).1
          · exact (hCap_range z (Finset.mem_insert_of_mem hzL)).1
        · have hxv : x ≠ v := fun h => hv_not (h ▸ hxc)
          simpa [S, stepIntroVert, WipsState.lockVerts, hwv, hxv] using
            (ih.activeBdry_disj w hwb).2 x hxc
  · dsimp only [S, stepIntroVert]
    split_ifs with hwv
    · refine Finset.disjoint_left.mpr fun τ hC hP => ?_
      obtain ⟨hc3, hsub1⟩ := hCap_bd τ hC
      obtain ⟨_, hsub2⟩ := hPr_bd τ hP
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
      have r1 := hCap_range z (hsub1 hz)
      have r2 := hPr_range z (hsub2 hz)
      omega
    · exact ih.pieces_disj.1 w
  · by_cases h1 : w₁ = v
    · have h2 : w₂ ≠ v := h1 ▸ hne.symm
      refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
      have hc3 : τ.card = 3 := by
        subst h1
        simp only [WipsState.vertexTris, stepIntroVert, ↓reduceIte, Finset.mem_union] at hτ₁
        exact hτ₁.elim (fun h => (hCap_bd τ h).1) (fun h => (hPr_bd τ h).1)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
      have hz_ge : m ≤ z := by
        subst h1
        simp only [WipsState.vertexTris, stepIntroVert, ↓reduceIte, Finset.mem_union] at hτ₁
        rcases hτ₁ with hC | hP
        · exact (hCap_range z ((hCap_bd τ hC).2 hz)).1
        · have := (hPr_range z ((hPr_bd τ hP).2 hz)).1; omega
      have hτ₂' : τ ∈ sc.vertexTris w₂ := by
        simpa [WipsState.vertexTris, S, stepIntroVert, h2] using hτ₂
      have hz_lt := ((ih.tri_bounds w₂ τ hτ₂').2 z hz).2
      omega
    · by_cases h2 : w₂ = v
      · refine Finset.disjoint_left.mpr fun τ hτ₁ hτ₂ => ?_
        have hτ₁' : τ ∈ sc.vertexTris w₁ := by
          simpa [WipsState.vertexTris, S, stepIntroVert, h1] using hτ₁
        obtain ⟨hc3, hbd₁⟩ := ih.tri_bounds w₁ τ hτ₁'
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < τ.card by omega)
        have hz_lt := (hbd₁ z hz).2
        subst h2
        simp only [WipsState.vertexTris, stepIntroVert, ↓reduceIte, Finset.mem_union] at hτ₂
        rcases hτ₂ with hC | hP
        · have := (hCap_range z ((hCap_bd τ hC).2 hz)).1; omega
        · have := (hPr_range z ((hPr_bd τ hP).2 hz)).1; omega
      · simpa [WipsState.vertexTris, S, stepIntroVert, h1, h2] using ih.pieces_disj.2 w₁ w₂ hne
  · obtain ⟨z, hze⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    dsimp only [S, stepIntroVert] at hτ₁ hτ₂
    split_ifs at hτ₁ with huv <;> split_ifs at hτ₂ with hwv
    · have r1 := hCap_range z ((hCap_bd τ₁ hτ₁).2 (he₁ hze))
      have r2 := hPr_range z ((hPr_bd τ₂ hτ₂).2 (he₂ hze))
      omega
    · have r1 := hCap_range z ((hCap_bd τ₁ hτ₁).2 (he₁ hze))
      have r2 := ((ih.tri_bounds w τ₂ (Finset.mem_union_right _ hτ₂)).2 z (he₂ hze)).2
      omega
    · have r1 := ((ih.tri_bounds u τ₁ (Finset.mem_union_left _ hτ₁)).2 z (he₁ hze)).2
      have r2 := hPr_range z ((hPr_bd τ₂ hτ₂).2 (he₂ hze))
      omega
    · rcases ih.lock_fuse_shared u w τ₁ hτ₁ τ₂ hτ₂ e he2 he₁ he₂ with
        ⟨rfl, hnb, heB⟩ | ⟨hne_uw, P, hp_in, hp_out, heP⟩
      · exact Or.inl ⟨rfl, by simp [huv, hnb],
          by simpa [S, stepIntroVert, huv] using heB⟩
      · exact Or.inr ⟨hne_uw, P, by simpa [S, stepIntroVert, hwv] using hp_in,
          by simpa [S, stepIntroVert, huv] using hp_out, heP⟩
  · rcases Finset.mem_insert.mp hw with rfl | hwc
    · simp only [stepIntroVert, ↓reduceIte, WipsState.lockOutEdges, Finset.biUnion_empty,
        Finset.union_empty] at hτ ⊢
      exact hCap_erase τ hτ
    · have hwv : w ≠ v := fun h => hv_not (h ▸ hwc)
      simpa [S, stepIntroVert, WipsState.lockOutEdges, hwv] using ih.lock_peel_erase w hwc τ
        (by simpa [S, stepIntroVert, hwv] using hτ)
  · rcases Finset.mem_insert.mp hw with rfl | hwc
    · simpa [S, stepIntroVert, WipsState.lockOutEdges] using hCap_peel0
    · have hwv : w ≠ v := fun h => hv_not (h ▸ hwc)
      simpa [S, stepIntroVert, WipsState.lockOutEdges, hwv] using ih.lock_peel_bdry w hwc
  · rcases Finset.mem_insert.mp hw with rfl | hwc
    · simpa [S, stepIntroVert] using hPr_peelU
    · have hwv : w ≠ v := fun h => hv_not (h ▸ hwc)
      simpa [S, stepIntroVert, hwv] using ih.fuse_peel_bdry w hwc
  · rcases Finset.mem_insert.mp hw with rfl | hwc
    · refine ⟨by simpa [S, stepIntroVert] using hCap_core, fun e he => ?_⟩
      simp only [stepIntroVert, ↓reduceIte] at he ⊢
      exact exists_ssubset_of_filter_pos (fun τ hτ => (hCap_bd τ hτ).1) (L0.edge_card he)
        (by rw [(hCap_deg e (L0.edge_card he)).1 he]; omega)
    · have hwv : w ≠ v := fun h => hv_not (h ▸ hwc)
      simpa [S, stepIntroVert, hwv] using ih.lock_twoCore w hwc
  · obtain ⟨hu_c, hw_c, _⟩ := hc_val.adj_mem_subtreeVerts hadj
    have huv : u ≠ v := fun h => hv_not (h ▸ hu_c)
    have hwv : w ≠ v := fun h => hv_not (h ▸ hw_c)
    simpa [S, stepIntroVert, huv, hwv] using ih.edgeCyl_props u w hadj
  · rw [hallTris_eq]
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    refine ⟨fun w hwb heB => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hwb with rfl | hwc_bag
      · simp only [stepIntroVert, ↓reduceIte] at heB
        rcases Finset.mem_union.mp heB with heL | heF
        · have hsub_L : e ⊆ insert m L0.verts :=
            (L0.edge_subset_verts heL).trans (Finset.subset_insert _ _)
          have hnot_c : (sc.allTris c.subtreeVerts).filter (e ⊆ ·) = ∅ :=
            filter_allTris_empty_of_not_bounds ih fun h => by
              have r1 := (h z₀ hz₀).2
              have r2 := (hCap_range z₀ (hsub_L hz₀)).1
              omega
          have hnot_P : Pr.filter (e ⊆ ·) = ∅ :=
            (hPr_deg e he2).2.2 fun h => by
              have r1 := (hCap_range z₀ (hsub_L hz₀)).2
              have r2 := (hPr_range z₀ (h hz₀)).1
              omega
          have hc1 : (Cap.filter (e ⊆ ·)).card = 1 := (hCap_deg e he2).1 heL
          have hle := (filter_union_card_le (sc.allTris c.subtreeVerts) (Cap ∪ Pr) (e ⊆ ·)).trans
            (Nat.add_le_add_left (filter_union_card_le Cap Pr (e ⊆ ·)) _)
          simp only [hnot_c, hnot_P, hc1, Finset.card_empty] at hle
          have hge : 1 ≤ ((sc.allTris c.subtreeVerts ∪ (Cap ∪ Pr)).filter (e ⊆ ·)).card := by
            rw [← hc1]
            exact Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.subset_union_left.trans Finset.subset_union_right))
          omega
        · have hsub_F : e ⊆ freeC.verts ∪ F0.verts :=
            (F0.edge_subset_verts heF).trans Finset.subset_union_right
          have hnot_c : (sc.allTris c.subtreeVerts).filter (e ⊆ ·) = ∅ :=
            filter_allTris_empty_of_not_bounds ih fun h => by
              have r1 := (h z₀ hz₀).2
              have r2 := (hPr_range z₀ (hsub_F hz₀)).1
              omega
          have hnot_C : Cap.filter (e ⊆ ·) = ∅ :=
            (hCap_deg e he2).2.2 fun h => by
              have r1 := (hCap_range z₀ (h hz₀)).2
              have r2 := (hPr_range z₀ (hsub_F hz₀)).1
              omega
          have hc1 : (Pr.filter (e ⊆ ·)).card = 1 :=
            (hPr_deg e he2).1 (Finset.mem_union_right _ heF)
          have hle := (filter_union_card_le (sc.allTris c.subtreeVerts) (Cap ∪ Pr) (e ⊆ ·)).trans
            (Nat.add_le_add_left (filter_union_card_le Cap Pr (e ⊆ ·)) _)
          simp only [hnot_c, hnot_C, hc1, Finset.card_empty] at hle
          have hge : 1 ≤ ((sc.allTris c.subtreeVerts ∪ (Cap ∪ Pr)).filter (e ⊆ ·)).card := by
            rw [← hc1]
            exact Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.subset_union_right.trans Finset.subset_union_right))
          omega
      · have hwv : w ≠ v := fun h => hv_not (h ▸ c.bag_subset_subtreeVerts hwc_bag)
        simp only [stepIntroVert, hwv, ↓reduceIte] at heB
        have hz₀_lt : z₀ < m := by
          rcases Finset.mem_union.mp heB with h1 | h2
          · exact (sc.lockBdry_bounds w z₀ (Circle3.edge_subset_verts h1 hz₀)).2
          · exact (sc.fuseBdry_bounds w z₀ (Circle3.edge_subset_verts h2 hz₀)).2
        have hnot_C : Cap.filter (e ⊆ ·) = ∅ :=
          (hCap_deg e he2).2.2 fun h => by have := (hCap_range z₀ (h hz₀)).1; omega
        have hnot_P : Pr.filter (e ⊆ ·) = ∅ :=
          (hPr_deg e he2).2.2 fun h => by have := (hPr_range z₀ (h hz₀)).1; omega
        have hc1 := (ih.coface_deg e he2).1 w hwc_bag heB
        have hle := (filter_union_card_le (sc.allTris c.subtreeVerts) (Cap ∪ Pr) (e ⊆ ·)).trans
          (Nat.add_le_add_left (filter_union_card_le Cap Pr (e ⊆ ·)) _)
        simp only [hnot_C, hnot_P, hc1, Finset.card_empty] at hle
        have hge : 1 ≤ ((sc.allTris c.subtreeVerts ∪ (Cap ∪ Pr)).filter (e ⊆ ·)).card := by
          rw [← hc1]
          exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
        omega
    · by_cases hall_lt : ∀ z ∈ e, base ≤ z ∧ z < m
      · have hnot_C : Cap.filter (e ⊆ ·) = ∅ :=
          (hCap_deg e he2).2.2 fun h => by
            have := (hall_lt z₀ hz₀).2; have := (hCap_range z₀ (h hz₀)).1; omega
        have hnot_P : Pr.filter (e ⊆ ·) = ∅ :=
          (hPr_deg e he2).2.2 fun h => by
            have := (hall_lt z₀ hz₀).2; have := (hPr_range z₀ (h hz₀)).1; omega
        have hle := (filter_union_card_le (sc.allTris c.subtreeVerts) (Cap ∪ Pr) (e ⊆ ·)).trans
          (Nat.add_le_add_left (filter_union_card_le Cap Pr (e ⊆ ·)) _)
        simp only [hnot_C, hnot_P, Finset.card_empty] at hle
        have hc_le := (ih.coface_deg e he2).2
        omega
      · have hnot_c := filter_allTris_empty_of_not_bounds ih hall_lt
        by_cases hsubC : e ⊆ insert m L0.verts
        · have hnot_P : Pr.filter (e ⊆ ·) = ∅ :=
            (hPr_deg e he2).2.2 fun h => by
              have := (hCap_range z₀ (hsubC hz₀)).2; have := (hPr_range z₀ (h hz₀)).1; omega
          have hC_le : (Cap.filter (e ⊆ ·)).card ≤ 2 := by
            by_cases heL : e ∈ L0.edges
            · rw [(hCap_deg e he2).1 heL]; omega
            · exact (hCap_deg e he2).2.1 heL
          have hle := (filter_union_card_le (sc.allTris c.subtreeVerts) (Cap ∪ Pr) (e ⊆ ·)).trans
            (Nat.add_le_add_left (filter_union_card_le Cap Pr (e ⊆ ·)) _)
          simp only [hnot_c, hnot_P, Finset.card_empty] at hle
          omega
        · have hnot_C : Cap.filter (e ⊆ ·) = ∅ := (hCap_deg e he2).2.2 hsubC
          have hP_le : (Pr.filter (e ⊆ ·)).card ≤ 2 := by
            by_cases heB : e ∈ freeC.edges ∪ F0.edges
            · rw [(hPr_deg e he2).1 heB]; omega
            · exact (hPr_deg e he2).2.1 heB
          have hle := (filter_union_card_le (sc.allTris c.subtreeVerts) (Cap ∪ Pr) (e ⊆ ·)).trans
            (Nat.add_le_add_left (filter_union_card_le Cap Pr (e ⊆ ·)) _)
          simp only [hnot_c, hnot_C, Finset.card_empty] at hle
          omega


end Invariant

end Papers.arxiv_2603_05406
