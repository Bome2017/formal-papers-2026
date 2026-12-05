module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.Network
public import Mathlib.Data.Fintype.Quotient

import Mathlib.Tactic.FinCases

/-!
# Isomorphisms, Rigidity, and Isomorphism Classes `TC(n, k)` of Tree-Child Networks

This module develops leaf-preserving isomorphisms `BinaryPhylogeneticNetwork.Iso`, proves
rigidity (`Subsingleton (N₁.Iso N₂)`) for tree-child networks, constructs the finite type
`TCNetwork L k` of isomorphism classes on taxon type `L` with `k` reticulations, defines the
count `tcCount n k` (`a_{n,k}`), and verifies the base case `tcCount 1 0 = 1`.

## Main declarations

- `BinaryPhylogeneticNetwork.Iso`, `BinaryPhylogeneticNetwork.Iso.eq_self_of_aut`,
  `BinaryPhylogeneticNetwork.Iso.subsingleton`
- `BinaryPhylogeneticNetwork.Iso.transport`, `BinaryPhylogeneticNetwork.Iso.transportIso`,
  `BinaryPhylogeneticNetwork.relabel`
- `TreeChildNetworkRep`, `TCNetwork`, `toTCNetwork`, `toTCNetwork_eq_iff`,
  `TCNetwork.relabelEquiv`
- `tcCount`, `card_tcNetwork_eq`, `tcCount_eq_zero_of_le`, `tcCount_eq_zero_zero`,
  `singleTaxonNetwork`, `tcCount_one_zero`

## Source correspondence

- `PB_Proof.tex`, Section 2 (`\label{sec:1}`, remark on single-taxon tree-child network) and
  Section 3 (`\label{sec:split}`, `TC(n,k)` and `a_{n,k}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation

namespace BinaryPhylogeneticNetwork

/-! ### 1. Leaf-Preserving Isomorphisms and Rigidity -/

/-- A leaf-preserving digraph isomorphism between binary phylogenetic networks on the same taxon
type `L`. -/
structure Iso {V₁ V₂ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype L]
    (N₁ : BinaryPhylogeneticNetwork V₁ L) (N₂ : BinaryPhylogeneticNetwork V₂ L) where
  /-- Underlying digraph isomorphism. -/
  toDigraphIso : N₁.digraph.Iso N₂.digraph
  /-- Preservation of leaf labels. -/
  map_leafOf : ∀ a : L, toDigraphIso (N₁.leafOf a) = N₂.leafOf a

namespace Iso
variable {V₁ V₂ V₃ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype L]

instance {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L} :
    FunLike (N₁.Iso N₂) V₁ V₂ where
  coe φ := φ.toDigraphIso
  coe_injective φ₁ φ₂ h := by
    cases φ₁; cases φ₂; congr 1; exact RelIso.coe_fn_injective h

@[ext]
theorem ext {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    {φ₁ φ₂ : N₁.Iso N₂} (h : ∀ v, φ₁ v = φ₂ v) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

@[simp]
theorem coe_toDigraphIso {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₁) :
    φ.toDigraphIso v = φ v := rfl

@[simp]
theorem map_adj_iff {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (φ : N₁.Iso N₂) (u v : V₁) : N₂.digraph.Adj (φ u) (φ v) ↔ N₁.digraph.Adj u v :=
  φ.toDigraphIso.map_rel_iff

/-- Identity network isomorphism. -/
def refl (N : BinaryPhylogeneticNetwork V₁ L) : N.Iso N where
  toDigraphIso := RelIso.refl N.digraph.Adj
  map_leafOf _ := rfl

/-- Inverse network isomorphism. -/
def symm {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (φ : N₁.Iso N₂) : N₂.Iso N₁ where
  toDigraphIso := φ.toDigraphIso.symm
  map_leafOf a := φ.toDigraphIso.symm_apply_eq.mpr (φ.map_leafOf a).symm

/-- Composition of network isomorphisms. -/
def trans {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    {N₃ : BinaryPhylogeneticNetwork V₃ L} (φ : N₁.Iso N₂) (ψ : N₂.Iso N₃) : N₁.Iso N₃ where
  toDigraphIso := φ.toDigraphIso.trans ψ.toDigraphIso
  map_leafOf a := by
    change ψ.toDigraphIso (φ.toDigraphIso (N₁.leafOf a)) = N₃.leafOf a
    rw [φ.map_leafOf, ψ.map_leafOf]

theorem map_inDegree {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (φ : N₁.Iso N₂) (v : V₁) : N₂.digraph.inDegree (φ v) = N₁.digraph.inDegree v :=
  Digraph.Iso.inDegree_eq φ.toDigraphIso v

theorem map_outDegree {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₁) :
    N₂.digraph.outDegree (φ v) = N₁.digraph.outDegree v :=
  Digraph.Iso.outDegree_eq φ.toDigraphIso v

theorem map_root {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (φ : N₁.Iso N₂) : φ N₁.root = N₂.root := by
  rw [← inDegree_eq_zero_iff, φ.map_inDegree, N₁.root_inDegree]

theorem map_isLeaf_iff {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₁) :
    N₂.IsLeaf (φ v) ↔ N₁.IsLeaf v := by
  simp [isLeaf_iff, φ.map_outDegree]

theorem map_isTreeNode_iff {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₁) :
    N₂.IsTreeNode (φ v) ↔ N₁.IsTreeNode v := by
  simp [isTreeNode_iff, φ.map_inDegree, φ.map_outDegree]

theorem map_isReticNode_iff {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₁) :
    N₂.IsReticNode (φ v) ↔ N₁.IsReticNode v := by
  simp [isReticNode_iff, φ.map_inDegree, φ.map_outDegree]

theorem map_isFreeNode_iff {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₁) :
    N₂.IsFreeNode (φ v) ↔ N₁.IsFreeNode v := by
  have hrt : φ v = N₂.root ↔ v = N₁.root := by
    rw [← φ.map_root]
    exact φ.toDigraphIso.injective.eq_iff
  rw [isFreeNode_iff, isFreeNode_iff, hrt, φ.map_isTreeNode_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c hvc ↦ ?_, fun h c hvc ↦ ?_⟩
  · rw [← φ.map_isReticNode_iff c]
    exact h (φ c) ((φ.map_adj_iff v c).mpr hvc)
  · obtain ⟨c', hc'⟩ := φ.toDigraphIso.surjective c
    have hc'' : φ c' = c := hc'
    rw [← hc''] at hvc ⊢
    rw [φ.map_adj_iff] at hvc
    rw [φ.map_isReticNode_iff]
    exact h c' hvc

theorem isTreeChild_iff {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) :
    N₁.IsTreeChild ↔ N₂.IsTreeChild := by
  rw [isTreeChild_def, isTreeChild_def]
  constructor <;> intro h v hv
  · obtain ⟨u, hu⟩ := φ.toDigraphIso.surjective v
    have hu' : φ u = v := hu
    subst hu'
    rw [φ.map_isLeaf_iff] at hv
    obtain ⟨c, huc, hc⟩ := h u hv
    exact ⟨φ c, (φ.map_adj_iff u c).mpr huc, (φ.map_isReticNode_iff c).not.mpr hc⟩
  · rw [← φ.map_isLeaf_iff] at hv
    obtain ⟨c', hvc, hc⟩ := h (φ v) hv
    obtain ⟨c, hc'⟩ := φ.toDigraphIso.surjective c'
    have hc'' : φ c = c' := hc'
    rw [← hc''] at hvc hc
    rw [φ.map_adj_iff] at hvc
    rw [φ.map_isReticNode_iff] at hc
    exact ⟨c, hvc, hc⟩

theorem reticCount_eq {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) :
    N₁.reticCount = N₂.reticCount := by
  classical
  rw [reticCount_def, reticCount_def]
  exact Finset.card_bij (fun v _ ↦ φ v)
    (fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (φ.map_isReticNode_iff v).mpr (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ φ.toDigraphIso.injective h)
    (fun w hw ↦ by
      obtain ⟨v, hv⟩ := φ.toDigraphIso.surjective w
      have hv' : φ v = w := hv
      rw [← hv'] at hw ⊢
      exact ⟨v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (φ.map_isReticNode_iff v).mp (Finset.mem_filter.mp hw).2⟩, rfl⟩)

/-- Rigidity of tree-child networks: any leaf-fixing automorphism of a tree-child network is
the identity. -/
theorem eq_self_of_aut {N : BinaryPhylogeneticNetwork V₁ L} (hTC : N.IsTreeChild)
    (φ : N.Iso N) (v : V₁) : φ v = v := by
  rw [isTreeChild_def] at hTC
  have hwf : WellFounded (TransGen fun a b : V₁ ↦ N.digraph.Adj b a) := by
    have : IsTrans V₁ (TransGen fun a b : V₁ ↦ N.digraph.Adj b a) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen fun a b : V₁ ↦ N.digraph.Adj b a) :=
      ⟨fun x hx ↦ N.acyclic x (Digraph.transGen_reverse_iff.mp hx)⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction v using hwf.induction with
  | h x ih =>
    by_cases hl : N.IsLeaf x
    · let a := N.leafEquiv ⟨x, isLeaf_iff.mp hl⟩
      have hxa : x = N.leafOf a := (N.leafOf_leafEquiv x (isLeaf_iff.mp hl)).symm
      rw [hxa]
      change φ.toDigraphIso (N.leafOf a) = N.leafOf a
      exact φ.map_leafOf a
    · obtain ⟨c, hxc, hc⟩ := hTC x hl
      have hfc : φ c = c := ih c (TransGen.single hxc)
      have hadj : N.digraph.Adj (φ x) c := hfc ▸ (φ.map_adj_iff x c).mpr hxc
      exact N.eq_of_adj_of_not_isRetic hadj hxc hc

/-- Any two leaf-preserving isomorphisms between tree-child networks are equal (`Subsingleton`).
-/
theorem subsingleton {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (hTC : N₁.IsTreeChild) :
    Subsingleton (N₁.Iso N₂) where
  allEq φ ψ := by
    ext v
    have h := eq_self_of_aut hTC (φ.trans ψ.symm) v
    have h' : ψ.toDigraphIso.symm (φ v) = v := h
    rw [ψ.toDigraphIso.symm_apply_eq] at h'
    exact h'

/-- Transport a `BinaryPhylogeneticNetwork V₁ L` along a vertex bijection `e : V₁ ≃ V₂`. -/
noncomputable def transport (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂) :
    BinaryPhylogeneticNetwork V₂ L :=
  let D : Digraph V₂ := ⟨fun x y ↦ N.digraph.Adj (e.symm x) (e.symm y)⟩
  let φD : N.digraph.Iso D :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [D] }
  have hacyc : D.IsAcyclic := (Digraph.Iso.isAcyclic_iff φD).mp N.acyclic
  have hin : ∀ v : V₁, D.inDegree (e v) = N.digraph.inDegree v :=
    fun v ↦ Digraph.Iso.inDegree_eq φD v
  have hout : ∀ v : V₁, D.outDegree (e v) = N.digraph.outDegree v :=
    fun v ↦ Digraph.Iso.outDegree_eq φD v
  { digraph := D
    acyclic := hacyc
    root := e N.root
    root_inDegree := by rw [hin, N.root_inDegree]
    root_outDegree := by rw [hout, N.root_outDegree]
    leafEquiv :=
      { toFun := fun ⟨x, hx⟩ ↦ N.leafEquiv ⟨e.symm x, by
          have := hout (e.symm x)
          rw [e.apply_symm_apply, hx] at this
          exact this.symm⟩
        invFun := fun a ↦ ⟨e (N.leafOf a), by
          rw [hout]; exact isLeaf_iff.mp (N.isLeaf_leafOf a)⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext; dsimp only
          have hx' : N.digraph.outDegree (e.symm x) = 0 := by
            have := hout (e.symm x)
            rw [e.apply_symm_apply, hx] at this
            exact this.symm
          rw [N.leafOf_leafEquiv (e.symm x) hx', e.apply_symm_apply]
        right_inv := fun a ↦ by
          dsimp only
          have hmem : e.symm (e (N.leafOf a)) = N.leafOf a := e.symm_apply_apply _
          have hsub : (⟨e.symm (e (N.leafOf a)), by
              have h1 := hout (e.symm (e (N.leafOf a)))
              rw [e.apply_symm_apply, hout (N.leafOf a)] at h1
              rw [← h1]
              exact isLeaf_iff.mp (N.isLeaf_leafOf a)⟩ :
              {v : V₁ // N.digraph.outDegree v = 0}) =
              ⟨N.leafOf a, isLeaf_iff.mp (N.isLeaf_leafOf a)⟩ := Subtype.ext hmem
          exact (congrArg N.leafEquiv hsub).trans (N.leafEquiv_leafOf a) }
    vertex_deg_dichotomy := fun x ↦ by
      obtain ⟨v, rfl⟩ := e.surjective x
      rcases N.vertex_deg_dichotomy v with rfl | h1 | h2 | h3
      · exact .inl rfl
      · exact .inr (.inl ⟨by rw [hout]; exact h1.1, by rw [hin]; exact h1.2⟩)
      · exact .inr (.inr (.inl ⟨by rw [hin]; exact h2.1, by rw [hout]; exact h2.2⟩))
      · exact .inr (.inr (.inr ⟨by rw [hin]; exact h3.1, by rw [hout]; exact h3.2⟩)) }

@[simp]
theorem transport_adj_iff (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂) (u v : V₂) :
    (transport N e).digraph.Adj u v ↔ N.digraph.Adj (e.symm u) (e.symm v) := by
  rfl

@[simp]
theorem transport_root (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂) :
    (transport N e).root = e N.root := by
  rfl

@[simp]
theorem transport_leafOf (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂) (a : L) :
    (transport N e).leafOf a = e (N.leafOf a) := by
  rw [leafOf_def]
  rfl

/-- Canonical leaf-preserving isomorphism between `N` and `transport N e`. -/
def transportIso (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂) : N.Iso (transport N e) where
  toDigraphIso :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp }
  map_leafOf a := (transport_leafOf N e a).symm

end Iso

/-- Transport a `BinaryPhylogeneticNetwork V L₁` along a taxon relabeling `e : L₁ ≃ L₂`. -/
def relabel {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) : BinaryPhylogeneticNetwork V L₂ where
  digraph := N.digraph
  acyclic := N.acyclic
  root := N.root
  root_inDegree := N.root_inDegree
  root_outDegree := N.root_outDegree
  leafEquiv := N.leafEquiv.trans e
  vertex_deg_dichotomy := N.vertex_deg_dichotomy

@[simp]
theorem relabel_digraph {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) :
    (N.relabel e).digraph = N.digraph := by
  rfl

@[simp]
theorem relabel_root {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) :
    (N.relabel e).root = N.root := by
  rfl

@[simp]
theorem relabel_leafOf {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) (b : L₂) :
    (N.relabel e).leafOf b = N.leafOf (e.symm b) := by
  rw [leafOf_def, leafOf_def]
  rfl

theorem relabel_isTreeChild_iff {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) :
    (N.relabel e).IsTreeChild ↔ N.IsTreeChild := by
  simp only [isTreeChild_def, isLeaf_def, isReticNode_def]
  rfl

theorem relabel_reticCount {V L₁ L₂ : Type*} [Fintype V] [Fintype L₁] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) :
    (N.relabel e).reticCount = N.reticCount := by
  simp only [reticCount_def, isReticNode_def]
  rfl

noncomputable instance instFinite (V L : Type*) [Fintype V] [Fintype L] :
    Finite (BinaryPhylogeneticNetwork V L) := by
  classical
  refine Finite.of_injective
    (fun N : BinaryPhylogeneticNetwork V L ↦
      (N.digraph.Adj, N.root,
        fun v : V ↦ if h : N.digraph.outDegree v = 0 then some (N.leafEquiv ⟨v, h⟩) else none))
    ?_
  intro N₁ N₂ h
  have hd : N₁.digraph = N₂.digraph := by
    ext x y; exact iff_of_eq (congrFun (congrFun (congrArg Prod.fst h) x) y)
  have hr : N₁.root = N₂.root := congrArg (fun x ↦ x.2.1) h
  have hl : ∀ v (h₁ : N₁.digraph.outDegree v = 0) (h₂ : N₂.digraph.outDegree v = 0),
      N₁.leafEquiv ⟨v, h₁⟩ = N₂.leafEquiv ⟨v, h₂⟩ := by
    intro v h₁ h₂
    have hv := congrFun (congrArg (fun x ↦ x.2.2) h) v
    simp only [h₁, h₂, ↓reduceDIte] at hv
    exact Option.some.inj hv
  exact BinaryPhylogeneticNetwork.ext hd hr hl

end BinaryPhylogeneticNetwork

/-! ### 2. Isomorphism Classes `TC(L, k)` and Counts `a_{n,k}` -/

/-- Representatives of tree-child networks with `k` reticulations on taxon type `L`, hosted on
`Fin (2 * Fintype.card L + 2 * k)`. -/
abbrev TreeChildNetworkRep (L : Type*) [Fintype L] (k : ℕ) : Type _ :=
  { N : BinaryPhylogeneticNetwork (Fin (2 * Fintype.card L + 2 * k)) L //
    N.IsTreeChild ∧ N.reticCount = k }

/-- Isomorphism equivalence relation (`Setoid`) on `TreeChildNetworkRep L k`. -/
@[expose] def tcIsoSetoid (L : Type*) [Fintype L] (k : ℕ) : Setoid (TreeChildNetworkRep L k) where
  r N₁ N₂ := Nonempty (N₁.1.Iso N₂.1)
  iseqv :=
    { refl := fun N ↦ ⟨BinaryPhylogeneticNetwork.Iso.refl N.1⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

/-- The set `TC(L, k)` of isomorphism classes of tree-child networks with `k` reticulations on
the finite taxon set `L`. -/
abbrev TCNetwork (L : Type*) [Fintype L] (k : ℕ) : Type _ :=
  Quotient (tcIsoSetoid L k)

noncomputable instance instFintypeTCNetwork (L : Type*) [Fintype L] (k : ℕ) :
    Fintype (TCNetwork L k) := by
  classical
  have : Finite (TCNetwork L k) := Quotient.finite (tcIsoSetoid L k)
  exact Fintype.ofFinite (TCNetwork L k)

/-- Push any tree-child network `N` on an arbitrary finite vertex type `V` with `N.reticCount = k`
into its canonical isomorphism class in `TCNetwork L k`. -/
noncomputable def toTCNetwork {V L : Type*} [Fintype V] [Fintype L] {k : ℕ}
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k) :
    TCNetwork L k :=
  let hcard : Fintype.card V = 2 * Fintype.card L + 2 * k := hk ▸ N.card_vertices_eq
  let e : V ≃ Fin (2 * Fintype.card L + 2 * k) := Fintype.equivFinOfCardEq hcard
  let N' := BinaryPhylogeneticNetwork.Iso.transport N e
  let φ := BinaryPhylogeneticNetwork.Iso.transportIso N e
  Quotient.mk (tcIsoSetoid L k)
    (⟨N', (φ.isTreeChild_iff).mp hTC, (φ.reticCount_eq).symm.trans hk⟩ : TreeChildNetworkRep L k)

theorem toTCNetwork_eq_iff {V₁ V₂ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype L] {k : ℕ}
    {N₁ : BinaryPhylogeneticNetwork V₁ L} (hTC₁ : N₁.IsTreeChild) (hk₁ : N₁.reticCount = k)
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (hTC₂ : N₂.IsTreeChild) (hk₂ : N₂.reticCount = k) :
    toTCNetwork N₁ hTC₁ hk₁ = toTCNetwork N₂ hTC₂ hk₂ ↔ Nonempty (N₁.Iso N₂) := by
  rw [toTCNetwork, toTCNetwork, Quotient.eq]
  change Nonempty ((BinaryPhylogeneticNetwork.Iso.transport N₁ _).Iso
    (BinaryPhylogeneticNetwork.Iso.transport N₂ _)) ↔ Nonempty (N₁.Iso N₂)
  let φ₁ := BinaryPhylogeneticNetwork.Iso.transportIso N₁
    (Fintype.equivFinOfCardEq (hk₁ ▸ N₁.card_vertices_eq))
  let φ₂ := BinaryPhylogeneticNetwork.Iso.transportIso N₂
    (Fintype.equivFinOfCardEq (hk₂ ▸ N₂.card_vertices_eq))
  exact ⟨fun ⟨ψ⟩ ↦ ⟨(φ₁.trans ψ).trans φ₂.symm⟩, fun ⟨ψ⟩ ↦ ⟨(φ₁.symm.trans ψ).trans φ₂⟩⟩

theorem toTCNetwork_self {L : Type*} [Fintype L] {k : ℕ} (N : TreeChildNetworkRep L k) :
    toTCNetwork N.1 N.2.1 N.2.2 = ⟦N⟧ := by
  rw [toTCNetwork, Quotient.eq]
  exact ⟨(BinaryPhylogeneticNetwork.Iso.transportIso N.1 _).symm⟩

/-- Relabeling equivalence `TCNetwork L₁ k ≃ TCNetwork L₂ k` induced by `e : L₁ ≃ L₂`. -/
noncomputable def TCNetwork.relabelEquiv {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂] (k : ℕ)
    (e : L₁ ≃ L₂) : TCNetwork L₁ k ≃ TCNetwork L₂ k where
  toFun := Quotient.lift
    (fun N ↦ toTCNetwork (N.1.relabel e) ((N.1.relabel_isTreeChild_iff e).mpr N.2.1)
      ((N.1.relabel_reticCount e).trans N.2.2))
    (fun N₁ N₂ ⟨φ⟩ ↦ (toTCNetwork_eq_iff
      ((N₁.1.relabel_isTreeChild_iff e).mpr N₁.2.1) ((N₁.1.relabel_reticCount e).trans N₁.2.2)
      ((N₂.1.relabel_isTreeChild_iff e).mpr N₂.2.1) ((N₂.1.relabel_reticCount e).trans N₂.2.2)).mpr
      ⟨{ toDigraphIso := φ.toDigraphIso
         map_leafOf := fun b ↦ by
           change φ.toDigraphIso ((N₁.1.relabel e).leafOf b) = (N₂.1.relabel e).leafOf b
           simp only [BinaryPhylogeneticNetwork.relabel_leafOf]
           exact φ.map_leafOf (e.symm b) }⟩)
  invFun := Quotient.lift
    (fun N ↦ toTCNetwork (N.1.relabel e.symm) ((N.1.relabel_isTreeChild_iff e.symm).mpr N.2.1)
      ((N.1.relabel_reticCount e.symm).trans N.2.2))
    (fun N₁ N₂ ⟨φ⟩ ↦ (toTCNetwork_eq_iff
      ((N₁.1.relabel_isTreeChild_iff e.symm).mpr N₁.2.1)
      ((N₁.1.relabel_reticCount e.symm).trans N₁.2.2)
      ((N₂.1.relabel_isTreeChild_iff e.symm).mpr N₂.2.1)
      ((N₂.1.relabel_reticCount e.symm).trans N₂.2.2)).mpr
      ⟨{ toDigraphIso := φ.toDigraphIso
         map_leafOf := fun a ↦ by
           change φ.toDigraphIso ((N₁.1.relabel e.symm).leafOf a) = (N₂.1.relabel e.symm).leafOf a
           simp only [BinaryPhylogeneticNetwork.relabel_leafOf, Equiv.symm_symm]
           exact φ.map_leafOf (e a) }⟩)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h N =>
      rw [Quotient.lift_mk, toTCNetwork, Quotient.lift_mk, ← toTCNetwork_self N]
      refine (toTCNetwork_eq_iff _ _ N.2.1 N.2.2).mpr ?_
      let φ := BinaryPhylogeneticNetwork.Iso.transportIso (N.1.relabel e)
        (Fintype.equivFinOfCardEq (((N.1.relabel_reticCount e).trans N.2.2) ▸
          (N.1.relabel e).card_vertices_eq))
      exact ⟨{ toDigraphIso := φ.toDigraphIso.symm
               map_leafOf := fun a ↦ by
                 have := φ.map_leafOf (e a)
                 rw [BinaryPhylogeneticNetwork.relabel_leafOf, Equiv.symm_apply_apply] at this
                 rw [BinaryPhylogeneticNetwork.relabel_leafOf, Equiv.symm_symm]
                 exact φ.toDigraphIso.symm_apply_eq.mpr this.symm }⟩
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h N =>
      rw [Quotient.lift_mk, toTCNetwork, Quotient.lift_mk, ← toTCNetwork_self N]
      refine (toTCNetwork_eq_iff _ _ N.2.1 N.2.2).mpr ?_
      let φ := BinaryPhylogeneticNetwork.Iso.transportIso (N.1.relabel e.symm)
        (Fintype.equivFinOfCardEq (((N.1.relabel_reticCount e.symm).trans N.2.2) ▸
          (N.1.relabel e.symm).card_vertices_eq))
      exact ⟨{ toDigraphIso := φ.toDigraphIso.symm
               map_leafOf := fun b ↦ by
                 have := φ.map_leafOf (e.symm b)
                 rw [BinaryPhylogeneticNetwork.relabel_leafOf, Equiv.symm_symm,
                   Equiv.apply_symm_apply] at this
                 rw [BinaryPhylogeneticNetwork.relabel_leafOf]
                 exact φ.toDigraphIso.symm_apply_eq.mpr this.symm }⟩

/-- The count `a_{n,k} = |TC(n, k)|` of tree-child networks with `k` reticulations on `n` taxa,
automatically equal to `0` unless `n ≥ 1` and `0 ≤ k < n`. -/
noncomputable def tcCount (n k : ℕ) : ℕ :=
  Fintype.card (TCNetwork (Fin n) k)

lemma tcCount_def (n k : ℕ) : tcCount n k = Fintype.card (TCNetwork (Fin n) k) := by rfl

theorem card_tcNetwork_eq (L : Type*) [Fintype L] (k : ℕ) :
    Fintype.card (TCNetwork L k) = tcCount (Fintype.card L) k :=
  Fintype.card_congr (TCNetwork.relabelEquiv k (Fintype.equivFin L))

theorem tcCount_eq_zero_of_le {n k : ℕ} (h : n ≤ k) : tcCount n k = 0 := by
  rw [tcCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨N, _⟩ := Quotient.exists_rep q
  have hlt := N.1.reticCount_lt_taxa N.2.1
  rw [N.2.2, Fintype.card_fin] at hlt
  omega

theorem tcCount_eq_zero_zero (k : ℕ) : tcCount 0 k = 0 :=
  tcCount_eq_zero_of_le (Nat.zero_le k)

/-! ### 3. Base-Case Concrete Witness: `TC(1, 0)` -/

/-- The unique tree-child network on a single taxon `Fin 1` with `0` reticulations (root `0` and
leaf `1`). -/
noncomputable def singleTaxonNetwork : BinaryPhylogeneticNetwork (Fin 2) (Fin 1) where
  digraph := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  acyclic := by
    have hlt : ∀ {u v : Fin 2}, u = 0 ∧ v = 1 → u.val < v.val := by
      rintro u v ⟨rfl, rfl⟩; decide
    intro v hv
    have htr : ∀ {a b : Fin 2}, TransGen (fun u w : Fin 2 ↦ u = 0 ∧ w = 1) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h => exact hlt h
      | tail _ h ih => exact Nat.lt_trans ih (hlt h)
    exact Nat.lt_irrefl v.val (htr hv)
  root := 0
  root_inDegree := by
    classical
    rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; simp
  root_outDegree := by
    classical
    rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one]
    exact ⟨1, by ext w; simp⟩
  leafEquiv :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨1, by
        classical
        rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _; simp⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        fin_cases v
        · classical
          have hpos : 0 < ({ Adj := fun u v ↦ u = 0 ∧ v = 1 } : Digraph (Fin 2)).outDegree 0 :=
            Digraph.outDegree_pos_iff.mpr ⟨1, ⟨rfl, rfl⟩⟩
          change ({ Adj := fun u v ↦ u = 0 ∧ v = 1 } : Digraph (Fin 2)).outDegree 0 = 0 at hv
          omega
        · rfl
      right_inv := fun a ↦ (Fin.fin_one_eq_zero a).symm }
  vertex_deg_dichotomy := fun v ↦ by
    fin_cases v
    · exact .inl rfl
    · refine .inr (.inl ⟨?_, ?_⟩)
      · classical
        rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _; simp
      · classical
        rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one]
        exact ⟨0, by ext u; simp⟩

theorem singleTaxonNetwork_isTreeChild : singleTaxonNetwork.IsTreeChild := by
  rw [BinaryPhylogeneticNetwork.isTreeChild_def]
  intro v hv
  fin_cases v
  · refine ⟨1, ⟨rfl, rfl⟩, fun hr ↦ ?_⟩
    classical
    have hd : singleTaxonNetwork.digraph.outDegree 1 = 1 :=
      (BinaryPhylogeneticNetwork.isReticNode_iff.mp hr).2
    obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp (hd ▸ Nat.zero_lt_one)
    exact (Fin.zero_ne_one hw.1.symm).elim
  · exact (hv (by
      classical
      rw [BinaryPhylogeneticNetwork.isLeaf_iff, Digraph.outDegree_eq_zero_iff]
      intro w hw
      have h1 : singleTaxonNetwork.digraph.Adj 1 w := hw
      exact Fin.zero_ne_one h1.1.symm)).elim

theorem singleTaxonNetwork_reticCount : singleTaxonNetwork.reticCount = 0 := by
  classical
  rw [BinaryPhylogeneticNetwork.reticCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hr
  fin_cases v
  · exact singleTaxonNetwork.root_ne_of_isReticNode hr rfl
  · have hd : singleTaxonNetwork.digraph.outDegree 1 = 1 :=
      (BinaryPhylogeneticNetwork.isReticNode_iff.mp hr).2
    obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp (hd ▸ Nat.zero_lt_one)
    have h1 : singleTaxonNetwork.digraph.Adj 1 w := hw
    exact Fin.zero_ne_one h1.1.symm

private theorem singleTaxon_iso_of {V : Type*} [Fintype V]
    (N : BinaryPhylogeneticNetwork V (Fin 1)) (hk : N.reticCount = 0) :
    Nonempty (singleTaxonNetwork.Iso N) := by
  classical
  have hcard : Fintype.card V = 2 := by
    have := N.card_vertices_eq
    rw [hk, Fintype.card_fin] at this
    exact this
  have hroot_ne_leaf : N.root ≠ N.leafOf 0 :=
    (N.root_ne_of_isLeaf (N.isLeaf_leafOf 0)).symm
  have huniv : (Finset.univ : Finset V) = {N.root, N.leafOf 0} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hroot_ne_leaf, Finset.card_univ, hcard]
  have hadj_rl : N.digraph.Adj N.root (N.leafOf 0) := by
    have hpos : 0 < N.digraph.outDegree N.root := by rw [N.root_outDegree]; omega
    obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp hpos
    have hw_mem : w ∈ ({N.root, N.leafOf 0} : Finset V) := huniv ▸ Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl
    · exact (N.acyclic.isLoopless.not_adj_self _ hw).elim
    · exact hw
  have hs0 : singleTaxonNetwork.leafOf 0 = 1 := by
    rw [BinaryPhylogeneticNetwork.leafOf_def]; rfl
  refine ⟨{
    toDigraphIso :=
      { toFun := fun i ↦ if i = 0 then N.root else N.leafOf 0
        invFun := fun v ↦ if v = N.root then 0 else 1
        left_inv := fun i ↦ by
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simp
          · simp [hroot_ne_leaf.symm]
        right_inv := fun v ↦ by
          have hv : v ∈ ({N.root, N.leafOf 0} : Finset V) := huniv ▸ Finset.mem_univ v
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp [hroot_ne_leaf.symm]
        map_rel_iff' := fun {a b} ↦ by
          rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
            rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
          · change N.digraph.Adj N.root N.root ↔ (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1
            constructor
            · intro h; exact (N.acyclic.isLoopless.not_adj_self _ h).elim
            · intro h; exact (Fin.zero_ne_one h.2).elim
          · change N.digraph.Adj N.root (N.leafOf 0) ↔ (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1
            exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ hadj_rl⟩
          · change N.digraph.Adj (N.leafOf 0) N.root ↔ (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1
            constructor
            · intro h
              have := (Digraph.outDegree_eq_zero_iff (D := N.digraph)).mp
                (BinaryPhylogeneticNetwork.isLeaf_iff.mp (N.isLeaf_leafOf 0)) N.root
              exact (this h).elim
            · intro h; exact (Fin.zero_ne_one h.1.symm).elim
          · change N.digraph.Adj (N.leafOf 0) (N.leafOf 0) ↔ (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1
            constructor
            · intro h; exact (N.acyclic.isLoopless.not_adj_self _ h).elim
            · intro h; exact (Fin.zero_ne_one h.1.symm).elim
      }
    map_leafOf := fun a ↦ by
      rw [Fin.fin_one_eq_zero a, hs0]
      change (if (1 : Fin 2) = 0 then N.root else N.leafOf 0) = N.leafOf 0
      simp }⟩

/-- There is a unique tree-child network on `1` taxon (`a_{1,0} = 1`). -/
theorem tcCount_one_zero : tcCount 1 0 = 1 := by
  rw [tcCount_def, Fintype.card_eq_one_iff]
  refine ⟨toTCNetwork singleTaxonNetwork singleTaxonNetwork_isTreeChild
    singleTaxonNetwork_reticCount, fun q ↦ ?_⟩
  obtain ⟨N, rfl⟩ := Quotient.exists_rep q
  rw [← toTCNetwork_self N, toTCNetwork_eq_iff]
  obtain ⟨ψ⟩ := singleTaxon_iso_of N.1 N.2.2
  exact ⟨ψ.symm⟩

end Papers.arxiv_2609_04979
