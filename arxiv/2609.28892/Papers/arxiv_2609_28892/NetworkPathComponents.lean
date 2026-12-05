module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2609_28892.NetworkRigidity

import Mathlib.Data.Fintype.Card

/-!
# Path-Component Decomposition and Inductive Wave Indexing

Formalizes the path-component decomposition and inductive wave indexing (`compIndexEquiv`) of
subdivided one-reticulation tree-child networks (`subdivideNetwork N.1 ch`) from Section 2.1
(`arxiv.tex` §2.1) of Hexuan Liu, *Trident Tableaux for Tree-Child
Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux* (`arXiv:2609.28892v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.IsPathCompStart`, `Papers.arxiv_2609_28892.PathCompStart`,
  `Papers.arxiv_2609_28892.compStart`, `Papers.arxiv_2609_28892.compDepth`
- `Papers.arxiv_2609_28892.nextNonRet`, `Papers.arxiv_2609_28892.compLeafEquiv`,
  `Papers.arxiv_2609_28892.compLeaf`
- `Papers.arxiv_2609_28892.compIndexEquiv`, `Papers.arxiv_2609_28892.compMaxParentKey`,
  `Papers.arxiv_2609_28892.compMaxParentKey_strictMono`,
  `Papers.arxiv_2609_28892.compIndexEquiv_unique`

## Source correspondence

- `arxiv.tex` §2.1: path-component decomposition of `N'` and
  inductive wave indexing of non-root path-components.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_28892

/-! ### Section 2: Path-components and inductive wave indexing -/

section PathComponents
universe u u₂ v
variable {V : Type u} {W : Type u₂} {L : Type v} [Fintype V] [Fintype W] [Fintype L]

/-- A vertex starts a path-component if it is either the root or a reticulation node. -/
def IsPathCompStart (N : BinaryPhylogeneticNetwork V L) (x : V) : Prop :=
  x = N.root ∨ N.IsRetNode x
/-- Definitional unfolding of `IsPathCompStart`. -/
lemma isPathCompStart_def (N : BinaryPhylogeneticNetwork V L) (x : V) :
    IsPathCompStart N x = (x = N.root ∨ N.IsRetNode x) := by rfl
/-- Characterization of `IsPathCompStart`. -/
@[simp] theorem isPathCompStart_iff (N : BinaryPhylogeneticNetwork V L) {x : V} :
    IsPathCompStart N x ↔ x = N.root ∨ N.IsRetNode x := by rfl
/-- Classical decidability of `IsPathCompStart N`. -/
noncomputable instance instDecidablePredIsPathCompStart (N : BinaryPhylogeneticNetwork V L) :
    DecidablePred (IsPathCompStart N) := Classical.decPred _
/-- Subtype of starting vertices of path-components of `N`. -/
abbrev PathCompStart (N : BinaryPhylogeneticNetwork V L) := {x : V // IsPathCompStart N x}
/-- The root vertex as a `PathCompStart`. -/
def rootStart (N : BinaryPhylogeneticNetwork V L) : PathCompStart N := ⟨N.root, .inl rfl⟩
/-- Underlying vertex of `rootStart N`. -/
@[simp] theorem rootStart_val (N : BinaryPhylogeneticNetwork V L) :
    (rootStart N).1 = N.root := by rfl
/-- Every non-root `PathCompStart` is a reticulation node. -/
theorem isRetNode_of_ne_rootStart {N : BinaryPhylogeneticNetwork V L} {s : PathCompStart N}
    (hs : s ≠ rootStart N) : N.IsRetNode s.1 :=
  s.2.resolve_left fun h ↦ hs (Subtype.ext h)

/-- Number of path-component starts in any binary phylogenetic network is `retNodes.card + 1`. -/
theorem card_pathCompStart (N : BinaryPhylogeneticNetwork V L) :
    Fintype.card (PathCompStart N) = N.retNodes.card + 1 := by
  classical
  rw [Fintype.card_subtype]
  have hset : Finset.univ.filter (IsPathCompStart N) = insert N.root N.retNodes := by
    ext x; simp [isPathCompStart_iff]
  rw [hset, Finset.card_insert_of_notMem N.root_notMem_retNodes]

/-- Number of reticulation nodes in `subdivideNetwork N.1 ch` equals `m - 1`. -/
theorem card_retNodes_subdivideNetwork {m : ℕ} (N : OneRetTreeChild V m)
    (ch : FreeEdgeChoice N.1) : (subdivideNetwork N.1 ch).retNodes.card = m - 1 := by
  classical
  obtain ⟨ρ, hρ, huniq⟩ := existsUnique_isRetNode N.1 N.2.2
  have hm := oneRetTreeChild_two_le_leaves N
  have hset : (subdivideNetwork N.1 ch).retNodes = insert (.inl ρ)
      (Finset.univ.image fun u : {u : V // IsFreeTreeNode N.1 u} ↦ .inr (u, true)) := by
    ext x; rw [subdivideNetwork_mem_retNodes_of_ret_one N.1 ch hρ huniq]; simp [eq_comm]
  have hinj : Injective (fun u : {u : V // IsFreeTreeNode N.1 u} ↦
      (.inr (u, true) : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool))) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1
  have hfree : Fintype.card {u : V // IsFreeTreeNode N.1 u} = m - 2 :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (mem_freeTreeNodes_iff N.1).symm)).trans
      ((Fintype.card_coe _).trans (oneRetTreeChild_card_freeTreeNodes N))
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hinj,
    Finset.card_univ, hfree]; omega

/-- Number of path-component starts in `subdivideNetwork N.1 ch` equals `m`. -/
theorem card_pathCompStart_subdivideNetwork {m : ℕ} (N : OneRetTreeChild V m)
    (ch : FreeEdgeChoice N.1) : Fintype.card (PathCompStart (subdivideNetwork N.1 ch)) = m := by
  have hm := oneRetTreeChild_two_le_leaves N
  rw [card_pathCompStart, card_retNodes_subdivideNetwork]; omega

private theorem wf_adj (N : BinaryPhylogeneticNetwork V L) : WellFounded N.digraph.Adj := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  exact Subrelation.wf (fun h ↦ hσ h) (InvImage.wf (fun v ↦ (σ v).val) Nat.lt_wfRel.wf)

private theorem exists_parent_of_not_start (N : BinaryPhylogeneticNetwork V L) {y : V}
    (hy : ¬ IsPathCompStart N y) : ∃ x : V, N.digraph.Adj x y := by
  classical
  have hdeg := N.inDegree_eq_one_of_ne_root_of_not_isRetNode (fun h ↦ hy (.inl h))
    (fun h ↦ hy (.inr h))
  rw [Digraph.inDegree_eq_card_filter] at hdeg
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #{x : V | N.digraph.Adj x y})
  exact ⟨x, (mem_filter.mp hx).2⟩

private noncomputable def prevPathVertex (N : BinaryPhylogeneticNetwork V L) {y : V}
    (hy : ¬ IsPathCompStart N y) : V := Classical.choose (exists_parent_of_not_start N hy)
private theorem prevPathVertex_adj (N : BinaryPhylogeneticNetwork V L) {y : V}
    (hy : ¬ IsPathCompStart N y) : N.digraph.Adj (prevPathVertex N hy) y :=
  Classical.choose_spec (exists_parent_of_not_start N hy)

private noncomputable def compStartDepth (N : BinaryPhylogeneticNetwork V L) (y : V) :
    PathCompStart N × ℕ :=
  WellFounded.fix (C := fun _ ↦ PathCompStart N × ℕ) (wf_adj N) (fun z rec ↦
    if hz : IsPathCompStart N z then (⟨z, hz⟩, 0)
    else let p := rec (prevPathVertex N hz) (prevPathVertex_adj N hz); (p.1, p.2 + 1)) y

/-- Starting vertex of the unique path-component containing `y`. -/
noncomputable def compStart (N : BinaryPhylogeneticNetwork V L) (y : V) : PathCompStart N :=
  (compStartDepth N y).1
/-- Distance along non-reticulation edges from `compStart N y` to `y`. -/
noncomputable def compDepth (N : BinaryPhylogeneticNetwork V L) (y : V) : ℕ :=
  (compStartDepth N y).2

private theorem compStartDepth_of_start {N : BinaryPhylogeneticNetwork V L} {y : V}
    (hy : IsPathCompStart N y) : compStartDepth N y = (⟨y, hy⟩, 0) := by
  rw [compStartDepth, WellFounded.fix_eq]; split_ifs; rfl
private theorem compStartDepth_of_adj_not_ret {N : BinaryPhylogeneticNetwork V L} {x y : V}
    (hxy : N.digraph.Adj x y) (hy : ¬ N.IsRetNode y) :
    compStartDepth N y = (compStart N x, compDepth N x + 1) := by
  have hns : ¬ IsPathCompStart N y := fun h ↦ h.elim (fun hr ↦ N.not_adj_root x (hr ▸ hxy)) hy
  have hp : prevPathVertex N hns = x :=
    N.eq_of_adj_of_not_isRetNode hy (prevPathVertex_adj N hns) hxy
  conv_lhs => rw [compStartDepth, WellFounded.fix_eq]
  split_ifs
  change (compStart N (prevPathVertex N hns), compDepth N (prevPathVertex N hns) + 1) = _
  rw [hp]

/-- `compStart` of a starting vertex is itself. -/
theorem compStart_of_isPathCompStart {N : BinaryPhylogeneticNetwork V L} {y : V}
    (hy : IsPathCompStart N y) : compStart N y = ⟨y, hy⟩ := by
  rw [compStart, compStartDepth_of_start hy]
/-- `compDepth` of a starting vertex is `0`. -/
theorem compDepth_of_isPathCompStart {N : BinaryPhylogeneticNetwork V L} {y : V}
    (hy : IsPathCompStart N y) : compDepth N y = 0 := by
  rw [compDepth, compStartDepth_of_start hy]
/-- `compStart` of `s.1` for `s : PathCompStart N` equals `s`. -/
@[simp] theorem compStart_val_mem (N : BinaryPhylogeneticNetwork V L) (s : PathCompStart N) :
    compStart N s.1 = s := compStart_of_isPathCompStart s.2
/-- `compDepth` of `s.1` for `s : PathCompStart N` equals `0`. -/
@[simp] theorem compDepth_val_mem (N : BinaryPhylogeneticNetwork V L) (s : PathCompStart N) :
    compDepth N s.1 = 0 := compDepth_of_isPathCompStart s.2
/-- Non-reticulation edges preserve `compStart`. -/
theorem compStart_eq_of_adj_not_ret {N : BinaryPhylogeneticNetwork V L} {x y : V}
    (hxy : N.digraph.Adj x y) (hy : ¬ N.IsRetNode y) : compStart N y = compStart N x := by
  rw [compStart, compStartDepth_of_adj_not_ret hxy hy]
/-- Non-reticulation edges increment `compDepth` by `1`. -/
theorem compDepth_eq_succ_of_adj_not_ret {N : BinaryPhylogeneticNetwork V L} {x y : V}
    (hxy : N.digraph.Adj x y) (hy : ¬ N.IsRetNode y) : compDepth N y = compDepth N x + 1 := by
  rw [compDepth, compStartDepth_of_adj_not_ret hxy hy]
/-- A vertex has `compDepth = 0` iff it starts its path-component. -/
theorem compDepth_eq_zero_iff {N : BinaryPhylogeneticNetwork V L} {y : V} :
    compDepth N y = 0 ↔ IsPathCompStart N y :=
  ⟨fun h0 ↦ by
    by_contra hns
    have := compDepth_eq_succ_of_adj_not_ret (prevPathVertex_adj N hns) (fun h ↦ hns (.inr h))
    omega, compDepth_of_isPathCompStart⟩

/-- Every vertex is reachable from its `compStart` along directed edges. -/
theorem reflTransGen_compStart (N : BinaryPhylogeneticNetwork V L) (y : V) :
    Relation.ReflTransGen N.digraph.Adj (compStart N y).1 y := by
  refine WellFounded.induction (wf_adj N) y
    (C := fun z ↦ Relation.ReflTransGen N.digraph.Adj (compStart N z).1 z) fun z ih ↦ ?_
  by_cases hz : IsPathCompStart N z
  · rw [compStart_of_isPathCompStart hz]
  · have hadj := prevPathVertex_adj N hz
    rw [compStart_eq_of_adj_not_ret hadj (fun h ↦ hz (.inr h))]; exact (ih _ hadj).tail hadj

/-- Network isomorphisms preserve `compStart` and `compDepth`. -/
theorem NetworkIso.map_compStart_and_depth {N₁ : BinaryPhylogeneticNetwork V L}
    {N₂ : BinaryPhylogeneticNetwork W L} (e : NetworkIso N₁ N₂) (y : V) :
    (compStart N₂ (e y)).1 = e (compStart N₁ y).1 ∧ compDepth N₂ (e y) = compDepth N₁ y := by
  refine WellFounded.induction (wf_adj N₁) y
    (C := fun z ↦ (compStart N₂ (e z)).1 = e (compStart N₁ z).1 ∧
      compDepth N₂ (e z) = compDepth N₁ z) fun z ih ↦ ?_
  by_cases hz : IsPathCompStart N₁ z
  · have hz' : IsPathCompStart N₂ (e z) :=
      hz.imp (fun h ↦ (congrArg e h).trans e.map_root) (e.isRetNode_iff z).mpr
    simp [compStart_of_isPathCompStart hz, compStart_of_isPathCompStart hz',
      compDepth_of_isPathCompStart hz, compDepth_of_isPathCompStart hz']
  · have hadj := prevPathVertex_adj N₁ hz; have hnret : ¬ N₁.IsRetNode z := fun h ↦ hz (.inr h)
    have hadj' := (e.map_adj_iff _ z).mpr hadj
    have hnret' : ¬ N₂.IsRetNode (e z) := fun h ↦ hnret ((e.isRetNode_iff z).mp h)
    obtain ⟨ihs, ihd⟩ := ih _ hadj
    rw [compStart_eq_of_adj_not_ret hadj hnret, compStart_eq_of_adj_not_ret hadj' hnret',
      compDepth_eq_succ_of_adj_not_ret hadj hnret, compDepth_eq_succ_of_adj_not_ret hadj' hnret',
      ihs, ihd]; exact ⟨rfl, rfl⟩

/-- Every non-leaf vertex of `subdivideNetwork N.1 ch` has a unique non-reticulation child. -/
theorem existsUnique_subdivide_adj_not_ret {m : ℕ} (N : OneRetTreeChild V m)
    (ch : FreeEdgeChoice N.1) {x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hx : ¬ (subdivideNetwork N.1 ch).IsLeaf x) :
    ∃! w, (subdivideNetwork N.1 ch).digraph.Adj x w ∧ ¬ (subdivideNetwork N.1 ch).IsRetNode w := by
  classical
  let M := subdivideNetwork N.1 ch
  have hTC := subdivideNetwork_isTreeChild N.1 ch N.2.1
  have hdeg1 : M.digraph.outDegree x = 1 → ∃! w, M.digraph.Adj x w ∧ ¬ M.IsRetNode w := fun h1 ↦ by
    obtain ⟨w, hw, hnr⟩ := M.isTreeChild_iff.mp hTC x hx
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp ((M.digraph.outDegree_eq_card_filter x).symm.trans h1)
    have hwz : w = z := mem_singleton.mp
      (hz ▸ (mem_filter (p := fun y ↦ M.digraph.Adj x y)).mpr ⟨mem_univ w, hw⟩)
    exact ⟨w, ⟨hw, hnr⟩, fun y ⟨hy, _⟩ ↦ (mem_singleton.mp
      (hz ▸ (mem_filter (p := fun y ↦ M.digraph.Adj x y)).mpr ⟨mem_univ y, hy⟩)).trans hwz.symm⟩
  rcases M.vertex_cases x with rfl | hl | ht | hret
  exacts [hdeg1 M.root_outDeg, (hx hl).elim,
    (subdivideNetwork_treeNode_children N.1 ch N.2.1 ht).2, hdeg1 hret.outDegree_eq]

/-- Unique non-reticulation child of a non-leaf vertex in `subdivideNetwork N.1 ch`. -/
noncomputable def nextNonRet {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    {x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hx : ¬ (subdivideNetwork N.1 ch).IsLeaf x) :
    V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool) :=
  Classical.choose (existsUnique_subdivide_adj_not_ret N ch hx).exists
/-- `nextNonRet N ch hx` is an outgoing non-reticulation child of `x`. -/
theorem nextNonRet_spec {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    {x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hx : ¬ (subdivideNetwork N.1 ch).IsLeaf x) :
    (subdivideNetwork N.1 ch).digraph.Adj x (nextNonRet N ch hx) ∧
      ¬ (subdivideNetwork N.1 ch).IsRetNode (nextNonRet N ch hx) :=
  Classical.choose_spec (existsUnique_subdivide_adj_not_ret N ch hx).exists
/-- Any non-reticulation child of `x` in `subdivideNetwork N.1 ch` equals `nextNonRet`. -/
theorem eq_nextNonRet_of_adj_not_ret {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    {x w : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hw : (subdivideNetwork N.1 ch).digraph.Adj x w)
    (hnr : ¬ (subdivideNetwork N.1 ch).IsRetNode w) :
    ∃ hx : ¬ (subdivideNetwork N.1 ch).IsLeaf x, w = nextNonRet N ch hx := by
  have hx : ¬ (subdivideNetwork N.1 ch).IsLeaf x := fun hl ↦
    (Digraph.isSink_iff_outDegree_eq_zero.mpr
      ((subdivideNetwork N.1 ch).isLeaf_iff.mp hl)).not_adj w hw
  exact ⟨hx,
    (existsUnique_subdivide_adj_not_ret N ch hx).unique ⟨hw, hnr⟩ (nextNonRet_spec N ch hx)⟩

private theorem exists_pred_of_compDepth_eq_succ {N : BinaryPhylogeneticNetwork V L} {z : V}
    {d : ℕ} (h : compDepth N z = d + 1) :
    ∃ p, N.digraph.Adj p z ∧ ¬ N.IsRetNode z ∧
      compStart N p = compStart N z ∧ compDepth N p = d := by
  have hnz : ¬ IsPathCompStart N z := fun hs ↦ by rw [compDepth_of_isPathCompStart hs] at h; omega
  have ha := prevPathVertex_adj N hnz; have hr : ¬ N.IsRetNode z := fun hr ↦ hnz (.inr hr)
  exact ⟨prevPathVertex N hnz, ha, hr, (compStart_eq_of_adj_not_ret ha hr).symm,
    by have := compDepth_eq_succ_of_adj_not_ret ha hr; omega⟩

/-- In `subdivideNetwork N.1 ch`, `(compStart, compDepth)` uniquely determines every vertex. -/
theorem eq_of_subdivide_compStart_depth_eq {m : ℕ} (N : OneRetTreeChild V m)
    (ch : FreeEdgeChoice N.1) {y₁ y₂ : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hs : compStart (subdivideNetwork N.1 ch) y₁ = compStart (subdivideNetwork N.1 ch) y₂)
    (hd : compDepth (subdivideNetwork N.1 ch) y₁ = compDepth (subdivideNetwork N.1 ch) y₂) :
    y₁ = y₂ := by
  let M := subdivideNetwork N.1 ch
  suffices ∀ d : ℕ, ∀ z₁ z₂, compStart M z₁ = compStart M z₂ →
      compDepth M z₁ = d → compDepth M z₂ = d → z₁ = z₂ from this _ y₁ y₂ hs rfl hd.symm
  intro d; induction d with
  | zero =>
    intro z₁ z₂ hs₁ h₁ h₂
    exact congrArg Subtype.val ((compStart_of_isPathCompStart (compDepth_eq_zero_iff.mp h₁)).symm
      |>.trans (hs₁.trans (compStart_of_isPathCompStart (compDepth_eq_zero_iff.mp h₂))))
  | succ d ih =>
    intro z₁ z₂ hs₁ h₁ h₂
    obtain ⟨p₁, ha₁, hr₁, hs₁', hd₁'⟩ := exists_pred_of_compDepth_eq_succ h₁
    obtain ⟨p₂, ha₂, hr₂, hs₂', hd₂'⟩ := exists_pred_of_compDepth_eq_succ h₂
    have hp : p₁ = p₂ := ih _ _ (hs₁'.trans (hs₁.trans hs₂'.symm)) hd₁' hd₂'
    exact (eq_nextNonRet_of_adj_not_ret N ch ha₁ hr₁).2.trans
      (eq_nextNonRet_of_adj_not_ret N ch (hp ▸ ha₂) hr₂).2.symm

/-- No leaf of `subdivideNetwork N.1 ch` has strictly smaller `compDepth` than another vertex in
the same path-component. -/
theorem not_isLeaf_of_compDepth_lt {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    {x y : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hs : compStart (subdivideNetwork N.1 ch) x = compStart (subdivideNetwork N.1 ch) y)
    (hlt : compDepth (subdivideNetwork N.1 ch) x < compDepth (subdivideNetwork N.1 ch) y) :
    ¬ (subdivideNetwork N.1 ch).IsLeaf x := by
  let M := subdivideNetwork N.1 ch
  suffices ∀ d : ℕ, ∀ z, compStart M x = compStart M z → compDepth M z = d →
      compDepth M x < d → ¬ M.IsLeaf x from this _ y hs rfl hlt
  intro d; induction d with
  | zero => intro _ _ _ h; omega
  | succ d ih =>
    intro z hsz hdz hlt'
    obtain ⟨p, hap, hrp, hsp, hdp⟩ := exists_pred_of_compDepth_eq_succ hdz
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt') with hlt'' | heq
    · exact ih p (hsz.trans hsp.symm) hdp hlt''
    · have hxp : x = p :=
        eq_of_subdivide_compStart_depth_eq N ch (hsz.trans hsp.symm) (heq.trans hdp.symm)
      exact (eq_nextNonRet_of_adj_not_ret N ch (hxp ▸ hap) hrp).1

/-- Equivalence between `PathCompStart` and leaves of `subdivideNetwork N.1 ch`. -/
noncomputable def compLeafEquiv {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1) :
    PathCompStart (subdivideNetwork N.1 ch) ≃
      {v : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool) // (subdivideNetwork N.1 ch).IsLeaf v} := by
  classical
  let M := subdivideNetwork N.1 ch
  have hinj : Injective (fun ℓ : {v // M.IsLeaf v} ↦ compStart M ℓ.1) := fun ℓ₁ ℓ₂ h ↦ by
    rcases lt_trichotomy (compDepth M ℓ₁.1) (compDepth M ℓ₂.1) with hlt | heq | hgt
    · exact (not_isLeaf_of_compDepth_lt N ch h hlt ℓ₁.2).elim
    · exact Subtype.ext (eq_of_subdivide_compStart_depth_eq N ch h heq)
    · exact (not_isLeaf_of_compDepth_lt N ch h.symm hgt ℓ₂.2).elim
  have hcard : Fintype.card {v // M.IsLeaf v} = Fintype.card (PathCompStart M) :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ M.isLeaf_iff)).trans
      ((Fintype.card_congr M.leafLabel.symm).trans
        ((Fintype.card_fin m).trans (card_pathCompStart_subdivideNetwork N ch).symm))
  exact (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)).symm

/-- Terminal leaf of path-component `s` in `subdivideNetwork N.1 ch`. -/
noncomputable def compLeaf {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    (s : PathCompStart (subdivideNetwork N.1 ch)) :
    {v : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool) // (subdivideNetwork N.1 ch).IsLeaf v} :=
  compLeafEquiv N ch s
/-- Definitional unfolding of `compLeaf`. -/
lemma compLeaf_def {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    (s : PathCompStart (subdivideNetwork N.1 ch)) :
    compLeaf N ch s = compLeafEquiv N ch s := by rfl
/-- `compStart` of `compLeaf N ch s` equals `s`. -/
@[simp] theorem compStart_compLeaf {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    (s : PathCompStart (subdivideNetwork N.1 ch)) :
    compStart (subdivideNetwork N.1 ch) (compLeaf N ch s).1 = s :=
  (compLeafEquiv N ch).symm_apply_apply s
/-- `compLeaf` of the component containing leaf `v` equals `v`. -/
@[simp] theorem compLeaf_compStart_of_isLeaf {m : ℕ} (N : OneRetTreeChild V m)
    (ch : FreeEdgeChoice N.1) {v : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hv : (subdivideNetwork N.1 ch).IsLeaf v) :
    compLeaf N ch (compStart (subdivideNetwork N.1 ch) v) = ⟨v, hv⟩ :=
  (compLeafEquiv N ch).apply_symm_apply ⟨v, hv⟩

/-- Every vertex has `compDepth` at most its component's leaf, with equality iff it is a leaf. -/
theorem compDepth_le_compLeaf {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    (x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)) :
    let M := subdivideNetwork N.1 ch
    let ℓ := compLeaf N ch (compStart M x)
    compDepth M x ≤ compDepth M ℓ.1 ∧ (compDepth M x = compDepth M ℓ.1 ↔ M.IsLeaf x) := by
  intro M ℓ
  have hs : compStart M ℓ.1 = compStart M x := compStart_compLeaf N ch (compStart M x)
  exact ⟨not_lt.mp fun hlt ↦ not_isLeaf_of_compDepth_lt N ch hs hlt ℓ.2,
    ⟨fun heq ↦ eq_of_subdivide_compStart_depth_eq N ch hs.symm heq ▸ ℓ.2,
      fun hx ↦ congrArg (compDepth M ∘ Subtype.val) (compLeaf_compStart_of_isLeaf N ch hx).symm⟩⟩

/-! #### Inductive wave indexing of path-components -/

private noncomputable def maxLex (S : Finset (ℕ ×ₗ ℕ)) : ℕ ×ₗ ℕ :=
  if h : S.Nonempty then S.max' h else toLex (0, 0)
private theorem maxLex_mem {S : Finset (ℕ ×ₗ ℕ)} (h : S.Nonempty) : maxLex S ∈ S := by
  rw [maxLex]; split_ifs; exact S.max'_mem h
private theorem le_maxLex {S : Finset (ℕ ×ₗ ℕ)} {x : ℕ ×ₗ ℕ} (hx : x ∈ S) : x ≤ maxLex S := by
  rw [maxLex]; split_ifs with h; exacts [S.le_max' x hx, (h ⟨x, hx⟩).elim]

private noncomputable def fnIdx {α : Type*} {k : ℕ} (f : Fin k → α) (x : α) : ℕ := by
  classical exact if h : ∃ i : Fin k, f i = x then (Classical.choose h).val else k
private theorem fnIdx_apply_of_inj {α : Type*} {k : ℕ} {f : Fin k → α} (hf : Injective f)
    (i : Fin k) : fnIdx f (f i) = i.val := by
  classical rw [fnIdx]; split_ifs with h
  exacts [congrArg Fin.val (hf (Classical.choose_spec h)), (h ⟨i, rfl⟩).elim]

private noncomputable def fnRetKey {N : BinaryPhylogeneticNetwork V L} {k : ℕ}
    (f : Fin k → PathCompStart N) (s : PathCompStart N) : ℕ ×ₗ ℕ := by
  classical exact maxLex ((Finset.univ.filter (fun p : V ↦ N.digraph.Adj p s.1)).image
    (fun p ↦ toLex (fnIdx f (compStart N p), compDepth N p)))
private noncomputable def fnReady {N : BinaryPhylogeneticNetwork V L} {k : ℕ}
    (f : Fin k → PathCompStart N) : Finset (PathCompStart N) := by
  classical exact Finset.univ.filter fun s ↦ (∀ i : Fin k, f i ≠ s) ∧
    ∀ p : V, N.digraph.Adj p s.1 → ∃ i : Fin k, f i = compStart N p
private theorem mem_fnReady {N : BinaryPhylogeneticNetwork V L} {k : ℕ}
    {f : Fin k → PathCompStart N} {s : PathCompStart N} :
    s ∈ fnReady f ↔ (∀ i : Fin k, f i ≠ s) ∧
      ∀ p : V, N.digraph.Adj p s.1 → ∃ i : Fin k, f i = compStart N p := by
  classical exact mem_filter.trans (and_iff_right (mem_univ s))

private noncomputable def waveAt (N : BinaryPhylogeneticNetwork V L) (m : ℕ) : PathCompStart N :=
  WellFounded.fix (C := fun _ ↦ PathCompStart N) Nat.lt_wfRel.wf (fun k rec ↦
    if _ : k = 0 then rootStart N
    else
      let f : Fin k → PathCompStart N := fun i ↦ rec i.val i.isLt
      if hne : (fnReady f).Nonempty then
        Classical.choose (Finset.mem_image.mp
          (Finset.min'_mem ((fnReady f).image (fnRetKey f)) (hne.image (fnRetKey f))))
      else rootStart N) m
private theorem waveAt_zero (N : BinaryPhylogeneticNetwork V L) : waveAt N 0 = rootStart N := by
  rw [waveAt, WellFounded.fix_eq]; rfl
private theorem waveAt_pos_of_nonempty {N : BinaryPhylogeneticNetwork V L} {k : ℕ} (hk0 : k ≠ 0)
    (hne : (fnReady (fun i : Fin k ↦ waveAt N i.val)).Nonempty) :
    let f : Fin k → PathCompStart N := fun i ↦ waveAt N i.val
    waveAt N k ∈ fnReady f ∧ ∀ t ∈ fnReady f, fnRetKey f (waveAt N k) ≤ fnRetKey f t := by
  intro f
  have heq : waveAt N k = Classical.choose (Finset.mem_image.mp
      (Finset.min'_mem ((fnReady f).image (fnRetKey f)) (hne.image (fnRetKey f)))) := by
    conv_lhs => rw [waveAt, WellFounded.fix_eq]
    split_ifs with h0; · exact (hk0 h0).elim
    · change (if hne' : (fnReady f).Nonempty then _ else _) = _
      split_ifs with hne'; exacts [rfl, (hne' hne).elim]
  obtain ⟨hm, hmin⟩ := Classical.choose_spec (Finset.mem_image.mp
    (Finset.min'_mem ((fnReady f).image (fnRetKey f)) (hne.image (fnRetKey f))))
  rw [heq]; exact ⟨hm, fun t ht ↦ hmin.symm ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ ht)⟩

private theorem fnReady_nonempty_of_inj {N : BinaryPhylogeneticNetwork V L} {k : ℕ}
    {f : Fin k → PathCompStart N} (hf : Injective f) (hk : k < Fintype.card (PathCompStart N)) :
    (fnReady f).Nonempty := by
  classical
  let U : Finset (PathCompStart N) := Finset.univ.filter fun s ↦ ∀ i : Fin k, f i ≠ s
  have hU : U.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : (Finset.univ : Finset (PathCompStart N)) ⊆
        (Finset.univ : Finset (Fin k)).image f := fun s _ ↦ by
      by_contra hns; rw [Finset.mem_image] at hns; push Not at hns
      exact notMem_empty s (hemp ▸ mem_filter.mpr ⟨mem_univ _, fun i ↦ hns i (mem_univ i)⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_image_of_injective _ hf, Finset.card_univ,
      Fintype.card_fin] at hle; omega
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let rk : PathCompStart N → ℕ := fun s ↦ (σ s.1).val
  let rMin := (U.image rk).min' (hU.image rk)
  obtain ⟨s, hsU, hsr⟩ := Finset.mem_image.mp ((U.image rk).min'_mem (hU.image rk))
  refine ⟨s, mem_fnReady.mpr ⟨(mem_filter.mp hsU).2, fun p hp ↦ ?_⟩⟩
  have hle : ∀ z : V, Relation.ReflTransGen N.digraph.Adj (compStart N p).1 z →
      (σ (compStart N p).1).val ≤ (σ z).val := fun z hrel ↦ by
    induction hrel with
    | refl => exact le_rfl
    | tail _ hadj ih => exact le_trans ih (Nat.le_of_lt (hσ hadj))
  have hsr' : (σ s.1).val = rMin := hsr
  have hlt : rk (compStart N p) < rMin :=
    lt_of_le_of_lt (hle p (reflTransGen_compStart N p)) (hsr' ▸ hσ hp)
  by_contra hnp; push Not at hnp
  exact not_le_of_gt hlt ((U.image rk).min'_le _
    (Finset.mem_image_of_mem rk (mem_filter.mpr ⟨mem_univ _, hnp⟩)))

private theorem waveAt_injOn (N : BinaryPhylogeneticNetwork V L) :
    ∀ k ≤ Fintype.card (PathCompStart N), Injective (fun i : Fin k ↦ waveAt N i.val)
  | 0, _ => fun i ↦ Fin.elim0 i
  | k + 1, hk => by
    by_cases hk0 : k = 0
    · subst hk0; exact fun i j _ ↦ Fin.ext (by omega)
    · have ih := waveAt_injOn N k (by omega)
      have hnot := (mem_fnReady.mp
        (waveAt_pos_of_nonempty hk0 (fnReady_nonempty_of_inj ih (by omega))).1).1
      intro i j hij; dsimp only at hij
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · exact Fin.ext (congrArg (Fin.val (n := k)) (ih (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) hij))
      · have hj_eq : j.val = k := by omega
        rw [hj_eq] at hij; exact (hnot ⟨i.val, hi⟩ hij).elim
      · have hi_eq : i.val = k := by omega
        rw [hi_eq] at hij; exact (hnot ⟨j.val, hj⟩ hij.symm).elim
      · exact Fin.ext (by omega)

private theorem fnRetKey_injOn_ready {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    {k : ℕ} (hk0 : 0 < k) {f : Fin k → PathCompStart (subdivideNetwork N.1 ch)}
    (hf : Injective f) (hf0 : f ⟨0, hk0⟩ = rootStart (subdivideNetwork N.1 ch))
    {s₁ s₂ : PathCompStart (subdivideNetwork N.1 ch)} (h₁ : s₁ ∈ fnReady f) (h₂ : s₂ ∈ fnReady f)
    (heq : fnRetKey f s₁ = fnRetKey f s₂) : s₁ = s₂ := by
  classical
  let M := subdivideNetwork N.1 ch
  have hTC := subdivideNetwork_isTreeChild N.1 ch N.2.1
  have hr₁ : M.IsRetNode s₁.1 :=
    isRetNode_of_ne_rootStart fun h ↦ (mem_fnReady.mp h₁).1 ⟨0, hk0⟩ (hf0.trans h.symm)
  have hr₂ : M.IsRetNode s₂.1 :=
    isRetNode_of_ne_rootStart fun h ↦ (mem_fnReady.mp h₂).1 ⟨0, hk0⟩ (hf0.trans h.symm)
  have hne₁ : (Finset.univ.filter (fun p ↦ M.digraph.Adj p s₁.1)).Nonempty :=
    Finset.card_pos.mp (by rw [← M.digraph.inDegree_eq_card_filter, hr₁.inDegree_eq]; omega)
  have hne₂ : (Finset.univ.filter (fun p ↦ M.digraph.Adj p s₂.1)).Nonempty :=
    Finset.card_pos.mp (by rw [← M.digraph.inDegree_eq_card_filter, hr₂.inDegree_eq]; omega)
  obtain ⟨p₁, hp₁, hk₁⟩ := Finset.mem_image.mp (maxLex_mem (hne₁.image
    (fun p ↦ toLex (fnIdx f (compStart M p), compDepth M p))))
  obtain ⟨p₂, hp₂, hk₂⟩ := Finset.mem_image.mp (maxLex_mem (hne₂.image
    (fun p ↦ toLex (fnIdx f (compStart M p), compDepth M p))))
  have hpair := Prod.mk.inj (ofLex.injective
    ((hk₁.trans (by change fnRetKey f s₁ = fnRetKey f s₂; exact heq)).trans hk₂.symm))
  obtain ⟨j₁, hj₁⟩ := (mem_fnReady.mp h₁).2 p₁ (mem_filter.mp hp₁).2
  obtain ⟨j₂, hj₂⟩ := (mem_fnReady.mp h₂).2 p₂ (mem_filter.mp hp₂).2
  have hj_eq : j₁ = j₂ := Fin.ext (by
    have := hpair.1; rwa [← hj₁, ← hj₂, fnIdx_apply_of_inj hf, fnIdx_apply_of_inj hf] at this)
  have hpeq : p₁ = p₂ := eq_of_subdivide_compStart_depth_eq N ch
    (hj₁.symm.trans (congrArg f hj_eq |>.trans hj₂)) hpair.2
  have htree := ret_parent_isTreeNode M hTC hr₁ (mem_filter.mp hp₁).2
  exact Subtype.ext ((subdivideNetwork_treeNode_children N.1 ch N.2.1 htree).1.unique
    ⟨(mem_filter.mp hp₁).2, hr₁⟩ ⟨hpeq ▸ (mem_filter.mp hp₂).2, hr₂⟩)

/-- Inductive wave indexing bijection `Fin (n + 1) ≃ PathCompStart (subdivideNetwork N.1 ch)`. -/
noncomputable def compIndexEquiv {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : Fin (n + 1) ≃ PathCompStart (subdivideNetwork N.1 ch) := by
  classical
  have hcard := card_pathCompStart_subdivideNetwork N ch
  have hinj := waveAt_injOn (subdivideNetwork N.1 ch) (n + 1) (by omega)
  exact Equiv.ofBijective (fun i : Fin (n + 1) ↦ waveAt (subdivideNetwork N.1 ch) i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [hcard, Fintype.card_fin]⟩)

/-- Maximum `ℕ ×ₗ ℕ` parent key of the `(c + 1)`-th component under `f`. -/
noncomputable def maxParentKeyOf {n : ℕ} {M : BinaryPhylogeneticNetwork W (Fin (n + 1))}
    (f : Fin (n + 1) ≃ PathCompStart M) (c : Fin n) : ℕ ×ₗ ℕ := by
  classical exact maxLex ((Finset.univ.filter (fun p : W ↦ M.digraph.Adj p (f c.succ).1)).image
    (fun p ↦ toLex ((f.symm (compStart M p)).val, compDepth M p)))

/-- Maximum-parent `ℕ ×ₗ ℕ` key of the `(c + 1)`-th wave-indexed path-component. -/
noncomputable def compMaxParentKey {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : Fin n → ℕ ×ₗ ℕ :=
  maxParentKeyOf (compIndexEquiv N ch)
/-- Definitional unfolding of `compMaxParentKey` at column `c`. -/
lemma compMaxParentKey_apply {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    (c : Fin n) : compMaxParentKey N ch c = maxParentKeyOf (compIndexEquiv N ch) c := by rfl

/-- Any parent `p` of `(f c.succ).1` contributes a key at most `maxParentKeyOf f c`. -/
theorem le_maxParentKeyOf_of_adj {n : ℕ} {M : BinaryPhylogeneticNetwork W (Fin (n + 1))}
    (f : Fin (n + 1) ≃ PathCompStart M) (c : Fin n) {p : W} (hp : M.digraph.Adj p (f c.succ).1) :
    toLex ((f.symm (compStart M p)).val, compDepth M p) ≤ maxParentKeyOf f c := by
  classical
  change _ ≤ maxLex ((Finset.univ.filter (fun q : W ↦ M.digraph.Adj q (f c.succ).1)).image _)
  exact le_maxLex (Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ p, hp⟩))

/-- `maxParentKeyOf f c ≤ k` iff every parent of `(f c.succ).1` has key at most `k`. -/
theorem maxParentKeyOf_le_iff {n : ℕ} {M : BinaryPhylogeneticNetwork W (Fin (n + 1))}
    (f : Fin (n + 1) ≃ PathCompStart M) (c : Fin n) {k : ℕ ×ₗ ℕ} :
    maxParentKeyOf f c ≤ k ↔
      ∀ p : W, M.digraph.Adj p (f c.succ).1 →
        toLex ((f.symm (compStart M p)).val, compDepth M p) ≤ k := by
  classical
  refine ⟨fun hle p hp ↦ le_trans (le_maxParentKeyOf_of_adj f c hp) hle, fun hall ↦ ?_⟩
  change maxLex ((Finset.univ.filter (fun p : W ↦ M.digraph.Adj p (f c.succ).1)).image _) ≤ k
  rw [maxLex]; split_ifs with hne
  · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact hall p (mem_filter.mp hp).2
  · obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective k
    rw [Prod.Lex.toLex_le_toLex]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    exacts [.inr ⟨rfl, Nat.zero_le b⟩, .inl ha]

/-- When `(f c.succ).1` has a parent, `maxParentKeyOf f c` is achieved by some parent. -/
theorem exists_parent_eq_maxParentKeyOf {n : ℕ} {M : BinaryPhylogeneticNetwork W (Fin (n + 1))}
    (f : Fin (n + 1) ≃ PathCompStart M) (c : Fin n) (hne : ∃ p : W, M.digraph.Adj p (f c.succ).1) :
    ∃ p : W, M.digraph.Adj p (f c.succ).1 ∧
      toLex ((f.symm (compStart M p)).val, compDepth M p) = maxParentKeyOf f c := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  have hs : ((Finset.univ.filter (fun p : W ↦ M.digraph.Adj p (f c.succ).1)).image
      (fun p ↦ toLex ((f.symm (compStart M p)).val, compDepth M p))).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ p₀, hp₀⟩)⟩
  obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp (maxLex_mem hs)
  exact ⟨p, (mem_filter.mp hp).2, hpk⟩

/-- Wave index `0` is assigned to `rootStart`. -/
@[simp] theorem compIndexEquiv_zero {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) :
    compIndexEquiv N ch 0 = rootStart (subdivideNetwork N.1 ch) :=
  waveAt_zero (subdivideNetwork N.1 ch)
/-- Every positive wave index starts at a reticulation node of `subdivideNetwork N.1 ch`. -/
theorem isRetNode_compIndexEquiv_succ {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) (c : Fin n) :
    (subdivideNetwork N.1 ch).IsRetNode (compIndexEquiv N ch c.succ).1 :=
  isRetNode_of_ne_rootStart fun h ↦ Fin.succ_ne_zero c
    ((compIndexEquiv N ch).injective (h.trans (compIndexEquiv_zero N ch).symm))

/-- Both parents of the `(c + 1)`-th wave-indexed reticulation node lie in strictly earlier
indexed path-components. -/
theorem compIndex_parent_lt {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    (c : Fin n) {p : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hp : (subdivideNetwork N.1 ch).digraph.Adj p (compIndexEquiv N ch c.succ).1) :
    (compIndexEquiv N ch).symm (compStart (subdivideNetwork N.1 ch) p) < c.succ := by
  let M := subdivideNetwork N.1 ch
  have hcard : Fintype.card (PathCompStart M) = n + 1 := card_pathCompStart_subdivideNetwork N ch
  have hinj := waveAt_injOn M (c.val + 1) (by omega)
  have hne := fnReady_nonempty_of_inj hinj (by omega)
  obtain ⟨i, hi⟩ := (mem_fnReady.mp (waveAt_pos_of_nonempty (Nat.succ_ne_zero c.val) hne).1).2 p hp
  have hfull : compIndexEquiv N ch ⟨i.val, by omega⟩ = compStart M p := hi
  rw [← hfull, Equiv.symm_apply_apply]; exact i.isLt

private theorem compMaxParentKey_eq_fnRetKey {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) (c : Fin n) :
    compMaxParentKey N ch c =
      fnRetKey (fun i : Fin (c.val + 1) ↦ waveAt (subdivideNetwork N.1 ch) i.val)
        (waveAt (subdivideNetwork N.1 ch) (c.val + 1)) := by
  classical
  let M := subdivideNetwork N.1 ch
  have hcard : Fintype.card (PathCompStart M) = n + 1 := card_pathCompStart_subdivideNetwork N ch
  have hinj := waveAt_injOn M (c.val + 1) (by omega)
  simp only [compMaxParentKey, maxParentKeyOf, fnRetKey]
  congr 1; refine Finset.image_congr fun p hp ↦ ?_
  let j := (compIndexEquiv N ch).symm (compStart M p)
  have hj_lt : j.val < c.val + 1 := compIndex_parent_lt N ch c (mem_filter.mp hp).2
  have hj_eq : waveAt M j.val = compStart M p := (compIndexEquiv N ch).apply_symm_apply _
  have hfn : fnIdx (fun i : Fin (c.val + 1) ↦ waveAt M i.val) (compStart M p) = j.val := by
    rw [← hj_eq]; exact fnIdx_apply_of_inj hinj ⟨j.val, hj_lt⟩
  rw [hfn]

/-- Across all waves, `compMaxParentKey N ch` is strictly increasing. -/
theorem compMaxParentKey_strictMono {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : StrictMono (compMaxParentKey N ch) := by
  classical
  let M := subdivideNetwork N.1 ch
  have hcard : Fintype.card (PathCompStart M) = n + 1 := card_pathCompStart_subdivideNetwork N ch
  rcases n with _ | n'; · intro a; exact Fin.elim0 a
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  let k := i.val; have hk : k + 1 < n' + 1 := Nat.succ_lt_succ i.isLt
  change compMaxParentKey N ch ⟨k, by omega⟩ < compMaxParentKey N ch ⟨k + 1, hk⟩
  rw [compMaxParentKey_eq_fnRetKey N ch ⟨k, by omega⟩,
    compMaxParentKey_eq_fnRetKey N ch ⟨k + 1, hk⟩]; dsimp only
  let f₀ : Fin (k + 1) → PathCompStart M := fun j ↦ waveAt M j.val
  let f₁ : Fin (k + 2) → PathCompStart M := fun j ↦ waveAt M j.val
  have hinj₀ := waveAt_injOn M (k + 1) (by omega)
  have hinj₁ := waveAt_injOn M (k + 2) (by omega)
  obtain ⟨hs₁_mem, hs₁_min⟩ := waveAt_pos_of_nonempty (Nat.succ_ne_zero k)
    (fnReady_nonempty_of_inj hinj₀ (by omega))
  obtain ⟨hs₂_mem, _⟩ := waveAt_pos_of_nonempty (Nat.succ_ne_zero (k + 1))
    (fnReady_nonempty_of_inj hinj₁ (by omega))
  let s₁ := waveAt M (k + 1); let s₂ := waveAt M (k + 2)
  have hs₂_ne_s₁ : s₁ ≠ s₂ := fun h ↦ (mem_fnReady.mp hs₂_mem).1 ⟨k + 1, by omega⟩ h
  by_cases hs₂_r₀ : s₂ ∈ fnReady f₀
  · have hkey_eq : fnRetKey f₁ s₂ = fnRetKey f₀ s₂ := by
      simp only [fnRetKey]; congr 1; refine Finset.image_congr fun p hp ↦ ?_
      obtain ⟨j, hj⟩ := (mem_fnReady.mp hs₂_r₀).2 p (mem_filter.mp hp).2
      have h0 : fnIdx f₀ (compStart M p) = j.val := by rw [← hj]; exact fnIdx_apply_of_inj hinj₀ j
      have h1 : fnIdx f₁ (compStart M p) = j.val := by
        rw [← hj]; exact fnIdx_apply_of_inj hinj₁ ⟨j.val, by omega⟩
      rw [h1, h0]
    rw [hkey_eq]; exact lt_of_le_of_ne (hs₁_min s₂ hs₂_r₀) fun heq ↦ hs₂_ne_s₁
      (fnRetKey_injOn_ready N ch (Nat.succ_pos k) hinj₀ (waveAt_zero M) hs₁_mem hs₂_r₀ heq)
  · have hex_p : ∃ p₀, M.digraph.Adj p₀ s₂.1 ∧ compStart M p₀ = s₁ := by
      by_contra hall; push Not at hall; apply hs₂_r₀
      refine mem_fnReady.mpr ⟨fun j ↦ (mem_fnReady.mp hs₂_mem).1 ⟨j.val, by omega⟩, fun p hp ↦ ?_⟩
      obtain ⟨j, hj⟩ := (mem_fnReady.mp hs₂_mem).2 p hp
      by_cases hjlt : j.val < k + 1
      · exact ⟨⟨j.val, hjlt⟩, hj⟩
      · have hjeq : j.val = k + 1 := by omega
        exact (hall p hp (hj.symm.trans (by rw [hjeq]))).elim
    obtain ⟨p₀, hp₀, hp₀s⟩ := hex_p
    have hr₁ : M.IsRetNode s₁.1 := isRetNode_of_ne_rootStart fun h ↦
      (mem_fnReady.mp hs₁_mem).1 ⟨0, Nat.succ_pos k⟩ ((waveAt_zero M).trans h.symm)
    have hne₁ : (Finset.univ.filter (fun p ↦ M.digraph.Adj p s₁.1)).Nonempty :=
      Finset.card_pos.mp (by rw [← M.digraph.inDegree_eq_card_filter, hr₁.inDegree_eq]; omega)
    obtain ⟨q, hq, hqk⟩ := Finset.mem_image.mp (maxLex_mem (hne₁.image
      (fun p ↦ toLex (fnIdx f₀ (compStart M p), compDepth M p))))
    obtain ⟨iq, hiq⟩ := (mem_fnReady.mp hs₁_mem).2 q (mem_filter.mp hq).2
    have hk₁_lt : fnRetKey f₀ s₁ < toLex (k + 1, 0) := by
      change maxLex _ < _; rw [← hqk, ← hiq, fnIdx_apply_of_inj hinj₀, Prod.Lex.toLex_lt_toLex]
      exact .inl iq.isLt
    have hp₀_idx : fnIdx f₁ (compStart M p₀) = k + 1 := by
      rw [hp₀s]; exact fnIdx_apply_of_inj hinj₁ ⟨k + 1, by omega⟩
    have hk₂_ge : (toLex (k + 1, 0) : ℕ ×ₗ ℕ) ≤ fnRetKey f₁ s₂ := by
      refine le_trans ?_
        (le_maxLex (Finset.mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hp₀⟩)))
      rw [hp₀_idx, Prod.Lex.toLex_le_toLex]; exact .inr ⟨rfl, Nat.zero_le _⟩
    exact lt_of_lt_of_le hk₁_lt hk₂_ge

private theorem maxParentKeyOf_le_of_agree {n : ℕ} {M : BinaryPhylogeneticNetwork W (Fin (n + 1))}
    (f g : Fin (n + 1) ≃ PathCompStart M) (hf0 : f 0 = rootStart M) (hg0 : g 0 = rootStart M)
    (hf_par : ∀ c : Fin n, ∀ p : W, M.digraph.Adj p (f c.succ).1 → f.symm (compStart M p) < c.succ)
    (hg_mono : StrictMono (maxParentKeyOf g)) (c : Fin n)
    (hagree : ∀ j : Fin (n + 1), j.val < c.val + 1 → f j = g j) :
    ∃ c₂ : Fin n, g c₂.succ = f c.succ ∧ maxParentKeyOf g c₂ = maxParentKeyOf f c ∧
      maxParentKeyOf g c ≤ maxParentKeyOf f c := by
  classical
  have hg_ne0 : g.symm (f c.succ) ≠ 0 := fun h ↦ Fin.succ_ne_zero c (f.injective
    (((g.apply_symm_apply _).symm.trans (congrArg g h |>.trans hg0)).trans hf0.symm))
  obtain ⟨c₂, hc₂⟩ := Fin.eq_succ_of_ne_zero hg_ne0
  have hc₂_eq : g c₂.succ = f c.succ := by rw [← hc₂, g.apply_symm_apply]
  have hle₂ : c ≤ c₂ := not_lt.mp fun hlt ↦ ne_of_lt (Fin.succ_lt_succ_iff.mpr hlt)
    (f.injective ((hagree c₂.succ (Nat.succ_lt_succ hlt)).trans hc₂_eq))
  have hkey : maxParentKeyOf g c₂ = maxParentKeyOf f c := by
    simp only [maxParentKeyOf, hc₂_eq]; congr 1; refine Finset.image_congr fun p hp ↦ ?_
    have hplt : (f.symm (compStart M p)).val < c.val + 1 := hf_par c p (mem_filter.mp hp).2
    rw [g.symm_apply_eq.mpr ((hagree _ hplt).symm.trans (f.apply_symm_apply _)).symm]
  exact ⟨c₂, hc₂_eq, hkey, hkey ▸ hg_mono.monotone hle₂⟩

/-- Uniqueness characterization of `compIndexEquiv N ch`. -/
theorem compIndexEquiv_unique {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    (f : Fin (n + 1) ≃ PathCompStart (subdivideNetwork N.1 ch))
    (hf0 : f 0 = rootStart (subdivideNetwork N.1 ch))
    (hf_par : ∀ (c : Fin n) (p : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)),
      (subdivideNetwork N.1 ch).digraph.Adj p (f c.succ).1 →
        f.symm (compStart (subdivideNetwork N.1 ch) p) < c.succ)
    (hf_mono : StrictMono (maxParentKeyOf f)) :
    f = compIndexEquiv N ch := by
  let M := subdivideNetwork N.1 ch; let g := compIndexEquiv N ch
  have hg0 : g 0 = rootStart M := compIndexEquiv_zero N ch
  have hg_mono : StrictMono (maxParentKeyOf g) := compMaxParentKey_strictMono N ch
  suffices ∀ (k : ℕ) (hk : k < n + 1), f ⟨k, hk⟩ = g ⟨k, hk⟩ by
    ext i; exact congrArg Subtype.val (this i.val i.isLt)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; rcases k with _ | cval
    · exact hf0.trans hg0.symm
    · let c : Fin n := ⟨cval, by omega⟩
      obtain ⟨c₂, hc₂_eq, hkey_fg, h1⟩ := maxParentKeyOf_le_of_agree f g hf0 hg0 hf_par hg_mono c
        fun j hj ↦ ih j.val hj j.isLt
      obtain ⟨_, _, _, h2⟩ := maxParentKeyOf_le_of_agree g f hg0 hf0
        (fun c p hp ↦ compIndex_parent_lt N ch c hp) hf_mono c
        fun j hj ↦ (ih j.val hj j.isLt).symm
      exact hc₂_eq.symm.trans (congrArg (fun x ↦ g x.succ)
        (hg_mono.injective (hkey_fg.trans (le_antisymm h2 h1))))

end PathComponents

end Papers.arxiv_2609_28892
