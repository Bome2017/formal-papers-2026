module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11207.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import PaperLib.Combinatorics.Graph.Tree

import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Isomorphism

/-!
# Structural Class $\mathcal{H}_k$ for the König-Egerváry Theorem for $k$-Trees

This file formalizes trivial and nontrivial blocks, endblocks, attachment sets $X_x$ relative to
a block $B$, edge-type normalization for $k$-subdivisions, the structural class $\mathcal{H}_k$
(`InClassH`), and the Section 3 equivalences for $\mathcal{H}_k$ and connected components.

## Main declarations

- `Papers.«arxiv-2611.11207».IsTrivialBlock`, `Papers.«arxiv-2611.11207».IsNontrivialBlock`:
  blocks of order $\le 2$ and $\ge 3$ respectively.
- `Papers.«arxiv-2611.11207».cutVerticesIn`, `Papers.«arxiv-2611.11207».IsEndblock`:
  cut-vertices contained in a block $B$ and endblocks.
- `Papers.«arxiv-2611.11207».componentOfBlock`, `Papers.«arxiv-2611.11207».attachmentSet`:
  the connected component $C_B$ containing $B$ and the attachment sets $X_x$.
- `Papers.«arxiv-2611.11207».IsSub.exists_edgeType_self`: normalization of edge types of a
  $k$-subdivision multigraph $H$ to `Graph V V`.
- `Papers.«arxiv-2611.11207».InClassH`: the structural graph class $\mathcal{H}_k$.
- `Papers.«arxiv-2611.11207».small_condition_iff`,
  `Papers.«arxiv-2611.11207».small_region_iff`,
  `Papers.«arxiv-2611.11207».inClassH_iff_forall_component`.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 3 (lines 243–270,
  definitions of trivial/nontrivial blocks, endblocks, $C_B$, $X_i$, $\mathcal{H}_k$,
  equations `(1)` and `(2)`, component invariance),
  `arXiv:2611.11207v1`.
-/

namespace Papers.arxiv_2611_11207

open SimpleGraph
open scoped Graph

public section

/-! ### Blocks, cut-vertices, and endblocks -/

/-- A block `B` of `G` is trivial if it has at most `2` vertices. -/
def IsTrivialBlock {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ B.ncard ≤ 2

theorem isTrivialBlock_def {V : Type*} (G : SimpleGraph V) (B : Set V) :
    IsTrivialBlock G B ↔ G.IsBlock B ∧ B.ncard ≤ 2 :=
  Iff.rfl

theorem IsTrivialBlock.isBlock {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : IsTrivialBlock G B) : G.IsBlock B :=
  hB.1

theorem IsTrivialBlock.ncard_le_two {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : IsTrivialBlock G B) : B.ncard ≤ 2 :=
  hB.2

/-- A block `B` of `G` is nontrivial if it has at least `3` vertices. -/
def IsNontrivialBlock {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ 3 ≤ B.ncard

theorem isNontrivialBlock_def {V : Type*} (G : SimpleGraph V) (B : Set V) :
    IsNontrivialBlock G B ↔ G.IsBlock B ∧ 3 ≤ B.ncard :=
  Iff.rfl

theorem IsNontrivialBlock.isBlock {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : IsNontrivialBlock G B) : G.IsBlock B :=
  hB.1

theorem IsNontrivialBlock.three_le_ncard {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : IsNontrivialBlock G B) : 3 ≤ B.ncard :=
  hB.2

theorem IsNontrivialBlock.finite {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : IsNontrivialBlock G B) : B.Finite :=
  Set.finite_of_ncard_pos (Nat.lt_of_lt_of_le (by decide) hB.three_le_ncard)

theorem IsNontrivialBlock.isVertexConnected_two {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : IsNontrivialBlock G B) : (G.induce B).IsVertexConnected 2 := by
  refine hB.isBlock.isVertexConnected_two ?_
  have hfin := hB.finite
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hB.three_le_ncard

theorem IsNontrivialBlock.connected_compl_singleton {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : IsNontrivialBlock G B) (x : B) : (G.induce (B \ {x.1})).Connected := by
  have hvc := isVertexConnected_iff.mp hB.isVertexConnected_two
  have hpre : ((G.induce B).induce ({x}ᶜ : Set B)).Preconnected := by
    apply hvc.2
    rw [Set.encard_singleton]
    exact (by decide : (1 : ℕ∞) < 2)
  have hnonempty : (B \ {x.1}).Nonempty := by
    have hfin : (B \ {x.1}).Finite := hB.finite.sdiff
    rw [← Set.ncard_pos hfin]
    have hcard := Set.ncard_sdiff_singleton_add_one x.2 hB.finite
    have h3 := hB.three_le_ncard
    omega
  let e : (G.induce B).induce ({x}ᶜ : Set B) ≃g G.induce (B \ {x.1}) :=
    { toFun := fun v ↦ ⟨v.1.1, v.1.2, fun h ↦ v.2 (Subtype.ext h)⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, fun h ↦ v.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hne : Nonempty ↑(B \ {x.1}) := hnonempty.to_subtype
  exact (connected_iff _).mpr ⟨e.preconnected_iff.mp hpre, hne⟩

/-- The set of cut-vertices of `G` contained in `B`. -/
def cutVerticesIn {V : Type*} (G : SimpleGraph V) (B : Set V) : Set V :=
  {x ∈ B | G.IsCutVertex x}

@[simp]
theorem mem_cutVerticesIn {V : Type*} {G : SimpleGraph V} {B : Set V} {x : V} :
    x ∈ cutVerticesIn G B ↔ x ∈ B ∧ G.IsCutVertex x :=
  Iff.rfl

theorem cutVerticesIn_def {V : Type*} (G : SimpleGraph V) (B : Set V) :
    cutVerticesIn G B = {x ∈ B | G.IsCutVertex x} :=
  Set.ext fun _ ↦ mem_cutVerticesIn

theorem cutVerticesIn_subset {V : Type*} (G : SimpleGraph V) (B : Set V) :
    cutVerticesIn G B ⊆ B :=
  fun _ hx ↦ hx.1

/-- An endblock of `G` is a block containing at most one cut-vertex of `G`. -/
def IsEndblock {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsBlock B ∧ (cutVerticesIn G B).ncard ≤ 1

theorem isEndblock_def {V : Type*} (G : SimpleGraph V) (B : Set V) :
    IsEndblock G B ↔ G.IsBlock B ∧ (cutVerticesIn G B).ncard ≤ 1 :=
  Iff.rfl

theorem IsEndblock.isBlock {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : IsEndblock G B) : G.IsBlock B :=
  hB.1

theorem IsEndblock.ncard_cutVerticesIn_le_one {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : IsEndblock G B) : (cutVerticesIn G B).ncard ≤ 1 :=
  hB.2

/-! ### Component containing `B` and attachment sets -/

/-- The vertex set of the connected component of `G` containing `B`. -/
def componentOfBlock {V : Type*} (G : SimpleGraph V) (B : Set V) : Set V :=
  {v : V | ∃ b ∈ B, G.Reachable b v}

@[simp]
theorem mem_componentOfBlock_iff {V : Type*} {G : SimpleGraph V} {B : Set V} {v : V} :
    v ∈ componentOfBlock G B ↔ ∃ b ∈ B, G.Reachable b v :=
  Iff.rfl

theorem componentOfBlock_def {V : Type*} (G : SimpleGraph V) (B : Set V) :
    componentOfBlock G B = {v : V | ∃ b ∈ B, G.Reachable b v} :=
  Set.ext fun _ ↦ mem_componentOfBlock_iff

theorem block_subset_componentOfBlock {V : Type*} {G : SimpleGraph V} {B : Set V} :
    B ⊆ componentOfBlock G B :=
  fun v hv ↦ ⟨v, hv, Reachable.refl v⟩

private theorem reachable_of_mem_componentOfBlock {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) {b v : V} (hb : b ∈ B) (hv : v ∈ componentOfBlock G B) :
    G.Reachable b v := by
  obtain ⟨b', hb', hreach⟩ := hv
  have hbb' : G.Reachable b b' :=
    (hB.connected.preconnected ⟨b, hb⟩ ⟨b', hb'⟩).map (Embedding.induce B).toHom
  exact hbb'.trans hreach

/-- The attachment set `X_x` of `B` at `x`: the union of the vertex sets of all connected
components of `C_B - x` disjoint from `B`. -/
def attachmentSet {V : Type*} (G : SimpleGraph V) (B : Set V) (x : V) : Set V :=
  {v : V | ∃ hv : v ∈ componentOfBlock G B \ {x},
    Disjoint
      (Subtype.val ''
        ((G.induce (componentOfBlock G B \ {x})).connectedComponentMk ⟨v, hv⟩).supp)
      B}

theorem attachmentSet_def {V : Type*} (G : SimpleGraph V) (B : Set V) (x : V) :
    attachmentSet G B x =
      {v : V | ∃ hv : v ∈ componentOfBlock G B \ {x},
        Disjoint
          (Subtype.val ''
            ((G.induce (componentOfBlock G B \ {x})).connectedComponentMk ⟨v, hv⟩).supp)
          B} :=
  Set.ext fun _ ↦ Iff.rfl

theorem attachmentSet_subset_componentOfBlock {V : Type*} {G : SimpleGraph V} {B : Set V}
    {x : V} : attachmentSet G B x ⊆ componentOfBlock G B \ {x} :=
  fun _ ⟨hv, _⟩ ↦ hv

theorem attachmentSet_disjoint_block {V : Type*} {G : SimpleGraph V} {B : Set V} {x : V} :
    Disjoint (attachmentSet G B x) B := by
  rw [Set.disjoint_left]
  rintro v ⟨hv, hdisj⟩ hvB
  have hv_mem : v ∈ Subtype.val ''
      ((G.induce (componentOfBlock G B \ {x})).connectedComponentMk ⟨v, hv⟩).supp :=
    ⟨⟨v, hv⟩, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
  exact hdisj.le_bot ⟨hv_mem, hvB⟩

theorem mem_attachmentSet_iff {V : Type*} {G : SimpleGraph V} {B : Set V} {x v : V} :
    v ∈ attachmentSet G B x ↔
      v ∈ componentOfBlock G B ∧ v ≠ x ∧
        ∀ b ∈ B, b ≠ x → ∀ p : G.Walk b v, x ∈ p.support := by
  classical
  constructor
  · rintro ⟨hv, hdisj⟩
    refine ⟨hv.1, hv.2, fun b hbB hbx p ↦ ?_⟩
    by_contra hxp
    have hsub : ∀ z ∈ p.support, z ∈ componentOfBlock G B \ {x} := by
      intro z hz
      exact ⟨⟨b, hbB, (p.takeUntil z hz).reachable⟩, fun hzx ↦ hxp (hzx ▸ hz)⟩
    have hreach : (G.induce (componentOfBlock G B \ {x})).Reachable
        ⟨b, hsub b p.start_mem_support⟩ ⟨v, hv⟩ :=
      ⟨p.induce (componentOfBlock G B \ {x}) hsub⟩
    have hb_comp : ⟨b, hsub b p.start_mem_support⟩ ∈
        ((G.induce (componentOfBlock G B \ {x})).connectedComponentMk ⟨v, hv⟩).supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound hreach
    exact hdisj.le_bot ⟨⟨_, hb_comp, rfl⟩, hbB⟩
  · rintro ⟨hvC, hvx, hwalk⟩
    have hv : v ∈ componentOfBlock G B \ {x} := ⟨hvC, hvx⟩
    refine ⟨hv, Set.disjoint_left.mpr ?_⟩
    rintro b ⟨w, hw, rfl⟩ hbB
    rw [ConnectedComponent.mem_supp_iff] at hw
    obtain ⟨q⟩ := ConnectedComponent.exact hw
    let p : G.Walk w.1 v := q.map (Embedding.induce (componentOfBlock G B \ {x})).toHom
    have hxp : x ∈ p.support := hwalk w.1 hbB w.2.2 p
    change x ∈ (q.map (Embedding.induce (componentOfBlock G B \ {x})).toHom).support at hxp
    rw [Walk.support_map] at hxp
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hxp
    exact z.2.2 hz

private lemma notMem_tail_of_takeUntil_dropUntil {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v w : V} {p : G.Walk u v} (hp : p.IsPath) (hw : w ∈ p.support) (huw : u ≠ w) :
    u ∉ (p.dropUntil w hw).support := by
  have hspec := p.take_spec hw
  have hdup := hp.support_nodup
  rw [← hspec, Walk.support_append] at hdup
  have hu_take : u ∈ (p.takeUntil w hw).support := Walk.start_mem_support _
  have hu_not_tail : u ∉ (p.dropUntil w hw).support.tail :=
    List.disjoint_of_nodup_append hdup hu_take
  intro hu_drop
  cases hr : p.dropUntil w hw with
  | nil =>
    rw [hr, Walk.support_nil, List.mem_singleton] at hu_drop
    exact huw hu_drop
  | cons _ q =>
    rw [hr, Walk.support_cons, List.mem_cons] at hu_drop
    rcases hu_drop with rfl | huq
    · exact huw rfl
    · apply hu_not_tail
      rw [hr, Walk.support_cons, List.tail_cons]
      exact huq

theorem attachmentSet_pairwise_disjoint {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) :
    B.Pairwise fun x₁ x₂ ↦ Disjoint (attachmentSet G B x₁) (attachmentSet G B x₂) := by
  classical
  intro x₁ hx₁ x₂ hx₂ hne
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_attachmentSet_iff] at hv₁ hv₂
  obtain ⟨q⟩ := reachable_of_mem_componentOfBlock hB hx₂ hv₁.1
  let p := q.bypass
  have hp_path : p.IsPath := q.bypass_isPath
  have hx₁p : x₁ ∈ p.support := hv₁.2.2 x₂ hx₂ hne.symm p
  have hx₂r : x₂ ∈ (p.dropUntil x₁ hx₁p).support :=
    hv₂.2.2 x₁ hx₁ hne (p.dropUntil x₁ hx₁p)
  exact notMem_tail_of_takeUntil_dropUntil hp_path hx₁p hne.symm hx₂r

theorem not_adj_of_mem_attachmentSet {V : Type*} {G : SimpleGraph V} {B : Set V} {x v w : V}
    (hv : v ∈ attachmentSet G B x) (hw : w ∉ attachmentSet G B x ∪ {x}) : ¬ G.Adj v w := by
  intro hadj
  rw [mem_attachmentSet_iff] at hv
  by_cases hwx : w = x
  · exact hw (Or.inr (Set.mem_singleton_iff.mpr hwx))
  · apply hw
    refine Or.inl ?_
    rw [mem_attachmentSet_iff]
    refine ⟨?_, hwx, fun b hbB hbx p ↦ ?_⟩
    · obtain ⟨b, hbB, hreach⟩ := hv.1
      exact ⟨b, hbB, hreach.trans hadj.reachable⟩
    · have hp_concat : x ∈ (p.concat hadj.symm).support :=
        hv.2.2 b hbB hbx (p.concat hadj.symm)
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hp_concat
      rcases hp_concat with hx_mem | rfl
      · exact hx_mem
      · exact (hv.2.1 rfl).elim

theorem attachmentSet_union_singleton_connected {V : Type*} {G : SimpleGraph V} {B : Set V}
    {x : V} (hB : G.IsBlock B) (hx : x ∈ B) :
    (G.induce (attachmentSet G B x ∪ {x})).Connected := by
  classical
  have hxU : x ∈ attachmentSet G B x ∪ {x} := Or.inr (Set.mem_singleton x)
  rw [connected_iff]
  refine ⟨?_, ⟨⟨x, hxU⟩⟩⟩
  suffices hreach : ∀ u : ↑(attachmentSet G B x ∪ {x}),
      (G.induce (attachmentSet G B x ∪ {x})).Reachable ⟨x, hxU⟩ u by
    intro u v
    exact (hreach u).symm.trans (hreach v)
  intro ⟨u, hu⟩
  rcases hu with huX | hux
  · have huC := huX
    rw [mem_attachmentSet_iff] at huC
    obtain ⟨q⟩ := reachable_of_mem_componentOfBlock hB hx huC.1
    let p := q.bypass
    have hp_path : p.IsPath := q.bypass_isPath
    have hsub : ∀ w ∈ p.support, w ∈ attachmentSet G B x ∪ {x} := by
      intro w hw
      by_cases hwx : w = x
      · exact Or.inr (Set.mem_singleton_iff.mpr hwx)
      · refine Or.inl ?_
        rw [mem_attachmentSet_iff]
        refine ⟨⟨x, hx, (p.takeUntil w hw).reachable⟩, hwx, fun b hbB hbx r ↦ ?_⟩
        have hx_app := huC.2.2 b hbB hbx (r.append (p.dropUntil w hw))
        rw [Walk.mem_support_append_iff] at hx_app
        rcases hx_app with hxr | hxp
        · exact hxr
        · exact (notMem_tail_of_takeUntil_dropUntil hp_path hw (Ne.symm hwx) hxp).elim
    exact ⟨p.induce (attachmentSet G B x ∪ {x}) hsub⟩
  · rw [Set.mem_singleton_iff] at hux
    subst hux
    exact Reachable.refl _

private theorem adj_mem_attachmentSet_of_notMem {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsBlock B) {u v : V} (huB : u ∈ B) (hvB : v ∉ B)
    (hadj : G.Adj u v) : v ∈ attachmentSet G B u ∧ u ∈ cutVerticesIn G B := by
  obtain ⟨C, hC, huvC⟩ := hadj.exists_isBlock_superset_pair
  have huC : u ∈ C := huvC (Set.mem_insert u {v})
  have hvC : v ∈ C := huvC (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hCB : C ≠ B := fun h ↦ hvB (h ▸ hvC)
  refine ⟨?_, huB, hB.isCutVertex_of_ne hC hCB.symm huB huC⟩
  rw [mem_attachmentSet_iff]
  refine ⟨⟨u, huB, hadj.reachable⟩, hadj.ne', fun b hbB hbu p ↦ ?_⟩
  exact hB.mem_support_of_ne hC hCB.symm huB huC hbB hvC p

theorem exists_adj_attachmentSet_of_mem_cutVerticesIn {V : Type*} [Finite V]
    {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B) {x : V}
    (hx : x ∈ cutVerticesIn G B) : ∃ y ∈ attachmentSet G B x, G.Adj x y := by
  obtain ⟨B', C', hB', hC', hBC', hxB', hxC'⟩ := hx.2.exists_isBlock_ne
  obtain ⟨C, hC, hCB, hxC⟩ : ∃ C, G.IsBlock C ∧ C ≠ B ∧ x ∈ C := by
    by_cases h : B' = B
    · exact ⟨C', hC', h ▸ hBC'.symm, hxC'⟩
    · exact ⟨B', hB', h, hxB'⟩
  obtain ⟨y, hyC, hadj⟩ := hC.exists_adj_of_ne hB hCB hxC hx.1
  have hyB : y ∉ B := fun hyB ↦
    hadj.ne (hB.inter_subsingleton hC hCB.symm ⟨hx.1, hxC⟩ ⟨hyB, hyC⟩)
  exact ⟨y, (adj_mem_attachmentSet_of_notMem hB hx.1 hyB hadj).1, hadj⟩

theorem attachmentSet_nonempty {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) {x : V} (hx : x ∈ cutVerticesIn G B) :
    (attachmentSet G B x).Nonempty := by
  obtain ⟨y, hy, _⟩ := exists_adj_attachmentSet_of_mem_cutVerticesIn hB hx
  exact ⟨y, hy⟩

/-! ### Edge-type normalization for $k$-subdivisions and `InClassH` -/

theorem IsSub.exists_edgeType_self {V β : Type*} {G : SimpleGraph V} {B : Set V} {k : ℕ}
    {H : Graph V β} (h : IsSub G B k H) :
    ∃ H' : Graph V V, IsSub G B k H' ∧ V(H') = V(H) ∧
      (H'.Connected ↔ H.Connected) ∧ (H'.IsForest ↔ H.IsForest) := by
  classical
  rcases (isSub_def G B k H).mp h with
    ⟨hk3, hVB, pieces, ep, att, hsub, hcard, hpath, hdisj, hunion, hlink, hadj, hnoV, hnoP⟩
  let f : E(H) → V := fun e ↦ (att e).1
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ heq
    by_contra hne
    have h1 : f e₁ ∈ pieces e₁ := (hpath e₁).choose_spec.choose
    have h2 : f e₂ ∈ pieces e₂ := (hpath e₂).choose_spec.choose
    exact (hdisj hne).le_bot ⟨h1, heq ▸ h2⟩
  let H' : Graph V V :=
    { vertexSet := V(H)
      edgeSet := Set.range f
      IsLink := fun e' x y ↦ ∃ e : E(H), f e = e' ∧ H.IsLink e.1 x y
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨e, he, hl⟩ ↦ ⟨e, he, hl.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨e₁, h₁, hl₁⟩ ⟨e₂, h₂, hl₂⟩ ↦ by
        obtain rfl : e₁ = e₂ := hf_inj (h₁.trans h₂.symm)
        exact H.eq_or_eq_of_isLink_of_isLink hl₁ hl₂
      edge_mem_iff_exists_isLink := fun _ ↦
        ⟨fun ⟨e, he⟩ ↦ he ▸ ⟨(ep e).1, (ep e).2, e, rfl, hlink e⟩,
          fun ⟨_, _, e, he, _⟩ ↦ ⟨e, he⟩⟩
      left_mem_of_isLink := fun _ _ _ ⟨_, _, hl⟩ ↦ hl.left_mem }
  let eEquiv : E(H) ≃ E(H') :=
    { toFun := fun e ↦ ⟨f e, e, rfl⟩
      invFun := fun e' ↦ e'.2.choose
      left_inv := fun e ↦ hf_inj (⟨e, rfl⟩ : ∃ a : E(H), f a = f e).choose_spec
      right_inv := fun e' ↦ Subtype.ext e'.2.choose_spec }
  let iso : H.Iso H' :=
    { vertexEquiv := Equiv.refl V(H)
      edgeEquiv := eEquiv
      map_isLink_iff := fun e _ _ ↦ by
        constructor
        · rintro ⟨e₁, he₁, hl⟩
          obtain rfl : e₁ = e := hf_inj he₁
          exact hl
        · intro hl
          exact ⟨e, rfl, hl⟩ }
  refine ⟨H', (isSub_def G B k H').mpr ?_, rfl, iso.connected_iff, iso.isForest_iff⟩
  refine ⟨hk3, hVB, fun e' ↦ pieces (eEquiv.symm e'), fun e' ↦ ep (eEquiv.symm e'),
    fun e' ↦ att (eEquiv.symm e'), fun e' ↦ hsub _, fun e' ↦ hcard _, fun e' ↦ hpath _,
    ?_, ?_, ?_, fun e' ↦ hadj _, hnoV, ?_⟩
  · intro e₁' e₂' hne'
    exact hdisj (fun h ↦ hne' (eEquiv.symm.injective h))
  · rw [← hunion]
    ext v
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨e', hv⟩ ↦ ⟨eEquiv.symm e', hv⟩, fun ⟨e, hv⟩ ↦ ⟨eEquiv e, by simpa using hv⟩⟩
  · intro e'
    have heq : f (eEquiv.symm e') = e'.1 :=
      congrArg Subtype.val (eEquiv.apply_symm_apply e')
    exact ⟨eEquiv.symm e', heq, hlink (eEquiv.symm e')⟩
  · intro e₁' e₂' hne' z₁ hz₁ z₂ hz₂
    exact hnoP _ _ (fun h ↦ hne' (eEquiv.symm.injective h)) z₁ hz₁ z₂ hz₂

/-- The structural class $\mathcal{H}_k$: every nontrivial block $B$ of $G$ either (i) is an
endblock of order $k$, (ii) has order $t < k$ with at most $k - t + 1$ cut-vertices (and when
$m \ge 2$, some $m - 1$ attachment sets have union of size $< k - t + 1$), or (iii) is a
$k$-subdivision of a multigraph $H$ containing all cut-vertices of $G$ in $B$. -/
def InClassH {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ B : Set V, IsNontrivialBlock G B →
    (IsEndblock G B ∧ B.ncard = k) ∨
    (B.ncard < k ∧ (cutVerticesIn G B).ncard ≤ k - B.ncard + 1 ∧
      (2 ≤ (cutVerticesIn G B).ncard →
        ∃ j ∈ cutVerticesIn G B,
          (⋃ x ∈ cutVerticesIn G B \ {j}, attachmentSet G B x).ncard < k - B.ncard + 1)) ∨
    (∃ H : Graph V V, IsSub G B k H ∧ ∀ x ∈ cutVerticesIn G B, x ∈ V(H))

theorem inClassH_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    InClassH G k ↔
      ∀ B : Set V, IsNontrivialBlock G B →
        (IsEndblock G B ∧ B.ncard = k) ∨
        (B.ncard < k ∧ (cutVerticesIn G B).ncard ≤ k - B.ncard + 1 ∧
          (2 ≤ (cutVerticesIn G B).ncard →
            ∃ j ∈ cutVerticesIn G B,
              (⋃ x ∈ cutVerticesIn G B \ {j}, attachmentSet G B x).ncard < k - B.ncard + 1)) ∨
        (∃ H : Graph V V, IsSub G B k H ∧ ∀ x ∈ cutVerticesIn G B, x ∈ V(H)) :=
  Iff.rfl

private theorem iso_isCutVertex_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.IsCutVertex (e v) ↔ G.IsCutVertex v := by
  simp only [isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨u', w', hu', hw', ⟨p⟩, hall⟩
    refine ⟨e.symm u', e.symm w', fun h ↦ hu' (by simpa using congrArg e h),
      fun h ↦ hw' (by simpa using congrArg e h), ⟨p.map e.symm.toHom⟩, fun q ↦ ?_⟩
    have hq := hall ((q.map e.toHom).copy (by simp) (by simp))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hq
    obtain ⟨z, hz, hze⟩ := hq
    exact e.injective hze ▸ hz
  · rintro ⟨u, w, hu, hw, ⟨p⟩, hall⟩
    refine ⟨e u, e w, fun h ↦ hu (e.injective h), fun h ↦ hw (e.injective h),
      ⟨p.map e.toHom⟩, fun q ↦ ?_⟩
    have hq := hall ((q.map e.symm.toHom).copy (by simp) (by simp))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hq
    obtain ⟨z, hz, hze⟩ := hq
    simpa [← hze] using hz

private def induceImageIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : G.induce S ≃g H.induce (e '' S) where
  toFun v := ⟨e v.1, v.1, v.2, rfl⟩
  invFun w := ⟨e.symm w.1, by
    obtain ⟨v, hv, hvw⟩ := w.2
    exact (e.symm_apply_eq.mpr hvw.symm) ▸ hv⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' := e.map_rel_iff

private theorem iso_isBlock_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) : H.IsBlock (e '' B) ↔ G.IsBlock B := by
  rw [isBlock_iff, isBlock_iff]
  let eB := induceImageIso e B
  have hconn : (H.induce (e '' B)).Connected ↔ (G.induce B).Connected := eB.connected_iff.symm
  have hcut : (∀ w, ¬ (H.induce (e '' B)).IsCutVertex w) ↔
      (∀ v, ¬ (G.induce B).IsCutVertex v) := by
    constructor
    · intro h v hv
      exact h (eB v) ((iso_isCutVertex_iff eB v).mpr hv)
    · intro h w hw
      have hw' : (H.induce (e '' B)).IsCutVertex (eB (eB.symm w)) := by simpa using hw
      exact h (eB.symm w) ((iso_isCutVertex_iff eB (eB.symm w)).mp hw')
  constructor
  · rintro ⟨hc, hnc, hmax⟩
    refine ⟨hconn.mp hc, hcut.mp hnc, fun {C} hCc hCnc hBC ↦ ?_⟩
    let eC := induceImageIso e C
    have hCe : (H.induce (e '' C)).Connected := eC.connected_iff.mp hCc
    have hCne : ∀ w, ¬ (H.induce (e '' C)).IsCutVertex w := fun w hw ↦ by
      have hw' : (H.induce (e '' C)).IsCutVertex (eC (eC.symm w)) := by simpa using hw
      exact hCnc (eC.symm w) ((iso_isCutVertex_iff eC (eC.symm w)).mp hw')
    exact e.injective.image_injective (hmax hCe hCne (Set.image_mono hBC))
  · rintro ⟨hc, hnc, hmax⟩
    refine ⟨hconn.mpr hc, hcut.mpr hnc, fun {C'} hCc hCnc hBC ↦ ?_⟩
    let eC := induceImageIso e.symm C'
    have hCe : (G.induce (e.symm '' C')).Connected := eC.connected_iff.mp hCc
    have hCne : ∀ v, ¬ (G.induce (e.symm '' C')).IsCutVertex v := fun v hv ↦ by
      have hv' : (G.induce (e.symm '' C')).IsCutVertex (eC (eC.symm v)) := by simpa using hv
      exact hCnc (eC.symm v) ((iso_isCutVertex_iff eC (eC.symm v)).mp hv')
    have hBsub : B ⊆ e.symm '' C' := fun v hvB ↦ ⟨e v, hBC ⟨v, hvB, rfl⟩, e.symm_apply_apply v⟩
    have heq := hmax hCe hCne hBsub
    calc
      e '' B = e '' (e.symm '' C') := congrArg (Set.image e) heq
      _ = C' := by ext w; simp

private theorem iso_cutVerticesIn_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) : cutVerticesIn H (e '' B) = e '' cutVerticesIn G B := by
  ext w
  simp only [mem_cutVerticesIn, Set.mem_image]
  constructor
  · rintro ⟨⟨v, hvB, rfl⟩, hcut⟩
    exact ⟨v, ⟨hvB, (iso_isCutVertex_iff e v).mp hcut⟩, rfl⟩
  · rintro ⟨v, ⟨hvB, hcut⟩, rfl⟩
    exact ⟨⟨v, hvB, rfl⟩, (iso_isCutVertex_iff e v).mpr hcut⟩

private theorem iso_componentOfBlock_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) : componentOfBlock H (e '' B) = e '' componentOfBlock G B := by
  ext w
  simp only [mem_componentOfBlock_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hbB, rfl⟩, ⟨p⟩⟩
    refine ⟨e.symm w, ⟨b, hbB, ⟨(p.map e.symm.toHom).copy (by simp) rfl⟩⟩, by simp⟩
  · rintro ⟨v, ⟨b, hbB, ⟨p⟩⟩, rfl⟩
    exact ⟨e b, ⟨b, hbB, rfl⟩, ⟨p.map e.toHom⟩⟩

private theorem iso_attachmentSet_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (B : Set V) (x : V) :
    attachmentSet H (e '' B) (e x) = e '' attachmentSet G B x := by
  ext w
  simp only [Set.mem_image, mem_attachmentSet_iff, iso_componentOfBlock_image]
  constructor
  · rintro ⟨⟨v, hvC, rfl⟩, hvx, hwalk⟩
    refine ⟨v, ⟨hvC, fun h ↦ hvx (congrArg e h), fun b hbB hbx p ↦ ?_⟩, rfl⟩
    have hp := hwalk (e b) ⟨b, hbB, rfl⟩ (fun h ↦ hbx (e.injective h)) (p.map e.toHom)
    rw [Walk.support_map, List.mem_map] at hp
    obtain ⟨z, hz, hze⟩ := hp
    exact e.injective hze ▸ hz
  · rintro ⟨v, ⟨hvC, hvx, hwalk⟩, rfl⟩
    refine ⟨⟨v, hvC, rfl⟩, fun h ↦ hvx (e.injective h), ?_⟩
    rintro _ ⟨b, hbB, rfl⟩ hbx p
    have hp := hwalk b hbB (fun h ↦ hbx (congrArg e h))
      ((p.map e.symm.toHom).copy (by simp) (by simp))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hp
    obtain ⟨z, hz, hze⟩ := hp
    simpa [← hze] using hz

private theorem iso_inClassH_of {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (hG : InClassH G k) : InClassH H k := by
  intro B' ⟨hB', hcard'⟩
  let B : Set V := e.symm '' B'
  have hB_img : e '' B = B' := by ext w; simp [B]
  have hB : G.IsBlock B := (iso_isBlock_image_iff e B).mp (hB_img ▸ hB')
  have hcard : B.ncard = B'.ncard := Set.ncard_image_of_injective B' e.symm.injective
  have hNT : IsNontrivialBlock G B := ⟨hB, hcard ▸ hcard'⟩
  have hcut_eq : cutVerticesIn H B' = e '' cutVerticesIn G B :=
    hB_img ▸ iso_cutVerticesIn_image e B
  have hcut_card : (cutVerticesIn H B').ncard = (cutVerticesIn G B).ncard := by
    rw [hcut_eq, Set.ncard_image_of_injective _ e.injective]
  rcases hG B hNT with ⟨hEnd, hBk⟩ | ⟨hBk, hm, hsmall⟩ | ⟨K, hsub, hKcut⟩
  · left
    exact ⟨⟨hB', hcut_card ▸ hEnd.2⟩, hcard ▸ hBk⟩
  · right; left
    refine ⟨hcard ▸ hBk, hcut_card ▸ hcard ▸ hm, fun hm2 ↦ ?_⟩
    rw [hcut_card] at hm2
    obtain ⟨j, hj, hlt⟩ := hsmall hm2
    refine ⟨e j, hcut_eq ▸ ⟨j, hj, rfl⟩, ?_⟩
    have hunion : (⋃ x' ∈ cutVerticesIn H B' \ {e j}, attachmentSet H B' x') =
        e '' (⋃ x ∈ cutVerticesIn G B \ {j}, attachmentSet G B x) := by
      rw [hcut_eq]
      ext w
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image, exists_prop]
      constructor
      · rintro ⟨x', ⟨⟨x, hx, rfl⟩, hxj⟩, hw⟩
        have hxj' : x ≠ j := fun h ↦ hxj (congrArg e h)
        rw [← hB_img, iso_attachmentSet_image e B x] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact ⟨v, ⟨x, ⟨hx, hxj'⟩, hv⟩, rfl⟩
      · rintro ⟨v, ⟨x, ⟨hx, hxj⟩, hv⟩, rfl⟩
        refine ⟨e x, ⟨⟨x, hx, rfl⟩, fun h ↦ hxj (e.injective h)⟩, ?_⟩
        rw [← hB_img, iso_attachmentSet_image e B x]
        exact ⟨v, hv, rfl⟩
    rw [hunion, Set.ncard_image_of_injective _ e.injective, ← hcard]
    exact hlt
  · right; right
    rcases (isSub_def G B k K).mp hsub with
      ⟨hk3, hVK, pieces, ep, att, hpsub, hpcard, hppath, hpdisj, hpunion, hplink, hpadj,
        hpnoV, hpnoP⟩
    let K' : Graph W W :=
      { vertexSet := e '' V(K)
        edgeSet := e '' E(K)
        IsLink := fun e' u' v' ↦ K.IsLink (e.symm e') (e.symm u') (e.symm v')
        isLink_symm := fun _ _ ↦ ⟨fun _ _ hl ↦ hl.symm⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ hl₁ hl₂ ↦ by
          rcases K.eq_or_eq_of_isLink_of_isLink hl₁ hl₂ with h | h
          · exact Or.inl (e.symm.injective h)
          · exact Or.inr (e.symm.injective h)
        edge_mem_iff_exists_isLink := fun e' ↦ by
          constructor
          · rintro ⟨e₀, he₀, rfl⟩
            obtain ⟨u₀, v₀, hl⟩ := K.exists_isLink_of_mem_edgeSet he₀
            exact ⟨e u₀, e v₀, by simpa using hl⟩
          · rintro ⟨u', v', hl⟩
            exact ⟨e.symm e', hl.edge_mem, by simp⟩
        left_mem_of_isLink := fun _ u' _ hl ↦ ⟨e.symm u', hl.left_mem, by simp⟩ }
    let eEdge : E(K') ≃ E(K) :=
      { toFun := fun f ↦ ⟨e.symm f.1, by
          obtain ⟨e₀, he₀, hf⟩ := f.2
          simpa [← hf] using he₀⟩
        invFun := fun f ↦ ⟨e f.1, f.1, f.2, rfl⟩
        left_inv := fun f ↦ Subtype.ext (e.apply_symm_apply f.1)
        right_inv := fun f ↦ Subtype.ext (e.symm_apply_apply f.1) }
    refine ⟨K', (isSub_def H B' k K').mpr ?_, ?_⟩
    · refine ⟨hk3, hB_img ▸ Set.image_mono hVK, fun f ↦ e '' pieces (eEdge f),
        fun f ↦ (e (ep (eEdge f)).1, e (ep (eEdge f)).2),
        fun f ↦ (e (att (eEdge f)).1, e (att (eEdge f)).2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f
        rw [← hB_img]
        have heq : (e '' B) \ (e '' V(K)) = e '' (B \ V(K)) :=
          (Set.image_sdiff e.injective B V(K)).symm
        rw [heq]
        exact Set.image_mono (hpsub (eEdge f))
      · intro f
        obtain ⟨hfin, hc⟩ := hpcard (eEdge f)
        exact ⟨hfin.image e, by rw [Set.ncard_image_of_injective _ e.injective, hc]⟩
      · intro f
        obtain ⟨φ, h1, h2, h0, hk2⟩ := hppath (eEdge f)
        let eP : H.induce (e '' pieces (eEdge f)) ≃g G.induce (pieces (eEdge f)) :=
          (induceImageIso e (pieces (eEdge f))).symm
        refine ⟨eP.trans φ, ⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩, ?_, ?_⟩
        · have heq : eP ⟨e (att (eEdge f)).1, ⟨_, h1, rfl⟩⟩ = ⟨(att (eEdge f)).1, h1⟩ := by
            ext; exact e.symm_apply_apply _
          simpa [heq] using h0
        · have heq : eP ⟨e (att (eEdge f)).2, ⟨_, h2, rfl⟩⟩ = ⟨(att (eEdge f)).2, h2⟩ := by
            ext; exact e.symm_apply_apply _
          simpa [heq] using hk2
      · intro f₁ f₂ hne
        exact Set.disjoint_image_of_injective e.injective
          (hpdisj (fun h ↦ hne (eEdge.injective h)))
      · rw [← hB_img, ← Set.image_sdiff e.injective, ← hpunion]
        ext w
        simp only [Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨f, v, hv, rfl⟩
          exact ⟨v, ⟨eEdge f, hv⟩, rfl⟩
        · rintro ⟨v, ⟨f, hv⟩, rfl⟩
          exact ⟨eEdge.symm f, v, by rw [eEdge.apply_symm_apply]; exact hv, rfl⟩
      · intro f
        change K.IsLink (e.symm f.1) (e.symm (e (ep (eEdge f)).1)) (e.symm (e (ep (eEdge f)).2))
        simpa [eEdge] using hplink (eEdge f)
      · intro f w hw z hz
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        obtain ⟨z₀, hz₀, rfl⟩ := hz
        simp only [e.map_adj_iff, e.injective.eq_iff]
        exact hpadj (eEdge f) w₀ hw₀ z₀ hz₀
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        simpa [e.map_adj_iff] using hpnoV u hu v hv
      · rintro f₁ f₂ hne _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
        simpa [e.map_adj_iff] using hpnoP _ _ (fun h ↦ hne (eEdge.injective h)) z₁ hz₁ z₂ hz₂
    · rw [hcut_eq]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hKcut x hx, rfl⟩

theorem Iso.inClassH_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) : InClassH G k ↔ InClassH H k :=
  ⟨iso_inClassH_of e, iso_inClassH_of e.symm⟩

/-! ### Section 3 equivalences -/

private lemma ncard_biUnion_attachmentSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsBlock B) (s : Set V) (hsB : s ⊆ B) :
    (⋃ x ∈ s, attachmentSet G B x).ncard =
      ∑ x ∈ (Set.toFinite s).toFinset, (attachmentSet G B x).ncard := by
  classical
  have hfin : s.Finite := Set.toFinite s
  have hdisj : s.PairwiseDisjoint (attachmentSet G B) :=
    (attachmentSet_pairwise_disjoint hB).mono hsB
  rw [hfin.ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj,
    finsum_mem_eq_finite_toFinset_sum _ hfin]

theorem small_condition_iff {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) (k : ℕ) :
    (∃ j ∈ cutVerticesIn G B,
      (⋃ x ∈ cutVerticesIn G B \ {j}, attachmentSet G B x).ncard < k - B.ncard + 1) ↔
    ∃ j ∈ cutVerticesIn G B,
      (∑ x ∈ (Set.toFinite (cutVerticesIn G B \ {j})).toFinset,
        (attachmentSet G B x).ncard) ≤ k - B.ncard := by
  constructor
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_⟩
    rw [ncard_biUnion_attachmentSet hB _ (Set.sdiff_subset.trans (cutVerticesIn_subset G B))] at h
    omega
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_⟩
    rw [ncard_biUnion_attachmentSet hB _ (Set.sdiff_subset.trans (cutVerticesIn_subset G B))]
    omega

theorem small_region_iff {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) (k : ℕ) :
    ((IsEndblock G B ∧ B.ncard = k) ∨
      (B.ncard < k ∧ (cutVerticesIn G B).ncard ≤ k - B.ncard + 1 ∧
        (2 ≤ (cutVerticesIn G B).ncard →
          ∃ j ∈ cutVerticesIn G B,
            (⋃ x ∈ cutVerticesIn G B \ {j}, attachmentSet G B x).ncard < k - B.ncard + 1))) ↔
    ∃ r ∈ B,
      (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x).ncard ≤ k ∧
      (G.induce (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x)).Connected ∧
      ∀ u ∈ (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x) \ {r},
        ∀ v ∉ (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x), ¬ G.Adj u v := by
  classical
  have hU_card : ∀ r : V,
      (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x).ncard =
        B.ncard + (⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x).ncard := by
    intro r
    refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
    rw [Set.disjoint_iUnion_right]
    intro x
    rw [Set.disjoint_iUnion_right]
    intro _
    exact attachmentSet_disjoint_block.symm
  have hU_conn : ∀ r : V,
      (G.induce (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x)).Connected := by
    intro r
    let U := B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x
    obtain ⟨b₀, hb₀⟩ := hB.nonempty
    have hb₀U : b₀ ∈ U := Or.inl hb₀
    rw [connected_iff]
    refine ⟨?_, ⟨⟨b₀, hb₀U⟩⟩⟩
    suffices hreach : ∀ u : U, (G.induce U).Reachable ⟨b₀, hb₀U⟩ u by
      intro u v
      exact (hreach u).symm.trans (hreach v)
    intro ⟨u, hu⟩
    rcases hu with huB | huS
    · obtain ⟨p⟩ := hB.connected.preconnected ⟨b₀, hb₀⟩ ⟨u, huB⟩
      exact ⟨p.map (G.induceHomOfLE Set.subset_union_left).toHom⟩
    · simp only [Set.mem_iUnion, exists_prop] at huS
      obtain ⟨x, hx, huX⟩ := huS
      have hxB : x ∈ B := hx.1.1
      obtain ⟨p₁⟩ := hB.connected.preconnected ⟨b₀, hb₀⟩ ⟨x, hxB⟩
      have h1 : (G.induce U).Reachable ⟨b₀, hb₀U⟩ ⟨x, Or.inl hxB⟩ :=
        ⟨p₁.map (G.induceHomOfLE Set.subset_union_left).toHom⟩
      obtain ⟨p₂⟩ := (attachmentSet_union_singleton_connected hB hxB).preconnected
        ⟨x, Or.inr rfl⟩ ⟨u, Or.inl huX⟩
      have hsub : attachmentSet G B x ∪ {x} ⊆ U := by
        rintro w (hwX | hwx)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, hx, hwX⟩)
        · rw [Set.mem_singleton_iff] at hwx
          exact Or.inl (hwx ▸ hxB)
      have h2 : (G.induce U).Reachable ⟨x, Or.inl hxB⟩
          ⟨u, Or.inr (Set.mem_iUnion₂.mpr ⟨x, hx, huX⟩)⟩ :=
        ⟨(p₂.map (G.induceHomOfLE hsub).toHom).copy rfl rfl⟩
      exact h1.trans h2
  have hU_bdry : ∀ r : V,
      ∀ u ∈ (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x) \ {r},
        ∀ v ∉ (B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x), ¬ G.Adj u v := by
    intro r u ⟨huU, hur⟩ v hvU hadj
    rcases huU with huB | huS
    · have hvB : v ∉ B := fun hvB ↦ hvU (Or.inl hvB)
      obtain ⟨hvX, hu_cut⟩ := adj_mem_attachmentSet_of_notMem hB huB hvB hadj
      exact hvU (Or.inr (Set.mem_iUnion₂.mpr ⟨u, ⟨hu_cut, hur⟩, hvX⟩))
    · simp only [Set.mem_iUnion, exists_prop] at huS
      obtain ⟨x, hx, huX⟩ := huS
      apply not_adj_of_mem_attachmentSet huX _ hadj
      rintro (hvX | hvx)
      · exact hvU (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hx, hvX⟩))
      · rw [Set.mem_singleton_iff] at hvx
        exact hvU (Or.inl (hvx ▸ hx.1.1))
  constructor
  · rintro (⟨hEnd, hBk⟩ | ⟨hBk, _, hsmall⟩)
    · have hcut_le := hEnd.2
      obtain ⟨r, hrB, hr_eq⟩ : ∃ r ∈ B, cutVerticesIn G B \ {r} = ∅ := by
        by_cases hne : (cutVerticesIn G B).Nonempty
        · obtain ⟨r, hr⟩ := hne
          refine ⟨r, hr.1, ?_⟩
          have hcard1 : (cutVerticesIn G B).ncard = 1 :=
            le_antisymm hcut_le ((Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hr⟩)
          obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard1
          rw [ha] at hr ⊢
          rw [Set.mem_singleton_iff] at hr
          subst hr
          simp
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          obtain ⟨r, hrB⟩ := hB.nonempty
          exact ⟨r, hrB, by simp [hne]⟩
      refine ⟨r, hrB, ?_, hU_conn r, hU_bdry r⟩
      rw [hU_card, hr_eq]
      simp [hBk]
    · by_cases hm2 : 2 ≤ (cutVerticesIn G B).ncard
      · obtain ⟨r, hr, hlt⟩ := hsmall hm2
        refine ⟨r, hr.1, ?_, hU_conn r, hU_bdry r⟩
        rw [hU_card]
        omega
      · have hm1 : (cutVerticesIn G B).ncard ≤ 1 := by omega
        obtain ⟨r, hrB, hr_eq⟩ : ∃ r ∈ B, cutVerticesIn G B \ {r} = ∅ := by
          by_cases hne : (cutVerticesIn G B).Nonempty
          · obtain ⟨r, hr⟩ := hne
            refine ⟨r, hr.1, ?_⟩
            have hcard1 : (cutVerticesIn G B).ncard = 1 :=
              le_antisymm hm1 ((Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hr⟩)
            obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard1
            rw [ha] at hr ⊢
            rw [Set.mem_singleton_iff] at hr
            subst hr
            simp
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            obtain ⟨r, hrB⟩ := hB.nonempty
            exact ⟨r, hrB, by simp [hne]⟩
        refine ⟨r, hrB, ?_, hU_conn r, hU_bdry r⟩
        rw [hU_card, hr_eq]
        simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.ncard_empty, add_zero]
        omega
  · rintro ⟨r, _, hcard, _, _⟩
    rw [hU_card] at hcard
    have hsum_le : (∑ x ∈ (Set.toFinite (cutVerticesIn G B \ {r})).toFinset,
          (attachmentSet G B x).ncard) =
        (⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x).ncard :=
      (ncard_biUnion_attachmentSet hB _ (Set.sdiff_subset.trans (cutVerticesIn_subset G B))).symm
    have hcut_le_sum : (cutVerticesIn G B \ {r}).ncard ≤
        (⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x).ncard := by
      rw [← hsum_le, Set.ncard_eq_toFinset_card _ (Set.toFinite _), Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [Set.Finite.mem_toFinset] at hx
      exact (Set.ncard_pos (Set.toFinite _)).mpr (attachmentSet_nonempty hB hx.1)
    by_cases hBk : B.ncard = k
    · left
      refine ⟨⟨hB, ?_⟩, hBk⟩
      have hzero : (cutVerticesIn G B \ {r}).ncard = 0 := by omega
      rw [Set.ncard_eq_zero (Set.toFinite _)] at hzero
      have hsub : cutVerticesIn G B ⊆ {r} := Set.sdiff_eq_empty.mp hzero
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · right
      have hlt : B.ncard < k := by omega
      have hle_cut : (cutVerticesIn G B).ncard ≤ (cutVerticesIn G B \ {r}).ncard + 1 := by
        by_cases hr_cut : r ∈ cutVerticesIn G B
        · have := Set.ncard_sdiff_singleton_add_one hr_cut (Set.toFinite _)
          omega
        · rw [Set.sdiff_singleton_eq_self hr_cut]
          omega
      refine ⟨hlt, by omega, fun hm2 ↦ ?_⟩
      by_cases hr_cut : r ∈ cutVerticesIn G B
      · exact ⟨r, hr_cut, by omega⟩
      · have hne : (cutVerticesIn G B).Nonempty :=
          (Set.ncard_pos (Set.toFinite _)).mp (by omega)
        obtain ⟨j, hj⟩ := hne
        have hsub : (⋃ x ∈ cutVerticesIn G B \ {j}, attachmentSet G B x) ⊆
            ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x := by
          intro v hv
          simp only [Set.mem_iUnion, exists_prop] at hv ⊢
          obtain ⟨x, hx, hvx⟩ := hv
          exact ⟨x, ⟨hx.1, fun hxr ↦ hr_cut (hxr ▸ hx.1)⟩, hvx⟩
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        exact ⟨j, hj, by omega⟩

private theorem isCutVertex_induce_supp_iff {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) (x : C.supp) :
    (G.induce C.supp).IsCutVertex x ↔ G.IsCutVertex x.1 := by
  classical
  simp only [isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨u, w, hux, hwx, ⟨p⟩, hall⟩
    refine ⟨u.1, w.1, fun h ↦ hux (Subtype.ext h), fun h ↦ hwx (Subtype.ext h),
      ⟨p.map (Embedding.induce C.supp).toHom⟩, fun q ↦ ?_⟩
    have hsub : ∀ z ∈ q.support, z ∈ C.supp := by
      intro z hz
      rw [ConnectedComponent.mem_supp_iff]
      have hreach : G.Reachable u.1 z := (q.takeUntil z hz).reachable
      have huC : G.connectedComponentMk u.1 = C := (C.mem_supp_iff u.1).mp u.2
      exact (ConnectedComponent.sound hreach).symm.trans huC
    have hq := hall (q.induce C.supp hsub)
    rw [Walk.support_induce, List.mem_attachWith] at hq
    exact hq
  · rintro ⟨u, w, hux, hwx, ⟨p⟩, hall⟩
    have hxC : G.connectedComponentMk x.1 = C := (C.mem_supp_iff x.1).mp x.2
    have hx_mem : x.1 ∈ p.support := hall p
    have huC : u ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound (p.takeUntil x.1 hx_mem).reachable).trans hxC
    have hwC : w ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound (p.dropUntil x.1 hx_mem).reachable.symm).trans hxC
    have hsub : ∀ z ∈ p.support, z ∈ C.supp := fun z hz ↦ by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound (p.takeUntil z hz).reachable).symm.trans
        ((C.mem_supp_iff u).mp huC)
    refine ⟨⟨u, huC⟩, ⟨w, hwC⟩, fun h ↦ hux (congrArg Subtype.val h),
      fun h ↦ hwx (congrArg Subtype.val h), ⟨p.induce C.supp hsub⟩, fun q ↦ ?_⟩
    have hq := hall (q.map (Embedding.induce C.supp).toHom)
    change x.1 ∈ (q.map (Embedding.induce C.supp).toHom).support at hq
    rw [Walk.support_map, List.mem_map] at hq
    obtain ⟨z, hz, hze⟩ := hq
    exact Subtype.ext hze ▸ hz

private theorem isBlock_induce_supp_iff {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) (B₀ : Set C.supp) :
    (G.induce C.supp).IsBlock B₀ ↔ G.IsBlock (Subtype.val '' B₀) := by
  let B : Set V := Subtype.val '' B₀
  let e : (G.induce C.supp).induce B₀ ≃g G.induce B :=
    { toFun := fun v ↦ ⟨v.1.1, ⟨v.1, v.2, rfl⟩⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩, by
        have h : v.2.choose = ⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩ :=
          Subtype.ext v.2.choose_spec.2
        exact h ▸ v.2.choose_spec.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [isBlock_iff, isBlock_iff]
  have hconn : ((G.induce C.supp).induce B₀).Connected ↔ (G.induce B).Connected :=
    e.connected_iff
  have hcut : (∀ v, ¬ ((G.induce C.supp).induce B₀).IsCutVertex v) ↔
      (∀ v, ¬ (G.induce B).IsCutVertex v) := by
    constructor
    · intro h v hv
      have hv' : (G.induce B).IsCutVertex (e (e.symm v)) := by rwa [e.apply_symm_apply]
      exact h (e.symm v) ((iso_isCutVertex_iff e (e.symm v)).mp hv')
    · intro h v hv
      exact h (e v) ((iso_isCutVertex_iff e v).mpr hv)
  constructor
  · rintro ⟨hc, hnc, hmax⟩
    refine ⟨hconn.mp hc, hcut.mp hnc, fun {D} hDc hDnc hBD ↦ ?_⟩
    obtain ⟨b⟩ := (hconn.mp hc).nonempty
    have hDC : D ⊆ C.supp := by
      intro d hdD
      obtain ⟨p⟩ := hDc.preconnected ⟨b.1, hBD b.2⟩ ⟨d, hdD⟩
      have hreach : G.Reachable b.1 d := ⟨p.map (Embedding.induce D).toHom⟩
      obtain ⟨b₀, _, hb₀⟩ := b.2
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound hreach).symm.trans (hb₀ ▸ (C.mem_supp_iff b₀.1).mp b₀.2)
    let D₀ : Set C.supp := {v : C.supp | v.1 ∈ D}
    have hD_img : Subtype.val '' D₀ = D := by
      ext d
      simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
        exists_eq_right, D₀]
      exact ⟨fun ⟨_, hd⟩ ↦ hd, fun hd ↦ ⟨hDC hd, hd⟩⟩
    let eD : (G.induce C.supp).induce D₀ ≃g G.induce D :=
      { toFun := fun v ↦ ⟨v.1.1, v.2⟩
        invFun := fun v ↦ ⟨⟨v.1, hDC v.2⟩, v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hBD₀ : B₀ ⊆ D₀ := fun v hvB₀ ↦ hBD ⟨v, hvB₀, rfl⟩
    have hD₀nc : ∀ v, ¬ ((G.induce C.supp).induce D₀).IsCutVertex v := fun v hv ↦
      hDnc (eD v) ((iso_isCutVertex_iff eD v).mpr hv)
    have heq := hmax (eD.connected_iff.mpr hDc) hD₀nc hBD₀
    rw [← hD_img]
    exact congrArg (Set.image Subtype.val) heq
  · rintro ⟨hc, hnc, hmax⟩
    refine ⟨hconn.mpr hc, hcut.mpr hnc, fun {D₀} hDc hDnc hBD₀ ↦ ?_⟩
    let eD : (G.induce C.supp).induce D₀ ≃g G.induce (Subtype.val '' D₀) :=
      { toFun := fun v ↦ ⟨v.1.1, ⟨v.1, v.2, rfl⟩⟩
        invFun := fun v ↦ ⟨⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩, by
          have h : v.2.choose = ⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩ :=
            Subtype.ext v.2.choose_spec.2
          exact h ▸ v.2.choose_spec.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hDnc' : ∀ v, ¬ (G.induce (Subtype.val '' D₀)).IsCutVertex v := fun v hv ↦ by
      have hv' : (G.induce (Subtype.val '' D₀)).IsCutVertex (eD (eD.symm v)) := by
        rwa [eD.apply_symm_apply]
      exact hDnc (eD.symm v) ((iso_isCutVertex_iff eD (eD.symm v)).mp hv')
    have heq := hmax (eD.connected_iff.mp hDc) hDnc' (Set.image_mono hBD₀)
    exact Subtype.coe_injective.image_injective heq

theorem inClassH_iff_forall_component {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    InClassH G k ↔ ∀ C : G.ConnectedComponent, InClassH (G.induce C.supp) k := by
  classical
  have hcomp_block : ∀ (C : G.ConnectedComponent) (B₀ : Set C.supp),
      (G.induce C.supp).IsBlock B₀ →
      cutVerticesIn G (Subtype.val '' B₀) =
        Subtype.val '' cutVerticesIn (G.induce C.supp) B₀ := by
    intro C B₀ _
    ext v
    simp only [mem_cutVerticesIn, Set.mem_image]
    constructor
    · rintro ⟨⟨v₀, hv₀B, rfl⟩, hv_cut⟩
      exact ⟨v₀, ⟨hv₀B, (isCutVertex_induce_supp_iff C v₀).mpr hv_cut⟩, rfl⟩
    · rintro ⟨v₀, ⟨hv₀B, hv₀_cut⟩, rfl⟩
      exact ⟨⟨v₀, hv₀B, rfl⟩, (isCutVertex_induce_supp_iff C v₀).mp hv₀_cut⟩
  have hcomp_att : ∀ (C : G.ConnectedComponent) (B₀ : Set C.supp) (x₀ : C.supp),
      (G.induce C.supp).IsBlock B₀ → x₀ ∈ B₀ →
      attachmentSet G (Subtype.val '' B₀) x₀.1 =
        Subtype.val '' attachmentSet (G.induce C.supp) B₀ x₀ := by
    intro C B₀ x₀ _ _
    ext v
    simp only [mem_attachmentSet_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨b, ⟨b₀, hb₀, rfl⟩, hreach⟩, hvx, hwalk⟩
      have hbC : G.connectedComponentMk b₀.1 = C := (C.mem_supp_iff b₀.1).mp b₀.2
      have hvC : v ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.sound hreach).symm.trans hbC
      refine ⟨⟨v, hvC⟩, ⟨⟨b₀, hb₀, ?_⟩, fun h ↦ hvx (congrArg Subtype.val h), ?_⟩, rfl⟩
      · obtain ⟨p⟩ := hreach
        have hsub : ∀ z ∈ p.support, z ∈ C.supp := fun z hz ↦ by
          rw [ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.sound (p.takeUntil z hz).reachable).symm.trans hbC
        exact ⟨p.induce C.supp hsub⟩
      · rintro b' hb' hbx' p
        have hp := hwalk b'.1 ⟨b', hb', rfl⟩ (fun h ↦ hbx' (Subtype.ext h))
          (p.map (Embedding.induce C.supp).toHom)
        change x₀.1 ∈ (p.map (Embedding.induce C.supp).toHom).support at hp
        rw [Walk.support_map, List.mem_map] at hp
        obtain ⟨z, hz, hze⟩ := hp
        exact Subtype.ext hze ▸ hz
    · rintro ⟨v₀, ⟨⟨b₀, hb₀, hreach⟩, hvx, hwalk⟩, rfl⟩
      refine ⟨⟨b₀.1, ⟨b₀, hb₀, rfl⟩, hreach.map (Embedding.induce C.supp).toHom⟩,
        fun h ↦ hvx (Subtype.ext h), ?_⟩
      rintro _ ⟨b', hb', rfl⟩ hbx' p
      have hsub : ∀ z ∈ p.support, z ∈ C.supp := fun z hz ↦ by
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.sound (p.takeUntil z hz).reachable).symm.trans
          ((C.mem_supp_iff b'.1).mp b'.2)
      have hp := hwalk b' hb' (fun h ↦ hbx' (congrArg Subtype.val h)) (p.induce C.supp hsub)
      rw [Walk.support_induce, List.mem_attachWith] at hp
      exact hp
  constructor
  · intro hG C B₀ ⟨hB₀, hcard₀⟩
    let B : Set V := Subtype.val '' B₀
    have hB : G.IsBlock B := (isBlock_induce_supp_iff C B₀).mp hB₀
    have hcard : B.ncard = B₀.ncard := Set.ncard_image_of_injective _ Subtype.coe_injective
    have hcut := hcomp_block C B₀ hB₀
    have hcut_card : (cutVerticesIn G B).ncard = (cutVerticesIn (G.induce C.supp) B₀).ncard := by
      rw [hcut, Set.ncard_image_of_injective _ Subtype.coe_injective]
    rcases hG B ⟨hB, hcard ▸ hcard₀⟩ with ⟨hEnd, hBk⟩ | ⟨hBk, hm, hsmall⟩ | ⟨H, hsub, hHcut⟩
    · left
      exact ⟨⟨hB₀, hcut_card ▸ hEnd.2⟩, hcard ▸ hBk⟩
    · right; left
      refine ⟨hcard ▸ hBk, hcut_card ▸ hcard ▸ hm, fun hm2 ↦ ?_⟩
      rw [← hcut_card] at hm2
      obtain ⟨j, hj, hlt⟩ := hsmall hm2
      have hj' := hj
      rw [hcut] at hj'
      obtain ⟨j₀, hj₀, rfl⟩ := hj'
      refine ⟨j₀, hj₀, ?_⟩
      have hunion : ⋃ x ∈ cutVerticesIn G B \ {j₀.1}, attachmentSet G B x =
          Subtype.val '' ⋃ x₀ ∈ cutVerticesIn (G.induce C.supp) B₀ \ {j₀},
            attachmentSet (G.induce C.supp) B₀ x₀ := by
        ext v
        simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image,
          exists_prop]
        constructor
        · rintro ⟨x, ⟨hx, hxj⟩, hv⟩
          have hx' := hx
          rw [hcut] at hx'
          obtain ⟨x₀, hx₀, rfl⟩ := hx'
          have hv' := hv
          rw [hcomp_att C B₀ x₀ hB₀ hx₀.1] at hv'
          obtain ⟨v₀, hv₀, rfl⟩ := hv'
          exact ⟨v₀, ⟨x₀, ⟨hx₀, fun h ↦ hxj (congrArg Subtype.val h)⟩, hv₀⟩, rfl⟩
        · rintro ⟨v₀, ⟨x₀, ⟨hx₀, hxj₀⟩, hv₀⟩, rfl⟩
          refine ⟨x₀.1, ⟨hcut ▸ ⟨x₀, hx₀, rfl⟩, fun h ↦ hxj₀ (Subtype.ext h)⟩, ?_⟩
          rw [hcomp_att C B₀ x₀ hB₀ hx₀.1]
          exact ⟨v₀, hv₀, rfl⟩
      rw [hunion, Set.ncard_image_of_injective _ Subtype.coe_injective] at hlt
      rwa [← hcard]
    · right; right
      rcases (isSub_def G B k H).mp hsub with
        ⟨hk3, hVH, pieces, ep, att, hpsub, hpcard, hppath, hpdisj, hpunion, hplink, hpadj,
          hpnoV, hpnoP⟩
      have hVC : V(H) ⊆ C.supp := by
        intro v hv
        obtain ⟨v₀, _, rfl⟩ := hVH hv
        exact v₀.2
      have hBC : B ⊆ C.supp := by rintro _ ⟨v₀, _, rfl⟩; exact v₀.2
      let H₀ : Graph C.supp V :=
        { vertexSet := {v : C.supp | v.1 ∈ V(H)}
          edgeSet := E(H)
          IsLink := fun e u v ↦ H.IsLink e u.1 v.1
          isLink_symm := fun _ _ ↦ ⟨fun _ _ hl ↦ hl.symm⟩
          eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ hl₁ hl₂ ↦ by
            rcases H.eq_or_eq_of_isLink_of_isLink hl₁ hl₂ with h | h
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr (Subtype.ext h)
          edge_mem_iff_exists_isLink := fun e ↦ by
            constructor
            · intro he
              obtain ⟨u, v, hl⟩ := H.exists_isLink_of_mem_edgeSet he
              exact ⟨⟨u, hVC hl.left_mem⟩, ⟨v, hVC hl.right_mem⟩, hl⟩
            · rintro ⟨u, v, hl⟩
              exact hl.edge_mem
          left_mem_of_isLink := fun _ _ _ hl ↦ hl.left_mem }
      let toE : E(H₀) → E(H) := fun e ↦ ⟨e.1, e.2⟩
      have hsub₀ : IsSub (G.induce C.supp) B₀ k H₀ := by
        refine (isSub_def (G.induce C.supp) B₀ k H₀).mpr
          ⟨hk3, fun v hv ↦ ?_, fun e ↦ {z : C.supp | z.1 ∈ pieces (toE e)},
          fun e ↦ (⟨(ep (toE e)).1, hVC (hplink (toE e)).left_mem⟩,
            ⟨(ep (toE e)).2, hVC (hplink (toE e)).right_mem⟩),
          fun e ↦ (⟨(att (toE e)).1, hBC (hpsub (toE e) (hppath (toE e)).choose_spec.choose).1⟩,
            ⟨(att (toE e)).2,
              hBC (hpsub (toE e) (hppath (toE e)).choose_spec.choose_spec.choose).1⟩),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · obtain ⟨v₀, hv₀B, heq⟩ := hVH hv
          have hv_eq : v₀ = v := Subtype.ext heq
          exact hv_eq ▸ hv₀B
        · intro e z hz
          have hzB := hpsub (toE e) hz
          obtain ⟨z₀, hz₀B, heqz⟩ := hzB.1
          have hz_eq : z₀ = z := Subtype.ext heqz
          exact ⟨hz_eq ▸ hz₀B, hzB.2⟩
        · intro e
          obtain ⟨hfin, hc⟩ := hpcard (toE e)
          have himg : Subtype.val '' {z : C.supp | z.1 ∈ pieces (toE e)} = pieces (toE e) := by
            ext z
            simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hBC (hpsub (toE e) hz).1, hz⟩⟩
          exact ⟨Set.toFinite _, by
            rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective] at hc
            exact hc⟩
        · intro e
          obtain ⟨φ, h1, h2, h0, hk2⟩ := hppath (toE e)
          let eP : (G.induce C.supp).induce {z : C.supp | z.1 ∈ pieces (toE e)} ≃g
              G.induce (pieces (toE e)) :=
            { toFun := fun v ↦ ⟨v.1.1, v.2⟩
              invFun := fun v ↦ ⟨⟨v.1, hBC (hpsub (toE e) v.2).1⟩, v.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          refine ⟨eP.trans φ, h1, h2, h0, hk2⟩
        · intro e₁ e₂ hne
          rw [Set.disjoint_left]
          intro z hz₁ hz₂
          exact (hpdisj (fun h ↦ hne (Subtype.ext (congrArg Subtype.val h)))).le_bot ⟨hz₁, hz₂⟩
        · ext z
          simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨e, hz⟩
            have hzB := hpsub (toE e) hz
            obtain ⟨z₀, hz₀, heq⟩ := hzB.1
            have : z₀ = z := Subtype.ext heq
            exact ⟨this ▸ hz₀, hzB.2⟩
          · rintro ⟨hzB, hzH⟩
            have hz_mem : z.1 ∈ B \ V(H) := ⟨⟨z, hzB, rfl⟩, hzH⟩
            rw [← hpunion, Set.mem_iUnion] at hz_mem
            obtain ⟨e, he⟩ := hz_mem
            exact ⟨⟨e.1, e.2⟩, he⟩
        · intro e
          exact hplink (toE e)
        · intro e w hw z hz
          simpa [Subtype.ext_iff] using hpadj (toE e) w.1 hw z.1 hz
        · intro u hu v hv
          exact hpnoV u.1 hu v.1 hv
        · intro e₁ e₂ hne z₁ hz₁ z₂ hz₂
          exact hpnoP (toE e₁) (toE e₂)
            (fun h ↦ hne (Subtype.ext (congrArg Subtype.val h))) z₁.1 hz₁ z₂.1 hz₂
      obtain ⟨H', hsub', hVeq, _, _⟩ := hsub₀.exists_edgeType_self
      refine ⟨H', hsub', fun x hx ↦ ?_⟩
      rw [hVeq]
      exact hHcut x.1 (hcut ▸ ⟨x, hx, rfl⟩)
  · intro hC B ⟨hB, hcard⟩
    obtain ⟨b, hbB⟩ := hB.nonempty
    let C := G.connectedComponentMk b
    have hBC : B ⊆ C.supp := by
      intro v hvB
      obtain ⟨p⟩ := hB.connected.preconnected ⟨b, hbB⟩ ⟨v, hvB⟩
      have hreach : G.Reachable b v := ⟨p.map (Embedding.induce B).toHom⟩
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound hreach).symm
    let B₀ : Set C.supp := {v : C.supp | v.1 ∈ B}
    have hB_img : Subtype.val '' B₀ = B := by
      ext v
      simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
        exists_eq_right, B₀]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hBC hv, hv⟩⟩
    have hB₀ : (G.induce C.supp).IsBlock B₀ := (isBlock_induce_supp_iff C B₀).mpr (hB_img ▸ hB)
    have hcard₀ : B₀.ncard = B.ncard := by
      rw [← hB_img, Set.ncard_image_of_injective _ Subtype.coe_injective]
    have hcut : cutVerticesIn G B = Subtype.val '' cutVerticesIn (G.induce C.supp) B₀ :=
      hB_img ▸ hcomp_block C B₀ hB₀
    have hcut_card : (cutVerticesIn G B).ncard = (cutVerticesIn (G.induce C.supp) B₀).ncard := by
      rw [hcut, Set.ncard_image_of_injective _ Subtype.coe_injective]
    rcases hC C B₀ ⟨hB₀, hcard₀ ▸ hcard⟩ with ⟨hEnd, hBk⟩ | ⟨hBk, hm, hsmall⟩ | ⟨H₀, hsub₀, hHcut⟩
    · left
      exact ⟨⟨hB, hcut_card ▸ hEnd.2⟩, hcard₀ ▸ hBk⟩
    · right; left
      refine ⟨hcard₀ ▸ hBk, hcut_card ▸ hcard₀ ▸ hm, fun hm2 ↦ ?_⟩
      rw [hcut_card] at hm2
      obtain ⟨j₀, hj₀, hlt⟩ := hsmall hm2
      refine ⟨j₀.1, hcut ▸ ⟨j₀, hj₀, rfl⟩, ?_⟩
      have hunion : ⋃ x ∈ cutVerticesIn G B \ {j₀.1}, attachmentSet G B x =
          Subtype.val '' ⋃ x₀ ∈ cutVerticesIn (G.induce C.supp) B₀ \ {j₀},
            attachmentSet (G.induce C.supp) B₀ x₀ := by
        ext v
        simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image,
          exists_prop]
        constructor
        · rintro ⟨x, ⟨hx, hxj⟩, hv⟩
          have hx' := hx
          rw [hcut] at hx'
          obtain ⟨x₀, hx₀, rfl⟩ := hx'
          have hv' := hv
          rw [← hB_img, hcomp_att C B₀ x₀ hB₀ hx₀.1] at hv'
          obtain ⟨v₀, hv₀, rfl⟩ := hv'
          exact ⟨v₀, ⟨x₀, ⟨hx₀, fun h ↦ hxj (congrArg Subtype.val h)⟩, hv₀⟩, rfl⟩
        · rintro ⟨v₀, ⟨x₀, ⟨hx₀, hxj₀⟩, hv₀⟩, rfl⟩
          refine ⟨x₀.1, ⟨hcut ▸ ⟨x₀, hx₀, rfl⟩, fun h ↦ hxj₀ (Subtype.ext h)⟩, ?_⟩
          rw [← hB_img, hcomp_att C B₀ x₀ hB₀ hx₀.1]
          exact ⟨v₀, hv₀, rfl⟩
      rw [hunion, Set.ncard_image_of_injective _ Subtype.coe_injective]
      rwa [← hcard₀]
    · right; right
      rcases (isSub_def (G.induce C.supp) B₀ k H₀).mp hsub₀ with
        ⟨hk3, hVH₀, pieces, ep, att, hpsub, hpcard, hppath, hpdisj, hpunion, hplink, hpadj,
          hpnoV, hpnoP⟩
      let H : Graph V V :=
        { vertexSet := Subtype.val '' V(H₀)
          edgeSet := Subtype.val '' E(H₀)
          IsLink := fun e u v ↦ ∃ (e₀ : E(H₀)) (u₀ v₀ : C.supp),
            e₀.1.1 = e ∧ u₀.1 = u ∧ v₀.1 = v ∧ H₀.IsLink e₀.1 u₀ v₀
          isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨e₀, u₀, v₀, he, hu, hv, hl⟩ ↦
            ⟨e₀, v₀, u₀, he, hv, hu, hl.symm⟩⟩
          eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _
              ⟨e₁, u₁, v₁, he₁, hu₁, hv₁, hl₁⟩ ⟨e₂, u₂, v₂, he₂, hu₂, hv₂, hl₂⟩ ↦ by
            have heq : e₁ = e₂ := Subtype.ext (Subtype.ext (he₁.trans he₂.symm))
            subst heq
            rcases H₀.eq_or_eq_of_isLink_of_isLink hl₁ hl₂ with h | h
            · exact Or.inl (hu₁.symm.trans ((congrArg Subtype.val h).trans hu₂))
            · exact Or.inr (hu₁.symm.trans ((congrArg Subtype.val h).trans hv₂))
          edge_mem_iff_exists_isLink := fun e ↦ by
            constructor
            · rintro ⟨e₀, he₀, rfl⟩
              obtain ⟨u₀, v₀, hl⟩ := H₀.exists_isLink_of_mem_edgeSet he₀
              exact ⟨u₀.1, v₀.1, ⟨e₀, he₀⟩, u₀, v₀, rfl, rfl, rfl, hl⟩
            · rintro ⟨u, v, e₀, u₀, v₀, he, _, _, _⟩
              exact ⟨e₀.1, e₀.2, he⟩
          left_mem_of_isLink := fun _ _ _ ⟨_, u₀, _, _, hu, _, hl⟩ ↦
            ⟨u₀, hl.left_mem, hu⟩ }
      let eEdge : E(H) ≃ E(H₀) :=
        { toFun := fun f ↦ ⟨f.2.choose, f.2.choose_spec.1⟩
          invFun := fun f₀ ↦ ⟨f₀.1.1, f₀.1, f₀.2, rfl⟩
          left_inv := fun f ↦ Subtype.ext f.2.choose_spec.2
          right_inv := fun f₀ ↦ Subtype.ext (Subtype.ext
            (⟨f₀.1, f₀.2, rfl⟩ : ∃ x ∈ E(H₀), x.1 = f₀.1.1).choose_spec.2) }
      refine ⟨H, (isSub_def G B k H).mpr ?_, ?_⟩
      · refine ⟨hk3, hB_img ▸ Set.image_mono hVH₀,
          fun f ↦ Subtype.val '' pieces (eEdge f),
          fun f ↦ ((ep (eEdge f)).1.1, (ep (eEdge f)).2.1),
          fun f ↦ ((att (eEdge f)).1.1, (att (eEdge f)).2.1),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro f
          rw [← hB_img, ← Set.image_sdiff Subtype.coe_injective]
          exact Set.image_mono (hpsub (eEdge f))
        · intro f
          obtain ⟨hfin, hc⟩ := hpcard (eEdge f)
          exact ⟨hfin.image _, by rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hc]⟩
        · intro f
          obtain ⟨φ, h1, h2, h0, hk2⟩ := hppath (eEdge f)
          let eP : G.induce (Subtype.val '' pieces (eEdge f)) ≃g
              (G.induce C.supp).induce (pieces (eEdge f)) :=
            { toFun := fun v ↦ ⟨⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩, by
                have h : v.2.choose = ⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩ :=
                  Subtype.ext v.2.choose_spec.2
                exact h ▸ v.2.choose_spec.1⟩
              invFun := fun v ↦ ⟨v.1.1, ⟨v.1, v.2, rfl⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          refine ⟨eP.trans φ, ⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩, h0, hk2⟩
        · intro f₁ f₂ hne
          exact Set.disjoint_image_of_injective Subtype.coe_injective
            (hpdisj (fun h ↦ hne (eEdge.injective h)))
        · rw [← hB_img, ← Set.image_sdiff Subtype.coe_injective, ← hpunion]
          ext v
          simp only [Set.mem_iUnion, Set.mem_image]
          constructor
          · rintro ⟨f, z, hz, rfl⟩
            exact ⟨z, ⟨eEdge f, hz⟩, rfl⟩
          · rintro ⟨z, ⟨f, hz⟩, rfl⟩
            exact ⟨eEdge.symm f, z, by rw [eEdge.apply_symm_apply]; exact hz, rfl⟩
        · intro f
          exact ⟨eEdge f, (ep (eEdge f)).1, (ep (eEdge f)).2,
            f.2.choose_spec.2, rfl, rfl, hplink (eEdge f)⟩
        · intro f w hw z hz
          obtain ⟨w₀, hw₀, rfl⟩ := hw
          obtain ⟨z₀, hz₀, rfl⟩ := hz
          simpa [Subtype.ext_iff] using hpadj (eEdge f) w₀ hw₀ z₀ hz₀
        · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
          exact hpnoV u hu v hv
        · rintro f₁ f₂ hne _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
          exact hpnoP _ _ (fun h ↦ hne (eEdge.injective h)) z₁ hz₁ z₂ hz₂
      · rw [hcut]
        rintro _ ⟨x₀, hx₀, rfl⟩
        exact ⟨x₀, hHcut x₀ hx₀, rfl⟩

end

end Papers.arxiv_2611_11207
