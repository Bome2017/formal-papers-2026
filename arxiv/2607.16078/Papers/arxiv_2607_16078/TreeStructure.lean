module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.SplitJoin
public import Papers.arxiv_2607_16078.TreeLPTime
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Tree Ancestors, LCA Trees, Visibility Characterization, and Section 3.1 Decompositions

This module formalizes the tree-structural foundations of Section 1.2 (lines 236–250) and
Section 3.1 (lines 761–848) of Dominik Scheder and Johannes Tantow, *Solving Stackelberg Vertex
Cover on trees using split and join* (`arXiv:2607.16078`):

* Rooted-tree ancestor relation (`IsAncestor`), least common ancestor (`IsLCA`), and the
  exact equivalence between LCA trees and trees of visibility number at most `2`
  (`isLCATree_iff_visibilityNum_le_two`).
* Equivalence between `SimpleGraph.IsTree` and `RootedTree.IsRootingOf`, including construction
  of a rooting at any vertex (`RootedTree.ofIsTree`) and correspondence between subtrees and
  descendant sets (`IsRootingOf.isTree`, `IsRootingOf.mem_subtree_iff_isAncestor`).
* Section 3.1 subtree decompositions (`subtreeVerts`, `baseCompVerts`, `branchVerts`,
  `visCompVerts`) and the exact dynamic-programming recurrences derived from
  `optRev_split_at_priceable` for LCA trees (lines 803–834) and bounded-visibility trees
  (lines 840–847).

## Main definitions

* `Papers.arxiv_2607_16078.IsAncestor`, `IsLCA`, `IsLCATree`.
* `Papers.arxiv_2607_16078.RootedTree.ofIsTree`.
* `Papers.arxiv_2607_16078.subtreeVerts`, `baseCompVerts`, `branchVerts`, `visCompVerts`.

## Main results

* `Papers.arxiv_2607_16078.existsUnique_isLCA` & `isLCA_iff_mem_three_paths`.
* `Papers.arxiv_2607_16078.isLCATree_iff_visibilityNum_le_two`.
* `Papers.arxiv_2607_16078.RootedTree.isRootingOf_ofIsTree` &
  `Papers.arxiv_2607_16078.RootedTree.IsRootingOf.isTree`.
* `Papers.arxiv_2607_16078.optRev_subtree_eq_sum_branches`,
  `Papers.arxiv_2607_16078.optRev_branch_lca_eq_max`,
  `Papers.arxiv_2607_16078.optRev_branch_vis_eq_iSup`, and
  `Papers.arxiv_2607_16078.optRev_root_eq_max`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open SimpleGraph

/-! ### Tree Paths, Ancestors, and Least Common Ancestors -/

section TreePathsAndLCA

variable {V : Type*}

/-- The unique simple path from `a` to `b` in a tree `T`. -/
noncomputable def treePath {T : SimpleGraph V} (hT : T.IsTree) (a b : V) : T.Path a b :=
  let h := hT.existsUnique_path a b
  ⟨h.choose, h.choose_spec.1⟩

theorem treePath_eq_of_isPath {T : SimpleGraph V} (hT : T.IsTree) {a b : V}
    (p : T.Walk a b) (hp : p.IsPath) : (treePath hT a b).1 = p := by
  have h := hT.existsUnique_path a b
  exact (h.choose_spec.2 p hp).symm

theorem treePath_self {T : SimpleGraph V} (hT : T.IsTree) (a : V) :
    (treePath hT a a).1 = Walk.nil :=
  treePath_eq_of_isPath hT Walk.nil Walk.IsPath.nil

theorem treePath_reverse {T : SimpleGraph V} (hT : T.IsTree) (a b : V) :
    (treePath hT a b).1.reverse = (treePath hT b a).1 :=
  (treePath_eq_of_isPath hT (treePath hT a b).1.reverse (treePath hT a b).2.reverse).symm

theorem mem_support_treePath_symm {T : SimpleGraph V} (hT : T.IsTree) {a b x : V} :
    x ∈ (treePath hT a b).1.support ↔ x ∈ (treePath hT b a).1.support := by
  rw [← treePath_reverse hT a b, Walk.support_reverse, List.mem_reverse]

theorem treePath_takeUntil [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {a b x : V}
    (hx : x ∈ (treePath hT a b).1.support) :
    (treePath hT a b).1.takeUntil x hx = (treePath hT a x).1 :=
  (treePath_eq_of_isPath hT _ ((treePath hT a b).2.takeUntil hx)).symm

theorem treePath_dropUntil [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {a b x : V}
    (hx : x ∈ (treePath hT a b).1.support) :
    (treePath hT a b).1.dropUntil x hx = (treePath hT x b).1 :=
  (treePath_eq_of_isPath hT _ ((treePath hT a b).2.dropUntil hx)).symm

theorem treePath_append_of_mem {T : SimpleGraph V} (hT : T.IsTree) {a b x : V}
    (hx : x ∈ (treePath hT a b).1.support) :
    (treePath hT a x).1.append (treePath hT x b).1 = (treePath hT a b).1 := by
  classical
  rw [← treePath_takeUntil hT hx, ← treePath_dropUntil hT hx, Walk.take_spec]

theorem treePath_inter_singleton_of_mem {T : SimpleGraph V} (hT : T.IsTree) {a b x y : V}
    (hx : x ∈ (treePath hT a b).1.support)
    (hy1 : y ∈ (treePath hT a x).1.support) (hy2 : y ∈ (treePath hT x b).1.support) :
    y = x := by
  have happ := treePath_append_of_mem hT hx
  have hp : ((treePath hT a x).1.append (treePath hT x b).1).IsPath :=
    happ ▸ (treePath hT a b).2
  by_contra hne
  exact hp.ne_of_mem_support_of_append hne hy1 hy2 rfl

/-- Concatenating two simple paths whose supports meet only at their shared endpoint yields a
simple path. -/
private lemma isPath_append_of_inter_eq {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx1 y hy2 hxy => ?_⟩
  subst hxy
  have hxb : x = b := hinter x hx1 (List.mem_of_mem_tail hy2)
  subst hxb
  cases q with
  | nil => simp at hy2
  | cons _ _ => exact (List.nodup_cons.mp hq.support_nodup).1 hy2

/-- Along any walk `p : G.Walk a b` where `S b` holds, there is a first vertex `x ∈ p.support`
satisfying `S` such that no strictly earlier vertex on `p.takeUntil x` satisfies `S`. -/
private lemma exists_first_mem_walk [DecidableEq V] {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (S : V → Prop) (hb : S b) :
    ∃ (x : V) (hx : x ∈ p.support), S x ∧
      ∀ y ∈ (p.takeUntil x hx).support, y ≠ x → ¬S y := by
  classical
  induction p with
  | nil =>
    refine ⟨_, Walk.start_mem_support _, hb, fun y hy hne => ?_⟩
    simp only [Walk.takeUntil_nil, Walk.support_nil, List.mem_singleton] at hy
    exact absurd hy hne
  | @cons u v w hadj q ih =>
    by_cases hu : S u
    · refine ⟨u, Walk.start_mem_support _, hu, fun y hy hne => ?_⟩
      simp only [Walk.takeUntil_first, Walk.support_nil, List.mem_singleton] at hy
      exact absurd hy hne
    · obtain ⟨x, hx, hSx, hfirst⟩ := ih hb
      have hux : u ≠ x := fun h => hu (h ▸ hSx)
      refine ⟨x, List.mem_cons_of_mem _ hx, hSx, fun y hy hyx => ?_⟩
      rw [Walk.takeUntil_cons hx hux hadj] at hy
      simp only [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hu
      · exact hfirst y hy' hyx

/-- In a tree, `u` can see `v` iff every internal vertex on `treePath hT u v` is fixed-price. -/
theorem canSee_iff_treePath {T : SimpleGraph V} (hT : T.IsTree) {P : Finset V} {u v : V} :
    CanSee T P u v ↔
      ∀ x ∈ (treePath hT u v).1.support, x ≠ u → x ≠ v → x ∉ P := by
  rw [canSee_iff]
  constructor
  · rintro ⟨p, hp, hint⟩
    rw [treePath_eq_of_isPath hT p hp]
    exact hint
  · intro h
    exact ⟨(treePath hT u v).1, (treePath hT u v).2, h⟩

/-- Vertex `u` is an *ancestor* of `v` in `T` rooted at `r` if `u` lies on every simple path from
`r` to `v`. -/
def IsAncestor (T : SimpleGraph V) (r u v : V) : Prop :=
  ∀ p : T.Path r v, u ∈ p.1.support

theorem isAncestor_iff_mem_treePath {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    IsAncestor T r u v ↔ u ∈ (treePath hT r v).1.support := by
  constructor
  · intro h; exact h (treePath hT r v)
  · intro hu p
    have hEq : p.1 = (treePath hT r v).1 := (treePath_eq_of_isPath hT p.1 p.2).symm
    exact hEq ▸ hu

theorem isAncestor_refl (T : SimpleGraph V) (r u : V) : IsAncestor T r u u :=
  fun p => p.1.end_mem_support

theorem isAncestor_root (T : SimpleGraph V) (r u : V) : IsAncestor T r r u :=
  fun p => p.1.start_mem_support

theorem isAncestor_trans {T : SimpleGraph V} (hT : T.IsTree) {r u v w : V}
    (huv : IsAncestor T r u v) (hvw : IsAncestor T r v w) : IsAncestor T r u w := by
  rw [isAncestor_iff_mem_treePath hT] at huv hvw ⊢
  rw [← treePath_append_of_mem hT hvw, Walk.mem_support_append_iff]
  exact Or.inl huv

theorem isAncestor_antisymm {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (huv : IsAncestor T r u v) (hvu : IsAncestor T r v u) : u = v := by
  rw [isAncestor_iff_mem_treePath hT] at huv hvu
  have h1 := treePath_append_of_mem hT huv
  have h2 := treePath_append_of_mem hT hvu
  have hlen1 : (treePath hT r u).1.length + (treePath hT u v).1.length =
      (treePath hT r v).1.length := by
    rw [← Walk.length_append, h1]
  have hlen2 : (treePath hT r v).1.length + (treePath hT v u).1.length =
      (treePath hT r u).1.length := by
    rw [← Walk.length_append, h2]
  have hzero : (treePath hT u v).1.length = 0 := by omega
  exact Walk.eq_of_length_eq_zero hzero

/-- Two ancestors of the same vertex `v` are comparable under `IsAncestor`. -/
theorem isAncestor_total_of_ancestors {T : SimpleGraph V} (hT : T.IsTree) {r u w v : V}
    (hu : IsAncestor T r u v) (hw : IsAncestor T r w v) :
    IsAncestor T r u w ∨ IsAncestor T r w u := by
  rw [isAncestor_iff_mem_treePath hT] at hu hw ⊢
  rw [← treePath_append_of_mem hT hw, Walk.mem_support_append_iff] at hu
  rcases hu with h1 | h2
  · exact Or.inl h1
  · right
    rw [isAncestor_iff_mem_treePath hT]
    have hpath : ((treePath hT r w).1.append (treePath hT w u).1).IsPath := by
      refine isPath_append_of_inter_eq (treePath hT r w).2 (treePath hT w u).2 fun x hx1 hx2 => ?_
      have hx2' : x ∈ (treePath hT w v).1.support := by
        rw [← treePath_append_of_mem hT h2, Walk.mem_support_append_iff]
        exact Or.inl hx2
      exact treePath_inter_singleton_of_mem hT hw hx1 hx2'
    have hEq := treePath_eq_of_isPath hT _ hpath
    rw [hEq, Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)

/-- Vertex `w` is the *least common ancestor* (LCA) of `u` and `v` in `T` rooted at `r`. -/
def IsLCA (T : SimpleGraph V) (r u v w : V) : Prop :=
  IsAncestor T r w u ∧ IsAncestor T r w v ∧
    ∀ z : V, IsAncestor T r z u → IsAncestor T r z v → IsAncestor T r z w

/-- In a tree, `w` is the LCA of `u` and `v` relative to `r` iff `w` lies on all three unique
paths `r → u`, `r → v`, and `u → v`. -/
theorem isLCA_iff_mem_three_paths {T : SimpleGraph V} (hT : T.IsTree) {r u v w : V} :
    IsLCA T r u v w ↔
      w ∈ (treePath hT r u).1.support ∧
      w ∈ (treePath hT r v).1.support ∧
      w ∈ (treePath hT u v).1.support := by
  classical
  constructor
  · rintro ⟨hwu, hwv, hmax⟩
    have hwu' := (isAncestor_iff_mem_treePath hT).mp hwu
    have hwv' := (isAncestor_iff_mem_treePath hT).mp hwv
    refine ⟨hwu', hwv', ?_⟩
    have hpath : ((treePath hT u w).1.append (treePath hT w v).1).IsPath := by
      refine isPath_append_of_inter_eq (treePath hT u w).2 (treePath hT w v).2 fun x hxu hxv => ?_
      have hx_ru : x ∈ (treePath hT r u).1.support := by
        rw [← treePath_append_of_mem hT hwu', Walk.mem_support_append_iff]
        exact Or.inr ((mem_support_treePath_symm hT).mp hxu)
      have hx_rv : x ∈ (treePath hT r v).1.support := by
        rw [← treePath_append_of_mem hT hwv', Walk.mem_support_append_iff]
        exact Or.inr hxv
      have hx_rw : x ∈ (treePath hT r w).1.support :=
        (isAncestor_iff_mem_treePath hT).mp (hmax x
          ((isAncestor_iff_mem_treePath hT).mpr hx_ru)
          ((isAncestor_iff_mem_treePath hT).mpr hx_rv))
      exact treePath_inter_singleton_of_mem hT hwv' hx_rw hxv
    rw [treePath_eq_of_isPath hT _ hpath, Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)
  · rintro ⟨hwu, hwv, hwuv⟩
    refine ⟨(isAncestor_iff_mem_treePath hT).mpr hwu,
      (isAncestor_iff_mem_treePath hT).mpr hwv, fun z hzu hzv => ?_⟩
    rw [isAncestor_iff_mem_treePath hT] at hzu hzv ⊢
    rw [← treePath_append_of_mem hT hwu, Walk.mem_support_append_iff] at hzu
    rcases hzu with hz_rw | hz_wu
    · exact hz_rw
    · rw [← treePath_append_of_mem hT hwv, Walk.mem_support_append_iff] at hzv
      rcases hzv with hz_rw | hz_wv
      · exact hz_rw
      · have hzw : z = w :=
          treePath_inter_singleton_of_mem hT hwuv ((mem_support_treePath_symm hT).mp hz_wu) hz_wv
        exact hzw ▸ Walk.end_mem_support _

/-- Every pair of vertices `u, v` in a tree `T` rooted at `r` has a unique least common
ancestor. -/
theorem existsUnique_isLCA {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    ∃! w : V, IsLCA T r u v w := by
  classical
  obtain ⟨w, hwu_rev, hwv, hfirst⟩ :=
    exists_first_mem_walk (treePath hT u r).1 (fun x => x ∈ (treePath hT r v).1.support)
      (Walk.start_mem_support _)
  have hwu : w ∈ (treePath hT r u).1.support := (mem_support_treePath_symm hT).mp hwu_rev
  have hpath : ((treePath hT u w).1.append (treePath hT w v).1).IsPath := by
    refine isPath_append_of_inter_eq (treePath hT u w).2 (treePath hT w v).2 fun x hxu hxv => ?_
    by_contra hxw
    have hx_take : x ∈ ((treePath hT u r).1.takeUntil w hwu_rev).support := by
      rwa [treePath_takeUntil hT hwu_rev]
    have hx_rv : x ∈ (treePath hT r v).1.support := by
      rw [← treePath_append_of_mem hT hwv, Walk.mem_support_append_iff]
      exact Or.inr hxv
    exact hfirst x hx_take hxw hx_rv
  have hwuv : w ∈ (treePath hT u v).1.support := by
    rw [treePath_eq_of_isPath hT _ hpath, Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)
  have hLCA : IsLCA T r u v w := (isLCA_iff_mem_three_paths hT).mpr ⟨hwu, hwv, hwuv⟩
  refine ⟨w, hLCA, fun w' hw' => ?_⟩
  exact isAncestor_antisymm hT (hLCA.2.2 w' hw'.1 hw'.2.1) (hw'.2.2 w hLCA.1 hLCA.2.1)

/-- The LCA-tree property (Section 1.2, lines 236–239 of `arXiv:2607.16078`): the root `r` is
priceable and the least common ancestor of any two priceable vertices is priceable. -/
def IsLCATree (T : SimpleGraph V) (P : Finset V) (r : V) : Prop :=
  r ∈ P ∧ ∀ u ∈ P, ∀ v ∈ P, ∀ w : V, IsLCA T r u v w → w ∈ P

theorem IsLCATree.root_mem {T : SimpleGraph V} {P : Finset V} {r : V} (h : IsLCATree T P r) :
    r ∈ P := h.1

theorem IsLCATree.lca_mem {T : SimpleGraph V} {P : Finset V} {r : V} (h : IsLCATree T P r)
    {u v w : V} (hu : u ∈ P) (hv : v ∈ P) (hw : IsLCA T r u v w) : w ∈ P :=
  h.2 u hu v hv w hw

theorem isLCATree_mk {T : SimpleGraph V} {P : Finset V} {r : V} (hr : r ∈ P)
    (hlca : ∀ u ∈ P, ∀ v ∈ P, ∀ w : V, IsLCA T r u v w → w ∈ P) : IsLCATree T P r :=
  ⟨hr, hlca⟩

/-- **Section 1.2 Equivalence (line 250 of `arXiv:2607.16078`)**: a tree `T` with priceable root
`r ∈ P` is an LCA tree if and only if its visibility number is at most `2`. -/
theorem isLCATree_iff_visibilityNum_le_two [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {P : Finset V} {r : V} (hr : r ∈ P) :
    IsLCATree T P r ↔ visibilityNum T P ≤ 2 := by
  classical
  rw [visibilityNum_le_iff]
  constructor
  · rintro ⟨_, hlca⟩ u huF
    by_contra hgt
    have hcard : 3 ≤ (visiblePriceable T P u).card := by omega
    obtain ⟨s, hsSub, hscard⟩ := Finset.exists_subset_card_eq hcard
    rw [Finset.card_eq_three] at hscard
    obtain ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩ := hscard
    have hp₁ : p₁ ∈ P ∧ CanSee T P u p₁ :=
      mem_visiblePriceable.mp (hsSub (by simp))
    have hp₂ : p₂ ∈ P ∧ CanSee T P u p₂ :=
      mem_visiblePriceable.mp (hsSub (by simp))
    have hp₃ : p₃ ∈ P ∧ CanSee T P u p₃ :=
      mem_visiblePriceable.mp (hsSub (by simp))
    -- Let `a` be the first priceable vertex on `u → r` (last priceable on `r → u`).
    obtain ⟨a, hau, haP, haFirst⟩ :=
      exists_first_mem_walk (treePath hT u r).1 (fun x => x ∈ P) hr
    have haru : a ∈ (treePath hT r u).1.support := (mem_support_treePath_symm hT).mp hau
    have hnoP_au : ∀ x ∈ (treePath hT a u).1.support, x ≠ a → x ∉ P := by
      intro x hx hxa
      have hx' : x ∈ ((treePath hT u r).1.takeUntil a hau).support := by
        rw [treePath_takeUntil hT hau]
        exact (mem_support_treePath_symm hT).mp hx
      exact haFirst x hx' hxa
    -- Key claim: for any `p ∈ P` seen by `u` with `p ≠ a`, the LCA `w = lca(u, p)` is fixed-price.
    have hstrict : ∀ p ∈ P, CanSee T P u p → p ≠ a →
        ∃ w, IsLCA T r u p w ∧ w ∉ P := by
      intro p hpP hsee hpa
      obtain ⟨w, hw, _⟩ := existsUnique_isLCA hT r u p
      obtain ⟨hwu, hwp, hwup⟩ := (isLCA_iff_mem_three_paths hT).mp hw
      have hw_ge_a : IsAncestor T r a w := by
        rcases isAncestor_total_of_ancestors hT
          ((isAncestor_iff_mem_treePath hT).mpr haru) hw.1 with haw | hwa
        · exact haw
        · exfalso
          have ha_wu : a ∈ (treePath hT w u).1.support := by
            rw [← treePath_append_of_mem hT hwu, Walk.mem_support_append_iff] at haru
            rcases haru with ha_rw | ha_wu
            · have heq := isAncestor_antisymm hT hwa ((isAncestor_iff_mem_treePath hT).mpr ha_rw)
              exact heq ▸ Walk.start_mem_support _
            · exact ha_wu
          have ha_up : a ∈ (treePath hT u p).1.support := by
            rw [← treePath_append_of_mem hT hwup, Walk.mem_support_append_iff]
            exact Or.inl ((mem_support_treePath_symm hT).mp ha_wu)
          have hau_ne : a ≠ u := fun h => huF (h ▸ haP)
          exact (canSee_iff_treePath hT).mp hsee a ha_up hau_ne hpa.symm haP
      have hwa_ne : w ≠ a := by
        intro hEq
        have ha_up : a ∈ (treePath hT u p).1.support := hEq ▸ hwup
        have hau_ne : a ≠ u := fun h => huF (h ▸ haP)
        exact (canSee_iff_treePath hT).mp hsee a ha_up hau_ne hpa.symm haP
      have hw_au : w ∈ (treePath hT a u).1.support := by
        rw [← treePath_append_of_mem hT haru, Walk.mem_support_append_iff] at hwu
        rcases hwu with hw_ra | hw_au
        · exact absurd (isAncestor_antisymm hT hw_ge_a
            ((isAncestor_iff_mem_treePath hT).mpr hw_ra)).symm hwa_ne
        · exact hw_au
      exact ⟨w, hw, hnoP_au w hw_au hwa_ne⟩
    -- At least two of `p₁, p₂, p₃` differ from `a`; any two distinct `q₁, q₂ ∈ P \ {a}` seen by `u`
    -- contradict `hlca`.
    have hcontra : ∀ q₁ q₂, q₁ ∈ P → q₂ ∈ P → CanSee T P u q₁ → CanSee T P u q₂ →
        q₁ ≠ q₂ → q₁ ≠ a → q₂ ≠ a → False := by
      intro q₁ q₂ hq₁P hq₂P hsee₁ hsee₂ hne hq₁a hq₂a
      obtain ⟨w₁, hw₁, hw₁F⟩ := hstrict q₁ hq₁P hsee₁ hq₁a
      obtain ⟨w₂, hw₂, hw₂F⟩ := hstrict q₂ hq₂P hsee₂ hq₂a
      wlog h12anc : IsAncestor T r w₁ w₂ generalizing q₁ q₂ w₁ w₂
      · rcases isAncestor_total_of_ancestors hT hw₁.1 hw₂.1 with h | h
        · exact absurd h h12anc
        · exact this q₂ q₁ hq₂P hq₁P hsee₂ hsee₁ hne.symm hq₂a hq₁a w₂ hw₂ hw₂F w₁ hw₁ hw₁F h
      obtain ⟨x, hx, _⟩ := existsUnique_isLCA hT r q₁ q₂
      have hxP : x ∈ P := hlca q₁ hq₁P q₂ hq₂P x hx
      have hw₁x : IsAncestor T r w₁ x := hx.2.2 w₁ hw₁.2.1 (isAncestor_trans hT h12anc hw₂.2.1)
      have hx_ne_w₁ : x ≠ w₁ := fun h => hw₁F (h ▸ hxP)
      have hx_w₁q₁ : x ∈ (treePath hT w₁ q₁).1.support := by
        have h1 := (isAncestor_iff_mem_treePath hT).mp hw₁.2.1
        have h2 := (isAncestor_iff_mem_treePath hT).mp hx.1
        rw [← treePath_append_of_mem hT h1, Walk.mem_support_append_iff] at h2
        rcases h2 with h_rw₁ | h_w₁q₁
        · exact absurd
            (isAncestor_antisymm hT hw₁x ((isAncestor_iff_mem_treePath hT).mpr h_rw₁)).symm
            hx_ne_w₁
        · exact h_w₁q₁
      have hx_uq₁ : x ∈ (treePath hT u q₁).1.support := by
        have hw₁_uq₁ := ((isLCA_iff_mem_three_paths hT).mp hw₁).2.2
        rw [← treePath_append_of_mem hT hw₁_uq₁, Walk.mem_support_append_iff]
        exact Or.inr hx_w₁q₁
      have hxu : x ≠ u := fun h => huF (h ▸ hxP)
      have hxq₁ : x = q₁ := by
        by_contra hne'
        exact (canSee_iff_treePath hT).mp hsee₁ x hx_uq₁ hxu hne' hxP
      subst x
      have hq₁_w₂q₂ : q₁ ∈ (treePath hT w₂ q₂).1.support := by
        rcases isAncestor_total_of_ancestors hT hx.2.1 hw₂.2.1 with hq₁w₂ | hw₂q₁
        · exfalso
          have hq₁u : IsAncestor T r q₁ u := isAncestor_trans hT hq₁w₂ hw₂.1
          have hq₁_le_w₁ : IsAncestor T r q₁ w₁ := hw₁.2.2 q₁ hq₁u (isAncestor_refl T r q₁)
          exact hx_ne_w₁ (isAncestor_antisymm hT hq₁_le_w₁ hw₁x)
        · have h1 := (isAncestor_iff_mem_treePath hT).mp hw₂.2.1
          have h2 := (isAncestor_iff_mem_treePath hT).mp hx.2.1
          rw [← treePath_append_of_mem hT h1, Walk.mem_support_append_iff] at h2
          rcases h2 with h_rw₂ | h_w₂q₂
          · have hEq : q₁ = w₂ :=
              isAncestor_antisymm hT ((isAncestor_iff_mem_treePath hT).mpr h_rw₂) hw₂q₁
            exact absurd (hEq ▸ hq₁P) hw₂F
          · exact h_w₂q₂
      have hq₁_uq₂ : q₁ ∈ (treePath hT u q₂).1.support := by
        have hw₂_uq₂ := ((isLCA_iff_mem_three_paths hT).mp hw₂).2.2
        rw [← treePath_append_of_mem hT hw₂_uq₂, Walk.mem_support_append_iff]
        exact Or.inr hq₁_w₂q₂
      exact (canSee_iff_treePath hT).mp hsee₂ q₁ hq₁_uq₂ hxu hne hq₁P
    by_cases h1a : p₁ = a
    · exact hcontra p₂ p₃ hp₂.1 hp₃.1 hp₂.2 hp₃.2 h23 (h1a ▸ h12.symm) (h1a ▸ h13.symm)
    · by_cases h2a : p₂ = a
      · exact hcontra p₁ p₃ hp₁.1 hp₃.1 hp₁.2 hp₃.2 h13 h1a (h2a ▸ h23.symm)
      · exact hcontra p₁ p₂ hp₁.1 hp₂.1 hp₁.2 hp₂.2 h12 h1a h2a
  · intro hvis
    refine ⟨hr, fun p₁ hp₁P p₂ hp₂P w hw => ?_⟩
    by_contra hwF
    obtain ⟨hwr_u, hwr_v, hw_uv⟩ := (isLCA_iff_mem_three_paths hT).mp hw
    -- Find the first priceable vertex along each of the three paths `w → r`, `w → p₁`, `w → p₂`.
    obtain ⟨q₀, hq₀_mem, hq₀P, hq₀First⟩ :=
      exists_first_mem_walk (treePath hT w r).1 (fun x => x ∈ P) hr
    obtain ⟨q₁, hq₁_mem, hq₁P, hq₁First⟩ :=
      exists_first_mem_walk (treePath hT w p₁).1 (fun x => x ∈ P) hp₁P
    obtain ⟨q₂, hq₂_mem, hq₂P, hq₂First⟩ :=
      exists_first_mem_walk (treePath hT w p₂).1 (fun x => x ∈ P) hp₂P
    have hsee : ∀ {b q : V} (hqm : q ∈ (treePath hT w b).1.support),
        (∀ y ∈ ((treePath hT w b).1.takeUntil q hqm).support, y ≠ q → y ∉ P) →
        CanSee T P w q := by
      intro b q hqm hfirst
      rw [canSee_iff_treePath hT]
      intro x hx _ hxq
      rw [← treePath_takeUntil hT hqm] at hx
      exact hfirst x hx hxq
    have hsee₀ : CanSee T P w q₀ := hsee hq₀_mem hq₀First
    have hsee₁ : CanSee T P w q₁ := hsee hq₁_mem hq₁First
    have hsee₂ : CanSee T P w q₂ := hsee hq₂_mem hq₂First
    -- The three vertices `q₀, q₁, q₂` are pairwise distinct because the three paths meet only at
    -- `w` and `w ∉ P` whereas `q₀, q₁, q₂ ∈ P`.
    have h01 : q₀ ≠ q₁ := by
      intro hEq; subst hEq
      have hqw := treePath_inter_singleton_of_mem hT hwr_u
        ((mem_support_treePath_symm hT).mp hq₀_mem) hq₁_mem
      exact hwF (hqw ▸ hq₀P)
    have h02 : q₀ ≠ q₂ := by
      intro hEq; subst hEq
      have hqw := treePath_inter_singleton_of_mem hT hwr_v
        ((mem_support_treePath_symm hT).mp hq₀_mem) hq₂_mem
      exact hwF (hqw ▸ hq₀P)
    have h12 : q₁ ≠ q₂ := by
      intro hEq; subst hEq
      have hqw := treePath_inter_singleton_of_mem hT hw_uv
        ((mem_support_treePath_symm hT).mp hq₁_mem) hq₂_mem
      exact hwF (hqw ▸ hq₁P)
    have hsub : ({q₀, q₁, q₂} : Finset V) ⊆ visiblePriceable T P w := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_visiblePriceable.mpr ⟨hq₀P, hsee₀⟩
      · exact mem_visiblePriceable.mpr ⟨hq₁P, hsee₁⟩
      · exact mem_visiblePriceable.mpr ⟨hq₂P, hsee₂⟩
    have h3 : 3 ≤ (visiblePriceable T P w).card := by
      have hcard : ({q₀, q₁, q₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      exact hcard ▸ Finset.card_le_card hsub
    have hle := hvis w hwF
    omega

end TreePathsAndLCA

/-! ### Equivalence Between `SimpleGraph.IsTree` and `RootedTree.IsRootingOf` -/

section RootedTreeBridge

variable {V : Type*}

private lemma nodup_verts_of_mem_children {r : V} {cs : List (RootedTree V)}
    (h : (RootedTree.node r cs).verts.Nodup) {c : RootedTree V} (hc : c ∈ cs) :
    c.verts.Nodup := by
  rw [RootedTree.verts_node, List.nodup_cons] at h
  have hcs := h.2
  clear h
  induction cs with
  | nil => cases hc
  | cons d rest ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hcs
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact hcs.1
    · exact ih hrest hcs.2.1

private lemma disjoint_children_verts {r : V} {cs : List (RootedTree V)}
    (h : (RootedTree.node r cs).verts.Nodup) {c₁ c₂ : RootedTree V}
    (hc₁ : c₁ ∈ cs) (hc₂ : c₂ ∈ cs) (hne : c₁ ≠ c₂) {v : V}
    (hv₁ : v ∈ c₁.verts) (hv₂ : v ∈ c₂.verts) : False := by
  rw [RootedTree.verts_node, List.nodup_cons] at h
  have hcs := h.2
  clear h
  induction cs with
  | nil => cases hc₁
  | cons d rest ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hcs
    rcases List.mem_cons.mp hc₁ with rfl | h1
    · rcases List.mem_cons.mp hc₂ with rfl | h2
      · exact hne rfl
      · exact hcs.2.2 v hv₁ v (List.mem_flatMap.mpr ⟨c₂, h2, hv₂⟩) rfl
    · rcases List.mem_cons.mp hc₂ with rfl | h2
      · exact hcs.2.2 v hv₂ v (List.mem_flatMap.mpr ⟨c₁, h1, hv₁⟩) rfl
      · exact ih h1 h2 hcs.2.1

private lemma exists_cut_of_adjRel (t : RootedTree V) (hnodup : t.verts.Nodup) :
    ∀ a b, t.AdjRel a b →
      ∃ S : Set V, a ∈ S ∧ b ∉ S ∧
        ∀ x y, t.AdjRel x y → s(x, y) ≠ s(a, b) → (x ∈ S ↔ y ∈ S) := by
  revert hnodup
  refine RootedTree.recOn' (P := fun t => t.verts.Nodup → ∀ a b, t.AdjRel a b →
      ∃ S : Set V, a ∈ S ∧ b ∉ S ∧
        ∀ x y, t.AdjRel x y → s(x, y) ≠ s(a, b) → (x ∈ S ↔ y ∈ S))
    (fun r cs ih hnodup a b hab => ?_) t
  have hrNotCs : r ∉ cs.flatMap RootedTree.verts := by
    rw [RootedTree.verts_node, List.nodup_cons] at hnodup; exact hnodup.1
  rw [RootedTree.adjRel_node_iff] at hab
  rcases hab with ⟨c, hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨c, hc, hsub⟩
  · -- Edge `{r, c.root}`: cut is `{v | v ∉ c.verts}`.
    have hrNotC : r ∉ c.verts := fun h => hrNotCs (List.mem_flatMap.mpr ⟨c, hc, h⟩)
    refine ⟨{v | v ∉ c.verts}, ha ▸ hrNotC,
      hb ▸ not_not.mpr (RootedTree.root_mem_verts c), fun x y hxy hne => ?_⟩
    rw [RootedTree.adjRel_node_iff] at hxy
    rcases hxy with ⟨d, hd, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨d, hd, hxy'⟩
    · rw [hx, hy]
      have hdc : d ≠ c := fun h => hne (by rw [hx, hy, ha, hb, h])
      have h2 : d.root ∉ c.verts := fun h =>
        disjoint_children_verts hnodup hd hc hdc (RootedTree.root_mem_verts d) h
      simp [hrNotC, h2]
    · rw [hx, hy]
      have hdc : d ≠ c := fun h => hne (by rw [hx, hy, ha, hb, h]; exact Sym2.eq_swap)
      have h2 : d.root ∉ c.verts := fun h =>
        disjoint_children_verts hnodup hd hc hdc (RootedTree.root_mem_verts d) h
      simp [hrNotC, h2]
    · obtain ⟨hx, hy⟩ := RootedTree.mem_verts_of_adjRel hxy'
      by_cases hdc : d = c
      · subst hdc; simp [hx, hy]
      · have hx' : x ∉ c.verts := fun h => disjoint_children_verts hnodup hd hc hdc hx h
        have hy' : y ∉ c.verts := fun h => disjoint_children_verts hnodup hd hc hdc hy h
        simp [hx', hy']
  · -- Edge `{c.root, r}`: cut is `{v | v ∈ c.verts}`.
    have hrNotC : r ∉ c.verts := fun h => hrNotCs (List.mem_flatMap.mpr ⟨c, hc, h⟩)
    refine ⟨{v | v ∈ c.verts}, ha ▸ RootedTree.root_mem_verts c,
      hb ▸ hrNotC, fun x y hxy hne => ?_⟩
    rw [RootedTree.adjRel_node_iff] at hxy
    rcases hxy with ⟨d, hd, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨d, hd, hxy'⟩
    · rw [hx, hy]
      have hdc : d ≠ c := fun h => hne (by rw [hx, hy, ha, hb, h]; exact Sym2.eq_swap)
      have h2 : d.root ∉ c.verts := fun h =>
        disjoint_children_verts hnodup hd hc hdc (RootedTree.root_mem_verts d) h
      simp [hrNotC, h2]
    · rw [hx, hy]
      have hdc : d ≠ c := fun h => hne (by rw [hx, hy, ha, hb, h])
      have h2 : d.root ∉ c.verts := fun h =>
        disjoint_children_verts hnodup hd hc hdc (RootedTree.root_mem_verts d) h
      simp [hrNotC, h2]
    · obtain ⟨hx, hy⟩ := RootedTree.mem_verts_of_adjRel hxy'
      by_cases hdc : d = c
      · subst hdc; simp [hx, hy]
      · have hx' : x ∉ c.verts := fun h => disjoint_children_verts hnodup hd hc hdc hx h
        have hy' : y ∉ c.verts := fun h => disjoint_children_verts hnodup hd hc hdc hy h
        simp [hx', hy']
  · -- Edge `{a, b}` inside child subtree `c`.
    have hrNotC : r ∉ c.verts := fun h => hrNotCs (List.mem_flatMap.mpr ⟨c, hc, h⟩)
    obtain ⟨S₀, haS₀, hbS₀, hpres₀⟩ := ih c hc (nodup_verts_of_mem_children hnodup hc) a b hsub
    obtain ⟨haC, hbC⟩ := RootedTree.mem_verts_of_adjRel hsub
    by_cases hrt : c.root ∈ S₀
    · refine ⟨{v | (v ∈ c.verts ∧ v ∈ S₀) ∨ v ∉ c.verts}, Or.inl ⟨haC, haS₀⟩,
        by simp [hbC, hbS₀], fun x y hxy hne => ?_⟩
      rw [RootedTree.adjRel_node_iff] at hxy
      rcases hxy with ⟨d, hd, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨d, hd, hxy'⟩
      · rw [hx, hy]
        by_cases hdc : d = c
        · subst hdc; simp [hrNotC, RootedTree.root_mem_verts d, hrt]
        · have h2 : d.root ∉ c.verts := fun h =>
            disjoint_children_verts hnodup hd hc hdc (RootedTree.root_mem_verts d) h
          simp [hrNotC, h2]
      · rw [hx, hy]
        by_cases hdc : d = c
        · subst hdc; simp [hrNotC, RootedTree.root_mem_verts d, hrt]
        · have h2 : d.root ∉ c.verts := fun h =>
            disjoint_children_verts hnodup hd hc hdc (RootedTree.root_mem_verts d) h
          simp [hrNotC, h2]
      · obtain ⟨hx, hy⟩ := RootedTree.mem_verts_of_adjRel hxy'
        by_cases hdc : d = c
        · subst hdc; simpa [hx, hy] using hpres₀ x y hxy' hne
        · have hx' : x ∉ c.verts := fun h => disjoint_children_verts hnodup hd hc hdc hx h
          have hy' : y ∉ c.verts := fun h => disjoint_children_verts hnodup hd hc hdc hy h
          simp [hx', hy']
    · refine ⟨{v | v ∈ c.verts ∧ v ∈ S₀}, ⟨haC, haS₀⟩, by simp [hbS₀], fun x y hxy hne => ?_⟩
      rw [RootedTree.adjRel_node_iff] at hxy
      rcases hxy with ⟨d, hd, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨d, hd, hxy'⟩
      · rw [hx, hy]
        by_cases hdc : d = c
        · subst hdc; simp [hrNotC, hrt]
        · have h2 : d.root ∉ c.verts := fun h =>
            disjoint_children_verts hnodup hd hc hdc (RootedTree.root_mem_verts d) h
          simp [hrNotC, h2]
      · rw [hx, hy]
        by_cases hdc : d = c
        · subst hdc; simp [hrNotC, hrt]
        · have h2 : d.root ∉ c.verts := fun h =>
            disjoint_children_verts hnodup hd hc hdc (RootedTree.root_mem_verts d) h
          simp [hrNotC, h2]
      · obtain ⟨hx, hy⟩ := RootedTree.mem_verts_of_adjRel hxy'
        by_cases hdc : d = c
        · subst hdc; simpa [hx, hy] using hpres₀ x y hxy' hne
        · have hx' : x ∉ c.verts := fun h => disjoint_children_verts hnodup hd hc hdc hx h
          have hy' : y ∉ c.verts := fun h => disjoint_children_verts hnodup hd hc hdc hy h
          simp [hx', hy']

/-- Every vertex in `t.verts` has a simple path from `t.root` using only vertices inside
`t.verts`. -/
theorem RootedTree.exists_path_in_verts {T : SimpleGraph V} :
    ∀ t : RootedTree V, (∀ a b, t.AdjRel a b → T.Adj a b) →
      ∀ v ∈ t.verts, ∃ p : T.Walk t.root v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ t.verts := by
  refine RootedTree.recOn' (P := fun t => (∀ a b, t.AdjRel a b → T.Adj a b) →
      ∀ v ∈ t.verts, ∃ p : T.Walk t.root v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ t.verts)
    (fun r cs ih hadj v hv => ?_)
  rw [RootedTree.root_node]
  rw [RootedTree.verts_node, List.mem_cons] at hv
  rcases hv with rfl | hv'
  · exact ⟨Walk.nil, Walk.IsPath.nil, fun x hx => by
      simp only [Walk.support_nil, List.mem_singleton] at hx
      rw [RootedTree.verts_node]
      exact hx ▸ List.mem_cons_self⟩
  · obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv'
    have hadj_c : ∀ a b, c.AdjRel a b → T.Adj a b := fun a b h =>
      hadj a b ((RootedTree.adjRel_node_iff r cs a b).mpr (Or.inr ⟨c, hc, h⟩))
    obtain ⟨q, hqPath, hqSub⟩ := ih c hc hadj_c v hvc
    have hrc : T.Adj r c.root := hadj r c.root
      ((RootedTree.adjRel_node_iff r cs r c.root).mpr (Or.inl ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩))
    by_cases hrq : r ∈ q.support
    · classical
      refine ⟨q.dropUntil r hrq, hqPath.dropUntil hrq, fun x hx => ?_⟩
      rw [RootedTree.verts_node]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc,
        hqSub x (Walk.support_dropUntil_subset_support q hrq hx)⟩)
    · refine ⟨Walk.cons hrc q, Walk.IsPath.cons hqPath hrq, fun x hx => ?_⟩
      rw [RootedTree.verts_node]
      simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hqSub x hx'⟩)

/-- Every graph faithfully rooted by a `RootedTree V` is a tree (`SimpleGraph.IsTree`). -/
theorem RootedTree.IsRootingOf.isTree {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) : T.IsTree := by
  have : Nonempty V := ⟨t.root⟩
  refine ⟨SimpleGraph.Connected.mk fun u v => ?_, ?_⟩
  · obtain ⟨pu, _, _⟩ := RootedTree.exists_path_in_verts t (fun a b h => (ht.adj_iff a b).mp h)
      u (ht.mem_all u)
    obtain ⟨pv, _, _⟩ := RootedTree.exists_path_in_verts t (fun a b h => (ht.adj_iff a b).mp h)
      v (ht.mem_all v)
    exact pu.reverse.reachable.trans pv.reachable
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro a b hab
    obtain ⟨S, haS, hbS, hpres⟩ := exists_cut_of_adjRel t ht.nodup a b ((ht.adj_iff a b).mpr hab)
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨w⟩
    have hstay : ∀ {x y : V} (p : (T.deleteEdges {s(a, b)}).Walk x y), x ∈ S → y ∈ S := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons u v z huv _ ih =>
        intro huS
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huv
        exact ih ((hpres u v ((ht.adj_iff u v).mpr huv.1) huv.2).mp huS)
    exact hbS (hstay w haS)

/-- Children of `u` in a finite tree `T` rooted at `r`. -/
private noncomputable def treeChildren [Fintype V] (T : SimpleGraph V) (r u : V) : List V :=
  let _ := Classical.decPred fun v : V => T.Adj u v ∧ T.dist r v = T.dist r u + 1
  (Finset.univ.filter fun v => T.Adj u v ∧ T.dist r v = T.dist r u + 1).toList

private lemma mem_treeChildren [Fintype V] {T : SimpleGraph V} {r u c : V} :
    c ∈ treeChildren T r u ↔ T.Adj u c ∧ T.dist r c = T.dist r u + 1 := by
  classical
  simp [treeChildren]

private lemma nodup_treeChildren [Fintype V] (T : SimpleGraph V) (r u : V) :
    (treeChildren T r u).Nodup :=
  Finset.nodup_toList _

/-- Construct a `RootedTree V` rooting a finite tree `T` at any vertex `r : V`. -/
private noncomputable def ofIsTreeAux [Fintype V] {T : SimpleGraph V}
    (r : V) : ℕ → V → RootedTree V
  | 0, u => .node u []
  | fuel + 1, u => .node u ((treeChildren T r u).map (ofIsTreeAux (T := T) r fuel))

/-- Root a finite tree `T` at any vertex `r : V`, returning a `RootedTree V`. -/
noncomputable def RootedTree.ofIsTree [Fintype V] {T : SimpleGraph V}
    (_hT : T.IsTree) (r : V) : RootedTree V :=
  ofIsTreeAux (T := T) r (Fintype.card V) r

theorem RootedTree.root_ofIsTree [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : (RootedTree.ofIsTree hT r).root = r := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  cases h : Fintype.card V with
  | zero => omega
  | succ k => simp [RootedTree.ofIsTree, h, ofIsTreeAux]

/-- In a tree `T`, the distance `T.dist r v` equals the length of `treePath hT r v`. -/
private lemma treePath_length_eq_dist {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    (treePath hT r v).1.length = T.dist r v := by
  classical
  have hreach : T.Reachable r v := hT.connected r v
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  apply le_antisymm
  · rw [treePath_eq_of_isPath hT p.bypass p.bypass_isPath, ← hp]
    exact Walk.length_bypass_le_length p
  · exact SimpleGraph.dist_le (treePath hT r v).1

/-- In a tree `T` rooted at `r`, `T.Adj u v ∧ T.dist r v = T.dist r u + 1` iff `u` is the
immediate parent of `v` (i.e., `u` is adjacent to `v` and an ancestor of `v`). -/
private lemma isChild_iff_dist {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    (T.Adj u v ∧ T.dist r v = T.dist r u + 1) ↔ (T.Adj u v ∧ IsAncestor T r u v) := by
  constructor
  · rintro ⟨hadj, hdist⟩
    refine ⟨hadj, ?_⟩
    rw [isAncestor_iff_mem_treePath hT]
    by_contra huNot
    have hvNot : v ∉ (treePath hT r u).1.support := by
      intro hv
      have h1 := treePath_append_of_mem hT hv
      have hle : (treePath hT r v).1.length ≤ (treePath hT r u).1.length := by
        rw [← h1, Walk.length_append]; omega
      rw [treePath_length_eq_dist hT, treePath_length_eq_dist hT] at hle
      omega
    have hpath := (treePath hT r u).2.concat hvNot hadj
    have hEq := treePath_eq_of_isPath hT _ hpath
    exact huNot (hEq ▸ Walk.support_subset_support_concat _ _ (Walk.end_mem_support _))
  · rintro ⟨hadj, hanc⟩
    refine ⟨hadj, ?_⟩
    have hu := (isAncestor_iff_mem_treePath hT).mp hanc
    have hconcat := hT.isAcyclic.path_concat (treePath hT r u).2 (treePath hT r v).2 hadj hu
    rw [← treePath_length_eq_dist hT, ← treePath_length_eq_dist hT, hconcat, Walk.length_concat]

private lemma ofIsTreeAux_spec [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) : ∀ fuel u, T.dist r u + fuel ≥ Fintype.card V →
      (ofIsTreeAux (T := T) r fuel u).root = u ∧
      (ofIsTreeAux (T := T) r fuel u).verts.Nodup ∧
      (∀ v, v ∈ (ofIsTreeAux (T := T) r fuel u).verts ↔ IsAncestor T r u v) ∧
      (∀ a b, (ofIsTreeAux (T := T) r fuel u).AdjRel a b ↔
        T.Adj a b ∧ IsAncestor T r u a ∧ IsAncestor T r u b) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hfuel
    exfalso
    have hlt : (treePath hT r u).1.length < Fintype.card V := by
      have hnd := (treePath hT r u).2.support_nodup
      have hle := hnd.length_le_card
      rw [Walk.length_support] at hle
      omega
    rw [treePath_length_eq_dist hT] at hlt
    omega
  | succ k ih =>
    intro u hfuel
    set ch := treeChildren T r u
    have hch_mem : ∀ c, c ∈ ch ↔ T.Adj u c ∧ T.dist r c = T.dist r u + 1 := fun _ =>
      mem_treeChildren
    have hch_nodup : ch.Nodup := nodup_treeChildren T r u
    have hchild : ∀ c ∈ ch,
        (ofIsTreeAux (T := T) r k c).root = c ∧
        (ofIsTreeAux (T := T) r k c).verts.Nodup ∧
        (∀ v, v ∈ (ofIsTreeAux (T := T) r k c).verts ↔ IsAncestor T r c v) ∧
        (∀ a b, (ofIsTreeAux (T := T) r k c).AdjRel a b ↔
          T.Adj a b ∧ IsAncestor T r c a ∧ IsAncestor T r c b) := fun c hc =>
      ih c (by have := (hch_mem c).mp hc; omega)
    -- Every strict descendant `v` of `u` descends from a unique child `c ∈ ch`.
    have hdesc_child : ∀ v, IsAncestor T r u v → v ≠ u →
        ∃ c ∈ ch, IsAncestor T r c v := by
      intro v huv hne
      have hu_mem := (isAncestor_iff_mem_treePath hT).mp huv
      have hne_nil : ¬(treePath hT u v).1.Nil := Walk.not_nil_of_ne hne.symm
      set c := (treePath hT u v).1.snd
      have hadj : T.Adj u c := (treePath hT u v).1.adj_snd hne_nil
      have hc_uv : c ∈ (treePath hT u v).1.support := by
        dsimp only [c]
        cases h : (treePath hT u v).1 with
        | nil => simp [Walk.snd]
        | cons _ rest => simp [Walk.snd, Walk.start_mem_support]
      have huc : IsAncestor T r u c := by
        rw [isAncestor_iff_mem_treePath hT]
        have hpath : ((treePath hT r u).1.append (Walk.cons hadj Walk.nil)).IsPath := by
          refine isPath_append_of_inter_eq (treePath hT r u).2
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])) fun x hx1 hx2 => ?_
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hx2
          rcases hx2 with rfl | rfl
          · rfl
          · exact treePath_inter_singleton_of_mem hT hu_mem hx1 hc_uv
        rw [treePath_eq_of_isPath hT _ hpath, Walk.mem_support_append_iff]
        exact Or.inl (Walk.end_mem_support _)
      have hc_mem : c ∈ ch := (hch_mem c).mpr ((isChild_iff_dist hT).mpr ⟨hadj, huc⟩)
      have hcv : IsAncestor T r c v := by
        rw [isAncestor_iff_mem_treePath hT, ← treePath_append_of_mem hT hu_mem,
          Walk.mem_support_append_iff]
        exact Or.inr hc_uv
      exact ⟨c, hc_mem, hcv⟩
    -- Distinct children have disjoint descendant sets.
    have hdisj_ch : ∀ {c₁ c₂ v : V}, c₁ ∈ ch → c₂ ∈ ch →
        IsAncestor T r c₁ v → IsAncestor T r c₂ v → c₁ = c₂ := by
      intro c₁ c₂ v hc₁ hc₂ h1 h2
      rcases isAncestor_total_of_ancestors hT h1 h2 with h12 | h21
      · have hd1 := ((hch_mem c₁).mp hc₁).2
        have hd2 := ((hch_mem c₂).mp hc₂).2
        have h12' := (isAncestor_iff_mem_treePath hT).mp h12
        have happ := treePath_append_of_mem hT h12'
        have hlen : (treePath hT r c₁).1.length + (treePath hT c₁ c₂).1.length =
            (treePath hT r c₂).1.length := by rw [← Walk.length_append, happ]
        rw [treePath_length_eq_dist hT r c₁, treePath_length_eq_dist hT r c₂] at hlen
        have hzero : (treePath hT c₁ c₂).1.length = 0 := by omega
        exact Walk.eq_of_length_eq_zero hzero
      · have hd1 := ((hch_mem c₁).mp hc₁).2
        have hd2 := ((hch_mem c₂).mp hc₂).2
        have h21' := (isAncestor_iff_mem_treePath hT).mp h21
        have happ := treePath_append_of_mem hT h21'
        have hlen : (treePath hT r c₂).1.length + (treePath hT c₂ c₁).1.length =
            (treePath hT r c₁).1.length := by rw [← Walk.length_append, happ]
        rw [treePath_length_eq_dist hT r c₂, treePath_length_eq_dist hT r c₁] at hlen
        have hzero : (treePath hT c₂ c₁).1.length = 0 := by omega
        exact (Walk.eq_of_length_eq_zero hzero).symm
    have hverts_iff : ∀ v, v ∈ (ofIsTreeAux (T := T) r (k + 1) u).verts ↔ IsAncestor T r u v := by
      intro v
      simp only [ofIsTreeAux, RootedTree.verts_node, List.mem_cons, List.mem_flatMap, List.mem_map]
      constructor
      · rintro (rfl | ⟨_, ⟨c, hc, rfl⟩, hv⟩)
        · exact isAncestor_refl T r v
        · exact isAncestor_trans hT ((isChild_iff_dist hT).mp ((hch_mem c).mp hc)).2
            (((hchild c hc).2.2.1 v).mp hv)
      · intro huv
        by_cases hvu : v = u
        · exact Or.inl hvu
        · obtain ⟨c, hc, hcv⟩ := hdesc_child v huv hvu
          refine Or.inr ⟨ofIsTreeAux (T := T) r k c, ⟨c, hc, rfl⟩,
            ((hchild c hc).2.2.1 v).mpr hcv⟩
    refine ⟨by simp [ofIsTreeAux], ?_, hverts_iff, ?_⟩
    · -- `Nodup` of vertex list.
      simp only [ofIsTreeAux, RootedTree.verts_node, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hu_in
        obtain ⟨_, ⟨c, hc, rfl⟩, huc⟩ := by
          simpa only [List.mem_flatMap, List.mem_map] using hu_in
        have hcu : IsAncestor T r c u := ((hchild c hc).2.2.1 u).mp huc
        have huc' : IsAncestor T r u c := ((isChild_iff_dist hT).mp ((hch_mem c).mp hc)).2
        have hEq := isAncestor_antisymm hT huc' hcu
        exact ((hch_mem c).mp hc).1.ne hEq
      · -- Pairwise disjoint `verts` across `ch`.
        have hlist : ∀ l : List V, l.Nodup → (∀ c ∈ l, c ∈ ch) →
            ((l.map (ofIsTreeAux (T := T) r k)).flatMap RootedTree.verts).Nodup := by
          intro l hl hsub
          induction l with
          | nil => simp
          | cons c rest ihrest =>
            obtain ⟨hcNot, hrestN⟩ := List.nodup_cons.mp hl
            have hcCh := hsub c List.mem_cons_self
            simp only [List.map_cons, List.flatMap_cons, List.nodup_append]
            refine ⟨(hchild c hcCh).2.1,
              ihrest hrestN fun x hx => hsub x (List.mem_cons_of_mem _ hx),
              fun x hx1 y hy2 hxy => ?_⟩
            subst hxy
            obtain ⟨_, ⟨c', hc'rest, rfl⟩, hx2⟩ := by
              simpa only [List.mem_flatMap, List.mem_map] using hy2
            have hc'Ch := hsub c' (List.mem_cons_of_mem _ hc'rest)
            have hEq := hdisj_ch hcCh hc'Ch (((hchild c hcCh).2.2.1 x).mp hx1)
              (((hchild c' hc'Ch).2.2.1 x).mp hx2)
            exact hcNot (hEq ▸ hc'rest)
        exact hlist ch hch_nodup fun _ h => h
    · -- `AdjRel` matches `T.Adj` restricted to descendants of `u`.
      intro a b
      simp only [ofIsTreeAux, RootedTree.adjRel_node_iff, List.mem_map]
      constructor
      · rintro (⟨_, ⟨c, hc, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨c, hc, rfl⟩, hab⟩)
        · rw [(hchild c hc).1]
          have h1 := (isChild_iff_dist hT).mp ((hch_mem c).mp hc)
          exact ⟨h1.1, isAncestor_refl T r _, h1.2⟩
        · rw [(hchild c hc).1]
          have h1 := (isChild_iff_dist hT).mp ((hch_mem c).mp hc)
          exact ⟨h1.1.symm, h1.2, isAncestor_refl T r _⟩
        · obtain ⟨hadj, hca, hcb⟩ := ((hchild c hc).2.2.2 a b).mp hab
          have huc := ((isChild_iff_dist hT).mp ((hch_mem c).mp hc)).2
          exact ⟨hadj, isAncestor_trans hT huc hca, isAncestor_trans hT huc hcb⟩
      · rintro ⟨hadj, hua, hub⟩
        by_cases hau : a = u
        · subst hau
          have hbu : b ≠ a := hadj.ne.symm
          have hb_ch : b ∈ ch := (hch_mem b).mpr ((isChild_iff_dist hT).mpr ⟨hadj, hub⟩)
          exact Or.inl ⟨ofIsTreeAux (T := T) r k b, ⟨b, hb_ch, rfl⟩,
            Or.inl ⟨rfl, (hchild b hb_ch).1.symm⟩⟩
        · by_cases hbu : b = u
          · subst hbu
            have ha_ch : a ∈ ch := (hch_mem a).mpr ((isChild_iff_dist hT).mpr ⟨hadj.symm, hua⟩)
            exact Or.inl ⟨ofIsTreeAux (T := T) r k a, ⟨a, ha_ch, rfl⟩,
              Or.inr ⟨(hchild a ha_ch).1.symm, rfl⟩⟩
          · obtain ⟨c₁, hc₁, hca⟩ := hdesc_child a hua hau
            obtain ⟨c₂, hc₂, hcb⟩ := hdesc_child b hub hbu
            -- Since `T.Adj a b`, one of `a, b` is the parent of the other, so `c₁ = c₂`.
            have hcEq : c₁ = c₂ := by
              rcases hT.dist_eq_dist_add_one_of_adj r hadj with hd | hd
              · have hba : IsAncestor T r b a := ((isChild_iff_dist hT).mp ⟨hadj.symm, hd⟩).2
                exact hdisj_ch hc₁ hc₂ hca (isAncestor_trans hT hcb hba)
              · have hab' : IsAncestor T r a b := ((isChild_iff_dist hT).mp ⟨hadj, hd⟩).2
                exact hdisj_ch hc₁ hc₂ (isAncestor_trans hT hca hab') hcb
            subst hcEq
            exact Or.inr ⟨ofIsTreeAux (T := T) r k c₁, ⟨c₁, hc₁, rfl⟩,
              ((hchild c₁ hc₁).2.2.2 a b).mpr ⟨hadj, hca, hcb⟩⟩

theorem RootedTree.isRootingOf_ofIsTree [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : (RootedTree.ofIsTree hT r).IsRootingOf T := by
  have hspec := ofIsTreeAux_spec hT r (Fintype.card V) r (by simp)
  exact ⟨hspec.2.1, fun v => (hspec.2.2.1 v).mpr (isAncestor_root T r v), fun a b => by
    dsimp only [RootedTree.ofIsTree]
    rw [hspec.2.2.2 a b]
    simp [isAncestor_root]⟩

end RootedTreeBridge

/-! ### Commitment Splitting and Section 3.1 Tree DP Recurrences -/

section Section31Decompositions

variable {V : Type*}

/-- Branching a commitment at an uncommitted vertex `v` takes the maximum over Yes and No
commitments at `v` (used in Equations (3) and (5), lines 809 and 832 of `arXiv:2607.16078`). -/
theorem optRev_eq_max_insertYes_insertNo [DecidableEq V] (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (C : Commitment V) {v : V} (hvY : v ∉ C.yes) (hvN : v ∉ C.no) :
    optRev G P w C =
      max (optRev G P w (C.insertYes v hvN)) (optRev G P w (C.insertNo v hvY)) := by
  apply le_antisymm
  · rw [optRev_le_iff]
    intro p hp
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hp.exists_witness
    by_cases hvX : v ∈ X
    · refine (le_optRev_of_isFeasible (C := C.insertYes v hvN) ?_).trans (le_max_left _ _)
      refine isFeasiblePricing_of_witness hMin hFin hSell ?_
      rw [Commitment.satisfies_iff] at hSat ⊢
      simp only [Commitment.insertYes_yes, Commitment.insertYes_no]
      exact ⟨Finset.insert_subset hvX hSat.1, hSat.2⟩
    · refine (le_optRev_of_isFeasible (C := C.insertNo v hvY) ?_).trans (le_max_right _ _)
      refine isFeasiblePricing_of_witness hMin hFin hSell ?_
      rw [Commitment.satisfies_iff] at hSat ⊢
      simp only [Commitment.insertNo_yes, Commitment.insertNo_no]
      exact ⟨hSat.1, Finset.disjoint_insert_left.mpr ⟨hvX, hSat.2⟩⟩
  · refine max_le ?_ ?_
    · rw [optRev_le_iff]
      intro p hp
      obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hp.exists_witness
      refine le_optRev_of_isFeasible (isFeasiblePricing_of_witness hMin hFin hSell ?_)
      rw [Commitment.satisfies_iff] at hSat ⊢
      simp only [Commitment.insertYes_yes, Commitment.insertYes_no] at hSat
      exact ⟨(Finset.subset_insert v C.yes).trans hSat.1, hSat.2⟩
    · rw [optRev_le_iff]
      intro p hp
      obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hp.exists_witness
      refine le_optRev_of_isFeasible (isFeasiblePricing_of_witness hMin hFin hSell ?_)
      rw [Commitment.satisfies_iff] at hSat ⊢
      simp only [Commitment.insertNo_yes, Commitment.insertNo_no] at hSat
      exact ⟨hSat.1, hSat.2.mono_left (Finset.subset_insert v C.no)⟩

/-- **Root maximality (line 832 of `arXiv:2607.16078`)**:
`opt(G, w) = max (opt(G, w, {r})) (opt(G, w, {r̄}))`. -/
theorem optRev_root_eq_max [DecidableEq V] (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (r : V) :
    optRev G P w Commitment.empty =
      max (optRev G P w (Commitment.singletonYes r))
          (optRev G P w (Commitment.singletonNo r)) := by
  have h := optRev_eq_max_insertYes_insertNo G P w Commitment.empty (v := r) (by simp) (by simp)
  have hY : Commitment.empty.insertYes r (by simp) = Commitment.singletonYes r := by
    ext x <;> simp
  have hN : Commitment.empty.insertNo r (by simp) = Commitment.singletonNo r := by
    ext x <;> simp
  rw [hY, hN] at h
  exact h

/-- Extend commitment `C` by committing a subset `S` to Yes on `A ⊆ S` and No on `S \ A`. -/
def extendCommitmentOn [DecidableEq V] (C : Commitment V) (S A : Finset V)
    (hY : Disjoint C.yes S) (hN : Disjoint C.no S) : Commitment V where
  yes := C.yes ∪ (A ∩ S)
  no := C.no ∪ (S \ A)
  disjoint := by
    rw [Finset.disjoint_left]
    intro x hxY hxN
    rcases Finset.mem_union.mp hxY with h1 | h1
    · rcases Finset.mem_union.mp hxN with h2 | h2
      · exact Finset.disjoint_left.mp C.disjoint h1 h2
      · exact Finset.disjoint_left.mp hY h1 (Finset.mem_sdiff.mp h2).1
    · rcases Finset.mem_union.mp hxN with h2 | h2
      · exact Finset.disjoint_left.mp hN h2 (Finset.mem_inter.mp h1).2
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1

theorem optRev_eq_iSup_commitments_on [DecidableEq V] (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (C : Commitment V) (S : Finset V)
    (hY : Disjoint C.yes S) (hN : Disjoint C.no S) :
    optRev G P w C =
      ⨆ (A : Finset V) (_ : A ⊆ S), optRev G P w (extendCommitmentOn C S A hY hN) := by
  apply le_antisymm
  · rw [optRev_le_iff]
    intro p hp
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hp.exists_witness
    refine le_iSup₂_of_le (X ∩ S) Finset.inter_subset_right ?_
    refine le_optRev_of_isFeasible (isFeasiblePricing_of_witness hMin hFin hSell ?_)
    rw [Commitment.satisfies_iff] at hSat ⊢
    refine ⟨Finset.union_subset hSat.1 ?_, Finset.disjoint_union_left.mpr ⟨hSat.2, ?_⟩⟩
    · intro x hx
      exact (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
    · rw [Finset.disjoint_left]
      intro x hx hxX
      have h1 := Finset.mem_sdiff.mp hx
      exact h1.2 (Finset.mem_inter.mpr ⟨hxX, h1.1⟩)
  · refine iSup₂_le fun A _ => ?_
    rw [optRev_le_iff]
    intro p hp
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hp.exists_witness
    refine le_optRev_of_isFeasible (isFeasiblePricing_of_witness hMin hFin hSell ?_)
    rw [Commitment.satisfies_iff] at hSat ⊢
    exact ⟨Finset.subset_union_left.trans hSat.1, hSat.2.mono_left Finset.subset_union_left⟩

/-- Subtree vertex set `V(T_u)` of `u` and all its descendants in `(T, r)`. -/
noncomputable def subtreeVerts [Fintype V] (T : SimpleGraph V) (r u : V) : Finset V :=
  let _ := Classical.decPred (IsAncestor T r u)
  Finset.univ.filter (IsAncestor T r u)

theorem mem_subtreeVerts [Fintype V] {T : SimpleGraph V} {r u v : V} :
    v ∈ subtreeVerts T r u ↔ IsAncestor T r u v := by
  classical
  simp [subtreeVerts]

/-- Base component `T_u^0` (Section 3.1, line 773): `u` together with those fixed-price
descendants of `u` that see `u` and no other priceable vertex. -/
noncomputable def baseCompVerts [Fintype V] (T : SimpleGraph V) (P : Finset V) (r u : V) :
    Finset V :=
  let _ := Classical.decPred fun v =>
    v = u ∨ (IsAncestor T r u v ∧ v ∉ P ∧ CanSee T P v u ∧
      ∀ p ∈ P, CanSee T P v p → p = u)
  Finset.univ.filter fun v =>
    v = u ∨ (IsAncestor T r u v ∧ v ∉ P ∧ CanSee T P v u ∧
      ∀ p ∈ P, CanSee T P v p → p = u)

/-- Branch `T_u^i` (Section 3.1, line 778): `u` together with child `u_i` and all descendants of
`u_i`. -/
noncomputable def branchVerts [Fintype V] [DecidableEq V] (T : SimpleGraph V) (r u u_i : V) :
    Finset V :=
  insert u (subtreeVerts T r u_i)

/-- Visibility component `T_{u, V_i}` (Section 3.1, lines 782 & 840–847): the vertices of
`branchVerts T r u u_i` that can see `u` (i.e., `u`, the fixed-price vertices above `V_i`, and the
first priceable vertices `V_i` encountered below `u_i`). -/
noncomputable def visCompVerts [Fintype V] [DecidableEq V] (T : SimpleGraph V) (P : Finset V)
    (r u u_i : V) : Finset V :=
  let _ := Classical.decPred (CanSee T P u)
  (branchVerts T r u u_i).filter (CanSee T P u)

/-- The set `V_i` of priceable vertices (other than `u`) visible from `u` inside branch `T_u^i`. -/
noncomputable def branchPriceableBorder [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (P : Finset V) (r u u_i : V) : Finset V :=
  (visCompVerts T P r u u_i ∩ P).erase u

/-- In a tree `T`, a vertex `v` in `branchVerts T r u u_i` sees `u` iff `v` is not a strict
descendant of any priceable vertex in `subtreeVerts T r u_i`. -/
theorem mem_visCompVerts_iff [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {P : Finset V} {r u u_i v : V} (hadj : T.Adj u u_i) (hanc : IsAncestor T r u u_i)
    (hv : v ∈ branchVerts T r u u_i) :
    v ∈ visCompVerts T P r u u_i ↔
      ∀ p ∈ P, p ≠ u → p ≠ v → IsAncestor T r u_i p → ¬IsAncestor T r p v := by
  classical
  simp only [visCompVerts, Finset.mem_filter, hv, true_and, canSee_iff_treePath hT]
  have hru_i := (isAncestor_iff_mem_treePath hT).mp hanc
  constructor
  · intro hsee p hpP hpu hpv huip hpv_anc
    -- Since `u_i` is a child of `u`, `p` lies on `u → v` (as `u` is ancestor of `p`, `p` of `v`).
    have hup : IsAncestor T r u p := isAncestor_trans hT hanc huip
    have huv : IsAncestor T r u v := isAncestor_trans hT hup hpv_anc
    have hp_uv : p ∈ (treePath hT u v).1.support := by
      have h1 := (isAncestor_iff_mem_treePath hT).mp huv
      have h2 := (isAncestor_iff_mem_treePath hT).mp hup
      have h3 := (isAncestor_iff_mem_treePath hT).mp hpv_anc
      rw [← treePath_append_of_mem hT h1, Walk.mem_support_append_iff] at h3
      rcases h3 with hp_ru | hp_uv
      · exact absurd (isAncestor_antisymm hT hup ((isAncestor_iff_mem_treePath hT).mpr hp_ru)).symm
          hpu
      · exact hp_uv
    exact hsee p hp_uv hpu hpv hpP
  · intro hno x hx hxu hxv hxP
    have hvu : v ≠ u := by
      intro hEq; subst hEq
      rw [treePath_self hT, Walk.support_nil, List.mem_singleton] at hx
      exact hxu hx
    have huiv : IsAncestor T r u_i v := by
      rcases Finset.mem_insert.mp hv with rfl | hsub
      · exact absurd rfl hvu
      · exact mem_subtreeVerts.mp hsub
    have huv : IsAncestor T r u v := isAncestor_trans hT hanc huiv
    -- Since `x ∈ (u → v)` and `x ≠ u`, `x` is a descendant of `u_i` and an ancestor of `v`.
    have hpath_uv : (treePath hT u v).1 = Walk.cons hadj (treePath hT u_i v).1 := by
      have huNot : u ∉ (treePath hT u_i v).1.support := by
        intro huIn
        have hEq := treePath_inter_singleton_of_mem hT
          ((isAncestor_iff_mem_treePath hT).mp huiv) hru_i huIn
        exact hadj.ne hEq
      have hcons : (Walk.cons hadj (treePath hT u_i v).1).IsPath :=
        Walk.IsPath.cons (treePath hT u_i v).2 huNot
      exact treePath_eq_of_isPath hT _ hcons
    rw [hpath_uv, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hxu rfl
    · have huix : IsAncestor T r u_i x := by
        have h1 := (isAncestor_iff_mem_treePath hT).mp huiv
        have hpath : ((treePath hT r u_i).1.append (treePath hT u_i x).1).IsPath := by
          refine isPath_append_of_inter_eq (treePath hT r u_i).2 (treePath hT u_i x).2
            fun y hy1 hy2 => ?_
          have hy2' : y ∈ (treePath hT u_i v).1.support := by
            rw [← treePath_append_of_mem hT hx', Walk.mem_support_append_iff]; exact Or.inl hy2
          exact treePath_inter_singleton_of_mem hT h1 hy1 hy2'
        rw [isAncestor_iff_mem_treePath hT, treePath_eq_of_isPath hT _ hpath,
          Walk.mem_support_append_iff]
        exact Or.inl (Walk.end_mem_support _)
      have hxv_anc : IsAncestor T r x v := by
        rw [isAncestor_iff_mem_treePath hT,
          ← treePath_append_of_mem hT ((isAncestor_iff_mem_treePath hT).mp huiv),
          Walk.mem_support_append_iff]
        exact Or.inr hx'
      exact hno x hxP hxu hxv huix hxv_anc

/-- **Section 3.1 Split at `u` (line 805 of `arXiv:2607.16078`)**:
given a tree `T` rooted at `r` and any split of `T_u` at priceable vertex `u ∈ P` into parts
`parts : ι → Finset V` (such as `T_u^0` and the branches `T_u^1, …, T_u^d`),
`opt(T_u, w, u^?) = ∑ i, opt(T_u^i, w, u^?)`. -/
theorem optRev_subtree_eq_sum_branches [Finite V] [DecidableEq V] {ι : Type*} [Fintype ι]
    {T : SimpleGraph V} (hT : T.IsTree) {P : Finset V} {u : V} (huP : u ∈ P)
    {parts : ι → Finset V} (hS : IsSplitAt T u parts) (w : V → ℝ≥0) (C : Commitment V)
    (hCu : C.HasAt u) :
    optRev T P w C =
      ∑ i : ι, optRev (inducedSubgraph T (parts i)) (restrictFinset (parts i) P)
        (fun x => w x.1) (C.restrictSub (parts i)) :=
  optRev_split_at_priceable hT.isBipartite hS P w C huP hCu

/-- **Section 3.1 LCA-Tree Branch Split at `v_i` (lines 809–817 of `arXiv:2607.16078`)**:
when `T_u^i` splits at priceable vertex `v_i ∈ P` (`v_i ≠ u`) into `T_{u, v_i}` and `T_{v_i}`,
`opt(T_u^i, w, C) = max_{v_i^? ∈ {v_i, v̄_i}} (opt(T_{u, v_i}, w, C ∪ {v_i^?}) +
opt(T_{v_i}, w, C ∪ {v_i^?}))`. -/
theorem optRev_branch_lca_eq_max [Finite V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {P : Finset V} {v_i : V} (hvP : v_i ∈ P) {topPart botPart : Finset V}
    (hS : IsSplitAt T v_i (fun b : Bool => if b then topPart else botPart))
    (w : V → ℝ≥0) (C : Commitment V) (hvY : v_i ∉ C.yes) (hvN : v_i ∉ C.no) :
    optRev T P w C =
      max
        (optRev (inducedSubgraph T topPart) (restrictFinset topPart P) (fun x => w x.1)
            ((C.insertYes v_i hvN).restrictSub topPart) +
         optRev (inducedSubgraph T botPart) (restrictFinset botPart P) (fun x => w x.1)
            ((C.insertYes v_i hvN).restrictSub botPart))
        (optRev (inducedSubgraph T topPart) (restrictFinset topPart P) (fun x => w x.1)
            ((C.insertNo v_i hvY).restrictSub topPart) +
         optRev (inducedSubgraph T botPart) (restrictFinset botPart P) (fun x => w x.1)
            ((C.insertNo v_i hvY).restrictSub botPart)) := by
  rw [optRev_eq_max_insertYes_insertNo T P w C hvY hvN]
  have hYes : (C.insertYes v_i hvN).HasAt v_i :=
    Commitment.hasAt_iff.mpr (Or.inl (by simp))
  have hNo : (C.insertNo v_i hvY).HasAt v_i :=
    Commitment.hasAt_iff.mpr (Or.inr (by simp))
  rw [optRev_split_at_priceable hT.isBipartite hS P w (C.insertYes v_i hvN) hvP hYes,
    optRev_split_at_priceable hT.isBipartite hS P w (C.insertNo v_i hvY) hvP hNo]
  simp

/-- **Section 3.1 General Visibility-`k` Branch Recurrence (lines 842–847 of `arXiv:2607.16078`)**:
branching over all `2^{|V_i|}` commitments `A ⊆ V_i` on the visible priceable frontier `V_i` of
branch `T_u^i`. -/
theorem optRev_branch_vis_eq_iSup [DecidableEq V] (T : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (C : Commitment V) (Vi : Finset V)
    (hY : Disjoint C.yes Vi) (hN : Disjoint C.no Vi) :
    optRev T P w C =
      ⨆ (A : Finset V) (_ : A ⊆ Vi), optRev T P w (extendCommitmentOn C Vi A hY hN) :=
  optRev_eq_iSup_commitments_on T P w C Vi hY hN

/-- Iterated splitting at a finite set of priceable cut vertices `Vi ⊆ P` (used in the
visibility-`k` DP to decouple `T_{u, V_i}` from the subtrees `{T_v}_{v ∈ V_i}`). -/
theorem optRev_split_iterated_priceable [Finite V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {P : Finset V} (w : V → ℝ≥0) (C : Commitment V)
    {v : V} (hvP : v ∈ P) (hCv : C.HasAt v) {restPart subPart : Finset V}
    (hS : IsSplitAt T v (fun b : Bool => if b then restPart else subPart)) :
    optRev T P w C =
      optRev (inducedSubgraph T restPart) (restrictFinset restPart P) (fun x => w x.1)
        (C.restrictSub restPart) +
      optRev (inducedSubgraph T subPart) (restrictFinset subPart P) (fun x => w x.1)
        (C.restrictSub subPart) := by
  rw [optRev_split_at_priceable hT.isBipartite hS P w C hvP hCv]
  simp

end Section31Decompositions

end Papers.arxiv_2607_16078
