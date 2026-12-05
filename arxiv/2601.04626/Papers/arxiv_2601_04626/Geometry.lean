module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Using
   Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs",
   arXiv:2601.04626, https://arxiv.org/abs/2601.04626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
public import Papers.arxiv_2601_04626.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Segment Geometry and Nice Preprocessing for RDV Representations

This module formalizes Subsections 2.1 and 2.2 (`main.tex:269-462`, Appendix `main.tex:900-910`)
of Biedl and Gokhale (`arXiv:2601.04626`):

- **Ordered rooted trees and coordinates (`OrderedChildren`, `subtreeLeaves`, `xCoord`,
  `xMaxCoord`, `yCoord`)**: fixing an arbitrary order of children at each node yields a
  left-to-right leaf enumeration `L_0, ..., L_{ℓ-1}` in which every node's leaf descendants form a
  contiguous interval `[x(ν), xMax(ν)]`.
- **Segment definitions (`horizSeg`, `vertSeg`, `main.tex:283-299`)** and the geometric adjacency
  characterization **Theorem `thm:RDVgeometric`** (`thm_RDVgeometric`, `main.tex:303-307`).
- **Lemma `lem:nice`** (`lem_nice`, `main.tex:315-319`, `322-324`, `907-910`): converting any finite
  RDV representation `(T, t, b)` into a nice RDV representation `(T', t', b')` of size
  `|T'| ≤ |T| + 2n` where all top nodes are distinct and non-leaves and all bottom nodes are
  distinct leaves, together with pairwise segment disjointness (`horizSeg_disjoint_of_isNice`,
  `vertSeg_disjoint_of_isNice`, `main.tex:461`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04626

universe u v

/-! ### 1. Ordered Rooted Trees, Leaf Enumeration, and Node Coordinates (`main.tex:273-280`) -/

section OrderedTree

variable {W : Type v} {T : SimpleGraph W} {hT : T.IsTree} {r : W}

/-- An ordering of children at every node of a rooted tree `(T, hT, r)` (`main.tex:275-276`). -/
structure OrderedChildren {W : Type v} {T : SimpleGraph W} (hT : T.IsTree) (r : W) where
  /-- The ordered list of children of each node. -/
  children : W → List W
  /-- No child is listed twice. -/
  children_nodup : ∀ u : W, (children u).Nodup
  /-- Membership in `children u` coincides with `IsTreeChild hT r u`. -/
  mem_children_iff : ∀ u c : W, c ∈ children u ↔ IsTreeChild hT r u c

/-- Every finite rooted tree admits an ordering of children at each node. -/
theorem exists_orderedChildren [Finite W] (hT : T.IsTree) (r : W) :
    Nonempty (OrderedChildren hT r) := by
  classical
  let _ := Fintype.ofFinite W
  refine ⟨⟨fun u => (Finset.univ.filter (fun c => IsTreeChild hT r u c)).toList,
    fun u => Finset.nodup_toList _, fun u c => ?_⟩⟩
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Depth of any node in a finite tree is strictly less than the number of nodes. -/
theorem treeDepth_lt_card [Fintype W] (hT : T.IsTree) (r : W) (u : W) :
    treeDepth hT r u < Fintype.card W := by
  have hnodup : (hT.pathTo r u).support.Nodup := (hT.isPath_pathTo r u).support_nodup
  have hlen : (hT.pathTo r u).support.length = treeDepth hT r u + 1 := by
    rw [treeDepth_eq_length]
    exact SimpleGraph.Walk.length_support (hT.pathTo r u)
  have hcard : (hT.pathTo r u).support.length ≤ Fintype.card W := hnodup.length_le_card
  omega

/-- Left-to-right list of leaves in the subtree rooted at `u`. -/
noncomputable def subtreeLeaves [Fintype W] (O : OrderedChildren hT r) (u : W) : List W :=
  if h : (O.children u).isEmpty then [u]
  else
    (O.children u).attach.flatMap fun ⟨c, hc⟩ =>
      have : Fintype.card W - treeDepth hT r c < Fintype.card W - treeDepth hT r u := by
        have hch : IsTreeChild hT r u c := (O.mem_children_iff u c).mp hc
        have hd := hch.depth_eq hT r
        have hlt := treeDepth_lt_card hT r c
        omega
      subtreeLeaves O c
termination_by Fintype.card W - treeDepth hT r u

private theorem list_flatMap_attach {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.attach_cons, List.flatMap_cons, List.flatMap_map, ih]

/-- Unfolding equation for `subtreeLeaves`. -/
theorem subtreeLeaves_eq [Fintype W] (O : OrderedChildren hT r) (u : W) :
    subtreeLeaves O u =
      if (O.children u).isEmpty then [u]
      else (O.children u).flatMap (subtreeLeaves O) := by
  rw [subtreeLeaves]
  split_ifs with h
  · rfl
  · exact list_flatMap_attach (O.children u) (subtreeLeaves O)

/-- A node is a leaf iff its `children` list is empty. -/
theorem isEmpty_children_iff_isTreeLeaf (O : OrderedChildren hT r) (u : W) :
    (O.children u).isEmpty = true ↔ IsTreeLeaf hT r u := by
  rw [List.isEmpty_iff, isTreeLeaf_iff]
  constructor
  · intro hnil c hc
    have hmem : c ∈ O.children u := (O.mem_children_iff u c).mpr hc
    rw [hnil] at hmem
    simp at hmem
  · intro hleaf
    cases hc : O.children u with
    | nil => rfl
    | cons c _ =>
      have hmem : c ∈ O.children u := by simp [hc]
      exact (hleaf c ((O.mem_children_iff u c).mp hmem)).elim

/-- Every node's subtree leaf list is nonempty. -/
theorem subtreeLeaves_ne_nil [Fintype W] (O : OrderedChildren hT r) (u : W) :
    subtreeLeaves O u ≠ [] := by
  induction hk : Fintype.card W - treeDepth hT r u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rw [subtreeLeaves_eq]
    split_ifs with hempty
    · simp
    · cases hc : O.children u with
      | nil => simp [hc] at hempty
      | cons c cs =>
        have hmem : c ∈ O.children u := by simp [hc]
        have hch : IsTreeChild hT r u c := (O.mem_children_iff u c).mp hmem
        have hd := hch.depth_eq hT r
        have hlt := treeDepth_lt_card hT r c
        have hne := ih (Fintype.card W - treeDepth hT r c) (by omega) c rfl
        intro hflat
        rw [List.flatMap_cons, List.append_eq_nil_iff] at hflat
        exact hne hflat.1

/-- Membership in `subtreeLeaves O u`: exact leaf descendants of `u`. -/
theorem mem_subtreeLeaves_iff [Fintype W] (O : OrderedChildren hT r) {u l : W} :
    l ∈ subtreeLeaves O u ↔ IsTreeLeaf hT r l ∧ IsTreeAncestor hT r u l := by
  induction hk : Fintype.card W - treeDepth hT r u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rw [subtreeLeaves_eq]
    split_ifs with hempty
    · have hleaf : IsTreeLeaf hT r u := (isEmpty_children_iff_isTreeLeaf O u).mp hempty
      simp only [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨hleaf, isTreeAncestor_refl hT r l⟩
      · rintro ⟨_, hanc⟩
        exact (isTreeLeaf_iff_forall_desc_eq hT r).mp hleaf l hanc
    · simp only [List.mem_flatMap]
      constructor
      · rintro ⟨c, hc, hl⟩
        have hch : IsTreeChild hT r u c := (O.mem_children_iff u c).mp hc
        have hd := hch.depth_eq hT r
        have hlt := treeDepth_lt_card hT r c
        obtain ⟨hleaf, hanc⟩ := (ih _ (by omega) rfl).mp hl
        have hch' := (isTreeChild_iff hT r).mp hch
        have huc : IsTreeAncestor hT r u c := by
          rw [isTreeAncestor_iff_eq_or_parent hT r hch'.1]
          exact Or.inr (hch'.2 ▸ isTreeAncestor_refl hT r _)
        exact ⟨hleaf, isTreeAncestor_trans hT r huc hanc⟩
      · rintro ⟨hleaf, hanc⟩
        have hnotleaf : ¬ IsTreeLeaf hT r u := fun hl => by
          have := (isEmpty_children_iff_isTreeLeaf O u).mpr hl
          exact hempty this
        have hne : l ≠ u := fun heq => hnotleaf (heq ▸ hleaf)
        have hexchild : ∀ v : W, IsTreeAncestor hT r u v → v ≠ u →
            ∃ c, IsTreeChild hT r u c ∧ IsTreeAncestor hT r c v := by
          intro v huv hvne
          induction hdv : treeDepth hT r v generalizing v with
          | zero =>
            have hvr : v = r := (treeDepth_eq_zero_iff hT r).mp hdv
            rw [hvr] at huv hvne
            exact (hvne ((isTreeAncestor_root_iff hT r).mp huv).symm).elim
          | succ m ihm =>
            have hvr : v ≠ r := by
              intro h; rw [h, treeDepth_root] at hdv; omega
            rcases (isTreeAncestor_iff_eq_or_parent hT r hvr).mp huv with rfl | hp
            · exact (hvne rfl).elim
            · by_cases hpu : hT.parent r v = u
              · exact ⟨v, (isTreeChild_iff hT r).mpr ⟨hvr, hpu⟩, isTreeAncestor_refl hT r v⟩
              · have hdp : treeDepth hT r (hT.parent r v) = m := by
                  have := treeDepth_parent_add_one hT r hvr
                  omega
                obtain ⟨c, hc, hcv⟩ := ihm (hT.parent r v) hp hpu hdp
                exact ⟨c, hc, isTreeAncestor_trans hT r hcv (isTreeAncestor_parent hT r v)⟩
        obtain ⟨c, hch, hcl⟩ := hexchild l hanc hne
        have hc : c ∈ O.children u := (O.mem_children_iff u c).mpr hch
        have hd := hch.depth_eq hT r
        have hlt := treeDepth_lt_card hT r c
        exact ⟨c, hc, (ih _ (by omega) rfl).mpr ⟨hleaf, hcl⟩⟩

/-- Every `subtreeLeaves O u` has no duplicate leaves. -/
theorem nodup_subtreeLeaves [Fintype W] (O : OrderedChildren hT r) (u : W) :
    (subtreeLeaves O u).Nodup := by
  induction hk : Fintype.card W - treeDepth hT r u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rw [subtreeLeaves_eq]
    split_ifs with hempty
    · exact List.nodup_singleton u
    · rw [List.nodup_flatMap]
      refine ⟨fun c hc => ?_, ?_⟩
      · have hch : IsTreeChild hT r u c := (O.mem_children_iff u c).mp hc
        have hd := hch.depth_eq hT r
        have hlt := treeDepth_lt_card hT r c
        exact ih _ (by omega) c rfl
      · refine (O.children_nodup u).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hne => ?_
        intro l hl₁ hl₂
        have hch₁ : IsTreeChild hT r u c₁ := (O.mem_children_iff u c₁).mp hc₁
        have hch₂ : IsTreeChild hT r u c₂ := (O.mem_children_iff u c₂).mp hc₂
        have ha₁ := ((mem_subtreeLeaves_iff O).mp hl₁).2
        have ha₂ := ((mem_subtreeLeaves_iff O).mp hl₂).2
        have hd : treeDepth hT r c₁ = treeDepth hT r c₂ := by
          rw [hch₁.depth_eq hT r, hch₂.depth_eq hT r]
        exact not_common_desc_of_ne_of_depth_eq hT r hne hd ha₁ ha₂

/-- The global left-to-right enumeration of all leaves of `(T, hT, r)` under `O`. -/
noncomputable def allLeaves [Fintype W] (O : OrderedChildren hT r) : List W :=
  subtreeLeaves O r

/-- `allLeaves O` contains no duplicates. -/
theorem nodup_allLeaves [Fintype W] (O : OrderedChildren hT r) : (allLeaves O).Nodup :=
  nodup_subtreeLeaves O r

/-- Membership in `allLeaves O` is precisely being a leaf of the tree. -/
theorem mem_allLeaves_iff [Fintype W] (O : OrderedChildren hT r) {l : W} :
    l ∈ allLeaves O ↔ IsTreeLeaf hT r l := by
  simp [allLeaves, mem_subtreeLeaves_iff]

/-- Every node's subtree leaf list is a contiguous sublist of `allLeaves O`. -/
theorem exists_split_allLeaves [Fintype W] (O : OrderedChildren hT r) (u : W) :
    ∃ pref suff : List W, allLeaves O = pref ++ subtreeLeaves O u ++ suff := by
  induction hd : treeDepth hT r u generalizing u with
  | zero =>
    have hur : u = r := (treeDepth_eq_zero_iff hT r).mp hd
    rw [hur]
    exact ⟨[], [], by simp [allLeaves]⟩
  | succ k ih =>
    have hur : u ≠ r := by
      intro h; rw [h, treeDepth_root] at hd; omega
    let p := hT.parent r u
    have hdp : treeDepth hT r p = k := by
      have := treeDepth_parent_add_one hT r hur
      dsimp only [p]
      omega
    obtain ⟨prefp, suffp, hsplitp⟩ := ih p hdp
    have hu_mem : u ∈ O.children p :=
      (O.mem_children_iff p u).mpr ((isTreeChild_iff hT r).mpr ⟨hur, rfl⟩)
    obtain ⟨leftCs, rightCs, hcs⟩ := List.append_of_mem hu_mem
    have hnotempty : (O.children p).isEmpty = false := by
      simp [hcs]
    have hp_eq : subtreeLeaves O p =
        leftCs.flatMap (subtreeLeaves O) ++ subtreeLeaves O u ++
          rightCs.flatMap (subtreeLeaves O) := by
      rw [subtreeLeaves_eq O p, hnotempty]
      simp [hcs, List.flatMap_append]
    refine ⟨prefp ++ leftCs.flatMap (subtreeLeaves O),
      rightCs.flatMap (subtreeLeaves O) ++ suffp, ?_⟩
    rw [hsplitp, hp_eq]
    simp [List.append_assoc]

/-- The 0-based index of a leaf `l` in `allLeaves O`. -/
noncomputable def leafIdx [Fintype W] [DecidableEq W] (O : OrderedChildren hT r) (l : W) : ℕ :=
  (allLeaves O).idxOf l

/-- The $x$-coordinate $x(\nu)$ of a node $\nu$: the index of the leftmost leaf descendant of $\nu$
in `allLeaves O` (`main.tex:277`). -/
noncomputable def xCoord [Fintype W] [DecidableEq W] (O : OrderedChildren hT r) (u : W) : ℕ :=
  leafIdx O ((subtreeLeaves O u).head (subtreeLeaves_ne_nil O u))

/-- The rightmost $x$-coordinate $x_{\max}(\nu)$ of a node $\nu$: the index of the rightmost leaf
descendant of $\nu$ in `allLeaves O` (`main.tex:288-291`). -/
noncomputable def xMaxCoord [Fintype W] [DecidableEq W] (O : OrderedChildren hT r) (u : W) : ℕ :=
  xCoord O u + (subtreeLeaves O u).length - 1

/-- The $y$-coordinate $y(\nu)$ of a node $\nu$: its distance from the root (`main.tex:274`). -/
noncomputable def yCoord (u : W) : ℕ :=
  treeDepth hT r u

private theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf l[i] = i := by
  have hmem : l[i] ∈ l := List.getElem_mem hi
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_of_mem hmem
  have hget : l[l.idxOf l[i]]'hlt = l[i]'hi := List.getElem_idxOf hlt
  exact (List.Nodup.getElem_inj_iff hnd).mp hget

/-- The prefix length in any contiguous split `allLeaves = pref ++ subtreeLeaves u ++ suff`
equals `xCoord O u`. -/
theorem split_pref_length_eq_xCoord [Fintype W] [DecidableEq W] (O : OrderedChildren hT r)
    {u : W} {pref suff : List W} (hsplit : allLeaves O = pref ++ subtreeLeaves O u ++ suff) :
    pref.length = xCoord O u := by
  cases hsub : subtreeLeaves O u with
  | nil => exact (subtreeLeaves_ne_nil O u hsub).elim
  | cons a rest =>
    have hsplit' : allLeaves O = pref ++ a :: (rest ++ suff) := by
      rw [hsplit, hsub]
      simp [List.append_assoc]
    have hnotmem : a ∉ pref := by
      have hnd' := List.nodup_append.mp (hsplit' ▸ nodup_allLeaves O)
      intro hap
      exact hnd'.2.2 a hap a List.mem_cons_self rfl
    have hhead : (subtreeLeaves O u).head (subtreeLeaves_ne_nil O u) = a := by
      simp [hsub]
    rw [xCoord, hhead, leafIdx, hsplit', List.idxOf_append_of_notMem hnotmem,
      List.idxOf_cons_self, Nat.add_zero]

/-- **Exact subtree leaf-interval characterization**: a leaf `l` is a descendant of `u` iff its
leaf index lies in `[xCoord O u, xMaxCoord O u]`. -/
theorem isTreeAncestor_leaf_iff_xRange [Fintype W] [DecidableEq W] (O : OrderedChildren hT r)
    {u l : W} (hl : IsTreeLeaf hT r l) :
    IsTreeAncestor hT r u l ↔ xCoord O u ≤ leafIdx O l ∧ leafIdx O l ≤ xMaxCoord O u := by
  obtain ⟨pref, suff, hsplit⟩ := exists_split_allLeaves O u
  have hpref : pref.length = xCoord O u := split_pref_length_eq_xCoord O hsplit
  have hne : 0 < (subtreeLeaves O u).length := List.length_pos_of_ne_nil (subtreeLeaves_ne_nil O u)
  have hnodup : (allLeaves O).Nodup := nodup_allLeaves O
  have hl_all : l ∈ allLeaves O := (mem_allLeaves_iff O).mpr hl
  constructor
  · intro hanc
    have hl_sub : l ∈ subtreeLeaves O u := (mem_subtreeLeaves_iff O).mpr ⟨hl, hanc⟩
    have hnotpref : l ∉ pref := by
      have hnd := List.nodup_append.mp (hsplit ▸ hnodup)
      intro hlp
      have hnd1 := List.nodup_append.mp hnd.1
      exact hnd1.2.2 l hlp l hl_sub rfl
    have hidx : leafIdx O l = pref.length + (subtreeLeaves O u).idxOf l := by
      rw [leafIdx, hsplit, List.append_assoc, List.idxOf_append_of_notMem hnotpref,
        List.idxOf_append_of_mem hl_sub]
    have hlt : (subtreeLeaves O u).idxOf l < (subtreeLeaves O u).length :=
      List.idxOf_lt_length_of_mem hl_sub
    rw [xMaxCoord, hidx, hpref]
    omega
  · rintro ⟨hlo, hhi⟩
    have hlt_all : leafIdx O l < (allLeaves O).length := List.idxOf_lt_length_of_mem hl_all
    have hget : (allLeaves O)[leafIdx O l]'hlt_all = l := List.getElem_idxOf hlt_all
    have hsub_idx : leafIdx O l - pref.length < (subtreeLeaves O u).length := by
      rw [xMaxCoord] at hhi
      omega
    have hget_sub : (subtreeLeaves O u)[leafIdx O l - pref.length]'hsub_idx = l := by
      have h1 : (pref ++ subtreeLeaves O u ++ suff)[leafIdx O l]'(hsplit ▸ hlt_all) = l := by
        simpa [hsplit] using hget
      have hlt_ps : leafIdx O l < (pref ++ subtreeLeaves O u).length := by
        rw [List.length_append]
        omega
      rw [List.getElem_append_left hlt_ps] at h1
      rw [List.getElem_append_right (by omega : pref.length ≤ leafIdx O l)] at h1
      exact h1
    have hl_sub : l ∈ subtreeLeaves O u := by
      rw [← hget_sub]
      exact List.getElem_mem hsub_idx
    exact ((mem_subtreeLeaves_iff O).mp hl_sub).2

/-- `xCoord O u ≤ xMaxCoord O u` for every node `u`. -/
theorem xCoord_le_xMaxCoord [Fintype W] [DecidableEq W] (O : OrderedChildren hT r) (u : W) :
    xCoord O u ≤ xMaxCoord O u := by
  have hne : 0 < (subtreeLeaves O u).length := List.length_pos_of_ne_nil (subtreeLeaves_ne_nil O u)
  rw [xMaxCoord]
  omega

/-- For a leaf `l`, `xCoord O l = leafIdx O l` and `xMaxCoord O l = leafIdx O l`. -/
theorem xCoord_eq_leafIdx_of_isLeaf [Fintype W] [DecidableEq W] (O : OrderedChildren hT r)
    {l : W} (hl : IsTreeLeaf hT r l) :
    xCoord O l = leafIdx O l ∧ xMaxCoord O l = leafIdx O l := by
  have hempty : (O.children l).isEmpty = true := (isEmpty_children_iff_isTreeLeaf O l).mpr hl
  have hsub : subtreeLeaves O l = [l] := by rw [subtreeLeaves_eq, hempty]; rfl
  have hx : xCoord O l = leafIdx O l := by
    simp [xCoord, hsub]
  refine ⟨hx, ?_⟩
  simp [xMaxCoord, hx, hsub]

/-- **Coordinate characterization of ancestry**: `u` is an ancestor of `v` iff `y(u) ≤ y(v)` and
`x(v) ∈ [x(u), xMax(u)]`. -/
theorem isTreeAncestor_iff_coords [Fintype W] [DecidableEq W] (O : OrderedChildren hT r)
    {u v : W} :
    IsTreeAncestor hT r u v ↔
      treeDepth hT r u ≤ treeDepth hT r v ∧
        xCoord O u ≤ xCoord O v ∧ xCoord O v ≤ xMaxCoord O u := by
  let lv := (subtreeLeaves O v).head (subtreeLeaves_ne_nil O v)
  have hlv_mem : lv ∈ subtreeLeaves O v := List.head_mem (subtreeLeaves_ne_nil O v)
  have hlv : IsTreeLeaf hT r lv ∧ IsTreeAncestor hT r v lv := (mem_subtreeLeaves_iff O).mp hlv_mem
  have hxv : xCoord O v = leafIdx O lv := rfl
  constructor
  · intro huv
    have hdepth := treeDepth_le_of_isTreeAncestor hT r huv
    have hulv : IsTreeAncestor hT r u lv := isTreeAncestor_trans hT r huv hlv.2
    have hrange := (isTreeAncestor_leaf_iff_xRange O hlv.1).mp hulv
    exact ⟨hdepth, hxv ▸ hrange.1, hxv ▸ hrange.2⟩
  · rintro ⟨hdepth, hlo, hhi⟩
    have hulv : IsTreeAncestor hT r u lv :=
      (isTreeAncestor_leaf_iff_xRange O hlv.1).mpr ⟨hxv ▸ hlo, hxv ▸ hhi⟩
    exact isTreeAncestor_of_isTreeAncestor_of_depth_le hT r hulv hlv.2 hdepth

/-- Distinct leaves have distinct $x$-coordinates. -/
theorem xCoord_ne_of_isLeaf_ne [Fintype W] [DecidableEq W] (O : OrderedChildren hT r)
    {l₁ l₂ : W} (h₁ : IsTreeLeaf hT r l₁) (h₂ : IsTreeLeaf hT r l₂) (hne : l₁ ≠ l₂) :
    xCoord O l₁ ≠ xCoord O l₂ := by
  rw [(xCoord_eq_leafIdx_of_isLeaf O h₁).1, (xCoord_eq_leafIdx_of_isLeaf O h₂).1]
  intro heq
  have hm₁ : l₁ ∈ allLeaves O := (mem_allLeaves_iff O).mpr h₁
  have hm₂ : l₂ ∈ allLeaves O := (mem_allLeaves_iff O).mpr h₂
  have hlt₁ : (allLeaves O).idxOf l₁ < (allLeaves O).length := List.idxOf_lt_length_of_mem hm₁
  have hlt₂ : (allLeaves O).idxOf l₂ < (allLeaves O).length := List.idxOf_lt_length_of_mem hm₂
  have hg₁ : (allLeaves O)[(allLeaves O).idxOf l₁]'hlt₁ = l₁ := List.getElem_idxOf hlt₁
  have hg₂ : (allLeaves O)[(allLeaves O).idxOf l₂]'hlt₂ = l₂ := List.getElem_idxOf hlt₂
  simp only [leafIdx] at heq
  apply hne
  rw [← hg₁, ← hg₂]
  congr 1

/-- Distinct nodes at the same depth have disjoint $x$-intervals `[x(u), xMax(u)]`. -/
theorem xRange_disjoint_of_ne_of_depth_eq [Fintype W] [DecidableEq W] (O : OrderedChildren hT r)
    {u v : W} (hne : u ≠ v) (hd : treeDepth hT r u = treeDepth hT r v) :
    xMaxCoord O u < xCoord O v ∨ xMaxCoord O v < xCoord O u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  let m := max (xCoord O u) (xCoord O v)
  have hu_le : xCoord O u ≤ m := le_max_left _ _
  have hv_le : xCoord O v ≤ m := le_max_right _ _
  have hu_hi : m ≤ xMaxCoord O u := max_le (xCoord_le_xMaxCoord O u) h1
  have hv_hi : m ≤ xMaxCoord O v := max_le h2 (xCoord_le_xMaxCoord O v)
  obtain ⟨pref, suff, hsplit⟩ := exists_split_allLeaves O u
  have hpref := split_pref_length_eq_xCoord O hsplit
  have hm_lt : m < (allLeaves O).length := by
    have hlen : (allLeaves O).length = pref.length + (subtreeLeaves O u).length + suff.length := by
      rw [hsplit, List.length_append, List.length_append]
    rw [xMaxCoord] at hu_hi
    have hpos := List.length_pos_of_ne_nil (subtreeLeaves_ne_nil O u)
    omega
  let l := (allLeaves O)[m]'hm_lt
  have hl_mem : l ∈ allLeaves O := List.getElem_mem hm_lt
  have hl_leaf : IsTreeLeaf hT r l := (mem_allLeaves_iff O).mp hl_mem
  have hl_idx : leafIdx O l = m := by
    simp only [leafIdx, l]
    exact idxOf_getElem_of_nodup (nodup_allLeaves O) m hm_lt
  have hanc_u : IsTreeAncestor hT r u l :=
    (isTreeAncestor_leaf_iff_xRange O hl_leaf).mpr ⟨hl_idx ▸ hu_le, hl_idx ▸ hu_hi⟩
  have hanc_v : IsTreeAncestor hT r v l :=
    (isTreeAncestor_leaf_iff_xRange O hl_leaf).mpr ⟨hl_idx ▸ hv_le, hl_idx ▸ hv_hi⟩
  exact not_common_desc_of_ne_of_depth_eq hT r hne hd hanc_u hanc_v

/-- `xMaxCoord O u` equals the maximum $x$-coordinate among all descendants of `u`
(`main.tex:288-291`). -/
theorem xMaxCoord_is_max_descendant [Fintype W] [DecidableEq W] (O : OrderedChildren hT r)
    (u : W) :
    (∀ w : W, IsTreeAncestor hT r u w → xCoord O w ≤ xMaxCoord O u) ∧
      ∃ w : W, IsTreeAncestor hT r u w ∧ xCoord O w = xMaxCoord O u := by
  constructor
  · intro w huw
    exact ((isTreeAncestor_iff_coords O).mp huw).2.2
  · obtain ⟨pref, suff, hsplit⟩ := exists_split_allLeaves O u
    have hpref := split_pref_length_eq_xCoord O hsplit
    have hpos := List.length_pos_of_ne_nil (subtreeLeaves_ne_nil O u)
    have hlt : xMaxCoord O u < (allLeaves O).length := by
      have hlen :
          (allLeaves O).length = pref.length + (subtreeLeaves O u).length + suff.length := by
        rw [hsplit, List.length_append, List.length_append]
      rw [xMaxCoord]
      omega
    let l := (allLeaves O)[xMaxCoord O u]'hlt
    have hl_leaf : IsTreeLeaf hT r l := (mem_allLeaves_iff O).mp (List.getElem_mem hlt)
    have hl_idx : leafIdx O l = xMaxCoord O u :=
      idxOf_getElem_of_nodup (nodup_allLeaves O) _ hlt
    have hl_x : xCoord O l = xMaxCoord O u := by
      rw [(xCoord_eq_leafIdx_of_isLeaf O hl_leaf).1, hl_idx]
    have hanc : IsTreeAncestor hT r u l :=
      (isTreeAncestor_leaf_iff_xRange O hl_leaf).mpr ⟨hl_idx ▸ xCoord_le_xMaxCoord O u, hl_idx.le⟩
    exact ⟨l, hanc, hl_x⟩

end OrderedTree

/-! ### 2. Horizontal and Vertical Segments & Theorem `thm:RDVgeometric` (`main.tex:283-307`) -/

section Segments

variable {V : Type u} {W : Type v} {G : SimpleGraph V}

/-- The horizontal segment $\mathbf{h}(z)$ of vertex `z` (`main.tex:287-291`). -/
noncomputable def horizSeg [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z : V) : HorizSeg :=
  ⟨R.depth (R.top z), xCoord O (R.top z), xMaxCoord O (R.top z), xCoord_le_xMaxCoord O (R.top z)⟩

/-- The vertical segment $\mathbf{v}(z)$ of vertex `z` (`main.tex:292-297`). -/
noncomputable def vertSeg [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z : V) : VertSeg :=
  ⟨xCoord O (R.bot z), R.depth (R.top z), R.depth (R.bot z), R.depth_top_le_depth_bot z⟩

/-- The $y$-coordinate of $\mathbf{h}(z)$ equals the depth of $t(z)$. -/
theorem horizSeg_y [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z : V) :
    (horizSeg R O z).y = R.depth (R.top z) := by rfl

/-- The left endpoint of $\mathbf{h}(z)$ equals $x(t(z))$. -/
theorem horizSeg_xMin [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z : V) :
    (horizSeg R O z).xMin = xCoord O (R.top z) := by rfl

/-- The right endpoint of $\mathbf{h}(z)$ equals $\mathrm{xMax}(t(z))$. -/
theorem horizSeg_xMax [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z : V) :
    (horizSeg R O z).xMax = xMaxCoord O (R.top z) := by rfl

/-- The $x$-coordinate of $\mathbf{v}(z)$ equals $x(b(z))$. -/
theorem vertSeg_x [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z : V) :
    (vertSeg R O z).x = xCoord O (R.bot z) := by rfl

/-- The top endpoint of $\mathbf{v}(z)$ equals the depth of $t(z)$. -/
theorem vertSeg_yMin [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z : V) :
    (vertSeg R O z).yMin = R.depth (R.top z) := by rfl

/-- The bottom endpoint of $\mathbf{v}(z)$ equals the depth of $b(z)$. -/
theorem vertSeg_yMax [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z : V) :
    (vertSeg R O z).yMax = R.depth (R.bot z) := by rfl

/-- **Exact segment-intersection characterization**: $\mathbf{h}(z)$ intersects $\mathbf{v}(w)$
iff $t(z)$ lies on the downward path $T(w)$ (valid for all `z, w : V`). -/
theorem segIntersects_horizSeg_vertSeg_iff [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z w : V) :
    SegIntersects (horizSeg R O z) (vertSeg R O w) ↔ R.top z ∈ R.path w := by
  rw [segIntersects_iff, R.path_eq, mem_treeDownwardPath_iff_depth R.isTree R.root
    (R.top_isAncestor_bot w), isTreeAncestor_iff_coords O]
  simp only [horizSeg, vertSeg, R.depth_eq]
  tauto

/-- Every vertex's horizontal segment intersects its own vertical segment. -/
theorem self_segIntersects [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (z : V) :
    SegIntersects (horizSeg R O z) (vertSeg R O z) :=
  (segIntersects_horizSeg_vertSeg_iff R O z z).mpr (R.top_mem_path z)

/-- **Theorem `thm:RDVgeometric` (`main.tex:303-307`, [BG-CGT25])**: for any bottom-up enumeration
$z_1, \dots, z_n$ of an RDV graph $G$ and any $i < j$, edge $(z_i, z_j)$ exists iff
$\mathbf{v}(z_j)$ intersects $\mathbf{h}(z_i)$. -/
theorem thm_RDVgeometric [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) {i j : Fin n} (hij : i < j) :
    G.Adj (order i) (order j) ↔
      SegIntersects (horizSeg R O (order i)) (vertSeg R O (order j)) := by
  have hord' := R.isBottomUpOrder_iff.mp hord
  have hne : order i ≠ order j := fun h => (ne_of_lt hij) (order.injective h)
  rw [segIntersects_horizSeg_vertSeg_iff R O (order i) (order j)]
  constructor
  · intro hadj
    exact R.top_mem_path_of_mem_closedNeighborSet (hord' i j hij.le)
      (mem_closedNeighborSet_iff.mpr (Or.inr hadj))
  · intro hmem
    have htop := R.top_mem_path (order i)
    rw [R.path_eq] at htop hmem
    exact (R.adj_iff (order i) (order j)).mpr ⟨hne, R.top (order i), htop, hmem⟩

/-- Closed-neighborhood version of `thm_RDVgeometric` for `i ≤ j`:
$z_j \in N[z_i] \iff \mathbf{v}(z_j)$ intersects $\mathbf{h}(z_i)$. -/
theorem mem_closedNeighborSet_iff_segIntersects [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) {n : ℕ} {order : Fin n ≃ V}
    (hord : R.IsBottomUpOrder order) {i j : Fin n} (hij : i ≤ j) :
    order j ∈ closedNeighborSet G (order i) ↔
      SegIntersects (horizSeg R O (order i)) (vertSeg R O (order j)) := by
  have hord' := R.isBottomUpOrder_iff.mp hord
  rw [segIntersects_horizSeg_vertSeg_iff R O (order i) (order j)]
  constructor
  · intro hmem
    exact R.top_mem_path_of_mem_closedNeighborSet (hord' i j hij) hmem
  · intro hmem
    exact R.mem_closedNeighborSet_iff_path_inter.mpr ⟨R.top (order i), R.top_mem_path _, hmem⟩

/-- In a nice RDV representation, vertical segments of distinct vertices have distinct
$x$-coordinates and are therefore pairwise disjoint (`main.tex:461`). -/
theorem vertSeg_disjoint_of_isNice [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (hnice : R.IsNice) {z w : V} (hne : z ≠ w) :
    VertDisjoint (vertSeg R O z) (vertSeg R O w) := by
  rw [vertDisjoint_iff]
  left
  exact xCoord_ne_of_isLeaf_ne O (R.isLeaf_iff.mp (hnice.bot_isLeaf z))
    (R.isLeaf_iff.mp (hnice.bot_isLeaf w)) (fun h => hne (hnice.bot_injective h))

/-- In a nice RDV representation, horizontal segments of distinct vertices are pairwise disjoint
(`main.tex:461`). -/
theorem horizSeg_disjoint_of_isNice [Fintype W] [DecidableEq W] (R : RDVRep G W)
    (O : OrderedChildren R.isTree R.root) (hnice : R.IsNice) {z w : V} (hne : z ≠ w) :
    HorizDisjoint (horizSeg R O z) (horizSeg R O w) := by
  rw [horizDisjoint_iff]
  by_cases hy : R.depth (R.top z) = R.depth (R.top w)
  · right
    rw [R.depth_eq, R.depth_eq] at hy
    exact xRange_disjoint_of_ne_of_depth_eq O (fun h => hne (hnice.top_injective h)) hy
  · left
    exact hy

end Segments

/-! ### 3. General Parent-Function Tree Criterion and Lemma `lem:nice` (`main.tex:315-324`) -/

section ParentGraphTree

variable {α : Type*}

/-- If `p : α → α` fixes `r` and strictly decreases a `ℕ`-valued `level` at every `x ≠ r`, then
`SimpleGraph.parentGraph p` is a tree on any finite type `α`. -/
theorem isTree_parentGraph_of_level [Finite α] (p : α → α) (r : α) (level : α → ℕ)
    (hpr : p r = r) (hlt : ∀ x : α, x ≠ r → level (p x) < level x) :
    (SimpleGraph.parentGraph p).IsTree := by
  classical
  let _ := Fintype.ofFinite α
  have _ : Nonempty α := ⟨r⟩
  have hreach : ∀ x : α, (SimpleGraph.parentGraph p).Reachable x r := by
    intro x
    induction hk : level x using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      by_cases hxr : x = r
      · rw [hxr]
      · have hlt' : level (p x) < k := hk ▸ hlt x hxr
        have hadj : (SimpleGraph.parentGraph p).Adj x (p x) :=
          SimpleGraph.parentGraph_adj.mpr ⟨fun h => by have := hlt x hxr; rw [← h] at this; omega,
            Or.inl rfl⟩
        exact hadj.reachable.trans (ih (level (p x)) hlt' (p x) rfl)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun x y => (hreach x).trans (hreach y).symm⟩, ?_⟩
  have hadj_self : ∀ x : α, x ≠ r → (SimpleGraph.parentGraph p).Adj x (p x) := fun x hx =>
    SimpleGraph.parentGraph_adj.mpr ⟨fun h => by have := hlt x hx; rw [← h] at this; omega,
      Or.inl rfl⟩
  have hf : Function.Bijective (fun x : {x : α // x ≠ r} =>
      (⟨s(x.1, p x.1), hadj_self x.1 x.2⟩ : (SimpleGraph.parentGraph p).edgeSet)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hxy, -⟩ | ⟨hxy, hyx⟩
      · exact Subtype.ext hxy
      · simp only at hxy hyx
        have h1 : level (p x) < level x := hlt x hx
        have h2 : level (p y) < level y := hlt y hy
        have h3 : level x < level y := hxy ▸ h2
        have h4 : level y < level x := hyx ▸ h1
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | h x y =>
      rcases SimpleGraph.parentGraph_adj.mp ((SimpleGraph.mem_edgeSet _).mp he) with
        ⟨hxy, rfl | rfl⟩
      · have hx : x ≠ r := fun h => hxy (by rw [h, hpr])
        exact ⟨⟨x, hx⟩, rfl⟩
      · have hy : y ≠ r := fun h => hxy (by rw [h, hpr])
        exact ⟨⟨y, hy⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_eq_of_bijective _ hf, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- The tree parent of `SimpleGraph.parentGraph p` rooted at `r` coincides with `p`. -/
theorem parent_parentGraph_of_level {p : α → α} {r : α} {level : α → ℕ}
    (hT : (SimpleGraph.parentGraph p).IsTree) (hpr : p r = r)
    (hlt : ∀ x : α, x ≠ r → level (p x) < level x) (x : α) :
    hT.parent r x = p x := by
  by_cases hxr : x = r
  · rw [hxr, hT.parent_self, hpr]
  · have hadj : (SimpleGraph.parentGraph p).Adj x (p x) :=
      SimpleGraph.parentGraph_adj.mpr ⟨fun h => by have := hlt x hxr; rw [← h] at this; omega,
        Or.inl rfl⟩
    -- Build the unique path from `y` to `r` by iterating `p`, with explicit length bound.
    have hpath_from : ∀ y : α, ∃ q : (SimpleGraph.parentGraph p).Walk y r,
        q.IsPath ∧ (∀ z ∈ q.support, level z ≤ level y) := by
      intro y
      induction hk : level y using Nat.strong_induction_on generalizing y with
      | ind k ih =>
        by_cases hyr : y = r
        · rw [hyr]
          exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun z hz => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            rw [hz, ← hyr, hk]⟩
        · have hlt' : level (p y) < k := hk ▸ hlt y hyr
          obtain ⟨q, hqp, hqle⟩ := ih (level (p y)) hlt' (p y) rfl
          have hadjy : (SimpleGraph.parentGraph p).Adj y (p y) :=
            SimpleGraph.parentGraph_adj.mpr ⟨fun h => by have := hlt y hyr; rw [← h] at this; omega,
              Or.inl rfl⟩
          have hnotmem : y ∉ q.support := fun hmem => by
            have := hqle y hmem
            have := hlt y hyr
            omega
          refine ⟨SimpleGraph.Walk.cons hadjy q, hqp.cons hnotmem, fun z hz => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hk.le
          · exact (hqle z hz').trans (hk ▸ (hlt y hyr).le)
    obtain ⟨qp, hqp, hqle⟩ := hpath_from (p x)
    have hnotmem : x ∉ qp.support := fun hmem => by
      have := hqle x hmem
      have := hlt x hxr
      omega
    have hcons : (SimpleGraph.Walk.cons hadj qp).IsPath := hqp.cons hnotmem
    have hq_eq : SimpleGraph.Walk.cons hadj qp = hT.pathTo r x := hT.eq_pathTo r hcons
    have hqp_eq : qp = hT.pathTo r (p x) := hT.eq_pathTo r hqp
    have hlen_gt : (hT.pathTo r (p x)).length + 1 = (hT.pathTo r x).length := by
      rw [← hq_eq, ← hqp_eq, SimpleGraph.Walk.length_cons]
    rcases (hT.adj_iff_parent r).mp hadj with ⟨-, h1⟩ | ⟨hp_ne, h2⟩
    · exact h1
    · exfalso
      have hlen2 := hT.length_pathTo_parent r hp_ne
      rw [h2] at hlen2
      omega

end ParentGraphTree

section NiceConstruction

variable {V : Type u} {W : Type v} {G : SimpleGraph V}

/-- Nodes of the preprocessed host tree $T'$ in Lemma `lem:nice` (`main.tex:315-324`):
original nodes `orig u`, fresh leaf bottom nodes `botLeaf z` (one per vertex), and fresh
subdivision top nodes `topSub z` (one per non-first vertex sharing a top node). -/
inductive NiceNode (W : Type v) (V : Type u) (rank : V → ℕ) : Type (max u v)
  | /-- An original node of the host tree $T$. -/
    orig (u : W)
  | /-- Fresh leaf child attached to $b(z)$ serving as the new bottom node $b'(z)$. -/
    botLeaf (z : V)
  | /-- Fresh subdivision node inserted above $t(z)$ serving as the new top node $t'(z)$. -/
    topSub (z : {z : V // 0 < rank z})
  deriving DecidableEq

/-- Equivalence between `NiceNode W V rank` and `(W ⊕ V) ⊕ {z : V // 0 < rank z}`. -/
def NiceNode.equivSum (W : Type v) (V : Type u) (rank : V → ℕ) :
    NiceNode W V rank ≃ (W ⊕ V) ⊕ {z : V // 0 < rank z} where
  toFun
    | .orig u => Sum.inl (Sum.inl u)
    | .botLeaf z => Sum.inl (Sum.inr z)
    | .topSub z => Sum.inr z
  invFun
    | Sum.inl (Sum.inl u) => .orig u
    | Sum.inl (Sum.inr z) => .botLeaf z
    | Sum.inr z => .topSub z
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (u | z) | z <;> rfl

instance instFintypeNiceNode [Fintype W] [Fintype V] (rank : V → ℕ)
    [DecidablePred (fun z : V => 0 < rank z)] : Fintype (NiceNode W V rank) :=
  Fintype.ofEquiv _ (NiceNode.equivSum W V rank).symm

/-- Cardinality bound `|NiceNode| ≤ |W| + 2 |V|`. -/
theorem card_niceNode_le [Fintype W] [Fintype V] (rank : V → ℕ)
    [DecidablePred (fun z : V => 0 < rank z)] :
    Fintype.card (NiceNode W V rank) ≤ Fintype.card W + 2 * Fintype.card V := by
  rw [Fintype.card_congr (NiceNode.equivSum W V rank), Fintype.card_sum, Fintype.card_sum]
  have hsub : Fintype.card {z : V // 0 < rank z} ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  omega

/-- **Lemma `lem:nice` (`main.tex:315-319`, `322-324`, Appendix `main.tex:907-910`)**:
Every finite RDV representation `(T, t, b)` of a finite graph `G` can be converted into a nice
RDV representation `(T', t', b')` with `|T'| ≤ |T| + 2 |V|` such that `t'` and `b'` are injective,
every bottom node is a leaf, and no top node is a leaf. -/
theorem lem_nice [Fintype V] [Fintype W] (R : RDVRep G W) :
    ∃ (m' : ℕ) (R' : RDVRep G (Fin (m' + 1))),
      R'.IsNice ∧ m' + 1 ≤ Fintype.card W + 2 * Fintype.card V := by
  classical
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  -- Rank each vertex among vertices sharing the same original top node `R.top z`.
  let rank : V → ℕ := fun z =>
    (Finset.univ.filter (fun w : V => R.top w = R.top z ∧ eV w < eV z)).card
  have hrank_lt : ∀ z : V, rank z < n := by
    intro z
    have hss : Finset.univ.filter (fun w : V => R.top w = R.top z ∧ eV w < eV z) ⊂
        (Finset.univ : Finset V) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hz : z ∈ Finset.univ.filter (fun w : V => R.top w = R.top z ∧ eV w < eV z) := by
        rw [heq]; exact Finset.mem_univ z
      simp only [Finset.mem_filter, Finset.mem_univ, lt_self_iff_false, and_false] at hz
    exact Finset.card_lt_card hss
  have hrank_inj : ∀ z w : V, R.top z = R.top w → rank z = rank w → z = w := by
    intro z w htop hreq
    by_contra hne
    have hene : eV z ≠ eV w := fun h => hne (eV.injective h)
    rcases lt_or_gt_of_ne hene with hlt | hgt
    · have hss : Finset.univ.filter (fun x : V => R.top x = R.top z ∧ eV x < eV z) ⊂
          Finset.univ.filter (fun x : V => R.top x = R.top w ∧ eV x < eV w) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1.trans htop, hx.2.trans hlt⟩
        · have hz : z ∈ Finset.univ.filter (fun x : V => R.top x = R.top w ∧ eV x < eV w) := by
            simp [htop, hlt]
          rw [← heq] at hz
          simp at hz
      have := Finset.card_lt_card hss
      exact absurd hreq (ne_of_lt this)
    · have hss : Finset.univ.filter (fun x : V => R.top x = R.top w ∧ eV x < eV w) ⊂
          Finset.univ.filter (fun x : V => R.top x = R.top z ∧ eV x < eV z) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hx.1.trans htop.symm, hx.2.trans hgt⟩
        · have hw : w ∈ Finset.univ.filter (fun x : V => R.top x = R.top z ∧ eV x < eV z) := by
            simp [htop, hgt]
          rw [← heq] at hw
          simp at hw
      have := Finset.card_lt_card hss
      exact absurd hreq.symm (ne_of_lt this)
  -- Helper: unique vertex at `u` with given rank `k`, if one exists.
  let findByRank (u : W) (k : ℕ) : Option V :=
    if h : ∃ z : V, R.top z = u ∧ rank z = k then some h.choose else none
  have hfind_spec : ∀ u k z, findByRank u k = some z → R.top z = u ∧ rank z = k := by
    intro u k z hf
    simp only [findByRank] at hf
    split_ifs at hf with h
    · cases hf
      exact h.choose_spec
  have hfind_eq_some : ∀ z : V, findByRank (R.top z) (rank z) = some z := by
    intro z
    have hex : ∃ w : V, R.top w = R.top z ∧ rank w = rank z := ⟨z, rfl, rfl⟩
    simp only [findByRank, hex, ↓reduceDIte, Option.some.injEq]
    exact hrank_inj _ _ hex.choose_spec.1 hex.choose_spec.2
  have hexists_pred_rank : ∀ z : V, 0 < rank z →
      ∃ w : V, R.top w = R.top z ∧ rank w + 1 = rank z := by
    intro z hpos
    let S := Finset.univ.filter (fun x : V => R.top x = R.top z ∧ eV x < eV z)
    have hScard : S.card = rank z := rfl
    have hSne : S.Nonempty := Finset.card_pos.mp hpos
    obtain ⟨w, hwS, hwmax⟩ := S.exists_max_image (fun x => (eV x : ℕ)) hSne
    have hw_spec := (Finset.mem_filter.mp hwS).2
    refine ⟨w, hw_spec.1, ?_⟩
    have hSw : Finset.univ.filter (fun x : V => R.top x = R.top w ∧ eV x < eV w) = S.erase w := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨htx, hlt⟩
        refine ⟨fun h => by subst h; exact lt_irrefl _ hlt, htx.trans hw_spec.1,
          hlt.trans hw_spec.2⟩
      · rintro ⟨hxw, htx, hlt⟩
        refine ⟨htx.trans hw_spec.1.symm, ?_⟩
        have hle : (eV x : ℕ) ≤ (eV w : ℕ) :=
          hwmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, htx, hlt⟩)
        have hne : (eV x : ℕ) ≠ (eV w : ℕ) := fun h => hxw (eV.injective (Fin.ext h))
        exact lt_of_le_of_ne (Fin.mk_le_mk.mpr hle) (fun h => hne (congrArg Fin.val h))
    have hcard : rank w = S.card - 1 := by
      change (Finset.univ.filter (fun x : V => R.top x = R.top w ∧ eV x < eV w)).card = S.card - 1
      rw [hSw, Finset.card_erase_of_mem hwS]
    omega
  -- Maximum rank at `R.root` (to determine the new root `r'`).
  let rootTops := Finset.univ.filter (fun z : V => R.top z = R.root ∧ 0 < rank z)
  let r' : NiceNode W V rank :=
    if h : rootTops.Nonempty then
      let zMax := (rootTops.exists_max_image rank h).choose
      have hzMax : zMax ∈ rootTops := (rootTops.exists_max_image rank h).choose_spec.1
      NiceNode.topSub ⟨zMax, (Finset.mem_filter.mp hzMax).2.2⟩
    else NiceNode.orig R.root
  -- Level function strictly decreasing along `p'`.
  let level : NiceNode W V rank → ℕ := fun
    | .orig u => (n + 1) * R.depth u + n
    | .botLeaf z => (n + 1) * (R.depth (R.bot z) + 1) + n
    | .topSub z => (n + 1) * R.depth (R.top z.1) + (n - rank z.1)
  -- Parent function `p'` on `NiceNode W V rank`.
  let p' : NiceNode W V rank → NiceNode W V rank := fun
    | .botLeaf z => .orig (R.bot z)
    | .orig u =>
      match h : findByRank u 1 with
      | some z => .topSub ⟨z, by have := (hfind_spec u 1 z h).2; omega⟩
      | none =>
        if u = R.root then .orig R.root
        else .orig (R.isTree.parent R.root u)
    | .topSub z =>
      match h : findByRank (R.top z.1) (rank z.1 + 1) with
      | some w => .topSub ⟨w, by have := (hfind_spec _ _ w h).2; omega⟩
      | none =>
        if R.top z.1 = R.root then .topSub z
        else .orig (R.isTree.parent R.root (R.top z.1))
  -- Verify `p' r' = r'`.
  have hpr' : p' r' = r' := by
    simp only [r']
    split_ifs with hrt
    · set zMax := (rootTops.exists_max_image rank hrt).choose with hzMax_def
      have hzSpec := (rootTops.exists_max_image rank hrt).choose_spec
      have hzMem : zMax ∈ rootTops := hzSpec.1
      have hzTop : R.top zMax = R.root := (Finset.mem_filter.mp hzMem).2.1
      have hzMax_ge : ∀ w ∈ rootTops, rank w ≤ rank zMax := hzSpec.2
      change p' (.topSub ⟨zMax, _⟩) = .topSub ⟨zMax, _⟩
      simp only [p']
      split
      · rename_i w hw
        have hwSpec := hfind_spec _ _ w hw
        have hwMem : w ∈ rootTops :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwSpec.1.trans hzTop, by omega⟩
        have := hzMax_ge w hwMem
        omega
      · simp [hzTop]
    · simp only [p']
      split
      · rename_i z hz
        have hzSpec := hfind_spec R.root 1 z hz
        exfalso
        exact hrt ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzSpec.1, by omega⟩⟩
      · simp
  -- Verify `level (p' x) < level x` for all `x ≠ r'`.
  have hlt' : ∀ x : NiceNode W V rank, x ≠ r' → level (p' x) < level x := by
    intro x hxr
    cases x with
    | botLeaf z =>
      simp only [p', level]
      nlinarith
    | orig u =>
      simp only [p']
      split
      · rename_i z hz
        have hzSpec := hfind_spec u 1 z hz
        simp only [level, hzSpec.1, hzSpec.2]
        have hpos : 0 < n := by have := hrank_lt z; omega
        omega
      · rename_i hnone
        split_ifs with hur
        · exfalso
          apply hxr
          simp only [r']
          split_ifs with hrt
          · exfalso
            obtain ⟨z, hz⟩ := hrt
            have hzTop : R.top z = R.root := (Finset.mem_filter.mp hz).2.1
            have hzPos : 0 < rank z := (Finset.mem_filter.mp hz).2.2
            have hex1 : ∀ k : ℕ, 1 ≤ k → (∃ w : V, R.top w = R.root ∧ rank w = k) →
                ∃ w : V, R.top w = R.root ∧ rank w = 1 := by
              intro k hk
              induction k with
              | zero => omega
              | succ m ihm =>
                rintro ⟨w, hwt, hwr⟩
                by_cases hm : m = 0
                · exact ⟨w, hwt, by omega⟩
                · obtain ⟨w', hw't, hw'r⟩ := hexists_pred_rank w (by omega)
                  exact ihm (by omega) ⟨w', hw't.trans hwt, by omega⟩
            obtain ⟨w, hwt, hwr⟩ := hex1 (rank z) hzPos ⟨z, hzTop, rfl⟩
            have hsome := hfind_eq_some w
            rw [hwt, ← hur, hwr, hnone] at hsome
            cases hsome
          · rw [hur]
        · simp only [level]
          have hdp : R.depth (R.isTree.parent R.root u) + 1 = R.depth u := by
            rw [R.depth_eq, R.depth_eq]
            exact treeDepth_parent_add_one R.isTree R.root hur
          nlinarith
    | topSub z =>
      simp only [p']
      split
      · rename_i w hw
        have hwSpec := hfind_spec (R.top z.1) (rank z.1 + 1) w hw
        have hltw := hrank_lt w
        simp only [level, hwSpec.1, hwSpec.2]
        omega
      · rename_i hnone
        split_ifs with htop
        · exfalso
          apply hxr
          have hzMem : z.1 ∈ rootTops :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, htop, z.2⟩
          have hrt : rootTops.Nonempty := ⟨z.1, hzMem⟩
          simp only [r', hrt, ↓reduceDIte]
          set zMax := (rootTops.exists_max_image rank hrt).choose
          have hzMaxSpec := (rootTops.exists_max_image rank hrt).choose_spec
          have hzMaxTop : R.top zMax = R.root := (Finset.mem_filter.mp hzMaxSpec.1).2.1
          have hle : rank z.1 ≤ rank zMax := hzMaxSpec.2 z.1 hzMem
          have hge : rank zMax ≤ rank z.1 := by
            by_contra hlt_max
            push Not at hlt_max
            have hex_prev : ∀ k : ℕ, 1 ≤ k → k ≤ rank zMax →
                ∃ w : V, R.top w = R.root ∧ rank w = k := by
              intro k hk hkle
              induction hdiff : rank zMax - k generalizing k with
              | zero => exact ⟨zMax, hzMaxTop, by omega⟩
              | succ m ihm =>
                obtain ⟨w, hwt, hwr⟩ := ihm (k + 1) (by omega) (by omega) (by omega)
                obtain ⟨w', hw't, hw'r⟩ := hexists_pred_rank w (by omega)
                exact ⟨w', hw't.trans hwt, by omega⟩
            obtain ⟨w, hwt, hwr⟩ := hex_prev (rank z.1 + 1) (by omega) (by omega)
            have hsome := hfind_eq_some w
            rw [hwt, ← htop, hwr, hnone] at hsome
            cases hsome
          have heq_z : z.1 = zMax :=
            hrank_inj z.1 zMax (htop.trans hzMaxTop.symm) (le_antisymm hle hge)
          exact congrArg NiceNode.topSub (Subtype.ext heq_z)
        · simp only [level]
          have hdp : R.depth (R.isTree.parent R.root (R.top z.1)) + 1 = R.depth (R.top z.1) := by
            rw [R.depth_eq, R.depth_eq]
            exact treeDepth_parent_add_one R.isTree R.root htop
          have hltz := hrank_lt z.1
          have hsub : 1 ≤ n - rank z.1 := by omega
          nlinarith
  -- Construct the tree on `NiceNode W V rank`.
  have hT' : (SimpleGraph.parentGraph p').IsTree :=
    isTree_parentGraph_of_level p' r' level hpr' hlt'
  have hp'_eq : ∀ x, hT'.parent r' x = p' x :=
    parent_parentGraph_of_level hT' hpr' hlt'
  -- Define new top and bottom maps on `NiceNode W V rank`.
  let t' : V → NiceNode W V rank := fun z =>
    if h : 0 < rank z then NiceNode.topSub ⟨z, h⟩ else NiceNode.orig (R.top z)
  let b' : V → NiceNode W V rank := fun z => NiceNode.botLeaf z
  -- Helper: climbing from `orig u` through `topSub` nodes at `u`.
  have htopSub_anc_orig : ∀ z : {z : V // 0 < rank z},
      IsTreeAncestor hT' r' (.topSub z) (.orig (R.top z.1)) := by
    intro ⟨z, hz⟩
    induction hk : rank z generalizing z with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · have hr1 : rank z = 1 := by omega
        have hfind1 : findByRank (R.top z) 1 = some z := by
          rw [← hr1]; exact hfind_eq_some z
        have hpar : hT'.parent r' (.orig (R.top z)) = .topSub ⟨z, hz⟩ := by
          rw [hp'_eq]
          simp only [p']
          split
          · rename_i w hw
            rw [hfind1] at hw
            cases hw
            rfl
          · rename_i hnone
            rw [hfind1] at hnone
            cases hnone
        rw [← hpar]
        exact isTreeAncestor_parent hT' r' _
      · obtain ⟨w, hwt, hwr⟩ := hexists_pred_rank z hz
        have hwpos : 0 < rank w := by omega
        have hfind_next : findByRank (R.top w) (rank w + 1) = some z := by
          rw [hwt, hwr]; exact hfind_eq_some z
        have hpar_w : hT'.parent r' (.topSub ⟨w, hwpos⟩) = .topSub ⟨z, hz⟩ := by
          rw [hp'_eq]
          simp only [p']
          split
          · rename_i w' hw'
            rw [hfind_next] at hw'
            cases hw'
            rfl
          · rename_i hnone
            rw [hfind_next] at hnone
            cases hnone
        have h1 : IsTreeAncestor hT' r' (.topSub ⟨z, hz⟩) (.topSub ⟨w, hwpos⟩) := by
          rw [← hpar_w]
          exact isTreeAncestor_parent hT' r' _
        have h2 : IsTreeAncestor hT' r' (.topSub ⟨w, hwpos⟩) (.orig (R.top z)) := by
          rw [← hwt]
          exact ih w hwpos (by omega)
        exact isTreeAncestor_trans hT' r' h1 h2
  -- Helper: `t' z` is an ancestor of `orig (R.top z)`.
  have ht'_anc_orig : ∀ z : V, IsTreeAncestor hT' r' (t' z) (.orig (R.top z)) := by
    intro z
    simp only [t']
    split_ifs with h
    · exact htopSub_anc_orig ⟨z, h⟩
    · exact isTreeAncestor_refl hT' r' _
  have hp'_orig_some : ∀ {u : W} {w : V} (hw : findByRank u 1 = some w),
      p' (.orig u) = .topSub ⟨w, by have := (hfind_spec u 1 w hw).2; omega⟩ := by
    intro u w hw
    simp only [p']
    split
    · rename_i z hz; rw [hw] at hz; cases hz; rfl
    · rename_i hn; rw [hw] at hn; cases hn
  have hp'_orig_none : ∀ {u : W} (hn : findByRank u 1 = none),
      p' (.orig u) = if u = R.root then .orig R.root else .orig (R.isTree.parent R.root u) := by
    intro u hn
    simp only [p']
    split
    · rename_i z hz; rw [hn] at hz; cases hz
    · rfl
  have hp'_topSub_some : ∀ {z : {z : V // 0 < rank z}} {w : V}
      (hw : findByRank (R.top z.1) (rank z.1 + 1) = some w),
      p' (.topSub z) = .topSub ⟨w, by have := (hfind_spec _ _ w hw).2; omega⟩ := by
    intro z w hw
    simp only [p']
    split
    · rename_i w' hw'; rw [hw] at hw'; cases hw'; rfl
    · rename_i hn; rw [hw] at hn; cases hn
  have hp'_topSub_none : ∀ {z : {z : V // 0 < rank z}}
      (hn : findByRank (R.top z.1) (rank z.1 + 1) = none),
      p' (.topSub z) =
        if R.top z.1 = R.root then .topSub z else .orig (R.isTree.parent R.root (R.top z.1)) := by
    intro z hn
    simp only [p']
    split
    · rename_i w hw; rw [hn] at hw; cases hw
    · rfl
  -- Helper: for any `u ≠ R.root`, `orig (parent u)` is an ancestor of `orig u` in `T'`.
  have horig_parent_anc : ∀ u : W, u ≠ R.root →
      IsTreeAncestor hT' r' (.orig (R.isTree.parent R.root u)) (.orig u) := by
    intro u hur
    have hclimb : ∀ x : NiceNode W V rank,
        (x = .orig u ∨ ∃ z : {z : V // 0 < rank z}, x = .topSub z ∧ R.top z.1 = u) →
        IsTreeAncestor hT' r' (.orig (R.isTree.parent R.root u)) x := by
      intro x hx
      induction hlv : level x using Nat.strong_induction_on generalizing x with
      | ind k ih =>
        have hne_r : x ≠ r' := by
          intro hxr
          rw [hxr] at hx
          simp only [r'] at hx
          split_ifs at hx with hrt
          · rcases hx with h1 | ⟨z, h2, hzt⟩
            · cases h1
            · cases h2
              have hzMaxTop : R.top (rootTops.exists_max_image rank hrt).choose = R.root :=
                (Finset.mem_filter.mp (rootTops.exists_max_image rank hrt).choose_spec.1).2.1
              exact hur (hzt.symm.trans hzMaxTop)
          · rcases hx with h1 | ⟨z, h2, _⟩
            · cases h1
              exact hur rfl
            · cases h2
        have hlt_step : level (p' x) < k := hlv ▸ hlt' x hne_r
        have hpar_anc : IsTreeAncestor hT' r' (p' x) x := by
          rw [← hp'_eq]; exact isTreeAncestor_parent hT' r' x
        rcases hx with rfl | ⟨z, rfl, hzt⟩
        · cases hw : findByRank u 1 with
          | some w =>
            have hpw := hp'_orig_some hw
            have hwt := (hfind_spec u 1 w hw).1
            rw [hpw] at hlt_step hpar_anc
            exact isTreeAncestor_trans hT' r'
              (ih _ hlt_step _ (Or.inr ⟨_, rfl, hwt⟩) rfl) hpar_anc
          | none =>
            have hpu : p' (.orig u) = .orig (R.isTree.parent R.root u) := by
              rw [hp'_orig_none hw]
              simp only [hur, ↓reduceIte]
            rw [hpu] at hpar_anc
            exact hpar_anc
        · cases hw : findByRank (R.top z.1) (rank z.1 + 1) with
          | some w =>
            have hpw := hp'_topSub_some hw
            have hwt := (hfind_spec _ _ w hw).1.trans hzt
            rw [hpw] at hlt_step hpar_anc
            exact isTreeAncestor_trans hT' r'
              (ih _ hlt_step _ (Or.inr ⟨_, rfl, hwt⟩) rfl) hpar_anc
          | none =>
            have hpu : p' (.topSub z) = .orig (R.isTree.parent R.root u) := by
              rw [hp'_topSub_none hw, hzt]
              simp only [hur, ↓reduceIte]
            rw [hpu] at hpar_anc
            exact hpar_anc
    exact hclimb (.orig u) (Or.inl rfl)
  -- Helper: `IsAncestor u v` in `T` implies `IsTreeAncestor (orig u) (orig v)` in `T'`.
  have horig_anc_of_anc : ∀ {u v : W}, IsTreeAncestor R.isTree R.root u v →
      IsTreeAncestor hT' r' (.orig u) (.orig v) := by
    intro u v huv
    induction hd : R.depth v generalizing v with
    | zero =>
      rw [R.depth_eq] at hd
      have hvr : v = R.root := (treeDepth_eq_zero_iff R.isTree R.root).mp hd
      rw [hvr] at huv ⊢
      have hur : u = R.root := (isTreeAncestor_root_iff R.isTree R.root).mp huv
      rw [hur]
      exact isTreeAncestor_refl hT' r' _
    | succ k ih =>
      have hv : v ≠ R.root := by
        intro h; rw [h, R.depth_eq, treeDepth_root] at hd; omega
      rcases (isTreeAncestor_iff_eq_or_parent R.isTree R.root hv).mp huv with rfl | hp
      · exact isTreeAncestor_refl hT' r' _
      · have hdp : R.depth (R.isTree.parent R.root v) = k := by
          have := treeDepth_parent_add_one R.isTree R.root hv
          rw [R.depth_eq] at hd ⊢
          omega
        exact isTreeAncestor_trans hT' r' (ih hp hdp) (horig_parent_anc v hv)
  -- Helper: projection `proj : NiceNode → W` mapping every node to its associated original node.
  let proj : NiceNode W V rank → W := fun
    | .orig u => u
    | .botLeaf z => R.bot z
    | .topSub z => R.top z.1
  have hproj_parent : ∀ x : NiceNode W V rank,
      IsTreeAncestor R.isTree R.root (proj (p' x)) (proj x) := by
    intro x
    cases x with
    | botLeaf z => exact isTreeAncestor_refl R.isTree R.root _
    | orig u =>
      cases hw : findByRank u 1 with
      | some z =>
        rw [hp'_orig_some hw]
        simp only [proj, (hfind_spec u 1 z hw).1]
        exact isTreeAncestor_refl R.isTree R.root _
      | none =>
        rw [hp'_orig_none hw]
        split_ifs with hur
        · rw [hur]; exact isTreeAncestor_refl R.isTree R.root _
        · exact isTreeAncestor_parent R.isTree R.root u
    | topSub z =>
      cases hw : findByRank (R.top z.1) (rank z.1 + 1) with
      | some w =>
        rw [hp'_topSub_some hw]
        simp only [proj, (hfind_spec _ _ w hw).1]
        exact isTreeAncestor_refl R.isTree R.root _
      | none =>
        rw [hp'_topSub_none hw]
        split_ifs with htop
        · exact isTreeAncestor_refl R.isTree R.root _
        · exact isTreeAncestor_parent R.isTree R.root (R.top z.1)
  have hproj_anc : ∀ {x y : NiceNode W V rank}, IsTreeAncestor hT' r' x y →
      IsTreeAncestor R.isTree R.root (proj x) (proj y) := by
    intro x y hxy
    induction hd : treeDepth hT' r' y generalizing y with
    | zero =>
      have hyr : y = r' := (treeDepth_eq_zero_iff hT' r').mp hd
      rw [hyr] at hxy ⊢
      have hxr : x = r' := (isTreeAncestor_root_iff hT' r').mp hxy
      rw [hxr]
      exact isTreeAncestor_refl R.isTree R.root _
    | succ k ih =>
      have hy : y ≠ r' := by intro h; rw [h, treeDepth_root] at hd; omega
      rcases (isTreeAncestor_iff_eq_or_parent hT' r' hy).mp hxy with rfl | hp
      · exact isTreeAncestor_refl R.isTree R.root _
      · have hdp : treeDepth hT' r' (hT'.parent r' y) = k := by
          have := treeDepth_parent_add_one hT' r' hy
          omega
        have h1 := ih hp hdp
        rw [hp'_eq] at h1
        exact isTreeAncestor_trans R.isTree R.root h1 (hproj_parent y)
  have hbot_leaf : ∀ z : V, IsTreeLeaf hT' r' (b' z) := by
    intro z
    rw [isTreeLeaf_iff]
    intro c hc
    have hc' := (isTreeChild_iff hT' r').mp hc
    have hpc : p' c = .botLeaf z := (hp'_eq c).symm.trans hc'.2
    cases c with
    | botLeaf w => cases hpc
    | orig u =>
      cases hw : findByRank u 1 with
      | some w =>
        rw [hp'_orig_some hw] at hpc
        cases hpc
      | none =>
        rw [hp'_orig_none hw] at hpc
        split_ifs at hpc
    | topSub w =>
      cases hw : findByRank (R.top w.1) (rank w.1 + 1) with
      | some u =>
        rw [hp'_topSub_some hw] at hpc
        cases hpc
      | none =>
        rw [hp'_topSub_none hw] at hpc
        split_ifs at hpc
  have htb' : ∀ z : V, IsTreeAncestor hT' r' (t' z) (b' z) := by
    intro z
    have h1 := ht'_anc_orig z
    have h2 := horig_anc_of_anc (R.top_isAncestor_bot z)
    have h3 : IsTreeAncestor hT' r' (.orig (R.bot z)) (b' z) := by
      have hpar : hT'.parent r' (b' z) = .orig (R.bot z) := hp'_eq (b' z)
      rw [← hpar]
      exact isTreeAncestor_parent hT' r' (b' z)
    exact isTreeAncestor_trans hT' r' (isTreeAncestor_trans hT' r' h1 h2) h3
  have hproj_t' : ∀ z : V, proj (t' z) = R.top z := by
    intro z; simp only [t']; split_ifs <;> rfl
  have hadj' : ∀ z w : V, G.Adj z w ↔
      z ≠ w ∧ ∃ x : NiceNode W V rank,
        x ∈ treeDownwardPath hT' r' (t' z) (b' z) ∧
        x ∈ treeDownwardPath hT' r' (t' w) (b' w) := by
    intro z w
    rw [R.adj_iff z w]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨u, huz, huw⟩
      obtain ⟨huz1, huz2⟩ := (mem_treeDownwardPath_iff R.isTree R.root).mp huz
      obtain ⟨huw1, huw2⟩ := (mem_treeDownwardPath_iff R.isTree R.root).mp huw
      refine ⟨.orig u, (mem_treeDownwardPath_iff hT' r').mpr ?_,
        (mem_treeDownwardPath_iff hT' r').mpr ?_⟩
      · refine ⟨isTreeAncestor_trans hT' r' (ht'_anc_orig z) (horig_anc_of_anc huz1), ?_⟩
        have hpar : hT'.parent r' (b' z) = .orig (R.bot z) := hp'_eq (b' z)
        exact isTreeAncestor_trans hT' r' (horig_anc_of_anc huz2)
          (hpar ▸ isTreeAncestor_parent hT' r' (b' z))
      · refine ⟨isTreeAncestor_trans hT' r' (ht'_anc_orig w) (horig_anc_of_anc huw1), ?_⟩
        have hpar : hT'.parent r' (b' w) = .orig (R.bot w) := hp'_eq (b' w)
        exact isTreeAncestor_trans hT' r' (horig_anc_of_anc huw2)
          (hpar ▸ isTreeAncestor_parent hT' r' (b' w))
    · rintro ⟨x, hxz, hxw⟩
      obtain ⟨hxz1, hxz2⟩ := (mem_treeDownwardPath_iff hT' r').mp hxz
      obtain ⟨hxw1, hxw2⟩ := (mem_treeDownwardPath_iff hT' r').mp hxw
      refine ⟨proj x, (mem_treeDownwardPath_iff R.isTree R.root).mpr ?_,
        (mem_treeDownwardPath_iff R.isTree R.root).mpr ?_⟩
      · exact ⟨hproj_t' z ▸ hproj_anc hxz1, hproj_anc hxz2⟩
      · exact ⟨hproj_t' w ▸ hproj_anc hxw1, hproj_anc hxw2⟩
  let R_nice : RDVRep G (NiceNode W V rank) :=
    { tree := SimpleGraph.parentGraph p'
      isTree := hT'
      root := r'
      top := t'
      bot := b'
      top_isAncestor_bot := htb'
      adj_iff := hadj' }
  have hnice_raw : R_nice.IsNice := by
    refine ⟨?_, ?_, fun z => (R_nice.isLeaf_iff).mpr (hbot_leaf z), ?_⟩
    · intro z w htw
      simp only [R_nice, t'] at htw
      by_cases hz : 0 < rank z <;> by_cases hw : 0 < rank w <;>
        simp only [hz, hw, ↓reduceDIte] at htw
      · injection htw with hsub
        exact congrArg Subtype.val hsub
      · cases htw
      · cases htw
      · injection htw with htop
        exact hrank_inj z w htop (by omega)
    · intro z w hbw
      cases hbw
      rfl
    · intro z hleaf
      have hdesc := (isTreeLeaf_iff_forall_desc_eq hT' r').mp
        (R_nice.isLeaf_iff.mp hleaf) (b' z) (htb' z)
      simp only [R_nice, b', t'] at hdesc
      split_ifs at hdesc
  have hcard_pos : 0 < Fintype.card (NiceNode W V rank) :=
    Fintype.card_pos_iff.mpr ⟨r'⟩
  let m' := Fintype.card (NiceNode W V rank) - 1
  have hm' : m' + 1 = Fintype.card (NiceNode W V rank) := Nat.sub_add_cancel hcard_pos
  let eN : NiceNode W V rank ≃ Fin (m' + 1) :=
    (Fintype.equivFin (NiceNode W V rank)).trans (finCongr hm'.symm)
  let Tfin : SimpleGraph (Fin (m' + 1)) := SimpleGraph.comap eN.symm R_nice.tree
  let iso : Tfin ≃g R_nice.tree :=
    { toEquiv := eN.symm
      map_rel_iff' := Iff.rfl }
  have hTfin : Tfin.IsTree := iso.isTree_iff.mpr R_nice.isTree
  have hanc_iso : ∀ x y : NiceNode W V rank,
      IsTreeAncestor hTfin (eN r') (eN x) (eN y) ↔ IsTreeAncestor R_nice.isTree r' x y := by
    intro x y
    have h1 : iso.toHom (eN y) = y := eN.symm_apply_apply y
    have h2 : iso.toHom (eN r') = r' := eN.symm_apply_apply r'
    let q : R_nice.tree.Walk y r' :=
      ((hTfin.pathTo (eN r') (eN y)).map iso.toHom).copy h1 h2
    have hqp : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_map]
      exact (hTfin.isPath_pathTo (eN r') (eN y)).support_nodup.map eN.symm.injective
    have hq_eq : q = R_nice.isTree.pathTo r' y := R_nice.isTree.eq_pathTo r' hqp
    have hsupp : (R_nice.isTree.pathTo r' y).support =
        ((hTfin.pathTo (eN r') (eN y)).map iso.toHom).support := by
      rw [← hq_eq, SimpleGraph.Walk.support_copy]
    rw [isTreeAncestor_iff, isTreeAncestor_iff, hsupp, SimpleGraph.Walk.support_map,
      List.mem_map]
    constructor
    · intro h
      exact ⟨eN x, h, eN.symm_apply_apply x⟩
    · rintro ⟨a, ha, hax⟩
      have hax' : a = eN x := by
        calc a = eN (eN.symm a) := (eN.apply_symm_apply a).symm
          _ = eN x := congrArg eN hax
      exact hax' ▸ ha
  let R' : RDVRep G (Fin (m' + 1)) :=
    { tree := Tfin
      isTree := hTfin
      root := eN r'
      top := fun z => eN (R_nice.top z)
      bot := fun z => eN (R_nice.bot z)
      top_isAncestor_bot := fun z => (hanc_iso _ _).mpr (R_nice.top_isAncestor_bot z)
      adj_iff := fun z w => by
        rw [R_nice.adj_iff z w]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨x, hxz, hxw⟩
          obtain ⟨hxz1, hxz2⟩ := (mem_treeDownwardPath_iff R_nice.isTree r').mp hxz
          obtain ⟨hxw1, hxw2⟩ := (mem_treeDownwardPath_iff R_nice.isTree r').mp hxw
          exact ⟨eN x, (mem_treeDownwardPath_iff hTfin (eN r')).mpr
              ⟨(hanc_iso _ _).mpr hxz1, (hanc_iso _ _).mpr hxz2⟩,
            (mem_treeDownwardPath_iff hTfin (eN r')).mpr
              ⟨(hanc_iso _ _).mpr hxw1, (hanc_iso _ _).mpr hxw2⟩⟩
        · rintro ⟨i, hiz, hiw⟩
          obtain ⟨hiz1, hiz2⟩ := (mem_treeDownwardPath_iff hTfin (eN r')).mp hiz
          obtain ⟨hiw1, hiw2⟩ := (mem_treeDownwardPath_iff hTfin (eN r')).mp hiw
          refine ⟨eN.symm i, (mem_treeDownwardPath_iff R_nice.isTree r').mpr ?_,
            (mem_treeDownwardPath_iff R_nice.isTree r').mpr ?_⟩
          · exact ⟨(hanc_iso _ _).mp (by simpa using hiz1),
              (hanc_iso _ _).mp (by simpa using hiz2)⟩
          · exact ⟨(hanc_iso _ _).mp (by simpa using hiw1),
              (hanc_iso _ _).mp (by simpa using hiw2)⟩ }
  have hleaf_iso : ∀ x : NiceNode W V rank,
      R'.IsLeaf (eN x) ↔ R_nice.IsLeaf x := by
    intro x
    rw [R'.isLeaf_iff, R_nice.isLeaf_iff, isTreeLeaf_iff_forall_desc_eq,
      isTreeLeaf_iff_forall_desc_eq]
    constructor
    · intro h y hxy
      exact eN.injective (h (eN y) ((hanc_iso x y).mpr hxy))
    · intro h i hxi
      have hi : eN.symm i = x := h (eN.symm i) ((hanc_iso x (eN.symm i)).mp (by simpa using hxi))
      rw [← hi, eN.apply_symm_apply]
  have hnice' : R'.IsNice :=
    { top_injective := fun z w h => hnice_raw.top_injective (eN.injective h)
      bot_injective := fun z w h => hnice_raw.bot_injective (eN.injective h)
      bot_isLeaf := fun z => (hleaf_iso _).mpr (hnice_raw.bot_isLeaf z)
      top_not_isLeaf := fun z h => hnice_raw.top_not_isLeaf z ((hleaf_iso _).mp h) }
  exact ⟨m', R', hnice', hm'.symm ▸ card_niceNode_le rank⟩

end NiceConstruction

end Papers.arxiv_2601_04626
