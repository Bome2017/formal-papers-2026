module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Haruki Umezaki, Takuya
   Mieno, Yuto Nakashima, Shunsuke Inenaga, "Online computation of maximal closed substrings",
   arXiv:2607.00612, https://arxiv.org/abs/2607.00612. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00612.LinkCutTreeBase

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup

/-!
# Auxiliary Splay-Forest Invariant and Sleator–Tarjan `splay` Analysis

This module establishes the structural representation relation `RepresentsTree`, proves exact
functional correspondence between pointer-array splaying (`LCTState.collectFrames` +
`LCTState.splayUpPtr`) and `Cslib.DataStructure.SplayTree.splayUp`, defines the full link-cut
tree invariant `LCTInv` and Sleator–Tarjan potential `splayPotential`, and proves `splay_spec`
(invariant preservation and the Access-Lemma amortized bound via
`Cslib.DataStructure.SplayTree.splayUp_splayTime_amortized_le`).

## Main definitions

* `Papers.arxiv_2607_00612.RepresentsTree`, `toAuxTree`, `FrameRep`: structural relation
  between array-backed link-cut pointers and `BinaryTree ℕ` / `Frame ℕ`.
* `Papers.arxiv_2607_00612.auxRoots`, `splayPotential`, `LCTInv`: auxiliary root set,
  Sleator–Tarjan rank-sum potential, and full link-cut tree invariant.

## Main results

* `Papers.arxiv_2607_00612.collectFrames_spec`, `splayUpPtr_spec`: exact correspondence of
  bottom-up pointer splaying with `Cslib.DataStructure.SplayTree.splayUp`.
* `Papers.arxiv_2607_00612.LCTState.splay_spec`, `LCTState.splay_amortized_log`:
  invariant preservation and Sleator–Tarjan Access-Lemma bound for `LCTState.splay`.

## References

* Daniel Dominic Sleator and Robert Endre Tarjan, *A data structure for dynamic trees*,
  Journal of Computer and System Sciences 26(3), pp. 362–391, 1983.
* Daniel Dominic Sleator and Robert Endre Tarjan, *Self-adjusting binary search trees*,
  Journal of the ACM 32(3), pp. 652–686, 1985.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean
open Cslib.DataStructure.SplayTree

section Representation

/-- Structural representation relation between a pointer `o : Option ℕ` in `nodes : Array LCTNode`
and a finite `BinaryTree ℕ`. Inspects `auxParent` only on strict children inside the tree. -/
@[expose] def RepresentsTree (nodes : Array LCTNode) (N : ℕ) : Option ℕ → BinaryTree ℕ → Prop
  | none, .nil => True
  | some v, .node a l r =>
    v = a ∧ v < N ∧
    let nd := getLCT nodes v
    nd.minNode = leftmost v l ∧
    RepresentsTree nodes N nd.left l ∧
    RepresentsTree nodes N nd.right r ∧
    (∀ lv, nd.left = some lv → (getLCT nodes lv).auxParent = some v) ∧
    (∀ rv, nd.right = some rv → (getLCT nodes rv).auxParent = some v)
  | _, _ => False

@[simp] theorem representsTree_none_nil (nodes : Array LCTNode) (N : ℕ) :
    RepresentsTree nodes N none .nil := trivial

theorem representsTree_some_node_iff (nodes : Array LCTNode) (N v a : ℕ) (l r : BinaryTree ℕ) :
    RepresentsTree nodes N (some v) (.node a l r) ↔
      v = a ∧ v < N ∧ (getLCT nodes v).minNode = leftmost v l ∧
      RepresentsTree nodes N (getLCT nodes v).left l ∧
      RepresentsTree nodes N (getLCT nodes v).right r ∧
      (∀ lv, (getLCT nodes v).left = some lv → (getLCT nodes lv).auxParent = some v) ∧
      (∀ rv, (getLCT nodes v).right = some rv → (getLCT nodes rv).auxParent = some v) := Iff.rfl

theorem RepresentsTree.rootKey_eq {nodes : Array LCTNode} {N : ℕ} {o : Option ℕ} {t : BinaryTree ℕ}
    (h : RepresentsTree nodes N o t) : o = rootKey t := by
  cases o <;> cases t
  · rfl
  · exact False.elim h
  · exact False.elim h
  · exact congrArg some h.1

theorem RepresentsTree.mem_of_root {nodes : Array LCTNode} {N : ℕ} {o : Option ℕ} {t : BinaryTree ℕ}
    (h : RepresentsTree nodes N o t) {v : ℕ} (ho : o = some v) : v ∈ inOrder t := by
  have hrk := h.rootKey_eq
  rw [ho] at hrk
  cases t with
  | nil => simp [rootKey] at hrk
  | node a _ _ => simp only [rootKey, Option.some.injEq] at hrk; subst hrk; simp

theorem RepresentsTree.ne_of_not_mem {nodes : Array LCTNode} {N : ℕ} {o : Option ℕ}
    {t : BinaryTree ℕ} (h : RepresentsTree nodes N o t) {w : ℕ} (hw : w ∉ inOrder t) :
    some w ≠ o := fun hEq => hw (h.mem_of_root hEq.symm)

theorem RepresentsTree.mem_lt {nodes : Array LCTNode} {N : ℕ} {o : Option ℕ} {t : BinaryTree ℕ}
    (h : RepresentsTree nodes N o t) {u : ℕ} (hu : u ∈ inOrder t) : u < N := by
  induction t generalizing o with
  | nil => simp at hu
  | node a l r ihl ihr =>
    cases o with
    | none => exact False.elim h
    | some v =>
      rcases h with ⟨rfl, hv, _, hl, hr, _, _⟩
      simp only [inOrder_node, List.mem_append, List.mem_singleton] at hu
      rcases hu with (h1 | rfl) | h2
      · exact ihl hl h1
      · exact hv
      · exact ihr hr h2

/-- Frame lemma: on a nodup tree `t`, `RepresentsTree` depends only on `left, right, minNode` of
vertices in `t`, and `auxParent` of strict non-root vertices in `t`. -/
theorem RepresentsTree.congr {n₁ n₂ : Array LCTNode} {N : ℕ} {o : Option ℕ} {t : BinaryTree ℕ}
    (h : RepresentsTree n₁ N o t) (hnodup : (inOrder t).Nodup)
    (hfields : ∀ u ∈ inOrder t,
      (getLCT n₂ u).left = (getLCT n₁ u).left ∧
      (getLCT n₂ u).right = (getLCT n₁ u).right ∧
      (getLCT n₂ u).minNode = (getLCT n₁ u).minNode)
    (hap : ∀ u ∈ inOrder t, some u ≠ o →
      (getLCT n₂ u).auxParent = (getLCT n₁ u).auxParent) :
    RepresentsTree n₂ N o t := by
  induction t generalizing o with
  | nil =>
    cases o with
    | none => trivial
    | some _ => exact False.elim h
  | node a l r ihl ihr =>
    cases o with
    | none => exact False.elim h
    | some v =>
      rcases h with ⟨rfl, hv, hmn, hl, hr, hapl, hapr⟩
      obtain ⟨hfl, hfr, hfmn⟩ := hfields v (by simp)
      obtain ⟨hl_nd, hr_nd, hv_nl, hv_nr, _⟩ := nodup_inOrder_node hnodup
      refine ⟨rfl, hv, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfmn]; exact hmn
      · rw [hfl]
        exact ihl hl hl_nd
          (fun u hu => hfields u (by simp [hu]))
          (fun u hu _ => hap u (by simp [hu]) (fun hEq => by
            cases Option.some.inj hEq; exact hv_nl hu))
      · rw [hfr]
        exact ihr hr hr_nd
          (fun u hu => hfields u (by simp [hu]))
          (fun u hu _ => hap u (by simp [hu]) (fun hEq => by
            cases Option.some.inj hEq; exact hv_nr hu))
      · intro lv hlv
        rw [hfl] at hlv
        have hlv_mem : lv ∈ inOrder l := hl.mem_of_root hlv
        have hlv_ne : lv ≠ v := fun hEq => hv_nl (hEq ▸ hlv_mem)
        rw [hap lv (by simp [hlv_mem]) (by simp [hlv_ne])]; exact hapl lv hlv
      · intro rv hrv
        rw [hfr] at hrv
        have hrv_mem : rv ∈ inOrder r := hr.mem_of_root hrv
        have hrv_ne : rv ≠ v := fun hEq => hv_nr (hEq ▸ hrv_mem)
        rw [hap rv (by simp [hrv_mem]) (by simp [hrv_ne])]; exact hapr rv hrv

/-- Every non-root vertex in a represented tree has `auxParent.isSome`. -/
theorem RepresentsTree.auxParent_some_of_mem_ne {nodes : Array LCTNode} {N : ℕ}
    {r : ℕ} {t : BinaryTree ℕ} (h : RepresentsTree nodes N (some r) t)
    (hnodup : (inOrder t).Nodup) {u : ℕ} (hu : u ∈ inOrder t) (hne : u ≠ r) :
    ∃ p ∈ inOrder t, (getLCT nodes u).auxParent = some p := by
  induction t generalizing r with
  | nil => exact False.elim h
  | node a l r' ihl ihr =>
    rcases h with ⟨rfl, _, _, hl, hr, hapl, hapr⟩
    obtain ⟨hl_nd, hr_nd, _, _, _⟩ := nodup_inOrder_node hnodup
    simp only [inOrder_node, List.mem_append, List.mem_singleton] at hu
    rcases hu with (hlm | rfl) | hrm
    · cases hlo : (getLCT nodes r).left with
      | none =>
        have := hl.rootKey_eq; rw [hlo] at this
        cases l with | nil => simp at hlm | node _ _ _ => simp [rootKey] at this
      | some lv =>
        rw [hlo] at hl
        by_cases hulv : u = lv
        · subst u; exact ⟨r, by simp, hapl lv hlo⟩
        · obtain ⟨p, hp_mem, hp_eq⟩ := ihl hl hl_nd hlm hulv
          exact ⟨p, by simp [hp_mem], hp_eq⟩
    · exact absurd rfl hne
    · cases hro : (getLCT nodes r).right with
      | none =>
        have := hr.rootKey_eq; rw [hro] at this
        cases r' with | nil => simp at hrm | node _ _ _ => simp [rootKey] at this
      | some rv =>
        rw [hro] at hr
        by_cases hurv : u = rv
        · subst u; exact ⟨r, by simp, hapr rv hro⟩
        · obtain ⟨p, hp_mem, hp_eq⟩ := ihr hr hr_nd hrm hurv
          exact ⟨p, by simp [hp_mem], hp_eq⟩

/-- Computable extraction of a `BinaryTree ℕ` from `nodes` with fuel. -/
@[expose] def toAuxTree (nodes : Array LCTNode) : ℕ → Option ℕ → BinaryTree ℕ
  | 0, _ => .nil
  | _, none => .nil
  | fuel + 1, some v =>
    let nd := getLCT nodes v
    .node v (toAuxTree nodes fuel nd.left) (toAuxTree nodes fuel nd.right)

theorem toAuxTree_eq_of_represents {nodes : Array LCTNode} {N : ℕ} {o : Option ℕ}
    {t : BinaryTree ℕ} (h : RepresentsTree nodes N o t) {fuel : ℕ}
    (hf : (inOrder t).length ≤ fuel) :
    toAuxTree nodes fuel o = t := by
  induction t generalizing o fuel with
  | nil =>
    cases o with
    | none => cases fuel <;> rfl
    | some _ => exact False.elim h
  | node a l r ihl ihr =>
    cases o with
    | none => exact False.elim h
    | some v =>
      rcases h with ⟨rfl, _, _, hl, hr, _, _⟩
      cases fuel with
      | zero => simp at hf
      | succ f =>
        simp only [inOrder_node, List.length_append, List.length_singleton] at hf
        have h1 : (inOrder l).length ≤ f := by omega
        have h2 : (inOrder r).length ≤ f := by omega
        simp only [toAuxTree, ihl hl h1, ihr hr h2]

theorem RepresentsTree.unique {nodes : Array LCTNode} {N : ℕ} {o : Option ℕ}
    {t₁ t₂ : BinaryTree ℕ} (h1 : RepresentsTree nodes N o t₁) (h2 : RepresentsTree nodes N o t₂) :
    t₁ = t₂ := by
  set f := max (inOrder t₁).length (inOrder t₂).length
  rw [← toAuxTree_eq_of_represents h1 (le_max_left _ _),
    ← toAuxTree_eq_of_represents h2 (le_max_right _ _)]

/-! ### Low-level `Array LCTNode` Update Helpers -/

theorem size_setLCT (nodes : Array LCTNode) (v : ℕ) (nd : LCTNode) :
    (setLCT nodes v nd).size = nodes.size := by
  rw [setLCT_eq_dite]; split_ifs <;> simp

theorem getLCT_setLCT_self {nodes : Array LCTNode} {v : ℕ} (hv : v < nodes.size) (nd : LCTNode) :
    getLCT (setLCT nodes v nd) v = nd := by
  simp [setLCT_eq_dite, hv, getLCT_eq_getD, Array.getD]

theorem getLCT_setLCT_ne {nodes : Array LCTNode} {u v : ℕ} (h : u ≠ v) (nd : LCTNode) :
    getLCT (setLCT nodes v nd) u = getLCT nodes u := by
  rw [setLCT_eq_dite]
  split_ifs with hv
  · by_cases hu : u < nodes.size
    · simp [getLCT_eq_getD, Array.getD, hu, Array.getElem_set_ne hv hu h.symm]
    · simp [getLCT_eq_getD, Array.getD, hu]
  · rfl

theorem size_setOpt (arr : Array (Option ℕ)) (v : ℕ) (val : Option ℕ) :
    (setOpt arr v val).size = arr.size := by
  rw [setOpt_eq_dite]; split_ifs <;> simp

theorem getD_setOpt_self {arr : Array (Option ℕ)} {v : ℕ} (hv : v < arr.size) (val : Option ℕ) :
    (setOpt arr v val).getD v none = val := by
  simp [setOpt_eq_dite, hv, Array.getD]

theorem getD_setOpt_ne {arr : Array (Option ℕ)} {u v : ℕ} (h : u ≠ v) (val : Option ℕ) :
    (setOpt arr v val).getD u none = arr.getD u none := by
  rw [setOpt_eq_dite]
  split_ifs with hv
  · by_cases hu : u < arr.size
    · simp [Array.getD, hu, Array.getElem_set_ne hv hu h.symm]
    · simp [Array.getD, hu]
  · rfl

theorem size_setAuxParentOpt (nodes : Array LCTNode) (o pOpt : Option ℕ) :
    (LCTState.setAuxParentOpt nodes o pOpt).size = nodes.size := by
  cases o <;> simp [LCTState.setAuxParentOpt_some, size_setLCT]

theorem getLCT_setAuxParentOpt_ne (nodes : Array LCTNode) (o pOpt : Option ℕ) {u : ℕ}
    (hne : some u ≠ o) :
    getLCT (LCTState.setAuxParentOpt nodes o pOpt) u = getLCT nodes u := by
  cases o with
  | none => rfl
  | some c =>
    have huc : u ≠ c := fun h => hne (by rw [h])
    exact getLCT_setLCT_ne huc _

theorem getLCT_setAuxParentOpt_fields (nodes : Array LCTNode) (o pOpt : Option ℕ) (u : ℕ) :
    (getLCT (LCTState.setAuxParentOpt nodes o pOpt) u).left = (getLCT nodes u).left ∧
    (getLCT (LCTState.setAuxParentOpt nodes o pOpt) u).right = (getLCT nodes u).right ∧
    (getLCT (LCTState.setAuxParentOpt nodes o pOpt) u).minNode = (getLCT nodes u).minNode ∧
    (getLCT (LCTState.setAuxParentOpt nodes o pOpt) u).pathParent = (getLCT nodes u).pathParent ∧
    (getLCT (LCTState.setAuxParentOpt nodes o pOpt) u).leafLabel = (getLCT nodes u).leafLabel := by
  cases o with
  | none => simp
  | some c =>
    by_cases huc : u = c
    · subst u
      simp only [LCTState.setAuxParentOpt_some]
      by_cases hc : c < nodes.size
      · rw [getLCT_setLCT_self hc]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [setLCT_eq_dite]; simp [hc]
    · simp [LCTState.setAuxParentOpt_some, getLCT_setLCT_ne huc]

theorem getLCT_setAuxParentOpt_self {nodes : Array LCTNode} {c : ℕ} (hc : c < nodes.size)
    (pOpt : Option ℕ) :
    (getLCT (LCTState.setAuxParentOpt nodes (some c) pOpt) c).auxParent = pOpt := by
  simp [LCTState.setAuxParentOpt_some, getLCT_setLCT_self hc]

theorem size_setChildren (nodes : Array LCTNode) (u : ℕ) (l r : Option ℕ) :
    (LCTState.setChildren nodes u l r).size = nodes.size := by
  simp [LCTState.setChildren_eq, size_setAuxParentOpt, size_setLCT]

/-- Core specification of `setChildren nodes u l r`. -/
theorem setChildren_spec {nodes : Array LCTNode} {N : ℕ} (hsz : nodes.size = N)
    {u : ℕ} {l r : Option ℕ} {lTree rTree : BinaryTree ℕ}
    (hu : u < N)
    (hl : RepresentsTree nodes N l lTree) (hr : RepresentsTree nodes N r rTree)
    (hnodup : (inOrder (.node u lTree rTree)).Nodup) :
    let nodes' := LCTState.setChildren nodes u l r
    nodes'.size = N ∧
    RepresentsTree nodes' N (some u) (.node u lTree rTree) ∧
    (∀ w, (getLCT nodes' w).pathParent = (getLCT nodes w).pathParent ∧
          (getLCT nodes' w).leafLabel = (getLCT nodes w).leafLabel) ∧
    (∀ w, w ≠ u →
      (getLCT nodes' w).left = (getLCT nodes w).left ∧
      (getLCT nodes' w).right = (getLCT nodes w).right ∧
      (getLCT nodes' w).minNode = (getLCT nodes w).minNode) ∧
    (∀ w, some w ≠ l → some w ≠ r →
      (getLCT nodes' w).auxParent = (getLCT nodes w).auxParent) := by
  set mn := match l with | none => u | some lv => (getLCT nodes lv).minNode
  set n1 := setLCT nodes u { getLCT nodes u with left := l, right := r, minNode := mn }
  set n2 := LCTState.setAuxParentOpt n1 l (some u)
  set n3 := LCTState.setAuxParentOpt n2 r (some u)
  have hsc_eq : LCTState.setChildren nodes u l r = n3 := rfl
  dsimp only
  rw [hsc_eq]
  have hsz1 : n1.size = N := by rw [size_setLCT, hsz]
  have hsz2 : n2.size = N := by rw [size_setAuxParentOpt, hsz1]
  have hsz3 : n3.size = N := by rw [size_setAuxParentOpt, hsz2]
  obtain ⟨hl_nd, hr_nd, hu_nl, hu_nr, hlr_disj⟩ := nodup_inOrder_node hnodup
  have hfields_w : ∀ w, w ≠ u →
      (getLCT n3 w).left = (getLCT nodes w).left ∧
      (getLCT n3 w).right = (getLCT nodes w).right ∧
      (getLCT n3 w).minNode = (getLCT nodes w).minNode := by
    intro w hwu
    have h3 := getLCT_setAuxParentOpt_fields n2 r (some u) w
    have h2 := getLCT_setAuxParentOpt_fields n1 l (some u) w
    have h1 : getLCT n1 w = getLCT nodes w := getLCT_setLCT_ne hwu _
    exact ⟨by rw [h3.1, h2.1, h1], by rw [h3.2.1, h2.2.1, h1], by rw [h3.2.2.1, h2.2.2.1, h1]⟩
  have hap_w : ∀ w, some w ≠ l → some w ≠ r →
      (getLCT n3 w).auxParent = (getLCT nodes w).auxParent := by
    intro w hwl hwr
    rw [getLCT_setAuxParentOpt_ne n2 r (some u) hwr,
      getLCT_setAuxParentOpt_ne n1 l (some u) hwl]
    by_cases hwu : w = u
    · subst w; simp [n1, getLCT_setLCT_self (hsz.symm ▸ hu)]
    · rw [getLCT_setLCT_ne hwu]
  have hpplbl_w : ∀ w, (getLCT n3 w).pathParent = (getLCT nodes w).pathParent ∧
      (getLCT n3 w).leafLabel = (getLCT nodes w).leafLabel := by
    intro w
    have h3 := getLCT_setAuxParentOpt_fields n2 r (some u) w
    have h2 := getLCT_setAuxParentOpt_fields n1 l (some u) w
    by_cases hwu : w = u
    · subst w
      have h1 : getLCT n1 u = { getLCT nodes u with left := l, right := r, minNode := mn } :=
        getLCT_setLCT_self (hsz.symm ▸ hu) _
      exact ⟨by rw [h3.2.2.2.1, h2.2.2.2.1, h1], by rw [h3.2.2.2.2, h2.2.2.2.2, h1]⟩
    · have h1 : getLCT n1 w = getLCT nodes w := getLCT_setLCT_ne hwu _
      exact ⟨by rw [h3.2.2.2.1, h2.2.2.2.1, h1], by rw [h3.2.2.2.2, h2.2.2.2.2, h1]⟩
  have hu_fields : (getLCT n3 u).left = l ∧ (getLCT n3 u).right = r ∧
      (getLCT n3 u).minNode = mn := by
    have h3 := getLCT_setAuxParentOpt_fields n2 r (some u) u
    have h2 := getLCT_setAuxParentOpt_fields n1 l (some u) u
    have h1 : getLCT n1 u = { getLCT nodes u with left := l, right := r, minNode := mn } :=
      getLCT_setLCT_self (hsz.symm ▸ hu) _
    exact ⟨by rw [h3.1, h2.1, h1], by rw [h3.2.1, h2.2.1, h1], by rw [h3.2.2.1, h2.2.2.1, h1]⟩
  have hmn_eq : mn = leftmost u lTree := by
    cases l with
    | none => cases lTree with | nil => rfl | node _ _ _ => exact False.elim hl
    | some lv =>
      cases lTree with
      | nil => exact False.elim hl
      | node b ll lr => rcases hl with ⟨rfl, _, hmnl, _, _, _, _⟩; simpa [mn] using hmnl
  have hl' : RepresentsTree n3 N l lTree :=
    hl.congr hl_nd
      (fun w hw => hfields_w w (fun h => hu_nl (h ▸ hw)))
      (fun w hw hne => hap_w w hne (hr.ne_of_not_mem (hlr_disj w hw)))
  have hr' : RepresentsTree n3 N r rTree :=
    hr.congr hr_nd
      (fun w hw => hfields_w w (fun h => hu_nr (h ▸ hw)))
      (fun w hw hne => hap_w w (hl.ne_of_not_mem (fun h => hlr_disj w h hw)) hne)
  refine ⟨hsz3, ⟨rfl, hu, ?_, ?_, ?_, ?_, ?_⟩, hpplbl_w, hfields_w, hap_w⟩
  · rw [hu_fields.2.2, hmn_eq]
  · rw [hu_fields.1]; exact hl'
  · rw [hu_fields.2.1]; exact hr'
  · intro lv hlv
    rw [hu_fields.1] at hlv; subst l
    have hlv_lt : lv < N := hl.mem_lt (hl.mem_of_root rfl)
    have hlv_ne_r : some lv ≠ r := hr.ne_of_not_mem (hlr_disj lv (hl.mem_of_root rfl))
    rw [getLCT_setAuxParentOpt_ne n2 r (some u) hlv_ne_r]
    exact getLCT_setAuxParentOpt_self (hsz1.symm ▸ hlv_lt) (some u)
  · intro rv hrv
    rw [hu_fields.2.1] at hrv; subst r
    have hrv_lt : rv < N := hr.mem_lt (hr.mem_of_root rfl)
    exact getLCT_setAuxParentOpt_self (hsz2.symm ▸ hrv_lt) (some u)

/-- Any vertex `w` outside `inOrder (.node u lTree rTree)` is completely untouched by
`setChildren nodes u l r`. -/
theorem setChildren_untouched {nodes : Array LCTNode} {N u : ℕ} {l r : Option ℕ}
    {lTree rTree : BinaryTree ℕ} (hsz : nodes.size = N) (hu : u < N)
    (hl : RepresentsTree nodes N l lTree) (hr : RepresentsTree nodes N r rTree)
    (hnodup : (inOrder (.node u lTree rTree)).Nodup)
    {w : ℕ} (hw : w ∉ inOrder (.node u lTree rTree)) :
    getLCT (LCTState.setChildren nodes u l r) w = getLCT nodes w := by
  have hsc := setChildren_spec hsz hu hl hr hnodup
  have hwu : w ≠ u := fun h => hw (by simp [h])
  have hwl : some w ≠ l := hl.ne_of_not_mem (fun h => hw (by simp [h]))
  have hwr : some w ≠ r := hr.ne_of_not_mem (fun h => hw (by simp [h]))
  have hf := hsc.2.2.2.1 w hwu
  have hap := hsc.2.2.2.2 w hwl hwr
  have hpp := hsc.2.2.1 w
  ext <;> simp [hf.1, hf.2.1, hf.2.2, hap, hpp.1, hpp.2]

/-- Any represented tree `t'` disjoint from `inOrder (.node u lTree rTree)` remains represented
after `setChildren nodes u l r`. -/
theorem setChildren_preserves_disj {nodes : Array LCTNode} {N u : ℕ} {l r : Option ℕ}
    {lTree rTree t' : BinaryTree ℕ} {o' : Option ℕ}
    (hsz : nodes.size = N) (hu : u < N)
    (hl : RepresentsTree nodes N l lTree) (hr : RepresentsTree nodes N r rTree)
    (hnodup : (inOrder (.node u lTree rTree)).Nodup)
    (ht' : RepresentsTree nodes N o' t') (ht'_nd : (inOrder t').Nodup)
    (hdisj : ∀ w ∈ inOrder t', w ∉ inOrder (.node u lTree rTree)) :
    RepresentsTree (LCTState.setChildren nodes u l r) N o' t' :=
  ht'.congr ht'_nd
    (fun w hw => by
      rw [setChildren_untouched hsz hu hl hr hnodup (hdisj w hw)]; exact ⟨rfl, rfl, rfl⟩)
    (fun w hw _ => by rw [setChildren_untouched hsz hu hl hr hnodup (hdisj w hw)])

/-! ### Zipper Representation (`FrameRep`), `collectFrames_spec`, and `splayUpPtr_spec` -/

/-- Representation relation between a pointer frame list `pctx` and a `BinaryTree` zipper `ctx`.
-/
def FrameRep (nodes : Array LCTNode) (N : ℕ) : List PtrFrame → List (Frame ℕ) → Prop
  | [], [] => True
  | .left p rPtr :: pctx, .left p' rTree :: ctx =>
    p = p' ∧ p < N ∧ RepresentsTree nodes N rPtr rTree ∧ FrameRep nodes N pctx ctx
  | .right lPtr p :: pctx, .right lTree p' :: ctx =>
    p = p' ∧ p < N ∧ RepresentsTree nodes N lPtr lTree ∧ FrameRep nodes N pctx ctx
  | _, _ => False

theorem FrameRep.length_eq {nodes : Array LCTNode} {N : ℕ} {pctx : List PtrFrame}
    {ctx : List (Frame ℕ)} (h : FrameRep nodes N pctx ctx) : pctx.length = ctx.length := by
  induction pctx generalizing ctx with
  | nil => cases ctx <;> simp [FrameRep] at h ⊢
  | cons pf pctx ih =>
    cases ctx with
    | nil => simp [FrameRep] at h
    | cons f ctx =>
      cases pf <;> cases f <;> simp only [FrameRep] at h
      · simp [ih h.2.2.2]
      · simp [ih h.2.2.2]

/-- Extracting `Nodup` of a plugged subtree from `Nodup` of the outer `plug`. -/
theorem nodup_of_nodup_plug {α : Type*} {t : BinaryTree α} {ctx : List (Frame α)}
    (h : (inOrder (plug t ctx)).Nodup) : (inOrder t).Nodup := by
  induction ctx generalizing t with
  | nil => exact h
  | cons f rest ih =>
    cases f with
    | left p r => exact (nodup_inOrder_node (ih (t := .node p t r) h)).1
    | right l p => exact (nodup_inOrder_node (ih (t := .node p l t) h)).2.1

theorem FrameRep.congr {n₁ n₂ : Array LCTNode} {N : ℕ} {pctx : List PtrFrame}
    {ctx : List (Frame ℕ)} {sub : BinaryTree ℕ}
    (h : FrameRep n₁ N pctx ctx)
    (hnodup : (inOrder (plug sub ctx)).Nodup)
    (heq : ∀ u ∈ inOrder (plug sub ctx), u ∉ inOrder sub → getLCT n₂ u = getLCT n₁ u) :
    FrameRep n₂ N pctx ctx := by
  induction pctx generalizing ctx sub with
  | nil => cases ctx <;> exact h
  | cons pf rest ih =>
    cases ctx with
    | nil => simp [FrameRep] at h
    | cons f ctx' =>
      cases pf <;> cases f <;> simp only [FrameRep] at h
      · rcases h with ⟨rfl, hp_lt, hr_rep, hrest⟩
        simp only [plug_left] at hnodup heq
        have hnd_p := nodup_of_nodup_plug hnodup
        obtain ⟨_, hr_nd, _, _, hdisj⟩ := nodup_inOrder_node hnd_p
        refine ⟨rfl, hp_lt, hr_rep.congr hr_nd ?_ ?_, ih hrest hnodup ?_⟩
        · intro u hu
          rw [heq u (inOrder_plug_cons _ ctx' u (by simp [hu])) (fun hm => hdisj u hm hu)]
          exact ⟨rfl, rfl, rfl⟩
        · intro u hu _
          rw [heq u (inOrder_plug_cons _ ctx' u (by simp [hu])) (fun hm => hdisj u hm hu)]
        · intro u hu hnot
          exact heq u hu (fun hm => hnot (by simp [hm]))
      · rcases h with ⟨rfl, hp_lt, hl_rep, hrest⟩
        simp only [plug_right] at hnodup heq
        have hnd_p := nodup_of_nodup_plug hnodup
        obtain ⟨hl_nd, _, _, _, hdisj⟩ := nodup_inOrder_node hnd_p
        refine ⟨rfl, hp_lt, hl_rep.congr hl_nd ?_ ?_, ih hrest hnodup ?_⟩
        · intro u hu
          rw [heq u (inOrder_plug_cons _ ctx' u (by simp [hu])) (fun hm => hdisj u hu hm)]
          exact ⟨rfl, rfl, rfl⟩
        · intro u hu _
          rw [heq u (inOrder_plug_cons _ ctx' u (by simp [hu])) (fun hm => hdisj u hu hm)]
        · intro u hu hnot
          exact heq u hu (fun hm => hnot (by simp [hm]))

/-- Every vertex in `inOrder t` has a focus `(l, r, ctx)` with `plug (.node v l r) ctx = t`. -/
theorem exists_focus_of_mem_inOrder {α : Type*} (t : BinaryTree α) {v : α} (hv : v ∈ inOrder t) :
    ∃ l r ctx, plug (.node v l r) ctx = t := by
  induction t with
  | nil => simp at hv
  | node a l r ihl ihr =>
    simp only [inOrder_node, List.mem_append, List.mem_singleton] at hv
    rcases hv with (hl | rfl) | hr
    · obtain ⟨l', r', ctx, hplug⟩ := ihl hl
      exact ⟨l', r', ctx ++ [.left a r], by rw [plug_append, hplug]; rfl⟩
    · exact ⟨l, r, [], rfl⟩
    · obtain ⟨l', r', ctx, hplug⟩ := ihr hr
      exact ⟨l', r', ctx ++ [.right l a], by rw [plug_append, hplug]; rfl⟩

/-- `ctx.length < (inOrder (plug (.node v l r) ctx)).length`. -/
theorem length_ctx_lt_inOrder_plug {α : Type*} (v : α) (l r : BinaryTree α)
    (ctx : List (Frame α)) :
    ctx.length < (inOrder (plug (.node v l r) ctx)).length := by
  have haux : ∀ (t : BinaryTree α) (c : List (Frame α)),
      c.length + (inOrder t).length ≤ (inOrder (plug t c)).length := by
    intro t c
    induction c generalizing t with
    | nil => simp
    | cons f rest ih =>
      cases f with
      | left p rr =>
        have h1 := ih (.node p t rr)
        simp only [inOrder_node, List.length_append, List.length_singleton] at h1
        simp only [plug_left, List.length_cons]
        omega
      | right ll p =>
        have h1 := ih (.node p ll t)
        simp only [inOrder_node, List.length_append, List.length_singleton] at h1
        simp only [plug_right, List.length_cons]
        omega
  have h1 := haux (.node v l r) ctx
  simp only [inOrder_node, List.length_append, List.length_singleton] at h1
  omega

/-- Helper: if `plug t c` is represented, then `t` is represented at some pointer `o`. -/
private theorem representsTree_of_plug {nodes : Array LCTNode} {N : ℕ} {ro : Option ℕ}
    {t : BinaryTree ℕ} {c : List (Frame ℕ)} (h : RepresentsTree nodes N ro (plug t c)) :
    ∃ o, RepresentsTree nodes N o t := by
  induction c generalizing t with
  | nil => exact ⟨ro, h⟩
  | cons cf cs ih =>
    cases cf with
    | left p r =>
      obtain ⟨op, hop⟩ := ih (t := .node p t r) h
      cases op with
      | none => exact False.elim hop
      | some pv => exact ⟨(getLCT nodes pv).left, hop.2.2.2.1⟩
    | right l p =>
      obtain ⟨op, hop⟩ := ih (t := .node p l t) h
      cases op with
      | none => exact False.elim hop
      | some pv => exact ⟨(getLCT nodes pv).right, hop.2.2.2.2.1⟩

/-- Specification of `collectFrames`. -/
theorem collectFrames_spec {nodes : Array LCTNode} {N r v : ℕ}
    {lTree rTree : BinaryTree ℕ} {ctx : List (Frame ℕ)}
    (hrep : RepresentsTree nodes N (some r) (plug (.node v lTree rTree) ctx))
    (hroot_ap : (getLCT nodes r).auxParent = none)
    (hnodup : (inOrder (plug (.node v lTree rTree) ctx)).Nodup)
    {fuel : ℕ} (hfuel : ctx.length < fuel) :
    let res := LCTState.collectFrames nodes fuel v
    res.ret.1 = r ∧
    res.time = ctx.length + 1 ∧
    v < N ∧
    RepresentsTree nodes N (getLCT nodes v).left lTree ∧
    RepresentsTree nodes N (getLCT nodes v).right rTree ∧
    FrameRep nodes N res.ret.2 ctx := by
  induction ctx generalizing v lTree rTree fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [plug_nil] at hrep
      rcases hrep with ⟨rfl, hv, _, hl, hr, _, _⟩
      simp only [LCTState.collectFrames_succ_none hroot_ap, TimeM.ret_bind, TimeM.time_bind,
        TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure, List.length_nil, FrameRep]
      exact ⟨trivial, by omega, hv, hl, hr, trivial⟩
  | cons f rest ih =>
    cases fuel with
    | zero => omega
    | succ f' =>
      cases f with
      | left p rSib =>
        simp only [plug_left] at hrep hnodup
        have hih := ih hrep hnodup (by simpa using hfuel)
        obtain ⟨hroot, htime, hp_lt, hpl, hpr, hfr⟩ := hih
        have hpleft : (getLCT nodes p).left = some v := hpl.rootKey_eq
        have hv_lt : v < N := by rw [hpleft] at hpl; exact hpl.2.1
        have hvap : (getLCT nodes v).auxParent = some p := by
          obtain ⟨op, hop⟩ := representsTree_of_plug hrep
          cases op with
          | none => exact False.elim hop
          | some pv => rcases hop with ⟨rfl, _, _, _, _, hapl, _⟩; exact hapl v hpleft
        have hvl_rep : RepresentsTree nodes N (getLCT nodes v).left lTree := by
          rw [hpleft] at hpl; exact hpl.2.2.2.1
        have hvr_rep : RepresentsTree nodes N (getLCT nodes v).right rTree := by
          rw [hpleft] at hpl; exact hpl.2.2.2.2.1
        simp only [LCTState.collectFrames_succ_some hvap, hpleft, beq_self_eq_true, ↓reduceIte,
          TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
          List.length_cons]
        exact ⟨hroot, by omega, hv_lt, hvl_rep, hvr_rep, rfl, hp_lt, hpr, hfr⟩
      | right lSib p =>
        simp only [plug_right] at hrep hnodup
        have hih := ih hrep hnodup (by simpa using hfuel)
        obtain ⟨hroot, htime, hp_lt, hpl, hpr, hfr⟩ := hih
        have hpright : (getLCT nodes p).right = some v := hpr.rootKey_eq
        have hv_lt : v < N := by rw [hpright] at hpr; exact hpr.2.1
        have hpleft_ne : (getLCT nodes p).left ≠ some v := by
          intro heq
          have hnd_p := nodup_of_nodup_plug hnodup
          exact (nodup_inOrder_node hnd_p).2.2.2.2 v (hpl.mem_of_root heq) (by simp)
        have hvap : (getLCT nodes v).auxParent = some p := by
          obtain ⟨op, hop⟩ := representsTree_of_plug hrep
          cases op with
          | none => exact False.elim hop
          | some pv => rcases hop with ⟨rfl, _, _, _, _, _, hapr⟩; exact hapr v hpright
        have hvl_rep : RepresentsTree nodes N (getLCT nodes v).left lTree := by
          rw [hpright] at hpr; exact hpr.2.2.2.1
        have hvr_rep : RepresentsTree nodes N (getLCT nodes v).right rTree := by
          rw [hpright] at hpr; exact hpr.2.2.2.2.1
        have hbeq : ((getLCT nodes p).left == some v) = false := beq_false_of_ne hpleft_ne
        simp only [LCTState.collectFrames_succ_some hvap, hbeq, Bool.false_eq_true, ↓reduceIte,
          TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
          List.length_cons]
        exact ⟨hroot, by omega, hv_lt, hvl_rep, hvr_rep, rfl, hp_lt, hpl, hfr⟩

/-- Complete specification of `splayUpPtr`: mirrors all 7 cases of `splayUp`, builds
`(splayUp x lTree rTree ctx).tree` at `some x`, leaves every vertex outside `plug` completely
untouched, preserves `pathParent/leafLabel` everywhere, and runs in exact time `ctx.length`. -/
theorem splayUpPtr_spec {nodes : Array LCTNode} {N x : ℕ} {l r : Option ℕ}
    {lTree rTree : BinaryTree ℕ} {pctx : List PtrFrame} {ctx : List (Frame ℕ)}
    (hsz : nodes.size = N) (hx : x < N)
    (hl : RepresentsTree nodes N l lTree) (hr : RepresentsTree nodes N r rTree)
    (hfr : FrameRep nodes N pctx ctx)
    (hnodup : (inOrder (plug (.node x lTree rTree) ctx)).Nodup) :
    let res := LCTState.splayUpPtr nodes x l r pctx
    res.ret.size = N ∧
    res.time = ctx.length ∧
    RepresentsTree res.ret N (some x) (splayUp x lTree rTree ctx).tree ∧
    (∀ w, (getLCT res.ret w).pathParent = (getLCT nodes w).pathParent ∧
          (getLCT res.ret w).leafLabel = (getLCT nodes w).leafLabel) ∧
    (∀ w, w ∉ inOrder (plug (.node x lTree rTree) ctx) → getLCT res.ret w = getLCT nodes w) := by
  induction lTree, rTree, ctx using splayUp.induct x generalizing nodes l r pctx with
  | case1 lTree rTree =>
    cases pctx with
    | cons _ _ => simp [FrameRep] at hfr
    | nil =>
      simp only [LCTState.splayUpPtr_nil, splayUp, plug_nil, TimeM.ret_pure, TimeM.time_pure,
        List.length_nil]
      simp only [plug_nil] at hnodup
      have hsc := setChildren_spec hsz hx hl hr hnodup
      exact ⟨hsc.1, trivial, hsc.2.1, hsc.2.2.1,
        fun w hw => setChildren_untouched hsz hx hl hr hnodup hw⟩
  | case2 lTree rTree p c =>
    rcases pctx with _ | ⟨pf, pctx1⟩
    · simp [FrameRep] at hfr
    · rcases pctx1 with _ | ⟨_, _⟩
      · cases pf with
        | right _ _ => simp [FrameRep] at hfr
        | left p' cPtr =>
          rcases hfr with ⟨hp_eq, hp_lt, hc_rep, _⟩
          subst p'
          simp only [LCTState.splayUpPtr_singleton_left, splayUp, plug_left, plug_nil,
            TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
            List.length_singleton]
          have hio : inOrder (.node x lTree (.node p rTree c)) =
              inOrder (.node p (.node x lTree rTree) c) := by simp [List.append_assoc]
          have hnd_rot : (inOrder (.node x lTree (.node p rTree c))).Nodup := hio ▸ hnodup
          obtain ⟨hl_nd, hnd_p, _, _, hdisj⟩ := nodup_inOrder_node hnd_rot
          have hsc1 := setChildren_spec hsz hp_lt hr hc_rep hnd_p
          have hl_n1 := setChildren_preserves_disj hsz hp_lt hr hc_rep hnd_p hl hl_nd hdisj
          have hsc2 := setChildren_spec hsc1.1 hx hl_n1 hsc1.2.1 hnd_rot
          refine ⟨hsc2.1, by omega, hsc2.2.1,
            fun w => ⟨(hsc2.2.2.1 w).1.trans (hsc1.2.2.1 w).1,
              (hsc2.2.2.1 w).2.trans (hsc1.2.2.1 w).2⟩,
            fun w hw => ?_⟩
          have hw_rot : w ∉ inOrder (.node x lTree (.node p rTree c)) := hio ▸ hw
          exact (setChildren_untouched hsc1.1 hx hl_n1 hsc1.2.1 hnd_rot hw_rot).trans
            (setChildren_untouched hsz hp_lt hr hc_rep hnd_p (fun h => hw_rot
              (by rw [inOrder_node]; exact List.mem_append_right _ h)))
      · cases pf <;> simp [FrameRep] at hfr
  | case3 lTree rTree c p =>
    rcases pctx with _ | ⟨pf, pctx1⟩
    · simp [FrameRep] at hfr
    · rcases pctx1 with _ | ⟨_, _⟩
      · cases pf with
        | left _ _ => simp [FrameRep] at hfr
        | right cPtr p' =>
          rcases hfr with ⟨hp_eq, hp_lt, hc_rep, _⟩
          subst p'
          simp only [LCTState.splayUpPtr_singleton_right, splayUp, plug_right, plug_nil,
            TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure,
            List.length_singleton]
          have hio : inOrder (.node x (.node p c lTree) rTree) =
              inOrder (.node p c (.node x lTree rTree)) := by simp [List.append_assoc]
          have hnd_rot : (inOrder (.node x (.node p c lTree) rTree)).Nodup := hio ▸ hnodup
          obtain ⟨hnd_p, hr_nd, _, _, hdisj⟩ := nodup_inOrder_node hnd_rot
          have hsc1 := setChildren_spec hsz hp_lt hc_rep hl hnd_p
          have hr_n1 := setChildren_preserves_disj hsz hp_lt hc_rep hl hnd_p hr hr_nd
            (fun w hw hm => hdisj w hm hw)
          have hsc2 := setChildren_spec hsc1.1 hx hsc1.2.1 hr_n1 hnd_rot
          refine ⟨hsc2.1, by omega, hsc2.2.1,
            fun w => ⟨(hsc2.2.2.1 w).1.trans (hsc1.2.2.1 w).1,
              (hsc2.2.2.1 w).2.trans (hsc1.2.2.1 w).2⟩,
            fun w hw => ?_⟩
          have hw_rot : w ∉ inOrder (.node x (.node p c lTree) rTree) := hio ▸ hw
          exact (setChildren_untouched hsc1.1 hx hsc1.2.1 hr_n1 hnd_rot hw_rot).trans
            (setChildren_untouched hsz hp_lt hc_rep hl hnd_p (fun h => hw_rot
              (by rw [inOrder_node]; exact List.mem_append_left _ (List.mem_append_left _ h))))
      · cases pf <;> simp [FrameRep] at hfr
  | case4 lTree rTree p c g d ctx ih =>
    rcases pctx with _ | ⟨pf1, pctx1⟩
    · simp [FrameRep] at hfr
    · rcases pctx1 with _ | ⟨pf2, rest⟩
      · cases pf1 <;> simp [FrameRep] at hfr
      · cases pf1 with
        | right _ _ => simp [FrameRep] at hfr
        | left p' cPtr =>
          cases pf2 with
          | right _ _ => simp [FrameRep] at hfr
          | left g' dPtr =>
            rcases hfr with ⟨hp_eq, hp_lt, hc_rep, hg_eq, hg_lt, hd_rep, hrest⟩
            subst p'; subst g'
            have hio : inOrder (.node x lTree (.node p rTree (.node g c d))) =
                inOrder (.node g (.node p (.node x lTree rTree) c) d) := by
              simp [List.append_assoc]
            have hnd_new :
                (inOrder (plug (.node x lTree (.node p rTree (.node g c d))) ctx)).Nodup := by
              simpa only [plug_left, inOrder_plug_congr ctx hio] using hnodup
            obtain ⟨hl_nd, hnd_p, _, _, hdisj_lp⟩ :=
              nodup_inOrder_node (nodup_of_nodup_plug hnd_new)
            obtain ⟨hr_nd, hnd_g, _, _, hdisj_rg⟩ := nodup_inOrder_node hnd_p
            have hsc1 := setChildren_spec hsz hg_lt hc_rep hd_rep hnd_g
            have hr_n1 := setChildren_preserves_disj hsz hg_lt hc_rep hd_rep hnd_g hr hr_nd hdisj_rg
            have hsc2 := setChildren_spec hsc1.1 hp_lt hr_n1 hsc1.2.1 hnd_p
            have hdisj_n2 : ∀ w, w ∉ inOrder (.node p rTree (.node g c d)) →
                getLCT (LCTState.setChildren (LCTState.setChildren nodes g cPtr dPtr) p r (some g))
                  w = getLCT nodes w := fun w hw =>
              (setChildren_untouched hsc1.1 hp_lt hr_n1 hsc1.2.1 hnd_p hw).trans
                (setChildren_untouched hsz hg_lt hc_rep hd_rep hnd_g
                  (fun h => hw (by rw [inOrder_node]; exact List.mem_append_right _ h)))
            have hl_n2 : RepresentsTree _ N l lTree :=
              hl.congr hl_nd
                (fun w hw => by rw [hdisj_n2 w (hdisj_lp w hw)]; exact ⟨rfl, rfl, rfl⟩)
                (fun w hw _ => by rw [hdisj_n2 w (hdisj_lp w hw)])
            have hrest_n2 : FrameRep _ N rest ctx :=
              hrest.congr (sub := .node x lTree (.node p rTree (.node g c d))) hnd_new
                (fun w _ hnot => hdisj_n2 w
                  (fun hm => hnot (by rw [inOrder_node]; exact List.mem_append_right _ hm)))
            have hih := ih hsc2.1 hl_n2 hsc2.2.1 hrest_n2 hnd_new
            simp only [LCTState.splayUpPtr_left_left, splayUp, plug_left, TimeM.ret_bind,
              TimeM.time_bind, TimeM.time_tick, List.length_cons]
            refine ⟨hih.1, by omega, hih.2.2.1,
              fun w => ⟨(hih.2.2.2.1 w).1.trans ((hsc2.2.2.1 w).1.trans (hsc1.2.2.1 w).1),
                (hih.2.2.2.1 w).2.trans ((hsc2.2.2.1 w).2.trans (hsc1.2.2.1 w).2)⟩,
              fun w hw => ?_⟩
            have hw_new : w ∉ inOrder (plug (.node x lTree (.node p rTree (.node g c d))) ctx) := by
              rwa [inOrder_plug_congr ctx hio]
            exact (hih.2.2.2.2 w hw_new).trans
              (hdisj_n2 w (fun hm => hw_new (inOrder_plug_cons _ ctx w
                (by rw [inOrder_node]; exact List.mem_append_right _ hm))))
  | case5 lTree rTree c p d g ctx ih =>
    rcases pctx with _ | ⟨pf1, pctx1⟩
    · simp [FrameRep] at hfr
    · rcases pctx1 with _ | ⟨pf2, rest⟩
      · cases pf1 <;> simp [FrameRep] at hfr
      · cases pf1 with
        | left _ _ => simp [FrameRep] at hfr
        | right cPtr p' =>
          cases pf2 with
          | left _ _ => simp [FrameRep] at hfr
          | right dPtr g' =>
            rcases hfr with ⟨hp_eq, hp_lt, hc_rep, hg_eq, hg_lt, hd_rep, hrest⟩
            subst p'; subst g'
            have hio : inOrder (.node x (.node p (.node g d c) lTree) rTree) =
                inOrder (.node g d (.node p c (.node x lTree rTree))) := by
              simp [List.append_assoc]
            have hnd_new :
                (inOrder (plug (.node x (.node p (.node g d c) lTree) rTree) ctx)).Nodup := by
              simpa only [plug_right, inOrder_plug_congr ctx hio] using hnodup
            obtain ⟨hnd_p, hr_nd, _, _, hdisj_pr⟩ :=
              nodup_inOrder_node (nodup_of_nodup_plug hnd_new)
            obtain ⟨hnd_g, hl_nd, _, _, hdisj_gl⟩ := nodup_inOrder_node hnd_p
            have hsc1 := setChildren_spec hsz hg_lt hd_rep hc_rep hnd_g
            have hl_n1 := setChildren_preserves_disj hsz hg_lt hd_rep hc_rep hnd_g hl hl_nd
              (fun w hw hm => hdisj_gl w hm hw)
            have hsc2 := setChildren_spec hsc1.1 hp_lt hsc1.2.1 hl_n1 hnd_p
            have hdisj_n2 : ∀ w, w ∉ inOrder (.node p (.node g d c) lTree) →
                getLCT (LCTState.setChildren (LCTState.setChildren nodes g dPtr cPtr) p (some g) l)
                  w = getLCT nodes w := fun w hw =>
              (setChildren_untouched hsc1.1 hp_lt hsc1.2.1 hl_n1 hnd_p hw).trans
                (setChildren_untouched hsz hg_lt hd_rep hc_rep hnd_g (fun h => hw
                  (by rw [inOrder_node]; exact List.mem_append_left _ (List.mem_append_left _ h))))
            have hr_n2 : RepresentsTree _ N r rTree :=
              hr.congr hr_nd
                (fun w hw => by rw [hdisj_n2 w (fun hm => hdisj_pr w hm hw)]; exact ⟨rfl, rfl, rfl⟩)
                (fun w hw _ => by rw [hdisj_n2 w (fun hm => hdisj_pr w hm hw)])
            have hrest_n2 : FrameRep _ N rest ctx :=
              hrest.congr (sub := .node x (.node p (.node g d c) lTree) rTree) hnd_new
                (fun w _ hnot => hdisj_n2 w (fun hm => hnot
                  (by rw [inOrder_node]; exact List.mem_append_left _ (List.mem_append_left _ hm))))
            have hih := ih hsc2.1 hsc2.2.1 hr_n2 hrest_n2 hnd_new
            simp only [LCTState.splayUpPtr_right_right, splayUp, plug_right, TimeM.ret_bind,
              TimeM.time_bind, TimeM.time_tick, List.length_cons]
            refine ⟨hih.1, by omega, hih.2.2.1,
              fun w => ⟨(hih.2.2.2.1 w).1.trans ((hsc2.2.2.1 w).1.trans (hsc1.2.2.1 w).1),
                (hih.2.2.2.1 w).2.trans ((hsc2.2.2.1 w).2.trans (hsc1.2.2.1 w).2)⟩,
              fun w hw => ?_⟩
            have hw_new : w ∉ inOrder (plug (.node x (.node p (.node g d c) lTree) rTree) ctx) := by
              rwa [inOrder_plug_congr ctx hio]
            exact (hih.2.2.2.2 w hw_new).trans
              (hdisj_n2 w (fun hm => hw_new (inOrder_plug_cons _ ctx w
                (by rw [inOrder_node]; exact List.mem_append_left _ (List.mem_append_left _ hm)))))
  | case6 lTree rTree a p g d ctx ih =>
    rcases pctx with _ | ⟨pf1, pctx1⟩
    · simp [FrameRep] at hfr
    · rcases pctx1 with _ | ⟨pf2, rest⟩
      · cases pf1 <;> simp [FrameRep] at hfr
      · cases pf1 with
        | left _ _ => simp [FrameRep] at hfr
        | right aPtr p' =>
          cases pf2 with
          | right _ _ => simp [FrameRep] at hfr
          | left g' dPtr =>
            rcases hfr with ⟨hp_eq, hp_lt, ha_rep, hg_eq, hg_lt, hd_rep, hrest⟩
            subst p'; subst g'
            have hio : inOrder (.node x (.node p a lTree) (.node g rTree d)) =
                inOrder (.node g (.node p a (.node x lTree rTree)) d) := by
              simp [List.append_assoc]
            have hnd_new :
                (inOrder (plug (.node x (.node p a lTree) (.node g rTree d)) ctx)).Nodup := by
              simpa only [plug_right, plug_left, inOrder_plug_congr ctx hio] using hnodup
            obtain ⟨hnd_p, hnd_g, _, _, hdisj_pg⟩ :=
              nodup_inOrder_node (nodup_of_nodup_plug hnd_new)
            obtain ⟨hr_nd, hd_nd, _, _, _⟩ := nodup_inOrder_node hnd_g
            have hsc1 := setChildren_spec hsz hp_lt ha_rep hl hnd_p
            have hr_n1 := setChildren_preserves_disj hsz hp_lt ha_rep hl hnd_p hr hr_nd
              (fun w hw hm => hdisj_pg w hm (by simp [hw]))
            have hd_n1 := setChildren_preserves_disj hsz hp_lt ha_rep hl hnd_p hd_rep hd_nd
              (fun w hw hm => hdisj_pg w hm (by simp [hw]))
            have hsc2 := setChildren_spec hsc1.1 hg_lt hr_n1 hd_n1 hnd_g
            have hp_n2 :=
              setChildren_preserves_disj hsc1.1 hg_lt hr_n1 hd_n1 hnd_g hsc1.2.1 hnd_p hdisj_pg
            have hrest_n2 : FrameRep _ N rest ctx :=
              hrest.congr (sub := .node x (.node p a lTree) (.node g rTree d)) hnd_new
                (fun w _ hnot =>
                  (setChildren_untouched hsc1.1 hg_lt hr_n1 hd_n1 hnd_g
                    (fun hm => hnot (by rw [inOrder_node]; exact List.mem_append_right _ hm))).trans
                  (setChildren_untouched hsz hp_lt ha_rep hl hnd_p
                    (fun hm => hnot (by
                      rw [inOrder_node]
                      exact List.mem_append_left _ (List.mem_append_left _ hm)))))
            have hih := ih hsc2.1 hp_n2 hsc2.2.1 hrest_n2 hnd_new
            simp only [LCTState.splayUpPtr_right_left, splayUp, plug_right, plug_left,
              TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
            refine ⟨hih.1, by omega, hih.2.2.1,
              fun w => ⟨(hih.2.2.2.1 w).1.trans ((hsc2.2.2.1 w).1.trans (hsc1.2.2.1 w).1),
                (hih.2.2.2.1 w).2.trans ((hsc2.2.2.1 w).2.trans (hsc1.2.2.1 w).2)⟩,
              fun w hw => ?_⟩
            have hw_new : w ∉ inOrder (plug (.node x (.node p a lTree) (.node g rTree d)) ctx) := by
              rwa [inOrder_plug_congr ctx hio]
            exact (hih.2.2.2.2 w hw_new).trans
              ((setChildren_untouched hsc1.1 hg_lt hr_n1 hd_n1 hnd_g
                (fun hm => hw_new (inOrder_plug_cons _ ctx w
                  (by rw [inOrder_node]; exact List.mem_append_right _ hm)))).trans
              (setChildren_untouched hsz hp_lt ha_rep hl hnd_p
                (fun hm => hw_new (inOrder_plug_cons _ ctx w
                  (by
                    rw [inOrder_node]
                    exact List.mem_append_left _ (List.mem_append_left _ hm))))))
  | case7 lTree rTree p c d g ctx ih =>
    rcases pctx with _ | ⟨pf1, pctx1⟩
    · simp [FrameRep] at hfr
    · rcases pctx1 with _ | ⟨pf2, rest⟩
      · cases pf1 <;> simp [FrameRep] at hfr
      · cases pf1 with
        | right _ _ => simp [FrameRep] at hfr
        | left p' cPtr =>
          cases pf2 with
          | left _ _ => simp [FrameRep] at hfr
          | right dPtr g' =>
            rcases hfr with ⟨hp_eq, hp_lt, hc_rep, hg_eq, hg_lt, hd_rep, hrest⟩
            subst p'; subst g'
            have hio : inOrder (.node x (.node g d lTree) (.node p rTree c)) =
                inOrder (.node g d (.node p (.node x lTree rTree) c)) := by
              simp [List.append_assoc]
            have hnd_new :
                (inOrder (plug (.node x (.node g d lTree) (.node p rTree c)) ctx)).Nodup := by
              simpa only [plug_left, plug_right, inOrder_plug_congr ctx hio] using hnodup
            obtain ⟨hnd_g, hnd_p, _, _, hdisj_gp⟩ :=
              nodup_inOrder_node (nodup_of_nodup_plug hnd_new)
            obtain ⟨hr_nd, hc_nd, _, _, _⟩ := nodup_inOrder_node hnd_p
            have hsc1 := setChildren_spec hsz hg_lt hd_rep hl hnd_g
            have hr_n1 := setChildren_preserves_disj hsz hg_lt hd_rep hl hnd_g hr hr_nd
              (fun w hw hm => hdisj_gp w hm (by simp [hw]))
            have hc_n1 := setChildren_preserves_disj hsz hg_lt hd_rep hl hnd_g hc_rep hc_nd
              (fun w hw hm => hdisj_gp w hm (by simp [hw]))
            have hsc2 := setChildren_spec hsc1.1 hp_lt hr_n1 hc_n1 hnd_p
            have hg_n2 :=
              setChildren_preserves_disj hsc1.1 hp_lt hr_n1 hc_n1 hnd_p hsc1.2.1 hnd_g hdisj_gp
            have hrest_n2 : FrameRep _ N rest ctx :=
              hrest.congr (sub := .node x (.node g d lTree) (.node p rTree c)) hnd_new
                (fun w _ hnot =>
                  (setChildren_untouched hsc1.1 hp_lt hr_n1 hc_n1 hnd_p
                    (fun hm => hnot (by rw [inOrder_node]; exact List.mem_append_right _ hm))).trans
                  (setChildren_untouched hsz hg_lt hd_rep hl hnd_g
                    (fun hm => hnot (by
                      rw [inOrder_node]
                      exact List.mem_append_left _ (List.mem_append_left _ hm)))))
            have hih := ih hsc2.1 hg_n2 hsc2.2.1 hrest_n2 hnd_new
            simp only [LCTState.splayUpPtr_left_right, splayUp, plug_left, plug_right,
              TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
            refine ⟨hih.1, by omega, hih.2.2.1,
              fun w => ⟨(hih.2.2.2.1 w).1.trans ((hsc2.2.2.1 w).1.trans (hsc1.2.2.1 w).1),
                (hih.2.2.2.1 w).2.trans ((hsc2.2.2.1 w).2.trans (hsc1.2.2.1 w).2)⟩,
              fun w hw => ?_⟩
            have hw_new : w ∉ inOrder (plug (.node x (.node g d lTree) (.node p rTree c)) ctx) := by
              rwa [inOrder_plug_congr ctx hio]
            exact (hih.2.2.2.2 w hw_new).trans
              ((setChildren_untouched hsc1.1 hp_lt hr_n1 hc_n1 hnd_p
                (fun hm => hw_new (inOrder_plug_cons _ ctx w
                  (by rw [inOrder_node]; exact List.mem_append_right _ hm)))).trans
              (setChildren_untouched hsz hg_lt hd_rep hl hnd_g
                (fun hm => hw_new (inOrder_plug_cons _ ctx w
                  (by
                    rw [inOrder_node]
                    exact List.mem_append_left _ (List.mem_append_left _ hm))))))

end Representation

section InvariantAndSplay

/-- Set of auxiliary tree roots `{r < lct.nodes.size | lct.nodes[r].auxParent = none}`. -/
@[expose] def auxRoots (lct : LCTState) : Finset ℕ :=
  (Finset.range lct.nodes.size).filter (fun r => (getLCT lct.nodes r).auxParent = none)

theorem auxRoots_eq_filter (lct : LCTState) :
    auxRoots lct = (Finset.range lct.nodes.size).filter
      (fun r => (getLCT lct.nodes r).auxParent = none) := rfl

/-- Sleator–Tarjan splay-forest potential `Φ_splay(cfg, lct) = ∑_{r ∈ auxRoots lct} potential w T_r`
using `Cslib.DataStructure.SplayTree.potential` under virtual weights `dashedWeight cfg`. -/
@[expose] noncomputable def splayPotential (cfg : TreeConfig) (lct : LCTState) : ℝ :=
  ∑ r ∈ auxRoots lct, potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r))

theorem splayPotential_eq_sum (cfg : TreeConfig) (lct : LCTState) :
    splayPotential cfg lct =
      ∑ r ∈ auxRoots lct, potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r)) := rfl

theorem splayPotential_nonneg (cfg : TreeConfig) (lct : LCTState) :
    0 ≤ splayPotential cfg lct :=
  Finset.sum_nonneg (fun _ _ => potential_nonneg_of_one_le (one_le_dashedWeight cfg) _)

/-- Full invariant linking an executable `LCTState` to an abstract represented tree `cfg`. -/
structure LCTInv (cfg : TreeConfig) (lct : LCTState) : Prop where
  wf : cfg.WF
  nodes_size : lct.nodes.size = cfg.N
  dashed_size : lct.dashedLabel.size = cfg.N
  dashed_spec : ∀ v < cfg.N,
    lct.dashedLabel.getD v none =
      if cfg.isSolid v ∨ cfg.parent v = none then none else some (cfg.leafLbl v)
  aux_root_spec : ∀ r ∈ auxRoots lct,
    let t := toAuxTree lct.nodes cfg.N (some r)
    RepresentsTree lct.nodes cfg.N (some r) t ∧
    IsMaximalSolidPath cfg (inOrder t) ∧
    (getLCT lct.nodes r).pathParent = cfg.parent (getLCT lct.nodes r).minNode ∧
    (getLCT lct.nodes r).leafLabel = cfg.leafLbl (getLCT lct.nodes r).minNode
  cover : ∀ v < cfg.N, ∃ r ∈ auxRoots lct, v ∈ inOrder (toAuxTree lct.nodes cfg.N (some r))

/-- Two overlapping maximal solid paths in a well-formed `TreeConfig` are equal. -/
theorem IsMaximalSolidPath.eq_of_mem {cfg : TreeConfig} (hWF : cfg.WF)
    {P₁ P₂ : List ℕ} (h1 : IsMaximalSolidPath cfg P₁) (h2 : IsMaximalSolidPath cfg P₂)
    {v : ℕ} (hv1 : v ∈ P₁) (hv2 : v ∈ P₂) : P₁ = P₂ := by
  have hhead : ∀ (P : List ℕ) (hP : IsMaximalSolidPath cfg P) (v : ℕ), v ∈ P →
      ∀ (P' : List ℕ) (hP' : IsMaximalSolidPath cfg P'), v ∈ P' →
      P.head (by cases P <;> simp at hP ⊢) =
        P'.head (by cases P' <;> simp at hP' ⊢) := by
    obtain ⟨depth, hdep⟩ := hWF.exists_depth
    have haux : ∀ d v, v < cfg.N → depth v ≤ d →
        ∀ (P : List ℕ) (hP : IsMaximalSolidPath cfg P), v ∈ P →
        ∀ (P' : List ℕ) (hP' : IsMaximalSolidPath cfg P'), v ∈ P' →
        P.head (by cases P <;> simp at hP ⊢) =
          P'.head (by cases P' <;> simp at hP' ⊢) := by
      intro d
      induction d with
      | zero =>
        intro v hv hle P hP hvP P' hP' hvP'
        cases P with | nil => exact False.elim hP | cons a as =>
        cases P' with | nil => exact False.elim hP' | cons b bs =>
        obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp hvP
        obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.mp hvP'
        have hi0 : i = 0 := by
          cases i with | zero => rfl | succ k =>
            have hs := hP.2.2.1 k hi
            have := hdep _ hs.1 _ hs.2.1; rw [hvi] at this; omega
        have hj0 : j = 0 := by
          cases j with | zero => rfl | succ k =>
            have hs := hP'.2.2.1 k hj
            have := hdep _ hs.1 _ hs.2.1; rw [hvj] at this; omega
        subst hi0; subst hj0; simpa using hvi.trans hvj.symm
      | succ d ih =>
        intro v hv hle P hP hvP P' hP' hvP'
        cases P with | nil => exact False.elim hP | cons a as =>
        cases P' with | nil => exact False.elim hP' | cons b bs =>
        obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp hvP
        obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.mp hvP'
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hvi
          cases j with
          | zero => simp only [List.getElem_cons_zero] at hvj; exact hvi.trans hvj.symm
          | succ k =>
            have hs := hP'.2.2.1 k hj
            dsimp only at hs
            rw [hvj, ← hvi, hP.2.1] at hs; simp at hs
        | succ k1 =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hvj
            have hs := hP.2.2.1 k1 hi
            dsimp only at hs
            rw [hvi, ← hvj, hP'.2.1] at hs; simp at hs
          | succ k2 =>
            have hs1 := hP.2.2.1 k1 hi
            have hs2 := hP'.2.2.1 k2 hj
            rw [hvi] at hs1; rw [hvj] at hs2
            have hp_eq : (a :: as)[k1] = (b :: bs)[k2] :=
              Option.some.inj (hs1.2.1.symm.trans hs2.2.1)
            set p := (a :: as)[k1]
            have hp_lt := hWF.parent_lt v hv p hs1.2.1
            have hp_dep := hdep v hv p hs1.2.1
            have hp_P : p ∈ a :: as := List.getElem_mem (by omega)
            have hp_P' : p ∈ b :: bs := hp_eq ▸ List.getElem_mem (by omega)
            exact ih p hp_lt (by omega) (a :: as) hP hp_P (b :: bs) hP' hp_P'
    intro P hP v hvP P' hP' hvP'
    exact haux (depth v) v (hP.mem_lt hvP) le_rfl P hP hvP P' hP' hvP'
  have hheq := hhead P₁ h1 v hv1 P₂ h2 hv2
  cases P₁ with | nil => exact False.elim h1 | cons a as =>
  cases P₂ with | nil => exact False.elim h2 | cons b bs =>
  simp only [List.head_cons] at hheq; subst b
  have hget : ∀ k, (h1k : k < (a :: as).length) → (h2k : k < (a :: bs).length) →
      (a :: as)[k] = (a :: bs)[k] := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro h1k h2k
      have hprev := ih (by omega) (by omega)
      have hs1 := h1.2.2.1 k h1k
      have hs2 := h2.2.2.1 k h2k
      rw [hprev] at hs1
      have hpa := h1.mem_lt (List.getElem_mem (n := k) (by omega))
      rw [hprev] at hpa
      exact hWF.solid_unique _ hpa _ hs1.1 _ hs2.1 hs1.2.1 hs2.2.1 hs1.2.2 hs2.2.2
  have hlen : (a :: as).length = (a :: bs).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpos1 : 0 < (a :: as).length := by simp
      have hm1 : (a :: as).length - 1 < (a :: as).length := by omega
      have hm2 : (a :: as).length - 1 + 1 < (a :: bs).length := by omega
      have hlast_eq : (a :: as).getLast (List.cons_ne_nil _ _) =
          (a :: bs)[(a :: as).length - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]; exact hget ((a :: as).length - 1) hm1 (by omega)
      have hs2 := h2.2.2.1 ((a :: as).length - 1) hm2
      have hfalse := h1.2.2.2 _ hs2.1 (hlast_eq ▸ hs2.2.1)
      rw [hs2.2.2] at hfalse; simp at hfalse
    · have hpos2 : 0 < (a :: bs).length := by simp
      have hm1 : (a :: bs).length - 1 < (a :: bs).length := by omega
      have hm2 : (a :: bs).length - 1 + 1 < (a :: as).length := by omega
      have hlast_eq : (a :: bs).getLast (List.cons_ne_nil _ _) =
          (a :: as)[(a :: bs).length - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]; exact (hget ((a :: bs).length - 1) (by omega) hm1).symm
      have hs1 := h1.2.2.1 ((a :: bs).length - 1) hm2
      have hfalse := h2.2.2.2 _ hs1.1 (hlast_eq ▸ hs1.2.1)
      rw [hs1.2.2] at hfalse; simp at hfalse
  exact List.ext_getElem hlen (fun k h1k h2k => hget k h1k h2k)

/-- Distinct auxiliary roots represent disjoint trees. -/
theorem LCTInv.disjoint_auxTrees {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct)
    {r₁ r₂ : ℕ} (hr1 : r₁ ∈ auxRoots lct) (hr2 : r₂ ∈ auxRoots lct) (hne : r₁ ≠ r₂) :
    ∀ u, u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r₁)) →
      u ∉ inOrder (toAuxTree lct.nodes cfg.N (some r₂)) := by
  intro u hu1 hu2
  have h1 := h.aux_root_spec r₁ hr1
  have h2 := h.aux_root_spec r₂ hr2
  have heq_io := IsMaximalSolidPath.eq_of_mem h.wf h1.2.1 h2.2.1 hu1 hu2
  have hr2_in1 : r₂ ∈ inOrder (toAuxTree lct.nodes cfg.N (some r₁)) := by
    rw [heq_io]; exact h2.1.mem_of_root rfl
  obtain ⟨_, _, hap⟩ := h1.1.auxParent_some_of_mem_ne (h1.2.1.nodup h.wf) hr2_in1 hne.symm
  have hr2_none := (Finset.mem_filter.mp hr2).2
  rw [hr2_none] at hap; simp at hap

/-- `minNode` of an auxiliary root `r` equals the head of `inOrder (toAuxTree r)`. -/
theorem LCTInv.minNode_eq_head {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct)
    {r : ℕ} (hr : r ∈ auxRoots lct) :
    let t := toAuxTree lct.nodes cfg.N (some r)
    ∃ rest, inOrder t = (getLCT lct.nodes r).minNode :: rest := by
  have h1 := h.aux_root_spec r hr
  cases ht : toAuxTree lct.nodes cfg.N (some r) with
  | nil => rw [ht] at h1; exact False.elim h1.1
  | node a l r' =>
    rw [ht] at h1
    rcases h1.1 with ⟨rfl, _, hmn, _, _, _, _⟩
    rw [hmn]
    exact inOrder_eq_leftmost_cons r l r'

/-- Under `LCTInv`, `subtreeWeight (dashedWeight cfg) (toAuxTree r) = subSize cfg (minNode r)`. -/
theorem LCTInv.subtreeWeight_auxRoot {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct)
    {r : ℕ} (hr : r ∈ auxRoots lct) :
    subtreeWeight (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r)) =
      (subSize cfg (getLCT lct.nodes r).minNode : ℝ) := by
  obtain ⟨rest, hio⟩ := h.minNode_eq_head hr
  have hP := (h.aux_root_spec r hr).2.1
  rw [subtreeWeight_eq_sum_inOrder, hio]
  rw [hio] at hP
  exact hP.sum_dashedWeight h.wf

/-- Single-root initial `TreeConfig`. -/
@[expose] def emptyTreeConfig : TreeConfig :=
  { N := 1, parent := fun _ => none, isSolid := fun _ => false, leafLbl := fun _ => 0 }

theorem lctInv_empty : LCTInv emptyTreeConfig LCTState.empty := by
  have hWF : emptyTreeConfig.WF :=
    { root_pos := by simp [emptyTreeConfig]
      parent_zero := rfl
      parent_lt := fun _ _ _ hp => by simp [emptyTreeConfig] at hp
      parent_some := fun v hv hv0 => by simp [emptyTreeConfig] at hv; omega
      exists_depth := ⟨fun _ => 0, fun _ _ _ hp => by simp [emptyTreeConfig] at hp⟩
      solid_root := rfl
      solid_unique := fun _ _ _ _ _ _ hp => by simp [emptyTreeConfig] at hp
      leafLbl_solid := fun _ _ _ hp => by simp [emptyTreeConfig] at hp }
  have hroots : auxRoots LCTState.empty = {0} := by decide
  refine
    { wf := hWF
      nodes_size := rfl
      dashed_size := rfl
      dashed_spec := fun v hv => by
        have hv0 : v = 0 := by simp [emptyTreeConfig] at hv; omega
        subst v; simp [LCTState.empty_dashedLabel, emptyTreeConfig, Array.getD]
      aux_root_spec := fun r hr => by
        rw [hroots, Finset.mem_singleton] at hr; subst r
        refine ⟨?_, ?_, rfl, rfl⟩
        · simp [toAuxTree, getLCT_empty_zero, RepresentsTree, emptyTreeConfig]
        · simp [toAuxTree, isMaximalSolidPath_cons_iff, emptyTreeConfig]
      cover := fun v hv => by
        have hv0 : v = 0 := by simp [emptyTreeConfig] at hv; omega
        subst v; refine ⟨0, by simp [hroots], ?_⟩
        simp [toAuxTree, emptyTreeConfig] }

theorem splayPotential_empty : splayPotential emptyTreeConfig LCTState.empty = 0 := by
  have hroots : auxRoots LCTState.empty = {0} := by decide
  unfold splayPotential
  rw [hroots, Finset.sum_singleton]
  have ht : toAuxTree LCTState.empty.nodes emptyTreeConfig.N (some 0) = .node 0 .nil .nil := by
    simp [toAuxTree, emptyTreeConfig]
  rw [ht]
  have hw0 : dashedWeight emptyTreeConfig 0 = 1 := by
    rw [dashedWeight_eq_one_add_sum]; simp [emptyTreeConfig]
  simp [potential, nodeRank, subtreeWeight, hw0]

theorem heavyDashedCount_empty : heavyDashedCount emptyTreeConfig = 0 := by
  classical
  rw [heavyDashedCount_eq_card_filter]; simp [emptyTreeConfig]

/-! ### Complete Specification and Access-Lemma Amortized Bound for `LCTState.splay` -/

/-- **Sleator–Tarjan `splay` specification and Access-Lemma bound**:
for any valid `LCTInv cfg lct` and any vertex `v < cfg.N`, `LCTState.splay lct v`:
1. Preserves `LCTInv cfg lct'` with identical `cfg` and `dashedLabel`;
2. Places `v` at the root of its auxiliary tree (`v ∈ auxRoots lct'`), preserving every other
   auxiliary tree identically;
3. Satisfies the Sleator–Tarjan Access-Lemma bound
   `(splay lct v).time + 2 * (Φ' - Φ) ≤ 6 * (nodeRank oldRoot - nodeRank sub_v) + 4`,
   derived directly from `Cslib.DataStructure.SplayTree.splayUp_splayTime_amortized_le`. -/
theorem LCTState.splay_spec {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct)
    {v : ℕ} (hv : v < cfg.N) :
    let res := LCTState.splay lct v
    let lct' := res.ret
    ∃ rOld ∈ auxRoots lct, ∃ lTree rTree ctx,
      toAuxTree lct.nodes cfg.N (some rOld) = plug (.node v lTree rTree) ctx ∧
      LCTInv cfg lct' ∧
      lct'.dashedLabel = lct.dashedLabel ∧
      v ∈ auxRoots lct' ∧
      auxRoots lct' = insert v ((auxRoots lct).erase rOld) ∧
      toAuxTree lct'.nodes cfg.N (some v) = (splayUp v lTree rTree ctx).tree ∧
      (∀ r' ∈ auxRoots lct, r' ≠ rOld →
        ∀ u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')),
          getLCT lct'.nodes u = getLCT lct.nodes u) ∧
      (∀ r' ∈ auxRoots lct, r' ≠ rOld →
        toAuxTree lct'.nodes cfg.N (some r') = toAuxTree lct.nodes cfg.N (some r')) ∧
      (res.time : ℝ) + 2 * (splayPotential cfg lct' - splayPotential cfg lct) ≤
        6 * (nodeRank (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some rOld)) -
             nodeRank (dashedWeight cfg) (.node v lTree rTree)) + 4 := by
  classical
  obtain ⟨rOld, hrOld, hv_in⟩ := h.cover v hv
  set tOld := toAuxTree lct.nodes cfg.N (some rOld)
  obtain ⟨htOld_rep, htOld_P, hrOld_pp, hrOld_lbl⟩ := h.aux_root_spec rOld hrOld
  have htOld_nd : (inOrder tOld).Nodup := htOld_P.nodup h.wf
  obtain ⟨lTree, rTree, ctx, hplug⟩ := exists_focus_of_mem_inOrder tOld hv_in
  have hrOld_ap : (getLCT lct.nodes rOld).auxParent = none := (Finset.mem_filter.mp hrOld).2
  have hctx_lt : ctx.length < lct.nodes.size := by
    have h1 := length_ctx_lt_inOrder_plug v lTree rTree ctx
    have h2 : (inOrder tOld).length ≤ cfg.N := by
      have hsub : (inOrder tOld).toFinset ⊆ Finset.range cfg.N := fun u hu =>
        Finset.mem_range.mpr (htOld_P.mem_lt (List.mem_toFinset.mp hu))
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup htOld_nd, Finset.card_range] at this; exact this
    rw [hplug] at h1; rw [h.nodes_size]; omega
  have htOld_rep' :
      RepresentsTree lct.nodes cfg.N (some rOld) (plug (.node v lTree rTree) ctx) := by
    rwa [hplug]
  have hcf := collectFrames_spec htOld_rep' hrOld_ap (hplug ▸ htOld_nd) hctx_lt
  generalize hcf_eq : LCTState.collectFrames lct.nodes lct.nodes.size v = cfRes at hcf
  rcases hcf_ret : cfRes.ret with ⟨rCF, pctx⟩
  simp only [hcf_ret] at hcf
  obtain ⟨hrCF_eq, hcf_time, _, hvl_rep, hvr_rep, hpctx_fr⟩ := hcf
  subst rCF
  have hsp := splayUpPtr_spec h.nodes_size hv hvl_rep hvr_rep hpctx_fr (hplug ▸ htOld_nd)
  generalize hsp_eq : LCTState.splayUpPtr lct.nodes v (getLCT lct.nodes v).left
      (getLCT lct.nodes v).right pctx = spRes at hsp
  obtain ⟨hn1_sz, hsp_time, hn1_rep, hn1_pplbl, hn1_out⟩ := hsp
  set n1 := spRes.ret
  set oldRootNd := getLCT lct.nodes rOld
  set n2 := setLCT n1 rOld { getLCT n1 rOld with pathParent := none }
  set n3 := setLCT n2 v
    { getLCT n2 v with
      auxParent := none
      pathParent := oldRootNd.pathParent
      leafLabel := oldRootNd.leafLabel }
  set lct' : LCTState := { lct with nodes := n3 }
  have hres_ret : (LCTState.splay lct v).ret = lct' := by
    have hsp := (LCTState.splay_ret_time lct v).1
    simpa only [hcf_eq, hcf_ret, hsp_eq, n1, oldRootNd, n2, n3, lct'] using hsp
  have hres_time : (LCTState.splay lct v).time = cfRes.time + spRes.time := by
    have hsp := (LCTState.splay_ret_time lct v).2
    simpa only [hcf_eq, hcf_ret, hsp_eq] using hsp
  have hn2_sz : n2.size = cfg.N := by rw [size_setLCT, hn1_sz]
  have hn3_sz : n3.size = cfg.N := by rw [size_setLCT, hn2_sz]
  have hrOld_lt : rOld < cfg.N := by
    have := (Finset.mem_filter.mp hrOld).1
    rw [h.nodes_size] at this; exact Finset.mem_range.mp this
  set tNew := (splayUp v lTree rTree ctx).tree
  have htNew_io : inOrder tNew = inOrder tOld :=
    (inOrder_splayUp v lTree rTree ctx).trans (by rw [hplug])
  have htNew_nd : (inOrder tNew).Nodup := htNew_io ▸ htOld_nd
  have htNew_len : (inOrder tNew).length ≤ cfg.N := by
    have hsub : (inOrder tNew).toFinset ⊆ Finset.range cfg.N := fun u hu =>
      Finset.mem_range.mpr (htOld_P.mem_lt (htNew_io ▸ List.mem_toFinset.mp hu))
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup htNew_nd, Finset.card_range] at this; exact this
  have hn3_lrm : ∀ u, (getLCT n3 u).left = (getLCT n1 u).left ∧
      (getLCT n3 u).right = (getLCT n1 u).right ∧
      (getLCT n3 u).minNode = (getLCT n1 u).minNode := by
    intro u
    have h2 : (getLCT n2 u).left = (getLCT n1 u).left ∧
        (getLCT n2 u).right = (getLCT n1 u).right ∧
        (getLCT n2 u).minNode = (getLCT n1 u).minNode := by
      by_cases h : u = rOld
      · subst u; rw [getLCT_setLCT_self (hn1_sz.symm ▸ hrOld_lt)]; exact ⟨rfl, rfl, rfl⟩
      · rw [getLCT_setLCT_ne h]; exact ⟨rfl, rfl, rfl⟩
    by_cases h : u = v
    · subst u; rw [getLCT_setLCT_self (hn2_sz.symm ▸ hv)]; exact h2
    · rw [getLCT_setLCT_ne h]; exact h2
  have hn3_ap_ne : ∀ u, u ≠ v → (getLCT n3 u).auxParent = (getLCT n1 u).auxParent := by
    intro u huv
    rw [getLCT_setLCT_ne huv]
    by_cases h : u = rOld
    · subst u; rw [getLCT_setLCT_self (hn1_sz.symm ▸ hrOld_lt)]
    · rw [getLCT_setLCT_ne h]
  have hn3_v_ap : (getLCT n3 v).auxParent = none := by
    rw [getLCT_setLCT_self (hn2_sz.symm ▸ hv)]
  have hn3_v_pp : (getLCT n3 v).pathParent = oldRootNd.pathParent := by
    rw [getLCT_setLCT_self (hn2_sz.symm ▸ hv)]
  have hn3_v_lbl : (getLCT n3 v).leafLabel = oldRootNd.leafLabel := by
    rw [getLCT_setLCT_self (hn2_sz.symm ▸ hv)]
  have hn3_rep : RepresentsTree n3 cfg.N (some v) tNew :=
    hn1_rep.congr htNew_nd (fun u _ => hn3_lrm u)
      (fun u _ hne => hn3_ap_ne u (fun h => hne (by rw [h])))
  have htoAux_v : toAuxTree n3 cfg.N (some v) = tNew :=
    toAuxTree_eq_of_represents hn3_rep htNew_len
  have hn3_out : ∀ w, w ∉ inOrder tOld → getLCT n3 w = getLCT lct.nodes w := by
    intro w hw
    have hwv : w ≠ v := fun h => hw (h ▸ hv_in)
    have hwr : w ≠ rOld := fun h => hw (h ▸ htOld_rep.mem_of_root rfl)
    rw [getLCT_setLCT_ne hwv, getLCT_setLCT_ne hwr]
    exact hn1_out w (by rwa [hplug])
  have hroots_eq : auxRoots lct' = insert v ((auxRoots lct).erase rOld) := by
    ext u
    simp only [auxRoots, lct', hn3_sz, h.nodes_size, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hu_lt, hu_ap⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · right
        by_cases hu_in : u ∈ inOrder tOld
        · exfalso
          obtain ⟨_, _, hap⟩ := hn3_rep.auxParent_some_of_mem_ne htNew_nd (htNew_io ▸ hu_in) huv
          rw [hu_ap] at hap; simp at hap
        · have hur : u ≠ rOld := fun h => hu_in (h ▸ htOld_rep.mem_of_root rfl)
          rw [hn3_out u hu_in] at hu_ap
          exact ⟨hur, hu_lt, hu_ap⟩
    · rintro (rfl | ⟨hur, hu_lt, hu_ap⟩)
      · exact ⟨hv, hn3_v_ap⟩
      · have hu_rt : u ∈ auxRoots lct :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h.nodes_size.symm ▸ hu_lt), hu_ap⟩
        have hu_notin : u ∉ inOrder tOld := fun hin =>
          h.disjoint_auxTrees hrOld hu_rt (Ne.symm hur) u hin
            ((h.aux_root_spec u hu_rt).1.mem_of_root rfl)
        exact ⟨hu_lt, by rw [hn3_out u hu_notin]; exact hu_ap⟩
  have hother_nodes : ∀ r' ∈ auxRoots lct, r' ≠ rOld →
      ∀ u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')),
        getLCT n3 u = getLCT lct.nodes u := fun r' hr' hne u hu =>
    hn3_out u (fun hm => h.disjoint_auxTrees hrOld hr' (Ne.symm hne) u hm hu)
  have hother_tree : ∀ r' ∈ auxRoots lct, r' ≠ rOld →
      toAuxTree n3 cfg.N (some r') = toAuxTree lct.nodes cfg.N (some r') := by
    intro r' hr' hne
    have hsp' := h.aux_root_spec r' hr'
    have hnd' := hsp'.2.1.nodup h.wf
    have hlen' : (inOrder (toAuxTree lct.nodes cfg.N (some r'))).length ≤ cfg.N := by
      have hsub : (inOrder (toAuxTree lct.nodes cfg.N (some r'))).toFinset ⊆ Finset.range cfg.N :=
        fun u hu => Finset.mem_range.mpr (hsp'.2.1.mem_lt (List.mem_toFinset.mp hu))
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd', Finset.card_range] at this; exact this
    have hrep' : RepresentsTree n3 cfg.N (some r') (toAuxTree lct.nodes cfg.N (some r')) :=
      hsp'.1.congr hnd'
        (fun u hu => by rw [hother_nodes r' hr' hne u hu]; exact ⟨rfl, rfl, rfl⟩)
        (fun u hu _ => by rw [hother_nodes r' hr' hne u hu])
    exact toAuxTree_eq_of_represents hrep' hlen'
  have hmin_eq : (getLCT n3 v).minNode = (getLCT lct.nodes rOld).minNode := by
    obtain ⟨l', r', htNew_eq⟩ := exists_node_splayUp v lTree rTree ctx
    have hmn_v : (getLCT n3 v).minNode = leftmost v l' := by
      have h1 : RepresentsTree n3 cfg.N (some v) (splayUp v lTree rTree ctx).tree := hn3_rep
      rw [htNew_eq] at h1; exact h1.2.2.1
    have htOld_rep2 : RepresentsTree lct.nodes cfg.N (some rOld) tOld := htOld_rep
    cases htOld_eq : tOld with
    | nil => rw [htOld_eq] at htOld_rep2; exact False.elim htOld_rep2
    | node a l0 r0 =>
      rw [htOld_eq] at htOld_rep2
      rcases htOld_rep2 with ⟨rfl, _, hmn_r, _, _, _, _⟩
      have h1 := inOrder_head?_eq_leftmost v l' r'
      have h2 := inOrder_head?_eq_leftmost rOld l0 r0
      have hio' : inOrder (.node v l' r') = inOrder (.node rOld l0 r0) := by
        rw [← htNew_eq, ← htOld_eq]; exact htNew_io
      rw [hio', h2] at h1
      rw [hmn_v, hmn_r]
      exact Option.some.inj h1.symm
  have hInv' : LCTInv cfg lct' :=
    { wf := h.wf
      nodes_size := hn3_sz
      dashed_size := h.dashed_size
      dashed_spec := h.dashed_spec
      aux_root_spec := fun r' hr' => by
        rw [hroots_eq, Finset.mem_insert] at hr'
        rcases hr' with rfl | hr'er
        · dsimp only [lct']
          rw [htoAux_v]
          refine ⟨hn3_rep, htNew_io ▸ htOld_P, ?_, ?_⟩
          · rw [hn3_v_pp, hmin_eq]; exact hrOld_pp
          · rw [hn3_v_lbl, hmin_eq]; exact hrOld_lbl
        · obtain ⟨hne, hr'old⟩ := Finset.mem_erase.mp hr'er
          dsimp only [lct']
          rw [hother_tree r' hr'old hne]
          have hsp' := h.aux_root_spec r' hr'old
          have hr'_mem : r' ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')) :=
            hsp'.1.mem_of_root rfl
          have hnd' := hsp'.2.1.nodup h.wf
          have hrep' : RepresentsTree n3 cfg.N (some r') (toAuxTree lct.nodes cfg.N (some r')) :=
            hsp'.1.congr hnd'
              (fun u hu => by rw [hother_nodes r' hr'old hne u hu]; exact ⟨rfl, rfl, rfl⟩)
              (fun u hu _ => by rw [hother_nodes r' hr'old hne u hu])
          rw [hother_nodes r' hr'old hne r' hr'_mem]
          exact ⟨hrep', hsp'.2.1, hsp'.2.2.1, hsp'.2.2.2⟩
      cover := fun u hu => by
        obtain ⟨r', hr', hu_in⟩ := h.cover u hu
        by_cases hrr : r' = rOld
        · subst r'
          refine ⟨v, by rw [hroots_eq]; exact Finset.mem_insert_self _ _, ?_⟩
          dsimp only [lct']; rw [htoAux_v, htNew_io]; exact hu_in
        · refine ⟨r', by
            rw [hroots_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrr, hr'⟩), ?_⟩
          dsimp only [lct']; rw [hother_tree r' hr' hrr]; exact hu_in }
  have hv_not_er : v ∉ (auxRoots lct).erase rOld := by
    intro hm
    obtain ⟨hvr, hv_rt⟩ := Finset.mem_erase.mp hm
    exact h.disjoint_auxTrees hrOld hv_rt (Ne.symm hvr) v hv_in
      ((h.aux_root_spec v hv_rt).1.mem_of_root rfl)
  have hpot_diff : splayPotential cfg lct' - splayPotential cfg lct =
      potential (dashedWeight cfg) tNew - potential (dashedWeight cfg) tOld := by
    unfold splayPotential
    rw [hroots_eq, Finset.sum_insert hv_not_er]
    have hsum_old := Finset.add_sum_erase (auxRoots lct)
      (fun r => potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r))) hrOld
    have hsum_eq : ∑ r ∈ (auxRoots lct).erase rOld,
          potential (dashedWeight cfg) (toAuxTree lct'.nodes cfg.N (some r)) =
        ∑ r ∈ (auxRoots lct).erase rOld,
          potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r)) := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      obtain ⟨hne, hro⟩ := Finset.mem_erase.mp hr
      dsimp only [lct']; rw [hother_tree r hro hne]
    rw [hsum_eq, ← hsum_old]
    dsimp only [lct']; rw [htoAux_v]
    ring
  have haccess := splayUp_splayTime_amortized_le (dashedWeight_pos cfg) v lTree rTree ctx
  have htime_le : ((LCTState.splay lct v).time : ℝ) ≤
      2 * (splayTime (splayUp v lTree rTree ctx) : ℝ) + 2 := by
    have h1 : (LCTState.splay lct v).time = 2 * ctx.length + 1 := by omega
    have h2 : ctx.length ≤ splayTime (splayUp v lTree rTree ctx) := by
      simpa [rotations_splayUp] using rotations_le_splayTime (splayUp v lTree rTree ctx)
    rw [h1]; push_cast
    linarith [show (ctx.length : ℝ) ≤ (splayTime (splayUp v lTree rTree ctx) : ℝ) by
      exact_mod_cast h2]
  refine ⟨rOld, hrOld, lTree, rTree, ctx, hplug.symm, hres_ret ▸ hInv',
    by rw [hres_ret], by rw [hres_ret, hroots_eq]; exact Finset.mem_insert_self _ _,
    by rw [hres_ret]; exact hroots_eq, by rw [hres_ret]; exact htoAux_v,
    fun r' hr' hne u hu => by rw [hres_ret]; exact hother_nodes r' hr' hne u hu,
    fun r' hr' hne => by rw [hres_ret]; exact hother_tree r' hr' hne, ?_⟩
  rw [hres_ret, hpot_diff]
  change ((LCTState.splay lct v).time : ℝ) +
      2 * (potential (dashedWeight cfg) (splayUp v lTree rTree ctx).tree -
        potential (dashedWeight cfg) tOld) ≤
    6 * (nodeRank (dashedWeight cfg) tOld -
      nodeRank (dashedWeight cfg) (.node v lTree rTree)) + 4
  rw [← hplug]
  linarith

/-- Simplified `O(log N)` amortized corollary of `LCTState.splay_spec`. -/
theorem LCTState.splay_amortized_log {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct)
    {v : ℕ} (hv : v < cfg.N) :
    let res := LCTState.splay lct v
    LCTInv cfg res.ret ∧
    (res.time : ℝ) + 2 * (splayPotential cfg res.ret - splayPotential cfg lct) ≤
      6 * Real.logb 2 (cfg.N : ℝ) + 4 := by
  obtain ⟨rOld, hrOld, lTree, rTree, ctx, _, hInv', _, _, _, _, _, _, hbound⟩ := splay_spec h hv
  refine ⟨hInv', hbound.trans ?_⟩
  have htop_le : nodeRank (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some rOld)) ≤
      Real.logb 2 (cfg.N : ℝ) := by
    unfold nodeRank
    rw [h.subtreeWeight_auxRoot hrOld]
    have hmin_lt : (getLCT lct.nodes rOld).minNode < cfg.N := by
      obtain ⟨rest, hio⟩ := h.minNode_eq_head hrOld
      exact (h.aux_root_spec rOld hrOld).2.1.mem_lt (by rw [hio]; simp)
    exact Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast subSize_pos hmin_lt) (by exact_mod_cast subSize_le_N _)
  have hsub_nn : 0 ≤ nodeRank (dashedWeight cfg) (.node v lTree rTree) := by
    unfold nodeRank
    have hge : 1 ≤ subtreeWeight (dashedWeight cfg) (.node v lTree rTree) := by
      simp only [subtreeWeight_node]
      have hl := subtreeWeight_nonneg (fun x => (dashedWeight_pos cfg x).le) lTree
      have hr := subtreeWeight_nonneg (fun x => (dashedWeight_pos cfg x).le) rTree
      linarith [one_le_dashedWeight cfg v]
    exact Real.logb_nonneg (by norm_num) hge
  linarith

end InvariantAndSplay

end Papers.arxiv_2607_00612
