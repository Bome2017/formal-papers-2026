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

public import Papers.arxiv_2607_00612.LinkCutTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup

/-!
# Link-Cut Tree Congruence, Relaxed Invariant, and Right-Subtree Detachment

Supporting lemmas for Sleator–Tarjan `expose`:

* `TreeConfig` congruence lemmas for configs sharing `N` and `parent`
* `LCTInvExcept` and `splay_spec_except` (exempting the active solid-path head during `exposeLoop`)
* `mem_chain_iff_anc_between`, `ancCount`, and `split_maximalSolidPath`
* `detachRightCfg` and `detachRight_spec` (`ΔΦ_splay = 0`, `ΔΨ_HL ≤ 1`)

## Main definitions

* `Papers.arxiv_2607_00612.LCTInvExcept`: relaxed invariant during `exposeLoop`.
* `Papers.arxiv_2607_00612.detachRightCfg`: tree configuration after detaching `v.right`.

## Main results

* `Papers.arxiv_2607_00612.splay_spec_except`: `splay_spec` lifted to `LCTInvExcept`.
* `Papers.arxiv_2607_00612.detachRight_spec`: correctness and potential invariance of detaching
  `v.right`.

## References

* Daniel Dominic Sleator and Robert Endre Tarjan, *A data structure for dynamic trees*,
  Journal of Computer and System Sciences 26(3), pp. 362–391, 1983.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean
open Cslib.DataStructure.SplayTree

section ExposeHelpers

/-! ### Config Congruence on `w < cfg.N` and Tree Path Helpers -/

theorem subSize_le_of_anc {cfg : TreeConfig} {u v : ℕ} (hanc : TreeAnc cfg.parent u v) :
    subSize cfg v ≤ subSize cfg u := by
  classical
  rw [subSize_eq_card_filter, subSize_eq_card_filter]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hwlt, hvw⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hwlt, hanc.trans hvw⟩

theorem TreeConfig.WF.congr_same_parent {c₁ c₂ : TreeConfig} (h1 : c₁.WF)
    (hN : c₁.N = c₂.N) (hpar : c₁.parent = c₂.parent)
    (hsol : ∀ w < c₁.N, c₁.isSolid w = c₂.isSolid w)
    (hlbl : ∀ w < c₁.N, c₁.leafLbl w = c₂.leafLbl w) : c₂.WF :=
  { root_pos := hN ▸ h1.root_pos
    parent_zero := hpar ▸ h1.parent_zero
    parent_lt := fun v hv p hp => hN ▸ h1.parent_lt v (hN.symm ▸ hv) p (hpar.symm ▸ hp)
    parent_some := fun v hv hv0 => hpar ▸ h1.parent_some v (hN.symm ▸ hv) hv0
    exists_depth := by
      obtain ⟨d, hd⟩ := h1.exists_depth
      exact ⟨d, fun v hv p hp => hd v (hN.symm ▸ hv) p (hpar.symm ▸ hp)⟩
    solid_root := by rw [← hsol 0 h1.root_pos]; exact h1.solid_root
    solid_unique := fun u hu v₁ hv1 v₂ hv2 hp1 hp2 hs1 hs2 => by
      have hu' : u < c₁.N := hN.symm ▸ hu
      have hv1' : v₁ < c₁.N := hN.symm ▸ hv1
      have hv2' : v₂ < c₁.N := hN.symm ▸ hv2
      exact h1.solid_unique u hu' v₁ hv1' v₂ hv2' (hpar.symm ▸ hp1) (hpar.symm ▸ hp2)
        ((hsol v₁ hv1').trans hs1) ((hsol v₂ hv2').trans hs2)
    leafLbl_solid := fun v hv p hp hs => by
      have hv' : v < c₁.N := hN.symm ▸ hv
      have hp_lt := h1.parent_lt v hv' p (hpar.symm ▸ hp)
      rw [← hlbl v hv', ← hlbl p hp_lt]
      exact h1.leafLbl_solid v hv' p (hpar.symm ▸ hp) ((hsol v hv').trans hs) }

theorem subSize_congr_same_parent {c₁ c₂ : TreeConfig}
    (hN : c₁.N = c₂.N) (hpar : c₁.parent = c₂.parent) (w : ℕ) :
    subSize c₁ w = subSize c₂ w := by
  classical
  simp only [subSize_eq_card_filter, hN, hpar]

theorem dashedWeight_congr_same_parent {c₁ c₂ : TreeConfig}
    (hN : c₁.N = c₂.N) (hpar : c₁.parent = c₂.parent)
    (hsol : ∀ w < c₁.N, c₁.isSolid w = c₂.isSolid w) (v : ℕ) :
    dashedWeight c₁ v = dashedWeight c₂ v := by
  rw [dashedWeight_eq_one_add_sum, dashedWeight_eq_one_add_sum]
  congr 1
  refine Finset.sum_congr ?_ (fun c _ => by rw [subSize_congr_same_parent hN hpar])
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, ← hN, ← hpar]
  exact ⟨fun ⟨hc, hp, hs⟩ => ⟨hc, hp, (hsol c hc) ▸ hs⟩,
         fun ⟨hc, hp, hs⟩ => ⟨hc, hp, (hsol c hc).symm ▸ hs⟩⟩

theorem heavyDashedCount_congr_same_parent {c₁ c₂ : TreeConfig}
    (hN : c₁.N = c₂.N) (hpar : c₁.parent = c₂.parent)
    (hsol : ∀ w < c₁.N, c₁.isSolid w = c₂.isSolid w) :
    heavyDashedCount c₁ = heavyDashedCount c₂ := by
  classical
  rw [heavyDashedCount_eq_card_filter, heavyDashedCount_eq_card_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_range, ← hN, ← hpar]
  constructor
  · rintro ⟨hv, hs, p, hp, hlt⟩
    rw [subSize_congr_same_parent hN hpar p, subSize_congr_same_parent hN hpar v] at hlt
    exact ⟨hv, (hsol v hv) ▸ hs, p, hp, hlt⟩
  · rintro ⟨hv, hs, p, hp, hlt⟩
    rw [← subSize_congr_same_parent hN hpar p, ← subSize_congr_same_parent hN hpar v] at hlt
    exact ⟨hv, (hsol v hv).symm ▸ hs, p, hp, hlt⟩

theorem IsMaximalSolidPath.congr_same_parent {c₁ c₂ : TreeConfig} {P : List ℕ}
    (hP : IsMaximalSolidPath c₁ P) (hN : c₁.N = c₂.N) (hpar : c₁.parent = c₂.parent)
    (hsol : ∀ w < c₁.N, c₁.isSolid w = c₂.isSolid w) : IsMaximalSolidPath c₂ P := by
  cases P with
  | nil => exact False.elim hP
  | cons v₀ rest =>
    obtain ⟨hv0, hv0_ns, hstep, hlast⟩ := hP
    refine ⟨hN ▸ hv0, (hsol v₀ hv0) ▸ hv0_ns, ?_, ?_⟩
    · intro i hi
      obtain ⟨hb, hp, hs⟩ := hstep i hi
      exact ⟨hN ▸ hb, hpar ▸ hp, (hsol _ hb) ▸ hs⟩
    · intro c hc hcp
      have hc' : c < c₁.N := hN.symm ▸ hc
      exact (hsol c hc') ▸ hlast c hc' (hpar.symm ▸ hcp)

theorem LCTInv.congr_same_parent {c₁ c₂ : TreeConfig} {lct : LCTState}
    (h : LCTInv c₁ lct) (hN : c₁.N = c₂.N) (hpar : c₁.parent = c₂.parent)
    (hsol : ∀ w < c₁.N, c₁.isSolid w = c₂.isSolid w)
    (hlbl : ∀ w < c₁.N, c₁.leafLbl w = c₂.leafLbl w) : LCTInv c₂ lct :=
  { wf := h.wf.congr_same_parent hN hpar hsol hlbl
    nodes_size := h.nodes_size.trans hN
    dashed_size := h.dashed_size.trans hN
    dashed_spec := fun v hv => by
      have hv' : v < c₁.N := hN.symm ▸ hv
      rw [h.dashed_spec v hv', hsol v hv', hpar, hlbl v hv']
    aux_root_spec := fun r hr => by
      obtain ⟨hrep, hP, hpp, hlb⟩ := h.aux_root_spec r hr
      have hmn_lt : (getLCT lct.nodes r).minNode < c₁.N := by
        obtain ⟨rest, hio⟩ := h.minNode_eq_head hr
        exact hP.mem_lt (by rw [hio]; simp)
      refine ⟨hN ▸ hrep, hN ▸ hP.congr_same_parent hN hpar hsol, hpar ▸ hpp, ?_⟩
      rw [← hlbl _ hmn_lt]; exact hlb
    cover := fun v hv => by
      obtain ⟨r, hr, hmem⟩ := h.cover v (hN.symm ▸ hv)
      exact ⟨r, hr, hN ▸ hmem⟩ }

theorem splayPotential_congr_same_parent {c₁ c₂ : TreeConfig} {lct : LCTState}
    (hN : c₁.N = c₂.N) (hpar : c₁.parent = c₂.parent)
    (hsol : ∀ w < c₁.N, c₁.isSolid w = c₂.isSolid w) :
    splayPotential c₁ lct = splayPotential c₂ lct := by
  rw [splayPotential_eq_sum, splayPotential_eq_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [hN]
  exact (potential_congr_weight _ (fun x _ => dashedWeight_congr_same_parent hN hpar hsol x)).2

/-- Relaxed `LCTInv` used inside `exposeLoop`: identical to `LCTInv` except `dashedLabel` at the
active solid-path head `activeTop` is allowed to hold its stale pre-expose value until the next
splice clears it. -/
structure LCTInvExcept (cfg : TreeConfig) (lct : LCTState) (activeTop : ℕ) : Prop where
  wf : cfg.WF
  nodes_size : lct.nodes.size = cfg.N
  dashed_size : lct.dashedLabel.size = cfg.N
  dashed_spec : ∀ v < cfg.N, v ≠ activeTop →
    lct.dashedLabel.getD v none =
      if cfg.isSolid v ∨ cfg.parent v = none then none else some (cfg.leafLbl v)
  dashed_zero : lct.dashedLabel.getD 0 none = none
  aux_root_spec : ∀ r ∈ auxRoots lct,
    let t := toAuxTree lct.nodes cfg.N (some r)
    RepresentsTree lct.nodes cfg.N (some r) t ∧
    IsMaximalSolidPath cfg (inOrder t) ∧
    (getLCT lct.nodes r).pathParent = cfg.parent (getLCT lct.nodes r).minNode ∧
    (getLCT lct.nodes r).leafLabel = cfg.leafLbl (getLCT lct.nodes r).minNode
  cover : ∀ v < cfg.N, ∃ r ∈ auxRoots lct, v ∈ inOrder (toAuxTree lct.nodes cfg.N (some r))

theorem LCTInv.toExcept {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct) (top : ℕ) :
    LCTInvExcept cfg lct top :=
  { wf := h.wf
    nodes_size := h.nodes_size
    dashed_size := h.dashed_size
    dashed_spec := fun v hv _ => h.dashed_spec v hv
    dashed_zero := by simpa [h.wf.parent_zero] using h.dashed_spec 0 h.wf.root_pos
    aux_root_spec := h.aux_root_spec
    cover := h.cover }

theorem LCTInvExcept.toInv_of_zero {cfg : TreeConfig} {lct : LCTState}
    (h : LCTInvExcept cfg lct 0) : LCTInv cfg lct :=
  { wf := h.wf
    nodes_size := h.nodes_size
    dashed_size := h.dashed_size
    dashed_spec := fun v hv => by
      by_cases hv0 : v = 0
      · subst v; simp [h.dashed_zero, h.wf.parent_zero]
      · exact h.dashed_spec v hv hv0
    aux_root_spec := h.aux_root_spec
    cover := h.cover }

theorem LCTInvExcept.exists_lctInv {cfg : TreeConfig} {lct : LCTState} {top : ℕ}
    (h : LCTInvExcept cfg lct top) : ∃ dl, LCTInv cfg ⟨lct.nodes, dl⟩ := by
  let dlFix := setOpt lct.dashedLabel top
    (if cfg.isSolid top ∨ cfg.parent top = none then none else some (cfg.leafLbl top))
  refine ⟨dlFix,
    { wf := h.wf
      nodes_size := h.nodes_size
      dashed_size := by rw [size_setOpt, h.dashed_size]
      dashed_spec := fun u hu => by
        by_cases hut : u = top
        · subst u; exact getD_setOpt_self (h.dashed_size.symm ▸ hu) _
        · rw [getD_setOpt_ne hut]; exact h.dashed_spec u hu hut
      aux_root_spec := h.aux_root_spec
      cover := h.cover }⟩

theorem LCTInvExcept.disjoint_auxTrees {cfg : TreeConfig} {lct : LCTState} {top : ℕ}
    (h : LCTInvExcept cfg lct top) {r₁ r₂ : ℕ} (hr1 : r₁ ∈ auxRoots lct)
    (hr2 : r₂ ∈ auxRoots lct) (hne : r₁ ≠ r₂) :
    ∀ u, u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r₁)) →
      u ∉ inOrder (toAuxTree lct.nodes cfg.N (some r₂)) := by
  obtain ⟨dl, hI⟩ := h.exists_lctInv
  exact hI.disjoint_auxTrees hr1 hr2 hne

theorem LCTInvExcept.minNode_eq_head {cfg : TreeConfig} {lct : LCTState} {top : ℕ}
    (h : LCTInvExcept cfg lct top) {r : ℕ} (hr : r ∈ auxRoots lct) :
    ∃ rest, inOrder (toAuxTree lct.nodes cfg.N (some r)) =
      (getLCT lct.nodes r).minNode :: rest := by
  obtain ⟨dl, hI⟩ := h.exists_lctInv
  exact hI.minNode_eq_head hr

theorem LCTInvExcept.subtreeWeight_auxRoot {cfg : TreeConfig} {lct : LCTState} {top : ℕ}
    (h : LCTInvExcept cfg lct top) {r : ℕ} (hr : r ∈ auxRoots lct) :
    subtreeWeight (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r)) =
      (subSize cfg (getLCT lct.nodes r).minNode : ℝ) := by
  obtain ⟨dl, hI⟩ := h.exists_lctInv
  exact hI.subtreeWeight_auxRoot hr

/-- `LCTState.splay` never inspects `dashedLabel`, so its output nodes and time are independent of
`dashedLabel`. -/
theorem splay_nodes_indep (n : Array LCTNode) (d₁ d₂ : Array (Option ℕ)) (p : ℕ) :
    (LCTState.splay ⟨n, d₁⟩ p).ret.nodes = (LCTState.splay ⟨n, d₂⟩ p).ret.nodes ∧
    (LCTState.splay ⟨n, d₁⟩ p).time = (LCTState.splay ⟨n, d₂⟩ p).time := by
  have h1 := LCTState.splay_ret_time ⟨n, d₁⟩ p
  have h2 := LCTState.splay_ret_time ⟨n, d₂⟩ p
  exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩

/-- Lift `LCTState.splay_spec` to `LCTInvExcept` with zero proof duplication. -/
theorem splay_spec_except {cfg : TreeConfig} {lct : LCTState} {top : ℕ}
    (h : LCTInvExcept cfg lct top) {v : ℕ} (hv : v < cfg.N) :
    let res := LCTState.splay lct v
    let lct' := res.ret
    ∃ rOld ∈ auxRoots lct, ∃ lTree rTree ctx,
      toAuxTree lct.nodes cfg.N (some rOld) = plug (.node v lTree rTree) ctx ∧
      LCTInvExcept cfg lct' top ∧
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
  obtain ⟨dlFix, hFix⟩ := h.exists_lctInv
  obtain ⟨rOld, hrOld, lTree, rTree, ctx, hplug, hInv', _, hv_rt, hroots, htoV,
    hother_nd, hother_tr, hbound⟩ := LCTState.splay_spec hFix hv
  have hind := splay_nodes_indep lct.nodes lct.dashedLabel dlFix v
  have hdl_eq : (LCTState.splay lct v).ret.dashedLabel = lct.dashedLabel :=
    LCTState.splay_ret_dashedLabel lct v
  have haux_eq : auxRoots (LCTState.splay lct v).ret =
      auxRoots (LCTState.splay ⟨lct.nodes, dlFix⟩ v).ret := by
    simp only [auxRoots_eq_filter, hind.1]
  have hpot_eq : splayPotential cfg (LCTState.splay lct v).ret =
      splayPotential cfg (LCTState.splay ⟨lct.nodes, dlFix⟩ v).ret := by
    simp only [splayPotential_eq_sum, haux_eq, hind.1]
  have hInvEx' : LCTInvExcept cfg (LCTState.splay lct v).ret top :=
    { wf := hInv'.wf
      nodes_size := by rw [hind.1]; exact hInv'.nodes_size
      dashed_size := by rw [hdl_eq]; exact h.dashed_size
      dashed_spec := fun u hu hne => by rw [hdl_eq]; exact h.dashed_spec u hu hne
      dashed_zero := by rw [hdl_eq]; exact h.dashed_zero
      aux_root_spec := fun r hr => by
        rw [haux_eq] at hr; rw [hind.1]; exact hInv'.aux_root_spec r hr
      cover := fun u hu => by rw [haux_eq, hind.1]; exact hInv'.cover u hu }
  refine ⟨rOld, hrOld, lTree, rTree, ctx, hplug, hInvEx', hdl_eq, haux_eq ▸ hv_rt,
    haux_eq ▸ hroots, hind.1 ▸ htoV,
    fun r' hr' hne u hu => hind.1 ▸ hother_nd r' hr' hne u hu,
    fun r' hr' hne => hind.1 ▸ hother_tr r' hr' hne, ?_⟩
  rw [hind.2, hpot_eq]
  exact hbound

/-- Every vertex in a maximal solid path `v₀ :: rest` is a descendant of `v₀`. -/
theorem IsMaximalSolidPath.anc_of_mem {cfg : TreeConfig} {v₀ : ℕ} {rest : List ℕ}
    (hP : IsMaximalSolidPath cfg (v₀ :: rest)) {u : ℕ} (hu : u ∈ v₀ :: rest) :
    TreeAnc cfg.parent v₀ u := by
  obtain ⟨_, _, hstep, _⟩ := hP
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  have haux : ∀ k (hk : k < (v₀ :: rest).length), TreeAnc cfg.parent v₀ (v₀ :: rest)[k] := by
    intro k
    induction k with
    | zero => intro _; exact .refl v₀
    | succ k ih =>
      intro hk
      have hs := hstep k hk
      exact .step hs.2.1 (ih (by omega))
  exact haux i hi

/-- Every vertex in a maximal solid path `v₀ :: rest` satisfies `isSolid u = true` iff `u ≠ v₀`.
-/
theorem IsMaximalSolidPath.isSolid_of_mem_ne_head {cfg : TreeConfig}
    {v₀ : ℕ} {rest : List ℕ} (hP : IsMaximalSolidPath cfg (v₀ :: rest))
    {u : ℕ} (hu : u ∈ v₀ :: rest) (hne : u ≠ v₀) : cfg.isSolid u = true := by
  obtain ⟨_, _, hstep, _⟩ := hP
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  cases i with
  | zero => exact absurd rfl hne
  | succ k => exact (hstep k hi).2.2

/-- Any chain `L` of parent-linked vertices `< cfg.N` contains `u` iff `u` lies between `L.head`
and `L.getLast` in `TreeAnc cfg.parent`. -/
theorem mem_chain_iff_anc_between {cfg : TreeConfig} (hWF : cfg.WF) {L : List ℕ} (hne : L ≠ [])
    (hlt : ∀ x ∈ L, x < cfg.N)
    (hstep : ∀ i (hi : i + 1 < L.length), cfg.parent L[i + 1] = some L[i]) (u : ℕ) :
    u ∈ L ↔ TreeAnc cfg.parent (L.head hne) u ∧ TreeAnc cfg.parent u (L.getLast hne) := by
  have hanc_idx : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j →
      TreeAnc cfg.parent L[i] L[j] := by
    intro i j hi hj hij
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact .refl _
    | succ k ih =>
      by_cases hik : i = k + 1
      · subst hik; exact .refl _
      · exact .step (hstep k hj) (ih (by omega) (by omega))
  constructor
  · intro hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have h0 : L.head hne = L[0] := List.head_eq_getElem hne
    have hl : L.getLast hne = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
    rw [h0, hl]
    exact ⟨hanc_idx 0 i (by omega) hi (Nat.zero_le _), hanc_idx i (L.length -
      1) hi (by omega) (by omega)⟩
  · rintro ⟨hhead, hlast⟩
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    have haux : ∀ k (hk : k < L.length), TreeAnc cfg.parent L[0] u →
        TreeAnc cfg.parent u L[k] → u ∈ L := by
      intro k
      induction k with
      | zero =>
        intro hk h1 h2
        have hu_eq : u = L[0] :=
          h2.antisymm hWF (h2.lt_of_wf hWF (hlt _ (List.getElem_mem hk)))
            (hlt _ (List.getElem_mem hk)) h1
        exact hu_eq ▸ List.getElem_mem hk
      | succ k ih =>
        intro hk h1 h2
        cases h2 with
        | refl => exact List.getElem_mem hk
        | step hp hrest =>
          have hpk : cfg.parent L[k + 1] = some L[k] := hstep k hk
          rw [hpk] at hp
          cases Option.some.inj hp
          exact ih (by omega) h1 hrest
    rw [List.head_eq_getElem hne] at hhead
    rw [List.getLast_eq_getElem hne] at hlast
    exact haux (L.length - 1) (by omega) hhead hlast

/-- Strict ancestor count of `v` in `cfg`: strictly decreases on every upward step! -/
@[expose] noncomputable def ancCount (cfg : TreeConfig) (v : ℕ) : ℕ := by
  classical
  exact ((Finset.range cfg.N).filter (fun u => u ≠ v ∧ TreeAnc cfg.parent u v)).card

theorem ancCount_lt_N (cfg : TreeConfig) {v : ℕ} (hv : v < cfg.N) :
    ancCount cfg v < cfg.N := by
  classical
  unfold ancCount
  have hssub : (Finset.range cfg.N).filter (fun u => u ≠ v ∧ TreeAnc cfg.parent u v) ⊂
      Finset.range cfg.N := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hv_in : v ∈ Finset.range cfg.N := Finset.mem_range.mpr hv
    rw [← heq, Finset.mem_filter] at hv_in
    exact hv_in.2.1 rfl
  exact (Finset.card_lt_card hssub).trans_eq (Finset.card_range cfg.N)

theorem ancCount_lt_of_anc_ne {cfg : TreeConfig} (hWF : cfg.WF) {u v : ℕ}
    (hv : v < cfg.N) (hanc : TreeAnc cfg.parent u v) (hne : u ≠ v) :
    ancCount cfg u < ancCount cfg v := by
  classical
  obtain ⟨depth, hdep⟩ := hWF.exists_depth
  have hu_lt := hanc.lt_of_wf hWF hv
  have hlt_uv := hanc.depth_lt_of_ne hWF hdep hv hne
  unfold ancCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro w hw
    obtain ⟨hwlt, hwu, hwu_anc⟩ := Finset.mem_filter.mp hw
    have hwv : w ≠ v := by
      intro hEq; subst w
      have := hwu_anc.depth_le hWF hdep hu_lt; omega
    exact Finset.mem_filter.mpr ⟨hwlt, hwv, hwu_anc.trans hanc⟩
  · intro heq
    have hu_in : u ∈ (Finset.range cfg.N).filter (fun w => w ≠ v ∧ TreeAnc cfg.parent w v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hne, hanc⟩
    rw [← heq, Finset.mem_filter] at hu_in
    exact hu_in.2.1 rfl

/-- Splitting a maximal solid path `P = L ++ [p] ++ R` yields the exact parent/solid-child
properties at `p`. -/
theorem split_maximalSolidPath {cfg : TreeConfig} {L R : List ℕ} {p : ℕ}
    (hP : IsMaximalSolidPath cfg (L ++ [p] ++ R)) :
    (∀ i (hi : i + 1 < (L ++ [p]).length),
      let a := (L ++ [p])[i]
      let b := (L ++ [p])[i + 1]
      b < cfg.N ∧ cfg.parent b = some a ∧ cfg.isSolid b = true) ∧
    (R = [] → ∀ c < cfg.N, cfg.parent c = some p → cfg.isSolid c = false) ∧
    (∀ rTop rRest, R = rTop :: rRest →
      rTop < cfg.N ∧ cfg.parent rTop = some p ∧ cfg.isSolid rTop = true ∧
      (∀ i (hi : i + 1 < (rTop :: rRest).length),
        let a := (rTop :: rRest)[i]
        let b := (rTop :: rRest)[i + 1]
        b < cfg.N ∧ cfg.parent b = some a ∧ cfg.isSolid b = true) ∧
      (∀ c < cfg.N, cfg.parent c = some ((rTop :: rRest).getLast (List.cons_ne_nil _ _)) →
        cfg.isSolid c = false)) := by
  have hne : L ++ [p] ++ R ≠ [] := by simp
  cases hfull : L ++ [p] ++ R with
  | nil => exact absurd hfull hne
  | cons v₀ rest =>
    rw [hfull] at hP
    obtain ⟨hv0, hv0_ns, hstep, hlast⟩ := hP
    have hstep' : ∀ i (hi : i + 1 < (L ++ [p] ++ R).length),
        let a := (L ++ [p] ++ R)[i]
        let b := (L ++ [p] ++ R)[i + 1]
        b < cfg.N ∧ cfg.parent b = some a ∧ cfg.isSolid b = true := by
      intro i hi
      have h := hstep i (by rw [← hfull]; exact hi)
      simp only [← hfull] at h
      exact h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hi' : i + 1 < (L ++ [p] ++ R).length := by simp at hi ⊢; omega
      have hs := hstep' i hi'
      have h1 : (L ++ [p] ++ R)[i] = (L ++ [p])[i] := List.getElem_append_left (by omega)
      have h2 : (L ++ [p] ++ R)[i + 1] = (L ++ [p])[i + 1] := List.getElem_append_left hi
      simpa only [h1, h2] using hs
    · intro hR c hc hcp
      subst R
      have hlast_eq : (v₀ :: rest).getLast (List.cons_ne_nil _ _) = p := by
        have h1 : (L ++ [p] ++ []).getLast hne = p := by simp
        simpa [hfull] using h1
      exact hlast c hc (hlast_eq.symm ▸ hcp)
    · intro rTop rRest hR
      subst R
      have hidx : L.length + 1 < (L ++ [p] ++ (rTop :: rRest)).length := by simp
      have hs0 := hstep' L.length hidx
      have ha0 : (L ++ [p] ++ (rTop :: rRest))[L.length] = p := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
      have hb0 : (L ++ [p] ++ (rTop :: rRest))[L.length + 1] = rTop := by
        rw [List.getElem_append_right (by simp)]; simp
      simp only [ha0, hb0] at hs0
      refine ⟨hs0.1, hs0.2.1, hs0.2.2, ?_, ?_⟩
      · intro i hi
        have hi' : (L.length + 1 + i) + 1 < (L ++ [p] ++ (rTop :: rRest)).length := by
          simp at hi ⊢; omega
        have hs := hstep' (L.length + 1 + i) hi'
        have hlenLp : (L ++ [p]).length = L.length + 1 := by simp
        have h1 : (L ++ [p] ++ (rTop :: rRest))[L.length + 1 + i] = (rTop :: rRest)[i] := by
          rw [List.getElem_append_right (by omega)]; simp [hlenLp]
        have h2 : (L ++ [p] ++ (rTop :: rRest))[L.length + 1 + i + 1] = (rTop :: rRest)[i + 1] := by
          have hsub : L.length + 1 + i + 1 - (L ++ [p]).length = i + 1 := by omega
          have hle : (L ++ [p]).length ≤ L.length + 1 + i + 1 := by omega
          simp only [List.getElem_append_right hle, hsub]
        simpa only [h1, h2] using hs
      · intro c hc hcp
        have hlast_eq : (v₀ :: rest).getLast (List.cons_ne_nil _ _) =
            (rTop :: rRest).getLast (List.cons_ne_nil _ _) := by
          have h1 : (L ++ [p] ++ (rTop :: rRest)).getLast hne =
              (rTop :: rRest).getLast (List.cons_ne_nil _ _) := by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simpa [hfull] using h1
        exact hlast c hc (hlast_eq.symm ▸ hcp)

/-- Upper bound on list length for nodup lists inside `0..N-1`. -/
theorem length_le_of_nodup_lt {N : ℕ} {L : List ℕ} (hnd : L.Nodup) (hlt : ∀ u ∈ L, u < N) :
    L.length ≤ N := by
  classical
  have hsub : L.toFinset ⊆ Finset.range N := fun u hu =>
    Finset.mem_range.mpr (hlt u (List.mem_toFinset.mp hu))
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
  exact this

/-! ### Step 1 of `expose`: Detaching `v.right` (`ΔΦ_splay = 0`, `ΔΨ_HL ≤ 1`) -/

/-- `TreeConfig` obtained by turning any solid outgoing edge from `v` dashed (preserving `parent`,
`N`, and `leafLbl`). -/
@[expose, simps] def detachRightCfg (cfg : TreeConfig) (v : ℕ) : TreeConfig :=
  { cfg with isSolid := fun w => if cfg.parent w = some v then false else cfg.isSolid w }

theorem subSize_detachRightCfg (cfg : TreeConfig) (v w : ℕ) :
    subSize (detachRightCfg cfg v) w = subSize cfg w := rfl

theorem wf_detachRightCfg {cfg : TreeConfig} (hWF : cfg.WF) (v : ℕ) :
    (detachRightCfg cfg v).WF :=
  { root_pos := hWF.root_pos
    parent_zero := hWF.parent_zero
    parent_lt := hWF.parent_lt
    parent_some := hWF.parent_some
    exists_depth := hWF.exists_depth
    solid_root := by simp [detachRightCfg, hWF.parent_zero, hWF.solid_root]
    solid_unique := fun u hu w₁ hw1 w₂ hw2 hp1 hp2 hs1 hs2 => by
      simp only [detachRightCfg] at hs1 hs2
      split_ifs at hs1
      split_ifs at hs2
      exact hWF.solid_unique u hu w₁ hw1 w₂ hw2 hp1 hp2 hs1 hs2
    leafLbl_solid := fun w hw p hp hs => by
      simp only [detachRightCfg] at hs
      split_ifs at hs
      exact hWF.leafLbl_solid w hw p hp hs }

/-- Detaching `v.right` after `splay v` preserves `LCTInv`, leaves `splayPotential` UNCHANGED
(`ΔΦ_splay = 0`), increases `heavyDashedCount` by at most `1`, and produces `detached` matching
`v`'s solid child (if any). -/
theorem detachRight_spec {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct)
    {v : ℕ} (hv_rt : v ∈ auxRoots lct) :
    let vnd := getLCT lct.nodes v
    let j_v := vnd.leafLabel
    let res :=
      match vnd.right with
      | none => (lct.nodes, lct.dashedLabel, (none : Option ℕ))
      | some rv =>
        let rTop := (getLCT lct.nodes rv).minNode
        let n1a := setLCT lct.nodes v { vnd with right := none }
        let n1b := setLCT n1a rv
          { getLCT n1a rv with auxParent := none, pathParent := some v, leafLabel := j_v }
        (n1b, setOpt lct.dashedLabel rTop (some j_v), some rv)
    let lct' : LCTState := ⟨res.1, res.2.1⟩
    let detached := res.2.2
    let cfg' := detachRightCfg cfg v
    LCTInv cfg' lct' ∧
    j_v = cfg.leafLbl v ∧
    v ∈ auxRoots lct' ∧
    (getLCT lct'.nodes v).right = none ∧
    (getLCT lct'.nodes v).minNode = (getLCT lct.nodes v).minNode ∧
    (getLCT lct'.nodes v).pathParent = (getLCT lct.nodes v).pathParent ∧
    (getLCT lct'.nodes v).leafLabel = j_v ∧
    splayPotential cfg' lct' = splayPotential cfg lct ∧
    heavyDashedCount cfg' ≤ heavyDashedCount cfg + 1 ∧
    (match detached with
     | none => ∀ c < cfg.N, cfg.parent c = some v → cfg.isSolid c = false
     | some rv =>
       rv ∈ auxRoots lct' ∧ rv ≠ v ∧
       let rTop := (getLCT lct'.nodes rv).minNode
       rTop < cfg.N ∧ cfg.parent rTop = some v ∧ cfg.isSolid rTop = true ∧
       (getLCT lct'.nodes rv).pathParent = some v ∧
       (getLCT lct'.nodes rv).leafLabel = j_v ∧
       lct'.dashedLabel.getD rTop none = some j_v) := by
  classical
  have hv_lt : v < cfg.N := by
    have := (Finset.mem_filter.mp hv_rt).1
    rw [h.nodes_size] at this; exact Finset.mem_range.mp this
  obtain ⟨htV_rep, htV_P, hv_pp, hv_lbl⟩ := h.aux_root_spec v hv_rt
  set tV := toAuxTree lct.nodes cfg.N (some v)
  have htV_nd : (inOrder tV).Nodup := htV_P.nodup h.wf
  cases htV_eq : tV with
  | nil => rw [htV_eq] at htV_rep; exact False.elim htV_rep
  | node a L R =>
    have htV_rep2 : RepresentsTree lct.nodes cfg.N (some v) (.node a L R) := htV_eq ▸ htV_rep
    rcases htV_rep2 with ⟨rfl, _, hv_mn, hL_rep, hR_rep, hLap, hRap⟩
    have htV_P2 : IsMaximalSolidPath cfg (inOrder L ++ [v] ++ inOrder R) := by
      simpa only [htV_eq, inOrder_node] using htV_P
    obtain ⟨hL_step, hR_nil, hR_cons⟩ := split_maximalSolidPath htV_P2
    obtain ⟨hL_nd, hR_nd, hv_notL, hv_notR, hLR_disj⟩ := nodup_inOrder_node (htV_eq ▸ htV_nd)
    have hv_lbl_eq : (getLCT lct.nodes v).leafLabel = cfg.leafLbl v := by
      rw [hv_lbl]
      obtain ⟨rest, hio⟩ := h.minNode_eq_head hv_rt
      have hP' : IsMaximalSolidPath cfg ((getLCT lct.nodes v).minNode :: rest) := hio ▸ htV_P
      have hv_in : v ∈ (getLCT lct.nodes v).minNode :: rest := by
        rw [← hio]; exact htV_rep.mem_of_root rfl
      exact (hP'.leafLbl_eq h.wf hv_in).symm
    cases hro : (getLCT lct.nodes v).right with
    | none =>
      have hR_eq : R = .nil := by
        have := hR_rep.rootKey_eq; rw [hro] at this; cases R <;> simp [rootKey] at this ⊢
      have hno_sc : ∀ c < cfg.N, cfg.parent c = some v → cfg.isSolid c = false :=
        hR_nil (by simp [hR_eq])
      have hsol_eq : ∀ w < cfg.N, cfg.isSolid w = (detachRightCfg cfg v).isSolid w := by
        intro w hw; simp only [detachRightCfg]
        split_ifs with hp
        · exact hno_sc w hw hp
        · rfl
      dsimp only
      rw [hro]
      dsimp only
      refine ⟨h.congr_same_parent rfl rfl hsol_eq (fun _ _ => rfl), hv_lbl_eq, hv_rt, hro,
        rfl, rfl, rfl,
        (splayPotential_congr_same_parent (c₁ := cfg) (c₂ := detachRightCfg cfg v) (lct := lct)
          rfl rfl hsol_eq).symm,
        by
          rw [← heavyDashedCount_congr_same_parent (c₁ := cfg) (c₂ := detachRightCfg cfg v)
            rfl rfl hsol_eq]
          omega,
        hno_sc⟩
    | some rv =>
      cases hR_eq : R with
      | nil =>
        have := hR_rep.rootKey_eq; rw [hro, hR_eq] at this; simp [rootKey] at this
      | node b rL rR =>
        have hR_rep2 : RepresentsTree lct.nodes cfg.N (some rv) (.node b rL rR) := by
          rw [← hro, ← hR_eq]; exact hR_rep
        rcases hR_rep2 with ⟨rfl, hrv_lt, hrv_mn, hrL_rep, hrR_rep, hrLap, hrRap⟩
        have hrv_inR : rv ∈ inOrder R := by rw [hR_eq]; simp
        have hrv_ne_v : rv ≠ v := fun hEq => hv_notR (hEq ▸ hrv_inR)
        have hrv_notL : rv ∉ inOrder L := fun hmem => hLR_disj rv hmem hrv_inR
        have hrv_ap_v : (getLCT lct.nodes rv).auxParent = some v := hRap rv hro
        obtain ⟨rRest, hR_io⟩ := inOrder_eq_leftmost_cons rv rL rR
        set rTop := leftmost rv rL
        have hrv_mn_eq : (getLCT lct.nodes rv).minNode = rTop := hrv_mn
        have hR_io' : inOrder R = rTop :: rRest := by rw [hR_eq]; exact hR_io
        obtain ⟨hrTop_lt, hrTop_par, hrTop_sol, hrRest_step, hrRest_last⟩ :=
          hR_cons rTop rRest hR_io'
        have hrTop_inR : rTop ∈ inOrder R := by rw [hR_io']; simp
        have hrTop_lbl : cfg.leafLbl rTop = cfg.leafLbl v := by
          obtain ⟨rest, hio⟩ := h.minNode_eq_head hv_rt
          have hP' : IsMaximalSolidPath cfg ((getLCT lct.nodes v).minNode :: rest) := hio ▸ htV_P
          have hr_in : rTop ∈ (getLCT lct.nodes v).minNode :: rest := by
            rw [← hio]; change rTop ∈ inOrder tV
            rw [htV_eq, inOrder_node]; exact List.mem_append_right _ hrTop_inR
          have hv_in : v ∈ (getLCT lct.nodes v).minNode :: rest := by
            rw [← hio]; exact htV_rep.mem_of_root rfl
          rw [hP'.leafLbl_eq h.wf hr_in, hP'.leafLbl_eq h.wf hv_in]
        set vnd := getLCT lct.nodes v
        set j_v := vnd.leafLabel
        set n1a := setLCT lct.nodes v { vnd with right := none }
        set n1b := setLCT n1a rv
          { getLCT n1a rv with auxParent := none, pathParent := some v, leafLabel := j_v }
        set dl1 := setOpt lct.dashedLabel rTop (some j_v)
        set lct' : LCTState := ⟨n1b, dl1⟩
        set cfg' := detachRightCfg cfg v
        have hn1a_sz : n1a.size = cfg.N := by rw [size_setLCT, h.nodes_size]
        have hn1b_sz : n1b.size = cfg.N := by rw [size_setLCT, hn1a_sz]
        have hdl1_sz : dl1.size = cfg.N := by rw [size_setOpt, h.dashed_size]
        have hn1b_v : getLCT n1b v = { vnd with right := none } := by
          rw [getLCT_setLCT_ne (Ne.symm hrv_ne_v), getLCT_setLCT_self (h.nodes_size.symm ▸ hv_lt)]
        have hn1b_rv : getLCT n1b rv =
            { getLCT lct.nodes rv with auxParent := none, pathParent := some v, leafLabel :=
              j_v } := by
          rw [getLCT_setLCT_self (hn1a_sz.symm ▸ hrv_lt), getLCT_setLCT_ne hrv_ne_v]
        have hn1b_other : ∀ u, u ≠ v → u ≠ rv → getLCT n1b u = getLCT lct.nodes u :=
          fun u huv hurv => by
          rw [getLCT_setLCT_ne hurv, getLCT_setLCT_ne huv]
        have hsol_diff : ∀ w < cfg.N, w ≠ rTop → cfg'.isSolid w = cfg.isSolid w := by
          intro w hw hne
          simp only [cfg', detachRightCfg]
          split_ifs with hp
          · cases hs : cfg.isSolid w with
            | false => rfl
            | true =>
              exact absurd
                (h.wf.solid_unique v hv_lt w hw rTop hrTop_lt hp hrTop_par hs hrTop_sol) hne
          · rfl
        have hroots_eq : auxRoots lct' = insert rv (auxRoots lct) := by
          ext u
          simp only [auxRoots_eq_filter, lct', hn1b_sz, h.nodes_size, Finset.mem_filter,
            Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨hu_lt, hu_ap⟩
            by_cases hurv : u = rv
            · exact Or.inl hurv
            · right
              by_cases huv : u = v
              · subst u; exact ⟨hv_lt, (Finset.mem_filter.mp hv_rt).2⟩
              · rw [hn1b_other u huv hurv] at hu_ap; exact ⟨hu_lt, hu_ap⟩
          · rintro (rfl | ⟨hu_lt, hu_ap⟩)
            · exact ⟨hrv_lt, by rw [hn1b_rv]⟩
            · by_cases huv : u = v
              · subst u; exact ⟨hv_lt, by rw [hn1b_v]; exact hu_ap⟩
              · by_cases hurv : u = rv
                · subst u; rw [hrv_ap_v] at hu_ap; simp at hu_ap
                · exact ⟨hu_lt, by rw [hn1b_other u huv hurv]; exact hu_ap⟩
        have hrv_not_roots : rv ∉ auxRoots lct := by
          intro hm
          have := (Finset.mem_filter.mp hm).2
          rw [hrv_ap_v] at this; simp at this
        have hL_rep' : RepresentsTree n1b cfg.N (getLCT n1b v).left L := by
          rw [hn1b_v]
          exact hL_rep.congr hL_nd
            (fun u hu => by
              rw [hn1b_other u (fun h => hv_notL (h ▸ hu)) (fun h => hrv_notL (h ▸ hu))]
              exact ⟨rfl, rfl, rfl⟩)
            (fun u hu _ => by
              rw [hn1b_other u (fun h => hv_notL (h ▸ hu)) (fun h => hrv_notL (h ▸ hu))])
        have hv_rep' : RepresentsTree n1b cfg.N (some v) (.node v L .nil) := by
          refine ⟨rfl, hv_lt, by rw [hn1b_v]; exact hv_mn, hL_rep',
            by rw [hn1b_v]; trivial, ?_, by rw [hn1b_v]; intro k hk; simp at hk⟩
          intro k hk
          rw [hn1b_v] at hk
          have hkL : k ∈ inOrder L := hL_rep.mem_of_root (hL_rep.rootKey_eq.symm ▸ hk)
          rw [hn1b_other k (fun h => hv_notL (h ▸ hkL)) (fun h => hrv_notL (h ▸ hkL))]
          exact hLap k hk
        have hrv_rep' : RepresentsTree n1b cfg.N (some rv) R := by
          rw [hR_eq]
          have hsub : RepresentsTree lct.nodes cfg.N (some rv) (.node rv rL rR) := by
            rw [← hro, ← hR_eq]; exact hR_rep
          exact hsub.congr (hR_eq ▸ hR_nd)
            (fun u hu => by
              by_cases hurv : u = rv
              · subst u; rw [hn1b_rv]; exact ⟨rfl, rfl, rfl⟩
              · rw [hn1b_other u (fun h => hv_notR (hR_eq ▸ h ▸ hu)) hurv]; exact ⟨rfl, rfl, rfl⟩)
            (fun u hu hne => by
              have hurv : u ≠ rv := fun h => hne (by simp [h])
              rw [hn1b_other u (fun h => hv_notR (hR_eq ▸ h ▸ hu)) hurv])
        have hlen_vL : (inOrder (.node v L .nil)).length ≤ cfg.N := by
          apply length_le_of_nodup_lt
          · have : (inOrder L ++ [v]).Nodup := by
              have h1 := htV_eq ▸ htV_nd
              rw [inOrder_node] at h1
              exact (List.nodup_append.mp h1).1
            simpa [inOrder_node] using this
          · intro u hu; apply htV_P.mem_lt
            rw [htV_eq, inOrder_node]; simp only [inOrder_node, inOrder_nil, List.append_nil] at hu
            exact List.mem_append_left _ hu
        have hlen_R : (inOrder R).length ≤ cfg.N :=
          length_le_of_nodup_lt hR_nd (fun u hu => htV_P.mem_lt (by
            rw [htV_eq, inOrder_node]; exact List.mem_append_right _ hu))
        have htoV' : toAuxTree n1b cfg.N (some v) = .node v L .nil :=
          toAuxTree_eq_of_represents hv_rep' hlen_vL
        have htoRV' : toAuxTree n1b cfg.N (some rv) = R :=
          toAuxTree_eq_of_represents hrv_rep' hlen_R
        have hother_eq : ∀ r' ∈ auxRoots lct, r' ≠ v →
            ∀ u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')), getLCT n1b u =
              getLCT lct.nodes u := by
          intro r' hr' hne u hu
          have hdisj := h.disjoint_auxTrees hv_rt hr' (Ne.symm hne) u
          apply hn1b_other
          · intro hEq; subst u; exact hdisj (htV_rep.mem_of_root rfl) hu
          · intro hEq; subst u
            exact hdisj (by
              change rv ∈ inOrder tV
              rw [htV_eq, inOrder_node]; exact List.mem_append_right _ hrv_inR) hu
        have hother_tree : ∀ r' ∈ auxRoots lct, r' ≠ v →
            toAuxTree n1b cfg.N (some r') = toAuxTree lct.nodes cfg.N (some r') := by
          intro r' hr' hne
          have hsp' := h.aux_root_spec r' hr'
          have hnd' := hsp'.2.1.nodup h.wf
          have hrep' : RepresentsTree n1b cfg.N (some r') (toAuxTree lct.nodes cfg.N (some r')) :=
            hsp'.1.congr hnd'
              (fun u hu => by rw [hother_eq r' hr' hne u hu]; exact ⟨rfl, rfl, rfl⟩)
              (fun u hu _ => by rw [hother_eq r' hr' hne u hu])
          exact toAuxTree_eq_of_represents hrep'
            (length_le_of_nodup_lt hnd' (fun u hu => hsp'.2.1.mem_lt hu))
        have hP_v' : IsMaximalSolidPath cfg' (inOrder (.node v L .nil)) := by
          obtain ⟨rest, hio_v⟩ := inOrder_eq_leftmost_cons v L .nil
          have hvTop_eq : leftmost v L = (getLCT lct.nodes v).minNode := hv_mn.symm
          have hio_full : inOrder L ++ [v] = leftmost v L :: rest := by
            simpa [inOrder_node] using hio_v
          have hvTop_ns : cfg.isSolid (leftmost v L) = false := by
            obtain ⟨rest2, hio2⟩ := h.minNode_eq_head hv_rt
            rw [hio2] at htV_P; rw [hvTop_eq]; exact htV_P.2.1
          have hvTop_lt : leftmost v L < cfg.N := by
            apply htV_P.mem_lt; rw [htV_eq, inOrder_node]
            exact List.mem_append_left _ (by rw [hio_full]; simp)
          rw [hio_v]
          refine ⟨hvTop_lt, ?_, ?_, ?_⟩
          · simp only [cfg', detachRightCfg]; split_ifs <;> [rfl; exact hvTop_ns]
          · intro i hi
            have hi' : i + 1 < (inOrder L ++ [v]).length := by simpa [hio_full] using hi
            obtain ⟨hb_lt, hbp, hbs⟩ := hL_step i hi'
            have hb_mem : (inOrder L ++ [v])[i + 1] ∈ inOrder L ++ [v] := List.getElem_mem hi'
            have hb_ne_rTop : (inOrder L ++ [v])[i + 1] ≠ rTop := by
              intro hEq
              rw [hEq] at hb_mem
              rcases List.mem_append.mp hb_mem with h1 | h2
              · exact hLR_disj rTop h1 hrTop_inR
              · rw [List.mem_singleton.mp h2] at hrTop_inR; exact hv_notR hrTop_inR
            have h1 : (leftmost v L :: rest)[i] = (inOrder L ++ [v])[i] := by simp [hio_full]
            have h2 : (leftmost v L :: rest)[i + 1] = (inOrder L ++ [v])[i + 1] := by
              simp [hio_full]
            rw [h1, h2]
            exact ⟨hb_lt, hbp, (hsol_diff _ hb_lt hb_ne_rTop).trans hbs⟩
          · intro c hc hcp
            have hlast_v : (leftmost v L :: rest).getLast (List.cons_ne_nil _ _) = v := by
              have h1 : (inOrder L ++ [v]).getLast (by simp) = v := by simp
              simpa [hio_full] using h1
            rw [hlast_v] at hcp
            change cfg.parent c = some v at hcp
            simp [cfg', detachRightCfg, hcp]
        have hP_R' : IsMaximalSolidPath cfg' (inOrder R) := by
          rw [hR_io']
          refine ⟨hrTop_lt, by simp [cfg', detachRightCfg, hrTop_par], ?_, ?_⟩
          · intro i hi
            obtain ⟨hb_lt, hbp, hbs⟩ := hrRest_step i hi
            have hb_ne_rTop : (rTop :: rRest)[i + 1] ≠ rTop := by
              have hnd_r := hR_io' ▸ hR_nd
              rw [List.nodup_iff_injective_getElem] at hnd_r
              intro hEq
              have : (⟨i + 1, hi⟩ : Fin (rTop :: rRest).length) = ⟨0, by simp⟩ := hnd_r hEq
              simp at this
            exact ⟨hb_lt, hbp, (hsol_diff _ hb_lt hb_ne_rTop).trans hbs⟩
          · intro c hc hcp
            have hfalse := hrRest_last c hc hcp
            simp only [cfg', detachRightCfg]; split_ifs <;> [rfl; exact hfalse]
        have hInv' : LCTInv cfg' lct' :=
          { wf := wf_detachRightCfg h.wf v
            nodes_size := hn1b_sz
            dashed_size := hdl1_sz
            dashed_spec := fun w hw => by
              by_cases hwr : w = rTop
              · subst w
                rw [show lct'.dashedLabel =
                  dl1 from rfl, getD_setOpt_self (h.dashed_size.symm ▸ hrTop_lt)]
                simp [cfg', detachRightCfg, hrTop_par, j_v, vnd, hv_lbl_eq, hrTop_lbl]
              · rw [show lct'.dashedLabel = dl1 from rfl, getD_setOpt_ne hwr, h.dashed_spec w hw,
                  hsol_diff w hw hwr]
                rfl
            aux_root_spec := fun r' hr' => by
              rw [hroots_eq, Finset.mem_insert] at hr'
              rcases hr' with rfl | hr'old
              · dsimp only [lct', cfg', detachRightCfg]
                rw [htoRV']
                refine ⟨hrv_rep', hP_R', ?_, ?_⟩
                · rw [hn1b_rv, hrv_mn_eq]; exact hrTop_par.symm
                · rw [hn1b_rv, hrv_mn_eq]; exact hv_lbl_eq.trans hrTop_lbl.symm
              · by_cases hrv' : r' = v
                · subst r'
                  dsimp only [lct', cfg', detachRightCfg]
                  rw [htoV']
                  refine ⟨hv_rep', hP_v', ?_, ?_⟩
                  · rw [hn1b_v]; exact hv_pp
                  · rw [hn1b_v]; exact hv_lbl
                · dsimp only [lct', cfg', detachRightCfg]
                  rw [hother_tree r' hr'old hrv']
                  have hsp' := h.aux_root_spec r' hr'old
                  have hr'_mem : r' ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')) :=
                    hsp'.1.mem_of_root rfl
                  have hnd' := hsp'.2.1.nodup h.wf
                  have hrep' : RepresentsTree n1b cfg.N (some r')
                      (toAuxTree lct.nodes cfg.N (some r')) :=
                    hsp'.1.congr hnd'
                      (fun u hu => by rw [hother_eq r' hr'old hrv' u hu]; exact ⟨rfl, rfl, rfl⟩)
                      (fun u hu _ => by rw [hother_eq r' hr'old hrv' u hu])
                  have hP' :
                      IsMaximalSolidPath cfg' (inOrder (toAuxTree lct.nodes cfg.N (some r'))) := by
                    have hdisj := h.disjoint_auxTrees hv_rt hr'old (Ne.symm hrv') rTop
                      (by
                        change rTop ∈ inOrder tV
                        rw [htV_eq, inOrder_node]; exact List.mem_append_right _ hrTop_inR)
                    have hP_old := hsp'.2.1
                    cases hio' : inOrder (toAuxTree lct.nodes cfg.N (some r')) with
                    | nil => rw [hio'] at hP_old; exact False.elim hP_old
                    | cons z zs =>
                      rw [hio'] at hP_old hdisj
                      obtain ⟨hz, hz_ns, hst, hla⟩ := hP_old
                      refine ⟨hz, by simp only [cfg',
                        detachRightCfg]; split_ifs <;> [rfl; exact hz_ns], ?_, ?_⟩
                      · intro i hi
                        obtain ⟨hb, hp, hs⟩ := hst i hi
                        have hne : (z :: zs)[i + 1] ≠ rTop :=
                          fun hEq => hdisj (hEq ▸ List.getElem_mem hi)
                        exact ⟨hb, hp, (hsol_diff _ hb hne).trans hs⟩
                      · intro c hc hcp
                        have hfl := hla c hc hcp
                        simp only [cfg', detachRightCfg]; split_ifs <;> [rfl; exact hfl]
                  rw [hother_eq r' hr'old hrv' r' hr'_mem]
                  exact ⟨hrep', hP', hsp'.2.2.1, hsp'.2.2.2⟩
            cover := fun u hu => by
              obtain ⟨r', hr', hu_in⟩ := h.cover u hu
              by_cases hrv' : r' = v
              · subst r'
                change u ∈ inOrder tV at hu_in
                rw [htV_eq, inOrder_node] at hu_in
                rcases List.mem_append.mp hu_in with huL | huR
                · refine ⟨v, by rw [hroots_eq]; exact Finset.mem_insert_of_mem hv_rt, ?_⟩
                  dsimp only [lct', cfg', detachRightCfg]
                  rw [htoV', inOrder_node, inOrder_nil, List.append_nil]; exact huL
                · refine ⟨rv, by rw [hroots_eq]; exact Finset.mem_insert_self _ _, ?_⟩
                  dsimp only [lct', cfg', detachRightCfg]; rw [htoRV']; exact huR
              · refine ⟨r', by rw [hroots_eq]; exact Finset.mem_insert_of_mem hr', ?_⟩
                dsimp only [lct', cfg', detachRightCfg]; rw [hother_tree r' hr' hrv']; exact hu_in }
        have hdw_ne : ∀ u, u ≠ v → dashedWeight cfg' u = dashedWeight cfg u := by
          intro u huv
          rw [dashedWeight_eq_one_add_sum, dashedWeight_eq_one_add_sum]
          congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext c
          simp only [Finset.mem_filter, Finset.mem_range, cfg', detachRightCfg]
          constructor
          · rintro ⟨hc, hp, hs⟩
            have : cfg.parent c ≠ some v := by rw [hp]; intro hEq; exact huv (Option.some.inj hEq)
            simp only [this, ↓reduceIte] at hs
            exact ⟨hc, hp, hs⟩
          · rintro ⟨hc, hp, hs⟩
            have : cfg.parent c ≠ some v := by rw [hp]; intro hEq; exact huv (Option.some.inj hEq)
            simp only [this, ↓reduceIte]
            exact ⟨hc, hp, hs⟩
        have hdw_v : dashedWeight cfg' v = dashedWeight cfg v + (subSize cfg rTop : ℝ) := by
          rw [dashedWeight_eq_one_add_sum, dashedWeight_eq_one_add_sum]
          let D := (Finset.range cfg.N).filter (fun c => cfg.parent c = some v ∧
            cfg.isSolid c = false)
          let D' := (Finset.range cfg.N).filter (fun c => cfg'.parent c = some v ∧
            cfg'.isSolid c = false)
          have hD'_eq : D' = insert rTop D := by
            ext c
            simp only [D', D, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
            constructor
            · rintro ⟨hc, hp, _⟩
              by_cases hcr : c = rTop
              · exact Or.inl hcr
              · right; refine ⟨hc, hp, ?_⟩
                cases hs : cfg.isSolid c with
                | false => rfl
                | true =>
                  exact absurd
                    (h.wf.solid_unique v hv_lt c hc rTop hrTop_lt hp hrTop_par hs hrTop_sol) hcr
            · rintro (rfl | ⟨hc, hp, hs⟩)
              · exact ⟨hrTop_lt, hrTop_par, by simp [cfg', detachRightCfg, hrTop_par]⟩
              · exact ⟨hc, hp, by simp [cfg', detachRightCfg, hp]⟩
          have hrTop_notD : rTop ∉ D := by
            intro hm
            have := (Finset.mem_filter.mp hm).2.2
            rw [hrTop_sol] at this; simp at this
          change 1 + ∑ c ∈ D', (subSize cfg' c : ℝ) =
            (1 + ∑ c ∈ D, (subSize cfg c : ℝ)) + (subSize cfg rTop : ℝ)
          rw [hD'_eq, Finset.sum_insert hrTop_notD]
          have : ∑ c ∈ D, (subSize cfg' c : ℝ) = ∑ c ∈ D, (subSize cfg c : ℝ) := rfl
          rw [this, subSize_detachRightCfg]; ring
        have hsw_R : subtreeWeight (dashedWeight cfg) R = (subSize cfg rTop : ℝ) := by
          have h1 := (hR_io' ▸ hP_R').sum_dashedWeight hInv'.wf
          have h2 :=
            (potential_congr_weight R (fun x hx => hdw_ne x (fun hEq => hv_notR (hEq ▸ hx)))).1
          rw [← h2, subtreeWeight_eq_sum_inOrder, hR_io', h1]; rfl
        have hpot_eq : splayPotential cfg' lct' = splayPotential cfg lct := by
          rw [splayPotential_eq_sum, splayPotential_eq_sum]
          rw [hroots_eq, Finset.sum_insert hrv_not_roots]
          rw [← Finset.add_sum_erase (auxRoots lct)
            (fun r => potential (dashedWeight cfg') (toAuxTree lct'.nodes cfg'.N (some r))) hv_rt]
          rw [← Finset.add_sum_erase (auxRoots lct)
            (fun r => potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r))) hv_rt]
          have hsum_other : ∑ r ∈ (auxRoots lct).erase v,
                potential (dashedWeight cfg') (toAuxTree lct'.nodes cfg'.N (some r)) =
              ∑ r ∈ (auxRoots lct).erase v,
                potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r)) := by
            refine Finset.sum_congr rfl (fun r hr => ?_)
            obtain ⟨hne, hro⟩ := Finset.mem_erase.mp hr
            dsimp only [lct', cfg', detachRightCfg]
            rw [hother_tree r hro hne]
            exact (potential_congr_weight _ (fun u hu =>
              hdw_ne u (fun hEq => h.disjoint_auxTrees hv_rt hro (Ne.symm hne) u
                (by subst u; exact htV_rep.mem_of_root rfl) hu))).2
          rw [hsum_other]
          dsimp only [lct']
          change potential (dashedWeight cfg') (toAuxTree n1b cfg.N (some rv)) +
            (potential (dashedWeight cfg') (toAuxTree n1b cfg.N (some v)) + _) =
            potential (dashedWeight cfg) tV + _
          rw [htoRV', htoV', htV_eq]
          have hL_congr :=
            potential_congr_weight L (fun u hu => hdw_ne u (fun hEq => hv_notL (hEq ▸ hu)))
          have hR_congr :=
            potential_congr_weight R (fun u hu => hdw_ne u (fun hEq => hv_notR (hEq ▸ hu)))
          have hsw_v : subtreeWeight (dashedWeight cfg') (.node v L .nil) =
              subtreeWeight (dashedWeight cfg) (.node v L R) := by
            simp only [subtreeWeight_node, subtreeWeight_nil, hL_congr.1, hdw_v, hsw_R]; ring
          simp only [potential_node, potential_nil, nodeRank, hsw_v, hL_congr.2, hR_congr.2]
          ring
        have hhl_le : heavyDashedCount cfg' ≤ heavyDashedCount cfg + 1 := by
          rw [heavyDashedCount_eq_card_filter, heavyDashedCount_eq_card_filter]
          have hsub : (Finset.range cfg'.N).filter (fun w =>
                cfg'.isSolid w = false ∧ ∃ p, cfg'.parent w = some p ∧
                  subSize cfg' p < 2 * subSize cfg' w) ⊆
              insert rTop ((Finset.range cfg.N).filter (fun w =>
                cfg.isSolid w = false ∧ ∃ p, cfg.parent w = some p ∧
                  subSize cfg p < 2 * subSize cfg w)) := by
            intro w hw
            obtain ⟨hwlt, hws, p, hwp, hlt⟩ := Finset.mem_filter.mp hw
            by_cases hwr : w = rTop
            · exact Finset.mem_insert.mpr (Or.inl hwr)
            · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hwlt, ?_, p, hwp, hlt⟩))
              rwa [hsol_diff w (Finset.mem_range.mp hwlt) hwr] at hws
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        dsimp only
        rw [hro]
        dsimp only
        rw [hrv_mn_eq]
        change LCTInv cfg' lct' ∧ j_v = cfg.leafLbl v ∧ v ∈ auxRoots lct' ∧
          (getLCT lct'.nodes v).right = none ∧
          (getLCT lct'.nodes v).minNode = (getLCT lct.nodes v).minNode ∧
          (getLCT lct'.nodes v).pathParent = (getLCT lct.nodes v).pathParent ∧
          (getLCT lct'.nodes v).leafLabel = j_v ∧
          splayPotential cfg' lct' = splayPotential cfg lct ∧
          heavyDashedCount cfg' ≤ heavyDashedCount cfg + 1 ∧
          (rv ∈ auxRoots lct' ∧ rv ≠ v ∧
            let rTop' := (getLCT lct'.nodes rv).minNode
            rTop' < cfg.N ∧ cfg.parent rTop' = some v ∧ cfg.isSolid rTop' = true ∧
            (getLCT lct'.nodes rv).pathParent = some v ∧
            (getLCT lct'.nodes rv).leafLabel = j_v ∧
            lct'.dashedLabel.getD rTop' none = some j_v)
        refine ⟨hInv', hv_lbl_eq, by rw [hroots_eq]; exact Finset.mem_insert_of_mem hv_rt,
          by rw [hn1b_v], by rw [hn1b_v], by rw [hn1b_v], by rw [hn1b_v],
          hpot_eq, hhl_le, ?_⟩
        refine ⟨by rw [hroots_eq]; exact Finset.mem_insert_self _ _, hrv_ne_v, ?_, ?_, ?_, ?_, ?_,
          ?_⟩
        · rw [hn1b_rv, hrv_mn_eq]; exact hrTop_lt
        · rw [hn1b_rv, hrv_mn_eq]; exact hrTop_par
        · rw [hn1b_rv, hrv_mn_eq]; exact hrTop_sol
        · rw [hn1b_rv]
        · rw [hn1b_rv]
        · rw [hn1b_rv, hrv_mn_eq]
          exact getD_setOpt_self (h.dashed_size.symm ▸ hrTop_lt) _


end ExposeHelpers

end Papers.arxiv_2607_00612
