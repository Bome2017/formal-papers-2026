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

public import Papers.arxiv_2607_00612.LinkCutTreeExpose

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup

/-!
# Link-Cut Tree Initialization and `O(1)` Leaf-Attachment Surgery

This module proves the base-case invariant `LCTInv_empty` for `LCTState.empty`, shared root-surgery
helpers (`RepresentsTree.mono_N`, `potential_le_of_weight_le`, `exposed_root_props`), and the full
specification of `LCTState.attachLeafExposed`: exact `LCTInv` preservation,
`ΔΦ_splay ≤ log₂(N + 1)`, and `ΔΨ_HL ≤ 0`.

## Main definitions

* `Papers.arxiv_2607_00612.emptyCfg`: single-vertex represented tree for `LCTState.empty`.
* `Papers.arxiv_2607_00612.attachLeafCfg`: represented tree after `attachLeafExposed`.

## Main results

* `Papers.arxiv_2607_00612.LCTInv_empty`: base-case invariant and zero potentials.
* `Papers.arxiv_2607_00612.LCTState.attachLeafExposed_spec`: invariant preservation,
  `ΔΦ_splay ≤ log₂(N + 1)`, and `ΔΨ_HL ≤ 0`.

## References

* Daniel Dominic Sleator and Robert Endre Tarjan, *A data structure for dynamic trees*,
  Journal of Computer and System Sciences 26(3), pp. 362–391, 1983.
* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean
open Cslib.DataStructure.SplayTree

section SurgeryHelpers

/-- Monotonicity of `RepresentsTree` in the vertex-count bound `N`. -/
theorem RepresentsTree.mono_N {nodes : Array LCTNode} {N N' : ℕ} {o : Option ℕ} {t : BinaryTree ℕ}
    (h : RepresentsTree nodes N o t) (hN : N ≤ N') :
    RepresentsTree nodes N' o t := by
  induction t generalizing o with
  | nil => cases o with | none => trivial | some _ => exact False.elim h
  | node a l r ihl ihr =>
    cases o with
    | none => exact False.elim h
    | some v =>
      rcases h with ⟨rfl, hv, hmn, hl, hr, hapl, hapr⟩
      exact ⟨rfl, lt_of_lt_of_le hv hN, hmn, ihl hl, ihr hr, hapl, hapr⟩

/-- Monotonicity of `subtreeWeight` and `potential` under pointwise `0 < w₁ ≤ w₂`. -/
theorem potential_le_of_weight_le {α : Type*} {w₁ w₂ : α → ℝ} (t : BinaryTree α)
    (hpos : ∀ x ∈ inOrder t, 0 < w₁ x) (hle : ∀ x ∈ inOrder t, w₁ x ≤ w₂ x) :
    subtreeWeight w₁ t ≤ subtreeWeight w₂ t ∧ potential w₁ t ≤ potential w₂ t := by
  induction t with
  | nil => simp [subtreeWeight, potential]
  | node a l r ihl ihr =>
    have hpos_l : ∀ x ∈ inOrder l, 0 < w₁ x := fun x hx => hpos x (by simp [hx])
    have hpos_r : ∀ x ∈ inOrder r, 0 < w₁ x := fun x hx => hpos x (by simp [hx])
    have hle_l : ∀ x ∈ inOrder l, w₁ x ≤ w₂ x := fun x hx => hle x (by simp [hx])
    have hle_r : ∀ x ∈ inOrder r, w₁ x ≤ w₂ x := fun x hx => hle x (by simp [hx])
    obtain ⟨hsw_l, hpot_l⟩ := ihl hpos_l hle_l
    obtain ⟨hsw_r, hpot_r⟩ := ihr hpos_r hle_r
    have ha_pos : 0 < w₁ a := hpos a (by simp)
    have ha_le : w₁ a ≤ w₂ a := hle a (by simp)
    have hsw : subtreeWeight w₁ (.node a l r) ≤ subtreeWeight w₂ (.node a l r) := by
      simp only [subtreeWeight_node]; linarith
    have hsw1_pos : 0 < subtreeWeight w₁ (.node a l r) := by
      simp only [subtreeWeight_node]
      have hl0 : 0 ≤ subtreeWeight w₁ l := by
        rw [subtreeWeight_eq_sum_inOrder]
        exact List.sum_nonneg (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact (hpos_l x hx).le)
      have hr0 : 0 ≤ subtreeWeight w₁ r := by
        rw [subtreeWeight_eq_sum_inOrder]
        exact List.sum_nonneg (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact (hpos_r x hx).le)
      linarith
    have hrk : nodeRank w₁ (.node a l r) ≤ nodeRank w₂ (.node a l r) := by
      unfold nodeRank
      exact Real.logb_le_logb_of_le (by norm_num) hsw1_pos hsw
    refine ⟨hsw, ?_⟩
    simp only [potential_node]; linarith

/-- Helper: `getLCT (nodes.push nd) v` when `v < nodes.size` equals `getLCT nodes v`. -/
theorem getLCT_push_lt (nodes : Array LCTNode) (nd : LCTNode) {v : ℕ} (hv : v < nodes.size) :
    getLCT (nodes.push nd) v = getLCT nodes v := by
  simp [getLCT_eq_getD, Array.getD, hv, Nat.lt_succ_of_lt hv, Array.getElem_push_lt]

/-- Helper: `getLCT (nodes.push nd) nodes.size = nd`. -/
theorem getLCT_push_self (nodes : Array LCTNode) (nd : LCTNode) :
    getLCT (nodes.push nd) nodes.size = nd := by
  simp [getLCT_eq_getD, Array.getD]

/-- Helper: `(arr.push val).getD v none` when `v < arr.size` equals `arr.getD v none`. -/
private theorem getD_push_lt (arr : Array (Option ℕ)) (val : Option ℕ) {v : ℕ} (hv : v < arr.size) :
    (arr.push val).getD v none = arr.getD v none := by
  simp [Array.getD, hv, Nat.lt_succ_of_lt hv, Array.getElem_push_lt]

/-- Helper: `(arr.push val).getD arr.size none = val`. -/
private theorem getD_push_self (arr : Array (Option ℕ)) (val : Option ℕ) :
    (arr.push val).getD arr.size none = val := by
  simp [Array.getD]

/-- An exposed auxiliary root (`pathParent = none`, `right = none`) has `minNode = 0`, in-order
traversal ending at `u`, and membership characterized by `TreeAnc cfg.parent w u`. -/
theorem exposed_root_props {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct) {u : ℕ}
    (hu_rt : u ∈ auxRoots lct) (hu_pp : (getLCT lct.nodes u).pathParent = none)
    (hu_right : (getLCT lct.nodes u).right = none) :
    let tU := toAuxTree lct.nodes cfg.N (some u)
    u < cfg.N ∧
    (getLCT lct.nodes u).minNode = 0 ∧
    (∃ lU, tU = .node u lU .nil) ∧
    (∀ w < cfg.N, w ∈ inOrder tU ↔ TreeAnc cfg.parent w u) ∧
    (∀ w < cfg.N, w ≠ 0 → TreeAnc cfg.parent w u → cfg.isSolid w = true) ∧
    (∀ c < cfg.N, cfg.parent c = some u → cfg.isSolid c = false) := by
  have hu_lt : u < cfg.N := by
    rw [← h.nodes_size]; exact Finset.mem_range.mp (Finset.mem_filter.mp hu_rt).1
  obtain ⟨htU_rep, hP_u, hpp_u, _⟩ := h.aux_root_spec u hu_rt
  set tU := toAuxTree lct.nodes cfg.N (some u)
  obtain ⟨uRest, hu_io⟩ := h.minNode_eq_head hu_rt
  have huMin_lt : (getLCT lct.nodes u).minNode < cfg.N := (hu_io ▸ hP_u).1
  have huMin_par : cfg.parent (getLCT lct.nodes u).minNode = none := by rw [← hpp_u, hu_pp]
  have huMin_zero : (getLCT lct.nodes u).minNode = 0 := by
    by_contra hne
    have hs := h.wf.parent_some _ huMin_lt hne
    rw [huMin_par] at hs; simp at hs
  have hio0 : inOrder tU = 0 :: uRest := by rw [hu_io, huMin_zero]
  have hP0 : IsMaximalSolidPath cfg (0 :: uRest) := by rw [← hio0]; exact hP_u
  have htU_eq : ∃ lU, tU = .node u lU .nil := by
    cases ht : tU with
    | nil =>
      have := htU_rep.rootKey_eq; rw [ht] at this; simp [rootKey] at this
    | node a l r =>
      rw [ht] at htU_rep
      rcases htU_rep with ⟨rfl, _, _, _, hr, _, _⟩
      rw [hu_right] at hr
      cases r with
      | nil => exact ⟨l, rfl⟩
      | node _ _ _ => exact False.elim hr
  obtain ⟨lU, hlU⟩ := htU_eq
  have hlast_u : (0 :: uRest).getLast (List.cons_ne_nil _ _) = u := by
    have h1 : (0 :: uRest) = inOrder lU ++ [u] := by
      rw [← hio0, hlU]; simp
    simp [h1]
  have hmem_iff : ∀ w < cfg.N, w ∈ inOrder tU ↔ TreeAnc cfg.parent w u := by
    intro w hw
    rw [hio0]
    constructor
    · intro hmem
      obtain ⟨iw, hiw, hwi⟩ := List.mem_iff_getElem.mp hmem
      have hlast_idx : (0 :: uRest)[(0 :: uRest).length - 1]'(by simp) = u := by
        rw [← List.getLast_eq_getElem (List.cons_ne_nil _ _)]
        exact hlast_u
      have hanc := hP0.anc_of_idx_le (a := iw) (b := (0 :: uRest).length - 1)
        hiw (by simp) (by omega)
      rwa [hwi, hlast_idx] at hanc
    · intro hwu
      have h0w : TreeAnc cfg.parent 0 w := h.wf.anc_zero hw
      exact hP0.mem_of_anc_between h.wf
        (by rw [← hio0]; exact htU_rep.mem_of_root rfl) h0w hwu
  have hsol_anc : ∀ w < cfg.N, w ≠ 0 → TreeAnc cfg.parent w u → cfg.isSolid w = true := by
    intro w hw hw0 hwu
    have hmem : w ∈ 0 :: uRest := by rw [← hio0]; exact (hmem_iff w hw).mpr hwu
    exact hP0.isSolid_of_mem_ne_head hmem hw0
  have hno_solid_child : ∀ c < cfg.N, cfg.parent c = some u → cfg.isSolid c = false := by
    intro c hc hcp
    have h1 := hP0.2.2.2 c hc
    rw [hlast_u] at h1
    exact h1 hcp
  exact ⟨hu_lt, huMin_zero, ⟨lU, hlU⟩, hmem_iff, hsol_anc, hno_solid_child⟩

end SurgeryHelpers

section EmptyLCT

/-- Represented tree configuration for the single-vertex initial state `LCTState.empty`. -/
@[expose, simps] def emptyCfg : TreeConfig where
  N := 1
  parent _ := none
  isSolid _ := false
  leafLbl _ := 0

/-- `LCTState.empty` satisfies `LCTInv emptyCfg` with zero splay and heavy-light potentials. -/
theorem LCTInv_empty :
    LCTInv emptyCfg LCTState.empty ∧
    splayPotential emptyCfg LCTState.empty = 0 ∧
    heavyDashedCount emptyCfg = 0 := by
  have hwf : emptyCfg.WF := by
    refine ⟨by decide, rfl, ?_, ?_, ⟨fun _ => 0, ?_⟩, rfl, ?_, ?_⟩
    · intro v _ p hp; simp [emptyCfg] at hp
    · intro v hv hne; simp [emptyCfg] at hv; omega
    · intro v _ p hp; simp [emptyCfg] at hp
    · intro p _ c₁ _ c₂ _ h1 _ _ _; simp [emptyCfg] at h1
    · intro v _ p hp _; simp [emptyCfg] at hp
  have hsz_e : LCTState.empty.nodes.size = 1 := rfl
  have hroots : auxRoots LCTState.empty = {0} := by
    ext r
    simp only [auxRoots_eq_filter, hsz_e, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro ⟨hr, _⟩; omega
    · rintro rfl; exact ⟨by omega, rfl⟩
  have hto0 : toAuxTree LCTState.empty.nodes 1 (some 0) = .node 0 .nil .nil := rfl
  have hInv : LCTInv emptyCfg LCTState.empty := by
    refine ⟨hwf, rfl, rfl, ?_, ?_, ?_⟩
    · intro v hv
      have hv0 : v = 0 := by simp [emptyCfg] at hv; omega
      subst v; rfl
    · intro r hr
      rw [hroots, Finset.mem_singleton] at hr; subst r
      simp only [emptyCfg, hto0]
      refine ⟨?_, ?_, rfl, rfl⟩
      · refine ⟨rfl, by omega, rfl, trivial, trivial, ?_, ?_⟩
        · intro lv hlv; simp [getLCT_empty_zero] at hlv
        · intro rv hrv; simp [getLCT_empty_zero] at hrv
      · refine ⟨by decide, rfl, ?_, ?_⟩
        · intro i hi; simp at hi
        · intro c _ hcp; simp at hcp
    · intro v hv
      have hv0 : v = 0 := by simp [emptyCfg] at hv; omega
      subst v
      refine ⟨0, by rw [hroots]; simp, by simp [emptyCfg, hto0]⟩
  have hdw0 : dashedWeight emptyCfg 0 = 1 := by
    rw [dashedWeight_eq_one_add_sum]
    have hempty : (Finset.range emptyCfg.N).filter
        (fun c => emptyCfg.parent c = some 0 ∧ emptyCfg.isSolid c = false) = ∅ := by
      ext c; simp [emptyCfg]
    rw [hempty]; simp
  have hpot : splayPotential emptyCfg LCTState.empty = 0 := by
    rw [splayPotential_eq_sum, hroots, Finset.sum_singleton]
    change potential (dashedWeight emptyCfg) (toAuxTree LCTState.empty.nodes 1 (some 0)) = 0
    rw [hto0]
    simp [potential, nodeRank, subtreeWeight, hdw0]
  have hhl : heavyDashedCount emptyCfg = 0 := by
    classical
    rw [heavyDashedCount_eq_card_filter]
    have hempty : (Finset.range emptyCfg.N).filter (fun v =>
        emptyCfg.isSolid v = false ∧
        ∃ p, emptyCfg.parent v = some p ∧ subSize emptyCfg p < 2 * subSize emptyCfg v) = ∅ := by
      ext v; simp [emptyCfg]
    rw [hempty]; simp
  exact ⟨hInv, hpot, hhl⟩

end EmptyLCT

section AttachLeafSurgery

/-- Represented tree after appending a new solid leaf `leaf = cfg.N` as a child of exposed vertex
`u` and setting `leafLbl` along `0 ⇝ u → leaf` to `leafIdx`. -/
@[expose] noncomputable def attachLeafCfg (cfg : TreeConfig) (u leafIdx : ℕ) : TreeConfig where
  N := cfg.N + 1
  parent w := if w = cfg.N then some u else cfg.parent w
  isSolid w := if w = cfg.N then true else cfg.isSolid w
  leafLbl w := by
    classical
    exact if w = cfg.N ∨ TreeAnc cfg.parent w u then leafIdx else cfg.leafLbl w

@[simp] theorem attachLeafCfg_N (cfg : TreeConfig) (u leafIdx : ℕ) :
    (attachLeafCfg cfg u leafIdx).N = cfg.N + 1 := rfl

theorem attachLeafCfg_parent (cfg : TreeConfig) (u leafIdx w : ℕ) :
    (attachLeafCfg cfg u leafIdx).parent w =
      if w = cfg.N then some u else cfg.parent w := rfl

theorem attachLeafCfg_isSolid (cfg : TreeConfig) (u leafIdx w : ℕ) :
    (attachLeafCfg cfg u leafIdx).isSolid w =
      if w = cfg.N then true else cfg.isSolid w := rfl

theorem attachLeafCfg_leafLbl (cfg : TreeConfig) (u leafIdx w : ℕ)
    [Decidable (w = cfg.N ∨ TreeAnc cfg.parent w u)] :
    (attachLeafCfg cfg u leafIdx).leafLbl w =
      if w = cfg.N ∨ TreeAnc cfg.parent w u then leafIdx else cfg.leafLbl w := by
  unfold attachLeafCfg
  dsimp only
  split_ifs <;> rfl

theorem treeAnc_attachLeafCfg_lt {cfg : TreeConfig} (hWF : cfg.WF) {u leafIdx a b : ℕ}
    (hb : b < cfg.N) :
    TreeAnc (attachLeafCfg cfg u leafIdx).parent a b ↔ TreeAnc cfg.parent a b := by
  constructor
  · intro hanc
    induction hanc with
    | refl => exact .refl _
    | @step p v hp hrest ih =>
      have hv_ne : v ≠ cfg.N := by omega
      simp only [attachLeafCfg, hv_ne, ↓reduceIte] at hp
      have hp_lt := hWF.parent_lt v hb p hp
      exact .step hp (ih hp_lt)
  · intro hanc
    induction hanc with
    | refl => exact .refl _
    | @step p v hp hrest ih =>
      have hv_ne : v ≠ cfg.N := by omega
      have hp_lt := hWF.parent_lt v hb p hp
      have hp' : (attachLeafCfg cfg u leafIdx).parent v = some p := by
        simp [attachLeafCfg, hv_ne, hp]
      exact .step hp' (ih hp_lt)

theorem treeAnc_attachLeafCfg_new {cfg : TreeConfig} (hWF : cfg.WF) {u leafIdx a : ℕ}
    (hu : u < cfg.N) :
    TreeAnc (attachLeafCfg cfg u leafIdx).parent a cfg.N ↔
      a = cfg.N ∨ TreeAnc cfg.parent a u := by
  constructor
  · intro hanc
    cases hanc with
    | refl => exact Or.inl rfl
    | @step p _ hp hrest =>
      simp only [attachLeafCfg, ↓reduceIte, Option.some.injEq] at hp
      subst p
      exact Or.inr ((treeAnc_attachLeafCfg_lt hWF hu).mp hrest)
  · rintro (rfl | hanc)
    · exact .refl _
    · have hp : (attachLeafCfg cfg u leafIdx).parent cfg.N = some u := by
        simp [attachLeafCfg]
      exact .step hp ((treeAnc_attachLeafCfg_lt hWF hu).mpr hanc)

theorem subSize_attachLeafCfg_lt {cfg : TreeConfig} (hWF : cfg.WF) {u leafIdx w : ℕ}
    [Decidable (TreeAnc cfg.parent w u)]
    (hu : u < cfg.N) (hw : w < cfg.N) :
    subSize (attachLeafCfg cfg u leafIdx) w =
      subSize cfg w + if TreeAnc cfg.parent w u then 1 else 0 := by
  classical
  rw [subSize_eq_card_filter, subSize_eq_card_filter]
  change ((Finset.range (cfg.N + 1)).filter
    (fun z => TreeAnc (attachLeafCfg cfg u leafIdx).parent w z)).card = _
  rw [Finset.range_add_one, Finset.filter_insert]
  have hlt_eq : (Finset.range cfg.N).filter
      (fun z => TreeAnc (attachLeafCfg cfg u leafIdx).parent w z) =
      (Finset.range cfg.N).filter (fun z => TreeAnc cfg.parent w z) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hz => treeAnc_attachLeafCfg_lt hWF hz
  have hmem_new : TreeAnc (attachLeafCfg cfg u leafIdx).parent w cfg.N ↔
      TreeAnc cfg.parent w u := by
    rw [treeAnc_attachLeafCfg_new hWF hu]
    have hne : w ≠ cfg.N := by omega
    simp [hne]
  have hnot_mem : cfg.N ∉ (Finset.range cfg.N).filter (fun z => TreeAnc cfg.parent w z) := by
    simp
  by_cases hwu : TreeAnc cfg.parent w u
  · have h1 : TreeAnc (attachLeafCfg cfg u leafIdx).parent w cfg.N := hmem_new.mpr hwu
    simp only [h1, hwu, ↓reduceIte, hlt_eq, Finset.card_insert_of_notMem hnot_mem]
  · have h1 : ¬ TreeAnc (attachLeafCfg cfg u leafIdx).parent w cfg.N := by rwa [hmem_new]
    simp only [h1, hwu, ↓reduceIte, hlt_eq, add_zero]

/-- Full specification of `LCTState.attachLeafExposed`: invariant preservation,
`ΔΦ_splay ≤ log₂(cfg.N + 1)`, and `ΔΨ_HL ≤ 0`. -/
theorem LCTState.attachLeafExposed_spec {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct)
    {u leafIdx : ℕ} (hu_rt : u ∈ auxRoots lct)
    (hu_pp : (getLCT lct.nodes u).pathParent = none)
    (hu_right : (getLCT lct.nodes u).right = none) :
    let cfg' := attachLeafCfg cfg u leafIdx
    let lct' := LCTState.attachLeafExposed lct u leafIdx
    LCTInv cfg' lct' ∧
    lct'.nodes.size = cfg.N + 1 ∧
    lct'.dashedLabel.size = cfg.N + 1 ∧
    (heavyDashedCount cfg' : ℝ) ≤ (heavyDashedCount cfg : ℝ) ∧
    splayPotential cfg' lct' - splayPotential cfg lct ≤ Real.logb 2 (cfg.N + 1 : ℝ) := by
  obtain ⟨hu_lt, huMin_zero, ⟨lU, hlU⟩, hmem_u, hsol_anc, hno_sol_u⟩ :=
    exposed_root_props h hu_rt hu_pp hu_right
  set cfg' := attachLeafCfg cfg u leafIdx
  set lct' := LCTState.attachLeafExposed lct u leafIdx
  have hsz_n : lct.nodes.size = cfg.N := h.nodes_size
  have hsz_d : lct.dashedLabel.size = cfg.N := h.dashed_size
  have hu_lt_n : u < lct.nodes.size := by omega
  have hwf' : cfg'.WF := by
    obtain ⟨d, hd⟩ := h.wf.exists_depth
    refine ⟨by simp [cfg', attachLeafCfg], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : (0 : ℕ) ≠ cfg.N := by have := h.wf.root_pos; omega
      simp [cfg', attachLeafCfg, h0, h.wf.parent_zero]
    · intro v hv p hp
      by_cases hvN : v = cfg.N
      · simp only [cfg', attachLeafCfg, hvN, ↓reduceIte, Option.some.injEq] at hp
        subst p; simp [cfg', attachLeafCfg]; omega
      · simp only [cfg', attachLeafCfg, hvN, ↓reduceIte] at hp
        have hp_lt := h.wf.parent_lt v (by simp [cfg', attachLeafCfg] at hv; omega) p hp
        simp [cfg', attachLeafCfg]; omega
    · intro v hv hv0
      by_cases hvN : v = cfg.N
      · simp [cfg', attachLeafCfg, hvN]
      · simp [cfg', attachLeafCfg, hvN]
        exact h.wf.parent_some v (by simp [cfg', attachLeafCfg] at hv; omega) hv0
    · refine ⟨fun w => if w = cfg.N then d u + 1 else d w, fun v hv p hp => ?_⟩
      by_cases hvN : v = cfg.N
      · simp only [cfg', attachLeafCfg, hvN, ↓reduceIte, Option.some.injEq] at hp
        subst p; have hu_ne : u ≠ cfg.N := by omega
        simp [hvN, hu_ne]
      · simp only [cfg', attachLeafCfg, hvN, ↓reduceIte] at hp
        have hv_lt : v < cfg.N := by simp [cfg', attachLeafCfg] at hv; omega
        have hp_lt := h.wf.parent_lt v hv_lt p hp
        have hp_ne : p ≠ cfg.N := by omega
        simp only [hvN, hp_ne, ↓reduceIte]
        exact hd v hv_lt p hp
    · have h0 : (0 : ℕ) ≠ cfg.N := by have := h.wf.root_pos; omega
      simp [cfg', attachLeafCfg, h0, h.wf.solid_root]
    · intro p hp c₁ hc₁ c₂ hc₂ hp1 hp2 hs1 hs2
      by_cases h1 : c₁ = cfg.N <;> by_cases h2 : c₂ = cfg.N
      · exact h1.trans h2.symm
      · exfalso
        simp only [cfg', attachLeafCfg, h1, h2, ↓reduceIte, Option.some.injEq] at hp1 hp2 hs2
        subst p
        have hc2_lt : c₂ < cfg.N := by simp [cfg', attachLeafCfg] at hc₂; omega
        have := hno_sol_u c₂ hc2_lt hp2; rw [hs2] at this; simp at this
      · exfalso
        simp only [cfg', attachLeafCfg, h1, h2, ↓reduceIte, Option.some.injEq] at hp1 hp2 hs1
        subst p
        have hc1_lt : c₁ < cfg.N := by simp [cfg', attachLeafCfg] at hc₁; omega
        have := hno_sol_u c₁ hc1_lt hp1; rw [hs1] at this; simp at this
      · simp only [cfg', attachLeafCfg, h1, h2, ↓reduceIte] at hp1 hp2 hs1 hs2
        have hc1_lt : c₁ < cfg.N := by simp [cfg', attachLeafCfg] at hc₁; omega
        have hc2_lt : c₂ < cfg.N := by simp [cfg', attachLeafCfg] at hc₂; omega
        have hp_lt := h.wf.parent_lt c₁ hc1_lt p hp1
        exact h.wf.solid_unique p hp_lt c₁ hc1_lt c₂ hc2_lt hp1 hp2 hs1 hs2
    · intro v hv p hp hs
      by_cases hvN : v = cfg.N
      · simp only [cfg', attachLeafCfg, hvN, ↓reduceIte, Option.some.injEq] at hp
        subst p; simp [cfg', attachLeafCfg, hvN, TreeAnc.refl]
      · simp only [cfg', attachLeafCfg, hvN, ↓reduceIte] at hp hs
        have hv_lt : v < cfg.N := by simp [cfg', attachLeafCfg] at hv; omega
        have hp_lt := h.wf.parent_lt v hv_lt p hp
        have hp_ne : p ≠ cfg.N := by omega
        simp only [cfg', attachLeafCfg, hvN, hp_ne, false_or]
        by_cases hvu : TreeAnc cfg.parent v u
        · have hpu : TreeAnc cfg.parent p u := (TreeAnc.step hp (TreeAnc.refl p)).trans hvu
          simp [hvu, hpu]
        · have hnpu : ¬ TreeAnc cfg.parent p u := by
            intro hpu
            by_cases hpu_eq : p = u
            · subst p; have := hno_sol_u v hv_lt hp; rw [hs] at this; simp at this
            · have hp_mem := (hmem_u p hp_lt).mpr hpu
              obtain ⟨_, hP_u, _, _⟩ := h.aux_root_spec u hu_rt
              obtain ⟨uRest, hu_io⟩ := h.minNode_eq_head hu_rt
              have hio0 : inOrder (toAuxTree lct.nodes cfg.N (some u)) = 0 :: uRest := by
                rw [hu_io, huMin_zero]
              have hP0 : IsMaximalSolidPath cfg (0 :: uRest) := hio0 ▸ hP_u
              rw [hio0] at hp_mem
              obtain ⟨ip, hip, hpi⟩ := List.mem_iff_getElem.mp hp_mem
              have hlen_gt : ip + 1 < (0 :: uRest).length := by
                have hlast_u : (0 :: uRest)[(0 :: uRest).length - 1]'(by simp) = u := by
                  rw [← List.getLast_eq_getElem (List.cons_ne_nil _ _)]
                  have h1 : (0 :: uRest) = inOrder lU ++ [u] := by rw [← hio0, hlU]; simp
                  simp [h1]
                by_contra hge
                have heq_idx : ip = (0 :: uRest).length - 1 := by omega
                subst heq_idx; exact hpu_eq (hpi.symm.trans hlast_u)
              have hnext := hP0.2.2.1 ip hlen_gt
              dsimp only at hnext
              rw [hpi] at hnext
              have hv_eq := h.wf.solid_unique p hp_lt v hv_lt _ hnext.1 hp hnext.2.1 hs hnext.2.2
              have hv_mem : v ∈ inOrder (toAuxTree lct.nodes cfg.N (some u)) := by
                rw [hio0, hv_eq]; exact List.getElem_mem hlen_gt
              exact hvu ((hmem_u v hv_lt).mp hv_mem)
          simp [hvN, hp_ne, hvu, hnpu, h.wf.leafLbl_solid v hv_lt p hp hs]
  -- Node access lemmas for `lct'`:
  have hsz_n' : lct'.nodes.size = cfg.N + 1 := by
    simp [lct', LCTState.attachLeafExposed_nodes, size_setLCT, hsz_n]
  have hsz_d' : lct'.dashedLabel.size = cfg.N + 1 := by
    simp [lct', LCTState.attachLeafExposed_dashedLabel, hsz_d]
  have hget_u : getLCT lct'.nodes u =
      { getLCT lct.nodes u with right := some cfg.N, leafLabel := leafIdx } := by
    rw [show lct'.nodes = _ from LCTState.attachLeafExposed_nodes lct u leafIdx]
    dsimp only
    rw [hsz_n, getLCT_setLCT_self (by simp [hsz_n]; omega), getLCT_push_lt _ _ hu_lt_n]
  have hget_leaf : getLCT lct'.nodes cfg.N =
      { left := none, right := none, auxParent := some u, pathParent := none,
        leafLabel := leafIdx, minNode := cfg.N } := by
    rw [show lct'.nodes = _ from LCTState.attachLeafExposed_nodes lct u leafIdx]
    dsimp only
    rw [hsz_n, getLCT_setLCT_ne (by omega : cfg.N ≠ u), ← hsz_n, getLCT_push_self]
  have hget_other : ∀ w < cfg.N, w ≠ u → getLCT lct'.nodes w = getLCT lct.nodes w := by
    intro w hw hwne
    rw [show lct'.nodes = _ from LCTState.attachLeafExposed_nodes lct u leafIdx]
    dsimp only
    rw [getLCT_setLCT_ne hwne, getLCT_push_lt _ _ (by omega)]
  have hroots_eq : auxRoots lct' = auxRoots lct := by
    ext r
    simp only [auxRoots_eq_filter, hsz_n', hsz_n, Finset.mem_filter, Finset.mem_range]
    by_cases hrN : r = cfg.N
    · subst r; simp [hget_leaf]
    · constructor
      · rintro ⟨hr, hap⟩
        have hr_lt : r < cfg.N := by omega
        refine ⟨hr_lt, ?_⟩
        by_cases hru : r = u
        · subst r; rwa [hget_u] at hap
        · rwa [hget_other r hr_lt hru] at hap
      · rintro ⟨hr, hap⟩
        refine ⟨by omega, ?_⟩
        by_cases hru : r = u
        · subst r; rwa [hget_u]
        · rwa [hget_other r hr hru]
  -- `RepresentsTree` and `toAuxTree` for every auxiliary root:
  have hother_tree : ∀ r ∈ auxRoots lct, r ≠ u →
      toAuxTree lct'.nodes cfg'.N (some r) = toAuxTree lct.nodes cfg.N (some r) ∧
      RepresentsTree lct'.nodes cfg'.N (some r) (toAuxTree lct.nodes cfg.N (some r)) := by
    intro r hr hru
    obtain ⟨hrep, hP_r, _, _⟩ := h.aux_root_spec r hr
    set tR := toAuxTree lct.nodes cfg.N (some r)
    have hnd := hP_r.nodup h.wf
    have hrep' : RepresentsTree lct'.nodes cfg'.N (some r) tR := by
      refine (hrep.mono_N (by simp [cfg', attachLeafCfg])).congr hnd ?_ ?_
      · intro w hw
        have hw_lt : w < cfg.N := hrep.mem_lt hw
        have hw_ne_u : w ≠ u := fun hEq =>
          h.disjoint_auxTrees hr hu_rt hru w hw (hEq ▸ (h.aux_root_spec u hu_rt).1.mem_of_root rfl)
        rw [hget_other w hw_lt hw_ne_u]; exact ⟨rfl, rfl, rfl⟩
      · intro w hw _
        have hw_lt : w < cfg.N := hrep.mem_lt hw
        have hw_ne_u : w ≠ u := fun hEq =>
          h.disjoint_auxTrees hr hu_rt hru w hw (hEq ▸ (h.aux_root_spec u hu_rt).1.mem_of_root rfl)
        rw [hget_other w hw_lt hw_ne_u]
    have hlen : (inOrder tR).length ≤ cfg'.N :=
      (length_le_of_nodup_lt hnd (fun w hw => hrep.mem_lt hw)).trans (by simp [cfg', attachLeafCfg])
    exact ⟨toAuxTree_eq_of_represents hrep' hlen, hrep'⟩
  -- For `r = u`, new tree is `tU' := .node u lU (.node cfg.N .nil .nil)`:
  set tU' : BinaryTree ℕ := .node u lU (.node cfg.N .nil .nil)
  obtain ⟨htU_rep, hP_u, hpp_u, _⟩ := h.aux_root_spec u hu_rt
  have hnd_u := hP_u.nodup h.wf
  have htU_rep' : RepresentsTree lct'.nodes cfg'.N (some u) tU' := by
    have htU_rep0 : RepresentsTree lct.nodes cfg.N (some u) (.node u lU .nil) := hlU ▸ htU_rep
    rcases htU_rep0 with ⟨_, _, hmn_u, hl_rep, _, hapl, _⟩
    have hnd_node : (inOrder (.node u lU .nil)).Nodup := hlU ▸ hnd_u
    obtain ⟨hl_nd, _, hu_nl, _, _⟩ := nodup_inOrder_node hnd_node
    have hl_rep' : RepresentsTree lct'.nodes cfg'.N (getLCT lct.nodes u).left lU := by
      refine (hl_rep.mono_N (by simp [cfg', attachLeafCfg])).congr hl_nd ?_ ?_
      · intro w hw
        have hw_lt : w < cfg.N := hl_rep.mem_lt hw
        have hw_ne : w ≠ u := fun hEq => hu_nl (hEq ▸ hw)
        rw [hget_other w hw_lt hw_ne]; exact ⟨rfl, rfl, rfl⟩
      · intro w hw _
        have hw_lt : w < cfg.N := hl_rep.mem_lt hw
        have hw_ne : w ≠ u := fun hEq => hu_nl (hEq ▸ hw)
        rw [hget_other w hw_lt hw_ne]
    have hleaf_rep : RepresentsTree lct'.nodes cfg'.N (some cfg.N) (.node cfg.N .nil .nil) := by
      refine ⟨rfl, by simp [cfg', attachLeafCfg], ?_, ?_, ?_, ?_, ?_⟩
      · simp [hget_leaf]
      · simp [hget_leaf]
      · simp [hget_leaf]
      · intro lv hlv; simp [hget_leaf] at hlv
      · intro rv hrv; simp [hget_leaf] at hrv
    refine ⟨rfl, by simp [cfg', attachLeafCfg]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hget_u]; exact hmn_u
    · simp only [hget_u]; exact hl_rep'
    · simp only [hget_u]; exact hleaf_rep
    · intro lv hlv
      simp only [hget_u] at hlv
      have hlv_mem : lv ∈ inOrder lU := hl_rep.mem_of_root hlv
      have hlv_lt : lv < cfg.N := hl_rep.mem_lt hlv_mem
      have hlv_ne : lv ≠ u := fun hEq => hu_nl (hEq ▸ hlv_mem)
      rw [hget_other lv hlv_lt hlv_ne]; exact hapl lv hlv
    · intro rv hrv
      simp only [hget_u, Option.some.injEq] at hrv; subst rv
      simp [hget_leaf]
  have htoU' : toAuxTree lct'.nodes cfg'.N (some u) = tU' := by
    have hlen_u : (inOrder (toAuxTree lct.nodes cfg.N (some u))).length ≤ cfg.N :=
      length_le_of_nodup_lt hnd_u (fun w hw => htU_rep.mem_lt hw)
    have hlen' : (inOrder tU').length ≤ cfg'.N := by
      rw [hlU] at hlen_u
      simp only [tU', inOrder_node, inOrder_nil, List.length_append, List.length_singleton,
        List.length_nil, add_zero] at hlen_u ⊢
      simp [cfg', attachLeafCfg]; omega
    exact toAuxTree_eq_of_represents htU_rep' hlen'
  -- Full `LCTInv cfg' lct'`:
  have hInv' : LCTInv cfg' lct' := by
    refine ⟨hwf', hsz_n', hsz_d', ?_, ?_, ?_⟩
    · intro v hv
      by_cases hvN : v = cfg.N
      · subst v
        rw [show lct'.dashedLabel = _ from LCTState.attachLeafExposed_dashedLabel lct u leafIdx]
        rw [show (lct.dashedLabel.push none).getD cfg.N none = none by
          rw [← hsz_d, getD_push_self]]
        simp [cfg', attachLeafCfg]
      · have hv_lt : v < cfg.N := by simp [cfg', attachLeafCfg] at hv; omega
        rw [show lct'.dashedLabel = _ from LCTState.attachLeafExposed_dashedLabel lct u leafIdx]
        rw [getD_push_lt _ _ (by omega), h.dashed_spec v hv_lt]
        simp only [cfg', attachLeafCfg, hvN, ↓reduceIte, false_or]
        by_cases hcond : cfg.isSolid v ∨ cfg.parent v = none
        · simp [hcond]
        · push Not at hcond
          have hv0 : v ≠ 0 := fun hEq => hcond.2 (hEq ▸ h.wf.parent_zero)
          have hnot_anc : ¬ TreeAnc cfg.parent v u := fun hanc => by
            have := hsol_anc v hv_lt hv0 hanc; rw [this] at hcond; exact hcond.1 rfl
          simp [hvN, hcond.1, hcond.2, hnot_anc]
    · intro r hr
      rw [hroots_eq] at hr
      by_cases hru : r = u
      · subst r
        rw [htoU']
        obtain ⟨uRest, hu_io⟩ := h.minNode_eq_head hu_rt
        have hio_tU' : inOrder tU' = (0 :: uRest) ++ [cfg.N] := by
          have h1 : inOrder (toAuxTree lct.nodes cfg.N (some u)) = 0 :: uRest := by
            rw [hu_io, huMin_zero]
          rw [hlU] at h1
          simp only [tU', inOrder_node, inOrder_nil, List.append_nil, List.nil_append] at h1 ⊢
          rw [h1]
        have hP0 : IsMaximalSolidPath cfg (0 :: uRest) := by
          rw [← huMin_zero, ← hu_io]; exact hP_u
        have hlast_u0 : (0 :: uRest).getLast (List.cons_ne_nil _ _) = u := by
          have h1 : (0 :: uRest) = inOrder (toAuxTree lct.nodes cfg.N (some u)) := by
            rw [hu_io, huMin_zero]
          simp [h1, hlU]
        have hP_u' : IsMaximalSolidPath cfg' (inOrder tU') := by
          rw [hio_tU']
          apply isMaximalSolidPath_append (a := 0) (as := uRest) (b := cfg.N) (bs := [])
          · simp [cfg', attachLeafCfg]
          · have h0 : (0 : ℕ) ≠ cfg.N := by have := h.wf.root_pos; omega
            simp [cfg', attachLeafCfg, h0, h.wf.solid_root]
          · intro i hi
            dsimp only
            have hs := hP0.2.2.1 i hi
            have hlt : (0 :: uRest)[i + 1] < cfg.N := hs.1
            have hne : (0 :: uRest)[i + 1] ≠ cfg.N := by omega
            refine ⟨by simp only [cfg', attachLeafCfg]; omega, ?_, ?_⟩
            · simp only [cfg', attachLeafCfg, hne, ↓reduceIte]; exact hs.2.1
            · simp only [cfg', attachLeafCfg, hne, ↓reduceIte]; exact hs.2.2
          · simp [cfg', attachLeafCfg]
          · rw [hlast_u0]; simp [cfg', attachLeafCfg]
          · simp [cfg', attachLeafCfg]
          · intro i hi; simp at hi
          · intro c hc hcp
            simp only [List.getLast_singleton] at hcp
            by_cases hcN : c = cfg.N
            · simp only [cfg', attachLeafCfg, hcN, ↓reduceIte, Option.some.injEq] at hcp
              omega
            · simp only [cfg', attachLeafCfg, hcN, ↓reduceIte] at hcp
              have hc_lt : c < cfg.N := by simp [cfg', attachLeafCfg] at hc; omega
              have := h.wf.parent_lt c hc_lt cfg.N hcp; omega
        refine ⟨htU_rep', hP_u', ?_, ?_⟩
        · have h0 : (0 : ℕ) ≠ cfg.N := by have := h.wf.root_pos; omega
          simp [hget_u, huMin_zero, hu_pp, cfg', attachLeafCfg, h0, h.wf.parent_zero]
        · simp [hget_u, huMin_zero, cfg', attachLeafCfg, h.wf.anc_zero hu_lt]
      · obtain ⟨htoR, hrepR⟩ := hother_tree r hr hru
        rw [htoR]
        obtain ⟨htR_rep, hP_r, hpp_r, hlbl_r⟩ := h.aux_root_spec r hr
        have hR_ne_u : ∀ w ∈ inOrder (toAuxTree lct.nodes cfg.N (some r)), w ≠ u := fun w hw hEq =>
          h.disjoint_auxTrees hr hu_rt hru w hw (hEq ▸ htU_rep.mem_of_root rfl)
        have hR_notAnc : ∀ w ∈ inOrder (toAuxTree lct.nodes cfg.N (some r)),
            ¬ TreeAnc cfg.parent w u := fun w hw hanc =>
          h.disjoint_auxTrees hr hu_rt hru w hw ((hmem_u w (htR_rep.mem_lt hw)).mpr hanc)
        obtain ⟨rRest, hr_io⟩ := h.minNode_eq_head hr
        have hP_r' : IsMaximalSolidPath cfg' (inOrder (toAuxTree lct.nodes cfg.N (some r))) := by
          rw [hr_io] at hP_r ⊢
          set rTop := (getLCT lct.nodes r).minNode
          have hrTop_lt : rTop < cfg.N := hP_r.1
          have hrTop_ne : rTop ≠ cfg.N := by omega
          refine ⟨by simp [cfg', attachLeafCfg]; omega, ?_, ?_, ?_⟩
          · simp [cfg', attachLeafCfg, hrTop_ne, hP_r.2.1]
          · intro i hi
            dsimp only
            have hs := hP_r.2.2.1 i hi
            have hlt : (rTop :: rRest)[i + 1] < cfg.N := hs.1
            have hne : (rTop :: rRest)[i + 1] ≠ cfg.N := by omega
            refine ⟨by simp only [cfg', attachLeafCfg]; omega, ?_, ?_⟩
            · simp only [cfg', attachLeafCfg, hne, ↓reduceIte]; exact hs.2.1
            · simp only [cfg', attachLeafCfg, hne, ↓reduceIte]; exact hs.2.2
          · intro c hc hcp
            have hlast_mem : (rTop :: rRest).getLast (List.cons_ne_nil _ _) ∈
                inOrder (toAuxTree lct.nodes cfg.N (some r)) := by
              rw [hr_io]; exact List.getLast_mem _
            have hlast_ne_u := hR_ne_u _ hlast_mem
            by_cases hcN : c = cfg.N
            · simp only [cfg', attachLeafCfg, hcN, ↓reduceIte, Option.some.injEq] at hcp
              exact absurd hcp.symm hlast_ne_u
            · simp only [cfg', attachLeafCfg, hcN, ↓reduceIte] at hcp ⊢
              exact hP_r.2.2.2 c (by simp [cfg', attachLeafCfg] at hc; omega) hcp
        have hr_lt : r < cfg.N := by
          rw [← h.nodes_size]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hrTop_mem : (getLCT lct.nodes r).minNode ∈
            inOrder (toAuxTree lct.nodes cfg.N (some r)) := by rw [hr_io]; simp
        have hrTop_lt : (getLCT lct.nodes r).minNode < cfg.N := htR_rep.mem_lt hrTop_mem
        have hrTop_ne : (getLCT lct.nodes r).minNode ≠ cfg.N := by omega
        have hrTop_nanc := hR_notAnc _ hrTop_mem
        refine ⟨hrepR, hP_r', ?_, ?_⟩
        · rw [hget_other r hr_lt hru]
          simp [cfg', attachLeafCfg, hrTop_ne, hpp_r]
        · rw [hget_other r hr_lt hru]
          simp [cfg', attachLeafCfg, hrTop_ne, hrTop_nanc, hlbl_r]
    · intro v hv
      by_cases hvN : v = cfg.N
      · subst v
        exact ⟨u, by rw [hroots_eq]; exact hu_rt, by rw [htoU']; simp [tU']⟩
      · have hv_lt : v < cfg.N := by simp [cfg', attachLeafCfg] at hv; omega
        obtain ⟨r, hr, hv_mem⟩ := h.cover v hv_lt
        refine ⟨r, by rw [hroots_eq]; exact hr, ?_⟩
        by_cases hru : r = u
        · subst r; rw [htoU']; rw [hlU] at hv_mem
          simp only [tU', inOrder_node, inOrder_nil, List.append_nil, List.mem_append,
            List.mem_singleton] at hv_mem ⊢
          exact Or.inl hv_mem
        · rw [(hother_tree r hr hru).1]; exact hv_mem
  -- `dashedWeight cfg' w = dashedWeight cfg w` for all `w < cfg.N`:
  have hdw_eq : ∀ w < cfg.N, dashedWeight cfg' w = dashedWeight cfg w := by
    intro w hw
    classical
    rw [dashedWeight_eq_one_add_sum, dashedWeight_eq_one_add_sum]
    congr 1
    have hfilt : (Finset.range cfg'.N).filter
        (fun c => cfg'.parent c = some w ∧ cfg'.isSolid c = false) =
        (Finset.range cfg.N).filter
          (fun c => cfg.parent c = some w ∧ cfg.isSolid c = false) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hc, hcp, hcs⟩
        have hcN : c ≠ cfg.N := fun hEq => by simp [cfg', attachLeafCfg, hEq] at hcs
        simp only [cfg', attachLeafCfg, hcN, ↓reduceIte] at hc hcp hcs
        exact ⟨by omega, hcp, hcs⟩
      · rintro ⟨hc, hcp, hcs⟩
        have hcN : c ≠ cfg.N := by omega
        refine ⟨by simp [cfg', attachLeafCfg]; omega, ?_, ?_⟩
        · simp [cfg', attachLeafCfg, hcN, hcp]
        · simp [cfg', attachLeafCfg, hcN, hcs]
    rw [hfilt]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨hc_lt, hcp, hcs⟩ := Finset.mem_filter.mp hc
    rw [Finset.mem_range] at hc_lt
    have hc0 : c ≠ 0 := fun hEq => by rw [hEq, h.wf.parent_zero] at hcp; simp at hcp
    have hnot_anc : ¬ TreeAnc cfg.parent c u := fun hanc => by
      have := hsol_anc c hc_lt hc0 hanc; rw [this] at hcs; simp at hcs
    rw [subSize_attachLeafCfg_lt h.wf hu_lt hc_lt]
    simp [hnot_anc]
  have hdw_leaf : dashedWeight cfg' cfg.N = 1 := by
    rw [dashedWeight_eq_one_add_sum]
    have hempty : (Finset.range cfg'.N).filter
        (fun c => cfg'.parent c = some cfg.N ∧ cfg'.isSolid c = false) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hc hcp hcs
      have hcN : c ≠ cfg.N := fun hEq => by simp [cfg', attachLeafCfg, hEq] at hcs
      simp only [cfg', attachLeafCfg, hcN, ↓reduceIte] at hc hcp
      have := h.wf.parent_lt c (by omega) cfg.N hcp; omega
    rw [hempty]; simp
  -- Heavy-dashed count: `heavyDashedCount cfg' ≤ heavyDashedCount cfg`:
  have hhl_le : (heavyDashedCount cfg' : ℝ) ≤ (heavyDashedCount cfg : ℝ) := by
    classical
    norm_cast
    rw [heavyDashedCount_eq_card_filter, heavyDashedCount_eq_card_filter]
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
    obtain ⟨hv_lt', hvs, p, hvp, hheavy⟩ := hv
    have hvN : v ≠ cfg.N := fun hEq => by simp [cfg', attachLeafCfg, hEq] at hvs
    have hv_lt : v < cfg.N := by simp [cfg', attachLeafCfg] at hv_lt'; omega
    simp only [cfg', attachLeafCfg, hvN, ↓reduceIte] at hvp hvs
    have hp_lt := h.wf.parent_lt v hv_lt p hvp
    have hv0 : v ≠ 0 := fun hEq => by rw [hEq, h.wf.parent_zero] at hvp; simp at hvp
    have hnot_anc : ¬ TreeAnc cfg.parent v u := fun hanc => by
      have := hsol_anc v hv_lt hv0 hanc; rw [this] at hvs; simp at hvs
    rw [subSize_attachLeafCfg_lt h.wf hu_lt hv_lt,
      subSize_attachLeafCfg_lt h.wf hu_lt hp_lt] at hheavy
    simp only [hnot_anc, ↓reduceIte, add_zero] at hheavy
    refine ⟨hv_lt, hvs, p, hvp, ?_⟩
    split_ifs at hheavy <;> omega
  -- Splay potential bound: `splayPotential cfg' lct' - splayPotential cfg lct ≤ log₂(cfg.N + 1)`:
  have hpot_le : splayPotential cfg' lct' - splayPotential cfg lct ≤
      Real.logb 2 (cfg.N + 1 : ℝ) := by
    rw [splayPotential_eq_sum, splayPotential_eq_sum]
    rw [hroots_eq, ← Finset.add_sum_erase _ _ hu_rt, ← Finset.add_sum_erase _ _ hu_rt]
    have hrest_eq :
        ∑ r ∈ (auxRoots lct).erase u,
          potential (dashedWeight cfg') (toAuxTree lct'.nodes cfg'.N (some r)) =
        ∑ r ∈ (auxRoots lct).erase u,
          potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hru : r ≠ u := (Finset.mem_erase.mp hr).1
      have hr_mem : r ∈ auxRoots lct := (Finset.mem_erase.mp hr).2
      rw [(hother_tree r hr_mem hru).1]
      exact (potential_congr_weight _ (fun w hw =>
        hdw_eq w ((h.aux_root_spec r hr_mem).1.mem_lt hw))).2
    rw [hrest_eq, htoU', hlU]
    have hpot_lU : potential (dashedWeight cfg') lU = potential (dashedWeight cfg) lU := by
      have htU_rep0 : RepresentsTree lct.nodes cfg.N (some u) (.node u lU .nil) := hlU ▸ htU_rep
      exact (potential_congr_weight lU (fun w hw =>
        hdw_eq w (htU_rep0.2.2.2.1.mem_lt hw))).2
    have hpot_leaf : potential (dashedWeight cfg') (.node cfg.N .nil .nil) = 0 := by
      simp [potential, nodeRank, subtreeWeight, hdw_leaf]
    have hsw_u' : subtreeWeight (dashedWeight cfg') tU' = (cfg.N + 1 : ℝ) := by
      have h1 := hInv'.subtreeWeight_auxRoot (r := u) (by rw [hroots_eq]; exact hu_rt)
      rw [htoU', hget_u, huMin_zero, subSize_zero hwf'] at h1
      simpa [cfg', attachLeafCfg] using h1
    have hrk_u' : nodeRank (dashedWeight cfg') tU' = Real.logb 2 (cfg.N + 1 : ℝ) := by
      unfold nodeRank; rw [hsw_u']
    have hrk_u_nn : 0 ≤ nodeRank (dashedWeight cfg) (.node u lU .nil) := by
      unfold nodeRank
      have h1 := h.subtreeWeight_auxRoot hu_rt
      rw [hlU, huMin_zero, subSize_zero h.wf] at h1
      rw [h1]
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h.wf.root_pos)
    have hpot_u' : potential (dashedWeight cfg') tU' =
        Real.logb 2 (cfg.N + 1 : ℝ) + potential (dashedWeight cfg) lU := by
      change nodeRank (dashedWeight cfg') tU' + potential (dashedWeight cfg') lU +
          potential (dashedWeight cfg') (.node cfg.N .nil .nil) = _
      rw [hrk_u', hpot_lU, hpot_leaf]; ring
    have hpot_u : potential (dashedWeight cfg) (.node u lU .nil) =
        nodeRank (dashedWeight cfg) (.node u lU .nil) + potential (dashedWeight cfg) lU := by
      simp [potential]
    rw [hpot_u', hpot_u]
    linarith
  exact ⟨hInv', hsz_n', hsz_d', hhl_le, hpot_le⟩

end AttachLeafSurgery

end Papers.arxiv_2607_00612
