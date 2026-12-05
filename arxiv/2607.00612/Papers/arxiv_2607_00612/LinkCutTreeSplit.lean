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

public import Papers.arxiv_2607_00612.LinkCutTreeAttach

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup

/-!
# Link-Cut Tree `O(1)` Edge-Split Surgery

This module proves the exact invariant preservation, splay-potential bound
(`ΔΦ_splay ≤ log₂(N + 2)`), and heavy-light bound (`ΔΨ_HL ≤ 1`) for `LCTState.splitEdgeExposed`,
which splits a dashed edge `(x, y)` descending from an exposed auxiliary root `x` by inserting a
new internal vertex `u = N + 1` and solid leaf `leaf = N` on the root solid path and re-parenting
`y`'s dashed subtree to `u`.

## Main definitions

* `Papers.arxiv_2607_00612.splitEdgeCfg`: represented tree after `splitEdgeExposed`.

## Main results

* `Papers.arxiv_2607_00612.LCTState.splitEdgeExposed_spec`: invariant preservation,
  `ΔΦ_splay ≤ log₂(N + 2)`, and `ΔΨ_HL ≤ 1`.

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

section SplitEdgeSurgery

/-- Represented tree after splitting a dashed edge `(x, y)` descending from exposed vertex `x`
by inserting `u = cfg.N + 1` on `(x, y)` (with `(x, u)` solid, `(u, y)` dashed) and attaching
solid leaf `leaf = cfg.N` as a child of `u`, with `leafLbl` along `0 ⇝ x → u → leaf` set to
`leafIdx`. -/
@[expose] noncomputable def splitEdgeCfg (cfg : TreeConfig) (x y leafIdx : ℕ) : TreeConfig where
  N := cfg.N + 2
  parent w :=
    if w = cfg.N then some (cfg.N + 1)
    else if w = cfg.N + 1 then some x
    else if w = y then some (cfg.N + 1)
    else cfg.parent w
  isSolid w :=
    if w = cfg.N ∨ w = cfg.N + 1 then true
    else if w = y then false
    else cfg.isSolid w
  leafLbl w := by
    classical
    exact
      if w = cfg.N ∨ w = cfg.N + 1 ∨ TreeAnc cfg.parent w x then leafIdx
      else cfg.leafLbl w

@[simp] theorem splitEdgeCfg_N (cfg : TreeConfig) (x y leafIdx : ℕ) :
    (splitEdgeCfg cfg x y leafIdx).N = cfg.N + 2 := rfl

theorem splitEdgeCfg_parent (cfg : TreeConfig) (x y leafIdx w : ℕ) :
    (splitEdgeCfg cfg x y leafIdx).parent w =
      if w = cfg.N then some (cfg.N + 1)
      else if w = cfg.N + 1 then some x
      else if w = y then some (cfg.N + 1)
      else cfg.parent w := rfl

theorem splitEdgeCfg_isSolid (cfg : TreeConfig) (x y leafIdx w : ℕ) :
    (splitEdgeCfg cfg x y leafIdx).isSolid w =
      if w = cfg.N ∨ w = cfg.N + 1 then true
      else if w = y then false
      else cfg.isSolid w := rfl

theorem splitEdgeCfg_leafLbl (cfg : TreeConfig) (x y leafIdx w : ℕ)
    [Decidable (w = cfg.N ∨ w = cfg.N + 1 ∨ TreeAnc cfg.parent w x)] :
    (splitEdgeCfg cfg x y leafIdx).leafLbl w =
      if w = cfg.N ∨ w = cfg.N + 1 ∨ TreeAnc cfg.parent w x then leafIdx
      else cfg.leafLbl w := by
  unfold splitEdgeCfg
  dsimp only
  split_ifs <;> rfl

/-- Helper: `(arr.push val).getD v none` when `v < arr.size` equals `arr.getD v none`. -/
private theorem getD_push_lt (arr : Array (Option ℕ)) (val : Option ℕ) {v : ℕ} (hv : v < arr.size) :
    (arr.push val).getD v none = arr.getD v none := by
  simp [Array.getD, hv, Nat.lt_succ_of_lt hv, Array.getElem_push_lt]

/-- Helper: `(arr.push val).getD arr.size none = val`. -/
private theorem getD_push_self (arr : Array (Option ℕ)) (val : Option ℕ) :
    (arr.push val).getD arr.size none = val := by
  simp [Array.getD]

theorem treeAnc_splitEdgeCfg_mp {cfg : TreeConfig} (hWF : cfg.WF) {x y leafIdx a b : ℕ}
    (hx : x < cfg.N) (_hy : y < cfg.N) (hy_par : cfg.parent y = some x)
    (ha : a < cfg.N) (hb : b < cfg.N + 2)
    (hanc : TreeAnc (splitEdgeCfg cfg x y leafIdx).parent a b) :
    (b < cfg.N → TreeAnc cfg.parent a b) ∧
    (b = cfg.N + 1 → TreeAnc cfg.parent a x) ∧
    (b = cfg.N → TreeAnc cfg.parent a x) := by
  induction hanc with
  | refl =>
    exact ⟨fun _ => .refl a, fun h => by omega, fun h => by omega⟩
  | @step p v hp hrest ih =>
    by_cases hvN : v = cfg.N
    · simp only [splitEdgeCfg, hvN, ↓reduceIte, Option.some.injEq] at hp
      subst p
      have h1 := (ih (by omega)).2.1 rfl
      exact ⟨fun h => by omega, fun h => by omega, fun _ => h1⟩
    · by_cases hvU : v = cfg.N + 1
      · subst v
        simp only [splitEdgeCfg, show cfg.N + 1 ≠ cfg.N by omega, ↓reduceIte,
          Option.some.injEq] at hp
        subst p
        have h1 := (ih (by omega)).1 hx
        exact ⟨fun h => by omega, fun _ => h1, fun h => by omega⟩
      · have hv_lt : v < cfg.N := by omega
        by_cases hvy : v = y
        · subst v
          simp only [splitEdgeCfg, show y ≠ cfg.N by omega, show y ≠ cfg.N + 1 by omega,
            ↓reduceIte, Option.some.injEq] at hp
          subst p
          have h1 := (ih (by omega)).2.1 rfl
          exact ⟨fun _ => .step hy_par h1, fun h => by omega, fun h => by omega⟩
        · simp only [splitEdgeCfg, hvN, hvU, hvy, ↓reduceIte] at hp
          have hp_lt := hWF.parent_lt v hv_lt p hp
          have h1 := (ih (by omega)).1 hp_lt
          exact ⟨fun _ => .step hp h1, fun h => by omega, fun h => by omega⟩

theorem treeAnc_splitEdgeCfg_mpr_lt {cfg : TreeConfig} (hWF : cfg.WF) {x y leafIdx a b : ℕ}
    (hy : y < cfg.N) (hy_par : cfg.parent y = some x)
    (hb : b < cfg.N) (hanc : TreeAnc cfg.parent a b) :
    TreeAnc (splitEdgeCfg cfg x y leafIdx).parent a b := by
  induction hanc with
  | refl => exact .refl _
  | @step p v hp hrest ih =>
    have hp_lt := hWF.parent_lt v hb p hp
    have ih' := ih hp_lt
    by_cases hvy : v = y
    · subst v
      rw [hy_par] at hp; cases Option.some.inj hp
      have hy_ne1 : y ≠ cfg.N := by omega
      have hy_ne2 : y ≠ cfg.N + 1 := by omega
      have hp_y : (splitEdgeCfg cfg x y leafIdx).parent y = some (cfg.N + 1) := by
        simp [splitEdgeCfg, hy_ne1, hy_ne2]
      have hp_u : (splitEdgeCfg cfg x y leafIdx).parent (cfg.N + 1) = some x := by
        simp [splitEdgeCfg]
      exact .step hp_y (.step hp_u ih')
    · have hv_ne1 : v ≠ cfg.N := by omega
      have hv_ne2 : v ≠ cfg.N + 1 := by omega
      have hp' : (splitEdgeCfg cfg x y leafIdx).parent v = some p := by
        simp [splitEdgeCfg, hv_ne1, hv_ne2, hvy, hp]
      exact .step hp' ih'

theorem subSize_splitEdgeCfg_lt {cfg : TreeConfig} (hWF : cfg.WF) {x y leafIdx w : ℕ}
    [Decidable (TreeAnc cfg.parent w x)]
    (hx : x < cfg.N) (hy : y < cfg.N) (hy_par : cfg.parent y = some x) (hw : w < cfg.N) :
    subSize (splitEdgeCfg cfg x y leafIdx) w =
      subSize cfg w + if TreeAnc cfg.parent w x then 2 else 0 := by
  classical
  rw [subSize_eq_card_filter, subSize_eq_card_filter]
  change ((Finset.range (cfg.N + 2)).filter
    (fun z => TreeAnc (splitEdgeCfg cfg x y leafIdx).parent w z)).card = _
  have hlt_eq : (Finset.range cfg.N).filter
      (fun z => TreeAnc (splitEdgeCfg cfg x y leafIdx).parent w z) =
      (Finset.range cfg.N).filter (fun z => TreeAnc cfg.parent w z) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hz =>
      ⟨fun h1 => (treeAnc_splitEdgeCfg_mp hWF hx hy hy_par hw (by omega) h1).1 hz,
       treeAnc_splitEdgeCfg_mpr_lt hWF hy hy_par hz⟩
  have hmem_u : TreeAnc (splitEdgeCfg cfg x y leafIdx).parent w (cfg.N + 1) ↔
      TreeAnc cfg.parent w x := by
    constructor
    · intro h1; exact (treeAnc_splitEdgeCfg_mp hWF hx hy hy_par hw (by omega) h1).2.1 rfl
    · intro h1
      have hp_u : (splitEdgeCfg cfg x y leafIdx).parent (cfg.N + 1) = some x := by
        simp [splitEdgeCfg]
      exact .step hp_u (treeAnc_splitEdgeCfg_mpr_lt hWF hy hy_par hx h1)
  have hmem_leaf : TreeAnc (splitEdgeCfg cfg x y leafIdx).parent w cfg.N ↔
      TreeAnc cfg.parent w x := by
    constructor
    · intro h1; exact (treeAnc_splitEdgeCfg_mp hWF hx hy hy_par hw (by omega) h1).2.2 rfl
    · intro h1
      have hp_l : (splitEdgeCfg cfg x y leafIdx).parent cfg.N = some (cfg.N + 1) := by
        simp [splitEdgeCfg]
      exact .step hp_l (hmem_u.mpr h1)
  have hrange : Finset.range (cfg.N + 2) =
      insert (cfg.N + 1) (insert cfg.N (Finset.range cfg.N)) := by
    rw [show cfg.N + 2 = (cfg.N + 1) + 1 from rfl, Finset.range_add_one, Finset.range_add_one]
  rw [hrange, Finset.filter_insert, Finset.filter_insert, hlt_eq]
  have hnm1 : cfg.N ∉ (Finset.range cfg.N).filter (fun z => TreeAnc cfg.parent w z) := by simp
  have hnm2 : cfg.N + 1 ∉ insert cfg.N
      ((Finset.range cfg.N).filter (fun z => TreeAnc cfg.parent w z)) := by simp
  by_cases hwx : TreeAnc cfg.parent w x
  · have h1 := hmem_u.mpr hwx
    have h2 := hmem_leaf.mpr hwx
    simp only [h1, h2, hwx, ↓reduceIte,
      Finset.card_insert_of_notMem hnm2, Finset.card_insert_of_notMem hnm1]
  · have h1 : ¬ TreeAnc (splitEdgeCfg cfg x y leafIdx).parent w (cfg.N + 1) := by rwa [hmem_u]
    have h2 : ¬ TreeAnc (splitEdgeCfg cfg x y leafIdx).parent w cfg.N := by rwa [hmem_leaf]
    simp only [h1, h2, hwx, ↓reduceIte, add_zero]

/-- Full specification of `LCTState.splitEdgeExposed`: invariant preservation,
`ΔΦ_splay ≤ log₂(cfg.N + 2)`, and `ΔΨ_HL ≤ 1`. -/
theorem LCTState.splitEdgeExposed_spec {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct)
    {x ry leafIdx : ℕ} (hx_rt : x ∈ auxRoots lct)
    (hx_pp : (getLCT lct.nodes x).pathParent = none)
    (hx_right : (getLCT lct.nodes x).right = none)
    (hry_rt : ry ∈ auxRoots lct) (hry_ne_x : ry ≠ x)
    (hry_pp : (getLCT lct.nodes ry).pathParent = some x) :
    let y := (getLCT lct.nodes ry).minNode
    let cfg' := splitEdgeCfg cfg x y leafIdx
    let lct' := LCTState.splitEdgeExposed lct x ry leafIdx
    LCTInv cfg' lct' ∧
    lct'.nodes.size = cfg.N + 2 ∧
    lct'.dashedLabel.size = cfg.N + 2 ∧
    (heavyDashedCount cfg' : ℝ) ≤ (heavyDashedCount cfg : ℝ) + 1 ∧
    splayPotential cfg' lct' - splayPotential cfg lct ≤ Real.logb 2 (cfg.N + 2 : ℝ) := by
  obtain ⟨hx_lt, hxMin_zero, ⟨lX, hlX⟩, hmem_x, hsol_anc, hno_sol_x⟩ :=
    exposed_root_props h hx_rt hx_pp hx_right
  set y := (getLCT lct.nodes ry).minNode
  set cfg' := splitEdgeCfg cfg x y leafIdx
  set lct' := LCTState.splitEdgeExposed lct x ry leafIdx
  set u := cfg.N + 1
  have hsz_n : lct.nodes.size = cfg.N := h.nodes_size
  have hsz_d : lct.dashedLabel.size = cfg.N := h.dashed_size
  have hry_lt : ry < cfg.N := by
    rw [← hsz_n]; exact Finset.mem_range.mp (Finset.mem_filter.mp hry_rt).1
  obtain ⟨htY_rep, hP_ry, hpp_ry, hlbl_ry⟩ := h.aux_root_spec ry hry_rt
  obtain ⟨yRest, hy_io⟩ := h.minNode_eq_head hry_rt
  have hy_lt : y < cfg.N := (hy_io ▸ hP_ry).1
  have hy_ns : cfg.isSolid y = false := (hy_io ▸ hP_ry).2.1
  have hy_par : cfg.parent y = some x := by rw [← hpp_ry, hry_pp]
  have hy_ne_0 : y ≠ 0 := fun hEq => by rw [hEq, h.wf.parent_zero] at hy_par; simp at hy_par
  have hy_nanc : ¬ TreeAnc cfg.parent y x := fun hanc => by
    have := hsol_anc y hy_lt hy_ne_0 hanc; rw [this] at hy_ns; simp at hy_ns
  have hwf' : cfg'.WF := by
    obtain ⟨d, hd⟩ := h.wf.exists_depth
    have hy1 : y ≠ cfg.N := by omega
    have hy2 : y ≠ cfg.N + 1 := by omega
    refine ⟨by simp [cfg', splitEdgeCfg], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0a : (0 : ℕ) ≠ cfg.N := by have := h.wf.root_pos; omega
      simp [cfg', splitEdgeCfg, h0a, hy_ne_0.symm, h.wf.parent_zero]
    · intro v hv p hp
      by_cases hv1 : v = cfg.N
      · subst v; simp only [cfg', splitEdgeCfg, ↓reduceIte, Option.some.injEq] at hp
        subst p; simp [cfg', splitEdgeCfg]
      · by_cases hv2 : v = cfg.N + 1
        · subst v
          simp only [cfg', splitEdgeCfg, show cfg.N + 1 ≠ cfg.N by omega, ↓reduceIte,
            Option.some.injEq] at hp
          subst p; simp [cfg', splitEdgeCfg]; omega
        · by_cases hvy : v = y
          · subst v
            simp only [cfg', splitEdgeCfg, hy1, hy2, ↓reduceIte, Option.some.injEq] at hp
            subst p; simp [cfg', splitEdgeCfg]
          · simp only [cfg', splitEdgeCfg, hv1, hv2, hvy, ↓reduceIte] at hp
            have hp_lt := h.wf.parent_lt v (by simp [cfg', splitEdgeCfg] at hv; omega) p hp
            simp [cfg', splitEdgeCfg]; omega
    · intro v hv hv0
      by_cases hv1 : v = cfg.N
      · subst v; simp [cfg', splitEdgeCfg]
      · by_cases hv2 : v = cfg.N + 1
        · subst v; simp [cfg', splitEdgeCfg]
        · by_cases hvy : v = y
          · subst v; simp [cfg', splitEdgeCfg, hy1, hy2]
          · simp only [cfg', splitEdgeCfg, hv1, hv2, hvy, ↓reduceIte]
            exact h.wf.parent_some v (by simp [cfg', splitEdgeCfg] at hv; omega) hv0
    · refine ⟨fun w => if w = cfg.N then 2 * d x + 2
          else if w = cfg.N + 1 then 2 * d x + 1 else 2 * d w, fun v hv p hp => ?_⟩
      by_cases hv1 : v = cfg.N
      · subst v; simp only [cfg', splitEdgeCfg, ↓reduceIte, Option.some.injEq] at hp
        subst p; simp
      · by_cases hv2 : v = cfg.N + 1
        · subst v
          simp only [cfg', splitEdgeCfg, show cfg.N + 1 ≠ cfg.N by omega, ↓reduceIte,
            Option.some.injEq] at hp
          subst p
          have hx1 : x ≠ cfg.N := by omega
          have hx2 : x ≠ cfg.N + 1 := by omega
          simp [hx1, hx2]
        · by_cases hvy : v = y
          · subst v
            simp only [cfg', splitEdgeCfg, hy1, hy2, ↓reduceIte, Option.some.injEq] at hp
            subst p
            have hxy := hd y hy_lt x hy_par
            simp only [hy1, hy2, ↓reduceIte, show cfg.N + 1 ≠ cfg.N by omega]
            omega
          · simp only [cfg', splitEdgeCfg, hv1, hv2, hvy, ↓reduceIte] at hp
            have hv_lt : v < cfg.N := by simp [cfg', splitEdgeCfg] at hv; omega
            have hp_lt := h.wf.parent_lt v hv_lt p hp
            have hp1 : p ≠ cfg.N := by omega
            have hp2 : p ≠ cfg.N + 1 := by omega
            simp only [hv1, hv2, hp1, hp2, ↓reduceIte]
            have := hd v hv_lt p hp; omega
    · have h0a : (0 : ℕ) ≠ cfg.N := by have := h.wf.root_pos; omega
      simp [cfg', splitEdgeCfg, h0a, hy_ne_0.symm, h.wf.solid_root]
    · intro p hp c₁ hc₁ c₂ hc₂ hp1 hp2 hs1 hs2
      have hne_y1 : c₁ ≠ y := fun hEq => by
        subst c₁; simp [cfg', splitEdgeCfg, hy1, hy2] at hs1
      have hne_y2 : c₂ ≠ y := fun hEq => by
        subst c₂; simp [cfg', splitEdgeCfg, hy1, hy2] at hs2
      by_cases h1a : c₁ = cfg.N <;> by_cases h2a : c₂ = cfg.N
      · exact h1a.trans h2a.symm
      · exfalso
        subst h1a
        simp only [cfg', splitEdgeCfg, ↓reduceIte, Option.some.injEq] at hp1
        subst p
        by_cases h2b : c₂ = cfg.N + 1
        · subst h2b; simp [cfg', splitEdgeCfg] at hp2; omega
        · simp only [cfg', splitEdgeCfg, h2a, h2b, hne_y2, ↓reduceIte] at hp2
          have := h.wf.parent_lt c₂ (by simp [cfg', splitEdgeCfg] at hc₂; omega) _ hp2; omega
      · exfalso
        subst h2a
        simp only [cfg', splitEdgeCfg, ↓reduceIte, Option.some.injEq] at hp2
        subst p
        by_cases h1b : c₁ = cfg.N + 1
        · subst h1b; simp [cfg', splitEdgeCfg] at hp1; omega
        · simp only [cfg', splitEdgeCfg, h1a, h1b, hne_y1, ↓reduceIte] at hp1
          have := h.wf.parent_lt c₁ (by simp [cfg', splitEdgeCfg] at hc₁; omega) _ hp1; omega
      · by_cases h1b : c₁ = cfg.N + 1 <;> by_cases h2b : c₂ = cfg.N + 1
        · exact h1b.trans h2b.symm
        · exfalso
          subst h1b
          simp only [cfg', splitEdgeCfg, show cfg.N + 1 ≠ cfg.N by omega, ↓reduceIte,
            Option.some.injEq] at hp1
          simp only [cfg', splitEdgeCfg, h2a, h2b, hne_y2, or_self, ↓reduceIte] at hp2 hs2
          subst p
          have := hno_sol_x c₂ (by simp [cfg', splitEdgeCfg] at hc₂; omega) hp2
          rw [hs2] at this; simp at this
        · exfalso
          subst h2b
          simp only [cfg', splitEdgeCfg, show cfg.N + 1 ≠ cfg.N by omega, ↓reduceIte,
            Option.some.injEq] at hp2
          simp only [cfg', splitEdgeCfg, h1a, h1b, hne_y1, or_self, ↓reduceIte] at hp1 hs1
          subst p
          have := hno_sol_x c₁ (by simp [cfg', splitEdgeCfg] at hc₁; omega) hp1
          rw [hs1] at this; simp at this
        · simp only [cfg', splitEdgeCfg, h1a, h1b, h2a, h2b, hne_y1, hne_y2, or_self,
            ↓reduceIte] at hp1 hp2 hs1 hs2
          have hc1_lt : c₁ < cfg.N := by simp [cfg', splitEdgeCfg] at hc₁; omega
          have hc2_lt : c₂ < cfg.N := by simp [cfg', splitEdgeCfg] at hc₂; omega
          have hp_lt := h.wf.parent_lt c₁ hc1_lt p hp1
          exact h.wf.solid_unique p hp_lt c₁ hc1_lt c₂ hc2_lt hp1 hp2 hs1 hs2
    · intro v hv p hp hs
      by_cases hv1 : v = cfg.N
      · subst v; simp only [cfg', splitEdgeCfg, ↓reduceIte, Option.some.injEq] at hp
        subst p; simp [cfg', splitEdgeCfg]
      · by_cases hv2 : v = cfg.N + 1
        · subst v
          simp only [cfg', splitEdgeCfg, show cfg.N + 1 ≠ cfg.N by omega, ↓reduceIte,
            Option.some.injEq] at hp
          subst p; simp [cfg', splitEdgeCfg, TreeAnc.refl]
        · have hvy : v ≠ y := fun hEq => by
            subst v; simp [cfg', splitEdgeCfg, hy1, hy2] at hs
          simp only [cfg', splitEdgeCfg, hv1, hv2, hvy, or_self, ↓reduceIte] at hp hs
          have hv_lt : v < cfg.N := by simp [cfg', splitEdgeCfg] at hv; omega
          have hp_lt := h.wf.parent_lt v hv_lt p hp
          have hp1 : p ≠ cfg.N := by omega
          have hp2 : p ≠ cfg.N + 1 := by omega
          simp only [cfg', splitEdgeCfg, hv1, hv2, hp1, hp2, false_or]
          by_cases hvx : TreeAnc cfg.parent v x
          · have hpx : TreeAnc cfg.parent p x := (TreeAnc.step hp (TreeAnc.refl p)).trans hvx
            simp [hvx, hpx]
          · have hnpx : ¬ TreeAnc cfg.parent p x := by
              intro hpx
              by_cases hpx_eq : p = x
              · subst p; have := hno_sol_x v hv_lt hp; rw [hs] at this; simp at this
              · have hp_mem := (hmem_x p hp_lt).mpr hpx
                obtain ⟨_, hP_x, _, _⟩ := h.aux_root_spec x hx_rt
                obtain ⟨xRest, hx_io⟩ := h.minNode_eq_head hx_rt
                have hio0 : inOrder (toAuxTree lct.nodes cfg.N (some x)) = 0 :: xRest := by
                  rw [hx_io, hxMin_zero]
                have hP0 : IsMaximalSolidPath cfg (0 :: xRest) := hio0 ▸ hP_x
                rw [hio0] at hp_mem
                obtain ⟨ip, hip, hpi⟩ := List.mem_iff_getElem.mp hp_mem
                have hlen_gt : ip + 1 < (0 :: xRest).length := by
                  have hlast_x : (0 :: xRest)[(0 :: xRest).length - 1]'(by simp) = x := by
                    rw [← List.getLast_eq_getElem (List.cons_ne_nil _ _)]
                    have h1 : (0 :: xRest) = inOrder lX ++ [x] := by rw [← hio0, hlX]; simp
                    simp [h1]
                  by_contra hge
                  have heq_idx : ip = (0 :: xRest).length - 1 := by omega
                  subst heq_idx; exact hpx_eq (hpi.symm.trans hlast_x)
                have hnext := hP0.2.2.1 ip hlen_gt
                dsimp only at hnext
                rw [hpi] at hnext
                have hv_eq := h.wf.solid_unique p hp_lt v hv_lt _ hnext.1 hp hnext.2.1 hs hnext.2.2
                have hv_mem : v ∈ inOrder (toAuxTree lct.nodes cfg.N (some x)) := by
                  rw [hio0, hv_eq]; exact List.getElem_mem hlen_gt
                exact hvx ((hmem_x v hv_lt).mp hv_mem)
            simp [hv1, hv2, hp1, hp2, hvx, hnpx, h.wf.leafLbl_solid v hv_lt p hp hs]
  -- Node access lemmas for `lct'`:
  have hsz_n' : lct'.nodes.size = cfg.N + 2 := by
    simp [lct', LCTState.splitEdgeExposed_nodes, size_setLCT, hsz_n]
  have hsz_d' : lct'.dashedLabel.size = cfg.N + 2 := by
    simp [lct', LCTState.splitEdgeExposed_dashedLabel, hsz_d]
  have hget_x : getLCT lct'.nodes x =
      { getLCT lct.nodes x with auxParent := some u, pathParent := none } := by
    rw [show lct'.nodes = _ from LCTState.splitEdgeExposed_nodes lct x ry leafIdx]
    dsimp only
    rw [hsz_n, getLCT_setLCT_ne hry_ne_x.symm,
      getLCT_setLCT_self (by simp [hsz_n]; omega),
      getLCT_push_lt _ _ (by simp [hsz_n]; omega),
      getLCT_push_lt _ _ (by omega)]
  have hget_ry : getLCT lct'.nodes ry =
      { getLCT lct.nodes ry with pathParent := some u } := by
    rw [show lct'.nodes = _ from LCTState.splitEdgeExposed_nodes lct x ry leafIdx]
    dsimp only
    rw [hsz_n, getLCT_setLCT_self (by simp [size_setLCT, hsz_n]; omega),
      getLCT_setLCT_ne hry_ne_x,
      getLCT_push_lt _ _ (by simp [hsz_n]; omega),
      getLCT_push_lt _ _ (by omega)]
  have hget_leaf : getLCT lct'.nodes cfg.N =
      { left := none, right := none, auxParent := some u, pathParent := none,
        leafLabel := leafIdx, minNode := cfg.N } := by
    rw [show lct'.nodes = _ from LCTState.splitEdgeExposed_nodes lct x ry leafIdx]
    dsimp only
    rw [hsz_n, getLCT_setLCT_ne (by omega : cfg.N ≠ ry),
      getLCT_setLCT_ne (by omega : cfg.N ≠ x),
      getLCT_push_lt _ _ (by simp [hsz_n]),
      ← hsz_n, getLCT_push_self]
    simp [hsz_n, u]
  have hget_u : getLCT lct'.nodes (cfg.N + 1) =
      { left := some x, right := some cfg.N, auxParent := none, pathParent := none,
        leafLabel := leafIdx, minNode := 0 } := by
    rw [show lct'.nodes = _ from LCTState.splitEdgeExposed_nodes lct x ry leafIdx]
    dsimp only
    rw [hsz_n, getLCT_setLCT_ne (by omega : cfg.N + 1 ≠ ry),
      getLCT_setLCT_ne (by omega : cfg.N + 1 ≠ x)]
    set leafNd : LCTNode :=
      { left := none, right := none, auxParent := some (cfg.N + 1), pathParent := none,
        leafLabel := leafIdx, minNode := cfg.N }
    have hsz1 : (lct.nodes.push leafNd).size = cfg.N + 1 := by simp [hsz_n]
    rw [← hsz1, getLCT_push_self]
    simp [hxMin_zero]
  have hget_other : ∀ w < cfg.N, w ≠ x → w ≠ ry → getLCT lct'.nodes w = getLCT lct.nodes w := by
    intro w hw hwx hwry
    rw [show lct'.nodes = _ from LCTState.splitEdgeExposed_nodes lct x ry leafIdx]
    dsimp only
    rw [getLCT_setLCT_ne hwry, getLCT_setLCT_ne hwx,
      getLCT_push_lt _ _ (by simp [hsz_n]; omega),
      getLCT_push_lt _ _ (by omega)]
  have hroots_eq : auxRoots lct' = insert u ((auxRoots lct).erase x) := by
    ext r
    simp only [auxRoots_eq_filter, hsz_n', hsz_n, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_erase]
    by_cases hrU : r = u
    · subst r; simp [hget_u, u]
    · by_cases hrL : r = cfg.N
      · subst r; simp [hget_leaf, u]
      · by_cases hrx : r = x
        · subst r; simp [hget_x, u, show x ≠ cfg.N + 1 by omega]
        · constructor
          · rintro ⟨hr, hap⟩
            have hr_lt : r < cfg.N := by omega
            right; refine ⟨hrx, hr_lt, ?_⟩
            by_cases hrry : r = ry
            · subst r; rwa [hget_ry] at hap
            · rwa [hget_other r hr_lt hrx hrry] at hap
          · rintro (hEq | ⟨_, hr_lt, hap⟩)
            · exact absurd hEq hrU
            · refine ⟨by omega, ?_⟩
              by_cases hrry : r = ry
              · subst r; rwa [hget_ry]
              · rwa [hget_other r hr_lt hrx hrry]
  -- Untouched auxiliary trees `r ∈ (auxRoots lct).erase x`:
  have hother_tree : ∀ r ∈ auxRoots lct, r ≠ x →
      toAuxTree lct'.nodes cfg'.N (some r) = toAuxTree lct.nodes cfg.N (some r) ∧
      RepresentsTree lct'.nodes cfg'.N (some r) (toAuxTree lct.nodes cfg.N (some r)) := by
    intro r hr hrx
    obtain ⟨hrep, hP_r, _, _⟩ := h.aux_root_spec r hr
    set tR := toAuxTree lct.nodes cfg.N (some r)
    have hnd := hP_r.nodup h.wf
    have hrep' : RepresentsTree lct'.nodes cfg'.N (some r) tR := by
      refine (hrep.mono_N (by simp [cfg', splitEdgeCfg])).congr hnd ?_ ?_
      · intro w hw
        have hw_lt : w < cfg.N := hrep.mem_lt hw
        have hw_ne_x : w ≠ x := fun hEq =>
          h.disjoint_auxTrees hr hx_rt hrx w hw (hEq ▸ (h.aux_root_spec x hx_rt).1.mem_of_root rfl)
        by_cases hwry : w = ry
        · subst w; rw [hget_ry]; exact ⟨rfl, rfl, rfl⟩
        · rw [hget_other w hw_lt hw_ne_x hwry]; exact ⟨rfl, rfl, rfl⟩
      · intro w hw _
        have hw_lt : w < cfg.N := hrep.mem_lt hw
        have hw_ne_x : w ≠ x := fun hEq =>
          h.disjoint_auxTrees hr hx_rt hrx w hw (hEq ▸ (h.aux_root_spec x hx_rt).1.mem_of_root rfl)
        by_cases hwry : w = ry
        · subst w; rw [hget_ry]
        · rw [hget_other w hw_lt hw_ne_x hwry]
    have hlen : (inOrder tR).length ≤ cfg'.N :=
      (length_le_of_nodup_lt hnd (fun w hw => hrep.mem_lt hw)).trans (by simp [cfg', splitEdgeCfg])
    exact ⟨toAuxTree_eq_of_represents hrep' hlen, hrep'⟩
  -- New root `u`'s auxiliary tree `tU' = .node u tX (.node cfg.N .nil .nil)`:
  set tX := toAuxTree lct.nodes cfg.N (some x)
  set tU' : BinaryTree ℕ := .node u tX (.node cfg.N .nil .nil)
  obtain ⟨htX_rep, hP_x, _, _⟩ := h.aux_root_spec x hx_rt
  have hnd_x := hP_x.nodup h.wf
  have htX_rep' : RepresentsTree lct'.nodes cfg'.N (some x) tX := by
    refine (htX_rep.mono_N (by simp [cfg', splitEdgeCfg])).congr hnd_x ?_ ?_
    · intro w hw
      have hw_lt : w < cfg.N := htX_rep.mem_lt hw
      have hw_ne_ry : w ≠ ry := fun hEq =>
        h.disjoint_auxTrees hx_rt hry_rt hry_ne_x.symm w hw (hEq ▸ htY_rep.mem_of_root rfl)
      by_cases hwx : w = x
      · subst w; rw [hget_x]; exact ⟨rfl, rfl, rfl⟩
      · rw [hget_other w hw_lt hwx hw_ne_ry]; exact ⟨rfl, rfl, rfl⟩
    · intro w hw hne
      have hwx : w ≠ x := fun hEq => hne (congrArg some hEq)
      have hw_lt : w < cfg.N := htX_rep.mem_lt hw
      have hw_ne_ry : w ≠ ry := fun hEq =>
        h.disjoint_auxTrees hx_rt hry_rt hry_ne_x.symm w hw (hEq ▸ htY_rep.mem_of_root rfl)
      rw [hget_other w hw_lt hwx hw_ne_ry]
  have htU_rep' : RepresentsTree lct'.nodes cfg'.N (some u) tU' := by
    have hleaf_rep : RepresentsTree lct'.nodes cfg'.N (some cfg.N) (.node cfg.N .nil .nil) := by
      refine ⟨rfl, by simp [cfg', splitEdgeCfg], ?_, ?_, ?_, ?_, ?_⟩
      · simp [hget_leaf]
      · simp [hget_leaf]
      · simp [hget_leaf]
      · intro lv hlv; simp [hget_leaf] at hlv
      · intro rv hrv; simp [hget_leaf] at hrv
    have hlmn_x : leftmost u tX = 0 := by
      rw [hlX]
      have htX_rep0 : RepresentsTree lct.nodes cfg.N (some x) (.node x lX .nil) := hlX ▸ htX_rep
      change leftmost x lX = 0
      rw [← htX_rep0.2.2.1, hxMin_zero]
    refine ⟨rfl, by simp [cfg', splitEdgeCfg, u], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hget_u, u]; exact hlmn_x.symm
    · simp only [hget_u, u]; exact htX_rep'
    · simp only [hget_u, u]; exact hleaf_rep
    · intro lv hlv
      simp only [hget_u, u, Option.some.injEq] at hlv; subst lv
      simp [hget_x, u]
    · intro rv hrv
      simp only [hget_u, u, Option.some.injEq] at hrv; subst rv
      simp [hget_leaf, u]
  have htoU' : toAuxTree lct'.nodes cfg'.N (some u) = tU' := by
    have hlen_x : (inOrder tX).length ≤ cfg.N :=
      length_le_of_nodup_lt hnd_x (fun w hw => htX_rep.mem_lt hw)
    have hlen' : (inOrder tU').length ≤ cfg'.N := by
      simp only [tU', inOrder_node, inOrder_nil, List.length_append, List.length_singleton,
        List.length_nil, add_zero, cfg', splitEdgeCfg]
      omega
    exact toAuxTree_eq_of_represents htU_rep' hlen'
  -- Full `LCTInv cfg' lct'`:
  have hInv' : LCTInv cfg' lct' := by
    refine ⟨hwf', hsz_n', hsz_d', ?_, ?_, ?_⟩
    · intro v hv
      by_cases hv2 : v = cfg.N + 1
      · subst v
        rw [show lct'.dashedLabel = _ from LCTState.splitEdgeExposed_dashedLabel lct x ry leafIdx]
        rw [show ((lct.dashedLabel.push none).push none).getD (cfg.N + 1) none = none by
          rw [show cfg.N + 1 = (lct.dashedLabel.push none).size by simp [hsz_d], getD_push_self]]
        simp [cfg', splitEdgeCfg]
      · by_cases hv1 : v = cfg.N
        · subst v
          rw [show lct'.dashedLabel = _ from LCTState.splitEdgeExposed_dashedLabel lct x ry leafIdx]
          rw [show ((lct.dashedLabel.push none).push none).getD cfg.N none = none by
            rw [getD_push_lt (hv := by simp [hsz_d]),
              show cfg.N = lct.dashedLabel.size from hsz_d.symm, getD_push_self]]
          simp [cfg', splitEdgeCfg]
        · have hv_lt : v < cfg.N := by simp [cfg', splitEdgeCfg] at hv; omega
          rw [show lct'.dashedLabel = _ from LCTState.splitEdgeExposed_dashedLabel lct x ry leafIdx]
          rw [getD_push_lt (hv := by simp [hsz_d]; omega),
            getD_push_lt (hv := by omega), h.dashed_spec v hv_lt]
          by_cases hvy : v = y
          · subst v
            simp [cfg', splitEdgeCfg, hv1, hv2, hy_ns, hy_par, hy_nanc]
          · simp only [cfg', splitEdgeCfg, hv1, hv2, hvy, ↓reduceIte, false_or]
            by_cases hcond : cfg.isSolid v ∨ cfg.parent v = none
            · simp [hcond]
            · push Not at hcond
              have hv0 : v ≠ 0 := fun hEq => hcond.2 (hEq ▸ h.wf.parent_zero)
              have hnot_anc : ¬ TreeAnc cfg.parent v x := fun hanc => by
                have := hsol_anc v hv_lt hv0 hanc; rw [this] at hcond; exact hcond.1 rfl
              simp [hv1, hv2, hcond.1, hcond.2, hnot_anc]
    · intro r hr
      rw [hroots_eq, Finset.mem_insert] at hr
      rcases hr with rfl | hr_er
      · rw [htoU']
        obtain ⟨xRest, hx_io⟩ := h.minNode_eq_head hx_rt
        have hio_tU' : inOrder tU' = (0 :: xRest) ++ [u, cfg.N] := by
          have h1 : inOrder tX = 0 :: xRest := by rw [hx_io, hxMin_zero]
          simp only [tU', inOrder_node, inOrder_nil, List.append_nil, List.nil_append, h1,
            List.append_assoc, List.singleton_append]
        have hP0 : IsMaximalSolidPath cfg (0 :: xRest) := by
          rw [← hxMin_zero, ← hx_io]; exact hP_x
        have hlast_x0 : (0 :: xRest).getLast (List.cons_ne_nil _ _) = x := by
          have h1 : (0 :: xRest) = inOrder tX := by rw [hx_io, hxMin_zero]
          simp [h1, hlX]
        have hP_u' : IsMaximalSolidPath cfg' (inOrder tU') := by
          rw [hio_tU']
          apply isMaximalSolidPath_append (a := 0) (as := xRest) (b := u) (bs := [cfg.N])
          · simp [cfg', splitEdgeCfg]
          · have h0a : (0 : ℕ) ≠ cfg.N := by have := h.wf.root_pos; omega
            simp [cfg', splitEdgeCfg, h0a, hy_ne_0.symm, h.wf.solid_root]
          · intro i hi
            dsimp only
            have hs := hP0.2.2.1 i hi
            have hlt : (0 :: xRest)[i + 1] < cfg.N := hs.1
            have hne1 : (0 :: xRest)[i + 1] ≠ cfg.N := by omega
            have hne2 : (0 :: xRest)[i + 1] ≠ cfg.N + 1 := by omega
            have hney : (0 :: xRest)[i + 1] ≠ y := fun hEq => by
              have h1 := hs.2.2; rw [hEq, hy_ns] at h1; simp at h1
            refine ⟨by simp only [cfg', splitEdgeCfg]; omega, ?_, ?_⟩
            · simp only [cfg', splitEdgeCfg, hne1, hne2, hney, ↓reduceIte]; exact hs.2.1
            · simp only [cfg', splitEdgeCfg, hne1, hne2, hney, or_self, ↓reduceIte]; exact hs.2.2
          · simp [cfg', splitEdgeCfg, u]
          · rw [hlast_x0]; simp [cfg', splitEdgeCfg, u]
          · simp [cfg', splitEdgeCfg, u]
          · intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst i
            simp [cfg', splitEdgeCfg, u]
          · intro c hc hcp
            simp only [List.getLast_cons_cons, List.getLast_singleton] at hcp
            by_cases hc1 : c = cfg.N
            · subst c; simp [cfg', splitEdgeCfg] at hcp
            · by_cases hc2 : c = cfg.N + 1
              · subst c; simp [cfg', splitEdgeCfg] at hcp; omega
              · by_cases hcy : c = y
                · subst c
                  simp [cfg', splitEdgeCfg, show y ≠ cfg.N by omega,
                    show y ≠ cfg.N + 1 by omega] at hcp
                · simp only [cfg', splitEdgeCfg, hc1, hc2, hcy, ↓reduceIte] at hcp
                  have := h.wf.parent_lt c (by simp [cfg', splitEdgeCfg] at hc; omega) cfg.N hcp
                  omega
        refine ⟨htU_rep', hP_u', ?_, ?_⟩
        · have h0a : (0 : ℕ) ≠ cfg.N := by have := h.wf.root_pos; omega
          simp [hget_u, u, cfg', splitEdgeCfg, h0a, hy_ne_0.symm, h.wf.parent_zero]
        · simp [hget_u, u, cfg', splitEdgeCfg, h.wf.anc_zero hx_lt]
      · obtain ⟨hrx, hr⟩ := Finset.mem_erase.mp hr_er
        obtain ⟨htoR, hrepR⟩ := hother_tree r hr hrx
        rw [htoR]
        obtain ⟨htR_rep, hP_r, hpp_r, hlbl_r⟩ := h.aux_root_spec r hr
        have hR_ne_x : ∀ w ∈ inOrder (toAuxTree lct.nodes cfg.N (some r)), w ≠ x := fun w hw hEq =>
          h.disjoint_auxTrees hr hx_rt hrx w hw (hEq ▸ htX_rep.mem_of_root rfl)
        have hR_notAnc : ∀ w ∈ inOrder (toAuxTree lct.nodes cfg.N (some r)),
            ¬ TreeAnc cfg.parent w x := fun w hw hanc =>
          h.disjoint_auxTrees hr hx_rt hrx w hw ((hmem_x w (htR_rep.mem_lt hw)).mpr hanc)
        obtain ⟨rRest, hr_io⟩ := h.minNode_eq_head hr
        have hP_r' : IsMaximalSolidPath cfg' (inOrder (toAuxTree lct.nodes cfg.N (some r))) := by
          rw [hr_io] at hP_r ⊢
          set rTop := (getLCT lct.nodes r).minNode
          have hrTop_lt : rTop < cfg.N := hP_r.1
          have hrTop_ne1 : rTop ≠ cfg.N := by omega
          have hrTop_ne2 : rTop ≠ cfg.N + 1 := by omega
          refine ⟨by simp [cfg', splitEdgeCfg]; omega, ?_, ?_, ?_⟩
          · by_cases hry_top : rTop = y
            · rw [hry_top]
              simp [cfg', splitEdgeCfg, show y ≠ cfg.N by omega, show y ≠ cfg.N + 1 by omega]
            · simp [cfg', splitEdgeCfg, hrTop_ne1, hrTop_ne2, hry_top, hP_r.2.1]
          · intro i hi
            dsimp only
            have hs := hP_r.2.2.1 i hi
            have hlt : (rTop :: rRest)[i + 1] < cfg.N := hs.1
            have hne1 : (rTop :: rRest)[i + 1] ≠ cfg.N := by omega
            have hne2 : (rTop :: rRest)[i + 1] ≠ cfg.N + 1 := by omega
            have hney : (rTop :: rRest)[i + 1] ≠ y := fun hEq => by
              have h1 := hs.2.2; rw [hEq, hy_ns] at h1; simp at h1
            refine ⟨by simp only [cfg', splitEdgeCfg]; omega, ?_, ?_⟩
            · simp only [cfg', splitEdgeCfg, hne1, hne2, hney, ↓reduceIte]; exact hs.2.1
            · simp only [cfg', splitEdgeCfg, hne1, hne2, hney, or_self, ↓reduceIte]; exact hs.2.2
          · intro c hc hcp
            have hlast_mem : (rTop :: rRest).getLast (List.cons_ne_nil _ _) ∈
                inOrder (toAuxTree lct.nodes cfg.N (some r)) := by
              rw [hr_io]; exact List.getLast_mem _
            have hlast_lt : (rTop :: rRest).getLast (List.cons_ne_nil _ _) < cfg.N :=
              htR_rep.mem_lt hlast_mem
            have hlast_ne_x := hR_ne_x _ hlast_mem
            by_cases hc1 : c = cfg.N
            · subst c; simp only [cfg', splitEdgeCfg, ↓reduceIte, Option.some.injEq] at hcp; omega
            · by_cases hc2 : c = cfg.N + 1
              · subst c
                simp only [cfg', splitEdgeCfg, show cfg.N + 1 ≠ cfg.N by omega, ↓reduceIte,
                  Option.some.injEq] at hcp
                exact absurd hcp.symm hlast_ne_x
              · by_cases hcy : c = y
                · subst c
                  simp only [cfg', splitEdgeCfg, show y ≠ cfg.N by omega,
                    show y ≠ cfg.N + 1 by omega, ↓reduceIte, Option.some.injEq] at hcp
                  omega
                · simp only [cfg', splitEdgeCfg, hc1, hc2, hcy, ↓reduceIte] at hcp ⊢
                  exact hP_r.2.2.2 c (by simp [cfg', splitEdgeCfg] at hc; omega) hcp
        have hr_lt : r < cfg.N := by
          rw [← hsz_n]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hrTop_mem : (getLCT lct.nodes r).minNode ∈
            inOrder (toAuxTree lct.nodes cfg.N (some r)) := by rw [hr_io]; simp
        have hrTop_lt : (getLCT lct.nodes r).minNode < cfg.N := htR_rep.mem_lt hrTop_mem
        have hrTop_ne1 : (getLCT lct.nodes r).minNode ≠ cfg.N := by omega
        have hrTop_ne2 : (getLCT lct.nodes r).minNode ≠ cfg.N + 1 := by omega
        have hrTop_nanc := hR_notAnc _ hrTop_mem
        refine ⟨hrepR, hP_r', ?_, ?_⟩
        · by_cases hrry : r = ry
          · subst r
            rw [hget_ry]
            simp [cfg', splitEdgeCfg, hrTop_ne1, hrTop_ne2, y, u]
          · have hrTop_ne_y : (getLCT lct.nodes r).minNode ≠ y := fun hEq =>
              h.disjoint_auxTrees hr hry_rt hrry y (hEq ▸ hrTop_mem) (by rw [hy_io]; simp [y])
            rw [hget_other r hr_lt hrx hrry]
            simp [cfg', splitEdgeCfg, hrTop_ne1, hrTop_ne2, hrTop_ne_y, hpp_r]
        · by_cases hrry : r = ry
          · subst r
            rw [hget_ry]
            simp [cfg', splitEdgeCfg, hrTop_ne1, hrTop_ne2, hrTop_nanc, hlbl_ry]
          · rw [hget_other r hr_lt hrx hrry]
            simp [cfg', splitEdgeCfg, hrTop_ne1, hrTop_ne2, hrTop_nanc, hlbl_r]
    · intro v hv
      by_cases hv1 : v = cfg.N
      · subst v
        exact ⟨u, by rw [hroots_eq]; simp, by rw [htoU']; simp [tU']⟩
      · by_cases hv2 : v = cfg.N + 1
        · subst v
          exact ⟨u, by rw [hroots_eq]; simp, by rw [htoU']; simp [tU', u]⟩
        · have hv_lt : v < cfg.N := by simp [cfg', splitEdgeCfg] at hv; omega
          obtain ⟨r, hr, hv_mem⟩ := h.cover v hv_lt
          by_cases hrx : r = x
          · subst r
            refine ⟨u, by rw [hroots_eq]; simp, ?_⟩
            rw [htoU']
            simp only [tU', inOrder_node, List.mem_append]; exact Or.inl (Or.inl hv_mem)
          · refine ⟨r, ?_, ?_⟩
            · rw [hroots_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrx, hr⟩)
            · rw [(hother_tree r hr hrx).1]; exact hv_mem
  -- `dashedWeight cfg' w ≤ dashedWeight cfg w` for all `w < cfg.N`:
  have hdw_le : ∀ w < cfg.N, dashedWeight cfg' w ≤ dashedWeight cfg w := by
    intro w hw
    classical
    rw [dashedWeight_eq_one_add_sum, dashedWeight_eq_one_add_sum]
    have hsub : (Finset.range cfg'.N).filter
        (fun c => cfg'.parent c = some w ∧ cfg'.isSolid c = false) ⊆
        (Finset.range cfg.N).filter
          (fun c => cfg.parent c = some w ∧ cfg.isSolid c = false) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
      obtain ⟨hc_lt', hcp, hcs⟩ := hc
      have hc1 : c ≠ cfg.N := fun hEq => by simp [cfg', splitEdgeCfg, hEq] at hcs
      have hc2 : c ≠ cfg.N + 1 := fun hEq => by simp [cfg', splitEdgeCfg, hEq] at hcs
      have hcy : c ≠ y := fun hEq => by
        subst c; simp only [cfg', splitEdgeCfg, hc1, hc2, ↓reduceIte, Option.some.injEq] at hcp
        omega
      simp only [cfg', splitEdgeCfg, hc1, hc2, hcy, ↓reduceIte] at hc_lt' hcp hcs
      exact ⟨by omega, hcp, hcs⟩
    have hterm : ∀ c ∈ (Finset.range cfg'.N).filter
        (fun c => cfg'.parent c = some w ∧ cfg'.isSolid c = false),
        (subSize cfg' c : ℝ) = (subSize cfg c : ℝ) := by
      intro c hc
      have hc_old := hsub hc
      obtain ⟨hc_lt, hcp, hcs⟩ := Finset.mem_filter.mp hc_old
      rw [Finset.mem_range] at hc_lt
      have hc0 : c ≠ 0 := fun hEq => by rw [hEq, h.wf.parent_zero] at hcp; simp at hcp
      have hnot_anc : ¬ TreeAnc cfg.parent c x := fun hanc => by
        have := hsol_anc c hc_lt hc0 hanc; rw [this] at hcs; simp at hcs
      rw [subSize_splitEdgeCfg_lt h.wf hx_lt hy_lt hy_par hc_lt]
      simp [hnot_anc]
    have hsum_le : ∑ c ∈ (Finset.range cfg'.N).filter
        (fun c => cfg'.parent c = some w ∧ cfg'.isSolid c = false), (subSize cfg' c : ℝ) ≤
        ∑ c ∈ (Finset.range cfg.N).filter
          (fun c => cfg.parent c = some w ∧ cfg.isSolid c = false), (subSize cfg c : ℝ) := by
      rw [Finset.sum_congr rfl hterm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    linarith
  have hdw_leaf : dashedWeight cfg' cfg.N = 1 := by
    rw [dashedWeight_eq_one_add_sum]
    have hempty : (Finset.range cfg'.N).filter
        (fun c => cfg'.parent c = some cfg.N ∧ cfg'.isSolid c = false) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hc hcp hcs
      have hc1 : c ≠ cfg.N := fun hEq => by simp [cfg', splitEdgeCfg, hEq] at hcs
      have hc2 : c ≠ cfg.N + 1 := fun hEq => by simp [cfg', splitEdgeCfg, hEq] at hcs
      have hcy : c ≠ y := fun hEq => by
        subst c; simp [cfg', splitEdgeCfg, hc1, hc2] at hcp
      simp only [cfg', splitEdgeCfg, hc1, hc2, hcy, ↓reduceIte] at hc hcp
      have := h.wf.parent_lt c (by omega) cfg.N hcp; omega
    rw [hempty]; simp
  -- Heavy-dashed count: `heavyDashedCount cfg' ≤ heavyDashedCount cfg + 1`:
  have hhl_le : (heavyDashedCount cfg' : ℝ) ≤ (heavyDashedCount cfg : ℝ) + 1 := by
    classical
    norm_cast
    rw [heavyDashedCount_eq_card_filter, heavyDashedCount_eq_card_filter]
    have hsub : (Finset.range cfg'.N).filter (fun v =>
        cfg'.isSolid v = false ∧
        ∃ p, cfg'.parent v = some p ∧ subSize cfg' p < 2 * subSize cfg' v) ⊆
        insert y ((Finset.range cfg.N).filter (fun v =>
          cfg.isSolid v = false ∧
          ∃ p, cfg.parent v = some p ∧ subSize cfg p < 2 * subSize cfg v)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hv ⊢
      obtain ⟨hv_lt', hvs, p, hvp, hheavy⟩ := hv
      by_cases hvy : v = y
      · exact Or.inl hvy
      · right
        have hv1 : v ≠ cfg.N := fun hEq => by simp [cfg', splitEdgeCfg, hEq] at hvs
        have hv2 : v ≠ cfg.N + 1 := fun hEq => by simp [cfg', splitEdgeCfg, hEq] at hvs
        have hv_lt : v < cfg.N := by simp [cfg', splitEdgeCfg] at hv_lt'; omega
        simp only [cfg', splitEdgeCfg, hv1, hv2, hvy, ↓reduceIte] at hvp hvs
        have hp_lt := h.wf.parent_lt v hv_lt p hvp
        have hv0 : v ≠ 0 := fun hEq => by rw [hEq, h.wf.parent_zero] at hvp; simp at hvp
        have hnot_anc : ¬ TreeAnc cfg.parent v x := fun hanc => by
          have := hsol_anc v hv_lt hv0 hanc; rw [this] at hvs; simp at hvs
        rw [subSize_splitEdgeCfg_lt h.wf hx_lt hy_lt hy_par hv_lt,
          subSize_splitEdgeCfg_lt h.wf hx_lt hy_lt hy_par hp_lt] at hheavy
        simp only [hnot_anc, ↓reduceIte, add_zero] at hheavy
        refine ⟨hv_lt, hvs, p, hvp, ?_⟩
        split_ifs at hheavy <;> omega
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  -- Splay potential bound: `splayPotential cfg' lct' - splayPotential cfg lct ≤ log₂(cfg.N + 2)`:
  have hpot_le : splayPotential cfg' lct' - splayPotential cfg lct ≤
      Real.logb 2 (cfg.N + 2 : ℝ) := by
    rw [splayPotential_eq_sum, splayPotential_eq_sum]
    have hu_not_er : u ∉ (auxRoots lct).erase x := fun hm => by
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1
      omega
    rw [hroots_eq, Finset.sum_insert hu_not_er, ← Finset.add_sum_erase _ _ hx_rt]
    have hrest_le :
        ∑ r ∈ (auxRoots lct).erase x,
          potential (dashedWeight cfg') (toAuxTree lct'.nodes cfg'.N (some r)) ≤
        ∑ r ∈ (auxRoots lct).erase x,
          potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hrx : r ≠ x := (Finset.mem_erase.mp hr).1
      have hr_mem : r ∈ auxRoots lct := (Finset.mem_erase.mp hr).2
      rw [(hother_tree r hr_mem hrx).1]
      exact (potential_le_of_weight_le _
        (fun w _ => dashedWeight_pos cfg' w)
        (fun w hw => hdw_le w ((h.aux_root_spec r hr_mem).1.mem_lt hw))).2
    rw [htoU']
    have hpot_tX_le : potential (dashedWeight cfg') tX ≤ potential (dashedWeight cfg) tX :=
      (potential_le_of_weight_le tX
        (fun w _ => dashedWeight_pos cfg' w)
        (fun w hw => hdw_le w (htX_rep.mem_lt hw))).2
    have hpot_leaf : potential (dashedWeight cfg') (.node cfg.N .nil .nil) = 0 := by
      simp [potential, nodeRank, subtreeWeight, hdw_leaf]
    have hsw_u' : subtreeWeight (dashedWeight cfg') tU' = (cfg.N + 2 : ℝ) := by
      have h1 := hInv'.subtreeWeight_auxRoot (r := u) (by rw [hroots_eq]; simp)
      rw [htoU', hget_u, subSize_zero hwf'] at h1
      simpa [cfg', splitEdgeCfg] using h1
    have hrk_u' : nodeRank (dashedWeight cfg') tU' = Real.logb 2 (cfg.N + 2 : ℝ) := by
      unfold nodeRank; rw [hsw_u']
    have hpot_u' : potential (dashedWeight cfg') tU' ≤
        Real.logb 2 (cfg.N + 2 : ℝ) + potential (dashedWeight cfg) tX := by
      change nodeRank (dashedWeight cfg') tU' + potential (dashedWeight cfg') tX +
          potential (dashedWeight cfg') (.node cfg.N .nil .nil) ≤ _
      rw [hrk_u', hpot_leaf]; linarith
    linarith
  exact ⟨hInv', hsz_n', hsz_d', hhl_le, hpot_le⟩

end SplitEdgeSurgery

end Papers.arxiv_2607_00612
