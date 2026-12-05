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

public import Papers.arxiv_2607_00612.LinkCutTreeHelpers

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup

/-!
# Link-Cut Tree Single-Splice Correctness and Heavy-Light Telescoping

Proves the complete specification of a single Sleator–Tarjan splice `(p, cur)` in `exposeLoop`:
exact `LCTInvExcept` preservation, exact `splayPotential` invariance (`ΔΦ_splay = 0`), untouched
preservation of all third auxiliary roots, and the single-step heavy-light telescoping inequality
`1 + (Ψ_HL' - Ψ_HL) ≤ 2 * (log₂(subSize pTop) - log₂(subSize vTop))`.

## Main definitions

* `Papers.arxiv_2607_00612.spliceCfg`: represented-tree configuration after one splice step.

## Main results

* `Papers.arxiv_2607_00612.heavyDashedCount_spliceCfg_le`: heavy-light telescoping step bound.
* `Papers.arxiv_2607_00612.splice_spec`: full correctness and potential bounds for one splice.

## References

* Daniel Dominic Sleator and Robert Endre Tarjan, *A data structure for dynamic trees*,
  Journal of Computer and System Sciences 26(3), pp. 362–391, 1983.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean
open Cslib.DataStructure.SplayTree

section SpliceStep

/-! ### Concatenation Helper for `IsMaximalSolidPath` -/

/-- Concatenating two solid-linked nonempty chains joined by a solid edge `(L.getLast, b)` yields
a maximal solid path when `a` has `isSolid = false` and `b :: bs` ends at a vertex with no solid
child. -/
theorem isMaximalSolidPath_append {cfg : TreeConfig} {a b : ℕ} {as bs : List ℕ}
    (ha_lt : a < cfg.N) (ha_ns : cfg.isSolid a = false)
    (hL : ∀ i (hi : i + 1 < (a :: as).length),
      let x := (a :: as)[i]
      let y := (a :: as)[i + 1]
      y < cfg.N ∧ cfg.parent y = some x ∧ cfg.isSolid y = true)
    (hb_lt : b < cfg.N)
    (hb_par : cfg.parent b = some ((a :: as).getLast (List.cons_ne_nil _ _)))
    (hb_sol : cfg.isSolid b = true)
    (hR : ∀ i (hi : i + 1 < (b :: bs).length),
      let x := (b :: bs)[i]
      let y := (b :: bs)[i + 1]
      y < cfg.N ∧ cfg.parent y = some x ∧ cfg.isSolid y = true)
    (hlast : ∀ c < cfg.N, cfg.parent c = some ((b :: bs).getLast (List.cons_ne_nil _ _)) →
      cfg.isSolid c = false) :
    IsMaximalSolidPath cfg ((a :: as) ++ (b :: bs)) := by
  have hLlen : 0 < (a :: as).length := by simp
  refine ⟨ha_lt, ha_ns, ?_, ?_⟩
  · intro i hi
    have hstep_app : ∀ (k : ℕ) (hk : k + 1 < ((a :: as) ++ (b :: bs)).length),
        ((a :: as) ++ (b :: bs))[k + 1] < cfg.N ∧
        cfg.parent ((a :: as) ++ (b :: bs))[k + 1] = some ((a :: as) ++ (b :: bs))[k] ∧
        cfg.isSolid ((a :: as) ++ (b :: bs))[k + 1] = true := by
      intro k hk
      by_cases h1 : k + 1 < (a :: as).length
      · have he1 : ((a :: as) ++ (b :: bs))[k] = (a :: as)[k] :=
          List.getElem_append_left (by omega)
        have he2 : ((a :: as) ++ (b :: bs))[k + 1] = (a :: as)[k + 1] :=
          List.getElem_append_left h1
        rw [he1, he2]; exact hL k h1
      · by_cases h2 : k + 1 = (a :: as).length
        · have he1 : ((a :: as) ++ (b :: bs))[k] = (a :: as).getLast (List.cons_ne_nil _ _) := by
            rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
            congr 1; omega
          have he2 : ((a :: as) ++ (b :: bs))[k + 1] = b := by
            rw [List.getElem_append_right (by omega)]
            have h0 : k + 1 - (a :: as).length = 0 := by omega
            simp only [h0, List.getElem_cons_zero]
          rw [he1, he2]; exact ⟨hb_lt, hb_par, hb_sol⟩
        · have hj : k - (a :: as).length + 1 < (b :: bs).length := by
            rw [List.length_append] at hk; omega
          have he1 : ((a :: as) ++ (b :: bs))[k] = (b :: bs)[k - (a :: as).length] :=
            List.getElem_append_right (by omega)
          have he2 : ((a :: as) ++ (b :: bs))[k + 1] = (b :: bs)[k - (a :: as).length + 1] := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          rw [he1, he2]; exact hR (k - (a :: as).length) hj
    exact hstep_app i hi
  · intro c hc hcp
    exact hlast c hc (by simpa [List.getLast_append_of_ne_nil] using hcp)

/-! ### `spliceCfg`, Well-Formedness, and Heavy-Light Step Bound -/

/-- `TreeConfig` obtained by splicing dashed edge `(p, vTop)` onto `p`'s solid path (head `pTop`),
detaching any previous solid child of `p`, and propagating `leafLbl := j_v` along `pTop ⇝ p`. -/
@[expose] noncomputable def spliceCfg (cfg : TreeConfig) (p pTop vTop j_v : ℕ) : TreeConfig :=
  { N := cfg.N
    parent := cfg.parent
    isSolid := fun w =>
      if w = vTop then true
      else if cfg.parent w = some p then false
      else cfg.isSolid w
    leafLbl := fun u => by
      classical
      exact if TreeAnc cfg.parent u p ∧ TreeAnc cfg.parent pTop u then j_v
        else cfg.leafLbl u }

@[simp] theorem spliceCfg_N (cfg : TreeConfig) (p pTop vTop j_v : ℕ) :
    (spliceCfg cfg p pTop vTop j_v).N = cfg.N := rfl

@[simp] theorem spliceCfg_parent (cfg : TreeConfig) (p pTop vTop j_v : ℕ) :
    (spliceCfg cfg p pTop vTop j_v).parent = cfg.parent := rfl

theorem spliceCfg_isSolid (cfg : TreeConfig) (p pTop vTop j_v w : ℕ) :
    (spliceCfg cfg p pTop vTop j_v).isSolid w =
      if w = vTop then true
      else if cfg.parent w = some p then false
      else cfg.isSolid w := rfl

theorem spliceCfg_leafLbl (cfg : TreeConfig) (p pTop vTop j_v u : ℕ)
    [Decidable (TreeAnc cfg.parent u p ∧ TreeAnc cfg.parent pTop u)] :
    (spliceCfg cfg p pTop vTop j_v).leafLbl u =
      if TreeAnc cfg.parent u p ∧ TreeAnc cfg.parent pTop u then j_v
      else cfg.leafLbl u := by
  unfold spliceCfg
  dsimp only
  split_ifs <;> rfl

theorem subSize_spliceCfg (cfg : TreeConfig) (p pTop vTop j_v w : ℕ) :
    subSize (spliceCfg cfg p pTop vTop j_v) w = subSize cfg w := rfl

theorem ancCount_spliceCfg (cfg : TreeConfig) (p pTop vTop j_v w : ℕ) :
    ancCount (spliceCfg cfg p pTop vTop j_v) w = ancCount cfg w := rfl

/-- Single-step heavy-light telescoping bound for `spliceCfg`:
`1 + (Ψ_HL(cfg') - Ψ_HL(cfg)) ≤ 2 * (log₂(subSize pTop) - log₂(subSize vTop))`! -/
theorem heavyDashedCount_spliceCfg_le {cfg : TreeConfig} (hWF : cfg.WF)
    {p pTop vTop j_v : ℕ} (hvTop_lt : vTop < cfg.N) (hvTop_par : cfg.parent vTop = some p)
    (hvTop_ns : cfg.isSolid vTop = false) (hpTop_anc : TreeAnc cfg.parent pTop p) :
    let cfg' := spliceCfg cfg p pTop vTop j_v
    (1 : ℝ) + ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤
      2 * (Real.logb 2 (subSize cfg pTop : ℝ) - Real.logb 2 (subSize cfg vTop : ℝ)) := by
  classical
  set cfg' := spliceCfg cfg p pTop vTop j_v
  have hp_lt : p < cfg.N := hWF.parent_lt vTop hvTop_lt p hvTop_par
  have hpTop_lt : pTop < cfg.N := hpTop_anc.lt_of_wf hWF hp_lt
  have hsub_v_pos : (0 : ℝ) < (subSize cfg vTop : ℝ) := by
    exact_mod_cast subSize_pos hvTop_lt
  have hsub_v_le_p : subSize cfg vTop < subSize cfg p := subSize_lt_parent hWF hvTop_lt hvTop_par
  have hsub_p_le_top : subSize cfg p ≤ subSize cfg pTop := subSize_le_of_anc hpTop_anc
  let H := (Finset.range cfg.N).filter (fun w =>
    cfg.isSolid w = false ∧ ∃ q, cfg.parent w = some q ∧ subSize cfg q < 2 * subSize cfg w)
  let H' := (Finset.range cfg'.N).filter (fun w =>
    cfg'.isSolid w = false ∧ ∃ q, cfg'.parent w = some q ∧ subSize cfg' q < 2 * subSize cfg' w)
  by_cases hheavy : subSize cfg p < 2 * subSize cfg vTop
  · have hvTop_inH : vTop ∈ H :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvTop_lt, hvTop_ns, p, hvTop_par, hheavy⟩
    have hH'_sub : H' ⊆ H.erase vTop := by
      intro w hw
      obtain ⟨hwlt, hws, q, hwp, hlt⟩ := Finset.mem_filter.mp hw
      have hw_lt' : w < cfg.N := Finset.mem_range.mp hwlt
      have hw_ne : w ≠ vTop := by
        intro hEq; subst w; simp [cfg', spliceCfg] at hws
      refine Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_filter.mpr ⟨hwlt, ?_, q, hwp, hlt⟩⟩
      cases hs : cfg.isSolid w with
      | false => rfl
      | true =>
        have hqp : cfg.parent w = some p := by
          simp only [cfg', spliceCfg, hw_ne, ↓reduceIte] at hws
          split_ifs at hws with h1
          · exact h1
          · rw [hs] at hws; simp at hws
        change cfg.parent w = some q at hwp
        rw [hqp] at hwp; cases Option.some.inj hwp
        rw [subSize_spliceCfg, subSize_spliceCfg] at hlt
        have hadd := subSize_add_lt_parent hWF hvTop_lt hw_lt' (Ne.symm hw_ne) hvTop_par hqp
        omega
    have hcard_le : heavyDashedCount cfg' + 1 ≤ heavyDashedCount cfg := by
      have h1 : H'.card ≤ (H.erase vTop).card := Finset.card_le_card hH'_sub
      have h2 := Finset.card_erase_add_one hvTop_inH
      change H'.card + 1 ≤ H.card
      omega
    have hlog_nn : 0 ≤ Real.logb 2 (subSize cfg pTop : ℝ) - Real.logb 2 (subSize cfg vTop : ℝ) := by
      have hle : Real.logb 2 (subSize cfg vTop : ℝ) ≤ Real.logb 2 (subSize cfg pTop : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hsub_v_pos
          (by exact_mod_cast (by omega : subSize cfg vTop ≤ subSize cfg pTop))
      linarith
    have hcast : (heavyDashedCount cfg' : ℝ) + 1 ≤ (heavyDashedCount cfg : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  · have hcard_le : heavyDashedCount cfg' ≤ heavyDashedCount cfg + 1 := by
      by_cases hex : ∃ r < cfg.N, cfg.parent r = some p ∧ cfg.isSolid r = true
      · obtain ⟨r, hr_lt, hr_par, hr_sol⟩ := hex
        have hH'_sub : H' ⊆ insert r H := by
          intro w hw
          obtain ⟨hwlt, hws, q, hwp, hlt⟩ := Finset.mem_filter.mp hw
          have hw_lt' : w < cfg.N := Finset.mem_range.mp hwlt
          have hw_ne : w ≠ vTop := by intro hEq; subst w; simp [cfg', spliceCfg] at hws
          by_cases hwr : w = r
          · exact Finset.mem_insert.mpr (Or.inl hwr)
          · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hwlt, ?_, q, hwp, hlt⟩))
            cases hs : cfg.isSolid w with
            | false => rfl
            | true =>
              simp only [cfg', spliceCfg, hw_ne, ↓reduceIte] at hws
              split_ifs at hws with h1
              · exact absurd
                  (hWF.solid_unique p hp_lt w hw_lt' r hr_lt h1 hr_par hs hr_sol) hwr
              · rw [hs] at hws; simp at hws
        exact (Finset.card_le_card hH'_sub).trans (Finset.card_insert_le _ _)
      · have hH'_sub : H' ⊆ H := by
          intro w hw
          obtain ⟨hwlt, hws, q, hwp, hlt⟩ := Finset.mem_filter.mp hw
          have hw_lt' : w < cfg.N := Finset.mem_range.mp hwlt
          have hw_ne : w ≠ vTop := by intro hEq; subst w; simp [cfg', spliceCfg] at hws
          refine Finset.mem_filter.mpr ⟨hwlt, ?_, q, hwp, hlt⟩
          cases hs : cfg.isSolid w with
          | false => rfl
          | true =>
            simp only [cfg', spliceCfg, hw_ne, ↓reduceIte] at hws
            split_ifs at hws with h1
            · exact absurd ⟨w, hw_lt', h1, hs⟩ hex
            · rw [hs] at hws; simp at hws
        exact (Finset.card_le_card hH'_sub).trans (Nat.le_succ _)
    have hlog_ge : 1 ≤ Real.logb 2 (subSize cfg pTop : ℝ) - Real.logb 2 (subSize cfg vTop : ℝ) := by
      have h2le : 2 * (subSize cfg vTop : ℝ) ≤ (subSize cfg pTop : ℝ) := by
        exact_mod_cast (by omega : 2 * subSize cfg vTop ≤ subSize cfg pTop)
      have h1 : Real.logb 2 (2 * (subSize cfg vTop : ℝ)) ≤ Real.logb 2 (subSize cfg pTop : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) h2le
      rw [Real.logb_mul (by norm_num) (ne_of_gt hsub_v_pos),
        Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hcast : (heavyDashedCount cfg' : ℝ) ≤ (heavyDashedCount cfg : ℝ) + 1 := by
      exact_mod_cast hcard_le
    linarith

private theorem wf_spliceCfg {cfg : TreeConfig} (hWF : cfg.WF)
    {p pTop vTop j_v : ℕ} {Lp : List ℕ}
    (hp_lt : p < cfg.N) (hvTop_lt : vTop < cfg.N) (hvTop_par : cfg.parent vTop = some p)
    (hvTop_lbl : cfg.leafLbl vTop = j_v) (hpTop_ns : cfg.isSolid pTop = false)
    (hpTop_anc_p : TreeAnc cfg.parent pTop p)
    (hLp_step : ∀ i (hi : i + 1 < (Lp ++ [p]).length),
      let a := (Lp ++ [p])[i]
      let b := (Lp ++ [p])[i + 1]
      b < cfg.N ∧ cfg.parent b = some a ∧ cfg.isSolid b = true)
    (hLp_head : (Lp ++ [p])[0]'(by simp) = pTop)
    (hLp_chain : ∀ u, u ∈ Lp ++ [p] ↔ TreeAnc cfg.parent u p ∧ TreeAnc cfg.parent pTop u) :
    (spliceCfg cfg p pTop vTop j_v).WF := by
  have hvTop_ne_0 : vTop ≠ 0 := by
    intro hEq; rw [hEq, hWF.parent_zero] at hvTop_par; simp at hvTop_par
  refine
    { root_pos := hWF.root_pos
      parent_zero := hWF.parent_zero
      parent_lt := hWF.parent_lt
      parent_some := hWF.parent_some
      exists_depth := hWF.exists_depth
      solid_root := by
        simp only [spliceCfg, Ne.symm hvTop_ne_0, ↓reduceIte, hWF.parent_zero, hWF.solid_root]
        rfl
      solid_unique := fun u hu w₁ hw1 w₂ hw2 hp1 hp2 hs1 hs2 => by
        simp only [spliceCfg] at hp1 hp2 hs1 hs2
        by_cases h1 : w₁ = vTop <;> by_cases h2 : w₂ = vTop
        · exact h1.trans h2.symm
        · subst w₁
          rw [hvTop_par] at hp1; cases Option.some.inj hp1
          simp only [h2, ↓reduceIte, hp2] at hs2; simp at hs2
        · subst w₂
          rw [hvTop_par] at hp2; cases Option.some.inj hp2
          simp only [h1, ↓reduceIte, hp1] at hs1; simp at hs1
        · simp only [h1, h2, ↓reduceIte] at hs1 hs2
          split_ifs at hs1
          split_ifs at hs2
          exact hWF.solid_unique u hu w₁ hw1 w₂ hw2 hp1 hp2 hs1 hs2
      leafLbl_solid := fun w hw q hq hs => by
        simp only [spliceCfg] at hq hs ⊢
        by_cases hwv : w = vTop
        · subst w
          rw [hvTop_par] at hq; cases Option.some.inj hq
          have hnot : ¬ (TreeAnc cfg.parent vTop p ∧ TreeAnc cfg.parent pTop vTop) := by
            rintro ⟨h1, _⟩
            obtain ⟨d, hd⟩ := hWF.exists_depth
            have := h1.depth_le hWF hd hp_lt; have := hd vTop hvTop_lt p hvTop_par; omega
          simp only [hnot, ↓reduceIte, TreeAnc.refl, hpTop_anc_p, and_self]
          exact hvTop_lbl
        · simp only [hwv, ↓reduceIte] at hs
          split_ifs at hs with hwp
          have hqp : q ≠ p := fun hEq => hwp (hEq ▸ hq)
          have hmem_iff : (TreeAnc cfg.parent w p ∧ TreeAnc cfg.parent pTop w) ↔
              (TreeAnc cfg.parent q p ∧ TreeAnc cfg.parent pTop q) := by
            rw [← hLp_chain w, ← hLp_chain q]
            constructor
            · intro hw_in
              have hw_ne_top : w ≠ pTop := by intro hEq; subst w; rw [hpTop_ns] at hs; simp at hs
              obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw_in
              cases i with
              | zero => rw [hLp_head] at hwi; exact absurd hwi.symm hw_ne_top
              | succ k =>
                have hs_k := hLp_step k hi
                dsimp only at hs_k
                rw [hwi, hq] at hs_k
                cases Option.some.inj hs_k.2.1
                exact List.getElem_mem (by omega)
            · intro hq_in
              obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hq_in
              have hi1 : i + 1 < (Lp ++ [p]).length := by
                have hlen : (Lp ++ [p]).length = Lp.length + 1 := by simp
                by_contra hge
                have hi_eq : i = Lp.length := by omega
                have hlast : (Lp ++ [p])[i] = p := by simp [hi_eq]
                exact hqp (hqi.symm.trans hlast)
              have hs_i := hLp_step i hi1
              dsimp only at hs_i
              rw [hqi] at hs_i
              have hw_eq := hWF.solid_unique q (hWF.parent_lt w hw q hq) w hw _
                hs_i.1 hq hs_i.2.1 hs hs_i.2.2
              rw [hw_eq]; exact List.getElem_mem hi1
          by_cases hm : TreeAnc cfg.parent w p ∧ TreeAnc cfg.parent pTop w
          · simp [hm, hmem_iff.mp hm]
          · simp [hm, mt hmem_iff.mpr hm, hWF.leafLbl_solid w hw q hq hs] }

private def SpliceCorePost (cfg cfg' : TreeConfig) (lct lct' : LCTState)
    (p pTop cur j_v : ℕ) : Prop :=
  LCTInvExcept cfg' lct' pTop ∧
  p ∈ auxRoots lct' ∧
  (getLCT lct'.nodes p).minNode = pTop ∧
  (getLCT lct'.nodes p).pathParent = (getLCT lct.nodes p).pathParent ∧
  (getLCT lct'.nodes p).leafLabel = j_v ∧
  (∀ r' ∈ auxRoots lct, r' ≠ p → r' ≠ cur →
    r' ∈ auxRoots lct' ∧
    (∀ u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')),
      getLCT lct'.nodes u = getLCT lct.nodes u) ∧
    toAuxTree lct'.nodes cfg.N (some r') = toAuxTree lct.nodes cfg.N (some r') ∧
    lct'.dashedLabel.getD (getLCT lct.nodes r').minNode none =
      lct.dashedLabel.getD (getLCT lct.nodes r').minNode none) ∧
  splayPotential cfg' lct' = splayPotential cfg lct

private theorem splice_spec_none {cfg : TreeConfig} {lct : LCTState} {p cur vTop j_v : ℕ}
    {Lp Rp : BinaryTree ℕ} {pRest cRest : List ℕ}
    (h : LCTInvExcept cfg lct vTop)
    (hp_rt : p ∈ auxRoots lct) (hcur_rt : cur ∈ auxRoots lct) (hp_ne_cur : p ≠ cur)
    (hp_lt : p < cfg.N) (hcur_lt : cur < cfg.N)
    (hcur_min : (getLCT lct.nodes cur).minNode = vTop)
    (htP_eq : toAuxTree lct.nodes cfg.N (some p) = .node p Lp Rp)
    (hro : (getLCT lct.nodes p).right = none)
    (hp_mn : (getLCT lct.nodes p).minNode = leftmost p Lp)
    (hLp_rep : RepresentsTree lct.nodes cfg.N (getLCT lct.nodes p).left Lp)
    (hRp_rep : RepresentsTree lct.nodes cfg.N (getLCT lct.nodes p).right Rp)
    (hLpap : ∀ lv, (getLCT lct.nodes p).left = some lv → (getLCT lct.nodes lv).auxParent = some p)
    (hRp_nil : inOrder Rp = [] → ∀ c < cfg.N, cfg.parent c = some p → cfg.isSolid c = false)
    (hLp_nd : (inOrder Lp).Nodup) (hp_notLp : p ∉ inOrder Lp)
    (htP_io : inOrder (toAuxTree lct.nodes cfg.N (some p)) = (getLCT lct.nodes p).minNode :: pRest)
    (htC_io : inOrder (toAuxTree lct.nodes cfg.N (some cur)) = vTop :: cRest)
    (hvTop_lt : vTop < cfg.N) (hvTop_ns : cfg.isSolid vTop = false)
    (hvTop_par : cfg.parent vTop = some p) (hvTop_ne_0 : vTop ≠ 0)
    (hpTop_anc_p : TreeAnc cfg.parent (getLCT lct.nodes p).minNode p)
    (hLp_chain : ∀ u, u ∈ inOrder Lp ++ [p] ↔
      TreeAnc cfg.parent u p ∧ TreeAnc cfg.parent (getLCT lct.nodes p).minNode u)
    (hWF' : (spliceCfg cfg p (getLCT lct.nodes p).minNode vTop j_v).WF)
    (hP_new : IsMaximalSolidPath (spliceCfg cfg p (getLCT lct.nodes p).minNode vTop j_v)
      (inOrder (.node p Lp (toAuxTree lct.nodes cfg.N (some cur))))) :
    let pTop := (getLCT lct.nodes p).minNode
    let dl1 := setOpt lct.dashedLabel vTop none
    let n2 := setLCT lct.nodes cur
      { getLCT lct.nodes cur with auxParent := some p, pathParent := none }
    let n3 := setLCT n2 p { getLCT n2 p with right := some cur, leafLabel := j_v }
    let lct' : LCTState := ⟨n3, dl1⟩
    let cfg' := spliceCfg cfg p pTop vTop j_v
    SpliceCorePost cfg cfg' lct lct' p pTop cur j_v := by
  classical
  set tP := toAuxTree lct.nodes cfg.N (some p)
  set tC := toAuxTree lct.nodes cfg.N (some cur)
  set pTop := (getLCT lct.nodes p).minNode
  set dl1 := setOpt lct.dashedLabel vTop none
  set n2 := setLCT lct.nodes cur
    { getLCT lct.nodes cur with auxParent := some p, pathParent := none }
  set n3 := setLCT n2 p { getLCT n2 p with right := some cur, leafLabel := j_v }
  set lct' : LCTState := ⟨n3, dl1⟩
  set cfg' := spliceCfg cfg p pTop vTop j_v
  obtain ⟨htP_rep, htP_P, hp_pp, _⟩ := h.aux_root_spec p hp_rt
  obtain ⟨htC_rep, htC_P, _, _⟩ := h.aux_root_spec cur hcur_rt
  have htC_nd : (inOrder tC).Nodup := htC_P.nodup h.wf
  have hdisj_PC := h.disjoint_auxTrees hp_rt hcur_rt hp_ne_cur
  have hvTop_inC : vTop ∈ inOrder tC := by rw [htC_io]; simp
  have hcur_notP : cur ∉ inOrder tP := fun hm => hdisj_PC cur hm (htC_rep.mem_of_root rfl)
  have hp_notC : p ∉ inOrder tC := fun hm => hdisj_PC p (htP_rep.mem_of_root rfl) hm
  have hcur_notLp : cur ∉ inOrder Lp := fun hm =>
    hcur_notP (by
      rw [htP_eq, inOrder_node]; exact List.mem_append_left _ (List.mem_append_left _ hm))
  have hRp_eq : Rp = .nil := by
    have := hRp_rep.rootKey_eq; rw [hro] at this; cases Rp <;> simp [rootKey] at this ⊢
  have hno_sc_p : ∀ c < cfg.N, cfg.parent c = some p → cfg.isSolid c = false :=
    hRp_nil (by simp [hRp_eq])
  have hsol_diff : ∀ w < cfg.N, w ≠ vTop → cfg'.isSolid w = cfg.isSolid w := by
    intro w hw hne
    simp only [cfg', spliceCfg, hne, ↓reduceIte]
    split_ifs with hp0
    · exact (hno_sc_p w hw hp0).symm
    · rfl
  have hn2_sz : n2.size = cfg.N := by rw [size_setLCT, h.nodes_size]
  have hn3_sz : n3.size = cfg.N := by rw [size_setLCT, hn2_sz]
  have hdl1_sz : dl1.size = cfg.N := by rw [size_setOpt, h.dashed_size]
  have hn3_p : getLCT n3 p = { getLCT lct.nodes p with right := some cur, leafLabel := j_v } := by
    rw [getLCT_setLCT_self (hn2_sz.symm ▸ hp_lt), getLCT_setLCT_ne hp_ne_cur]
  have hn3_cur : getLCT n3 cur =
      { getLCT lct.nodes cur with auxParent := some p, pathParent := none } := by
    rw [getLCT_setLCT_ne (Ne.symm hp_ne_cur), getLCT_setLCT_self (h.nodes_size.symm ▸ hcur_lt)]
  have hn3_other : ∀ u, u ≠ p → u ≠ cur → getLCT n3 u = getLCT lct.nodes u := fun u hup huc => by
    rw [getLCT_setLCT_ne hup, getLCT_setLCT_ne huc]
  have hroots_eq : auxRoots lct' = (auxRoots lct).erase cur := by
    ext u
    simp only [auxRoots_eq_filter, lct', hn3_sz, h.nodes_size, Finset.mem_filter, Finset.mem_range,
      Finset.mem_erase]
    constructor
    · rintro ⟨hu_lt, hu_ap⟩
      by_cases huc : u = cur
      · subst u; rw [hn3_cur] at hu_ap; simp at hu_ap
      · refine ⟨huc, hu_lt, ?_⟩
        by_cases hup : u = p
        · subst u; exact (Finset.mem_filter.mp hp_rt).2
        · rwa [hn3_other u hup huc] at hu_ap
    · rintro ⟨huc, hu_lt, hu_ap⟩
      refine ⟨hu_lt, ?_⟩
      by_cases hup : u = p
      · subst u; rw [hn3_p]; exact hu_ap
      · rw [hn3_other u hup huc]; exact hu_ap
  have hLp_rep' : RepresentsTree n3 cfg.N (getLCT n3 p).left Lp := by
    rw [hn3_p]
    exact hLp_rep.congr hLp_nd
      (fun u hu => by
        rw [hn3_other u (fun h => hp_notLp (h ▸ hu)) (fun h => hcur_notLp (h ▸ hu))]
        exact ⟨rfl, rfl, rfl⟩)
      (fun u hu _ => by
        rw [hn3_other u (fun h => hp_notLp (h ▸ hu)) (fun h => hcur_notLp (h ▸ hu))])
  have htC_rep' : RepresentsTree n3 cfg.N (getLCT n3 p).right tC := by
    rw [hn3_p]
    exact htC_rep.congr htC_nd
      (fun u hu => by
        by_cases huc : u = cur
        · subst u; rw [hn3_cur]; exact ⟨rfl, rfl, rfl⟩
        · rw [hn3_other u (fun h => hp_notC (h ▸ hu)) huc]; exact ⟨rfl, rfl, rfl⟩)
      (fun u hu hne => by
        have huc : u ≠ cur := fun h => hne (by rw [h])
        rw [hn3_other u (fun h => hp_notC (h ▸ hu)) huc])
  have hp_rep' : RepresentsTree n3 cfg.N (some p) (.node p Lp tC) := by
    refine ⟨rfl, hp_lt, by rw [hn3_p]; exact hp_mn, hLp_rep', htC_rep', ?_, ?_⟩
    · intro k hk
      rw [hn3_p] at hk
      have hkL : k ∈ inOrder Lp := hLp_rep.mem_of_root (hLp_rep.rootKey_eq.symm ▸ hk)
      rw [hn3_other k (fun h => hp_notLp (h ▸ hkL)) (fun h => hcur_notLp (h ▸ hkL))]
      exact hLpap k hk
    · intro k hk
      rw [hn3_p] at hk
      cases Option.some.inj hk
      rw [hn3_cur]
  have hlen_new : (inOrder (.node p Lp tC)).length ≤ cfg.N :=
    length_le_of_nodup_lt (hP_new.nodup hWF') (fun u hu => hP_new.mem_lt hu)
  have htoP' : toAuxTree n3 cfg.N (some p) = .node p Lp tC :=
    toAuxTree_eq_of_represents hp_rep' hlen_new
  have hother_nd : ∀ r' ∈ auxRoots lct, r' ≠ p → r' ≠ cur →
      ∀ u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')), getLCT n3 u = getLCT lct.nodes u := by
    intro r' hr' hneP hneC u hu
    apply hn3_other
    · intro hEq; subst u
      exact h.disjoint_auxTrees hp_rt hr' (Ne.symm hneP) p (htP_rep.mem_of_root rfl) hu
    · intro hEq; subst u
      exact h.disjoint_auxTrees hcur_rt hr' (Ne.symm hneC) cur (htC_rep.mem_of_root rfl) hu
  have hother_tr : ∀ r' ∈ auxRoots lct, r' ≠ p → r' ≠ cur →
      toAuxTree n3 cfg.N (some r') = toAuxTree lct.nodes cfg.N (some r') := by
    intro r' hr' hneP hneC
    have hsp' := h.aux_root_spec r' hr'
    have hnd' := hsp'.2.1.nodup h.wf
    have hrep' : RepresentsTree n3 cfg.N (some r') (toAuxTree lct.nodes cfg.N (some r')) :=
      hsp'.1.congr hnd'
        (fun u hu => by rw [hother_nd r' hr' hneP hneC u hu]; exact ⟨rfl, rfl, rfl⟩)
        (fun u hu _ => by rw [hother_nd r' hr' hneP hneC u hu])
    exact toAuxTree_eq_of_represents hrep'
      (length_le_of_nodup_lt hnd' (fun u hu => hsp'.2.1.mem_lt hu))
  have hInv' : LCTInvExcept cfg' lct' pTop :=
    { wf := hWF'
      nodes_size := hn3_sz
      dashed_size := hdl1_sz
      dashed_spec := fun w hw hw_ne_pTop => by
        by_cases hwv : w = vTop
        · subst w
          simp [lct', dl1, cfg', spliceCfg, getD_setOpt_self (h.dashed_size.symm ▸ hvTop_lt)]
        · rw [show lct'.dashedLabel = dl1 from rfl, getD_setOpt_ne hwv,
            h.dashed_spec w hw hwv, hsol_diff w hw hwv]
          dsimp only [cfg', spliceCfg]
          by_cases hcond : cfg.isSolid w ∨ cfg.parent w = none
          · simp [hcond]
          · push Not at hcond
            have hw_not_chain : ¬ (TreeAnc cfg.parent w p ∧ TreeAnc cfg.parent pTop w) := by
              rw [← hLp_chain w]; intro hmem
              have hw_inP : w ∈ pTop :: pRest := by
                rw [← htP_io]
                rw [htP_eq, inOrder_node]; exact List.mem_append_left _ hmem
              have hsol_w := (htP_io ▸ htP_P).isSolid_of_mem_ne_head hw_inP hw_ne_pTop
              rw [hsol_w] at hcond; simp at hcond
            simp [hcond.1, hcond.2, hw_not_chain]
      dashed_zero := by
        rw [show lct'.dashedLabel = dl1 from rfl, getD_setOpt_ne (Ne.symm hvTop_ne_0)]
        exact h.dashed_zero
      aux_root_spec := fun r' hr' => by
        rw [hroots_eq, Finset.mem_erase] at hr'
        obtain ⟨hr'C, hr'old⟩ := hr'
        by_cases hr'P : r' = p
        · subst r'
          dsimp only [lct', cfg', spliceCfg]
          rw [htoP']
          refine ⟨hp_rep', hP_new, ?_, ?_⟩
          · rw [hn3_p]; exact hp_pp
          · rw [hn3_p]; simp [pTop, hpTop_anc_p, TreeAnc.refl]
        · dsimp only [lct', cfg', spliceCfg]
          rw [hother_tr r' hr'old hr'P hr'C]
          have hsp' := h.aux_root_spec r' hr'old
          have hnd' := hsp'.2.1.nodup h.wf
          have hrep' : RepresentsTree n3 cfg.N (some r') (toAuxTree lct.nodes cfg.N (some r')) :=
            hsp'.1.congr hnd'
              (fun u hu => by rw [hother_nd r' hr'old hr'P hr'C u hu]; exact ⟨rfl, rfl, rfl⟩)
              (fun u hu _ => by rw [hother_nd r' hr'old hr'P hr'C u hu])
          have hP' : IsMaximalSolidPath cfg' (inOrder (toAuxTree lct.nodes cfg.N (some r'))) := by
            have hvTop_not : vTop ∉ inOrder (toAuxTree lct.nodes cfg.N (some r')) :=
              h.disjoint_auxTrees hcur_rt hr'old (Ne.symm hr'C) vTop hvTop_inC
            have hP_old := hsp'.2.1
            cases hio' : inOrder (toAuxTree lct.nodes cfg.N (some r')) with
            | nil => rw [hio'] at hP_old; exact False.elim hP_old
            | cons z zs =>
              rw [hio'] at hP_old hvTop_not
              obtain ⟨hz, hz_ns, hst, hla⟩ := hP_old
              refine ⟨hz, (hsol_diff z hz (fun hEq => hvTop_not (hEq ▸ by simp))).trans hz_ns,
                ?_, ?_⟩
              · intro i hi
                obtain ⟨hb, hp0, hs0⟩ := hst i hi
                have hne : (z :: zs)[i + 1] ≠ vTop := fun hEq =>
                  hvTop_not (hEq ▸ List.getElem_mem hi)
                exact ⟨hb, hp0, (hsol_diff _ hb hne).trans hs0⟩
              · intro c hc hcp
                change cfg.parent c = some _ at hcp
                have hc_ne : c ≠ vTop := by
                  intro hEq; subst c; rw [hvTop_par] at hcp
                  have hp_in : p ∈ z :: zs := Option.some.inj hcp ▸ List.getLast_mem _
                  exact h.disjoint_auxTrees hp_rt hr'old (Ne.symm hr'P) p
                    (htP_rep.mem_of_root rfl) (hio'.symm ▸ hp_in)
                exact (hsol_diff c hc hc_ne).trans (hla c hc hcp)
          have hr'_mn_not : ¬ (TreeAnc cfg.parent (getLCT lct.nodes r').minNode p ∧
              TreeAnc cfg.parent pTop (getLCT lct.nodes r').minNode) := by
            rw [← hLp_chain]
            intro hm
            obtain ⟨rest', hio'⟩ := h.minNode_eq_head hr'old
            exact h.disjoint_auxTrees hp_rt hr'old (Ne.symm hr'P) _
              (by change _ ∈ inOrder tP; rw [htP_eq, inOrder_node]; exact List.mem_append_left _ hm)
              (by rw [hio']; simp)
          rw [hother_nd r' hr'old hr'P hr'C r' (hsp'.1.mem_of_root rfl)]
          refine ⟨hrep', hP', hsp'.2.2.1, ?_⟩
          simp [hr'_mn_not, hsp'.2.2.2]
      cover := fun u hu => by
        obtain ⟨r', hr', hu_in⟩ := h.cover u hu
        by_cases hr'P : r' = p
        · subst r'
          refine ⟨p, by rw [hroots_eq]; exact Finset.mem_erase.mpr ⟨hp_ne_cur, hp_rt⟩, ?_⟩
          dsimp only [lct', cfg', spliceCfg]; rw [htoP', inOrder_node]
          change u ∈ inOrder tP at hu_in
          rw [htP_eq, hRp_eq, inOrder_node, inOrder_nil, List.append_nil] at hu_in
          exact List.mem_append_left _ hu_in
        · by_cases hr'C : r' = cur
          · subst r'
            refine ⟨p, by rw [hroots_eq]; exact Finset.mem_erase.mpr ⟨hp_ne_cur, hp_rt⟩, ?_⟩
            dsimp only [lct', cfg', spliceCfg]; rw [htoP', inOrder_node]
            exact List.mem_append_right _ hu_in
          · refine ⟨r', by rw [hroots_eq]; exact Finset.mem_erase.mpr ⟨hr'C, hr'⟩, ?_⟩
            dsimp only [lct', cfg', spliceCfg]; rw [hother_tr r' hr' hr'P hr'C]; exact hu_in }
  have hdw_ne : ∀ u, u ≠ p → dashedWeight cfg' u = dashedWeight cfg u := by
    intro u hup
    rw [dashedWeight_eq_one_add_sum, dashedWeight_eq_one_add_sum]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, cfg', spliceCfg]
    constructor
    · rintro ⟨hc, hp0, hs0⟩
      have hc_ne_v : c ≠ vTop := by intro hEq; subst c; simp at hs0
      have hcp_ne : cfg.parent c ≠ some p := by
        rw [hp0]; intro hEq; exact hup (Option.some.inj hEq)
      simp only [hc_ne_v, hcp_ne, ↓reduceIte] at hs0
      exact ⟨hc, hp0, hs0⟩
    · rintro ⟨hc, hp0, hs0⟩
      have hc_ne_v : c ≠ vTop := by
        intro hEq; subst c; rw [hvTop_par] at hp0; exact hup (Option.some.inj hp0).symm
      have hcp_ne : cfg.parent c ≠ some p := by
        rw [hp0]; intro hEq; exact hup (Option.some.inj hEq)
      simp only [hc_ne_v, hcp_ne, ↓reduceIte]
      exact ⟨hc, hp0, hs0⟩
  have hdw_p : dashedWeight cfg' p + (subSize cfg vTop : ℝ) = dashedWeight cfg p := by
    rw [dashedWeight_eq_one_add_sum, dashedWeight_eq_one_add_sum]
    let D := (Finset.range cfg.N).filter (fun c => cfg.parent c = some p ∧ cfg.isSolid c = false)
    let D' := (Finset.range cfg'.N).filter
      (fun c => cfg'.parent c = some p ∧ cfg'.isSolid c = false)
    have hv_inD : vTop ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvTop_lt, hvTop_par, hvTop_ns⟩
    have hD'_eq : D' = D.erase vTop := by
      ext c
      simp only [D', D, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      constructor
      · rintro ⟨hc, hp0, hs0⟩
        have hc_ne : c ≠ vTop := by intro hEq; subst c; simp [cfg', spliceCfg] at hs0
        exact ⟨hc_ne, hc, hp0, hno_sc_p c hc hp0⟩
      · rintro ⟨hc_ne, hc, hp0, _⟩
        exact ⟨hc, hp0, by simp [cfg', spliceCfg, hc_ne, hp0]⟩
    change (1 + ∑ c ∈ D', (subSize cfg' c : ℝ)) + (subSize cfg vTop : ℝ) =
      1 + ∑ c ∈ D, (subSize cfg c : ℝ)
    rw [hD'_eq]
    have hsum_er := Finset.add_sum_erase D (fun c => (subSize cfg c : ℝ)) hv_inD
    have : ∑ c ∈ D.erase vTop, (subSize cfg' c : ℝ) = ∑ c ∈ D.erase vTop, (subSize cfg c : ℝ) := rfl
    rw [this]; linarith
  have hsw_tC : subtreeWeight (dashedWeight cfg) tC = (subSize cfg vTop : ℝ) := by
    have := h.subtreeWeight_auxRoot hcur_rt
    rwa [hcur_min] at this
  have hpot_eq : splayPotential cfg' lct' = splayPotential cfg lct := by
    rw [splayPotential_eq_sum, splayPotential_eq_sum]
    have hp_in_er : p ∈ (auxRoots lct).erase cur := Finset.mem_erase.mpr ⟨hp_ne_cur, hp_rt⟩
    rw [hroots_eq]
    rw [← Finset.add_sum_erase ((auxRoots lct).erase cur)
      (fun r => potential (dashedWeight cfg') (toAuxTree lct'.nodes cfg'.N (some r))) hp_in_er]
    rw [← Finset.add_sum_erase (auxRoots lct)
      (fun r => potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r))) hcur_rt]
    rw [← Finset.add_sum_erase ((auxRoots lct).erase cur)
      (fun r => potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r))) hp_in_er]
    have hsum_other : ∑ r ∈ ((auxRoots lct).erase cur).erase p,
          potential (dashedWeight cfg') (toAuxTree lct'.nodes cfg'.N (some r)) =
        ∑ r ∈ ((auxRoots lct).erase cur).erase p,
          potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r)) := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      obtain ⟨hneP, hr1⟩ := Finset.mem_erase.mp hr
      obtain ⟨hneC, hro'⟩ := Finset.mem_erase.mp hr1
      dsimp only [lct', cfg', spliceCfg]
      rw [hother_tr r hro' hneP hneC]
      exact (potential_congr_weight _ (fun u hu =>
        hdw_ne u (fun hEq => h.disjoint_auxTrees hp_rt hro' (Ne.symm hneP) u
          (by subst u; exact htP_rep.mem_of_root rfl) hu))).2
    rw [hsum_other]
    dsimp only [lct']
    change potential (dashedWeight cfg') (toAuxTree n3 cfg.N (some p)) + _ =
      potential (dashedWeight cfg) tC + (potential (dashedWeight cfg) tP + _)
    rw [htoP', htP_eq, hRp_eq]
    have hLp_congr :=
      potential_congr_weight Lp (fun u hu => hdw_ne u (fun hEq => hp_notLp (hEq ▸ hu)))
    have htC_congr :=
      potential_congr_weight tC (fun u hu => hdw_ne u (fun hEq => hp_notC (hEq ▸ hu)))
    have hsw_p : subtreeWeight (dashedWeight cfg') (.node p Lp tC) =
        subtreeWeight (dashedWeight cfg) (.node p Lp .nil) := by
      simp only [subtreeWeight_node, subtreeWeight_nil, hLp_congr.1, htC_congr.1, hsw_tC]; linarith
    simp only [potential_node, potential_nil, nodeRank, hsw_p, hLp_congr.2, htC_congr.2]
    ring
  refine ⟨hInv', by rw [hroots_eq]; exact Finset.mem_erase.mpr ⟨hp_ne_cur, hp_rt⟩,
    by rw [hn3_p], by rw [hn3_p], by rw [hn3_p], ?_, hpot_eq⟩
  intro r' hr' hneP hneC
  have hr'_mn_ne : (getLCT lct.nodes r').minNode ≠ vTop := by
    obtain ⟨rest', hio'⟩ := h.minNode_eq_head hr'
    intro hEq
    exact h.disjoint_auxTrees hcur_rt hr' (Ne.symm hneC) vTop hvTop_inC
      (by rw [hio', hEq]; simp)
  refine ⟨by rw [hroots_eq]; exact Finset.mem_erase.mpr ⟨hneC, hr'⟩,
    hother_nd r' hr' hneP hneC, hother_tr r' hr' hneP hneC, ?_⟩
  exact getD_setOpt_ne hr'_mn_ne _

private theorem splice_spec_some {cfg : TreeConfig} {lct : LCTState} {p cur vTop j_v rp : ℕ}
    {Lp Rp : BinaryTree ℕ} {pRest cRest : List ℕ}
    (h : LCTInvExcept cfg lct vTop)
    (hp_rt : p ∈ auxRoots lct) (hcur_rt : cur ∈ auxRoots lct) (hp_ne_cur : p ≠ cur)
    (hp_lt : p < cfg.N) (hcur_lt : cur < cfg.N)
    (hcur_min : (getLCT lct.nodes cur).minNode = vTop)
    (htP_eq : toAuxTree lct.nodes cfg.N (some p) = .node p Lp Rp)
    (hro : (getLCT lct.nodes p).right = some rp)
    (hp_mn : (getLCT lct.nodes p).minNode = leftmost p Lp)
    (hLp_rep : RepresentsTree lct.nodes cfg.N (getLCT lct.nodes p).left Lp)
    (hRp_rep : RepresentsTree lct.nodes cfg.N (getLCT lct.nodes p).right Rp)
    (hLpap : ∀ lv, (getLCT lct.nodes p).left = some lv → (getLCT lct.nodes lv).auxParent = some p)
    (hRpap : ∀ rv, (getLCT lct.nodes p).right = some rv → (getLCT lct.nodes rv).auxParent = some p)
    (hRp_cons : ∀ rTop rRest, inOrder Rp = rTop :: rRest →
      rTop < cfg.N ∧ cfg.parent rTop = some p ∧ cfg.isSolid rTop = true ∧
      (∀ i (hi : i + 1 < (rTop :: rRest).length),
        let a := (rTop :: rRest)[i]
        let b := (rTop :: rRest)[i + 1]
        b < cfg.N ∧ cfg.parent b = some a ∧ cfg.isSolid b = true) ∧
      (∀ c < cfg.N, cfg.parent c = some ((rTop :: rRest).getLast (List.cons_ne_nil _ _)) →
        cfg.isSolid c = false))
    (hLp_nd : (inOrder Lp).Nodup) (hRp_nd : (inOrder Rp).Nodup)
    (hp_notLp : p ∉ inOrder Lp) (hp_notRp : p ∉ inOrder Rp)
    (hLpRp_disj : ∀ x ∈ inOrder Lp, x ∉ inOrder Rp)
    (htP_io : inOrder (toAuxTree lct.nodes cfg.N (some p)) = (getLCT lct.nodes p).minNode :: pRest)
    (htC_io : inOrder (toAuxTree lct.nodes cfg.N (some cur)) = vTop :: cRest)
    (hvTop_lt : vTop < cfg.N) (hvTop_ns : cfg.isSolid vTop = false)
    (hvTop_par : cfg.parent vTop = some p) (hvTop_ne_0 : vTop ≠ 0)
    (hpTop_anc_p : TreeAnc cfg.parent (getLCT lct.nodes p).minNode p)
    (hLp_chain : ∀ u, u ∈ inOrder Lp ++ [p] ↔
      TreeAnc cfg.parent u p ∧ TreeAnc cfg.parent (getLCT lct.nodes p).minNode u)
    (hWF' : (spliceCfg cfg p (getLCT lct.nodes p).minNode vTop j_v).WF)
    (hP_new : IsMaximalSolidPath (spliceCfg cfg p (getLCT lct.nodes p).minNode vTop j_v)
      (inOrder (.node p Lp (toAuxTree lct.nodes cfg.N (some cur))))) :
    let pTop := (getLCT lct.nodes p).minNode
    let j_p := (getLCT lct.nodes p).leafLabel
    let dl1 := setOpt lct.dashedLabel vTop none
    let rTop := (getLCT lct.nodes rp).minNode
    let n1 := setLCT lct.nodes rp
      { getLCT lct.nodes rp with auxParent := none, pathParent := some p, leafLabel := j_p }
    let dl2 := setOpt dl1 rTop (some j_p)
    let n2 := setLCT n1 cur { getLCT n1 cur with auxParent := some p, pathParent := none }
    let n3 := setLCT n2 p { getLCT n2 p with right := some cur, leafLabel := j_v }
    let lct' : LCTState := ⟨n3, dl2⟩
    let cfg' := spliceCfg cfg p pTop vTop j_v
    SpliceCorePost cfg cfg' lct lct' p pTop cur j_v := by
  classical
  set tP := toAuxTree lct.nodes cfg.N (some p)
  set tC := toAuxTree lct.nodes cfg.N (some cur)
  set pTop := (getLCT lct.nodes p).minNode
  set j_p := (getLCT lct.nodes p).leafLabel
  set dl1 := setOpt lct.dashedLabel vTop none
  set cfg' := spliceCfg cfg p pTop vTop j_v
  obtain ⟨htP_rep, htP_P, hp_pp, hp_lbl⟩ := h.aux_root_spec p hp_rt
  obtain ⟨htC_rep, htC_P, _, _⟩ := h.aux_root_spec cur hcur_rt
  have htC_nd : (inOrder tC).Nodup := htC_P.nodup h.wf
  have hdisj_PC := h.disjoint_auxTrees hp_rt hcur_rt hp_ne_cur
  have hvTop_inC : vTop ∈ inOrder tC := by rw [htC_io]; simp
  have hcur_notP : cur ∉ inOrder tP := fun hm => hdisj_PC cur hm (htC_rep.mem_of_root rfl)
  have hp_notC : p ∉ inOrder tC := fun hm => hdisj_PC p (htP_rep.mem_of_root rfl) hm
  have hvTop_notP : vTop ∉ inOrder tP := fun hm => hdisj_PC vTop hm hvTop_inC
  have hcur_notLp : cur ∉ inOrder Lp := fun hm =>
    hcur_notP (by
      rw [htP_eq, inOrder_node]; exact List.mem_append_left _ (List.mem_append_left _ hm))
  cases hRp_eq : Rp with
  | nil =>
    have := hRp_rep.rootKey_eq; rw [hro, hRp_eq] at this; simp [rootKey] at this
  | node b rL rR =>
    have hRp_rep2 : RepresentsTree lct.nodes cfg.N (some rp) (.node b rL rR) := by
      rw [← hro, ← hRp_eq]; exact hRp_rep
    rcases hRp_rep2 with ⟨rfl, hrp_lt, hrp_mn, hrL_rep, hrR_rep, hrLap, hrRap⟩
    have hrp_inRp : rp ∈ inOrder Rp := by rw [hRp_eq]; simp
    have hrp_ne_p : rp ≠ p := fun hEq => hp_notRp (hEq ▸ hrp_inRp)
    have hrp_notLp : rp ∉ inOrder Lp := fun hm => hLpRp_disj rp hm hrp_inRp
    have hrp_notC : rp ∉ inOrder tC := fun hm =>
      hdisj_PC rp (by
        change rp ∈ inOrder tP; rw [htP_eq, inOrder_node]
        exact List.mem_append_right _ hrp_inRp) hm
    have hrp_ne_cur : rp ≠ cur := fun hEq => hrp_notC (hEq ▸ htC_rep.mem_of_root rfl)
    have hrp_ap_p : (getLCT lct.nodes rp).auxParent = some p := hRpap rp hro
    obtain ⟨rRest, hRp_io⟩ := inOrder_eq_leftmost_cons rp rL rR
    set rTop := (getLCT lct.nodes rp).minNode
    have hRp_io' : inOrder Rp = rTop :: rRest := by rw [hRp_eq, hrp_mn]; exact hRp_io
    obtain ⟨hrTop_lt, hrTop_par, hrTop_sol, hrRest_step, hrRest_last⟩ :=
      hRp_cons rTop rRest hRp_io'
    have hrTop_inRp : rTop ∈ inOrder Rp := by rw [hRp_io']; simp
    have hrTop_ne_vTop : rTop ≠ vTop := fun hEq =>
      hdisj_PC rTop (by
        change rTop ∈ inOrder tP; rw [htP_eq, inOrder_node]
        exact List.mem_append_right _ hrTop_inRp)
        (hEq ▸ hvTop_inC)
    have hrTop_ne_0 : rTop ≠ 0 := by
      intro hEq; rw [hEq, h.wf.parent_zero] at hrTop_par; simp at hrTop_par
    have hrTop_lbl : cfg.leafLbl rTop = j_p := by
      rw [show j_p = (getLCT lct.nodes p).leafLabel from rfl, hp_lbl]
      exact (htP_io ▸ htP_P).leafLbl_eq h.wf
        (by
          rw [← htP_io, htP_eq, inOrder_node]
          exact List.mem_append_right _ hrTop_inRp)
    have hrTop_not_chain : ¬ (TreeAnc cfg.parent rTop p ∧ TreeAnc cfg.parent pTop rTop) := by
      rw [← hLp_chain]; intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hLpRp_disj rTop h1 hrTop_inRp
      · rw [List.mem_singleton.mp h2] at hrTop_inRp; exact hp_notRp hrTop_inRp
    have hsol_diff : ∀ w < cfg.N, w ≠ vTop → w ≠ rTop → cfg'.isSolid w = cfg.isSolid w := by
      intro w hw hneV hneR
      simp only [cfg', spliceCfg, hneV, ↓reduceIte]
      split_ifs with hp0
      · cases hs : cfg.isSolid w with
        | false => rfl
        | true =>
          exact absurd
            (h.wf.solid_unique p hp_lt w hw rTop hrTop_lt hp0 hrTop_par hs hrTop_sol) hneR
      · rfl
    set n1 := setLCT lct.nodes rp
      { getLCT lct.nodes rp with auxParent := none, pathParent := some p, leafLabel := j_p }
    set dl2 := setOpt dl1 rTop (some j_p)
    set n2 := setLCT n1 cur { getLCT n1 cur with auxParent := some p, pathParent := none }
    set n3 := setLCT n2 p { getLCT n2 p with right := some cur, leafLabel := j_v }
    set lct' : LCTState := ⟨n3, dl2⟩
    have hn1_sz : n1.size = cfg.N := by rw [size_setLCT, h.nodes_size]
    have hn2_sz : n2.size = cfg.N := by rw [size_setLCT, hn1_sz]
    have hn3_sz : n3.size = cfg.N := by rw [size_setLCT, hn2_sz]
    have hdl1_sz : dl1.size = cfg.N := by rw [size_setOpt, h.dashed_size]
    have hdl2_sz : dl2.size = cfg.N := by rw [size_setOpt, hdl1_sz]
    have hn3_p : getLCT n3 p =
        { getLCT lct.nodes p with right := some cur, leafLabel := j_v } := by
      rw [getLCT_setLCT_self (hn2_sz.symm ▸ hp_lt), getLCT_setLCT_ne hp_ne_cur,
        getLCT_setLCT_ne (Ne.symm hrp_ne_p)]
    have hn3_cur : getLCT n3 cur =
        { getLCT lct.nodes cur with auxParent := some p, pathParent := none } := by
      rw [getLCT_setLCT_ne (Ne.symm hp_ne_cur), getLCT_setLCT_self (hn1_sz.symm ▸ hcur_lt),
        getLCT_setLCT_ne (Ne.symm hrp_ne_cur)]
    have hn3_rp : getLCT n3 rp =
        { getLCT lct.nodes rp with auxParent := none, pathParent := some p, leafLabel := j_p } := by
      rw [getLCT_setLCT_ne hrp_ne_p, getLCT_setLCT_ne hrp_ne_cur,
        getLCT_setLCT_self (h.nodes_size.symm ▸ hrp_lt)]
    have hn3_other : ∀ u, u ≠ p → u ≠ cur → u ≠ rp → getLCT n3 u = getLCT lct.nodes u :=
      fun u hup huc hur => by
        rw [getLCT_setLCT_ne hup, getLCT_setLCT_ne huc, getLCT_setLCT_ne hur]
    have hroots_eq : auxRoots lct' = insert rp ((auxRoots lct).erase cur) := by
      ext u
      simp only [auxRoots_eq_filter, lct', hn3_sz, h.nodes_size, Finset.mem_filter,
        Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hu_lt, hu_ap⟩
        by_cases hur : u = rp
        · exact Or.inl hur
        · right
          by_cases huc : u = cur
          · subst u; rw [hn3_cur] at hu_ap; simp at hu_ap
          · refine ⟨huc, hu_lt, ?_⟩
            by_cases hup : u = p
            · subst u; exact (Finset.mem_filter.mp hp_rt).2
            · rwa [hn3_other u hup huc hur] at hu_ap
      · rintro (rfl | ⟨huc, hu_lt, hu_ap⟩)
        · exact ⟨hrp_lt, by rw [hn3_rp]⟩
        · refine ⟨hu_lt, ?_⟩
          by_cases hup : u = p
          · subst u; rw [hn3_p]; exact hu_ap
          · by_cases hur : u = rp
            · subst u; rw [hrp_ap_p] at hu_ap; simp at hu_ap
            · rw [hn3_other u hup huc hur]; exact hu_ap
    have hrp_not_er : rp ∉ (auxRoots lct).erase cur := by
      intro hm
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
      rw [hrp_ap_p] at this; simp at this
    have hLp_rep' : RepresentsTree n3 cfg.N (getLCT n3 p).left Lp := by
      rw [hn3_p]
      exact hLp_rep.congr hLp_nd
        (fun u hu => by
          rw [hn3_other u (fun h => hp_notLp (h ▸ hu)) (fun h => hcur_notLp (h ▸ hu))
            (fun h => hrp_notLp (h ▸ hu))]
          exact ⟨rfl, rfl, rfl⟩)
        (fun u hu _ => by
          rw [hn3_other u (fun h => hp_notLp (h ▸ hu)) (fun h => hcur_notLp (h ▸ hu))
            (fun h => hrp_notLp (h ▸ hu))])
    have htC_rep' : RepresentsTree n3 cfg.N (getLCT n3 p).right tC := by
      rw [hn3_p]
      exact htC_rep.congr htC_nd
        (fun u hu => by
          by_cases huc : u = cur
          · subst u; rw [hn3_cur]; exact ⟨rfl, rfl, rfl⟩
          · rw [hn3_other u (fun h => hp_notC (h ▸ hu)) huc (fun h => hrp_notC (h ▸ hu))]
            exact ⟨rfl, rfl, rfl⟩)
        (fun u hu hne => by
          have huc : u ≠ cur := fun h => hne (by rw [h])
          rw [hn3_other u (fun h => hp_notC (h ▸ hu)) huc (fun h => hrp_notC (h ▸ hu))])
    have hp_rep' : RepresentsTree n3 cfg.N (some p) (.node p Lp tC) := by
      refine ⟨rfl, hp_lt, by rw [hn3_p]; exact hp_mn, hLp_rep', htC_rep', ?_, ?_⟩
      · intro k hk
        rw [hn3_p] at hk
        have hkL : k ∈ inOrder Lp := hLp_rep.mem_of_root (hLp_rep.rootKey_eq.symm ▸ hk)
        rw [hn3_other k (fun h => hp_notLp (h ▸ hkL)) (fun h => hcur_notLp (h ▸ hkL))
          (fun h => hrp_notLp (h ▸ hkL))]
        exact hLpap k hk
      · intro k hk
        rw [hn3_p] at hk
        cases Option.some.inj hk
        rw [hn3_cur]
    have hrp_rep' : RepresentsTree n3 cfg.N (some rp) Rp := by
      rw [hRp_eq]
      have hsub : RepresentsTree lct.nodes cfg.N (some rp) (.node rp rL rR) := by
        rw [← hro, ← hRp_eq]; exact hRp_rep
      exact hsub.congr (hRp_eq ▸ hRp_nd)
        (fun u hu => by
          by_cases hur : u = rp
          · subst u; rw [hn3_rp]; exact ⟨rfl, rfl, rfl⟩
          · have huc : u ≠ cur := fun h => hcur_notP (by
              rw [htP_eq, inOrder_node]; exact List.mem_append_right _ (hRp_eq ▸ h ▸ hu))
            rw [hn3_other u (fun h => hp_notRp (hRp_eq ▸ h ▸ hu)) huc hur]; exact ⟨rfl, rfl, rfl⟩)
        (fun u hu hne => by
          have hur : u ≠ rp := fun h => hne (by simp [h])
          have huc : u ≠ cur := fun h => hcur_notP (by
            rw [htP_eq, inOrder_node]; exact List.mem_append_right _ (hRp_eq ▸ h ▸ hu))
          rw [hn3_other u (fun h => hp_notRp (hRp_eq ▸ h ▸ hu)) huc hur])
    have hlen_new : (inOrder (.node p Lp tC)).length ≤ cfg.N :=
      length_le_of_nodup_lt (hP_new.nodup hWF') (fun u hu => hP_new.mem_lt hu)
    have hlen_Rp : (inOrder Rp).length ≤ cfg.N :=
      length_le_of_nodup_lt hRp_nd (fun u hu => htP_P.mem_lt (by
        change u ∈ inOrder tP; rw [htP_eq, inOrder_node]; exact List.mem_append_right _ hu))
    have htoP' : toAuxTree n3 cfg.N (some p) = .node p Lp tC :=
      toAuxTree_eq_of_represents hp_rep' hlen_new
    have htoRP' : toAuxTree n3 cfg.N (some rp) = Rp :=
      toAuxTree_eq_of_represents hrp_rep' hlen_Rp
    have hP_Rp' : IsMaximalSolidPath cfg' (inOrder Rp) := by
      rw [hRp_io']
      refine ⟨hrTop_lt, by simp [cfg', spliceCfg, hrTop_ne_vTop, hrTop_par], ?_, ?_⟩
      · intro i hi
        obtain ⟨hb_lt, hbp, hbs⟩ := hrRest_step i hi
        have hb_inRp : (rTop :: rRest)[i + 1] ∈ inOrder Rp := by
          rw [hRp_io']; exact List.getElem_mem hi
        have hb_ne_v : (rTop :: rRest)[i + 1] ≠ vTop := fun hEq =>
          hvTop_notP (by
            rw [htP_eq, inOrder_node]; exact List.mem_append_right _ (hEq ▸ hb_inRp))
        have hb_ne_r : (rTop :: rRest)[i + 1] ≠ rTop := by
          have hnd := hRp_io' ▸ hRp_nd
          rw [List.nodup_iff_injective_getElem] at hnd
          intro hEq
          have : (⟨i + 1, hi⟩ : Fin (rTop :: rRest).length) = ⟨0, by simp⟩ := hnd hEq
          simp at this
        exact ⟨hb_lt, hbp, (hsol_diff _ hb_lt hb_ne_v hb_ne_r).trans hbs⟩
      · intro c hc hcp
        change cfg.parent c = some _ at hcp
        have hc_ne_v : c ≠ vTop := by
          intro hEq; subst c; rw [hvTop_par] at hcp
          exact hp_notRp (by rw [hRp_io', Option.some.inj hcp]; exact List.getLast_mem _)
        have hc_ns := hrRest_last c hc hcp
        simp only [cfg', spliceCfg, hc_ne_v, ↓reduceIte]; split_ifs <;> [rfl; exact hc_ns]
    have hother_nd : ∀ r' ∈ auxRoots lct, r' ≠ p → r' ≠ cur →
        ∀ u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')), getLCT n3 u = getLCT lct.nodes u := by
      intro r' hr' hneP hneC u hu
      apply hn3_other
      · intro hEq; subst u
        exact h.disjoint_auxTrees hp_rt hr' (Ne.symm hneP) p (htP_rep.mem_of_root rfl) hu
      · intro hEq; subst u
        exact h.disjoint_auxTrees hcur_rt hr' (Ne.symm hneC) cur (htC_rep.mem_of_root rfl) hu
      · intro hEq; subst u
        exact h.disjoint_auxTrees hp_rt hr' (Ne.symm hneP) rp (by
          change rp ∈ inOrder tP; rw [htP_eq, inOrder_node]
          exact List.mem_append_right _ hrp_inRp) hu
    have hother_tr : ∀ r' ∈ auxRoots lct, r' ≠ p → r' ≠ cur →
        toAuxTree n3 cfg.N (some r') = toAuxTree lct.nodes cfg.N (some r') := by
      intro r' hr' hneP hneC
      have hsp' := h.aux_root_spec r' hr'
      have hnd' := hsp'.2.1.nodup h.wf
      have hrep' : RepresentsTree n3 cfg.N (some r') (toAuxTree lct.nodes cfg.N (some r')) :=
        hsp'.1.congr hnd'
          (fun u hu => by rw [hother_nd r' hr' hneP hneC u hu]; exact ⟨rfl, rfl, rfl⟩)
          (fun u hu _ => by rw [hother_nd r' hr' hneP hneC u hu])
      exact toAuxTree_eq_of_represents hrep'
        (length_le_of_nodup_lt hnd' (fun u hu => hsp'.2.1.mem_lt hu))
    have hInv' : LCTInvExcept cfg' lct' pTop :=
      { wf := hWF'
        nodes_size := hn3_sz
        dashed_size := hdl2_sz
        dashed_spec := fun w hw hw_ne_pTop => by
          by_cases hwr : w = rTop
          · subst w
            rw [show lct'.dashedLabel = dl2 from rfl, getD_setOpt_self (hdl1_sz.symm ▸ hrTop_lt)]
            simp [cfg', spliceCfg, hrTop_ne_vTop, hrTop_par, hrTop_not_chain, hrTop_lbl]
          · rw [show lct'.dashedLabel = dl2 from rfl, getD_setOpt_ne hwr]
            by_cases hwv : w = vTop
            · subst w
              simp [dl1, cfg', spliceCfg, getD_setOpt_self (h.dashed_size.symm ▸ hvTop_lt)]
            · rw [getD_setOpt_ne hwv, h.dashed_spec w hw hwv, hsol_diff w hw hwv hwr]
              dsimp only [cfg', spliceCfg]
              by_cases hcond : cfg.isSolid w ∨ cfg.parent w = none
              · simp [hcond]
              · push Not at hcond
                have hw_not_chain : ¬ (TreeAnc cfg.parent w p ∧ TreeAnc cfg.parent pTop w) := by
                  rw [← hLp_chain w]; intro hmem
                  have hw_inP : w ∈ pTop :: pRest := by
                    rw [← htP_io, htP_eq, inOrder_node]; exact List.mem_append_left _ hmem
                  have hsol_w := (htP_io ▸ htP_P).isSolid_of_mem_ne_head hw_inP hw_ne_pTop
                  rw [hsol_w] at hcond; simp at hcond
                simp [hcond.1, hcond.2, hw_not_chain]
        dashed_zero := by
          rw [show lct'.dashedLabel = dl2 from rfl, getD_setOpt_ne (Ne.symm hrTop_ne_0),
            getD_setOpt_ne (Ne.symm hvTop_ne_0)]
          exact h.dashed_zero
        aux_root_spec := fun r' hr' => by
          rw [hroots_eq, Finset.mem_insert] at hr'
          rcases hr' with rfl | hr'er
          · dsimp only [lct', cfg', spliceCfg]
            rw [htoRP']
            refine ⟨hrp_rep', hP_Rp', ?_, ?_⟩
            · rw [hn3_rp]; exact hrTop_par.symm
            · rw [hn3_rp]; simp [rTop, hrTop_not_chain, hrTop_lbl]
          · obtain ⟨hr'C, hr'old⟩ := Finset.mem_erase.mp hr'er
            by_cases hr'P : r' = p
            · subst r'
              dsimp only [lct', cfg', spliceCfg]
              rw [htoP']
              refine ⟨hp_rep', hP_new, ?_, ?_⟩
              · rw [hn3_p]; exact hp_pp
              · rw [hn3_p]; simp [pTop, hpTop_anc_p, TreeAnc.refl]
            · dsimp only [lct', cfg', spliceCfg]
              rw [hother_tr r' hr'old hr'P hr'C]
              have hsp' := h.aux_root_spec r' hr'old
              have hnd' := hsp'.2.1.nodup h.wf
              have hrep' : RepresentsTree n3 cfg.N (some r')
                  (toAuxTree lct.nodes cfg.N (some r')) :=
                hsp'.1.congr hnd'
                  (fun u hu => by rw [hother_nd r' hr'old hr'P hr'C u hu]; exact ⟨rfl, rfl, rfl⟩)
                  (fun u hu _ => by rw [hother_nd r' hr'old hr'P hr'C u hu])
              have hP' :
                  IsMaximalSolidPath cfg' (inOrder (toAuxTree lct.nodes cfg.N (some r'))) := by
                have hvTop_not : vTop ∉ inOrder (toAuxTree lct.nodes cfg.N (some r')) :=
                  h.disjoint_auxTrees hcur_rt hr'old (Ne.symm hr'C) vTop hvTop_inC
                have hrTop_not : rTop ∉ inOrder (toAuxTree lct.nodes cfg.N (some r')) :=
                  h.disjoint_auxTrees hp_rt hr'old (Ne.symm hr'P) rTop (by
                    change rTop ∈ inOrder tP; rw [htP_eq, inOrder_node]
                    exact List.mem_append_right _ hrTop_inRp)
                have hP_old := hsp'.2.1
                cases hio' : inOrder (toAuxTree lct.nodes cfg.N (some r')) with
                | nil => rw [hio'] at hP_old; exact False.elim hP_old
                | cons z zs =>
                  rw [hio'] at hP_old hvTop_not hrTop_not
                  obtain ⟨hz, hz_ns, hst, hla⟩ := hP_old
                  refine ⟨hz, (hsol_diff z hz (fun hEq => hvTop_not (hEq ▸ by simp))
                    (fun hEq => hrTop_not (hEq ▸ by simp))).trans hz_ns, ?_, ?_⟩
                  · intro i hi
                    obtain ⟨hb, hp0, hs0⟩ := hst i hi
                    have hneV : (z :: zs)[i + 1] ≠ vTop := fun hEq =>
                      hvTop_not (hEq ▸ List.getElem_mem hi)
                    have hneR : (z :: zs)[i + 1] ≠ rTop := fun hEq =>
                      hrTop_not (hEq ▸ List.getElem_mem hi)
                    exact ⟨hb, hp0, (hsol_diff _ hb hneV hneR).trans hs0⟩
                  · intro c hc hcp
                    change cfg.parent c = some _ at hcp
                    have hc_ne_v : c ≠ vTop := by
                      intro hEq; subst c; rw [hvTop_par] at hcp
                      exact h.disjoint_auxTrees hp_rt hr'old (Ne.symm hr'P) p
                        (htP_rep.mem_of_root rfl)
                        (by rw [hio', Option.some.inj hcp]; exact List.getLast_mem _)
                    have hc_ns := hla c hc hcp
                    simp only [cfg', spliceCfg, hc_ne_v, ↓reduceIte]
                    split_ifs <;> [rfl; exact hc_ns]
              have hr'_mn_not : ¬ (TreeAnc cfg.parent (getLCT lct.nodes r').minNode p ∧
                  TreeAnc cfg.parent pTop (getLCT lct.nodes r').minNode) := by
                rw [← hLp_chain]; intro hm
                obtain ⟨rest', hio'⟩ := h.minNode_eq_head hr'old
                exact h.disjoint_auxTrees hp_rt hr'old (Ne.symm hr'P) _ (by
                    change _ ∈ inOrder tP; rw [htP_eq, inOrder_node]
                    exact List.mem_append_left _ hm)
                  (by rw [hio']; simp)
              rw [hother_nd r' hr'old hr'P hr'C r' (hsp'.1.mem_of_root rfl)]
              refine ⟨hrep', hP', hsp'.2.2.1, ?_⟩
              simp [hr'_mn_not, hsp'.2.2.2]
        cover := fun u hu => by
          obtain ⟨r', hr', hu_in⟩ := h.cover u hu
          by_cases hr'P : r' = p
          · subst r'
            change u ∈ inOrder tP at hu_in
            rw [htP_eq, inOrder_node] at hu_in
            rcases List.mem_append.mp hu_in with huL | huR
            · refine ⟨p, by
                rw [hroots_eq]
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp_ne_cur, hp_rt⟩), ?_⟩
              dsimp only [lct', cfg', spliceCfg]; rw [htoP', inOrder_node]
              exact List.mem_append_left _ huL
            · refine ⟨rp, by rw [hroots_eq]; exact Finset.mem_insert_self _ _, ?_⟩
              dsimp only [lct', cfg', spliceCfg]; rw [htoRP']; exact huR
          · by_cases hr'C : r' = cur
            · subst r'
              refine ⟨p, by
                rw [hroots_eq]
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp_ne_cur, hp_rt⟩), ?_⟩
              dsimp only [lct', cfg', spliceCfg]; rw [htoP', inOrder_node]
              exact List.mem_append_right _ hu_in
            · refine ⟨r', by
                rw [hroots_eq]
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hr'C, hr'⟩), ?_⟩
              dsimp only [lct', cfg', spliceCfg]; rw [hother_tr r' hr' hr'P hr'C]; exact hu_in }
    have hdw_ne : ∀ u, u ≠ p → dashedWeight cfg' u = dashedWeight cfg u := by
      intro u hup
      rw [dashedWeight_eq_one_add_sum, dashedWeight_eq_one_add_sum]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, cfg', spliceCfg]
      constructor
      · rintro ⟨hc, hp0, hs0⟩
        have hc_ne_v : c ≠ vTop := by intro hEq; subst c; simp at hs0
        have hcp_ne : cfg.parent c ≠ some p := by
          rw [hp0]; intro hEq; exact hup (Option.some.inj hEq)
        simp only [hc_ne_v, hcp_ne, ↓reduceIte] at hs0
        exact ⟨hc, hp0, hs0⟩
      · rintro ⟨hc, hp0, hs0⟩
        have hc_ne_v : c ≠ vTop := by
          intro hEq; subst c; rw [hvTop_par] at hp0; exact hup (Option.some.inj hp0).symm
        have hcp_ne : cfg.parent c ≠ some p := by
          rw [hp0]; intro hEq; exact hup (Option.some.inj hEq)
        simp only [hc_ne_v, hcp_ne, ↓reduceIte]
        exact ⟨hc, hp0, hs0⟩
    have hdw_p : dashedWeight cfg' p + (subSize cfg vTop : ℝ) =
        dashedWeight cfg p + (subSize cfg rTop : ℝ) := by
      rw [dashedWeight_eq_one_add_sum, dashedWeight_eq_one_add_sum]
      let D := (Finset.range cfg.N).filter (fun c => cfg.parent c = some p ∧ cfg.isSolid c = false)
      let D' := (Finset.range cfg'.N).filter
        (fun c => cfg'.parent c = some p ∧ cfg'.isSolid c = false)
      have hv_inD : vTop ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvTop_lt, hvTop_par, hvTop_ns⟩
      have hr_notD : rTop ∉ D := by
        intro hm; have := (Finset.mem_filter.mp hm).2.2; rw [hrTop_sol] at this; simp at this
      have hD'_eq : D' = insert rTop (D.erase vTop) := by
        ext c
        simp only [D', D, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hc, hp0, hs0⟩
          have hc_ne_v : c ≠ vTop := by intro hEq; subst c; simp [cfg', spliceCfg] at hs0
          by_cases hcr : c = rTop
          · exact Or.inl hcr
          · right; refine ⟨hc_ne_v, hc, hp0, ?_⟩
            cases hs : cfg.isSolid c with
            | false => rfl
            | true =>
              exact absurd
                (h.wf.solid_unique p hp_lt c hc rTop hrTop_lt hp0 hrTop_par hs hrTop_sol) hcr
        · rintro (rfl | ⟨hc_ne_v, hc, hp0, _⟩)
          · exact ⟨hrTop_lt, hrTop_par, by simp [cfg', spliceCfg, hrTop_ne_vTop, hrTop_par]⟩
          · exact ⟨hc, hp0, by simp [cfg', spliceCfg, hc_ne_v, hp0]⟩
      have hr_not_er : rTop ∉ D.erase vTop := fun hm => hr_notD (Finset.mem_erase.mp hm).2
      change (1 + ∑ c ∈ D', (subSize cfg' c : ℝ)) + (subSize cfg vTop : ℝ) =
        (1 + ∑ c ∈ D, (subSize cfg c : ℝ)) + (subSize cfg rTop : ℝ)
      rw [hD'_eq, Finset.sum_insert hr_not_er]
      have hsum_er := Finset.add_sum_erase D (fun c => (subSize cfg c : ℝ)) hv_inD
      have hsub_eq : ∑ c ∈ D.erase vTop, (subSize cfg' c : ℝ) =
          ∑ c ∈ D.erase vTop, (subSize cfg c : ℝ) := rfl
      rw [hsub_eq, subSize_spliceCfg]; linarith
    have hsw_tC : subtreeWeight (dashedWeight cfg) tC = (subSize cfg vTop : ℝ) := by
      have := h.subtreeWeight_auxRoot hcur_rt; rwa [hcur_min] at this
    have hsw_Rp : subtreeWeight (dashedWeight cfg) Rp = (subSize cfg rTop : ℝ) := by
      have h1 := (hRp_io' ▸ hP_Rp').sum_dashedWeight hWF'
      have h2 :=
        (potential_congr_weight Rp (fun x hx => hdw_ne x (fun hEq => hp_notRp (hEq ▸ hx)))).1
      rw [← h2, subtreeWeight_eq_sum_inOrder, hRp_io', h1]; rfl
    have hpot_eq : splayPotential cfg' lct' = splayPotential cfg lct := by
      rw [splayPotential_eq_sum, splayPotential_eq_sum]
      have hp_in_er : p ∈ (auxRoots lct).erase cur := Finset.mem_erase.mpr ⟨hp_ne_cur, hp_rt⟩
      rw [hroots_eq, Finset.sum_insert hrp_not_er]
      rw [← Finset.add_sum_erase ((auxRoots lct).erase cur)
        (fun r => potential (dashedWeight cfg') (toAuxTree lct'.nodes cfg'.N (some r))) hp_in_er]
      rw [← Finset.add_sum_erase (auxRoots lct)
        (fun r => potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r))) hcur_rt]
      rw [← Finset.add_sum_erase ((auxRoots lct).erase cur)
        (fun r => potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r))) hp_in_er]
      have hsum_other : ∑ r ∈ ((auxRoots lct).erase cur).erase p,
            potential (dashedWeight cfg') (toAuxTree lct'.nodes cfg'.N (some r)) =
          ∑ r ∈ ((auxRoots lct).erase cur).erase p,
            potential (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some r)) := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        obtain ⟨hneP, hr1⟩ := Finset.mem_erase.mp hr
        obtain ⟨hneC, hro'⟩ := Finset.mem_erase.mp hr1
        dsimp only [lct', cfg', spliceCfg]
        rw [hother_tr r hro' hneP hneC]
        exact (potential_congr_weight _ (fun u hu =>
          hdw_ne u (fun hEq => h.disjoint_auxTrees hp_rt hro' (Ne.symm hneP) u
            (by subst u; exact htP_rep.mem_of_root rfl) hu))).2
      rw [hsum_other]
      dsimp only [lct']
      change potential (dashedWeight cfg') (toAuxTree n3 cfg.N (some rp)) +
        (potential (dashedWeight cfg') (toAuxTree n3 cfg.N (some p)) + _) =
        potential (dashedWeight cfg) tC + (potential (dashedWeight cfg) tP + _)
      rw [htoRP', htoP', htP_eq]
      have hLp_congr :=
        potential_congr_weight Lp (fun u hu => hdw_ne u (fun hEq => hp_notLp (hEq ▸ hu)))
      have hRp_congr :=
        potential_congr_weight Rp (fun u hu => hdw_ne u (fun hEq => hp_notRp (hEq ▸ hu)))
      have htC_congr :=
        potential_congr_weight tC (fun u hu => hdw_ne u (fun hEq => hp_notC (hEq ▸ hu)))
      have hsw_p : subtreeWeight (dashedWeight cfg') (.node p Lp tC) =
          subtreeWeight (dashedWeight cfg) (.node p Lp Rp) := by
        simp only [subtreeWeight_node, hLp_congr.1, htC_congr.1, hsw_tC, hsw_Rp]; linarith
      simp only [potential_node, nodeRank, hsw_p, hLp_congr.2, hRp_congr.2, htC_congr.2]
      ring
    refine ⟨hInv', by
        rw [hroots_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp_ne_cur, hp_rt⟩),
      by rw [hn3_p], by rw [hn3_p], by rw [hn3_p], ?_, hpot_eq⟩
    intro r' hr' hneP hneC
    obtain ⟨rest', hio'⟩ := h.minNode_eq_head hr'
    have hr'_mn_ne_v : (getLCT lct.nodes r').minNode ≠ vTop := fun hEq =>
      h.disjoint_auxTrees hcur_rt hr' (Ne.symm hneC) vTop hvTop_inC (by rw [hio', hEq]; simp)
    have hr'_mn_ne_r : (getLCT lct.nodes r').minNode ≠ rTop := fun hEq =>
      h.disjoint_auxTrees hp_rt hr' (Ne.symm hneP) rTop (by
          change rTop ∈ inOrder tP; rw [htP_eq, inOrder_node]
          exact List.mem_append_right _ hrTop_inRp)
        (by rw [hio', hEq]; simp)
    refine ⟨by
        rw [hroots_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hneC, hr'⟩),
      hother_nd r' hr' hneP hneC, hother_tr r' hr' hneP hneC, ?_⟩
    rw [show lct'.dashedLabel = dl2 from rfl, getD_setOpt_ne hr'_mn_ne_r,
      getD_setOpt_ne hr'_mn_ne_v]

/-- Full specification of a single splice step in `exposeLoop`: preserves `LCTInvExcept` (shifting
the exempt active head from `vTop` to `pTop`), preserves `splayPotential` identically
(`ΔΦ_splay = 0`), preserves every third auxiliary root untouched, and satisfies the heavy-light
telescoping inequality. -/
theorem splice_spec {cfg : TreeConfig} {lct : LCTState} {p cur vTop j_v : ℕ}
    (h : LCTInvExcept cfg lct vTop)
    (hp_rt : p ∈ auxRoots lct) (hcur_rt : cur ∈ auxRoots lct) (hp_ne_cur : p ≠ cur)
    (hcur_pp : (getLCT lct.nodes cur).pathParent = some p)
    (hcur_min : (getLCT lct.nodes cur).minNode = vTop)
    (hcur_lbl : (getLCT lct.nodes cur).leafLabel = j_v) :
    let pnd := getLCT lct.nodes p
    let pTop := pnd.minNode
    let j_p := pnd.leafLabel
    let dl1 := setOpt lct.dashedLabel vTop none
    let res :=
      match pnd.right with
      | none => (lct.nodes, dl1)
      | some rp =>
        let rTop := (getLCT lct.nodes rp).minNode
        let n1' := setLCT lct.nodes rp
          { getLCT lct.nodes rp with auxParent := none, pathParent := some p, leafLabel := j_p }
        (n1', setOpt dl1 rTop (some j_p))
    let n2 := setLCT res.1 cur { getLCT res.1 cur with auxParent := some p, pathParent := none }
    let n3 := setLCT n2 p { getLCT n2 p with right := some cur, leafLabel := j_v }
    let lct' : LCTState := ⟨n3, res.2⟩
    let cfg' := spliceCfg cfg p pTop vTop j_v
    LCTInvExcept cfg' lct' pTop ∧
    j_p = cfg.leafLbl p ∧
    pTop < cfg.N ∧
    TreeAnc cfg.parent pTop p ∧
    p ∈ auxRoots lct' ∧
    (getLCT lct'.nodes p).minNode = pTop ∧
    (getLCT lct'.nodes p).pathParent = (getLCT lct.nodes p).pathParent ∧
    (getLCT lct'.nodes p).leafLabel = j_v ∧
    (∀ r' ∈ auxRoots lct, r' ≠ p → r' ≠ cur →
      r' ∈ auxRoots lct' ∧
      (∀ u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')),
        getLCT lct'.nodes u = getLCT lct.nodes u) ∧
      toAuxTree lct'.nodes cfg.N (some r') = toAuxTree lct.nodes cfg.N (some r') ∧
      lct'.dashedLabel.getD (getLCT lct.nodes r').minNode none =
        lct.dashedLabel.getD (getLCT lct.nodes r').minNode none) ∧
    splayPotential cfg' lct' = splayPotential cfg lct ∧
    (1 : ℝ) + ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤
      2 * (Real.logb 2 (subSize cfg pTop : ℝ) - Real.logb 2 (subSize cfg vTop : ℝ)) := by
  classical
  have hp_lt : p < cfg.N := by
    have := (Finset.mem_filter.mp hp_rt).1
    rw [h.nodes_size] at this; exact Finset.mem_range.mp this
  have hcur_lt : cur < cfg.N := by
    have := (Finset.mem_filter.mp hcur_rt).1
    rw [h.nodes_size] at this; exact Finset.mem_range.mp this
  obtain ⟨htP_rep, htP_P, hp_pp, hp_lbl⟩ := h.aux_root_spec p hp_rt
  obtain ⟨htC_rep, htC_P, hcur_pp_cfg, hcur_lbl_cfg⟩ := h.aux_root_spec cur hcur_rt
  set tP := toAuxTree lct.nodes cfg.N (some p)
  set tC := toAuxTree lct.nodes cfg.N (some cur)
  have htP_nd : (inOrder tP).Nodup := htP_P.nodup h.wf
  have htC_nd : (inOrder tC).Nodup := htC_P.nodup h.wf
  have hdisj_PC := h.disjoint_auxTrees hp_rt hcur_rt hp_ne_cur
  obtain ⟨cRest, htC_io⟩ := h.minNode_eq_head hcur_rt
  rw [hcur_min] at htC_io
  have hvTop_lt : vTop < cfg.N := htC_P.mem_lt (by rw [htC_io]; simp)
  have hvTop_ns : cfg.isSolid vTop = false := by rw [htC_io] at htC_P; exact htC_P.2.1
  have hvTop_par : cfg.parent vTop = some p := by rw [← hcur_min, ← hcur_pp_cfg, hcur_pp]
  have hvTop_lbl : cfg.leafLbl vTop = j_v := by rw [← hcur_min, ← hcur_lbl_cfg, hcur_lbl]
  have hvTop_ne_0 : vTop ≠ 0 := by
    intro hEq; rw [hEq, h.wf.parent_zero] at hvTop_par; simp at hvTop_par
  cases htP_eq : tP with
  | nil => rw [htP_eq] at htP_rep; exact False.elim htP_rep
  | node a Lp Rp =>
    have htP_rep2 : RepresentsTree lct.nodes cfg.N (some p) (.node a Lp Rp) := htP_eq ▸ htP_rep
    rcases htP_rep2 with ⟨rfl, _, hp_mn, hLp_rep, hRp_rep, hLpap, hRpap⟩
    have htP_P2 : IsMaximalSolidPath cfg (inOrder Lp ++ [p] ++ inOrder Rp) := by
      simpa only [htP_eq, inOrder_node] using htP_P
    obtain ⟨hLp_step, hRp_nil, hRp_cons⟩ := split_maximalSolidPath htP_P2
    obtain ⟨hLp_nd, hRp_nd, hp_notLp, hp_notRp, hLpRp_disj⟩ := nodup_inOrder_node (htP_eq ▸ htP_nd)
    set pTop := (getLCT lct.nodes p).minNode
    set j_p := (getLCT lct.nodes p).leafLabel
    obtain ⟨pRest, htP_io⟩ := h.minNode_eq_head hp_rt
    have hpTop_eq_lm : pTop = leftmost p Lp := hp_mn
    have hpTop_lt : pTop < cfg.N :=
      htP_P.mem_lt (by rw [htP_io]; simp [pTop])
    have hpTop_ns : cfg.isSolid pTop = false := by rw [htP_io] at htP_P; exact htP_P.2.1
    have hpTop_anc_p : TreeAnc cfg.parent pTop p :=
      (htP_io ▸ htP_P).anc_of_mem (by rw [← htP_io]; exact htP_rep.mem_of_root rfl)
    have hp_lbl_eq : j_p = cfg.leafLbl p := by
      rw [hp_lbl]
      exact ((htP_io ▸ htP_P).leafLbl_eq h.wf
        (by rw [← htP_io]; exact htP_rep.mem_of_root rfl)).symm
    obtain ⟨r0, hr0⟩ := inOrder_eq_leftmost_cons p Lp .nil
    have hLp_cons : inOrder Lp ++ [p] = pTop :: r0 := by
      rw [hpTop_eq_lm]; simpa [inOrder_node] using hr0
    have hLp_head : (inOrder Lp ++ [p])[0]'(by simp) = pTop := by simp [hLp_cons]
    have hLp_chain : ∀ u, u ∈ inOrder Lp ++ [p] ↔
        TreeAnc cfg.parent u p ∧ TreeAnc cfg.parent pTop u := by
      have hne : inOrder Lp ++ [p] ≠ [] := by simp
      have hhead : (inOrder Lp ++ [p]).head hne = pTop := by simp [hLp_cons]
      have hlast : (inOrder Lp ++ [p]).getLast hne = p := by simp
      intro u
      have hm := mem_chain_iff_anc_between h.wf hne
        (fun x hx => htP_P.mem_lt (by rw [htP_eq, inOrder_node]; exact List.mem_append_left _ hx))
        (fun i hi => (hLp_step i hi).2.1) u
      rw [hhead, hlast] at hm
      exact hm.trans and_comm
    set cfg' := spliceCfg cfg p pTop vTop j_v
    have hWF' : cfg'.WF :=
      wf_spliceCfg h.wf hp_lt hvTop_lt hvTop_par hvTop_lbl hpTop_ns hpTop_anc_p
        hLp_step hLp_head hLp_chain
    have hhl_bound :=
      heavyDashedCount_spliceCfg_le (j_v := j_v) h.wf hvTop_lt hvTop_par hvTop_ns hpTop_anc_p
    have hvTop_inC : vTop ∈ inOrder tC := by rw [htC_io]; simp
    have hp_notC : p ∉ inOrder tC := fun hm => hdisj_PC p (htP_rep.mem_of_root rfl) hm
    have hvTop_notP : vTop ∉ inOrder tP := fun hm => hdisj_PC vTop hm hvTop_inC
    have hP_new : IsMaximalSolidPath cfg' (inOrder (.node p Lp tC)) := by
      have hio_eq : inOrder (.node p Lp tC) = (pTop :: r0) ++ (vTop :: cRest) := by
        rw [inOrder_node, hLp_cons, htC_io]
      rw [hio_eq]
      apply isMaximalSolidPath_append (cfg := cfg') hpTop_lt
      · have hpTop_ne_vTop : pTop ≠ vTop := fun hEq =>
          hvTop_notP (by rw [← hEq, htP_io]; simp [pTop])
        have hpTop_par_ne : cfg.parent pTop ≠ some p := by
          intro hp0
          obtain ⟨d, hd⟩ := h.wf.exists_depth
          have := hpTop_anc_p.depth_le h.wf hd hp_lt; have := hd pTop hpTop_lt p hp0; omega
        simp [cfg', spliceCfg, hpTop_ne_vTop, hpTop_par_ne, hpTop_ns]
      · intro i hi
        have hi' : i + 1 < (inOrder Lp ++ [p]).length := by rwa [hLp_cons]
        obtain ⟨hb_lt, hbp, hbs⟩ := hLp_step i hi'
        have h1 : (pTop :: r0)[i] = (inOrder Lp ++ [p])[i] := by simp [hLp_cons]
        have h2 : (pTop :: r0)[i + 1] = (inOrder Lp ++ [p])[i + 1] := by simp [hLp_cons]
        rw [h1, h2]
        have hb_ne_v : (inOrder Lp ++ [p])[i + 1] ≠ vTop := fun hEq =>
          hvTop_notP (by
            rw [← hEq, htP_eq, inOrder_node]; exact List.mem_append_left _ (List.getElem_mem hi'))
        have hb_par_ne : cfg.parent (inOrder Lp ++ [p])[i + 1] ≠ some p := by
          rw [hbp]; intro hEq
          have ha_eq : (inOrder Lp ++ [p])[i] = p := Option.some.inj hEq
          have ha_inLp : (inOrder Lp ++ [p])[i] ∈ inOrder Lp := by
            have : i < (inOrder Lp).length := by simp at hi'; omega
            rw [List.getElem_append_left this]; exact List.getElem_mem this
          exact hp_notLp (ha_eq ▸ ha_inLp)
        exact ⟨hb_lt, hbp, by simp [cfg', spliceCfg, hb_ne_v, hb_par_ne, hbs]⟩
      · exact hvTop_lt
      · have hgl : (pTop :: r0).getLast (List.cons_ne_nil _ _) = p := by
          have : (inOrder Lp ++ [p]).getLast (by simp) = p := by simp
          simpa [hLp_cons] using this
        rw [hgl]; exact hvTop_par
      · simp [cfg', spliceCfg]
      · intro i hi
        have hstC := (htC_io ▸ htC_P).2.2.1 i hi
        dsimp only at hstC
        have hb_ne_v : (vTop :: cRest)[i + 1] ≠ vTop := by
          have hnd := htC_io ▸ htC_nd
          rw [List.nodup_iff_injective_getElem] at hnd
          intro hEq
          have : (⟨i + 1, hi⟩ : Fin (vTop :: cRest).length) = ⟨0, by simp⟩ := hnd hEq
          simp at this
        have hb_par_ne : cfg.parent (vTop :: cRest)[i + 1] ≠ some p := by
          rw [hstC.2.1]; intro hEq
          exact hp_notC (by rw [htC_io, ← Option.some.inj hEq]; exact List.getElem_mem (by omega))
        exact ⟨hstC.1, hstC.2.1, by simp only [cfg', spliceCfg, hb_ne_v, hb_par_ne, ↓reduceIte,
          hstC.2.2]⟩
      · intro c hc hcp
        change cfg.parent c = some _ at hcp
        have hc_ns := (htC_io ▸ htC_P).2.2.2 c hc hcp
        have hc_ne_v : c ≠ vTop := by
          intro hEq; subst c; rw [hvTop_par] at hcp
          exact hp_notC (by rw [htC_io, Option.some.inj hcp]; exact List.getLast_mem _)
        simp only [cfg', spliceCfg, hc_ne_v, ↓reduceIte]; split_ifs <;> [rfl; exact hc_ns]
    cases hro : (getLCT lct.nodes p).right with
    | none =>
      have hmain := splice_spec_none h hp_rt hcur_rt hp_ne_cur hp_lt hcur_lt hcur_min htP_eq hro
        hp_mn hLp_rep hRp_rep hLpap hRp_nil hLp_nd hp_notLp htP_io htC_io
        hvTop_lt hvTop_ns hvTop_par hvTop_ne_0 hpTop_anc_p hLp_chain hWF' hP_new
      dsimp only [SpliceCorePost] at hmain ⊢
      rw [hro]
      dsimp only
      exact ⟨hmain.1, hp_lbl_eq, hpTop_lt, hpTop_anc_p, hmain.2.1, hmain.2.2.1,
        hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2, hhl_bound⟩
    | some rp =>
      have hmain := splice_spec_some h hp_rt hcur_rt hp_ne_cur hp_lt hcur_lt hcur_min htP_eq hro
        hp_mn hLp_rep hRp_rep hLpap hRpap hRp_cons hLp_nd hRp_nd hp_notLp hp_notRp hLpRp_disj
        htP_io htC_io hvTop_lt hvTop_ns hvTop_par hvTop_ne_0 hpTop_anc_p hLp_chain hWF' hP_new
      dsimp only [SpliceCorePost] at hmain ⊢
      rw [hro]
      dsimp only
      exact ⟨hmain.1, hp_lbl_eq, hpTop_lt, hpTop_anc_p, hmain.2.1, hmain.2.2.1,
        hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2, hhl_bound⟩

end SpliceStep

end Papers.arxiv_2607_00612
