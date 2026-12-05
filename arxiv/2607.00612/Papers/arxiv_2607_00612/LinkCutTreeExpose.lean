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

public import Papers.arxiv_2607_00612.LinkCutTreeSplice

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup

/-!
# Sleator–Tarjan `expose` Correctness and `O(log N)` Amortized Analysis

Telescopes `detachRight_spec` and `splice_spec` along `exposeLoop` up to the root `0`, yielding
the complete functional specification and `O(log N)` amortized time and splice-count bounds for
`LCTState.expose`.

## Main definitions

* `Papers.arxiv_2607_00612.exposeFromCfg`: configuration after running `exposeLoop` to root `0`.
* `Papers.arxiv_2607_00612.exposeCfg`: represented-tree configuration after `expose v`.

## Main results

* `Papers.arxiv_2607_00612.exposeLoop_spec`: telescoped correctness and amortized bounds for
  `LCTState.exposeLoop`.
* `Papers.arxiv_2607_00612.LCTState.expose_spec`: full correctness and Sleator–Tarjan
  `O(log N)` amortized time and splice-count bounds for `LCTState.expose`.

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

section ExposeSpec

/-- Two ancestors of a common vertex `z < cfg.N` are comparable in `TreeAnc cfg.parent`. -/
theorem TreeAnc.linear_of_common_desc {cfg : TreeConfig} (hWF : cfg.WF) {u v z : ℕ}
    (hz : z < cfg.N) (h1 : TreeAnc cfg.parent u z) (h2 : TreeAnc cfg.parent v z) :
    TreeAnc cfg.parent v u ∨ (TreeAnc cfg.parent u v ∧ u ≠ v) := by
  obtain ⟨depth, hdep⟩ := hWF.exists_depth
  induction h1 with
  | refl => exact Or.inl h2
  | @step q b hbq hrest1 ih =>
    cases h2 with
    | refl =>
      have hu_ne : u ≠ v := by
        intro hEq; subst u
        have := hrest1.depth_le hWF hdep (hWF.parent_lt v hz q hbq)
        have := hdep v hz q hbq; omega
      exact Or.inr ⟨.step hbq hrest1, hu_ne⟩
    | step hbq' hrest2 =>
      rw [hbq] at hbq'; cases Option.some.inj hbq'
      exact ih (hWF.parent_lt b hz q hbq) hrest2

/-- In a maximal solid path `v₀ :: rest`, if `v ∈ v₀ :: rest`, then any vertex lying between `v₀`
and `v` in `TreeAnc cfg.parent` belongs to `v₀ :: rest`. -/
theorem IsMaximalSolidPath.mem_of_anc_between {cfg : TreeConfig} (hWF : cfg.WF)
    {v₀ : ℕ} {rest : List ℕ} (hP : IsMaximalSolidPath cfg (v₀ :: rest))
    {v w : ℕ} (hv_mem : v ∈ v₀ :: rest)
    (htw : TreeAnc cfg.parent v₀ w) (hwv : TreeAnc cfg.parent w v) :
    w ∈ v₀ :: rest := by
  obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp hv_mem
  have hne_tk : (v₀ :: rest).take (i + 1) ≠ [] := by simp
  have htk := mem_chain_iff_anc_between hWF hne_tk
    (fun x hx => hP.mem_lt (List.mem_of_mem_take hx))
    (fun j hj => by
      have hj' : j + 1 < (v₀ :: rest).length := by
        rw [List.length_take] at hj; omega
      simp only [List.getElem_take]; exact (hP.2.2.1 j hj').2.1) w
  have hhd : ((v₀ :: rest).take (i + 1)).head hne_tk = v₀ := by simp
  have hlst : ((v₀ :: rest).take (i + 1)).getLast hne_tk = v := by
    rw [List.getLast_eq_getElem, List.getElem_take]
    have hidx : ((v₀ :: rest).take (i + 1)).length - 1 = i := by
      rw [List.length_take]; omega
    simp only [hidx]; exact hvi
  rw [hhd, hlst] at htk
  exact List.mem_of_mem_take (htk.mpr ⟨htw, hwv⟩)

/-- Indices along a maximal solid path are ordered by `TreeAnc cfg.parent`. -/
theorem IsMaximalSolidPath.anc_of_idx_le {cfg : TreeConfig} {v₀ : ℕ} {rest : List ℕ}
    (hP : IsMaximalSolidPath cfg (v₀ :: rest)) {a b : ℕ}
    (ha : a < (v₀ :: rest).length) (hb : b < (v₀ :: rest).length) (hab : a ≤ b) :
    TreeAnc cfg.parent (v₀ :: rest)[a] (v₀ :: rest)[b] := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact .refl _
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; exact .refl _
    · exact .step (hP.2.2.1 k hb).2.1 (ih (by omega) (by omega))

/-! ### Step 3 of `expose`: `exposeFromCfg`, `exposeLoop_spec`, `exposeCfg`, and `expose_spec` -/

/-- `TreeConfig` obtained after running `exposeLoop` from solid-path head `vTop` up to root `0`
with propagated leaf label `j_v`. -/
@[expose] noncomputable def exposeFromCfg (cfg : TreeConfig) (vTop j_v : ℕ) : TreeConfig :=
  { N := cfg.N
    parent := cfg.parent
    isSolid := fun w => by
      classical
      exact
        if w = 0 then false
        else if TreeAnc cfg.parent w vTop then true
        else if ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q vTop ∧ q ≠ vTop then false
        else cfg.isSolid w
    leafLbl := fun u => by
      classical
      exact
        if TreeAnc cfg.parent u vTop ∧ u ≠ vTop then j_v
        else cfg.leafLbl u }

/-- One splice step `(p, vTop)` preserves `exposeFromCfg` identically on all `w < cfg.N`! -/
theorem exposeFromCfg_splice_congr {cfg : TreeConfig} (hWF : cfg.WF)
    {p pTop vTop j_v : ℕ} {P : List ℕ}
    (hvTop_lt : vTop < cfg.N) (hvTop_par : cfg.parent vTop = some p)
    (hP : IsMaximalSolidPath cfg P) (hp_mem : p ∈ P)
    (hpTop_head : P.head (by cases P <;> simp [IsMaximalSolidPath] at hP ⊢) = pTop) :
    let cfg1 := spliceCfg cfg p pTop vTop j_v
    ∀ w < cfg.N,
      (exposeFromCfg cfg1 pTop j_v).isSolid w = (exposeFromCfg cfg vTop j_v).isSolid w ∧
      (exposeFromCfg cfg1 pTop j_v).leafLbl w = (exposeFromCfg cfg vTop j_v).leafLbl w := by
  classical
  have hp_lt : p < cfg.N := hWF.parent_lt vTop hvTop_lt p hvTop_par
  obtain ⟨depth, hdep⟩ := hWF.exists_depth
  cases P with
  | nil => exact False.elim hP
  | cons a rest =>
    simp only [List.head_cons] at hpTop_head; subst a
    have hpTop_anc_p : TreeAnc cfg.parent pTop p := hP.anc_of_mem hp_mem
    have hpTop_anc_v : TreeAnc cfg.parent pTop vTop := hpTop_anc_p.trans (.step hvTop_par (.refl p))
    have hp_anc_v : TreeAnc cfg.parent p vTop := .step hvTop_par (.refl p)
    have hanc_split : ∀ w < cfg.N, TreeAnc cfg.parent w vTop ↔
        w = vTop ∨ (TreeAnc cfg.parent w p ∧ TreeAnc cfg.parent pTop w) ∨
        (TreeAnc cfg.parent w pTop ∧ w ≠ pTop) := by
      intro w hw
      constructor
      · intro hwv
        cases hwv with
        | refl => exact Or.inl rfl
        | step hp0 hrest =>
          rw [hvTop_par] at hp0; cases Option.some.inj hp0
          rcases hrest.linear_of_common_desc hWF hp_lt hpTop_anc_p with hge | hlt
          · exact Or.inr (Or.inl ⟨hrest, hge⟩)
          · exact Or.inr (Or.inr hlt)
      · rintro (hw_eq | ⟨hwp, _⟩ | ⟨hwt, _⟩)
        · rw [hw_eq]; exact .refl vTop
        · exact hwp.trans hp_anc_v
        · exact hwt.trans hpTop_anc_v
    have hbetween_mem : ∀ w, TreeAnc cfg.parent w p → TreeAnc cfg.parent pTop w →
        w ∈ pTop :: rest := fun w hwp htw => hP.mem_of_anc_between hWF hp_mem htw hwp
    dsimp only
    intro w hw
    constructor
    · -- `isSolid`
      simp only [exposeFromCfg, spliceCfg_isSolid, spliceCfg_parent]
      by_cases hw0 : w = 0
      · simp [hw0]
      · simp only [hw0, ↓reduceIte]
        by_cases hwt : TreeAnc cfg.parent w pTop
        · have hwv : TreeAnc cfg.parent w vTop := hwt.trans hpTop_anc_v
          simp [hwt, hwv]
        · simp only [hwt, ↓reduceIte]
          by_cases hq1 : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q pTop ∧ q ≠ pTop
          · rcases hq1 with ⟨q, hqw, hqt, hqne⟩
            have hq_lt := hWF.parent_lt w hw q hqw
            have hw_notv : ¬ TreeAnc cfg.parent w vTop := by
              intro hwv
              rcases (hanc_split w hw).mp hwv with rfl | ⟨hwp, htw⟩ | ⟨h1, _⟩
              · rw [hvTop_par] at hqw; cases Option.some.inj hqw
                have := hpTop_anc_p.depth_le hWF hdep hp_lt
                have := hqt.depth_lt_of_ne hWF hdep (hpTop_anc_p.lt_of_wf hWF hp_lt) hqne; omega
              · cases htw with
                | refl => exact hwt (.refl _)
                | step hqw' hrest_q =>
                  rw [hqw] at hqw'; cases Option.some.inj hqw'
                  exact hqne (hqt.antisymm hWF hq_lt (hpTop_anc_p.lt_of_wf hWF hp_lt) hrest_q)
              · exact hwt h1
            have hq2 : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q vTop ∧ q ≠ vTop := by
              refine ⟨q, hqw, hqt.trans hpTop_anc_v, fun hEq => ?_⟩
              subst q
              have := hpTop_anc_v.depth_le hWF hdep hvTop_lt
              have := hqt.depth_lt_of_ne hWF hdep (hpTop_anc_p.lt_of_wf hWF hp_lt) hqne; omega
            have hq1' : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q pTop ∧ q ≠ pTop :=
              ⟨q, hqw, hqt, hqne⟩
            simp [hq1', hw_notv, hq2]
          · simp only [hq1, ↓reduceIte]
            by_cases hwv_eq : w = vTop
            · subst w; simp [TreeAnc.refl]
            · simp only [hwv_eq, ↓reduceIte]
              by_cases hwp : cfg.parent w = some p
              · have hw_notv : ¬ TreeAnc cfg.parent w vTop := by
                  intro hwv
                  cases hwv with
                  | refl => exact hwv_eq rfl
                  | step hp0 hrest =>
                    rw [hvTop_par] at hp0; cases Option.some.inj hp0
                    have := hrest.depth_le hWF hdep hp_lt; have := hdep w hw p hwp; omega
                simp only [hwp, hw_notv, ↓reduceIte]
                have hp_ne_v : p ≠ vTop := fun hEq => by
                  have h1 := hdep vTop hvTop_lt p hvTop_par; rw [hEq] at h1; omega
                simp [hp_anc_v, hp_ne_v]
              · simp only [hwp, ↓reduceIte]
                by_cases hwv : TreeAnc cfg.parent w vTop
                · rcases (hanc_split w hw).mp hwv with rfl | ⟨hw_p, htw⟩ | ⟨h1, _⟩
                  · exact absurd rfl hwv_eq
                  · have hw_ne_top : w ≠ pTop := fun hEq => hwt (hEq ▸ .refl _)
                    have hsol := hP.isSolid_of_mem_ne_head (hbetween_mem w hw_p htw) hw_ne_top
                    simp [hwv, hsol]
                  · exact absurd h1 hwt
                · simp only [hwv, ↓reduceIte]
                  by_cases hq2 : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q vTop ∧ q ≠ vTop
                  · rcases hq2 with ⟨q, hqw, hqv, hqne_v⟩
                    have hq_lt := hWF.parent_lt w hw q hqw
                    rcases (hanc_split q hq_lt).mp hqv with rfl | ⟨hqp, htq⟩ | ⟨hqt, hqne_t⟩
                    · exact absurd rfl hqne_v
                    · have hq_ne_p : q ≠ p := fun hEq => hwp (hEq ▸ hqw)
                      have hq_in := hbetween_mem q hqp htq
                      obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hq_in
                      obtain ⟨ip, hip, hpi⟩ := List.mem_iff_getElem.mp hp_mem
                      have hi_lt_ip : i < ip := by
                        by_contra hge
                        have hp_anc_q : TreeAnc cfg.parent p q := by
                          have h := hP.anc_of_idx_le hip hi (by omega)
                          rwa [hpi, hqi] at h
                        exact hq_ne_p (hqp.antisymm hWF hq_lt hp_lt hp_anc_q)
                      have hnext := hP.2.2.1 i (by omega)
                      rw [hqi] at hnext
                      have hnext_anc_v : TreeAnc cfg.parent (pTop :: rest)[i + 1] vTop := by
                        have hnext_anc_p : TreeAnc cfg.parent (pTop :: rest)[i + 1] p := by
                          have h := hP.anc_of_idx_le (a := i + 1) (b := ip)
                            (by omega) hip (by omega)
                          rw [← hpi]; exact h
                        exact hnext_anc_p.trans hp_anc_v
                      have hsol_false : cfg.isSolid w = false := by
                        cases hs : cfg.isSolid w with
                        | false => rfl
                        | true =>
                          have heq := hWF.solid_unique q hq_lt w hw _
                            hnext.1 hqw hnext.2.1 hs hnext.2.2
                          exact absurd (heq ▸ hnext_anc_v) hwv
                      have hq2' : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q vTop ∧
                        q ≠ vTop :=
                        ⟨q, hqw, hqv, hqne_v⟩
                      simp [hq2', hsol_false]
                    · exact absurd ⟨q, hqw, hqt, hqne_t⟩ hq1
                  · simp [hq2]
    · -- `leafLbl`
      simp only [exposeFromCfg, spliceCfg_leafLbl, spliceCfg_parent]
      have hcond_iff : ((TreeAnc cfg.parent w pTop ∧ w ≠ pTop) ∨
            (TreeAnc cfg.parent w p ∧ TreeAnc cfg.parent pTop w)) ↔
          (TreeAnc cfg.parent w vTop ∧ w ≠ vTop) := by
        rw [hanc_split w hw]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨Or.inr (Or.inr ⟨h1, h2⟩), fun hEq => ?_⟩
            subst w
            have := hpTop_anc_v.depth_le hWF hdep hvTop_lt
            have := h1.depth_lt_of_ne hWF hdep (hpTop_anc_p.lt_of_wf hWF hp_lt) h2; omega
          · refine ⟨Or.inr (Or.inl ⟨h1, h2⟩), fun hEq => ?_⟩
            subst w
            have := h1.depth_le hWF hdep hp_lt; have := hdep vTop hvTop_lt p hvTop_par; omega
        · rintro ⟨h1 | h2 | h3, hne⟩
          · exact absurd h1 hne
          · exact Or.inr h2
          · exact Or.inl h3
      by_cases h1 : TreeAnc cfg.parent w pTop ∧ w ≠ pTop
      · simp [h1, hcond_iff.mp (Or.inl h1)]
      · by_cases h2 : TreeAnc cfg.parent w p ∧ TreeAnc cfg.parent pTop w
        · simp [h1, h2, hcond_iff.mp (Or.inr h2)]
        · have h3 : ¬ (TreeAnc cfg.parent w vTop ∧ w ≠ vTop) := fun h => by
            rcases hcond_iff.mpr h with ha | hb
            · exact h1 ha
            · exact h2 hb
          simp [h1, h2, h3]

/-- Specification and telescoped Sleator–Tarjan amortized bounds for `LCTState.exposeLoop`. -/
theorem exposeLoop_spec (j_v : ℕ) (fuel : ℕ) :
    ∀ {cfg : TreeConfig} {lct : LCTState} {cur vTop : ℕ} {acc : List (ℕ × ℕ)},
      LCTInvExcept cfg lct vTop →
      cur ∈ auxRoots lct →
      (getLCT lct.nodes cur).minNode = vTop →
      (getLCT lct.nodes cur).leafLabel = j_v →
      ancCount cfg vTop < fuel →
      let res := LCTState.exposeLoop j_v fuel lct cur acc
      let lct' := res.ret.1
      let edges := res.ret.2
      let cfg' := exposeFromCfg cfg vTop j_v
      ∃ newEdges : List (ℕ × ℕ),
        edges = newEdges ++ acc ∧
        LCTInv cfg' lct' ∧
        (∀ p j, (p, j) ∈ newEdges ↔
          ∃ c < cfg.N, cfg.parent c = some p ∧ cfg.isSolid c = false ∧
            TreeAnc cfg.parent c vTop ∧ j = cfg.leafLbl p) ∧
        (newEdges.map Prod.fst).Nodup ∧
        (∀ r' ∈ auxRoots lct, ¬ TreeAnc cfg.parent (getLCT lct.nodes r').minNode vTop →
          r' ∈ auxRoots lct' ∧
          (∀ u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')),
            getLCT lct'.nodes u = getLCT lct.nodes u) ∧
          toAuxTree lct'.nodes cfg.N (some r') = toAuxTree lct.nodes cfg.N (some r') ∧
          lct'.dashedLabel.getD (getLCT lct.nodes r').minNode none =
            lct.dashedLabel.getD (getLCT lct.nodes r').minNode none) ∧
        (newEdges.length : ℝ) + ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤
          2 * (Real.logb 2 (subSize cfg 0 : ℝ) - Real.logb 2 (subSize cfg vTop : ℝ)) ∧
        (res.time : ℝ) + 2 * (splayPotential cfg' lct' - splayPotential cfg lct) +
          5 * ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤
          16 * (Real.logb 2 (subSize cfg 0 : ℝ) - Real.logb 2 (subSize cfg vTop : ℝ)) := by
  classical
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro cfg lct cur vTop acc h hcur_rt hcur_min hcur_lbl hfuel
    obtain ⟨htC_rep, htC_P, hcur_pp_cfg, hcur_lbl_cfg⟩ := h.aux_root_spec cur hcur_rt
    obtain ⟨cRest, htC_io⟩ := h.minNode_eq_head hcur_rt
    rw [hcur_min] at htC_io
    have hvTop_lt : vTop < cfg.N := htC_P.mem_lt (by rw [htC_io]; simp)
    have hvTop_ns : cfg.isSolid vTop = false := by rw [htC_io] at htC_P; exact htC_P.2.1
    cases hpp : (getLCT lct.nodes cur).pathParent with
    | none =>
      have hvTop_par : cfg.parent vTop = none := by rw [← hcur_min, ← hcur_pp_cfg, hpp]
      have hvTop_zero : vTop = 0 := by
        by_contra hne
        have := h.wf.parent_some vTop hvTop_lt hne
        rw [hvTop_par] at this; simp at this
      have hsol_eq : ∀ w < cfg.N, cfg.isSolid w = (exposeFromCfg cfg 0 j_v).isSolid w := by
        intro w hw
        simp only [exposeFromCfg]
        by_cases hw0 : w = 0
        · subst w; exact h.wf.solid_root
        · simp only [hw0, ↓reduceIte]
          have hnot1 : ¬ TreeAnc cfg.parent w 0 := by
            intro h1
            have := h1.antisymm h.wf hw h.wf.root_pos (h.wf.anc_zero hw)
            exact hw0 this
          have hnot2 : ¬ ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q 0 ∧ q ≠ 0 := by
            rintro ⟨q, hqw, hq0, hqne⟩
            have hq_lt := h.wf.parent_lt w hw q hqw
            exact hqne (hq0.antisymm h.wf hq_lt h.wf.root_pos (h.wf.anc_zero hq_lt))
          simp [hnot1, hnot2]
      have hlbl_eq : ∀ w < cfg.N, cfg.leafLbl w = (exposeFromCfg cfg 0 j_v).leafLbl w := by
        intro w hw
        simp only [exposeFromCfg]
        have hnot : ¬ (TreeAnc cfg.parent w 0 ∧ w ≠ 0) := by
          rintro ⟨h1, h2⟩
          exact h2 (h1.antisymm h.wf hw h.wf.root_pos (h.wf.anc_zero hw))
        simp [hnot]
      dsimp only
      rw [hvTop_zero] at h ⊢
      refine ⟨[], by simp [LCTState.exposeLoop_succ_none hpp], ?_, ?_, by simp, ?_, ?_, ?_⟩
      · simpa [LCTState.exposeLoop_succ_none hpp] using
          h.toInv_of_zero.congr_same_parent (c₁ := cfg) (c₂ := exposeFromCfg cfg 0 j_v)
            rfl rfl hsol_eq hlbl_eq
      · intro p j
        simp only [List.not_mem_nil, false_iff, not_exists, not_and]
        intro c hc hcp _ hanc _
        have hc0 : c = 0 := hanc.antisymm h.wf hc h.wf.root_pos (h.wf.anc_zero hc)
        subst c; rw [h.wf.parent_zero] at hcp; simp at hcp
      · intro r' hr' _
        simp [LCTState.exposeLoop_succ_none hpp, hr']
      · rw [heavyDashedCount_congr_same_parent (c₁ := cfg) (c₂ := exposeFromCfg cfg 0 j_v)
          rfl rfl hsol_eq]
        simp
      · simp only [LCTState.exposeLoop_succ_none hpp, TimeM.ret_pure, TimeM.time_pure]
        rw [splayPotential_congr_same_parent (c₁ := cfg) (c₂ := exposeFromCfg cfg 0 j_v)
            rfl rfl hsol_eq,
          heavyDashedCount_congr_same_parent (c₁ := cfg) (c₂ := exposeFromCfg cfg 0 j_v)
            rfl rfl hsol_eq]
        simp
    | some p =>
      have hvTop_par : cfg.parent vTop = some p := by rw [← hcur_min, ← hcur_pp_cfg, hpp]
      have hp_lt : p < cfg.N := h.wf.parent_lt vTop hvTop_lt p hvTop_par
      -- Step A: splay `p`!
      have hsp := splay_spec_except h hp_lt
      generalize hsp_eq : LCTState.splay lct p = spRes at hsp
      set lct1 := spRes.ret
      obtain ⟨rOld, hrOld, lP, rP, ctxP, hplugP, hInv1, hdl1_eq, hp_rt1, hroots1, htoP1,
        hother1_nd, hother1_tr, hsp_bound⟩ := hsp
      have hcur_ne_rOld : cur ≠ rOld := by
        intro hEq; subst rOld
        have hp_inC : p ∈ inOrder (toAuxTree lct.nodes cfg.N (some cur)) := by
          rw [hplugP]; exact inOrder_plug_cons _ ctxP p (by simp)
        have hv_anc_p : TreeAnc cfg.parent vTop p :=
          (htC_io ▸ htC_P).anc_of_mem (by rwa [← htC_io])
        obtain ⟨d, hd⟩ := h.wf.exists_depth
        have := hv_anc_p.depth_le h.wf hd hp_lt
        have := hd vTop hvTop_lt p hvTop_par; omega
      have hcur_rt1 : cur ∈ auxRoots lct1 := by
        rw [hroots1]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcur_ne_rOld, hcur_rt⟩)
      have hp_ne_cur : p ≠ cur := by
        intro hEq; subst cur
        have hp_inOld : p ∈ inOrder (toAuxTree lct.nodes cfg.N (some rOld)) := by
          rw [hplugP]; exact inOrder_plug_cons _ ctxP p (by simp)
        exact h.disjoint_auxTrees hrOld hcur_rt (Ne.symm hcur_ne_rOld) p hp_inOld
          (htC_rep.mem_of_root rfl)
      have hcur_nd1 : getLCT lct1.nodes cur = getLCT lct.nodes cur :=
        hother1_nd cur hcur_rt hcur_ne_rOld cur (htC_rep.mem_of_root rfl)
      have hcur_pp1 : (getLCT lct1.nodes cur).pathParent = some p := by rw [hcur_nd1, hpp]
      have hcur_min1 : (getLCT lct1.nodes cur).minNode = vTop := by rw [hcur_nd1, hcur_min]
      have hcur_lbl1 : (getLCT lct1.nodes cur).leafLabel = j_v := by rw [hcur_nd1, hcur_lbl]
      -- Step B: splice `(p, cur)`!
      have hsplic := splice_spec hInv1 hp_rt1 hcur_rt1 hp_ne_cur hcur_pp1 hcur_min1 hcur_lbl1
      dsimp only at hsplic
      set pnd := getLCT lct1.nodes p
      set pTop := pnd.minNode
      set j_p := pnd.leafLabel
      set dl1 := setOpt lct1.dashedLabel vTop none
      set splRes := match pnd.right with
        | none => (lct1.nodes, dl1)
        | some rp =>
          let rTop := (getLCT lct1.nodes rp).minNode
          let n1' := setLCT lct1.nodes rp
            { getLCT lct1.nodes rp with auxParent := none, pathParent := some p, leafLabel := j_p }
          (n1', setOpt dl1 rTop (some j_p))
      set n2 := setLCT splRes.1 cur { getLCT splRes.1 cur with auxParent := some p, pathParent :=
        none }
      set n3 := setLCT n2 p { getLCT n2 p with right := some cur, leafLabel := j_v }
      set lct2 : LCTState := ⟨n3, splRes.2⟩
      set cfg1 := spliceCfg cfg p pTop vTop j_v
      obtain ⟨hInv2, hjp_eq, hpTop_lt, hpTop_anc_p, hp_rt2, hp_min2, hp_pp2, hp_lbl2,
        hother2, hpot2_eq, hhl2_bound⟩ := hsplic
      -- Relate `pTop` to `rOld.minNode`!
      have hpTop_eq_rOld : pTop = (getLCT lct.nodes rOld).minNode := by
        obtain ⟨r1, hr1⟩ := hInv1.minNode_eq_head hp_rt1
        obtain ⟨r0, hr0⟩ := h.minNode_eq_head hrOld
        have hio_eq : inOrder (toAuxTree lct1.nodes cfg.N (some p)) =
            inOrder (toAuxTree lct.nodes cfg.N (some rOld)) := by
          rw [htoP1, inOrder_splayUp, hplugP]
        rw [hr1, hr0] at hio_eq
        exact List.cons.inj hio_eq |>.1
      -- Splay Access-Lemma log bound: `nodeRank rOld - nodeRank (.node p lP rP) ≤ log₂(subSize
      -- pTop) - log₂(subSize vTop)`!
      have hsp_log : (spRes.time : ℝ) + 2 * (splayPotential cfg lct1 - splayPotential cfg lct) ≤
          6 * (Real.logb 2 (subSize cfg pTop : ℝ) - Real.logb 2 (subSize cfg vTop : ℝ)) + 4 := by
        have hrk_top : nodeRank (dashedWeight cfg) (toAuxTree lct.nodes cfg.N (some rOld)) =
            Real.logb 2 (subSize cfg pTop : ℝ) := by
          unfold nodeRank; rw [h.subtreeWeight_auxRoot hrOld, hpTop_eq_rOld]
        have hrk_bot : Real.logb 2 (subSize cfg vTop : ℝ) ≤
            nodeRank (dashedWeight cfg) (.node p lP rP) := by
          unfold nodeRank
          apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast subSize_pos hvTop_lt)
          have h1 : (subSize cfg vTop : ℝ) ≤ dashedWeight cfg p :=
            subSize_le_dashedWeight_of_dashed_child hvTop_lt hvTop_par hvTop_ns
          have h2 : dashedWeight cfg p ≤ subtreeWeight (dashedWeight cfg) (.node p lP rP) := by
            simp only [subtreeWeight_node]
            have hl := subtreeWeight_nonneg (fun x => (dashedWeight_pos cfg x).le) lP
            have hr := subtreeWeight_nonneg (fun x => (dashedWeight_pos cfg x).le) rP
            linarith
          linarith
        linarith
      -- Strictly decreasing `ancCount`:
      have hpTop_anc_v : TreeAnc cfg.parent pTop vTop :=
        hpTop_anc_p.trans (.step hvTop_par (.refl p))
      have hpTop_ne_v : pTop ≠ vTop := by
        intro hEq
        obtain ⟨d, hd⟩ := h.wf.exists_depth
        have h1 := hpTop_anc_p.depth_le h.wf hd hp_lt
        have h2 := hd vTop hvTop_lt p hvTop_par
        rw [hEq] at h1; omega
      have hfuel1 : ancCount cfg1 pTop < fuel := by
        rw [ancCount_spliceCfg]
        have := ancCount_lt_of_anc_ne h.wf hvTop_lt hpTop_anc_v hpTop_ne_v
        omega
      -- Step C: IH on `exposeLoop j_v fuel lct2 p ((p, j_p) :: acc)`!
      have hih := ih (lct := lct2) (acc := (p, j_p) :: acc) hInv2 hp_rt2 hp_min2 hp_lbl2 hfuel1
      generalize hrec_eq : LCTState.exposeLoop j_v fuel lct2 p ((p, j_p) :: acc) = recRes at hih
      obtain ⟨newEdges1, hedges1, hInv3, hmem1, hnd1, hother3, hcnt1, htime1⟩ := hih
      -- `exposeFromCfg cfg1 pTop j_v` agrees with `exposeFromCfg cfg vTop j_v` on all `w < cfg.N`!
      have hP_p := (hInv1.aux_root_spec p hp_rt1).2.1
      obtain ⟨pRest1, hp_io1⟩ := hInv1.minNode_eq_head hp_rt1
      have hcongr := exposeFromCfg_splice_congr (j_v := j_v) h.wf hvTop_lt hvTop_par (hp_io1 ▸ hP_p)
        (hp_io1 ▸ (hInv1.aux_root_spec p hp_rt1).1.mem_of_root rfl) rfl
      have hsol_cf : ∀ w < cfg.N,
          (exposeFromCfg cfg1 pTop j_v).isSolid w = (exposeFromCfg cfg vTop j_v).isSolid w :=
        fun w hw => (hcongr w hw).1
      have hlbl_cf : ∀ w < cfg.N,
          (exposeFromCfg cfg1 pTop j_v).leafLbl w = (exposeFromCfg cfg vTop j_v).leafLbl w :=
        fun w hw => (hcongr w hw).2
      have hcur_min1' : (getLCT spRes.ret.nodes cur).minNode = vTop := hcur_min1
      have hres_ret : (LCTState.exposeLoop j_v (fuel + 1) lct cur acc).ret = recRes.ret := by
        rw [LCTState.exposeLoop_succ_some hpp]
        simp only [TimeM.ret_bind, hsp_eq, hcur_min1']
        change (LCTState.exposeLoop j_v fuel lct2 p ((p, j_p) :: acc)).ret = recRes.ret
        rw [hrec_eq]
      have hres_time : (LCTState.exposeLoop j_v (fuel + 1) lct cur acc).time =
          spRes.time + 1 + recRes.time := by
        rw [LCTState.exposeLoop_succ_some hpp]
        simp only [TimeM.time_bind, TimeM.time_tick, hsp_eq, hcur_min1']
        change spRes.time + (1 + (LCTState.exposeLoop j_v fuel lct2 p ((p, j_p) :: acc)).time) = _
        rw [hrec_eq]; omega
      dsimp only
      refine ⟨newEdges1 ++ [(p, j_p)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hres_ret, hedges1]; simp [List.append_assoc]
      · rw [hres_ret]
        exact hInv3.congr_same_parent (c₁ := exposeFromCfg cfg1 pTop j_v)
          (c₂ := exposeFromCfg cfg vTop j_v) rfl rfl hsol_cf hlbl_cf
      · -- Exact membership characterization of `newEdges1 ++ [(p, j_p)]`!
        intro q j
        rw [List.mem_append, List.mem_singleton, hmem1]
        obtain ⟨d, hd⟩ := h.wf.exists_depth
        constructor
        · rintro (⟨c, hc, hcp, hcs1, hanc_c, rfl⟩ | hEq)
          · change cfg.parent c = some q at hcp
            have hc_ne_v : c ≠ vTop := by
              intro hE; subst c
              have := hanc_c.depth_le h.wf hd hpTop_lt
              have := hpTop_anc_v.depth_lt_of_ne h.wf hd hvTop_lt hpTop_ne_v; omega
            have hcp_ne : cfg.parent c ≠ some p := by
              intro hE; rw [hE] at hcp; cases Option.some.inj hcp
              have := hanc_c.depth_le h.wf hd hpTop_lt
              have := hpTop_anc_p.depth_le h.wf hd hp_lt
              have := hd c hc p hE; omega
            have hcs : cfg.isSolid c = false := by
              simp only [cfg1, spliceCfg_isSolid, hc_ne_v, hcp_ne, ↓reduceIte] at hcs1; exact hcs1
            have hq_not_between : ¬ (TreeAnc cfg.parent q p ∧ TreeAnc cfg.parent pTop q) := by
              rintro ⟨_, htq⟩
              have := htq.depth_le h.wf hd (h.wf.parent_lt c hc q hcp)
              have := hd c hc q hcp
              have := hanc_c.depth_le h.wf hd hpTop_lt; omega
            refine ⟨c, hc, hcp, hcs, hanc_c.trans hpTop_anc_v, ?_⟩
            simp [cfg1, spliceCfg_leafLbl, hq_not_between]
          · cases hEq
            exact ⟨vTop, hvTop_lt, hvTop_par, hvTop_ns, .refl vTop, hjp_eq⟩
        · rintro ⟨c, hc, hcp, hcs, hanc_cv, rfl⟩
          by_cases hcv : c = vTop
          · subst c; rw [hvTop_par] at hcp; cases Option.some.inj hcp
            exact Or.inr (Prod.ext rfl hjp_eq.symm)
          · left
            -- Since `c ≠ vTop` and `cfg.isSolid c = false` and `TreeAnc c vTop`, `c` must satisfy
            -- `TreeAnc c pTop`!
            have hanc_cp : TreeAnc cfg.parent c p := by
              cases hanc_cv with
              | refl => exact absurd rfl hcv
              | step hp0 hrest => rw [hvTop_par] at hp0; cases Option.some.inj hp0; exact hrest
            have hanc_ctop : TreeAnc cfg.parent c pTop := by
              rcases hanc_cp.linear_of_common_desc h.wf hp_lt hpTop_anc_p with htc | ⟨h1, _⟩
              · by_cases hct : c = pTop
                · exact hct ▸ .refl _
                · exfalso
                  have hp_mem1 : p ∈ pTop :: pRest1 := by
                    rw [← hp_io1]; exact (hInv1.aux_root_spec p hp_rt1).1.mem_of_root rfl
                  have hc_mem := (hp_io1 ▸ hP_p).mem_of_anc_between h.wf hp_mem1 htc hanc_cp
                  have hsol_c := (hp_io1 ▸ hP_p).isSolid_of_mem_ne_head hc_mem hct
                  rw [hsol_c] at hcs; simp at hcs
              · exact h1
            have hcp_ne : cfg.parent c ≠ some p := by
              intro hE
              have := hanc_ctop.depth_le h.wf hd hpTop_lt
              have := hpTop_anc_p.depth_le h.wf hd hp_lt
              have := hd c hc p hE; omega
            have hq_not_between : ¬ (TreeAnc cfg.parent q p ∧ TreeAnc cfg.parent pTop q) := by
              rintro ⟨_, htq⟩
              have := htq.depth_le h.wf hd (h.wf.parent_lt c hc q hcp)
              have := hd c hc q hcp
              have := hanc_ctop.depth_le h.wf hd hpTop_lt; omega
            refine ⟨c, hc, hcp, ?_, hanc_ctop, ?_⟩
            · simp [cfg1, spliceCfg_isSolid, hcv, hcp_ne, hcs]
            · simp [cfg1, spliceCfg_leafLbl, hq_not_between]
      · -- `Nodup` on `Prod.fst`:
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnd1, List.nodup_singleton p, ?_⟩
        intro q hq x hx
        rw [List.mem_singleton.mp hx]
        intro hEq; subst q
        obtain ⟨⟨p', j'⟩, hmem, hp'_eq⟩ := List.mem_map.mp hq
        dsimp only at hp'_eq; subst hp'_eq
        obtain ⟨c, hc, hcp, _, hanc_c, _⟩ := (hmem1 p' j').mp hmem
        obtain ⟨d, hd⟩ := h.wf.exists_depth
        have h1 := hanc_c.depth_le h.wf hd hpTop_lt
        have h2 := hpTop_anc_p.depth_le h.wf hd hp_lt
        have h3 := hd c hc p' hcp; omega
      · -- Untouched auxiliary roots whose `minNode` is NOT an ancestor of `vTop`:
        intro r' hr' hnotAnc
        have hr'_ne_rOld : r' ≠ rOld := by
          intro hEq; subst r'
          rw [← hpTop_eq_rOld] at hnotAnc; exact hnotAnc hpTop_anc_v
        have hr'_ne_cur : r' ≠ cur := by
          intro hEq; subst r'
          rw [hcur_min] at hnotAnc; exact hnotAnc (.refl vTop)
        have hr'_rt1 : r' ∈ auxRoots lct1 := by
          rw [hroots1]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hr'_ne_rOld, hr'⟩)
        have hr'_ne_p : r' ≠ p := by
          intro hEq; subst r'
          have hp_in := (h.aux_root_spec p hr').1.mem_of_root rfl
          have hp_inOld : p ∈ inOrder (toAuxTree lct.nodes cfg.N (some rOld)) := by
            rw [hplugP]; exact inOrder_plug_cons _ ctxP p (by simp)
          exact h.disjoint_auxTrees hrOld hr' (Ne.symm hr'_ne_rOld) p hp_inOld hp_in
        have hr'_nd1 : ∀ u ∈ inOrder (toAuxTree lct.nodes cfg.N (some r')),
            getLCT lct1.nodes u = getLCT lct.nodes u := hother1_nd r' hr' hr'_ne_rOld
        have hr'_tr1 : toAuxTree lct1.nodes cfg.N (some r') =
            toAuxTree lct.nodes cfg.N (some r') := hother1_tr r' hr' hr'_ne_rOld
        obtain ⟨hr'_rt2, hr'_nd2, hr'_tr2, hr'_dl2⟩ := hother2 r' hr'_rt1 hr'_ne_p hr'_ne_cur
        have hr'_mn1 : (getLCT lct1.nodes r').minNode = (getLCT lct.nodes r').minNode := by
          rw [hr'_nd1 r' ((h.aux_root_spec r' hr').1.mem_of_root rfl)]
        have hr'_mem1 : r' ∈ inOrder (toAuxTree spRes.ret.nodes cfg.N (some r')) := by
          change r' ∈ inOrder (toAuxTree lct1.nodes cfg.N (some r'))
          rw [hr'_tr1]; exact (h.aux_root_spec r' hr').1.mem_of_root rfl
        have hr'_mn2 : (getLCT lct2.nodes r').minNode = (getLCT lct.nodes r').minNode := by
          have hnd2_r' := hr'_nd2 r' hr'_mem1
          change getLCT lct2.nodes r' = getLCT lct1.nodes r' at hnd2_r'
          rw [hnd2_r', hr'_mn1]
        have hr'_notAnc1 : ¬ TreeAnc cfg1.parent (getLCT lct2.nodes r').minNode pTop := by
          rw [hr'_mn2]
          intro h1; exact hnotAnc (h1.trans hpTop_anc_v)
        obtain ⟨hr'_rt3, hr'_nd3, hr'_tr3, hr'_dl3⟩ := hother3 r' hr'_rt2 hr'_notAnc1
        rw [hres_ret]
        refine ⟨hr'_rt3, fun u hu => ?_, ?_, ?_⟩
        · have hu1 : u ∈ inOrder (toAuxTree spRes.ret.nodes cfg.N (some r')) :=
            hr'_tr1.symm ▸ hu
          have hu2 : u ∈ inOrder (toAuxTree lct2.nodes cfg1.N (some r')) :=
            hr'_tr2.symm ▸ hu1
          exact (hr'_nd3 u hu2).trans ((hr'_nd2 u hu1).trans (hr'_nd1 u hu))
        · exact hr'_tr3.trans (hr'_tr2.trans hr'_tr1)
        · have hdl3' : recRes.ret.1.dashedLabel.getD (getLCT lct.nodes r').minNode none =
              lct2.dashedLabel.getD (getLCT lct.nodes r').minNode none := by
            rw [← hr'_mn2]; exact hr'_dl3
          have hdl2' : lct2.dashedLabel.getD (getLCT lct.nodes r').minNode none =
              lct1.dashedLabel.getD (getLCT lct.nodes r').minNode none := by
            rw [← hr'_mn1]; exact hr'_dl2
          rw [hdl3', hdl2', hdl1_eq]
      · -- Telescoped splice count bound:
        rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        rw [← heavyDashedCount_congr_same_parent (c₁ := exposeFromCfg cfg1 pTop j_v)
          (c₂ := exposeFromCfg cfg vTop j_v) rfl rfl hsol_cf]
        rw [subSize_spliceCfg, subSize_spliceCfg] at hcnt1
        linarith
      · -- Telescoped amortized time bound!
        rw [hres_ret, hres_time]
        rw [← splayPotential_congr_same_parent (c₁ := exposeFromCfg cfg1 pTop j_v)
            (c₂ := exposeFromCfg cfg vTop j_v) rfl rfl hsol_cf,
          ← heavyDashedCount_congr_same_parent (c₁ := exposeFromCfg cfg1 pTop j_v)
            (c₂ := exposeFromCfg cfg vTop j_v) rfl rfl hsol_cf]
        rw [subSize_spliceCfg, subSize_spliceCfg] at htime1
        have hcast : ((spRes.time + 1 + recRes.time : ℕ) : ℝ) =
            (spRes.time : ℝ) + 1 + (recRes.time : ℝ) := by push_cast; ring
        have hpot2_eq' : splayPotential cfg1 lct2 = splayPotential cfg lct1 := hpot2_eq
        rw [hcast]
        linarith

/-- Exact `TreeConfig` resulting from `LCTState.expose lct v`:
1. Every edge along the root-to-`v` path `0 ⇝ v` is solid (`isSolid w = true` for `w ≠ 0` with
   `TreeAnc cfg.parent w v`);
2. Every edge hanging off `0 ⇝ v` (including any former solid child of `v`) is dashed;
3. Every vertex on `0 ⇝ v` carries `leafLbl = cfg.leafLbl v`; all other edges and labels are
   unchanged. -/
@[expose] noncomputable def exposeCfg (cfg : TreeConfig) (v : ℕ) : TreeConfig :=
  { N := cfg.N
    parent := cfg.parent
    isSolid := fun w => by
      classical
      exact
        if w = 0 then false
        else if TreeAnc cfg.parent w v then true
        else if ∃ p, cfg.parent w = some p ∧ TreeAnc cfg.parent p v then false
        else cfg.isSolid w
    leafLbl := fun u => by
      classical
      exact
        if TreeAnc cfg.parent u v then cfg.leafLbl v
        else cfg.leafLbl u }

@[simp] theorem exposeCfg_N (cfg : TreeConfig) (v : ℕ) : (exposeCfg cfg v).N = cfg.N := rfl

@[simp] theorem exposeCfg_parent (cfg : TreeConfig) (v : ℕ) :
    (exposeCfg cfg v).parent = cfg.parent := rfl

theorem exposeCfg_isSolid (cfg : TreeConfig) (v w : ℕ)
    [Decidable (TreeAnc cfg.parent w v)]
    [Decidable (∃ p, cfg.parent w = some p ∧ TreeAnc cfg.parent p v)] :
    (exposeCfg cfg v).isSolid w =
      if w = 0 then false
      else if TreeAnc cfg.parent w v then true
      else if ∃ p, cfg.parent w = some p ∧ TreeAnc cfg.parent p v then false
      else cfg.isSolid w := by
  unfold exposeCfg
  dsimp only
  split_ifs <;> rfl

theorem exposeCfg_leafLbl (cfg : TreeConfig) (v u : ℕ)
    [Decidable (TreeAnc cfg.parent u v)] :
    (exposeCfg cfg v).leafLbl u =
      if TreeAnc cfg.parent u v then cfg.leafLbl v
      else cfg.leafLbl u := by
  unfold exposeCfg
  dsimp only
  split_ifs <;> rfl

theorem exposeFrom_detachRight_congr {cfg : TreeConfig} (hWF : cfg.WF) {v vTop : ℕ} {P : List ℕ}
    (hv_lt : v < cfg.N) (hP : IsMaximalSolidPath cfg P) (hv_mem : v ∈ P)
    (hvTop_head : P.head (by cases P <;> simp [IsMaximalSolidPath] at hP ⊢) = vTop) :
    ∀ w < cfg.N,
      (exposeFromCfg (detachRightCfg cfg v) vTop (cfg.leafLbl v)).isSolid w =
        (exposeCfg cfg v).isSolid w ∧
      (exposeFromCfg (detachRightCfg cfg v) vTop (cfg.leafLbl v)).leafLbl w =
        (exposeCfg cfg v).leafLbl w := by
  classical
  obtain ⟨depth, hdep⟩ := hWF.exists_depth
  cases P with
  | nil => exact False.elim hP
  | cons a rest =>
    simp only [List.head_cons] at hvTop_head; subst a
    have hvTop_anc_v : TreeAnc cfg.parent vTop v := hP.anc_of_mem hv_mem
    have hvTop_lt : vTop < cfg.N := hvTop_anc_v.lt_of_wf hWF hv_lt
    have hanc_split : ∀ w < cfg.N, TreeAnc cfg.parent w v ↔
        (TreeAnc cfg.parent w v ∧ TreeAnc cfg.parent vTop w) ∨
        (TreeAnc cfg.parent w vTop ∧ w ≠ vTop) := by
      intro w hw
      constructor
      · intro hwv
        rcases hwv.linear_of_common_desc hWF hv_lt hvTop_anc_v with h1 | h2
        · exact Or.inl ⟨hwv, h1⟩
        · exact Or.inr h2
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact h1
        · exact h1.trans hvTop_anc_v
    have hbetween_mem : ∀ w, TreeAnc cfg.parent w v → TreeAnc cfg.parent vTop w →
        w ∈ vTop :: rest := fun w hwv htw => hP.mem_of_anc_between hWF hv_mem htw hwv
    have hpar_det : (detachRightCfg cfg v).parent = cfg.parent := rfl
    intro w hw
    constructor
    · simp only [exposeFromCfg, detachRightCfg_isSolid, hpar_det, exposeCfg]
      by_cases hw0 : w = 0
      · simp [hw0]
      · simp only [hw0, ↓reduceIte]
        by_cases hwt : TreeAnc cfg.parent w vTop
        · simp [hwt, hwt.trans hvTop_anc_v]
        · simp only [hwt, ↓reduceIte]
          by_cases hq1 : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q vTop ∧ q ≠ vTop
          · rcases hq1 with ⟨q, hqw, hqt, hqne⟩
            have hq_lt := hWF.parent_lt w hw q hqw
            have hw_notv : ¬ TreeAnc cfg.parent w v := by
              intro hwv
              rcases (hanc_split w hw).mp hwv with ⟨_, htw⟩ | ⟨h1, _⟩
              · cases htw with
                | refl => exact hwt (.refl _)
                | step hqw' hrest_q =>
                  rw [hqw] at hqw'; cases Option.some.inj hqw'
                  exact hqne (hqt.antisymm hWF hq_lt hvTop_lt hrest_q)
              · exact hwt h1
            have hq2 : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q v :=
              ⟨q, hqw, hqt.trans hvTop_anc_v⟩
            have hq1' : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q vTop ∧ q ≠ vTop :=
              ⟨q, hqw, hqt, hqne⟩
            simp [hq1', hw_notv, hq2]
          · simp only [hq1, ↓reduceIte]
            by_cases hwp : cfg.parent w = some v
            · have hw_notv : ¬ TreeAnc cfg.parent w v := by
                intro hwv
                have := hwv.depth_le hWF hdep hv_lt; have := hdep w hw v hwp; omega
              simp [hwp, hw_notv, TreeAnc.refl]
            · simp only [hwp, ↓reduceIte]
              by_cases hwv : TreeAnc cfg.parent w v
              · rcases (hanc_split w hw).mp hwv with ⟨hw_v, htw⟩ | ⟨h1, _⟩
                · have hw_ne_top : w ≠ vTop := fun hEq => hwt (hEq ▸ .refl _)
                  simp [hwv, hP.isSolid_of_mem_ne_head (hbetween_mem w hw_v htw) hw_ne_top]
                · exact absurd h1 hwt
              · simp only [hwv, ↓reduceIte]
                by_cases hq2 : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q v
                · rcases hq2 with ⟨q, hqw, hqv⟩
                  have hq_lt := hWF.parent_lt w hw q hqw
                  rcases (hanc_split q hq_lt).mp hqv with ⟨hq_v, htq⟩ | ⟨hqt, hqne⟩
                  · have hq_ne_v : q ≠ v := fun hEq => hwp (hEq ▸ hqw)
                    have hq_in := hbetween_mem q hq_v htq
                    obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hq_in
                    obtain ⟨iv, hiv, hvi⟩ := List.mem_iff_getElem.mp hv_mem
                    have hi_lt_iv : i < iv := by
                      by_contra hge
                      have hv_anc_q : TreeAnc cfg.parent v q := by
                        have h := hP.anc_of_idx_le hiv hi (by omega)
                        rwa [hvi, hqi] at h
                      exact hq_ne_v (hq_v.antisymm hWF hq_lt hv_lt hv_anc_q)
                    have hnext := hP.2.2.1 i (by omega)
                    rw [hqi] at hnext
                    have hnext_anc_v : TreeAnc cfg.parent (vTop :: rest)[i + 1] v := by
                      have h := hP.anc_of_idx_le (a := i + 1) (b := iv) (by omega) hiv (by omega)
                      rw [← hvi]; exact h
                    have hsol_false : cfg.isSolid w = false := by
                      cases hs : cfg.isSolid w with
                      | false => rfl
                      | true =>
                        have heq := hWF.solid_unique q hq_lt w hw _
                          hnext.1 hqw hnext.2.1 hs hnext.2.2
                        exact absurd (heq ▸ hnext_anc_v) hwv
                    have hq2' : ∃ q, cfg.parent w = some q ∧ TreeAnc cfg.parent q v := ⟨q, hqw, hqv⟩
                    simp [hq2', hsol_false]
                  · exact absurd ⟨q, hqw, hqt, hqne⟩ hq1
                · simp [hq2]
    · simp only [exposeFromCfg, detachRightCfg_leafLbl, hpar_det, exposeCfg]
      by_cases h1 : TreeAnc cfg.parent w vTop ∧ w ≠ vTop
      · simp [h1, h1.1.trans hvTop_anc_v]
      · simp only [h1, ↓reduceIte]
        by_cases hwv : TreeAnc cfg.parent w v
        · simp only [hwv, ↓reduceIte]
          rcases (hanc_split w hw).mp hwv with ⟨hw_v, htw⟩ | h2
          · rw [hP.leafLbl_eq hWF (hbetween_mem w hw_v htw), hP.leafLbl_eq hWF hv_mem]
          · exact absurd h2 h1
        · simp [hwv]

/-- **Main Theorem of `LinkCutTreeExpose`: Complete functional specification and Sleator–Tarjan
`O(log N)` amortized bounds for `LCTState.expose`**. -/
theorem LCTState.expose_spec {cfg : TreeConfig} {lct : LCTState} (h : LCTInv cfg lct)
    {v : ℕ} (hv : v < cfg.N) :
    let res := LCTState.expose lct v
    let lct' := res.ret.1
    let j_v := res.ret.2.1
    let edges := res.ret.2.2.1
    let detached := res.ret.2.2.2
    let cfg' := exposeCfg cfg v
    LCTInv cfg' lct' ∧
    j_v = cfg.leafLbl v ∧
    v ∈ auxRoots lct' ∧
    (getLCT lct'.nodes v).pathParent = none ∧
    (getLCT lct'.nodes v).right = none ∧
    (getLCT lct'.nodes v).minNode = 0 ∧
    (getLCT lct'.nodes v).leafLabel = j_v ∧
    (∀ p j, (p, j) ∈ edges ↔
      ∃ c < cfg.N, cfg.parent c = some p ∧ cfg.isSolid c = false ∧
        TreeAnc cfg.parent c v ∧ j = cfg.leafLbl p) ∧
    (edges.map Prod.fst).Nodup ∧
    (match detached with
     | none => ∀ c < cfg.N, cfg.parent c = some v → cfg.isSolid c = false
     | some rv =>
       rv ∈ auxRoots lct' ∧ rv ≠ v ∧
       let rTop := (getLCT lct'.nodes rv).minNode
       rTop < cfg.N ∧ cfg.parent rTop = some v ∧ cfg.isSolid rTop = true ∧
       (getLCT lct'.nodes rv).pathParent = some v ∧
       (getLCT lct'.nodes rv).leafLabel = j_v ∧
       lct'.dashedLabel.getD rTop none = some j_v) ∧
    (edges.length : ℝ) + ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤
      2 * Real.logb 2 (cfg.N : ℝ) + 1 ∧
    (res.time : ℝ) + 2 * (splayPotential cfg' lct' - splayPotential cfg lct) +
      5 * ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤
      28 * Real.logb 2 (cfg.N : ℝ) + 14 := by
  classical
  -- Step 1: initial `splay lct v`.
  have hsp1 := LCTState.splay_spec h hv
  have hsp1_log := LCTState.splay_amortized_log h hv
  generalize hsp1_eq : LCTState.splay lct v = sp1 at hsp1 hsp1_log
  set lct1 := sp1.ret
  obtain ⟨rOld1, hrOld1, _, _, _, _, hInv1, _, hv_rt1, _, _, _, _, _⟩ := hsp1
  have hsp1_bound : (sp1.time : ℝ) + 2 * (splayPotential cfg lct1 - splayPotential cfg lct) ≤
      6 * Real.logb 2 (cfg.N : ℝ) + 4 := hsp1_log.2
  -- Step 2: detach `v.right`.
  have hdet := detachRight_spec hInv1 hv_rt1
  dsimp only at hdet
  set vnd := getLCT lct1.nodes v
  set j_v := vnd.leafLabel
  set detRes := match vnd.right with
    | none => (lct1.nodes, lct1.dashedLabel, (none : Option ℕ))
    | some rv =>
      let rTop := (getLCT lct1.nodes rv).minNode
      let n1a := setLCT lct1.nodes v { vnd with right := none }
      let n1b := setLCT n1a rv
        { getLCT n1a rv with auxParent := none, pathParent := some v, leafLabel := j_v }
      (n1b, setOpt lct1.dashedLabel rTop (some j_v), some rv)
  set lct1b : LCTState := ⟨detRes.1, detRes.2.1⟩
  set detached := detRes.2.2
  set cfg1 := detachRightCfg cfg v
  obtain ⟨hInv1b, hjv_eq, hv_rt1b, hv_r1b, hv_mn1b, hv_pp1b, hv_lbl1b, hpot1b, hhl1b, hdet_spec⟩ :=
    hdet
  set vTop := (getLCT lct1b.nodes v).minNode
  -- Step 3: `exposeLoop`.
  have hP1 := (hInv1.aux_root_spec v hv_rt1).2.1
  obtain ⟨vRest1, hv_io1⟩ := hInv1.minNode_eq_head hv_rt1
  have hvTop_eq1 : vTop = (getLCT sp1.ret.nodes v).minNode := hv_mn1b
  have hvTop_lt : vTop < cfg.N := by
    rw [hvTop_eq1]; exact hP1.mem_lt (by rw [hv_io1]; simp)
  have hfuel : ancCount cfg1 vTop < lct1.nodes.size := by
    rw [hInv1.nodes_size]; exact ancCount_lt_N cfg1 hvTop_lt
  have hloop := exposeLoop_spec j_v lct1.nodes.size (acc := [])
    (hInv1b.toExcept vTop) hv_rt1b rfl hv_lbl1b hfuel
  generalize hloop_eq : LCTState.exposeLoop j_v lct1.nodes.size lct1b v [] = loopRes at hloop
  set lct2 := loopRes.ret.1
  set edges := loopRes.ret.2
  set cfg2 := exposeFromCfg cfg1 vTop j_v
  obtain ⟨newEdges, hedges_eq, hInv2, hmem2, hnd2, hother2, hcnt2, htime2⟩ := hloop
  simp only [List.append_nil] at hedges_eq
  -- Congruence between `cfg2` and `exposeCfg cfg v`:
  have hP1' : IsMaximalSolidPath cfg (vTop :: vRest1) := by
    rw [hvTop_eq1, ← hv_io1]; exact hP1
  have hv_mem1' : v ∈ vTop :: vRest1 := by
    rw [hvTop_eq1, ← hv_io1]; exact (hInv1.aux_root_spec v hv_rt1).1.mem_of_root rfl
  have hcongr2 := exposeFrom_detachRight_congr h.wf hv hP1' hv_mem1' rfl
  have hsol2 : ∀ w < cfg.N, cfg2.isSolid w = (exposeCfg cfg v).isSolid w := by
    intro w hw; dsimp only [cfg2, cfg1]; rw [hjv_eq]; exact (hcongr2 w hw).1
  have hlbl2 : ∀ w < cfg.N, cfg2.leafLbl w = (exposeCfg cfg v).leafLbl w := by
    intro w hw; dsimp only [cfg2, cfg1]; rw [hjv_eq]; exact (hcongr2 w hw).2
  set cfg' := exposeCfg cfg v
  have hInv2' : LCTInv cfg' lct2 := hInv2.congr_same_parent rfl rfl hsol2 hlbl2
  -- Step 4: final `splay lct2 v`.
  have hsp2 := LCTState.splay_spec hInv2' hv
  have hsp2_log := LCTState.splay_amortized_log hInv2' hv
  generalize hsp2_eq : LCTState.splay lct2 v = sp2 at hsp2 hsp2_log
  set lct3 := sp2.ret
  obtain ⟨rOld2, hrOld2, l2, r2, ctx2, hplug2, hInv3, hdl3_eq, hv_rt3, hroots3, htoV3,
    hother3_nd, hother3_tr, _⟩ := hsp2
  have hsp2_bound : (sp2.time : ℝ) + 2 * (splayPotential cfg' lct3 - splayPotential cfg' lct2) ≤
      6 * Real.logb 2 (cfg.N : ℝ) + 4 := hsp2_log.2
  -- Properties of `v` in `lct3`:
  have hP3 := (hInv3.aux_root_spec v hv_rt3).2.1
  have hrep3 := (hInv3.aux_root_spec v hv_rt3).1
  obtain ⟨rest3, hio3⟩ := hInv3.minNode_eq_head hv_rt3
  have hv_mn3 : (getLCT lct3.nodes v).minNode = 0 := by
    have hmn_anc : TreeAnc cfg.parent (getLCT lct3.nodes v).minNode v :=
      (hio3 ▸ hP3).anc_of_mem (by rw [← hio3]; exact hrep3.mem_of_root rfl)
    have hmn_ns : cfg'.isSolid (getLCT lct3.nodes v).minNode = false := by
      rw [hio3] at hP3; exact hP3.2.1
    by_contra hne
    simp [cfg', exposeCfg, hne, hmn_anc] at hmn_ns
  have hv_pp3 : (getLCT lct3.nodes v).pathParent = none := by
    rw [(hInv3.aux_root_spec v hv_rt3).2.2.1, hv_mn3]; exact hInv3.wf.parent_zero
  have hv_lbl3 : (getLCT lct3.nodes v).leafLabel = j_v := by
    rw [(hInv3.aux_root_spec v hv_rt3).2.2.2, hv_mn3, hjv_eq]
    simp [cfg', exposeCfg, h.wf.anc_zero hv]
  have hv_right3 : (getLCT lct3.nodes v).right = none := by
    cases ht3 : toAuxTree lct3.nodes cfg'.N (some v) with
    | nil => rw [ht3] at hrep3; exact False.elim hrep3
    | node a L3 R3 =>
      rw [ht3] at hrep3 hP3
      rcases hrep3 with ⟨rfl, _, _, _, hR3_rep, _, _⟩
      obtain ⟨_, _, hR3_cons⟩ := split_maximalSolidPath (by simpa [inOrder_node] using hP3)
      cases hR3_eq : R3 with
      | nil =>
        have := hR3_rep.rootKey_eq; rw [hR3_eq] at this; exact this
      | node b rL rR =>
        obtain ⟨r0, hr0⟩ := inOrder_eq_leftmost_cons b rL rR
        obtain ⟨_, hr_par, hr_sol, _, _⟩ := hR3_cons (leftmost b rL) r0 (by rw [hR3_eq]; exact hr0)
        exfalso
        obtain ⟨d, hd⟩ := h.wf.exists_depth
        have hnot : ¬ TreeAnc cfg.parent (leftmost b rL) v := by
          intro h1
          have := h1.depth_le h.wf hd hv
          have := hd _ (hR3_cons (leftmost b rL) r0 (by rw [hR3_eq]; exact hr0)).1 v hr_par; omega
        change cfg.parent (leftmost b rL) = some v at hr_par
        have hne0 : leftmost b rL ≠ 0 := by
          intro hEq; rw [hEq, h.wf.parent_zero] at hr_par; simp at hr_par
        simp [cfg', exposeCfg, hne0, hnot, show ∃ p, cfg.parent (leftmost b rL) = some p ∧
          TreeAnc cfg.parent p v from ⟨v, hr_par, .refl v⟩] at hr_sol
  -- Exact `edges` membership:
  have hedges_mem : ∀ p j, (p, j) ∈ edges ↔
      ∃ c < cfg.N, cfg.parent c = some p ∧ cfg.isSolid c = false ∧
        TreeAnc cfg.parent c v ∧ j = cfg.leafLbl p := by
    intro p j
    dsimp only [edges]
    rw [hedges_eq, hmem2]
    obtain ⟨d, hd⟩ := h.wf.exists_depth
    have hvTop_anc_v : TreeAnc cfg.parent vTop v := by
      rw [hvTop_eq1]
      exact (hv_io1 ▸ hP1).anc_of_mem
        (by rw [← hv_io1]; exact (hInv1.aux_root_spec v hv_rt1).1.mem_of_root rfl)
    constructor
    · rintro ⟨c, hc, hcp, hcs1, hanc_ct, rfl⟩
      have hcp_ne : cfg.parent c ≠ some v := by
        intro hE
        have := hanc_ct.depth_le h.wf hd hvTop_lt
        have := hvTop_anc_v.depth_le h.wf hd hv
        have := hd c hc v hE; omega
      have hcs : cfg.isSolid c = false := by
        simp only [cfg1, detachRightCfg_isSolid, hcp_ne, ↓reduceIte] at hcs1; exact hcs1
      exact ⟨c, hc, hcp, hcs, hanc_ct.trans hvTop_anc_v, rfl⟩
    · rintro ⟨c, hc, hcp, hcs, hanc_cv, rfl⟩
      have hanc_ct : TreeAnc cfg.parent c vTop := by
        rcases hanc_cv.linear_of_common_desc h.wf hv hvTop_anc_v with htc | ⟨h1, _⟩
        · by_cases hct : c = vTop
          · exact hct ▸ .refl _
          · exfalso
            have hc_mem := hP1'.mem_of_anc_between h.wf hv_mem1' htc hanc_cv
            have hsol_c := hP1'.isSolid_of_mem_ne_head hc_mem hct
            rw [hsol_c] at hcs; simp at hcs
        · exact h1
      have hcs1 : cfg1.isSolid c = false := by
        simp only [cfg1, detachRightCfg_isSolid]; split_ifs <;> [rfl; exact hcs]
      exact ⟨c, hc, hcp, hcs1, hanc_ct, rfl⟩
  -- `detached` preservation through `exposeLoop` and final `splay`:
  have hdet_final : match detached with
      | none => ∀ c < cfg.N, cfg.parent c = some v → cfg.isSolid c = false
      | some rv =>
        rv ∈ auxRoots lct3 ∧ rv ≠ v ∧
        let rTop := (getLCT lct3.nodes rv).minNode
        rTop < cfg.N ∧ cfg.parent rTop = some v ∧ cfg.isSolid rTop = true ∧
        (getLCT lct3.nodes rv).pathParent = some v ∧
        (getLCT lct3.nodes rv).leafLabel = j_v ∧
        lct3.dashedLabel.getD rTop none = some j_v := by
    have hdet_spec' : match detached with
        | none => ∀ c < cfg.N, cfg.parent c = some v → cfg.isSolid c = false
        | some rv =>
          rv ∈ auxRoots lct1b ∧ rv ≠ v ∧
          let rTop := (getLCT lct1b.nodes rv).minNode
          rTop < cfg.N ∧ cfg.parent rTop = some v ∧ cfg.isSolid rTop = true ∧
          (getLCT lct1b.nodes rv).pathParent = some v ∧
          (getLCT lct1b.nodes rv).leafLabel = j_v ∧
          lct1b.dashedLabel.getD rTop none = some j_v := hdet_spec
    cases hdet_eq : detached with
    | none => rw [hdet_eq] at hdet_spec'; exact hdet_spec'
    | some rv =>
      rw [hdet_eq] at hdet_spec'
      obtain ⟨hrv_rt1b, hrv_ne_v, hrTop_lt, hrTop_par, hrTop_sol, hrv_pp1b, hrv_lbl1b, hrv_dl1b⟩ :=
        hdet_spec'
      set rTop := (getLCT lct1b.nodes rv).minNode
      have hrTop_notAnc : ¬ TreeAnc cfg1.parent rTop vTop := by
        intro h1
        have hvTop_anc_v : TreeAnc cfg.parent vTop v := by
          rw [hvTop_eq1]
          exact (hv_io1 ▸ hP1).anc_of_mem
            (by rw [← hv_io1]; exact (hInv1.aux_root_spec v hv_rt1).1.mem_of_root rfl)
        obtain ⟨d, hd⟩ := h.wf.exists_depth
        have := (h1.trans hvTop_anc_v).depth_le h.wf hd hv
        have := hd rTop hrTop_lt v hrTop_par; omega
      obtain ⟨hrv_rt2, hrv_nd2, hrv_tr2, hrv_dl2⟩ := hother2 rv hrv_rt1b hrTop_notAnc
      have hrv_nd2_self : getLCT lct2.nodes rv = getLCT lct1b.nodes rv :=
        hrv_nd2 rv ((hInv1b.aux_root_spec rv hrv_rt1b).1.mem_of_root rfl)
      have hrv_ne_rOld2 : rv ≠ rOld2 := by
        intro hEq; subst rOld2
        have hv_in_rv : v ∈ inOrder (toAuxTree lct2.nodes cfg'.N (some rv)) := by
          rw [hplug2]; exact inOrder_plug_cons _ ctx2 v (by simp)
        obtain ⟨rRest2, hio_rv2⟩ := hInv2'.minNode_eq_head hrv_rt2
        have hrTop_anc_v : TreeAnc cfg.parent rTop v := by
          have := (hio_rv2 ▸ (hInv2'.aux_root_spec rv hrv_rt2).2.1).anc_of_mem (hio_rv2 ▸ hv_in_rv)
          rwa [hrv_nd2_self] at this
        obtain ⟨d, hd⟩ := h.wf.exists_depth
        have := hrTop_anc_v.depth_le h.wf hd hv
        have := hd rTop hrTop_lt v hrTop_par; omega
      have hrv_rt3 : rv ∈ auxRoots lct3 := by
        rw [hroots3]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrv_ne_rOld2, hrv_rt2⟩)
      have hrv_nd3_self : getLCT lct3.nodes rv = getLCT lct1b.nodes rv :=
        (hother3_nd rv hrv_rt2 hrv_ne_rOld2 rv
          ((hInv2'.aux_root_spec rv hrv_rt2).1.mem_of_root rfl)).trans hrv_nd2_self
      refine ⟨hrv_rt3, hrv_ne_v, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrv_nd3_self]; exact hrTop_lt
      · rw [hrv_nd3_self]; exact hrTop_par
      · rw [hrv_nd3_self]; exact hrTop_sol
      · rw [hrv_nd3_self]; exact hrv_pp1b
      · rw [hrv_nd3_self]; exact hrv_lbl1b
      · rw [hrv_nd3_self, hdl3_eq]; exact hrv_dl2.trans hrv_dl1b
  -- Unpack `expose` return value and time:
  have hsp2_eq' : loopRes.ret.1.splay v = sp2 := hsp2_eq
  have hres_ret : (LCTState.expose lct v).ret = (lct3, j_v, edges, detached) := by
    have he := (LCTState.expose_ret_time lct v).1
    simp only [hsp1_eq] at he
    change (LCTState.expose lct v).ret =
      ((LCTState.splay (LCTState.exposeLoop j_v lct1.nodes.size lct1b v []).ret.1 v).ret,
        j_v, (LCTState.exposeLoop j_v lct1.nodes.size lct1b v []).ret.2, detached) at he
    rw [hloop_eq, hsp2_eq'] at he
    exact he
  have hres_time : (LCTState.expose lct v).time = sp1.time + 1 + loopRes.time + sp2.time := by
    have he := (LCTState.expose_ret_time lct v).2
    simp only [hsp1_eq] at he
    change (LCTState.expose lct v).time =
      sp1.time + 1 + (LCTState.exposeLoop j_v lct1.nodes.size lct1b v []).time +
        (LCTState.splay (LCTState.exposeLoop j_v lct1.nodes.size lct1b v []).ret.1 v).time at he
    rw [hloop_eq, hsp2_eq'] at he
    exact he
  -- Amortized splice count & time bounds:
  have hlog_bound : Real.logb 2 (subSize cfg1 0 : ℝ) - Real.logb 2 (subSize cfg1 vTop : ℝ) ≤
      Real.logb 2 (cfg.N : ℝ) := by
    have h0 : subSize cfg1 0 = cfg.N := subSize_zero (wf_detachRightCfg h.wf v)
    have hge1 : (1 : ℝ) ≤ (subSize cfg1 vTop : ℝ) := by exact_mod_cast subSize_pos hvTop_lt
    have hnn : 0 ≤ Real.logb 2 (subSize cfg1 vTop : ℝ) := Real.logb_nonneg (by norm_num) hge1
    rw [h0]; linarith
  have hhl1b_cast : (heavyDashedCount cfg1 : ℝ) ≤ (heavyDashedCount cfg : ℝ) + 1 := by
    exact_mod_cast hhl1b
  have hhl_cfg2_eq : heavyDashedCount cfg2 = heavyDashedCount cfg' :=
    heavyDashedCount_congr_same_parent rfl rfl hsol2
  have hpot_cfg2_eq : splayPotential cfg2 lct2 = splayPotential cfg' lct2 :=
    splayPotential_congr_same_parent rfl rfl hsol2
  have hcnt_final : (edges.length : ℝ) +
    ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤
      2 * Real.logb 2 (cfg.N : ℝ) + 1 := by
    dsimp only [edges]
    rw [hedges_eq, ← hhl_cfg2_eq]
    linarith
  have htime_final : ((LCTState.expose lct v).time : ℝ) +
      2 * (splayPotential cfg' lct3 - splayPotential cfg lct) +
      5 * ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤
      28 * Real.logb 2 (cfg.N : ℝ) + 14 := by
    rw [hres_time]
    have hcast : ((sp1.time + 1 + loopRes.time + sp2.time : ℕ) : ℝ) =
        (sp1.time : ℝ) + 1 + (loopRes.time : ℝ) + (sp2.time : ℝ) := by push_cast; ring
    rw [hcast, ← hhl_cfg2_eq]
    rw [hpot_cfg2_eq] at htime2
    linarith
  dsimp only
  rw [hres_ret]
  dsimp only
  exact ⟨hInv3, hjv_eq, hv_rt3, hv_pp3, hv_right3, hv_mn3, hv_lbl3, hedges_mem,
    by dsimp only [edges]; rw [hedges_eq]; exact hnd2, hdet_final, hcnt_final, htime_final⟩


end ExposeSpec

end Papers.arxiv_2607_00612
