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

public import Papers.arxiv_2607_00612.LCSTOnlineBase

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Nodup

/-!
# Online Link-Cut Suffix Tree (`LCST`) Split Step and Theorem 2

This module completes the single-step analysis of `LCSTState.step` for implicit edge splits
(`lcst_step_spec_split`, handling both dashed and solid split edges), unifies all cases in
`LCSTState.step_spec`, and proves **Theorem 2 (`thm:lcst_complexity`, `main.tex:347-351`)**
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2607_00612.LCSTState.step_spec`: unified single-step invariant preservation,
  duplicate-free `RepresentsDi` emission, `O(n)` working space, and amortized `O(log n)` time
  and `|D_i|` bounds.
* `Papers.arxiv_2607_00612.LCSTState.buildFrom_spec`: telescoping bound over online appends.
* `Papers.arxiv_2607_00612.lcst_online_complexity`: **Theorem 2 (`thm:lcst_complexity`)** —
  `O(n log n)` total time, `O(n)` working space, exact online reporting of `D_i` and
  `lastPos_{T_{i-1}}(u)` for every `1 ≤ i < |T|`, and `O(n log n)` total `∑ |D_i|`.

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* Daniel Dominic Sleator and Robert Endre Tarjan, *A data structure for dynamic trees*,
  Journal of Computer and System Sciences 26(3), pp. 362–391, 1983.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean
open Cslib.DataStructure.SplayTree

section SplitStepAndTheorem2

variable {α : Type*} [LinearOrder α]

/-- Single-step specification for `LCSTState.step` when `T ≠ []` and `ev = .split x y u leaf`. -/
private theorem lcst_step_spec_split {state : LCSTState α} {T : List α} {c : α}
    (h : LCSTInv state T) (hne : T ≠ []) (hS' : HasLeadingSentinel (T ++ [c]))
    {x y u leaf : ℕ} (hev_eq : (OnlineSTree.stepAux state.st c).ret.2.1 = .split x y u leaf) :
    let stRes := OnlineSTree.step state.st c
    let res := LCSTState.step state c
    let state' := res.ret.1
    let tuples := res.ret.2
    let N := state.st.nodes.size
    LCSTInv state' (T ++ [c]) ∧
    RepresentsDi (T ++ [c]) T.length (OnlineSTree.nodeStr state'.st) tuples ∧
    (tuples.map DiTuple.node).Nodup ∧
    ((tuples.length : ℝ) +
      ((heavyDashedCount (lcstCfg state'.st (T ++ [c])) : ℝ) -
        (heavyDashedCount (lcstCfg state.st T) : ℝ)) ≤
      2 * Real.logb 2 (N + 2 : ℝ) + 4) ∧
    (((res.time : ℝ) - (stRes.time : ℝ)) +
      (lcstPotential state' (T ++ [c]) - lcstPotential state T) ≤
      38 * Real.logb 2 (N + 2 : ℝ) + 28) := by
  classical
  have hS := hasLeadingSentinel_of_append hne hS'
  have hTpos : 0 < T.length := List.length_pos_of_ne_nil hne
  have hiT : T.length < (T ++ [c]).length := by simp
  have hne' : T ++ [c] ≠ [] := by simp
  have hn : state.st.text.size = T.length := by rw [← h.st_inv.text_eq]; rfl
  obtain ⟨hST', hMet⟩ := OnlineSTree.stepAux_spec h.st_inv c
  have hev_spec := OnlineSTree.stepAux_event_spec h.st_inv c hS' hTpos
  dsimp only at hST' hMet hev_spec
  generalize haux_eq : OnlineSTree.stepAux state.st c = auxRes at hST' hMet hev_spec hev_eq
  generalize hst'_eq : auxRes.ret.1 = st' at hST' hMet hev_spec
  have hev := hMet.ev_leaf
  rw [hev_eq] at hev hev_spec
  dsimp only at hev hev_spec
  obtain ⟨hlf_eq, hu_eq, hsz', hx_lt, hy_lt, hpar_y_old, hpar_y_new, hpar_u_new, hpar_lf,
    _, _, hold_par, hold_str⟩ := hev
  obtain ⟨_, _, _, _, hstr_lf, hstr_u⟩ := hev_spec
  set cfg := streeLCSTCfg state.st T
  set cfg' := streeLCSTCfg st' (T ++ [c])
  have hLCT : LCTInv cfg state.lct := by simpa [lcstCfg_of_ne_nil hne, cfg] using h.lct_inv
  have hpre_eq := prefixOf_append_eq c hne
  have hpre_i_eq : prefixOf (T ++ [c]) T.length = T ++ [c] := hpre_eq.1
  have hpre_p_eq : prefixOf (T ++ [c]) (T.length - 1) = T := hpre_eq.2
  have hu_not_exp : ¬ IsExplicitNode T (insertionPointStr (T ++ [c]) T.length) := by
    intro hexp
    obtain ⟨w, hw_lt, hw_str⟩ := h.st_inv.exists_node_of_explicit hS hexp
    have hw_str' : OnlineSTree.nodeStr st' w = OnlineSTree.nodeStr st' u := by
      rw [hold_str w hw_lt, hw_str, hstr_u]
    have := hST'.nodeStr_inj (by omega : w < st'.nodes.size) (by omega : u < st'.nodes.size) hw_str'
    omega
  have hlp_u_eq_y : nodeLastPos T (OnlineSTree.nodeStr st' u) =
      nodeLastPos T (OnlineSTree.nodeStr state.st y) :=
    nodeLastPos_split_eq_lower h.st_inv hST' hS' hne (by omega) hx_lt hy_lt (by omega)
      hpar_y_old hpar_y_new hpar_u_new (hold_str x hx_lt) (hold_str y hy_lt)
  have hpref_iff : ∀ w < state.st.nodes.size,
      OnlineSTree.nodeStr st' w <+: leafStr (T ++ [c]) T.length ↔ TreeAnc cfg.parent w x := by
    intro w hw
    rw [treeAnc_streeLCSTCfg_iff_prefix h.st_inv hw hx_lt, ← hold_str w hw, ← hold_str x hx_lt]
    have hedge_xu : IsSTreeEdge (T ++ [c]) (OnlineSTree.nodeStr st' x)
        (OnlineSTree.nodeStr st' u) :=
      (hST'.parent_iff_isSTreeEdge hS' (by omega) (by omega)).mp hpar_u_new
    have hedge_ul : IsSTreeEdge (T ++ [c]) (OnlineSTree.nodeStr st' u)
        (leafStr (T ++ [c]) T.length) := by
      rw [← hstr_lf]; exact (hST'.parent_iff_isSTreeEdge hS' (by omega) (by omega)).mp hpar_lf
    constructor
    · intro hwl
      have hw_exp := hST'.nodeStr_explicit hS' (by omega : w < st'.nodes.size)
      have hcmp1 : OnlineSTree.nodeStr st' w <+: OnlineSTree.nodeStr st' u ∨
          OnlineSTree.nodeStr st' u <+: OnlineSTree.nodeStr st' w := by
        have h1 := List.prefix_iff_eq_take.mp hwl
        have h2 := List.prefix_iff_eq_take.mp hedge_ul.isPrefix
        rcases le_total (OnlineSTree.nodeStr st' w).length (OnlineSTree.nodeStr st' u).length with
          hle | hle
        · left; rw [h1, h2]
          have : (leafStr (T ++ [c]) T.length).take (OnlineSTree.nodeStr st' w).length =
              ((leafStr (T ++ [c]) T.length).take (OnlineSTree.nodeStr st' u).length).take
                (OnlineSTree.nodeStr st' w).length := by
            rw [List.take_take, Nat.min_eq_left hle]
          rw [this]; exact List.take_prefix _ _
        · right; rw [h1, h2]
          have : (leafStr (T ++ [c]) T.length).take (OnlineSTree.nodeStr st' u).length =
              ((leafStr (T ++ [c]) T.length).take (OnlineSTree.nodeStr st' w).length).take
                (OnlineSTree.nodeStr st' u).length := by
            rw [List.take_take, Nat.min_eq_left hle]
          rw [this]; exact List.take_prefix _ _
      have hwu : OnlineSTree.nodeStr st' w <+: OnlineSTree.nodeStr st' u := by
        rcases hcmp1 with hwu | huw
        · exact hwu
        · rcases hedge_ul.minimal _ hw_exp huw hwl with hEq | hEq
          · exact hEq ▸ List.prefix_refl _
          · exfalso
            have := hST'.nodeStr_inj (by omega : w < st'.nodes.size)
              (by omega : leaf < st'.nodes.size) (hEq.trans hstr_lf.symm)
            omega
      have hcmp2 : OnlineSTree.nodeStr st' w <+: OnlineSTree.nodeStr st' x ∨
          OnlineSTree.nodeStr st' x <+: OnlineSTree.nodeStr st' w := by
        have h1 := List.prefix_iff_eq_take.mp hwu
        have h2 := List.prefix_iff_eq_take.mp hedge_xu.isPrefix
        rcases le_total (OnlineSTree.nodeStr st' w).length (OnlineSTree.nodeStr st' x).length with
          hle | hle
        · left; rw [h1, h2]
          have : (OnlineSTree.nodeStr st' u).take (OnlineSTree.nodeStr st' w).length =
              ((OnlineSTree.nodeStr st' u).take (OnlineSTree.nodeStr st' x).length).take
                (OnlineSTree.nodeStr st' w).length := by
            rw [List.take_take, Nat.min_eq_left hle]
          rw [this]; exact List.take_prefix _ _
        · right; rw [h1, h2]
          have : (OnlineSTree.nodeStr st' u).take (OnlineSTree.nodeStr st' x).length =
              ((OnlineSTree.nodeStr st' u).take (OnlineSTree.nodeStr st' w).length).take
                (OnlineSTree.nodeStr st' x).length := by
            rw [List.take_take, Nat.min_eq_left hle]
          rw [this]; exact List.take_prefix _ _
      rcases hcmp2 with hwx | hxw
      · exact hwx
      · rcases hedge_xu.minimal _ hw_exp hxw hwu with hEq | hEq
        · exact hEq ▸ List.prefix_refl _
        · exfalso
          have := hST'.nodeStr_inj (by omega : w < st'.nodes.size)
            (by omega : u < st'.nodes.size) hEq
          omega
    · intro hwx; exact (hwx.trans hedge_xu.isPrefix).trans hedge_ul.isPrefix
  set cfg2 := splitEdgeCfg (exposeCfg cfg x) x y T.length
  have hcfg_eq : cfg2.N = cfg'.N ∧ cfg2.parent = cfg'.parent ∧
      (∀ w < cfg2.N, cfg2.isSolid w = cfg'.isSolid w) ∧
      (∀ w < cfg2.N, cfg2.leafLbl w = cfg'.leafLbl w) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [cfg2, splitEdgeCfg_N, exposeCfg_N, cfg, cfg', streeLCSTCfg_N, hsz']
    · funext w
      by_cases hwl : w = state.st.nodes.size
      · subst w
        simp [cfg2, splitEdgeCfg_parent, exposeCfg_N, cfg, cfg',
          streeLCSTCfg_N, streeLCSTCfg_parent, ← hlf_eq, hpar_lf]
        omega
      · by_cases hwu : w = state.st.nodes.size + 1
        · subst w
          simp [cfg2, splitEdgeCfg_parent, exposeCfg_N, cfg, cfg',
            streeLCSTCfg_N, streeLCSTCfg_parent, ← hu_eq, hpar_u_new]
          omega
        · by_cases hwy : w = y
          · subst w
            have hy1 : y ≠ state.st.nodes.size := by omega
            simp [cfg2, splitEdgeCfg_parent, exposeCfg_N, cfg, cfg',
              streeLCSTCfg_N, streeLCSTCfg_parent, hy1, ← hu_eq, hpar_y_new]
            omega
          · by_cases hw : w < state.st.nodes.size
            · simp [cfg2, splitEdgeCfg_parent, exposeCfg_N, exposeCfg_parent, cfg, cfg',
                streeLCSTCfg_N, streeLCSTCfg_parent, hwl, hwu, hwy, hold_par w hw hwy]
            · have hge1 : ¬ w < state.st.nodes.size := hw
              have hge2 : ¬ w < st'.nodes.size := by omega
              simp [cfg2, splitEdgeCfg_parent, exposeCfg_N, exposeCfg_parent, cfg, cfg',
                streeLCSTCfg_N, streeLCSTCfg_parent, hwl, hwu, hwy,
                OnlineSTree.getNode_of_not_lt hge1, OnlineSTree.getNode_of_not_lt hge2]
    · intro w hw
      have hw_lt' : w < st'.nodes.size := by
        simpa [cfg2, splitEdgeCfg_N, exposeCfg_N, cfg, streeLCSTCfg_N, hsz'] using hw
      have hlen' : (T ++ [c]).length - 1 = (T.length - 1) + 1 := by simp; omega
      have hlen_eq : (T.length - 1) + 1 = T.length := by omega
      by_cases hwl : w = state.st.nodes.size
      · subst w
        simp only [cfg2, splitEdgeCfg_isSolid, exposeCfg_N, cfg, cfg', streeLCSTCfg_N,
          true_or, ↓reduceIte, streeLCSTCfg_isSolid_some (hlf_eq ▸ hpar_lf), hlen']
        rw [lcstIsSolid_succ_iff, hlen_eq, ← hlf_eq, hstr_lf]; simp
      · by_cases hwu : w = state.st.nodes.size + 1
        · subst w
          simp only [cfg2, splitEdgeCfg_isSolid, exposeCfg_N, cfg, cfg', streeLCSTCfg_N,
            or_true, ↓reduceIte, streeLCSTCfg_isSolid_some (hu_eq ▸ hpar_u_new), hlen']
          rw [lcstIsSolid_succ_iff, hlen_eq, ← hu_eq, hstr_u]
          simp [insertionPointStr_prefix_leafStr hiT]
        · by_cases hwy : w = y
          · subst w
            have hy1 : y ≠ state.st.nodes.size := by omega
            have hy2 : y ≠ state.st.nodes.size + 1 := by omega
            have hy_nanc : ¬ TreeAnc cfg.parent y x := by
              intro hanc
              obtain ⟨d, hd⟩ := hLCT.wf.exists_depth
              have := hanc.depth_le hLCT.wf hd (by simpa [cfg, streeLCSTCfg_N] using hx_lt)
              have := hd y (by simpa [cfg, streeLCSTCfg_N] using hy_lt) x hpar_y_old; omega
            have hy_npref : ¬ (OnlineSTree.nodeStr st' y <+: leafStr (T ++ [c]) T.length) := by
              rwa [hpref_iff y hy_lt]
            simp only [cfg2, splitEdgeCfg_isSolid, exposeCfg_N, cfg, cfg', streeLCSTCfg_N,
              hy1, hy2, or_self, ↓reduceIte, streeLCSTCfg_isSolid_some hpar_y_new, hlen']
            rw [lcstIsSolid_succ_iff, hlen_eq, hstr_u]
            simp [hy_npref, insertionPointStr_prefix_leafStr hiT]
          · have hw_old : w < state.st.nodes.size := by omega
            by_cases hw0 : w = 0
            · subst w
              simp [cfg2, splitEdgeCfg_isSolid, exposeCfg_N, exposeCfg_isSolid, cfg, cfg',
                streeLCSTCfg_N, hwl, hwy, streeLCSTCfg_isSolid_none hST'.root_parent]
            · obtain ⟨p, hp⟩ : ∃ p, (OnlineSTree.getNode state.st.nodes w).parent = some p := by
                cases hpar : (OnlineSTree.getNode state.st.nodes w).parent with
                | none => exact absurd ((h.st_inv.parent_wf w hw_old).1.mpr hpar) hw0
                | some p => exact ⟨p, rfl⟩
              have hp_lt : p < state.st.nodes.size := ((h.st_inv.parent_wf w hw_old).2 p hp).1
              have hp' : (OnlineSTree.getNode st'.nodes w).parent = some p := by
                rw [hold_par w hw_old hwy, hp]
              simp only [cfg2, splitEdgeCfg_isSolid, exposeCfg_N, exposeCfg_isSolid, cfg, cfg',
                streeLCSTCfg_N, hwl, hwu, hwy, hw0, or_self, ↓reduceIte,
                streeLCSTCfg_isSolid_some hp, streeLCSTCfg_isSolid_some hp', hlen']
              change (if TreeAnc cfg.parent w x then true
                else if ∃ q, (OnlineSTree.getNode state.st.nodes w).parent = some q ∧
                    TreeAnc cfg.parent q x then false
                else decide (lcstIsSolid T (T.length - 1)
                  (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st w))) =
                decide (lcstIsSolid (T ++ [c]) ((T.length - 1) + 1)
                  (OnlineSTree.nodeStr st' p) (OnlineSTree.nodeStr st' w))
              rw [hp, lcstIsSolid_succ_iff, hlen_eq]
              by_cases hwx : TreeAnc cfg.parent w x
              · have hpref_w := (hpref_iff w hw_old).mpr hwx
                simp [hwx, hpref_w]
              · have hnpref_w : ¬ (OnlineSTree.nodeStr st' w <+: leafStr (T ++ [c]) T.length) := by
                  rwa [hpref_iff w hw_old]
                by_cases hpx : TreeAnc cfg.parent p x
                · have hpref_p := (hpref_iff p hp_lt).mpr hpx
                  simp [hwx, hpx, hnpref_w, hpref_p]
                · have hnpref_p :
                    ¬ (OnlineSTree.nodeStr st' p <+: leafStr (T ++ [c]) T.length) := by
                    rwa [hpref_iff p hp_lt]
                  have hsol_eq : lcstIsSolid (T ++ [c]) (T.length - 1)
                      (OnlineSTree.nodeStr st' p) (OnlineSTree.nodeStr st' w) ↔
                      lcstIsSolid T (T.length - 1)
                        (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st w) := by
                    rw [hold_str p hp_lt, hold_str w hw_old]
                    exact lcstIsSolid_append (T.length - 1) (by omega) _ _
                  simp [hwx, hpx, hnpref_w, hnpref_p, hsol_eq]
    · intro w hw
      have hw_lt' : w < st'.nodes.size := by
        simpa [cfg2, splitEdgeCfg_N, exposeCfg_N, cfg, streeLCSTCfg_N, hsz'] using hw
      have hi_eq : (T.length - 1) + 1 = T.length := by omega
      by_cases hwl : w = state.st.nodes.size
      · subst w
        have hlp := nodeLastPos_step_of_prefix (T := T ++ [c]) (v := OnlineSTree.nodeStr st' leaf)
          (i := T.length - 1) (by omega) (by rw [hi_eq, hstr_lf])
        rw [hi_eq, hpre_i_eq] at hlp
        simp [cfg2, splitEdgeCfg_leafLbl, exposeCfg_N, cfg, cfg', streeLCSTCfg_N,
          streeLCSTCfg_leafLbl, ← hlf_eq, hlp]
      · by_cases hwu : w = state.st.nodes.size + 1
        · subst w
          have hlp := nodeLastPos_step_of_prefix (T := T ++ [c]) (v := OnlineSTree.nodeStr st' u)
            (i := T.length - 1) (by omega)
            (by rw [hi_eq, hstr_u]; exact insertionPointStr_prefix_leafStr hiT)
          rw [hi_eq, hpre_i_eq] at hlp
          simp [cfg2, splitEdgeCfg_leafLbl, exposeCfg_N, cfg, cfg', streeLCSTCfg_N,
            streeLCSTCfg_leafLbl, ← hu_eq, hlp]
        · have hw_old : w < state.st.nodes.size := by omega
          have hN : (exposeCfg cfg x).N = state.st.nodes.size := rfl
          simp only [cfg2, splitEdgeCfg_leafLbl, exposeCfg_parent, exposeCfg_leafLbl, hN, hwl, hwu,
            false_or]
          by_cases hwx : TreeAnc cfg.parent w x
          · have hpref_w := (hpref_iff w hw_old).mpr hwx
            have hlp := nodeLastPos_step_of_prefix (T := T ++ [c]) (v := OnlineSTree.nodeStr st' w)
              (i := T.length - 1) (by omega) (by rw [hi_eq]; exact hpref_w)
            rw [hi_eq, hpre_i_eq] at hlp
            simp [hwx, cfg', streeLCSTCfg_leafLbl, hlp]
          · have hnpref_w : ¬ (OnlineSTree.nodeStr st' w <+: leafStr (T ++ [c]) T.length) := by
              rwa [hpref_iff w hw_old]
            have hlp := nodeLastPos_step_of_not_prefix (T := T ++ [c])
              (v := OnlineSTree.nodeStr st' w) (i := T.length - 1) (by omega)
              (by rw [hi_eq]; exact hnpref_w)
            rw [hi_eq, hpre_i_eq, hpre_p_eq, hold_str w hw_old] at hlp
            simp [hwx, cfg, cfg', streeLCSTCfg_leafLbl, hold_str w hw_old, hlp]
  have hexp := LCTState.expose_spec hLCT (v := x) (by simpa [cfg, streeLCSTCfg_N] using hx_lt)
  generalize hexp_eq : LCTState.expose state.lct x = expRes at hexp
  rcases hexp_ret : expRes.ret with ⟨lct1, j_x, above, det⟩
  simp only [hexp_ret] at hexp
  obtain ⟨hInv1, hj_x_eq, hx_rt1, hx_pp1, hx_right1, hx_min1, hx_lbl1,
    habove_mem, habove_nd, hdet_spec, hcnt_exp, htime_exp⟩ := hexp
  have hdi_u : IsInDi (T ++ [c]) T.length (OnlineSTree.nodeStr st' u)
      (OnlineSTree.nodeStr st' leaf) := by
    refine ⟨hTpos, ?_, ?_, ?_⟩
    · rw [hpre_i_eq]; exact (hST'.parent_iff_isSTreeEdge hS' (by omega) (by omega)).mp hpar_lf
    · rw [hstr_lf]
    · rw [hstr_lf, show T.length = (T.length - 1) + 1 by omega]
      exact lcstPreExposeIsSolid_leaf (T ++ [c]) (T.length - 1) _
  have habove_sound : ∀ p j, (p, j) ∈ above →
      ∃ v, IsInDi (T ++ [c]) T.length (OnlineSTree.nodeStr st' p) v ∧
        (OnlineSTree.getNode st'.nodes p).len = (OnlineSTree.nodeStr st' p).length ∧
        nodeLastPos (prefixOf (T ++ [c]) (T.length - 1)) (OnlineSTree.nodeStr st' p) = some j := by
    intro p j hpj_mem
    obtain ⟨ch, hch_lt, hch_par, hch_ns, hch_anc, rfl⟩ := (habove_mem p j).mp hpj_mem
    have hch_lt' : ch < state.st.nodes.size := by simpa [cfg, streeLCSTCfg_N] using hch_lt
    have hp_lt : p < state.st.nodes.size := ((h.st_inv.parent_wf ch hch_lt').2 p hch_par).1
    have hch_ne_y : ch ≠ y := fun hEq => by
      subst ch
      obtain ⟨d, hd⟩ := hLCT.wf.exists_depth
      have := hch_anc.depth_le hLCT.wf hd (by simpa [cfg, streeLCSTCfg_N] using hx_lt)
      have := hd y (by simpa [cfg, streeLCSTCfg_N] using hy_lt) x hpar_y_old; omega
    have hch_par' : (OnlineSTree.getNode st'.nodes ch).parent = some p := by
      rw [hold_par ch hch_lt' hch_ne_y]; exact hch_par
    have hch_ne_lf : OnlineSTree.nodeStr st' ch ≠ leafStr (T ++ [c]) T.length := fun hEq => by
      have := hST'.nodeStr_inj (by omega : ch < st'.nodes.size) (by omega : leaf < st'.nodes.size)
        (hEq.trans hstr_lf.symm)
      omega
    have hch_ne_u : OnlineSTree.nodeStr st' ch ≠ insertionPointStr (T ++ [c]) T.length :=
      fun hEq => by
        have := hST'.nodeStr_inj (by omega : ch < st'.nodes.size) (by omega : u < st'.nodes.size)
          (hEq.trans hstr_u.symm)
        omega
    have hp_ne_u : OnlineSTree.nodeStr st' p ≠ insertionPointStr (T ++ [c]) T.length :=
      fun hEq => by
        have := hST'.nodeStr_inj (by omega : p < st'.nodes.size) (by omega : u < st'.nodes.size)
          (hEq.trans hstr_u.symm)
        omega
    have hnot_sol : ¬ lcstIsSolid T (T.length - 1)
        (OnlineSTree.nodeStr state.st p) (OnlineSTree.nodeStr state.st ch) := by
      change (OnlineSTree.getNode state.st.nodes ch).parent = some p at hch_par
      simp only [cfg, streeLCSTCfg_isSolid_some hch_par, decide_eq_false_iff_not] at hch_ns
      exact hch_ns
    have hpre_ns : ¬ lcstPreExposeIsSolid (T ++ [c]) (T.length - 1)
        (OnlineSTree.nodeStr st' p) (OnlineSTree.nodeStr st' ch) := by
      have hi1 : (T.length - 1) + 1 = T.length := by omega
      rw [lcstPreExposeIsSolid_other_iff (by rwa [hi1])
        (Or.inr (by rwa [hi1])) (Or.inr (by rwa [hi1])),
        hold_str p hp_lt, hold_str ch hch_lt']
      rwa [lcstIsSolid_append (T.length - 1) (by omega)]
    obtain ⟨jp', _, hjp'⟩ := nodeLastPos_nodeStr_isSome h.st_inv hne hp_lt
    refine ⟨OnlineSTree.nodeStr st' ch,
      ⟨hTpos,
        by rw [hpre_i_eq]
           exact (hST'.parent_iff_isSTreeEdge hS' (by omega) (by omega)).mp hch_par',
        (hpref_iff ch hch_lt').mpr hch_anc, hpre_ns⟩,
      ?_, ?_⟩
    · rw [OnlineSTree.length_nodeStr, hST'.length_longestWord (v := p) (by omega)]
    · rw [hpre_p_eq, hold_str p hp_lt, hjp']; simp [cfg, streeLCSTCfg_leafLbl, hjp']
  have hxu_pre_iff : lcstPreExposeIsSolid (T ++ [c]) (T.length - 1)
      (OnlineSTree.nodeStr st' x) (OnlineSTree.nodeStr st' u) ↔
      lcstIsSolid T (T.length - 1)
        (OnlineSTree.nodeStr state.st x) (OnlineSTree.nodeStr state.st y) := by
    have hi1 : (T.length - 1) + 1 = T.length := by omega
    have hu_ne_lf : OnlineSTree.nodeStr st' u ≠ leafStr (T ++ [c]) T.length := fun hEq => by
      have := hST'.nodeStr_inj (by omega : u < st'.nodes.size) (by omega : leaf < st'.nodes.size)
        (hEq.trans hstr_lf.symm)
      omega
    have hx_ne_u : OnlineSTree.nodeStr st' x ≠ insertionPointStr (T ++ [c]) T.length :=
      fun hEq => by
      have := hST'.nodeStr_inj (by omega : x < st'.nodes.size) (by omega : u < st'.nodes.size)
        (hEq.trans hstr_u.symm)
      omega
    rw [hstr_u] at hu_ne_lf
    rw [hstr_u,
      show insertionPointStr (T ++ [c]) T.length =
        insertionPointStr (T ++ [c]) ((T.length - 1) + 1) by rw [hi1],
      lcstPreExposeIsSolid_split_dst_iff (by rwa [hi1, hpre_p_eq]) (by rwa [hi1]) (by rwa [hi1]),
      hi1, hpre_p_eq]
    have hedge_xy : IsSTreeEdge T (OnlineSTree.nodeStr state.st x)
        (OnlineSTree.nodeStr state.st y) :=
      (h.st_inv.parent_iff_isSTreeEdge hS hx_lt hy_lt).mp hpar_y_old
    have hedge_uy : IsSTreeEdge (T ++ [c]) (OnlineSTree.nodeStr st' u)
        (OnlineSTree.nodeStr st' y) :=
      (hST'.parent_iff_isSTreeEdge hS' (by omega) (by omega)).mp hpar_y_new
    constructor
    · rintro ⟨y', hy'_edge, huy', hsol'⟩
      rw [hold_str x hx_lt] at hy'_edge hsol'
      have hy'_eq : y' = OnlineSTree.nodeStr state.st y := by
        have hxu_edge : IsSTreeEdge (T ++ [c]) (OnlineSTree.nodeStr state.st x)
            (OnlineSTree.nodeStr st' u) := by
          rw [← hold_str x hx_lt]
          exact (hST'.parent_iff_isSTreeEdge hS' (by omega) (by omega)).mp hpar_u_new
        have hu_pos : (OnlineSTree.nodeStr state.st x).length <
            (OnlineSTree.nodeStr st' u).length := hxu_edge.len_lt
        have hocc_u : (endPos T (OnlineSTree.nodeStr st' u).reverse).Nonempty := by
          have h1 := insertionPointStr_occurs_prev (T := T ++ [c]) (i := T.length) hTpos hiT
          rwa [hpre_p_eq, ← hstr_u] at h1
        obtain ⟨w, ⟨hw_exp, huw, hwmin⟩, _⟩ := existsUnique_lowerEndpoint hS hocc_u
        have hwy : w <+: OnlineSTree.nodeStr state.st y :=
          hwmin _ hedge_xy.dst_explicit (by rw [← hold_str y hy_lt]; exact hedge_uy.isPrefix)
        have hwy' : w <+: y' := hwmin _ hy'_edge.dst_explicit (hstr_u ▸ huy')
        have hxw : OnlineSTree.nodeStr state.st x <+: w := hxu_edge.isPrefix.trans huw
        have hw_y : w = OnlineSTree.nodeStr state.st y := by
          rcases hedge_xy.minimal w hw_exp hxw hwy with hEq | rfl
          · exfalso; have := hEq ▸ hu_pos; have := huw.length_le; omega
          · rfl
        have hw_y' : w = y' := by
          rcases hy'_edge.minimal w hw_exp hxw hwy' with hEq | rfl
          · exfalso; have := hEq ▸ hu_pos; have := huw.length_le; omega
          · rfl
        exact hw_y'.symm.trans hw_y
      subst hy'_eq
      exact (lcstIsSolid_append (T.length - 1) (by omega) _ _).mp hsol'
    · intro hsol
      refine ⟨OnlineSTree.nodeStr state.st y, by rw [hold_str x hx_lt]; exact hedge_xy,
        by rw [← hstr_u, ← hold_str y hy_lt]; exact hedge_uy.isPrefix, ?_⟩
      rw [hold_str x hx_lt]
      exact (lcstIsSolid_append (T.length - 1) (by omega) _ _).mpr hsol
  have hx_not_above : x ∉ above.map Prod.fst := by
    intro hm
    obtain ⟨⟨p, j⟩, hpj_mem, hp_eq⟩ := List.mem_map.mp hm
    dsimp only at hp_eq; subst hp_eq
    obtain ⟨ch, hch_lt, hch_par, _, hch_anc, _⟩ := (habove_mem p j).mp hpj_mem
    obtain ⟨d, hd⟩ := hLCT.wf.exists_depth
    have h1 := hch_anc.depth_le hLCT.wf hd (by simpa [cfg, streeLCSTCfg_N] using hx_lt)
    have h2 := hd ch hch_lt p hch_par; omega
  have hu_not_above : u ∉ above.map Prod.fst := by
    intro hm
    obtain ⟨⟨p, j⟩, hpj_mem, hp_eq⟩ := List.mem_map.mp hm
    dsimp only at hp_eq; subst hp_eq
    obtain ⟨ch, hch_lt, hch_par, _, _, _⟩ := (habove_mem p j).mp hpj_mem
    have hp_lt := hLCT.wf.parent_lt ch hch_lt p hch_par
    simp only [cfg, streeLCSTCfg_N] at hp_lt; omega
  have hN_pos : 0 < (cfg.N : ℝ) := by exact_mod_cast hLCT.wf.root_pos
  have hlog_le1 : Real.logb 2 (cfg.N : ℝ) ≤ Real.logb 2 (cfg.N + 2 : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hN_pos (by linarith)
  have hlog_nn : 0 ≤ Real.logb 2 (cfg.N + 2 : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hdl_spec := h.dashedLabel_spec hS hy_lt hpar_y_old
  have hst_step_ret : (OnlineSTree.step state.st c).ret = (st', .split x y u leaf) := by
    rw [OnlineSTree.step_ret, haux_eq, hst'_eq, hev_eq]
  cases hdl_y : state.lct.dashedLabel.getD y none with
  | some j_y =>
    obtain ⟨hy_ns_T, hlp_y⟩ := (hdl_spec.1 j_y).mp hdl_y
    have hsp_y := LCTState.splay_spec hInv1 (v := y)
      (by simpa [exposeCfg_N, cfg, streeLCSTCfg_N] using hy_lt)
    have hsp_y_log := LCTState.splay_amortized_log hInv1 (v := y)
      (by simpa [exposeCfg_N, cfg, streeLCSTCfg_N] using hy_lt)
    generalize hsp_y_eq : LCTState.splay lct1 y = spY at hsp_y hsp_y_log
    set lct2 := spY.ret
    obtain ⟨rOldY, hrOldY, _, _, _, hplugY, hInv2, _, hy_rt2, hroots2, _, hotherY_nd, _, _⟩ := hsp_y
    have hy_notAnc_x : ¬ TreeAnc cfg.parent y x := by
      intro hanc
      obtain ⟨d, hd⟩ := hLCT.wf.exists_depth
      have := hanc.depth_le hLCT.wf hd (by simpa [cfg, streeLCSTCfg_N] using hx_lt)
      have := hd y (by simpa [cfg, streeLCSTCfg_N] using hy_lt) x hpar_y_old; omega
    have hx_ne_rOldY : x ≠ rOldY := by
      intro hEq; subst rOldY
      have hy_in_x : y ∈ inOrder (toAuxTree lct1.nodes (exposeCfg cfg x).N (some x)) := by
        rw [hplugY]; exact inOrder_plug_cons _ _ y (by simp)
      have := (exposed_root_props hInv1 hx_rt1 hx_pp1 hx_right1).2.2.2.1 y
        (by simpa [exposeCfg_N, cfg, streeLCSTCfg_N] using hy_lt) |>.mp hy_in_x
      exact hy_notAnc_x this
    have hx_rt2 : x ∈ auxRoots lct2 := by
      rw [hroots2]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne_rOldY, hx_rt1⟩)
    have hx_nd2 : getLCT lct2.nodes x = getLCT lct1.nodes x :=
      hotherY_nd x hx_rt1 hx_ne_rOldY x ((hInv1.aux_root_spec x hx_rt1).1.mem_of_root rfl)
    have hx_pp2 : (getLCT lct2.nodes x).pathParent = none := by rw [hx_nd2, hx_pp1]
    have hx_right2 : (getLCT lct2.nodes x).right = none := by rw [hx_nd2, hx_right1]
    have hy_ne_x : y ≠ x := fun hEq => hy_notAnc_x (by rw [hEq]; exact .refl x)
    have hy_min2 : (getLCT lct2.nodes y).minNode = y := by
      obtain ⟨hy_rep2, hP_y2, _, _⟩ := hInv2.aux_root_spec y hy_rt2
      obtain ⟨yRest2, hy_io2⟩ := hInv2.minNode_eq_head hy_rt2
      have hy_in2 : y ∈ (getLCT lct2.nodes y).minNode :: yRest2 := by
        rw [← hy_io2]; exact hy_rep2.mem_of_root rfl
      by_contra hne_min
      have hy_sol1 : (exposeCfg cfg x).isSolid y = true :=
        (hy_io2 ▸ hP_y2).isSolid_of_mem_ne_head hy_in2 (Ne.symm hne_min)
      have hy_ne0 : y ≠ 0 := fun hEq => by
        rw [hEq, h.st_inv.root_parent] at hpar_y_old; simp at hpar_y_old
      exact hy_notAnc_x
        (by simpa [exposeCfg_isSolid, cfg, streeLCSTCfg_parent, hy_ne0, hpar_y_old,
          TreeAnc.refl] using hy_sol1)
    have hy_pp2 : (getLCT lct2.nodes y).pathParent = some x := by
      rw [(hInv2.aux_root_spec y hy_rt2).2.2.1, hy_min2]; exact hpar_y_old
    set lct3 := LCTState.splitEdgeExposed lct2 x y T.length
    have hspl := LCTState.splitEdgeExposed_spec hInv2 hx_rt2 hx_pp2 hx_right2 hy_rt2 hy_ne_x hy_pp2
      (leafIdx := T.length)
    dsimp only at hspl
    rw [hy_min2] at hspl
    obtain ⟨hInv3, _, _, hhl_spl, hpot_spl⟩ := hspl
    set tuples : List (DiTuple ℕ) :=
      ⟨u, (OnlineSTree.getNode st'.nodes u).len, j_y⟩ ::
      ⟨x, (OnlineSTree.getNode st'.nodes x).len, j_x⟩ ::
        above.map (fun pj => ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩)
    have hstep_res := LCSTState.step_of_split_some (show state.st.text.size ≠ 0 by omega)
      hst_step_ret hdl_y
    have hres_ret : (LCSTState.step state c).ret = (⟨st', lct3⟩, tuples) := by
      simpa only [hn, hexp_eq, hexp_ret, hsp_y_eq] using hstep_res.1
    have hres_time : (LCSTState.step state c).time =
        (OnlineSTree.step state.st c).time + (expRes.time + spY.time + above.length + 3) := by
      simpa only [hexp_eq, hexp_ret, hsp_y_eq] using hstep_res.2
    have hInv_lct' : LCTInv cfg' lct3 :=
      hInv3.congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1 hcfg_eq.2.2.2
    have hInv' : LCSTInv ⟨st', lct3⟩ (T ++ [c]) :=
      ⟨hST', by simpa [lcstCfg_of_ne_nil hne', cfg'] using hInv_lct'⟩
    have hdi_x : IsInDi (T ++ [c]) T.length (OnlineSTree.nodeStr st' x)
        (OnlineSTree.nodeStr st' u) := by
      refine ⟨hTpos,
        by rw [hpre_i_eq]
           exact (hST'.parent_iff_isSTreeEdge hS' (by omega) (by omega)).mp hpar_u_new,
        hstr_u ▸ insertionPointStr_prefix_leafStr hiT, ?_⟩
      rwa [hxu_pre_iff]
    have hrep_Di : RepresentsDi (T ++ [c]) T.length (OnlineSTree.nodeStr st') tuples := by
      constructor
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht1
        · refine ⟨OnlineSTree.nodeStr st' leaf, hdi_u, ?_, ?_⟩
          · rw [OnlineSTree.length_nodeStr, hST'.length_longestWord (v := u) (by omega)]
          · rw [hpre_p_eq, hlp_u_eq_y, hlp_y]
        · rcases List.mem_cons.mp ht1 with rfl | ht_map
          · obtain ⟨jx', _, hjx'⟩ := nodeLastPos_nodeStr_isSome h.st_inv hne hx_lt
            have hjx_eq' : j_x = jx' := by rw [hj_x_eq]; simp [cfg, streeLCSTCfg_leafLbl, hjx']
            refine ⟨OnlineSTree.nodeStr st' u, hdi_x, ?_, ?_⟩
            · rw [OnlineSTree.length_nodeStr, hST'.length_longestWord (v := x) (by omega)]
            · rw [hpre_p_eq, hold_str x hx_lt, hjx', hjx_eq']
          · obtain ⟨⟨p, j⟩, hpj_mem, rfl⟩ := List.mem_map.mp ht_map
            exact habove_sound p j hpj_mem
      · intro U V hDi
        obtain ⟨_, hedge, hV_pref, hpre_ns⟩ := hDi
        rw [hpre_i_eq] at hedge
        obtain ⟨p, hp_lt', hp_str⟩ := hST'.exists_node_of_explicit hS' hedge.src_explicit
        obtain ⟨ch, hch_lt', hch_str⟩ := hST'.exists_node_of_explicit hS' hedge.dst_explicit
        have hch_par' : (OnlineSTree.getNode st'.nodes ch).parent = some p :=
          (hST'.parent_iff_isSTreeEdge hS' hp_lt' hch_lt').mpr
            (by rw [hp_str, hch_str]; exact hedge)
        by_cases hchlf : ch = leaf
        · subst ch; rw [hpar_lf] at hch_par'; cases Option.some.inj hch_par'
          exact ⟨⟨u, (OnlineSTree.getNode st'.nodes u).len, j_y⟩, List.mem_cons_self, hp_str⟩
        · by_cases hchu : ch = u
          · subst ch; rw [hpar_u_new] at hch_par'; cases Option.some.inj hch_par'
            exact ⟨⟨x, (OnlineSTree.getNode st'.nodes x).len, j_x⟩,
              List.mem_cons_of_mem _ List.mem_cons_self, hp_str⟩
          · have hch_old : ch < state.st.nodes.size := by omega
            have hch_anc : TreeAnc cfg.parent ch x := (hpref_iff ch hch_old).mp (hch_str ▸ hV_pref)
            have hch_ne_y : ch ≠ y := fun hEq => hy_notAnc_x (hEq ▸ hch_anc)
            have hch_par_old : (OnlineSTree.getNode state.st.nodes ch).parent = some p := by
              rwa [← hold_par ch hch_old hch_ne_y]
            have hp_old : p < state.st.nodes.size :=
              ((h.st_inv.parent_wf ch hch_old).2 p hch_par_old).1
            have hch_ns : cfg.isSolid ch = false := by
              have hi1 : (T.length - 1) + 1 = T.length := by omega
              have hch_ne_lf : V ≠ leafStr (T ++ [c]) T.length := fun hEq =>
                hchlf (hST'.nodeStr_inj hch_lt' (by omega) (hch_str.trans (hEq.trans hstr_lf.symm)))
              have hch_ne_u : V ≠ insertionPointStr (T ++ [c]) T.length := fun hEq =>
                hchu (hST'.nodeStr_inj hch_lt' (by omega) (hch_str.trans (hEq.trans hstr_u.symm)))
              have hp_ne_u : U ≠ insertionPointStr (T ++ [c]) T.length := fun hEq => by
                have := hST'.nodeStr_inj hp_lt' (by omega) (hp_str.trans (hEq.trans hstr_u.symm))
                omega
              rw [lcstPreExposeIsSolid_other_iff (by rwa [hi1])
                (Or.inr (by rwa [hi1])) (Or.inr (by rwa [hi1])),
                ← hp_str, ← hch_str, hold_str p hp_old, hold_str ch hch_old,
                lcstIsSolid_append (T.length - 1) (by omega)] at hpre_ns
              simp [cfg, streeLCSTCfg_isSolid_some hch_par_old, hpre_ns]
            have hpj_mem : (p, cfg.leafLbl p) ∈ above :=
              (habove_mem p (cfg.leafLbl p)).mpr ⟨ch, hch_old, hch_par_old, hch_ns, hch_anc, rfl⟩
            exact ⟨⟨p, (OnlineSTree.getNode st'.nodes p).len, cfg.leafLbl p⟩,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨(p, cfg.leafLbl p), hpj_mem, rfl⟩)), hp_str⟩
    have hnd_tuples : (tuples.map DiTuple.node).Nodup := by
      have hmap : tuples.map DiTuple.node = u :: x :: above.map Prod.fst := by
        simp [tuples, List.map_map, Function.comp_def]
      rw [hmap, List.nodup_cons, List.nodup_cons]
      exact ⟨by simp [show u ≠ x by omega, hu_not_above], hx_not_above, habove_nd⟩
    have hhl_cf : heavyDashedCount cfg' = heavyDashedCount cfg2 :=
      (heavyDashedCount_congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1).symm
    have hpot_cf : splayPotential cfg' lct3 = splayPotential cfg2 lct3 :=
      (splayPotential_congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1).symm
    have hlen_tup : (tuples.length : ℝ) = (above.length : ℝ) + 2 := by simp [tuples]; ring
    refine ⟨by rw [hres_ret]; exact hInv', by rw [hres_ret]; exact hrep_Di,
      by rw [hres_ret]; exact hnd_tuples, ?_, ?_⟩
    · rw [hres_ret]
      change (tuples.length : ℝ) +
        ((heavyDashedCount (lcstCfg st' (T ++ [c])) : ℝ) -
          (heavyDashedCount (lcstCfg state.st T) : ℝ)) ≤ _
      simp only [lcstCfg_of_ne_nil hne, lcstCfg_of_ne_nil hne']
      change (tuples.length : ℝ) + ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤ _
      rw [hhl_cf, hlen_tup]
      change _ ≤ 2 * Real.logb 2 (cfg.N + 2 : ℝ) + 4
      linarith [hcnt_exp, hhl_spl, hlog_le1]
    · rw [hres_ret, hres_time]
      have hdiff : ((OnlineSTree.step state.st c).time +
          (expRes.time + spY.time + above.length + 3) : ℕ) -
          ((OnlineSTree.step state.st c).time : ℝ) =
          (expRes.time : ℝ) + (spY.time : ℝ) + (above.length : ℝ) + 3 := by push_cast; ring
      change (((OnlineSTree.step state.st c).time +
        (expRes.time + spY.time + above.length + 3) : ℕ) : ℝ) -
        ((OnlineSTree.step state.st c).time : ℝ) +
        (lcstPotential ⟨st', lct3⟩ (T ++ [c]) - lcstPotential state T) ≤ _
      rw [hdiff, lcstPotential_eq, lcstPotential_eq]
      simp only [lcstCfg_of_ne_nil hne, lcstCfg_of_ne_nil hne']
      change (expRes.time : ℝ) + (spY.time : ℝ) + (above.length : ℝ) + 3 +
        ((2 * splayPotential cfg' lct3 + 6 * (heavyDashedCount cfg' : ℝ)) -
          (2 * splayPotential cfg state.lct + 6 * (heavyDashedCount cfg : ℝ))) ≤
        38 * Real.logb 2 (cfg.N + 2 : ℝ) + 28
      rw [hpot_cf, hhl_cf]
      have hsp_b : (spY.time : ℝ) +
          2 * (splayPotential (exposeCfg cfg x) lct2 - splayPotential (exposeCfg cfg x) lct1) ≤
          6 * Real.logb 2 (cfg.N : ℝ) + 4 := hsp_y_log.2
      have hpot_spl' : splayPotential cfg2 lct3 - splayPotential (exposeCfg cfg x) lct2 ≤
          Real.logb 2 (cfg.N + 2 : ℝ) := hpot_spl
      linarith [htime_exp, hcnt_exp, hsp_b, hpot_spl', hhl_spl, hlog_le1, hlog_nn]
  | none =>
    have hy_sol_T : lcstIsSolid T (T.length - 1)
        (OnlineSTree.nodeStr state.st x) (OnlineSTree.nodeStr state.st y) := hdl_spec.2.mp hdl_y
    have hy_sol_cfg : cfg.isSolid y = true := by
      simp [cfg, streeLCSTCfg_isSolid_some hpar_y_old, hy_sol_T]
    have hdet_some : ∃ ry, det = some ry := by
      cases det with
      | none =>
        have h1 := hdet_spec y (by simpa [cfg, streeLCSTCfg_N] using hy_lt) hpar_y_old
        rw [hy_sol_cfg] at h1; simp at h1
      | some ry => exact ⟨ry, rfl⟩
    obtain ⟨ry, hry_eq⟩ := hdet_some
    rw [hry_eq] at hdet_spec
    obtain ⟨hry_rt1, hry_ne_x, hrTop_lt, hrTop_par, hrTop_sol, hry_pp1, _, _⟩ := hdet_spec
    have hrTop_eq_y : (getLCT lct1.nodes ry).minNode = y :=
      hLCT.wf.solid_unique x (by simpa [cfg, streeLCSTCfg_N] using hx_lt) _ hrTop_lt
        y (by simpa [cfg, streeLCSTCfg_N] using hy_lt) hrTop_par hpar_y_old hrTop_sol hy_sol_cfg
    set lct2 := LCTState.splitEdgeExposed lct1 x ry T.length
    have hspl := LCTState.splitEdgeExposed_spec hInv1 hx_rt1 hx_pp1 hx_right1 hry_rt1 hry_ne_x
      hry_pp1 (leafIdx := T.length)
    dsimp only at hspl
    rw [hrTop_eq_y] at hspl
    obtain ⟨hInv2, _, _, hhl_spl, hpot_spl⟩ := hspl
    set tuples : List (DiTuple ℕ) :=
      ⟨u, (OnlineSTree.getNode st'.nodes u).len, j_x⟩ ::
        above.map (fun pj => ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩)
    have hstep_res := LCSTState.step_of_split_none (show state.st.text.size ≠ 0 by omega)
      hst_step_ret hdl_y
    have hres_ret : (LCSTState.step state c).ret = (⟨st', lct2⟩, tuples) := by
      simpa only [hn, hexp_eq, hexp_ret, hry_eq, Option.getD_some] using hstep_res.1
    have hres_time : (LCSTState.step state c).time =
        (OnlineSTree.step state.st c).time + (expRes.time + above.length + 2) := by
      simpa only [hexp_eq, hexp_ret] using hstep_res.2
    have hInv_lct' : LCTInv cfg' lct2 :=
      hInv2.congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1 hcfg_eq.2.2.2
    have hInv' : LCSTInv ⟨st', lct2⟩ (T ++ [c]) :=
      ⟨hST', by simpa [lcstCfg_of_ne_nil hne', cfg'] using hInv_lct'⟩
    have hlp_x_eq_y : nodeLastPos T (OnlineSTree.nodeStr state.st x) =
        nodeLastPos T (OnlineSTree.nodeStr state.st y) := by
      have hpreT : prefixOf T (T.length - 1) = T := by
        simp only [prefixOf]; rw [show T.length - 1 + 1 = T.length by omega, List.take_length]
      have h1 := (lcst_edge_lastpos hS (i := T.length - 1) (by omega)
        (by rw [hpreT]; exact (h.st_inv.parent_iff_isSTreeEdge hS hx_lt hy_lt).mp hpar_y_old)).mp
        hy_sol_T
      rwa [hpreT] at h1
    have hrep_Di : RepresentsDi (T ++ [c]) T.length (OnlineSTree.nodeStr st') tuples := by
      constructor
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht_map
        · obtain ⟨jx', _, hjx'⟩ := nodeLastPos_nodeStr_isSome h.st_inv hne hx_lt
          have hjx_eq' : j_x = jx' := by rw [hj_x_eq]; simp [cfg, streeLCSTCfg_leafLbl, hjx']
          refine ⟨OnlineSTree.nodeStr st' leaf, hdi_u, ?_, ?_⟩
          · rw [OnlineSTree.length_nodeStr, hST'.length_longestWord (v := u) (by omega)]
          · rw [hpre_p_eq, hlp_u_eq_y, ← hlp_x_eq_y, hjx', hjx_eq']
        · obtain ⟨⟨p, j⟩, hpj_mem, rfl⟩ := List.mem_map.mp ht_map
          exact habove_sound p j hpj_mem
      · intro U V hDi
        obtain ⟨_, hedge, hV_pref, hpre_ns⟩ := hDi
        rw [hpre_i_eq] at hedge
        obtain ⟨p, hp_lt', hp_str⟩ := hST'.exists_node_of_explicit hS' hedge.src_explicit
        obtain ⟨ch, hch_lt', hch_str⟩ := hST'.exists_node_of_explicit hS' hedge.dst_explicit
        have hch_par' : (OnlineSTree.getNode st'.nodes ch).parent = some p :=
          (hST'.parent_iff_isSTreeEdge hS' hp_lt' hch_lt').mpr
            (by rw [hp_str, hch_str]; exact hedge)
        by_cases hchlf : ch = leaf
        · subst ch; rw [hpar_lf] at hch_par'; cases Option.some.inj hch_par'
          exact ⟨⟨u, (OnlineSTree.getNode st'.nodes u).len, j_x⟩, List.mem_cons_self, hp_str⟩
        · by_cases hchu : ch = u
          · subst ch; rw [hpar_u_new] at hch_par'; cases Option.some.inj hch_par'
            exfalso
            rw [← hp_str, ← hch_str, hxu_pre_iff] at hpre_ns
            exact hpre_ns hy_sol_T
          · have hch_old : ch < state.st.nodes.size := by omega
            have hch_anc : TreeAnc cfg.parent ch x := (hpref_iff ch hch_old).mp (hch_str ▸ hV_pref)
            have hch_ne_y : ch ≠ y := fun hEq => by
              subst ch
              obtain ⟨d, hd⟩ := hLCT.wf.exists_depth
              have := hch_anc.depth_le hLCT.wf hd (by simpa [cfg, streeLCSTCfg_N] using hx_lt)
              have := hd y (by simpa [cfg, streeLCSTCfg_N] using hy_lt) x hpar_y_old; omega
            have hch_par_old : (OnlineSTree.getNode state.st.nodes ch).parent = some p := by
              rwa [← hold_par ch hch_old hch_ne_y]
            have hp_old : p < state.st.nodes.size :=
              ((h.st_inv.parent_wf ch hch_old).2 p hch_par_old).1
            have hch_ns : cfg.isSolid ch = false := by
              have hi1 : (T.length - 1) + 1 = T.length := by omega
              have hch_ne_lf : V ≠ leafStr (T ++ [c]) T.length := fun hEq =>
                hchlf (hST'.nodeStr_inj hch_lt' (by omega) (hch_str.trans (hEq.trans hstr_lf.symm)))
              have hch_ne_u : V ≠ insertionPointStr (T ++ [c]) T.length := fun hEq =>
                hchu (hST'.nodeStr_inj hch_lt' (by omega) (hch_str.trans (hEq.trans hstr_u.symm)))
              have hp_ne_u : U ≠ insertionPointStr (T ++ [c]) T.length := fun hEq => by
                have := hST'.nodeStr_inj hp_lt' (by omega) (hp_str.trans (hEq.trans hstr_u.symm))
                omega
              rw [lcstPreExposeIsSolid_other_iff (by rwa [hi1])
                (Or.inr (by rwa [hi1])) (Or.inr (by rwa [hi1])),
                ← hp_str, ← hch_str, hold_str p hp_old, hold_str ch hch_old,
                lcstIsSolid_append (T.length - 1) (by omega)] at hpre_ns
              simp [cfg, streeLCSTCfg_isSolid_some hch_par_old, hpre_ns]
            have hpj_mem : (p, cfg.leafLbl p) ∈ above :=
              (habove_mem p (cfg.leafLbl p)).mpr ⟨ch, hch_old, hch_par_old, hch_ns, hch_anc, rfl⟩
            exact ⟨⟨p, (OnlineSTree.getNode st'.nodes p).len, cfg.leafLbl p⟩,
              List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨(p, cfg.leafLbl p), hpj_mem, rfl⟩), hp_str⟩
    have hnd_tuples : (tuples.map DiTuple.node).Nodup := by
      have hmap : tuples.map DiTuple.node = u :: above.map Prod.fst := by
        simp [tuples, List.map_map, Function.comp_def]
      rw [hmap, List.nodup_cons]
      exact ⟨hu_not_above, habove_nd⟩
    have hhl_cf : heavyDashedCount cfg' = heavyDashedCount cfg2 :=
      (heavyDashedCount_congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1).symm
    have hpot_cf : splayPotential cfg' lct2 = splayPotential cfg2 lct2 :=
      (splayPotential_congr_same_parent hcfg_eq.1 hcfg_eq.2.1 hcfg_eq.2.2.1).symm
    have hlen_tup : (tuples.length : ℝ) = (above.length : ℝ) + 1 := by simp [tuples]
    refine ⟨by rw [hres_ret]; exact hInv', by rw [hres_ret]; exact hrep_Di,
      by rw [hres_ret]; exact hnd_tuples, ?_, ?_⟩
    · rw [hres_ret]
      change (tuples.length : ℝ) +
        ((heavyDashedCount (lcstCfg st' (T ++ [c])) : ℝ) -
          (heavyDashedCount (lcstCfg state.st T) : ℝ)) ≤ _
      simp only [lcstCfg_of_ne_nil hne, lcstCfg_of_ne_nil hne']
      change (tuples.length : ℝ) + ((heavyDashedCount cfg' : ℝ) - (heavyDashedCount cfg : ℝ)) ≤ _
      rw [hhl_cf, hlen_tup]
      change _ ≤ 2 * Real.logb 2 (cfg.N + 2 : ℝ) + 4
      linarith [hcnt_exp, hhl_spl, hlog_le1]
    · rw [hres_ret, hres_time]
      have hdiff : ((OnlineSTree.step state.st c).time + (expRes.time + above.length + 2) : ℕ) -
          ((OnlineSTree.step state.st c).time : ℝ) =
          (expRes.time : ℝ) + (above.length : ℝ) + 2 := by push_cast; ring
      change (((OnlineSTree.step state.st c).time + (expRes.time + above.length + 2) : ℕ) : ℝ) -
        ((OnlineSTree.step state.st c).time : ℝ) +
        (lcstPotential ⟨st', lct2⟩ (T ++ [c]) - lcstPotential state T) ≤ _
      rw [hdiff, lcstPotential_eq, lcstPotential_eq]
      simp only [lcstCfg_of_ne_nil hne, lcstCfg_of_ne_nil hne']
      change (expRes.time : ℝ) + (above.length : ℝ) + 2 +
        ((2 * splayPotential cfg' lct2 + 6 * (heavyDashedCount cfg' : ℝ)) -
          (2 * splayPotential cfg state.lct + 6 * (heavyDashedCount cfg : ℝ))) ≤
        38 * Real.logb 2 (cfg.N + 2 : ℝ) + 28
      rw [hpot_cf, hhl_cf]
      have hpot_spl' : splayPotential cfg2 lct2 - splayPotential (exposeCfg cfg x) lct1 ≤
          Real.logb 2 (cfg.N + 2 : ℝ) := hpot_spl
      linarith [htime_exp, hcnt_exp, hpot_spl', hhl_spl, hlog_le1, hlog_nn]

/-- Unified single-step specification of `LCSTState.step` (combining base, attach, and split):
preserves `LCSTInv`, reports exact duplicate-free `RepresentsDi` for `T ≠ []`, maintains
`O(n)` space, and satisfies the amortized `O(log B)` time and `|D_i|` bounds under any uniform
size cap `B ≥ T.length + 1`. -/
theorem LCSTState.step_spec {state : LCSTState α} {T : List α} (h : LCSTInv state T) (c : α)
    (hS' : HasLeadingSentinel (T ++ [c])) {B : ℕ} (hB : T.length + 1 ≤ B) :
    let res := LCSTState.step state c
    let state' := res.ret.1
    let tuples := res.ret.2
    let L := 4 * Nat.log 2 (B + 2) + 5
    LCSTInv state' (T ++ [c]) ∧
    state'.spaceSize ≤ 14 * (T.length + 1) + 3 ∧
    (0 < T.length →
      RepresentsDi (T ++ [c]) T.length (OnlineSTree.nodeStr state'.st) tuples ∧
      (tuples.map DiTuple.node).Nodup) ∧
    (tuples.length : ℝ) +
      ((heavyDashedCount (lcstCfg state'.st (T ++ [c])) : ℝ) -
        (heavyDashedCount (lcstCfg state.st T) : ℝ)) ≤
      (2 * Nat.log 2 (B + 2) + 8 : ℝ) ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential state'.st * L : ℕ) : ℝ) + lcstPotential state' (T ++ [c]) ≤
      ((OnlineSTree.weinerPotential state.st * L : ℕ) : ℝ) + lcstPotential state T +
        (78 * Nat.log 2 (B + 2) + 174 : ℝ) := by
  have hmaxB : OnlineSTree.maxOutDeg state.st.nodes ≤ B :=
    (h.st_inv.maxOutDeg_le_card_toFinset.trans (List.toFinset_card_le T)).trans (by omega)
  have hweiner := OnlineSTree.weiner_online_step_amortized h.st_inv c hmaxB
  have hweiner_r : ((OnlineSTree.step state.st c).time : ℝ) +
      ((OnlineSTree.weinerPotential (OnlineSTree.step state.st c).ret.1 *
        (4 * Nat.log 2 (B + 2) + 5) : ℕ) : ℝ) ≤
      ((OnlineSTree.weinerPotential state.st * (4 * Nat.log 2 (B + 2) + 5) : ℕ) : ℝ) +
        (40 * Nat.log 2 (B + 2) + 70 : ℝ) := by
    exact_mod_cast hweiner.2
  have hN_le : state.st.nodes.size + 2 ≤ 2 * (B + 1) + 2 := by
    have := h.st_inv.nodes_size_le; omega
  have hlog_N : Real.logb 2 (state.st.nodes.size + 2 : ℝ) ≤ (Nat.log 2 (B + 2) + 2 : ℝ) := by
    have h1 : Real.logb 2 (state.st.nodes.size + 2 : ℝ) ≤
        Real.logb 2 (2 * (B + 1) + 2 : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hN_le)
    exact h1.trans logb_two_double_le
  by_cases hT : T = []
  · subst hT
    obtain ⟨hInv', htup, htime, hhl, hpot⟩ := lcst_step_spec_base h c
    have hst_eq : (LCSTState.step state c).ret.1.st = (OnlineSTree.step state.st c).ret.1 :=
      LCSTState.step_ret_st state c
    refine ⟨hInv', hInv'.spaceSize_le, fun hpos => by simp at hpos, ?_, ?_⟩
    · simp only [List.nil_append]
      rw [htup]; simp only [List.length_nil, Nat.cast_zero, zero_add]
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (B + 2) : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [List.nil_append]
      rw [hst_eq, htime, Nat.cast_add, Nat.cast_one]
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (B + 2) : ℝ) := Nat.cast_nonneg _
      linarith
  · have hst_eq : (LCSTState.step state c).ret.1.st = (OnlineSTree.step state.st c).ret.1 :=
      LCSTState.step_ret_st state c
    cases hEv : (OnlineSTree.stepAux state.st c).ret.2.1 with
    | attach u lf =>
      obtain ⟨hInv', hrep, hnd, hcnt, hlct_t⟩ := lcst_step_spec_attach h hT hS' hEv
      refine ⟨hInv', by simpa using hInv'.spaceSize_le, fun _ => ⟨hrep, hnd⟩, ?_, ?_⟩
      · linarith
      · rw [hst_eq]; linarith
    | split x y u lf =>
      obtain ⟨hInv', hrep, hnd, hcnt, hlct_t⟩ := lcst_step_spec_split h hT hS' hEv
      refine ⟨hInv', by simpa using hInv'.spaceSize_le, fun _ => ⟨hrep, hnd⟩, ?_, ?_⟩
      · linarith
      · rw [hst_eq]; linarith

/-- Telescoping bound for `LCSTState.buildFrom` over suffix `S` appended to prefix `T`. -/
theorem LCSTState.buildFrom_spec {state : LCSTState α} {T S : List α} (h : LCSTInv state T)
    (hS : HasLeadingSentinel (T ++ S)) {B : ℕ} (hB : (T ++ S).length ≤ B) :
    let res := LCSTState.buildFrom state S
    let L := 4 * Nat.log 2 (B + 2) + 5
    LCSTInv res.ret (T ++ S) ∧
    res.ret.spaceSize ≤ 14 * (T ++ S).length + 3 ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential res.ret.st * L : ℕ) : ℝ) + lcstPotential res.ret (T ++ S) ≤
      ((OnlineSTree.weinerPotential state.st * L : ℕ) : ℝ) + lcstPotential state T +
        (S.length : ℝ) * (78 * Nat.log 2 (B + 2) + 174 : ℝ) := by
  induction S generalizing state T with
  | nil =>
    simp [LCSTState.buildFrom_nil, h, h.spaceSize_le]
  | cons c cs ih =>
    have hS_step : HasLeadingSentinel (T ++ [c]) := by
      have h1 : T ++ [c] = prefixOf (T ++ c :: cs) T.length := by
        simp only [prefixOf]
        rw [show T ++ c :: cs = (T ++ [c]) ++ cs by simp,
          List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rw [h1]; exact hS.prefixOf T.length
    have hB_step : T.length + 1 ≤ B := by simp at hB; omega
    have hstep := LCSTState.step_spec h c hS_step hB_step
    have hS_rest : HasLeadingSentinel ((T ++ [c]) ++ cs) := by simpa [List.append_assoc] using hS
    have hB_rest : ((T ++ [c]) ++ cs).length ≤ B := by simpa [List.append_assoc] using hB
    have hrec := ih hstep.1 hS_rest hB_rest
    simp only [LCSTState.buildFrom_cons, TimeM.ret_bind, TimeM.time_bind]
    refine ⟨by simpa [List.append_assoc] using hrec.1,
      by simpa [List.append_assoc] using hrec.2.1, ?_⟩
    have hrec_t : ((LCSTState.buildFrom (LCSTState.step state c).ret.1 cs).time : ℝ) +
        ((OnlineSTree.weinerPotential
          (LCSTState.buildFrom (LCSTState.step state c).ret.1 cs).ret.st *
            (4 * Nat.log 2 (B + 2) + 5) : ℕ) : ℝ) +
        lcstPotential (LCSTState.buildFrom (LCSTState.step state c).ret.1 cs).ret (T ++ c :: cs) ≤
        ((OnlineSTree.weinerPotential (LCSTState.step state c).ret.1.st *
            (4 * Nat.log 2 (B + 2) + 5) : ℕ) : ℝ) +
        lcstPotential (LCSTState.step state c).ret.1 (T ++ [c]) +
        (cs.length : ℝ) * (78 * Nat.log 2 (B + 2) + 174 : ℝ) := by
      simpa [List.append_assoc] using hrec.2.2
    have hstep_t := hstep.2.2.2.2
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Theorem 2 (`thm:lcst_complexity`, `main.tex:347-351`)**:
For any string `T` of length `n` with a unique leading sentinel `$` (`HasLeadingSentinel T`):
1. `LCSTState.buildOnline T` builds `LCST(T)` online in `O(n)` working space
   (`spaceSize ≤ 14 * n + 3`) and `O(n log n)` total time
   (`time ≤ n * (78 * Nat.log 2 (n + 2) + 174)`), maintaining exact dashed-edge leaf labels
   (`LCSTInv.dashedLabel_spec`);
2. Streaming `T` online via `LCSTState.step` reports, at every step `1 ≤ i < n`, an exact
   duplicate-free tuple list representing `D_i` together with `lastPos_{T_{i-1}}(u)`
   (`RepresentsDi T i (OnlineSTree.nodeStr st_i) D_i`), with total emitted tuple count
   `∑ |D_i| ≤ n * (2 * Nat.log 2 (n + 2) + 8)` (`O(n log n)`). -/
theorem lcst_online_complexity (T : List α) (hS : HasLeadingSentinel T) :
    let res := LCSTState.buildOnline T
    LCSTInv res.ret T ∧
    res.ret.spaceSize ≤ 14 * T.length + 3 ∧
    res.time ≤ T.length * (78 * Nat.log 2 (T.length + 2) + 174) ∧
    (∀ (k : ℕ) (hk : k < T.length),
      let st_k := (LCSTState.buildOnline (T.take k)).ret
      let step_k := LCSTState.step st_k T[k]
      LCSTInv step_k.ret.1 (prefixOf T k) ∧
      step_k.ret.1.spaceSize ≤ 14 * (k + 1) + 3 ∧
      (0 < k →
        RepresentsDi T k (OnlineSTree.nodeStr step_k.ret.1.st) step_k.ret.2 ∧
        (step_k.ret.2.map DiTuple.node).Nodup)) ∧
    (∑ k ∈ Finset.range T.length,
      if hk : k < T.length then
        (LCSTState.step (LCSTState.buildOnline (T.take k)).ret T[k]).ret.2.length
      else 0) ≤ T.length * (2 * Nat.log 2 (T.length + 2) + 8) := by
  obtain ⟨hInv0, hpot0, hhl0⟩ := lcstInv_empty (α := α)
  have hbuild := LCSTState.buildFrom_spec hInv0 (S := T) (B := T.length) (by simpa using hS)
    (by simp)
  simp only [List.nil_append] at hbuild
  have htime_nat : (LCSTState.buildOnline T).time ≤
      T.length * (78 * Nat.log 2 (T.length + 2) + 174) := by
    have hr := hbuild.2.2
    have hnn1 : (0 : ℝ) ≤
        ((OnlineSTree.weinerPotential (LCSTState.buildOnline T).ret.st *
          (4 * Nat.log 2 (T.length + 2) + 5) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ lcstPotential (LCSTState.buildOnline T).ret T := lcstPotential_nonneg _ _
    have hwp0 : OnlineSTree.weinerPotential (LCSTState.empty : LCSTState α).st = 0 :=
      OnlineSTree.weinerPotential_empty
    have hle_r : ((LCSTState.buildOnline T).time : ℝ) ≤
        ((T.length * (78 * Nat.log 2 (T.length + 2) + 174) : ℕ) : ℝ) := by
      rw [LCSTState.buildOnline_eq] at hnn1 hnn2 ⊢
      rw [hwp0, hpot0] at hr
      simp only [Nat.zero_mul, Nat.cast_zero, zero_add] at hr
      push_cast
      linarith
    exact_mod_cast hle_r
  have hbuild_append : ∀ (s : LCSTState α) (A B : List α),
      (LCSTState.buildFrom s (A ++ B)).ret =
        (LCSTState.buildFrom (LCSTState.buildFrom s A).ret B).ret := by
    intro s A B
    induction A generalizing s with
    | nil => simp [LCSTState.buildFrom_nil]
    | cons a as ih =>
      simp only [List.cons_append, LCSTState.buildFrom_cons, TimeM.ret_bind]
      exact ih (LCSTState.step s a).ret.1
  have hstep_take : ∀ (k : ℕ) (hk : k < T.length),
      (LCSTState.step (LCSTState.buildOnline (T.take k)).ret T[k]).ret.1 =
        (LCSTState.buildOnline (T.take (k + 1))).ret := by
    intro k hk
    have htk : T.take (k + 1) = T.take k ++ [T[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp
    rw [LCSTState.buildOnline_eq, LCSTState.buildOnline_eq, htk, hbuild_append]
    simp [LCSTState.buildFrom_cons, LCSTState.buildFrom_nil]
  have hInv_take : ∀ (k : ℕ) (hk : k ≤ T.length),
      LCSTInv (LCSTState.buildOnline (T.take k)).ret (T.take k) := by
    intro k hk
    cases k with
    | zero => simpa [LCSTState.buildOnline_eq, LCSTState.buildFrom_nil] using hInv0
    | succ m =>
      have hS_m : HasLeadingSentinel (T.take (m + 1)) := hS.prefixOf m
      exact (LCSTState.buildFrom_spec hInv0 (S := T.take (m + 1)) (B := T.length)
        (by simpa using hS_m) (by simp)).1
  have hprefix : ∀ (k : ℕ) (hk : k < T.length),
      let st_k := (LCSTState.buildOnline (T.take k)).ret
      let step_k := LCSTState.step st_k T[k]
      LCSTInv step_k.ret.1 (prefixOf T k) ∧
      step_k.ret.1.spaceSize ≤ 14 * (k + 1) + 3 ∧
      (0 < k →
        RepresentsDi T k (OnlineSTree.nodeStr step_k.ret.1.st) step_k.ret.2 ∧
        (step_k.ret.2.map DiTuple.node).Nodup) := by
    intro k hk
    have hInv_k := hInv_take k (by omega)
    have htk : T.take k ++ [T[k]] = prefixOf T k := by
      simp only [prefixOf]
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; simp
    have hS_k : HasLeadingSentinel (T.take k ++ [T[k]]) := htk ▸ hS.prefixOf k
    have hlen_k : (T.take k).length = k := List.length_take_of_le (by omega)
    have hstep := LCSTState.step_spec hInv_k T[k] hS_k (B := T.length) (by rw [hlen_k]; omega)
    refine ⟨htk ▸ hstep.1, by simpa [hlen_k] using hstep.2.1, fun hkpos => ?_⟩
    obtain ⟨hrep, hnd⟩ := hstep.2.2.1 (by omega)
    rw [htk, hlen_k] at hrep
    have hrep_T : RepresentsDi T k (OnlineSTree.nodeStr (LCSTState.step
        (LCSTState.buildOnline (T.take k)).ret T[k]).ret.1.st)
        (LCSTState.step (LCSTState.buildOnline (T.take k)).ret T[k]).ret.2 := by
      have hpre_eq1 : prefixOf (prefixOf T k) k = prefixOf T k := by
        simp [prefixOf, List.take_take]
      have hpre_eq2 : prefixOf (prefixOf T k) (k - 1) = prefixOf T (k - 1) := by
        simp only [prefixOf, List.take_take, Nat.min_eq_left (by omega : k - 1 + 1 ≤ k + 1)]
      have hleaf_eq : leafStr (prefixOf T k) k = leafStr T k := leafStr_prefixOf le_rfl
      have hDi_iff : ∀ u v, IsInDi (prefixOf T k) k u v ↔ IsInDi T k u v := by
        intro u v
        rw [isInDi_iff, isInDi_iff, hpre_eq1, hleaf_eq]
        refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          not_congr ?_
        have hsol_iff : ∀ a b, lcstIsSolid (prefixOf T k) (k - 1) a b ↔
            lcstIsSolid T (k - 1) a b := by
          have haux : ∀ m ≤ k - 1, ∀ a b,
              lcstIsSolid (prefixOf T k) m a b ↔ lcstIsSolid T m a b := by
            intro m
            induction m with
            | zero => intro _ _ _; simp [lcstIsSolid_zero]
            | succ m ihm =>
              intro hm a b
              have hlf : leafStr (prefixOf T k) (m + 1) = leafStr T (m + 1) :=
                leafStr_prefixOf (by omega)
              simp only [lcstIsSolid_succ_iff, hlf]
              by_cases hb : b <+: leafStr T (m + 1)
              · simp [hb]
              · by_cases ha : a <+: leafStr T (m + 1)
                · simp [hb, ha]
                · simp only [hb, ha, ↓reduceIte]; exact ihm (by omega) a b
          exact haux (k - 1) le_rfl
        have hins_eq : insertionPointStr (prefixOf T k) ((k - 1) + 1) =
            insertionPointStr T ((k - 1) + 1) := by
          have hk1 : (k - 1) + 1 = k := by omega
          rw [hk1]
          have hkt : k < (prefixOf T k).length := by rw [length_prefixOf hk]; omega
          have hsp1 := insertionPointLen_spec hkpos hkt
          have hsp2 := insertionPointLen_spec hkpos hk
          rw [hpre_eq1, hpre_eq2] at hsp1
          have hlen_eq : insertionPointLen (prefixOf T k) k = insertionPointLen T k := by
            apply le_antisymm
            · by_contra hgt
              exact hsp2.2.2 _ (by omega) (by have := hsp1.1; omega) hsp1.2.1
            · by_contra hgt
              exact hsp1.2.2 _ (by omega) (by have := hsp2.1; omega) hsp2.2.1
          have hp1 := List.prefix_iff_eq_take.mp (insertionPointStr_prefix_leafStr hkt)
          have hp2 := List.prefix_iff_eq_take.mp (insertionPointStr_prefix_leafStr hk)
          rw [length_insertionPointStr hkpos hkt, hlen_eq, hleaf_eq] at hp1
          rw [length_insertionPointStr hkpos hk] at hp2
          exact hp1.trans hp2.symm
        set m := k - 1
        have hkm : m + 1 = k := by omega
        have hleaf_m : leafStr (prefixOf T k) (m + 1) = leafStr T (m + 1) := by
          rwa [hkm]
        have hins_m : insertionPointStr (prefixOf T k) (m + 1) = insertionPointStr T (m + 1) :=
          hins_eq
        by_cases hvlf : v = leafStr T (m + 1)
        · exact iff_of_false
            (by rw [hvlf, ← hleaf_m]; exact lcstPreExposeIsSolid_leaf _ _ _)
            (by rw [hvlf]; exact lcstPreExposeIsSolid_leaf _ _ _)
        · by_cases hcase1 : ¬ IsExplicitNode (prefixOf T m) (insertionPointStr T (m + 1)) ∧
              u = insertionPointStr T (m + 1)
          · have hl : lcstPreExposeIsSolid (prefixOf T k) m u v := by
              rw [hcase1.2, ← hins_m]
              exact lcstPreExposeIsSolid_split_src (by rw [hpre_eq2, hins_m]; exact hcase1.1)
                (by rw [hleaf_m]; exact hvlf)
            have hr : lcstPreExposeIsSolid T m u v := by
              rw [hcase1.2]
              exact lcstPreExposeIsSolid_split_src hcase1.1 hvlf
            exact iff_of_true hl hr
          · by_cases hcase2 : ¬ IsExplicitNode (prefixOf T m) (insertionPointStr T (m + 1)) ∧
                v = insertionPointStr T (m + 1)
            · have hu_ne : u ≠ insertionPointStr T (m + 1) := fun hEq => hcase1 ⟨hcase2.1, hEq⟩
              rw [hcase2.2, ← hins_m,
                lcstPreExposeIsSolid_split_dst_iff (by rw [hpre_eq2, hins_m]; exact hcase2.1)
                  (by rw [hins_m, hleaf_m]; exact hcase2.2 ▸ hvlf)
                  (by rw [hins_m]; exact hu_ne),
                hins_m,
                lcstPreExposeIsSolid_split_dst_iff hcase2.1 (hcase2.2 ▸ hvlf) hu_ne]
              simp only [hpre_eq2, hsol_iff]
            · have hu_or : IsExplicitNode (prefixOf T m) (insertionPointStr T (m + 1)) ∨
                  u ≠ insertionPointStr T (m + 1) :=
                or_iff_not_imp_left.mpr fun hne hu => hcase1 ⟨hne, hu⟩
              have hv_or : IsExplicitNode (prefixOf T m) (insertionPointStr T (m + 1)) ∨
                  v ≠ insertionPointStr T (m + 1) :=
                or_iff_not_imp_left.mpr fun hne hv => hcase2 ⟨hne, hv⟩
              rw [lcstPreExposeIsSolid_other_iff (by rw [hleaf_m]; exact hvlf)
                (by rw [hpre_eq2, hins_m]; exact hu_or)
                (by rw [hpre_eq2, hins_m]; exact hv_or),
                lcstPreExposeIsSolid_other_iff hvlf hu_or hv_or]
              exact hsol_iff u v
      constructor
      · intro t ht
        obtain ⟨v, hDi, hd, hlp⟩ := hrep.1 t ht
        exact ⟨v, (hDi_iff _ _).mp hDi, hd, by rwa [hpre_eq2] at hlp⟩
      · intro u v hDi
        exact hrep.2 u v ((hDi_iff u v).mpr hDi)
    exact ⟨hrep_T, hnd⟩
  have hsum_Di : (∑ k ∈ Finset.range T.length,
      if hk : k < T.length then
        (LCSTState.step (LCSTState.buildOnline (T.take k)).ret T[k]).ret.2.length
      else 0) ≤ T.length * (2 * Nat.log 2 (T.length + 2) + 8) := by
    have htele : ∀ m ≤ T.length,
        (∑ k ∈ Finset.range m,
          ((if hk : k < T.length then
              (LCSTState.step (LCSTState.buildOnline (T.take k)).ret T[k]).ret.2.length
            else 0 : ℕ) : ℝ)) +
          (heavyDashedCount (lcstCfg (LCSTState.buildOnline (T.take m)).ret.st (T.take m)) : ℝ) ≤
        (m : ℝ) * (2 * Nat.log 2 (T.length + 2) + 8 : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [lcstCfg_nil] at hhl0
        simp [LCSTState.buildOnline_eq, LCSTState.buildFrom_nil, hhl0]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        have hmT : m < T.length := by omega
        have hInv_m := hInv_take m (by omega)
        have htk : T.take m ++ [T[m]] = T.take (m + 1) := by
          rw [List.take_add_one, List.getElem?_eq_getElem hmT]; simp
        have hS_m : HasLeadingSentinel (T.take m ++ [T[m]]) := htk ▸ hS.prefixOf m
        have hlen_m : (T.take m).length = m := List.length_take_of_le (by omega)
        have hstep := LCSTState.step_spec hInv_m T[m] hS_m (B := T.length) (by rw [hlen_m]; omega)
        have hstep_cnt := hstep.2.2.2.1
        rw [hstep_take m hmT, htk] at hstep_cnt
        have hih := ih (by omega)
        simp only [hmT, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
        linarith
    have hfull := htele T.length le_rfl
    have hnn : (0 : ℝ) ≤
        (heavyDashedCount (lcstCfg (LCSTState.buildOnline (T.take T.length)).ret.st
          (T.take T.length)) : ℝ) := Nat.cast_nonneg _
    have hle_r : ((∑ k ∈ Finset.range T.length,
        if hk : k < T.length then
          (LCSTState.step (LCSTState.buildOnline (T.take k)).ret T[k]).ret.2.length
        else 0 : ℕ) : ℝ) ≤
        ((T.length * (2 * Nat.log 2 (T.length + 2) + 8) : ℕ) : ℝ) := by
      push_cast at hfull ⊢
      linarith
    exact_mod_cast hle_r
  exact ⟨hbuild.1, hbuild.2.1, htime_nat, hprefix, hsum_Di⟩

end SplitStepAndTheorem2

end Papers.arxiv_2607_00612
