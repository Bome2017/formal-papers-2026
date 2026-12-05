module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.LubyMISActSetup2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Property (A2) Active-Subgraph Extension for MIS

This module completes `misExtendActProg`, the strict-CREW Property (A2) active-subgraph reduction
for Maximal Independent Set (**Corollary~\ref{cor:mis-linear}**, `main.tex` L472–477). Building on
the setup stages in `LubyMISActSetup` and `LubyMISActSetup2`, it filters each surviving vertex's
internal adjacency slice into the compacted CSR array `hData`, proves `CSRGraph H`, and verifies
exact partial-solution combination soundness (`MISSolValid G (U ∪ W_act)`).

## Main definitions

- `misExtendActFillThreadProg`: per-vertex strict-CREW thread filling one row of `hData`.
- `misExtendActFillProg`: parallel `hData` fill and output register/array packaging.
- `misExtendActProg`: complete strict-CREW Property (A2) active-subgraph reduction.

## Main results

- `eval_misExtendActProg`: exact strict-CREW specification matching
  `ExtendableGraphProblem.extendAct_spec` with `cA = 2000` and `dA = 1`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Stage 4: Parallel `hData` Fill (`misExtendActFillProg`) -/

/-- Per-vertex strict-CREW thread body for Stage 4: filters `[leftDel[v], rightDel[v])` by
`statusArr` via `filterProg` and writes `posArr[u]` into `hData[hOff[q]..hOff[q+1])`. -/
def misExtendActFillThreadProg : PRAMProg :=
  .seq (.setReg 11 (.load 8 (.reg 10))) <|
  .seq (.setReg 12 (.load 2 (.reg 11))) <|
  .seq (.setReg 13 (.sub (.load 3 (.reg 11)) (.reg 12))) <|
  .seq (.setReg 14 (.load 12 (.reg 10))) <|
  .seq (.allocFill 16 15 (.reg 13) (.load 1 (.add (.reg 12) (.reg 15)))) <|
  .seq (.allocFill 17 15 (.reg 13) (.load 9 (.load 1 (.add (.reg 12) (.reg 15))))) <|
  .seq (.call [.reg 13] [16, 17] [7] [18] filterProg) <|
  .parWrite 15 (.reg 7) (.const 1) 13 (.add (.reg 14) (.reg 15)) (.load 10 (.load 18 (.reg 15)))

/-- Stage 4 of `misExtendActProg`: runs `misExtendActFillThreadProg` for all `q < n'` in parallel
and packages outputs `env 0..1 = [n', m']` and `arr 0..4 = [hOff, hData, origId, aux0, aux1]`. -/
def misExtendActFillProg : PRAMProg :=
  .seq (.parFor 10 (.reg 4) misExtendActFillThreadProg) <|
  .seq (.copyArrReg 0 12) <|
  .seq (.copyArrReg 1 13) <|
  .seq (.copyArrReg 2 8) <|
  .seq (.copyArrReg 3 14) <|
  .seq (.copyArrReg 4 15) <|
  .seq (.setReg 0 (.reg 4)) <|
  .setReg 1 (.reg 6)

/-- Complete strict-CREW Property (A2) active-subgraph reduction for MIS. -/
def misExtendActProg : PRAMProg :=
  .seq misExtendActAliveProg <|
  .seq misExtendActIndexProg <|
  .seq misExtendActSetup2Prog misExtendActFillProg

/-- Helper: second half of `misExtendActFillThreadProg` (`call filterProg; parWrite 13`). -/
private theorem eval_misExtendActFillThreadPart2 {w n lo hi q : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {s s16 st6 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hqLt : q < filterCount (misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5))
      (hi - lo))
    (hs16A10NA : ¬ AllocUnder s16.scope s16.nextArr (s16.arrEnv 10))
    (hOffStep : s16.mem (s16.arrEnv 12) (q + 1) = s16.mem (s16.arrEnv 12) q +
      (G.comap (misSurvEmb (solArr := s.arrEnv 5) hCut)).degree ⟨q, hqLt⟩)
    (hOffQ1Le : s16.mem (s16.arrEnv 12) (q + 1) ≤ 2 * G.edgeFinset.card)
    (hs16Stat : ∀ v ∈ W_act, s16.mem (s16.arrEnv 9) v.1 =
      if ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 then 1 else 0)
    (hs16Pos : ∀ q', s16.mem (s16.arrEnv 10) (misSurvEmb (solArr := s.arrEnv 5) hCut q').1 = q'.1)
    (hst6Sc : st6.scope = q :: s16.nextArr :: s16.scope) (hst6Nx : st6.nextArr = 2)
    (hst6E13 : st6.env 13 =
      s.mem (s.arrEnv 3) (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1 -
      s.mem (s.arrEnv 2) (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1)
    (hst6E14 : st6.env 14 = s16.mem (s16.arrEnv 12) q)
    (hst6A10 : st6.arrEnv 10 = s16.arrEnv 10)
    (hst6A13 : st6.arrEnv 13 = s16.arrEnv 13)
    (hst6A16 : st6.arrEnv 16 = 0 :: q :: s16.nextArr :: s16.scope)
    (hst6A17 : st6.arrEnv 17 = 1 :: q :: s16.nextArr :: s16.scope)
    (hst6Pos : ∀ q', st6.mem (s16.arrEnv 10) (misSurvEmb (solArr := s.arrEnv 5) hCut q').1 = q'.1)
    (hst6Nbr : ∀ t < s.mem (s.arrEnv 3) (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1 -
        s.mem (s.arrEnv 2) (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1,
      st6.mem (st6.arrEnv 16) t =
        s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2)
          (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1 + t))
    (hst6Flg : ∀ t < s.mem (s.arrEnv 3) (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1 -
        s.mem (s.arrEnv 2) (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1,
      st6.mem (st6.arrEnv 17) t =
        s16.mem (s16.arrEnv 9)
          (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2)
            (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1 + t))) :
    let P := misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)
    let n' := filterCount P (hi - lo)
    let emb := misSurvEmb (solArr := s.arrEnv 5) hCut
    let H := G.comap emb
    let qv : Fin n' := ⟨q, hqLt⟩
    let v := emb qv
    let intDeg := s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1
    let Pnbr : ℕ → Bool := fun t ↦
      decide (s16.mem (s16.arrEnv 9) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t)) ≠ 0)
    ∃ st8 W D R T,
      Eval .crew w (.seq (.call [.reg 13] [16, 17] [7] [18] filterProg)
        (.parWrite 15 (.reg 7) (.const 1) 13 (.add (.reg 14) (.reg 15))
          (.load 10 (.load 18 (.reg 15))))) st6 st8 W D R T ∧
      (∀ (t : ℕ) (ht : t < H.degree qv),
        ∃ (idx : ℕ), idx < intDeg ∧
          idx = ((List.range intDeg).filter Pnbr)[t]'(by
            have hfc : filterCount Pnbr intDeg = H.degree qv := by
              rw [misSurvEmb_degree_eq_sum (solArr := s.arrEnv 5) hCut (s16.mem (s16.arrEnv 9))
                hs16Stat qv, filterCount_eq_sum]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hji : j < s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1 :=
                Finset.mem_range.mp hj
              have hvW := (misSurvEmb_spec (solArr := s.arrEnv 5) hCut qv).1
              have hdb := hCut.del_bounds v
              have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + j) (by omega)
                (by omega)).mp ⟨by omega, by omega⟩
              have hSt := hs16Stat ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + j), hInt.1⟩ hInt.2
              dsimp only [v, emb] at hSt ⊢
              simp only [Pnbr, v, emb, hSt]
              by_cases hA : ∀ u ∈ U,
                  G.Adj ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (misSurvEmb (solArr := s.arrEnv 5)
                    hCut qv).1 + j), hInt.1⟩ u → s.mem (s.arrEnv 5) u.1 = 0 <;> simp [hA]
            change t < filterCount Pnbr intDeg; rw [hfc]; exact ht) ∧
          st8.mem (s16.arrEnv 13) (s16.mem (s16.arrEnv 12) q + t) =
            s16.mem (s16.arrEnv 10) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + idx))) ∧
      W ≤ 450 * (G.degree v + 1) ∧
      D ≤ 200 * (Nat.clog 2 (n + 2) + 1) + 30 ∧
      (∀ p, R p → p.1 = s16.arrEnv 10 ∨ AllocUnder (q :: s16.nextArr :: s16.scope) 0 p.1) ∧
      (∀ p, T p → (p.1 = s16.arrEnv 13 ∧
        s16.mem (s16.arrEnv 12) q ≤ p.2 ∧ p.2 < s16.mem (s16.arrEnv 12) (q + 1)) ∨
        AllocUnder (q :: s16.nextArr :: s16.scope) 0 p.1) := by
  intro P n' emb H qv v intDeg Pnbr
  change st6.env 13 = intDeg at hst6E13
  change s16.mem (s16.arrEnv 12) (q + 1) = s16.mem (s16.arrEnv 12) q + H.degree qv at hOffStep
  have hvW : v ∈ W_act := (misSurvEmb_spec (solArr := s.arrEnv 5) hCut qv).1
  have hdb := hCut.del_bounds v
  have hStepG := hCut.csr.off_succ v
  have hIntLeG : intDeg ≤ G.degree v := by omega
  have hDegLtN : G.degree v < n := by simpa using G.degree_lt_card_verts v
  have hBnds := misSurvEmb_bounds (solArr := s.arrEnv 5) hCut
  have hn'LeN : n' ≤ n := by
    have hWLe : W_act.card ≤ n := by simpa using Finset.card_le_univ W_act
    have h1 : n' ≤ W_act.card := hBnds.2.1
    omega
  have hfcEq : filterCount Pnbr intDeg = H.degree qv := by
    rw [misSurvEmb_degree_eq_sum (solArr := s.arrEnv 5) hCut (s16.mem (s16.arrEnv 9))
      hs16Stat qv, filterCount_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j < s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1 := Finset.mem_range.mp hj
    have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + j) (by omega)
      (by omega)).mp ⟨by omega, by omega⟩
    have hSt := hs16Stat ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + j), hInt.1⟩ hInt.2
    dsimp only [v, emb] at hSt ⊢
    simp only [Pnbr, v, emb, hSt]
    by_cases hA : ∀ u ∈ U,
        G.Adj ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (misSurvEmb (solArr := s.arrEnv 5)
          hCut qv).1 + j), hInt.1⟩ u → s.mem (s.arrEnv 5) u.1 = 0 <;> simp [hA]
  have hDegHLe : H.degree qv ≤ intDeg := hfcEq ▸ filterCount_le Pnbr intDeg
  -- Step 7: `call filterProg [.reg 13] [16, 17] [7] [18]`
  let sc7 : PRAMState :=
    { mem := st6.mem
      env := fun r ↦ ([WExpr.reg 13].map (WExpr.eval w st6.mem st6.arrEnv st6.env)).getD r 0
      arrEnv := fun r ↦ st6.arrEnv ([16, 17].getD r 0)
      scope := st6.nextArr :: st6.scope
      nextArr := 0 }
  have hsc7_0 : sc7.env 0 = intDeg := by
    simp only [sc7, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_reg, hst6E13]
  have hPredEq7 : ∀ t < intDeg, decide (sc7.mem (sc7.arrEnv 1) t ≠ 0) = Pnbr t := fun t ht ↦ by
    change decide (st6.mem (st6.arrEnv 17) t ≠ 0) = _
    rw [hst6Flg t ht]
  have hCnt7 : filterCount (fun t ↦ decide (sc7.mem (sc7.arrEnv 1) t ≠ 0)) intDeg =
      H.degree qv := by
    rw [← hfcEq, filterCount_eq_sum, filterCount_eq_sum]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hPredEq7 t (Finset.mem_range.mp ht)]
  have hList7 : (List.range intDeg).filter (fun t ↦ decide (sc7.mem (sc7.arrEnv 1) t ≠ 0)) =
      (List.range intDeg).filter Pnbr :=
    List.filter_congr fun t ht ↦ hPredEq7 t (List.mem_range.mp ht)
  rcases eval_filterProg (w := w) (s := sc7) hw (by rw [hsc7_0]; omega)
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder st6.scope st6.nextArr (st6.arrEnv 16) at h1
        rw [hst6A16, hst6Sc, hst6Nx] at h1; exact not_allocUnder_cons_of_lt (by omega) h1)
      (fun hA ↦ by
        have h1 := AllocUnder.of_child hA
        change AllocUnder st6.scope st6.nextArr (st6.arrEnv 17) at h1
        rw [hst6A17, hst6Sc, hst6Nx] at h1; exact not_allocUnder_cons_of_lt (by omega) h1)
      (fun t ht ↦ by
        rw [hsc7_0] at ht; change st6.mem (st6.arrEnv 16) t < 2 ^ w
        rw [hst6Nbr t ht]
        have ht' : t < s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1 := ht
        have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + t) (by omega)
          (by omega)).mp ⟨by omega, by omega⟩
        change s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t) < 2 ^ w
        have := hInt.1; omega)
      (fun t ht ↦ by
        rw [hsc7_0] at ht; change st6.mem (st6.arrEnv 17) t ≤ 1
        rw [hst6Flg t ht]
        have ht' : t < s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1 := ht
        have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + t) (by omega)
          (by omega)).mp ⟨by omega, by omega⟩
        have hSt := hs16Stat ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t), hInt.1⟩ hInt.2
        dsimp only at hSt; rw [hSt]; split_ifs <;> omega) with
    ⟨sb7, W7, D7, R7, T7, hEb7, _, _, hsb7A0, hTb7, hRb7, hsb7E0, hsb7Mem, hW7, hD7⟩
  have hCall7 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 13]) (arrArgs := [16, 17])
    (retRegs := [7]) (retArrs := [18]) (body := filterProg) (s := st6)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hst6E13]; omega)) hEb7
  set st7 : PRAMState :=
    { st6 with
      mem := sb7.mem
      env := writeRegs st6.env [7] ((List.range 1).map sb7.env)
      arrEnv := writeRegs st6.arrEnv [18] ((List.range 1).map sb7.arrEnv)
      nextArr := st6.nextArr + 1 }
  have hst7E7 : st7.env 7 = H.degree qv := by
    simp only [st7, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_self]
    rw [hsb7E0, hsc7_0, hCnt7]
  have hst7E14 : st7.env 14 = s16.mem (s16.arrEnv 12) q := by
    simp [st7, List.range_one, hst6E14]
  have hst7A10 : st7.arrEnv 10 = s16.arrEnv 10 := by simp [st7, List.range_one, hst6A10]
  have hst7A13 : st7.arrEnv 13 = s16.arrEnv 13 := by simp [st7, List.range_one, hst6A13]
  have hst7A18 : st7.arrEnv 18 = sb7.arrEnv 0 := by simp [st7, List.range_one]
  have hst7Pres6 : ∀ aid j, ¬ AllocUnder st6.scope st6.nextArr aid →
      st7.mem aid j = st6.mem aid j :=
    fun aid j hNA ↦
      Eval.mem_eq_of_not_writes hEb7 fun hT ↦ hNA (AllocUnder.of_child (hTb7 aid j hT))
  have hst7Surv : ∀ (t : ℕ) (ht : t < H.degree qv),
      let idx := ((List.range intDeg).filter Pnbr)[t]'(by
        change t < filterCount Pnbr intDeg; rw [hfcEq]; exact ht)
      idx < intDeg ∧ Pnbr idx = true ∧
      st7.mem (st7.arrEnv 18) t = s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + idx) := fun t ht ↦ by
    have ht' : t < filterCount (fun i ↦ decide (sc7.mem (sc7.arrEnv 1) i ≠ 0)) (sc7.env 0) := by
      rw [hsc7_0, hCnt7]; exact ht
    have htL : t < ((List.range intDeg).filter Pnbr).length := by
      change t < filterCount Pnbr intDeg; rw [hfcEq]; exact ht
    have hMem := List.getElem_mem (l := (List.range intDeg).filter Pnbr) htL
    rw [List.mem_filter, List.mem_range] at hMem
    refine ⟨hMem.1, hMem.2, ?_⟩
    rw [hst7A18]; change sb7.mem (sb7.arrEnv 0) t = _
    rw [hsb7Mem t ht']
    have hIdxEq : ((List.range (sc7.env 0)).filter
        (fun i ↦ decide (sc7.mem (sc7.arrEnv 1) i ≠ 0)))[t]'ht' =
        ((List.range intDeg).filter Pnbr)[t]'htL := by
      simp only [hsc7_0, hList7]
    rw [hIdxEq]; exact hst6Nbr _ hMem.1
  -- Step 8: `parWrite` writing `posArr[survNbrs[t]]` into `hData[hOff[q] + t]`
  have hNotA10 : ¬ AllocUnder st6.scope st6.nextArr (s16.arrEnv 10) := fun hA ↦ by
    rw [hst6Sc] at hA
    exact hs16A10NA (AllocUnder.of_parChild (AllocUnder.mono (Nat.zero_le _) hA))
  have hSurvPos : ∀ (t : ℕ) (ht : t < H.degree qv),
      ∃ q' : Fin n', (emb q').1 = st7.mem (st7.arrEnv 18) t ∧
        st7.mem (st7.arrEnv 10) (st7.mem (st7.arrEnv 18) t) = q'.1 ∧
        s16.mem (s16.arrEnv 10) (st7.mem (st7.arrEnv 18) t) = q'.1 := fun t ht ↦ by
    rcases hst7Surv t ht with ⟨hIdxLt, hPnbr, hEq18⟩
    set idx := ((List.range intDeg).filter Pnbr)[t]'(by
      change t < filterCount Pnbr intDeg; rw [hfcEq]; exact ht)
    have hIdxLt' : idx < s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1 := hIdxLt
    have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + idx) (by omega)
      (by omega)).mp ⟨by omega, by omega⟩
    let u : Fin n := ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + idx), hInt.1⟩
    have hSt := hs16Stat u hInt.2
    simp only [Pnbr, decide_eq_true_eq] at hPnbr
    change s16.mem (s16.arrEnv 9) u.1 ≠ 0 at hPnbr
    rw [hSt] at hPnbr
    have hNoU : ∀ x ∈ U, G.Adj u x → s.mem (s.arrEnv 5) x.1 = 0 := by
      by_contra hNot; simp [hNot] at hPnbr
    rcases (mem_range_misSurvEmb_iff (solArr := s.arrEnv 5) hCut u).mpr ⟨hInt.2, hNoU⟩ with
      ⟨q', hq'Eq⟩
    have hVal : (emb q').1 = st7.mem (st7.arrEnv 18) t :=
      (congrArg Fin.val hq'Eq).trans hEq18.symm
    exact ⟨q', hVal, by rw [hst7A10, hst7Pres6 _ _ hNotA10, ← hVal]; exact hst6Pos q',
      by rw [← hVal]; exact hs16Pos q'⟩
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .reg 7)
      (condExpr := .const 1) (arrReg := 13) (idxExpr := .add (.reg 14) (.reg 15))
      (valExpr := .load 10 (.load 18 (.reg 15))) (s := st7)
      (WExpr.fits_reg (by rw [hst7E7]; omega))
      (fun t ht ↦ by
        have htd : t < H.degree qv := by simpa [hst7E7] using ht
        rcases hSurvPos t htd with ⟨q', hVal, hPos7, _⟩
        exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨WExpr.fits_add (WExpr.fits_reg (by simp [hst7E14]; omega))
            (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), hst7E14]; omega),
           WExpr.fits_load
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, ← hVal]
                  have := (emb q').isLt; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hPos7]
                have := q'.isLt; omega)⟩⟩)
      (fun t₁ _ t₂ _ _ _ hIdx ↦ by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), hst7E14] at hIdx
        omega) with
    ⟨mem8, hE8, hWr8, _⟩
  set st8 : PRAMState := { st7 with mem := mem8 }
  refine ⟨st8, _, _, _, _, Eval.seq hCall7 hE8,
    fun t ht ↦ by
      rcases hst7Surv t ht with ⟨hIdxLt, _, hEq18⟩
      rcases hSurvPos t ht with ⟨q', _, hPos7, hPos16⟩
      refine ⟨((List.range intDeg).filter Pnbr)[t]'(by
          change t < filterCount Pnbr intDeg; rw [hfcEq]; exact ht), hIdxLt, rfl, ?_⟩
      have hw8 := hWr8 t (by simpa [hst7E7] using ht) (by simp)
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
          Function.update_self, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), hst7E14,
          hst7A13] at hw8
      change mem8 (s16.arrEnv 13) (s16.mem (s16.arrEnv 12) q + t) = _
      rw [hw8, hPos7, ← hPos16, hEq18],
    ?_, ?_,
    fun p hp ↦ by
      rcases hp with (⟨e, he, h7a⟩ | h7b) | h8
      · simp only [List.mem_singleton] at he; subst he; simp at h7a
      · rcases hRb7 p.1 p.2 h7b with ⟨hA, _⟩ | ⟨hA, _⟩ | hCh
        · right; change p.1 = st6.arrEnv 16 at hA; rw [hA, hst6A16]; exact AllocUnder.self _ _
        · right; change p.1 = st6.arrEnv 17 at hA; rw [hA, hst6A17]
          exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
        · right; have h1 := AllocUnder.of_child hCh; rw [hst6Sc, hst6Nx] at h1
          exact AllocUnder.mono (by omega) h1
      · rcases h8 with h8a | ⟨_, _, h8b | ⟨_, h8c | h8d⟩⟩
        · simp at h8a
        · simp at h8b
        · simp at h8c
        · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h8d
          rcases h8d with hEq | hEq
          · right; have ha : p.1 = st7.arrEnv 18 := congrArg Prod.fst hEq
            rw [ha, hst7A18]
            have h1 := AllocUnder.of_child hsb7A0; rw [hst6Sc, hst6Nx] at h1
            exact AllocUnder.mono (by omega) h1
          · left; exact (congrArg Prod.fst hEq).trans hst7A10,
    fun p hp ↦ by
      rcases hp with h7 | ⟨hA, t, ht, _, hIdx⟩
      · right; have h1 := AllocUnder.of_child (hTb7 p.1 p.2 h7); rw [hst6Sc, hst6Nx] at h1
        exact AllocUnder.mono (by omega) h1
      · have htd : t < H.degree qv := by simpa [hst7E7] using ht
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), hst7E14] at hIdx
        left; exact ⟨hA.trans hst7A13, by omega, by omega⟩⟩
  · rw [hsc7_0] at hW7
    have hL7 : (WExpr.reg 7).eval w st7.mem st7.arrEnv st7.env = H.degree qv := hst7E7
    rw [hL7]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
    have hMd : max 1 (H.degree qv) ≤ G.degree v + 1 := max_le (by omega) (by omega)
    have hW7' : W7 ≤ 420 * (G.degree v + 1) := by omega
    omega
  · rw [hsc7_0] at hD7
    have hC : Nat.clog 2 intDeg ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    simp
    omega

/-- Exact strict-CREW specification of `misExtendActFillThreadProg` for surviving vertex `q`. -/
private theorem eval_misExtendActFillThreadProg {w n lo hi q : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {s s16 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hs16A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s16.arrEnv r = s.arrEnv r)
    (hs16NA : ∀ r ∈ [1, 9, 10], ¬ AllocUnder s16.scope s16.nextArr (s16.arrEnv r))
    (hs16Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s16.mem aid j = s.mem aid j)
    (hqLt : q < filterCount (misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5))
      (hi - lo))
    (hs16Orig : s16.mem (s16.arrEnv 8) q =
      (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1)
    (hs16Stat : ∀ v ∈ W_act, s16.mem (s16.arrEnv 9) v.1 =
      if ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 then 1 else 0)
    (hs16Pos : ∀ q', s16.mem (s16.arrEnv 10) (misSurvEmb (solArr := s.arrEnv 5) hCut q').1 = q'.1)
    (hOffStep : s16.mem (s16.arrEnv 12) (q + 1) = s16.mem (s16.arrEnv 12) q +
      (G.comap (misSurvEmb (solArr := s.arrEnv 5) hCut)).degree ⟨q, hqLt⟩)
    (hOffQ1Le : s16.mem (s16.arrEnv 12) (q + 1) ≤ 2 * G.edgeFinset.card) :
    let P := misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)
    let n' := filterCount P (hi - lo)
    let emb := misSurvEmb (solArr := s.arrEnv 5) hCut
    let H := G.comap emb
    let qv : Fin n' := ⟨q, hqLt⟩
    let v := emb qv
    let intDeg := s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1
    let Pnbr : ℕ → Bool := fun t ↦
      decide (s16.mem (s16.arrEnv 9) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t)) ≠ 0)
    let st0 : PRAMState :=
      { s16 with
        env := Function.update s16.env 10 q
        scope := q :: s16.nextArr :: s16.scope
        nextArr := 0 }
    ∃ st8 W D R T,
      Eval .crew w misExtendActFillThreadProg st0 st8 W D R T ∧
      (∀ (t : ℕ) (ht : t < H.degree qv),
        ∃ (idx : ℕ), idx < intDeg ∧
          idx = ((List.range intDeg).filter Pnbr)[t]'(by
            have hfc : filterCount Pnbr intDeg = H.degree qv := by
              rw [misSurvEmb_degree_eq_sum (solArr := s.arrEnv 5) hCut (s16.mem (s16.arrEnv 9))
                hs16Stat qv, filterCount_eq_sum]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hji : j < s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1 :=
                Finset.mem_range.mp hj
              have hvW := (misSurvEmb_spec (solArr := s.arrEnv 5) hCut qv).1
              have hdb := hCut.del_bounds v
              have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + j) (by omega)
                (by omega)).mp ⟨by omega, by omega⟩
              have hSt := hs16Stat ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + j), hInt.1⟩ hInt.2
              dsimp only [v, emb] at hSt ⊢
              simp only [Pnbr, v, emb, hSt]
              by_cases hA : ∀ u ∈ U,
                  G.Adj ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (misSurvEmb (solArr := s.arrEnv 5)
                    hCut qv).1 + j), hInt.1⟩ u → s.mem (s.arrEnv 5) u.1 = 0 <;> simp [hA]
            change t < filterCount Pnbr intDeg; rw [hfc]; exact ht) ∧
          st8.mem (s16.arrEnv 13) (s16.mem (s16.arrEnv 12) q + t) =
            s16.mem (s16.arrEnv 10) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + idx))) ∧
      W ≤ 500 * (G.degree v + 1) ∧
      D ≤ 200 * (Nat.clog 2 (n + 2) + 1) + 60 ∧
      (∀ p, R p → p.1 ∈ [s16.arrEnv 1, s16.arrEnv 2, s16.arrEnv 3, s16.arrEnv 8,
          s16.arrEnv 9, s16.arrEnv 10, s16.arrEnv 12] ∨
        AllocUnder (q :: s16.nextArr :: s16.scope) 0 p.1) ∧
      (∀ p, T p → (p.1 = s16.arrEnv 13 ∧
        s16.mem (s16.arrEnv 12) q ≤ p.2 ∧ p.2 < s16.mem (s16.arrEnv 12) (q + 1)) ∨
        AllocUnder (q :: s16.nextArr :: s16.scope) 0 p.1) := by
  intro P n' emb H qv v intDeg Pnbr st0
  change q < n' at hqLt
  have hvW : v ∈ W_act := (misSurvEmb_spec (solArr := s.arrEnv 5) hCut qv).1
  have hdb := hCut.del_bounds v
  have hEnd := hCut.csr.off_end_eq_two_mul_edges
  have hStepG := hCut.csr.off_succ v
  have hOff1 : s.mem (s.arrEnv 0) (v.1 + 1) ≤ 2 * G.edgeFinset.card :=
    hEnd ▸ hCut.csr.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n)
  have hIntLeG : intDeg ≤ G.degree v := by omega
  have hDegLtN : G.degree v < n := by simpa using G.degree_lt_card_verts v
  have hqLeN : q < n := by
    have hWLe : W_act.card ≤ n := by simpa using Finset.card_le_univ W_act
    have h1 : n' ≤ W_act.card := (misSurvEmb_bounds (solArr := s.arrEnv 5) hCut).2.1
    omega
  have hM16 : ∀ r ∈ [1, 2, 3], ∀ j, s16.mem (s16.arrEnv r) j = s.mem (s.arrEnv r) j := by
    intro r hr j
    have hr' : r ∈ [0, 1, 2, 3, 4, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
    rw [hs16A05 r hr']; exact hs16Pres0 _ j (hFresh r hr')
  -- Steps 1–4: load `v`, `leftDel[v]`, `intDeg`, `hOff[q]`
  let st1 := st0.setReg 11 v.1
  have hE1 : Eval .crew w (.setReg 11 (.load 8 (.reg 10))) st0 st1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by simp [st0]; omega))
        (by simp only [WExpr.eval_reg, st0, Function.update_self, hs16Orig]; have := v.isLt; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, st0, Function.update_self,
          hs16Orig]; rfl) (by funext r; rfl)
  let st2 := st1.setReg 12 (s.mem (s.arrEnv 2) v.1)
  have hst1E11 : st1.env 11 = v.1 := by simp [st1]
  have hE2 : Eval .crew w (.setReg 12 (.load 2 (.reg 11))) st1 st2 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [hst1E11]; have := v.isLt; omega))
        (by simp only [WExpr.eval_reg, hst1E11]; change s16.mem (s16.arrEnv 2) v.1 < 2 ^ w
            rw [hM16 2 (by decide)]; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load,
          hst1E11]; change s16.mem (s16.arrEnv 2) v.1 = _
          exact hM16 2 (by decide) _)
      (by funext r; rfl)
  let st3 := st2.setReg 13 intDeg
  have hst2E11 : st2.env 11 = v.1 := by simp [st2, hst1E11]
  have hst2E12 : st2.env 12 = s.mem (s.arrEnv 2) v.1 := by simp [st2]
  have hE3 : Eval .crew w (.setReg 13 (.sub (.load 3 (.reg 11)) (.reg 12))) st2 st3 4 4 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub
        (WExpr.fits_load (WExpr.fits_reg (by rw [hst2E11]; have := v.isLt; omega))
          (by simp only [WExpr.eval_reg, hst2E11]; change s16.mem (s16.arrEnv 3) v.1 < 2 ^ w
              rw [hM16 3 (by decide)]; omega))
        (WExpr.fits_reg (by rw [hst2E12]; omega)))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub, hst2E11,
          hst2E12]
          change s16.mem (s16.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1 = intDeg
          rw [hM16 3 (by decide)])
      (by funext r; rfl)
  let st4 := st3.setReg 14 (s16.mem (s16.arrEnv 12) q)
  have hst3E10 : st3.env 10 = q := by simp [st3, st2, st1, st0]
  have hE4 : Eval .crew w (.setReg 14 (.load 12 (.reg 10))) st3 st4 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [hst3E10]; omega))
        (by simp only [WExpr.eval_reg, hst3E10]; change s16.mem (s16.arrEnv 12) q < 2 ^ w; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, hst3E10]; rfl) (by funext r; rfl)
  have hst4E12 : st4.env 12 = s.mem (s.arrEnv 2) v.1 := by
    simp [st4, st3, hst2E12]
  have hst4E13 : st4.env 13 = intDeg := by simp [st4, st3]
  have hst4E14 : st4.env 14 = s16.mem (s16.arrEnv 12) q := by simp [st4]
  -- Step 5: `allocFill 16` of `adjData[leftDel[v] + t]`
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 16) (var := 15)
      (lenExpr := .reg 13) (initExpr := .load 1 (.add (.reg 12) (.reg 15))) (s := st4)
      (WExpr.fits_reg (by rw [hst4E13]; omega))
      (fun t ht ↦ by
        have htd : t < intDeg := by simpa [hst4E13] using ht
        have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + t) (by omega)
          (by omega)).mp ⟨by omega, by omega⟩
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_add (WExpr.fits_reg (by simp [hst4E12]; omega))
            (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst4E12]; omega))
          (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add, Function.update_self,
              Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst4E12]
              change s16.mem (s16.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t) < 2 ^ w
              rw [hM16 1 (by decide)]; have := hInt.1; omega)⟩) with
    ⟨mem5, hE5, hW5, hO5⟩
  set st5 : PRAMState :=
    { st4 with
      mem := mem5
      arrEnv := Function.update st4.arrEnv 16 (st4.nextArr :: st4.scope)
      nextArr := st4.nextArr + 1 }
  have hst5Pres4 : ∀ aid j, ¬ AllocUnder s16.scope s16.nextArr aid →
      st5.mem aid j = s16.mem aid j :=
    fun aid j hNA ↦
      hO5 aid j (Or.inl fun hEq ↦ hNA (AllocUnder.of_parChild (hEq ▸ AllocUnder.self _ _)))
  have hst5M1 : ∀ j, st5.mem (st5.arrEnv 1) j = s.mem (s.arrEnv 1) j := fun j ↦ by
    change st5.mem (s16.arrEnv 1) j = _
    rw [hst5Pres4 _ j (hs16NA 1 (by decide))]
    exact hM16 1 (by decide) j
  have hst5M9 : ∀ j, st5.mem (st5.arrEnv 9) j = s16.mem (s16.arrEnv 9) j := fun j ↦ by
    change st5.mem (s16.arrEnv 9) j = _
    exact hst5Pres4 _ j (hs16NA 9 (by decide))
  -- Step 6: `allocFill 17` of `statusArr[adjData[leftDel[v] + t]]`
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 17) (var := 15)
      (lenExpr := .reg 13) (initExpr := .load 9 (.load 1 (.add (.reg 12) (.reg 15)))) (s := st5)
      (WExpr.fits_reg (by change st4.env 13 < 2 ^ w; rw [hst4E13]; omega))
      (fun t ht ↦ by
        have htd : t < intDeg := by simpa [st5, hst4E13] using ht
        have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + t) (by omega)
          (by omega)).mp ⟨by omega, by omega⟩
        have hSt := hs16Stat ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t), hInt.1⟩ hInt.2
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_load
            (WExpr.fits_add (WExpr.fits_reg (by simp [st5, hst4E12]; omega))
              (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self,
                  Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), st5, hst4E12]; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), st5,
                hst4E12]
                change st5.mem (st5.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t) < 2 ^ w
                rw [hst5M1]; have := hInt.1; omega))
          (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), st5, hst4E12]
              change st5.mem (st5.arrEnv 9)
                (st5.mem (st5.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t)) < 2 ^ w
              rw [hst5M1, hst5M9]; dsimp only at hSt; rw [hSt]; split_ifs <;> omega)⟩) with
    ⟨mem6, hE6, hW6, hO6⟩
  set st6 : PRAMState :=
    { st5 with
      mem := mem6
      arrEnv := Function.update st5.arrEnv 17 (st5.nextArr :: st5.scope)
      nextArr := st5.nextArr + 1 }
  have hst6Pres5 : ∀ aid j, aid ≠ 1 :: q :: s16.nextArr :: s16.scope →
      st6.mem aid j = st5.mem aid j := fun aid j hne ↦ hO6 aid j (Or.inl hne)
  have hst6Pos : ∀ q', st6.mem (s16.arrEnv 10) (emb q').1 = q'.1 := fun q' ↦ by
    rw [hst6Pres5 _ _ (fun hEq ↦ hs16NA 10 (by decide)
          (AllocUnder.of_parChild (hEq ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _)))),
        hst5Pres4 _ _ (hs16NA 10 (by decide))]
    exact hs16Pos q'
  have hst6Nbr : ∀ t < intDeg, st6.mem (st6.arrEnv 16) t =
      s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t) := fun t ht ↦ by
    have hA16 : st6.arrEnv 16 = 0 :: q :: s16.nextArr :: s16.scope := by
      simp [st6, st5, st4, st3, st2, st1, st0]
    rw [hA16, hst6Pres5 _ t (by intro h; injection h with h1; omega)]
    change mem5 (st4.nextArr :: st4.scope) t = _
    rw [hW5 t (by simpa [hst4E13] using ht)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst4E12]
    exact hM16 1 (by decide) _
  have hst6Flg : ∀ t < intDeg, st6.mem (st6.arrEnv 17) t =
      s16.mem (s16.arrEnv 9) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t)) := fun t ht ↦ by
    have hA17 : st6.arrEnv 17 = 1 :: q :: s16.nextArr :: s16.scope := by
      simp [st6, st5, st4, st3, st2, st1, st0]
    rw [hA17]
    change mem6 (st5.nextArr :: st5.scope) t = _
    rw [hW6 t (by simpa [st5, hst4E13] using ht)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), st5, hst4E12]
    change st5.mem (st5.arrEnv 9) (st5.mem (st5.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t)) = _
    rw [hst5M1, hst5M9]
  -- Steps 7–8 via `eval_misExtendActFillThreadPart2`
  rcases eval_misExtendActFillThreadPart2 (st6 := st6) hw hBound hCut hqLt
      (hs16NA 10 (by decide)) hOffStep hOffQ1Le hs16Stat hs16Pos rfl rfl hst4E13 hst4E14
      (by simp [st6, st5, st4, st3, st2, st1, st0])
      (by simp [st6, st5, st4, st3, st2, st1, st0])
      (by simp [st6, st5, st4, st3, st2, st1, st0])
      (by simp [st6, st5, st4, st3, st2, st1, st0])
      hst6Pos hst6Nbr hst6Flg with
    ⟨st8, W78, D78, R78, T78, hE78, hst8Mem, hW78, hD78, hR78, hT78⟩
  refine ⟨st8, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 (Eval.seq hE6 hE78))))),
    hst8Mem, ?_, ?_,
    fun p hp ↦ by
      rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h78
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h1
        left; have ha : p.1 = s16.arrEnv 8 := congrArg Prod.fst h1; simp [ha]
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h2
        left; have ha : p.1 = s16.arrEnv 2 := congrArg Prod.fst h2; simp [ha]
      · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or, or_false] at h3
        left; have ha : p.1 = s16.arrEnv 3 := congrArg Prod.fst h3; simp [ha]
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h4
        left; have ha : p.1 = s16.arrEnv 12 := congrArg Prod.fst h4; simp [ha]
      · rcases h5 with h5a | ⟨_, _, h5b⟩
        · simp at h5a
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or,
            or_false] at h5b
          left; have ha : p.1 = s16.arrEnv 1 := congrArg Prod.fst h5b; simp [ha]
      · rcases h6 with h6a | ⟨_, _, h6b⟩
        · simp at h6a
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or,
            or_false] at h6b
          rcases h6b with hEq | hEq
          · left; have ha : p.1 = s16.arrEnv 1 := congrArg Prod.fst hEq; simp [ha]
          · left; have ha : p.1 = s16.arrEnv 9 := congrArg Prod.fst hEq; simp [ha]
      · rcases hR78 p h78 with hA | hAl
        · left; simp [hA]
        · right; exact hAl,
    fun p hp ↦ by
      simp only [false_or] at hp
      rcases hp with ⟨hA, _⟩ | ⟨hA, _⟩ | h78
      · right; rw [hA]; exact AllocUnder.self _ _
      · right; rw [hA]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _)
      · exact hT78 p h78⟩
  · have hL4 : (WExpr.reg 13).eval w st4.mem st4.arrEnv st4.env = intDeg := hst4E13
    have hL5 : (WExpr.reg 13).eval w st5.mem st5.arrEnv st5.env = intDeg := hst4E13
    rw [hL4, hL5]
    simp only [WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop]
    have hMd : max 1 intDeg ≤ G.degree v + 1 := max_le (by omega) (by omega)
    change W78 ≤ 450 * (G.degree v + 1) at hW78
    omega
  · simp
    omega

/-- Exact strict-CREW specification of `misExtendActFillProg`. -/
private theorem eval_misExtendActFillProg {w n lo hi : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {s s16 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hs16Sc : s16.scope = s.scope) (hs16Nx : s16.nextArr = s.nextArr + 12)
    (hs16E4 : s16.env 4 =
      filterCount (misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5))
        (hi - lo))
    (hs16E6 : s16.env 6 =
      (G.comap (misSurvEmb (solArr := s.arrEnv 5) hCut)).edgeFinset.card)
    (hs16A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s16.arrEnv r = s.arrEnv r)
    (hs16Alloc : ∀ r ∈ [8, 9, 10, 12, 13, 14, 15], AllocUnder s.scope s.nextArr (s16.arrEnv r) ∧
      ¬ AllocUnder s16.scope s16.nextArr (s16.arrEnv r))
    (hs16Ne13 : ∀ r ∈ [1, 2, 3, 8, 9, 10, 12], s16.arrEnv r ≠ s16.arrEnv 13)
    (hs16Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s16.mem aid j = s.mem aid j)
    (hs16Orig : ∀ q, s16.mem (s16.arrEnv 8) q.1 = (misSurvEmb (solArr := s.arrEnv 5) hCut q).1)
    (hs16Stat : ∀ v ∈ W_act, s16.mem (s16.arrEnv 9) v.1 =
      if ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 then 1 else 0)
    (hs16Pos : ∀ q, s16.mem (s16.arrEnv 10) (misSurvEmb (solArr := s.arrEnv 5) hCut q).1 = q.1)
    (hs16Off : ∀ i ≤ filterCount
        (misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)) (hi - lo),
      s16.mem (s16.arrEnv 12) i =
        ∑ q ∈ Finset.range i, if hq : q < filterCount
            (misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)) (hi - lo)
          then (G.comap (misSurvEmb (solArr := s.arrEnv 5) hCut)).degree ⟨q, hq⟩ else 0) :
    let P := misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)
    let n' := filterCount P (hi - lo)
    let emb := misSurvEmb (solArr := s.arrEnv 5) hCut
    let H := G.comap emb
    ∃ s' W D R T,
      Eval .crew w misExtendActFillProg s16 s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      s'.env 0 = n' ∧ s'.env 1 = H.edgeFinset.card ∧
      (∀ r ∈ [0, 1, 2, 3, 4], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      MISIsInstance w H s'.mem (s'.arrEnv 0) (s'.arrEnv 1) (s'.arrEnv 3) (s'.arrEnv 4) ∧
      (∀ q : Fin n', s'.mem (s'.arrEnv 2) q.1 = (emb q).1) ∧
      W ≤ 550 * (∑ v ∈ W_act, (1 + G.degree v) + 1) ∧
      D ≤ 200 * (Nat.clog 2 (n + 2) + 1) + 90 := by
  intro P n' emb H
  change s16.env 4 = n' at hs16E4
  change s16.env 6 = H.edgeFinset.card at hs16E6
  change ∀ i ≤ n', s16.mem (s16.arrEnv 12) i =
    ∑ q ∈ Finset.range i, if hq : q < n' then H.degree ⟨q, hq⟩ else 0 at hs16Off
  have hBnds := misSurvEmb_bounds (solArr := s.arrEnv 5) hCut
  have hn'LeN : n' ≤ n := by
    have hWLe : W_act.card ≤ n := by simpa using Finset.card_le_univ W_act
    have h1 : n' ≤ W_act.card := hBnds.2.1
    omega
  have h2mLe : 2 * H.edgeFinset.card ≤ 2 * G.edgeFinset.card := by
    have h1 : H.edgeFinset.card ≤ inducedEdgeCount G W_act := hBnds.2.2.1
    have h2 := inducedEdgeCount_mono G (Finset.subset_univ W_act)
    have h3 : 2 * inducedEdgeCount G Finset.univ = 2 * G.edgeFinset.card := by
      rw [two_mul_inducedEdgeCount G Finset.univ, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [inducedDeg_eq_card_filter, ← G.card_neighborFinset_eq_degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    omega
  have hOffStep : ∀ q : Fin n', s16.mem (s16.arrEnv 12) (q.1 + 1) =
      s16.mem (s16.arrEnv 12) q.1 + H.degree q := fun q ↦ by
    rw [hs16Off (q.1 + 1) q.isLt, hs16Off q.1 (le_of_lt q.isLt), Finset.sum_range_succ]
    simp only [q.isLt, ↓reduceDIte, Fin.eta]
  have hOffEnd : s16.mem (s16.arrEnv 12) n' = 2 * H.edgeFinset.card := by
    rw [hs16Off n' (le_refl n'), ← Fin.sum_univ_eq_sum_range]
    have hEq : (∑ q : Fin n', if hq : q.1 < n' then H.degree ⟨q.1, hq⟩ else 0) =
        ∑ q : Fin n', H.degree q :=
      Finset.sum_congr rfl fun q _ ↦ by simp only [q.isLt, ↓reduceDIte, Fin.eta]
    rw [hEq, SimpleGraph.sum_degrees_eq_twice_card_edges H]
  have hOffMono : ∀ i j, i ≤ j → j ≤ n' →
      s16.mem (s16.arrEnv 12) i ≤ s16.mem (s16.arrEnv 12) j := fun i j hij hjn ↦ by
    rw [hs16Off i (le_trans hij hjn), hs16Off j hjn]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  have hs16NA : ∀ r ∈ [1, 2, 3, 8, 9, 10, 12], ¬ AllocUnder s16.scope s16.nextArr (s16.arrEnv r) :=
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs16A05 1 (by decide), hs16Sc, hs16Nx]
        exact fun hA ↦ hFresh 1 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs16A05 2 (by decide), hs16Sc, hs16Nx]
        exact fun hA ↦ hFresh 2 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs16A05 3 (by decide), hs16Sc, hs16Nx]
        exact fun hA ↦ hFresh 3 (by decide) (AllocUnder.mono (by omega) hA)
      · exact (hs16Alloc 8 (by decide)).2
      · exact (hs16Alloc 9 (by decide)).2
      · exact (hs16Alloc 10 (by decide)).2
      · exact (hs16Alloc 12 (by decide)).2
  let Pnbr : ∀ (q : Fin n'), ℕ → Bool := fun q t ↦
    decide (s16.mem (s16.arrEnv 9) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb q).1 + t)) ≠ 0)
  have hfcAll : ∀ q : Fin n',
      filterCount (Pnbr q) (s.mem (s.arrEnv 3) (emb q).1 - s.mem (s.arrEnv 2) (emb q).1) =
        H.degree q := fun q ↦ by
    rw [misSurvEmb_degree_eq_sum (solArr := s.arrEnv 5) hCut (s16.mem (s16.arrEnv 9))
      hs16Stat q, filterCount_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j < s.mem (s.arrEnv 3) (emb q).1 - s.mem (s.arrEnv 2) (emb q).1 :=
      Finset.mem_range.mp hj
    have hvW := (misSurvEmb_spec (solArr := s.arrEnv 5) hCut q).1
    have hdb := hCut.del_bounds (emb q)
    have hInt := (hCut.internal_mem (emb q) hvW (s.mem (s.arrEnv 2) (emb q).1 + j) (by omega)
      (by omega)).mp ⟨by omega, by omega⟩
    have hSt := hs16Stat ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb q).1 + j), hInt.1⟩ hInt.2
    dsimp only [emb] at hSt ⊢
    simp only [Pnbr, emb, hSt]
    by_cases hA : ∀ u ∈ U,
        G.Adj ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (misSurvEmb (solArr := s.arrEnv 5)
          hCut q).1 + j), hInt.1⟩ u → s.mem (s.arrEnv 5) u.1 = 0 <;> simp [hA]
  let Post : ℕ → PRAMState → Prop := fun q stQ ↦
    ∀ (hq : q < n') (t : ℕ) (ht : t < H.degree ⟨q, hq⟩),
      let v := emb ⟨q, hq⟩
      let intDeg := s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1
      ∃ idx, idx < intDeg ∧
        idx = ((List.range intDeg).filter (Pnbr ⟨q, hq⟩))[t]'(by
          change t < filterCount (Pnbr ⟨q, hq⟩) intDeg; rw [hfcAll ⟨q, hq⟩]; exact ht) ∧
        stQ.mem (s16.arrEnv 13) (s16.mem (s16.arrEnv 12) q + t) =
          s16.mem (s16.arrEnv 10) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + idx))
  let Wb : ℕ → ℕ := fun q ↦ if hq : q < n' then 500 * (G.degree (emb ⟨q, hq⟩) + 1) else 0
  let Db : ℕ → ℕ := fun _ ↦ 200 * (Nat.clog 2 (n + 2) + 1) + 60
  let Rb : ℕ → ArrId × ℕ → Prop := fun q p ↦
    p.1 ∈ [s16.arrEnv 1, s16.arrEnv 2, s16.arrEnv 3, s16.arrEnv 8,
      s16.arrEnv 9, s16.arrEnv 10, s16.arrEnv 12] ∨
    AllocUnder (q :: s16.nextArr :: s16.scope) 0 p.1
  let Tb : ℕ → ArrId × ℕ → Prop := fun q p ↦
    (p.1 = s16.arrEnv 13 ∧ s16.mem (s16.arrEnv 12) q ≤ p.2 ∧
      p.2 < s16.mem (s16.arrEnv 12) (q + 1)) ∨
    AllocUnder (q :: s16.nextArr :: s16.scope) 0 p.1
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 10) (countExpr := .reg 4)
      (body := misExtendActFillThreadProg) (s := s16)
      (WExpr.fits_reg (by rw [hs16E4]; omega)) Post Wb Db Rb Tb
      (fun q hq ↦ by
        have hqn : q < n' := by simpa [hs16E4] using hq
        refine ⟨by omega, ?_⟩
        have hQ1Le : s16.mem (s16.arrEnv 12) (q + 1) ≤ 2 * G.edgeFinset.card :=
          le_trans (hOffMono (q + 1) n' hqn (le_refl n')) (by omega)
        rcases eval_misExtendActFillThreadProg hw hBound hFresh hCut hs16A05
            (fun r hr ↦ hs16NA r (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
              rcases hr with rfl | rfl | rfl <;> simp))
            hs16Pres0 hqn (hs16Orig ⟨q, hqn⟩) hs16Stat hs16Pos (hOffStep ⟨q, hqn⟩) hQ1Le with
          ⟨st8, Wq, Dq, Rq, Tq, hEq, hMemQ, hWq, hDq, hRq, hTq⟩
        exact ⟨st8, Wq, Dq, Rq, Tq, hEq, fun _ t ht ↦ hMemQ t ht,
          by simp only [Wb, hqn, ↓reduceDIte]; exact hWq, hDq, hRq, hTq⟩)
      (fun t₁ ht₁ t₂ ht₂ hne p ⟨h1, h2⟩ ↦ by
        have h1n : t₁ < n' := by simpa [hs16E4] using ht₁
        have h2n : t₂ < n' := by simpa [hs16E4] using ht₂
        rcases h1 with ⟨ha1, hp1a, hp1b⟩ | hAl1 <;> rcases h2 with ⟨ha2, hp2a, hp2b⟩ | hAl2
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hOffMono (t₁ + 1) t₂ hlt (le_of_lt h2n); omega
          · have := hOffMono (t₂ + 1) t₁ hgt (le_of_lt h1n); omega
        · exact (hs16Alloc 13 (by decide)).2 (ha1 ▸ AllocUnder.of_parChild hAl2)
        · exact (hs16Alloc 13 (by decide)).2 (ha2 ▸ AllocUnder.of_parChild hAl1)
        · exact not_allocUnder_both_of_ne hne ⟨hAl1, hAl2⟩)
      (fun t₁ _ t₂ _ hne p ⟨hR, hT⟩ ↦ by
        rcases hR with hRm | hRa <;> rcases hT with ⟨hTa, _⟩ | hTa
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hRm
          rcases hRm with h | h | h | h | h | h | h
          · exact hs16Ne13 1 (by decide) (h.symm.trans hTa)
          · exact hs16Ne13 2 (by decide) (h.symm.trans hTa)
          · exact hs16Ne13 3 (by decide) (h.symm.trans hTa)
          · exact hs16Ne13 8 (by decide) (h.symm.trans hTa)
          · exact hs16Ne13 9 (by decide) (h.symm.trans hTa)
          · exact hs16Ne13 10 (by decide) (h.symm.trans hTa)
          · exact hs16Ne13 12 (by decide) (h.symm.trans hTa)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hRm
          rcases hRm with h | h | h | h | h | h | h
          · exact hs16NA 1 (by decide) (h ▸ AllocUnder.of_parChild hTa)
          · exact hs16NA 2 (by decide) (h ▸ AllocUnder.of_parChild hTa)
          · exact hs16NA 3 (by decide) (h ▸ AllocUnder.of_parChild hTa)
          · exact hs16NA 8 (by decide) (h ▸ AllocUnder.of_parChild hTa)
          · exact hs16NA 9 (by decide) (h ▸ AllocUnder.of_parChild hTa)
          · exact hs16NA 10 (by decide) (h ▸ AllocUnder.of_parChild hTa)
          · exact hs16NA 12 (by decide) (h ▸ AllocUnder.of_parChild hTa)
        · exact (hs16Alloc 13 (by decide)).2 (hTa ▸ AllocUnder.of_parChild hRa)
        · exact not_allocUnder_both_of_ne hne ⟨hRa, hTa⟩) with
    ⟨mem17, stF, Wp, Dp, _, _, hE17, hPost, hWr, hOth, hWp, hDp, _, _⟩
  set s17 : PRAMState := { s16 with mem := mem17, nextArr := s16.nextArr + 1 }
  have hs17Pres16 : ∀ aid j, aid ≠ s16.arrEnv 13 → ¬ AllocUnder s16.scope s16.nextArr aid →
      s17.mem aid j = s16.mem aid j := fun aid j hne hNA ↦
    hOth aid j fun t _ hT ↦ by
      rcases hT with ⟨hA, _⟩ | hAl
      · exact hne hA
      · exact hNA (AllocUnder.of_parChild hAl)
  have hs17Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s17.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs17Pres16 aid j (AllocUnder.ne_of_not hNA (hs16Alloc 13 (by decide)).1)
        fun hA ↦ hNA (by rw [hs16Sc, hs16Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs16Pres0 aid j hNA)
  have hs17Off : ∀ i ≤ n', s17.mem (s16.arrEnv 12) i = s16.mem (s16.arrEnv 12) i := fun i _ ↦
    hs17Pres16 _ i (hs16Ne13 12 (by decide)) (hs16Alloc 12 (by decide)).2
  have hs17Orig : ∀ q : Fin n', s17.mem (s16.arrEnv 8) q.1 = (emb q).1 := fun q ↦
    (hs17Pres16 _ q.1 (hs16Ne13 8 (by decide)) (hs16Alloc 8 (by decide)).2).trans (hs16Orig q)
  have hs17Data : ∀ (q : Fin n') (t : ℕ) (ht : t < H.degree q),
      let v := emb q
      let intDeg := s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1
      ∃ idx, idx < intDeg ∧
        idx = ((List.range intDeg).filter (Pnbr q))[t]'(by
          change t < filterCount (Pnbr q) intDeg; rw [hfcAll q]; exact ht) ∧
        s17.mem (s16.arrEnv 13) (s16.mem (s16.arrEnv 12) q.1 + t) =
          s16.mem (s16.arrEnv 10) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + idx)) :=
    fun q t ht ↦ by
      have hqEval : q.1 < (WExpr.reg 4).eval w s16.mem s16.arrEnv s16.env := by
        rw [WExpr.eval_reg, hs16E4]; exact q.isLt
      rcases hPost q.1 hqEval q.isLt t ht with ⟨idx, hIdxLt, hIdxEq, hStEq⟩
      refine ⟨idx, hIdxLt, hIdxEq, ?_⟩
      have hStep := hOffStep q
      have hW := hWr q.1 hqEval (s16.arrEnv 13) (s16.mem (s16.arrEnv 12) q.1 + t)
        (Or.inl ⟨rfl, by omega, by omega⟩)
      exact hW.trans hStEq
  -- Steps 18–24: copy arrays `0..4 := [12, 13, 8, 14, 15]` and regs `0..1 := [4, 6]`
  let s18 := s17.setArr 0 (s17.arrEnv 12)
  have hE18 : Eval .crew w (.copyArrReg 0 12) s17 s18 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 12 s17
  let s19 := s18.setArr 1 (s18.arrEnv 13)
  have hE19 : Eval .crew w (.copyArrReg 1 13) s18 s19 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 13 s18
  let s20 := s19.setArr 2 (s19.arrEnv 8)
  have hE20 : Eval .crew w (.copyArrReg 2 8) s19 s20 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 8 s19
  let s21 := s20.setArr 3 (s20.arrEnv 14)
  have hE21 : Eval .crew w (.copyArrReg 3 14) s20 s21 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 3 14 s20
  let s22 := s21.setArr 4 (s21.arrEnv 15)
  have hE22 : Eval .crew w (.copyArrReg 4 15) s21 s22 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 4 15 s21
  let s23 := s22.setReg 0 n'
  have hE23 : Eval .crew w (.setReg 0 (.reg 4)) s22 s23 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by change s16.env 4 < 2 ^ w; rw [hs16E4]; omega))
      (by change s16.env 4 = n'; exact hs16E4) (by funext r; rfl)
  let s24 := s23.setReg 1 H.edgeFinset.card
  have hE24 : Eval .crew w (.setReg 1 (.reg 6)) s23 s24 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by
        simp only [s23, PRAMState.setReg_env, Function.update_of_ne (by decide : (6 : ℕ) ≠ 0)]
        change s16.env 6 < 2 ^ w; rw [hs16E6]; omega))
      (by simp only [WExpr.eval_reg, s23, PRAMState.setReg_mem, PRAMState.setReg_env,
          PRAMState.setReg_arrEnv, Function.update_of_ne (by decide : (6 : ℕ) ≠ 0)]
          change s16.env 6 = _; exact hs16E6)
      (by funext r; rfl)
  have hs24A : s24.arrEnv 0 = s16.arrEnv 12 ∧ s24.arrEnv 1 = s16.arrEnv 13 ∧
      s24.arrEnv 2 = s16.arrEnv 8 ∧ s24.arrEnv 3 = s16.arrEnv 14 ∧
      s24.arrEnv 4 = s16.arrEnv 15 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s24, s23, s22, s21, s20, s19, s18, s17]
  -- Prove `CSRGraph H w s24.mem (s24.arrEnv 0) (s24.arrEnv 1)`
  have hCSR : CSRGraph H w s24.mem (s24.arrEnv 0) (s24.arrEnv 1) := by
    rw [hs24A.1, hs24A.2.1]
    change CSRGraph H w s17.mem (s16.arrEnv 12) (s16.arrEnv 13)
    refine ⟨by rw [hs17Off 0 (Nat.zero_le n'), hs16Off 0 (Nat.zero_le n')]; simp,
      fun q ↦ by rw [hs17Off (q.1 + 1) q.isLt, hs17Off q.1 (le_of_lt q.isLt)]; exact hOffStep q,
      by rw [hs17Off n' (le_refl n'), hOffEnd]; omega,
      by change n' < 2 ^ w; omega,
      fun q k hk1 hk2 ↦ ?_,
      fun q k₁ k₂ h1a h1b h2a h2b hEq ↦ ?_⟩
    · rw [hs17Off q.1 (le_of_lt q.isLt)] at hk1
      rw [hs17Off (q.1 + 1) q.isLt, hOffStep q] at hk2
      set t := k - s16.mem (s16.arrEnv 12) q.1
      have hkt : s16.mem (s16.arrEnv 12) q.1 + t = k := by omega
      have htd : t < H.degree q := by omega
      rcases hs17Data q t htd with ⟨idx, hIdxLt, hIdxEq, hDataEq⟩
      have hvW := (misSurvEmb_spec (solArr := s.arrEnv 5) hCut q).1
      have hdb := hCut.del_bounds (emb q)
      have hMem := List.getElem_mem (l := (List.range (s.mem (s.arrEnv 3) (emb q).1 -
        s.mem (s.arrEnv 2) (emb q).1)).filter (Pnbr q))
        (by change t < filterCount (Pnbr q) _; rw [hfcAll q]; exact htd)
      rw [← hIdxEq, List.mem_filter] at hMem
      have hPnbr : Pnbr q idx = true := hMem.2
      have hInt := (hCut.internal_mem (emb q) hvW (s.mem (s.arrEnv 2) (emb q).1 + idx) (by omega)
        (by omega)).mp ⟨by omega, by omega⟩
      let u : Fin n := ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb q).1 + idx), hInt.1⟩
      have hSt := hs16Stat u hInt.2
      simp only [Pnbr, decide_eq_true_eq] at hPnbr
      change s16.mem (s16.arrEnv 9) u.1 ≠ 0 at hPnbr
      rw [hSt] at hPnbr
      have hNoU : ∀ x ∈ U, G.Adj u x → s.mem (s.arrEnv 5) x.1 = 0 := by
        by_contra hNot; simp [hNot] at hPnbr
      rcases (mem_range_misSurvEmb_iff (solArr := s.arrEnv 5) hCut u).mpr ⟨hInt.2, hNoU⟩ with
        ⟨q', hq'Eq⟩
      have hVal : s17.mem (s16.arrEnv 13) k = q'.1 := by
        rw [← hkt, hDataEq,
          show s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb q).1 + idx) = (emb q').1
            from (congrArg Fin.val hq'Eq).symm]
        exact hs16Pos q'
      refine ⟨by rw [hVal]; exact q'.isLt, ?_⟩
      change G.Adj (emb q) (emb ⟨s17.mem (s16.arrEnv 13) k, _⟩)
      have hFinEq : (⟨s17.mem (s16.arrEnv 13) k, by rw [hVal]; exact q'.isLt⟩ : Fin n') = q' :=
        Fin.ext hVal
      have hEmbEq : emb ⟨s17.mem (s16.arrEnv 13) k, by rw [hVal]; exact q'.isLt⟩ = u := by
        rw [hFinEq]; exact hq'Eq
      rw [hEmbEq]
      exact (hCut.csr.adj_mem (emb q) (s.mem (s.arrEnv 2) (emb q).1 + idx) (by omega) (by omega)).2
    · rw [hs17Off q.1 (le_of_lt q.isLt)] at h1a h2a
      rw [hs17Off (q.1 + 1) q.isLt, hOffStep q] at h1b h2b
      set t₁ := k₁ - s16.mem (s16.arrEnv 12) q.1
      set t₂ := k₂ - s16.mem (s16.arrEnv 12) q.1
      have hkt1 : s16.mem (s16.arrEnv 12) q.1 + t₁ = k₁ := by omega
      have hkt2 : s16.mem (s16.arrEnv 12) q.1 + t₂ = k₂ := by omega
      have ht1 : t₁ < H.degree q := by omega
      have ht2 : t₂ < H.degree q := by omega
      rcases hs17Data q t₁ ht1 with ⟨idx₁, hI1Lt, hI1Eq, hD1⟩
      rcases hs17Data q t₂ ht2 with ⟨idx₂, hI2Lt, hI2Eq, hD2⟩
      have hvW := (misSurvEmb_spec (solArr := s.arrEnv 5) hCut q).1
      have hdb := hCut.del_bounds (emb q)
      have hSurv : ∀ (t : ℕ) (ht : t < H.degree q) (idx : ℕ),
          idx < s.mem (s.arrEnv 3) (emb q).1 - s.mem (s.arrEnv 2) (emb q).1 →
          idx = ((List.range (s.mem (s.arrEnv 3) (emb q).1 -
            s.mem (s.arrEnv 2) (emb q).1)).filter (Pnbr q))[t]'(by
              change t < filterCount (Pnbr q) _; rw [hfcAll q]; exact ht) →
          ∃ q' : Fin n', (emb q').1 = s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb q).1 + idx) ∧
            s16.mem (s16.arrEnv 10) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb q).1 + idx)) =
              q'.1 := fun t ht idx hLt hEqI ↦ by
        have hMem := List.getElem_mem (l := (List.range (s.mem (s.arrEnv 3) (emb q).1 -
          s.mem (s.arrEnv 2) (emb q).1)).filter (Pnbr q))
          (by change t < filterCount (Pnbr q) _; rw [hfcAll q]; exact ht)
        rw [← hEqI, List.mem_filter] at hMem
        have hPnbr : Pnbr q idx = true := hMem.2
        have hInt := (hCut.internal_mem (emb q) hvW (s.mem (s.arrEnv 2) (emb q).1 + idx) (by omega)
          (by omega)).mp ⟨by omega, by omega⟩
        let u : Fin n := ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb q).1 + idx), hInt.1⟩
        have hSt := hs16Stat u hInt.2
        simp only [Pnbr, decide_eq_true_eq] at hPnbr
        change s16.mem (s16.arrEnv 9) u.1 ≠ 0 at hPnbr
        rw [hSt] at hPnbr
        have hNoU : ∀ x ∈ U, G.Adj u x → s.mem (s.arrEnv 5) x.1 = 0 := by
          by_contra hNot; simp [hNot] at hPnbr
        rcases (mem_range_misSurvEmb_iff (solArr := s.arrEnv 5) hCut u).mpr ⟨hInt.2, hNoU⟩ with
          ⟨q', hq'Eq⟩
        exact ⟨q', congrArg Fin.val hq'Eq, by
          change s16.mem (s16.arrEnv 10) u.1 = q'.1
          rw [← congrArg Fin.val hq'Eq]; exact hs16Pos q'⟩
      rcases hSurv t₁ ht1 idx₁ hI1Lt hI1Eq with ⟨q₁, hq1V, hq1P⟩
      rcases hSurv t₂ ht2 idx₂ hI2Lt hI2Eq with ⟨q₂, hq2V, hq2P⟩
      rw [← hkt1, ← hkt2, hD1, hD2, hq1P, hq2P] at hEq
      have hAdjEq : s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb q).1 + idx₁) =
          s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) (emb q).1 + idx₂) := by
        rw [← hq1V, ← hq2V, show q₁ = q₂ from Fin.ext hEq]
      have hPosEq := hCut.csr.adj_nodup (emb q) _ _ (by omega) (by omega) (by omega) (by omega)
        hAdjEq
      have hIdxSame : idx₁ = idx₂ := by omega
      have hNd : ((List.range (s.mem (s.arrEnv 3) (emb q).1 -
          s.mem (s.arrEnv 2) (emb q).1)).filter (Pnbr q)).Nodup :=
        List.Nodup.filter _ List.nodup_range
      have htEq : t₁ = t₂ :=
        (List.Nodup.getElem_inj_iff hNd).mp (hI1Eq.symm.trans (hIdxSame.trans hI2Eq))
      omega
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w misExtendActFillProg s16 s24 _ _ R T :=
    ⟨_, _, Eval.seq hE17 (Eval.seq hE18 (Eval.seq hE19
      (Eval.seq hE20 (Eval.seq hE21 (Eval.seq hE22 (Eval.seq hE23 hE24))))))⟩
  refine ⟨s24, _, _, Rall, Tall, hAll, hs16Sc, by change s.nextArr ≤ s16.nextArr + 1; omega,
    by simp [s24, s23], by simp [s24],
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hs24A.1]; exact (hs16Alloc 12 (by decide)).1
      · rw [hs24A.2.1]; exact (hs16Alloc 13 (by decide)).1
      · rw [hs24A.2.2.1]; exact (hs16Alloc 8 (by decide)).1
      · rw [hs24A.2.2.2.1]; exact (hs16Alloc 14 (by decide)).1
      · rw [hs24A.2.2.2.2]; exact (hs16Alloc 15 (by decide)).1,
    hs17Pres0, hCSR,
    fun q ↦ by rw [hs24A.2.2.1]; exact hs17Orig q, ?_, ?_⟩
  · have hSumW : ∑ q ∈ Finset.range n', Wb q ≤ 500 * ∑ v ∈ W_act, (1 + G.degree v) := by
      have h1 : ∑ q ∈ Finset.range n', Wb q = 500 * ∑ q : Fin n', (1 + G.degree (emb q)) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Wb, q.isLt, ↓reduceDIte, Fin.eta]; omega
      rw [h1]; exact Nat.mul_le_mul_left 500 hBnds.2.2.2
    rw [show (WExpr.reg 4).eval w s16.mem s16.arrEnv s16.env = n' from hs16E4] at hWp
    simp at hWp ⊢
    omega
  · have hSup : (Finset.range ((WExpr.reg 4).eval w s16.mem s16.arrEnv s16.env)).sup Db ≤
        200 * (Nat.clog 2 (n + 2) + 1) + 60 := Finset.sup_le fun _ _ ↦ le_refl _
    simp only [WExpr.cost_reg] at hDp ⊢
    omega

/-- Exact strict-CREW specification of `misExtendActProg`, matching
`ExtendableGraphProblem.extendAct_spec` with `cA = 2500` and `dA = 1`. -/
theorem eval_misExtendActProg {w n lo hi : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U W_act : Finset (Fin n)) {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (_he0 : s.env 0 = n) (he1 : s.env 1 = lo) (he2 : s.env 2 = hi)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hSolU : MISSolValid G U s.mem (s.arrEnv 5))
    (_hSolFit : ∀ v < n, s.mem (s.arrEnv 5) v < 2 ^ w) :
    ∃ s' W D R T, ∃ (n' : ℕ) (H : SimpleGraph (Fin n')) (_ : DecidableRel H.Adj),
      Eval .crew w misExtendActProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr ∧
      s'.env 0 = n' ∧ s'.env 1 = H.edgeFinset.card ∧
      n' ≤ W_act.card ∧ H.edgeFinset.card ≤ inducedEdgeCount G W_act ∧
      (∀ r ∈ [0, 1, 2, 3, 4], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      MISIsInstance w H s'.mem (s'.arrEnv 0) (s'.arrEnv 1) (s'.arrEnv 3) (s'.arrEnv 4) ∧
      (∀ i < n', s'.mem (s'.arrEnv 2) i < n) ∧
      (∀ i₁ < n', ∀ i₂ < n', s'.mem (s'.arrEnv 2) i₁ = s'.mem (s'.arrEnv 2) i₂ → i₁ = i₂) ∧
      (∀ (memSub : Mem) (subSol : ArrId),
        (∀ r ∈ [0, 1, 2, 3, 4], ∀ j, memSub (s'.arrEnv r) j = s'.mem (s'.arrEnv r) j) →
        (∀ j, memSub (s.arrEnv 5) j = s'.mem (s.arrEnv 5) j) →
        MISInstSolValid w H memSub (s'.arrEnv 0) (s'.arrEnv 1) (s'.arrEnv 3) (s'.arrEnv 4)
          subSol →
        ∀ (memComb : Mem),
          (∀ i < n', memComb (s.arrEnv 5) (s'.mem (s'.arrEnv 2) i) = memSub subSol i) →
          (∀ v < n, (∀ i < n', s'.mem (s'.arrEnv 2) i ≠ v) →
            memComb (s.arrEnv 5) v = s'.mem (s.arrEnv 5) v) →
          MISSolValid G (U ∪ W_act) memComb (s.arrEnv 5)) ∧
      W ≤ 2500 * (∑ v ∈ W_act, (1 + G.degree v) + 1) ∧
      D ≤ 2500 * Nat.clog 2 (n + 2) + 2500 + 1 := by
  let P := misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)
  let n' := filterCount P (hi - lo)
  let emb := misSurvEmb (solArr := s.arrEnv 5) hCut
  let H := G.comap emb
  have hBnds := misSurvEmb_bounds (solArr := s.arrEnv 5) hCut
  rcases eval_misExtendActAliveProg hw hBound he1 he2 hFresh hCut hSolU.1 with
    ⟨s4, W1, D1, _, _, hE1, hs4Sc, hs4Nx, hs4E3, hs4A05, hs4A67, hs4Pres0, hs4Slice, hs4Alive,
      hW1, hD1⟩
  rcases eval_misExtendActIndexProg hw hBound hFresh hCut hs4Sc hs4Nx hs4E3 hs4A05 hs4A67
      hs4Pres0 hs4Slice hs4Alive with
    ⟨s9, W2, D2, _, _, hE2, hs9Sc, hs9Nx, hs9E4, hs9A05, hs9A810, hs9Pres0, hs9Orig, hs9Stat,
      hs9Pos, hW2, hD2⟩
  rcases eval_misExtendActSetup2Prog hw hBound hFresh hCut hs9Sc hs9Nx hs9E4 hs9A05 hs9A810
      hs9Pres0 hs9Orig hs9Stat hs9Pos with
    ⟨s16, W3, D3, _, _, hE3, hs16Sc, hs16Nx, hs16E4, hs16E6, hs16A05, hs16Alloc, hs16Ne13,
      hs16Pres0, hs16Orig, hs16Stat, hs16Pos, hs16Off, hW3, hD3⟩
  rcases eval_misExtendActFillProg hw hBound hFresh hCut hs16Sc hs16Nx hs16E4 hs16E6 hs16A05
      hs16Alloc hs16Ne13 hs16Pres0 hs16Orig hs16Stat hs16Pos hs16Off with
    ⟨s', W4, D4, _, _, hE4, hs'Sc, hs'Nx, hs'E0, hs'E1, hs'Alloc, hs'Pres0, hInst, hs'Orig,
      hW4, hD4⟩
  have hkLeS : hi - lo ≤ ∑ v ∈ W_act, (1 + G.degree v) := by
    calc hi - lo = W_act.card := hBnds.1
      _ = ∑ _v ∈ W_act, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ W_act, (1 + G.degree v) := Finset.sum_le_sum fun _ _ ↦ by omega
  refine ⟨s', _, _, _, _, n', H, inferInstance,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 hE4)),
    hs'Sc, hs'Nx, hs'E0, hs'E1, hBnds.2.1, hBnds.2.2.1, hs'Alloc, hs'Pres0, hInst,
    fun i hi' ↦ by rw [hs'Orig ⟨i, hi'⟩]; exact (emb ⟨i, hi'⟩).isLt,
    fun i₁ h1 i₂ h2 hEq ↦ by
      rw [hs'Orig ⟨i₁, h1⟩, hs'Orig ⟨i₂, h2⟩] at hEq
      exact congrArg Fin.val (misSurvEmb_injective (solArr := s.arrEnv 5) hCut (Fin.ext hEq)),
    fun memSub subSol _ _ hSubSol memComb hCombIn hCombOut ↦ ?_, ?_, ?_⟩
  · have hCombSurv : ∀ q : Fin n', memComb (s.arrEnv 5) (emb q).1 = memSub subSol q.1 := fun q ↦ by
      rw [← hs'Orig q]; exact hCombIn q.1 q.isLt
    have hCombNotSurv : ∀ v : Fin n, (∀ q : Fin n', emb q ≠ v) →
        memComb (s.arrEnv 5) v.1 = s.mem (s.arrEnv 5) v.1 := fun v hNo ↦ by
      have hOut : ∀ i < n', s'.mem (s'.arrEnv 2) i ≠ v.1 := fun i hi' hEq ↦
        hNo ⟨i, hi'⟩ (Fin.ext ((hs'Orig ⟨i, hi'⟩).symm.trans hEq))
      exact (hCombOut v.1 v.isLt hOut).trans (hs'Pres0 _ v.1 (hFresh 5 (by decide)))
    have hCombU : ∀ u ∈ U, memComb (s.arrEnv 5) u.1 = s.mem (s.arrEnv 5) u.1 := fun u huU ↦
      hCombNotSurv u fun q hEq ↦
        Finset.disjoint_left.mp hCut.disj huU
          (hEq ▸ (misSurvEmb_spec (solArr := s.arrEnv 5) hCut q).1)
    refine ⟨fun v ↦ ?_, fun v hvNot ↦ ?_, fun u hu v hv hadj hu1 ↦ ?_, fun v hv hv0 ↦ ?_⟩
    · by_cases hIn : ∃ q : Fin n', emb q = v
      · rcases hIn with ⟨q, rfl⟩; rw [hCombSurv q]; exact hSubSol.1 q
      · push Not at hIn; rw [hCombNotSurv v hIn]; exact hSolU.1 v
    · have hvNotU : v ∉ U := fun h ↦ hvNot (Finset.mem_union_left W_act h)
      have hvNotW : v ∉ W_act := fun h ↦ hvNot (Finset.mem_union_right U h)
      have hNo : ∀ q : Fin n', emb q ≠ v := fun q hEq ↦
        hvNotW (hEq ▸ (misSurvEmb_spec (solArr := s.arrEnv 5) hCut q).1)
      rw [hCombNotSurv v hNo]; exact hSolU.2.1 v hvNotU
    · by_cases huS : ∃ qu : Fin n', emb qu = u <;> by_cases hvS : ∃ qv : Fin n', emb qv = v
      · rcases huS with ⟨qu, rfl⟩; rcases hvS with ⟨qv, rfl⟩
        rw [hCombSurv qu] at hu1; rw [hCombSurv qv]
        exact hSubSol.2.2.1 qu (Finset.mem_univ qu) qv (Finset.mem_univ qv) hadj hu1
      · rcases huS with ⟨qu, rfl⟩; push Not at hvS
        rw [hCombNotSurv v hvS]
        rcases Finset.mem_union.mp hv with hvU | hvW
        · exact (misSurvEmb_spec (solArr := s.arrEnv 5) hCut qu).2 v hvU hadj
        · exact hSolU.2.1 v (fun hU ↦ Finset.disjoint_left.mp hCut.disj hU hvW)
      · rcases hvS with ⟨qv, rfl⟩; push Not at huS
        rw [hCombNotSurv u huS] at hu1
        rcases Finset.mem_union.mp hu with huU | huW
        · have h0 := (misSurvEmb_spec (solArr := s.arrEnv 5) hCut qv).2 u huU hadj.symm
          omega
        · have h0 := hSolU.2.1 u (fun hU ↦ Finset.disjoint_left.mp hCut.disj hU huW)
          omega
      · push Not at huS hvS
        rw [hCombNotSurv u huS] at hu1; rw [hCombNotSurv v hvS]
        rcases Finset.mem_union.mp hu with huU | huW
        · rcases Finset.mem_union.mp hv with hvU | hvW
          · exact hSolU.2.2.1 u huU v hvU hadj hu1
          · exact hSolU.2.1 v (fun hU ↦ Finset.disjoint_left.mp hCut.disj hU hvW)
        · have h0 := hSolU.2.1 u (fun hU ↦ Finset.disjoint_left.mp hCut.disj hU huW)
          omega
    · by_cases hvS : ∃ qv : Fin n', emb qv = v
      · rcases hvS with ⟨qv, rfl⟩
        rw [hCombSurv qv] at hv0
        rcases hSubSol.2.2.2 qv (Finset.mem_univ qv) hv0 with ⟨qu, _, hadjH, hqu1⟩
        exact ⟨emb qu, Finset.mem_union_right U (misSurvEmb_spec (solArr := s.arrEnv 5) hCut qu).1,
          hadjH, (hCombSurv qu).trans hqu1⟩
      · push Not at hvS
        rcases Finset.mem_union.mp hv with hvU | hvW
        · rw [hCombU v hvU] at hv0
          rcases hSolU.2.2.2 v hvU hv0 with ⟨u, huU, hadj, hu1⟩
          exact ⟨u, Finset.mem_union_left W_act huU, hadj, (hCombU u huU).trans hu1⟩
        · have hNotAll : ¬ (∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0) := fun hAll ↦ by
            rcases (mem_range_misSurvEmb_iff (solArr := s.arrEnv 5) hCut v).mpr ⟨hvW, hAll⟩ with
              ⟨q, hq⟩
            exact hvS q hq
          push Not at hNotAll
          rcases hNotAll with ⟨u, huU, hadj, huNe0⟩
          have hu01 := hSolU.1 u
          exact ⟨u, Finset.mem_union_left W_act huU, hadj, by rw [hCombU u huU]; omega⟩
  · have hW2' : W2 ≤ 450 * (hi - lo + 1) := hW2
    omega
  · omega

end Papers.arxiv_2608_08296
