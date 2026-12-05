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

public import Papers.arxiv_2608_08296.LubyMISActSetup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Property (A2) Active-Subgraph Degree Setup for MIS

This module implements Stage 3 of `misExtendActProg`: computing surviving induced degrees
`deg_H(q)` in parallel via `misSurvDegThreadProg`, prefix-summing to `hOff[0..n']` and `2*m'`,
and allocating `hData`, `aux0`, and `aux1` in strict CREW.

## Main definitions

- `misSurvDegThreadProg`: per-vertex strict-CREW thread computing `deg_H(q)` into `degH[q]`.
- `misExtendActSetup2Prog`: Stage 3 degree computation, prefix sum, and output array allocations.

## Main results

- `eval_misExtendActSetup2Prog`: exact strict-CREW specification of Stage 3.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Stage 3: Surviving Degree Prefix Sum & Allocations (`misExtendActSetup2Prog`) -/

/-- Per-vertex strict-CREW thread body for Stage 3: computes `deg_H(q)` into `degH[q]`. -/
def misSurvDegThreadProg : PRAMProg :=
  .seq (.setReg 11 (.load 8 (.reg 10))) <|
  .seq (.setReg 12 (.load 2 (.reg 11))) <|
  .seq (.setReg 13 (.sub (.load 3 (.reg 11)) (.reg 12))) <|
  .seq (.allocFill 14 15 (.reg 13) (.load 9 (.load 1 (.add (.reg 12) (.reg 15))))) <|
  .seq (.call [.reg 13] [14] [14] [15] prefixSumProg) <|
  .parWrite 15 (.const 1) (.const 1) 11 (.reg 10) (.reg 14)

/-- Stage 3 of `misExtendActProg`: computes `degH[0..n')`, prefix-sums to `hOff[0..n']` (`arr 12`)
and `2*m'` (`env 5`), computes `m' = (2*m')/2` (`env 6`), and allocates `hData` (`arr 13`), `aux0`
(`arr 14`), and `aux1` (`arr 15`). -/
def misExtendActSetup2Prog : PRAMProg :=
  .seq (.allocFill 11 15 (.reg 4) (.const 0)) <|
  .seq (.parFor 10 (.reg 4) misSurvDegThreadProg) <|
  .seq (.call [.reg 4] [11] [5] [12] prefixSumProg) <|
  .seq (.setReg 6 (.div (.reg 5) (.const 2))) <|
  .seq (.allocFill 13 15 (.reg 5) (.const 0)) <|
  .seq (.allocFill 14 15 (.const 0) (.const 0)) <|
  .allocFill 15 15 (.const 0) (.const 0)

/-- Exact strict-CREW specification of `misSurvDegThreadProg` for a single surviving vertex `q`. -/
private theorem eval_misSurvDegThreadProg {w n lo hi q : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {U W_act : Finset (Fin n)} {s s10 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (_hs10Sc : s10.scope = s.scope) (_hs10Nx : s10.nextArr = s.nextArr + 7)
    (hs10A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s10.arrEnv r = s.arrEnv r)
    (hs10Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s10.mem aid j = s.mem aid j)
    (hqLt : q < filterCount (misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5))
      (hi - lo))
    (hs10Orig : s10.mem (s10.arrEnv 8) q =
      (misSurvEmb (solArr := s.arrEnv 5) hCut ⟨q, hqLt⟩).1)
    (hs10Stat : ∀ v ∈ W_act, s10.mem (s10.arrEnv 9) v.1 =
      if ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 then 1 else 0) :
    let P := misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)
    let n' := filterCount P (hi - lo)
    let emb := misSurvEmb (solArr := s.arrEnv 5) hCut
    let H := G.comap emb
    let qv : Fin n' := ⟨q, hqLt⟩
    let st0 : PRAMState :=
      { s10 with
        env := Function.update s10.env 10 q
        scope := q :: s10.nextArr :: s10.scope
        nextArr := 0 }
    ∃ st6 W D R T,
      Eval .crew w misSurvDegThreadProg st0 st6 W D R T ∧
      st6.mem (s10.arrEnv 11) q = H.degree qv ∧
      W ≤ 400 * (G.degree (emb qv) + 1) ∧
      D ≤ 180 * (Nat.clog 2 (n + 2) + 1) + 40 ∧
      (∀ p, R p → p.1 ∈ [s10.arrEnv 1, s10.arrEnv 2, s10.arrEnv 3, s10.arrEnv 8, s10.arrEnv 9] ∨
        AllocUnder (q :: s10.nextArr :: s10.scope) 0 p.1) ∧
      (∀ p, T p → (p.1 = s10.arrEnv 11 ∧ p.2 = q) ∨
        AllocUnder (q :: s10.nextArr :: s10.scope) 0 p.1) := by
  intro P n' emb H qv st0
  let v := emb qv
  have hvW : v ∈ W_act := (misSurvEmb_spec (solArr := s.arrEnv 5) hCut qv).1
  have hdb := hCut.del_bounds v
  have hEnd := hCut.csr.off_end_eq_two_mul_edges
  have hStep := hCut.csr.off_succ v
  have hOff1 : s.mem (s.arrEnv 0) (v.1 + 1) ≤ 2 * G.edgeFinset.card :=
    hEnd ▸ hCut.csr.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n)
  let intDeg := s.mem (s.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1
  have hIntLeG : intDeg ≤ G.degree v := by omega
  have hDegLtN : G.degree v < n := by simpa using G.degree_lt_card_verts v
  have hM10 : ∀ r ∈ [1, 2, 3], ∀ j, s10.mem (s10.arrEnv r) j = s.mem (s.arrEnv r) j := by
    intro r hr j
    have hr' : r ∈ [0, 1, 2, 3, 4, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
    rw [hs10A05 r hr']; exact hs10Pres0 _ j (hFresh r hr')
  have hqLeN : q < n := by
    have h1 := (misSurvEmb_bounds (solArr := s.arrEnv 5) hCut).2.1
    have h3 : W_act.card ≤ n := by simpa using Finset.card_le_univ W_act
    omega
  -- Steps 1–3: load `v`, `leftDel[v]`, `intDeg`
  let st1 := st0.setReg 11 v.1
  have hE1 : Eval .crew w (.setReg 11 (.load 8 (.reg 10))) st0 st1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by simp [st0]; omega))
        (by simp only [WExpr.eval_reg, st0, Function.update_self, hs10Orig]; have := v.isLt; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, st0, Function.update_self,
          hs10Orig]; rfl) (by funext r; rfl)
  let st2 := st1.setReg 12 (s.mem (s.arrEnv 2) v.1)
  have hst1E11 : st1.env 11 = v.1 := by simp [st1]
  have hE2 : Eval .crew w (.setReg 12 (.load 2 (.reg 11))) st1 st2 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [hst1E11]; have := v.isLt; omega))
        (by simp only [WExpr.eval_reg, hst1E11]; change s10.mem (s10.arrEnv 2) v.1 < 2 ^ w
            rw [hM10 2 (by decide)]; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load,
          hst1E11]; change s10.mem (s10.arrEnv 2) v.1 = _
          exact hM10 2 (by decide) _)
      (by funext r; rfl)
  let st3 := st2.setReg 13 intDeg
  have hst2E11 : st2.env 11 = v.1 := by simp [st2, hst1E11]
  have hst2E12 : st2.env 12 = s.mem (s.arrEnv 2) v.1 := by simp [st2]
  have hE3 : Eval .crew w (.setReg 13 (.sub (.load 3 (.reg 11)) (.reg 12))) st2 st3 4 4 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_sub
        (WExpr.fits_load (WExpr.fits_reg (by rw [hst2E11]; have := v.isLt; omega))
          (by simp only [WExpr.eval_reg, hst2E11]; change s10.mem (s10.arrEnv 3) v.1 < 2 ^ w
              rw [hM10 3 (by decide)]; omega))
        (WExpr.fits_reg (by rw [hst2E12]; omega)))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_sub, hst2E11,
          hst2E12]
          change s10.mem (s10.arrEnv 3) v.1 - s.mem (s.arrEnv 2) v.1 = intDeg
          rw [hM10 3 (by decide)])
      (by funext r; rfl)
  have hst3E10 : st3.env 10 = q := by simp [st3, st2, st1, st0]
  have hst3E12 : st3.env 12 = s.mem (s.arrEnv 2) v.1 := by simp [st3, hst2E12]
  have hst3E13 : st3.env 13 = intDeg := by simp [st3]
  -- Step 4: `allocFill 14` of `statusArr[adjData[leftDel[v] + t]]`
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 14) (var := 15)
      (lenExpr := .reg 13) (initExpr := .load 9 (.load 1 (.add (.reg 12) (.reg 15)))) (s := st3)
      (WExpr.fits_reg (by rw [hst3E13]; omega))
      (fun t ht ↦ by
        have htd : t < intDeg := by simpa [hst3E13] using ht
        have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + t) (by omega)
          (by omega)).mp ⟨by omega, by omega⟩
        have hSt := hs10Stat ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t), hInt.1⟩ hInt.2
        exact ⟨by omega, WExpr.fits_load
          (WExpr.fits_load
            (WExpr.fits_add (WExpr.fits_reg (by simp [hst3E12]; omega))
              (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self,
                  Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst3E12]; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst3E12]
                change s10.mem (s10.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t) < 2 ^ w
                rw [hM10 1 (by decide)]; have := hInt.1; omega))
          (by simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst3E12]
              change s10.mem (s10.arrEnv 9)
                (s10.mem (s10.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t)) < 2 ^ w
              rw [hM10 1 (by decide)]; dsimp only at hSt; rw [hSt]; split_ifs <;> omega)⟩) with
    ⟨mem4, hE4, hW4, _⟩
  set st4 : PRAMState :=
    { st3 with
      mem := mem4
      arrEnv := Function.update st3.arrEnv 14 (st3.nextArr :: st3.scope)
      nextArr := st3.nextArr + 1 }
  have hst4A14 : st4.arrEnv 14 = 0 :: q :: s10.nextArr :: s10.scope := rfl
  have hst4Vals : ∀ t < intDeg, st4.mem (st4.arrEnv 14) t =
      s10.mem (s10.arrEnv 9) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t)) := fun t ht ↦ by
    change mem4 (st3.nextArr :: st3.scope) t = _
    rw [hW4 t (by simpa [hst3E13] using ht)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
        Function.update_self, Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hst3E12]
    change s10.mem (s10.arrEnv 9) (s10.mem (s10.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t)) = _
    rw [hM10 1 (by decide)]
  -- Step 5: `call prefixSumProg` on `arr 14` → `reg 14 = H.degree qv`
  let sc5 : PRAMState :=
    { mem := st4.mem
      env := fun r ↦ ([WExpr.reg 13].map (WExpr.eval w st4.mem st4.arrEnv st4.env)).getD r 0
      arrEnv := fun r ↦ st4.arrEnv ([14].getD r 0)
      scope := st4.nextArr :: st4.scope
      nextArr := 0 }
  have hsc5_0 : sc5.env 0 = intDeg := by
    simp only [sc5, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_reg, st4, hst3E13]
  have hSumDeg : ∑ t ∈ Finset.range intDeg, sc5.mem (sc5.arrEnv 0) t = H.degree qv := by
    have hEq : ∑ t ∈ Finset.range intDeg, sc5.mem (sc5.arrEnv 0) t =
        ∑ t ∈ Finset.range intDeg,
          s10.mem (s10.arrEnv 9) (s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t)) :=
      Finset.sum_congr rfl fun t ht ↦ hst4Vals t (Finset.mem_range.mp ht)
    rw [hEq]
    exact (misSurvEmb_degree_eq_sum (solArr := s.arrEnv 5) hCut (s10.mem (s10.arrEnv 9))
      hs10Stat qv).symm
  have hDegHLe : H.degree qv ≤ G.degree v := by
    rw [← hSumDeg]
    calc ∑ t ∈ Finset.range intDeg, sc5.mem (sc5.arrEnv 0) t
        ≤ ∑ _t ∈ Finset.range intDeg, 1 := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have htd := Finset.mem_range.mp ht
          change st4.mem (st4.arrEnv 14) t ≤ 1
          rw [hst4Vals t htd]
          have hInt := (hCut.internal_mem v hvW (s.mem (s.arrEnv 2) v.1 + t) (by omega)
            (by omega)).mp ⟨by omega, by omega⟩
          have hSt := hs10Stat ⟨s.mem (s.arrEnv 1) (s.mem (s.arrEnv 2) v.1 + t), hInt.1⟩ hInt.2
          dsimp only at hSt; rw [hSt]; split_ifs <;> omega
      _ = intDeg := by simp
      _ ≤ G.degree v := hIntLeG
  rcases eval_prefixSumProg (w := w) (s := sc5) hw (by rw [hsc5_0]; omega)
      (by rw [hsc5_0, hSumDeg]; omega) with
    ⟨sb5, W5, D5, R5, T5, hEb5, _, _, _, hTb5, hRb5, hsb5E0, _, hW5, hD5⟩
  have hCall5 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 13]) (arrArgs := [14])
    (retRegs := [14]) (retArrs := [15]) (body := prefixSumProg) (s := st4)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by change st3.env 13 < 2 ^ w; rw [hst3E13]; omega)) hEb5
  set st5 : PRAMState :=
    { st4 with
      mem := sb5.mem
      env := writeRegs st4.env [14] ((List.range 1).map sb5.env)
      arrEnv := writeRegs st4.arrEnv [15] ((List.range 1).map sb5.arrEnv)
      nextArr := st4.nextArr + 1 }
  have hst5E10 : st5.env 10 = q := by simp [st5, List.range_one, st4, hst3E10]
  have hst5E14 : st5.env 14 = H.degree qv := by
    simp only [st5, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_self]
    rw [hsb5E0, hsc5_0, hSumDeg]
  have hst5A11 : st5.arrEnv 11 = s10.arrEnv 11 := by
    simp [st5, List.range_one, st4, st3, st2, st1, st0]
  -- Step 6: `parWrite` writing `degH[q] := H.degree qv`
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (countExpr := .const 1)
      (condExpr := .const 1) (arrReg := 11) (idxExpr := .reg 10) (valExpr := .reg 14) (s := st5)
      (WExpr.fits_const (c := 1) (by omega))
      (fun t ht ↦ by
        have ht0 : t = 0 := by simp at ht; omega
        exact ⟨by omega, WExpr.fits_const (c := 1) (by omega), fun _ ↦
          ⟨WExpr.fits_reg (by simp [hst5E10]; omega), WExpr.fits_reg (by simp [hst5E14]; omega)⟩⟩)
      (fun t₁ h1 t₂ h2 _ _ _ ↦ by simp at h1 h2; omega) with
    ⟨mem6, hE6, hWr6, _⟩
  set st6 : PRAMState := { st5 with mem := mem6 }
  have hWrQ : st6.mem (s10.arrEnv 11) q = H.degree qv := by
    have hw6 := hWr6 0 (by simp) (by simp)
    simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (10 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), hst5E10, hst5E14, hst5A11] at hw6
    exact hw6
  refine ⟨st6, _, _, _, _,
    Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hCall5 hE6)))),
    hWrQ, ?_, ?_,
    fun p hp ↦ by
      rcases hp with h1 | h2 | h3 | h4 | (⟨e, he, h5a⟩ | h5b) | h6
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h1
        left; have ha : p.1 = s10.arrEnv 8 := congrArg Prod.fst h1; simp [ha]
      · simp only [WExpr.reads_reg, WExpr.reads_load, false_or] at h2
        left; have ha : p.1 = s10.arrEnv 2 := congrArg Prod.fst h2; simp [ha]
      · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or, or_false] at h3
        left; have ha : p.1 = s10.arrEnv 3 := congrArg Prod.fst h3; simp [ha]
      · rcases h4 with h4a | ⟨_, _, h4b⟩
        · simp at h4a
        · simp only [WExpr.reads_reg, WExpr.reads_load, WExpr.reads_binop, false_or,
            or_false] at h4b
          rcases h4b with hEq | hEq
          · left; have ha : p.1 = s10.arrEnv 1 := congrArg Prod.fst hEq; simp [ha]
          · left; have ha : p.1 = s10.arrEnv 9 := congrArg Prod.fst hEq; simp [ha]
      · simp only [List.mem_singleton] at he; subst he; simp at h5a
      · rcases hRb5 p.1 p.2 h5b with ⟨hA, _⟩ | hCh
        · right; change p.1 = st4.arrEnv 14 at hA
          rw [hA, hst4A14]; exact AllocUnder.self _ _
        · right; exact AllocUnder.mono (by omega) (AllocUnder.of_child hCh)
      · rcases h6 with h6a | ⟨_, _, h6b | ⟨_, h6c | h6d⟩⟩ <;> simp at *,
    fun p hp ↦ by
      simp only [false_or] at hp
      rcases hp with ⟨hA, _⟩ | h5 | ⟨hA, _, _, _, hIdx⟩
      · right; rw [hA]; exact AllocUnder.self _ _
      · right; exact AllocUnder.mono (by omega) (AllocUnder.of_child (hTb5 p.1 p.2 h5))
      · simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (10 : ℕ) ≠ 15),
          hst5E10] at hIdx
        left; exact ⟨hA.trans hst5A11, hIdx.symm⟩⟩
  · rw [hsc5_0] at hW5
    have hL3 : (WExpr.reg 13).eval w st3.mem st3.arrEnv st3.env = intDeg := hst3E13
    rw [hL3]
    simp only [WExpr.eval_const, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
        WExpr.cost_binop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hMd : max 1 intDeg ≤ G.degree v + 1 := max_le (by omega) (by omega)
    have hW5' : W5 ≤ 360 * (G.degree v + 1) := by omega
    dsimp only [v] at hMd hW5'
    omega
  · rw [hsc5_0] at hD5
    have hC : Nat.clog 2 intDeg ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    simp
    omega

/-- Exact strict-CREW specification of `misExtendActSetup2Prog`. -/
theorem eval_misExtendActSetup2Prog {w n lo hi : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {U W_act : Finset (Fin n)} {s s9 : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 64 * (n + 2 * G.edgeFinset.card + 2) < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCut : OrderedCutAccess G w U W_act s.mem (s.arrEnv 0) (s.arrEnv 1) (s.arrEnv 2)
      (s.arrEnv 3) (s.arrEnv 4) lo hi)
    (hs9Sc : s9.scope = s.scope) (hs9Nx : s9.nextArr = s.nextArr + 6)
    (hs9E4 : s9.env 4 =
      filterCount (misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5))
        (hi - lo))
    (hs9A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s9.arrEnv r = s.arrEnv r)
    (hs9A810 : ∀ r ∈ [8, 9, 10], AllocUnder s.scope s.nextArr (s9.arrEnv r) ∧
      ¬ AllocUnder s9.scope s9.nextArr (s9.arrEnv r))
    (hs9Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s9.mem aid j = s.mem aid j)
    (hs9Orig : ∀ q, s9.mem (s9.arrEnv 8) q.1 = (misSurvEmb (solArr := s.arrEnv 5) hCut q).1)
    (hs9Stat : ∀ v ∈ W_act, s9.mem (s9.arrEnv 9) v.1 =
      if ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 then 1 else 0)
    (hs9Pos : ∀ q, s9.mem (s9.arrEnv 10) (misSurvEmb (solArr := s.arrEnv 5) hCut q).1 = q.1) :
    let P := misAlivePred (hi := hi) (lo := lo) G U s.mem (s.arrEnv 4) (s.arrEnv 5)
    let n' := filterCount P (hi - lo)
    let emb := misSurvEmb (solArr := s.arrEnv 5) hCut
    let H := G.comap emb
    ∃ s16 W D R T,
      Eval .crew w misExtendActSetup2Prog s9 s16 W D R T ∧
      s16.scope = s.scope ∧ s16.nextArr = s.nextArr + 12 ∧
      s16.env 4 = n' ∧ s16.env 6 = H.edgeFinset.card ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5], s16.arrEnv r = s.arrEnv r) ∧
      (∀ r ∈ [8, 9, 10, 12, 13, 14, 15], AllocUnder s.scope s.nextArr (s16.arrEnv r) ∧
        ¬ AllocUnder s16.scope s16.nextArr (s16.arrEnv r)) ∧
      (∀ r ∈ [1, 2, 3, 8, 9, 10, 12], s16.arrEnv r ≠ s16.arrEnv 13) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s16.mem aid j = s.mem aid j) ∧
      (∀ q : Fin n', s16.mem (s16.arrEnv 8) q.1 = (emb q).1) ∧
      (∀ v ∈ W_act, s16.mem (s16.arrEnv 9) v.1 =
        if ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 then 1 else 0) ∧
      (∀ q : Fin n', s16.mem (s16.arrEnv 10) (emb q).1 = q.1) ∧
      (∀ i ≤ n', s16.mem (s16.arrEnv 12) i =
        ∑ q ∈ Finset.range i, if hq : q < n' then H.degree ⟨q, hq⟩ else 0) ∧
      W ≤ 850 * (∑ v ∈ W_act, (1 + G.degree v) + 1) ∧
      D ≤ 360 * (Nat.clog 2 (n + 2) + 1) + 80 := by
  intro P n' emb H
  have hBnds := misSurvEmb_bounds (solArr := s.arrEnv 5) hCut
  have hSl := hCut.slice_le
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
  -- Step 10: `arr 11 := allocFill n' 0` (`degH`)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 11) (var := 15)
      (lenExpr := .reg 4) (initExpr := .const 0) (s := s9)
      (WExpr.fits_reg (by rw [hs9E4]; omega))
      (fun q hq ↦ by
        have hqn : q < n' := by simpa [hs9E4] using hq
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨mem10, hE10, _, hO10⟩
  set s10 : PRAMState :=
    { s9 with
      mem := mem10
      arrEnv := Function.update s9.arrEnv 11 (s9.nextArr :: s9.scope)
      nextArr := s9.nextArr + 1 }
  have hs10Sc : s10.scope = s.scope := hs9Sc
  have hs10Nx : s10.nextArr = s.nextArr + 7 := by change s9.nextArr + 1 = _; omega
  have hs10A11 : s10.arrEnv 11 = (s.nextArr + 6) :: s.scope := by
    simp only [s10, Function.update_self, hs9Sc, hs9Nx]
  have hs10A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s10.arrEnv r = s.arrEnv r := fun r hr ↦ by
    have hne : r ≠ 11 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    simp [s10, hne, hs9A05 r hr]
  have hs10A810 : ∀ r ∈ [8, 9, 10], s10.arrEnv r = s9.arrEnv r := fun r hr ↦ by
    have hne : r ≠ 11 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    simp [s10, hne]
  have hs10Pres9 : ∀ aid j, ¬ AllocUnder s9.scope s9.nextArr aid → s10.mem aid j = s9.mem aid j :=
    fun aid j hNA ↦ hO10 aid j (Or.inl (AllocUnder.ne_of_not hNA (AllocUnder.self _ _)))
  have hs10Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s10.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs10Pres9 aid j fun hA ↦
        hNA (by rw [hs9Sc, hs9Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs9Pres0 aid j hNA)
  have hs10Orig : ∀ q : Fin n', s10.mem (s10.arrEnv 8) q.1 = (emb q).1 := fun q ↦ by
    rw [hs10A810 8 (by decide), hs10Pres9 _ q.1 (hs9A810 8 (by decide)).2]; exact hs9Orig q
  have hs10Stat : ∀ v ∈ W_act, s10.mem (s10.arrEnv 9) v.1 =
      if ∀ u ∈ U, G.Adj v u → s.mem (s.arrEnv 5) u.1 = 0 then 1 else 0 := fun v hvW ↦ by
    rw [hs10A810 9 (by decide), hs10Pres9 _ v.1 (hs9A810 9 (by decide)).2]; exact hs9Stat v hvW
  -- Step 11: `parFor` computing `degH[q] = H.degree q`
  let Post : ℕ → PRAMState → Prop := fun q stQ ↦
    ∀ hq : q < n', stQ.mem (s10.arrEnv 11) q = H.degree ⟨q, hq⟩
  let Wb : ℕ → ℕ := fun q ↦ if hq : q < n' then 400 * (G.degree (emb ⟨q, hq⟩) + 1) else 0
  let Db : ℕ → ℕ := fun _ ↦ 180 * (Nat.clog 2 (n + 2) + 1) + 40
  let Rb : ℕ → ArrId × ℕ → Prop := fun q p ↦
    p.1 ∈ [s10.arrEnv 1, s10.arrEnv 2, s10.arrEnv 3, s10.arrEnv 8, s10.arrEnv 9] ∨
    AllocUnder (q :: s10.nextArr :: s10.scope) 0 p.1
  let Tb : ℕ → ArrId × ℕ → Prop := fun q p ↦
    (p.1 = s10.arrEnv 11 ∧ p.2 = q) ∨ AllocUnder (q :: s10.nextArr :: s10.scope) 0 p.1
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 10) (countExpr := .reg 4)
      (body := misSurvDegThreadProg) (s := s10)
      (WExpr.fits_reg (by change s9.env 4 < 2 ^ w; rw [hs9E4]; omega))
      Post Wb Db Rb Tb
      (fun q hq ↦ by
        have hqn : q < n' := by simpa [s10, hs9E4] using hq
        refine ⟨by omega, ?_⟩
        rcases eval_misSurvDegThreadProg hw hBound hFresh hCut hs10Sc hs10Nx hs10A05 hs10Pres0 hqn
            (hs10Orig ⟨q, hqn⟩) hs10Stat with
          ⟨st6, Wq, Dq, Rq, Tq, hEq, hMemQ, hWq, hDq, hRq, hTq⟩
        exact ⟨st6, Wq, Dq, Rq, Tq, hEq, fun _ ↦ hMemQ,
          by simp only [Wb, hqn, ↓reduceDIte]; exact hWq, hDq, hRq, hTq⟩)
      (fun t₁ _ t₂ _ hne p ⟨h1, h2⟩ ↦ by
        rcases h1 with ⟨h1a', h1b⟩ | h1a <;> rcases h2 with ⟨h2a', h2b⟩ | h2a
        · exact hne (h1b.symm.trans h2b)
        · have hA := AllocUnder.of_parChild h2a
          rw [h1a', hs10A11, hs10Sc, hs10Nx] at hA; exact not_allocUnder_cons_of_lt (by omega) hA
        · have hA := AllocUnder.of_parChild h1a
          rw [h2a', hs10A11, hs10Sc, hs10Nx] at hA; exact not_allocUnder_cons_of_lt (by omega) hA
        · exact not_allocUnder_both_of_ne hne ⟨h1a, h2a⟩)
      (fun t₁ _ t₂ _ hne p ⟨hR, hT⟩ ↦ by
        have hNot11 : ∀ aid,
            aid ∈ [s10.arrEnv 1, s10.arrEnv 2, s10.arrEnv 3, s10.arrEnv 8, s10.arrEnv 9] →
            aid ≠ s10.arrEnv 11 ∧ ¬ AllocUnder s10.scope s10.nextArr aid := fun aid haid ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at haid
          rcases haid with rfl | rfl | rfl | rfl | rfl
          · rw [hs10A05 1 (by decide)]
            exact ⟨AllocUnder.ne_of_not (hFresh 1 (by decide))
              (hs10A11 ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _)),
              fun hA ↦ hFresh 1 (by decide)
                (by rw [hs10Sc, hs10Nx] at hA; exact AllocUnder.mono (by omega) hA)⟩
          · rw [hs10A05 2 (by decide)]
            exact ⟨AllocUnder.ne_of_not (hFresh 2 (by decide))
              (hs10A11 ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _)),
              fun hA ↦ hFresh 2 (by decide)
                (by rw [hs10Sc, hs10Nx] at hA; exact AllocUnder.mono (by omega) hA)⟩
          · rw [hs10A05 3 (by decide)]
            exact ⟨AllocUnder.ne_of_not (hFresh 3 (by decide))
              (hs10A11 ▸ AllocUnder.mono (by omega) (AllocUnder.self _ _)),
              fun hA ↦ hFresh 3 (by decide)
                (by rw [hs10Sc, hs10Nx] at hA; exact AllocUnder.mono (by omega) hA)⟩
          · rw [hs10A810 8 (by decide)]
            exact ⟨AllocUnder.ne_of_not (hs9A810 8 (by decide)).2
              (hs10A11 ▸ (by rw [hs9Sc, hs9Nx]; exact AllocUnder.self _ _)),
              fun hA ↦ (hs9A810 8 (by decide)).2
                (by rw [hs10Sc, hs10Nx] at hA; rw [hs9Sc, hs9Nx]
                    exact AllocUnder.mono (by omega) hA)⟩
          · rw [hs10A810 9 (by decide)]
            exact ⟨AllocUnder.ne_of_not (hs9A810 9 (by decide)).2
              (hs10A11 ▸ (by rw [hs9Sc, hs9Nx]; exact AllocUnder.self _ _)),
              fun hA ↦ (hs9A810 9 (by decide)).2
                (by rw [hs10Sc, hs10Nx] at hA; rw [hs9Sc, hs9Nx]
                    exact AllocUnder.mono (by omega) hA)⟩
        rcases hR with hRm | hRa <;> rcases hT with ⟨hTa, _⟩ | hTa
        · exact (hNot11 p.1 hRm).1 hTa
        · exact (hNot11 p.1 hRm).2 (AllocUnder.of_parChild hTa)
        · have hA := AllocUnder.of_parChild hRa
          rw [hTa, hs10A11, hs10Sc, hs10Nx] at hA; exact not_allocUnder_cons_of_lt (by omega) hA
        · exact not_allocUnder_both_of_ne hne ⟨hRa, hTa⟩) with
    ⟨mem11, stF, Wp, Dp, _, _, hE11, hPost, hWr, hOth, hWp, hDp, _, _⟩
  set s11 : PRAMState := { s10 with mem := mem11, nextArr := s10.nextArr + 1 }
  have hs11Sc : s11.scope = s.scope := hs10Sc
  have hs11Nx : s11.nextArr = s.nextArr + 8 := by change s10.nextArr + 1 = _; omega
  have hs11Pres10 : ∀ aid j, aid ≠ (s.nextArr + 6) :: s.scope →
      ¬ AllocUnder s.scope (s.nextArr + 7) aid → s11.mem aid j = s10.mem aid j :=
    fun aid j hne hNA ↦ hOth aid j fun t _ hT ↦ by
      rcases hT with ⟨hA, _⟩ | hAl
      · exact hne (hA.trans hs10A11)
      · exact hNA (hs10Sc ▸ hs10Nx ▸ AllocUnder.of_parChild hAl)
  have hs11Deg : ∀ q : Fin n', s11.mem (s11.arrEnv 11) q.1 = H.degree q := fun q ↦ by
    have hqEval : q.1 < (WExpr.reg 4).eval w s10.mem s10.arrEnv s10.env := by
      change q.1 < s9.env 4; rw [hs9E4]; exact q.isLt
    change mem11 (s10.arrEnv 11) q.1 = _
    exact (hWr q.1 hqEval (s10.arrEnv 11) q.1 (Or.inl ⟨rfl, rfl⟩)).trans (hPost q.1 hqEval q.isLt)
  -- Step 12: `call prefixSumProg` on `degH` → `reg 5 = 2 * m'`, `arr 12 = hOff`
  let sc12 : PRAMState :=
    { mem := s11.mem
      env := fun r ↦ ([WExpr.reg 4].map (WExpr.eval w s11.mem s11.arrEnv s11.env)).getD r 0
      arrEnv := fun r ↦ s11.arrEnv ([11].getD r 0)
      scope := s11.nextArr :: s11.scope
      nextArr := 0 }
  have hsc12_0 : sc12.env 0 = n' := by
    simp only [sc12, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_reg]
    change s9.env 4 = n'; exact hs9E4
  have hSumPref : ∀ i ≤ n', ∑ q ∈ Finset.range i, sc12.mem (sc12.arrEnv 0) q =
      ∑ q ∈ Finset.range i, if hq : q < n' then H.degree ⟨q, hq⟩ else 0 := fun i hi' ↦
    Finset.sum_congr rfl fun q hq ↦ by
      have hqn : q < n' := lt_of_lt_of_le (Finset.mem_range.mp hq) hi'
      simp only [hqn, ↓reduceDIte]; exact hs11Deg ⟨q, hqn⟩
  have hSumTot : ∑ q ∈ Finset.range n', sc12.mem (sc12.arrEnv 0) q = 2 * H.edgeFinset.card := by
    rw [hSumPref n' (le_refl n'), ← Fin.sum_univ_eq_sum_range]
    have hEq : (∑ q : Fin n', if hq : q.1 < n' then H.degree ⟨q.1, hq⟩ else 0) =
        ∑ q : Fin n', H.degree q :=
      Finset.sum_congr rfl fun q _ ↦ by simp only [q.isLt, ↓reduceDIte, Fin.eta]
    rw [hEq, SimpleGraph.sum_degrees_eq_twice_card_edges H]
  rcases eval_prefixSumProg (w := w) (s := sc12) hw (by rw [hsc12_0]; omega)
      (by rw [hsc12_0, hSumTot]; omega) with
    ⟨sb12, W12, D12, _, _, hEb12, _, _, hsb12A0, hTb12, _, hsb12E0, hsb12Mem, hW12, hD12⟩
  have hCall12 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 4]) (arrArgs := [11])
    (retRegs := [5]) (retArrs := [12]) (body := prefixSumProg) (s := s11)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by change s9.env 4 < 2 ^ w; rw [hs9E4]; omega)) hEb12
  set s12 : PRAMState :=
    { s11 with
      mem := sb12.mem
      env := writeRegs s11.env [5] ((List.range 1).map sb12.env)
      arrEnv := writeRegs s11.arrEnv [12] ((List.range 1).map sb12.arrEnv)
      nextArr := s11.nextArr + 1 }
  have hs12Pres11 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 8) aid →
      s12.mem aid j = s11.mem aid j := fun aid j hNA ↦
    Eval.mem_eq_of_not_writes hEb12 fun hT ↦
      hNA (hs11Sc ▸ hs11Nx ▸ AllocUnder.of_child (hTb12 aid j hT))
  have hs12E4 : s12.env 4 = n' := by
    simp only [s12, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 5)]
    change s9.env 4 = n'; exact hs9E4
  have hs12E5 : s12.env 5 = 2 * H.edgeFinset.card := by
    simp only [s12, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_self]
    rw [hsb12E0, hsc12_0, hSumTot]
  have hs12A12 : s12.arrEnv 12 = sb12.arrEnv 0 := by simp [s12, List.range_one]
  have hs12A12Alloc : AllocUnder s.scope (s.nextArr + 8) (s12.arrEnv 12) ∧
      ¬ AllocUnder s.scope (s.nextArr + 9) (s12.arrEnv 12) := by
    rw [hs12A12]
    have h1 := AllocUnder.of_child hsb12A0
    have h2 := not_allocUnder_succ_of_child hsb12A0
    rw [hs11Sc, hs11Nx] at h1 h2; exact ⟨h1, h2⟩
  -- Steps 13–16: `reg 6 := reg 5 / 2`, allocate `hData` (`arr 13`), `aux0` (`14`), `aux1` (`15`)
  let s13 := s12.setReg 6 H.edgeFinset.card
  have hE13 : Eval .crew w (.setReg 6 (.div (.reg 5) (.const 2))) s12 s13 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_div (WExpr.fits_reg (by rw [hs12E5]; omega))
        (WExpr.fits_const (c := 2) (by omega)) (by simp))
      (by simp [hs12E5]) (by funext r; rfl)
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 13) (var := 15)
      (lenExpr := .reg 5) (initExpr := .const 0) (s := s13)
      (WExpr.fits_reg (by simp [s13, hs12E5]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * H.edgeFinset.card := by
          simpa [s13, hs12E5] using hj
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with ⟨mem14, hE14, _, hO14⟩
  set s14 : PRAMState :=
    { s13 with
      mem := mem14
      arrEnv := Function.update s13.arrEnv 13 (s13.nextArr :: s13.scope)
      nextArr := s13.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 14) (var := 15)
      (lenExpr := .const 0) (initExpr := .const 0) (s := s14) (WExpr.fits_const (c := 0) (by omega))
      (fun _ hj ↦ by simp at hj) with ⟨mem15, hE15, _, hO15⟩
  set s15 : PRAMState :=
    { s14 with
      mem := mem15
      arrEnv := Function.update s14.arrEnv 14 (s14.nextArr :: s14.scope)
      nextArr := s14.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 15) (var := 15)
      (lenExpr := .const 0) (initExpr := .const 0) (s := s15) (WExpr.fits_const (c := 0) (by omega))
      (fun _ hj ↦ by simp at hj) with ⟨mem16, hE16, _, hO16⟩
  set s16 : PRAMState :=
    { s15 with
      mem := mem16
      arrEnv := Function.update s15.arrEnv 15 (s15.nextArr :: s15.scope)
      nextArr := s15.nextArr + 1 }
  have hs16Pres12 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 9) aid →
      s16.mem aid j = s12.mem aid j := fun aid j hNA ↦ by
    have h15 : s16.mem aid j = s15.mem aid j :=
      hO16 aid j (Or.inl (AllocUnder.ne_of_not hNA (by
        change AllocUnder s.scope (s.nextArr + 9) ((s11.nextArr + 1 + 1 + 1) :: s11.scope)
        rw [hs11Sc, hs11Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))))
    have h14 : s15.mem aid j = s14.mem aid j :=
      hO15 aid j (Or.inl (AllocUnder.ne_of_not hNA (by
        change AllocUnder s.scope (s.nextArr + 9) ((s11.nextArr + 1 + 1) :: s11.scope)
        rw [hs11Sc, hs11Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))))
    have h13 : s14.mem aid j = s12.mem aid j :=
      hO14 aid j (Or.inl (AllocUnder.ne_of_not hNA (by
        change AllocUnder s.scope (s.nextArr + 9) ((s11.nextArr + 1) :: s11.scope)
        rw [hs11Sc, hs11Nx]; exact AllocUnder.self _ _)))
    exact h15.trans (h14.trans h13)
  have hs16Pres9 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 6) aid →
      s16.mem aid j = s9.mem aid j := fun aid j hNA ↦
    (hs16Pres12 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans
    ((hs12Pres11 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans
    ((hs11Pres10 aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
      fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans
    (hs10Pres9 aid j (by rw [hs9Sc, hs9Nx]; exact hNA))))
  have hs16A13 : s16.arrEnv 13 = (s.nextArr + 9) :: s.scope := by
    simp only [s16, s15, s14, Function.update_of_ne (by decide : (13 : ℕ) ≠ 15),
      Function.update_of_ne (by decide : (13 : ℕ) ≠ 14), Function.update_self]
    change (s11.nextArr + 1) :: s11.scope = _; rw [hs11Sc, hs11Nx]
  have hs16A14 : s16.arrEnv 14 = (s.nextArr + 10) :: s.scope := by
    simp only [s16, s15, Function.update_of_ne (by decide : (14 : ℕ) ≠ 15), Function.update_self]
    change (s11.nextArr + 1 + 1) :: s11.scope = _; rw [hs11Sc, hs11Nx]
  have hs16A15 : s16.arrEnv 15 = (s.nextArr + 11) :: s.scope := by
    simp only [s16, Function.update_self]
    change (s11.nextArr + 1 + 1 + 1) :: s11.scope = _; rw [hs11Sc, hs11Nx]
  have hs16A12 : s16.arrEnv 12 = s12.arrEnv 12 := by
    simp [s16, s15, s14, s13]
  have hs16A810 : ∀ r ∈ [8, 9, 10], s16.arrEnv r = s9.arrEnv r := fun r hr ↦ by
    have h12 : r ≠ 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    have h13 : r ≠ 13 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    have h14 : r ≠ 14 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    have h15 : r ≠ 15 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    simp [s16, s15, s14, s13, s12, s11, List.range_one, h12, h13, h14, h15, hs10A810 r hr]
  have hs16A05 : ∀ r ∈ [0, 1, 2, 3, 4, 5], s16.arrEnv r = s.arrEnv r := fun r hr ↦ by
    have h12 : r ≠ 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    have h13 : r ≠ 13 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    have h14 : r ≠ 14 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    have h15 : r ≠ 15 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    simp [s16, s15, s14, s13, s12, s11, List.range_one, h12, h13, h14, h15, hs10A05 r hr]
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w misExtendActSetup2Prog s9 s16 _ _ R T :=
    ⟨_, _, Eval.seq hE10 (Eval.seq hE11 (Eval.seq hCall12
      (Eval.seq hE13 (Eval.seq hE14 (Eval.seq hE15 hE16)))))⟩
  refine ⟨s16, _, _, Rall, Tall, hAll, hs11Sc, by change s11.nextArr + 1 + 1 + 1 + 1 = _; omega,
    by simp [s16, s15, s14, s13, hs12E4],
    by simp [s16, s15, s14, s13], hs16A05,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hSc16 : s16.scope = s.scope := hs11Sc
      have hNx16 : s16.nextArr = s.nextArr + 12 := by change s11.nextArr + 1 + 1 + 1 + 1 = _; omega
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs16A810 8 (by decide), hSc16, hNx16]
        exact ⟨(hs9A810 8 (by decide)).1, fun hA ↦ (hs9A810 8 (by decide)).2
          (by rw [hs9Sc, hs9Nx]; exact AllocUnder.mono (by omega) hA)⟩
      · rw [hs16A810 9 (by decide), hSc16, hNx16]
        exact ⟨(hs9A810 9 (by decide)).1, fun hA ↦ (hs9A810 9 (by decide)).2
          (by rw [hs9Sc, hs9Nx]; exact AllocUnder.mono (by omega) hA)⟩
      · rw [hs16A810 10 (by decide), hSc16, hNx16]
        exact ⟨(hs9A810 10 (by decide)).1, fun hA ↦ (hs9A810 10 (by decide)).2
          (by rw [hs9Sc, hs9Nx]; exact AllocUnder.mono (by omega) hA)⟩
      · rw [hs16A12, hSc16, hNx16]
        exact ⟨AllocUnder.mono (by omega) hs12A12Alloc.1,
          fun hA ↦ hs12A12Alloc.2 (AllocUnder.mono (by omega) hA)⟩
      · rw [hs16A13, hSc16, hNx16]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs16A14, hSc16, hNx16]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs16A15, hSc16, hNx16]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩,
    fun r hr ↦ by
      rw [hs16A13]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs16A05 1 (by decide)]
        exact AllocUnder.ne_of_not (hFresh 1 (by decide))
          (AllocUnder.mono (by omega) (AllocUnder.self _ _))
      · rw [hs16A05 2 (by decide)]
        exact AllocUnder.ne_of_not (hFresh 2 (by decide))
          (AllocUnder.mono (by omega) (AllocUnder.self _ _))
      · rw [hs16A05 3 (by decide)]
        exact AllocUnder.ne_of_not (hFresh 3 (by decide))
          (AllocUnder.mono (by omega) (AllocUnder.self _ _))
      · rw [hs16A810 8 (by decide)]
        exact AllocUnder.ne_of_not (hs9A810 8 (by decide)).2
          (by rw [hs9Sc, hs9Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))
      · rw [hs16A810 9 (by decide)]
        exact AllocUnder.ne_of_not (hs9A810 9 (by decide)).2
          (by rw [hs9Sc, hs9Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))
      · rw [hs16A810 10 (by decide)]
        exact AllocUnder.ne_of_not (hs9A810 10 (by decide)).2
          (by rw [hs9Sc, hs9Nx]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))
      · rw [hs16A12]
        exact AllocUnder.ne_of_not hs12A12Alloc.2 (AllocUnder.self _ _),
    fun aid j hNA ↦
      (hs16Pres9 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans (hs9Pres0 aid j hNA),
    fun q ↦ by
      rw [hs16A810 8 (by decide),
        hs16Pres9 _ q.1 (by rw [← hs9Sc, ← hs9Nx]; exact (hs9A810 8 (by decide)).2)]
      exact hs9Orig q,
    fun v hvW ↦ by
      rw [hs16A810 9 (by decide),
        hs16Pres9 _ v.1 (by rw [← hs9Sc, ← hs9Nx]; exact (hs9A810 9 (by decide)).2)]
      exact hs9Stat v hvW,
    fun q ↦ by
      rw [hs16A810 10 (by decide),
        hs16Pres9 _ _ (by rw [← hs9Sc, ← hs9Nx]; exact (hs9A810 10 (by decide)).2)]
      exact hs9Pos q,
    fun i hi' ↦ by
      rw [hs16A12, hs16Pres12 _ i hs12A12Alloc.2, hs12A12]
      change sb12.mem (sb12.arrEnv 0) i = _
      rw [hsb12Mem i (by rw [hsc12_0]; exact hi')]
      exact hSumPref i hi',
    ?_, ?_⟩
  · have hSumW : ∑ q ∈ Finset.range n', Wb q ≤ 400 * ∑ v ∈ W_act, (1 + G.degree v) := by
      have h1 : ∑ q ∈ Finset.range n', Wb q = 400 * ∑ q : Fin n', (1 + G.degree (emb q)) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Wb, q.isLt, ↓reduceDIte, Fin.eta]; omega
      rw [h1]
      exact Nat.mul_le_mul_left 400 hBnds.2.2.2
    have hn'LeS : n' ≤ ∑ v ∈ W_act, (1 + G.degree v) := by
      calc n' ≤ W_act.card := hBnds.2.1
        _ = ∑ _v ∈ W_act, (1 : ℕ) := by simp
        _ ≤ ∑ v ∈ W_act, (1 + G.degree v) := Finset.sum_le_sum fun _ _ ↦ by omega
    have h2mLeS : 2 * H.edgeFinset.card ≤ ∑ v ∈ W_act, (1 + G.degree v) := by
      have h2 := two_mul_inducedEdgeCount G W_act
      have h1 : 2 * inducedEdgeCount G W_act ≤ ∑ v ∈ W_act, G.degree v := by
        rw [h2]; refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [inducedDeg_eq_card_filter, ← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun u hu ↦
          (SimpleGraph.mem_neighborFinset G v u).mpr (Finset.mem_filter.mp hu).2
      have h3 : ∑ v ∈ W_act, G.degree v ≤ ∑ v ∈ W_act, (1 + G.degree v) :=
        Finset.sum_le_sum fun _ _ ↦ by omega
      have hH : H.edgeFinset.card ≤ inducedEdgeCount G W_act := hBnds.2.2.1; omega
    rw [hsc12_0] at hW12
    have hL9 : (WExpr.reg 4).eval w s9.mem s9.arrEnv s9.env = n' := hs9E4
    have hL10 : (WExpr.reg 4).eval w s10.mem s10.arrEnv s10.env = n' := hs9E4
    have hL13 : (WExpr.reg 5).eval w s13.mem s13.arrEnv s13.env = 2 * H.edgeFinset.card := by
      simp [s13, hs12E5]
    rw [hL10] at hWp
    rw [hL9, hL13]
    simp only [WExpr.eval_const, WExpr.cost_const, WExpr.cost_reg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at hWp ⊢
    have hMn : max 1 n' ≤ n' + 1 := max_le (by omega) (by omega)
    have hMm : max 1 (2 * H.edgeFinset.card) ≤ 2 * H.edgeFinset.card + 1 :=
      max_le (by omega) (by omega)
    omega
  · rw [hsc12_0] at hD12
    have hC : Nat.clog 2 n' ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    have hSup : (Finset.range ((WExpr.reg 4).eval w s10.mem s10.arrEnv s10.env)).sup Db ≤
        180 * (Nat.clog 2 (n + 2) + 1) + 40 := Finset.sup_le fun _ _ ↦ le_refl _
    simp only [WExpr.cost_const, WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil] at hDp ⊢
    omega

end Papers.arxiv_2608_08296
