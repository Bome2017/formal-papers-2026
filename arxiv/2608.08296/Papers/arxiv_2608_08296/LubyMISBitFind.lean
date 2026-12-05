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

public import Papers.arxiv_2608_08296.LubyMISQsq
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Strict-CREW Bit-Fixing Parity Search & Half Filtering for Deterministic MIS

This module implements the two core building blocks of a deterministic MIS halving round:

1. `lubyMISFindParityProg`: iterates `r = 0..B-1`, greedily choosing each bit `a_r ∈ {0, 1}` to
   minimize `misQsq H T U (r+1) p + 2 * misEhat H T U (r+1) p`, guaranteeing final parity `p`
   satisfies `misQsq H T U B p + 2 * misEhat H T U B p ≤ misA H T U + 2 * misE H T U`.
2. `lubyMISFilterHalfProg`: filters `(inU, estW, estV, essV, essU)` onto `U_b = {v ∈ U | p v = b}`,
   preserving both `MISSortedST` and `MISDirectedSS`.

## Main definitions

- `lubyMISFindParityProg`: strict-CREW deterministic bit-fixing parity finder.
- `lubyMISFilterHalfProg`: strict-CREW half-subset edge-array filter.

## Main results

- `eval_lubyMISFindParityProg`: exact strict-CREW specification of `lubyMISFindParityProg`.
- `eval_lubyMISFilterHalfProg`: exact strict-CREW specification of `lubyMISFilterHalfProg`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Stage 1: Single Bit-Fixing Step (`lubyMISBitStepProg`) -/

/-- One bit-fixing step `r → r + 1` inside `lubyMISFindParityProg`.
State registers: `env 0 = n_r`, `env 1 = lenST`, `env 2 = lenSS`, `env 3 = B`, `env 4 = 2^r`,
`env 5 = r`; arrays: `arr 0 = estW`, `arr 1 = estV`, `arr 2 = essV`, `arr 3 = essU`,
`arr 4 = outDegT`, `arr 5 = pArr`. -/
private def lubyMISBitStepProg : PRAMProg :=
  .seq (.setReg 6 (.mul (.const 2) (.reg 4))) <|
  .seq (.allocFill 6 15 (.reg 0)
    (.mod (.add (.load 5 (.reg 15)) (.mod (.div (.reg 15) (.reg 4)) (.const 2))) (.const 2))) <|
  .seq (.call [.reg 0, .reg 1, .reg 6] [0, 1, 5] [7] [] lubyMISQsqProg) <|
  .seq (.call [.reg 2, .reg 6] [2, 3, 4, 5] [8] [] lubyMISEhatProg) <|
  .seq (.call [.reg 0, .reg 1, .reg 6] [0, 1, 6] [9] [] lubyMISQsqProg) <|
  .seq (.call [.reg 2, .reg 6] [2, 3, 4, 6] [10] [] lubyMISEhatProg) <|
  .seq (.ifNz
    (.lt (.add (.reg 9) (.mul (.const 2) (.reg 10)))
      (.add (.reg 7) (.mul (.const 2) (.reg 8))))
    (.copyArrReg 5 6) .skip) <|
  .setReg 4 (.reg 6)

/-- Complete strict-CREW bit-fixing parity finder (`r = 0..B-1`).
Inputs: `env 0 = n_r`, `env 1 = lenST`, `env 2 = lenSS`, `env 3 = B`,
`arr 0 = estW`, `arr 1 = estV`, `arr 2 = essV`, `arr 3 = essU`, `arr 4 = outDegT`.
Output: `arr 0 = pArr` (freshly allocated `{0, 1}` parity array on `0..n_r-1`). -/
def lubyMISFindParityProg : PRAMProg :=
  .seq (.allocFill 5 15 (.reg 0) (.const 0)) <|
  .seq (.setReg 4 (.const 1)) <|
  .seq (.forLoop 5 (.reg 3) lubyMISBitStepProg) <|
  .copyArrReg 0 5

private theorem eval_lubyMISBitStepProg {w n_r lenST lenSS B r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T U : Finset (Fin n_r)} {p : Fin n_r → ℕ} {s st : PRAMState}
    (hw : 4 ≤ w) (hrB : r < B)
    (hBound : lenST * lenST + 4 * n_r * lenSS + (n_r + 1) * (n_r + 1) + 2 ^ B +
      16 * (n_r + lenST + lenSS + 2) < 2 ^ w)
    (hSc : st.scope = s.scope) (hNx : s.nextArr ≤ st.nextArr)
    (hE0 : st.env 0 = n_r) (hE1 : st.env 1 = lenST) (hE2 : st.env 2 = lenSS)
    (hE3 : st.env 3 = B) (hE4 : st.env 4 = 2 ^ r)
    (hArr : ∀ q ∈ [0, 1, 2, 3, 4], st.arrEnv q = s.arrEnv q)
    (hFresh : ∀ q ∈ [0, 1, 2, 3, 4], ¬ AllocUnder s.scope s.nextArr (s.arrEnv q))
    (hA5Alloc : AllocUnder s.scope s.nextArr (st.arrEnv 5))
    (hA5NA : ¬ AllocUnder st.scope st.nextArr (st.arrEnv 5))
    (hPres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j = s.mem aid j)
    (hST : MISSortedST H T U lenST s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hSS : MISDirectedSS H U lenSS s.mem (s.arrEnv 2) (s.arrEnv 3))
    (hOutDeg : ∀ v : Fin n_r, s.mem (s.arrEnv 4) v.1 = misOutDegT H T v)
    (hpVal : ∀ v : Fin n_r, st.mem (st.arrEnv 5) v.1 = p v)
    (hp01 : ∀ v : Fin n_r, p v ≤ 1)
    (hScoreLe : misQsq H T U r p + 2 * misEhat H T U r p ≤ misA H T U + 2 * misE H T U) :
    ∃ st' W D R T_set, ∃ p' : Fin n_r → ℕ,
      Eval .crew w lubyMISBitStepProg st st' W D R T_set ∧
      st'.scope = s.scope ∧ st.nextArr < st'.nextArr ∧
      st'.env 0 = n_r ∧ st'.env 1 = lenST ∧ st'.env 2 = lenSS ∧
      st'.env 3 = B ∧ st'.env 4 = 2 ^ (r + 1) ∧
      (∀ q ∈ [0, 1, 2, 3, 4], st'.arrEnv q = s.arrEnv q) ∧
      AllocUnder s.scope s.nextArr (st'.arrEnv 5) ∧
      ¬ AllocUnder st'.scope st'.nextArr (st'.arrEnv 5) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, st'.mem (st'.arrEnv 5) v.1 = p' v) ∧
      (∀ v : Fin n_r, p' v ≤ 1) ∧
      misQsq H T U (r + 1) p' + 2 * misEhat H T U (r + 1) p' ≤ misA H T U + 2 * misE H T U ∧
      W ≤ 4700 * (n_r + lenST + lenSS + 1) ∧
      D ≤ 1900 * (Nat.clog 2 (lenST + lenSS + 2) + 1) + 600 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have h2Bpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h4n : 4 * n_r * lenSS = 2 * (2 * n_r * lenSS) := by ring
  have hPowPos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hPow1Le : 2 ^ (r + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hrB
  have hPowLe : 2 ^ r ≤ 2 ^ B := le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ r)) hPow1Le
  have hMst : ∀ q ∈ [0, 1, 2, 3, 4], ∀ j, st.mem (st.arrEnv q) j = s.mem (s.arrEnv q) j :=
    fun q hq j ↦ by rw [hArr q hq]; exact hPres _ j (hFresh q hq)
  -- Step 1: `reg 6 := 2 * reg 4 = 2 ^ (r + 1)`
  let st1 := st.setReg 6 (2 ^ (r + 1))
  have hE1s : Eval .crew w (.setReg 6 (.mul (.const 2) (.reg 4))) st st1 3 3 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
        (WExpr.fits_reg (by rw [hE4]; omega))
        (by simp only [WExpr.eval_const, WExpr.eval_reg, hE4, ← pow_succ']; omega))
      (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul, hE4,
          pow_succ']) (by funext q; rfl)
  -- Step 2: `allocFill 6` (`p1[v] = misUpdateParity p r 1 v`)
  let p0 : Fin n_r → ℕ := misUpdateParity p r 0
  let p1 : Fin n_r → ℕ := misUpdateParity p r 1
  have hp0Eq : ∀ v : Fin n_r, p0 v = p v := fun v ↦ misUpdateParity_zero r (hp01 v)
  have hp0_01 : ∀ v : Fin n_r, p0 v ≤ 1 := fun v ↦ misUpdateParity_le_one p r 0 v
  have hp1_01 : ∀ v : Fin n_r, p1 v ≤ 1 := fun v ↦ misUpdateParity_le_one p r 1 v
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 6) (var := 15) (countExpr := .reg 0)
      (valExpr := .mod (.add (.load 5 (.reg 15)) (.mod (.div (.reg 15) (.reg 4)) (.const 2)))
        (.const 2))
      (s := st1) (WExpr.fits_reg (by simp [st1, hE0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [st1, hE0] using hv
        have hF5 :
            (WExpr.load 5 (.reg 15)).Fits w st1.mem st1.arrEnv (Function.update st1.env 15 v) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self]
                change st.mem (st.arrEnv 5) v < 2 ^ w
                rw [hpVal ⟨v, hvn⟩]; have := hp01 ⟨v, hvn⟩; omega)
        have hFMod : (WExpr.mod (.div (.reg 15) (.reg 4)) (.const 2)).Fits w st1.mem st1.arrEnv
            (Function.update st1.env 15 v) :=
          WExpr.fits_mod
            (WExpr.fits_div (WExpr.fits_reg (by simp; omega))
              (WExpr.fits_reg (by simp [st1, hE4]; omega))
              (by simp [st1, hE4]))
            (WExpr.fits_const (c := 2) (by omega)) (by simp)
        have hFAdd : (WExpr.add (.load 5 (.reg 15))
            (.mod (.div (.reg 15) (.reg 4)) (.const 2))).Fits w st1.mem st1.arrEnv
            (Function.update st1.env 15 v) :=
          WExpr.fits_add hF5 hFMod (by
            simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WordBinOp.eval_mod, WordBinOp.eval_div, Function.update_self,
                Function.update_of_ne (by decide : (4 : ℕ) ≠ 15)]
            change st.mem (st.arrEnv 5) v + (v / st1.env 4) % 2 < 2 ^ w
            rw [hpVal ⟨v, hvn⟩]; have := hp01 ⟨v, hvn⟩; omega)
        exact ⟨by omega, WExpr.fits_mod hFAdd (WExpr.fits_const (c := 2) (by omega))
          (by simp)⟩) with
    ⟨st2, hE2s, hst2Sc, hst2Nx, hst2A6, hst2AOth, hst2E, hst2W, hst2O, _, _⟩
  have hst2Pres : ∀ aid j, ¬ AllocUnder st.scope st.nextArr aid → st2.mem aid j = st.mem aid j :=
    fun aid j hNA ↦ hst2O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hst2P0 : ∀ v : Fin n_r, st2.mem (st2.arrEnv 5) v.1 = p0 v := fun v ↦ by
    rw [hst2AOth 5 (by omega)]
    change st2.mem (st.arrEnv 5) v.1 = p0 v
    rw [hst2Pres _ v.1 hA5NA, hpVal v, hp0Eq v]
  have hst2P1 : ∀ v : Fin n_r, st2.mem (st2.arrEnv 6) v.1 = p1 v := fun v ↦ by
    rw [hst2A6, hst2W v.1 (by simp [st1, hE0])]
    simp only [WExpr.eval_binop, WExpr.eval_load, WExpr.eval_reg, WExpr.eval_const,
        WordBinOp.eval_mod, WordBinOp.eval_add, WordBinOp.eval_div, Function.update_self,
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 15), p1, misUpdateParity_one]
    change (st.mem (st.arrEnv 5) v.1 + (v.1 / st1.env 4) % 2) % 2 = _
    rw [hpVal v]; simp [st1, hE4]
  have hst2Arr05 : ∀ q ∈ [0, 1, 2, 3, 4], st2.arrEnv q = s.arrEnv q := fun q hq ↦ by
    have h6 : q ≠ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    rw [hst2AOth q h6]; exact hArr q hq
  have hst2M : ∀ q ∈ [0, 1, 2, 3, 4], ∀ j, st2.mem (st2.arrEnv q) j = s.mem (s.arrEnv q) j :=
    fun q hq j ↦ by
      rw [hst2Arr05 q hq, hst2Pres _ j (fun hA ↦ hFresh q hq (hSc ▸ AllocUnder.mono hNx hA))]
      exact hPres _ j (hFresh q hq)
  have hst2ST : MISSortedST H T U lenST st2.mem (st2.arrEnv 0) (st2.arrEnv 1) :=
    ⟨fun i hi ↦ by rw [hst2M 0 (by decide), hst2M 1 (by decide)]; exact hST.1 i hi,
     fun i₁ i₂ h1 h2 ↦ by
       rw [hst2M 0 (by decide), hst2M 0 (by decide), hst2M 1 (by decide), hst2M 1 (by decide)]
       exact hST.2.1 i₁ i₂ h1 h2,
     fun w hwT v hvU hori ↦ by
       rcases hST.2.2 w hwT v hvU hori with ⟨i, hi, hw, hv⟩
       exact ⟨i, hi, (hst2M 0 (by decide) i).trans hw, (hst2M 1 (by decide) i).trans hv⟩⟩
  have hst2SS : MISDirectedSS H U lenSS st2.mem (st2.arrEnv 2) (st2.arrEnv 3) :=
    ⟨fun i hi ↦ by rw [hst2M 2 (by decide), hst2M 3 (by decide)]; exact hSS.1 i hi,
     fun i₁ i₂ h1 h2 hV hU ↦ by
       rw [hst2M 2 (by decide), hst2M 2 (by decide)] at hV
       rw [hst2M 3 (by decide), hst2M 3 (by decide)] at hU
       exact hSS.2.1 i₁ i₂ h1 h2 hV hU,
     fun v hvU u huU hadj ↦ by
       rcases hSS.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
       exact ⟨i, hi, (hst2M 2 (by decide) i).trans hv, (hst2M 3 (by decide) i).trans hu⟩⟩
  have hst2NA : ∀ q ∈ [0, 1, 2, 3, 4, 5, 6], ¬ AllocUnder st2.scope st2.nextArr (st2.arrEnv q) :=
    fun q hq ↦ by
      rw [hst2Sc, hst2Nx]
      change ¬ AllocUnder st.scope (st.nextArr + 1) (st2.arrEnv q)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hst2Arr05 0 (by decide)]
        exact fun hA ↦ hFresh 0 (by decide) (hSc ▸ AllocUnder.mono (by omega) hA)
      · rw [hst2Arr05 1 (by decide)]
        exact fun hA ↦ hFresh 1 (by decide) (hSc ▸ AllocUnder.mono (by omega) hA)
      · rw [hst2Arr05 2 (by decide)]
        exact fun hA ↦ hFresh 2 (by decide) (hSc ▸ AllocUnder.mono (by omega) hA)
      · rw [hst2Arr05 3 (by decide)]
        exact fun hA ↦ hFresh 3 (by decide) (hSc ▸ AllocUnder.mono (by omega) hA)
      · rw [hst2Arr05 4 (by decide)]
        exact fun hA ↦ hFresh 4 (by decide) (hSc ▸ AllocUnder.mono (by omega) hA)
      · rw [hst2AOth 5 (by omega)]; exact fun hA ↦ hA5NA (AllocUnder.mono (by omega) hA)
      · rw [hst2A6]; change ¬ AllocUnder st.scope (st.nextArr + 1) (st.nextArr :: st.scope)
        exact not_allocUnder_cons_of_lt (by omega)
  have hst2E' : st2.env 0 = n_r ∧ st2.env 1 = lenST ∧ st2.env 2 = lenSS ∧
      st2.env 3 = B ∧ st2.env 6 = 2 ^ (r + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hst2E, st1, hE0, hE1, hE2, hE3]
  -- Step 3: `call lubyMISQsqProg` for `p0` → `reg 7 = Qsq0`
  let sc3 : PRAMState :=
    { mem := st2.mem
      env := fun q ↦
        ([WExpr.reg 0, .reg 1, .reg 6].map (WExpr.eval w st2.mem st2.arrEnv st2.env)).getD q 0
      arrEnv := fun q ↦ st2.arrEnv ([0, 1, 5].getD q 0)
      scope := st2.nextArr :: st2.scope
      nextArr := 0 }
  rcases eval_lubyMISQsqProg (T := T) (U := U) (p := p0) (r := r + 1) (s := sc3) hw (by omega)
      (by simp [sc3, hst2E'.1]) (by simp [sc3, hst2E'.2.1])
      (by simp [sc3, hst2E'.2.2.2.2])
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact fun hA ↦ hst2NA 0 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hst2NA 1 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hst2NA 5 (by decide) (AllocUnder.of_child hA))
      hst2ST hst2P0 hp0_01 with
    ⟨sb3, W3, D3, _, _, hEb3, _, _, hsb3E0, hsb3Pres, hW3, hD3⟩
  have hCall3 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0, .reg 1, .reg 6])
    (arrArgs := [0, 1, 5]) (retRegs := [7]) (retArrs := []) (body := lubyMISQsqProg) (s := st2)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact WExpr.fits_reg (by rw [hst2E'.1]; omega)
      · exact WExpr.fits_reg (by rw [hst2E'.2.1]; omega)
      · exact WExpr.fits_reg (by rw [hst2E'.2.2.2.2]; omega)) hEb3
  set st3 : PRAMState :=
    { st2 with
      mem := sb3.mem
      env := writeRegs st2.env [7] ((List.range 1).map sb3.env)
      arrEnv := writeRegs st2.arrEnv [] ((List.range 0).map sb3.arrEnv)
      nextArr := st2.nextArr + 1 }
  have hst3Pres2 :
      ∀ aid j, ¬ AllocUnder st2.scope st2.nextArr aid → st3.mem aid j = st2.mem aid j :=
    fun aid j hNA ↦ hsb3Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  -- Step 4: `call lubyMISEhatProg` for `p0` → `reg 8 = Ehat0`
  let sc4 : PRAMState :=
    { mem := st3.mem
      env := fun q ↦ ([WExpr.reg 2, .reg 6].map (WExpr.eval w st3.mem st3.arrEnv st3.env)).getD q 0
      arrEnv := fun q ↦ st3.arrEnv ([2, 3, 4, 5].getD q 0)
      scope := st3.nextArr :: st3.scope
      nextArr := 0 }
  have hst3M2 :
      ∀ q ∈ [0, 1, 2, 3, 4, 5, 6], ∀ j, st3.mem (st2.arrEnv q) j = st2.mem (st2.arrEnv q) j :=
    fun q hq j ↦ hst3Pres2 _ j (hst2NA q hq)
  rcases eval_lubyMISEhatProg (H := H) (lenSS := lenSS) (T := T) (U := U) (p := p0) (r := r + 1)
      (s := sc4) hw (by omega)
      (by simp [sc4, st3, List.range_one, hst2E'.2.2.1])
      (by simp [sc4, st3, List.range_one, hst2E'.2.2.2.2])
      (⟨fun i hi ↦ by
          change ∃ v u : Fin n_r, st3.mem (st2.arrEnv 2) i = v.1 ∧
            st3.mem (st2.arrEnv 3) i = u.1 ∧ v ∈ U ∧ u ∈ U ∧ H.Adj v u
          rw [hst3M2 2 (by decide), hst3M2 3 (by decide)]; exact hst2SS.1 i hi,
        fun i₁ i₂ h1 h2 hV hU ↦ by
          change st3.mem (st2.arrEnv 2) i₁ = st3.mem (st2.arrEnv 2) i₂ at hV
          change st3.mem (st2.arrEnv 3) i₁ = st3.mem (st2.arrEnv 3) i₂ at hU
          rw [hst3M2 2 (by decide), hst3M2 2 (by decide)] at hV
          rw [hst3M2 3 (by decide), hst3M2 3 (by decide)] at hU
          exact hst2SS.2.1 i₁ i₂ h1 h2 hV hU,
        fun v hvU u huU hadj ↦ by
          rcases hst2SS.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
          exact ⟨i, hi, (hst3M2 2 (by decide) i).trans hv, (hst3M2 3 (by decide) i).trans hu⟩⟩)
      (fun v ↦ by
        change st3.mem (st2.arrEnv 4) v.1 = _
        rw [hst3M2 4 (by decide), hst2M 4 (by decide)]; exact hOutDeg v)
      (fun v ↦ by change st3.mem (st2.arrEnv 5) v.1 = _; rw [hst3M2 5 (by decide)]; exact hst2P0 v)
      hp0_01 with
    ⟨sb4, W4, D4, _, _, hEb4, _, _, hsb4E0, hsb4Pres, hW4, hD4⟩
  have hCall4 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 2, .reg 6])
    (arrArgs := [2, 3, 4, 5]) (retRegs := [8]) (retArrs := []) (body := lubyMISEhatProg) (s := st3)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by simp [st3, List.range_one, hst2E'.2.2.1]; omega)
      · exact WExpr.fits_reg (by simp [st3, List.range_one, hst2E'.2.2.2.2]; omega)) hEb4
  set st4 : PRAMState :=
    { st3 with
      mem := sb4.mem
      env := writeRegs st3.env [8] ((List.range 1).map sb4.env)
      arrEnv := writeRegs st3.arrEnv [] ((List.range 0).map sb4.arrEnv)
      nextArr := st3.nextArr + 1 }
  have hst4Pres2 :
      ∀ aid j, ¬ AllocUnder st2.scope st2.nextArr aid → st4.mem aid j = st2.mem aid j :=
    fun aid j hNA ↦
      (hsb4Pres aid j fun hA ↦
        hNA (AllocUnder.mono (by change st2.nextArr ≤ st2.nextArr + 1; omega)
          (AllocUnder.of_child hA))).trans (hst3Pres2 aid j hNA)
  have hst4M2 :
      ∀ q ∈ [0, 1, 2, 3, 4, 5, 6], ∀ j, st4.mem (st2.arrEnv q) j = st2.mem (st2.arrEnv q) j :=
    fun q hq j ↦ hst4Pres2 _ j (hst2NA q hq)
  -- Step 5: `call lubyMISQsqProg` for `p1` → `reg 9 = Qsq1`
  let sc5 : PRAMState :=
    { mem := st4.mem
      env := fun q ↦
        ([WExpr.reg 0, .reg 1, .reg 6].map (WExpr.eval w st4.mem st4.arrEnv st4.env)).getD q 0
      arrEnv := fun q ↦ st4.arrEnv ([0, 1, 6].getD q 0)
      scope := st4.nextArr :: st4.scope
      nextArr := 0 }
  rcases eval_lubyMISQsqProg (H := H) (lenST := lenST) (T := T) (U := U) (p := p1) (r := r + 1)
      (s := sc5) hw (by omega)
      (by simp [sc5, st4, st3, List.range_one, hst2E'.1])
      (by simp [sc5, st4, st3, List.range_one, hst2E'.2.1])
      (by simp [sc5, st4, st3, List.range_one, hst2E'.2.2.2.2])
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact fun hA ↦ hst2NA 0 (by decide)
            (AllocUnder.mono (by change st2.nextArr ≤ st2.nextArr + 1 + 1; omega)
              (AllocUnder.of_child hA))
        · exact fun hA ↦ hst2NA 1 (by decide)
            (AllocUnder.mono (by change st2.nextArr ≤ st2.nextArr + 1 + 1; omega)
              (AllocUnder.of_child hA))
        · exact fun hA ↦ hst2NA 6 (by decide)
            (AllocUnder.mono (by change st2.nextArr ≤ st2.nextArr + 1 + 1; omega)
              (AllocUnder.of_child hA)))
      (⟨fun i hi ↦ by
          change ∃ w' v' : Fin n_r, st4.mem (st2.arrEnv 0) i = w'.1 ∧
            st4.mem (st2.arrEnv 1) i = v'.1 ∧ w' ∈ T ∧ v' ∈ U ∧ misEdgeLt H v' w'
          rw [hst4M2 0 (by decide), hst4M2 1 (by decide)]; exact hst2ST.1 i hi,
        fun i₁ i₂ h1 h2 ↦ by
          change st4.mem (st2.arrEnv 0) i₁ * n_r + st4.mem (st2.arrEnv 1) i₁ <
            st4.mem (st2.arrEnv 0) i₂ * n_r + st4.mem (st2.arrEnv 1) i₂
          rw [hst4M2 0 (by decide), hst4M2 0 (by decide),
            hst4M2 1 (by decide), hst4M2 1 (by decide)]
          exact hst2ST.2.1 i₁ i₂ h1 h2,
        fun w' hwT v' hvU hori ↦ by
          rcases hst2ST.2.2 w' hwT v' hvU hori with ⟨i, hi, hw, hv⟩
          exact ⟨i, hi, (hst4M2 0 (by decide) i).trans hw, (hst4M2 1 (by decide) i).trans hv⟩⟩)
      (fun v ↦ by change st4.mem (st2.arrEnv 6) v.1 = _; rw [hst4M2 6 (by decide)]; exact hst2P1 v)
      hp1_01 with
    ⟨sb5, W5, D5, _, _, hEb5, _, _, hsb5E0, hsb5Pres, hW5, hD5⟩
  have hCall5 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0, .reg 1, .reg 6])
    (arrArgs := [0, 1, 6]) (retRegs := [9]) (retArrs := []) (body := lubyMISQsqProg) (s := st4)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact WExpr.fits_reg (by simp [st4, st3, List.range_one, hst2E'.1]; omega)
      · exact WExpr.fits_reg (by simp [st4, st3, List.range_one, hst2E'.2.1]; omega)
      · exact WExpr.fits_reg (by simp [st4, st3, List.range_one, hst2E'.2.2.2.2]; omega))
    hEb5
  set st5 : PRAMState :=
    { st4 with
      mem := sb5.mem
      env := writeRegs st4.env [9] ((List.range 1).map sb5.env)
      arrEnv := writeRegs st4.arrEnv [] ((List.range 0).map sb5.arrEnv)
      nextArr := st4.nextArr + 1 }
  have hst5Pres2 :
      ∀ aid j, ¬ AllocUnder st2.scope st2.nextArr aid → st5.mem aid j = st2.mem aid j :=
    fun aid j hNA ↦
      (hsb5Pres aid j fun hA ↦
        hNA (AllocUnder.mono (by change st2.nextArr ≤ st2.nextArr + 1 + 1; omega)
          (AllocUnder.of_child hA))).trans (hst4Pres2 aid j hNA)
  have hst5M2 :
      ∀ q ∈ [0, 1, 2, 3, 4, 5, 6], ∀ j, st5.mem (st2.arrEnv q) j = st2.mem (st2.arrEnv q) j :=
    fun q hq j ↦ hst5Pres2 _ j (hst2NA q hq)
  -- Step 6: `call lubyMISEhatProg` for `p1` → `reg 10 = Ehat1`
  let sc6 : PRAMState :=
    { mem := st5.mem
      env := fun q ↦ ([WExpr.reg 2, .reg 6].map (WExpr.eval w st5.mem st5.arrEnv st5.env)).getD q 0
      arrEnv := fun q ↦ st5.arrEnv ([2, 3, 4, 6].getD q 0)
      scope := st5.nextArr :: st5.scope
      nextArr := 0 }
  rcases eval_lubyMISEhatProg (H := H) (lenSS := lenSS) (T := T) (U := U) (p := p1) (r := r + 1)
      (s := sc6) hw (by omega)
      (by simp [sc6, st5, st4, st3, List.range_one, hst2E'.2.2.1])
      (by simp [sc6, st5, st4, st3, List.range_one, hst2E'.2.2.2.2])
      (⟨fun i hi ↦ by
          change ∃ v u : Fin n_r, st5.mem (st2.arrEnv 2) i = v.1 ∧
            st5.mem (st2.arrEnv 3) i = u.1 ∧ v ∈ U ∧ u ∈ U ∧ H.Adj v u
          rw [hst5M2 2 (by decide), hst5M2 3 (by decide)]; exact hst2SS.1 i hi,
        fun i₁ i₂ h1 h2 hV hU ↦ by
          change st5.mem (st2.arrEnv 2) i₁ = st5.mem (st2.arrEnv 2) i₂ at hV
          change st5.mem (st2.arrEnv 3) i₁ = st5.mem (st2.arrEnv 3) i₂ at hU
          rw [hst5M2 2 (by decide), hst5M2 2 (by decide)] at hV
          rw [hst5M2 3 (by decide), hst5M2 3 (by decide)] at hU
          exact hst2SS.2.1 i₁ i₂ h1 h2 hV hU,
        fun v hvU u huU hadj ↦ by
          rcases hst2SS.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
          exact ⟨i, hi, (hst5M2 2 (by decide) i).trans hv, (hst5M2 3 (by decide) i).trans hu⟩⟩)
      (fun v ↦ by
        change st5.mem (st2.arrEnv 4) v.1 = _
        rw [hst5M2 4 (by decide), hst2M 4 (by decide)]; exact hOutDeg v)
      (fun v ↦ by change st5.mem (st2.arrEnv 6) v.1 = _; rw [hst5M2 6 (by decide)]; exact hst2P1 v)
      hp1_01 with
    ⟨sb6, W6, D6, _, _, hEb6, _, _, hsb6E0, hsb6Pres, hW6, hD6⟩
  have hCall6 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 2, .reg 6])
    (arrArgs := [2, 3, 4, 6]) (retRegs := [10]) (retArrs := []) (body := lubyMISEhatProg) (s := st5)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by
          simp [st5, st4, st3, List.range_one, hst2E'.2.2.1]; omega)
      · exact WExpr.fits_reg (by
          simp [st5, st4, st3, List.range_one, hst2E'.2.2.2.2]; omega))
    hEb6
  set st6 : PRAMState :=
    { st5 with
      mem := sb6.mem
      env := writeRegs st5.env [10] ((List.range 1).map sb6.env)
      arrEnv := writeRegs st5.arrEnv [] ((List.range 0).map sb6.arrEnv)
      nextArr := st5.nextArr + 1 }
  have hst6Pres2 :
      ∀ aid j, ¬ AllocUnder st2.scope st2.nextArr aid → st6.mem aid j = st2.mem aid j :=
    fun aid j hNA ↦
      (hsb6Pres aid j fun hA ↦
        hNA (AllocUnder.mono (by change st2.nextArr ≤ st2.nextArr + 1 + 1 + 1; omega)
          (AllocUnder.of_child hA))).trans (hst5Pres2 aid j hNA)
  have hst6Pres : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st6.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hst6Pres2 aid j fun hA ↦ hNA (by
        rw [hst2Sc, hst2Nx] at hA; change AllocUnder st.scope (st.nextArr + 1) aid at hA
        rw [hSc] at hA; exact AllocUnder.mono (by omega) hA)).trans
      ((hst2Pres aid j fun hA ↦ hNA (hSc ▸ AllocUnder.mono hNx hA)).trans (hPres aid j hNA))
  have hst6E : st6.env 7 = misQsq H T U (r + 1) p0 ∧ st6.env 8 = misEhat H T U (r + 1) p0 ∧
      st6.env 9 = misQsq H T U (r + 1) p1 ∧ st6.env 10 = misEhat H T U (r + 1) p1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [st6, st5, st4, st3, List.range_one, hsb3E0]
    · simp [st6, st5, st4, List.range_one, hsb4E0]
    · simp [st6, st5, List.range_one, hsb5E0]
    · simp [st6, List.range_one, hsb6E0]
  -- Bounds on `Qsq` and `Ehat` for fitting the comparison expression
  have hQsqLe : ∀ q : Fin n_r → ℕ, (∀ v, q v ≤ 1) → misQsq H T U (r + 1) q ≤ lenST * lenST := by
    intro q _
    have hA : misA H T U = lenST := hST.len_eq_misA.symm
    have hPt : ∀ w' ∈ T, ∑ blk ∈ Finset.range (n_r + 1),
        (((U.filter fun v ↦ misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk ∧ q v = 0).card : ℤ) -
         ((U.filter fun v ↦
           misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk ∧ q v = 1).card : ℤ)).natAbs ^ 2 ≤
        misInDeg H U w' * misInDeg H U w' := fun w' _ ↦ by
      have hTerm : ∀ blk ∈ Finset.range (n_r + 1),
          (((U.filter fun v ↦ misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk ∧ q v = 0).card : ℤ) -
           ((U.filter fun v ↦
             misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk ∧ q v = 1).card : ℤ)).natAbs ^ 2 ≤
          (U.filter fun v ↦ misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk).card * misInDeg H U w' :=
        fun blk _ ↦ by
          set c0 := (U.filter fun v ↦ misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk ∧ q v = 0).card
          set c1 := (U.filter fun v ↦ misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk ∧ q v = 1).card
          set cb := (U.filter fun v ↦ misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk).card
          have hc0 : c0 ≤ cb := Finset.card_le_card fun v hv ↦ by
            rcases Finset.mem_filter.mp hv with ⟨h1, h2, h3, _⟩
            exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
          have hc1 : c1 ≤ cb := Finset.card_le_card fun v hv ↦ by
            rcases Finset.mem_filter.mp hv with ⟨h1, h2, h3, _⟩
            exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
          have hcb : cb ≤ misInDeg H U w' := Finset.card_le_card fun v hv ↦ by
            rcases Finset.mem_filter.mp hv with ⟨h1, h2, _⟩; exact Finset.mem_filter.mpr ⟨h1, h2⟩
          rw [sq]
          exact Nat.mul_le_mul (by omega) (by omega)
      calc ∑ blk ∈ Finset.range (n_r + 1), _
          ≤ ∑ blk ∈ Finset.range (n_r + 1),
              (U.filter fun v ↦
                misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk).card * misInDeg H U w' :=
            Finset.sum_le_sum hTerm
        _ = (∑ blk ∈ Finset.range (n_r + 1),
              (U.filter fun v ↦
                misEdgeLt H v w' ∧ v.1 / 2 ^ (r + 1) = blk).card) * misInDeg H U w' :=
            (Finset.sum_mul _ _ _).symm
        _ = misInDeg H U w' * misInDeg H U w' := by
            congr 1
            rw [← Finset.card_biUnion (fun a _ b _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
              hne (h1.2.symm.trans h2.2))]
            congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, hvU, hori, _⟩; exact ⟨hvU, hori⟩
            · rintro ⟨hvU, hori⟩
              exact ⟨v.1 / 2 ^ (r + 1),
                lt_of_le_of_lt (Nat.div_le_self _ _) (by have := v.isLt; omega), hvU, hori, rfl⟩
    calc misQsq H T U (r + 1) q
        ≤ ∑ w' ∈ T, misInDeg H U w' * misInDeg H U w' := Finset.sum_le_sum hPt
      _ ≤ ∑ w' ∈ T, misInDeg H U w' * lenST := Finset.sum_le_sum fun w' hw' ↦
          Nat.mul_le_mul_left _ (hA ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw')
      _ = misA H T U * lenST := by rw [← Finset.sum_mul]; rfl
      _ = lenST * lenST := by rw [hA]
  have hEhatLe : ∀ q : Fin n_r → ℕ, misEhat H T U (r + 1) q ≤ 2 * n_r * lenSS := fun q ↦ by
    have hOutLe : ∀ v : Fin n_r, misOutDegT H T v ≤ n_r := fun v ↦
      le_trans (Finset.card_le_univ _) (by simp)
    have hEq := hSS.sum_eq (fun v u ↦ misOutDegT H T v *
      (if v.1 / 2 ^ (r + 1) ≠ u.1 / 2 ^ (r + 1) then 1 else if q v = q u then 2 else 0))
    change ∑ v ∈ U, ∑ u ∈ U.filter (H.Adj v), _ ≤ _
    rw [← hEq]
    calc ∑ i ∈ Finset.range lenSS, _
        ≤ ∑ _i ∈ Finset.range lenSS, (2 * n_r) := Finset.sum_le_sum fun i _ ↦ by
            by_cases h : s.mem (s.arrEnv 2) i < n_r ∧ s.mem (s.arrEnv 3) i < n_r
            · simp only [h.1, h.2, and_self, ↓reduceDIte]
              have h1 := hOutLe ⟨s.mem (s.arrEnv 2) i, h.1⟩
              have h2 : (if (⟨s.mem (s.arrEnv 2) i, h.1⟩ : Fin n_r).1 / 2 ^ (r + 1) ≠
                  (⟨s.mem (s.arrEnv 3) i, h.2⟩ : Fin n_r).1 / 2 ^ (r + 1) then 1
                  else if q ⟨s.mem (s.arrEnv 2) i, h.1⟩ = q ⟨s.mem (s.arrEnv 3) i, h.2⟩ then 2
                  else 0) ≤ 2 := by
                split_ifs <;> omega
              have hP := Nat.mul_le_mul h1 h2; dsimp only at hP; omega
            · simp only [h, ↓reduceDIte]; exact Nat.zero_le _
      _ = lenSS * (2 * n_r) := by simp
      _ = 2 * n_r * lenSS := mul_comm _ _
  have hQ0Le := hQsqLe p0 hp0_01; have hQ1Le := hQsqLe p1 hp1_01
  have hE0Le := hEhatLe p0; have hE1Le := hEhatLe p1
  -- Step 7: `ifNz` selecting winning parity `p'`
  have hCondFit : (WExpr.lt (.add (.reg 9) (.mul (.const 2) (.reg 10)))
      (.add (.reg 7) (.mul (.const 2) (.reg 8)))).Fits w st6.mem st6.arrEnv st6.env :=
    WExpr.fits_lt (by omega)
      (WExpr.fits_add (WExpr.fits_reg (by rw [hst6E.2.2.1]; omega))
        (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
          (WExpr.fits_reg (by rw [hst6E.2.2.2]; omega))
          (by simp [hst6E.2.2.2]; omega))
        (by simp [hst6E.2.2.1, hst6E.2.2.2]; omega))
      (WExpr.fits_add (WExpr.fits_reg (by rw [hst6E.1]; omega))
        (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
          (WExpr.fits_reg (by rw [hst6E.2.1]; omega))
          (by simp [hst6E.2.1]; omega))
        (by simp [hst6E.1, hst6E.2.1]; omega))
  have hAvg : (misQsq H T U (r + 1) p0 + 2 * misEhat H T U (r + 1) p0) +
      (misQsq H T U (r + 1) p1 + 2 * misEhat H T U (r + 1) p1) ≤
      2 * (misA H T U + 2 * misE H T U) := by
    have hAq := misQsq_step_avg H T U r p hp01
    have hAe := misEhat_step_avg H T U r p hp01
    change misQsq H T U (r + 1) p0 + misQsq H T U (r + 1) p1 = 2 * misQsq H T U r p at hAq
    change misEhat H T U (r + 1) p0 + misEhat H T U (r + 1) p1 = 2 * misEhat H T U r p at hAe
    omega
  have hStep7 : ∃ st7 W7 D7 R7 T7, ∃ p' : Fin n_r → ℕ,
      Eval .crew w (.ifNz (.lt (.add (.reg 9) (.mul (.const 2) (.reg 10)))
        (.add (.reg 7) (.mul (.const 2) (.reg 8)))) (.copyArrReg 5 6) .skip)
        st6 st7 W7 D7 R7 T7 ∧
      st7.mem = st6.mem ∧ st7.env = st6.env ∧ st7.scope = st6.scope ∧ st7.nextArr = st6.nextArr ∧
      (∀ q ∈ [0, 1, 2, 3, 4], st7.arrEnv q = s.arrEnv q) ∧
      AllocUnder s.scope s.nextArr (st7.arrEnv 5) ∧
      ¬ AllocUnder st7.scope st7.nextArr (st7.arrEnv 5) ∧
      (∀ v : Fin n_r, st7.mem (st7.arrEnv 5) v.1 = p' v) ∧
      (∀ v : Fin n_r, p' v ≤ 1) ∧
      misQsq H T U (r + 1) p' + 2 * misEhat H T U (r + 1) p' ≤ misA H T U + 2 * misE H T U ∧
      W7 ≤ 30 ∧ D7 ≤ 30 := by
    by_cases hLt : misQsq H T U (r + 1) p1 + 2 * misEhat H T U (r + 1) p1 <
        misQsq H T U (r + 1) p0 + 2 * misEhat H T U (r + 1) p0
    · let st7 := st6.setArr 5 (st6.arrEnv 6)
      have hIf := Eval.ifNz_true (mode := .crew) (pElse := .skip) hCondFit
        (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt,
            WordBinOp.eval_add, WordBinOp.eval_mul, hst6E.1, hst6E.2.1, hst6E.2.2.1, hst6E.2.2.2,
            hLt, ↓reduceIte]; omega)
        (Eval.copyArrReg 5 6 st6)
      refine ⟨st7, _, _, _, _, p1, hIf, rfl, rfl, rfl, rfl,
        fun q hq ↦ by
          have h5 : q ≠ 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
          simp [st7, h5, st6, st5, st4, st3, hst2Arr05 q hq],
        by change AllocUnder s.scope s.nextArr (st2.arrEnv 6)
           rw [hst2A6]; change AllocUnder s.scope s.nextArr (st.nextArr :: st.scope)
           rw [hSc]; exact AllocUnder.mono hNx (AllocUnder.self _ _),
        by change ¬ AllocUnder st2.scope (st2.nextArr + 1 + 1 + 1 + 1) (st2.arrEnv 6)
           exact fun hA ↦ hst2NA 6 (by decide) (AllocUnder.mono (by omega) hA),
        fun v ↦ by
          change st6.mem (st2.arrEnv 6) v.1 = _
          rw [hst6Pres2 _ v.1 (hst2NA 6 (by decide))]; exact hst2P1 v,
        hp1_01, by omega,
        by simp,
        by simp⟩
    · have hIf := Eval.ifNz_false (mode := .crew) (pThen := .copyArrReg 5 6) (pElse := .skip)
        hCondFit
        (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt,
            WordBinOp.eval_add, WordBinOp.eval_mul, hst6E.1, hst6E.2.1, hst6E.2.2.1, hst6E.2.2.2,
            hLt, ↓reduceIte])
        (Eval.skip (mode := .crew) (w := w) st6)
      refine ⟨st6, _, _, _, _, p0, hIf, rfl, rfl, rfl, rfl,
        fun q hq ↦ by simp [st6, st5, st4, st3, hst2Arr05 q hq],
        by change AllocUnder s.scope s.nextArr (st2.arrEnv 5)
           rw [hst2AOth 5 (by omega)]; exact hA5Alloc,
        by change ¬ AllocUnder st2.scope (st2.nextArr + 1 + 1 + 1 + 1) (st2.arrEnv 5)
           exact fun hA ↦ hst2NA 5 (by decide) (AllocUnder.mono (by omega) hA),
        fun v ↦ by
          change st6.mem (st2.arrEnv 5) v.1 = _
          rw [hst6Pres2 _ v.1 (hst2NA 5 (by decide))]; exact hst2P0 v,
        hp0_01, by omega,
        by simp,
        by simp⟩
  rcases hStep7 with ⟨st7, W7, D7, _, _, p', hE7, hM7, hEv7, hSc7, hNx7, hA7, hA5Al7, hA5NA7,
    hP7, hp'01, hSc', hW7, hD7⟩
  -- Step 8: `reg 4 := reg 6`
  let st8 := st7.setReg 4 (2 ^ (r + 1))
  have hE8 : Eval .crew w (.setReg 4 (.reg 6)) st7 st8 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by
        rw [hEv7]; simp [st6, st5, st4, st3, List.range_one, hst2E'.2.2.2.2]; omega))
      (by rw [WExpr.eval_reg, hEv7]
          simp [st6, st5, st4, st3, List.range_one, hst2E'.2.2.2.2])
      (by funext q; rfl)
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISBitStepProg st st8 _ _ R T :=
    ⟨_, _, Eval.seq hE1s (Eval.seq hE2s (Eval.seq hCall3 (Eval.seq hCall4
      (Eval.seq hCall5 (Eval.seq hCall6 (Eval.seq hE7 hE8))))))⟩
  refine ⟨st8, _, _, Rall, Tall, p', hAll,
    by change st7.scope = s.scope; rw [hSc7]; change st2.scope = s.scope; exact hst2Sc.trans hSc,
    by change st.nextArr < st7.nextArr; rw [hNx7]; change st.nextArr < st2.nextArr + 1 + 1 + 1 + 1
       rw [hst2Nx]; change st.nextArr < st.nextArr + 1 + 1 + 1 + 1 + 1; omega,
    by simp [st8, hEv7, st6, st5, st4, st3, List.range_one, hst2E'.1],
    by simp [st8, hEv7, st6, st5, st4, st3, List.range_one, hst2E'.2.1],
    by simp [st8, hEv7, st6, st5, st4, st3, List.range_one, hst2E'.2.2.1],
    by simp [st8, hEv7, st6, st5, st4, st3, List.range_one, hst2E'.2.2.2.1],
    by simp [st8],
    hA7, hA5Al7, hA5NA7,
    fun aid j hNA ↦ by change st7.mem aid j = _; rw [hM7]; exact hst6Pres aid j hNA,
    hP7, hp'01, hSc', ?_, ?_⟩
  · have hL1 : (WExpr.reg 0).eval w st1.mem st1.arrEnv st1.env = n_r := by
      simp [st1, hE0]
    rw [hL1]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
    have hMn : max 1 n_r ≤ n_r + 1 := max_le (by omega) (by omega)
    omega
  · have hC1 : Nat.clog 2 lenST ≤ Nat.clog 2 (lenST + lenSS + 2) := Nat.clog_mono_right 2 (by omega)
    have hC2 : Nat.clog 2 lenSS ≤ Nat.clog 2 (lenST + lenSS + 2) := Nat.clog_mono_right 2 (by omega)
    simp
    omega

/-- Exact strict-CREW specification of `lubyMISFindParityProg`. -/
theorem eval_lubyMISFindParityProg {w n_r lenST lenSS B : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T U : Finset (Fin n_r)} {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : lenST * lenST + 4 * n_r * lenSS + (n_r + 1) * (n_r + 1) + 2 ^ B +
      16 * (n_r + lenST + lenSS + B + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = lenST) (he2 : s.env 2 = lenSS) (he3 : s.env 3 = B)
    (hFresh : ∀ q ∈ [0, 1, 2, 3, 4], ¬ AllocUnder s.scope s.nextArr (s.arrEnv q))
    (hST : MISSortedST H T U lenST s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hSS : MISDirectedSS H U lenSS s.mem (s.arrEnv 2) (s.arrEnv 3))
    (hOutDeg : ∀ v : Fin n_r, s.mem (s.arrEnv 4) v.1 = misOutDegT H T v) :
    ∃ s' W D R T_set, ∃ p : Fin n_r → ℕ,
      Eval .crew w lubyMISFindParityProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, s'.mem (s'.arrEnv 0) v.1 = p v) ∧
      (∀ v : Fin n_r, p v ≤ 1) ∧
      misQsq H T U B p + 2 * misEhat H T U B p ≤ misA H T U + 2 * misE H T U ∧
      W ≤ 4800 * (n_r + lenST + lenSS + 1) * (B + 1) ∧
      D ≤ 2000 * (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) + 600 * (B + 1) + 50 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have h2Bpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  -- Step 1: `allocFill 5` (`p[0..n_r) = 0`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 5) (var := 15) (countExpr := .reg 0)
      (valExpr := .const 0) (s := s) (WExpr.fits_reg (by rw [he0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [he0] using hv
        exact ⟨by omega, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A5, hs1AOth, hs1E, hs1W, hs1O, _, _⟩
  let s2 := s1.setReg 4 1
  have hE2 : Eval .crew w (.setReg 4 (.const 1)) s1 s2 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 1) (by omega)) rfl (by funext q; rfl)
  let Inv : ℕ → PRAMState → Prop := fun r st ↦
    st.scope = s.scope ∧ s.nextArr < st.nextArr ∧
    st.env 0 = n_r ∧ st.env 1 = lenST ∧ st.env 2 = lenSS ∧ st.env 3 = B ∧ st.env 4 = 2 ^ r ∧
    (∀ q ∈ [0, 1, 2, 3, 4], st.arrEnv q = s.arrEnv q) ∧
    AllocUnder s.scope s.nextArr (st.arrEnv 5) ∧
    ¬ AllocUnder st.scope st.nextArr (st.arrEnv 5) ∧
    (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → st.mem aid j = s.mem aid j) ∧
    ∃ p : Fin n_r → ℕ, (∀ v, st.mem (st.arrEnv 5) v.1 = p v) ∧ (∀ v, p v ≤ 1) ∧
      misQsq H T U r p + 2 * misEhat H T U r p ≤ misA H T U + 2 * misE H T U
  have hInv0 : Inv 0 s2 := by
    refine ⟨hs1Sc, by change s.nextArr < s1.nextArr; omega,
      by simp [s2, hs1E, he0],
      by simp [s2, hs1E, he1],
      by simp [s2, hs1E, he2],
      by simp [s2, hs1E, he3],
      by simp [s2],
      fun q hq ↦ by
        have h5 : q ≠ 5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
        exact hs1AOth q h5,
      by change AllocUnder s.scope s.nextArr (s1.arrEnv 5); rw [hs1A5]; exact AllocUnder.self _ _,
      by change ¬ AllocUnder s1.scope s1.nextArr (s1.arrEnv 5)
         rw [hs1A5, hs1Sc, hs1Nx]; exact not_allocUnder_cons_of_lt (by omega),
      fun aid j hNA ↦ hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _)),
      fun _ ↦ 0,
      fun v ↦ by
        change s1.mem (s1.arrEnv 5) v.1 = 0
        rw [hs1A5, hs1W v.1 (by rw [WExpr.eval_reg, he0]; exact v.isLt)]; rfl,
      fun _ ↦ Nat.zero_le 1,
      by rw [misQsq_zero, misEhat_zero]⟩
  let Wstep := 4700 * (n_r + lenST + lenSS + 1)
  let Dstep := 1900 * (Nat.clog 2 (lenST + lenSS + 2) + 1) + 600
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 5) (countExpr := .reg 3)
      (body := lubyMISBitStepProg) (s := s2)
      (WExpr.fits_reg (by simp [s2, hs1E, he3]; omega))
      Inv (fun _ ↦ Wstep) (fun _ ↦ Dstep) (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun r hr st hI ↦ by
        have hrB : r < B := by simpa [s2, hs1E, he3] using hr
        rcases hI with ⟨hSc, hNx, hE0, hE1, hE2, hE3, hE4, hArr, hA5Al, hA5NA, hPres,
          p, hpVal, hp01, hScLe⟩
        let st0 := st.setReg 5 r
        rcases eval_lubyMISBitStepProg (T := T) (U := U) (p := p) (s := s) (st := st0) hw hrB
            (by omega) hSc (le_of_lt hNx)
            (by simp [st0, hE0]) (by simp [st0, hE1])
            (by simp [st0, hE2]) (by simp [st0, hE3])
            (by simp [st0, hE4])
            hArr hFresh hA5Al hA5NA hPres hST hSS hOutDeg hpVal hp01 hScLe with
          ⟨st', Ws, Ds, _, _, p', hEs, hSc', hNx', h0', h1', h2', h3', h4', hArr',
            hA5Al', hA5NA', hPres', hpVal', hp'01, hScLe', hWs, hDs⟩
        exact ⟨by omega, st', Ws, Ds, _, _, hEs,
          ⟨hSc', by change st.nextArr < st'.nextArr at hNx'; omega, h0', h1', h2', h3', h4',
            hArr', hA5Al', hA5NA', hPres', p', hpVal', hp'01, hScLe'⟩,
          hWs, hDs, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩) with
    ⟨s3, Wl, Dl, _, _, hLoop, hInvF, hWl, hDl, _, _⟩
  have hCntEq : (WExpr.reg 3).eval w s2.mem s2.arrEnv s2.env = B := by
    simp [s2, hs1E, he3]
  rw [hCntEq] at hInvF hWl hDl
  rcases hInvF with ⟨hs3Sc, hs3Nx, _, _, _, _, _, _, hs3A5Al, _, hs3Pres, p, hpVal, hp01, hScLe⟩
  let s4 := s3.setArr 0 (s3.arrEnv 5)
  have hE4 : Eval .crew w (.copyArrReg 0 5) s3 s4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 5 s3
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISFindParityProg s s4 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hLoop hE4))⟩
  refine ⟨s4, _, _, Rall, Tall, p, hAll, hs3Sc, hs3Nx, hs3A5Al, hs3Pres, hpVal, hp01, hScLe,
    ?_, ?_⟩
  · have hSumW : ∑ _i ∈ Finset.range B, Wstep = B * Wstep := by simp
    rw [hSumW] at hWl
    have hL0 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n_r := he0
    rw [hL0]
    simp only [WExpr.cost_const, WExpr.cost_reg] at hWl ⊢
    have hMn : max 1 n_r ≤ n_r + lenST + lenSS + 1 := max_le (by omega) (by omega)
    have hBW : B * Wstep ≤ 4700 * ((n_r + lenST + lenSS + 1) * (B + 1)) := by
      have : B * Wstep = 4700 * ((n_r + lenST + lenSS + 1) * B) := by simp only [Wstep]; ring
      rw [this]; exact Nat.mul_le_mul_left 4700 (Nat.mul_le_mul_left _ (by omega))
    have hBase : n_r + lenST + lenSS + 1 ≤ (n_r + lenST + lenSS + 1) * (B + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hBLe : B ≤ (n_r + lenST + lenSS + 1) * (B + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have hEq : 4800 * (n_r + lenST + lenSS + 1) * (B + 1) =
        4800 * ((n_r + lenST + lenSS + 1) * (B + 1)) := by ring
    omega
  · have hSumD : ∑ _i ∈ Finset.range B, Dstep = B * Dstep := by simp
    rw [hSumD] at hDl
    simp only [WExpr.cost_const, WExpr.cost_reg] at hDl ⊢
    have hBD : B * Dstep ≤ 1900 * ((Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1)) +
        600 * (B + 1) := by
      have h1 : B * Dstep = 1900 * ((Nat.clog 2 (lenST + lenSS + 2) + 1) * B) + 600 * B := by
        simp only [Dstep]; ring
      rw [h1]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left 1900 (Nat.mul_le_mul_left _ (by omega)))
        (Nat.mul_le_mul_left 600 (by omega))
    have hB1 : B ≤ (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have hEq : 2000 * (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) =
        2000 * ((Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1)) := by ring
    omega

/-! ### Stage 2: Half-Subset Edge-Array Filter (`lubyMISFilterHalfProg`) -/

/-- Strict-CREW half-subset filter for `U_b = U.filter (fun v ↦ p v = b)`.
Inputs: `env 0 = n_r`, `env 1 = lenST`, `env 2 = lenSS`, `env 3 = bit` (`0` or `1`),
`arr 0 = inU`, `arr 1 = estW`, `arr 2 = estV`, `arr 3 = essV`, `arr 4 = essU`, `arr 5 = pArr`.
Outputs: `env 0 = lenST'`, `env 1 = lenSS'`,
`arr 0..4 = [inU', estW', estV', essV', essU']`. -/
def lubyMISFilterHalfProg : PRAMProg :=
  .seq (.allocFill 6 15 (.reg 0)
    (.mul (.load 0 (.reg 15)) (.eq (.load 5 (.reg 15)) (.reg 3)))) <|
  .seq (.allocFill 7 15 (.reg 1) (.eq (.load 5 (.load 2 (.reg 15))) (.reg 3))) <|
  .seq (.call [.reg 1] [1, 7] [4] [8] filterProg) <|
  .seq (.call [.reg 1] [2, 7] [5] [9] filterProg) <|
  .seq (.allocFill 10 15 (.reg 2)
    (.mul (.eq (.load 5 (.load 3 (.reg 15))) (.reg 3))
      (.eq (.load 5 (.load 4 (.reg 15))) (.reg 3)))) <|
  .seq (.call [.reg 2] [3, 10] [6] [11] filterProg) <|
  .seq (.call [.reg 2] [4, 10] [7] [12] filterProg) <|
  .seq (.copyArrReg 0 6) <|
  .seq (.copyArrReg 1 8) <|
  .seq (.copyArrReg 2 9) <|
  .seq (.copyArrReg 3 11) <|
  .seq (.copyArrReg 4 12) <|
  .seq (.setReg 0 (.reg 4)) <|
  .setReg 1 (.reg 6)

/-- Exact strict-CREW specification of `lubyMISFilterHalfProg`. -/
theorem eval_lubyMISFilterHalfProg {w n_r lenST lenSS bit : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T U : Finset (Fin n_r)} {p : Fin n_r → ℕ} {s : PRAMState}
    (hw : 4 ≤ w) (hBit : bit ≤ 1)
    (hBound : 16 * (n_r + lenST + lenSS + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = lenST) (he2 : s.env 2 = lenSS) (he3 : s.env 3 = bit)
    (hFresh : ∀ q ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv q))
    (hInU : ∀ v : Fin n_r, s.mem (s.arrEnv 0) v.1 = if v ∈ U then 1 else 0)
    (hST : MISSortedST H T U lenST s.mem (s.arrEnv 1) (s.arrEnv 2))
    (hSS : MISDirectedSS H U lenSS s.mem (s.arrEnv 3) (s.arrEnv 4))
    (hpVal : ∀ v : Fin n_r, s.mem (s.arrEnv 5) v.1 = p v)
    (hp01 : ∀ v : Fin n_r, p v ≤ 1) :
    let Ub := U.filter fun v ↦ p v = bit
    ∃ s' W D R T_set lenST' lenSS',
      Eval .crew w lubyMISFilterHalfProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = lenST' ∧ s'.env 1 = lenSS' ∧
      lenST' ≤ lenST ∧ lenSS' ≤ lenSS ∧
      (∀ q ∈ [0, 1, 2, 3, 4], AllocUnder s.scope s.nextArr (s'.arrEnv q)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, s'.mem (s'.arrEnv 0) v.1 = if v ∈ Ub then 1 else 0) ∧
      MISSortedST H T Ub lenST' s'.mem (s'.arrEnv 1) (s'.arrEnv 2) ∧
      MISDirectedSS H Ub lenSS' s'.mem (s'.arrEnv 3) (s'.arrEnv 4) ∧
      W ≤ 1800 * (n_r + lenST + lenSS + 1) ∧
      D ≤ 900 * (Nat.clog 2 (lenST + lenSS + 2) + 1) + 200 := by
  intro Ub
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  -- Step 1: `allocFill 6` (`inU'[v]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 6) (var := 15) (countExpr := .reg 0)
      (valExpr := .mul (.load 0 (.reg 15)) (.eq (.load 5 (.reg 15)) (.reg 3))) (s := s)
      (WExpr.fits_reg (by rw [he0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [he0] using hv
        have hF0 : (WExpr.load 0 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 v) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self,
                hInU ⟨v, hvn⟩]; split_ifs <;> omega)
        have hF5 : (WExpr.load 5 (.reg 15)).Fits w s.mem s.arrEnv (Function.update s.env 15 v) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hpVal ⟨v, hvn⟩]
                have := hp01 ⟨v, hvn⟩; omega)
        have hFeq : (WExpr.eq (.load 5 (.reg 15)) (.reg 3)).Fits w s.mem s.arrEnv
            (Function.update s.env 15 v) :=
          WExpr.fits_eq (by omega) hF5 (WExpr.fits_reg (by simp [he3]; omega))
        exact ⟨by omega, WExpr.fits_mul hF0 hFeq (by
          simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_eq,
              Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), he3,
              hInU ⟨v, hvn⟩, hpVal ⟨v, hvn⟩]
          have h1 : (if (⟨v, hvn⟩ : Fin n_r) ∈ U then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have h2 : (if p ⟨v, hvn⟩ = bit then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have hP := Nat.mul_le_mul h1 h2; omega)⟩) with
    ⟨s1, hE1, hs1Sc, hs1Nx, hs1A6, hs1AOth, hs1E, hs1W, hs1O, _, _⟩
  have hs1Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hM1 : ∀ q ∈ [0, 1, 2, 3, 4, 5], ∀ j, s1.mem (s1.arrEnv q) j = s.mem (s.arrEnv q) j :=
    fun q hq j ↦ by
      have h6 : q ≠ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
      rw [hs1AOth q h6]; exact hs1Pres0 _ j (hFresh q hq)
  -- Step 2: `allocFill 7` (`keepST[i]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15) (countExpr := .reg 1)
      (valExpr := .eq (.load 5 (.load 2 (.reg 15))) (.reg 3)) (s := s1)
      (WExpr.fits_reg (by rw [hs1E, he1]; omega))
      (fun i hi ↦ by
        have hil : i < lenST := by simpa [hs1E, he1] using hi
        rcases hST.1 i hil with ⟨_, v, _, hv, _⟩
        have hF2 : (WExpr.load 2 (.reg 15)).Fits w s1.mem s1.arrEnv (Function.update s1.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM1 2 (by decide), hv]
                have := v.isLt; omega)
        have hF5 : (WExpr.load 5 (.load 2 (.reg 15))).Fits w s1.mem s1.arrEnv
            (Function.update s1.env 15 i) :=
          WExpr.fits_load hF2
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM1 2 (by decide),
                hM1 5 (by decide), hv, hpVal v]; have := hp01 v; omega)
        exact ⟨by omega, WExpr.fits_eq (by omega) hF5
          (WExpr.fits_reg (by simp [hs1E, he3]; omega))⟩) with
    ⟨s2, hE2, hs2Sc, hs2Nx, hs2A7, hs2AOth, hs2E, hs2W, hs2O, _, _⟩
  have hs2Pres1 : ∀ aid j, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid j = s1.mem aid j :=
    fun aid j hNA ↦ hs2O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs2Pres1 aid j fun hA ↦
        hNA (by rw [hs1Sc, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs1Pres0 aid j hNA)
  let Pst : ℕ → Bool := fun i ↦ decide (s.mem (s.arrEnv 5) (s.mem (s.arrEnv 2) i) = bit)
  set lenST' := filterCount Pst lenST
  have hLenST'Le : lenST' ≤ lenST := filterCount_le Pst lenST
  have hs2Kst : ∀ i < lenST, s2.mem (s2.arrEnv 7) i = if Pst i = true then 1 else 0 := fun i hi ↦ by
    rw [hs2A7, hs2W i (by rw [WExpr.eval_reg, hs1E, he1]; exact hi)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_eq,
        Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), hs1E, he3,
        hM1 2 (by decide), hM1 5 (by decide), Pst, decide_eq_true_eq]
  have hs2A : ∀ q ∈ [0, 1, 2, 3, 4, 5], s2.arrEnv q = s.arrEnv q := fun q hq ↦ by
    have h6 : q ≠ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    have h7 : q ≠ 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    rw [hs2AOth q h7, hs1AOth q h6]
  have hs2NA : ∀ q ∈ [1, 2, 7], ¬ AllocUnder s2.scope s2.nextArr (s2.arrEnv q) := fun q hq ↦ by
    rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [hs2A 1 (by decide)]; exact fun hA ↦ hFresh 1 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs2A 2 (by decide)]; exact fun hA ↦ hFresh 2 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs2A7, hs1Sc, hs1Nx]; exact not_allocUnder_cons_of_lt (by omega)
  -- Step 3: `call filterProg` on `(estW, keepST)` → `env 4 = lenST'`, `arr 8 = estW'`
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun q ↦ ([WExpr.reg 1].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD q 0
      arrEnv := fun q ↦ s2.arrEnv ([1, 7].getD q 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_0 : sc3.env 0 = lenST := by simp [sc3, hs2E, hs1E, he1]
  have hP3 : ∀ i < lenST, decide (sc3.mem (sc3.arrEnv 1) i ≠ 0) = Pst i := fun i hi ↦ by
    change decide (s2.mem (s2.arrEnv 7) i ≠ 0) = _; rw [hs2Kst i hi]; cases Pst i <;> simp
  have hL3 : (List.range lenST).filter (fun i ↦ decide (sc3.mem (sc3.arrEnv 1) i ≠ 0)) =
      (List.range lenST).filter Pst := List.filter_congr fun i hi ↦ hP3 i (List.mem_range.mp hi)
  have hC3 : filterCount (fun i ↦ decide (sc3.mem (sc3.arrEnv 1) i ≠ 0)) lenST = lenST' := by
    change ((List.range lenST).filter _).length = ((List.range lenST).filter _).length; rw [hL3]
  rcases eval_filterProg (w := w) (s := sc3) hw (by rw [hsc3_0]; omega)
      (fun hA ↦ hs2NA 1 (by decide) (AllocUnder.of_child hA))
      (fun hA ↦ hs2NA 7 (by decide) (AllocUnder.of_child hA))
      (fun i hi ↦ by
        rw [hsc3_0] at hi; change s2.mem (s2.arrEnv 1) i < 2 ^ w
        rw [hs2A 1 (by decide), hs2Pres0 _ i (hFresh 1 (by decide))]
        rcases hST.1 i hi with ⟨w', _, hw', _⟩; rw [hw']; have := w'.isLt; omega)
      (fun i hi ↦ by
        rw [hsc3_0] at hi; change s2.mem (s2.arrEnv 7) i ≤ 1
        rw [hs2Kst i hi]; split_ifs <;> omega) with
    ⟨sb3, W3, D3, _, _, hEb3, _, _, hsb3A0, hTb3, _, hsb3E0, hsb3Mem, hW3, hD3⟩
  have hCall3 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [1, 7])
    (retRegs := [4]) (retArrs := [8]) (body := filterProg) (s := s2)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs2E, hs1E, he1]; omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [4] ((List.range 1).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [8] ((List.range 1).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦
      Eval.mem_eq_of_not_writes hEb3 fun hT ↦ hNA (AllocUnder.of_child (hTb3 aid j hT))
  -- Step 4: `call filterProg` on `(estV, keepST)` → `arr 9 = estV'`
  let sc4 : PRAMState :=
    { mem := s3.mem
      env := fun q ↦ ([WExpr.reg 1].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD q 0
      arrEnv := fun q ↦ s3.arrEnv ([2, 7].getD q 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hsc4_0 : sc4.env 0 = lenST := by
    simp [sc4, s3, List.range_one, hs2E, hs1E, he1]
  have hs3Kst : ∀ i < lenST, s3.mem (s3.arrEnv 7) i = s2.mem (s2.arrEnv 7) i := fun i _ ↦ by
    have hA7 : s3.arrEnv 7 = s2.arrEnv 7 := by simp [s3, List.range_one]
    rw [hA7]; exact hs3Pres2 _ i (hs2NA 7 (by decide))
  have hP4 : ∀ i < lenST, decide (sc4.mem (sc4.arrEnv 1) i ≠ 0) = Pst i := fun i hi ↦ by
    change decide (s3.mem (s3.arrEnv 7) i ≠ 0) = _
    rw [hs3Kst i hi, hs2Kst i hi]; cases Pst i <;> simp
  have hL4 : (List.range lenST).filter (fun i ↦ decide (sc4.mem (sc4.arrEnv 1) i ≠ 0)) =
      (List.range lenST).filter Pst := List.filter_congr fun i hi ↦ hP4 i (List.mem_range.mp hi)
  rcases eval_filterProg (w := w) (s := sc4) hw (by rw [hsc4_0]; omega)
      (fun hA ↦ hs2NA 2 (by decide) (by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s3.scope s3.nextArr (s3.arrEnv 2) at h1
        have hA2 : s3.arrEnv 2 = s2.arrEnv 2 := by simp [s3, List.range_one]
        rw [hA2] at h1; exact AllocUnder.mono (by change s2.nextArr ≤ s2.nextArr + 1; omega) h1))
      (fun hA ↦ hs2NA 7 (by decide) (by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s3.scope s3.nextArr (s3.arrEnv 7) at h1
        have hA7 : s3.arrEnv 7 = s2.arrEnv 7 := by simp [s3, List.range_one]
        rw [hA7] at h1; exact AllocUnder.mono (by change s2.nextArr ≤ s2.nextArr + 1; omega) h1))
      (fun i hi ↦ by
        rw [hsc4_0] at hi; change s3.mem (s3.arrEnv 2) i < 2 ^ w
        have hA2 : s3.arrEnv 2 = s2.arrEnv 2 := by simp [s3, List.range_one]
        rw [hA2, hs3Pres2 _ i (hs2NA 2 (by decide)), hs2A 2 (by decide),
          hs2Pres0 _ i (hFresh 2 (by decide))]
        rcases hST.1 i hi with ⟨_, v', _, hv', _⟩; rw [hv']; have := v'.isLt; omega)
      (fun i hi ↦ by
        rw [hsc4_0] at hi; change s3.mem (s3.arrEnv 7) i ≤ 1
        rw [hs3Kst i hi, hs2Kst i hi]; split_ifs <;> omega) with
    ⟨sb4, W4, D4, _, _, hEb4, _, _, hsb4A0, hTb4, _, _, hsb4Mem, hW4, hD4⟩
  have hCall4 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [2, 7])
    (retRegs := [5]) (retArrs := [9]) (body := filterProg) (s := s3)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s3, List.range_one, hs2E, hs1E, he1]; omega)) hEb4
  set s4 : PRAMState :=
    { s3 with
      mem := sb4.mem
      env := writeRegs s3.env [5] ((List.range 1).map sb4.env)
      arrEnv := writeRegs s3.arrEnv [9] ((List.range 1).map sb4.arrEnv)
      nextArr := s3.nextArr + 1 }
  have hs4Pres2 : ∀ aid j, ¬ AllocUnder s2.scope s2.nextArr aid → s4.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb4 fun hT ↦
        hNA (AllocUnder.mono (by change s2.nextArr ≤ s2.nextArr + 1; omega)
          (AllocUnder.of_child (hTb4 aid j hT)))).trans
        (hs3Pres2 aid j hNA)
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs4Pres2 aid j fun hA ↦
        hNA (by rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs2Pres0 aid j hNA)
  have hs4A : ∀ q ∈ [3, 4, 5], s4.arrEnv q = s.arrEnv q := fun q hq ↦ by
    have h8 : q ≠ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    have h9 : q ≠ 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    simp only [s4, s3, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_of_ne h9, Function.update_of_ne h8]
    exact hs2A q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)
  have hM4 : ∀ q ∈ [3, 4, 5], ∀ j, s4.mem (s4.arrEnv q) j = s.mem (s.arrEnv q) j := fun q hq j ↦ by
    rw [hs4A q hq]
    exact hs4Pres0 _ j (hFresh q
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega))
  -- Step 5: `allocFill 10` (`keepSS[i]`)
  have hs4E2 : s4.env 2 = lenSS := by simp [s4, s3, List.range_one, hs2E, hs1E, he2]
  have hs4E3 : s4.env 3 = bit := by simp [s4, s3, List.range_one, hs2E, hs1E, he3]
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 10) (var := 15) (countExpr := .reg 2)
      (valExpr := .mul (.eq (.load 5 (.load 3 (.reg 15))) (.reg 3))
        (.eq (.load 5 (.load 4 (.reg 15))) (.reg 3)))
      (s := s4) (WExpr.fits_reg (by rw [hs4E2]; omega))
      (fun i hi ↦ by
        have hil : i < lenSS := by simpa [hs4E2] using hi
        rcases hSS.1 i hil with ⟨v, u, hv, hu, _⟩
        have hF3 : (WExpr.load 3 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM4 3 (by decide), hv]
                have := v.isLt; omega)
        have hF4 : (WExpr.load 4 (.reg 15)).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 i) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM4 4 (by decide), hu]
                have := u.isLt; omega)
        have hF5v : (WExpr.load 5 (.load 3 (.reg 15))).Fits w s4.mem s4.arrEnv
            (Function.update s4.env 15 i) :=
          WExpr.fits_load hF3 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM4 3 (by decide),
                hM4 5 (by decide), hv, hpVal v]; have := hp01 v; omega)
        have hF5u : (WExpr.load 5 (.load 4 (.reg 15))).Fits w s4.mem s4.arrEnv
            (Function.update s4.env 15 i) :=
          WExpr.fits_load hF4 (by
            simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM4 4 (by decide),
                hM4 5 (by decide), hu, hpVal u]; have := hp01 u; omega)
        have hFr3 : (WExpr.reg 3).Fits w s4.mem s4.arrEnv (Function.update s4.env 15 i) :=
          WExpr.fits_reg (by simp [hs4E3]; omega)
        exact ⟨by omega, WExpr.fits_mul (WExpr.fits_eq (by omega) hF5v hFr3)
          (WExpr.fits_eq (by omega) hF5u hFr3) (by
            simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_eq,
                Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 15), hs4E3]
            split_ifs <;> omega)⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A10, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ hs5O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  let Pss : ℕ → Bool := fun i ↦
    decide (s.mem (s.arrEnv 5) (s.mem (s.arrEnv 3) i) = bit ∧
      s.mem (s.arrEnv 5) (s.mem (s.arrEnv 4) i) = bit)
  set lenSS' := filterCount Pss lenSS
  have hLenSS'Le : lenSS' ≤ lenSS := filterCount_le Pss lenSS
  have hs5Kss : ∀ i < lenSS, s5.mem (s5.arrEnv 10) i = if Pss i = true then 1 else 0 :=
    fun i hi ↦ by
    rw [hs5A10, hs5W i (by rw [WExpr.eval_reg, hs4E2]; exact hi)]
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
        WordBinOp.eval_eq, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 15),
        hs4E3, hM4 3 (by decide), hM4 4 (by decide), hM4 5 (by decide), Pss, decide_eq_true_eq]
    by_cases h1 : s.mem (s.arrEnv 5) (s.mem (s.arrEnv 3) i) = bit <;>
      by_cases h2 : s.mem (s.arrEnv 5) (s.mem (s.arrEnv 4) i) = bit <;> simp [h1, h2]
  have hs5NA : ∀ q ∈ [3, 4, 10], ¬ AllocUnder s5.scope s5.nextArr (s5.arrEnv q) := fun q hq ↦ by
    rw [hs5Sc, hs5Nx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [hs5AOth 3 (by omega), hs4A 3 (by decide)]
      exact fun hA ↦ hFresh 3 (by decide) (by
        change AllocUnder s2.scope (s2.nextArr + 1 + 1 + 1) _ at hA
        rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)
    · rw [hs5AOth 4 (by omega), hs4A 4 (by decide)]
      exact fun hA ↦ hFresh 4 (by decide) (by
        change AllocUnder s2.scope (s2.nextArr + 1 + 1 + 1) _ at hA
        rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)
    · rw [hs5A10]; exact not_allocUnder_cons_of_lt (by omega)
  -- Step 6: `call filterProg` on `(essV, keepSS)` → `env 6 = lenSS'`, `arr 11 = essV'`
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun q ↦ ([WExpr.reg 2].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD q 0
      arrEnv := fun q ↦ s5.arrEnv ([3, 10].getD q 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hsc6_0 : sc6.env 0 = lenSS := by simp [sc6, hs5E, hs4E2]
  have hP6 : ∀ i < lenSS, decide (sc6.mem (sc6.arrEnv 1) i ≠ 0) = Pss i := fun i hi ↦ by
    change decide (s5.mem (s5.arrEnv 10) i ≠ 0) = _; rw [hs5Kss i hi]; cases Pss i <;> simp
  have hL6 : (List.range lenSS).filter (fun i ↦ decide (sc6.mem (sc6.arrEnv 1) i ≠ 0)) =
      (List.range lenSS).filter Pss := List.filter_congr fun i hi ↦ hP6 i (List.mem_range.mp hi)
  have hC6 : filterCount (fun i ↦ decide (sc6.mem (sc6.arrEnv 1) i ≠ 0)) lenSS = lenSS' := by
    change ((List.range lenSS).filter _).length = ((List.range lenSS).filter _).length; rw [hL6]
  have hs5M34 : ∀ q ∈ [3, 4], ∀ j, s5.mem (s5.arrEnv q) j = s.mem (s.arrEnv q) j := fun q hq j ↦ by
    have h10 : q ≠ 10 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    have hq' : q ∈ [3, 4, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega
    rw [hs5AOth q h10, hs5Pres4 _ j (fun hA ↦ hFresh q
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)
      (by rw [hs4A q hq'] at hA; change AllocUnder s2.scope (s2.nextArr + 1 + 1) _ at hA
          rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA))]
    exact hM4 q hq' j
  rcases eval_filterProg (w := w) (s := sc6) hw (by rw [hsc6_0]; omega)
      (fun hA ↦ hs5NA 3 (by decide) (AllocUnder.of_child hA))
      (fun hA ↦ hs5NA 10 (by decide) (AllocUnder.of_child hA))
      (fun i hi ↦ by
        rw [hsc6_0] at hi; change s5.mem (s5.arrEnv 3) i < 2 ^ w
        rw [hs5M34 3 (by decide)]
        rcases hSS.1 i hi with ⟨v, _, hv, _⟩; rw [hv]; have := v.isLt; omega)
      (fun i hi ↦ by
        rw [hsc6_0] at hi; change s5.mem (s5.arrEnv 10) i ≤ 1
        rw [hs5Kss i hi]; split_ifs <;> omega) with
    ⟨sb6, W6, D6, _, _, hEb6, _, _, hsb6A0, hTb6, _, hsb6E0, hsb6Mem, hW6, hD6⟩
  have hCall6 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 2]) (arrArgs := [3, 10])
    (retRegs := [6]) (retArrs := [11]) (body := filterProg) (s := s5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs5E, hs4E2]; omega)) hEb6
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [6] ((List.range 1).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [11] ((List.range 1).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  have hs6Pres5 : ∀ aid j, ¬ AllocUnder s5.scope s5.nextArr aid → s6.mem aid j = s5.mem aid j :=
    fun aid j hNA ↦
      Eval.mem_eq_of_not_writes hEb6 fun hT ↦ hNA (AllocUnder.of_child (hTb6 aid j hT))
  -- Step 7: `call filterProg` on `(essU, keepSS)` → `arr 12 = essU'`
  let sc7 : PRAMState :=
    { mem := s6.mem
      env := fun q ↦ ([WExpr.reg 2].map (WExpr.eval w s6.mem s6.arrEnv s6.env)).getD q 0
      arrEnv := fun q ↦ s6.arrEnv ([4, 10].getD q 0)
      scope := s6.nextArr :: s6.scope
      nextArr := 0 }
  have hsc7_0 : sc7.env 0 = lenSS := by
    simp [sc7, s6, List.range_one, hs5E, hs4E2]
  have hs6Kss : ∀ i < lenSS, s6.mem (s6.arrEnv 10) i = s5.mem (s5.arrEnv 10) i := fun i _ ↦ by
    have hA10 : s6.arrEnv 10 = s5.arrEnv 10 := by simp [s6, List.range_one]
    rw [hA10]; exact hs6Pres5 _ i (hs5NA 10 (by decide))
  have hP7 : ∀ i < lenSS, decide (sc7.mem (sc7.arrEnv 1) i ≠ 0) = Pss i := fun i hi ↦ by
    change decide (s6.mem (s6.arrEnv 10) i ≠ 0) = _
    rw [hs6Kss i hi, hs5Kss i hi]; cases Pss i <;> simp
  have hL7 : (List.range lenSS).filter (fun i ↦ decide (sc7.mem (sc7.arrEnv 1) i ≠ 0)) =
      (List.range lenSS).filter Pss := List.filter_congr fun i hi ↦ hP7 i (List.mem_range.mp hi)
  rcases eval_filterProg (w := w) (s := sc7) hw (by rw [hsc7_0]; omega)
      (fun hA ↦ hs5NA 4 (by decide) (by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s6.scope s6.nextArr (s6.arrEnv 4) at h1
        have hA4 : s6.arrEnv 4 = s5.arrEnv 4 := by simp [s6, List.range_one]
        rw [hA4] at h1; exact AllocUnder.mono (by change s5.nextArr ≤ s5.nextArr + 1; omega) h1))
      (fun hA ↦ hs5NA 10 (by decide) (by
        have h1 := AllocUnder.of_child hA
        change AllocUnder s6.scope s6.nextArr (s6.arrEnv 10) at h1
        have hA10 : s6.arrEnv 10 = s5.arrEnv 10 := by simp [s6, List.range_one]
        rw [hA10] at h1; exact AllocUnder.mono (by change s5.nextArr ≤ s5.nextArr + 1; omega) h1))
      (fun i hi ↦ by
        rw [hsc7_0] at hi; change s6.mem (s6.arrEnv 4) i < 2 ^ w
        have hA4 : s6.arrEnv 4 = s5.arrEnv 4 := by simp [s6, List.range_one]
        rw [hA4, hs6Pres5 _ i (hs5NA 4 (by decide)), hs5M34 4 (by decide)]
        rcases hSS.1 i hi with ⟨_, u, _, hu, _⟩; rw [hu]; have := u.isLt; omega)
      (fun i hi ↦ by
        rw [hsc7_0] at hi; change s6.mem (s6.arrEnv 10) i ≤ 1
        rw [hs6Kss i hi, hs5Kss i hi]; split_ifs <;> omega) with
    ⟨sb7, W7, D7, _, _, hEb7, _, _, hsb7A0, hTb7, _, _, hsb7Mem, hW7, hD7⟩
  have hCall7 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 2]) (arrArgs := [4, 10])
    (retRegs := [7]) (retArrs := [12]) (body := filterProg) (s := s6)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s6, List.range_one, hs5E, hs4E2]; omega)) hEb7
  set s7 : PRAMState :=
    { s6 with
      mem := sb7.mem
      env := writeRegs s6.env [7] ((List.range 1).map sb7.env)
      arrEnv := writeRegs s6.arrEnv [12] ((List.range 1).map sb7.arrEnv)
      nextArr := s6.nextArr + 1 }
  have hs7Pres5 : ∀ aid j, ¬ AllocUnder s5.scope s5.nextArr aid → s7.mem aid j = s5.mem aid j :=
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb7 fun hT ↦
        hNA (AllocUnder.mono (by change s5.nextArr ≤ s5.nextArr + 1; omega)
          (AllocUnder.of_child (hTb7 aid j hT)))).trans
        (hs6Pres5 aid j hNA)
  have hs7Pres4 : ∀ aid j, ¬ AllocUnder s4.scope s4.nextArr aid → s7.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦
      (hs7Pres5 aid j fun hA ↦
        hNA (by rw [hs5Sc, hs5Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs5Pres4 aid j hNA)
  have hs7Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s7.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs7Pres4 aid j fun hA ↦ hNA (by
        change AllocUnder s2.scope (s2.nextArr + 1 + 1) aid at hA
        rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs4Pres0 aid j hNA)
  -- Steps 8–14: copy outputs to canonical slots
  let p1 := s7.setArr 0 (s7.arrEnv 6)
  have hCp1 : Eval .crew w (.copyArrReg 0 6) s7 p1 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 6 s7
  let p2 := p1.setArr 1 (p1.arrEnv 8)
  have hCp2 : Eval .crew w (.copyArrReg 1 8) p1 p2 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 1 8 p1
  let p3 := p2.setArr 2 (p2.arrEnv 9)
  have hCp3 : Eval .crew w (.copyArrReg 2 9) p2 p3 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 2 9 p2
  let p4 := p3.setArr 3 (p3.arrEnv 11)
  have hCp4 : Eval .crew w (.copyArrReg 3 11) p3 p4 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 3 11 p3
  let p5 := p4.setArr 4 (p4.arrEnv 12)
  have hCp5 : Eval .crew w (.copyArrReg 4 12) p4 p5 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 4 12 p4
  have hs7E4 : s7.env 4 = lenST' := by
    simp only [s7, s6, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_of_ne (by decide : (4 : ℕ) ≠ 7),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 6), hs5E, s4,
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), s3, Function.update_self]
    rw [hsb3E0, hsc3_0, hC3]
  have hs7E6 : s7.env 6 = lenSS' := by
    simp only [s7, s6, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
        List.map_nil, Function.update_of_ne (by decide : (6 : ℕ) ≠ 7), Function.update_self]
    rw [hsb6E0, hsc6_0, hC6]
  let p6 := p5.setReg 0 lenST'
  have hCp6 : Eval .crew w (.setReg 0 (.reg 4)) p5 p6 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by change s7.env 4 < 2 ^ w; rw [hs7E4]; omega))
      (by change s7.env 4 = lenST'; exact hs7E4) (by funext q; rfl)
  let p7 := p6.setReg 1 lenSS'
  have hCp7 : Eval .crew w (.setReg 1 (.reg 6)) p6 p7 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by
        simp only [p6, PRAMState.setReg_env, Function.update_of_ne (by decide : (6 : ℕ) ≠ 0)]
        change s7.env 6 < 2 ^ w; rw [hs7E6]; omega))
      (by simp only [WExpr.eval_reg, p6, PRAMState.setReg_mem, PRAMState.setReg_env,
          PRAMState.setReg_arrEnv, Function.update_of_ne (by decide : (6 : ℕ) ≠ 0)]
          exact hs7E6) (by funext q; rfl)
  have hp7A : p7.arrEnv 0 = s.nextArr :: s.scope ∧ p7.arrEnv 1 = sb3.arrEnv 0 ∧
      p7.arrEnv 2 = sb4.arrEnv 0 ∧ p7.arrEnv 3 = sb6.arrEnv 0 ∧ p7.arrEnv 4 = sb7.arrEnv 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [p7, p6, p5, p4, p3, p2, p1, PRAMState.setReg_arrEnv, PRAMState.setArr_arrEnv,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self, s7, s6,
        writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons, List.map_nil,
        Function.update_of_ne (by decide : (6 : ℕ) ≠ 12),
        Function.update_of_ne (by decide : (6 : ℕ) ≠ 11)]
      rw [hs5AOth 6 (by omega)]
      simp only [s4, s3, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
          List.map_nil, Function.update_of_ne (by decide : (6 : ℕ) ≠ 9),
          Function.update_of_ne (by decide : (6 : ℕ) ≠ 8)]
      rw [hs2AOth 6 (by omega), hs1A6]
    · simp only [p7, p6, p5, p4, p3, p2, p1, PRAMState.setReg_arrEnv, PRAMState.setArr_arrEnv,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self,
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 0), s7, s6, writeRegs_cons, writeRegs_nil_left,
        List.range_one, List.map_cons, List.map_nil,
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 12),
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 11)]
      rw [hs5AOth 8 (by omega)]
      simp [s4, s3, List.range_one]
    · simp only [p7, p6, p5, p4, p3, p2, p1, PRAMState.setReg_arrEnv, PRAMState.setArr_arrEnv,
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 3), Function.update_self,
        Function.update_of_ne (by decide : (9 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (9 : ℕ) ≠ 0), s7, s6, writeRegs_cons, writeRegs_nil_left,
        List.range_one, List.map_cons, List.map_nil,
        Function.update_of_ne (by decide : (9 : ℕ) ≠ 12),
        Function.update_of_ne (by decide : (9 : ℕ) ≠ 11)]
      rw [hs5AOth 9 (by omega)]; simp [s4, List.range_one]
    · simp [p7, p6, p5, p4, p3, p2, p1, s7, s6, List.range_one]
    · simp [p7, p6, p5, p4, p3, p2, p1, s7, List.range_one]
  -- Exact entry values of the 5 output arrays in `s7.mem`
  have hs7EstW : ∀ (k : ℕ) (hk : k < lenST'),
      s7.mem (sb3.arrEnv 0) k =
        s.mem (s.arrEnv 1) (((List.range lenST).filter Pst)[k]'hk) := fun k hk ↦ by
    rw [hs7Pres4 _ k (fun hA ↦ not_allocUnder_succ_of_child hsb3A0 (by
        change AllocUnder s2.scope (s2.nextArr + 1 + 1) _ at hA
        exact AllocUnder.mono (by omega) hA)),
      Eval.mem_eq_of_not_writes hEb4
        (fun hT ↦ not_allocUnder_succ_of_child hsb3A0 (AllocUnder.of_child (hTb4 _ k hT)))]
    change sb3.mem (sb3.arrEnv 0) k = _
    have hk' : k < filterCount (fun i ↦ decide (sc3.mem (sc3.arrEnv 1) i ≠ 0)) (sc3.env 0) := by
      rw [hsc3_0, hC3]; exact hk
    rw [hsb3Mem k hk']
    have hIdx : ((List.range (sc3.env 0)).filter
        (fun i ↦ decide (sc3.mem (sc3.arrEnv 1) i ≠ 0)))[k]'hk' =
        ((List.range lenST).filter Pst)[k]'hk := by simp only [hsc3_0, hL3]; rfl
    rw [hIdx]; change s2.mem (s2.arrEnv 1) _ = _
    rw [hs2A 1 (by decide), hs2Pres0 _ _ (hFresh 1 (by decide))]
  have hs7EstV : ∀ (k : ℕ) (hk : k < lenST'),
      s7.mem (sb4.arrEnv 0) k =
        s.mem (s.arrEnv 2) (((List.range lenST).filter Pst)[k]'hk) := fun k hk ↦ by
    rw [hs7Pres4 _ k (not_allocUnder_succ_of_child hsb4A0)]
    change sb4.mem (sb4.arrEnv 0) k = _
    have hk' : k < filterCount (fun i ↦ decide (sc4.mem (sc4.arrEnv 1) i ≠ 0)) (sc4.env 0) := by
      rw [hsc4_0]; change k < ((List.range lenST).filter _).length; rw [hL4]; exact hk
    rw [hsb4Mem k hk']
    have hIdx : ((List.range (sc4.env 0)).filter
        (fun i ↦ decide (sc4.mem (sc4.arrEnv 1) i ≠ 0)))[k]'hk' =
        ((List.range lenST).filter Pst)[k]'hk := by simp only [hsc4_0, hL4]; rfl
    rw [hIdx]; change s3.mem (s3.arrEnv 2) _ = _
    have hA2 : s3.arrEnv 2 = s2.arrEnv 2 := by simp [s3, List.range_one]
    rw [hA2, hs3Pres2 _ _ (hs2NA 2 (by decide)), hs2A 2 (by decide),
      hs2Pres0 _ _ (hFresh 2 (by decide))]
  have hs7EssV : ∀ (k : ℕ) (hk : k < lenSS'),
      s7.mem (sb6.arrEnv 0) k =
        s.mem (s.arrEnv 3) (((List.range lenSS).filter Pss)[k]'hk) := fun k hk ↦ by
    rw [Eval.mem_eq_of_not_writes hEb7
      (fun hT ↦ not_allocUnder_succ_of_child hsb6A0 (AllocUnder.of_child (hTb7 _ k hT)))]
    change sb6.mem (sb6.arrEnv 0) k = _
    have hk' : k < filterCount (fun i ↦ decide (sc6.mem (sc6.arrEnv 1) i ≠ 0)) (sc6.env 0) := by
      rw [hsc6_0, hC6]; exact hk
    rw [hsb6Mem k hk']
    have hIdx : ((List.range (sc6.env 0)).filter
        (fun i ↦ decide (sc6.mem (sc6.arrEnv 1) i ≠ 0)))[k]'hk' =
        ((List.range lenSS).filter Pss)[k]'hk := by simp only [hsc6_0, hL6]; rfl
    rw [hIdx]; exact hs5M34 3 (by decide) _
  have hs7EssU : ∀ (k : ℕ) (hk : k < lenSS'),
      s7.mem (sb7.arrEnv 0) k =
        s.mem (s.arrEnv 4) (((List.range lenSS).filter Pss)[k]'hk) := fun k hk ↦ by
    change sb7.mem (sb7.arrEnv 0) k = _
    have hk' : k < filterCount (fun i ↦ decide (sc7.mem (sc7.arrEnv 1) i ≠ 0)) (sc7.env 0) := by
      rw [hsc7_0]; change k < ((List.range lenSS).filter _).length; rw [hL7]; exact hk
    rw [hsb7Mem k hk']
    have hIdx : ((List.range (sc7.env 0)).filter
        (fun i ↦ decide (sc7.mem (sc7.arrEnv 1) i ≠ 0)))[k]'hk' =
        ((List.range lenSS).filter Pss)[k]'hk := by simp only [hsc7_0, hL7]; rfl
    rw [hIdx]; change s6.mem (s6.arrEnv 4) _ = _
    have hA4 : s6.arrEnv 4 = s5.arrEnv 4 := by simp [s6, List.range_one]
    rw [hA4, hs6Pres5 _ _ (hs5NA 4 (by decide)), hs5M34 4 (by decide)]
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISFilterHalfProg s p7 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hCall3 (Eval.seq hCall4
      (Eval.seq hE5 (Eval.seq hCall6 (Eval.seq hCall7
        (Eval.seq hCp1 (Eval.seq hCp2 (Eval.seq hCp3
          (Eval.seq hCp4 (Eval.seq hCp5 (Eval.seq hCp6 hCp7))))))))))))⟩
  refine ⟨p7, _, _, Rall, Tall, lenST', lenSS', hAll,
    by change s5.scope = s.scope; rw [hs5Sc]; exact hs2Sc.trans hs1Sc,
    by change s.nextArr < s5.nextArr + 1 + 1; rw [hs5Nx]
       change s.nextArr < s2.nextArr + 1 + 1 + 1 + 1 + 1; omega,
    by simp [p7, p6], by simp [p7],
    hLenST'Le, hLenSS'Le,
    fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [hp7A.1]; exact AllocUnder.self _ _
      · rw [hp7A.2.1]; have h1 := AllocUnder.of_child hsb3A0
        rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at h1; exact AllocUnder.mono (by omega) h1
      · rw [hp7A.2.2.1]; have h1 := AllocUnder.of_child hsb4A0
        change AllocUnder s2.scope (s2.nextArr + 1) _ at h1
        rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at h1; exact AllocUnder.mono (by omega) h1
      · rw [hp7A.2.2.2.1]; have h1 := AllocUnder.of_child hsb6A0
        rw [hs5Sc, hs5Nx] at h1; change AllocUnder s2.scope (s2.nextArr + 1 + 1 + 1) _ at h1
        rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at h1; exact AllocUnder.mono (by omega) h1
      · rw [hp7A.2.2.2.2]; have h1 := AllocUnder.of_child hsb7A0
        change AllocUnder s5.scope (s5.nextArr + 1) _ at h1
        rw [hs5Sc, hs5Nx] at h1; change AllocUnder s2.scope (s2.nextArr + 1 + 1 + 1 + 1) _ at h1
        rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx] at h1; exact AllocUnder.mono (by omega) h1,
    hs7Pres0,
    fun v ↦ by
      change s7.mem (p7.arrEnv 0) v.1 = _
      rw [hp7A.1, hs7Pres4 _ v.1 (by
          change ¬ AllocUnder s2.scope (s2.nextArr + 1 + 1) _
          rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        hs4Pres2 _ v.1 (by
          rw [hs2Sc, hs1Sc, hs2Nx, hs1Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        hs2Pres1 _ v.1 (by rw [hs1Sc, hs1Nx]; exact not_allocUnder_cons_of_lt (by omega)),
        hs1W v.1 (by rw [WExpr.eval_reg, he0]; exact v.isLt)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
          WordBinOp.eval_eq, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 15),
          he3, hInU v, hpVal v, Ub, Finset.mem_filter]
      by_cases hU : v ∈ U <;> by_cases hP : p v = bit <;> simp [hU, hP],
    ?_, ?_, ?_, ?_⟩
  · -- `MISSortedST H T Ub lenST' s7.mem (p7.arrEnv 1) (p7.arrEnv 2)`
    change MISSortedST H T Ub lenST' s7.mem (p7.arrEnv 1) (p7.arrEnv 2)
    rw [hp7A.2.1, hp7A.2.2.1]
    refine ⟨fun k hk ↦ ?_, fun k₁ k₂ h12 h2 ↦ ?_, fun w' hwT v' hvUb hori ↦ ?_⟩
    · have hMem := List.getElem_mem (l := (List.range lenST).filter Pst) hk
      rw [List.mem_filter, List.mem_range] at hMem
      rcases hST.1 _ hMem.1 with ⟨w', v', hw', hv', hwT, hvU, hori⟩
      have hPbit : p v' = bit := by
        have hEq := hMem.2; simp only [Pst, decide_eq_true_eq] at hEq
        rwa [hv', hpVal v'] at hEq
      exact ⟨w', v', (hs7EstW k hk).trans hw', (hs7EstV k hk).trans hv',
        hwT, Finset.mem_filter.mpr ⟨hvU, hPbit⟩, hori⟩
    · have h1 : k₁ < lenST' := lt_trans h12 h2
      rw [hs7EstW k₁ h1, hs7EstV k₁ h1, hs7EstW k₂ h2, hs7EstV k₂ h2]
      have hPw : ((List.range lenST).filter Pst).Pairwise (· < ·) :=
        List.Pairwise.filter _ List.pairwise_lt_range
      have hIdxLt := List.pairwise_iff_getElem.mp hPw k₁ k₂ h1 h2 h12
      have hI2Lt : ((List.range lenST).filter Pst)[k₂]'h2 < lenST :=
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
      exact hST.2.1 _ _ hIdxLt hI2Lt
    · rcases Finset.mem_filter.mp hvUb with ⟨hvU, hPbit⟩
      rcases hST.2.2 w' hwT v' hvU hori with ⟨i, hi, hwi, hvi⟩
      have hMem : i ∈ (List.range lenST).filter Pst :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
          simp only [Pst, decide_eq_true_eq, hvi, hpVal v']; exact hPbit⟩
      rcases List.mem_iff_getElem.mp hMem with ⟨k, hk, hkEq⟩
      exact ⟨k, hk, by rw [hs7EstW k hk, hkEq, hwi], by rw [hs7EstV k hk, hkEq, hvi]⟩
  · -- `MISDirectedSS H Ub lenSS' s7.mem (p7.arrEnv 3) (p7.arrEnv 4)`
    change MISDirectedSS H Ub lenSS' s7.mem (p7.arrEnv 3) (p7.arrEnv 4)
    rw [hp7A.2.2.2.1, hp7A.2.2.2.2]
    refine ⟨fun k hk ↦ ?_, fun k₁ k₂ h1 h2 hV hU ↦ ?_, fun v hvUb u huUb hadj ↦ ?_⟩
    · have hMem := List.getElem_mem (l := (List.range lenSS).filter Pss) hk
      rw [List.mem_filter, List.mem_range] at hMem
      rcases hSS.1 _ hMem.1 with ⟨v, u, hv, hu, hvU, huU, hadj⟩
      have hPb := hMem.2; simp only [Pss, decide_eq_true_eq, hv, hu, hpVal v, hpVal u] at hPb
      exact ⟨v, u, (hs7EssV k hk).trans hv, (hs7EssU k hk).trans hu,
        Finset.mem_filter.mpr ⟨hvU, hPb.1⟩, Finset.mem_filter.mpr ⟨huU, hPb.2⟩, hadj⟩
    · rw [hs7EssV k₁ h1, hs7EssV k₂ h2] at hV
      rw [hs7EssU k₁ h1, hs7EssU k₂ h2] at hU
      have hI1Lt : ((List.range lenSS).filter Pss)[k₁]'h1 < lenSS :=
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
      have hI2Lt : ((List.range lenSS).filter Pss)[k₂]'h2 < lenSS :=
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
      have hSame := hSS.2.1 _ _ hI1Lt hI2Lt hV hU
      have hNd : ((List.range lenSS).filter Pss).Nodup := List.Nodup.filter _ List.nodup_range
      exact (List.Nodup.getElem_inj_iff hNd).mp hSame
    · rcases Finset.mem_filter.mp hvUb with ⟨hvU, hPv⟩
      rcases Finset.mem_filter.mp huUb with ⟨huU, hPu⟩
      rcases hSS.2.2 v hvU u huU hadj with ⟨i, hi, hvi, hui⟩
      have hMem : i ∈ (List.range lenSS).filter Pss :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hi, by
          simp only [Pss, decide_eq_true_eq, hvi, hui, hpVal v, hpVal u]; exact ⟨hPv, hPu⟩⟩
      rcases List.mem_iff_getElem.mp hMem with ⟨k, hk, hkEq⟩
      exact ⟨k, hk, by rw [hs7EssV k hk, hkEq, hvi], by rw [hs7EssU k hk, hkEq, hui]⟩
  · rw [hsc3_0] at hW3; rw [hsc4_0] at hW4; rw [hsc6_0] at hW6; rw [hsc7_0] at hW7
    have hL0 : (WExpr.reg 0).eval w s.mem s.arrEnv s.env = n_r := he0
    have hL1 : (WExpr.reg 1).eval w s1.mem s1.arrEnv s1.env = lenST := by
      rw [WExpr.eval_reg, hs1E, he1]
    have hL4 : (WExpr.reg 2).eval w s4.mem s4.arrEnv s4.env = lenSS := hs4E2
    rw [hL0, hL1, hL4]
    simp only [WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
    have hMn : max 1 n_r ≤ n_r + 1 := max_le (by omega) (by omega)
    have hMt : max 1 lenST ≤ lenST + 1 := max_le (by omega) (by omega)
    have hMs : max 1 lenSS ≤ lenSS + 1 := max_le (by omega) (by omega)
    omega
  · rw [hsc3_0] at hD3; rw [hsc4_0] at hD4; rw [hsc6_0] at hD6; rw [hsc7_0] at hD7
    have hC1 : Nat.clog 2 lenST ≤ Nat.clog 2 (lenST + lenSS + 2) := Nat.clog_mono_right 2 (by omega)
    have hC2 : Nat.clog 2 lenSS ≤ Nat.clog 2 (lenST + lenSS + 2) := Nat.clog_mono_right 2 (by omega)
    simp
    omega

end Papers.arxiv_2608_08296
