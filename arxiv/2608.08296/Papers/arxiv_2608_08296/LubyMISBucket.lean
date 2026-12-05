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

public import Papers.arxiv_2608_08296.LubyMISBucketPrep
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict-CREW 2D Degree Bucketing (Stage 3 & Selector) for Deterministic MIS

This module completes the strict-CREW 2D degree/in-degree bucketing stage for deterministic MIS
(used for Property (B) in **Corollary~\ref{cor:mis-linear}**, `main.tex` L472–477).

## Main definitions

- `lubyMISFindRProg`: computes `inDegS[w] = misInDeg H S w`, chooses `rStar < K` maximizing
  `misBucketTEdges H kStar r`, builds `inT`, and sets `M = max (2^kStar) (2^rStar)`.
- `lubyMISBucketSelectProg`: full strict-CREW 2D bucket selector combining Stages 1–3.

## Main results

- `eval_lubyMISBucketSelectProg`: exact strict-CREW specification producing `(kStar, rStar, D, R,
  M, K)` and indicator arrays `(own, deg, isOri, isRevOri, inS, inT)` satisfying `mis_bucket_good`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### Stage 3: Choosing Optimal In-Degree Bucket `rStar`, `inT`, and `M` (`lubyMISFindRProg`) -/

/-- Stage 3 of `lubyMISBucketSelectProg`: computes `inDegS[w] = misInDeg H S w`, loops `r = 0..K-1`
finding `rStar` maximizing `misBucketTEdges H kStar r`, builds `inT` (`arr 12`), and sets
`reg 14 = max (2^kStar) (2^rStar)`. -/
def lubyMISFindRProg : PRAMProg :=
  .seq (.allocFill 9 15 (.reg 1) (.mul (.load 8 (.load 1 (.reg 15))) (.load 7 (.reg 15)))) <|
  .seq (.call [.reg 1] [9] [10] [10] prefixSumProg) <|
  .seq (.allocFill 11 15 (.reg 0)
    (.sub (.load 10 (.load 0 (.add (.reg 15) (.const 1)))) (.load 10 (.load 0 (.reg 15))))) <|
  .seq (.setReg 5 (.const 1)) <|
  .seq (.setReg 11 (.const 0)) <|
  .seq (.setReg 12 (.const 1)) <|
  .seq (.setReg 13 (.const 0)) <|
  .seq (.forLoop 9 (.reg 3)
    (.seq (.allocFill 12 15 (.reg 0)
        (.mul (.load 11 (.reg 15)) (exprInPow2Range (.load 11 (.reg 15)) (.reg 5)))) <|
     .seq (.call [.reg 0] [12] [10] [13] prefixSumProg) <|
     .seq (.ifNz (.lt (.reg 13) (.reg 10))
       (.seq (.setReg 11 (.reg 9)) (.seq (.setReg 12 (.reg 5)) (.setReg 13 (.reg 10)))) .skip) <|
     .setReg 5 (.mul (.const 2) (.reg 5)))) <|
  .seq (.allocFill 12 15 (.reg 0) (exprInPow2Range (.load 11 (.reg 15)) (.reg 12))) <|
  .ifNz (.lt (.reg 7) (.reg 12)) (.setReg 14 (.reg 12)) (.setReg 14 (.reg 7))

/-- Complete strict-CREW 2D degree/in-degree bucket selector.
Inputs: `env 0 = n_r`, `arr 0 = adjOff`, `arr 1 = adjData`.
Outputs: `env 0..6 = [kStar, rStar, D, R, M, K, 2*m_r]`,
`arr 0..5 = [own, deg, isOri, isRevOri, inS, inT]`. -/
def lubyMISBucketSelectProg : PRAMProg :=
  .seq lubyMISBucketPrepProg <|
  .seq lubyMISFindKProg <|
  .seq lubyMISFindRProg <|
  .seq (.copyArrReg 0 4) <|
  .seq (.copyArrReg 1 5) <|
  .seq (.copyArrReg 2 6) <|
  .seq (.copyArrReg 3 7) <|
  .seq (.copyArrReg 4 8) <|
  .seq (.copyArrReg 5 12) <|
  .seq (.setReg 0 (.reg 6)) <|
  .seq (.setReg 6 (.reg 1)) <|
  .seq (.setReg 1 (.reg 11)) <|
  .seq (.setReg 2 (.reg 7)) <|
  .seq (.setReg 5 (.reg 3)) <|
  .seq (.setReg 3 (.reg 12)) <|
  .setReg 4 (.reg 14)

private theorem eval_lubyMISFindRProg {w n_r kStar : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s sF : PRAMState}
    (hw : 4 ≤ w) (hmPos : 1 ≤ H.edgeFinset.card)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hkStar : kStar < Nat.clog 2 (n_r + 2))
    (hsFSc : sF.scope = s.scope) (_hsFNx : s.nextArr < sF.nextArr)
    (hsFE0 : sF.env 0 = n_r) (hsFE1 : sF.env 1 = 2 * H.edgeFinset.card)
    (hsFE3 : sF.env 3 = Nat.clog 2 (n_r + 2))
    (hsFE6 : sF.env 6 = kStar) (hsFE7 : sF.env 7 = 2 ^ kStar)
    (hsFA0 : sF.arrEnv 0 = s.arrEnv 0) (hsFA1 : sF.arrEnv 1 = s.arrEnv 1)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hFresh1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hsFNA : ∀ r ∈ [0, 1, 4, 5, 6, 7, 8], ¬ AllocUnder sF.scope sF.nextArr (sF.arrEnv r))
    (hsFPres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → sF.mem aid j = s.mem aid j)
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hsFRevOri : ∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
      (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
      sF.mem (sF.arrEnv 7) j =
        if misEdgeLt H ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ v then 1 else 0)
    (hsFInS : ∀ v : Fin n_r, sF.mem (sF.arrEnv 8) v.1 = if v ∈ misBucketS H kStar then 1 else 0) :
    let m_r := H.edgeFinset.card
    let K := Nat.clog 2 (n_r + 2)
    ∃ sR W D R T rStar,
      Eval .crew w lubyMISFindRProg sF sR W D R T ∧
      sR.scope = s.scope ∧ sF.nextArr < sR.nextArr ∧
      sR.env 1 = 2 * m_r ∧ sR.env 3 = K ∧ sR.env 6 = kStar ∧ sR.env 7 = 2 ^ kStar ∧
      sR.env 11 = rStar ∧ sR.env 12 = 2 ^ rStar ∧ sR.env 14 = max (2 ^ kStar) (2 ^ rStar) ∧
      rStar < K ∧ (∀ r < K, misBucketTEdges H kStar r ≤ misBucketTEdges H kStar rStar) ∧
      (∀ r ∈ [4, 5, 6, 7, 8], sR.arrEnv r = sF.arrEnv r) ∧
      AllocUnder sF.scope sF.nextArr (sR.arrEnv 12) ∧
      (∀ aid j, ¬ AllocUnder sF.scope sF.nextArr aid → sR.mem aid j = sF.mem aid j) ∧
      (∀ w : Fin n_r, sR.mem (sR.arrEnv 12) w.1 = if w ∈ misBucketT H kStar rStar then 1 else 0) ∧
      W ≤ 1000 * (n_r + 2 * m_r + 2) * (K + 1) ∧
      D ≤ 800 * (K + 1) ^ 2 + 500 := by
  intro m_r K
  have hEnd := hCSR.off_end_eq_two_mul_edges
  have hKpos : 1 ≤ K := Nat.clog_pos (by omega) (by omega)
  have hPowKLe : 2 ^ K ≤ 2 * (n_r + 2) := by
    cases hK : K with
    | zero => omega
    | succ k' =>
      have hLt : 2 ^ k' < n_r + 2 :=
        (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega : k' < Nat.clog 2 (n_r + 2))
      rw [pow_succ]; omega
  have hKLtW : K < 2 ^ w := by
    have : K ≤ n_r + 2 := (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)
    omega
  have hClog2m : Nat.clog 2 (2 * m_r) ≤ 2 * K := by
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    have h2mLe : 2 * m_r ≤ n_r * n_r := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
      calc ∑ v : Fin n_r, H.degree v ≤ ∑ _v : Fin n_r, n_r :=
            Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
        _ = n_r * n_r := by simp
    have hNLe : n_r + 2 ≤ 2 ^ K := Nat.le_pow_clog (by omega) (n_r + 2)
    calc 2 * m_r ≤ n_r * n_r := h2mLe
      _ ≤ (n_r + 2) * (n_r + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul hNLe hNLe
      _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]
  have hM0F : ∀ i, sF.mem (sF.arrEnv 0) i = s.mem (s.arrEnv 0) i := fun i ↦ by
    rw [hsFA0]; exact hsFPres0 _ i hFresh0
  have hM1F : ∀ i, sF.mem (sF.arrEnv 1) i = s.mem (s.arrEnv 1) i := fun i ↦ by
    rw [hsFA1]; exact hsFPres0 _ i hFresh1
  -- Step 1: `allocFill 9` (`inFlag[j] = inS[adjData[j]] * isRevOri[j]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 9) (var := 15) (countExpr := .reg 1)
      (valExpr := .mul (.load 8 (.load 1 (.reg 15))) (.load 7 (.reg 15))) (s := sF)
      (WExpr.fits_reg (by rw [hsFE1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [hsFE1] using hj
        rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hjm)).exists with ⟨v, hv1, hv2⟩
        have huLt := (hCSR.adj_mem v j hv1 hv2).1
        let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
        have hF1 : (WExpr.load 1 (.reg 15)).Fits w sF.mem sF.arrEnv (Function.update sF.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM1F]; omega)
        have hF8 : (WExpr.load 8 (.load 1 (.reg 15))).Fits w sF.mem sF.arrEnv
            (Function.update sF.env 15 j) :=
          WExpr.fits_load hF1
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM1F]
                change sF.mem (sF.arrEnv 8) u.1 < 2 ^ w; rw [hsFInS u]; split_ifs <;> omega)
        have hF7 : (WExpr.load 7 (.reg 15)).Fits w sF.mem sF.arrEnv (Function.update sF.env 15 j) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hsFRevOri v j hv1 hv2]
                split_ifs <;> omega)
        exact ⟨by omega, WExpr.fits_mul hF8 hF7
          (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hM1F,
              hsFRevOri v j hv1 hv2]
              change sF.mem (sF.arrEnv 8) u.1 * _ < 2 ^ w; rw [hsFInS u]
              have h1 : (if u ∈ misBucketS H kStar then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have h2 : (if misEdgeLt H ⟨s.mem (s.arrEnv 1) j, huLt⟩ v then 1 else 0) ≤ 1 := by
                split_ifs <;> omega
              have hP := Nat.mul_le_mul h1 h2
              have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
              omega)⟩)
      with ⟨s1, hE1, hs1Sc, hs1Nx, hs1A9, hs1AOth, hs1E, hs1W, hs1O, _, _⟩
  have hs1PresF : ∀ aid j, ¬ AllocUnder sF.scope sF.nextArr aid → s1.mem aid j = sF.mem aid j :=
    fun aid j hNA ↦ hs1O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  -- Step 2: `call prefixSumProg` on `inFlag` → `arr 10 = prefIn`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun r ↦ ([WExpr.reg 1].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD r 0
      arrEnv := fun r ↦ s1.arrEnv ([9].getD r 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = 2 * m_r := by simp [sc2, hs1E, hsFE1, m_r]
  have hInFlagLe : ∀ j < 2 * m_r, sc2.mem (sc2.arrEnv 0) j ≤ 1 := fun j hj ↦ by
    change s1.mem (s1.arrEnv 9) j ≤ 1
    rw [hs1A9, hs1W j (by rw [WExpr.eval_reg, hsFE1]; exact hj)]
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    have huLt := (hCSR.adj_mem v j hv1 hv2).1
    let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
        Function.update_self, hM1F, hsFRevOri v j hv1 hv2]
    change sF.mem (sF.arrEnv 8) u.1 * _ ≤ 1; rw [hsFInS u]
    have h1 : (if u ∈ misBucketS H kStar then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if misEdgeLt H ⟨s.mem (s.arrEnv 1) j, huLt⟩ v then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    exact Nat.mul_le_mul h1 h2
  have hSumInLe : ∑ j ∈ Finset.range (2 * m_r), sc2.mem (sc2.arrEnv 0) j ≤ 2 * m_r := by
    calc ∑ j ∈ Finset.range (2 * m_r), sc2.mem (sc2.arrEnv 0) j
        ≤ ∑ _j ∈ Finset.range (2 * m_r), 1 :=
          Finset.sum_le_sum fun j hj ↦ hInFlagLe j (Finset.mem_range.mp hj)
      _ = 2 * m_r := by simp
  rcases eval_prefixSumProg (w := w) (s := sc2) hw (by rw [hsc2_0]; omega)
      (by rw [hsc2_0]; omega) with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, hsb2A0, hTb2, _, _, hsb2Mem, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [9])
    (retRegs := [10]) (retArrs := [10]) (body := prefixSumProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs1E, hsFE1]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [10] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [10] ((List.range 1).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2PresF : ∀ aid j, ¬ AllocUnder sF.scope sF.nextArr aid → s2.mem aid j = sF.mem aid j :=
    fun aid j hNA ↦
      (Eval.mem_eq_of_not_writes hEb2 fun hT ↦
        hNA (AllocUnder.mono (by omega) (hs1Sc ▸ AllocUnder.of_child (hTb2 aid j hT)))).trans
        (hs1PresF aid j hNA)
  have hs2A0 : s2.arrEnv 0 = sF.arrEnv 0 := by
    simp [s2, List.range_one, hs1AOth 0 (by omega)]
  have hs2A10 : s2.arrEnv 10 = sb2.arrEnv 0 := by simp [s2, List.range_one]
  have hs2Pref : ∀ i ≤ 2 * m_r, s2.mem (s2.arrEnv 10) i =
      ∑ j ∈ Finset.range i, sc2.mem (sc2.arrEnv 0) j := fun i hi ↦ by
    rw [hs2A10]; change sb2.mem (sb2.arrEnv 0) i = _; exact hsb2Mem i (by rw [hsc2_0]; exact hi)
  have hs2InDegEq : ∀ w : Fin n_r,
      s2.mem (s2.arrEnv 10) (s.mem (s.arrEnv 0) (w.1 + 1)) -
        s2.mem (s2.arrEnv 10) (s.mem (s.arrEnv 0) w.1) =
      misInDeg H (misBucketS H kStar) w := fun w ↦ by
    have h1 : s.mem (s.arrEnv 0) w.1 ≤ s.mem (s.arrEnv 0) (w.1 + 1) := by
      have := hCSR.off_succ w; omega
    have h2 : s.mem (s.arrEnv 0) (w.1 + 1) ≤ 2 * m_r :=
      hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt w.isLt) (le_refl n_r)
    rw [hs2Pref _ h2, hs2Pref _ (le_trans h1 h2), sum_range_sub_eq_sum_Ico _ h1]
    have hEq : ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) w.1) (s.mem (s.arrEnv 0) (w.1 + 1)),
        sc2.mem (sc2.arrEnv 0) j =
        ∑ j ∈ Finset.Ico (s.mem (s.arrEnv 0) w.1) (s.mem (s.arrEnv 0) (w.1 + 1)),
          (if h : s.mem (s.arrEnv 1) j < n_r then
            (if ⟨s.mem (s.arrEnv 1) j, h⟩ ∈ misBucketS H kStar ∧
                misEdgeLt H ⟨s.mem (s.arrEnv 1) j, h⟩ w then 1 else 0)
           else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Ico.mp hj with ⟨ha, hb⟩
      have hjm : j < 2 * m_r := lt_of_lt_of_le hb h2
      have huLt := (hCSR.adj_mem w j ha hb).1
      change s1.mem (s1.arrEnv 9) j = _
      rw [hs1A9, hs1W j (by rw [WExpr.eval_reg, hsFE1]; exact hjm)]
      simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_mul,
          Function.update_self, hM1F, hsFRevOri w j ha hb, huLt, ↓reduceDIte]
      let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
      change sF.mem (sF.arrEnv 8) u.1 * _ = _; rw [hsFInS u]
      by_cases hS : u ∈ misBucketS H kStar <;> by_cases hL : misEdgeLt H u w <;> simp [u, hS, hL]
    rw [hEq, hCSR.sum_slice_eq_neighborFinset w
      (g := fun u ↦ if u ∈ misBucketS H kStar ∧ misEdgeLt H u w then 1 else 0)]
    rw [misInDeg_eq_sum]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1; ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨_, hS, hL⟩ ↦ ⟨hS, hL⟩, fun ⟨hS, hL⟩ ↦ ⟨hL.1.symm, hS, hL⟩⟩
  -- Step 3: `allocFill 11` (`inDegS[w] = prefIn[adjOff[w+1]] - prefIn[adjOff[w]]`)
  have hs2E0 : s2.env 0 = n_r := by simp [s2, List.range_one, hs1E, hsFE0]
  have hs2M0 : ∀ i, s2.mem (s2.arrEnv 0) i = s.mem (s.arrEnv 0) i := fun i ↦ by
    rw [hs2A0, hs2PresF _ i (hsFNA 0 (by decide))]; exact hM0F i
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 11) (var := 15) (countExpr := .reg 0)
      (valExpr := .sub (.load 10 (.load 0 (.add (.reg 15) (.const 1))))
        (.load 10 (.load 0 (.reg 15)))) (s := s2) (WExpr.fits_reg (by rw [hs2E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs2E0] using hv
        have hOff1 : s.mem (s.arrEnv 0) (v + 1) ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        have hOff0 : s.mem (s.arrEnv 0) v ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (le_of_lt hvn) (le_refl n_r)
        have hP1 : s2.mem (s2.arrEnv 10) (s.mem (s.arrEnv 0) (v + 1)) ≤ 2 * m_r := by
          rw [hs2Pref _ hOff1]
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hOff1)) hSumInLe
        have hP0 : s2.mem (s2.arrEnv 10) (s.mem (s.arrEnv 0) v) ≤ 2 * m_r := by
          rw [hs2Pref _ hOff0]
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hOff0)) hSumInLe
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load
            (WExpr.fits_load
              (WExpr.fits_add (WExpr.fits_reg (by simp; omega))
                (WExpr.fits_const (c := 1) (by omega)) (by simp; omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                  Function.update_self, hs2M0]; omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
                WordBinOp.eval_add, Function.update_self, hs2M0]; omega))
          (WExpr.fits_load
            (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
              (by simp only [WExpr.eval_reg, Function.update_self, hs2M0]; omega))
            (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                hs2M0]; omega))⟩) with
    ⟨s3, hE3, hs3Sc, hs3Nx, hs3A11, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  have hs3Sc' : s3.scope = s.scope := hs3Sc.trans (hs1Sc.trans hsFSc)
  have hs3Nx' : s3.nextArr = sF.nextArr + 3 := by
    rw [hs3Nx]; change s1.nextArr + 1 + 1 = _; omega
  have hs3PresF : ∀ aid j, ¬ AllocUnder sF.scope sF.nextArr aid → s3.mem aid j = sF.mem aid j :=
    fun aid j hNA ↦
      (hs3O aid j (AllocUnder.ne_of_not
        (fun hA ↦ hNA (AllocUnder.mono (by omega) (hs1Sc ▸ hA))) (AllocUnder.self _ _))).trans
        (hs2PresF aid j hNA)
  have hs3InDeg : ∀ v : Fin n_r, s3.mem (s3.arrEnv 11) v.1 = misInDeg H (misBucketS H kStar) v :=
    fun v ↦ by
      rw [hs3A11, hs3W v.1 (by rw [WExpr.eval_reg, hs2E0]; exact v.isLt)]
      simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
          WordBinOp.eval_sub, WordBinOp.eval_add, Function.update_self, hs2M0]
      exact hs2InDegEq v
  have hs3A11NA : ¬ AllocUnder s3.scope s3.nextArr (s3.arrEnv 11) := by
    rw [hs3A11, hs3Sc, hs3Nx]; exact not_allocUnder_cons_of_lt (by omega)
  -- Steps 4–7: initialize `reg 5, 11, 12, 13 := [1, 0, 1, 0]`
  let s4 := s3.setReg 5 1
  have hE4 : Eval .crew w (.setReg 5 (.const 1)) s3 s4 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 1) (by omega)) rfl (by funext r; rfl)
  let s5 := s4.setReg 11 0
  have hE5 : Eval .crew w (.setReg 11 (.const 0)) s4 s5 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 0) (by omega)) rfl (by funext r; rfl)
  let s6 := s5.setReg 12 1
  have hE6 : Eval .crew w (.setReg 12 (.const 1)) s5 s6 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 1) (by omega)) rfl (by funext r; rfl)
  let s7 := s6.setReg 13 0
  have hE7 : Eval .crew w (.setReg 13 (.const 0)) s6 s7 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 0) (by omega)) rfl (by funext r; rfl)
  have hs3ArrF : ∀ r ∈ [4, 5, 6, 7, 8], s3.arrEnv r = sF.arrEnv r := fun r hr ↦ by
    have h9 : r ≠ 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    have h10 : r ≠ 10 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    have h11 : r ≠ 11 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
    rw [hs3AOth r h11]; simp [s2, List.range_one, h10, hs1AOth r h9]
  -- Loop invariant for `r = 0..K`
  let Inv : ℕ → PRAMState → Prop := fun r st ↦
    st.scope = s.scope ∧ s3.nextArr ≤ st.nextArr ∧
    st.env 0 = n_r ∧ st.env 1 = 2 * m_r ∧ st.env 3 = K ∧
    st.env 6 = kStar ∧ st.env 7 = 2 ^ kStar ∧
    st.env 5 = 2 ^ r ∧ st.env 12 = 2 ^ (st.env 11) ∧
    (r = 0 → st.env 11 = 0 ∧ st.env 13 = 0) ∧
    (0 < r → st.env 11 < r ∧ st.env 13 = misBucketTEdges H kStar (st.env 11) ∧
      ∀ r' < r, misBucketTEdges H kStar r' ≤ st.env 13) ∧
    (∀ q ∈ [4, 5, 6, 7, 8], st.arrEnv q = sF.arrEnv q) ∧
    st.arrEnv 11 = s3.arrEnv 11 ∧
    (∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid → st.mem aid j = s3.mem aid j)
  have hInv0 : Inv 0 s7 := by
    refine ⟨hs3Sc', le_refl _,
      by simp [s7, s6, s5, s4, hs3E, hs2E0],
      by simp [s7, s6, s5, s4, hs3E, s2, List.range_one, hs1E, hsFE1, m_r],
      by simp [s7, s6, s5, s4, hs3E, s2, List.range_one, hs1E, hsFE3, K],
      by simp [s7, s6, s5, s4, hs3E, s2, List.range_one, hs1E, hsFE6],
      by simp [s7, s6, s5, s4, hs3E, s2, List.range_one, hs1E, hsFE7],
      by simp [s7, s6, s5, s4],
      by simp [s7, s6, s5, s4],
      fun _ ↦ ⟨by simp [s7, s6, s5, s4], by simp [s7]⟩,
      fun h ↦ absurd h (by omega), hs3ArrF, rfl, fun _ _ _ ↦ rfl⟩
  let Wstep : ℕ := 500 * (n_r + 1)
  let Dstep : ℕ := 450 * (K + 1)
  have hInDegLeN : ∀ w : Fin n_r, misInDeg H (misBucketS H kStar) w ≤ H.degree w := fun w ↦ by
    rw [misInDeg_eq_card, ← H.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun v hv ↦
      (SimpleGraph.mem_neighborFinset H w v).mpr (Finset.mem_filter.mp hv).2.1.symm
  have hTEdgesLe : ∀ r, misBucketTEdges H kStar r ≤ m_r := fun r ↦ by
    calc misBucketTEdges H kStar r ≤ misBucketSEdges H kStar :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ H.edgeFinset.card := by
          rw [← sum_card_misEdgeLt_eq_edges H]
          refine Finset.sum_le_sum fun w _ ↦ Finset.card_le_card fun v hv ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 9) (countExpr := .reg 3)
      (body :=
        .seq (.allocFill 12 15 (.reg 0)
            (.mul (.load 11 (.reg 15)) (exprInPow2Range (.load 11 (.reg 15)) (.reg 5)))) <|
        .seq (.call [.reg 0] [12] [10] [13] prefixSumProg) <|
        .seq (.ifNz (.lt (.reg 13) (.reg 10))
          (.seq (.setReg 11 (.reg 9)) (.seq (.setReg 12 (.reg 5)) (.setReg 13 (.reg 10)))) .skip) <|
        .setReg 5 (.mul (.const 2) (.reg 5)))
      (s := s7)
      (WExpr.fits_reg (by
        simp [s7, s6, s5, s4, hs3E, s2, List.range_one, hs1E, hsFE3]
        omega))
      Inv (fun _ ↦ Wstep) (fun _ ↦ Dstep) (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun r hr st hI ↦ by
        have hrK : r < K := by
          simpa [s7, s6, s5, s4, hs3E, s2, List.range_one, hs1E, hsFE3] using hr
        rcases hI with ⟨hSc, hNx, hE0, hE1, hE3, hE6, hE7, hE5, hE12, hZero, hPos,
          hArrF, hA11, hPres3⟩
        have hPowLe : 2 * 2 ^ r ≤ 2 ^ K := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
        let st0 := st.setReg 9 r
        have hst0E : st0.env 0 = n_r ∧ st0.env 1 = 2 * m_r ∧ st0.env 3 = K ∧
            st0.env 5 = 2 ^ r ∧ st0.env 6 = kStar ∧ st0.env 7 = 2 ^ kStar ∧
            st0.env 9 = r ∧ st0.env 11 = st.env 11 ∧ st0.env 12 = 2 ^ (st.env 11) ∧
            st0.env 13 = st.env 13 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [st0, hE0, hE1, hE3, hE5, hE6, hE7, hE12]
        have hst0InDeg : ∀ v : Fin n_r, st0.mem (st0.arrEnv 11) v.1 =
            misInDeg H (misBucketS H kStar) v := fun v ↦ by
          change st.mem (st.arrEnv 11) v.1 = _
          rw [hA11, hPres3 _ v.1 hs3A11NA]; exact hs3InDeg v
        -- Substep a: `allocFill 12` (`wgt[w]`)
        rcases allocFill_step (mode := .crew) (w := w) (arrReg := 12) (var := 15)
          (countExpr := .reg 0)
            (valExpr := .mul (.load 11 (.reg 15)) (exprInPow2Range (.load 11 (.reg 15)) (.reg 5)))
            (s := st0) (WExpr.fits_reg (by rw [hst0E.1]; omega))
            (fun v hv ↦ by
              have hvn : v < n_r := by simpa [hst0E.1] using hv
              have hDv : misInDeg H (misBucketS H kStar) ⟨v, hvn⟩ < n_r :=
                lt_of_le_of_lt (hInDegLeN ⟨v, hvn⟩) (by simpa using H.degree_lt_card_verts ⟨v, hvn⟩)
              have hF11 : (WExpr.load 11 (.reg 15)).Fits w st0.mem st0.arrEnv
                  (Function.update st0.env 15 v) :=
                WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, Function.update_self, hst0InDeg ⟨v, hvn⟩]; omega)
              have hFr5 : (WExpr.reg 5).Fits w st0.mem st0.arrEnv (Function.update st0.env 15 v) :=
                WExpr.fits_reg (by simp [hst0E.2.2.2.1]; omega)
              have hFR : (exprInPow2Range (.load 11 (.reg 15)) (.reg 5)).Fits w st0.mem st0.arrEnv
                  (Function.update st0.env 15 v) :=
                exprInPow2Range_fits hw hF11 hFr5 (by simp [hst0E.2.2.2.1]; omega)
              exact ⟨by omega, WExpr.fits_mul hF11 hFR
                (by have hRLe := exprInPow2Range_eval_le_one w st0.mem st0.arrEnv
                      (Function.update st0.env 15 v) (.load 11 (.reg 15)) (.reg 5)
                    have h11Le : (WExpr.load 11 (.reg 15)).eval w st0.mem st0.arrEnv
                        (Function.update st0.env 15 v) ≤ n_r := by
                      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                        hst0InDeg ⟨v, hvn⟩]; omega
                    have hP : (WExpr.load 11 (.reg 15)).eval w st0.mem st0.arrEnv
                        (Function.update st0.env 15 v) *
                        (exprInPow2Range (.load 11 (.reg 15)) (.reg 5)).eval w st0.mem st0.arrEnv
                          (Function.update st0.env 15 v) ≤ n_r * 1 :=
                      Nat.mul_le_mul h11Le hRLe
                    omega)⟩) with
          ⟨st1, hEa, hst1Sc, hst1Nx, hst1A12, hst1AOth, hst1E, hst1W, hst1O, _, _⟩
        have hst1Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid →
            st1.mem aid j = s3.mem aid j :=
          fun aid j hNA ↦
            (hst1O aid j (AllocUnder.ne_of_not
              (fun hA ↦ by
                change AllocUnder st.scope st.nextArr aid at hA
                rw [hSc, ← hs3Sc'] at hA; exact hNA (AllocUnder.mono hNx hA))
              (AllocUnder.self _ _))).trans (hPres3 aid j hNA)
        -- Substep b: `call prefixSumProg` on `wgt` → `reg 10 = misBucketTEdges H kStar r`
        let scB : PRAMState :=
          { mem := st1.mem
            env := fun q ↦ ([WExpr.reg 0].map (WExpr.eval w st1.mem st1.arrEnv st1.env)).getD q 0
            arrEnv := fun q ↦ st1.arrEnv ([12].getD q 0)
            scope := st1.nextArr :: st1.scope
            nextArr := 0 }
        have hscB_0 : scB.env 0 = n_r := by simp [scB, hst1E, hst0E.1]
        have hSumWgt : ∑ v ∈ Finset.range n_r, scB.mem (scB.arrEnv 0) v =
            misBucketTEdges H kStar r := by
          rw [← Fin.sum_univ_eq_sum_range, misBucketTEdges_eq_sum_ite]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          change st1.mem (st1.arrEnv 12) v.1 = _
          rw [hst1A12, hst1W v.1 (by rw [WExpr.eval_reg, hst0E.1]; exact v.isLt)]
          simp only [WExpr.eval_binop, WExpr.eval_load, WExpr.eval_reg, WordBinOp.eval_mul,
              exprInPow2Range_eval, Function.update_self,
              Function.update_of_ne (by decide : (5 : ℕ) ≠ 15), hst0E.2.2.2.1, hst0InDeg v,
              pow_succ']
          split_ifs <;> simp
        rcases eval_prefixSumProg (w := w) (s := scB) hw (by rw [hscB_0]; omega)
            (by rw [hscB_0, hSumWgt]; have := hTEdgesLe r; omega) with
          ⟨sbB, WB, DB, _, _, hEbB, _, _, _, hTbB, _, hsbB_E0, _, hWB, hDB⟩
        have hCallB := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [12])
          (retRegs := [10]) (retArrs := [13]) (body := prefixSumProg) (s := st1)
          (fun e he ↦ by
            simp only [List.mem_singleton] at he; subst he
            exact WExpr.fits_reg (by rw [hst1E, hst0E.1]; omega)) hEbB
        set st2 : PRAMState :=
          { st1 with
            mem := sbB.mem
            env := writeRegs st1.env [10] ((List.range 1).map sbB.env)
            arrEnv := writeRegs st1.arrEnv [13] ((List.range 1).map sbB.arrEnv)
            nextArr := st1.nextArr + 1 }
        have hst2Pres3 : ∀ aid j, ¬ AllocUnder s3.scope s3.nextArr aid →
            st2.mem aid j = s3.mem aid j :=
          fun aid j hNA ↦
            (Eval.mem_eq_of_not_writes hEbB fun hT ↦ by
              have h1 := AllocUnder.of_child (hTbB aid j hT)
              rw [hst1Sc] at h1
              change AllocUnder st.scope st1.nextArr aid at h1
              rw [hSc, ← hs3Sc'] at h1
              exact hNA (AllocUnder.mono (by rw [hst1Nx]; change s3.nextArr ≤ st.nextArr + 1; omega)
                h1)).trans (hst1Pres3 aid j hNA)
        have hst2E10 : st2.env 10 = misBucketTEdges H kStar r := by
          simp only [st2, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
              List.map_nil, Function.update_self]
          rw [hsbB_E0, hscB_0, hSumWgt]
        have hst2E13 : st2.env 13 = st.env 13 := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.2.2.2.2.2]
        have hst2E5 : st2.env 5 = 2 ^ r := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.1]
        have hst2E9 : st2.env 9 = r := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.2.2.1]
        have hst2E11 : st2.env 11 = st.env 11 := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.2.2.2.1]
        have hst2E12 : st2.env 12 = 2 ^ (st.env 11) := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.2.2.2.2.1]
        have hst2E13Le : st.env 13 ≤ m_r := by
          cases r with
          | zero => rw [(hZero rfl).2]; omega
          | succ r' => rw [(hPos (by omega)).2.1]; exact hTEdgesLe _
        have hCondFit : (WExpr.lt (.reg 13) (.reg 10)).Fits w st2.mem st2.arrEnv st2.env :=
          WExpr.fits_lt (by omega) (WExpr.fits_reg (by rw [hst2E13]; omega))
            (WExpr.fits_reg (by rw [hst2E10]; have := hTEdgesLe r; omega))
        have hStepC : ∃ st3 WC DC RC TC,
            Eval .crew w (.ifNz (.lt (.reg 13) (.reg 10))
              (.seq (.setReg 11 (.reg 9)) (.seq (.setReg 12 (.reg 5)) (.setReg 13 (.reg 10))))
              .skip)
              st2 st3 WC DC RC TC ∧
            st3.mem = st2.mem ∧ st3.arrEnv = st2.arrEnv ∧
            st3.scope = st2.scope ∧ st3.nextArr = st2.nextArr ∧
            st3.env 0 = n_r ∧ st3.env 1 = 2 * m_r ∧ st3.env 3 = K ∧
            st3.env 6 = kStar ∧ st3.env 7 = 2 ^ kStar ∧ st3.env 5 = 2 ^ r ∧
            st3.env 12 = 2 ^ (st3.env 11) ∧ st3.env 11 < r + 1 ∧
            st3.env 13 = misBucketTEdges H kStar (st3.env 11) ∧
            (∀ r' < r + 1, misBucketTEdges H kStar r' ≤ st3.env 13) ∧
            WC ≤ 20 ∧ DC ≤ 20 := by
          by_cases hLt : st.env 13 < misBucketTEdges H kStar r
          · let sa := st2.setReg 11 r
            have hA : Eval .crew w (.setReg 11 (.reg 9)) st2 sa 1 1 _ _ :=
              Eval.setReg_eq (WExpr.fits_reg (by rw [hst2E9]; omega))
                (by simp [hst2E9]) (by funext q; rfl)
            let sb := sa.setReg 12 (2 ^ r)
            have hB : Eval .crew w (.setReg 12 (.reg 5)) sa sb 1 1 _ _ :=
              Eval.setReg_eq (WExpr.fits_reg (by simp [sa, hst2E5]; omega))
                (by simp [sa, hst2E5]) (by funext q; rfl)
            let sc := sb.setReg 13 (misBucketTEdges H kStar r)
            have hC : Eval .crew w (.setReg 13 (.reg 10)) sb sc 1 1 _ _ :=
              Eval.setReg_eq (WExpr.fits_reg (by
                  simp [sb, sa, hst2E10]; have := hTEdgesLe r; omega))
                (by simp [sb, sa, hst2E10]) (by funext q; rfl)
            have hIf := Eval.ifNz_true (pElse := .skip) hCondFit
              (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hst2E13, hst2E10,
                  hLt, ↓reduceIte]
                  omega) (Eval.seq hA (Eval.seq hB hC))
            refine ⟨sc, _, _, _, _, hIf, rfl, rfl, rfl, rfl,
              by simp [sc, sb, sa, st2, List.range_one, hst1E, hst0E.1],
              by simp [sc, sb, sa, st2, List.range_one, hst1E, hst0E.2.1],
              by simp [sc, sb, sa, st2, List.range_one, hst1E, hst0E.2.2.1],
              by simp [sc, sb, sa, st2, List.range_one, hst1E, hst0E.2.2.2.2.1],
              by simp [sc, sb, sa, st2, List.range_one, hst1E, hst0E.2.2.2.2.2.1],
              by simp [sc, sb, sa, hst2E5],
              by simp [sc, sb, sa],
              by simp [sc, sb, sa],
              by simp [sc, sb, sa],
              fun r' hr' ↦ by
                simp only [sc, sb, sa, PRAMState.setReg_env, Function.update_self]
                by_cases heq : r' = r
                · subst heq; exact le_refl _
                · have hLe := (hPos (by omega)).2.2 r' (by omega); omega,
              by simp, by simp⟩
          · have hIf := Eval.ifNz_false (mode := .crew) (pThen := .seq (.setReg 11 (.reg 9))
                (.seq (.setReg 12 (.reg 5)) (.setReg 13 (.reg 10)))) (pElse := .skip) hCondFit
              (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hst2E13, hst2E10,
                  hLt, ↓reduceIte])
              (Eval.skip (mode := .crew) (w := w) st2)
            refine ⟨st2, _, _, _, _, hIf, rfl, rfl, rfl, rfl,
              by simp [st2, List.range_one, hst1E, hst0E.1],
              by simp [st2, List.range_one, hst1E, hst0E.2.1],
              by simp [st2, List.range_one, hst1E, hst0E.2.2.1],
              by simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.1],
              by simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.2.1],
              hst2E5, by rw [hst2E11, hst2E12], ?_, ?_, ?_,
              by simp, by simp⟩
            · rw [hst2E11]
              cases r with
              | zero => rw [(hZero rfl).1]; omega
              | succ r' => have := (hPos (by omega)).1; omega
            · rw [hst2E11, hst2E13]
              cases r with
              | zero => rcases hZero rfl with ⟨h11, h13⟩; rw [h13] at hLt ⊢; rw [h11]; omega
              | succ r' => exact (hPos (by omega)).2.1
            · intro r' hr'
              rw [hst2E13]
              by_cases heq : r' = r
              · subst heq; omega
              · exact (hPos (by omega)).2.2 r' (by omega)
        rcases hStepC with ⟨st3, WC, DC, _, _, hEc, hM3, hA3, hSc3, hNx3, h3E0, h3E1, h3E3,
          h3E6, h3E7, h3E5, h3E12, h3Rlt, h3E13, h3Max, hWC, hDC⟩
        let st4 := st3.setReg 5 (2 ^ (r + 1))
        have hEd : Eval .crew w (.setReg 5 (.mul (.const 2) (.reg 5))) st3 st4 3 3 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
              (WExpr.fits_reg (by rw [h3E5]; omega)) (by simp [h3E5]; omega))
            (by simp [h3E5, pow_succ']) (by funext q; rfl)
        refine ⟨by omega, st4, _, _, _, _, Eval.seq hEa (Eval.seq hCallB (Eval.seq hEc hEd)),
          ⟨hSc3.trans (hst1Sc.trans hSc),
           by change s3.nextArr ≤ st3.nextArr; rw [hNx3]
              change s3.nextArr ≤ st1.nextArr + 1; rw [hst1Nx]
              change s3.nextArr ≤ st.nextArr + 1 + 1; omega,
           by simp [st4, h3E0], by simp [st4, h3E1],
           by simp [st4, h3E3], by simp [st4, h3E6],
           by simp [st4, h3E7], by simp [st4],
           by simp [st4, h3E12], fun h ↦ absurd h (by omega),
           fun _ ↦ ⟨by simp [st4, h3Rlt], by simp [st4, h3E13],
             fun r' hr' ↦ by
               simp only [st4, PRAMState.setReg_env,
                   Function.update_of_ne (by decide : (13 : ℕ) ≠ 5)]
               exact h3Max r' hr'⟩,
           fun q hq ↦ by
             have h12 : q ≠ 12 := by
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
             have h13 : q ≠ 13 := by
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
             change st3.arrEnv q = _; rw [hA3]
             simp only [st2, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
                 List.map_nil, Function.update_of_ne h13]
             rw [hst1AOth q h12]; exact hArrF q hq,
           by change st3.arrEnv 11 = _; rw [hA3]
              simp only [st2, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
                  List.map_nil, Function.update_of_ne (by decide : (11 : ℕ) ≠ 13)]
              rw [hst1AOth 11 (by omega)]; exact hA11,
           fun aid j hNA ↦ by change st3.mem aid j = _; rw [hM3]; exact hst2Pres3 aid j hNA⟩,
          by rw [hscB_0] at hWB
             have hL0 : (WExpr.reg 0).eval w st0.mem st0.arrEnv st0.env = n_r := hst0E.1
             rw [hL0]
             simp only [Wstep, exprInPow2Range_cost, WExpr.cost_binop, WExpr.cost_load,
                 WExpr.cost_reg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
             have hMn : max 1 n_r ≤ n_r + 1 := max_le (by omega) (by omega)
             omega,
          by rw [hscB_0] at hDB
             have hCn : Nat.clog 2 n_r ≤ K := Nat.clog_mono_right 2 (by omega)
             simp only [Dstep, exprInPow2Range_cost, WExpr.cost_binop, WExpr.cost_load,
                 WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
             omega,
          fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩) with
    ⟨s8, Wl, Dl, _, _, hLoop, hInvF, hWl, hDl, _, _⟩
  have hCntEq : WExpr.eval w s7.mem s7.arrEnv s7.env (.reg 3) = K := by
    simp [s7, s6, s5, s4, hs3E, s2, List.range_one, hs1E, hsFE3, K]
  rw [hCntEq] at hInvF hWl hDl
  rcases hInvF with ⟨hs8Sc, hs8Nx, hs8E0, hs8E1, hs8E3, hs8E6, hs8E7, _, hs8E12, _, hs8Pos,
    hs8ArrF, hs8A11, hs8Pres3⟩
  rcases hs8Pos hKpos with ⟨hrStarLt, hEq13, hrMax⟩
  set rStar := s8.env 11
  have hrMax' : ∀ r < K, misBucketTEdges H kStar r ≤ misBucketTEdges H kStar rStar := fun r hr ↦
    hEq13 ▸ hrMax r hr
  have hPowRStar : 2 * 2 ^ rStar ≤ 2 ^ K := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hPowKStar : 2 ^ kStar < 2 ^ K := Nat.pow_lt_pow_right (by omega) hkStar
  -- Step 9: `allocFill 12` (`inT`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 12) (var := 15) (countExpr := .reg 0)
      (valExpr := exprInPow2Range (.load 11 (.reg 15)) (.reg 12)) (s := s8)
      (WExpr.fits_reg (by rw [hs8E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs8E0] using hv
        have hDv : misInDeg H (misBucketS H kStar) ⟨v, hvn⟩ < n_r :=
          lt_of_le_of_lt (hInDegLeN ⟨v, hvn⟩) (by simpa using H.degree_lt_card_verts ⟨v, hvn⟩)
        have hM11 : s8.mem (s8.arrEnv 11) v = misInDeg H (misBucketS H kStar) ⟨v, hvn⟩ := by
          rw [hs8A11, hs8Pres3 _ v hs3A11NA]; exact hs3InDeg ⟨v, hvn⟩
        have hF11 : (WExpr.load 11 (.reg 15)).Fits w s8.mem s8.arrEnv
            (Function.update s8.env 15 v) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM11]; omega)
        have hFr12 : (WExpr.reg 12).Fits w s8.mem s8.arrEnv (Function.update s8.env 15 v) :=
          WExpr.fits_reg (by simp [hs8E12]; omega)
        exact ⟨by omega, exprInPow2Range_fits hw hF11 hFr12 (by simp [hs8E12]; omega)⟩)
      with ⟨s9, hE9, hs9Sc, hs9Nx, hs9A12, hs9AOth, hs9E, hs9W, hs9O, _, _⟩
  -- Step 10: `reg 14 := max (reg 7) (reg 12)`
  have hFitMax : (WExpr.lt (.reg 7) (.reg 12)).Fits w s9.mem s9.arrEnv s9.env :=
    WExpr.fits_lt (by omega) (WExpr.fits_reg (by rw [hs9E, hs8E7]; omega))
      (WExpr.fits_reg (by rw [hs9E, hs8E12]; omega))
  let s10 := s9.setReg 14 (max (2 ^ kStar) (2 ^ rStar))
  have hE10 : ∃ Wm Dm Rm Tm,
      Eval .crew w (.ifNz (.lt (.reg 7) (.reg 12)) (.setReg 14 (.reg 12)) (.setReg 14 (.reg 7)))
        s9 s10 Wm Dm Rm Tm ∧ Wm ≤ 10 ∧ Dm ≤ 10 := by
    by_cases hLt : 2 ^ kStar < 2 ^ rStar
    · have hMax : max (2 ^ kStar) (2 ^ rStar) = 2 ^ rStar := max_eq_right (le_of_lt hLt)
      have hThen : Eval .crew w (.setReg 14 (.reg 12)) s9 s10 1 1 _ _ :=
        Eval.setReg_eq (WExpr.fits_reg (by rw [hs9E, hs8E12]; omega))
          (by simp [hs9E, hs8E12, hMax]) (by funext r; rfl)
      exact ⟨_, _, _, _, Eval.ifNz_true hFitMax
        (by simp [hs9E, hs8E7, hs8E12, hLt]) hThen,
        by simp, by simp⟩
    · have hMax : max (2 ^ kStar) (2 ^ rStar) = 2 ^ kStar := max_eq_left (by omega)
      have hElse : Eval .crew w (.setReg 14 (.reg 7)) s9 s10 1 1 _ _ :=
        Eval.setReg_eq (WExpr.fits_reg (by rw [hs9E, hs8E7]; omega))
          (by simp [hs9E, hs8E7, hMax]) (by funext r; rfl)
      exact ⟨_, _, _, _, Eval.ifNz_false hFitMax
        (by simp [hs9E, hs8E7, hs8E12, hLt]) hElse,
        by simp, by simp⟩
  rcases hE10 with ⟨Wm, Dm, _, _, hE10, hWm, hDm⟩
  have hs9PresF : ∀ aid j, ¬ AllocUnder sF.scope sF.nextArr aid → s9.mem aid j = sF.mem aid j :=
    fun aid j hNA ↦
      (hs9O aid j (AllocUnder.ne_of_not
        (fun hA ↦ hNA (by rw [hs8Sc] at hA; exact hsFSc ▸ AllocUnder.mono (by omega) hA))
        (AllocUnder.self _ _))).trans
      ((hs8Pres3 aid j fun hA ↦ hNA (hsFSc ▸ AllocUnder.mono (by omega) (hs3Sc' ▸ hA))).trans
        (hs3PresF aid j hNA))
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISFindRProg sF s10 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hCall2 (Eval.seq hE3
      (Eval.seq hE4 (Eval.seq hE5 (Eval.seq hE6 (Eval.seq hE7
        (Eval.seq hLoop (Eval.seq hE9 hE10))))))))⟩
  refine ⟨s10, _, _, Rall, Tall, rStar, hAll, hs9Sc.trans hs8Sc,
    by change sF.nextArr < s9.nextArr; omega,
    by simp [s10, hs9E, hs8E1], by simp [s10, hs9E, hs8E3],
    by simp [s10, hs9E, hs8E6], by simp [s10, hs9E, hs8E7],
    by simp [s10, hs9E, rStar], by simp [s10, hs9E, hs8E12],
    by simp [s10], hrStarLt, hrMax',
    fun r hr ↦ by
      have h12 : r ≠ 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      change s9.arrEnv r = _; rw [hs9AOth r h12, hs8ArrF r hr],
    by change AllocUnder sF.scope sF.nextArr (s9.arrEnv 12)
       rw [hs9A12, hs8Sc, hsFSc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _),
    hs9PresF,
    fun v ↦ by
      change s9.mem (s9.arrEnv 12) v.1 = _
      rw [hs9A12, hs9W v.1 (by rw [WExpr.eval_reg, hs8E0]; exact v.isLt)]
      have hM11 : s8.mem (s8.arrEnv 11) v.1 = misInDeg H (misBucketS H kStar) v := by
        rw [hs8A11, hs8Pres3 _ v.1 hs3A11NA]; exact hs3InDeg v
      simp only [exprInPow2Range_eval, WExpr.eval_load, WExpr.eval_reg, Function.update_self,
          Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hM11, hs8E12, mem_misBucketT,
          pow_succ'],
    ?_, ?_⟩
  · have hSumW : ∑ _i ∈ Finset.range K, Wstep = K * Wstep := by simp
    rw [hSumW] at hWl; rw [hsc2_0] at hW2
    have hLF : (WExpr.reg 1).eval w sF.mem sF.arrEnv sF.env = 2 * m_r := hsFE1
    have hL2 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n_r := hs2E0
    have hL8 : (WExpr.reg 0).eval w s8.mem s8.arrEnv s8.env = n_r := hs8E0
    rw [hLF, hL2, hL8]
    simp only [exprInPow2Range_cost, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
        WExpr.cost_binop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hWl ⊢
    have hMn : max 1 n_r ≤ n_r + 1 := max_le (by omega) (by omega)
    have hMm : max 1 (2 * m_r) ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
    have hKW : K * Wstep ≤ 500 * ((n_r + 2 * m_r + 2) * (K + 1)) := by
      have : K * Wstep = 500 * ((n_r + 1) * K) := by simp only [Wstep]; ring
      rw [this]
      exact Nat.mul_le_mul_left 500 (Nat.mul_le_mul (by omega) (by omega))
    have hBase : n_r + 2 * m_r + 2 ≤ (n_r + 2 * m_r + 2) * (K + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hKL : K ≤ (n_r + 2 * m_r + 2) * (K + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have hEq : 1000 * (n_r + 2 * m_r + 2) * (K + 1) =
        1000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by ring
    omega
  · have hSumD : ∑ _i ∈ Finset.range K, Dstep = K * Dstep := by simp
    rw [hSumD] at hDl; rw [hsc2_0] at hD2
    simp only [exprInPow2Range_cost, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
        WExpr.cost_binop, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hDl ⊢
    have hKD : K * Dstep ≤ 450 * (K + 1) ^ 2 := by
      have : K * Dstep = 450 * (K * (K + 1)) := by simp only [Dstep]; ring
      rw [this, sq]; exact Nat.mul_le_mul_left 450 (Nat.mul_le_mul_right (K + 1) (by omega))
    have hKL : K ≤ (K + 1) ^ 2 := by
      rw [sq]; exact le_trans (by omega) (Nat.le_mul_of_pos_right (K + 1) (by omega))
    omega

/-- Exact strict-CREW specification of `lubyMISBucketSelectProg`, producing `(kStar, rStar, D, R,
M, K)` and indicator arrays `(own, deg, isOri, isRevOri, inS, inT)` satisfying `mis_bucket_good`. -/
theorem eval_lubyMISBucketSelectProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w) (hmPos : 1 ≤ H.edgeFinset.card)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hFresh1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let m_r := H.edgeFinset.card
    let K := Nat.clog 2 (n_r + 2)
    ∃ s' W D R T kStar rStar,
      Eval .crew w lubyMISBucketSelectProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = kStar ∧ s'.env 1 = rStar ∧ s'.env 2 = 2 ^ kStar ∧ s'.env 3 = 2 ^ rStar ∧
      s'.env 4 = max (2 ^ kStar) (2 ^ rStar) ∧ s'.env 5 = K ∧ s'.env 6 = 2 * m_r ∧
      kStar < K ∧ rStar < K ∧
      (∀ k < K, misBucketSEdges H k ≤ misBucketSEdges H kStar) ∧
      (∀ r < K, misBucketTEdges H kStar r ≤ misBucketTEdges H kStar rStar) ∧
      (∀ r ∈ [0, 1, 2, 3, 4, 5], AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s'.mem (s'.arrEnv 0) j = v.1) ∧
      (∀ v : Fin n_r, s'.mem (s'.arrEnv 1) v.1 = H.degree v) ∧
      (∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j) (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
        s'.mem (s'.arrEnv 2) j =
          if misEdgeLt H v ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ then 1 else 0) ∧
      (∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j) (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
        s'.mem (s'.arrEnv 3) j =
          if misEdgeLt H ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ v then 1 else 0) ∧
      (∀ v : Fin n_r, s'.mem (s'.arrEnv 4) v.1 = if v ∈ misBucketS H kStar then 1 else 0) ∧
      (∀ w : Fin n_r, s'.mem (s'.arrEnv 5) w.1 = if w ∈ misBucketT H kStar rStar then 1 else 0) ∧
      W ≤ 4000 * (n_r + 2 * m_r + 2) * (K + 1) ∧
      D ≤ 2500 * (K + 1) ^ 2 + 1500 := by
  intro m_r K
  have hKpos : 1 ≤ K := Nat.clog_pos (by omega) (by omega)
  have hPowKLe : 2 ^ K ≤ 2 * (n_r + 2) := by
    cases hK : K with
    | zero => omega
    | succ k' =>
      have hLt : 2 ^ k' < n_r + 2 :=
        (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega : k' < Nat.clog 2 (n_r + 2))
      rw [pow_succ]; omega
  have hKLtW : K < 2 ^ w := by
    have : K ≤ n_r + 2 := (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)
    omega
  rcases eval_lubyMISBucketPrepProg hw hBound he0 hFresh0 hFresh1 hCSR with
    ⟨s6, W1, D1, _, _, hE1, hs6Sc, hs6Nx, hs6E0, hs6E1, hs6E3, hs6A0, hs6A1, hs6Alloc,
      hs6Pres0, hs6Own, hs6Deg, hs6Ori, hs6RevOri, hW1, hD1⟩
  have hs6NA : ∀ r ∈ [0, 1, 4, 5, 6, 7], ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r) :=
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs6A0, hs6Sc, hs6Nx]; exact fun hA ↦ hFresh0 (AllocUnder.mono (by omega) hA)
      · rw [hs6A1, hs6Sc, hs6Nx]; exact fun hA ↦ hFresh1 (AllocUnder.mono (by omega) hA)
      · exact (hs6Alloc 4 (by decide)).2
      · exact (hs6Alloc 5 (by decide)).2
      · exact (hs6Alloc 6 (by decide)).2
      · exact (hs6Alloc 7 (by decide)).2
  rcases eval_lubyMISFindKProg hw hmPos hBound hs6Sc (by omega) hs6E0 hs6E1 hs6E3 hs6A0 hs6A1
      hFresh0 hFresh1 hs6NA hs6Pres0 hCSR hs6Own hs6Deg hs6Ori with
    ⟨sF, W2, D2, _, _, kStar, hE2, hsFSc, hsFNx, hsFE0, hsFE1, hsFE3, hsFE6, hsFE7, hkStar,
      hkMax, hsFArr, hsFA8Alloc, hsFNA, hsFPres6, hsFInS, hW2, hD2⟩
  have hsFPres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → sF.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hsFPres6 aid j fun hA ↦
        hNA (by rw [hs6Sc, hs6Nx] at hA; exact AllocUnder.mono (by omega) hA)).trans
        (hs6Pres0 aid j hNA)
  have hsFRevOri : ∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
      (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
      sF.mem (sF.arrEnv 7) j =
        if misEdgeLt H ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ v then 1 else 0 :=
    fun v j h1 h2 ↦ by
      rw [hsFArr 7 (by decide), hsFPres6 _ j (hs6Alloc 7 (by decide)).2]
      exact hs6RevOri v j h1 h2
  rcases eval_lubyMISFindRProg hw hmPos hBound hkStar hsFSc (by omega) hsFE0 hsFE1 hsFE3 hsFE6
      hsFE7 (hsFArr 0 (by decide) |>.trans hs6A0) (hsFArr 1 (by decide) |>.trans hs6A1)
      hFresh0 hFresh1 hsFNA hsFPres0 hCSR hsFRevOri hsFInS with
    ⟨sR, W3, D3, _, _, rStar, hE3, hsRSc, hsRNx, hsRE1, hsRE3, hsRE6, hsRE7, hsRE11, hsRE12,
      hsRE14, hrStar, hrMax, hsRArr, hsRA12Alloc, hsRPresF, hsRInT, hW3, hD3⟩
  have hsRPres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → sR.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hsRPresF aid j fun hA ↦ hNA (hsFSc ▸ AllocUnder.mono (by omega) hA)).trans
        (hsFPres0 aid j hNA)
  -- Copy output arrays `0..5 := [4, 5, 6, 7, 8, 12]` and regs `0..6 := [6, 11, 7, 12, 14, 3, 1]`
  have hCopyArr : ∀ (dst src : ℕ) (st : PRAMState),
      ∃ st', Eval .crew w (.copyArrReg dst src) st st' 1 1 (fun _ ↦ False) (fun _ ↦ False) ∧
        st'.mem = st.mem ∧ st'.env = st.env ∧ st'.scope = st.scope ∧ st'.nextArr = st.nextArr ∧
        st'.arrEnv dst = st.arrEnv src ∧ ∀ r, r ≠ dst → st'.arrEnv r = st.arrEnv r :=
    fun dst src st ↦ ⟨st.setArr dst (st.arrEnv src), Eval.copyArrReg dst src st,
      rfl, rfl, rfl, rfl, by simp, fun r hr ↦ by simp [hr]⟩
  rcases hCopyArr 0 4 sR with ⟨p1, hC1, hp1M, hp1E, hp1Sc, hp1Nx, hp1A, hp1AO⟩
  rcases hCopyArr 1 5 p1 with ⟨p2, hC2, hp2M, hp2E, hp2Sc, hp2Nx, hp2A, hp2AO⟩
  rcases hCopyArr 2 6 p2 with ⟨p3, hC3, hp3M, hp3E, hp3Sc, hp3Nx, hp3A, hp3AO⟩
  rcases hCopyArr 3 7 p3 with ⟨p4, hC4, hp4M, hp4E, hp4Sc, hp4Nx, hp4A, hp4AO⟩
  rcases hCopyArr 4 8 p4 with ⟨p5, hC5, hp5M, hp5E, hp5Sc, hp5Nx, hp5A, hp5AO⟩
  rcases hCopyArr 5 12 p5 with ⟨p6, hC6, hp6M, hp6E, hp6Sc, hp6Nx, hp6A, hp6AO⟩
  have hp6M' : p6.mem = sR.mem := by rw [hp6M, hp5M, hp4M, hp3M, hp2M, hp1M]
  have hp6E' : p6.env = sR.env := by rw [hp6E, hp5E, hp4E, hp3E, hp2E, hp1E]
  have hp6Sc' : p6.scope = sR.scope := by rw [hp6Sc, hp5Sc, hp4Sc, hp3Sc, hp2Sc, hp1Sc]
  have hp6Nx' : p6.nextArr = sR.nextArr := by rw [hp6Nx, hp5Nx, hp4Nx, hp3Nx, hp2Nx, hp1Nx]
  have hPowKStar : 2 ^ kStar < 2 ^ K := Nat.pow_lt_pow_right (by omega) hkStar
  have hPowRStar : 2 ^ rStar < 2 ^ K := Nat.pow_lt_pow_right (by omega) hrStar
  let p7 := p6.setReg 0 kStar
  have hC7 : Eval .crew w (.setReg 0 (.reg 6)) p6 p7 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by rw [hp6E', hsRE6]; omega))
      (by rw [WExpr.eval_reg, hp6E']; exact hsRE6) (by funext r; rfl)
  let p8 := p7.setReg 6 (2 * m_r)
  have hC8 : Eval .crew w (.setReg 6 (.reg 1)) p7 p8 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by simp [p7, hp6E', hsRE1]; omega))
      (by simp [p7, hp6E', hsRE1, m_r]) (by funext r; rfl)
  let p9 := p8.setReg 1 rStar
  have hC9 : Eval .crew w (.setReg 1 (.reg 11)) p8 p9 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by simp [p8, p7, hp6E', hsRE11]; omega))
      (by simp [p8, p7, hp6E', hsRE11]) (by funext r; rfl)
  let p10 := p9.setReg 2 (2 ^ kStar)
  have hC10 : Eval .crew w (.setReg 2 (.reg 7)) p9 p10 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by simp [p9, p8, p7, hp6E', hsRE7]; omega))
      (by simp [p9, p8, p7, hp6E', hsRE7]) (by funext r; rfl)
  let p11 := p10.setReg 5 K
  have hC11 : Eval .crew w (.setReg 5 (.reg 3)) p10 p11 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by
      simp [p10, p9, p8, p7, hp6E', hsRE3]; omega))
      (by simp [p10, p9, p8, p7, hp6E', hsRE3, K])
      (by funext r; rfl)
  let p12 := p11.setReg 3 (2 ^ rStar)
  have hC12 : Eval .crew w (.setReg 3 (.reg 12)) p11 p12 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by
      simp [p11, p10, p9, p8, p7, hp6E', hsRE12]; omega))
      (by simp [p11, p10, p9, p8, p7, hp6E', hsRE12])
      (by funext r; rfl)
  let p13 := p12.setReg 4 (max (2 ^ kStar) (2 ^ rStar))
  have hC13 : Eval .crew w (.setReg 4 (.reg 14)) p12 p13 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_reg (by
        simp only [p12, p11, p10, p9, p8, p7, PRAMState.setReg_env,
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 3),
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 5),
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 2),
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 1),
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 6),
            Function.update_of_ne (by decide : (14 : ℕ) ≠ 0), hp6E', hsRE14]
        have : max (2 ^ kStar) (2 ^ rStar) < 2 ^ K := max_lt hPowKStar hPowRStar; omega))
      (by simp [p12, p11, p10, p9, p8, p7, hp6E', hsRE14])
      (by funext r; rfl)
  have hp13A : p13.arrEnv 0 = s6.arrEnv 4 ∧ p13.arrEnv 1 = s6.arrEnv 5 ∧
      p13.arrEnv 2 = s6.arrEnv 6 ∧ p13.arrEnv 3 = s6.arrEnv 7 ∧
      p13.arrEnv 4 = sF.arrEnv 8 ∧ p13.arrEnv 5 = sR.arrEnv 12 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change p6.arrEnv 0 = _
      rw [hp6AO 0 (by omega), hp5AO 0 (by omega), hp4AO 0 (by omega), hp3AO 0 (by omega),
        hp2AO 0 (by omega), hp1A, hsRArr 4 (by decide), hsFArr 4 (by decide)]
    · change p6.arrEnv 1 = _
      rw [hp6AO 1 (by omega), hp5AO 1 (by omega), hp4AO 1 (by omega), hp3AO 1 (by omega),
        hp2A, hp1AO 5 (by omega), hsRArr 5 (by decide), hsFArr 5 (by decide)]
    · change p6.arrEnv 2 = _
      rw [hp6AO 2 (by omega), hp5AO 2 (by omega), hp4AO 2 (by omega), hp3A,
        hp2AO 6 (by omega), hp1AO 6 (by omega), hsRArr 6 (by decide), hsFArr 6 (by decide)]
    · change p6.arrEnv 3 = _
      rw [hp6AO 3 (by omega), hp5AO 3 (by omega), hp4A, hp3AO 7 (by omega),
        hp2AO 7 (by omega), hp1AO 7 (by omega), hsRArr 7 (by decide), hsFArr 7 (by decide)]
    · change p6.arrEnv 4 = _
      rw [hp6AO 4 (by omega), hp5A, hp4AO 8 (by omega), hp3AO 8 (by omega),
        hp2AO 8 (by omega), hp1AO 8 (by omega), hsRArr 8 (by decide)]
    · change p6.arrEnv 5 = _
      rw [hp6A, hp5AO 12 (by omega), hp4AO 12 (by omega), hp3AO 12 (by omega),
        hp2AO 12 (by omega), hp1AO 12 (by omega)]
  obtain ⟨Rc2, Tc2, hCc2⟩ : ∃ R T, Eval .crew w
      (.seq (.setReg 0 (.reg 6)) (.seq (.setReg 6 (.reg 1)) (.seq (.setReg 1 (.reg 11))
        (.seq (.setReg 2 (.reg 7)) (.seq (.setReg 5 (.reg 3))
          (.seq (.setReg 3 (.reg 12)) (.setReg 4 (.reg 14)))))))) p6 p13 7 7 R T :=
    ⟨_, _, Eval.seq hC7 (Eval.seq hC8 (Eval.seq hC9
      (Eval.seq hC10 (Eval.seq hC11 (Eval.seq hC12 hC13)))))⟩
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISBucketSelectProg s p13 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3
      (Eval.seq hC1 (Eval.seq hC2 (Eval.seq hC3
        (Eval.seq hC4 (Eval.seq hC5 (Eval.seq hC6 hCc2))))))))⟩
  have hM6 : ∀ r ∈ [4, 5, 6, 7], ∀ j, p13.mem (s6.arrEnv r) j = s6.mem (s6.arrEnv r) j :=
    fun r hr j ↦ by
      change p6.mem (s6.arrEnv r) j = _
      rw [hp6M']
      have hrF : r ∈ [0, 1, 4, 5, 6, 7, 8] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
      have hNA : ¬ AllocUnder sF.scope sF.nextArr (s6.arrEnv r) := by
        rw [← hsFArr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega)]
        exact hsFNA r hrF
      exact (hsRPresF _ j hNA).trans (hsFPres6 _ j (hs6NA r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega)))
  refine ⟨p13, _, _, Rall, Tall, kStar, rStar, hAll,
    by change p6.scope = s.scope; rw [hp6Sc']; exact hsRSc,
    by change s.nextArr < p6.nextArr; rw [hp6Nx']; omega,
    by simp [p13, p12, p11, p10, p9, p8, p7],
    by simp [p13, p12, p11, p10, p9, p8, p7],
    by simp [p13, p12, p11, p10, p9, p8, p7],
    by simp [p13, p12, p11, p10, p9, p8, p7],
    by simp [p13],
    by simp [p13, p12, p11],
    by simp [p13, p12, p11, p10, p9, p8],
    hkStar, hrStar, hkMax, hrMax,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hp13A.1]; exact (hs6Alloc 4 (by decide)).1
      · rw [hp13A.2.1]; exact (hs6Alloc 5 (by decide)).1
      · rw [hp13A.2.2.1]; exact (hs6Alloc 6 (by decide)).1
      · rw [hp13A.2.2.2.1]; exact (hs6Alloc 7 (by decide)).1
      · rw [hp13A.2.2.2.2.1]; exact hs6Sc ▸ AllocUnder.mono (by omega) hsFA8Alloc
      · rw [hp13A.2.2.2.2.2]; exact hsFSc ▸ AllocUnder.mono (by omega) hsRA12Alloc,
    fun aid j hNA ↦ by change p6.mem aid j = _; rw [hp6M']; exact hsRPres0 aid j hNA,
    fun v j h1 h2 ↦ by rw [hp13A.1, hM6 4 (by decide)]; exact hs6Own v j h1 h2,
    fun v ↦ by rw [hp13A.2.1, hM6 5 (by decide)]; exact hs6Deg v,
    fun v j h1 h2 ↦ by rw [hp13A.2.2.1, hM6 6 (by decide)]; exact hs6Ori v j h1 h2,
    fun v j h1 h2 ↦ by rw [hp13A.2.2.2.1, hM6 7 (by decide)]; exact hs6RevOri v j h1 h2,
    fun v ↦ by
      rw [hp13A.2.2.2.2.1]; change p6.mem (sF.arrEnv 8) v.1 = _
      rw [hp6M', hsRPresF _ v.1 (hsFNA 8 (by decide))]; exact hsFInS v,
    fun w ↦ by
      rw [hp13A.2.2.2.2.2]; change p6.mem (sR.arrEnv 12) w.1 = _; rw [hp6M']; exact hsRInT w,
    ?_, ?_⟩
  · change W1 ≤ 1500 * (n_r + 2 * m_r + 2) at hW1
    have hW2' : W2 ≤ 1000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by
      simpa only [mul_assoc] using (hW2 : W2 ≤ 1000 * (n_r + 2 * m_r + 2) * (K + 1))
    have hW3' : W3 ≤ 1000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by
      simpa only [mul_assoc] using (hW3 : W3 ≤ 1000 * (n_r + 2 * m_r + 2) * (K + 1))
    have hEq := mul_assoc 4000 (n_r + 2 * m_r + 2) (K + 1)
    have hBase : n_r + 2 * m_r + 2 ≤ (n_r + 2 * m_r + 2) * (K + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · change D1 ≤ 1100 * (K + 1) + 700 at hD1
    change D2 ≤ 500 * (K + 1) ^ 2 + 100 at hD2
    change D3 ≤ 800 * (K + 1) ^ 2 + 500 at hD3
    have hK1 : K + 1 ≤ (K + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega

end Papers.arxiv_2608_08296
