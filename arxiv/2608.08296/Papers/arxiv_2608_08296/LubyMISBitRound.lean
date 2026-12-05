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

public import Papers.arxiv_2608_08296.PRAM
public import Papers.arxiv_2608_08296.LubyMISMath
public import Papers.arxiv_2608_08296.LubyMISBucketArrays
public import Papers.arxiv_2608_08296.LubyMISRuns
public import Papers.arxiv_2608_08296.LubyMISBitFind
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Single Halving Round for Parallel Deterministic MIS

This module implements one derandomized halving iteration `U → U'` of the MIS sampling
potential `Φ_j(U)` from `LubyMISMath.lean` (`misPhi_halving_step`) on a strict CREW PRAM:
1. Compute a valid parity vector `p : Fin n_r → {0, 1}` via `lubyMISFindParityProg`.
2. Filter the active subset and its edge arrays `(E_ST, E_SS)` onto both halves `U_0` and `U_1`
   via `lubyMISFilterHalfProg`.
3. Evaluate `Q(U_b)` and `E(U_b)` for both `b ∈ {0, 1}` via `lubyMISQOnlyProg` and
   `lubyMISEOnlyProg`.
4. Compare `Φ_{j+1}(U_0)` vs `Φ_{j+1}(U_1)` in pure `ℕ` using
   `16·M·A_0 + 8·2^j·(Q_1 + E_1) < 16·M·A_1 + 8·2^j·(Q_0 + E_0)` and output the winning half `U'`,
   guaranteeing `Φ_j(U) ≤ 2 · Φ_{j+1}(U')`.
-/

namespace Papers.arxiv_2608_08296

public section

private lemma misQ_le_sq_of_sortedST {n_r lenST : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T U : Finset (Fin n_r)} {mem : Mem} {estW estV : ArrId}
    (hST : MISSortedST H T U lenST mem estW estV) :
    misQ H T U ≤ lenST * lenST := by
  have hA : misA H T U = lenST := hST.len_eq_misA.symm
  calc misQ H T U
      ≤ ∑ w' ∈ T, misInDeg H U w' * misInDeg H U w' :=
        Finset.sum_le_sum fun w' _ ↦
          le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    _ ≤ ∑ w' ∈ T, misInDeg H U w' * lenST := Finset.sum_le_sum fun w' hw' ↦
        Nat.mul_le_mul_left _ (hA ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hw')
    _ = misA H T U * lenST := by rw [← Finset.sum_mul]; rfl
    _ = lenST * lenST := by rw [hA]

private lemma misE_le_mul_of_directedSS {n_r lenSS : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T U : Finset (Fin n_r)} {mem : Mem} {essV essU : ArrId}
    (hSS : MISDirectedSS H U lenSS mem essV essU) :
    misE H T U ≤ n_r * lenSS := by
  have hOutLe : ∀ v : Fin n_r, misOutDegT H T v ≤ n_r := fun v ↦
    le_trans (Finset.card_le_univ _) (by simp)
  have hEq : misE H T U = ∑ v ∈ U, ∑ _u ∈ U.filter (H.Adj v), misOutDegT H T v := by
    simp only [misE_eq_sum, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hEq, ← hSS.sum_eq (fun v _ ↦ misOutDegT H T v)]
  calc ∑ i ∈ Finset.range lenSS, _
      ≤ ∑ _i ∈ Finset.range lenSS, n_r := Finset.sum_le_sum fun i _ ↦ by
          split_ifs with h
          · exact hOutLe ⟨mem essV i, h.1⟩
          · omega
    _ = lenSS * n_r := by simp
    _ = n_r * lenSS := mul_comm _ _

private def lubyMISHalveChooseProg : PRAMProg :=
  .ifNz
    (.lt
      (.add (.mul (.mul (.const 16) (.reg 1)) (.reg 6))
        (.mul (.mul (.const 8) (.reg 2)) (.add (.reg 12) (.reg 13))))
      (.add (.mul (.mul (.const 16) (.reg 1)) (.reg 8))
        (.mul (.mul (.const 8) (.reg 2)) (.add (.reg 10) (.reg 11)))))
    (.seq (.setReg 0 (.reg 8)) <|
     .seq (.setReg 1 (.reg 9)) <|
     .seq (.copyArrReg 0 12) <|
     .seq (.copyArrReg 1 13) <|
     .seq (.copyArrReg 2 14) <|
     .seq (.copyArrReg 3 15) <|
     .copyArrReg 4 16)
    (.seq (.setReg 0 (.reg 6)) <|
     .seq (.setReg 1 (.reg 7)) <|
     .seq (.copyArrReg 0 7) <|
     .seq (.copyArrReg 1 8) <|
     .seq (.copyArrReg 2 9) <|
     .seq (.copyArrReg 3 10) <|
     .copyArrReg 4 11)

private lemma eval_lubyMISHalveChooseProg {w n_r M j lenST lenSS A0 lenSS0 A1 lenSS1 : ℕ}
    {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj] {T U U0 U1 : Finset (Fin n_r)}
    {s7 : PRAMState} {sc0 : List ℕ} {nx0 : ℕ}
    (hw : 4 ≤ w)
    (hBound : 16 * M * lenST + 8 * 2 ^ j * (lenST * lenST + n_r * lenSS) +
      16 * (n_r + M + 2 ^ j + lenST + lenSS + 2) < 2 ^ w)
    (hSub0 : U0 ⊆ U) (hSub1 : U1 ⊆ U)
    (hA0Le : A0 ≤ lenST) (hSS0Le : lenSS0 ≤ lenSS)
    (hA1Le : A1 ≤ lenST) (hSS1Le : lenSS1 ≤ lenSS)
    (hA0Sq : A0 * A0 ≤ lenST * lenST) (hA1Sq : A1 * A1 ≤ lenST * lenST)
    (hS0Mul : n_r * lenSS0 ≤ n_r * lenSS) (hS1Mul : n_r * lenSS1 ≤ n_r * lenSS)
    (hHalfStep : misPhi H T M j U ≤ misPhi H T M (j + 1) U0 + misPhi H T M (j + 1) U1)
    (hs7E : s7.env 1 = M ∧ s7.env 2 = 2 ^ j ∧ s7.env 6 = A0 ∧ s7.env 7 = lenSS0 ∧
      s7.env 8 = A1 ∧ s7.env 9 = lenSS1 ∧ s7.env 10 = misQ H T U0 ∧ s7.env 11 = misE H T U0 ∧
      s7.env 12 = misQ H T U1 ∧ s7.env 13 = misE H T U1)
    (hAl0 : ∀ q ∈ [7, 8, 9, 10, 11], AllocUnder sc0 nx0 (s7.arrEnv q))
    (hAl1 : ∀ q ∈ [12, 13, 14, 15, 16], AllocUnder sc0 nx0 (s7.arrEnv q))
    (hInU0 : ∀ v : Fin n_r, s7.mem (s7.arrEnv 7) v.1 = if v ∈ U0 then 1 else 0)
    (hST0 : MISSortedST H T U0 A0 s7.mem (s7.arrEnv 8) (s7.arrEnv 9))
    (hSS0 : MISDirectedSS H U0 lenSS0 s7.mem (s7.arrEnv 10) (s7.arrEnv 11))
    (hInU1 : ∀ v : Fin n_r, s7.mem (s7.arrEnv 12) v.1 = if v ∈ U1 then 1 else 0)
    (hST1 : MISSortedST H T U1 A1 s7.mem (s7.arrEnv 13) (s7.arrEnv 14))
    (hSS1 : MISDirectedSS H U1 lenSS1 s7.mem (s7.arrEnv 15) (s7.arrEnv 16)) :
    ∃ s8 W8 D8 R8 T8, ∃ (U' : Finset (Fin n_r)) (lenST' lenSS' : ℕ),
      Eval .crew w lubyMISHalveChooseProg s7 s8 W8 D8 R8 T8 ∧
      s8.scope = s7.scope ∧ s8.nextArr = s7.nextArr ∧ s8.mem = s7.mem ∧
      U' ⊆ U ∧ s8.env 0 = lenST' ∧ s8.env 1 = lenSS' ∧
      lenST' ≤ lenST ∧ lenSS' ≤ lenSS ∧
      (∀ q ∈ [0, 1, 2, 3, 4], AllocUnder sc0 nx0 (s8.arrEnv q)) ∧
      (∀ v : Fin n_r, s8.mem (s8.arrEnv 0) v.1 = if v ∈ U' then 1 else 0) ∧
      MISSortedST H T U' lenST' s8.mem (s8.arrEnv 1) (s8.arrEnv 2) ∧
      MISDirectedSS H U' lenSS' s8.mem (s8.arrEnv 3) (s8.arrEnv 4) ∧
      misPhi H T M j U ≤ 2 * misPhi H T M (j + 1) U' ∧
      W8 ≤ 50 ∧ D8 ≤ 50 := by
  have hQ0Le : misQ H T U0 ≤ lenST * lenST := le_trans (misQ_le_sq_of_sortedST hST0) hA0Sq
  have hQ1Le : misQ H T U1 ≤ lenST * lenST := le_trans (misQ_le_sq_of_sortedST hST1) hA1Sq
  have hE0Le : misE H T U0 ≤ n_r * lenSS := le_trans (misE_le_mul_of_directedSS hSS0) hS0Mul
  have hE1Le : misE H T U1 ≤ n_r * lenSS := le_trans (misE_le_mul_of_directedSS hSS1) hS1Mul
  have hM0 : 16 * M * A0 ≤ 16 * M * lenST := Nat.mul_le_mul_left _ hA0Le
  have hM1 : 16 * M * A1 ≤ 16 * M * lenST := Nat.mul_le_mul_left _ hA1Le
  have hP0 : 8 * 2 ^ j * (misQ H T U0 + misE H T U0) ≤
      8 * 2 ^ j * (lenST * lenST + n_r * lenSS) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add hQ0Le hE0Le)
  have hP1 : 8 * 2 ^ j * (misQ H T U1 + misE H T U1) ≤
      8 * 2 ^ j * (lenST * lenST + n_r * lenSS) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add hQ1Le hE1Le)
  have h2jPos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2w : 16 ≤ 2 ^ w := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hQLt : lenST * lenST + n_r * lenSS ≤ 8 * 2 ^ j * (lenST * lenST + n_r * lenSS) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hLhsFit : (WExpr.add (.mul (.mul (.const 16) (.reg 1)) (.reg 6))
      (.mul (.mul (.const 8) (.reg 2)) (.add (.reg 12) (.reg 13)))).Fits w
      s7.mem s7.arrEnv s7.env :=
    WExpr.fits_add
      (WExpr.fits_mul
        (WExpr.fits_mul (WExpr.fits_const (c := 16) (by omega))
          (WExpr.fits_reg (by rw [hs7E.1]; omega)) (by simp [hs7E.1]; omega))
        (WExpr.fits_reg (by rw [hs7E.2.2.1]; omega))
        (by simp [hs7E.1, hs7E.2.2.1]; omega))
      (WExpr.fits_mul
        (WExpr.fits_mul (WExpr.fits_const (c := 8) (by omega))
          (WExpr.fits_reg (by rw [hs7E.2.1]; omega)) (by simp [hs7E.2.1]; omega))
        (WExpr.fits_add (WExpr.fits_reg (by rw [hs7E.2.2.2.2.2.2.2.2.1]; omega))
          (WExpr.fits_reg (by rw [hs7E.2.2.2.2.2.2.2.2.2]; omega))
          (by simp [hs7E.2.2.2.2.2.2.2.2.1, hs7E.2.2.2.2.2.2.2.2.2]; omega))
        (by simp [hs7E.2.1, hs7E.2.2.2.2.2.2.2.2.1, hs7E.2.2.2.2.2.2.2.2.2]; omega))
      (by simp [hs7E.1, hs7E.2.1, hs7E.2.2.1, hs7E.2.2.2.2.2.2.2.2.1,
          hs7E.2.2.2.2.2.2.2.2.2]; omega)
  have hRhsFit : (WExpr.add (.mul (.mul (.const 16) (.reg 1)) (.reg 8))
      (.mul (.mul (.const 8) (.reg 2)) (.add (.reg 10) (.reg 11)))).Fits w
      s7.mem s7.arrEnv s7.env :=
    WExpr.fits_add
      (WExpr.fits_mul
        (WExpr.fits_mul (WExpr.fits_const (c := 16) (by omega))
          (WExpr.fits_reg (by rw [hs7E.1]; omega)) (by simp [hs7E.1]; omega))
        (WExpr.fits_reg (by rw [hs7E.2.2.2.2.1]; omega))
        (by simp [hs7E.1, hs7E.2.2.2.2.1]; omega))
      (WExpr.fits_mul
        (WExpr.fits_mul (WExpr.fits_const (c := 8) (by omega))
          (WExpr.fits_reg (by rw [hs7E.2.1]; omega)) (by simp [hs7E.2.1]; omega))
        (WExpr.fits_add (WExpr.fits_reg (by rw [hs7E.2.2.2.2.2.2.1]; omega))
          (WExpr.fits_reg (by rw [hs7E.2.2.2.2.2.2.2.1]; omega))
          (by simp [hs7E.2.2.2.2.2.2.1, hs7E.2.2.2.2.2.2.2.1]; omega))
        (by simp [hs7E.2.1, hs7E.2.2.2.2.2.2.1, hs7E.2.2.2.2.2.2.2.1]; omega))
      (by simp [hs7E.1, hs7E.2.1, hs7E.2.2.2.2.1, hs7E.2.2.2.2.2.2.1, hs7E.2.2.2.2.2.2.2.1]; omega)
  have hCondFit := WExpr.fits_lt (by omega) hLhsFit hRhsFit
  have hA0Eq : A0 = misA H T U0 := hST0.len_eq_misA
  have hA1Eq : A1 = misA H T U1 := hST1.len_eq_misA
  let pThen : PRAMProg :=
    .seq (.setReg 0 (.reg 8)) <| .seq (.setReg 1 (.reg 9)) <|
    .seq (.copyArrReg 0 12) <| .seq (.copyArrReg 1 13) <|
    .seq (.copyArrReg 2 14) <| .seq (.copyArrReg 3 15) <| .copyArrReg 4 16
  let pElse : PRAMProg :=
    .seq (.setReg 0 (.reg 6)) <| .seq (.setReg 1 (.reg 7)) <|
    .seq (.copyArrReg 0 7) <| .seq (.copyArrReg 1 8) <|
    .seq (.copyArrReg 2 9) <| .seq (.copyArrReg 3 10) <| .copyArrReg 4 11
  have hCopyArr : ∀ (dst src : ℕ) (st : PRAMState),
      ∃ st', Eval .crew w (.copyArrReg dst src) st st' 1 1 (fun _ ↦ False) (fun _ ↦ False) ∧
        st'.mem = st.mem ∧ st'.env = st.env ∧ st'.scope = st.scope ∧
        st'.nextArr = st.nextArr ∧ st'.arrEnv dst = st.arrEnv src ∧
        ∀ q, q ≠ dst → st'.arrEnv q = st.arrEnv q := fun dst src st ↦
    ⟨st.setArr dst (st.arrEnv src), Eval.copyArrReg dst src st, rfl, rfl, rfl, rfl,
      by simp, fun q hq ↦ by simp [hq]⟩
  by_cases hLt : 16 * M * A0 + 8 * 2 ^ j * (misQ H T U1 + misE H T U1) <
      16 * M * A1 + 8 * 2 ^ j * (misQ H T U0 + misE H T U0)
  · let t1 := s7.setReg 0 A1
    have hT1 : Eval .crew w (.setReg 0 (.reg 8)) s7 t1 1 1 _ _ :=
      Eval.setReg_eq (WExpr.fits_reg (by rw [hs7E.2.2.2.2.1]; omega))
        hs7E.2.2.2.2.1 (by funext q; rfl)
    let t2 := t1.setReg 1 lenSS1
    have hT2 : Eval .crew w (.setReg 1 (.reg 9)) t1 t2 1 1 _ _ :=
      Eval.setReg_eq (WExpr.fits_reg (by simp [t1, hs7E.2.2.2.2.2.1]; omega))
        (by simp [t1, hs7E.2.2.2.2.2.1]) (by funext q; rfl)
    have ht2A : ∀ q, t2.arrEnv q = s7.arrEnv q := fun _ ↦ rfl
    rcases hCopyArr 0 12 t2 with ⟨t3, hT3, ht3M, ht3E, ht3Sc, ht3Nx, ht3A0, ht3Ao⟩
    rcases hCopyArr 1 13 t3 with ⟨t4, hT4, ht4M, ht4E, ht4Sc, ht4Nx, ht4A1, ht4Ao⟩
    rcases hCopyArr 2 14 t4 with ⟨t5, hT5, ht5M, ht5E, ht5Sc, ht5Nx, ht5A2, ht5Ao⟩
    rcases hCopyArr 3 15 t5 with ⟨t6, hT6, ht6M, ht6E, ht6Sc, ht6Nx, ht6A3, ht6Ao⟩
    rcases hCopyArr 4 16 t6 with ⟨t7, hT7, ht7M, ht7E, ht7Sc, ht7Nx, ht7A4, ht7Ao⟩
    have hBr : Eval .crew w pThen s7 t7 _ _ _ _ :=
      Eval.seq hT1 (Eval.seq hT2 (Eval.seq hT3 (Eval.seq hT4
        (Eval.seq hT5 (Eval.seq hT6 hT7)))))
    have hIf : Eval .crew w lubyMISHalveChooseProg s7 t7 _ _ _ _ :=
      Eval.ifNz_true (mode := .crew) (pElse := pElse) hCondFit
        (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt,
            WordBinOp.eval_add, WordBinOp.eval_mul, hs7E.1, hs7E.2.1, hs7E.2.2.1, hs7E.2.2.2.2.1,
            hs7E.2.2.2.2.2.2.1, hs7E.2.2.2.2.2.2.2.1, hs7E.2.2.2.2.2.2.2.2.1,
            hs7E.2.2.2.2.2.2.2.2.2, hLt, ↓reduceIte]
            omega) hBr
    have ht7M' : t7.mem = s7.mem := by rw [ht7M, ht6M, ht5M, ht4M, ht3M]; rfl
    have ht7E' : t7.env = t2.env := by rw [ht7E, ht6E, ht5E, ht4E, ht3E]
    have ht7Sc' : t7.scope = s7.scope := by rw [ht7Sc, ht6Sc, ht5Sc, ht4Sc, ht3Sc]; rfl
    have ht7Nx' : t7.nextArr = s7.nextArr := by rw [ht7Nx, ht6Nx, ht5Nx, ht4Nx, ht3Nx]; rfl
    have ht7A : t7.arrEnv 0 = s7.arrEnv 12 ∧ t7.arrEnv 1 = s7.arrEnv 13 ∧
        t7.arrEnv 2 = s7.arrEnv 14 ∧ t7.arrEnv 3 = s7.arrEnv 15 ∧
        t7.arrEnv 4 = s7.arrEnv 16 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ht7Ao 0 (by omega), ht6Ao 0 (by omega), ht5Ao 0 (by omega), ht4Ao 0 (by omega),
          ht3A0, ht2A]
      · rw [ht7Ao 1 (by omega), ht6Ao 1 (by omega), ht5Ao 1 (by omega), ht4A1,
          ht3Ao 13 (by omega), ht2A]
      · rw [ht7Ao 2 (by omega), ht6Ao 2 (by omega), ht5A2, ht4Ao 14 (by omega),
          ht3Ao 14 (by omega), ht2A]
      · rw [ht7Ao 3 (by omega), ht6A3, ht5Ao 15 (by omega), ht4Ao 15 (by omega),
          ht3Ao 15 (by omega), ht2A]
      · rw [ht7A4, ht6Ao 16 (by omega), ht5Ao 16 (by omega), ht4Ao 16 (by omega),
          ht3Ao 16 (by omega), ht2A]
    have hPhi1 : misPhi H T M j U ≤ 2 * misPhi H T M (j + 1) U1 := by
      have hCmp : (16 * M * A0 + 8 * 2 ^ j * (misQ H T U1 + misE H T U1) : ℤ) <
          (16 * M * A1 + 8 * 2 ^ j * (misQ H T U0 + misE H T U0) : ℤ) := by exact_mod_cast hLt
      simp only [misPhi_eq, pow_succ] at hHalfStep ⊢
      rw [hA0Eq, hA1Eq] at hCmp
      have hEq1 : (4 * ((2 : ℤ) ^ j * 2) * ((misQ H T U0 : ℤ) + (misE H T U0 : ℤ))) =
          8 * (2 : ℤ) ^ j * ((misQ H T U0 : ℤ) + (misE H T U0 : ℤ)) := by ring
      have hEq2 : (4 * ((2 : ℤ) ^ j * 2) * ((misQ H T U1 : ℤ) + (misE H T U1 : ℤ))) =
          8 * (2 : ℤ) ^ j * ((misQ H T U1 : ℤ) + (misE H T U1 : ℤ)) := by ring
      linarith only [hHalfStep, hCmp, hEq1, hEq2]
    refine ⟨t7, _, _, _, _, U1, A1, lenSS1, hIf, ht7Sc', ht7Nx', ht7M', hSub1,
      by rw [ht7E']; simp [t2, t1],
      by rw [ht7E']; simp [t2, t1],
      hA1Le, hSS1Le,
      fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · rw [ht7A.1]; exact hAl1 12 (by decide)
        · rw [ht7A.2.1]; exact hAl1 13 (by decide)
        · rw [ht7A.2.2.1]; exact hAl1 14 (by decide)
        · rw [ht7A.2.2.2.1]; exact hAl1 15 (by decide)
        · rw [ht7A.2.2.2.2]; exact hAl1 16 (by decide),
      fun v ↦ by rw [ht7M', ht7A.1]; exact hInU1 v,
      by rw [ht7M', ht7A.2.1, ht7A.2.2.1]; exact hST1,
      by rw [ht7M', ht7A.2.2.2.1, ht7A.2.2.2.2]; exact hSS1,
      hPhi1,
      by simp,
      by simp⟩
  · let t1 := s7.setReg 0 A0
    have hT1 : Eval .crew w (.setReg 0 (.reg 6)) s7 t1 1 1 _ _ :=
      Eval.setReg_eq (WExpr.fits_reg (by rw [hs7E.2.2.1]; omega)) hs7E.2.2.1 (by funext q; rfl)
    let t2 := t1.setReg 1 lenSS0
    have hT2 : Eval .crew w (.setReg 1 (.reg 7)) t1 t2 1 1 _ _ :=
      Eval.setReg_eq (WExpr.fits_reg (by simp [t1, hs7E.2.2.2.1]; omega))
        (by simp [t1, hs7E.2.2.2.1]) (by funext q; rfl)
    have ht2A : ∀ q, t2.arrEnv q = s7.arrEnv q := fun _ ↦ rfl
    rcases hCopyArr 0 7 t2 with ⟨t3, hT3, ht3M, ht3E, ht3Sc, ht3Nx, ht3A0, ht3Ao⟩
    rcases hCopyArr 1 8 t3 with ⟨t4, hT4, ht4M, ht4E, ht4Sc, ht4Nx, ht4A1, ht4Ao⟩
    rcases hCopyArr 2 9 t4 with ⟨t5, hT5, ht5M, ht5E, ht5Sc, ht5Nx, ht5A2, ht5Ao⟩
    rcases hCopyArr 3 10 t5 with ⟨t6, hT6, ht6M, ht6E, ht6Sc, ht6Nx, ht6A3, ht6Ao⟩
    rcases hCopyArr 4 11 t6 with ⟨t7, hT7, ht7M, ht7E, ht7Sc, ht7Nx, ht7A4, ht7Ao⟩
    have hBr : Eval .crew w pElse s7 t7 _ _ _ _ :=
      Eval.seq hT1 (Eval.seq hT2 (Eval.seq hT3 (Eval.seq hT4
        (Eval.seq hT5 (Eval.seq hT6 hT7)))))
    have hIf : Eval .crew w lubyMISHalveChooseProg s7 t7 _ _ _ _ :=
      Eval.ifNz_false (mode := .crew) (pThen := pThen) hCondFit
        (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt,
            WordBinOp.eval_add, WordBinOp.eval_mul, hs7E.1, hs7E.2.1, hs7E.2.2.1, hs7E.2.2.2.2.1,
            hs7E.2.2.2.2.2.2.1, hs7E.2.2.2.2.2.2.2.1, hs7E.2.2.2.2.2.2.2.2.1,
            hs7E.2.2.2.2.2.2.2.2.2, hLt, ↓reduceIte]) hBr
    have ht7M' : t7.mem = s7.mem := by rw [ht7M, ht6M, ht5M, ht4M, ht3M]; rfl
    have ht7E' : t7.env = t2.env := by rw [ht7E, ht6E, ht5E, ht4E, ht3E]
    have ht7Sc' : t7.scope = s7.scope := by rw [ht7Sc, ht6Sc, ht5Sc, ht4Sc, ht3Sc]; rfl
    have ht7Nx' : t7.nextArr = s7.nextArr := by rw [ht7Nx, ht6Nx, ht5Nx, ht4Nx, ht3Nx]; rfl
    have ht7A : t7.arrEnv 0 = s7.arrEnv 7 ∧ t7.arrEnv 1 = s7.arrEnv 8 ∧
        t7.arrEnv 2 = s7.arrEnv 9 ∧ t7.arrEnv 3 = s7.arrEnv 10 ∧
        t7.arrEnv 4 = s7.arrEnv 11 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ht7Ao 0 (by omega), ht6Ao 0 (by omega), ht5Ao 0 (by omega), ht4Ao 0 (by omega),
          ht3A0, ht2A]
      · rw [ht7Ao 1 (by omega), ht6Ao 1 (by omega), ht5Ao 1 (by omega), ht4A1,
          ht3Ao 8 (by omega), ht2A]
      · rw [ht7Ao 2 (by omega), ht6Ao 2 (by omega), ht5A2, ht4Ao 9 (by omega),
          ht3Ao 9 (by omega), ht2A]
      · rw [ht7Ao 3 (by omega), ht6A3, ht5Ao 10 (by omega), ht4Ao 10 (by omega),
          ht3Ao 10 (by omega), ht2A]
      · rw [ht7A4, ht6Ao 11 (by omega), ht5Ao 11 (by omega), ht4Ao 11 (by omega),
          ht3Ao 11 (by omega), ht2A]
    have hPhi0 : misPhi H T M j U ≤ 2 * misPhi H T M (j + 1) U0 := by
      have hGe : 16 * M * A1 + 8 * 2 ^ j * (misQ H T U0 + misE H T U0) ≤
          16 * M * A0 + 8 * 2 ^ j * (misQ H T U1 + misE H T U1) := Nat.le_of_not_lt hLt
      have hCmp : (16 * M * A1 + 8 * 2 ^ j * (misQ H T U0 + misE H T U0) : ℤ) ≤
          (16 * M * A0 + 8 * 2 ^ j * (misQ H T U1 + misE H T U1) : ℤ) := by exact_mod_cast hGe
      simp only [misPhi_eq, pow_succ] at hHalfStep ⊢
      rw [hA0Eq, hA1Eq] at hCmp
      have hEq1 : (4 * ((2 : ℤ) ^ j * 2) * ((misQ H T U0 : ℤ) + (misE H T U0 : ℤ))) =
          8 * (2 : ℤ) ^ j * ((misQ H T U0 : ℤ) + (misE H T U0 : ℤ)) := by ring
      have hEq2 : (4 * ((2 : ℤ) ^ j * 2) * ((misQ H T U1 : ℤ) + (misE H T U1 : ℤ))) =
          8 * (2 : ℤ) ^ j * ((misQ H T U1 : ℤ) + (misE H T U1 : ℤ)) := by ring
      linarith only [hHalfStep, hCmp, hEq1, hEq2]
    refine ⟨t7, _, _, _, _, U0, A0, lenSS0, hIf, ht7Sc', ht7Nx', ht7M', hSub0,
      by rw [ht7E']; simp [t2, t1],
      by rw [ht7E']; simp [t2, t1],
      hA0Le, hSS0Le,
      fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · rw [ht7A.1]; exact hAl0 7 (by decide)
        · rw [ht7A.2.1]; exact hAl0 8 (by decide)
        · rw [ht7A.2.2.1]; exact hAl0 9 (by decide)
        · rw [ht7A.2.2.2.1]; exact hAl0 10 (by decide)
        · rw [ht7A.2.2.2.2]; exact hAl0 11 (by decide),
      fun v ↦ by rw [ht7M', ht7A.1]; exact hInU0 v,
      by rw [ht7M', ht7A.2.1, ht7A.2.2.1]; exact hST0,
      by rw [ht7M', ht7A.2.2.2.1, ht7A.2.2.2.2]; exact hSS0,
      hPhi0,
      by simp,
      by simp⟩

/-- Strict-CREW single halving round `U → U'` preserving `Φ_j(U) ≤ 2 · Φ_{j+1}(U')`.
Inputs: `env 0 = n_r`, `env 1 = M`, `env 2 = 2^j`, `env 3 = B`, `env 4 = lenST`, `env 5 = lenSS`,
`arr 0 = inU`, `arr 1 = estW`, `arr 2 = estV`, `arr 3 = essV`, `arr 4 = essU`, `arr 5 = outDegT`.
Outputs: `env 0 = lenST'`, `env 1 = lenSS'`,
`arr 0..4 = [inU', estW', estV', essV', essU']`. -/
def lubyMISHalveProg : PRAMProg :=
  .seq (.call [.reg 0, .reg 4, .reg 5, .reg 3] [1, 2, 3, 4, 5] [] [6] lubyMISFindParityProg) <|
  .seq (.call [.reg 0, .reg 4, .reg 5, .const 0] [0, 1, 2, 3, 4, 6]
    [6, 7] [7, 8, 9, 10, 11] lubyMISFilterHalfProg) <|
  .seq (.call [.reg 0, .reg 4, .reg 5, .const 1] [0, 1, 2, 3, 4, 6]
    [8, 9] [12, 13, 14, 15, 16] lubyMISFilterHalfProg) <|
  .seq (.call [.reg 6] [8] [10] [] lubyMISQOnlyProg) <|
  .seq (.call [.reg 7] [10, 5] [11] [] lubyMISEOnlyProg) <|
  .seq (.call [.reg 8] [13] [12] [] lubyMISQOnlyProg) <|
  .seq (.call [.reg 9] [15, 5] [13] [] lubyMISEOnlyProg) <|
  lubyMISHalveChooseProg

/-- Exact strict-CREW specification of `lubyMISHalveProg`. -/
theorem eval_lubyMISHalveProg {w n_r M j B lenST lenSS : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {T U : Finset (Fin n_r)} {s : PRAMState}
    (hw : 4 ≤ w) (hB : n_r ≤ 2 ^ B)
    (hBound : 16 * M * lenST + 8 * 2 ^ j * (lenST * lenST + n_r * lenSS) +
      lenST * lenST + 4 * n_r * lenSS + (n_r + 1) * (n_r + 1) + 2 ^ B +
      16 * (n_r + M + 2 ^ j + lenST + lenSS + B + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = M) (he2 : s.env 2 = 2 ^ j)
    (he3 : s.env 3 = B) (he4 : s.env 4 = lenST) (he5 : s.env 5 = lenSS)
    (hFresh : ∀ q ∈ [0, 1, 2, 3, 4, 5], ¬ AllocUnder s.scope s.nextArr (s.arrEnv q))
    (hInU : ∀ v : Fin n_r, s.mem (s.arrEnv 0) v.1 = if v ∈ U then 1 else 0)
    (hST : MISSortedST H T U lenST s.mem (s.arrEnv 1) (s.arrEnv 2))
    (hSS : MISDirectedSS H U lenSS s.mem (s.arrEnv 3) (s.arrEnv 4))
    (hOutDeg : ∀ v : Fin n_r, s.mem (s.arrEnv 5) v.1 = misOutDegT H T v) :
    ∃ s' W D R T_set, ∃ (U' : Finset (Fin n_r)) (lenST' lenSS' : ℕ),
      Eval .crew w lubyMISHalveProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      U' ⊆ U ∧
      s'.env 0 = lenST' ∧ s'.env 1 = lenSS' ∧
      lenST' ≤ lenST ∧ lenSS' ≤ lenSS ∧
      (∀ q ∈ [0, 1, 2, 3, 4], AllocUnder s.scope s.nextArr (s'.arrEnv q)) ∧
      (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid idx = s.mem aid idx) ∧
      (∀ v : Fin n_r, s'.mem (s'.arrEnv 0) v.1 = if v ∈ U' then 1 else 0) ∧
      MISSortedST H T U' lenST' s'.mem (s'.arrEnv 1) (s'.arrEnv 2) ∧
      MISDirectedSS H U' lenSS' s'.mem (s'.arrEnv 3) (s'.arrEnv 4) ∧
      misPhi H T M j U ≤ 2 * misPhi H T M (j + 1) U' ∧
      W ≤ 11200 * (n_r + lenST + lenSS + 1) * (B + 1) ∧
      D ≤ 6000 * (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) + 1200 := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have h4n : 4 * n_r * lenSS = 4 * (n_r * lenSS) := by ring
  -- Step 1: `call lubyMISFindParityProg` → `arr 6 = pArr`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun q ↦
        ([WExpr.reg 0, .reg 4, .reg 5, .reg 3].map (WExpr.eval w s.mem s.arrEnv s.env)).getD q 0
      arrEnv := fun q ↦ s.arrEnv ([1, 2, 3, 4, 5].getD q 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  rcases eval_lubyMISFindParityProg (B := B) (T := T) (U := U) (s := sc1) hw (by omega)
      (by simp [sc1, he0]) (by simp [sc1, he4])
      (by simp [sc1, he5]) (by simp [sc1, he3])
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact fun hA ↦ hFresh 1 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hFresh 2 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hFresh 3 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hFresh 4 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hFresh 5 (by decide) (AllocUnder.of_child hA))
      hST hSS hOutDeg with
    ⟨sb1, W1, D1, _, _, p, hEb1, _, _, hsb1A0, hsb1Pres, hpVal, hp01, hScore, hW1, hD1⟩
  have hCall1 := Eval.call (mode := .crew) (w := w)
    (argExprs := [.reg 0, .reg 4, .reg 5, .reg 3]) (arrArgs := [1, 2, 3, 4, 5])
    (retRegs := []) (retArrs := [6]) (body := lubyMISFindParityProg) (s := s)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact WExpr.fits_reg (by rw [he0]; omega)
      · exact WExpr.fits_reg (by rw [he4]; omega)
      · exact WExpr.fits_reg (by rw [he5]; omega)
      · exact WExpr.fits_reg (by rw [he3]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [] ((List.range 0).map sb1.env)
      arrEnv := writeRegs s.arrEnv [6] ((List.range 1).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1Nx : s1.nextArr = s.nextArr + 1 := rfl
  have hs1Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid idx = s.mem aid idx :=
    fun aid idx hNA ↦ hsb1Pres aid idx fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs1A : ∀ q ∈ [0, 1, 2, 3, 4, 5], s1.arrEnv q = s.arrEnv q := fun q hq ↦ by
    have h6 : q ≠ 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    simp [s1, List.range_one, h6]
  have hs1M : ∀ q ∈ [0, 1, 2, 3, 4, 5], ∀ idx, s1.mem (s1.arrEnv q) idx = s.mem (s.arrEnv q) idx :=
    fun q hq idx ↦ by rw [hs1A q hq]; exact hs1Pres0 _ idx (hFresh q hq)
  have hs1NA : ∀ q ∈ [0, 1, 2, 3, 4, 5, 6], ¬ AllocUnder s1.scope s1.nextArr (s1.arrEnv q) :=
    fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs1A 0 (by decide)]; exact fun hA ↦ hFresh 0 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs1A 1 (by decide)]; exact fun hA ↦ hFresh 1 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs1A 2 (by decide)]; exact fun hA ↦ hFresh 2 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs1A 3 (by decide)]; exact fun hA ↦ hFresh 3 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs1A 4 (by decide)]; exact fun hA ↦ hFresh 4 (by decide) (AllocUnder.mono (by omega) hA)
      · rw [hs1A 5 (by decide)]; exact fun hA ↦ hFresh 5 (by decide) (AllocUnder.mono (by omega) hA)
      · have hA6 : s1.arrEnv 6 = sb1.arrEnv 0 := by simp [s1, List.range_one]
        rw [hA6]; exact not_allocUnder_succ_of_child hsb1A0
  have hs1ST : MISSortedST H T U lenST s1.mem (s1.arrEnv 1) (s1.arrEnv 2) :=
    ⟨fun i hi ↦ by rw [hs1M 1 (by decide), hs1M 2 (by decide)]; exact hST.1 i hi,
     fun i₁ i₂ h1 h2 ↦ by
       rw [hs1M 1 (by decide), hs1M 1 (by decide), hs1M 2 (by decide), hs1M 2 (by decide)]
       exact hST.2.1 i₁ i₂ h1 h2,
     fun w' hwT v' hvU hori ↦ by
       rcases hST.2.2 w' hwT v' hvU hori with ⟨i, hi, hw', hv'⟩
       exact ⟨i, hi, (hs1M 1 (by decide) i).trans hw', (hs1M 2 (by decide) i).trans hv'⟩⟩
  have hs1SS : MISDirectedSS H U lenSS s1.mem (s1.arrEnv 3) (s1.arrEnv 4) :=
    ⟨fun i hi ↦ by rw [hs1M 3 (by decide), hs1M 4 (by decide)]; exact hSS.1 i hi,
     fun i₁ i₂ h1 h2 hV hU ↦ by
       rw [hs1M 3 (by decide), hs1M 3 (by decide)] at hV
       rw [hs1M 4 (by decide), hs1M 4 (by decide)] at hU
       exact hSS.2.1 i₁ i₂ h1 h2 hV hU,
     fun v hvU u huU hadj ↦ by
       rcases hSS.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
       exact ⟨i, hi, (hs1M 3 (by decide) i).trans hv, (hs1M 4 (by decide) i).trans hu⟩⟩
  -- Step 2: `call lubyMISFilterHalfProg` for `bit = 0`
  let U0 := U.filter fun v ↦ p v = 0
  let U1 := U.filter fun v ↦ p v = 1
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun q ↦
        ([WExpr.reg 0, .reg 4, .reg 5, .const 0].map
          (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD q 0
      arrEnv := fun q ↦ s1.arrEnv ([0, 1, 2, 3, 4, 6].getD q 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  rcases eval_lubyMISFilterHalfProg (T := T) (U := U) (p := p) (bit := 0) (s := sc2) hw
      (by omega) (by omega)
      (by simp [sc2, s1, he0])
      (by simp [sc2, s1, he4])
      (by simp [sc2, s1, he5])
      (by simp [sc2])
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun hA ↦ hs1NA 0 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 1 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 2 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 3 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 4 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 6 (by decide) (AllocUnder.of_child hA))
      (fun v ↦ by change s1.mem (s1.arrEnv 0) v.1 = _; rw [hs1M 0 (by decide)]; exact hInU v)
      hs1ST hs1SS
      (fun v ↦ by
        change s1.mem (s1.arrEnv 6) v.1 = _
        have hA6 : s1.arrEnv 6 = sb1.arrEnv 0 := by simp [s1, List.range_one]
        rw [hA6]; exact hpVal v)
      hp01 with
    ⟨sb2, W2, D2, _, _, A0, lenSS0, hEb2, _, _, hsb2E0, hsb2E1, hA0Le, hSS0Le,
      hsb2Al, hsb2Pres, hsb2InU0, hsb2ST0, hsb2SS0, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w)
    (argExprs := [.reg 0, .reg 4, .reg 5, .const 0]) (arrArgs := [0, 1, 2, 3, 4, 6])
    (retRegs := [6, 7]) (retArrs := [7, 8, 9, 10, 11]) (body := lubyMISFilterHalfProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact WExpr.fits_reg (by simp [s1, he0]; omega)
      · exact WExpr.fits_reg (by simp [s1, he4]; omega)
      · exact WExpr.fits_reg (by simp [s1, he5]; omega)
      · exact WExpr.fits_const (c := 0) (by omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [6, 7] ((List.range 2).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [7, 8, 9, 10, 11] ((List.range 5).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Nx : s2.nextArr = s1.nextArr + 1 := rfl
  have hs2Pres1 :
      ∀ aid idx, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid idx = s1.mem aid idx :=
    fun aid idx hNA ↦ hsb2Pres aid idx fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs2A06 : ∀ q ∈ [0, 1, 2, 3, 4, 5, 6], s2.arrEnv q = s1.arrEnv q := fun q hq ↦ by
    have hgt : q < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    simp only [s2, writeRegs_cons, writeRegs_nil_left, List.range_succ, List.range_zero,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hs2M06 : ∀ q ∈ [0, 1, 2, 3, 4, 5, 6], ∀ idx,
      s2.mem (s2.arrEnv q) idx = s1.mem (s1.arrEnv q) idx := fun q hq idx ↦ by
    rw [hs2A06 q hq]; exact hs2Pres1 _ idx (hs1NA q hq)
  have hs2NA : ∀ q ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
      ¬ AllocUnder s2.scope s2.nextArr (s2.arrEnv q) := fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs2A06 0 (by decide)]; exact fun hA ↦ hs1NA 0 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs2A06 1 (by decide)]; exact fun hA ↦ hs1NA 1 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs2A06 2 (by decide)]; exact fun hA ↦ hs1NA 2 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs2A06 3 (by decide)]; exact fun hA ↦ hs1NA 3 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs2A06 4 (by decide)]; exact fun hA ↦ hs1NA 4 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs2A06 5 (by decide)]; exact fun hA ↦ hs1NA 5 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs2A06 6 (by decide)]; exact fun hA ↦ hs1NA 6 (by decide) (AllocUnder.mono (by omega) hA)
    · have hE : s2.arrEnv 7 = sb2.arrEnv 0 := by
        simp [s2, List.range_succ]
      rw [hE]; exact not_allocUnder_succ_of_child (hsb2Al 0 (by decide))
    · have hE : s2.arrEnv 8 = sb2.arrEnv 1 := by
        simp [s2, List.range_succ]
      rw [hE]; exact not_allocUnder_succ_of_child (hsb2Al 1 (by decide))
    · have hE : s2.arrEnv 9 = sb2.arrEnv 2 := by
        simp [s2, List.range_succ]
      rw [hE]; exact not_allocUnder_succ_of_child (hsb2Al 2 (by decide))
    · have hE : s2.arrEnv 10 = sb2.arrEnv 3 := by
        simp [s2, List.range_succ]
      rw [hE]; exact not_allocUnder_succ_of_child (hsb2Al 3 (by decide))
    · have hE : s2.arrEnv 11 = sb2.arrEnv 4 := by
        simp [s2, List.range_succ]
      rw [hE]; exact not_allocUnder_succ_of_child (hsb2Al 4 (by decide))
  -- Step 3: `call lubyMISFilterHalfProg` for `bit = 1`
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun q ↦
        ([WExpr.reg 0, .reg 4, .reg 5, .const 1].map
          (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD q 0
      arrEnv := fun q ↦ s2.arrEnv ([0, 1, 2, 3, 4, 6].getD q 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  rcases eval_lubyMISFilterHalfProg (H := H) (lenST := lenST) (lenSS := lenSS) (T := T) (U := U)
      (p := p) (bit := 1) (s := sc3) hw
      (by omega) (by omega)
      (by simp [sc3, s2, s1, List.range_succ, he0])
      (by simp [sc3, s2, s1, List.range_succ, he4])
      (by simp [sc3, s2, s1, List.range_succ, he5])
      (by simp [sc3])
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun hA ↦ hs2NA 0 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs2NA 1 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs2NA 2 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs2NA 3 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs2NA 4 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs2NA 6 (by decide) (AllocUnder.of_child hA))
      (fun v ↦ by
        change s2.mem (s2.arrEnv 0) v.1 = _
        rw [hs2M06 0 (by decide), hs1M 0 (by decide)]; exact hInU v)
      (⟨fun i hi ↦ by
          change ∃ w' v' : Fin n_r, s2.mem (s2.arrEnv 1) i = w'.1 ∧
            s2.mem (s2.arrEnv 2) i = v'.1 ∧ w' ∈ T ∧ v' ∈ U ∧ misEdgeLt H v' w'
          rw [hs2M06 1 (by decide), hs2M06 2 (by decide)]; exact hs1ST.1 i hi,
        fun i₁ i₂ h1 h2 ↦ by
          change s2.mem (s2.arrEnv 1) i₁ * n_r + s2.mem (s2.arrEnv 2) i₁ <
            s2.mem (s2.arrEnv 1) i₂ * n_r + s2.mem (s2.arrEnv 2) i₂
          rw [hs2M06 1 (by decide), hs2M06 1 (by decide),
            hs2M06 2 (by decide), hs2M06 2 (by decide)]
          exact hs1ST.2.1 i₁ i₂ h1 h2,
        fun w' hwT v' hvU hori ↦ by
          rcases hs1ST.2.2 w' hwT v' hvU hori with ⟨i, hi, hw', hv'⟩
          exact ⟨i, hi, (hs2M06 1 (by decide) i).trans hw', (hs2M06 2 (by decide) i).trans hv'⟩⟩)
      (⟨fun i hi ↦ by
          change ∃ v u : Fin n_r, s2.mem (s2.arrEnv 3) i = v.1 ∧
            s2.mem (s2.arrEnv 4) i = u.1 ∧ v ∈ U ∧ u ∈ U ∧ H.Adj v u
          rw [hs2M06 3 (by decide), hs2M06 4 (by decide)]; exact hs1SS.1 i hi,
        fun i₁ i₂ h1 h2 hV hU ↦ by
          change s2.mem (s2.arrEnv 3) i₁ = s2.mem (s2.arrEnv 3) i₂ at hV
          change s2.mem (s2.arrEnv 4) i₁ = s2.mem (s2.arrEnv 4) i₂ at hU
          rw [hs2M06 3 (by decide), hs2M06 3 (by decide)] at hV
          rw [hs2M06 4 (by decide), hs2M06 4 (by decide)] at hU
          exact hs1SS.2.1 i₁ i₂ h1 h2 hV hU,
        fun v hvU u huU hadj ↦ by
          rcases hs1SS.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
          exact ⟨i, hi, (hs2M06 3 (by decide) i).trans hv, (hs2M06 4 (by decide) i).trans hu⟩⟩)
      (fun v ↦ by
        change s2.mem (s2.arrEnv 6) v.1 = _
        rw [hs2M06 6 (by decide)]
        have hA6 : s1.arrEnv 6 = sb1.arrEnv 0 := by simp [s1, List.range_one]
        rw [hA6]; exact hpVal v)
      hp01 with
    ⟨sb3, W3, D3, _, _, A1, lenSS1, hEb3, _, _, hsb3E0, hsb3E1, hA1Le, hSS1Le,
      hsb3Al, hsb3Pres, hsb3InU1, hsb3ST1, hsb3SS1, hW3, hD3⟩
  have hCall3 := Eval.call (mode := .crew) (w := w)
    (argExprs := [.reg 0, .reg 4, .reg 5, .const 1]) (arrArgs := [0, 1, 2, 3, 4, 6])
    (retRegs := [8, 9]) (retArrs := [12, 13, 14, 15, 16]) (body := lubyMISFilterHalfProg) (s := s2)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact WExpr.fits_reg (by simp [s2, s1, List.range_succ, he0]; omega)
      · exact WExpr.fits_reg (by simp [s2, s1, List.range_succ, he4]; omega)
      · exact WExpr.fits_reg (by simp [s2, s1, List.range_succ, he5]; omega)
      · exact WExpr.fits_const (c := 1) (by omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [8, 9] ((List.range 2).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [12, 13, 14, 15, 16] ((List.range 5).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hs3Nx : s3.nextArr = s2.nextArr + 1 := rfl
  have hs3Pres2 :
      ∀ aid idx, ¬ AllocUnder s2.scope s2.nextArr aid → s3.mem aid idx = s2.mem aid idx :=
    fun aid idx hNA ↦ hsb3Pres aid idx fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs3A5 : s3.arrEnv 5 = s.arrEnv 5 := by
    simp [s3, List.range_succ, hs2A06 5 (by decide), hs1A 5 (by decide)]
  have hs3A0 : s3.arrEnv 7 = sb2.arrEnv 0 ∧ s3.arrEnv 8 = sb2.arrEnv 1 ∧
      s3.arrEnv 9 = sb2.arrEnv 2 ∧ s3.arrEnv 10 = sb2.arrEnv 3 ∧ s3.arrEnv 11 = sb2.arrEnv 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s3, s2, List.range_succ]
  have hs3A1 : s3.arrEnv 12 = sb3.arrEnv 0 ∧ s3.arrEnv 13 = sb3.arrEnv 1 ∧
      s3.arrEnv 14 = sb3.arrEnv 2 ∧ s3.arrEnv 15 = sb3.arrEnv 3 ∧ s3.arrEnv 16 = sb3.arrEnv 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [s3, List.range_succ]
  have hs3NA : ∀ q ∈ [5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
      ¬ AllocUnder s3.scope s3.nextArr (s3.arrEnv q) := fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs3A5]; exact fun hA ↦ hFresh 5 (by decide) (AllocUnder.mono (by omega) hA)
    · rw [hs3A0.1]; exact fun hA ↦ hs2NA 7 (by decide) (by
        have h7 : s2.arrEnv 7 = sb2.arrEnv 0 := by simp [s2, List.range_succ]
        rw [h7]; exact AllocUnder.mono (by omega) hA)
    · rw [hs3A0.2.1]; exact fun hA ↦ hs2NA 8 (by decide) (by
        have h8 : s2.arrEnv 8 = sb2.arrEnv 1 := by simp [s2, List.range_succ]
        rw [h8]; exact AllocUnder.mono (by omega) hA)
    · rw [hs3A0.2.2.1]; exact fun hA ↦ hs2NA 9 (by decide) (by
        have h9 : s2.arrEnv 9 = sb2.arrEnv 2 := by simp [s2, List.range_succ]
        rw [h9]; exact AllocUnder.mono (by omega) hA)
    · rw [hs3A0.2.2.2.1]; exact fun hA ↦ hs2NA 10 (by decide) (by
        have h10 : s2.arrEnv 10 = sb2.arrEnv 3 := by simp [s2, List.range_succ]
        rw [h10]; exact AllocUnder.mono (by omega) hA)
    · rw [hs3A0.2.2.2.2]; exact fun hA ↦ hs2NA 11 (by decide) (by
        have h11 : s2.arrEnv 11 = sb2.arrEnv 4 := by simp [s2, List.range_succ]
        rw [h11]; exact AllocUnder.mono (by omega) hA)
    · rw [hs3A1.1]; exact not_allocUnder_succ_of_child (hsb3Al 0 (by decide))
    · rw [hs3A1.2.1]; exact not_allocUnder_succ_of_child (hsb3Al 1 (by decide))
    · rw [hs3A1.2.2.1]; exact not_allocUnder_succ_of_child (hsb3Al 2 (by decide))
    · rw [hs3A1.2.2.2.1]; exact not_allocUnder_succ_of_child (hsb3Al 3 (by decide))
    · rw [hs3A1.2.2.2.2]; exact not_allocUnder_succ_of_child (hsb3Al 4 (by decide))
  have hs3M0 :
      ∀ q ∈ [7, 8, 9, 10, 11], ∀ idx, s3.mem (s3.arrEnv q) idx = sb2.mem (s3.arrEnv q) idx :=
    fun q hq idx ↦ by
      have hNA : ¬ AllocUnder s2.scope s2.nextArr (s3.arrEnv q) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · rw [hs3A0.1]; exact not_allocUnder_succ_of_child (hsb2Al 0 (by decide))
        · rw [hs3A0.2.1]; exact not_allocUnder_succ_of_child (hsb2Al 1 (by decide))
        · rw [hs3A0.2.2.1]; exact not_allocUnder_succ_of_child (hsb2Al 2 (by decide))
        · rw [hs3A0.2.2.2.1]; exact not_allocUnder_succ_of_child (hsb2Al 3 (by decide))
        · rw [hs3A0.2.2.2.2]; exact not_allocUnder_succ_of_child (hsb2Al 4 (by decide))
      exact hs3Pres2 _ idx hNA
  have hs3E : s3.env 1 = M ∧ s3.env 2 = 2 ^ j ∧ s3.env 6 = A0 ∧ s3.env 7 = lenSS0 ∧
      s3.env 8 = A1 ∧ s3.env 9 = lenSS1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s3, s2, s1, List.range_succ, he1]
    · simp [s3, s2, s1, List.range_succ, he2]
    · simp [s3, s2, List.range_succ, hsb2E0]
    · simp [s3, s2, List.range_succ, hsb2E1]
    · simp [s3, List.range_succ, hsb3E0]
    · simp [s3, List.range_succ, hsb3E1]
  have hs3Out : ∀ v : Fin n_r, s3.mem (s3.arrEnv 5) v.1 = misOutDegT H T v := fun v ↦ by
    rw [hs3A5]
    rw [hs3Pres2 _ v.1 (fun hA ↦ hFresh 5 (by decide) (AllocUnder.mono (by omega) hA)),
      hs2Pres1 _ v.1 (fun hA ↦ hFresh 5 (by decide) (AllocUnder.mono (by omega) hA)),
      hs1Pres0 _ v.1 (hFresh 5 (by decide))]
    exact hOutDeg v
  have hs3ST0 : MISSortedST H T U0 A0 s3.mem (s3.arrEnv 8) (s3.arrEnv 9) :=
    ⟨fun i hi ↦ by
       rw [hs3M0 8 (by decide), hs3M0 9 (by decide), hs3A0.2.1, hs3A0.2.2.1]; exact hsb2ST0.1 i hi,
     fun i₁ i₂ h1 h2 ↦ by
       rw [hs3M0 8 (by decide), hs3M0 8 (by decide), hs3M0 9 (by decide), hs3M0 9 (by decide),
         hs3A0.2.1, hs3A0.2.2.1]
       exact hsb2ST0.2.1 i₁ i₂ h1 h2,
     fun w' hwT v' hvU hori ↦ by
       rcases hsb2ST0.2.2 w' hwT v' hvU hori with ⟨i, hi, hw', hv'⟩
       exact ⟨i, hi, by rw [hs3M0 8 (by decide), hs3A0.2.1]; exact hw',
         by rw [hs3M0 9 (by decide), hs3A0.2.2.1]; exact hv'⟩⟩
  have hs3SS0 : MISDirectedSS H U0 lenSS0 s3.mem (s3.arrEnv 10) (s3.arrEnv 11) :=
    ⟨fun i hi ↦ by
       rw [hs3M0 10 (by decide), hs3M0 11 (by decide), hs3A0.2.2.2.1, hs3A0.2.2.2.2]
       exact hsb2SS0.1 i hi,
     fun i₁ i₂ h1 h2 hV hU ↦ by
       rw [hs3M0 10 (by decide), hs3M0 10 (by decide), hs3A0.2.2.2.1] at hV
       rw [hs3M0 11 (by decide), hs3M0 11 (by decide), hs3A0.2.2.2.2] at hU
       exact hsb2SS0.2.1 i₁ i₂ h1 h2 hV hU,
     fun v hvU u huU hadj ↦ by
       rcases hsb2SS0.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
       exact ⟨i, hi, by rw [hs3M0 10 (by decide), hs3A0.2.2.2.1]; exact hv,
         by rw [hs3M0 11 (by decide), hs3A0.2.2.2.2]; exact hu⟩⟩
  have hA0Sq : A0 * A0 ≤ lenST * lenST := Nat.mul_le_mul hA0Le hA0Le
  have hA1Sq : A1 * A1 ≤ lenST * lenST := Nat.mul_le_mul hA1Le hA1Le
  have hS0Mul : n_r * lenSS0 ≤ n_r * lenSS := Nat.mul_le_mul_left n_r hSS0Le
  have hS1Mul : n_r * lenSS1 ≤ n_r * lenSS := Nat.mul_le_mul_left n_r hSS1Le
  -- Step 4: `call lubyMISQOnlyProg` on half 0 → `reg 10 = Q0`
  let sc4 : PRAMState :=
    { mem := s3.mem
      env := fun q ↦ ([WExpr.reg 6].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD q 0
      arrEnv := fun q ↦ s3.arrEnv ([8].getD q 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  rcases eval_lubyMISQOnlyProg (T := T) (U := U0) (estV := s3.arrEnv 9) (s := sc4) hw (by omega)
      (by simp [sc4, hs3E.2.2.1])
      (fun hA ↦ hs3NA 8 (by decide) (AllocUnder.of_child hA)) hs3ST0 with
    ⟨sb4, W4, D4, _, _, hEb4, _, _, hsb4E0, hsb4Pres, hW4, hD4⟩
  have hCall4 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 6]) (arrArgs := [8])
    (retRegs := [10]) (retArrs := []) (body := lubyMISQOnlyProg) (s := s3)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [hs3E.2.2.1]; omega)) hEb4
  set s4 : PRAMState :=
    { s3 with
      mem := sb4.mem
      env := writeRegs s3.env [10] ((List.range 1).map sb4.env)
      arrEnv := writeRegs s3.arrEnv [] ((List.range 0).map sb4.arrEnv)
      nextArr := s3.nextArr + 1 }
  have hs4Nx : s4.nextArr = s3.nextArr + 1 := rfl
  have hs4Pres3 :
      ∀ aid idx, ¬ AllocUnder s3.scope s3.nextArr aid → s4.mem aid idx = s3.mem aid idx :=
    fun aid idx hNA ↦ hsb4Pres aid idx fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs4M3 : ∀ q ∈ [5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], ∀ idx,
      s4.mem (s3.arrEnv q) idx = s3.mem (s3.arrEnv q) idx := fun q hq idx ↦
    hs4Pres3 _ idx (hs3NA q hq)
  -- Step 5: `call lubyMISEOnlyProg` on half 0 → `reg 11 = E0`
  let sc5 : PRAMState :=
    { mem := s4.mem
      env := fun q ↦ ([WExpr.reg 7].map (WExpr.eval w s4.mem s4.arrEnv s4.env)).getD q 0
      arrEnv := fun q ↦ s4.arrEnv ([10, 5].getD q 0)
      scope := s4.nextArr :: s4.scope
      nextArr := 0 }
  rcases eval_lubyMISEOnlyProg (H := H) (lenSS := lenSS0) (T := T) (U := U0)
      (essU := s3.arrEnv 11) (s := sc5) hw (by omega)
      (by simp [sc5, s4, List.range_one, hs3E.2.2.2.1])
      (⟨fun i hi ↦ by
          change ∃ v u : Fin n_r, s4.mem (s3.arrEnv 10) i = v.1 ∧
            s4.mem (s3.arrEnv 11) i = u.1 ∧ v ∈ U0 ∧ u ∈ U0 ∧ H.Adj v u
          rw [hs4M3 10 (by decide), hs4M3 11 (by decide)]; exact hs3SS0.1 i hi,
        fun i₁ i₂ h1 h2 hV hU ↦ by
          change s4.mem (s3.arrEnv 10) i₁ = s4.mem (s3.arrEnv 10) i₂ at hV
          change s4.mem (s3.arrEnv 11) i₁ = s4.mem (s3.arrEnv 11) i₂ at hU
          rw [hs4M3 10 (by decide), hs4M3 10 (by decide)] at hV
          rw [hs4M3 11 (by decide), hs4M3 11 (by decide)] at hU
          exact hs3SS0.2.1 i₁ i₂ h1 h2 hV hU,
        fun v hvU u huU hadj ↦ by
          rcases hs3SS0.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
          exact ⟨i, hi, (hs4M3 10 (by decide) i).trans hv, (hs4M3 11 (by decide) i).trans hu⟩⟩)
      (fun v ↦ by
        change s4.mem (s3.arrEnv 5) v.1 = _; rw [hs4M3 5 (by decide)]; exact hs3Out v) with
    ⟨sb5, W5, D5, _, _, hEb5, _, _, hsb5E0, hsb5Pres, hW5, hD5⟩
  have hCall5 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 7]) (arrArgs := [10, 5])
    (retRegs := [11]) (retArrs := []) (body := lubyMISEOnlyProg) (s := s4)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s4, List.range_one, hs3E.2.2.2.1]; omega)) hEb5
  set s5 : PRAMState :=
    { s4 with
      mem := sb5.mem
      env := writeRegs s4.env [11] ((List.range 1).map sb5.env)
      arrEnv := writeRegs s4.arrEnv [] ((List.range 0).map sb5.arrEnv)
      nextArr := s4.nextArr + 1 }
  have hs5Nx : s5.nextArr = s4.nextArr + 1 := rfl
  have hs5Pres3 :
      ∀ aid idx, ¬ AllocUnder s3.scope s3.nextArr aid → s5.mem aid idx = s3.mem aid idx :=
    fun aid idx hNA ↦
      (hsb5Pres aid idx fun hA ↦ hNA (AllocUnder.mono (by omega) (AllocUnder.of_child hA))).trans
        (hs4Pres3 aid idx hNA)
  have hs5M3 : ∀ q ∈ [5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], ∀ idx,
      s5.mem (s3.arrEnv q) idx = s3.mem (s3.arrEnv q) idx := fun q hq idx ↦
    hs5Pres3 _ idx (hs3NA q hq)
  -- Step 6: `call lubyMISQOnlyProg` on half 1 → `reg 12 = Q1`
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun q ↦ ([WExpr.reg 8].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD q 0
      arrEnv := fun q ↦ s5.arrEnv ([13].getD q 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  rcases eval_lubyMISQOnlyProg (H := H) (lenST := A1) (T := T) (U := U1)
      (estV := s3.arrEnv 14) (s := sc6) hw (by omega)
      (by simp [sc6, s5, s4, List.range_one, hs3E.2.2.2.2.1])
      (fun hA ↦ hs3NA 13 (by decide)
        (AllocUnder.mono (by change s3.nextArr ≤ s3.nextArr + 1 + 1; omega)
          (AllocUnder.of_child hA)))
      (⟨fun i hi ↦ by
          change ∃ w' v' : Fin n_r, s5.mem (s3.arrEnv 13) i = w'.1 ∧
            s5.mem (s3.arrEnv 14) i = v'.1 ∧ w' ∈ T ∧ v' ∈ U1 ∧ misEdgeLt H v' w'
          rw [hs5M3 13 (by decide), hs5M3 14 (by decide), hs3A1.2.1, hs3A1.2.2.1]
          exact hsb3ST1.1 i hi,
        fun i₁ i₂ h1 h2 ↦ by
          change s5.mem (s3.arrEnv 13) i₁ * n_r + s5.mem (s3.arrEnv 14) i₁ <
            s5.mem (s3.arrEnv 13) i₂ * n_r + s5.mem (s3.arrEnv 14) i₂
          rw [hs5M3 13 (by decide), hs5M3 13 (by decide), hs5M3 14 (by decide),
            hs5M3 14 (by decide), hs3A1.2.1, hs3A1.2.2.1]
          exact hsb3ST1.2.1 i₁ i₂ h1 h2,
        fun w' hwT v' hvU hori ↦ by
          rcases hsb3ST1.2.2 w' hwT v' hvU hori with ⟨i, hi, hw', hv'⟩
          exact ⟨i, hi,
            by change s5.mem (s3.arrEnv 13) i = _; rw [hs5M3 13 (by decide), hs3A1.2.1]; exact hw',
            by change s5.mem (s3.arrEnv 14) i = _
               rw [hs5M3 14 (by decide), hs3A1.2.2.1]; exact hv'⟩⟩) with
    ⟨sb6, W6, D6, _, _, hEb6, _, _, hsb6E0, hsb6Pres, hW6, hD6⟩
  have hCall6 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 8]) (arrArgs := [13])
    (retRegs := [12]) (retArrs := []) (body := lubyMISQOnlyProg) (s := s5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by
        simp [s5, s4, List.range_one, hs3E.2.2.2.2.1]; omega)) hEb6
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [12] ((List.range 1).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [] ((List.range 0).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  have hs6Nx : s6.nextArr = s5.nextArr + 1 := rfl
  have hs6Pres3 :
      ∀ aid idx, ¬ AllocUnder s3.scope s3.nextArr aid → s6.mem aid idx = s3.mem aid idx :=
    fun aid idx hNA ↦
      (hsb6Pres aid idx fun hA ↦ hNA (AllocUnder.mono (by omega) (AllocUnder.of_child hA))).trans
        (hs5Pres3 aid idx hNA)
  have hs6M3 : ∀ q ∈ [5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], ∀ idx,
      s6.mem (s3.arrEnv q) idx = s3.mem (s3.arrEnv q) idx := fun q hq idx ↦
    hs6Pres3 _ idx (hs3NA q hq)
  -- Step 7: `call lubyMISEOnlyProg` on half 1 → `reg 13 = E1`
  let sc7 : PRAMState :=
    { mem := s6.mem
      env := fun q ↦ ([WExpr.reg 9].map (WExpr.eval w s6.mem s6.arrEnv s6.env)).getD q 0
      arrEnv := fun q ↦ s6.arrEnv ([15, 5].getD q 0)
      scope := s6.nextArr :: s6.scope
      nextArr := 0 }
  rcases eval_lubyMISEOnlyProg (H := H) (lenSS := lenSS1) (T := T) (U := U1)
      (essU := s3.arrEnv 16) (s := sc7) hw (by omega)
      (by simp [sc7, s6, s5, s4, List.range_one, hs3E.2.2.2.2.2])
      (⟨fun i hi ↦ by
          change ∃ v u : Fin n_r, s6.mem (s3.arrEnv 15) i = v.1 ∧
            s6.mem (s3.arrEnv 16) i = u.1 ∧ v ∈ U1 ∧ u ∈ U1 ∧ H.Adj v u
          rw [hs6M3 15 (by decide), hs6M3 16 (by decide), hs3A1.2.2.2.1, hs3A1.2.2.2.2]
          exact hsb3SS1.1 i hi,
        fun i₁ i₂ h1 h2 hV hU ↦ by
          change s6.mem (s3.arrEnv 15) i₁ = s6.mem (s3.arrEnv 15) i₂ at hV
          change s6.mem (s3.arrEnv 16) i₁ = s6.mem (s3.arrEnv 16) i₂ at hU
          rw [hs6M3 15 (by decide), hs6M3 15 (by decide), hs3A1.2.2.2.1] at hV
          rw [hs6M3 16 (by decide), hs6M3 16 (by decide), hs3A1.2.2.2.2] at hU
          exact hsb3SS1.2.1 i₁ i₂ h1 h2 hV hU,
        fun v hvU u huU hadj ↦ by
          rcases hsb3SS1.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
          exact ⟨i, hi,
            by change s6.mem (s3.arrEnv 15) i = _
               rw [hs6M3 15 (by decide), hs3A1.2.2.2.1]; exact hv,
            by change s6.mem (s3.arrEnv 16) i = _
               rw [hs6M3 16 (by decide), hs3A1.2.2.2.2]; exact hu⟩⟩)
      (fun v ↦ by
        change s6.mem (s3.arrEnv 5) v.1 = _; rw [hs6M3 5 (by decide)]; exact hs3Out v) with
    ⟨sb7, W7, D7, _, _, hEb7, _, _, hsb7E0, hsb7Pres, hW7, hD7⟩
  have hCall7 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 9]) (arrArgs := [15, 5])
    (retRegs := [13]) (retArrs := []) (body := lubyMISEOnlyProg) (s := s6)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by
        simp [s6, s5, s4, List.range_one, hs3E.2.2.2.2.2]; omega)) hEb7
  set s7 : PRAMState :=
    { s6 with
      mem := sb7.mem
      env := writeRegs s6.env [13] ((List.range 1).map sb7.env)
      arrEnv := writeRegs s6.arrEnv [] ((List.range 0).map sb7.arrEnv)
      nextArr := s6.nextArr + 1 }
  have hs7Nx : s7.nextArr = s6.nextArr + 1 := rfl
  have hs7Pres3 :
      ∀ aid idx, ¬ AllocUnder s3.scope s3.nextArr aid → s7.mem aid idx = s3.mem aid idx :=
    fun aid idx hNA ↦
      (hsb7Pres aid idx fun hA ↦ hNA (AllocUnder.mono (by omega) (AllocUnder.of_child hA))).trans
        (hs6Pres3 aid idx hNA)
  have hs7Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s7.mem aid idx = s.mem aid idx :=
    fun aid idx hNA ↦
      (hs7Pres3 aid idx fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans
      ((hs3Pres2 aid idx fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans
      ((hs2Pres1 aid idx fun hA ↦
        hNA (AllocUnder.mono (by omega) hA)).trans (hs1Pres0 aid idx hNA)))
  have hs7M3 : ∀ q ∈ [7, 8, 9, 10, 11, 12, 13, 14, 15, 16], ∀ idx,
      s7.mem (s3.arrEnv q) idx = s3.mem (s3.arrEnv q) idx := fun q hq idx ↦
    hs7Pres3 _ idx (hs3NA q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega))
  have hs7E : s7.env 1 = M ∧ s7.env 2 = 2 ^ j ∧ s7.env 6 = A0 ∧ s7.env 7 = lenSS0 ∧
      s7.env 8 = A1 ∧ s7.env 9 = lenSS1 ∧ s7.env 10 = misQ H T U0 ∧ s7.env 11 = misE H T U0 ∧
      s7.env 12 = misQ H T U1 ∧ s7.env 13 = misE H T U1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s7, s6, s5, s4, List.range_one, hs3E.1]
    · simp [s7, s6, s5, s4, List.range_one, hs3E.2.1]
    · simp [s7, s6, s5, s4, List.range_one, hs3E.2.2.1]
    · simp [s7, s6, s5, s4, List.range_one, hs3E.2.2.2.1]
    · simp [s7, s6, s5, s4, List.range_one, hs3E.2.2.2.2.1]
    · simp [s7, s6, s5, s4, List.range_one, hs3E.2.2.2.2.2]
    · simp [s7, s6, s5, s4, List.range_one, hsb4E0]
    · simp [s7, s6, s5, List.range_one, hsb5E0]
    · simp [s7, s6, List.range_one, hsb6E0]
    · simp [s7, List.range_one, hsb7E0]
  -- Step 8: choose winning half `U'` via `lubyMISHalveChooseProg`
  have hs7Arr : ∀ q, s7.arrEnv q = s3.arrEnv q := fun q ↦ by
    simp [s7, s6, s5, s4]
  have hs7M0 : ∀ q ∈ [7, 8, 9, 10, 11], ∀ idx,
      s7.mem (s7.arrEnv q) idx = sb2.mem (s3.arrEnv q) idx := fun q hq idx ↦ by
    rw [hs7Arr q, hs7M3 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega),
      hs3M0 q hq]
  have hs7M1 : ∀ q ∈ [12, 13, 14, 15, 16], ∀ idx,
      s7.mem (s7.arrEnv q) idx = sb3.mem (s3.arrEnv q) idx := fun q hq idx ↦ by
    rw [hs7Arr q, hs7M3 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; omega)]
  have hAl0 : ∀ q ∈ [7, 8, 9, 10, 11], AllocUnder s.scope s.nextArr (s7.arrEnv q) := by
    intro q hq; rw [hs7Arr q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [hs3A0.1]; exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb2Al 0 (by decide)))
    · rw [hs3A0.2.1]; exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb2Al 1 (by decide)))
    · rw [hs3A0.2.2.1]
      exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb2Al 2 (by decide)))
    · rw [hs3A0.2.2.2.1]
      exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb2Al 3 (by decide)))
    · rw [hs3A0.2.2.2.2]
      exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb2Al 4 (by decide)))
  have hAl1 : ∀ q ∈ [12, 13, 14, 15, 16], AllocUnder s.scope s.nextArr (s7.arrEnv q) := by
    intro q hq; rw [hs7Arr q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [hs3A1.1]; exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb3Al 0 (by decide)))
    · rw [hs3A1.2.1]; exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb3Al 1 (by decide)))
    · rw [hs3A1.2.2.1]
      exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb3Al 2 (by decide)))
    · rw [hs3A1.2.2.2.1]
      exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb3Al 3 (by decide)))
    · rw [hs3A1.2.2.2.2]
      exact AllocUnder.mono (by omega) (AllocUnder.of_child (hsb3Al 4 (by decide)))
  have hs7InU0 : ∀ v : Fin n_r, s7.mem (s7.arrEnv 7) v.1 = if v ∈ U0 then 1 else 0 := fun v ↦ by
    rw [hs7M0 7 (by decide), hs3A0.1]; exact hsb2InU0 v
  have hs7ST0 : MISSortedST H T U0 A0 s7.mem (s7.arrEnv 8) (s7.arrEnv 9) :=
    ⟨fun i hi ↦ by
       rw [hs7M0 8 (by decide), hs7M0 9 (by decide), hs3A0.2.1, hs3A0.2.2.1]; exact hsb2ST0.1 i hi,
     fun i₁ i₂ h1 h2 ↦ by
       rw [hs7M0 8 (by decide), hs7M0 8 (by decide), hs7M0 9 (by decide), hs7M0 9 (by decide),
         hs3A0.2.1, hs3A0.2.2.1]; exact hsb2ST0.2.1 i₁ i₂ h1 h2,
     fun w' hwT v' hvU hori ↦ by
       rcases hsb2ST0.2.2 w' hwT v' hvU hori with ⟨i, hi, hw', hv'⟩
       exact ⟨i, hi, by rw [hs7M0 8 (by decide), hs3A0.2.1]; exact hw',
         by rw [hs7M0 9 (by decide), hs3A0.2.2.1]; exact hv'⟩⟩
  have hs7SS0 : MISDirectedSS H U0 lenSS0 s7.mem (s7.arrEnv 10) (s7.arrEnv 11) :=
    ⟨fun i hi ↦ by
       rw [hs7M0 10 (by decide), hs7M0 11 (by decide), hs3A0.2.2.2.1, hs3A0.2.2.2.2]
       exact hsb2SS0.1 i hi,
     fun i₁ i₂ h1 h2 hV hU ↦ by
       rw [hs7M0 10 (by decide), hs7M0 10 (by decide), hs3A0.2.2.2.1] at hV
       rw [hs7M0 11 (by decide), hs7M0 11 (by decide), hs3A0.2.2.2.2] at hU
       exact hsb2SS0.2.1 i₁ i₂ h1 h2 hV hU,
     fun v hvU u huU hadj ↦ by
       rcases hsb2SS0.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
       exact ⟨i, hi, by rw [hs7M0 10 (by decide), hs3A0.2.2.2.1]; exact hv,
         by rw [hs7M0 11 (by decide), hs3A0.2.2.2.2]; exact hu⟩⟩
  have hs7InU1 : ∀ v : Fin n_r, s7.mem (s7.arrEnv 12) v.1 = if v ∈ U1 then 1 else 0 := fun v ↦ by
    rw [hs7M1 12 (by decide), hs3A1.1]; exact hsb3InU1 v
  have hs7ST1 : MISSortedST H T U1 A1 s7.mem (s7.arrEnv 13) (s7.arrEnv 14) :=
    ⟨fun i hi ↦ by
       rw [hs7M1 13 (by decide), hs7M1 14 (by decide), hs3A1.2.1, hs3A1.2.2.1]
       exact hsb3ST1.1 i hi,
     fun i₁ i₂ h1 h2 ↦ by
       rw [hs7M1 13 (by decide), hs7M1 13 (by decide), hs7M1 14 (by decide), hs7M1 14 (by decide),
         hs3A1.2.1, hs3A1.2.2.1]; exact hsb3ST1.2.1 i₁ i₂ h1 h2,
     fun w' hwT v' hvU hori ↦ by
       rcases hsb3ST1.2.2 w' hwT v' hvU hori with ⟨i, hi, hw', hv'⟩
       exact ⟨i, hi, by rw [hs7M1 13 (by decide), hs3A1.2.1]; exact hw',
         by rw [hs7M1 14 (by decide), hs3A1.2.2.1]; exact hv'⟩⟩
  have hs7SS1 : MISDirectedSS H U1 lenSS1 s7.mem (s7.arrEnv 15) (s7.arrEnv 16) :=
    ⟨fun i hi ↦ by
       rw [hs7M1 15 (by decide), hs7M1 16 (by decide), hs3A1.2.2.2.1, hs3A1.2.2.2.2]
       exact hsb3SS1.1 i hi,
     fun i₁ i₂ h1 h2 hV hU ↦ by
       rw [hs7M1 15 (by decide), hs7M1 15 (by decide), hs3A1.2.2.2.1] at hV
       rw [hs7M1 16 (by decide), hs7M1 16 (by decide), hs3A1.2.2.2.2] at hU
       exact hsb3SS1.2.1 i₁ i₂ h1 h2 hV hU,
     fun v hvU u huU hadj ↦ by
       rcases hsb3SS1.2.2 v hvU u huU hadj with ⟨i, hi, hv, hu⟩
       exact ⟨i, hi, by rw [hs7M1 15 (by decide), hs3A1.2.2.2.1]; exact hv,
         by rw [hs7M1 16 (by decide), hs3A1.2.2.2.2]; exact hu⟩⟩
  rcases eval_lubyMISHalveChooseProg (H := H) (T := T) (U := U) (U0 := U0) (U1 := U1)
      (sc0 := s.scope) (nx0 := s.nextArr) hw (by omega)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      hA0Le hSS0Le hA1Le hSS1Le hA0Sq hA1Sq hS0Mul hS1Mul
      (misPhi_halving_step (M := M) (j := j) H T U p hp01 hB hScore)
      hs7E hAl0 hAl1 hs7InU0 hs7ST0 hs7SS0 hs7InU1 hs7ST1 hs7SS1 with
    ⟨s8, W8, D8, _, _, U', lenST', lenSS', hE8, hSc8, hNx8, hM8,
      hSub, hs8E0, hs8E1, hLeST, hLeSS, hs8Al, hs8InU, hs8ST, hs8SS, hPhi', hW8, hD8⟩
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISHalveProg s s8 _ _ R T :=
    ⟨_, _, Eval.seq hCall1 (Eval.seq hCall2 (Eval.seq hCall3 (Eval.seq hCall4
      (Eval.seq hCall5 (Eval.seq hCall6 (Eval.seq hCall7 hE8))))))⟩
  refine ⟨s8, _, _, Rall, Tall, U', lenST', lenSS', hAll,
    hSc8, by rw [hNx8]; change s.nextArr < s.nextArr + 1 + 1 + 1 + 1 + 1 + 1 + 1; omega,
    hSub, hs8E0, hs8E1, hLeST, hLeSS, hs8Al,
    fun aid idx hNA ↦ by rw [hM8]; exact hs7Pres0 aid idx hNA,
    hs8InU, hs8ST, hs8SS, hPhi', ?_, ?_⟩
  · have hBase : n_r + lenST + lenSS + 1 ≤ (n_r + lenST + lenSS + 1) * (B + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos B)
    simp only [WExpr.cost_const, WExpr.cost_reg, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
    have hEq : 11200 * (n_r + lenST + lenSS + 1) * (B + 1) =
        11200 * ((n_r + lenST + lenSS + 1) * (B + 1)) := by ring
    have hEq1 : 4800 * (n_r + lenST + lenSS + 1) * (B + 1) =
        4800 * ((n_r + lenST + lenSS + 1) * (B + 1)) := by ring
    linarith only [hW1, hW2, hW3, hW4, hW5, hW6, hW7, hW8, hA0Le, hSS0Le, hA1Le, hSS1Le,
      hBase, hEq, hEq1]
  · have hC0 : Nat.clog 2 A0 ≤ Nat.clog 2 (lenST + lenSS + 2) :=
      Nat.clog_mono_right 2 (le_trans hA0Le (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _)))
    have hC1 : Nat.clog 2 lenSS0 ≤ Nat.clog 2 (lenST + lenSS + 2) :=
      Nat.clog_mono_right 2 (le_trans hSS0Le (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_add_right _ _)))
    have hC2 : Nat.clog 2 A1 ≤ Nat.clog 2 (lenST + lenSS + 2) :=
      Nat.clog_mono_right 2 (le_trans hA1Le (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_add_right _ _)))
    have hC3 : Nat.clog 2 lenSS1 ≤ Nat.clog 2 (lenST + lenSS + 2) :=
      Nat.clog_mono_right 2 (le_trans hSS1Le (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_add_right _ _)))
    have hBase : Nat.clog 2 (lenST + lenSS + 2) + 1 ≤
        (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos B)
    have hBLe : B + 1 ≤ (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    simp only [WExpr.cost_const, WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil]
    have hEq : 6000 * (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) =
        6000 * ((Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1)) := by ring
    have hEq1 : 2000 * (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) =
        2000 * ((Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1)) := by ring
    have hM0 : max 1 (max 1 (max 1 (max 1 0))) = 1 := rfl
    have hM1 : max 1 0 = 1 := rfl
    rw [hM0, hM1]
    linarith only [hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hC0, hC1, hC2, hC3,
      hBase, hBLe, hEq, hEq1]

end

end Papers.arxiv_2608_08296
