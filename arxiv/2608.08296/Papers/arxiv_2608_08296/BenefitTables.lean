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

public import Papers.arxiv_2608_08296.BenefitMath
public import Papers.arxiv_2608_08296.PRAMUtil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08296.ColeLayout

/-!
# Lookup Tables and MSB Bucketing for Han's Linear-Work XOR Benefit Solver

This module implements the preprocessing phases of Han's (1995) linear-work XOR bit-pair benefit
solver used in Section 3 of Hutton and Melrod (`arXiv:2608.08296`):

1. `hanTablesProg`: builds `2 ^ ((d + 1) / 2)`-entry parity (`parTable`) and MSB (`msbTable`)
   lookup tables in `O(n)` work and `O(log (n + 2))` depth on a CREW PRAM, enabling `O(1)`
   evaluation of `natParity z` and `Nat.log 2 z` for every `z < 2 ^ d`.
2. `hanBucketProg`: computes `(u + 1) ^^^ (v + 1)` and its MSB key for all `m` constraints,
   stable-sorts them via `smallRangeSort0Prog` with range `d + 1`, and records exact bucket
   boundaries `[bStart[r], bEnd[r])` for every `r < d` in `O(n + m)` work and
   `O(log (n + 2) + log (m + 2))` depth on a CREW PRAM.

## Main definitions

- `parity2ChunkExpr`, `msb2ChunkExpr`: `O(1)` two-chunk `WExpr` lookups into `parTable`/`msbTable`.
- `hanTablesProg`: CREW PRAM program building `parTable` and `msbTable`.
- `hanBucketProg`: CREW PRAM program bucketing XOR constraints by `Nat.log 2 diff`.

## Main results

- `eval_hanTablesProg`: exact table values and `O(n)` work / `O(log n)` depth bounds.
- `eval_hanBucketProg`: exact bucket range characterization and sum-over-bucket identity.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### `O(1)` two-chunk lookup expressions for parity and `Nat.log 2` -/

/-- `O(1)` two-chunk lookup expression computing `(natParity z).toNat` using `arr 4 = parTable`
and `reg 5 = 2 ^ b`. -/
@[expose] def parity2ChunkExpr (z : WExpr) : WExpr :=
  .lxor (.load 4 (.mod z (.reg 5))) (.load 4 (.div z (.reg 5)))

/-- Any memory cell read by `parity2ChunkExpr z` is either read by `z` or lies in `arrEnv 4`. -/
theorem parity2ChunkExpr_reads_imp {w : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {z : WExpr} {p : ArrId × ℕ} (h : (parity2ChunkExpr z).Reads w mem arrEnv env p) :
    z.Reads w mem arrEnv env p ∨ p.1 = arrEnv 4 := by
  simp only [parity2ChunkExpr, WExpr.reads_binop, WExpr.reads_load, WExpr.reads_reg, or_false] at h
  rcases h with (h | h) | (h | h)
  · exact Or.inl h
  · exact Or.inr (congrArg Prod.fst h)
  · exact Or.inl h
  · exact Or.inr (congrArg Prod.fst h)

/-- `O(1)` two-chunk lookup expression computing `Nat.log 2 z` (for `z > 0`) using
`arr 5 = msbTable`, `reg 4 = b`, and `reg 5 = 2 ^ b`. -/
@[expose] def msb2ChunkExpr (z : WExpr) : WExpr :=
  .ite (.div z (.reg 5))
    (.add (.reg 4) (.load 5 (.div z (.reg 5))))
    (.load 5 (.mod z (.reg 5)))

/-- Any memory cell read by `msb2ChunkExpr z` is either read by `z` or lies in `arrEnv 5`. -/
theorem msb2ChunkExpr_reads_imp {w : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {z : WExpr} {p : ArrId × ℕ} (h : (msb2ChunkExpr z).Reads w mem arrEnv env p) :
    z.Reads w mem arrEnv env p ∨ p.1 = arrEnv 5 := by
  simp only [msb2ChunkExpr, WExpr.reads_ite, WExpr.reads_binop, WExpr.reads_load, WExpr.reads_reg,
    false_or, or_false] at h
  rcases h with h | h
  · exact Or.inl h
  · split_ifs at h
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (congrArg Prod.fst h)
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (congrArg Prod.fst h)

theorem parity2ChunkExpr_eval {w b : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {z : WExpr} (he5 : env 5 = 2 ^ b)
    (hPar : ∀ t < 2 ^ b, mem (arrEnv 4) t = (natParity t).toNat)
    (hzLt : z.eval w mem arrEnv env < 2 ^ (2 * b)) :
    (parity2ChunkExpr z).eval w mem arrEnv env =
      (natParity (z.eval w mem arrEnv env)).toNat := by
  set zv := z.eval w mem arrEnv env
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hModLt : zv % 2 ^ b < 2 ^ b := Nat.mod_lt zv hBpos
  have hDivLt : zv / 2 ^ b < 2 ^ b := by
    have hSq : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
    rw [hSq] at hzLt
    exact (Nat.div_lt_iff_lt_mul hBpos).mpr hzLt
  simp only [parity2ChunkExpr, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
      WordBinOp.eval_lxor, WordBinOp.eval_mod, WordBinOp.eval_div, he5]
  rw [hPar _ hModLt, hPar _ hDivLt, natParity_div_add_mod zv b]
  cases natParity (zv % 2 ^ b) <;> cases natParity (zv / 2 ^ b) <;> decide

theorem parity2ChunkExpr_fits {w b : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {z : WExpr} (hw : 2 ≤ w) (he5 : env 5 = 2 ^ b) (hBfit : 2 ^ b < 2 ^ w)
    (hPar : ∀ t < 2 ^ b, mem (arrEnv 4) t = (natParity t).toNat)
    (hzFit : z.Fits w mem arrEnv env)
    (hzLt : z.eval w mem arrEnv env < 2 ^ (2 * b)) :
    (parity2ChunkExpr z).Fits w mem arrEnv env := by
  have h4 : 4 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hBne : (WExpr.reg 5).eval w mem arrEnv env ≠ 0 := by
    simp only [WExpr.eval_reg, he5]; exact Nat.ne_of_gt hBpos
  have hModLt : z.eval w mem arrEnv env % 2 ^ b < 2 ^ b := Nat.mod_lt _ hBpos
  have hDivLt : z.eval w mem arrEnv env / 2 ^ b < 2 ^ b := by
    have hSq : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
    rw [hSq] at hzLt
    exact (Nat.div_lt_iff_lt_mul hBpos).mpr hzLt
  exact WExpr.fits_lxor
    (WExpr.fits_load (WExpr.fits_mod hzFit (WExpr.fits_reg (by rw [he5]; exact hBfit)) hBne)
      (by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mod, he5]
        rw [hPar _ hModLt]
        have hle : (natParity (z.eval w mem arrEnv env % 2 ^ b)).toNat ≤ 1 := by
          cases natParity _ <;> decide
        omega))
    (WExpr.fits_load (WExpr.fits_div hzFit (WExpr.fits_reg (by rw [he5]; exact hBfit)) hBne)
      (by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_div, he5]
        rw [hPar _ hDivLt]
        have hle : (natParity (z.eval w mem arrEnv env / 2 ^ b)).toNat ≤ 1 := by
          cases natParity _ <;> decide
        omega))

theorem msb2ChunkExpr_eval {w b : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {z : WExpr} (he4 : env 4 = b) (he5 : env 5 = 2 ^ b)
    (hMsb : ∀ t, 0 < t → t < 2 ^ b → mem (arrEnv 5) t = Nat.log 2 t)
    (hzPos : 0 < z.eval w mem arrEnv env)
    (hzLt : z.eval w mem arrEnv env < 2 ^ (2 * b)) :
    (msb2ChunkExpr z).eval w mem arrEnv env = Nat.log 2 (z.eval w mem arrEnv env) := by
  set zv := z.eval w mem arrEnv env
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hDivLt : zv / 2 ^ b < 2 ^ b := by
    have hSq : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
    rw [hSq] at hzLt
    exact (Nat.div_lt_iff_lt_mul hBpos).mpr hzLt
  rw [natLog2_two_chunk (b := b) hzPos]
  simp only [msb2ChunkExpr, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WExpr.eval_ite,
      WordBinOp.eval_div, WordBinOp.eval_add, WordBinOp.eval_mod, he4, he5]
  by_cases hq : zv / 2 ^ b = 0
  · change (if zv / 2 ^ b ≠ 0 then _ else mem (arrEnv 5) (zv % 2 ^ b)) =
      if zv / 2 ^ b ≠ 0 then _ else Nat.log 2 (zv % 2 ^ b)
    simp only [hq, ne_eq, not_true_eq_false, ite_false]
    have hModEq : zv % 2 ^ b = zv :=
      Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt hBpos).mp hq)
    rw [hMsb _ (by omega) (Nat.mod_lt zv hBpos)]
  · change (if zv / 2 ^ b ≠ 0 then b + mem (arrEnv 5) (zv / 2 ^ b) else _) =
      if zv / 2 ^ b ≠ 0 then b + Nat.log 2 (zv / 2 ^ b) else _
    simp only [hq, ne_eq, not_false_eq_true, ite_true]
    rw [hMsb _ (Nat.pos_of_ne_zero hq) hDivLt]

theorem msb2ChunkExpr_fits {w b : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {z : WExpr} (he4 : env 4 = b) (he5 : env 5 = 2 ^ b)
    (hbFit : 2 * b < 2 ^ w) (hBfit : 2 ^ b < 2 ^ w)
    (hMsb : ∀ t, 0 < t → t < 2 ^ b → mem (arrEnv 5) t = Nat.log 2 t)
    (hzFit : z.Fits w mem arrEnv env)
    (hzPos : 0 < z.eval w mem arrEnv env)
    (hzLt : z.eval w mem arrEnv env < 2 ^ (2 * b)) :
    (msb2ChunkExpr z).Fits w mem arrEnv env := by
  have hBpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hBne : (WExpr.reg 5).eval w mem arrEnv env ≠ 0 := by
    simp only [WExpr.eval_reg, he5]; exact Nat.ne_of_gt hBpos
  have hDivLt : z.eval w mem arrEnv env / 2 ^ b < 2 ^ b := by
    have hSq : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
    rw [hSq] at hzLt
    exact (Nat.div_lt_iff_lt_mul hBpos).mpr hzLt
  have hDivFit := WExpr.fits_div hzFit (WExpr.fits_reg (by rw [he5]; exact hBfit)) hBne
  refine WExpr.fits_ite hDivFit (fun hne ↦ ?_) (fun heq ↦ ?_)
  · have hqPos : 0 < z.eval w mem arrEnv env / 2 ^ b :=
      Nat.pos_of_ne_zero (by simpa [he5] using hne)
    have hLogLt : Nat.log 2 (z.eval w mem arrEnv env / 2 ^ b) < b :=
      natLog2_lt_of_lt_pow hqPos hDivLt
    refine WExpr.fits_add (WExpr.fits_reg (by rw [he4]; omega))
      (WExpr.fits_load hDivFit (by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_div, he5]
        rw [hMsb _ hqPos hDivLt]; omega)) ?_
    simp only [WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_div, he4, he5]
    rw [hMsb _ hqPos hDivLt]; omega
  · have hq0 : z.eval w mem arrEnv env / 2 ^ b = 0 := by
      simpa [he5] using heq
    have hModPos : 0 < z.eval w mem arrEnv env % 2 ^ b := by
      have hlt := (Nat.div_eq_zero_iff_lt hBpos).mp hq0
      rw [Nat.mod_eq_of_lt hlt]; exact hzPos
    have hModLt := Nat.mod_lt (z.eval w mem arrEnv env) hBpos
    have hLogLt : Nat.log 2 (z.eval w mem arrEnv env % 2 ^ b) < b :=
      natLog2_lt_of_lt_pow hModPos hModLt
    exact WExpr.fits_load
      (WExpr.fits_mod hzFit (WExpr.fits_reg (by rw [he5]; exact hBfit)) hBne)
      (by
        simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mod, he5]
        rw [hMsb _ hModPos hModLt]; omega)

/-! ### Phase 1: Building `parTable` and `msbTable` in `O(n)` work, `O(log n)` depth -/

/-- Single-thread body for thread `t = reg 10`, computing `(natParity t).toNat` and
`Nat.log 2 t` in `b = reg 4` steps and writing `arr 4 [t]` and `arr 5 [t]`. -/
private def hanTableThreadProg : PRAMProg :=
  .seq (.setReg 12 (.const 0)) <|
  .seq (.setReg 13 (.const 0)) <|
  .seq (.forLoop 11 (.reg 4)
    (.seq (.setReg 14 (.land (.shr (.reg 10) (.reg 11)) (.const 1))) <|
     .seq (.setReg 12 (.lxor (.reg 12) (.reg 14)))
          (.setReg 13 (.ite (.reg 14) (.reg 11) (.reg 13))))) <|
  .seq (.parWrite 15 (.const 1) (.const 1) 4 (.reg 10) (.reg 12))
       (.parWrite 15 (.const 1) (.const 1) 5 (.reg 10) (.reg 13))

/-- Setup before the parallel table fill: computes `d = Nat.clog 2 (n + 1)`, `b = (d + 1) / 2`,
`B = 2 ^ b`, and allocates zero-filled `parTable` (`arr 4`) and `msbTable` (`arr 5`). -/
private def hanTablesSetupProg : PRAMProg :=
  .seq (.call [.add (.reg 0) (.const 1)] [] [2, 3] [] ceilLog2Prog) <|
  .seq (.setReg 4 (.div (.add (.reg 2) (.const 1)) (.const 2))) <|
  .seq (.setReg 5 (.shl (.const 1) (.reg 4))) <|
  .seq (.allocFill 4 15 (.reg 5) (.const 0))
       (.allocFill 5 15 (.reg 5) (.const 0))

/-- CREW PRAM program building the `O(√n)` parity and MSB lookup tables (`arr 4`, `arr 5`)
together with `reg 2 = d`, `reg 4 = b`, `reg 5 = 2 ^ b`. -/
def hanTablesProg : PRAMProg :=
  .seq hanTablesSetupProg (.parFor 10 (.reg 5) hanTableThreadProg)

private theorem mod_two_pow_succ (t k : ℕ) :
    t % 2 ^ (k + 1) = t % 2 ^ k + 2 ^ k * ((t >>> k) % 2) := by
  have hDivMod := Nat.div_add_mod (t % 2 ^ (k + 1)) (2 ^ k)
  have hMod : t % 2 ^ (k + 1) % 2 ^ k = t % 2 ^ k := by
    rw [pow_succ, Nat.mod_mul_right_mod]
  have hDiv : t % 2 ^ (k + 1) / 2 ^ k = (t / 2 ^ k) % 2 := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [Nat.shiftRight_eq_div_pow, ← hDiv, ← hMod]
  omega

private theorem parity_mod_succ_step (t k : ℕ) :
    natParity (t % 2 ^ (k + 1)) = xor (natParity (t % 2 ^ k)) (decide ((t >>> k &&& 1) = 1)) := by
  have hTest : decide ((t >>> k &&& 1) = 1) = t.testBit k := by
    rw [Nat.testBit, Nat.and_one_is_mod]
    conv_rhs => rw [Nat.and_comm, Nat.and_one_is_mod]
    have hlt2 : (t >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h : (t >>> k) % 2 = 1
    · simp [h]
    · have h0 : (t >>> k) % 2 = 0 := by omega
      simp [h0]
  rw [hTest, mod_two_pow_succ]
  have hModLt : t % 2 ^ k < 2 ^ k := Nat.mod_lt t (Nat.two_pow_pos k)
  have hBit : (t >>> k) % 2 = (t.testBit k).toNat := by
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
    have hle : (t >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : (t >>> k) % 2 = 1
    · simp [h1]
    · have h0 : (t >>> k) % 2 = 0 := by omega
      simp [h0]
  rw [hBit]
  cases hb : t.testBit k
  · simp
  · simp only [Bool.toNat_true, mul_one]
    have hEq : t % 2 ^ k + 2 ^ k = (t % 2 ^ k) ^^^ 2 ^ k := by
      have hOr : 2 ^ k + t % 2 ^ k = 2 ^ k ||| t % 2 ^ k := by
        have := Nat.two_pow_add_eq_or_of_lt (a := 1) hModLt; simpa using this
      rw [add_comm, hOr]
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hkj : k = j
      · subst hkj; simp [Nat.testBit_lt_two_pow hModLt]
      · simp [hkj]
    rw [hEq, natParity_xor, natParity_two_pow]

private theorem log2_mod_succ_step (t k : ℕ) :
    (if t % 2 ^ (k + 1) = 0 then 0 else Nat.log 2 (t % 2 ^ (k + 1))) =
      if (t >>> k &&& 1) ≠ 0 then k
      else if t % 2 ^ k = 0 then 0 else Nat.log 2 (t % 2 ^ k) := by
  have hModLt : t % 2 ^ k < 2 ^ k := Nat.mod_lt t (Nat.two_pow_pos k)
  have hDecomp : t % 2 ^ (k + 1) = t % 2 ^ k + 2 ^ k * ((t >>> k) % 2) :=
    mod_two_pow_succ t k
  have hAnd : (t >>> k &&& 1) = (t >>> k) % 2 := Nat.and_one_is_mod (t >>> k)
  rw [hAnd]
  have hlt2 : (t >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : (t >>> k) % 2 = 0
  · rw [hDecomp, h1]; simp
  · have hEq1 : (t >>> k) % 2 = 1 := by omega
    rw [hDecomp, hEq1, mul_one]
    have hGe : 2 ^ k ≤ t % 2 ^ k + 2 ^ k := by omega
    have hLt : t % 2 ^ k + 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hPos : 0 < t % 2 ^ k + 2 ^ k := lt_of_lt_of_le (Nat.two_pow_pos k) hGe
    have hLogGe : k ≤ Nat.log 2 (t % 2 ^ k + 2 ^ k) :=
      (Nat.le_log_iff_pow_le (by omega) (Nat.ne_of_gt hPos)).mpr hGe
    have hLogLt : Nat.log 2 (t % 2 ^ k + 2 ^ k) < k + 1 := natLog2_lt_of_lt_pow hPos hLt
    simp only [show t % 2 ^ k + 2 ^ k ≠ 0 by omega, ne_eq, Nat.one_ne_zero,
      not_false_eq_true, ite_false, ite_true]
    omega

private theorem eval_hanTableThreadProg {w b t : ℕ} {s : PRAMState}
    (hw : 4 ≤ w) (hbFit : b + 2 < 2 ^ w) (htLt : t < 2 ^ b) (hBfit : 2 ^ b < 2 ^ w)
    (he4 : s.env 4 = b) (he10 : s.env 10 = t)
    (hNe45 : s.arrEnv 4 ≠ s.arrEnv 5) :
    ∃ s' W D R T,
      Eval .crew w hanTableThreadProg s s' W D R T ∧
      s'.scope = s.scope ∧ s'.nextArr = s.nextArr ∧
      s'.mem (s.arrEnv 4) t = (natParity t).toNat ∧
      s'.mem (s.arrEnv 5) t = (if t = 0 then 0 else Nat.log 2 t) ∧
      W ≤ 25 * (b + 1) ∧ D ≤ 25 * (b + 1) ∧
      (∀ p, ¬ R p) ∧
      (∀ p, T p → (p = (s.arrEnv 4, t) ∨ p = (s.arrEnv 5, t))) := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  let s1 := s.setReg 12 0
  let s2 := s1.setReg 13 0
  have hE1 : Eval .crew w (.setReg 12 (.const 0)) s s1 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_const (by omega)) rfl rfl
  have hE2 : Eval .crew w (.setReg 13 (.const 0)) s1 s2 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq (WExpr.fits_const (by omega)) rfl rfl
  let Inv : ℕ → PRAMState → Prop := fun k st ↦
    st.mem = s.mem ∧ st.arrEnv = s.arrEnv ∧ st.scope = s.scope ∧ st.nextArr = s.nextArr ∧
    st.env 4 = b ∧ st.env 10 = t ∧
    st.env 12 = (natParity (t % 2 ^ k)).toNat ∧
    st.env 13 = (if t % 2 ^ k = 0 then 0 else Nat.log 2 (t % 2 ^ k))
  have hInv0 : Inv 0 s2 := by
    refine ⟨rfl, rfl, rfl, rfl, by simp [s2, s1, he4],
      by simp [s2, s1, he10],
      by simp [s2, s1, Nat.mod_one],
      by simp [s2, s1, Nat.mod_one]⟩
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 11) (countExpr := .reg 4)
      (s := s2) (WExpr.fits_reg (by simp [s2, s1, he4]; omega))
      Inv (fun _ ↦ 14) (fun _ ↦ 14) (fun _ _ ↦ False) (fun _ _ ↦ False) hInv0
      (fun k hk st hInv ↦ by
        have hkb : k < b := by simpa [s2, s1, he4] using hk
        rcases hInv with ⟨hM, hA, hSc, hNx, h4, h10, h12, h13⟩
        set stK := st.setReg 11 k
        have hbit : (t >>> k &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
        let stA := stK.setReg 14 (t >>> k &&& 1)
        let stB := stA.setReg 12 ((natParity (t % 2 ^ k)).toNat ^^^ (t >>> k &&& 1))
        let stC := stB.setReg 13 (if (t >>> k &&& 1) ≠ 0 then k else st.env 13)
        have hEA : Eval .crew w (.setReg 14 (.land (.shr (.reg 10) (.reg 11)) (.const 1)))
            stK stA 5 5 (fun _ ↦ False) (fun _ ↦ False) :=
          Eval.setReg_eq
            (WExpr.fits_land
              (WExpr.fits_shr (WExpr.fits_reg (by simp [stK, h10]; omega))
                (WExpr.fits_reg (by simp [stK]; omega)))
              (WExpr.fits_const (by omega)))
            (by simp [stK, h10])
            (funext fun p ↦ propext ⟨WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p, False.elim⟩)
        have hEB : Eval .crew w (.setReg 12 (.lxor (.reg 12) (.reg 14)))
            stA stB 3 3 (fun _ ↦ False) (fun _ ↦ False) :=
          Eval.setReg_eq
            (WExpr.fits_lxor
              (WExpr.fits_reg (by
                simp only [stA, stK, PRAMState.setReg_env,
                    Function.update_of_ne (by decide : (12 : ℕ) ≠ 14),
                    Function.update_of_ne (by decide : (12 : ℕ) ≠ 11), h12]
                have hle : (natParity (t % 2 ^ k)).toNat ≤ 1 := by cases natParity _ <;> decide
                omega))
              (WExpr.fits_reg (by simp [stA]; omega)))
            (by
              simp [stA, stK, h12])
            (funext fun p ↦ propext ⟨WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p, False.elim⟩)
        have h13Fit : st.env 13 < 2 ^ w := by
          rw [h13]; split_ifs with h0
          · omega
          · have hlt := natLog2_lt_of_lt_pow (Nat.pos_of_ne_zero h0)
              (Nat.mod_lt t (Nat.two_pow_pos k))
            omega
        have hEC : Eval .crew w (.setReg 13 (.ite (.reg 14) (.reg 11) (.reg 13)))
            stB stC 4 4 (fun _ ↦ False) (fun _ ↦ False) :=
          Eval.setReg_eq (s := stB)
            (WExpr.fits_ite (WExpr.fits_reg (by simp [stB, stA]; omega))
              (fun _ ↦ WExpr.fits_reg (by simp [stB, stA, stK]; omega))
              (fun _ ↦ WExpr.fits_reg (by simpa [stB, stA, stK] using h13Fit)))
            (by simp [stB, stA, stK])
            (funext fun p ↦ propext ⟨WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p, False.elim⟩)
        refine ⟨by omega, stC, _, _, _, _, Eval.seq hEA (Eval.seq hEB hEC),
          ⟨hM, hA, hSc, hNx,
           by simp [stC, stB, stA, stK, h4],
           by simp [stC, stB, stA, stK, h10], ?_, ?_⟩,
          by omega, by omega,
          fun p hr ↦ by rcases hr with h | h | h <;> exact h,
          fun p ht ↦ by rcases ht with h | h | h <;> exact h⟩
        · simp only [stC, stB, PRAMState.setReg_env,
            Function.update_of_ne (by decide : (12 : ℕ) ≠ 13), Function.update_self]
          rw [parity_mod_succ_step t k]
          cases natParity (t % 2 ^ k) <;>
            rcases (by omega : (t >>> k &&& 1) = 0 ∨ (t >>> k &&& 1) = 1) with h0 | h1
          · simp [h0]
          · simp [h1]
          · simp [h0]
          · simp [h1]
        · simp only [stC, PRAMState.setReg_env, Function.update_self, h13]
          exact (log2_mod_succ_step t k).symm) with
    ⟨s3, Wl, Dl, Rl, Tl, hEl, hInvB, hWl, hDl, hRl, hTl⟩
  have hCntB : (WExpr.reg 4).eval w s2.mem s2.arrEnv s2.env = b := by
    simp [s2, s1, he4]
  rw [hCntB] at hInvB hWl hDl hRl hTl
  rcases hInvB with ⟨hs3M, hs3A, hs3Sc, hs3Nx, _, hs3_10, hs3_12, hs3_13⟩
  rw [Nat.mod_eq_of_lt htLt] at hs3_12 hs3_13
  have h12Fit : s3.env 12 < 2 ^ w := by
    rw [hs3_12]
    have hle : (natParity t).toNat ≤ 1 := by cases natParity t <;> decide
    omega
  have h13Fit : s3.env 13 < 2 ^ w := by
    rw [hs3_13]; split_ifs with ht0
    · omega
    · have := natLog2_lt_of_lt_pow (Nat.pos_of_ne_zero ht0) htLt; omega
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (arrReg := 4)
      (countExpr := .const 1) (condExpr := .const 1) (idxExpr := .reg 10) (valExpr := .reg 12)
      (s := s3) (WExpr.fits_const (by omega))
      (fun i hi ↦ by
        have hi0 : i = 0 := by simpa using hi
        exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
          ⟨WExpr.fits_reg (by simp [hs3_10]; omega), WExpr.fits_reg (by simpa using h12Fit)⟩⟩)
      (fun i₁ hi₁ i₂ hi₂ _ _ _ ↦ by
        have h1 : i₁ = 0 := by simpa using hi₁
        have h2 : i₂ = 0 := by simpa using hi₂
        omega) with ⟨mem4, hE4, hw4, ho4⟩
  let s4 : PRAMState := { s3 with mem := mem4 }
  rcases Eval.parWrite_exists (mode := .crew) (w := w) (var := 15) (arrReg := 5)
      (countExpr := .const 1) (condExpr := .const 1) (idxExpr := .reg 10) (valExpr := .reg 13)
      (s := s4) (WExpr.fits_const (by omega))
      (fun i hi ↦ by
        have hi0 : i = 0 := by simpa using hi
        exact ⟨by omega, WExpr.fits_const (by omega), fun _ ↦
          ⟨WExpr.fits_reg (by simp [s4, hs3_10]; omega),
            WExpr.fits_reg (by simpa [s4] using h13Fit)⟩⟩)
      (fun i₁ hi₁ i₂ hi₂ _ _ _ ↦ by
        have h1 : i₁ = 0 := by simpa using hi₁
        have h2 : i₂ = 0 := by simpa using hi₂
        omega) with ⟨mem5, hE5, hw5, ho5⟩
  let s5 : PRAMState := { s4 with mem := mem5 }
  refine ⟨s5, _, _, _, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hEl (Eval.seq hE4 hE5))),
    hs3Sc, hs3Nx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change mem5 (s.arrEnv 4) t = _
    rw [ho5 _ _ (Or.inl (by rw [hs3A]; exact hNe45))]
    have hw := hw4 0 (by simp) (by simp)
    simp only [WExpr.eval_reg, Function.update_of_ne (by decide : (10 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (12 : ℕ) ≠ 15), hs3A, hs3_10, hs3_12] at hw
    exact hw
  · have hw := hw5 0 (by simp) (by simp)
    simp only [WExpr.eval_reg, s4, Function.update_of_ne (by decide : (10 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 15), hs3A, hs3_10, hs3_13] at hw
    exact hw
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, WExpr.cost_reg] at hWl
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.eval_const]
    omega
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, WExpr.cost_reg] at hDl
    simp
    omega
  · intro p hr
    rcases hr with h1 | h2 | h3 | h4 | h5
    · exact h1
    · exact h2
    · rcases hRl p h3 with hr' | ⟨_, _, hr'⟩
      · exact hr'
      · exact hr'
    · rcases h4 with hr' | ⟨_, _, hr' | ⟨_, hr' | hr'⟩⟩ <;> exact hr'
    · rcases h5 with hr' | ⟨_, _, hr' | ⟨_, hr' | hr'⟩⟩ <;> exact hr'
  · intro p ht
    rcases ht with h1 | h2 | h3 | h4 | h5
    · exact False.elim h1
    · exact False.elim h2
    · rcases hTl p h3 with ⟨_, _, h⟩; exact False.elim h
    · rcases h4 with ⟨ha, _, _, _, hj⟩
      left
      exact Prod.ext (by rw [ha, hs3A]) (by simpa [hs3_10] using hj.symm)
    · rcases h5 with ⟨ha, _, _, _, hj⟩
      right
      exact Prod.ext (by rw [ha]; exact congrFun hs3A 5)
        (by simpa [s4, hs3_10] using hj.symm)

private theorem eval_hanTablesSetupProg {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w) (hBound : 16 * (s.env 0 + 2) < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w hanTablesSetupProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = s.env 0 ∧ s'.env 1 = s.env 1 ∧
      s'.env 2 = Nat.clog 2 (s.env 0 + 1) ∧
      s'.env 4 = (Nat.clog 2 (s.env 0 + 1) + 1) / 2 ∧
      s'.env 5 = 2 ^ ((Nat.clog 2 (s.env 0 + 1) + 1) / 2) ∧
      (∀ r ≤ 3, s'.arrEnv r = s.arrEnv r) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 4) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 5) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 4) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 5) ∧
      s'.arrEnv 4 ≠ s'.arrEnv 5 ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ p, T p → AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, ¬ R p) ∧
      W ≤ 40 * (s.env 0 + 2) ∧
      D ≤ 30 * (Nat.clog 2 (s.env 0 + 1) + 1) := by
  set n := s.env 0
  set d := Nat.clog 2 (n + 1)
  set b := (d + 1) / 2
  set B := 2 ^ b
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hPowD : 2 ^ d < 2 * (n + 1) := pow_clog_lt_two_mul (by omega)
  have hdLt : d < 2 ^ d := Nat.lt_pow_self (by omega : 1 < 2)
  have hBLe : B ≤ 2 * (n + 1) := by
    have h1 : B ≤ 2 ^ d := by
      by_cases hd0 : d = 0
      · simp [B, b, hd0]
      · exact two_pow_le_of_le (by omega)
    omega
  have hWorkT := han_table_work_bound n
  have hBLin : B ≤ 4 * n + 6 := by
    have : B * 1 ≤ B * (b + 1) := Nat.mul_le_mul_left B (by omega)
    omega
  -- Step 1: ceilLog2Prog(n + 1)
  let c0 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.add (.reg 0) (.const 1)].map
        (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv (([] : List ℕ).getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hc0_e0 : c0.env 0 = n + 1 := by simp [c0, n]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := c0) (by omega)
      (by rw [hc0_e0]; omega) with
    ⟨c1, Wc, Dc, Rc, Tc, hEc, hc1_m, _, _, _, hc1_e0, hc1_e1, hWc, hDc, hRc, hTc⟩
  rw [hc0_e0] at hc1_e0 hc1_e1 hWc hDc
  let s1 : PRAMState :=
    { s with
      mem := c1.mem
      env := writeRegs s.env [2, 3] [c1.env 0, c1.env 1]
      nextArr := s.nextArr + 1 }
  have hCall1 : Eval .crew w (.call [.add (.reg 0) (.const 1)] [] [2, 3] [] ceilLog2Prog)
      s s1 (1 + 3 + Wc) (1 + 3 + Dc)
      (fun p ↦ (∃ e ∈ [WExpr.add (.reg 0) (.const 1)], e.Reads w s.mem s.arrEnv s.env p) ∨ Rc p)
      Tc := by
    have hc := Eval.call (mode := .crew) (w := w) (argExprs := [.add (.reg 0) (.const 1)])
      (arrArgs := []) (retRegs := [2, 3]) (retArrs := []) (body := ceilLog2Prog)
      (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact WExpr.fits_add (WExpr.fits_reg (by omega)) (WExpr.fits_const (by omega))
          (by simp; omega))
      hEc
    simpa [s1, List.range_succ] using hc
  have hs1_e : s1.env 0 = n ∧ s1.env 1 = s.env 1 ∧ s1.env 2 = d := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [s1, hc1_e0, n, d]
  let s2 := s1.setReg 4 b
  have hE2 : Eval .crew w (.setReg 4 (.div (.add (.reg 2) (.const 1)) (.const 2)))
      s1 s2 5 5 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_div
        (WExpr.fits_add (WExpr.fits_reg (by rw [hs1_e.2.2]; omega)) (WExpr.fits_const (by omega))
          (by simp [hs1_e.2.2]; omega))
        (WExpr.fits_const (by omega)) (by simp))
      (by simp [hs1_e.2.2, b])
      (funext fun p ↦ propext ⟨WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p, False.elim⟩)
  let s3 := s2.setReg 5 B
  have hE3 : Eval .crew w (.setReg 5 (.shl (.const 1) (.reg 4)))
      s2 s3 3 3 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.setReg_eq
      (WExpr.fits_shl (WExpr.fits_const (by omega))
        (WExpr.fits_reg (by simp [s2]; omega))
        (by simp [s2, Nat.shiftLeft_eq]; omega))
      (by simp [s2, Nat.shiftLeft_eq, B])
      (funext fun p ↦ propext ⟨WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p, False.elim⟩)
  let parArr : ArrId := (s.nextArr + 1) :: s.scope
  let msbArr : ArrId := (s.nextArr + 2) :: s.scope
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 4) (var := 15)
      (lenExpr := .reg 5) (initExpr := .const 0) (s := s3)
      (WExpr.fits_reg (by simp [s3]; omega))
      (fun i hi ↦ by
        have hiB : i < B := by simpa [s3] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem4, hE4, _, ho4⟩
  let s4 : PRAMState :=
    { s3 with mem := mem4, arrEnv := Function.update s3.arrEnv 4 parArr, nextArr := s3.nextArr + 1 }
  rcases Eval.allocFill_exists (mode := .crew) (w := w) (dstArr := 5) (var := 15)
      (lenExpr := .reg 5) (initExpr := .const 0) (s := s4)
      (WExpr.fits_reg (by simp [s4, s3]; omega))
      (fun i hi ↦ by
        have hiB : i < B := by simpa [s4, s3] using hi
        exact ⟨by omega, WExpr.fits_const (by omega)⟩) with ⟨mem5, hE5, _, ho5⟩
  let s5 : PRAMState :=
    { s4 with mem := mem5, arrEnv := Function.update s4.arrEnv 5 msbArr, nextArr := s4.nextArr + 1 }
  have hAlloc1 : AllocUnder s.scope s.nextArr parArr :=
    AllocUnder.mono (Nat.le_add_right _ 1) (AllocUnder.self s.scope _)
  have hAlloc2 : AllocUnder s.scope s.nextArr msbArr :=
    AllocUnder.mono (Nat.le_add_right _ 2) (AllocUnder.self s.scope _)
  have hs5_nx : s5.nextArr = s.nextArr + 3 := rfl
  refine ⟨s5, _, _, _, _,
    Eval.seq hCall1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 hE5))),
    rfl, by rw [hs5_nx]; omega,
    by simp [s5, s4, s3, s2, hs1_e.1],
    by simp [s5, s4, s3, s2, hs1_e.2.1],
    by simp [s5, s4, s3, s2, hs1_e.2.2],
    by simp [s5, s4, s3, s2],
    by simp [s5, s4, s3],
    fun r hr ↦ by
      simp [s5, s4, s3, s2, s1, show r ≠ 5 by omega, show r ≠ 4 by omega],
    by simp [s5, s4, hAlloc1],
    by simp [s5, hAlloc2],
    by simp only [s5, s4, Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), Function.update_self]
       change ¬ AllocUnder s.scope (s.nextArr + 3) parArr
       exact not_allocUnder_cons_of_lt (by omega),
    by simp only [s5, Function.update_self]
       change ¬ AllocUnder s.scope (s.nextArr + 3) msbArr
       exact not_allocUnder_cons_of_lt (by omega),
    by simp only [s5, s4, Function.update_of_ne (by decide : (4 : ℕ) ≠ 5), Function.update_self]
       intro h; have := congrArg List.head? h; simp [parArr, msbArr] at this,
    fun aid j hAu ↦ by
      change mem5 aid j = _
      rw [ho5 _ _ (Or.inl (AllocUnder.ne_of_not hAu hAlloc2))]
      change mem4 aid j = _
      rw [ho4 _ _ (Or.inl (AllocUnder.ne_of_not hAu hAlloc1))]
      exact congrFun (congrFun hc1_m aid) j,
    fun p hp ↦ by
      rcases hp with h1 | h2 | h3 | h4 | h5
      · exact False.elim (hTc p h1)
      · exact False.elim h2
      · exact False.elim h3
      · have ha : p.1 = parArr := h4.1; rw [ha]; exact hAlloc1
      · have ha : p.1 = msbArr := h5.1; rw [ha]; exact hAlloc2,
    fun p hp ↦ by
      rcases hp with (⟨e, he, hr⟩ | hr) | h2 | h3 | h4 | h5
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact WExpr.not_reads_of_hasNoLoad rfl w _ _ _ p hr
      · exact hRc p hr
      · exact h2
      · exact h3
      · rcases h4 with hr | ⟨_, _, hr⟩ <;> exact hr
      · rcases h5 with hr | ⟨_, _, hr⟩ <;> exact hr,
    ?_, ?_⟩
  · have hL4 : (WExpr.reg 5).eval w s3.mem s3.arrEnv s3.env = B := by
      simp [s3]
    have hL5 : (WExpr.reg 5).eval w s4.mem s4.arrEnv s4.env = B := by
      simp [s4, s3]
    rw [hL4, hL5]; simp
    have hdLeN : d ≤ n + 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
      (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2)))
    omega
  · simp; omega

/-- Specification of `hanTablesProg`: builds `parTable` (`arr 4`) and `msbTable` (`arr 5`)
with `reg 2 = d`, `reg 4 = b`, `reg 5 = 2 ^ b` in `≤ 150 * (n + 2)` work and
`≤ 60 * (d + 1)` depth on a CREW PRAM with zero external memory reads. -/
theorem eval_hanTablesProg {w : ℕ} {s : PRAMState}
    (hw : 4 ≤ w) (hBound : 16 * (s.env 0 + 2) < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w hanTablesProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      s'.env 0 = s.env 0 ∧ s'.env 1 = s.env 1 ∧
      s'.env 2 = Nat.clog 2 (s.env 0 + 1) ∧
      s'.env 4 = (Nat.clog 2 (s.env 0 + 1) + 1) / 2 ∧
      s'.env 5 = 2 ^ ((Nat.clog 2 (s.env 0 + 1) + 1) / 2) ∧
      (∀ r ≤ 3, s'.arrEnv r = s.arrEnv r) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 4) ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 5) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 4) ∧
      ¬ AllocUnder s'.scope s'.nextArr (s'.arrEnv 5) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ t < 2 ^ ((Nat.clog 2 (s.env 0 + 1) + 1) / 2),
        s'.mem (s'.arrEnv 4) t = (natParity t).toNat) ∧
      (∀ t, 0 < t → t < 2 ^ ((Nat.clog 2 (s.env 0 + 1) + 1) / 2) →
        s'.mem (s'.arrEnv 5) t = Nat.log 2 t) ∧
      (∀ p, T p → AllocUnder s.scope s.nextArr p.1) ∧
      (∀ p, ¬ R p) ∧
      W ≤ 150 * (s.env 0 + 2) ∧
      D ≤ 60 * (Nat.clog 2 (s.env 0 + 1) + 1) := by
  set n := s.env 0
  set d := Nat.clog 2 (n + 1)
  set b := (d + 1) / 2
  set B := 2 ^ b
  have hPowD : 2 ^ d < 2 * (n + 1) := pow_clog_lt_two_mul (by omega)
  have hdLt : d < 2 ^ d := Nat.lt_pow_self (by omega : 1 < 2)
  have hBLe : B ≤ 2 * (n + 1) := by
    have h1 : B ≤ 2 ^ d := by
      by_cases hd0 : d = 0
      · simp [B, b, hd0]
      · exact two_pow_le_of_le (by omega)
    omega
  rcases eval_hanTablesSetupProg hw hBound with
    ⟨s1, W1, D1, R1, T1, hE1, hs1Sc, hs1Nx, hs1_0, hs1_1, hs1_2, hs1_4, hs1_5,
      hs1_a, hs1_A4, hs1_A5, hs1_F4, hs1_F5, hs1_ne45, hs1_pres, hT1, hR1, hW1, hD1⟩
  change s1.env 4 = b at hs1_4
  change s1.env 5 = B at hs1_5
  change W1 ≤ 40 * (n + 2) at hW1
  change D1 ≤ 30 * (d + 1) at hD1
  let Post : ℕ → PRAMState → Prop := fun t st ↦
    st.mem (s1.arrEnv 4) t = (natParity t).toNat ∧
    st.mem (s1.arrEnv 5) t = (if t = 0 then 0 else Nat.log 2 t)
  let Tb : ℕ → ArrId × ℕ → Prop := fun t p ↦
    p = (s1.arrEnv 4, t) ∨ p = (s1.arrEnv 5, t)
  rcases Eval.parFor_of_spec (mode := .crew) (w := w) (var := 10) (countExpr := .reg 5)
      (body := hanTableThreadProg) (s := s1)
      (WExpr.fits_reg (by rw [hs1_5]; omega))
      Post (fun _ ↦ 25 * (b + 1)) (fun _ ↦ 25 * (b + 1))
      (fun _ _ ↦ False) Tb
      (fun t ht ↦ by
        have htB : t < B := by simpa [hs1_5] using ht
        rcases eval_hanTableThreadProg (w := w) (b := b) (t := t)
            (s := { s1 with
              env := Function.update s1.env 10 t
              scope := t :: s1.nextArr :: s1.scope
              nextArr := 0 }) hw (by omega) htB (by omega)
            (by simp [hs1_4]) (by simp) hs1_ne45 with
          ⟨st', Wt, Dt, Rt, Tt, hEt, _, _, hP4, hP5, hWt, hDt, hRt, hTt⟩
        exact ⟨by omega, st', Wt, Dt, Rt, Tt, hEt, ⟨hP4, hP5⟩, hWt, hDt, hRt, hTt⟩)
      (fun t₁ _ t₂ _ hne p ⟨h1, h2⟩ ↦ by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hne (congrArg Prod.snd (h1.symm.trans h2))
        · exact hs1_ne45 (congrArg Prod.fst (h1.symm.trans h2))
        · exact hs1_ne45.symm (congrArg Prod.fst (h1.symm.trans h2))
        · exact hne (congrArg Prod.snd (h1.symm.trans h2)))
      (fun _ _ _ _ _ _ ⟨h, _⟩ ↦ h) with
    ⟨mem2, st, W2, D2, R2, T2, hE2, hPost, hw2, ho2, hW2, hD2, hR2, hT2⟩
  have hCntB : (WExpr.reg 5).eval w s1.mem s1.arrEnv s1.env = B := hs1_5
  rw [hCntB] at hPost hw2 ho2 hW2 hD2 hR2 hT2
  let s2 : PRAMState := { s1 with mem := mem2, nextArr := s1.nextArr + 1 }
  refine ⟨s2, _, _, _, _, Eval.seq hE1 hE2, hs1Sc, by change s.nextArr < s1.nextArr + 1; omega,
    hs1_0, hs1_1, hs1_2, hs1_4, hs1_5, hs1_a, hs1_A4, hs1_A5,
    fun hA ↦ hs1_F4 (AllocUnder.mono (Nat.le_succ _) hA),
    fun hA ↦ hs1_F5 (AllocUnder.mono (Nat.le_succ _) hA),
    fun aid j hAu ↦ by
      have hNone : ∀ t < B, ¬ Tb t (aid, j) := fun t _ ht ↦ by
        rcases ht with h | h
        · have ha : aid = s1.arrEnv 4 := congrArg Prod.fst h
          exact hAu (ha ▸ hs1_A4)
        · have ha : aid = s1.arrEnv 5 := congrArg Prod.fst h
          exact hAu (ha ▸ hs1_A5)
      exact (ho2 aid j hNone).trans (hs1_pres aid j hAu),
    fun t ht ↦ by
      change mem2 (s1.arrEnv 4) t = _
      rw [hw2 t ht _ _ (Or.inl rfl)]
      exact (hPost t ht).1,
    fun t ht0 htB ↦ by
      change mem2 (s1.arrEnv 5) t = _
      rw [hw2 t htB _ _ (Or.inr rfl), (hPost t htB).2]
      simp [Nat.ne_of_gt ht0],
    fun p hp ↦ by
      rcases hp with h1 | h2
      · exact hT1 p h1
      · rcases hT2 p h2 with ⟨t, _, htb | htb⟩
        · rw [congrArg Prod.fst htb]; exact hs1_A4
        · rw [congrArg Prod.fst htb]; exact hs1_A5,
    fun p hp ↦ by
      rcases hp with h1 | h2
      · exact hR1 p h1
      · rcases hR2 p h2 with hr | ⟨_, _, hr⟩ <;> exact hr,
    ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, WExpr.cost_reg] at hW2
    have hWorkT : B * (b + 1) ≤ 4 * n + 6 := han_table_work_bound n
    have hProd : B * (25 * (b + 1)) = 25 * (B * (b + 1)) := by ring
    omega
  · have hSup : (Finset.range B).sup (fun _ ↦ 25 * (b + 1)) ≤ 25 * (b + 1) :=
      Finset.sup_le fun _ _ ↦ le_refl _
    simp at hD2
    omega


end Papers.arxiv_2608_08296
