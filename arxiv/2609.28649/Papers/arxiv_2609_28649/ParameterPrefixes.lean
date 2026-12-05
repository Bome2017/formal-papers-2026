module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_28649.ArithSLP
public import Papers.arxiv_2609_28649.Counting
public import Papers.arxiv_2609_28649.ElementaryBound
public import Papers.arxiv_2609_28649.FundamentalPrograms
public import Papers.arxiv_2609_28649.PackedIntegers
public import Papers.arxiv_2609_28649.PackingSubroutines
public import Papers.arxiv_2609_28649.PostPrograms
public import Papers.arxiv_2609_28649.PrePrograms
public import Papers.arxiv_2609_28649.Reconstruction
public import Papers.arxiv_2609_28649.Subroutines

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter Prefix Programs, Shared Default-HW Cores, and Exponential-Tower Bounds

This module constructs and verifies the elementary (`E-SC`, `E-SO`, `E-Q`) and Hua (`H-P1`,
`H-P2`, `H-SC`, `H-SO`, `H-Q`) parameter-generation straight-line programs taking `d : ℕ` to
`(K, w)` (and `C = 2 * K` or `h = 2 * K`), together with the parameter-reusing default-HW cores
`scDefaultGivenCProg` (`ArithSLP 4 91`) and `soDefaultGivenHProg` (`ArithSLP 4 97`) and the
binary/real exponential-tower transfer lemmas needed for all Table 2 theorems.

## Main declarations

- **Parameter prefixes (`ArithSLP 1`)**: `elemParamSCProg`, `elemParamSCProg_spec`,
  `elemParamSOProg`, `elemParamSOProg_spec`, `elemParamQProg`, `elemParamQProg_spec`,
  `huaBaseProg`, `huaBaseProg_spec`, `huaParamSCProg`, `huaParamSCProg_spec`, `huaParamSOProg`,
  `huaParamSOProg_spec`, `huaParamQProg`, `huaParamQProg_spec`.
- **Precomputed-`C`/`h` default-HW cores (`ArithSLP 4`)**: `scDefaultGivenCProg`,
  `scDefaultGivenCProg_spec`, `soDefaultGivenHProg`, `soDefaultGivenHProg_spec`.
- **Hua arithmetic and exponential-tower helpers**: `huaRootParam_le_two_mul`, `huaParam_w_le_K`,
  `two_K_cube_le_two_pow_eight_mul`, `eight_mul_add_one_lt_two_pow`, `bitLen_elem_packed_le`,
  `bitLen_hua_packed_le`, `bitLen_hua_packed_real_le`, `two_pow_eight_mul_le_tower`,
  `bitLen_defaultHW_hua_real_tower`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:parameters}` (`E-SC`, `E-SO`, `E-Q`, `H-P1`, `H-P2`, `H-SC`, `H-SO`, `H-Q`,
  lines 1248–1379): all seven parameter prefixes and parameter-reusing default-HW cores.
- Table `\label{tab:parameters}` and Section `\label{sec:expanded-size}` (lines 1381–1495): packed
  `bitLen` and triply-exponential / doubly-exponential tower-lifting lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Exponential-tower and Hua arithmetic helpers -/

/-- Whenever `bitLen M ≤ B`, `8 * M + 1 ≤ 2 ^ (B + 3)`. -/
theorem eight_mul_add_one_lt_two_pow {M B : ℕ} (hB : bitLen M ≤ B) :
    8 * M + 1 ≤ 2 ^ (B + 3) := by
  have hlt : M < 2 ^ B := bitLen_le_iff.mp hB
  have h1 : M + 1 ≤ 2 ^ B := hlt
  have h2 : 8 * (M + 1) ≤ 8 * 2 ^ B := Nat.mul_le_mul_left 8 h1
  have h3 : 8 * 2 ^ B = 2 ^ (B + 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, add_comm]
  omega

/-- Whenever `(2 ^ (m * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ M` with `2 ≤ m`, `3 ≤ K`, and `1 ≤ w`,
we have `2 * K ^ 3 ≤ 2 ^ (8 * M + 1)`. -/
theorem two_K_cube_le_two_pow_eight_mul {m K w M : ℕ} (hm : 2 ≤ m) (hK : 3 ≤ K)
    (hw : 1 ≤ w) (hM : (2 ^ (m * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ M) :
    2 * K ^ 3 ≤ 2 ^ (8 * M + 1) := by
  have hK1 : 2 ≤ K - 1 := by omega
  have hK2 : 9 ≤ K ^ 2 := by nlinarith
  have hmul : 2 * K ≤ (K - 1) * K ^ 2 := by nlinarith
  have hK_le : K ≤ (K - 1) * K ^ 2 - 1 := by omega
  have h2K_le_M : 2 ^ (2 * K) ≤ M := by
    calc 2 ^ (2 * K) = (2 ^ 2) ^ K := by rw [← pow_mul]
      _ ≤ (2 ^ (m * w)) ^ K :=
          Nat.pow_le_pow_left
            (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by nlinarith : 2 ≤ m * w)) K
      _ ≤ (2 ^ (m * w)) ^ ((K - 1) * K ^ 2 - 1) :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) hK_le
      _ ≤ M := hM
  have hK_lt_M : K ≤ M := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_right (by decide) (by omega : K ≤ 2 * K)).trans h2K_le_M)
  have hpow3 : 2 * K ^ 3 < 2 ^ (3 * K + 1) := by
    calc 2 * K ^ 3 < 2 * (2 ^ K) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide))
            (by decide)
      _ = 2 ^ (3 * K + 1) := by rw [← pow_mul, mul_comm K 3, pow_succ']
  exact hpow3.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- For `d ≥ 2`, `huaRootParam d ≤ 2 * d`. -/
theorem huaRootParam_le_two_mul {d : ℕ} (hd : 2 ≤ d) : huaRootParam d ≤ 2 * d := by
  have hr : (huaRootParam d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := (rootParameter_bounds hd).2
  have hsqrt : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  have hle : (huaRootParam d : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hle

/-- For `d ≥ 2`, Hua's squared-program width `(4 * huaRootParam d + 2) * (d + 5)` is bounded above
by `huaBoxParam d`. -/
theorem huaParam_w_le_K {d : ℕ} (hd : 2 ≤ d) :
    (4 * huaRootParam d + 2) * (d + 5) ≤ huaBoxParam d := by
  have hr_le := huaRootParam_le_two_mul hd
  have h1 : 4 * huaRootParam d + 2 ≤ 16 * d := by omega
  have h2 : d + 5 ≤ 4 * d := by omega
  have h3 : (4 * huaRootParam d + 2) * (d + 5) ≤ (32 * d) ^ 2 := by
    calc (4 * huaRootParam d + 2) * (d + 5) ≤ (16 * d) * (4 * d) := Nat.mul_le_mul h1 h2
      _ = 64 * d ^ 2 := by ring
      _ ≤ (32 * d) ^ 2 := by nlinarith
  have hr2 : 2 ≤ huaRootParam d := two_le_rootParameter hd
  exact h3.trans (Nat.pow_le_pow_right (by omega) hr2)

/-- Elementary `bitLen ≤ c * K ^ p` to `2 ^ (6 * p * d + b)` transfer for `K = 64 ^ d`. -/
theorem bitLen_elem_packed_le {d M c p b : ℕ} (hc : c ≤ 2 ^ b)
    (hM : bitLen M ≤ c * (64 ^ d) ^ p) :
    bitLen M ≤ 2 ^ (6 * p * d + b) := by
  have h64 : (64 ^ d) ^ p = 2 ^ (6 * p * d) := by
    rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul, ← pow_mul]
    congr 1; ring
  calc bitLen M ≤ c * (64 ^ d) ^ p := hM
    _ ≤ 2 ^ b * 2 ^ (6 * p * d) := Nat.mul_le_mul hc h64.le
    _ = 2 ^ (6 * p * d + b) := by rw [← pow_add, add_comm]

/-- Hua `bitLen ≤ c * K ^ p` to `2 ^ (p * bitLen K + b)` transfer. -/
theorem bitLen_hua_packed_le {M c K p b : ℕ} (hc : c ≤ 2 ^ b) (hM : bitLen M ≤ c * K ^ p) :
    bitLen M ≤ 2 ^ (p * bitLen K + b) := by
  have hK : K ≤ 2 ^ bitLen K := (lt_two_pow_bitLen K).le
  have hKp : K ^ p ≤ 2 ^ (p * bitLen K) := by
    calc K ^ p ≤ (2 ^ bitLen K) ^ p := Nat.pow_le_pow_left hK p
      _ = 2 ^ (p * bitLen K) := by rw [← pow_mul, mul_comm]
  calc bitLen M ≤ c * K ^ p := hM
    _ ≤ 2 ^ b * 2 ^ (p * bitLen K) := Nat.mul_le_mul hc hKp
    _ = 2 ^ (p * bitLen K + b) := by rw [← pow_add, add_comm]

/-- Real `2 ^ (p * bitLen (huaBoxParam d) + b)` to `2 ^ (2 * p * √d * (log₂(32 * d) + 1) + b)`
transfer. -/
theorem bitLen_hua_packed_real_le {d M p b : ℕ} (hd : 2 ≤ d)
    (hM : bitLen M ≤ 2 ^ (p * bitLen (huaBoxParam d) + b)) :
    (bitLen M : ℝ) ≤
      (2 : ℝ) ^ (2 * (p : ℝ) * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + (b : ℝ)) := by
  have hM' : (bitLen M : ℝ) ≤ (2 : ℝ) ^ (p * bitLen (huaBoxParam d) + b : ℕ) := by
    exact_mod_cast hM
  have hpow : (2 : ℝ) ^ (p * bitLen (huaBoxParam d) + b : ℕ) =
      (2 : ℝ) ^ ((p * bitLen (huaBoxParam d) + b : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
  have hreal := bitLen_huaBoxParam_real_le hd
  have hexp : ((p * bitLen (huaBoxParam d) + b : ℕ) : ℝ) ≤
      2 * (p : ℝ) * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + (b : ℝ) := by
    push_cast
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hmul := mul_le_mul_of_nonneg_left hreal hp0
    linarith
  exact hM'.trans (hpow ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)

/-- Default-HW `2 ^ (8 * M + 1)` bound transfers to the triply-exponential tower
`2 ^ (2 ^ (L + 3))` when `bitLen M ≤ L`. -/
theorem two_pow_eight_mul_le_tower {M L : ℕ} (hM : bitLen M ≤ L) :
    2 ^ (8 * M + 1) ≤ 2 ^ (2 ^ (L + 3)) :=
  Nat.pow_le_pow_right (by decide) (eight_mul_add_one_lt_two_pow hM)

/-- Real triply-exponential tower lift from `V ≤ 2 ^ (8 * M + 1)` and a real bound
`(bitLen M : ℝ) ≤ (2 : ℝ) ^ E`. -/
theorem bitLen_defaultHW_hua_real_tower {M V : ℕ} {E : ℝ}
    (hV : V ≤ 2 ^ (8 * M + 1)) (hM_real : (bitLen M : ℝ) ≤ (2 : ℝ) ^ E) :
    (V : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) ^ E + 3)) := by
  have hM_succ : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (bitLen M : ℝ) := by
    have hnat : M + 1 ≤ 2 ^ bitLen M := lt_two_pow_bitLen M
    have hr : ((2 ^ bitLen M : ℕ) : ℝ) = (2 : ℝ) ^ (bitLen M : ℝ) := by
      push_cast; rw [Real.rpow_natCast]
    exact hr ▸ (by exact_mod_cast hnat)
  have hpowM : (2 : ℝ) ^ (bitLen M : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ E) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_real
  have h8M : (8 * M + 1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ E + 3) := by
    have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ ((2 : ℝ) ^ E) := hM_succ.trans hpowM
    have hadd : (2 : ℝ) ^ ((2 : ℝ) ^ E + 3) = 8 * (2 : ℝ) ^ ((2 : ℝ) ^ E) := by
      rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, mul_comm]
    linarith
  have hV_nat : (V : ℝ) ≤ (2 : ℝ) ^ ((8 * M + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hV
  have h8M' : ((8 * M + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ E + 3) := by
    push_cast; exact h8M
  exact hV_nat.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) h8M')

/-! ### Elementary and Hua parameter prefix subroutines -/

/-- Elementary parameter prefix for Program SC (`3` operations): computes `K = 64 ^ d` (`1`),
`C = 2 * K` (`2`), and `w = C ^ 4 = (2 * K) ^ 4` (`3`) on `d`. -/
def elemParamSCProg : ArithSLP 1 3 :=
  ArithSLP.nil
    |>.step .pow (.const 64) (.reg 0)
    |>.step .mul (.const 2) (.reg 1)
    |>.step .pow (.reg 2) (.const 4)

/-- Evaluation, safety, exactness, and `maxStepVal` for `elemParamSCProg` on `![d]`. -/
theorem elemParamSCProg_spec {d : ℕ} (hd : 2 ≤ d) :
    let K := 64 ^ d
    elemParamSCProg.run ![d] ⟨1, by decide⟩ = K ∧
      elemParamSCProg.run ![d] ⟨2, by decide⟩ = 2 * K ∧
      elemParamSCProg.run ![d] ⟨3, by decide⟩ = (2 * K) ^ 4 ∧
      elemParamSCProg.SafeDiv ![d] ∧ elemParamSCProg.ExactSub ![d] ∧
      bitLen (elemParamSCProg.maxStepVal ![d]) = 24 * d + 5 ∧
      bitLen (elemParamSCProg.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
  set K := 64 ^ d
  have hK_ge := elemParam_K_ge hd
  have hr1 : elemParamSCProg.run ![d] ⟨1, by decide⟩ = K := by
    simp [elemParamSCProg, ArithSLP.run_snoc_apply, K]
  have hr2 : elemParamSCProg.run ![d] ⟨2, by decide⟩ = 2 * K := by
    simp [elemParamSCProg, ArithSLP.run_snoc_apply, K]
  have hr3 : elemParamSCProg.run ![d] ⟨3, by decide⟩ = (2 * K) ^ 4 := by
    simp [elemParamSCProg, ArithSLP.run_snoc_apply, K]
  have h1 : 1 ≤ 2 * K := by omega
  have hK_le : K ≤ (2 * K) ^ 4 := le_trans (by omega : K ≤ 2 * K) (Nat.le_self_pow (by decide) _)
  have hC_le : 2 * K ≤ (2 * K) ^ 4 := Nat.le_self_pow (by decide) _
  have hmax : elemParamSCProg.maxStepVal ![d] = (2 * K) ^ 4 := by
    refine le_antisymm ?_ (hr3 ▸ elemParamSCProg.le_maxStepVal_run ![d] ⟨2, by decide⟩)
    rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
    · rw [hr1]; exact hK_le
    · rw [hr2]; exact hC_le
    · rw [hr3]
  have hpow : (2 * K) ^ 4 = 2 ^ (24 * d + 4) := by
    calc (2 * 64 ^ d) ^ 4 = (2 * (2 ^ 6) ^ d) ^ 4 := by norm_num
      _ = (2 ^ (6 * d + 1)) ^ 4 := by rw [← pow_mul, ← pow_succ']
      _ = 2 ^ (24 * d + 4) := by rw [← pow_mul]; congr 1; ring
  have hbl : bitLen (elemParamSCProg.maxStepVal ![d]) = 24 * d + 5 := by
    rw [hmax, hpow, bitLen_two_pow]
  have hdK := hK_ge.2.2; have hK64 := hK_ge.2.1
  have h2K3 : 24 * d + 5 ≤ 2 * K ^ 3 := by
    have hK_cube : K ≤ K ^ 3 := Nat.le_self_pow (by decide) K
    calc 24 * d + 5 ≤ 24 * K + 5 := by omega
      _ ≤ 2 * (64 * 64) * K := by omega
      _ ≤ 2 * (K * K) * K := by gcongr
      _ = 2 * K ^ 3 := by ring
  exact ⟨hr1, hr2, hr3, by simp [elemParamSCProg], by simp [elemParamSCProg], hbl, hbl ▸ h2K3⟩

/-- Elementary parameter prefix for Program SO (`3` operations): computes `K = 64 ^ d` (`1`),
`h = 2 * K` (`2`), and `w = h ^ 3 = (2 * K) ^ 3` (`3`) on `d`. -/
def elemParamSOProg : ArithSLP 1 3 :=
  ArithSLP.nil
    |>.step .pow (.const 64) (.reg 0)
    |>.step .mul (.const 2) (.reg 1)
    |>.step .pow (.reg 2) (.const 3)

/-- Evaluation, safety, exactness, and `maxStepVal` for `elemParamSOProg` on `![d]`. -/
theorem elemParamSOProg_spec {d : ℕ} (hd : 2 ≤ d) :
    let K := 64 ^ d
    elemParamSOProg.run ![d] ⟨1, by decide⟩ = K ∧
      elemParamSOProg.run ![d] ⟨2, by decide⟩ = 2 * K ∧
      elemParamSOProg.run ![d] ⟨3, by decide⟩ = (2 * K) ^ 3 ∧
      elemParamSOProg.SafeDiv ![d] ∧ elemParamSOProg.ExactSub ![d] ∧
      bitLen (elemParamSOProg.maxStepVal ![d]) = 18 * d + 4 ∧
      bitLen (elemParamSOProg.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
  set K := 64 ^ d
  have hK_ge := elemParam_K_ge hd
  have hr1 : elemParamSOProg.run ![d] ⟨1, by decide⟩ = K := by
    simp [elemParamSOProg, ArithSLP.run_snoc_apply, K]
  have hr2 : elemParamSOProg.run ![d] ⟨2, by decide⟩ = 2 * K := by
    simp [elemParamSOProg, ArithSLP.run_snoc_apply, K]
  have hr3 : elemParamSOProg.run ![d] ⟨3, by decide⟩ = (2 * K) ^ 3 := by
    simp [elemParamSOProg, ArithSLP.run_snoc_apply, K]
  have h1 : 1 ≤ 2 * K := by omega
  have hK_le : K ≤ (2 * K) ^ 3 := le_trans (by omega : K ≤ 2 * K) (Nat.le_self_pow (by decide) _)
  have hC_le : 2 * K ≤ (2 * K) ^ 3 := Nat.le_self_pow (by decide) _
  have hmax : elemParamSOProg.maxStepVal ![d] = (2 * K) ^ 3 := by
    refine le_antisymm ?_ (hr3 ▸ elemParamSOProg.le_maxStepVal_run ![d] ⟨2, by decide⟩)
    rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
    · rw [hr1]; exact hK_le
    · rw [hr2]; exact hC_le
    · rw [hr3]
  have hpow : (2 * K) ^ 3 = 2 ^ (18 * d + 3) := by
    calc (2 * 64 ^ d) ^ 3 = (2 * (2 ^ 6) ^ d) ^ 3 := by norm_num
      _ = (2 ^ (6 * d + 1)) ^ 3 := by rw [← pow_mul, ← pow_succ']
      _ = 2 ^ (18 * d + 3) := by rw [← pow_mul]; congr 1; ring
  have hbl : bitLen (elemParamSOProg.maxStepVal ![d]) = 18 * d + 4 := by
    rw [hmax, hpow, bitLen_two_pow]
  have hdK := hK_ge.2.2; have hK64 := hK_ge.2.1
  have h2K3 : 18 * d + 4 ≤ 2 * K ^ 3 := by
    calc 18 * d + 4 ≤ 18 * K + 4 := by omega
      _ ≤ 2 * (64 * 64) * K := by omega
      _ ≤ 2 * (K * K) * K := by gcongr
      _ = 2 * K ^ 3 := by ring
  exact ⟨hr1, hr2, hr3, by simp [elemParamSOProg], by simp [elemParamSOProg], hbl, hbl ▸ h2K3⟩

/-- Elementary parameter prefix for squared programs `QC`, `QO`, `QT` (`2` operations): computes
`K = 64 ^ d` (`1`) and `w = 26 * d` (`2`) on `d`. -/
def elemParamQProg : ArithSLP 1 2 :=
  ArithSLP.nil
    |>.step .pow (.const 64) (.reg 0)
    |>.step .mul (.const 26) (.reg 0)

/-- Evaluation, safety, exactness, and `maxStepVal` for `elemParamQProg` on `![d]`. -/
theorem elemParamQProg_spec {d : ℕ} (hd : 2 ≤ d) :
    elemParamQProg.run ![d] ⟨1, by decide⟩ = 64 ^ d ∧
      elemParamQProg.run ![d] ⟨2, by decide⟩ = 26 * d ∧
      elemParamQProg.SafeDiv ![d] ∧ elemParamQProg.ExactSub ![d] ∧
      bitLen (elemParamQProg.maxStepVal ![d]) = 6 * d + 1 ∧
      bitLen (elemParamQProg.maxStepVal ![d]) ≤ 2 * (64 ^ d) ^ 3 := by
  have hK_ge := elemParam_K_ge hd
  have hr1 : elemParamQProg.run ![d] ⟨1, by decide⟩ = 64 ^ d := by
    simp [elemParamQProg, ArithSLP.run_snoc_apply]
  have hr2 : elemParamQProg.run ![d] ⟨2, by decide⟩ = 26 * d := by
    simp [elemParamQProg, ArithSLP.run_snoc_apply]
  have h26 : 26 * d ≤ 64 ^ d := by
    have hd_pow : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
    have h32 : 32 ≤ 32 ^ d := Nat.le_self_pow (by omega) 32
    calc 26 * d ≤ 32 * 2 ^ d := Nat.mul_le_mul (by decide) hd_pow
      _ ≤ 32 ^ d * 2 ^ d := Nat.mul_le_mul_right _ h32
      _ = 64 ^ d := by rw [← mul_pow]; norm_num
  have hmax : elemParamQProg.maxStepVal ![d] = 64 ^ d := by
    refine le_antisymm ?_ (hr1 ▸ elemParamQProg.le_maxStepVal_run ![d] ⟨0, by decide⟩)
    rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
    · rw [hr1]
    · rw [hr2]; exact h26
  have hpow : 64 ^ d = 2 ^ (6 * d) := by
    calc 64 ^ d = (2 ^ 6) ^ d := by norm_num
      _ = 2 ^ (6 * d) := by rw [← pow_mul]
  have hbl : bitLen (elemParamQProg.maxStepVal ![d]) = 6 * d + 1 := by
    rw [hmax, hpow, bitLen_two_pow]
  have hdK := hK_ge.2.2; have hK64 := hK_ge.2.1
  have h2K3 : 6 * d + 1 ≤ 2 * (64 ^ d) ^ 3 := by
    calc 6 * d + 1 ≤ 6 * (64 ^ d) + 1 := by omega
      _ ≤ 2 * (64 * 64) * 64 ^ d := by omega
      _ ≤ 2 * (64 ^ d * 64 ^ d) * 64 ^ d := by gcongr
      _ = 2 * (64 ^ d) ^ 3 := by ring
  exact ⟨hr1, hr2, by simp [elemParamQProg], by simp [elemParamQProg], hbl, hbl ▸ h2K3⟩

/-- Shared Hua base parameter prefix (`10` operations = `H-P1` + `H-P2`): computes
`r = huaRootParam d` (`8`) and `K = huaBoxParam d` (`10`) on `d`. -/
def huaBaseProg : ArithSLP 1 10 :=
  ((ArithSLP.nil : ArithSLP 1 0).call huaRootProg ![.reg 0])
    |>.call huaBoxProg ![.reg 0, .reg 8]

/-- Evaluation, safety, exactness, and `maxStepVal` bound for `huaBaseProg` on `![d]` for `d ≥ 2`.
-/
theorem huaBaseProg_spec {d : ℕ} (hd : 2 ≤ d) :
    huaBaseProg.run ![d] ⟨8, by decide⟩ = huaRootParam d ∧
      huaBaseProg.run ![d] ⟨10, by decide⟩ = huaBoxParam d ∧
      huaBaseProg.SafeDiv ![d] ∧ huaBaseProg.ExactSub ![d] ∧
      bitLen (huaBaseProg.maxStepVal ![d]) ≤ 2 * (huaBoxParam d) ^ 3 := by
  set K := huaBoxParam d; set r := huaRootParam d
  have hr2 := two_le_rootParameter hd
  have hK_ge := huaParam_K_ge hd
  have hd1 : (1 : ℕ) ≤ (![d] : Fin 1 → ℕ) 0 := by dsimp; omega
  set p0 := (ArithSLP.nil : ArithSLP 1 0).call huaRootProg ![.reg 0]
  have hw0 := wire1_eq (regs := (ArithSLP.nil : ArithSLP 1 0).run ![d]) (a := 0) (va := d) rfl
  have hr0 : p0.run ![d] ⟨8, by decide⟩ = r :=
    run_call_new_val hw0 (j := 7) (by decide) rfl (huaRootProg_run ![d] hd1)
  have hbl0 : bitLen (huaRootProg.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
    rw [huaRootProg_bitLen_maxStepVal ![d] hd1]
    have hdK := hK_ge.2.2; have hK64 := hK_ge.2.1
    change 4 * d ^ 2 + 1 ≤ 2 * K ^ 3
    calc 4 * d ^ 2 + 1 ≤ 4 * K ^ 2 + 1 := by gcongr
      _ ≤ 5 * K ^ 2 := by nlinarith
      _ ≤ 2 * 64 * K ^ 2 := by nlinarith
      _ ≤ 2 * K * K ^ 2 := by gcongr
      _ = 2 * K ^ 3 := by ring
  have hs0 := call_chain (ArithSLP.nil : ArithSLP 1 0) huaRootProg _ ![d] ![d] hw0
    ⟨trivial, trivial, by simp⟩
    ⟨huaRootProg_safeDiv ![d] hd1, huaRootProg_exactSub ![d], hbl0⟩
  have hw1 := wire2_eq (run_input_val p0 ![d] (i := 0) (by decide) rfl) hr0
  have hr1 : 1 ≤ (![d, r] : Fin 2 → ℕ) 1 := (by decide : 1 ≤ 2).trans hr2
  have hbl1 : bitLen (huaBoxProg.maxStepVal ![d, r]) ≤ 2 * K ^ 3 := by
    rw [huaBoxProg_maxStepVal ![d, r] hr1]
    have hblK : bitLen K ≤ K := bitLen_le_iff.mpr Nat.lt_two_pow_self
    have hK3 : K ≤ K ^ 3 := Nat.le_self_pow (by decide) K
    exact hblK.trans (hK3.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hc := call_chain p0 huaBoxProg _ ![d] ![d, r] hw1 hs0
    ⟨huaBoxProg_safeDiv ![d, r], huaBoxProg_exactSub ![d, r], hbl1⟩
  exact ⟨run_call_old_val (by decide) hr0,
    run_call_new_val hw1 (j := 1) (by decide) rfl (huaBoxProg_run ![d, r]),
    hc.1, hc.2.1, hc.2.2⟩

/-- Hua parameter prefix for Program SC (`12` operations = `H-P1` + `H-P2` + `H-SC`): computes
`K = huaBoxParam d` (`10`), `C = 2 * K` (`11`), and `w = C ^ 4 = (2 * K) ^ 4` (`12`) on `d`. -/
def huaParamSCProg : ArithSLP 1 12 :=
  huaBaseProg
    |>.step .mul (.const 2) (.reg 10)
    |>.step .pow (.reg 11) (.const 4)

/-- Evaluation, safety, exactness, and `maxStepVal` bound for `huaParamSCProg` on `![d]`. -/
theorem huaParamSCProg_spec {d : ℕ} (hd : 2 ≤ d) :
    let K := huaBoxParam d
    huaParamSCProg.run ![d] ⟨10, by decide⟩ = K ∧
      huaParamSCProg.run ![d] ⟨11, by decide⟩ = 2 * K ∧
      huaParamSCProg.run ![d] ⟨12, by decide⟩ = (2 * K) ^ 4 ∧
      huaParamSCProg.SafeDiv ![d] ∧ huaParamSCProg.ExactSub ![d] ∧
      bitLen (huaParamSCProg.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
  set K := huaBoxParam d
  obtain ⟨_, hK0, hsd0, hex0, hbl0⟩ := huaBaseProg_spec hd
  have hK64 := (huaParam_K_ge hd).2.1
  let p1 := huaBaseProg.step .mul (.const 2) (.reg 10)
  have h11_1 : p1.run ![d] ⟨11, by decide⟩ = 2 * K := by
    dsimp only [p1]; rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_self]
    simpa using hK0
  have h10_1 : p1.run ![d] ⟨10, by decide⟩ = K := by
    dsimp only [p1]; rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_of_lt _ _ _ (by decide)]
    exact hK0
  have h11_2 : huaParamSCProg.run ![d] ⟨11, by decide⟩ = 2 * K := by
    change (p1.step .pow (.reg 11) (.const 4)).run ![d] ⟨11, by decide⟩ = 2 * K
    rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_of_lt _ _ _ (by decide)]; exact h11_1
  have h12_2 : huaParamSCProg.run ![d] ⟨12, by decide⟩ = (2 * K) ^ 4 := by
    change (p1.step .pow (.reg 11) (.const 4)).run ![d] ⟨12, by decide⟩ = (2 * K) ^ 4
    rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_self]
    simp only [ArithInstr.eval_def, Operand.eval_reg, Operand.eval_const, ArithOp.eval_pow]
    have h11 : (11 : Fin (1 + 11)) = ⟨11, by decide⟩ := rfl
    rw [h11, h11_1]
  have hb2K : bitLen (2 * K) ≤ bitLen K + 2 := by
    simpa [show bitLen 2 = 2 by decide, add_comm] using bitLen_mul_le 2 K
  have hbK : bitLen K ≤ K := bitLen_le_iff.mpr Nat.lt_two_pow_self
  have h4K : 4 * (bitLen K + 2) ≤ 2 * K ^ 3 := by
    calc 4 * (bitLen K + 2) ≤ 4 * (K + 2) := by omega
      _ ≤ 8 * K := by omega
      _ ≤ 2 * (64 * 64) * K := by omega
      _ ≤ 2 * (K * K) * K := by gcongr
      _ = 2 * K ^ 3 := by ring
  have hbl_s1 : bitLen (2 * K) ≤ 2 * K ^ 3 := hb2K.trans (by omega)
  have hbl_s2 : bitLen ((2 * K) ^ 4) ≤ 2 * K ^ 3 :=
    (bitLen_pow_le (a := 2 * K) (by decide)).trans
      ((Nat.mul_le_mul_left 4 hb2K).trans h4K)
  have hsd : huaParamSCProg.SafeDiv ![d] := by
    rw [huaParamSCProg, ArithSLP.step_eq_snoc, ArithSLP.safeDiv_snoc,
      ArithSLP.step_eq_snoc, ArithSLP.safeDiv_snoc]
    exact ⟨⟨hsd0, by simp⟩, by simp⟩
  have hex : huaParamSCProg.ExactSub ![d] := by
    rw [huaParamSCProg, ArithSLP.step_eq_snoc, ArithSLP.exactSub_snoc,
      ArithSLP.step_eq_snoc, ArithSLP.exactSub_snoc]
    exact ⟨⟨hex0, by simp⟩, by simp⟩
  have hbl : bitLen (huaParamSCProg.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
    rw [huaParamSCProg, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc,
      ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc, bitLen_max, bitLen_max,
      max_le_iff, max_le_iff]
    refine ⟨⟨hbl0, ?_⟩, ?_⟩
    · change bitLen (p1.run ![d] ⟨11, by decide⟩) ≤ 2 * K ^ 3; rwa [h11_1]
    · change bitLen (huaParamSCProg.run ![d] ⟨12, by decide⟩) ≤ 2 * K ^ 3; rwa [h12_2]
  have h10_2 : huaParamSCProg.run ![d] ⟨10, by decide⟩ = K := by
    change (p1.step .pow (.reg 11) (.const 4)).run ![d] ⟨10, by decide⟩ = K
    rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_of_lt _ _ _ (by decide)]; exact h10_1
  exact ⟨h10_2, h11_2, h12_2, hsd, hex, hbl⟩

/-- Hua parameter prefix for Program SO (`12` operations = `H-P1` + `H-P2` + `H-SO`): computes
`K = huaBoxParam d` (`10`), `h = 2 * K` (`11`), and `w = h ^ 3 = (2 * K) ^ 3` (`12`) on `d`. -/
def huaParamSOProg : ArithSLP 1 12 :=
  huaBaseProg
    |>.step .mul (.const 2) (.reg 10)
    |>.step .pow (.reg 11) (.const 3)

/-- Evaluation, safety, exactness, and `maxStepVal` bound for `huaParamSOProg` on `![d]`. -/
theorem huaParamSOProg_spec {d : ℕ} (hd : 2 ≤ d) :
    let K := huaBoxParam d
    huaParamSOProg.run ![d] ⟨10, by decide⟩ = K ∧
      huaParamSOProg.run ![d] ⟨11, by decide⟩ = 2 * K ∧
      huaParamSOProg.run ![d] ⟨12, by decide⟩ = (2 * K) ^ 3 ∧
      huaParamSOProg.SafeDiv ![d] ∧ huaParamSOProg.ExactSub ![d] ∧
      bitLen (huaParamSOProg.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
  set K := huaBoxParam d
  obtain ⟨_, hK0, hsd0, hex0, hbl0⟩ := huaBaseProg_spec hd
  have hK64 := (huaParam_K_ge hd).2.1
  let p1 := huaBaseProg.step .mul (.const 2) (.reg 10)
  have h11_1 : p1.run ![d] ⟨11, by decide⟩ = 2 * K := by
    dsimp only [p1]; rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_self]
    simpa using hK0
  have h10_1 : p1.run ![d] ⟨10, by decide⟩ = K := by
    dsimp only [p1]; rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_of_lt _ _ _ (by decide)]
    exact hK0
  have h11_2 : huaParamSOProg.run ![d] ⟨11, by decide⟩ = 2 * K := by
    change (p1.step .pow (.reg 11) (.const 3)).run ![d] ⟨11, by decide⟩ = 2 * K
    rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_of_lt _ _ _ (by decide)]; exact h11_1
  have h12_2 : huaParamSOProg.run ![d] ⟨12, by decide⟩ = (2 * K) ^ 3 := by
    change (p1.step .pow (.reg 11) (.const 3)).run ![d] ⟨12, by decide⟩ = (2 * K) ^ 3
    rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_self]
    simp only [ArithInstr.eval_def, Operand.eval_reg, Operand.eval_const, ArithOp.eval_pow]
    have h11 : (11 : Fin (1 + 11)) = ⟨11, by decide⟩ := rfl
    rw [h11, h11_1]
  have hb2K : bitLen (2 * K) ≤ bitLen K + 2 := by
    simpa [show bitLen 2 = 2 by decide, add_comm] using bitLen_mul_le 2 K
  have hbK : bitLen K ≤ K := bitLen_le_iff.mpr Nat.lt_two_pow_self
  have h3K : 3 * (bitLen K + 2) ≤ 2 * K ^ 3 := by
    calc 3 * (bitLen K + 2) ≤ 3 * (K + 2) := by omega
      _ ≤ 6 * K := by omega
      _ ≤ 2 * (64 * 64) * K := by omega
      _ ≤ 2 * (K * K) * K := by gcongr
      _ = 2 * K ^ 3 := by ring
  have hbl_s1 : bitLen (2 * K) ≤ 2 * K ^ 3 := hb2K.trans (by omega)
  have hbl_s2 : bitLen ((2 * K) ^ 3) ≤ 2 * K ^ 3 :=
    (bitLen_pow_le (a := 2 * K) (by decide)).trans
      ((Nat.mul_le_mul_left 3 hb2K).trans h3K)
  have hsd : huaParamSOProg.SafeDiv ![d] := by
    rw [huaParamSOProg, ArithSLP.step_eq_snoc, ArithSLP.safeDiv_snoc,
      ArithSLP.step_eq_snoc, ArithSLP.safeDiv_snoc]
    exact ⟨⟨hsd0, by simp⟩, by simp⟩
  have hex : huaParamSOProg.ExactSub ![d] := by
    rw [huaParamSOProg, ArithSLP.step_eq_snoc, ArithSLP.exactSub_snoc,
      ArithSLP.step_eq_snoc, ArithSLP.exactSub_snoc]
    exact ⟨⟨hex0, by simp⟩, by simp⟩
  have hbl : bitLen (huaParamSOProg.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
    rw [huaParamSOProg, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc,
      ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc, bitLen_max, bitLen_max,
      max_le_iff, max_le_iff]
    refine ⟨⟨hbl0, ?_⟩, ?_⟩
    · change bitLen (p1.run ![d] ⟨11, by decide⟩) ≤ 2 * K ^ 3; rwa [h11_1]
    · change bitLen (huaParamSOProg.run ![d] ⟨12, by decide⟩) ≤ 2 * K ^ 3; rwa [h12_2]
  have h10_2 : huaParamSOProg.run ![d] ⟨10, by decide⟩ = K := by
    change (p1.step .pow (.reg 11) (.const 3)).run ![d] ⟨10, by decide⟩ = K
    rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_of_lt _ _ _ (by decide)]; exact h10_1
  exact ⟨h10_2, h11_2, h12_2, hsd, hex, hbl⟩

/-- Hua parameter prefix for squared programs `QC`, `QO`, `QT` (`14` operations =
`H-P1` + `H-P2` + `H-Q`): computes `K = huaBoxParam d` (`10`) and
`w = (4 * huaRootParam d + 2) * (d + 5)` (`14`) on `d`. -/
def huaParamQProg : ArithSLP 1 14 :=
  huaBaseProg
    |>.step .mul (.const 4) (.reg 8)
    |>.step .add (.reg 11) (.const 2)
    |>.step .add (.reg 0) (.const 5)
    |>.step .mul (.reg 12) (.reg 13)

/-- Evaluation, safety, exactness, and `maxStepVal` bound for `huaParamQProg` on `![d]`. -/
theorem huaParamQProg_spec {d : ℕ} (hd : 2 ≤ d) :
    huaParamQProg.run ![d] ⟨10, by decide⟩ = huaBoxParam d ∧
      huaParamQProg.run ![d] ⟨14, by decide⟩ = (4 * huaRootParam d + 2) * (d + 5) ∧
      huaParamQProg.SafeDiv ![d] ∧ huaParamQProg.ExactSub ![d] ∧
      bitLen (huaParamQProg.maxStepVal ![d]) ≤ 2 * (huaBoxParam d) ^ 3 := by
  set K := huaBoxParam d; set r := huaRootParam d
  obtain ⟨hr0, hK0, hsd0, hex0, hbl0⟩ := huaBaseProg_spec hd
  have hK_ge := huaParam_K_ge hd
  have hr_le := huaRootParam_le_two_mul hd
  have hw_le := huaParam_w_le_K hd
  let p1 := huaBaseProg.step .mul (.const 4) (.reg 8)
  let p2 := p1.step .add (.reg 11) (.const 2)
  let p3 := p2.step .add (.reg 0) (.const 5)
  have hprog : huaParamQProg = p3.step .mul (.reg 12) (.reg 13) := rfl
  have h11_1 : p1.run ![d] ⟨11, by decide⟩ = 4 * r := by
    dsimp only [p1]; rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_self]
    simp only [ArithInstr.eval_def, Operand.eval_const, Operand.eval_reg, ArithOp.eval_mul]
    have h8 : (8 : Fin (1 + 10)) = ⟨8, by decide⟩ := rfl
    rw [h8, hr0]
  have h12_2 : p2.run ![d] ⟨12, by decide⟩ = 4 * r + 2 := by
    dsimp only [p2]; rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_self]
    simp only [ArithInstr.eval_def, Operand.eval_reg, Operand.eval_const, ArithOp.eval_add]
    have h11 : (11 : Fin (1 + 11)) = ⟨11, by decide⟩ := rfl
    rw [h11, h11_1]
  have h13_3 : p3.run ![d] ⟨13, by decide⟩ = d + 5 := by
    dsimp only [p3]; rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_self]
    simp only [ArithInstr.eval_def, Operand.eval_reg, Operand.eval_const, ArithOp.eval_add]
    have h0 : (0 : Fin (1 + 12)) = ⟨0, by decide⟩ := rfl
    rw [h0, run_input_val p2 ![d] (i := 0) (by decide) rfl]
    rfl
  have h12_3 : p3.run ![d] ⟨12, by decide⟩ = 4 * r + 2 := by
    dsimp only [p3]; rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_of_lt _ _ _ (by decide)]
    exact h12_2
  have h14_4 : huaParamQProg.run ![d] ⟨14, by decide⟩ = (4 * r + 2) * (d + 5) := by
    rw [hprog, ArithSLP.step_eq_snoc, ArithSLP.run_snoc_self]
    simp only [ArithInstr.eval_def, Operand.eval_reg, ArithOp.eval_mul]
    have h12 : (12 : Fin (1 + 13)) = ⟨12, by decide⟩ := rfl
    have h13 : (13 : Fin (1 + 13)) = ⟨13, by decide⟩ := rfl
    rw [h12, h13, h12_3, h13_3]
  have h10_4 : huaParamQProg.run ![d] ⟨10, by decide⟩ = K := by
    rw [hprog]; dsimp only [p3, p2, p1]
    iterate 4 rw [ArithSLP.step_eq_snoc, ArithSLP.run_snoc_of_lt _ _ _ (by decide)]
    exact hK0
  have hdK := hK_ge.2.2; have hK64 := hK_ge.2.1
  have hle_K : ∀ v, v ≤ K → bitLen v ≤ 2 * K ^ 3 := fun v hv ↦
    (bitLen_le_bitLen hv).trans ((bitLen_le_iff.mpr Nat.lt_two_pow_self).trans
      ((Nat.le_self_pow (by decide) K).trans (Nat.le_mul_of_pos_left _ (by decide))))
  have h4r2_le_K : 4 * r + 2 ≤ K :=
    (Nat.le_mul_of_pos_right (4 * r + 2) (by omega : 0 < d + 5)).trans hw_le
  have hd5_le_K : d + 5 ≤ K :=
    (Nat.le_mul_of_pos_left (d + 5) (by omega : 0 < 4 * r + 2)).trans hw_le
  have hsd : huaParamQProg.SafeDiv ![d] := by
    rw [hprog]; dsimp only [p3, p2, p1]
    iterate 4 rw [ArithSLP.step_eq_snoc, ArithSLP.safeDiv_snoc]
    exact ⟨⟨⟨⟨hsd0, by simp⟩, by simp⟩, by simp⟩, by simp⟩
  have hex : huaParamQProg.ExactSub ![d] := by
    rw [hprog]; dsimp only [p3, p2, p1]
    iterate 4 rw [ArithSLP.step_eq_snoc, ArithSLP.exactSub_snoc]
    exact ⟨⟨⟨⟨hex0, by simp⟩, by simp⟩, by simp⟩, by simp⟩
  have hbl1 : bitLen (p1.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
    dsimp only [p1]; rw [ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc, bitLen_max, max_le_iff]
    refine ⟨hbl0, ?_⟩
    simp only [ArithInstr.eval_def, Operand.eval_const, Operand.eval_reg, ArithOp.eval_mul]
    have h8 : (8 : Fin (1 + 10)) = ⟨8, by decide⟩ := rfl
    rw [h8, hr0]; exact hle_K _ (by omega)
  have hbl2 : bitLen (p2.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
    dsimp only [p2]; rw [ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc, bitLen_max, max_le_iff]
    refine ⟨hbl1, ?_⟩
    simp only [ArithInstr.eval_def, Operand.eval_reg, Operand.eval_const, ArithOp.eval_add]
    have h11 : (11 : Fin (1 + 11)) = ⟨11, by decide⟩ := rfl
    rw [h11, h11_1]; exact hle_K _ h4r2_le_K
  have hbl3 : bitLen (p3.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
    dsimp only [p3]; rw [ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc, bitLen_max, max_le_iff]
    refine ⟨hbl2, ?_⟩
    simp only [ArithInstr.eval_def, Operand.eval_reg, Operand.eval_const, ArithOp.eval_add]
    have h0 : (0 : Fin (1 + 12)) = ⟨0, by decide⟩ := rfl
    rw [h0, run_input_val p2 ![d] (i := 0) (by decide) rfl]
    exact hle_K _ hd5_le_K
  have hbl : bitLen (huaParamQProg.maxStepVal ![d]) ≤ 2 * K ^ 3 := by
    rw [hprog, ArithSLP.step_eq_snoc, ArithSLP.maxStepVal_snoc, bitLen_max, max_le_iff]
    refine ⟨hbl3, ?_⟩
    simp only [ArithInstr.eval_def, Operand.eval_reg, ArithOp.eval_mul]
    have h12 : (12 : Fin (1 + 13)) = ⟨12, by decide⟩ := rfl
    have h13 : (13 : Fin (1 + 13)) = ⟨13, by decide⟩ := rfl
    rw [h12, h13, h12_3, h13_3]; exact hle_K _ hw_le
  exact ⟨h10_4, h14_4, hsd, hex, hbl⟩

/-! ### Precomputed-`C`/`h` default-HW cores (`ArithSLP 4`) -/

/-- Default-HW Program SC core (`91` operations) with precomputed `C = 2 * K` on `(d, K, w, C)`,
returning `(X_1, Y_1)` in registers `(91, 94)`. -/
def scDefaultGivenCProg : ArithSLP 4 91 :=
  ((ArithSLP.nil : ArithSLP 4 0).call scPackedHWProg ![.reg 0, .reg 1, .reg 2])
    |>.call scPostGivenCProg ![.reg 0, .reg 1, .reg 2, .reg 4, .reg 73, .reg 3]

/-- General specification for `scDefaultGivenCProg` on `![d, K, w, 2 * K]`. -/
theorem scDefaultGivenCProg_spec {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let inp : Fin 4 → ℕ := ![d, K, w, 2 * K]
    scDefaultGivenCProg.run inp ⟨91, by decide⟩ = pellX d 1 ∧
      scDefaultGivenCProg.run inp ⟨94, by decide⟩ = pellY d 1 ∧
      scDefaultGivenCProg.SafeDiv inp ∧ scDefaultGivenCProg.ExactSub inp ∧
      bitLen (scDefaultGivenCProg.maxStepVal inp) ≤ 2 ^ (8 * packedSC d K w + 1) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  set inp : Fin 4 → ℕ := ![d, K, w, 2 * K]
  set M := packedSC d K w
  set B := 2 ^ (8 * M + 1)
  set p0 := (ArithSLP.nil : ArithSLP 4 0).call scPackedHWProg ![.reg 0, .reg 1, .reg 2]
  have hw0 := wire3_eq (regs := (ArithSLP.nil : ArithSLP 4 0).run inp)
    (a := 0) (b := 1) (c := 2) (va := d) (vb := K) (vc := w) rfl rfl rfl
  obtain ⟨ht0s, hH0s, hsd0s, hex0s, _, hbl0s⟩ := scPackedHWProg_spec hd hK3 hres
  have hs0 := call_chain (ArithSLP.nil : ArithSLP 4 0) scPackedHWProg _ inp ![d, K, w] hw0
    ⟨trivial, trivial, by simp⟩ ⟨hsd0s, hex0s, hbl0s⟩
  have ht0 : p0.run inp ⟨4, by decide⟩ = K - 1 := run_call_new_val hw0 (j := 0) (by decide) rfl ht0s
  have hH0 : p0.run inp ⟨73, by decide⟩ = M.popcount :=
    run_call_new_val hw0 (j := 69) (by decide) rfl hH0s
  have hw1 := wire6_eq (run_input_val p0 inp (i := 0) (by decide) rfl)
    (run_input_val p0 inp (i := 1) (by decide) rfl)
    (run_input_val p0 inp (i := 2) (by decide) rfl)
    ht0 hH0 (run_input_val p0 inp (i := 3) (by decide) rfl)
  obtain ⟨hx1, hy1, hsd1s, hex1s, hbl1s⟩ :=
    scPostGivenCProg_spec hd hns hK hw (popcount_packedSC_div hd hns hK hw hres heta)
  have hpow : (2 ^ (3 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ M := by
    refine le_trans (Nat.pow_le_pow_right (by positivity) ?_)
      (pow_le_packedSC (d := d) (by omega) hw hres)
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) 1
  have hbl1 : bitLen (scPostGivenCProg.maxStepVal ![d, K, w, K - 1, M.popcount, 2 * K]) ≤ B :=
    hbl1s.trans (two_K_cube_le_two_pow_eight_mul (by decide) hK3 hw hpow)
  have hc := call_chain p0 scPostGivenCProg _ inp _ hw1 hs0 ⟨hsd1s, hex1s, hbl1⟩
  exact ⟨run_call_new_val hw1 (j := 17) (by decide) rfl hx1,
    run_call_new_val hw1 (j := 20) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

/-- Default-HW Program SO core (`97` operations) with precomputed `h = 2 * K` on `(d, K, w, h)`,
returning `(X_1, Y_1)` in registers `(97, 100)`. -/
def soDefaultGivenHProg : ArithSLP 4 97 :=
  ((ArithSLP.nil : ArithSLP 4 0).call soPackedHWProg ![.reg 0, .reg 1, .reg 2])
    |>.call soPostGivenHProg
      ![.reg 0, .reg 1, .reg 2, .reg 4, .reg 69, .reg 8, .reg 9, .reg 3]

/-- General specification for `soDefaultGivenHProg` on `![d, K, w, 2 * K]`. -/
theorem soDefaultGivenHProg_spec {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w) (hmw : 2 * d ≤ 3 * w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let inp : Fin 4 → ℕ := ![d, K, w, 2 * K]
    soDefaultGivenHProg.run inp ⟨97, by decide⟩ = pellX d 1 ∧
      soDefaultGivenHProg.run inp ⟨100, by decide⟩ = pellY d 1 ∧
      soDefaultGivenHProg.SafeDiv inp ∧ soDefaultGivenHProg.ExactSub inp ∧
      bitLen (soDefaultGivenHProg.maxStepVal inp) ≤ 2 ^ (8 * packedSO d K w + 1) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  set inp : Fin 4 → ℕ := ![d, K, w, 2 * K]
  set M := packedSO d K w
  set B := 2 ^ (8 * M + 1)
  set p0 := (ArithSLP.nil : ArithSLP 4 0).call soPackedHWProg ![.reg 0, .reg 1, .reg 2]
  have hw0 := wire3_eq (regs := (ArithSLP.nil : ArithSLP 4 0).run inp)
    (a := 0) (b := 1) (c := 2) (va := d) (vb := K) (vc := w) rfl rfl rfl
  obtain ⟨ht0s, hq1_0s, hq2_0s, hH0s, hsd0s, hex0s, _, hbl0s⟩ := soPackedHWProg_spec hd hK3 hres
  have hs0 := call_chain (ArithSLP.nil : ArithSLP 4 0) soPackedHWProg _ inp ![d, K, w] hw0
    ⟨trivial, trivial, by simp⟩ ⟨hsd0s, hex0s, hbl0s⟩
  have ht0 : p0.run inp ⟨4, by decide⟩ = K - 1 := run_call_new_val hw0 (j := 0) (by decide) rfl ht0s
  have hq1_0 : p0.run inp ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ K :=
    run_call_new_val hw0 (j := 4) (by decide) rfl hq1_0s
  have hq2_0 : p0.run inp ⟨9, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) :=
    run_call_new_val hw0 (j := 5) (by decide) rfl hq2_0s
  have hH0 : p0.run inp ⟨69, by decide⟩ = M.popcount :=
    run_call_new_val hw0 (j := 65) (by decide) rfl hH0s
  have hw1 := wire8_eq (run_input_val p0 inp (i := 0) (by decide) rfl)
    (run_input_val p0 inp (i := 1) (by decide) rfl)
    (run_input_val p0 inp (i := 2) (by decide) rfl)
    ht0 hH0 hq1_0 hq2_0 (run_input_val p0 inp (i := 3) (by decide) rfl)
  obtain ⟨hx1, hy1, hsd1s, hex1s, hbl1s⟩ :=
    soPostGivenHProg_spec hd hns hK (m := 3) (by decide) hw hmw
      (popcount_packedSO_div hd hns hK hw hres heta)
  have hpow := pow_le_packedSO (d := d) (by omega) hw hres
  have hbl_coord : max (2 * K ^ 3) ((2 * 3 + 1) * w * d * K ^ 2) ≤ 2 ^ (8 * M + 1) := by
    have hK_le : K ≤ (K - 1) * K ^ 2 - 1 := by
      have hK1 : 2 ≤ K - 1 := by omega
      have hK2 : 9 ≤ K ^ 2 := by nlinarith
      have hmulK : 2 * K ≤ (K - 1) * K ^ 2 := by nlinarith
      omega
    have h2w_le : 2 ^ (2 * w) ≤ M :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * w ≤ 3 * w)).trans
        ((Nat.le_self_pow (by nlinarith) _).trans hpow)
    have h2K_le : 2 ^ (2 * K) ≤ M := by
      calc 2 ^ (2 * K) = (2 ^ 2) ^ K := by rw [← pow_mul]
        _ ≤ (2 ^ (3 * w)) ^ K :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) K
        _ ≤ M := (Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) hK_le).trans hpow
    have h16 : max (2 * K ^ 3) ((2 * 3 + 1) * w * d * K ^ 2) ≤ 16 * w * K ^ 4 := by
      have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h1 : 2 * K ^ 3 ≤ 16 * w * K ^ 4 := by
        calc 2 * K ^ 3 = 2 * 1 * K ^ 3 := by ring
          _ ≤ 16 * w * K ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul (by decide) hw) h34
      have h2 : (2 * 3 + 1) * w * d * K ^ 2 ≤ 16 * w * K ^ 4 := by
        calc (2 * 3 + 1) * w * d * K ^ 2 ≤ 7 * w * K ^ 2 * K ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdK.le)
          _ = 7 * w * K ^ 4 := by ring
          _ ≤ 16 * w * K ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      exact max_le h1 h2
    have hK4_le : K ^ 4 ≤ 2 ^ (4 * K) := by
      calc K ^ 4 ≤ (2 ^ K) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
        _ = 2 ^ (4 * K) := by rw [← pow_mul, mul_comm]
    have hmul : 16 * w * K ^ 4 < 2 ^ (4 + w + 4 * K) := by
      calc 16 * w * K ^ 4 = (16 * w) * K ^ 4 := rfl
        _ ≤ (16 * w) * 2 ^ (4 * K) := Nat.mul_le_mul_left _ hK4_le
        _ < (16 * 2 ^ w) * 2 ^ (4 * K) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide))
              (by positivity)
        _ = 2 ^ (4 + w + 4 * K) := by
            rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
    have hw_le : w ≤ M := Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_right (by decide) (by omega : w ≤ 2 * w)).trans h2w_le)
    have hK_M : K ≤ M := Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_right (by decide) (by omega : K ≤ 2 * K)).trans h2K_le)
    have hM4 : 4 ≤ M := le_trans (by decide : 4 ≤ 2 ^ 2)
      ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ 2 * w)).trans h2w_le)
    exact h16.trans (hmul.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hc := call_chain p0 soPostGivenHProg _ inp _ hw1 hs0 ⟨hsd1s, hex1s, hbl1s.trans hbl_coord⟩
  exact ⟨run_call_new_val hw1 (j := 27) (by decide) rfl hx1,
    run_call_new_val hw1 (j := 30) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

end Papers.arxiv_2609_28649.SLP
