module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_28649.ArithSLP
public import Papers.arxiv_2609_28649.Counting
public import Papers.arxiv_2609_28649.PackedIntegers
public import Papers.arxiv_2609_28649.PostPrograms
public import Papers.arxiv_2609_28649.PrePrograms
public import Papers.arxiv_2609_28649.Reconstruction
public import Papers.arxiv_2609_28649.Subroutines

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five Straight-Line Programs for Pell's Fundamental Solution

This module constructs and verifies the five fundamental-solution straight-line programs from
Section 5 and Table 1 of the paper taking `(d, K, w)` to `(pellX d 1, pellY d 1)`:

1. `scProg` (`ArithSLP 3 92`, `64` outside HW): signed residual with combined weight
   `x + 2 * K * y`.
2. `soProg` (`ArithSLP 3 98`, `70` outside HW): signed residual with single-coordinate weight `x`.
3. `qcProg` (`ArithSLP 3 123`, `95` outside HW): squared residual with combined weight
   `x + 2 * K * y`.
4. `qoProg` (`ArithSLP 3 129`, `101` outside HW): squared residual with single-coordinate weight
   `x`.
5. `qtProg` (`ArithSLP 3 159`, `103` outside HW): squared residual with two transposed weights
   `x, y`.

For each program, we prove exact output correctness, `SafeDiv`, `ExactSub`, packed-integer `bitLen`
bounds, explicit outside-Hamming-weight intermediate `bitLen` bounds, and full expanded
Hamming-weight `bitLen` bounds (including the uniform `w = (2 * K) ^ 4`, `w = (2 * K) ^ 3`, and
small-box `w = K ^ 6` specializations).

## Main declarations

- **Pre-HW + default HW prefixes**: `scPackedHWProg`, `scPackedHWProg_spec`, `soPackedHWProg`,
  `soPackedHWProg_spec`.
- **Program SC**: `scProg`, `scProg_general_spec`, `scProg_thm`, `scProg_thm_evalPair`,
  `scProg_pow_six_thm`.
- **Program SO**: `soProg`, `soProg_general_spec`, `soProg_thm`, `soProg_thm_evalPair`.
- **Program QC**: `qcProg`, `qcProg_thm`, `qcProg_thm_evalPair`.
- **Program QO**: `qoProg`, `qoProg_thm`, `qoProg_thm_evalPair`.
- **Program QT**: `qtProg`, `qtProg_thm`, `qtProg_thm_evalPair`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:sc}` (`\label{thm:sc}`, lines 822–911): `scProg`, `scProg_general_spec`,
  `scProg_thm`, `scProg_thm_evalPair`, `scProg_pow_six_thm`.
- Section `\label{sec:so}` (`\label{thm:so}`, lines 912–1000): `soProg`, `soProg_general_spec`,
  `soProg_thm`, `soProg_thm_evalPair`.
- Section `\label{sec:qc}` (`\label{thm:qc}`, lines 1002–1052): `qcProg`, `qcProg_thm`,
  `qcProg_thm_evalPair`.
- Section `\label{sec:qo}` (`\label{thm:qo}`, lines 1054–1106): `qoProg`, `qoProg_thm`,
  `qoProg_thm_evalPair`.
- Section `\label{sec:qt}` (`\label{thm:qt}`, lines 1108–1165): `qtProg`, `qtProg_thm`,
  `qtProg_thm_evalPair`.
- Table `\label{tab:cores}` (lines 1178–1198): exact operation counts `92, 98, 123, 129, 159` and
  packed bit-length bounds.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Private intermediate-size and composition helpers -/

private lemma four_mul_le_two_pow_two_mul {K : ℕ} (hK : 3 ≤ K) : 4 * K ≤ 2 ^ (2 * K) := by
  induction K, hK using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; norm_num; ring
    omega

private lemma sixteen_mul_le_two_pow_eight_mul {m K w M : ℕ} (hm : 2 ≤ m) (hK : 3 ≤ K)
    (hw : 1 ≤ w) (hM : (2 ^ (m * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ M) :
    16 * w * K ^ 4 ≤ 2 ^ (8 * M + 1) := by
  have hK1 : 2 ≤ K - 1 := by omega
  have hK2 : 9 ≤ K ^ 2 := by nlinarith
  have hmul1 : 18 ≤ (K - 1) * K ^ 2 := by nlinarith
  have hmulK : 2 * K ≤ (K - 1) * K ^ 2 := by nlinarith
  have h1_pos : 1 ≤ (K - 1) * K ^ 2 - 1 := by omega
  have hK_le : K ≤ (K - 1) * K ^ 2 - 1 := by omega
  have h2w_le_M : 2 ^ (2 * w) ≤ M :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.mul_le_mul_right w hm)).trans
      ((Nat.le_self_pow (by omega : (K - 1) * K ^ 2 - 1 ≠ 0) _).trans hM)
  have h2K_le_M : 2 ^ (2 * K) ≤ M := by
    calc 2 ^ (2 * K) = (2 ^ 2) ^ K := by rw [← pow_mul]
      _ ≤ (2 ^ (m * w)) ^ K :=
          Nat.pow_le_pow_left
            (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by nlinarith : 2 ≤ m * w)) K
      _ ≤ (2 ^ (m * w)) ^ ((K - 1) * K ^ 2 - 1) :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) hK_le
      _ ≤ M := hM
  have hw_le_M : w ≤ M := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide)
    (by omega : w ≤ 2 * w)).trans h2w_le_M)
  have h4K_le_2K : 4 * K ≤ 2 ^ (2 * K) := four_mul_le_two_pow_two_mul hK
  have hM4 : 4 ≤ M := le_trans (by decide : 4 ≤ 2 ^ 2)
    ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ 2 * w)).trans h2w_le_M)
  have hK4_le : K ^ 4 ≤ 2 ^ (4 * K) := by
    calc K ^ 4 ≤ (2 ^ K) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
      _ = 2 ^ (4 * K) := by rw [← pow_mul, mul_comm]
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hmul : 16 * w * K ^ 4 < 2 ^ (4 + w + 4 * K) := by
    calc 16 * w * K ^ 4 = (16 * w) * K ^ 4 := rfl
      _ ≤ (16 * w) * 2 ^ (4 * K) := Nat.mul_le_mul_left _ hK4_le
      _ < (16 * 2 ^ w) * 2 ^ (4 * K) := by
          exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hw_lt (by decide))
            (by positivity)
      _ = 2 ^ (4 + w + 4 * K) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
  exact hmul.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private lemma one_le_w_of_abs_res {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) : 1 ≤ w := by
  have h0K := abs_lt.mp (hres 0 (by omega) (K - 1) (by omega))
  rw [pellResidual_def] at h0K
  norm_num at h0K
  by_contra h0; rw [show w = 0 by omega] at h0K
  have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hK1Z : (2 : ℤ) ≤ ((K - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ K - 1)
  nlinarith

private lemma two_K_cube_le_mul_cube {c w K : ℕ} (hc : 2 ≤ c) (hw : 1 ≤ w) :
    2 * K ^ 3 ≤ c * w * K ^ 3 := by
  calc 2 * K ^ 3 = 2 * 1 * K ^ 3 := by ring
    _ ≤ c * w * K ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hw)

private lemma two_K_cube_le_mul_pow_four {c w K : ℕ} (hc : 2 ≤ c) (hw : 1 ≤ w) (hK : 1 ≤ K) :
    2 * K ^ 3 ≤ c * w * K ^ 4 := by
  have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by decide)
  calc 2 * K ^ 3 ≤ c * w * K ^ 3 := two_K_cube_le_mul_cube hc hw
    _ ≤ c * w * K ^ 4 := Nat.mul_le_mul_left _ h34

private lemma two_mul_d_lt_three_mul_two_K_cube {d K : ℕ} (hK : 3 ≤ K) (hdK : d < K ^ 2) :
    2 * d ≤ 3 * (2 * K) ^ 3 := by
  have h2K : 2 * K ^ 2 ≤ K ^ 3 := by
    calc 2 * K ^ 2 ≤ K * K ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = K ^ 3 := by ring
  nlinarith

private lemma defaultHW_call_step {k m₀ M B B_out : ℕ} (p : ArithSLP k m₀) (inp : Fin k → ℕ)
    {rM : ℕ} (hrM : rM < k + m₀) (hM : p.run inp ⟨rM, hrM⟩ = M) (hM1 : 1 ≤ M)
    (hs : p.SafeDiv inp ∧ p.ExactSub inp ∧ bitLen (p.maxStepVal inp) ≤ B)
    (hB : B ≤ B_out) (hM_out : 2 ^ (8 * M + 1) ≤ B_out) :
    let prog := p.call hwDefaultProg ![.reg ⟨rM, hrM⟩]
    prog.run inp ⟨k + m₀ + 27, by omega⟩ = M.popcount ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ B_out := by
  have hw := wire1_eq hM
  have hc := call_chain p hwDefaultProg _ inp ![M] hw
    ⟨hs.1, hs.2.1, hs.2.2.trans hB⟩
    ⟨hwDefaultProg_safeDiv hM1, hwDefaultProg_exactSub hM1,
      (hwDefaultProg_bitLen_maxStepVal_le hM1).trans hM_out⟩
  exact ⟨run_call_new_val hw (j := 27) (by decide) rfl (hwDefaultProg_run hM1),
    hc.1, hc.2.1, hc.2.2⟩

private lemma maxStepVal_scProg_split {k m₀ m₁ m₂ : ℕ} (pre : ArithSLP k m₀)
    (hwSub : ArithSLP 1 m₁) (post : ArithSLP 5 m₂)
    (w1 : Fin 1 → Operand (k + m₀)) (w2 : Fin 5 → Operand (k + (m₀ + m₁))) (inp : Fin k → ℕ) :
    ((pre.call hwSub w1).call post w2).maxStepVal inp =
      max (max (pre.maxStepVal inp)
          (post.maxStepVal (fun i ↦ (w2 i).eval ((pre.call hwSub w1).run inp))))
        (hwSub.maxStepVal (fun i ↦ (w1 i).eval (pre.run inp))) := by
  rw [ArithSLP.maxStepVal_call, ArithSLP.maxStepVal_call]; ac_rfl

/-! ### Shared pre-HW + default-HW prefixes for `SC`/`SO` -/

/-- `70`-operation prefix of Program SC (`scPreProg` + `hwDefaultProg` on register `44`), returning
`t = K - 1` (`3`) and `H_M = (packedSC d K w).popcount` (`72`). -/
def scPackedHWProg : ArithSLP 3 70 :=
  scPreProg.call hwDefaultProg ![.reg 44]

/-- Specification for `scPackedHWProg`: computes `t = K - 1` (`3`) and `(packedSC d K w).popcount`
(`72`), satisfies `SafeDiv` and `ExactSub`, has `bitLen (scPreProg.maxStepVal)` at most
`12 * w * K ^ 4`, and has `bitLen (scPackedHWProg.maxStepVal)` at most
`2 ^ (8 * packedSC d K w + 1)`. -/
theorem scPackedHWProg_spec {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    scPackedHWProg.run ![d, K, w] ⟨3, by decide⟩ = K - 1 ∧
      scPackedHWProg.run ![d, K, w] ⟨72, by decide⟩ = (packedSC d K w).popcount ∧
      scPackedHWProg.SafeDiv ![d, K, w] ∧ scPackedHWProg.ExactSub ![d, K, w] ∧
      bitLen (scPreProg.maxStepVal ![d, K, w]) ≤ 12 * w * K ^ 4 ∧
      bitLen (scPackedHWProg.maxStepVal ![d, K, w]) ≤ 2 ^ (8 * packedSC d K w + 1) := by
  obtain ⟨ht0, hM0, hsd0, hex0, hbl0⟩ := scPreProg_spec hd hK hres
  have hw1 : 1 ≤ w := one_le_w_of_abs_res hd hK hres
  have hpow := pow_le_packedSC (d := d) (by omega : 2 ≤ K) hw1 hres
  have hM1 : 1 ≤ packedSC d K w := one_le_packedSC (by omega) hw1 hres
  have hB : 12 * w * K ^ 4 ≤ 2 ^ (8 * packedSC d K w + 1) := by
    have hpow' : (2 ^ (3 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedSC d K w := by
      refine le_trans (Nat.pow_le_pow_right (by positivity) ?_) hpow
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) 1
    exact (by nlinarith : 12 * w * K ^ 4 ≤ 16 * w * K ^ 4).trans
      (sixteen_mul_le_two_pow_eight_mul (by decide) hK hw1 hpow')
  obtain ⟨hH, hsd1, hex1, hbl1⟩ :=
    defaultHW_call_step scPreProg ![d, K, w] (rM := 44) (by decide) hM0 hM1
      ⟨hsd0, hex0, hbl0⟩ hB le_rfl
  exact ⟨run_call_old_val (by decide) ht0, hH, hsd1, hex1, hbl0, hbl1⟩

/-- `66`-operation prefix of Program SO (`soPreProg` + `hwDefaultProg` on register `40`), returning
`t` (`3`), `q_1` (`7`), `q_2` (`8`), and `H_M = (packedSO d K w).popcount` (`68`). -/
def soPackedHWProg : ArithSLP 3 66 :=
  soPreProg.call hwDefaultProg ![.reg 40]

/-- Specification for `soPackedHWProg`: computes `t = K - 1` (`3`), `(2 ^ (3 * w)) ^ K` (`7`),
`(2 ^ (3 * w)) ^ (K ^ 2)` (`8`), and `(packedSO d K w).popcount` (`68`), satisfies `SafeDiv` and
`ExactSub`, has `bitLen (soPreProg.maxStepVal)` at most `9 * w * K ^ 3`, and has
`bitLen (soPackedHWProg.maxStepVal)` at most `2 ^ (8 * packedSO d K w + 1)`. -/
theorem soPackedHWProg_spec {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    soPackedHWProg.run ![d, K, w] ⟨3, by decide⟩ = K - 1 ∧
      soPackedHWProg.run ![d, K, w] ⟨7, by decide⟩ = (2 ^ (3 * w)) ^ K ∧
      soPackedHWProg.run ![d, K, w] ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) ∧
      soPackedHWProg.run ![d, K, w] ⟨68, by decide⟩ = (packedSO d K w).popcount ∧
      soPackedHWProg.SafeDiv ![d, K, w] ∧ soPackedHWProg.ExactSub ![d, K, w] ∧
      bitLen (soPreProg.maxStepVal ![d, K, w]) ≤ 9 * w * K ^ 3 ∧
      bitLen (soPackedHWProg.maxStepVal ![d, K, w]) ≤ 2 ^ (8 * packedSO d K w + 1) := by
  obtain ⟨ht0, hq1_0, hq2_0, hM0, hsd0, hex0, hbl0⟩ := soPreProg_spec hd hK hres
  have hw1 : 1 ≤ w := one_le_w_of_abs_res hd hK hres
  have hpow := pow_le_packedSO (d := d) (by omega : 2 ≤ K) hw1 hres
  have hM1 : 1 ≤ packedSO d K w := one_le_packedSO (by omega) hw1 hres
  have hB : 9 * w * K ^ 3 ≤ 2 ^ (8 * packedSO d K w + 1) := by
    have h9 : 9 * w * K ^ 3 ≤ 16 * w * K ^ 4 := by nlinarith
    exact h9.trans (sixteen_mul_le_two_pow_eight_mul (by decide) hK hw1 hpow)
  obtain ⟨hH, hsd1, hex1, hbl1⟩ :=
    defaultHW_call_step soPreProg ![d, K, w] (rM := 40) (by decide) hM0 hM1
      ⟨hsd0, hex0, hbl0⟩ hB le_rfl
  exact ⟨run_call_old_val (by decide) ht0, run_call_old_val (by decide) hq1_0,
    run_call_old_val (by decide) hq2_0, hH, hsd1, hex1, hbl0, hbl1⟩

/-! ### Program SC (`92` total operations, `64` outside Hamming weight) -/

/-- Program SC (`92` operations total, `64` outside `hwDefaultProg`) on `(d, K, w)`: encodes signed
residuals with combined weight `x + 2 * K * y`, outputting `(X_1, Y_1)` in registers `91` and `94`.
-/
def scProg : ArithSLP 3 92 :=
  scPackedHWProg.call scPostProg ![.reg 0, .reg 1, .reg 2, .reg 3, .reg 72]

/-- General correctness, safety, exactness, packed bit-length, outside-HW intermediate bit-length,
and expanded intermediate bit-length theorem for `scProg` under any valid signed width `w`. -/
theorem scProg_general_spec {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    scProg.run inp ⟨91, by decide⟩ = pellX d 1 ∧
      scProg.run inp ⟨94, by decide⟩ = pellY d 1 ∧
      scProg.SafeDiv inp ∧ scProg.ExactSub inp ∧
      bitLen (packedSC d K w) ≤ 3 * w * (2 * K + 1) * K ^ 3 ∧
      bitLen (max (scPreProg.maxStepVal inp)
        (scPostProg.maxStepVal ![d, K, w, K - 1, (packedSC d K w).popcount])) ≤
        12 * w * K ^ 4 ∧
      bitLen (scProg.maxStepVal inp) ≤ 2 ^ (8 * packedSC d K w + 1) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  obtain ⟨ht0, hH0, hsd0, hex0, hpre_bl, hbl0⟩ := scPackedHWProg_spec hd hK3 hres
  set inp : Fin 3 → ℕ := ![d, K, w]
  have hw_post := wire5_eq (run_input_val scPackedHWProg inp (i := 0) (by decide) rfl)
    (run_input_val scPackedHWProg inp (i := 1) (by decide) rfl)
    (run_input_val scPackedHWProg inp (i := 2) (by decide) rfl) ht0 hH0
  have hH_div := popcount_packedSC_div hd hns hK hw hres heta
  obtain ⟨hx1, hy1, hsd1, hex1, hpost_bl⟩ := scPostProg_spec hd hns hK hw hH_div
  have h2K3_le : 2 * K ^ 3 ≤ 12 * w * K ^ 4 :=
    two_K_cube_le_mul_pow_four (by decide) hw (by omega)
  have hout_bl :
      bitLen (max (scPreProg.maxStepVal inp)
        (scPostProg.maxStepVal ![d, K, w, K - 1, (packedSC d K w).popcount])) ≤
        12 * w * K ^ 4 := by
    rw [bitLen_max, max_le_iff]; exact ⟨hpre_bl, hpost_bl.trans h2K3_le⟩
  have hpow : (2 ^ (3 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedSC d K w := by
    refine le_trans (Nat.pow_le_pow_right (by positivity) ?_)
      (pow_le_packedSC (d := d) (by omega) hw hres)
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) 1
  have hpost_exp : bitLen (scPostProg.maxStepVal ![d, K, w, K - 1, (packedSC d K w).popcount]) ≤
      2 ^ (8 * packedSC d K w + 1) :=
    (hpost_bl.trans h2K3_le).trans
      ((by nlinarith : 12 * w * K ^ 4 ≤ 16 * w * K ^ 4).trans
        (sixteen_mul_le_two_pow_eight_mul (by decide) hK3 hw hpow))
  have hc := call_chain scPackedHWProg scPostProg _ inp _ hw_post
    ⟨hsd0, hex0, hbl0⟩ ⟨hsd1, hex1, hpost_exp⟩
  exact ⟨run_call_new_val hw_post (j := 18) (by decide) rfl hx1,
    run_call_new_val hw_post (j := 21) (by decide) rfl hy1,
    hc.1, hc.2.1, bitLen_packedSC_le (by omega) hw hres, hout_bl, hc.2.2⟩

/-- Theorem `\label{thm:sc}`: for nonsquare `d ≥ 2`, `K > pellX d 1`, `64 ≤ K`, and
`w = (2 * K) ^ 4`, `scProg` outputs `(pellX d 1, pellY d 1)` in registers `(91, 94)`, satisfies
`SafeDiv` and `ExactSub`, has packed bit length at most `3 * w * (2 * K + 1) * K ^ 3`
(`≤ 144 * K ^ 8`), has outside-HW intermediate bit length at most `192 * K ^ 8`, and has full
intermediate bit length at most `2 ^ (8 * packedSC d K w + 1)`. -/
theorem scProg_thm {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    let w := (2 * K) ^ 4
    let inp : Fin 3 → ℕ := ![d, K, w]
    scProg.run inp ⟨91, by decide⟩ = pellX d 1 ∧
      scProg.run inp ⟨94, by decide⟩ = pellY d 1 ∧
      scProg.SafeDiv inp ∧ scProg.ExactSub inp ∧
      bitLen (packedSC d K w) ≤ 3 * w * (2 * K + 1) * K ^ 3 ∧
      bitLen (packedSC d K w) ≤ 144 * K ^ 8 ∧
      bitLen (max (scPreProg.maxStepVal inp)
        (scPostProg.maxStepVal ![d, K, w, K - 1, (packedSC d K w).popcount])) ≤ 192 * K ^ 8 ∧
      bitLen (scProg.maxStepVal inp) ≤ 2 ^ (8 * packedSC d K w + 1) := by
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hw1 : 1 ≤ (2 * K) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have hK4 := K_pow_four_lt_two_pow (K := K) (w := (2 * K) ^ 4) (by nlinarith [sq_nonneg K])
  obtain ⟨hx1, hy1, hsd, hex, hpack, hout, hfull⟩ :=
    scProg_general_spec hd hns hK hw1
      (fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4))
      (eta_combined_lt_two_mul_pow_four hK64 hd hdK)
  have h144 : 3 * (2 * K) ^ 4 * (2 * K + 1) * K ^ 3 ≤ 144 * K ^ 8 := by
    have hK_pos : 1 ≤ K := by omega
    calc 3 * (2 * K) ^ 4 * (2 * K + 1) * K ^ 3
        = 48 * K ^ 7 * (2 * K + 1) := by ring
      _ ≤ 48 * K ^ 7 * (3 * K) := Nat.mul_le_mul_left _ (by omega)
      _ = 144 * K ^ 8 := by ring
  have h192 : 12 * (2 * K) ^ 4 * K ^ 4 = 192 * K ^ 8 := by ring
  exact ⟨hx1, hy1, hsd, hex, hpack, hpack.trans h144, hout.trans_eq h192, hfull⟩

/-- Bundled `evalPair` form of `scProg_thm` at output registers `(91, 94)`. -/
theorem scProg_thm_evalPair {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    scProg.evalPair ⟨91, by decide⟩ ⟨94, by decide⟩ ![d, K, (2 * K) ^ 4] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := scProg_thm hd hns hK hK64
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Small-box variant of Program SC (`sec:sc`): for every nonsquare `d ≥ 2` and every
`K > pellX d 1` (without `64 ≤ K`), width `w = K ^ 6` returns `(pellX d 1, pellY d 1)`, satisfies
`SafeDiv` and `ExactSub`, has packed bit length at most `9 * K ^ 10`, outside-HW intermediate bit
length at most `12 * K ^ 10`, and full intermediate bit length at most
`2 ^ (8 * packedSC d K (K ^ 6) + 1)`. -/
theorem scProg_pow_six_thm {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) :
    let w := K ^ 6
    let inp : Fin 3 → ℕ := ![d, K, w]
    scProg.run inp ⟨91, by decide⟩ = pellX d 1 ∧
      scProg.run inp ⟨94, by decide⟩ = pellY d 1 ∧
      scProg.SafeDiv inp ∧ scProg.ExactSub inp ∧
      bitLen (packedSC d K w) ≤ 9 * K ^ 10 ∧
      bitLen (max (scPreProg.maxStepVal inp)
        (scPostProg.maxStepVal ![d, K, w, K - 1, (packedSC d K w).popcount])) ≤ 12 * K ^ 10 ∧
      bitLen (scProg.maxStepVal inp) ≤ 2 ^ (8 * packedSC d K w + 1) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hw1 : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega)
  have h4K : 4 * K ≤ K ^ 6 := by
    have h45 : 4 ≤ K ^ 5 := le_trans (by decide : 4 ≤ 3 ^ 5) (Nat.pow_le_pow_left hK3 5)
    calc 4 * K ≤ K ^ 5 * K := Nat.mul_le_mul_right K h45
      _ = K ^ 6 := by ring
  have hK4 := K_pow_four_lt_two_pow h4K
  obtain ⟨hx1, hy1, hsd, hex, hpack, hout, hfull⟩ :=
    scProg_general_spec hd hns hK hw1
      (fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4))
      (eta_combined_lt_pow_six hK3 hd hdK)
  have h9 : 3 * K ^ 6 * (2 * K + 1) * K ^ 3 ≤ 9 * K ^ 10 := by
    calc 3 * K ^ 6 * (2 * K + 1) * K ^ 3 = 3 * K ^ 9 * (2 * K + 1) := by ring
      _ ≤ 3 * K ^ 9 * (3 * K) := Nat.mul_le_mul_left _ (by omega)
      _ = 9 * K ^ 10 := by ring
  have h12 : 12 * K ^ 6 * K ^ 4 = 12 * K ^ 10 := by ring
  exact ⟨hx1, hy1, hsd, hex, hpack.trans h9, hout.trans_eq h12, hfull⟩

/-! ### Program SO (`98` total operations, `70` outside Hamming weight) -/

/-- Program SO (`98` operations total, `70` outside `hwDefaultProg`) on `(d, K, w)`: encodes signed
residuals with single-coordinate weight `x` and recovers `B` via `Coord`, outputting
`(X_1, Y_1)` in registers `97` and `100`. -/
def soProg : ArithSLP 3 98 :=
  soPackedHWProg.call soPostProg
    ![.reg 0, .reg 1, .reg 2, .reg 3, .reg 68, .reg 7, .reg 8]

/-- General correctness, safety, exactness, packed bit-length, outside-HW intermediate bit-length,
and expanded intermediate bit-length theorem for `soProg` under any valid signed width `w` with
`2 * d ≤ 3 * w`. -/
theorem soProg_general_spec {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w) (hmw : 2 * d ≤ 3 * w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    soProg.run inp ⟨97, by decide⟩ = pellX d 1 ∧
      soProg.run inp ⟨100, by decide⟩ = pellY d 1 ∧
      soProg.SafeDiv inp ∧ soProg.ExactSub inp ∧
      bitLen (packedSO d K w) ≤ 3 * w * K ^ 3 ∧
      bitLen (max (soPreProg.maxStepVal inp)
        (soPostProg.maxStepVal ![d, K, w, K - 1, (packedSO d K w).popcount,
          (2 ^ (3 * w)) ^ K, (2 ^ (3 * w)) ^ (K ^ 2)])) ≤
        9 * w * K ^ 3 + 7 * w * d * K ^ 2 ∧
      bitLen (soProg.maxStepVal inp) ≤ 2 ^ (8 * packedSO d K w + 1) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  obtain ⟨ht0, hq1_0, hq2_0, hH0, hsd0, hex0, hpre_bl, hbl0⟩ := soPackedHWProg_spec hd hK3 hres
  set inp : Fin 3 → ℕ := ![d, K, w]
  have hw_post := wire7_eq (run_input_val soPackedHWProg inp (i := 0) (by decide) rfl)
    (run_input_val soPackedHWProg inp (i := 1) (by decide) rfl)
    (run_input_val soPackedHWProg inp (i := 2) (by decide) rfl) ht0 hH0 hq1_0 hq2_0
  have hH_div := popcount_packedSO_div hd hns hK hw hres heta
  obtain ⟨hx1, hy1, hsd1, hex1, hpost_bl⟩ :=
    soPostProg_spec hd hns hK (m := 3) (by decide) hw hmw hH_div
  have h2K3_le : 2 * K ^ 3 ≤ 9 * w * K ^ 3 := two_K_cube_le_mul_cube (by decide) hw
  have hpost_sum : max (2 * K ^ 3) ((2 * 3 + 1) * w * d * K ^ 2) ≤
      9 * w * K ^ 3 + 7 * w * d * K ^ 2 := by
    rw [show 2 * 3 + 1 = 7 by decide]
    exact max_le (h2K3_le.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  have hout_bl :
      bitLen (max (soPreProg.maxStepVal inp)
        (soPostProg.maxStepVal ![d, K, w, K - 1, (packedSO d K w).popcount,
          (2 ^ (3 * w)) ^ K, (2 ^ (3 * w)) ^ (K ^ 2)])) ≤
        9 * w * K ^ 3 + 7 * w * d * K ^ 2 := by
    rw [bitLen_max, max_le_iff]
    exact ⟨hpre_bl.trans (Nat.le_add_right _ _), hpost_bl.trans hpost_sum⟩
  have hpow := pow_le_packedSO (d := d) (by omega : 2 ≤ K) hw hres
  have h16 : 9 * w * K ^ 3 + 7 * w * d * K ^ 2 ≤ 16 * w * K ^ 4 := by
    have hK34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hpost_exp : bitLen (soPostProg.maxStepVal ![d, K, w, K - 1, (packedSO d K w).popcount,
      (2 ^ (3 * w)) ^ K, (2 ^ (3 * w)) ^ (K ^ 2)]) ≤ 2 ^ (8 * packedSO d K w + 1) :=
    (hpost_bl.trans hpost_sum).trans
      (h16.trans (sixteen_mul_le_two_pow_eight_mul (by decide) hK3 hw hpow))
  have hc := call_chain soPackedHWProg soPostProg _ inp _ hw_post
    ⟨hsd0, hex0, hbl0⟩ ⟨hsd1, hex1, hpost_exp⟩
  exact ⟨run_call_new_val hw_post (j := 28) (by decide) rfl hx1,
    run_call_new_val hw_post (j := 31) (by decide) rfl hy1,
    hc.1, hc.2.1, bitLen_packedSO_le (by omega) hw hres, hout_bl, hc.2.2⟩

/-- Theorem `\label{thm:so}`: for nonsquare `d ≥ 2`, `K > pellX d 1`, `64 ≤ K`, and
`w = (2 * K) ^ 3`, `soProg` outputs `(pellX d 1, pellY d 1)` in registers `(97, 100)`, satisfies
`SafeDiv` and `ExactSub`, has packed bit length at most `3 * w * K ^ 3 = 24 * K ^ 6`, has
outside-HW intermediate bit length at most `72 * K ^ 6 + 56 * d * K ^ 5` (`≤ 128 * K ^ 6` when
`d ≤ K`), and has full intermediate bit length at most `2 ^ (8 * packedSO d K w + 1)`. -/
theorem soProg_thm {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    let w := (2 * K) ^ 3
    let inp : Fin 3 → ℕ := ![d, K, w]
    soProg.run inp ⟨97, by decide⟩ = pellX d 1 ∧
      soProg.run inp ⟨100, by decide⟩ = pellY d 1 ∧
      soProg.SafeDiv inp ∧ soProg.ExactSub inp ∧
      bitLen (packedSO d K w) ≤ 24 * K ^ 6 ∧
      bitLen (max (soPreProg.maxStepVal inp)
        (soPostProg.maxStepVal ![d, K, w, K - 1, (packedSO d K w).popcount,
          (2 ^ (3 * w)) ^ K, (2 ^ (3 * w)) ^ (K ^ 2)])) ≤ 72 * K ^ 6 + 56 * d * K ^ 5 ∧
      (d ≤ K → bitLen (max (soPreProg.maxStepVal inp)
        (soPostProg.maxStepVal ![d, K, w, K - 1, (packedSO d K w).popcount,
          (2 ^ (3 * w)) ^ K, (2 ^ (3 * w)) ^ (K ^ 2)])) ≤ 128 * K ^ 6) ∧
      bitLen (soProg.maxStepVal inp) ≤ 2 ^ (8 * packedSO d K w + 1) := by
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 : 1 ≤ (2 * K) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  have hmw : 2 * d ≤ 3 * (2 * K) ^ 3 := two_mul_d_lt_three_mul_two_K_cube hK3 hdK
  have hK4 := K_pow_four_lt_two_pow (K := K) (w := (2 * K) ^ 3) (by nlinarith)
  obtain ⟨hx1, hy1, hsd, hex, hpack, hout, hfull⟩ :=
    soProg_general_spec hd hns hK hw1 hmw
      (fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4))
      (eta_fst_lt_two_mul_pow_three hK64 hd hdK)
  have h24 : 3 * (2 * K) ^ 3 * K ^ 3 = 24 * K ^ 6 := by ring
  have hsum : 9 * (2 * K) ^ 3 * K ^ 3 + 7 * (2 * K) ^ 3 * d * K ^ 2 =
      72 * K ^ 6 + 56 * d * K ^ 5 := by ring
  refine ⟨hx1, hy1, hsd, hex, hpack.trans_eq h24, hout.trans_eq hsum, fun hd_le_K ↦ ?_, hfull⟩
  exact (hout.trans_eq hsum).trans (by
    have h1 : 56 * d * K ^ 5 ≤ 56 * K ^ 6 := by
      calc 56 * d * K ^ 5 ≤ 56 * K * K ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 56 hd_le_K)
        _ = 56 * K ^ 6 := by ring
    omega)

/-- Bundled `evalPair` form of `soProg_thm` at output registers `(97, 100)`. -/
theorem soProg_thm_evalPair {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    soProg.evalPair ⟨97, by decide⟩ ⟨100, by decide⟩ ![d, K, (2 * K) ^ 3] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := soProg_thm hd hns hK hK64
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-! ### Program QC (`123` total operations, `95` outside Hamming weight) -/

/-- Program QC (`123` operations total, `95` outside `hwDefaultProg`) on `(d, K, w)`: encodes
squared residuals with combined weight `x + 2 * K * y`, outputting `(X_1, Y_1)` in registers `122`
and `125`. -/
def qcProg : ArithSLP 3 123 :=
  ((qcPreProg.call hwDefaultProg ![.reg 75])
    |>.call scPostProg ![.reg 0, .reg 1, .reg 2, .reg 3, .reg 103])

/-- Theorem `\label{thm:qc}`: for nonsquare `d ≥ 2`, `K > pellX d 1`, and `d ^ 2 * K ^ 4 ≤ 2 ^ w`,
`qcProg` outputs `(pellX d 1, pellY d 1)` in registers `(122, 125)`, satisfies `SafeDiv` and
`ExactSub`, has packed bit length at most `2 * w * (2 * K + 1) * K ^ 3`, has outside-HW
intermediate bit length at most `12 * w * K ^ 4`, and has full intermediate bit length at most
`2 ^ (8 * packedQC d K w + 1)`. -/
theorem qcProg_thm {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    qcProg.run inp ⟨122, by decide⟩ = pellX d 1 ∧
      qcProg.run inp ⟨125, by decide⟩ = pellY d 1 ∧
      qcProg.SafeDiv inp ∧ qcProg.ExactSub inp ∧
      bitLen (packedQC d K w) ≤ 2 * w * (2 * K + 1) * K ^ 3 ∧
      bitLen (max (qcPreProg.maxStepVal inp)
        (scPostProg.maxStepVal ![d, K, w, K - 1, (packedQC d K w).popcount])) ≤
        12 * w * K ^ 4 ∧
      bitLen (qcProg.maxStepVal inp) ≤ 2 ^ (8 * packedQC d K w + 1) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  obtain ⟨ht0, hM0, hsd0, hex0, hpre_bl⟩ := qcPreProg_spec hd hK3 hw
  set inp : Fin 3 → ℕ := ![d, K, w]
  have hpow : (2 ^ (2 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedQC d K w := by
    refine le_trans (Nat.pow_le_pow_right (by positivity) ?_) (pow_le_packedQC hd hK3 hw)
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) 1
  have hM1 : 1 ≤ packedQC d K w := one_le_packedQC hd hK3 hw
  have h12_exp : 12 * w * K ^ 4 ≤ 2 ^ (8 * packedQC d K w + 1) :=
    (by nlinarith : 12 * w * K ^ 4 ≤ 16 * w * K ^ 4).trans
      (sixteen_mul_le_two_pow_eight_mul le_rfl hK3 hw1 hpow)
  obtain ⟨hH0, hsd1, hex1, hbl1⟩ :=
    defaultHW_call_step qcPreProg inp (rM := 75) (by decide) hM0 hM1
      ⟨hsd0, hex0, hpre_bl⟩ h12_exp le_rfl
  have hw_post := wire5_eq (run_input_val (qcPreProg.call hwDefaultProg ![.reg 75])
      inp (i := 0) (by decide) rfl)
    (run_input_val (qcPreProg.call hwDefaultProg ![.reg 75]) inp (i := 1) (by decide) rfl)
    (run_input_val (qcPreProg.call hwDefaultProg ![.reg 75]) inp (i := 2) (by decide) rfl)
    (run_call_old_val (by decide) ht0) hH0
  have hH_div := popcount_packedQC_div hd hns hK hw
  obtain ⟨hx1, hy1, hsd2, hex2, hpost_bl⟩ := scPostProg_spec hd hns hK hw1 hH_div
  have h2K3_le : 2 * K ^ 3 ≤ 12 * w * K ^ 4 :=
    two_K_cube_le_mul_pow_four (by decide) hw1 (by omega)
  have hout_bl :
      bitLen (max (qcPreProg.maxStepVal inp)
        (scPostProg.maxStepVal ![d, K, w, K - 1, (packedQC d K w).popcount])) ≤
        12 * w * K ^ 4 := by
    rw [bitLen_max, max_le_iff]; exact ⟨hpre_bl, hpost_bl.trans h2K3_le⟩
  have hc := call_chain (qcPreProg.call hwDefaultProg ![.reg 75]) scPostProg _ inp _ hw_post
    ⟨hsd1, hex1, hbl1⟩ ⟨hsd2, hex2, (hpost_bl.trans h2K3_le).trans h12_exp⟩
  exact ⟨run_call_new_val hw_post (j := 18) (by decide) rfl hx1,
    run_call_new_val hw_post (j := 21) (by decide) rfl hy1,
    hc.1, hc.2.1, bitLen_packedQC_le hd hK3 hw, hout_bl, hc.2.2⟩

/-- Bundled `evalPair` form of `qcProg_thm` at output registers `(122, 125)`. -/
theorem qcProg_thm_evalPair {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    qcProg.evalPair ⟨122, by decide⟩ ⟨125, by decide⟩ ![d, K, w] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := qcProg_thm hd hns hK hw
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-! ### Program QO (`129` total operations, `101` outside Hamming weight) -/

/-- Program QO (`129` operations total, `101` outside `hwDefaultProg`) on `(d, K, w)`: encodes
squared residuals with single-coordinate weight `x` and recovers `B` via `Coord`, outputting
`(X_1, Y_1)` in registers `128` and `131`. -/
def qoProg : ArithSLP 3 129 :=
  ((qoPreProg.call hwDefaultProg ![.reg 71])
    |>.call soPostProg ![.reg 0, .reg 1, .reg 2, .reg 3, .reg 99, .reg 7, .reg 8])

/-- Theorem `\label{thm:qo}`: for nonsquare `d ≥ 2`, `K > pellX d 1`, `d ≤ w`, and
`d ^ 2 * K ^ 4 ≤ 2 ^ w`, `qoProg` outputs `(pellX d 1, pellY d 1)` in registers `(128, 131)`,
satisfies `SafeDiv` and `ExactSub`, has packed bit length at most `2 * w * K ^ 3`, has outside-HW
intermediate bit length at most `8 * w * K ^ 3 + 5 * w * d * K ^ 2` (`≤ 13 * w * K ^ 3` when
`d ≤ K`), and has full intermediate bit length at most `2 ^ (8 * packedQO d K w + 1)`. -/
theorem qoProg_thm {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hwd : d ≤ w) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    qoProg.run inp ⟨128, by decide⟩ = pellX d 1 ∧
      qoProg.run inp ⟨131, by decide⟩ = pellY d 1 ∧
      qoProg.SafeDiv inp ∧ qoProg.ExactSub inp ∧
      bitLen (packedQO d K w) ≤ 2 * w * K ^ 3 ∧
      bitLen (max (qoPreProg.maxStepVal inp)
        (soPostProg.maxStepVal ![d, K, w, K - 1, (packedQO d K w).popcount,
          (2 ^ (2 * w)) ^ K, (2 ^ (2 * w)) ^ (K ^ 2)])) ≤
        8 * w * K ^ 3 + 5 * w * d * K ^ 2 ∧
      (d ≤ K → bitLen (max (qoPreProg.maxStepVal inp)
        (soPostProg.maxStepVal ![d, K, w, K - 1, (packedQO d K w).popcount,
          (2 ^ (2 * w)) ^ K, (2 ^ (2 * w)) ^ (K ^ 2)])) ≤ 13 * w * K ^ 3) ∧
      bitLen (qoProg.maxStepVal inp) ≤ 2 ^ (8 * packedQO d K w + 1) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  obtain ⟨ht0, hq1_0, hq2_0, hM0, hsd0, hex0, hpre_bl⟩ := qoPreProg_spec hd hK3 hw
  set inp : Fin 3 → ℕ := ![d, K, w]
  have hpow := pow_le_packedQO hd hK3 hw
  have hM1 : 1 ≤ packedQO d K w := one_le_packedQO hd hK3 hw
  have h16_exp : 16 * w * K ^ 4 ≤ 2 ^ (8 * packedQO d K w + 1) :=
    sixteen_mul_le_two_pow_eight_mul le_rfl hK3 hw1 hpow
  have h8_exp : 8 * w * K ^ 3 ≤ 2 ^ (8 * packedQO d K w + 1) :=
    (by nlinarith : 8 * w * K ^ 3 ≤ 16 * w * K ^ 4).trans h16_exp
  obtain ⟨hH0, hsd1, hex1, hbl1⟩ :=
    defaultHW_call_step qoPreProg inp (rM := 71) (by decide) hM0 hM1
      ⟨hsd0, hex0, hpre_bl⟩ h8_exp le_rfl
  have hw_post := wire7_eq (run_input_val (qoPreProg.call hwDefaultProg ![.reg 71])
      inp (i := 0) (by decide) rfl)
    (run_input_val (qoPreProg.call hwDefaultProg ![.reg 71]) inp (i := 1) (by decide) rfl)
    (run_input_val (qoPreProg.call hwDefaultProg ![.reg 71]) inp (i := 2) (by decide) rfl)
    (run_call_old_val (by decide) ht0) hH0
    (run_call_old_val (by decide) hq1_0) (run_call_old_val (by decide) hq2_0)
  have hH_div := popcount_packedQO_div hd hns hK hw
  obtain ⟨hx1, hy1, hsd2, hex2, hpost_bl⟩ :=
    soPostProg_spec hd hns hK (m := 2) (by decide) hw1 (by omega) hH_div
  have h2K3_le : 2 * K ^ 3 ≤ 8 * w * K ^ 3 := two_K_cube_le_mul_cube (by decide) hw1
  have hpost_sum : max (2 * K ^ 3) ((2 * 2 + 1) * w * d * K ^ 2) ≤
      8 * w * K ^ 3 + 5 * w * d * K ^ 2 := by
    rw [show 2 * 2 + 1 = 5 by decide]
    exact max_le (h2K3_le.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  have hout_bl :
      bitLen (max (qoPreProg.maxStepVal inp)
        (soPostProg.maxStepVal ![d, K, w, K - 1, (packedQO d K w).popcount,
          (2 ^ (2 * w)) ^ K, (2 ^ (2 * w)) ^ (K ^ 2)])) ≤
        8 * w * K ^ 3 + 5 * w * d * K ^ 2 := by
    rw [bitLen_max, max_le_iff]
    exact ⟨hpre_bl.trans (Nat.le_add_right _ _), hpost_bl.trans hpost_sum⟩
  have hsum_exp : 8 * w * K ^ 3 + 5 * w * d * K ^ 2 ≤ 2 ^ (8 * packedQO d K w + 1) := by
    have hK34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (by nlinarith : 8 * w * K ^ 3 + 5 * w * d * K ^ 2 ≤ 16 * w * K ^ 4).trans h16_exp
  have hc := call_chain (qoPreProg.call hwDefaultProg ![.reg 71]) soPostProg _ inp _ hw_post
    ⟨hsd1, hex1, hbl1⟩ ⟨hsd2, hex2, (hpost_bl.trans hpost_sum).trans hsum_exp⟩
  refine ⟨run_call_new_val hw_post (j := 28) (by decide) rfl hx1,
    run_call_new_val hw_post (j := 31) (by decide) rfl hy1,
    hc.1, hc.2.1, bitLen_packedQO_le hd hK3 hw, hout_bl, fun hd_le_K ↦ ?_, hc.2.2⟩
  have hsum13 : 8 * w * K ^ 3 + 5 * w * d * K ^ 2 ≤ 13 * w * K ^ 3 := by
    have h1 : 5 * w * d * K ^ 2 ≤ 5 * w * K ^ 3 := by
      calc 5 * w * d * K ^ 2 ≤ 5 * w * K * K ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (5 * w) hd_le_K)
        _ = 5 * w * K ^ 3 := by ring
    calc 8 * w * K ^ 3 + 5 * w * d * K ^ 2
        ≤ 8 * w * K ^ 3 + 5 * w * K ^ 3 := Nat.add_le_add_left h1 _
      _ = 13 * w * K ^ 3 := by ring
  exact hout_bl.trans hsum13

/-- Bundled `evalPair` form of `qoProg_thm` at output registers `(128, 131)`. -/
theorem qoProg_thm_evalPair {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hwd : d ≤ w) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    qoProg.evalPair ⟨128, by decide⟩ ⟨131, by decide⟩ ![d, K, w] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := qoProg_thm hd hns hK hwd hw
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-! ### Program QT (`159` total operations, `103` outside Hamming weight) -/

/-- Program QT (`159` operations total, `103` outside the two `hwDefaultProg` calls) on `(d, K, w)`:
encodes squared residuals with two transposed single-coordinate weights `x` and `y`, outputting
`(X_1, Y_1)` in registers `158` and `161`. -/
def qtProg : ArithSLP 3 159 :=
  (((qtPreProg.call hwDefaultProg ![.reg 85])
    |>.call hwDefaultProg ![.reg 86])
    |>.call qtPostProg ![.reg 0, .reg 1, .reg 2, .reg 3, .reg 114, .reg 142])

/-- Theorem `\label{thm:qt}`: for nonsquare `d ≥ 2`, `K > pellX d 1`, and `d ^ 2 * K ^ 4 ≤ 2 ^ w`,
`qtProg` outputs `(pellX d 1, pellY d 1)` in registers `(158, 161)`, satisfies `SafeDiv` and
`ExactSub`, has both packed integers of bit length at most `2 * w * K ^ 3`, has outside-HW
intermediate bit length at most `8 * w * K ^ 3`, and has full intermediate bit length at most
`2 ^ (8 * max (packedQO d K w) (packedQTY d K w) + 1)`. -/
theorem qtProg_thm {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    qtProg.run inp ⟨158, by decide⟩ = pellX d 1 ∧
      qtProg.run inp ⟨161, by decide⟩ = pellY d 1 ∧
      qtProg.SafeDiv inp ∧ qtProg.ExactSub inp ∧
      bitLen (packedQO d K w) ≤ 2 * w * K ^ 3 ∧
      bitLen (packedQTY d K w) ≤ 2 * w * K ^ 3 ∧
      bitLen (max (qtPreProg.maxStepVal inp)
        (qtPostProg.maxStepVal
          ![d, K, w, K - 1, (packedQO d K w).popcount, (packedQTY d K w).popcount])) ≤
        8 * w * K ^ 3 ∧
      bitLen (qtProg.maxStepVal inp) ≤
        2 ^ (8 * max (packedQO d K w) (packedQTY d K w) + 1) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  obtain ⟨ht0, hMx0, hMy0, hsd0, hex0, hpre_bl⟩ := qtPreProg_spec hd hK3 hw
  set inp : Fin 3 → ℕ := ![d, K, w]
  set M_x := packedQO d K w; set M_y := packedQTY d K w
  have hMx1 : 1 ≤ M_x := one_le_packedQO hd hK3 hw
  have hMy1 : 1 ≤ M_y := one_le_packedQTY hd hK3 hw
  have hBx : 2 ^ (8 * M_x + 1) ≤ 2 ^ (8 * max M_x M_y + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hBy : 2 ^ (8 * M_y + 1) ≤ 2 ^ (8 * max M_x M_y + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpowx := pow_le_packedQO hd hK3 hw
  have h8_exp_x : 8 * w * K ^ 3 ≤ 2 ^ (8 * M_x + 1) :=
    (by nlinarith : 8 * w * K ^ 3 ≤ 16 * w * K ^ 4).trans
      (sixteen_mul_le_two_pow_eight_mul le_rfl hK3 hw1 hpowx)
  obtain ⟨hHx1, hsd1, hex1, hbl1⟩ :=
    defaultHW_call_step qtPreProg inp (rM := 85) (by decide) hMx0 hMx1
      ⟨hsd0, hex0, hpre_bl⟩ h8_exp_x le_rfl
  set p1 := qtPreProg.call hwDefaultProg ![.reg 85]
  have hMy1_reg : p1.run inp ⟨86, by decide⟩ = M_y := run_call_old_val (by decide) hMy0
  obtain ⟨hHy2, hsd2, hex2, hbl2⟩ :=
    defaultHW_call_step p1 inp (rM := 86) (by decide) hMy1_reg hMy1
      ⟨hsd1, hex1, hbl1⟩ hBx hBy
  set p2 := p1.call hwDefaultProg ![.reg 86]
  have hw_post := wire6_eq (run_input_val p2 inp (i := 0) (by decide) rfl)
    (run_input_val p2 inp (i := 1) (by decide) rfl)
    (run_input_val p2 inp (i := 2) (by decide) rfl)
    (run_call_old_val (by decide) (run_call_old_val (by decide) ht0))
    (run_call_old_val (by decide) hHx1) hHy2
  obtain ⟨hx1, hy1, hsd3, hex3, hpost_bl⟩ := qtPostProg_spec hd hns hK hw1
    (popcount_packedQO_div hd hns hK hw) (popcount_packedQTY_div hd hns hK hw)
  have h2K3_le : 2 * K ^ 3 ≤ 8 * w * K ^ 3 := two_K_cube_le_mul_cube (by decide) hw1
  have hout_bl :
      bitLen (max (qtPreProg.maxStepVal inp)
        (qtPostProg.maxStepVal ![d, K, w, K - 1, M_x.popcount, M_y.popcount])) ≤
        8 * w * K ^ 3 := by
    rw [bitLen_max, max_le_iff]; exact ⟨hpre_bl, hpost_bl.trans h2K3_le⟩
  have hc := call_chain p2 qtPostProg _ inp _ hw_post
    ⟨hsd2, hex2, hbl2⟩ ⟨hsd3, hex3, (hpost_bl.trans h2K3_le).trans (h8_exp_x.trans hBx)⟩
  exact ⟨run_call_new_val hw_post (j := 15) (by decide) rfl hx1,
    run_call_new_val hw_post (j := 18) (by decide) rfl hy1,
    hc.1, hc.2.1, bitLen_packedQO_le hd hK3 hw, bitLen_packedQTY_le hd hK3 hw,
    hout_bl, hc.2.2⟩

/-- Bundled `evalPair` form of `qtProg_thm` at output registers `(158, 161)`. -/
theorem qtProg_thm_evalPair {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    qtProg.evalPair ⟨158, by decide⟩ ⟨161, by decide⟩ ![d, K, w] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := qtProg_thm hd hns hK hw
  rw [ArithSLP.evalPair_def, hx1, hy1]

end Papers.arxiv_2609_28649.SLP
