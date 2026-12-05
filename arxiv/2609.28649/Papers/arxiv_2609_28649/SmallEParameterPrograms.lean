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
public import Papers.arxiv_2609_28649.ElementaryBound
public import Papers.arxiv_2609_28649.PackedIntegers
public import Papers.arxiv_2609_28649.ParameterPrefixes
public import Papers.arxiv_2609_28649.ParameterPrograms
public import Papers.arxiv_2609_28649.Reconstruction
public import Papers.arxiv_2609_28649.SmallEPrograms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_28649.Counting
import Papers.arxiv_2609_28649.PostPrograms

/-!
# Complete Smaller-`e` `ArithSLP 1` Pell Programs (`d ↦ (X_1, Y_1)`)

This module constructs and verifies all ten complete `1`-input straight-line programs in Table 2 and
Proposition `\label{prop:expanded-size}` using the smaller Hamming-weight bounds (`HW-C`, `HW-O`,
`HW-T`), reducing full intermediate bit lengths from triply exponential to doubly exponential:

- **Elementary parameters (`2 ^ (2 ^ O(d))`)**:
  `elemSCSmallEProg` (`98`), `elemSOSmallEProg` (`103`), `elemQCSmallEProg` (`129`),
  `elemQOSmallEProg` (`134`), `elemQTSmallEProg` (`166`).
- **Hua parameters (`2 ^ (2 ^ O(√d * log d))`)**:
  `huaSCSmallEProg` (`107`), `huaSOSmallEProg` (`112`), `huaQCSmallEProg` (`141`),
  `huaQOSmallEProg` (`146`), `huaQTSmallEProg` (`178`).

## Main declarations

- **Elementary smaller-`e` programs**: `elemSCSmallEProg`, `elemSCSmallEProg_thm`,
  `elemSCSmallEProg_evalPair`, `elemSOSmallEProg`, `elemSOSmallEProg_thm`,
  `elemSOSmallEProg_evalPair`, `elemQCSmallEProg`, `elemQCSmallEProg_thm`,
  `elemQCSmallEProg_evalPair`, `elemQOSmallEProg`, `elemQOSmallEProg_thm`,
  `elemQOSmallEProg_evalPair`, `elemQTSmallEProg`, `elemQTSmallEProg_thm`,
  `elemQTSmallEProg_evalPair`.
- **Hua smaller-`e` programs**: `huaSCSmallEProg`, `huaSCSmallEProg_thm`,
  `huaSCSmallEProg_evalPair`, `huaSOSmallEProg`, `huaSOSmallEProg_thm`,
  `huaSOSmallEProg_evalPair`, `huaQCSmallEProg`, `huaQCSmallEProg_thm`,
  `huaQCSmallEProg_evalPair`, `huaQOSmallEProg`, `huaQOSmallEProg_thm`,
  `huaQOSmallEProg_evalPair`, `huaQTSmallEProg`, `huaQTSmallEProg_thm`,
  `huaQTSmallEProg_evalPair`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Table `\label{tab:parameters}` (lines 1381–1418) and Proposition `\label{prop:expanded-size}`
  (lines 1446–1529): exact operation counts `98, 103, 129, 134, 166` and `107, 112, 141, 146, 178`,
  `4 * M ^ 2 + 1`, `2 ^ (2 ^ O(d))`, and `2 ^ (2 ^ O(√d * log d))` full intermediate bit-length
  bounds.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Private smaller-`e` tower and composition helpers -/

private lemma two_K_cube_le_four_sq_add_one {m K w M : ℕ} (hm : 2 ≤ m) (hK : 3 ≤ K)
    (hw : 1 ≤ w) (hM : (2 ^ (m * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ M) :
    2 * K ^ 3 ≤ 4 * M ^ 2 + 1 := by
  have h16 := sixteen_mul_le_of_pow_le hm hK hw hM
  have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : 2 * K ^ 3 ≤ 16 * w * K ^ 4 := by
    calc 2 * K ^ 3 = 2 * 1 * K ^ 3 := by ring
      _ ≤ 16 * w * K ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul (by decide) hw) h34
  exact h1.trans (h16.trans (by nlinarith))

private lemma four_sq_add_one_le_double_exp {M A : ℕ} (hM : bitLen M ≤ 2 ^ A) :
    4 * M ^ 2 + 1 ≤ 2 ^ (2 ^ (A + 1) + 2) :=
  (four_mul_sq_add_one_le_two_pow hM).trans_eq (congrArg (2 ^ ·) (by rw [pow_succ']))

private lemma bitLen_smallE_real_tower {M V : ℕ} {E : ℝ}
    (hV : V ≤ 4 * M ^ 2 + 1) (hM_real : (bitLen M : ℝ) ≤ (2 : ℝ) ^ E) :
    (V : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2) := by
  have hV_nat : V ≤ 2 ^ (2 * bitLen M + 2) := hV.trans (four_mul_sq_add_one_le_two_pow le_rfl)
  have hV_r : (V : ℝ) ≤ (2 : ℝ) ^ ((2 * bitLen M + 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hV_nat
  have hexp : ((2 * bitLen M + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (E + 1) + 2 := by
    have hadd : (2 : ℝ) ^ (E + 1) = 2 * (2 : ℝ) ^ E := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    push_cast; linarith
  exact hV_r.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)

private lemma sc_smallE_call {m₀ K : ℕ} (pre : ArithSLP 1 m₀) {rK rC rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrC : rC < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hK64 : 64 ≤ K)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hpC : pre.run ![d] ⟨rC, hrC⟩ = 2 * K)
    (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = (2 * K) ^ 4)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call scSmallEGivenCProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩,
      .reg ⟨rC, hrC⟩]
    prog.run ![d] ⟨1 + m₀ + 91, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 94, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤ 4 * packedSC d K ((2 * K) ^ 4) ^ 2 + 1 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hw1 : 1 ≤ (2 * K) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have hK4 := K_pow_four_lt_two_pow (K := K) (w := (2 * K) ^ 4) (by nlinarith [sq_nonneg K])
  have hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ ((2 * K) ^ 4) :=
    fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4)
  have hpow : (2 ^ (3 * (2 * K) ^ 4)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedSC d K ((2 * K) ^ 4) := by
    refine le_trans (Nat.pow_le_pow_right (by positivity) ?_)
      (pow_le_packedSC (d := d) (by omega) hw1 hres)
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) 1
  have h2K := two_K_cube_le_four_sq_add_one (by decide) hK3 hw1 hpow
  have hwire := wire4_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw hpC
  obtain ⟨hx1, hy1, hsd1, hex1, hbl1⟩ := scSmallEGivenCProg_general_spec hd hns hK hw1 hres
    (eta_combined_lt_two_mul_pow_four hK64 hd hdK)
  have hc := call_chain pre scSmallEGivenCProg _ ![d] ![d, K, (2 * K) ^ 4, 2 * K] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 91) (by decide) rfl hx1,
    run_call_new_val hwire (j := 94) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

private lemma so_smallE_call {m₀ K : ℕ} (pre : ArithSLP 1 m₀) {rK rh rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrh : rh < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hK64 : 64 ≤ K)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hph : pre.run ![d] ⟨rh, hrh⟩ = 2 * K)
    (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = (2 * K) ^ 3)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call soSmallEGivenHProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩,
      .reg ⟨rh, hrh⟩]
    prog.run ![d] ⟨1 + m₀ + 96, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 99, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤ 4 * packedSO d K ((2 * K) ^ 3) ^ 2 + 1 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hw1 : 1 ≤ (2 * K) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  have h2d : 2 * d ≤ 3 * (2 * K) ^ 3 := by
    have h1 : 2 * K ^ 2 ≤ K ^ 3 := by
      calc 2 * K ^ 2 ≤ K * K ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = K ^ 3 := by ring
    nlinarith
  have hK4 := K_pow_four_lt_two_pow (K := K) (w := (2 * K) ^ 3) (by nlinarith)
  have hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ ((2 * K) ^ 3) :=
    fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4)
  have h2K := two_K_cube_le_four_sq_add_one (by decide) hK3 hw1
    (pow_le_packedSO (d := d) (by omega) hw1 hres)
  have hwire := wire4_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw hph
  obtain ⟨hx1, hy1, hsd1, hex1, hbl1⟩ := soSmallEGivenHProg_general_spec hd hns hK hw1 h2d hres
    (eta_fst_lt_two_mul_pow_three hK64 hd hdK)
  have hc := call_chain pre soSmallEGivenHProg _ ![d] ![d, K, (2 * K) ^ 3, 2 * K] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 96) (by decide) rfl hx1,
    run_call_new_val hwire (j := 99) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

private lemma qc_smallE_call {m₀ K w : ℕ} (pre : ArithSLP 1 m₀) {rK rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = w)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call qcSmallEProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩]
    prog.run ![d] ⟨1 + m₀ + 123, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 126, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤ 4 * packedQC d K w ^ 2 + 1 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  have hpow : (2 ^ (2 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedQC d K w := by
    refine le_trans (Nat.pow_le_pow_right (by positivity) ?_) (pow_le_packedQC hd hK3 hw)
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) 1
  have h2K := two_K_cube_le_four_sq_add_one le_rfl hK3 hw1 hpow
  have hwire := wire3_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw
  obtain ⟨hx1, hy1, hsd1, hex1, _, hbl1, _⟩ := qcSmallEProg_thm hd hns hK hw
  have hc := call_chain pre qcSmallEProg _ ![d] ![d, K, w] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 123) (by decide) rfl hx1,
    run_call_new_val hwire (j := 126) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

private lemma qo_smallE_call {m₀ K w : ℕ} (pre : ArithSLP 1 m₀) {rK rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hwd : d ≤ w)
    (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = w)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call qoSmallEProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩]
    prog.run ![d] ⟨1 + m₀ + 128, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 131, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤ 4 * packedQO d K w ^ 2 + 1 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  have h2K := two_K_cube_le_four_sq_add_one le_rfl hK3 hw1 (pow_le_packedQO hd hK3 hw)
  have hwire := wire3_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw
  obtain ⟨hx1, hy1, hsd1, hex1, _, hbl1, _⟩ := qoSmallEProg_thm hd hns hK hwd hw
  have hc := call_chain pre qoSmallEProg _ ![d] ![d, K, w] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 128) (by decide) rfl hx1,
    run_call_new_val hwire (j := 131) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

private lemma qt_smallE_call {m₀ K w : ℕ} (pre : ArithSLP 1 m₀) {rK rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = w)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call qtSmallEProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩]
    prog.run ![d] ⟨1 + m₀ + 160, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 163, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤ 4 * max (packedQO d K w) (packedQTY d K w) ^ 2 + 1 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  have h2K_x := two_K_cube_le_four_sq_add_one le_rfl hK3 hw1 (pow_le_packedQO hd hK3 hw)
  have h2K : 2 * K ^ 3 ≤ 4 * max (packedQO d K w) (packedQTY d K w) ^ 2 + 1 := by
    refine h2K_x.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 ?_) 1)
    exact Nat.pow_le_pow_left (le_max_left _ _) 2
  have hwire := wire3_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw
  obtain ⟨hx1, hy1, hsd1, hex1, _, _, hbl1, _⟩ := qtSmallEProg_thm hd hns hK hw
  have hc := call_chain pre qtSmallEProg _ ![d] ![d, K, w] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 160) (by decide) rfl hx1,
    run_call_new_val hwire (j := 163) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

/-! ### Elementary smaller-`e` complete programs (`ArithSLP 1`) -/

/-- Complete `1`-input Program SC with elementary parameters and smaller `e` (`98` operations =
`E-SC` `3` + `scSmallEGivenCProg` `95`), returning `(X_1, Y_1)` in registers `(95, 98)`. -/
def elemSCSmallEProg : ArithSLP 1 98 :=
  elemParamSCProg.call scSmallEGivenCProg ![.reg 0, .reg 1, .reg 3, .reg 2]

/-- Table 2 (`E-SC`, Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every nonsquare
`d ≥ 2`, `elemSCSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(95, 98)`, satisfies
`SafeDiv` and `ExactSub`, and has full intermediate `bitLen` at most
`4 * M ^ 2 + 1 ≤ 2 ^ (2 ^ (48 * d + 9) + 2)`. -/
theorem elemSCSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let M := packedSC d K ((2 * K) ^ 4)
    elemSCSmallEProg.run ![d] ⟨95, by decide⟩ = pellX d 1 ∧
      elemSCSmallEProg.run ![d] ⟨98, by decide⟩ = pellY d 1 ∧
      elemSCSmallEProg.SafeDiv ![d] ∧ elemSCSmallEProg.ExactSub ![d] ∧
      bitLen (elemSCSmallEProg.maxStepVal ![d]) ≤ 4 * M ^ 2 + 1 ∧
      bitLen (elemSCSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (48 * d + 9) + 2) := by
  obtain ⟨hr1, hr2, hr3, hsd0, hex0, _, hbl0⟩ := elemParamSCProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := sc_smallE_call elemParamSCProg (by decide) (by decide)
    (by decide) hd hns (elemParam_K_gt hd hns) (elemParam_K_ge hd).2.1 hr1 hr2 hr3
    ⟨hsd0, hex0, hbl0⟩
  have hpack := (elemSCProg_thm hd hns).2.2.2.2.2.1
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hpack)⟩

/-- Bundled `evalPair` form of `elemSCSmallEProg_thm` at output registers `(95, 98)`. -/
theorem elemSCSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemSCSmallEProg.evalPair ⟨95, by decide⟩ ⟨98, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemSCSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program SO with elementary parameters and smaller `e` (`103` operations =
`E-SO` `3` + `soSmallEGivenHProg` `100`), returning `(X_1, Y_1)` in registers `(100, 103)`. -/
def elemSOSmallEProg : ArithSLP 1 103 :=
  elemParamSOProg.call soSmallEGivenHProg ![.reg 0, .reg 1, .reg 3, .reg 2]

/-- Table 2 (`E-SO`, Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every nonsquare
`d ≥ 2`, `elemSOSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(100, 103)`, satisfies
`SafeDiv` and `ExactSub`, and has full intermediate `bitLen` at most
`4 * M ^ 2 + 1 ≤ 2 ^ (2 ^ (36 * d + 6) + 2)`. -/
theorem elemSOSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let M := packedSO d K ((2 * K) ^ 3)
    elemSOSmallEProg.run ![d] ⟨100, by decide⟩ = pellX d 1 ∧
      elemSOSmallEProg.run ![d] ⟨103, by decide⟩ = pellY d 1 ∧
      elemSOSmallEProg.SafeDiv ![d] ∧ elemSOSmallEProg.ExactSub ![d] ∧
      bitLen (elemSOSmallEProg.maxStepVal ![d]) ≤ 4 * M ^ 2 + 1 ∧
      bitLen (elemSOSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (36 * d + 6) + 2) := by
  obtain ⟨hr1, hr2, hr3, hsd0, hex0, _, hbl0⟩ := elemParamSOProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := so_smallE_call elemParamSOProg (by decide) (by decide)
    (by decide) hd hns (elemParam_K_gt hd hns) (elemParam_K_ge hd).2.1 hr1 hr2 hr3
    ⟨hsd0, hex0, hbl0⟩
  have hpack := (elemSOProg_thm hd hns).2.2.2.2.2.1
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hpack)⟩

/-- Bundled `evalPair` form of `elemSOSmallEProg_thm` at output registers `(100, 103)`. -/
theorem elemSOSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemSOSmallEProg.evalPair ⟨100, by decide⟩ ⟨103, by decide⟩ ![d] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemSOSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QC with elementary parameters and smaller `e` (`129` operations =
`E-Q` `2` + `qcSmallEProg` `127`), returning `(X_1, Y_1)` in registers `(126, 129)`. -/
def elemQCSmallEProg : ArithSLP 1 129 :=
  elemParamQProg.call qcSmallEProg ![.reg 0, .reg 1, .reg 2]

/-- Table 2 (`E-Q`, QC Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every
nonsquare `d ≥ 2`, `elemQCSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(126, 129)`,
satisfies `SafeDiv` and `ExactSub`, and has full intermediate `bitLen` at most
`4 * M ^ 2 + 1 ≤ 2 ^ (2 ^ (25 * d + 9) + 2)`. -/
theorem elemQCSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let M := packedQC d K (26 * d)
    elemQCSmallEProg.run ![d] ⟨126, by decide⟩ = pellX d 1 ∧
      elemQCSmallEProg.run ![d] ⟨129, by decide⟩ = pellY d 1 ∧
      elemQCSmallEProg.SafeDiv ![d] ∧ elemQCSmallEProg.ExactSub ![d] ∧
      bitLen (elemQCSmallEProg.maxStepVal ![d]) ≤ 4 * M ^ 2 + 1 ∧
      bitLen (elemQCSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (25 * d + 9) + 2) := by
  obtain ⟨hr1, hr2, hsd0, hex0, _, hbl0⟩ := elemParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qc_smallE_call elemParamQProg (by decide) (by decide)
    hd hns (elemParam_K_gt hd hns) (elemParam_sq_w_valid d).1 hr1 hr2 ⟨hsd0, hex0, hbl0⟩
  have hpack := (elemQCProg_thm hd hns).2.2.2.2.2.1
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hpack)⟩

/-- Bundled `evalPair` form of `elemQCSmallEProg_thm` at output registers `(126, 129)`. -/
theorem elemQCSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemQCSmallEProg.evalPair ⟨126, by decide⟩ ⟨129, by decide⟩ ![d] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemQCSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QO with elementary parameters and smaller `e` (`134` operations =
`E-Q` `2` + `qoSmallEProg` `132`), returning `(X_1, Y_1)` in registers `(131, 134)`. -/
def elemQOSmallEProg : ArithSLP 1 134 :=
  elemParamQProg.call qoSmallEProg ![.reg 0, .reg 1, .reg 2]

/-- Table 2 (`E-Q`, QO Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every
nonsquare `d ≥ 2`, `elemQOSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(131, 134)`,
satisfies `SafeDiv` and `ExactSub`, and has full intermediate `bitLen` at most
`4 * M ^ 2 + 1 ≤ 2 ^ (2 ^ (19 * d + 7) + 2)`. -/
theorem elemQOSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let M := packedQO d K (26 * d)
    elemQOSmallEProg.run ![d] ⟨131, by decide⟩ = pellX d 1 ∧
      elemQOSmallEProg.run ![d] ⟨134, by decide⟩ = pellY d 1 ∧
      elemQOSmallEProg.SafeDiv ![d] ∧ elemQOSmallEProg.ExactSub ![d] ∧
      bitLen (elemQOSmallEProg.maxStepVal ![d]) ≤ 4 * M ^ 2 + 1 ∧
      bitLen (elemQOSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (19 * d + 7) + 2) := by
  have hvalid := elemParam_sq_w_valid d
  obtain ⟨hr1, hr2, hsd0, hex0, _, hbl0⟩ := elemParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qo_smallE_call elemParamQProg (by decide) (by decide)
    hd hns (elemParam_K_gt hd hns) hvalid.2 hvalid.1 hr1 hr2 ⟨hsd0, hex0, hbl0⟩
  have hpack := (elemQOProg_thm hd hns).2.2.2.2.2.1
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hpack)⟩

/-- Bundled `evalPair` form of `elemQOSmallEProg_thm` at output registers `(131, 134)`. -/
theorem elemQOSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemQOSmallEProg.evalPair ⟨131, by decide⟩ ⟨134, by decide⟩ ![d] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemQOSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QT with elementary parameters and smaller `e` (`166` operations =
`E-Q` `2` + `qtSmallEProg` `164`), returning `(X_1, Y_1)` in registers `(163, 166)`. -/
def elemQTSmallEProg : ArithSLP 1 166 :=
  elemParamQProg.call qtSmallEProg ![.reg 0, .reg 1, .reg 2]

/-- Table 2 (`E-Q`, QT Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every
nonsquare `d ≥ 2`, `elemQTSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(163, 166)`,
satisfies `SafeDiv` and `ExactSub`, and has full intermediate `bitLen` at most
`4 * max Mx My ^ 2 + 1 ≤ 2 ^ (2 ^ (19 * d + 7) + 2)`. -/
theorem elemQTSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let Mx := packedQO d K (26 * d)
    let My := packedQTY d K (26 * d)
    elemQTSmallEProg.run ![d] ⟨163, by decide⟩ = pellX d 1 ∧
      elemQTSmallEProg.run ![d] ⟨166, by decide⟩ = pellY d 1 ∧
      elemQTSmallEProg.SafeDiv ![d] ∧ elemQTSmallEProg.ExactSub ![d] ∧
      bitLen (elemQTSmallEProg.maxStepVal ![d]) ≤ 4 * max Mx My ^ 2 + 1 ∧
      bitLen (elemQTSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (19 * d + 7) + 2) := by
  obtain ⟨hr1, hr2, hsd0, hex0, _, hbl0⟩ := elemParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qt_smallE_call elemParamQProg (by decide) (by decide)
    hd hns (elemParam_K_gt hd hns) (elemParam_sq_w_valid d).1 hr1 hr2 ⟨hsd0, hex0, hbl0⟩
  have hqt := elemQTProg_thm hd hns
  have hmax : bitLen (max (packedQO d (64 ^ d) (26 * d)) (packedQTY d (64 ^ d) (26 * d))) ≤
      2 ^ (19 * d + 6) := by
    rw [bitLen_max, max_le_iff]; exact ⟨hqt.2.2.2.2.2.2.1, hqt.2.2.2.2.2.2.2.1⟩
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hmax)⟩

/-- Bundled `evalPair` form of `elemQTSmallEProg_thm` at output registers `(163, 166)`. -/
theorem elemQTSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemQTSmallEProg.evalPair ⟨163, by decide⟩ ⟨166, by decide⟩ ![d] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemQTSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-! ### Hua smaller-`e` complete programs (`ArithSLP 1`) -/

/-- Complete `1`-input Program SC with Hua parameters and smaller `e` (`107` operations = `H-SC`
`12` + `scSmallEGivenCProg` `95`), returning `(X_1, Y_1)` in registers `(104, 107)`. -/
def huaSCSmallEProg : ArithSLP 1 107 :=
  huaParamSCProg.call scSmallEGivenCProg ![.reg 0, .reg 10, .reg 12, .reg 11]

/-- Table 2 (`H-SC`, Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every nonsquare
`d ≥ 2`, `huaSCSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(104, 107)`, satisfies
`SafeDiv` and `ExactSub`, and has doubly-exponential intermediate `bitLen` at most
`4 * M ^ 2 + 1 ≤ 2 ^ (2 ^ (8 * bitLen K + 9) + 2)` and
`(2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2)` (`2 ^ (2 ^ O(√d * log d))`). -/
theorem huaSCSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let M := packedSC d K ((2 * K) ^ 4)
    let E : ℝ := 16 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 8
    huaSCSmallEProg.run ![d] ⟨104, by decide⟩ = pellX d 1 ∧
      huaSCSmallEProg.run ![d] ⟨107, by decide⟩ = pellY d 1 ∧
      huaSCSmallEProg.SafeDiv ![d] ∧ huaSCSmallEProg.ExactSub ![d] ∧
      bitLen (huaSCSmallEProg.maxStepVal ![d]) ≤ 4 * M ^ 2 + 1 ∧
      bitLen (huaSCSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (8 * bitLen K + 9) + 2) ∧
      (bitLen (huaSCSmallEProg.maxStepVal ![d]) : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2) := by
  obtain ⟨hr10, hr11, hr12, hsd0, hex0, hbl0⟩ := huaParamSCProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := sc_smallE_call huaParamSCProg (by decide) (by decide)
    (by decide) hd hns (huaParam_K_gt hd hns) (huaParam_K_ge hd).2.1 hr10 hr11 hr12
    ⟨hsd0, hex0, hbl0⟩
  have hsc := huaSCProg_thm hd hns
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hsc.2.2.2.2.2.1),
    bitLen_smallE_real_tower hbl hsc.2.2.2.2.2.2.1⟩

/-- Bundled `evalPair` form of `huaSCSmallEProg_thm` at output registers `(104, 107)`. -/
theorem huaSCSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaSCSmallEProg.evalPair ⟨104, by decide⟩ ⟨107, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaSCSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program SO with Hua parameters and smaller `e` (`112` operations = `H-SO`
`12` + `soSmallEGivenHProg` `100`), returning `(X_1, Y_1)` in registers `(109, 112)`. -/
def huaSOSmallEProg : ArithSLP 1 112 :=
  huaParamSOProg.call soSmallEGivenHProg ![.reg 0, .reg 10, .reg 12, .reg 11]

/-- Table 2 (`H-SO`, Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every nonsquare
`d ≥ 2`, `huaSOSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(109, 112)`, satisfies
`SafeDiv` and `ExactSub`, and has doubly-exponential intermediate `bitLen` at most
`4 * M ^ 2 + 1 ≤ 2 ^ (2 ^ (6 * bitLen K + 6) + 2)` and
`(2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2)` (`2 ^ (2 ^ O(√d * log d))`). -/
theorem huaSOSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let M := packedSO d K ((2 * K) ^ 3)
    let E : ℝ := 12 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 5
    huaSOSmallEProg.run ![d] ⟨109, by decide⟩ = pellX d 1 ∧
      huaSOSmallEProg.run ![d] ⟨112, by decide⟩ = pellY d 1 ∧
      huaSOSmallEProg.SafeDiv ![d] ∧ huaSOSmallEProg.ExactSub ![d] ∧
      bitLen (huaSOSmallEProg.maxStepVal ![d]) ≤ 4 * M ^ 2 + 1 ∧
      bitLen (huaSOSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (6 * bitLen K + 6) + 2) ∧
      (bitLen (huaSOSmallEProg.maxStepVal ![d]) : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2) := by
  obtain ⟨hr10, hr11, hr12, hsd0, hex0, hbl0⟩ := huaParamSOProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := so_smallE_call huaParamSOProg (by decide) (by decide)
    (by decide) hd hns (huaParam_K_gt hd hns) (huaParam_K_ge hd).2.1 hr10 hr11 hr12
    ⟨hsd0, hex0, hbl0⟩
  have hso := huaSOProg_thm hd hns
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hso.2.2.2.2.2.1),
    bitLen_smallE_real_tower hbl hso.2.2.2.2.2.2.1⟩

/-- Bundled `evalPair` form of `huaSOSmallEProg_thm` at output registers `(109, 112)`. -/
theorem huaSOSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaSOSmallEProg.evalPair ⟨109, by decide⟩ ⟨112, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaSOSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QC with Hua parameters and smaller `e` (`141` operations = `H-Q` `14`
+ `qcSmallEProg` `127`), returning `(X_1, Y_1)` in registers `(138, 141)`. -/
def huaQCSmallEProg : ArithSLP 1 141 :=
  huaParamQProg.call qcSmallEProg ![.reg 0, .reg 10, .reg 14]

/-- Table 2 (`H-Q`, QC Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every
nonsquare `d ≥ 2`, `huaQCSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(138, 141)`,
satisfies `SafeDiv` and `ExactSub`, and has doubly-exponential intermediate `bitLen` at most
`4 * M ^ 2 + 1 ≤ 2 ^ (2 ^ (5 * bitLen K + 4) + 2)` and
`(2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2)` (`2 ^ (2 ^ O(√d * log d))`). -/
theorem huaQCSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let w := (4 * huaRootParam d + 2) * (d + 5)
    let M := packedQC d K w
    let E : ℝ := 10 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 3
    huaQCSmallEProg.run ![d] ⟨138, by decide⟩ = pellX d 1 ∧
      huaQCSmallEProg.run ![d] ⟨141, by decide⟩ = pellY d 1 ∧
      huaQCSmallEProg.SafeDiv ![d] ∧ huaQCSmallEProg.ExactSub ![d] ∧
      bitLen (huaQCSmallEProg.maxStepVal ![d]) ≤ 4 * M ^ 2 + 1 ∧
      bitLen (huaQCSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (5 * bitLen K + 4) + 2) ∧
      (bitLen (huaQCSmallEProg.maxStepVal ![d]) : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2) := by
  obtain ⟨hr10, hr14, hsd0, hex0, hbl0⟩ := huaParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qc_smallE_call huaParamQProg (by decide) (by decide)
    hd hns (huaParam_K_gt hd hns) (huaParam_sq_w_valid d).1 hr10 hr14 ⟨hsd0, hex0, hbl0⟩
  have hqc := huaQCProg_thm hd hns
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hqc.2.2.2.2.2.1),
    bitLen_smallE_real_tower hbl hqc.2.2.2.2.2.2.1⟩

/-- Bundled `evalPair` form of `huaQCSmallEProg_thm` at output registers `(138, 141)`. -/
theorem huaQCSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaQCSmallEProg.evalPair ⟨138, by decide⟩ ⟨141, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaQCSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QO with Hua parameters and smaller `e` (`146` operations = `H-Q` `14`
+ `qoSmallEProg` `132`), returning `(X_1, Y_1)` in registers `(143, 146)`. -/
def huaQOSmallEProg : ArithSLP 1 146 :=
  huaParamQProg.call qoSmallEProg ![.reg 0, .reg 10, .reg 14]

/-- Table 2 (`H-Q`, QO Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every
nonsquare `d ≥ 2`, `huaQOSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(143, 146)`,
satisfies `SafeDiv` and `ExactSub`, and has doubly-exponential intermediate `bitLen` at most
`4 * M ^ 2 + 1 ≤ 2 ^ (2 ^ (4 * bitLen K + 2) + 2)` and
`(2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2)` (`2 ^ (2 ^ O(√d * log d))`). -/
theorem huaQOSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let w := (4 * huaRootParam d + 2) * (d + 5)
    let M := packedQO d K w
    let E : ℝ := 8 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 1
    huaQOSmallEProg.run ![d] ⟨143, by decide⟩ = pellX d 1 ∧
      huaQOSmallEProg.run ![d] ⟨146, by decide⟩ = pellY d 1 ∧
      huaQOSmallEProg.SafeDiv ![d] ∧ huaQOSmallEProg.ExactSub ![d] ∧
      bitLen (huaQOSmallEProg.maxStepVal ![d]) ≤ 4 * M ^ 2 + 1 ∧
      bitLen (huaQOSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (4 * bitLen K + 2) + 2) ∧
      (bitLen (huaQOSmallEProg.maxStepVal ![d]) : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2) := by
  have hvalid := huaParam_sq_w_valid d
  obtain ⟨hr10, hr14, hsd0, hex0, hbl0⟩ := huaParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qo_smallE_call huaParamQProg (by decide) (by decide)
    hd hns (huaParam_K_gt hd hns) hvalid.2 hvalid.1 hr10 hr14 ⟨hsd0, hex0, hbl0⟩
  have hqo := huaQOProg_thm hd hns
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hqo.2.2.2.2.2.1),
    bitLen_smallE_real_tower hbl hqo.2.2.2.2.2.2.1⟩

/-- Bundled `evalPair` form of `huaQOSmallEProg_thm` at output registers `(143, 146)`. -/
theorem huaQOSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaQOSmallEProg.evalPair ⟨143, by decide⟩ ⟨146, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaQOSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QT with Hua parameters and smaller `e` (`178` operations = `H-Q` `14`
+ `qtSmallEProg` `164`), returning `(X_1, Y_1)` in registers `(175, 178)`. -/
def huaQTSmallEProg : ArithSLP 1 178 :=
  huaParamQProg.call qtSmallEProg ![.reg 0, .reg 10, .reg 14]

/-- Table 2 (`H-Q`, QT Smaller `e`) and Proposition `\label{prop:expanded-size}`: for every
nonsquare `d ≥ 2`, `huaQTSmallEProg` outputs `(pellX d 1, pellY d 1)` in registers `(175, 178)`,
satisfies `SafeDiv` and `ExactSub`, and has doubly-exponential intermediate `bitLen` at most
`4 * max Mx My ^ 2 + 1 ≤ 2 ^ (2 ^ (4 * bitLen K + 2) + 2)` and
`(2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2)` (`2 ^ (2 ^ O(√d * log d))`). -/
theorem huaQTSmallEProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let w := (4 * huaRootParam d + 2) * (d + 5)
    let Mx := packedQO d K w
    let My := packedQTY d K w
    let E : ℝ := 8 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 1
    huaQTSmallEProg.run ![d] ⟨175, by decide⟩ = pellX d 1 ∧
      huaQTSmallEProg.run ![d] ⟨178, by decide⟩ = pellY d 1 ∧
      huaQTSmallEProg.SafeDiv ![d] ∧ huaQTSmallEProg.ExactSub ![d] ∧
      bitLen (huaQTSmallEProg.maxStepVal ![d]) ≤ 4 * max Mx My ^ 2 + 1 ∧
      bitLen (huaQTSmallEProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (4 * bitLen K + 2) + 2) ∧
      (bitLen (huaQTSmallEProg.maxStepVal ![d]) : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (E + 1) + 2) := by
  obtain ⟨hr10, hr14, hsd0, hex0, hbl0⟩ := huaParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qt_smallE_call huaParamQProg (by decide) (by decide)
    hd hns (huaParam_K_gt hd hns) (huaParam_sq_w_valid d).1 hr10 hr14 ⟨hsd0, hex0, hbl0⟩
  have hqt := huaQTProg_thm hd hns
  have hmax : bitLen (max (packedQO d (huaBoxParam d) ((4 * huaRootParam d + 2) * (d + 5)))
      (packedQTY d (huaBoxParam d) ((4 * huaRootParam d + 2) * (d + 5)))) ≤
      2 ^ (4 * bitLen (huaBoxParam d) + 1) := by
    rw [bitLen_max, max_le_iff]; exact ⟨hqt.2.2.2.2.2.2.1, hqt.2.2.2.2.2.2.2.1⟩
  have hmaxR : (bitLen (max (packedQO d (huaBoxParam d) ((4 * huaRootParam d + 2) * (d + 5)))
      (packedQTY d (huaBoxParam d) ((4 * huaRootParam d + 2) * (d + 5)))) : ℝ) ≤
      (2 : ℝ) ^ (8 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 1) := by
    rw [bitLen_max, Nat.cast_max]
    exact max_le hqt.2.2.2.2.2.2.2.2.1 hqt.2.2.2.2.2.2.2.2.2.1
  exact ⟨hx1, hy1, hsd, hex, hbl, hbl.trans (four_sq_add_one_le_double_exp hmax),
    bitLen_smallE_real_tower hbl hmaxR⟩

/-- Bundled `evalPair` form of `huaQTSmallEProg_thm` at output registers `(175, 178)`. -/
theorem huaQTSmallEProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaQTSmallEProg.evalPair ⟨175, by decide⟩ ⟨178, by decide⟩ ![d] =
      (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaQTSmallEProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

end Papers.arxiv_2609_28649.SLP
