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
public import Papers.arxiv_2609_28649.FundamentalPrograms
public import Papers.arxiv_2609_28649.PackedIntegers
public import Papers.arxiv_2609_28649.ParameterPrefixes
public import Papers.arxiv_2609_28649.Reconstruction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_28649.Counting
import Papers.arxiv_2609_28649.PostPrograms

/-!
# Complete Default-HW `ArithSLP 1` Pell Programs (`d ↦ (X_1, Y_1)`)

This module constructs and verifies all ten complete `1`-input straight-line programs in Table 2 of
the paper using the default Hamming-weight parameter `e = 2 * M`, composing the elementary (`E-SC`,
`E-SO`, `E-Q`) and Hua (`H-P1`, `H-P2`, `H-SC`, `H-SO`, `H-Q`) parameter prefixes with the five
fundamental-solution programs:

- **Elementary parameters (`2 ^ (2 ^ (2 ^ O(d)))`)**:
  `elemSCProg` (`94`), `elemSOProg` (`100`), `elemQCProg` (`125`), `elemQOProg` (`131`),
  `elemQTProg` (`161`).
- **Hua parameters (`2 ^ (2 ^ (2 ^ O(√d * log d)))`)**:
  `huaSCProg` (`103`), `huaSOProg` (`109`), `huaQCProg` (`137`), `huaQOProg` (`143`),
  `huaQTProg` (`173`).

For every program we verify exact `(pellX d 1, pellY d 1)` evaluation, `SafeDiv`, `ExactSub`,
packed binary digit-length bounds (`2 ^ O(d)` or `2 ^ O(√d * log d)`), and triply-exponential full
intermediate `bitLen` bounds in both `ℕ` and `ℝ`.

## Main declarations

- **Elementary default-HW programs**: `elemSCProg`, `elemSCProg_thm`, `elemSCProg_evalPair`,
  `elemSOProg`, `elemSOProg_thm`, `elemSOProg_evalPair`, `elemQCProg`, `elemQCProg_thm`,
  `elemQCProg_evalPair`, `elemQOProg`, `elemQOProg_thm`, `elemQOProg_evalPair`, `elemQTProg`,
  `elemQTProg_thm`, `elemQTProg_evalPair`.
- **Hua default-HW programs**: `huaSCProg`, `huaSCProg_thm`, `huaSCProg_evalPair`, `huaSOProg`,
  `huaSOProg_thm`, `huaSOProg_evalPair`, `huaQCProg`, `huaQCProg_thm`, `huaQCProg_evalPair`,
  `huaQOProg`, `huaQOProg_thm`, `huaQOProg_evalPair`, `huaQTProg`, `huaQTProg_thm`,
  `huaQTProg_evalPair`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:parameters}` (`E-SC`, `E-SO`, `E-Q`, `H-P1`, `H-P2`, `H-SC`, `H-SO`, `H-Q`,
  lines 1248–1379), Table `\label{tab:parameters}` (lines 1381–1418), and Section
  `\label{sec:expanded-size}` (lines 1420–1439).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Private composition and bit-length helpers -/

private lemma two_K_cube_le_defaultHW_sc {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    let w := (2 * K) ^ 4
    1 ≤ w ∧ (∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) ∧
      (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
        (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2) < w ∧
      2 * K ^ 3 ≤ 2 ^ (8 * packedSC d K w + 1) := by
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
  exact ⟨hw1, hres, eta_combined_lt_two_mul_pow_four hK64 hd hdK,
    two_K_cube_le_two_pow_eight_mul (by decide) hK3 hw1 hpow⟩

private lemma two_K_cube_le_defaultHW_so {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    let w := (2 * K) ^ 3
    1 ≤ w ∧ 2 * d ≤ 3 * w ∧
      (∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) ∧
      (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
        p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2) < w ∧
      2 * K ^ 3 ≤ 2 ^ (8 * packedSO d K w + 1) := by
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
  have hpow := pow_le_packedSO (d := d) (by omega : 2 ≤ K) hw1 hres
  exact ⟨hw1, h2d, hres, eta_fst_lt_two_mul_pow_three hK64 hd hdK,
    two_K_cube_le_two_pow_eight_mul (by decide) hK3 hw1 hpow⟩

private lemma two_K_cube_le_defaultHW_q {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    2 * K ^ 3 ≤ 2 ^ (8 * packedQC d K w + 1) ∧
      2 * K ^ 3 ≤ 2 ^ (8 * packedQO d K w + 1) ∧
      2 * K ^ 3 ≤ 2 ^ (8 * max (packedQO d K w) (packedQTY d K w) + 1) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  have hpowC : (2 ^ (2 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedQC d K w := by
    refine le_trans (Nat.pow_le_pow_right (by positivity) ?_) (pow_le_packedQC hd hK3 hw)
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) 1
  have hO := two_K_cube_le_two_pow_eight_mul le_rfl hK3 hw1 (pow_le_packedQO hd hK3 hw)
  exact ⟨two_K_cube_le_two_pow_eight_mul le_rfl hK3 hw1 hpowC, hO,
    hO.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

private lemma elem_d_mul_pow_le {d c k b : ℕ} (hc : c ≤ 2 ^ b) :
    c * d * (64 ^ d) ^ k ≤ 2 ^ ((6 * k + 1) * d + b) := by
  have hd_lt : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have h64 : (64 ^ d) ^ k = 2 ^ (6 * k * d) := by
    rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul, ← pow_mul]
    congr 1; ring
  calc c * d * (64 ^ d) ^ k ≤ 2 ^ b * 2 ^ d * 2 ^ (6 * k * d) :=
        Nat.mul_le_mul (Nat.mul_le_mul hc hd_lt) h64.le
    _ = 2 ^ ((6 * k + 1) * d + b) := by
        rw [← pow_add, ← pow_add]; congr 1; ring

private lemma sc_defaultHW_call {m₀ K : ℕ} (pre : ArithSLP 1 m₀) {rK rC rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrC : rC < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hK64 : 64 ≤ K)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hpC : pre.run ![d] ⟨rC, hrC⟩ = 2 * K)
    (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = (2 * K) ^ 4)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call scDefaultGivenCProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩,
      .reg ⟨rC, hrC⟩]
    prog.run ![d] ⟨1 + m₀ + 87, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 90, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤ 2 ^ (8 * packedSC d K ((2 * K) ^ 4) + 1) := by
  obtain ⟨hw1, hres, heta, h2K⟩ := two_K_cube_le_defaultHW_sc hd hns hK hK64
  have hwire := wire4_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw hpC
  obtain ⟨hx1, hy1, hsd1, hex1, hbl1⟩ := scDefaultGivenCProg_spec hd hns hK hw1 hres heta
  have hc := call_chain pre scDefaultGivenCProg _ ![d] ![d, K, (2 * K) ^ 4, 2 * K] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 87) (by decide) rfl hx1,
    run_call_new_val hwire (j := 90) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

private lemma so_defaultHW_call {m₀ K : ℕ} (pre : ArithSLP 1 m₀) {rK rh rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrh : rh < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hK64 : 64 ≤ K)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hph : pre.run ![d] ⟨rh, hrh⟩ = 2 * K)
    (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = (2 * K) ^ 3)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call soDefaultGivenHProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩,
      .reg ⟨rh, hrh⟩]
    prog.run ![d] ⟨1 + m₀ + 93, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 96, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤ 2 ^ (8 * packedSO d K ((2 * K) ^ 3) + 1) := by
  obtain ⟨hw1, h2d, hres, heta, h2K⟩ := two_K_cube_le_defaultHW_so hd hns hK hK64
  have hwire := wire4_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw hph
  obtain ⟨hx1, hy1, hsd1, hex1, hbl1⟩ := soDefaultGivenHProg_spec hd hns hK hw1 h2d hres heta
  have hc := call_chain pre soDefaultGivenHProg _ ![d] ![d, K, (2 * K) ^ 3, 2 * K] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 93) (by decide) rfl hx1,
    run_call_new_val hwire (j := 96) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

private lemma qc_defaultHW_call {m₀ K w : ℕ} (pre : ArithSLP 1 m₀) {rK rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = w)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call qcProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩]
    prog.run ![d] ⟨1 + m₀ + 119, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 122, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤ 2 ^ (8 * packedQC d K w + 1) := by
  have h2K := (two_K_cube_le_defaultHW_q hd hns hK hw).1
  have hwire := wire3_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw
  obtain ⟨hx1, hy1, hsd1, hex1, _, _, hbl1⟩ := qcProg_thm hd hns hK hw
  have hc := call_chain pre qcProg _ ![d] ![d, K, w] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 119) (by decide) rfl hx1,
    run_call_new_val hwire (j := 122) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

private lemma qo_defaultHW_call {m₀ K w : ℕ} (pre : ArithSLP 1 m₀) {rK rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hwd : d ≤ w)
    (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = w)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call qoProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩]
    prog.run ![d] ⟨1 + m₀ + 125, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 128, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤ 2 ^ (8 * packedQO d K w + 1) := by
  have h2K := (two_K_cube_le_defaultHW_q hd hns hK hw).2.1
  have hwire := wire3_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw
  obtain ⟨hx1, hy1, hsd1, hex1, _, _, _, hbl1⟩ := qoProg_thm hd hns hK hwd hw
  have hc := call_chain pre qoProg _ ![d] ![d, K, w] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 125) (by decide) rfl hx1,
    run_call_new_val hwire (j := 128) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

private lemma qt_defaultHW_call {m₀ K w : ℕ} (pre : ArithSLP 1 m₀) {rK rw_reg : ℕ}
    (hrK : rK < 1 + m₀) (hrw : rw_reg < 1 + m₀)
    {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w)
    (hpK : pre.run ![d] ⟨rK, hrK⟩ = K) (hpw : pre.run ![d] ⟨rw_reg, hrw⟩ = w)
    (hs_pre : pre.SafeDiv ![d] ∧ pre.ExactSub ![d] ∧ bitLen (pre.maxStepVal ![d]) ≤ 2 * K ^ 3) :
    let prog := pre.call qtProg ![.reg 0, .reg ⟨rK, hrK⟩, .reg ⟨rw_reg, hrw⟩]
    prog.run ![d] ⟨1 + m₀ + 155, by omega⟩ = pellX d 1 ∧
      prog.run ![d] ⟨1 + m₀ + 158, by omega⟩ = pellY d 1 ∧
      prog.SafeDiv ![d] ∧ prog.ExactSub ![d] ∧
      bitLen (prog.maxStepVal ![d]) ≤
        2 ^ (8 * max (packedQO d K w) (packedQTY d K w) + 1) := by
  have h2K := (two_K_cube_le_defaultHW_q hd hns hK hw).2.2
  have hwire := wire3_eq (run_input_val pre ![d] (i := 0) (by decide) rfl) hpK hpw
  obtain ⟨hx1, hy1, hsd1, hex1, _, _, _, hbl1⟩ := qtProg_thm hd hns hK hw
  have hc := call_chain pre qtProg _ ![d] ![d, K, w] hwire
    ⟨hs_pre.1, hs_pre.2.1, hs_pre.2.2.trans h2K⟩ ⟨hsd1, hex1, hbl1⟩
  exact ⟨run_call_new_val hwire (j := 155) (by decide) rfl hx1,
    run_call_new_val hwire (j := 158) (by decide) rfl hy1, hc.1, hc.2.1, hc.2.2⟩

/-! ### Elementary default-HW complete programs (`ArithSLP 1`) -/

/-- Complete `1`-input Program SC with elementary parameters (`94` operations = `E-SC` `3` +
default-HW SC core `91`), returning `(X_1, Y_1)` in registers `(91, 94)`. -/
def elemSCProg : ArithSLP 1 94 :=
  elemParamSCProg.call scDefaultGivenCProg ![.reg 0, .reg 1, .reg 3, .reg 2]

/-- Table 2 (`E-SC`, Default HW): for every nonsquare `d ≥ 2`, `elemSCProg` outputs
`(pellX d 1, pellY d 1)` in registers `(91, 94)`, satisfies `SafeDiv` and `ExactSub`, has packed
`bitLen` at most `144 * (64 ^ d) ^ 8 ≤ 2 ^ (48 * d + 8)`, and has full intermediate `bitLen` at
most `2 ^ (2 ^ (2 ^ (48 * d + 8) + 3))`. -/
theorem elemSCProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let M := packedSC d K ((2 * K) ^ 4)
    elemSCProg.run ![d] ⟨91, by decide⟩ = pellX d 1 ∧
      elemSCProg.run ![d] ⟨94, by decide⟩ = pellY d 1 ∧
      elemSCProg.SafeDiv ![d] ∧ elemSCProg.ExactSub ![d] ∧
      bitLen M ≤ 144 * K ^ 8 ∧ bitLen M ≤ 2 ^ (48 * d + 8) ∧
      bitLen (elemSCProg.maxStepVal ![d]) ≤ 2 ^ (8 * M + 1) ∧
      bitLen (elemSCProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (48 * d + 8) + 3)) := by
  set K := 64 ^ d
  obtain ⟨hr1, hr2, hr3, hsd0, hex0, _, hbl0⟩ := elemParamSCProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := sc_defaultHW_call elemParamSCProg (by decide) (by decide)
    (by decide) hd hns (elemParam_K_gt hd hns) (elemParam_K_ge hd).2.1 hr1 hr2 hr3
    ⟨hsd0, hex0, hbl0⟩
  have hpack := (scProg_thm hd hns (elemParam_K_gt hd hns) (elemParam_K_ge hd).2.1).2.2.2.2.2.1
  have hpack2 : bitLen (packedSC d K ((2 * K) ^ 4)) ≤ 2 ^ (48 * d + 8) :=
    (bitLen_elem_packed_le (by decide : 144 ≤ 2 ^ 8) hpack).trans_eq (congrArg (2 ^ ·) (by ring))
  exact ⟨hx1, hy1, hsd, hex, hpack, hpack2, hbl, hbl.trans (two_pow_eight_mul_le_tower hpack2)⟩

/-- Bundled `evalPair` form of `elemSCProg_thm` at output registers `(91, 94)`. -/
theorem elemSCProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemSCProg.evalPair ⟨91, by decide⟩ ⟨94, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemSCProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program SO with elementary parameters (`100` operations = `E-SO` `3` +
default-HW SO core `97`), returning `(X_1, Y_1)` in registers `(97, 100)`. -/
def elemSOProg : ArithSLP 1 100 :=
  elemParamSOProg.call soDefaultGivenHProg ![.reg 0, .reg 1, .reg 3, .reg 2]

/-- Table 2 (`E-SO`, Default HW): for every nonsquare `d ≥ 2`, `elemSOProg` outputs
`(pellX d 1, pellY d 1)` in registers `(97, 100)`, satisfies `SafeDiv` and `ExactSub`, has packed
`bitLen` at most `24 * (64 ^ d) ^ 6 ≤ 2 ^ (36 * d + 5)`, and has full intermediate `bitLen` at most
`2 ^ (2 ^ (2 ^ (36 * d + 5) + 3))`. -/
theorem elemSOProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let M := packedSO d K ((2 * K) ^ 3)
    elemSOProg.run ![d] ⟨97, by decide⟩ = pellX d 1 ∧
      elemSOProg.run ![d] ⟨100, by decide⟩ = pellY d 1 ∧
      elemSOProg.SafeDiv ![d] ∧ elemSOProg.ExactSub ![d] ∧
      bitLen M ≤ 24 * K ^ 6 ∧ bitLen M ≤ 2 ^ (36 * d + 5) ∧
      bitLen (elemSOProg.maxStepVal ![d]) ≤ 2 ^ (8 * M + 1) ∧
      bitLen (elemSOProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (36 * d + 5) + 3)) := by
  set K := 64 ^ d
  obtain ⟨hr1, hr2, hr3, hsd0, hex0, _, hbl0⟩ := elemParamSOProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := so_defaultHW_call elemParamSOProg (by decide) (by decide)
    (by decide) hd hns (elemParam_K_gt hd hns) (elemParam_K_ge hd).2.1 hr1 hr2 hr3
    ⟨hsd0, hex0, hbl0⟩
  have hpack := (soProg_thm hd hns (elemParam_K_gt hd hns) (elemParam_K_ge hd).2.1).2.2.2.2.1
  have hpack2 : bitLen (packedSO d K ((2 * K) ^ 3)) ≤ 2 ^ (36 * d + 5) :=
    (bitLen_elem_packed_le (by decide : 24 ≤ 2 ^ 5) hpack).trans_eq (congrArg (2 ^ ·) (by ring))
  exact ⟨hx1, hy1, hsd, hex, hpack, hpack2, hbl, hbl.trans (two_pow_eight_mul_le_tower hpack2)⟩

/-- Bundled `evalPair` form of `elemSOProg_thm` at output registers `(97, 100)`. -/
theorem elemSOProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemSOProg.evalPair ⟨97, by decide⟩ ⟨100, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemSOProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QC with elementary parameters (`125` operations = `E-Q` `2` +
`qcProg` `123`), returning `(X_1, Y_1)` in registers `(122, 125)`. -/
def elemQCProg : ArithSLP 1 125 :=
  elemParamQProg.call qcProg ![.reg 0, .reg 1, .reg 2]

/-- Table 2 (`E-Q`, QC Default HW): for every nonsquare `d ≥ 2`, `elemQCProg` outputs
`(pellX d 1, pellY d 1)` in registers `(122, 125)`, satisfies `SafeDiv` and `ExactSub`, has packed
`bitLen` at most `156 * d * (64 ^ d) ^ 4 ≤ 2 ^ (25 * d + 8)`, and has full intermediate `bitLen` at
most `2 ^ (2 ^ (2 ^ (25 * d + 8) + 3))`. -/
theorem elemQCProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let M := packedQC d K (26 * d)
    elemQCProg.run ![d] ⟨122, by decide⟩ = pellX d 1 ∧
      elemQCProg.run ![d] ⟨125, by decide⟩ = pellY d 1 ∧
      elemQCProg.SafeDiv ![d] ∧ elemQCProg.ExactSub ![d] ∧
      bitLen M ≤ 156 * d * K ^ 4 ∧ bitLen M ≤ 2 ^ (25 * d + 8) ∧
      bitLen (elemQCProg.maxStepVal ![d]) ≤ 2 ^ (8 * M + 1) ∧
      bitLen (elemQCProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (25 * d + 8) + 3)) := by
  set K := 64 ^ d
  have hK3 := three_le_K_of_pellX hd hns (elemParam_K_gt hd hns)
  have hw := (elemParam_sq_w_valid d).1
  obtain ⟨hr1, hr2, hsd0, hex0, _, hbl0⟩ := elemParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qc_defaultHW_call elemParamQProg (by decide) (by decide)
    hd hns (elemParam_K_gt hd hns) hw hr1 hr2 ⟨hsd0, hex0, hbl0⟩
  have hpack0 := bitLen_packedQC_le hd hK3 hw
  have hpack : bitLen (packedQC d K (26 * d)) ≤ 156 * d * K ^ 4 := by
    refine hpack0.trans ?_
    have h1 : 2 * K + 1 ≤ 3 * K := by omega
    calc 2 * (26 * d) * (2 * K + 1) * K ^ 3
        ≤ 2 * (26 * d) * (3 * K) * K ^ 3 := by gcongr
      _ = 156 * d * K ^ 4 := by ring
  have hpack2 : bitLen (packedQC d K (26 * d)) ≤ 2 ^ (25 * d + 8) :=
    hpack.trans
      ((elem_d_mul_pow_le (by decide : 156 ≤ 2 ^ 8)).trans_eq (congrArg (2 ^ ·) (by ring)))
  exact ⟨hx1, hy1, hsd, hex, hpack, hpack2, hbl, hbl.trans (two_pow_eight_mul_le_tower hpack2)⟩

/-- Bundled `evalPair` form of `elemQCProg_thm` at output registers `(122, 125)`. -/
theorem elemQCProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemQCProg.evalPair ⟨122, by decide⟩ ⟨125, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemQCProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QO with elementary parameters (`131` operations = `E-Q` `2` +
`qoProg` `129`), returning `(X_1, Y_1)` in registers `(128, 131)`. -/
def elemQOProg : ArithSLP 1 131 :=
  elemParamQProg.call qoProg ![.reg 0, .reg 1, .reg 2]

/-- Table 2 (`E-Q`, QO Default HW): for every nonsquare `d ≥ 2`, `elemQOProg` outputs
`(pellX d 1, pellY d 1)` in registers `(128, 131)`, satisfies `SafeDiv` and `ExactSub`, has packed
`bitLen` at most `52 * d * (64 ^ d) ^ 3 ≤ 2 ^ (19 * d + 6)`, and has full intermediate `bitLen` at
most `2 ^ (2 ^ (2 ^ (19 * d + 6) + 3))`. -/
theorem elemQOProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let M := packedQO d K (26 * d)
    elemQOProg.run ![d] ⟨128, by decide⟩ = pellX d 1 ∧
      elemQOProg.run ![d] ⟨131, by decide⟩ = pellY d 1 ∧
      elemQOProg.SafeDiv ![d] ∧ elemQOProg.ExactSub ![d] ∧
      bitLen M ≤ 52 * d * K ^ 3 ∧ bitLen M ≤ 2 ^ (19 * d + 6) ∧
      bitLen (elemQOProg.maxStepVal ![d]) ≤ 2 ^ (8 * M + 1) ∧
      bitLen (elemQOProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (19 * d + 6) + 3)) := by
  set K := 64 ^ d
  have hK3 := three_le_K_of_pellX hd hns (elemParam_K_gt hd hns)
  have hvalid := elemParam_sq_w_valid d
  obtain ⟨hr1, hr2, hsd0, hex0, _, hbl0⟩ := elemParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qo_defaultHW_call elemParamQProg (by decide) (by decide)
    hd hns (elemParam_K_gt hd hns) hvalid.2 hvalid.1 hr1 hr2 ⟨hsd0, hex0, hbl0⟩
  have hpack : bitLen (packedQO d K (26 * d)) ≤ 52 * d * K ^ 3 :=
    (bitLen_packedQO_le hd hK3 hvalid.1).trans_eq (by ring)
  have hpack2 : bitLen (packedQO d K (26 * d)) ≤ 2 ^ (19 * d + 6) :=
    hpack.trans ((elem_d_mul_pow_le (by decide : 52 ≤ 2 ^ 6)).trans_eq (congrArg (2 ^ ·) (by ring)))
  exact ⟨hx1, hy1, hsd, hex, hpack, hpack2, hbl, hbl.trans (two_pow_eight_mul_le_tower hpack2)⟩

/-- Bundled `evalPair` form of `elemQOProg_thm` at output registers `(128, 131)`. -/
theorem elemQOProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemQOProg.evalPair ⟨128, by decide⟩ ⟨131, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemQOProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QT with elementary parameters (`161` operations = `E-Q` `2` +
`qtProg` `159`), returning `(X_1, Y_1)` in registers `(158, 161)`. -/
def elemQTProg : ArithSLP 1 161 :=
  elemParamQProg.call qtProg ![.reg 0, .reg 1, .reg 2]

/-- Table 2 (`E-Q`, QT Default HW): for every nonsquare `d ≥ 2`, `elemQTProg` outputs
`(pellX d 1, pellY d 1)` in registers `(158, 161)`, satisfies `SafeDiv` and `ExactSub`, has both
packed `bitLen` bounds at most `52 * d * (64 ^ d) ^ 3 ≤ 2 ^ (19 * d + 6)`, and has full
intermediate `bitLen` at most `2 ^ (2 ^ (2 ^ (19 * d + 6) + 3))`. -/
theorem elemQTProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := 64 ^ d
    let Mx := packedQO d K (26 * d)
    let My := packedQTY d K (26 * d)
    elemQTProg.run ![d] ⟨158, by decide⟩ = pellX d 1 ∧
      elemQTProg.run ![d] ⟨161, by decide⟩ = pellY d 1 ∧
      elemQTProg.SafeDiv ![d] ∧ elemQTProg.ExactSub ![d] ∧
      bitLen Mx ≤ 52 * d * K ^ 3 ∧ bitLen My ≤ 52 * d * K ^ 3 ∧
      bitLen Mx ≤ 2 ^ (19 * d + 6) ∧ bitLen My ≤ 2 ^ (19 * d + 6) ∧
      bitLen (elemQTProg.maxStepVal ![d]) ≤ 2 ^ (8 * max Mx My + 1) ∧
      bitLen (elemQTProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (19 * d + 6) + 3)) := by
  set K := 64 ^ d
  have hK3 := three_le_K_of_pellX hd hns (elemParam_K_gt hd hns)
  have hw := (elemParam_sq_w_valid d).1
  obtain ⟨hr1, hr2, hsd0, hex0, _, hbl0⟩ := elemParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qt_defaultHW_call elemParamQProg (by decide) (by decide)
    hd hns (elemParam_K_gt hd hns) hw hr1 hr2 ⟨hsd0, hex0, hbl0⟩
  have hpx : bitLen (packedQO d K (26 * d)) ≤ 52 * d * K ^ 3 :=
    (bitLen_packedQO_le hd hK3 hw).trans_eq (by ring)
  have hpy : bitLen (packedQTY d K (26 * d)) ≤ 52 * d * K ^ 3 :=
    (bitLen_packedQTY_le hd hK3 hw).trans_eq (by ring)
  have hpx2 : bitLen (packedQO d K (26 * d)) ≤ 2 ^ (19 * d + 6) :=
    hpx.trans ((elem_d_mul_pow_le (by decide : 52 ≤ 2 ^ 6)).trans_eq (congrArg (2 ^ ·) (by ring)))
  have hpy2 : bitLen (packedQTY d K (26 * d)) ≤ 2 ^ (19 * d + 6) :=
    hpy.trans ((elem_d_mul_pow_le (by decide : 52 ≤ 2 ^ 6)).trans_eq (congrArg (2 ^ ·) (by ring)))
  have hmax : bitLen (max (packedQO d K (26 * d)) (packedQTY d K (26 * d))) ≤ 2 ^ (19 * d + 6) := by
    rw [bitLen_max, max_le_iff]; exact ⟨hpx2, hpy2⟩
  exact ⟨hx1, hy1, hsd, hex, hpx, hpy, hpx2, hpy2, hbl,
    hbl.trans (two_pow_eight_mul_le_tower hmax)⟩

/-- Bundled `evalPair` form of `elemQTProg_thm` at output registers `(158, 161)`. -/
theorem elemQTProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    elemQTProg.evalPair ⟨158, by decide⟩ ⟨161, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := elemQTProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-! ### Hua default-HW complete programs (`ArithSLP 1`) -/

/-- Complete `1`-input Program SC with Hua parameters (`103` operations = `H-SC` `12` +
default-HW SC core `91`), returning `(X_1, Y_1)` in registers `(100, 103)`. -/
def huaSCProg : ArithSLP 1 103 :=
  huaParamSCProg.call scDefaultGivenCProg ![.reg 0, .reg 10, .reg 12, .reg 11]

/-- Table 2 (`H-SC`, Default HW): for every nonsquare `d ≥ 2`, `huaSCProg` outputs
`(pellX d 1, pellY d 1)` in registers `(100, 103)`, satisfies `SafeDiv` and `ExactSub`, has packed
`bitLen` at most `144 * K ^ 8 ≤ 2 ^ (8 * bitLen K + 8)` (`2 ^ O(√d * log d)`), and satisfies both
`ℕ` and `ℝ` triply-exponential `2 ^ (2 ^ (2 ^ O(√d * log d)))` intermediate `bitLen` bounds. -/
theorem huaSCProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let M := packedSC d K ((2 * K) ^ 4)
    let E : ℝ := 16 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 8
    huaSCProg.run ![d] ⟨100, by decide⟩ = pellX d 1 ∧
      huaSCProg.run ![d] ⟨103, by decide⟩ = pellY d 1 ∧
      huaSCProg.SafeDiv ![d] ∧ huaSCProg.ExactSub ![d] ∧
      bitLen M ≤ 144 * K ^ 8 ∧ bitLen M ≤ 2 ^ (8 * bitLen K + 8) ∧
      (bitLen M : ℝ) ≤ (2 : ℝ) ^ E ∧
      bitLen (huaSCProg.maxStepVal ![d]) ≤ 2 ^ (8 * M + 1) ∧
      bitLen (huaSCProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (8 * bitLen K + 8) + 3)) ∧
      (bitLen (huaSCProg.maxStepVal ![d]) : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) ^ E + 3)) := by
  set K := huaBoxParam d
  obtain ⟨hr10, hr11, hr12, hsd0, hex0, hbl0⟩ := huaParamSCProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := sc_defaultHW_call huaParamSCProg (by decide) (by decide)
    (by decide) hd hns (huaParam_K_gt hd hns) (huaParam_K_ge hd).2.1 hr10 hr11 hr12
    ⟨hsd0, hex0, hbl0⟩
  have hpack := (scProg_thm hd hns (huaParam_K_gt hd hns) (huaParam_K_ge hd).2.1).2.2.2.2.2.1
  have hpack2 : bitLen (packedSC d K ((2 * K) ^ 4)) ≤ 2 ^ (8 * bitLen K + 8) :=
    bitLen_hua_packed_le (by decide : 144 ≤ 2 ^ 8) hpack
  have hpackR : (bitLen (packedSC d K ((2 * K) ^ 4)) : ℝ) ≤
      (2 : ℝ) ^ (16 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 8) :=
    (bitLen_hua_packed_real_le hd hpack2).trans_eq (congrArg ((2 : ℝ) ^ ·) (by norm_num))
  exact ⟨hx1, hy1, hsd, hex, hpack, hpack2, hpackR, hbl,
    hbl.trans (two_pow_eight_mul_le_tower hpack2), bitLen_defaultHW_hua_real_tower hbl hpackR⟩

/-- Bundled `evalPair` form of `huaSCProg_thm` at output registers `(100, 103)`. -/
theorem huaSCProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaSCProg.evalPair ⟨100, by decide⟩ ⟨103, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaSCProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program SO with Hua parameters (`109` operations = `H-SO` `12` +
default-HW SO core `97`), returning `(X_1, Y_1)` in registers `(106, 109)`. -/
def huaSOProg : ArithSLP 1 109 :=
  huaParamSOProg.call soDefaultGivenHProg ![.reg 0, .reg 10, .reg 12, .reg 11]

/-- Table 2 (`H-SO`, Default HW): for every nonsquare `d ≥ 2`, `huaSOProg` outputs
`(pellX d 1, pellY d 1)` in registers `(106, 109)`, satisfies `SafeDiv` and `ExactSub`, has packed
`bitLen` at most `24 * K ^ 6 ≤ 2 ^ (6 * bitLen K + 5)` (`2 ^ O(√d * log d)`), and satisfies both
`ℕ` and `ℝ` triply-exponential `2 ^ (2 ^ (2 ^ O(√d * log d)))` intermediate `bitLen` bounds. -/
theorem huaSOProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let M := packedSO d K ((2 * K) ^ 3)
    let E : ℝ := 12 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 5
    huaSOProg.run ![d] ⟨106, by decide⟩ = pellX d 1 ∧
      huaSOProg.run ![d] ⟨109, by decide⟩ = pellY d 1 ∧
      huaSOProg.SafeDiv ![d] ∧ huaSOProg.ExactSub ![d] ∧
      bitLen M ≤ 24 * K ^ 6 ∧ bitLen M ≤ 2 ^ (6 * bitLen K + 5) ∧
      (bitLen M : ℝ) ≤ (2 : ℝ) ^ E ∧
      bitLen (huaSOProg.maxStepVal ![d]) ≤ 2 ^ (8 * M + 1) ∧
      bitLen (huaSOProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (6 * bitLen K + 5) + 3)) ∧
      (bitLen (huaSOProg.maxStepVal ![d]) : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) ^ E + 3)) := by
  set K := huaBoxParam d
  obtain ⟨hr10, hr11, hr12, hsd0, hex0, hbl0⟩ := huaParamSOProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := so_defaultHW_call huaParamSOProg (by decide) (by decide)
    (by decide) hd hns (huaParam_K_gt hd hns) (huaParam_K_ge hd).2.1 hr10 hr11 hr12
    ⟨hsd0, hex0, hbl0⟩
  have hpack := (soProg_thm hd hns (huaParam_K_gt hd hns) (huaParam_K_ge hd).2.1).2.2.2.2.1
  have hpack2 : bitLen (packedSO d K ((2 * K) ^ 3)) ≤ 2 ^ (6 * bitLen K + 5) :=
    bitLen_hua_packed_le (by decide : 24 ≤ 2 ^ 5) hpack
  have hpackR : (bitLen (packedSO d K ((2 * K) ^ 3)) : ℝ) ≤
      (2 : ℝ) ^ (12 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 5) :=
    (bitLen_hua_packed_real_le hd hpack2).trans_eq (congrArg ((2 : ℝ) ^ ·) (by norm_num))
  exact ⟨hx1, hy1, hsd, hex, hpack, hpack2, hpackR, hbl,
    hbl.trans (two_pow_eight_mul_le_tower hpack2), bitLen_defaultHW_hua_real_tower hbl hpackR⟩

/-- Bundled `evalPair` form of `huaSOProg_thm` at output registers `(106, 109)`. -/
theorem huaSOProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaSOProg.evalPair ⟨106, by decide⟩ ⟨109, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaSOProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QC with Hua parameters (`137` operations = `H-Q` `14` + `qcProg`
`123`), returning `(X_1, Y_1)` in registers `(134, 137)`. -/
def huaQCProg : ArithSLP 1 137 :=
  huaParamQProg.call qcProg ![.reg 0, .reg 10, .reg 14]

/-- Table 2 (`H-Q`, QC Default HW): for every nonsquare `d ≥ 2`, `huaQCProg` outputs
`(pellX d 1, pellY d 1)` in registers `(134, 137)`, satisfies `SafeDiv` and `ExactSub`, has packed
`bitLen` at most `6 * K ^ 5 ≤ 2 ^ (5 * bitLen K + 3)` (`2 ^ O(√d * log d)`), and satisfies both
`ℕ` and `ℝ` triply-exponential `2 ^ (2 ^ (2 ^ O(√d * log d)))` intermediate `bitLen` bounds. -/
theorem huaQCProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let w := (4 * huaRootParam d + 2) * (d + 5)
    let M := packedQC d K w
    let E : ℝ := 10 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 3
    huaQCProg.run ![d] ⟨134, by decide⟩ = pellX d 1 ∧
      huaQCProg.run ![d] ⟨137, by decide⟩ = pellY d 1 ∧
      huaQCProg.SafeDiv ![d] ∧ huaQCProg.ExactSub ![d] ∧
      bitLen M ≤ 6 * K ^ 5 ∧ bitLen M ≤ 2 ^ (5 * bitLen K + 3) ∧
      (bitLen M : ℝ) ≤ (2 : ℝ) ^ E ∧
      bitLen (huaQCProg.maxStepVal ![d]) ≤ 2 ^ (8 * M + 1) ∧
      bitLen (huaQCProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (5 * bitLen K + 3) + 3)) ∧
      (bitLen (huaQCProg.maxStepVal ![d]) : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) ^ E + 3)) := by
  set K := huaBoxParam d; set w := (4 * huaRootParam d + 2) * (d + 5)
  have hK_gt := huaParam_K_gt hd hns
  have hK3 := three_le_K_of_pellX hd hns hK_gt
  have hw := (huaParam_sq_w_valid d).1
  have hwK := huaParam_w_le_K hd
  obtain ⟨hr10, hr14, hsd0, hex0, hbl0⟩ := huaParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qc_defaultHW_call huaParamQProg (by decide) (by decide)
    hd hns hK_gt hw hr10 hr14 ⟨hsd0, hex0, hbl0⟩
  have hpack : bitLen (packedQC d K w) ≤ 6 * K ^ 5 := by
    refine (bitLen_packedQC_le hd hK3 hw).trans ?_
    have h2K1 : 2 * K + 1 ≤ 3 * K := by omega
    calc 2 * w * (2 * K + 1) * K ^ 3 ≤ 2 * K * (3 * K) * K ^ 3 := by gcongr
      _ = 6 * K ^ 5 := by ring
  have hpack2 : bitLen (packedQC d K w) ≤ 2 ^ (5 * bitLen K + 3) :=
    bitLen_hua_packed_le (by decide : 6 ≤ 2 ^ 3) hpack
  have hpackR : (bitLen (packedQC d K w) : ℝ) ≤
      (2 : ℝ) ^ (10 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 3) :=
    (bitLen_hua_packed_real_le hd hpack2).trans_eq (congrArg ((2 : ℝ) ^ ·) (by norm_num))
  exact ⟨hx1, hy1, hsd, hex, hpack, hpack2, hpackR, hbl,
    hbl.trans (two_pow_eight_mul_le_tower hpack2), bitLen_defaultHW_hua_real_tower hbl hpackR⟩

/-- Bundled `evalPair` form of `huaQCProg_thm` at output registers `(134, 137)`. -/
theorem huaQCProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaQCProg.evalPair ⟨134, by decide⟩ ⟨137, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaQCProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QO with Hua parameters (`143` operations = `H-Q` `14` + `qoProg`
`129`), returning `(X_1, Y_1)` in registers `(140, 143)`. -/
def huaQOProg : ArithSLP 1 143 :=
  huaParamQProg.call qoProg ![.reg 0, .reg 10, .reg 14]

/-- Table 2 (`H-Q`, QO Default HW): for every nonsquare `d ≥ 2`, `huaQOProg` outputs
`(pellX d 1, pellY d 1)` in registers `(140, 143)`, satisfies `SafeDiv` and `ExactSub`, has packed
`bitLen` at most `2 * K ^ 4 ≤ 2 ^ (4 * bitLen K + 1)` (`2 ^ O(√d * log d)`), and satisfies both
`ℕ` and `ℝ` triply-exponential `2 ^ (2 ^ (2 ^ O(√d * log d)))` intermediate `bitLen` bounds. -/
theorem huaQOProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let w := (4 * huaRootParam d + 2) * (d + 5)
    let M := packedQO d K w
    let E : ℝ := 8 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 1
    huaQOProg.run ![d] ⟨140, by decide⟩ = pellX d 1 ∧
      huaQOProg.run ![d] ⟨143, by decide⟩ = pellY d 1 ∧
      huaQOProg.SafeDiv ![d] ∧ huaQOProg.ExactSub ![d] ∧
      bitLen M ≤ 2 * K ^ 4 ∧ bitLen M ≤ 2 ^ (4 * bitLen K + 1) ∧
      (bitLen M : ℝ) ≤ (2 : ℝ) ^ E ∧
      bitLen (huaQOProg.maxStepVal ![d]) ≤ 2 ^ (8 * M + 1) ∧
      bitLen (huaQOProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (4 * bitLen K + 1) + 3)) ∧
      (bitLen (huaQOProg.maxStepVal ![d]) : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) ^ E + 3)) := by
  set K := huaBoxParam d; set w := (4 * huaRootParam d + 2) * (d + 5)
  have hK_gt := huaParam_K_gt hd hns
  have hK3 := three_le_K_of_pellX hd hns hK_gt
  have hvalid := huaParam_sq_w_valid d
  have hwK := huaParam_w_le_K hd
  obtain ⟨hr10, hr14, hsd0, hex0, hbl0⟩ := huaParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qo_defaultHW_call huaParamQProg (by decide) (by decide)
    hd hns hK_gt hvalid.2 hvalid.1 hr10 hr14 ⟨hsd0, hex0, hbl0⟩
  have hpack : bitLen (packedQO d K w) ≤ 2 * K ^ 4 := by
    refine (bitLen_packedQO_le hd hK3 hvalid.1).trans ?_
    calc 2 * w * K ^ 3 ≤ 2 * K * K ^ 3 := by gcongr
      _ = 2 * K ^ 4 := by ring
  have hpack2 : bitLen (packedQO d K w) ≤ 2 ^ (4 * bitLen K + 1) :=
    bitLen_hua_packed_le (by decide : 2 ≤ 2 ^ 1) hpack
  have hpackR : (bitLen (packedQO d K w) : ℝ) ≤
      (2 : ℝ) ^ (8 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 1) :=
    (bitLen_hua_packed_real_le hd hpack2).trans_eq (congrArg ((2 : ℝ) ^ ·) (by norm_num))
  exact ⟨hx1, hy1, hsd, hex, hpack, hpack2, hpackR, hbl,
    hbl.trans (two_pow_eight_mul_le_tower hpack2), bitLen_defaultHW_hua_real_tower hbl hpackR⟩

/-- Bundled `evalPair` form of `huaQOProg_thm` at output registers `(140, 143)`. -/
theorem huaQOProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaQOProg.evalPair ⟨140, by decide⟩ ⟨143, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaQOProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

/-- Complete `1`-input Program QT with Hua parameters (`173` operations = `H-Q` `14` + `qtProg`
`159`), returning `(X_1, Y_1)` in registers `(170, 173)`. -/
def huaQTProg : ArithSLP 1 173 :=
  huaParamQProg.call qtProg ![.reg 0, .reg 10, .reg 14]

/-- Table 2 (`H-Q`, QT Default HW): for every nonsquare `d ≥ 2`, `huaQTProg` outputs
`(pellX d 1, pellY d 1)` in registers `(170, 173)`, satisfies `SafeDiv` and `ExactSub`, has both
packed `bitLen` bounds at most `2 * K ^ 4 ≤ 2 ^ (4 * bitLen K + 1)` (`2 ^ O(√d * log d)`), and
satisfies both `ℕ` and `ℝ` triply-exponential `2 ^ (2 ^ (2 ^ O(√d * log d)))` intermediate
`bitLen` bounds. -/
theorem huaQTProg_thm {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    let K := huaBoxParam d
    let w := (4 * huaRootParam d + 2) * (d + 5)
    let Mx := packedQO d K w
    let My := packedQTY d K w
    let E : ℝ := 8 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 1
    huaQTProg.run ![d] ⟨170, by decide⟩ = pellX d 1 ∧
      huaQTProg.run ![d] ⟨173, by decide⟩ = pellY d 1 ∧
      huaQTProg.SafeDiv ![d] ∧ huaQTProg.ExactSub ![d] ∧
      bitLen Mx ≤ 2 * K ^ 4 ∧ bitLen My ≤ 2 * K ^ 4 ∧
      bitLen Mx ≤ 2 ^ (4 * bitLen K + 1) ∧ bitLen My ≤ 2 ^ (4 * bitLen K + 1) ∧
      (bitLen Mx : ℝ) ≤ (2 : ℝ) ^ E ∧ (bitLen My : ℝ) ≤ (2 : ℝ) ^ E ∧
      bitLen (huaQTProg.maxStepVal ![d]) ≤ 2 ^ (8 * max Mx My + 1) ∧
      bitLen (huaQTProg.maxStepVal ![d]) ≤ 2 ^ (2 ^ (2 ^ (4 * bitLen K + 1) + 3)) ∧
      (bitLen (huaQTProg.maxStepVal ![d]) : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) ^ ((2 : ℝ) ^ E + 3)) := by
  set K := huaBoxParam d; set w := (4 * huaRootParam d + 2) * (d + 5)
  have hK_gt := huaParam_K_gt hd hns
  have hK3 := three_le_K_of_pellX hd hns hK_gt
  have hw := (huaParam_sq_w_valid d).1
  have hwK := huaParam_w_le_K hd
  obtain ⟨hr10, hr14, hsd0, hex0, hbl0⟩ := huaParamQProg_spec hd
  obtain ⟨hx1, hy1, hsd, hex, hbl⟩ := qt_defaultHW_call huaParamQProg (by decide) (by decide)
    hd hns hK_gt hw hr10 hr14 ⟨hsd0, hex0, hbl0⟩
  have hpx : bitLen (packedQO d K w) ≤ 2 * K ^ 4 := by
    refine (bitLen_packedQO_le hd hK3 hw).trans ?_
    calc 2 * w * K ^ 3 ≤ 2 * K * K ^ 3 := by gcongr
      _ = 2 * K ^ 4 := by ring
  have hpy : bitLen (packedQTY d K w) ≤ 2 * K ^ 4 := by
    refine (bitLen_packedQTY_le hd hK3 hw).trans ?_
    calc 2 * w * K ^ 3 ≤ 2 * K * K ^ 3 := by gcongr
      _ = 2 * K ^ 4 := by ring
  have hpx2 : bitLen (packedQO d K w) ≤ 2 ^ (4 * bitLen K + 1) :=
    bitLen_hua_packed_le (by decide : 2 ≤ 2 ^ 1) hpx
  have hpy2 : bitLen (packedQTY d K w) ≤ 2 ^ (4 * bitLen K + 1) :=
    bitLen_hua_packed_le (by decide : 2 ≤ 2 ^ 1) hpy
  have hmax2 : bitLen (max (packedQO d K w) (packedQTY d K w)) ≤ 2 ^ (4 * bitLen K + 1) := by
    rw [bitLen_max, max_le_iff]; exact ⟨hpx2, hpy2⟩
  have hpxR : (bitLen (packedQO d K w) : ℝ) ≤
      (2 : ℝ) ^ (8 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 1) :=
    (bitLen_hua_packed_real_le hd hpx2).trans_eq (congrArg ((2 : ℝ) ^ ·) (by norm_num))
  have hpyR : (bitLen (packedQTY d K w) : ℝ) ≤
      (2 : ℝ) ^ (8 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 1) :=
    (bitLen_hua_packed_real_le hd hpy2).trans_eq (congrArg ((2 : ℝ) ^ ·) (by norm_num))
  have hmaxR : (bitLen (max (packedQO d K w) (packedQTY d K w)) : ℝ) ≤
      (2 : ℝ) ^ (8 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) + 1) := by
    rw [bitLen_max, Nat.cast_max]; exact max_le hpxR hpyR
  exact ⟨hx1, hy1, hsd, hex, hpx, hpy, hpx2, hpy2, hpxR, hpyR, hbl,
    hbl.trans (two_pow_eight_mul_le_tower hmax2), bitLen_defaultHW_hua_real_tower hbl hmaxR⟩

/-- Bundled `evalPair` form of `huaQTProg_thm` at output registers `(170, 173)`. -/
theorem huaQTProg_evalPair {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    huaQTProg.evalPair ⟨170, by decide⟩ ⟨173, by decide⟩ ![d] = (pellX d 1, pellY d 1) := by
  obtain ⟨hx1, hy1, -⟩ := huaQTProg_thm hd hns
  rw [ArithSLP.evalPair_def, hx1, hy1]

end Papers.arxiv_2609_28649.SLP
