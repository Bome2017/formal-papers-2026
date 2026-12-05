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
# Smaller-`e` Expanded Hamming-Weight Straight-Line Programs

This module constructs and verifies the five fundamental-solution straight-line programs using the
smaller Hamming-weight bound parameter `e` (`HW-C`, `HW-O`, `HW-T` from Section 6.3 of the paper)
taking `(d, K, w)` to `(pellX d 1, pellY d 1)`, together with the precomputed-`C` and
precomputed-`h` variants needed for the elementary and Hua parameter compositions:

1. `scSmallEProg` (`ArithSLP 3 96`) and `scSmallEGivenCProg` (`ArithSLP 4 95`).
2. `qcSmallEProg` (`ArithSLP 3 127`).
3. `soSmallEProg` (`ArithSLP 3 101`) and `soSmallEGivenHProg` (`ArithSLP 4 100`).
4. `qoSmallEProg` (`ArithSLP 3 132`).
5. `qtSmallEProg` (`ArithSLP 3 164`).

Because `2 ^ (4 * e + 1) ≤ 4 * M ^ 2`, every step outside `hwParamProg` has binary digit length
strictly dominated by `4 * M ^ 2 + 1`, so each complete program satisfies
`bitLen (prog.maxStepVal ![d, K, w]) ≤ 4 * M ^ 2 + 1 ≤ 2 ^ (2 * λ + 2)`, yielding the
Proposition `\label{prop:expanded-size}` bounds `2 ^ O(K ^ 8)`, `2 ^ O(K ^ 6)`, `2 ^ O(w * K ^ 4)`,
and `2 ^ O(w * K ^ 3)`.

## Main declarations

- **Program SC (smaller `e`)**: `scSmallEProg`, `scSmallEProg_general_spec`, `scSmallEProg_thm`,
  `scSmallEProg_pow_six_thm`, `scSmallEGivenCProg`, `scSmallEGivenCProg_general_spec`.
- **Program QC (smaller `e`)**: `qcSmallEProg`, `qcSmallEProg_thm`.
- **Program SO (smaller `e`)**: `soSmallEProg`, `soSmallEProg_general_spec`, `soSmallEProg_thm`,
  `soSmallEGivenHProg`, `soSmallEGivenHProg_general_spec`.
- **Program QO (smaller `e`)**: `qoSmallEProg`, `qoSmallEProg_thm`.
- **Program QT (smaller `e`)**: `qtSmallEProg`, `qtSmallEProg_thm`.
- **Shared exponent arithmetic**: `four_mul_sq_add_one_le_two_pow`, `sixteen_mul_le_of_pow_le`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:expanded-size}` (`HW-C`, `HW-O`, `HW-T`, lines
  1446–1529): `scSmallEProg`, `qcSmallEProg`, `soSmallEProg`, `qoSmallEProg`, `qtSmallEProg`, and
  the `4 * M ^ 2 + 1` and `2 ^ (2 * λ + 2)` intermediate `bitLen` bounds.
- Lines 1462, 1465, and Table `\label{tab:parameters}`: `scSmallEGivenCProg` and
  `soSmallEGivenHProg` for parameter-reusing `E-SC`/`H-SC` (`98`/`107`) and `E-SO`/`H-SO`
  (`103`/`112`) compositions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Arithmetic domination and parameterized HW step helpers -/

/-- Whenever `bitLen M ≤ B`, the binomial-extraction intermediate bound `4 * M ^ 2 + 1` is at most
`2 ^ (2 * B + 2)`. -/
theorem four_mul_sq_add_one_le_two_pow {M B : ℕ} (hB : bitLen M ≤ B) :
    4 * M ^ 2 + 1 ≤ 2 ^ (2 * B + 2) := by
  have hlt : M < 2 ^ B := bitLen_le_iff.mp hB
  have h1 : M + 1 ≤ 2 ^ B := hlt
  have h2 : (M + 1) ^ 2 ≤ 2 ^ (2 * B) := by
    calc (M + 1) ^ 2 ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (2 * B) := by rw [← pow_mul, mul_comm B 2]
  have h3 : 4 * M ^ 2 + 1 ≤ 4 * (M + 1) ^ 2 := by nlinarith
  have h4 : 4 * 2 ^ (2 * B) = 2 ^ (2 * B + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, add_comm]
  omega

/-- Lower-bound transfer: whenever `(2 ^ (m * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ M` with `2 ≤ m`,
`3 ≤ K`, and `1 ≤ w`, we already have `16 * w * K ^ 4 ≤ M`. -/
theorem sixteen_mul_le_of_pow_le {m K w M : ℕ} (hm : 2 ≤ m) (hK : 3 ≤ K)
    (hw : 1 ≤ w) (hM : (2 ^ (m * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ M) :
    16 * w * K ^ 4 ≤ M := by
  have hK1 : 2 ≤ K - 1 := by omega
  have hK2 : 9 ≤ K ^ 2 := by nlinarith
  have hmulK : 5 * K + 2 ≤ (K - 1) * K ^ 2 - 1 := by
    have h6 : 6 * K ≤ (K - 1) * K ^ 2 := by nlinarith
    omega
  have h2wK : 4 + w + 4 * K ≤ 2 * w * ((K - 1) * K ^ 2 - 1) := by nlinarith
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
  have hpow_le : 2 ^ (2 * w * ((K - 1) * K ^ 2 - 1)) ≤ M := by
    calc 2 ^ (2 * w * ((K - 1) * K ^ 2 - 1))
        = (2 ^ (2 * w)) ^ ((K - 1) * K ^ 2 - 1) := by rw [pow_mul]
      _ ≤ (2 ^ (m * w)) ^ ((K - 1) * K ^ 2 - 1) :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w hm)) _
      _ ≤ M := hM
  exact hmul.le.trans ((Nat.pow_le_pow_right (by decide) h2wK).trans hpow_le)

private lemma m_le_four_sq_add_one (M : ℕ) : M ≤ 4 * M ^ 2 + 1 := by
  nlinarith

private lemma four_mul_sq_add_one_le_two_pow_two_mul {M w K3 : ℕ} (hA : bitLen M ≤ 2 * w * K3) :
    4 * M ^ 2 + 1 ≤ 2 ^ (4 * w * K3 + 2) :=
  (four_mul_sq_add_one_le_two_pow hA).trans_eq (congrArg (2 ^ ·) (by ring))

private lemma two_K_cube_le_sixteen_mul_pow_four {w K : ℕ} (hw : 1 ≤ w) (hK : 1 ≤ K) :
    2 * K ^ 3 ≤ 16 * w * K ^ 4 := by
  have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK (by decide)
  calc 2 * K ^ 3 = 2 * 1 * K ^ 3 := by ring
    _ ≤ 16 * w * K ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul (by decide) hw) h34

private lemma bitLen_add_two_K_cube_le_sixteen {w K : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w) :
    bitLen w + 2 * K ^ 3 ≤ 16 * w * K ^ 4 := by
  have hbw : bitLen w ≤ w := bitLen_le_iff.mpr Nat.lt_two_pow_self
  have hwK4 : w ≤ w * K ^ 4 := Nat.le_mul_of_pos_right w (by positivity)
  have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hK34 : 2 * K ^ 3 ≤ 15 * w * K ^ 4 := by
    calc 2 * K ^ 3 = 2 * 1 * K ^ 3 := by ring
      _ ≤ 15 * w * K ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul (by decide) hw) h34
  calc bitLen w + 2 * K ^ 3 ≤ w + 2 * K ^ 3 := Nat.add_le_add_right hbw _
    _ ≤ w * K ^ 4 + 15 * w * K ^ 4 := Nat.add_le_add hwK4 hK34
    _ = 16 * w * K ^ 4 := by ring

private lemma max_post_single_le_sixteen {d K m w : ℕ} (hm : m ≤ 3) (hK : 3 ≤ K) (hw : 1 ≤ w)
    (hdK : d < K ^ 2) :
    max (2 * K ^ 3) ((2 * m + 1) * w * d * K ^ 2) ≤ 16 * w * K ^ 4 := by
  have h34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2K3 : 2 * K ^ 3 ≤ 16 * w * K ^ 4 := by
    calc 2 * K ^ 3 = 2 * 1 * K ^ 3 := by ring
      _ ≤ 16 * w * K ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul (by decide) hw) h34
  have hcoord : (2 * m + 1) * w * d * K ^ 2 ≤ 16 * w * K ^ 4 := by
    calc (2 * m + 1) * w * d * K ^ 2
        ≤ (2 * m + 1) * w * K ^ 2 * K ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdK.le)
      _ = (2 * m + 1) * w * K ^ 4 := by ring
      _ ≤ 16 * w * K ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact max_le h2K3 hcoord

private lemma pow_le_packedSC_two_exp {d K w : ℕ} (hK : 3 ≤ K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    (2 ^ (3 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedSC d K w := by
  refine le_trans (Nat.pow_le_pow_right (by positivity) ?_)
    (pow_le_packedSC (d := d) (by omega) hw hres)
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) 1

private lemma pow_le_packedQC_two_exp {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K)
    (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    (2 ^ (2 * w)) ^ ((K - 1) * K ^ 2 - 1) ≤ packedQC d K w := by
  refine le_trans (Nat.pow_le_pow_right (by positivity) ?_) (pow_le_packedQC hd hK hw)
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) 1

private lemma paramHW_call_step {k m₀ M e B_out : ℕ} (p : ArithSLP k m₀) (inp : Fin k → ℕ)
    {rM re : ℕ} (hrM : rM < k + m₀) (hre : re < k + m₀)
    (hM : p.run inp ⟨rM, hrM⟩ = M) (he : p.run inp ⟨re, hre⟩ = e)
    (hadm : 1 ≤ M ∧ M.popcount < e ∧ e ≤ 2 * M ∧ 2 ^ (4 * e + 1) ≤ 4 * M ^ 2)
    (hs : p.SafeDiv inp ∧ p.ExactSub inp ∧ bitLen (p.maxStepVal inp) ≤ B_out)
    (hM_out : 4 * M ^ 2 + 1 ≤ B_out) :
    let prog := p.call hwParamProg ![.reg ⟨rM, hrM⟩, .reg ⟨re, hre⟩]
    prog.run inp ⟨k + m₀ + 28, by omega⟩ = M.popcount ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ B_out := by
  have hw := wire2_eq hM he
  have hc := call_chain p hwParamProg _ inp ![M, e] hw hs
    ⟨hwParamProg_safeDiv hadm.1 hadm.2.1 hadm.2.2.1,
      hwParamProg_exactSub hadm.1 hadm.2.1 hadm.2.2.1,
      (hwParamProg_bitLen_maxStepVal_le_of_le
        hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2).trans hM_out⟩
  exact ⟨run_call_new_val hw (j := 28) (by decide) rfl
      (hwParamProg_run hadm.1 hadm.2.1 hadm.2.2.1),
    hc.1, hc.2.1, hc.2.2⟩

/-! ### Program SC with smaller `e` (`96` ops, and `95` ops given `C`) -/

/-- Smaller-`e` Program SC (`96` operations) on `(d, K, w)`: computes `packedSC`, `HW-C` parameters,
`(packedSC).popcount` via `hwParamProg`, and `(X_1, Y_1)` in registers `95` and `98`. -/
def scSmallEProg : ArithSLP 3 96 :=
  (((scPreProg.call hwCParamProg ![.reg 1, .reg 2, .reg 3])
    |>.call hwParamProg ![.reg 44, .reg 52])
    |>.call scSmallEPostProg ![.reg 0, .reg 2, .reg 81, .reg 45, .reg 49, .reg 48])

/-- General theorem for `scSmallEProg`: under any valid signed width `w`, outputs
`(pellX d 1, pellY d 1)` in registers `(95, 98)`, satisfies `SafeDiv` and `ExactSub`, and has
intermediate binary digit length at most `4 * packedSC d K w ^ 2 + 1`. -/
theorem scSmallEProg_general_spec {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    scSmallEProg.run inp ⟨95, by decide⟩ = pellX d 1 ∧
      scSmallEProg.run inp ⟨98, by decide⟩ = pellY d 1 ∧
      scSmallEProg.SafeDiv inp ∧ scSmallEProg.ExactSub inp ∧
      bitLen (packedSC d K w) ≤ 3 * w * (2 * K + 1) * K ^ 3 ∧
      bitLen (scSmallEProg.maxStepVal inp) ≤ 4 * packedSC d K w ^ 2 + 1 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  set inp : Fin 3 → ℕ := ![d, K, w]
  set M := packedSC d K w
  set B := 4 * M ^ 2 + 1
  have h16_M := sixteen_mul_le_of_pow_le (by decide) hK3 hw (pow_le_packedSC_two_exp hK3 hw hres)
  have hM_B : M ≤ B := m_le_four_sq_add_one M
  obtain ⟨ht0, hM0, hsd0, hex0, hpre_bl⟩ := scPreProg_spec hd hK3 hres
  have hpre_B : bitLen (scPreProg.maxStepVal inp) ≤ B :=
    hpre_bl.trans ((by nlinarith : 12 * w * K ^ 4 ≤ 16 * w * K ^ 4).trans (h16_M.trans hM_B))
  set p1 := scPreProg.call hwCParamProg ![.reg 1, .reg 2, .reg 3]
  have hw1 := wire3_eq (run_input_val scPreProg inp (i := 1) (by decide) rfl)
    (run_input_val scPreProg inp (i := 2) (by decide) rfl) ht0
  obtain ⟨hC1, hσ1, hCp1, he1, hsd1s, hex1s, hbl1s⟩ := hwCParamProg_spec hK3 hw
  have hbl1_B : bitLen (hwCParamProg.maxStepVal ![K, w, K - 1]) ≤ B :=
    hbl1s.trans ((bitLen_add_two_K_cube_le_sixteen hK3 hw).trans (h16_M.trans hM_B))
  have hs1 := call_chain scPreProg hwCParamProg _ inp ![K, w, K - 1] hw1
    ⟨hsd0, hex0, hpre_B⟩ ⟨hsd1s, hex1s, hbl1_B⟩
  have hM1 : p1.run inp ⟨44, by decide⟩ = M := run_call_old_val (by decide) hM0
  have hC1' : p1.run inp ⟨45, by decide⟩ = 2 * K :=
    run_call_new_val hw1 (j := 0) (by decide) rfl hC1
  have hσ1' : p1.run inp ⟨48, by decide⟩ = boxWeightSum K :=
    run_call_new_val hw1 (j := 3) (by decide) rfl hσ1
  have hCp1' : p1.run inp ⟨49, by decide⟩ = 2 * K + 1 :=
    run_call_new_val hw1 (j := 4) (by decide) rfl hCp1
  have he1' : p1.run inp ⟨52, by decide⟩ = w * (2 * K + 1) * (boxWeightSum K + 2 * K) :=
    run_call_new_val hw1 (j := 7) (by decide) rfl he1
  set p2 := p1.call hwParamProg ![.reg 44, .reg 52]
  obtain ⟨hH2, hsd2, hex2, hbl2⟩ := paramHW_call_step p1 inp (rM := 44) (re := 52)
    (by decide) (by decide) hM1 he1' (packedSC_smallE_admissible hd hns hK hw hres heta)
    hs1 le_rfl
  have hw3 := wire6_eq (run_input_val p2 inp (i := 0) (by decide) rfl)
    (run_input_val p2 inp (i := 2) (by decide) rfl) hH2
    (run_call_old_val (by decide) hC1') (run_call_old_val (by decide) hCp1')
    (run_call_old_val (by decide) hσ1')
  obtain ⟨hx3, hy3, hsd3s, hex3s, hbl3s⟩ :=
    scSmallEPostProg_spec hd hns hK hw (popcount_packedSC_div hd hns hK hw hres heta)
  have hbl3_B :
      bitLen (scSmallEPostProg.maxStepVal
        ![d, w, M.popcount, 2 * K, 2 * K + 1, boxWeightSum K]) ≤ B :=
    hbl3s.trans ((two_K_cube_le_sixteen_mul_pow_four hw (by omega)).trans (h16_M.trans hM_B))
  have hc := call_chain p2 scSmallEPostProg _ inp _ hw3 ⟨hsd2, hex2, hbl2⟩
    ⟨hsd3s, hex3s, hbl3_B⟩
  exact ⟨run_call_new_val hw3 (j := 13) (by decide) rfl hx3,
    run_call_new_val hw3 (j := 16) (by decide) rfl hy3,
    hc.1, hc.2.1, bitLen_packedSC_le (by omega) hw hres, hc.2.2⟩

/-- Proposition `\label{prop:expanded-size}` for smaller-`e` Program SC with `64 ≤ K` and
`w = (2 * K) ^ 4`: outputs `(pellX d 1, pellY d 1)` in registers `(95, 98)` with intermediate
binary digit length at most `4 * M ^ 2 + 1 ≤ 2 ^ (288 * K ^ 8 + 2)`. -/
theorem scSmallEProg_thm {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    let w := (2 * K) ^ 4
    let inp : Fin 3 → ℕ := ![d, K, w]
    scSmallEProg.run inp ⟨95, by decide⟩ = pellX d 1 ∧
      scSmallEProg.run inp ⟨98, by decide⟩ = pellY d 1 ∧
      scSmallEProg.SafeDiv inp ∧ scSmallEProg.ExactSub inp ∧
      bitLen (packedSC d K w) ≤ 144 * K ^ 8 ∧
      bitLen (scSmallEProg.maxStepVal inp) ≤ 4 * packedSC d K w ^ 2 + 1 ∧
      bitLen (scSmallEProg.maxStepVal inp) ≤ 2 ^ (288 * K ^ 8 + 2) := by
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hw1 : 1 ≤ (2 * K) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have hK4 := K_pow_four_lt_two_pow (K := K) (w := (2 * K) ^ 4) (by nlinarith [sq_nonneg K])
  obtain ⟨hx, hy, hsd, hex, hpack, hbl⟩ :=
    scSmallEProg_general_spec hd hns hK hw1
      (fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4))
      (eta_combined_lt_two_mul_pow_four hK64 hd hdK)
  have h144 : 3 * (2 * K) ^ 4 * (2 * K + 1) * K ^ 3 ≤ 144 * K ^ 8 := by
    have hK1 : 1 ≤ K := by omega
    calc 3 * (2 * K) ^ 4 * (2 * K + 1) * K ^ 3
        = 48 * K ^ 7 * (2 * K + 1) := by ring
      _ ≤ 48 * K ^ 7 * (3 * K) := Nat.mul_le_mul_left _ (by omega)
      _ = 144 * K ^ 8 := by ring
  have hpack' := hpack.trans h144
  exact ⟨hx, hy, hsd, hex, hpack', hbl,
    hbl.trans ((four_mul_sq_add_one_le_two_pow hpack').trans_eq
      (congrArg (2 ^ ·) (by ring)))⟩

/-- Small-box variant (`w = K ^ 6`, all `K > pellX d 1`) of `scSmallEProg`. -/
theorem scSmallEProg_pow_six_thm {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) :
    let w := K ^ 6
    let inp : Fin 3 → ℕ := ![d, K, w]
    scSmallEProg.run inp ⟨95, by decide⟩ = pellX d 1 ∧
      scSmallEProg.run inp ⟨98, by decide⟩ = pellY d 1 ∧
      scSmallEProg.SafeDiv inp ∧ scSmallEProg.ExactSub inp ∧
      bitLen (packedSC d K w) ≤ 9 * K ^ 10 ∧
      bitLen (scSmallEProg.maxStepVal inp) ≤ 4 * packedSC d K w ^ 2 + 1 ∧
      bitLen (scSmallEProg.maxStepVal inp) ≤ 2 ^ (18 * K ^ 10 + 2) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hw1 : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K (by omega)
  have h4K : 4 * K ≤ K ^ 6 := by
    have h45 : 4 ≤ K ^ 5 := le_trans (by decide : 4 ≤ 3 ^ 5) (Nat.pow_le_pow_left hK3 5)
    calc 4 * K ≤ K ^ 5 * K := Nat.mul_le_mul_right K h45
      _ = K ^ 6 := by ring
  have hK4 := K_pow_four_lt_two_pow h4K
  obtain ⟨hx, hy, hsd, hex, hpack, hbl⟩ :=
    scSmallEProg_general_spec hd hns hK hw1
      (fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4))
      (eta_combined_lt_pow_six hK3 hd hdK)
  have h9 : 3 * K ^ 6 * (2 * K + 1) * K ^ 3 ≤ 9 * K ^ 10 := by
    calc 3 * K ^ 6 * (2 * K + 1) * K ^ 3 = 3 * K ^ 9 * (2 * K + 1) := by ring
      _ ≤ 3 * K ^ 9 * (3 * K) := Nat.mul_le_mul_left _ (by omega)
      _ = 9 * K ^ 10 := by ring
  have hpack' := hpack.trans h9
  exact ⟨hx, hy, hsd, hex, hpack', hbl,
    hbl.trans ((four_mul_sq_add_one_le_two_pow hpack').trans_eq
      (congrArg (2 ^ ·) (by ring)))⟩

/-- Smaller-`e` Program SC tail (`95` operations) with precomputed `C = 2 * K` on `(d, K, w, C)`,
returning `(X_1, Y_1)` in registers `(95, 98)`. -/
def scSmallEGivenCProg : ArithSLP 4 95 :=
  ((((ArithSLP.nil : ArithSLP 4 0).call scPreProg ![.reg 0, .reg 1, .reg 2])
    |>.call hwCParamGivenCProg ![.reg 1, .reg 2, .reg 4, .reg 3])
    |>.call hwParamProg ![.reg 45, .reg 52])
    |>.call scSmallEPostProg ![.reg 0, .reg 2, .reg 81, .reg 3, .reg 49, .reg 48]

/-- General specification for `scSmallEGivenCProg` on `![d, K, w, 2 * K]`. -/
theorem scSmallEGivenCProg_general_spec {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      (p.1 + 2 * K * p.2) * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let inp : Fin 4 → ℕ := ![d, K, w, 2 * K]
    scSmallEGivenCProg.run inp ⟨95, by decide⟩ = pellX d 1 ∧
      scSmallEGivenCProg.run inp ⟨98, by decide⟩ = pellY d 1 ∧
      scSmallEGivenCProg.SafeDiv inp ∧ scSmallEGivenCProg.ExactSub inp ∧
      bitLen (scSmallEGivenCProg.maxStepVal inp) ≤ 4 * packedSC d K w ^ 2 + 1 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  set inp : Fin 4 → ℕ := ![d, K, w, 2 * K]
  set M := packedSC d K w
  set B := 4 * M ^ 2 + 1
  have h16_M := sixteen_mul_le_of_pow_le (by decide) hK3 hw (pow_le_packedSC_two_exp hK3 hw hres)
  have hM_B : M ≤ B := m_le_four_sq_add_one M
  set p0 := (ArithSLP.nil : ArithSLP 4 0).call scPreProg ![.reg 0, .reg 1, .reg 2]
  have hw0 := wire3_eq (regs := (ArithSLP.nil : ArithSLP 4 0).run inp)
    (a := 0) (b := 1) (c := 2) (va := d) (vb := K) (vc := w) rfl rfl rfl
  obtain ⟨ht0s, hM0s, hsd0s, hex0s, hpre_bl⟩ := scPreProg_spec hd hK3 hres
  have hpre_B : bitLen (scPreProg.maxStepVal ![d, K, w]) ≤ B :=
    hpre_bl.trans ((by nlinarith : 12 * w * K ^ 4 ≤ 16 * w * K ^ 4).trans (h16_M.trans hM_B))
  have hs0 := call_chain (ArithSLP.nil : ArithSLP 4 0) scPreProg _ inp ![d, K, w] hw0
    ⟨trivial, trivial, by simp⟩ ⟨hsd0s, hex0s, hpre_B⟩
  have ht0 := run_call_new_val hw0 (j := 0) (by decide) rfl ht0s
  have hM0 := run_call_new_val hw0 (j := 41) (by decide) rfl hM0s
  set p1 := p0.call hwCParamGivenCProg ![.reg 1, .reg 2, .reg 4, .reg 3]
  have hw1 := wire4_eq (run_input_val p0 inp (i := 1) (by decide) rfl)
    (run_input_val p0 inp (i := 2) (by decide) rfl) ht0
    (run_input_val p0 inp (i := 3) (by decide) rfl)
  obtain ⟨hσ1, hCp1, he1, hsd1s, hex1s, hbl1s⟩ := hwCParamGivenCProg_spec hK3 hw
  have hbl1_B : bitLen (hwCParamGivenCProg.maxStepVal ![K, w, K - 1, 2 * K]) ≤ B :=
    hbl1s.trans ((bitLen_add_two_K_cube_le_sixteen hK3 hw).trans (h16_M.trans hM_B))
  have hs1 := call_chain p0 hwCParamGivenCProg _ inp ![K, w, K - 1, 2 * K] hw1 hs0
    ⟨hsd1s, hex1s, hbl1_B⟩
  have hM1 : p1.run inp ⟨45, by decide⟩ = M := run_call_old_val (by decide) hM0
  have hσ1' : p1.run inp ⟨48, by decide⟩ = boxWeightSum K :=
    run_call_new_val hw1 (j := 2) (by decide) rfl hσ1
  have hCp1' : p1.run inp ⟨49, by decide⟩ = 2 * K + 1 :=
    run_call_new_val hw1 (j := 3) (by decide) rfl hCp1
  have he1' : p1.run inp ⟨52, by decide⟩ = w * (2 * K + 1) * (boxWeightSum K + 2 * K) :=
    run_call_new_val hw1 (j := 6) (by decide) rfl he1
  set p2 := p1.call hwParamProg ![.reg 45, .reg 52]
  obtain ⟨hH2, hsd2, hex2, hbl2⟩ := paramHW_call_step p1 inp (rM := 45) (re := 52)
    (by decide) (by decide) hM1 he1' (packedSC_smallE_admissible hd hns hK hw hres heta)
    hs1 le_rfl
  have hw3 := wire6_eq (run_input_val p2 inp (i := 0) (by decide) rfl)
    (run_input_val p2 inp (i := 2) (by decide) rfl) hH2
    (run_input_val p2 inp (i := 3) (by decide) rfl)
    (run_call_old_val (by decide) hCp1') (run_call_old_val (by decide) hσ1')
  obtain ⟨hx3, hy3, hsd3s, hex3s, hbl3s⟩ :=
    scSmallEPostProg_spec hd hns hK hw (popcount_packedSC_div hd hns hK hw hres heta)
  have hbl3_B :
      bitLen (scSmallEPostProg.maxStepVal
        ![d, w, M.popcount, 2 * K, 2 * K + 1, boxWeightSum K]) ≤ B :=
    hbl3s.trans ((two_K_cube_le_sixteen_mul_pow_four hw (by omega)).trans (h16_M.trans hM_B))
  have hc := call_chain p2 scSmallEPostProg _ inp _ hw3 ⟨hsd2, hex2, hbl2⟩
    ⟨hsd3s, hex3s, hbl3_B⟩
  exact ⟨run_call_new_val hw3 (j := 13) (by decide) rfl hx3,
    run_call_new_val hw3 (j := 16) (by decide) rfl hy3, hc.1, hc.2.1, hc.2.2⟩

/-! ### Program QC with smaller `e` (`127` operations) -/

/-- Smaller-`e` Program QC (`127` operations) on `(d, K, w)`: computes `packedQC`, `HW-C`
parameters, `(packedQC).popcount` via `hwParamProg`, and `(X_1, Y_1)` in registers `126` and
`129`. -/
def qcSmallEProg : ArithSLP 3 127 :=
  (((qcPreProg.call hwCParamProg ![.reg 1, .reg 2, .reg 3])
    |>.call hwParamProg ![.reg 75, .reg 83])
    |>.call scSmallEPostProg ![.reg 0, .reg 2, .reg 112, .reg 76, .reg 80, .reg 79])

/-- Proposition `\label{prop:expanded-size}` for smaller-`e` Program QC: for nonsquare `d ≥ 2`,
`K > pellX d 1`, and `d ^ 2 * K ^ 4 ≤ 2 ^ w`, `qcSmallEProg` outputs `(pellX d 1, pellY d 1)` in
registers `(126, 129)`, satisfies `SafeDiv` and `ExactSub`, and has intermediate binary digit
length at most
`4 * M ^ 2 + 1 ≤ 2 ^ (4 * w * (2 * K + 1) * K ^ 3 + 2) ≤ 2 ^ (12 * w * K ^ 4 + 2)`. -/
theorem qcSmallEProg_thm {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    qcSmallEProg.run inp ⟨126, by decide⟩ = pellX d 1 ∧
      qcSmallEProg.run inp ⟨129, by decide⟩ = pellY d 1 ∧
      qcSmallEProg.SafeDiv inp ∧ qcSmallEProg.ExactSub inp ∧
      bitLen (packedQC d K w) ≤ 2 * w * (2 * K + 1) * K ^ 3 ∧
      bitLen (qcSmallEProg.maxStepVal inp) ≤ 4 * packedQC d K w ^ 2 + 1 ∧
      bitLen (qcSmallEProg.maxStepVal inp) ≤ 2 ^ (4 * w * (2 * K + 1) * K ^ 3 + 2) ∧
      bitLen (qcSmallEProg.maxStepVal inp) ≤ 2 ^ (12 * w * K ^ 4 + 2) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  set inp : Fin 3 → ℕ := ![d, K, w]
  set M := packedQC d K w
  set B := 4 * M ^ 2 + 1
  have h16_M := sixteen_mul_le_of_pow_le le_rfl hK3 hw1 (pow_le_packedQC_two_exp hd hK3 hw)
  have hM_B : M ≤ B := m_le_four_sq_add_one M
  obtain ⟨ht0, hM0, hsd0, hex0, hpre_bl⟩ := qcPreProg_spec hd hK3 hw
  have hpre_B : bitLen (qcPreProg.maxStepVal inp) ≤ B :=
    hpre_bl.trans ((by nlinarith : 12 * w * K ^ 4 ≤ 16 * w * K ^ 4).trans (h16_M.trans hM_B))
  set p1 := qcPreProg.call hwCParamProg ![.reg 1, .reg 2, .reg 3]
  have hw1_wire := wire3_eq (run_input_val qcPreProg inp (i := 1) (by decide) rfl)
    (run_input_val qcPreProg inp (i := 2) (by decide) rfl) ht0
  obtain ⟨hC1, hσ1, hCp1, he1, hsd1s, hex1s, hbl1s⟩ := hwCParamProg_spec hK3 hw1
  have hbl1_B : bitLen (hwCParamProg.maxStepVal ![K, w, K - 1]) ≤ B :=
    hbl1s.trans ((bitLen_add_two_K_cube_le_sixteen hK3 hw1).trans (h16_M.trans hM_B))
  have hs1 := call_chain qcPreProg hwCParamProg _ inp ![K, w, K - 1] hw1_wire
    ⟨hsd0, hex0, hpre_B⟩ ⟨hsd1s, hex1s, hbl1_B⟩
  have hM1 : p1.run inp ⟨75, by decide⟩ = M := run_call_old_val (by decide) hM0
  have hC1' : p1.run inp ⟨76, by decide⟩ = 2 * K :=
    run_call_new_val hw1_wire (j := 0) (by decide) rfl hC1
  have hσ1' : p1.run inp ⟨79, by decide⟩ = boxWeightSum K :=
    run_call_new_val hw1_wire (j := 3) (by decide) rfl hσ1
  have hCp1' : p1.run inp ⟨80, by decide⟩ = 2 * K + 1 :=
    run_call_new_val hw1_wire (j := 4) (by decide) rfl hCp1
  have he1' : p1.run inp ⟨83, by decide⟩ = w * (2 * K + 1) * (boxWeightSum K + 2 * K) :=
    run_call_new_val hw1_wire (j := 7) (by decide) rfl he1
  set p2 := p1.call hwParamProg ![.reg 75, .reg 83]
  obtain ⟨hH2, hsd2, hex2, hbl2⟩ := paramHW_call_step p1 inp (rM := 75) (re := 83)
    (by decide) (by decide) hM1 he1' (packedQC_smallE_admissible hd hns hK hw) hs1 le_rfl
  have hw3 := wire6_eq (run_input_val p2 inp (i := 0) (by decide) rfl)
    (run_input_val p2 inp (i := 2) (by decide) rfl) hH2
    (run_call_old_val (by decide) hC1') (run_call_old_val (by decide) hCp1')
    (run_call_old_val (by decide) hσ1')
  obtain ⟨hx3, hy3, hsd3s, hex3s, hbl3s⟩ :=
    scSmallEPostProg_spec hd hns hK hw1 (popcount_packedQC_div hd hns hK hw)
  have hbl3_B :
      bitLen (scSmallEPostProg.maxStepVal
        ![d, w, M.popcount, 2 * K, 2 * K + 1, boxWeightSum K]) ≤ B :=
    hbl3s.trans ((two_K_cube_le_sixteen_mul_pow_four hw1 (by omega)).trans (h16_M.trans hM_B))
  have hc := call_chain p2 scSmallEPostProg _ inp _ hw3 ⟨hsd2, hex2, hbl2⟩
    ⟨hsd3s, hex3s, hbl3_B⟩
  have hpack := bitLen_packedQC_le hd hK3 hw
  have hpow1 : 4 * packedQC d K w ^ 2 + 1 ≤ 2 ^ (4 * w * (2 * K + 1) * K ^ 3 + 2) :=
    (four_mul_sq_add_one_le_two_pow hpack).trans_eq (congrArg (2 ^ ·) (by ring))
  have hexp12 : 4 * w * (2 * K + 1) * K ^ 3 + 2 ≤ 12 * w * K ^ 4 + 2 := by
    have hK1 : 2 * K + 1 ≤ 3 * K := by omega
    calc 4 * w * (2 * K + 1) * K ^ 3 + 2 ≤ 4 * w * (3 * K) * K ^ 3 + 2 := by gcongr
      _ = 12 * w * K ^ 4 + 2 := by ring
  exact ⟨run_call_new_val hw3 (j := 13) (by decide) rfl hx3,
    run_call_new_val hw3 (j := 16) (by decide) rfl hy3,
    hc.1, hc.2.1, hpack, hc.2.2, hc.2.2.trans hpow1,
    hc.2.2.trans (hpow1.trans (Nat.pow_le_pow_right (by decide) hexp12))⟩

/-! ### Program SO with smaller `e` (`101` ops, and `100` ops given `h = 2 * K`) -/

/-- Smaller-`e` Program SO (`101` operations) on `(d, K, w)`: computes `packedSO`, `HW-O`
parameters, `(packedSO).popcount` via `hwParamProg`, and `(X_1, Y_1)` in registers `100` and
`103`. -/
def soSmallEProg : ArithSLP 3 101 :=
  (((soPreProg.call hwOParamProg ![.reg 1, .reg 2, .reg 3])
    |>.call hwParamProg ![.reg 40, .reg 46])
    |>.call soSmallEPostProg
      ![.reg 0, .reg 1, .reg 2, .reg 75, .reg 7, .reg 8, .reg 41, .reg 44])

/-- General theorem for `soSmallEProg`: under any valid signed width `w` with `2 * d ≤ 3 * w`,
outputs `(pellX d 1, pellY d 1)` in registers `(100, 103)`, satisfies `SafeDiv` and `ExactSub`, and
has intermediate binary digit length at most `4 * packedSO d K w ^ 2 + 1`. -/
theorem soSmallEProg_general_spec {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w) (hmw : 2 * d ≤ 3 * w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    soSmallEProg.run inp ⟨100, by decide⟩ = pellX d 1 ∧
      soSmallEProg.run inp ⟨103, by decide⟩ = pellY d 1 ∧
      soSmallEProg.SafeDiv inp ∧ soSmallEProg.ExactSub inp ∧
      bitLen (packedSO d K w) ≤ 3 * w * K ^ 3 ∧
      bitLen (soSmallEProg.maxStepVal inp) ≤ 4 * packedSO d K w ^ 2 + 1 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  set inp : Fin 3 → ℕ := ![d, K, w]
  set M := packedSO d K w
  set B := 4 * M ^ 2 + 1
  have h16_M := sixteen_mul_le_of_pow_le (by decide) hK3 hw (pow_le_packedSO (by omega) hw hres)
  have hM_B : M ≤ B := m_le_four_sq_add_one M
  obtain ⟨ht0, hq1_0, hq2_0, hM0, hsd0, hex0, hpre_bl⟩ := soPreProg_spec hd hK3 hres
  have hpre_B : bitLen (soPreProg.maxStepVal inp) ≤ B :=
    hpre_bl.trans ((by nlinarith : 9 * w * K ^ 3 ≤ 16 * w * K ^ 4).trans (h16_M.trans hM_B))
  set p1 := soPreProg.call hwOParamProg ![.reg 1, .reg 2, .reg 3]
  have hw1 := wire3_eq (run_input_val soPreProg inp (i := 1) (by decide) rfl)
    (run_input_val soPreProg inp (i := 2) (by decide) rfl) ht0
  obtain ⟨hh1, hσ1, he1, hsd1s, hex1s, hbl1s⟩ := hwOParamProg_spec hK3 hw
  have hbl1_B : bitLen (hwOParamProg.maxStepVal ![K, w, K - 1]) ≤ B :=
    hbl1s.trans ((bitLen_add_two_K_cube_le_sixteen hK3 hw).trans (h16_M.trans hM_B))
  have hs1 := call_chain soPreProg hwOParamProg _ inp ![K, w, K - 1] hw1
    ⟨hsd0, hex0, hpre_B⟩ ⟨hsd1s, hex1s, hbl1_B⟩
  have hq1_1 : p1.run inp ⟨7, by decide⟩ = (2 ^ (3 * w)) ^ K := run_call_old_val (by decide) hq1_0
  have hq2_1 : p1.run inp ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_0
  have hM1 : p1.run inp ⟨40, by decide⟩ = M := run_call_old_val (by decide) hM0
  have hh1' : p1.run inp ⟨41, by decide⟩ = 2 * K :=
    run_call_new_val hw1 (j := 0) (by decide) rfl hh1
  have hσ1' : p1.run inp ⟨44, by decide⟩ = boxWeightSum K :=
    run_call_new_val hw1 (j := 3) (by decide) rfl hσ1
  have he1' : p1.run inp ⟨46, by decide⟩ = w * (boxWeightSum K + 2 * K) :=
    run_call_new_val hw1 (j := 5) (by decide) rfl he1
  set p2 := p1.call hwParamProg ![.reg 40, .reg 46]
  obtain ⟨hH2, hsd2, hex2, hbl2⟩ := paramHW_call_step p1 inp (rM := 40) (re := 46)
    (by decide) (by decide) hM1 he1' (packedSO_smallE_admissible hd hns hK hw hres heta)
    hs1 le_rfl
  have hw3 := wire8_eq (run_input_val p2 inp (i := 0) (by decide) rfl)
    (run_input_val p2 inp (i := 1) (by decide) rfl)
    (run_input_val p2 inp (i := 2) (by decide) rfl) hH2
    (run_call_old_val (by decide) hq1_1) (run_call_old_val (by decide) hq2_1)
    (run_call_old_val (by decide) hh1') (run_call_old_val (by decide) hσ1')
  obtain ⟨hx3, hy3, hsd3s, hex3s, hbl3s⟩ :=
    soSmallEPostProg_spec hd hns hK (m := 3) (by decide) hw hmw
      (popcount_packedSO_div hd hns hK hw hres heta)
  have hbl3_B :
      bitLen (soSmallEPostProg.maxStepVal ![d, K, w, M.popcount,
        (2 ^ (3 * w)) ^ K, (2 ^ (3 * w)) ^ (K ^ 2), 2 * K, boxWeightSum K]) ≤ B :=
    hbl3s.trans ((max_post_single_le_sixteen le_rfl hK3 hw hdK).trans (h16_M.trans hM_B))
  have hc := call_chain p2 soSmallEPostProg _ inp _ hw3 ⟨hsd2, hex2, hbl2⟩
    ⟨hsd3s, hex3s, hbl3_B⟩
  exact ⟨run_call_new_val hw3 (j := 24) (by decide) rfl hx3,
    run_call_new_val hw3 (j := 27) (by decide) rfl hy3,
    hc.1, hc.2.1, bitLen_packedSO_le (by omega) hw hres, hc.2.2⟩

/-- Proposition `\label{prop:expanded-size}` for smaller-`e` Program SO with `64 ≤ K` and
`w = (2 * K) ^ 3`: outputs `(pellX d 1, pellY d 1)` in registers `(100, 103)` with intermediate
binary digit length at most `4 * M ^ 2 + 1 ≤ 2 ^ (48 * K ^ 6 + 2)`. -/
theorem soSmallEProg_thm {d K : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hK64 : 64 ≤ K) :
    let w := (2 * K) ^ 3
    let inp : Fin 3 → ℕ := ![d, K, w]
    soSmallEProg.run inp ⟨100, by decide⟩ = pellX d 1 ∧
      soSmallEProg.run inp ⟨103, by decide⟩ = pellY d 1 ∧
      soSmallEProg.SafeDiv inp ∧ soSmallEProg.ExactSub inp ∧
      bitLen (packedSO d K w) ≤ 24 * K ^ 6 ∧
      bitLen (soSmallEProg.maxStepVal inp) ≤ 4 * packedSO d K w ^ 2 + 1 ∧
      bitLen (soSmallEProg.maxStepVal inp) ≤ 2 ^ (48 * K ^ 6 + 2) := by
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 : 1 ≤ (2 * K) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  have h2K3 : 2 * d ≤ 3 * (2 * K) ^ 3 := by
    have h1 : 2 * K ^ 2 ≤ K ^ 3 := by
      calc 2 * K ^ 2 ≤ K * K ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = K ^ 3 := by ring
    nlinarith
  have hK4 := K_pow_four_lt_two_pow (K := K) (w := (2 * K) ^ 3) (by nlinarith)
  obtain ⟨hx, hy, hsd, hex, hpack, hbl⟩ :=
    soSmallEProg_general_spec hd hns hK hw1 h2K3
      (fun x hx y hy ↦ (abs_pellResidual_lt hd hdK hx hy).trans (by exact_mod_cast hK4))
      (eta_fst_lt_two_mul_pow_three hK64 hd hdK)
  have hpack' : bitLen (packedSO d K ((2 * K) ^ 3)) ≤ 24 * K ^ 6 :=
    hpack.trans_eq (by ring)
  exact ⟨hx, hy, hsd, hex, hpack', hbl,
    hbl.trans ((four_mul_sq_add_one_le_two_pow hpack').trans_eq (congrArg (2 ^ ·) (by ring)))⟩

/-- Smaller-`e` Program SO tail (`100` operations) with precomputed `h = 2 * K` on `(d, K, w, h)`,
returning `(X_1, Y_1)` in registers `(100, 103)`. -/
def soSmallEGivenHProg : ArithSLP 4 100 :=
  ((((ArithSLP.nil : ArithSLP 4 0).call soPreProg ![.reg 0, .reg 1, .reg 2])
    |>.call hwOParamGivenHProg ![.reg 1, .reg 2, .reg 4, .reg 3])
    |>.call hwParamProg ![.reg 41, .reg 46])
    |>.call soSmallEPostProg
      ![.reg 0, .reg 1, .reg 2, .reg 75, .reg 8, .reg 9, .reg 3, .reg 44]

/-- General specification for `soSmallEGivenHProg` on `![d, K, w, 2 * K]`. -/
theorem soSmallEGivenHProg_general_spec {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : 1 ≤ w) (hmw : 2 * d ≤ 3 * w)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w)
    (heta : (∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p ↦ pellResidual d p.1 p.2 < 0),
      p.1 * (-pellResidual d p.1 p.2).toNat.factorization 2) < w) :
    let inp : Fin 4 → ℕ := ![d, K, w, 2 * K]
    soSmallEGivenHProg.run inp ⟨100, by decide⟩ = pellX d 1 ∧
      soSmallEGivenHProg.run inp ⟨103, by decide⟩ = pellY d 1 ∧
      soSmallEGivenHProg.SafeDiv inp ∧ soSmallEGivenHProg.ExactSub inp ∧
      bitLen (soSmallEGivenHProg.maxStepVal inp) ≤ 4 * packedSO d K w ^ 2 + 1 := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  set inp : Fin 4 → ℕ := ![d, K, w, 2 * K]
  set M := packedSO d K w
  set B := 4 * M ^ 2 + 1
  have h16_M := sixteen_mul_le_of_pow_le (by decide) hK3 hw (pow_le_packedSO (by omega) hw hres)
  have hM_B : M ≤ B := m_le_four_sq_add_one M
  set p0 := (ArithSLP.nil : ArithSLP 4 0).call soPreProg ![.reg 0, .reg 1, .reg 2]
  have hw0 := wire3_eq (regs := (ArithSLP.nil : ArithSLP 4 0).run inp)
    (a := 0) (b := 1) (c := 2) (va := d) (vb := K) (vc := w) rfl rfl rfl
  obtain ⟨ht0s, hq1_0s, hq2_0s, hM0s, hsd0s, hex0s, hpre_bl⟩ := soPreProg_spec hd hK3 hres
  have hpre_B : bitLen (soPreProg.maxStepVal ![d, K, w]) ≤ B :=
    hpre_bl.trans ((by nlinarith : 9 * w * K ^ 3 ≤ 16 * w * K ^ 4).trans (h16_M.trans hM_B))
  have hs0 := call_chain (ArithSLP.nil : ArithSLP 4 0) soPreProg _ inp ![d, K, w] hw0
    ⟨trivial, trivial, by simp⟩ ⟨hsd0s, hex0s, hpre_B⟩
  have ht0 := run_call_new_val hw0 (j := 0) (by decide) rfl ht0s
  have hq1_0 := run_call_new_val hw0 (j := 4) (by decide) rfl hq1_0s
  have hq2_0 := run_call_new_val hw0 (j := 5) (by decide) rfl hq2_0s
  have hM0 := run_call_new_val hw0 (j := 37) (by decide) rfl hM0s
  set p1 := p0.call hwOParamGivenHProg ![.reg 1, .reg 2, .reg 4, .reg 3]
  have hw1 := wire4_eq (run_input_val p0 inp (i := 1) (by decide) rfl)
    (run_input_val p0 inp (i := 2) (by decide) rfl) ht0
    (run_input_val p0 inp (i := 3) (by decide) rfl)
  obtain ⟨hσ1, he1, hsd1s, hex1s, hbl1s⟩ := hwOParamGivenHProg_spec hK3 hw
  have hbl1_B : bitLen (hwOParamGivenHProg.maxStepVal ![K, w, K - 1, 2 * K]) ≤ B :=
    hbl1s.trans ((bitLen_add_two_K_cube_le_sixteen hK3 hw).trans (h16_M.trans hM_B))
  have hs1 := call_chain p0 hwOParamGivenHProg _ inp ![K, w, K - 1, 2 * K] hw1 hs0
    ⟨hsd1s, hex1s, hbl1_B⟩
  have hq1_1 : p1.run inp ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ K := run_call_old_val (by decide) hq1_0
  have hq2_1 : p1.run inp ⟨9, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_0
  have hM1 : p1.run inp ⟨41, by decide⟩ = M := run_call_old_val (by decide) hM0
  have hσ1' : p1.run inp ⟨44, by decide⟩ = boxWeightSum K :=
    run_call_new_val hw1 (j := 2) (by decide) rfl hσ1
  have he1' : p1.run inp ⟨46, by decide⟩ = w * (boxWeightSum K + 2 * K) :=
    run_call_new_val hw1 (j := 4) (by decide) rfl he1
  set p2 := p1.call hwParamProg ![.reg 41, .reg 46]
  obtain ⟨hH2, hsd2, hex2, hbl2⟩ := paramHW_call_step p1 inp (rM := 41) (re := 46)
    (by decide) (by decide) hM1 he1' (packedSO_smallE_admissible hd hns hK hw hres heta)
    hs1 le_rfl
  have hw3 := wire8_eq (run_input_val p2 inp (i := 0) (by decide) rfl)
    (run_input_val p2 inp (i := 1) (by decide) rfl)
    (run_input_val p2 inp (i := 2) (by decide) rfl) hH2
    (run_call_old_val (by decide) hq1_1) (run_call_old_val (by decide) hq2_1)
    (run_input_val p2 inp (i := 3) (by decide) rfl)
    (run_call_old_val (by decide) hσ1')
  obtain ⟨hx3, hy3, hsd3s, hex3s, hbl3s⟩ :=
    soSmallEPostProg_spec hd hns hK (m := 3) (by decide) hw hmw
      (popcount_packedSO_div hd hns hK hw hres heta)
  have hbl3_B :
      bitLen (soSmallEPostProg.maxStepVal ![d, K, w, M.popcount,
        (2 ^ (3 * w)) ^ K, (2 ^ (3 * w)) ^ (K ^ 2), 2 * K, boxWeightSum K]) ≤ B :=
    hbl3s.trans ((max_post_single_le_sixteen le_rfl hK3 hw hdK).trans (h16_M.trans hM_B))
  have hc := call_chain p2 soSmallEPostProg _ inp _ hw3 ⟨hsd2, hex2, hbl2⟩
    ⟨hsd3s, hex3s, hbl3_B⟩
  exact ⟨run_call_new_val hw3 (j := 24) (by decide) rfl hx3,
    run_call_new_val hw3 (j := 27) (by decide) rfl hy3, hc.1, hc.2.1, hc.2.2⟩

/-! ### Program QO with smaller `e` (`132` operations) -/

/-- Smaller-`e` Program QO (`132` operations) on `(d, K, w)`: computes `packedQO`, `HW-O`
parameters, `(packedQO).popcount` via `hwParamProg`, and `(X_1, Y_1)` in registers `131` and
`134`. -/
def qoSmallEProg : ArithSLP 3 132 :=
  (((qoPreProg.call hwOParamProg ![.reg 1, .reg 2, .reg 3])
    |>.call hwParamProg ![.reg 71, .reg 77])
    |>.call soSmallEPostProg
      ![.reg 0, .reg 1, .reg 2, .reg 106, .reg 7, .reg 8, .reg 72, .reg 75])

/-- Proposition `\label{prop:expanded-size}` for smaller-`e` Program QO: for nonsquare `d ≥ 2`,
`K > pellX d 1`, `d ≤ w`, and `d ^ 2 * K ^ 4 ≤ 2 ^ w`, `qoSmallEProg` outputs
`(pellX d 1, pellY d 1)` in registers `(131, 134)`, satisfies `SafeDiv` and `ExactSub`, and has
intermediate binary digit length at most `4 * M ^ 2 + 1 ≤ 2 ^ (4 * w * K ^ 3 + 2)`. -/
theorem qoSmallEProg_thm {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hwd : d ≤ w) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    qoSmallEProg.run inp ⟨131, by decide⟩ = pellX d 1 ∧
      qoSmallEProg.run inp ⟨134, by decide⟩ = pellY d 1 ∧
      qoSmallEProg.SafeDiv inp ∧ qoSmallEProg.ExactSub inp ∧
      bitLen (packedQO d K w) ≤ 2 * w * K ^ 3 ∧
      bitLen (qoSmallEProg.maxStepVal inp) ≤ 4 * packedQO d K w ^ 2 + 1 ∧
      bitLen (qoSmallEProg.maxStepVal inp) ≤ 2 ^ (4 * w * K ^ 3 + 2) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hdK := d_lt_K_sq_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  set inp : Fin 3 → ℕ := ![d, K, w]
  set M := packedQO d K w
  set B := 4 * M ^ 2 + 1
  have h16_M := sixteen_mul_le_of_pow_le le_rfl hK3 hw1 (pow_le_packedQO hd hK3 hw)
  have hM_B : M ≤ B := m_le_four_sq_add_one M
  obtain ⟨ht0, hq1_0, hq2_0, hM0, hsd0, hex0, hpre_bl⟩ := qoPreProg_spec hd hK3 hw
  have hpre_B : bitLen (qoPreProg.maxStepVal inp) ≤ B :=
    hpre_bl.trans ((by nlinarith : 8 * w * K ^ 3 ≤ 16 * w * K ^ 4).trans (h16_M.trans hM_B))
  set p1 := qoPreProg.call hwOParamProg ![.reg 1, .reg 2, .reg 3]
  have hw1_wire := wire3_eq (run_input_val qoPreProg inp (i := 1) (by decide) rfl)
    (run_input_val qoPreProg inp (i := 2) (by decide) rfl) ht0
  obtain ⟨hh1, hσ1, he1, hsd1s, hex1s, hbl1s⟩ := hwOParamProg_spec hK3 hw1
  have hbl1_B : bitLen (hwOParamProg.maxStepVal ![K, w, K - 1]) ≤ B :=
    hbl1s.trans ((bitLen_add_two_K_cube_le_sixteen hK3 hw1).trans (h16_M.trans hM_B))
  have hs1 := call_chain qoPreProg hwOParamProg _ inp ![K, w, K - 1] hw1_wire
    ⟨hsd0, hex0, hpre_B⟩ ⟨hsd1s, hex1s, hbl1_B⟩
  have hq1_1 : p1.run inp ⟨7, by decide⟩ = (2 ^ (2 * w)) ^ K := run_call_old_val (by decide) hq1_0
  have hq2_1 : p1.run inp ⟨8, by decide⟩ = (2 ^ (2 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_0
  have hM1 : p1.run inp ⟨71, by decide⟩ = M := run_call_old_val (by decide) hM0
  have hh1' : p1.run inp ⟨72, by decide⟩ = 2 * K :=
    run_call_new_val hw1_wire (j := 0) (by decide) rfl hh1
  have hσ1' : p1.run inp ⟨75, by decide⟩ = boxWeightSum K :=
    run_call_new_val hw1_wire (j := 3) (by decide) rfl hσ1
  have he1' : p1.run inp ⟨77, by decide⟩ = w * (boxWeightSum K + 2 * K) :=
    run_call_new_val hw1_wire (j := 5) (by decide) rfl he1
  set p2 := p1.call hwParamProg ![.reg 71, .reg 77]
  obtain ⟨hH2, hsd2, hex2, hbl2⟩ := paramHW_call_step p1 inp (rM := 71) (re := 77)
    (by decide) (by decide) hM1 he1' (packedQO_smallE_admissible hd hns hK hw) hs1 le_rfl
  have hw3 := wire8_eq (run_input_val p2 inp (i := 0) (by decide) rfl)
    (run_input_val p2 inp (i := 1) (by decide) rfl)
    (run_input_val p2 inp (i := 2) (by decide) rfl) hH2
    (run_call_old_val (by decide) hq1_1) (run_call_old_val (by decide) hq2_1)
    (run_call_old_val (by decide) hh1') (run_call_old_val (by decide) hσ1')
  obtain ⟨hx3, hy3, hsd3s, hex3s, hbl3s⟩ :=
    soSmallEPostProg_spec hd hns hK (m := 2) (by decide) hw1 (by omega)
      (popcount_packedQO_div hd hns hK hw)
  have hbl3_B :
      bitLen (soSmallEPostProg.maxStepVal ![d, K, w, M.popcount,
        (2 ^ (2 * w)) ^ K, (2 ^ (2 * w)) ^ (K ^ 2), 2 * K, boxWeightSum K]) ≤ B :=
    hbl3s.trans ((max_post_single_le_sixteen (by decide) hK3 hw1 hdK).trans (h16_M.trans hM_B))
  have hc := call_chain p2 soSmallEPostProg _ inp _ hw3 ⟨hsd2, hex2, hbl2⟩
    ⟨hsd3s, hex3s, hbl3_B⟩
  have hpack := bitLen_packedQO_le hd hK3 hw
  have hpow : B ≤ 2 ^ (4 * w * K ^ 3 + 2) :=
    four_mul_sq_add_one_le_two_pow_two_mul hpack
  exact ⟨run_call_new_val hw3 (j := 24) (by decide) rfl hx3,
    run_call_new_val hw3 (j := 27) (by decide) rfl hy3,
    hc.1, hc.2.1, hpack, hc.2.2, hc.2.2.trans hpow⟩

/-! ### Program QT with smaller `e` (`164` operations) -/

/-- Smaller-`e` Program QT (`164` operations) on `(d, K, w)`: computes `packedQO` and `packedQTY`,
`HW-T` parameters, both Hamming weights via `hwParamProg`, and `(X_1, Y_1)` in registers `163` and
`166`. -/
def qtSmallEProg : ArithSLP 3 164 :=
  ((((qtPreProg.call hwOParamProg ![.reg 1, .reg 2, .reg 3])
    |>.call hwParamProg ![.reg 85, .reg 92])
    |>.call hwParamProg ![.reg 86, .reg 92])
    |>.call qtSmallEPostProg ![.reg 0, .reg 2, .reg 121, .reg 150, .reg 90])

/-- Proposition `\label{prop:expanded-size}` for smaller-`e` Program QT: for nonsquare `d ≥ 2`,
`K > pellX d 1`, and `d ^ 2 * K ^ 4 ≤ 2 ^ w`, `qtSmallEProg` outputs `(pellX d 1, pellY d 1)` in
registers `(163, 166)`, satisfies `SafeDiv` and `ExactSub`, and has intermediate binary digit
length at most `4 * max (packedQO d K w) (packedQTY d K w) ^ 2 + 1 ≤ 2 ^ (4 * w * K ^ 3 + 2)`.
-/
theorem qtSmallEProg_thm {d K w : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
    (hK : pellX d 1 < K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    qtSmallEProg.run inp ⟨163, by decide⟩ = pellX d 1 ∧
      qtSmallEProg.run inp ⟨166, by decide⟩ = pellY d 1 ∧
      qtSmallEProg.SafeDiv inp ∧ qtSmallEProg.ExactSub inp ∧
      bitLen (packedQO d K w) ≤ 2 * w * K ^ 3 ∧
      bitLen (packedQTY d K w) ≤ 2 * w * K ^ 3 ∧
      bitLen (qtSmallEProg.maxStepVal inp) ≤
        4 * max (packedQO d K w) (packedQTY d K w) ^ 2 + 1 ∧
      bitLen (qtSmallEProg.maxStepVal inp) ≤ 2 ^ (4 * w * K ^ 3 + 2) := by
  have hK3 := three_le_K_of_pellX hd hns hK
  have hw1 := one_le_w_of_sq_hyp hd hK3 hw
  set inp : Fin 3 → ℕ := ![d, K, w]
  set M_x := packedQO d K w; set M_y := packedQTY d K w
  set M := max M_x M_y
  set B := 4 * M ^ 2 + 1
  have hMx_le : 4 * M_x ^ 2 + 1 ≤ B :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (le_max_left _ _) 2)) 1
  have hMy_le : 4 * M_y ^ 2 + 1 ≤ B :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (le_max_right _ _) 2)) 1
  have h16_Mx := sixteen_mul_le_of_pow_le le_rfl hK3 hw1 (pow_le_packedQO hd hK3 hw)
  have hMx_B : M_x ≤ B := (m_le_four_sq_add_one M_x).trans hMx_le
  obtain ⟨ht0, hMx0, hMy0, hsd0, hex0, hpre_bl⟩ := qtPreProg_spec hd hK3 hw
  have hpre_B : bitLen (qtPreProg.maxStepVal inp) ≤ B :=
    hpre_bl.trans ((by nlinarith : 8 * w * K ^ 3 ≤ 16 * w * K ^ 4).trans (h16_Mx.trans hMx_B))
  set p1 := qtPreProg.call hwOParamProg ![.reg 1, .reg 2, .reg 3]
  have hw1_wire := wire3_eq (run_input_val qtPreProg inp (i := 1) (by decide) rfl)
    (run_input_val qtPreProg inp (i := 2) (by decide) rfl) ht0
  obtain ⟨_, hσ1, he1, hsd1s, hex1s, hbl1s⟩ := hwOParamProg_spec hK3 hw1
  have hbl1_B : bitLen (hwOParamProg.maxStepVal ![K, w, K - 1]) ≤ B :=
    hbl1s.trans ((bitLen_add_two_K_cube_le_sixteen hK3 hw1).trans (h16_Mx.trans hMx_B))
  have hs1 := call_chain qtPreProg hwOParamProg _ inp ![K, w, K - 1] hw1_wire
    ⟨hsd0, hex0, hpre_B⟩ ⟨hsd1s, hex1s, hbl1_B⟩
  have hMx1 : p1.run inp ⟨85, by decide⟩ = M_x := run_call_old_val (by decide) hMx0
  have hMy1 : p1.run inp ⟨86, by decide⟩ = M_y := run_call_old_val (by decide) hMy0
  have hσ1' : p1.run inp ⟨90, by decide⟩ = boxWeightSum K :=
    run_call_new_val hw1_wire (j := 3) (by decide) rfl hσ1
  have he1' : p1.run inp ⟨92, by decide⟩ = w * (boxWeightSum K + 2 * K) :=
    run_call_new_val hw1_wire (j := 5) (by decide) rfl he1
  set p2 := p1.call hwParamProg ![.reg 85, .reg 92]
  obtain ⟨hHx2, hsd2, hex2, hbl2⟩ := paramHW_call_step p1 inp (rM := 85) (re := 92)
    (by decide) (by decide) hMx1 he1' (packedQO_smallE_admissible hd hns hK hw) hs1 hMx_le
  set p3 := p2.call hwParamProg ![.reg 86, .reg 92]
  obtain ⟨hHy3, hsd3, hex3, hbl3⟩ := paramHW_call_step p2 inp (rM := 86) (re := 92)
    (by decide) (by decide) (run_call_old_val (by decide) hMy1)
    (run_call_old_val (by decide) he1') (packedQTY_smallE_admissible hd hns hK hw)
    ⟨hsd2, hex2, hbl2⟩ hMy_le
  have hw4 := wire5_eq (run_input_val p3 inp (i := 0) (by decide) rfl)
    (run_input_val p3 inp (i := 2) (by decide) rfl) (run_call_old_val (by decide) hHx2) hHy3
    (run_call_old_val (by decide) (run_call_old_val (by decide) hσ1'))
  obtain ⟨hx4, hy4, hsd4s, hex4s, hbl4s⟩ :=
    qtSmallEPostProg_spec hd hns hK hw1
      (popcount_packedQO_div hd hns hK hw) (popcount_packedQTY_div hd hns hK hw)
  have hbl4_B :
      bitLen (qtSmallEPostProg.maxStepVal
        ![d, w, M_x.popcount, M_y.popcount, boxWeightSum K]) ≤ B :=
    hbl4s.trans ((two_K_cube_le_sixteen_mul_pow_four hw1 (by omega)).trans (h16_Mx.trans hMx_B))
  have hc := call_chain p3 qtSmallEPostProg _ inp _ hw4 ⟨hsd3, hex3, hbl3⟩
    ⟨hsd4s, hex4s, hbl4_B⟩
  have hpack_x := bitLen_packedQO_le hd hK3 hw
  have hpack_y := bitLen_packedQTY_le hd hK3 hw
  have hpack_M : bitLen M ≤ 2 * w * K ^ 3 := by rw [bitLen_max]; exact max_le hpack_x hpack_y
  have hpow : B ≤ 2 ^ (4 * w * K ^ 3 + 2) :=
    four_mul_sq_add_one_le_two_pow_two_mul hpack_M
  exact ⟨run_call_new_val hw4 (j := 12) (by decide) rfl hx4,
    run_call_new_val hw4 (j := 15) (by decide) rfl hy4,
    hc.1, hc.2.1, hpack_x, hpack_y, hc.2.2, hc.2.2.trans hpow⟩

end Papers.arxiv_2609_28649.SLP
