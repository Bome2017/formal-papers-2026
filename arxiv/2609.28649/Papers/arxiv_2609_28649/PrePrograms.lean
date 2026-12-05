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
public import Papers.arxiv_2609_28649.PackingSubroutines
public import Papers.arxiv_2609_28649.PostPrograms
public import Papers.arxiv_2609_28649.Subroutines

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pre-Hamming-Weight Cell-Packing Prefixes for Pell Straight-Line Programs

This module constructs and verifies the pre-Hamming-weight cell-packing straight-line program
prefixes (`scPreProg`, `soPreProg`, `qcPreProg`, `qoPreHead`, `qoPreProg`, `qtPreProg`) taking
`(d, K, w)` and producing the packed integer(s) `packedSC`, `packedSO`, `packedQC`, `packedQO`, and
`packedQTY` together with auxiliary base powers `q₁, q₂` and `t = K - 1`, `SafeDiv`, `ExactSub`,
and outside-Hamming-weight intermediate `bitLen` bounds.

## Main declarations

- `scPreProg`, `scPreProg_spec`: `42`-operation pre-HW prefix of Program SC (`SC1–SC4`).
- `soPreProg`, `soPreProg_spec`: `38`-operation pre-HW prefix of Program SO (`SO1–SO4`).
- `qcPreProg`, `qcPreProg_spec`: `73`-operation pre-HW prefix of Program QC (`QC1–QC3`).
- `qoPreHead`, `qoPreHead_spec`, `qoPreProg`, `qoPreProg_spec`: `69`-operation pre-HW prefix of
  Program QO (`QO1–QO3`).
- `qtPreProg`, `qtPreProg_spec`: `84`-operation pre-HW prefix of Program QT (`QT1–QT3`).

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:sc}` (`SC1–SC4`, lines 835–863): `scPreProg`, `scPreProg_spec`.
- Section `\label{sec:so}` (`SO1–SO4`, lines 925–953): `soPreProg`, `soPreProg_spec`.
- Section `\label{sec:qc}` (`QC1–QC3`, lines 1014–1033): `qcPreProg`, `qcPreProg_spec`.
- Section `\label{sec:qo}` (`QO1–QO3`, lines 1068–1087): `qoPreHead`, `qoPreProg`, `qoPreProg_spec`.
- Section `\label{sec:qt}` (`QT1–QT3`, lines 1121–1144): `qtPreProg`, `qtPreProg_spec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Pre-HW straight-line programs (`SC1–SC4`, `SO1–SO4`, `QC1–QC3`, `QO1–QO3`, `QT1–QT3`) -/

/-- Pre-HW prefix of Program SC (`42` operations) on `(d, K, w)`: computes `t = K - 1` in register
`3` and `M = packedSC d K w` in register `44`. -/
def scPreProg : ArithSLP 3 42 :=
  (((((ArithSLP.nil : ArithSLP 3 0).call basesC3Prog ![.reg 1, .reg 2])
    |>.call gPairProg ![.reg 10, .reg 1, .reg 3])
    |>.call gPairProg ![.reg 12, .reg 1, .reg 3])
    |>.call signedPackProg ![.reg 0, .reg 4, .reg 5, .reg 18, .reg 23, .reg 29, .reg 34])
    |>.call divSubOneProg ![.reg 42, .reg 8]

/-- Pre-HW prefix of Program SO (`38` operations) on `(d, K, w)`: computes `t` (`3`), `q_1` (`7`),
`q_2` (`8`), and `M = packedSO d K w` (`40`). -/
def soPreProg : ArithSLP 3 38 :=
  (((((ArithSLP.nil : ArithSLP 3 0).call basesO3Prog ![.reg 1, .reg 2])
    |>.call gPairProg ![.reg 9, .reg 1, .reg 3])
    |>.call gPairGivenZProg ![.reg 6, .reg 1, .reg 3, .reg 7])
    |>.call signedPackProg ![.reg 0, .reg 4, .reg 5, .reg 15, .reg 20, .reg 25, .reg 30])
    |>.call divSubOneProg ![.reg 38, .reg 8]

/-- Pre-HW prefix of Program QC (`73` operations) on `(d, K, w)`: computes `t` (`3`) and
`M = packedQC d K w` (`75`). -/
def qcPreProg : ArithSLP 3 73 :=
  ((((((ArithSLP.nil : ArithSLP 3 0).call basesC2Prog ![.reg 1, .reg 2])
    |>.call gTripleProg ![.reg 10, .reg 1, .reg 3])
    |>.call gTripleProg ![.reg 12, .reg 1, .reg 3])
    |>.call sqOneProg ![.reg 0])
    |>.call squaredPackProg ![.reg 0, .reg 59, .reg 4, .reg 5, .reg 18, .reg 23, .reg 35,
      .reg 41, .reg 46, .reg 58])
    |>.call divSubOneProg ![.reg 73, .reg 8]

/-- Shared `67`-operation head of `qoPreProg` and `qtPreProg` on `(d, K, w)`: computes bases,
moments, `d ^ 2` (`55`), and `T_x` (`69`). -/
def qoPreHead : ArithSLP 3 67 :=
  (((((ArithSLP.nil : ArithSLP 3 0).call basesO2Prog ![.reg 1, .reg 2])
    |>.call gTripleProg ![.reg 9, .reg 1, .reg 3])
    |>.call gTripleGivenZProg ![.reg 6, .reg 1, .reg 3, .reg 7])
    |>.call sqOneProg ![.reg 0])
    |>.call squaredPackProg ![.reg 0, .reg 55, .reg 4, .reg 5, .reg 15, .reg 20, .reg 32,
      .reg 37, .reg 42, .reg 54]

/-- Pre-HW prefix of Program QO (`69` operations) on `(d, K, w)`: computes `t` (`3`), `q_1` (`7`),
`q_2` (`8`), and `M = packedQO d K w` (`71`). -/
def qoPreProg : ArithSLP 3 69 :=
  qoPreHead.call divSubOneProg ![.reg 69, .reg 8]

/-- Pre-HW prefix of Program QT (`84` operations) on `(d, K, w)`: computes `t` (`3`),
`M_x = packedQO d K w` (`85`), and `M_y = packedQTY d K w` (`86`). -/
def qtPreProg : ArithSLP 3 84 :=
  (qoPreHead.call squaredPackProg ![.reg 0, .reg 55, .reg 4, .reg 5, .reg 37, .reg 42, .reg 54,
      .reg 15, .reg 20, .reg 32])
    |>.call divSubOnePairProg ![.reg 69, .reg 83, .reg 8]

private lemma signedDigit_bound_of_res {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    4 ≤ w ∧ (K - 1) ^ 2 < 2 ^ w ∧ 2 * K ^ 2 < 2 ^ (3 * w) := by
  have h0K := hres 0 (by omega) (K - 1) (by omega)
  rw [pellResidual_def] at h0K
  have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have hK1Z : (2 : ℤ) ≤ (K - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ K - 1)
  have hsq_nonneg : (0 : ℤ) ≤ ((K - 1 : ℕ) : ℤ) ^ 2 := sq_nonneg _
  have hneg : (0 : ℤ) ≤ 1 + (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2 := by positivity
  have hltZ : 2 * ((K - 1 : ℕ) : ℤ) ^ 2 + 1 < (2 ^ w : ℕ) := by
    have hmul : 2 * ((K - 1 : ℕ) : ℤ) ^ 2 ≤ (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2 := by nlinarith
    have habs : |((0 : ℕ) : ℤ) ^ 2 - 1 - (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2| =
        1 + (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2 := by
      rw [Nat.cast_zero, show (0 : ℤ) ^ 2 = 0 by norm_num, zero_sub,
        show -1 - (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2 =
          -(1 + (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2) by ring,
        abs_neg, abs_of_nonneg hneg]
    have hres_nat : 1 + (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2 < ((2 ^ w : ℕ) : ℤ) := by
      rw [← habs]; exact h0K
    linarith
  have hlt : 2 * (K - 1) ^ 2 + 1 < 2 ^ w := by exact_mod_cast hltZ
  have h4 : 4 ≤ (K - 1) ^ 2 := by nlinarith
  have hw9 : 9 < 2 ^ w := by omega
  have hw4 : 4 ≤ w := by
    by_contra hlt4
    have hpow : 2 ^ w ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hK2 : K ≤ 2 * (K - 1) := by omega
  have hKsq : 2 * K ^ 2 ≤ 8 * (K - 1) ^ 2 := by nlinarith
  have hpow3 : 2 ^ (3 * w) = (2 ^ w) ^ 3 := by rw [← pow_mul, mul_comm 3 w]
  have h16 : 16 ≤ 2 ^ w := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hw4)
  have h2w3 : 4 * 2 ^ w < (2 ^ w) ^ 3 := by
    have hsq : 256 ≤ (2 ^ w) ^ 2 := by nlinarith
    have hcub : 256 * 2 ^ w ≤ (2 ^ w) ^ 3 := by
      rw [show (2 ^ w) ^ 3 = (2 ^ w) ^ 2 * 2 ^ w by ring]
      exact Nat.mul_le_mul_right _ hsq
    omega
  exact ⟨hw4, by omega, by rw [hpow3]; omega⟩

private lemma sc_exp_bounds {K : ℕ} (hK : 3 ≤ K) :
    1 + 2 * K ^ 3 < 4 * K ^ 4 ∧ (K + K ^ 2) * (K + 2) + 1 ≤ 4 * K ^ 4 ∧
      (1 + 2 * K ^ 3) * (K + 2) + 1 ≤ 4 * K ^ 4 ∧
      (2 * K + 1) * K ^ 3 + K ^ 2 ≤ 4 * K ^ 4 ∧ K ^ 2 < 4 * K ^ 4 := by
  have h12 : 3 * K ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right K hK
  have hK2 : K ^ 2 ≤ K ^ 3 := by
    rw [show K ^ 3 = K ^ 2 * K by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hK3 : 3 * K ^ 3 ≤ K ^ 4 := by
    rw [show K ^ 4 = K * K ^ 3 by ring]; exact Nat.mul_le_mul_right (K ^ 3) hK
  have hK24 : K ^ 2 ≤ K ^ 4 := hK2.trans (by omega)
  have h1 : (K + K ^ 2) * (K + 2) + 1 = K ^ 3 + 3 * K ^ 2 + 2 * K + 1 := by ring
  have h2 : (1 + 2 * K ^ 3) * (K + 2) + 1 = 2 * K ^ 4 + 4 * K ^ 3 + K + 3 := by
    rw [show K ^ 4 = K ^ 3 * K by ring]; ring
  have h3 : (2 * K + 1) * K ^ 3 + K ^ 2 = 2 * K ^ 4 + K ^ 3 + K ^ 2 := by
    rw [show K ^ 4 = K ^ 3 * K by ring]; ring
  refine ⟨by omega, ?_, ?_, ?_, by omega⟩
  · rw [h1]; omega
  · rw [h2]; omega
  · rw [h3]; omega

private lemma so_exp_bounds {K : ℕ} (hK : 3 ≤ K) :
    K + K ^ 2 < 3 * K ^ 3 ∧ (K + K ^ 2) * (K + 2) + 1 ≤ 3 * K ^ 3 ∧
      1 * (K + 2) + 1 ≤ 3 * K ^ 3 ∧ K ^ 3 + K ^ 2 ≤ 3 * K ^ 3 ∧ K ^ 2 < 3 * K ^ 3 := by
  have hK2 : 3 * K ^ 2 ≤ K ^ 3 := by
    rw [show K ^ 3 = K * K ^ 2 by ring]; exact Nat.mul_le_mul_right (K ^ 2) hK
  have h12 : 3 * K ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right K hK
  have h1 : (K + K ^ 2) * (K + 2) + 1 = K ^ 3 + 3 * K ^ 2 + 2 * K + 1 := by ring
  refine ⟨by omega, ?_, by simp only [one_mul]; omega, by omega, by omega⟩
  rw [h1]; omega

private lemma qc_exp_bounds {K : ℕ} (hK : 3 ≤ K) :
    1 + 2 * K ^ 3 < 6 * K ^ 4 ∧ (K + K ^ 2) * (K + 4) + 1 ≤ 6 * K ^ 4 ∧
      (1 + 2 * K ^ 3) * (K + 4) + 1 ≤ 6 * K ^ 4 ∧
      (2 * K + 1) * K ^ 3 + K ^ 2 ≤ 6 * K ^ 4 ∧ K ^ 2 < 6 * K ^ 4 := by
  have h12 : 3 * K ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right K hK
  have hK2 : K ^ 2 ≤ K ^ 3 := by
    rw [show K ^ 3 = K ^ 2 * K by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hK3 : 3 * K ^ 3 ≤ K ^ 4 := by
    rw [show K ^ 4 = K * K ^ 3 by ring]; exact Nat.mul_le_mul_right (K ^ 3) hK
  have hK24 : K ^ 2 ≤ K ^ 4 := hK2.trans (by omega)
  have h1 : (K + K ^ 2) * (K + 4) + 1 = K ^ 3 + 5 * K ^ 2 + 4 * K + 1 := by ring
  have h2 : (1 + 2 * K ^ 3) * (K + 4) + 1 = 2 * K ^ 4 + 8 * K ^ 3 + K + 5 := by
    rw [show K ^ 4 = K ^ 3 * K by ring]; ring
  have h3 : (2 * K + 1) * K ^ 3 + K ^ 2 = 2 * K ^ 4 + K ^ 3 + K ^ 2 := by
    rw [show K ^ 4 = K ^ 3 * K by ring]; ring
  refine ⟨by omega, ?_, ?_, ?_, by omega⟩
  · rw [h1]; omega
  · rw [h2]; omega
  · rw [h3]; omega

private lemma qo_exp_bounds {K : ℕ} (hK : 3 ≤ K) :
    K + K ^ 2 < 4 * K ^ 3 ∧ (K + K ^ 2) * (K + 4) + 1 ≤ 4 * K ^ 3 ∧
      1 * (K + 4) + 1 ≤ 4 * K ^ 3 ∧ K ^ 3 + K ^ 2 ≤ 4 * K ^ 3 ∧ K ^ 2 < 4 * K ^ 3 := by
  have hK2 : 3 * K ^ 2 ≤ K ^ 3 := by
    rw [show K ^ 3 = K * K ^ 2 by ring]; exact Nat.mul_le_mul_right (K ^ 2) hK
  have h12 : 3 * K ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right K hK
  have h1 : (K + K ^ 2) * (K + 4) + 1 = K ^ 3 + 5 * K ^ 2 + 4 * K + 1 := by ring
  refine ⟨by omega, ?_, by simp only [one_mul]; omega, by omega, by omega⟩
  rw [h1]; omega

private lemma bitLen_two_pow_mul_sq_le {m w K E : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w)
    (hE : K ^ 2 < E) : bitLen ((2 ^ (m * w)) ^ (K ^ 2)) ≤ m * w * E := by
  refine bitLen_mul_two_pow_lt ?_
  have hq1 : 1 < 2 ^ (m * w) :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (Nat.mul_pos hm hw))
  exact Nat.pow_lt_pow_right hq1 hE

private lemma mul_three_four_eq_twelve (w K : ℕ) : 3 * w * (4 * K ^ 4) = 12 * w * K ^ 4 := by ring
private lemma mul_three_three_eq_nine (w K : ℕ) : 3 * w * (3 * K ^ 3) = 9 * w * K ^ 3 := by ring
private lemma mul_two_six_eq_twelve (w K : ℕ) : 2 * w * (6 * K ^ 4) = 12 * w * K ^ 4 := by ring
private lemma mul_two_four_eq_eight (w K : ℕ) : 2 * w * (4 * K ^ 3) = 8 * w * K ^ 3 := by ring
private lemma mul_two_three_assoc (a b c : ℕ) : a * b * c = a * (b * c) := mul_assoc a b c

private lemma basesC_prefix_spec (m : ℕ) (bases : ArithSLP 2 10) (d K w E : ℕ)
    (hq : 2 ≤ 2 ^ (m * w)) (hE : 1 + 2 * K ^ 3 < E)
    (hrun : let q := 2 ^ (m * w)
      bases.run ![K, w] ⟨2, by omega⟩ = K - 1 ∧ bases.run ![K, w] ⟨3, by omega⟩ = 2 ^ w ∧
        bases.run ![K, w] ⟨4, by omega⟩ = 2 ^ w - 1 ∧ bases.run ![K, w] ⟨5, by omega⟩ = q ∧
        bases.run ![K, w] ⟨6, by omega⟩ = q ^ K ∧
        bases.run ![K, w] ⟨7, by omega⟩ = q ^ (K ^ 2) ∧
        bases.run ![K, w] ⟨8, by omega⟩ = q ^ (K ^ 3) ∧
        bases.run ![K, w] ⟨9, by omega⟩ = q ^ (K + K ^ 2) ∧
        bases.run ![K, w] ⟨10, by omega⟩ = q ^ (2 * K ^ 3) ∧
        bases.run ![K, w] ⟨11, by omega⟩ = q ^ (1 + 2 * K ^ 3))
    (hsafe : bases.SafeDiv ![K, w]) (hexact : bases.ExactSub ![K, w])
    (hmax : bases.maxStepVal ![K, w] = (2 ^ (m * w)) ^ (1 + 2 * K ^ 3)) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    let p0 := (ArithSLP.nil : ArithSLP 3 0).call bases ![.reg 1, .reg 2]
    let q := 2 ^ (m * w)
    p0.run inp ⟨3, by decide⟩ = K - 1 ∧ p0.run inp ⟨4, by decide⟩ = 2 ^ w ∧
      p0.run inp ⟨5, by decide⟩ = 2 ^ w - 1 ∧ p0.run inp ⟨8, by decide⟩ = q ^ (K ^ 2) ∧
      p0.run inp ⟨10, by decide⟩ = q ^ (K + K ^ 2) ∧
      p0.run inp ⟨12, by decide⟩ = q ^ (1 + 2 * K ^ 3) ∧
      p0.SafeDiv inp ∧ p0.ExactSub inp ∧ bitLen (p0.maxStepVal inp) ≤ m * w * E := by
  set inp : Fin 3 → ℕ := ![d, K, w]; set q := 2 ^ (m * w)
  have hw0 := wire2_eq (regs := (ArithSLP.nil : ArithSLP 3 0).run inp)
    (a := 1) (b := 2) rfl rfl
  have hB : 2 ^ (m * w * E) = q ^ E := by dsimp [q]; rw [← pow_mul]
  have hs0 := call_chain (ArithSLP.nil : ArithSLP 3 0) bases _ inp ![K, w] hw0
    ⟨trivial, trivial, by simp⟩ ⟨hsafe, hexact, by
      rw [hmax, bitLen_le_iff, hB]
      exact Nat.pow_lt_pow_right (by omega) hE⟩
  exact ⟨run_call_new_val hw0 (j := 0) (by decide) rfl hrun.1,
    run_call_new_val hw0 (j := 1) (by decide) rfl hrun.2.1,
    run_call_new_val hw0 (j := 2) (by decide) rfl hrun.2.2.1,
    run_call_new_val hw0 (j := 5) (by decide) rfl hrun.2.2.2.2.2.1,
    run_call_new_val hw0 (j := 7) (by decide) rfl hrun.2.2.2.2.2.2.2.1,
    run_call_new_val hw0 (j := 9) (by decide) rfl hrun.2.2.2.2.2.2.2.2.2,
    hs0.1, hs0.2.1, hs0.2.2⟩

private lemma basesO_prefix_spec (m : ℕ) (bases : ArithSLP 2 7) (d K w E : ℕ)
    (hq : 2 ≤ 2 ^ (m * w)) (hE : K + K ^ 2 < E)
    (hrun : let q := 2 ^ (m * w)
      bases.run ![K, w] ⟨2, by omega⟩ = K - 1 ∧ bases.run ![K, w] ⟨3, by omega⟩ = 2 ^ w ∧
        bases.run ![K, w] ⟨4, by omega⟩ = 2 ^ w - 1 ∧ bases.run ![K, w] ⟨5, by omega⟩ = q ∧
        bases.run ![K, w] ⟨6, by omega⟩ = q ^ K ∧
        bases.run ![K, w] ⟨7, by omega⟩ = q ^ (K ^ 2) ∧
        bases.run ![K, w] ⟨8, by omega⟩ = q ^ (K + K ^ 2))
    (hsafe : bases.SafeDiv ![K, w]) (hexact : bases.ExactSub ![K, w])
    (hmax : bases.maxStepVal ![K, w] = (2 ^ (m * w)) ^ (K + K ^ 2)) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    let p0 := (ArithSLP.nil : ArithSLP 3 0).call bases ![.reg 1, .reg 2]
    let q := 2 ^ (m * w)
    p0.run inp ⟨3, by decide⟩ = K - 1 ∧ p0.run inp ⟨4, by decide⟩ = 2 ^ w ∧
      p0.run inp ⟨5, by decide⟩ = 2 ^ w - 1 ∧ p0.run inp ⟨6, by decide⟩ = q ∧
      p0.run inp ⟨7, by decide⟩ = q ^ K ∧ p0.run inp ⟨8, by decide⟩ = q ^ (K ^ 2) ∧
      p0.run inp ⟨9, by decide⟩ = q ^ (K + K ^ 2) ∧
      p0.SafeDiv inp ∧ p0.ExactSub inp ∧ bitLen (p0.maxStepVal inp) ≤ m * w * E := by
  set inp : Fin 3 → ℕ := ![d, K, w]; set q := 2 ^ (m * w)
  have hw0 := wire2_eq (regs := (ArithSLP.nil : ArithSLP 3 0).run inp)
    (a := 1) (b := 2) rfl rfl
  have hB : 2 ^ (m * w * E) = q ^ E := by dsimp [q]; rw [← pow_mul]
  have hs0 := call_chain (ArithSLP.nil : ArithSLP 3 0) bases _ inp ![K, w] hw0
    ⟨trivial, trivial, by simp⟩ ⟨hsafe, hexact, by
      rw [hmax, bitLen_le_iff, hB]
      exact Nat.pow_lt_pow_right (by omega) hE⟩
  exact ⟨run_call_new_val hw0 (j := 0) (by decide) rfl hrun.1,
    run_call_new_val hw0 (j := 1) (by decide) rfl hrun.2.1,
    run_call_new_val hw0 (j := 2) (by decide) rfl hrun.2.2.1,
    run_call_new_val hw0 (j := 3) (by decide) rfl hrun.2.2.2.1,
    run_call_new_val hw0 (j := 4) (by decide) rfl hrun.2.2.2.2.1,
    run_call_new_val hw0 (j := 5) (by decide) rfl hrun.2.2.2.2.2.1,
    run_call_new_val hw0 (j := 6) (by decide) rfl hrun.2.2.2.2.2.2,
    hs0.1, hs0.2.1, hs0.2.2⟩

private lemma bitLen_cellPacking_div_lt {K m w E₁ E₂ : ℕ} {D : ℕ → ℕ → ℕ}
    {Qx Qy q : ℕ} (hq : q = 2 ^ (m * w)) (hq2 : 2 ≤ q ^ (K ^ 2))
    (hpack : bitLen (cellPacking K Qx Qy D / (q ^ (K ^ 2) - 1)) ≤ m * w * E₁)
    (hsum : E₁ + K ^ 2 ≤ E₂) :
    bitLen (cellPacking K Qx Qy D) ≤ m * w * E₂ := by
  have hq1 : 1 ≤ q := hq ▸ Nat.one_le_pow _ 2 (by decide)
  rw [bitLen_le_iff, show 2 ^ (m * w * E₁) = q ^ E₁ by rw [hq, ← pow_mul]] at hpack
  refine bitLen_mul_two_pow_lt (m := m) (w := w) (E := E₂) ?_
  rw [← hq]
  exact lt_of_lt_of_le (div_lt_imp_lt_mul (by omega) hpack)
    (le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      (by rw [← pow_add, add_comm (K ^ 2) E₁]; exact Nat.pow_le_pow_right hq1 hsum))

private lemma gPair_call_spec (m : ℕ) {k m₀ : ℕ} (p : ArithSLP k m₀) (inp : Fin k → ℕ)
    {Q K w e E : ℕ} {rQ rK rt : ℕ} (hrQ : rQ < k + m₀) (hrK : rK < k + m₀) (hrt : rt < k + m₀)
    (hQ : p.run inp ⟨rQ, hrQ⟩ = Q) (hK_val : p.run inp ⟨rK, hrK⟩ = K)
    (ht_val : p.run inp ⟨rt, hrt⟩ = K - 1) (hK2 : 2 ≤ K) (hQ4 : 4 ≤ Q)
    (hQe : Q = (2 ^ (m * w)) ^ e) (h2K2 : 2 * K ^ 2 < 2 ^ (m * w)) (hE : e * (K + 2) + 1 ≤ E)
    (hs : p.SafeDiv inp ∧ p.ExactSub inp ∧ bitLen (p.maxStepVal inp) ≤ m * w * E) :
    let prog := p.call gPairProg ![.reg ⟨rQ, hrQ⟩, .reg ⟨rK, hrK⟩, .reg ⟨rt, hrt⟩]
    prog.run inp ⟨k + m₀ + 5, by omega⟩ = momentSum 0 Q (K - 1) ∧
      prog.run inp ⟨k + m₀ + 10, by omega⟩ = momentSum 2 Q (K - 1) ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ m * w * E := by
  have hw := wire3_eq hQ hK_val ht_val
  have hc := call_chain p gPairProg _ inp ![Q, K, K - 1] hw hs
    ⟨gPairProg_safeDiv hQ4, gPairProg_exactSub hQ4 hK2,
      (bitLen_le_bitLen (gPairProg_maxStepVal_le hQ4 hK2)).trans
        (bitLen_gPair_bound hQe h2K2 hE)⟩
  exact ⟨run_call_new_val hw (j := 5) (by decide) rfl (gPairProg_run_zero hQ4 hK2),
    run_call_new_val hw (j := 10) (by decide) rfl (gPairProg_run_two hQ4 hK2),
    hc.1, hc.2.1, hc.2.2⟩

private lemma gPairGivenZ_call_spec (m : ℕ) {k m₀ : ℕ} (p : ArithSLP k m₀) (inp : Fin k → ℕ)
    {q K w e E : ℕ} {rq rK rt rz : ℕ}
    (hrq : rq < k + m₀) (hrK : rK < k + m₀) (hrt : rt < k + m₀) (hrz : rz < k + m₀)
    (hq : p.run inp ⟨rq, hrq⟩ = q) (hK_val : p.run inp ⟨rK, hrK⟩ = K)
    (ht_val : p.run inp ⟨rt, hrt⟩ = K - 1) (hz : p.run inp ⟨rz, hrz⟩ = q ^ K)
    (hK2 : 2 ≤ K) (hq4 : 4 ≤ q)
    (hqe : q = (2 ^ (m * w)) ^ e) (h2K2 : 2 * K ^ 2 < 2 ^ (m * w)) (hE : e * (K + 2) + 1 ≤ E)
    (hs : p.SafeDiv inp ∧ p.ExactSub inp ∧ bitLen (p.maxStepVal inp) ≤ m * w * E) :
    let prog := p.call gPairGivenZProg ![.reg ⟨rq, hrq⟩, .reg ⟨rK, hrK⟩, .reg ⟨rt, hrt⟩,
      .reg ⟨rz, hrz⟩]
    prog.run inp ⟨k + m₀ + 4, by omega⟩ = momentSum 0 q (K - 1) ∧
      prog.run inp ⟨k + m₀ + 9, by omega⟩ = momentSum 2 q (K - 1) ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ m * w * E := by
  have hw := wire4_eq hq hK_val ht_val hz
  have hc := call_chain p gPairGivenZProg _ inp ![q, K, K - 1, q ^ K] hw hs
    ⟨gPairGivenZProg_safeDiv hq4, gPairGivenZProg_exactSub hq4 hK2,
      (bitLen_le_bitLen (gPairGivenZProg_maxStepVal_le hq4 hK2)).trans
        (bitLen_gPair_bound hqe h2K2 hE)⟩
  exact ⟨run_call_new_val hw (j := 4) (by decide) rfl (gPairGivenZProg_run_zero hq4 hK2),
    run_call_new_val hw (j := 9) (by decide) rfl (gPairGivenZProg_run_two hq4 hK2),
    hc.1, hc.2.1, hc.2.2⟩

private lemma gTriple_call_spec {k m₀ : ℕ} (p : ArithSLP k m₀) (inp : Fin k → ℕ)
    {Q K w e E : ℕ} {rQ rK rt : ℕ} (hrQ : rQ < k + m₀) (hrK : rK < k + m₀) (hrt : rt < k + m₀)
    (hQ : p.run inp ⟨rQ, hrQ⟩ = Q) (hK_val : p.run inp ⟨rK, hrK⟩ = K)
    (ht_val : p.run inp ⟨rt, hrt⟩ = K - 1) (hK3 : 3 ≤ K) (hQ7 : 7 ≤ Q)
    (hQe : Q = (2 ^ (2 * w)) ^ e) (h8K4 : 8 * K ^ 4 < 2 ^ (2 * w)) (hE : e * (K + 4) + 1 ≤ E)
    (hs : p.SafeDiv inp ∧ p.ExactSub inp ∧ bitLen (p.maxStepVal inp) ≤ 2 * w * E) :
    let prog := p.call gTripleProg ![.reg ⟨rQ, hrQ⟩, .reg ⟨rK, hrK⟩, .reg ⟨rt, hrt⟩]
    prog.run inp ⟨k + m₀ + 5, by omega⟩ = momentSum 0 Q (K - 1) ∧
      prog.run inp ⟨k + m₀ + 10, by omega⟩ = momentSum 2 Q (K - 1) ∧
      prog.run inp ⟨k + m₀ + 22, by omega⟩ = momentSum 4 Q (K - 1) ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ 2 * w * E := by
  have hw := wire3_eq hQ hK_val ht_val
  have hc := call_chain p gTripleProg _ inp ![Q, K, K - 1] hw hs
    ⟨gTripleProg_safeDiv hQ7, gTripleProg_exactSub hQ7 hK3,
      (bitLen_le_bitLen (gTripleProg_maxStepVal_le hQ7 hK3)).trans
        (bitLen_gTriple_bound hQe h8K4 hE)⟩
  exact ⟨run_call_new_val hw (j := 5) (by decide) rfl (gTripleProg_run_zero hQ7 hK3),
    run_call_new_val hw (j := 10) (by decide) rfl (gTripleProg_run_two hQ7 hK3),
    run_call_new_val hw (j := 22) (by decide) rfl (gTripleProg_run_four hQ7 hK3),
    hc.1, hc.2.1, hc.2.2⟩

private lemma gTripleGivenZ_call_spec {k m₀ : ℕ} (p : ArithSLP k m₀) (inp : Fin k → ℕ)
    {q K w e E : ℕ} {rq rK rt rz : ℕ}
    (hrq : rq < k + m₀) (hrK : rK < k + m₀) (hrt : rt < k + m₀) (hrz : rz < k + m₀)
    (hq : p.run inp ⟨rq, hrq⟩ = q) (hK_val : p.run inp ⟨rK, hrK⟩ = K)
    (ht_val : p.run inp ⟨rt, hrt⟩ = K - 1) (hz : p.run inp ⟨rz, hrz⟩ = q ^ K)
    (hK3 : 3 ≤ K) (hq7 : 7 ≤ q)
    (hqe : q = (2 ^ (2 * w)) ^ e) (h8K4 : 8 * K ^ 4 < 2 ^ (2 * w)) (hE : e * (K + 4) + 1 ≤ E)
    (hs : p.SafeDiv inp ∧ p.ExactSub inp ∧ bitLen (p.maxStepVal inp) ≤ 2 * w * E) :
    let prog := p.call gTripleGivenZProg ![.reg ⟨rq, hrq⟩, .reg ⟨rK, hrK⟩, .reg ⟨rt, hrt⟩,
      .reg ⟨rz, hrz⟩]
    prog.run inp ⟨k + m₀ + 4, by omega⟩ = momentSum 0 q (K - 1) ∧
      prog.run inp ⟨k + m₀ + 9, by omega⟩ = momentSum 2 q (K - 1) ∧
      prog.run inp ⟨k + m₀ + 21, by omega⟩ = momentSum 4 q (K - 1) ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ 2 * w * E := by
  have hw := wire4_eq hq hK_val ht_val hz
  have hc := call_chain p gTripleGivenZProg _ inp ![q, K, K - 1, q ^ K] hw hs
    ⟨gTripleGivenZProg_safeDiv hq7, gTripleGivenZProg_exactSub hq7 hK3,
      (bitLen_le_bitLen (gTripleGivenZProg_maxStepVal_le hq7 hK3)).trans
        (bitLen_gTriple_bound hqe h8K4 hE)⟩
  exact ⟨run_call_new_val hw (j := 4) (by decide) rfl (gTripleGivenZProg_run_zero hq7 hK3),
    run_call_new_val hw (j := 9) (by decide) rfl (gTripleGivenZProg_run_two hq7 hK3),
    run_call_new_val hw (j := 21) (by decide) rfl (gTripleGivenZProg_run_four hq7 hK3),
    hc.1, hc.2.1, hc.2.2⟩

private lemma call_sqOne_step {m₀ : ℕ} (p : ArithSLP 3 m₀) {d K w E : ℕ}
    (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) (hK : 3 ≤ K) (hE : 1 ≤ E)
    (hs : p.SafeDiv ![d, K, w] ∧ p.ExactSub ![d, K, w] ∧
      bitLen (p.maxStepVal ![d, K, w]) ≤ 2 * w * E) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    (p.call sqOneProg ![.reg ⟨0, by omega⟩]).run inp ⟨3 + m₀, by omega⟩ = d ^ 2 ∧
      (p.call sqOneProg ![.reg ⟨0, by omega⟩]).SafeDiv inp ∧
      (p.call sqOneProg ![.reg ⟨0, by omega⟩]).ExactSub inp ∧
      bitLen ((p.call sqOneProg ![.reg ⟨0, by omega⟩]).maxStepVal inp) ≤ 2 * w * E := by
  set inp : Fin 3 → ℕ := ![d, K, w]
  have hw1 := wire1_eq (run_input_val p inp (i := 0) (by omega) (v := d) rfl)
  obtain ⟨hr, hsf, hex, hm⟩ := sqOneProg_spec d
  have hlt : d ^ 2 < 2 ^ (2 * w * E) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp
    · have hK81 : 81 ≤ K ^ 4 := le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_left hK 4)
      have hw1' : 1 ≤ w := by
        have : 81 ≤ 2 ^ w := le_trans (by nlinarith) hw
        by_contra h0; rw [show w = 0 by omega] at this; omega
      have hlt_w : d ^ 2 < 2 ^ w := lt_of_lt_of_le (by nlinarith) hw
      exact lt_of_lt_of_le hlt_w (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hc := call_chain p sqOneProg _ inp ![d] hw1 hs
    ⟨hsf, hex, by rw [hm, bitLen_le_iff]; exact hlt⟩
  exact ⟨run_call_new_val hw1 (j := 0) (by decide) rfl hr, hc.1, hc.2.1, hc.2.2⟩

private lemma signedPack_call_spec {m₀ : ℕ} (p : ArithSLP 3 m₀)
    (d K w Qx Qy E₁ E : ℕ) {rP rPm rU0 rU2 rV0 rV2 : ℕ}
    (hrP : rP < 3 + m₀) (hrPm : rPm < 3 + m₀)
    (hrU0 : rU0 < 3 + m₀) (hrU2 : rU2 < 3 + m₀) (hrV0 : rV0 < 3 + m₀) (hrV2 : rV2 < 3 + m₀)
    (hK : 1 ≤ K) (hw : 1 ≤ w) (hP_lt : (K - 1) ^ 2 < 2 ^ w) (hQy : 1 ≤ Qy)
    (hP : p.run ![d, K, w] ⟨rP, hrP⟩ = 2 ^ w)
    (hPm : p.run ![d, K, w] ⟨rPm, hrPm⟩ = 2 ^ w - 1)
    (hU0 : p.run ![d, K, w] ⟨rU0, hrU0⟩ = momentSum 0 Qx (K - 1))
    (hU2 : p.run ![d, K, w] ⟨rU2, hrU2⟩ = momentSum 2 Qx (K - 1))
    (hV0 : p.run ![d, K, w] ⟨rV0, hrV0⟩ = momentSum 0 Qy (K - 1))
    (hV2 : p.run ![d, K, w] ⟨rV2, hrV2⟩ = momentSum 2 Qy (K - 1))
    (hq2 : 2 ≤ (2 ^ (3 * w)) ^ (K ^ 2))
    (hpack : bitLen (cellPacking K Qx Qy (fun x y ↦ signedDigit w (pellResidual d x y)) /
      ((2 ^ (3 * w)) ^ (K ^ 2) - 1)) ≤ 3 * w * E₁)
    (hsum : E₁ + K ^ 2 ≤ E)
    (hs : p.SafeDiv ![d, K, w] ∧ p.ExactSub ![d, K, w] ∧
      bitLen (p.maxStepVal ![d, K, w]) ≤ 3 * w * E) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    let prog := p.call signedPackProg ![.reg ⟨0, by omega⟩, .reg ⟨rP, hrP⟩, .reg ⟨rPm, hrPm⟩,
      .reg ⟨rU0, hrU0⟩, .reg ⟨rU2, hrU2⟩, .reg ⟨rV0, hrV0⟩, .reg ⟨rV2, hrV2⟩]
    prog.run inp ⟨3 + m₀ + 7, by omega⟩ =
        cellPacking K Qx Qy (fun x y ↦ signedDigit w (pellResidual d x y)) ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ 3 * w * E := by
  set inp : Fin 3 → ℕ := ![d, K, w]
  have hw_pack := wire7_eq (run_input_val p inp (i := 0) (by omega) rfl) hP hPm hU0 hU2 hV0 hV2
  have hT_bl := bitLen_cellPacking_div_lt (m := 3) (w := w) rfl hq2 hpack hsum
  have hc := call_chain p signedPackProg _ inp _ hw_pack hs
    ⟨signedPackProg_safeDiv _, signedPackProg_exactSub_moments hK hP_lt _ rfl rfl rfl, by
      rw [signedPackProg_maxStepVal_moments d Qx Qy hK hw hP_lt hQy _ rfl rfl rfl rfl rfl rfl rfl,
        signedPackProg_eq_cellPacking d Qx Qy hK hP_lt _ rfl rfl rfl rfl rfl rfl rfl]
      exact hT_bl⟩
  exact ⟨run_call_new_val hw_pack (j := 7) (by decide) rfl
      (signedPackProg_eq_cellPacking d Qx Qy hK hP_lt _ rfl rfl rfl rfl rfl rfl rfl),
    hc.1, hc.2.1, hc.2.2⟩

private lemma squaredPack_call_spec {m₀ : ℕ} (p : ArithSLP 3 m₀)
    (d K w Q₁ Q₂ E₁ E : ℕ) {rd2 rP rPm rU0 rU2 rU4 rV0 rV2 rV4 : ℕ}
    (hrd2 : rd2 < 3 + m₀) (hrP : rP < 3 + m₀) (hrPm : rPm < 3 + m₀)
    (hrU0 : rU0 < 3 + m₀) (hrU2 : rU2 < 3 + m₀) (hrU4 : rU4 < 3 + m₀)
    (hrV0 : rV0 < 3 + m₀) (hrV2 : rV2 < 3 + m₀) (hrV4 : rV4 < 3 + m₀)
    (hd : 2 ≤ d) (hK : 2 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) (hQ₁ : 2 ≤ Q₁) (hQ₂ : 2 ≤ Q₂)
    (hd2 : p.run ![d, K, w] ⟨rd2, hrd2⟩ = d ^ 2)
    (hP : p.run ![d, K, w] ⟨rP, hrP⟩ = 2 ^ w)
    (hPm : p.run ![d, K, w] ⟨rPm, hrPm⟩ = 2 ^ w - 1)
    (hU0 : p.run ![d, K, w] ⟨rU0, hrU0⟩ = momentSum 0 Q₁ (K - 1))
    (hU2 : p.run ![d, K, w] ⟨rU2, hrU2⟩ = momentSum 2 Q₁ (K - 1))
    (hU4 : p.run ![d, K, w] ⟨rU4, hrU4⟩ = momentSum 4 Q₁ (K - 1))
    (hV0 : p.run ![d, K, w] ⟨rV0, hrV0⟩ = momentSum 0 Q₂ (K - 1))
    (hV2 : p.run ![d, K, w] ⟨rV2, hrV2⟩ = momentSum 2 Q₂ (K - 1))
    (hV4 : p.run ![d, K, w] ⟨rV4, hrV4⟩ = momentSum 4 Q₂ (K - 1))
    (hq2 : 2 ≤ (2 ^ (2 * w)) ^ (K ^ 2))
    (hpack : bitLen (cellPacking K Q₁ Q₂ (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) /
      ((2 ^ (2 * w)) ^ (K ^ 2) - 1)) ≤ 2 * w * E₁)
    (hsum : E₁ + K ^ 2 ≤ E)
    (hs : p.SafeDiv ![d, K, w] ∧ p.ExactSub ![d, K, w] ∧
      bitLen (p.maxStepVal ![d, K, w]) ≤ 2 * w * E) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    let prog := p.call squaredPackProg ![.reg ⟨0, by omega⟩, .reg ⟨rd2, hrd2⟩, .reg ⟨rP, hrP⟩,
      .reg ⟨rPm, hrPm⟩, .reg ⟨rU0, hrU0⟩, .reg ⟨rU2, hrU2⟩, .reg ⟨rU4, hrU4⟩,
      .reg ⟨rV0, hrV0⟩, .reg ⟨rV2, hrV2⟩, .reg ⟨rV4, hrV4⟩]
    prog.run inp ⟨3 + m₀ + 13, by omega⟩ =
        cellPacking K Q₁ Q₂ (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ 2 * w * E := by
  set inp : Fin 3 → ℕ := ![d, K, w]
  have hw_pack := wire10_eq (run_input_val p inp (i := 0) (by omega) rfl)
    hd2 hP hPm hU0 hU2 hU4 hV0 hV2 hV4
  have hT_bl := bitLen_cellPacking_div_lt (m := 2) (w := w) rfl hq2 hpack hsum
  have hc := call_chain p squaredPackProg _ inp _ hw_pack hs
    ⟨squaredPackProg_safeDiv _,
      squaredPackProg_exactSub_moments Q₁ Q₂ (by omega) (by omega) hw _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl, by
      rw [squaredPackProg_maxStepVal_moments Q₁ Q₂ hd hK hw hQ₁ hQ₂ _
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        squaredPackProg_eq_cellPacking Q₁ Q₂ (by omega) (by omega) hw _
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      exact hT_bl⟩
  exact ⟨run_call_new_val hw_pack (j := 13) (by decide) rfl
      (squaredPackProg_eq_cellPacking Q₁ Q₂ (by omega) (by omega) hw _
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl),
    hc.1, hc.2.1, hc.2.2⟩

private lemma divSubOne_call_spec (m : ℕ) {m₀ : ℕ} (p : ArithSLP 3 m₀) {d K w E : ℕ} {rT rD : ℕ}
    (hrT : rT < 3 + m₀) (hrD : rD < 3 + m₀) {T D : ℕ}
    (hT : p.run ![d, K, w] ⟨rT, hrT⟩ = T) (hD : p.run ![d, K, w] ⟨rD, hrD⟩ = D)
    (hD2 : 2 ≤ D) (hT_lo : 3 ≤ rT)
    (hD_bl : bitLen D ≤ m * w * E)
    (hs : p.SafeDiv ![d, K, w] ∧ p.ExactSub ![d, K, w] ∧
      bitLen (p.maxStepVal ![d, K, w]) ≤ m * w * E) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    let prog := p.call divSubOneProg ![.reg ⟨rT, hrT⟩, .reg ⟨rD, hrD⟩]
    prog.run inp ⟨3 + m₀ + 1, by omega⟩ = T / (D - 1) ∧
      prog.SafeDiv inp ∧ prog.ExactSub inp ∧ bitLen (prog.maxStepVal inp) ≤ m * w * E := by
  set inp : Fin 3 → ℕ := ![d, K, w]
  have hw := wire2_eq hT hD
  obtain ⟨hd_r, hd_s, hd_e, hd_m⟩ := divSubOneProg_spec hD2
  have hT_bl : bitLen T ≤ m * w * E :=
    (bitLen_le_bitLen (le_maxStepVal_of_run p inp hT_lo hrT hT)).trans hs.2.2
  have hc := call_chain p divSubOneProg ![.reg ⟨rT, hrT⟩, .reg ⟨rD, hrD⟩] inp ![T, D] hw hs
    ⟨hd_s, hd_e, (bitLen_le_bitLen hd_m).trans (by rw [bitLen_max]; exact max_le hT_bl hD_bl)⟩
  exact ⟨run_call_new_val hw (j := 1) (by decide) rfl hd_r, hc.1, hc.2.1, hc.2.2⟩

/-- Correctness, safety, exactness, and `bitLen` bound for `scPreProg`. -/
theorem scPreProg_spec {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    scPreProg.run ![d, K, w] ⟨3, by decide⟩ = K - 1 ∧
      scPreProg.run ![d, K, w] ⟨44, by decide⟩ = packedSC d K w ∧
      scPreProg.SafeDiv ![d, K, w] ∧ scPreProg.ExactSub ![d, K, w] ∧
      bitLen (scPreProg.maxStepVal ![d, K, w]) ≤ 12 * w * K ^ 4 := by
  obtain ⟨hw4, hP_lt, h2K2⟩ := signedDigit_bound_of_res hd hK hres
  obtain ⟨he0, he1, he2, he3, he4⟩ := sc_exp_bounds hK
  have hw1 : 1 ≤ w := by omega
  set inp : Fin 3 → ℕ := ![d, K, w]; set q := 2 ^ (3 * w)
  set Qx := q ^ (K + K ^ 2); set Qy := q ^ (1 + 2 * K ^ 3)
  set p0 := (ArithSLP.nil : ArithSLP 3 0).call basesC3Prog ![.reg 1, .reg 2]
  set p1 := p0.call gPairProg ![.reg 10, .reg 1, .reg 3]
  set p2 := p1.call gPairProg ![.reg 12, .reg 1, .reg 3]
  set p3 := p2.call signedPackProg
    ![.reg 0, .reg 4, .reg 5, .reg 18, .reg 23, .reg 29, .reg 34]
  have hq4 : 4 ≤ q :=
    le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hQx4 : 4 ≤ Qx := le_trans hq4 (Nat.le_self_pow (by nlinarith) q)
  have hQy4 : 4 ≤ Qy := le_trans hq4 (Nat.le_self_pow (by positivity) q)
  have hq2_ge : 4 ≤ (2 ^ (3 * w)) ^ (K ^ 2) := le_trans hq4 (Nat.le_self_pow (by positivity) q)
  obtain ⟨ht0, hP0, hPm0, hq2_0, hQx0, hQy0, hsd0, hex0, hbl0⟩ :=
    basesC_prefix_spec 3 basesC3Prog d K w (4 * K ^ 4) (by omega) he0
      (by simpa using basesC3Prog_run ![K, w]) (basesC3Prog_safeDiv _)
      ((basesC3Prog_exactSub_iff _).mpr (by simp; omega))
      (by simpa using basesC3Prog_maxStepVal ![K, w] (by simp; omega) (by simp; omega))
  obtain ⟨hU0, hU2, hsd1, hex1, hbl1⟩ :=
    gPair_call_spec 3 p0 inp (rQ := 10) (rK := 1) (rt := 3) (by decide) (by decide) (by decide)
      hQx0 (run_input_val p0 inp (i := 1) (by decide) (v := K) rfl) ht0 (by omega) hQx4
      (e := K + K ^ 2) rfl h2K2 he1 ⟨hsd0, hex0, hbl0⟩
  have ht1 : p1.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht0
  have hQy1 : p1.run inp ⟨12, by decide⟩ = Qy := run_call_old_val (by decide) hQy0
  obtain ⟨hV0, hV2, hsd2, hex2, hbl2⟩ :=
    gPair_call_spec 3 p1 inp (rQ := 12) (rK := 1) (rt := 3) (by decide) (by decide) (by decide)
      hQy1 (run_input_val p1 inp (i := 1) (by decide) (v := K) rfl) ht1 (by omega) hQy4
      (e := 1 + 2 * K ^ 3) rfl h2K2 he2 ⟨hsd1, hex1, hbl1⟩
  have hpack_bl := (bitLen_packedSC_le (by omega) hw1 hres).trans_eq
    (mul_two_three_assoc (3 * w) (2 * K + 1) (K ^ 3))
  rw [packedSC_def] at hpack_bl
  have hP2 : p2.run inp ⟨4, by decide⟩ = 2 ^ w :=
    run_call_old_val (by decide) (run_call_old_val (p := p0) (by decide) hP0)
  have hPm2 : p2.run inp ⟨5, by decide⟩ = 2 ^ w - 1 :=
    run_call_old_val (by decide) (run_call_old_val (p := p0) (by decide) hPm0)
  obtain ⟨hTs, hsd3, hex3, hbl3⟩ :=
    signedPack_call_spec p2 d K w Qx Qy ((2 * K + 1) * K ^ 3) (4 * K ^ 4)
      (rP := 4) (rPm := 5) (rU0 := 18) (rU2 := 23) (rV0 := 29) (rV2 := 34)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) hw1 hP_lt (le_trans (by decide) hQy4) hP2 hPm2
      (run_call_old_val (by decide) hU0) (run_call_old_val (by decide) hU2) hV0 hV2
      (le_trans (by decide) hq2_ge) hpack_bl he3 ⟨hsd2, hex2, hbl2⟩
  have hq2_bl : bitLen ((2 ^ (3 * w)) ^ (K ^ 2)) ≤ 3 * w * (4 * K ^ 4) :=
    bitLen_two_pow_mul_sq_le (by decide) hw1 he4
  have hq2_1 : p1.run inp ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_0
  have hq2_2 : p2.run inp ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_1
  have hq2_3 : p3.run inp ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_2
  obtain ⟨hM, hsd4, hex4, hbl4⟩ :=
    divSubOne_call_spec 3 p3 (rT := 42) (rD := 8) (by decide) (by decide) hTs hq2_3
      (le_trans (by decide) hq2_ge) (by decide) hq2_bl ⟨hsd3, hex3, hbl3⟩
  have ht2 : p2.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht1
  have ht3 : p3.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht2
  exact ⟨run_call_old_val (by decide) ht3, hM.trans (packedSC_def d K w).symm, hsd4, hex4,
    hbl4.trans_eq (mul_three_four_eq_twelve w K)⟩

/-- Correctness, safety, exactness, and `bitLen` bound for `soPreProg`. -/
theorem soPreProg_spec {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K)
    (hres : ∀ x < K, ∀ y < K, |pellResidual d x y| < 2 ^ w) :
    soPreProg.run ![d, K, w] ⟨3, by decide⟩ = K - 1 ∧
      soPreProg.run ![d, K, w] ⟨7, by decide⟩ = (2 ^ (3 * w)) ^ K ∧
      soPreProg.run ![d, K, w] ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) ∧
      soPreProg.run ![d, K, w] ⟨40, by decide⟩ = packedSO d K w ∧
      soPreProg.SafeDiv ![d, K, w] ∧ soPreProg.ExactSub ![d, K, w] ∧
      bitLen (soPreProg.maxStepVal ![d, K, w]) ≤ 9 * w * K ^ 3 := by
  obtain ⟨hw4, hP_lt, h2K2⟩ := signedDigit_bound_of_res hd hK hres
  obtain ⟨he0, he1, he2, he3, he4⟩ := so_exp_bounds hK
  have hw1 : 1 ≤ w := by omega
  set inp : Fin 3 → ℕ := ![d, K, w]; set q := 2 ^ (3 * w); set Q := q ^ (K + K ^ 2)
  set p0 := (ArithSLP.nil : ArithSLP 3 0).call basesO3Prog ![.reg 1, .reg 2]
  set p1 := p0.call gPairProg ![.reg 9, .reg 1, .reg 3]
  set p2 := p1.call gPairGivenZProg ![.reg 6, .reg 1, .reg 3, .reg 7]
  set p3 := p2.call signedPackProg
    ![.reg 0, .reg 4, .reg 5, .reg 15, .reg 20, .reg 25, .reg 30]
  have hq4 : 4 ≤ q :=
    le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hQ4 : 4 ≤ Q := le_trans hq4 (Nat.le_self_pow (by nlinarith) q)
  have hq2_ge : 4 ≤ (2 ^ (3 * w)) ^ (K ^ 2) := le_trans hq4 (Nat.le_self_pow (by positivity) q)
  obtain ⟨ht0, hP0, hPm0, hq0, hq1_0, hq2_0, hQ0, hsd0, hex0, hbl0⟩ :=
    basesO_prefix_spec 3 basesO3Prog d K w (3 * K ^ 3) (by omega) he0
      (by simpa using basesO3Prog_run ![K, w]) (basesO3Prog_safeDiv _)
      ((basesO3Prog_exactSub_iff _).mpr (by simp; omega))
      (by simpa using basesO3Prog_maxStepVal ![K, w] (by simp; omega) (by simp; omega))
  obtain ⟨hU0, hU2, hsd1, hex1, hbl1⟩ :=
    gPair_call_spec 3 p0 inp (rQ := 9) (rK := 1) (rt := 3) (by decide) (by decide) (by decide)
      hQ0 (run_input_val p0 inp (i := 1) (by decide) (v := K) rfl) ht0 (by omega) hQ4
      (e := K + K ^ 2) rfl h2K2 he1 ⟨hsd0, hex0, hbl0⟩
  have ht1 : p1.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht0
  have hq1_1 : p1.run inp ⟨7, by decide⟩ = q ^ K := run_call_old_val (by decide) hq1_0
  obtain ⟨hV0, hV2, hsd2, hex2, hbl2⟩ :=
    gPairGivenZ_call_spec 3 p1 inp (rq := 6) (rK := 1) (rt := 3) (rz := 7)
      (by decide) (by decide) (by decide) (by decide) (run_call_old_val (by decide) hq0)
      (run_input_val p1 inp (i := 1) (by decide) (v := K) rfl) ht1 hq1_1
      (by omega) hq4 (e := 1) (pow_one _).symm h2K2 he2 ⟨hsd1, hex1, hbl1⟩
  have hpack_bl := bitLen_packedSO_le (by omega) hw1 hres
  rw [packedSO_def] at hpack_bl
  have hP2 : p2.run inp ⟨4, by decide⟩ = 2 ^ w :=
    run_call_old_val (by decide) (run_call_old_val (p := p0) (by decide) hP0)
  have hPm2 : p2.run inp ⟨5, by decide⟩ = 2 ^ w - 1 :=
    run_call_old_val (by decide) (run_call_old_val (p := p0) (by decide) hPm0)
  obtain ⟨hTs, hsd3, hex3, hbl3⟩ :=
    signedPack_call_spec p2 d K w Q q (K ^ 3) (3 * K ^ 3)
      (rP := 4) (rPm := 5) (rU0 := 15) (rU2 := 20) (rV0 := 25) (rV2 := 30)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) hw1 hP_lt (le_trans (by decide) hq4) hP2 hPm2
      (run_call_old_val (by decide) hU0) (run_call_old_val (by decide) hU2) hV0 hV2
      (le_trans (by decide) hq2_ge) hpack_bl he3 ⟨hsd2, hex2, hbl2⟩
  have hq2_bl : bitLen ((2 ^ (3 * w)) ^ (K ^ 2)) ≤ 3 * w * (3 * K ^ 3) :=
    bitLen_two_pow_mul_sq_le (by decide) hw1 he4
  have hq2_1 : p1.run inp ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_0
  have hq2_2 : p2.run inp ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_1
  have hq2_3 : p3.run inp ⟨8, by decide⟩ = (2 ^ (3 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_2
  obtain ⟨hM, hsd4, hex4, hbl4⟩ :=
    divSubOne_call_spec 3 p3 (rT := 38) (rD := 8) (by decide) (by decide) hTs hq2_3
      (le_trans (by decide) hq2_ge) (by decide) hq2_bl ⟨hsd3, hex3, hbl3⟩
  have ht2 : p2.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht1
  have ht3 : p3.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht2
  have hq1_2 : p2.run inp ⟨7, by decide⟩ = q ^ K := run_call_old_val (by decide) hq1_1
  have hq1_3 : p3.run inp ⟨7, by decide⟩ = q ^ K := run_call_old_val (by decide) hq1_2
  exact ⟨run_call_old_val (by decide) ht3, run_call_old_val (by decide) hq1_3,
    run_call_old_val (by decide) hq2_3, hM.trans (packedSO_def d K w).symm, hsd4, hex4,
    hbl4.trans_eq (mul_three_three_eq_nine w K)⟩

/-- Correctness, safety, exactness, and `bitLen` bound for `qcPreProg`. -/
theorem qcPreProg_spec {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    qcPreProg.run ![d, K, w] ⟨3, by decide⟩ = K - 1 ∧
      qcPreProg.run ![d, K, w] ⟨75, by decide⟩ = packedQC d K w ∧
      qcPreProg.SafeDiv ![d, K, w] ∧ qcPreProg.ExactSub ![d, K, w] ∧
      bitLen (qcPreProg.maxStepVal ![d, K, w]) ≤ 12 * w * K ^ 4 := by
  have hw1 := one_le_w_of_sq_hyp hd hK hw
  obtain ⟨he0, he1, he2, he3, he4⟩ := qc_exp_bounds hK
  set inp : Fin 3 → ℕ := ![d, K, w]; set q := 2 ^ (2 * w)
  set Qx := q ^ (K + K ^ 2); set Qy := q ^ (1 + 2 * K ^ 3)
  set p0 := (ArithSLP.nil : ArithSLP 3 0).call basesC2Prog ![.reg 1, .reg 2]
  set p1 := p0.call gTripleProg ![.reg 10, .reg 1, .reg 3]
  set p2 := p1.call gTripleProg ![.reg 12, .reg 1, .reg 3]
  set p3 := p2.call sqOneProg ![.reg 0]
  set p4 := p3.call squaredPackProg
    ![.reg 0, .reg 59, .reg 4, .reg 5, .reg 18, .reg 23, .reg 35, .reg 41, .reg 46, .reg 58]
  have hq_eq : q = (2 ^ w) ^ 2 := by dsimp [q]; rw [mul_comm 2 w, pow_mul]
  have hq7 : 7 ≤ q := by
    have : 324 ≤ 2 ^ w := le_trans (by decide : 324 ≤ 2 ^ 2 * 3 ^ 4)
      (le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hd 2) (Nat.pow_le_pow_left hK 4)) hw)
    rw [hq_eq]; nlinarith
  have hQx7 : 7 ≤ Qx := le_trans hq7 (Nat.le_self_pow (by nlinarith) q)
  have hQy7 : 7 ≤ Qy := le_trans hq7 (Nat.le_self_pow (by positivity) q)
  have h8K4 : 8 * K ^ 4 < q := by
    have : 4 * K ^ 4 ≤ d ^ 2 * K ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
    rw [hq_eq]; nlinarith
  have hq2_ge : 7 ≤ (2 ^ (2 * w)) ^ (K ^ 2) := le_trans hq7 (Nat.le_self_pow (by positivity) q)
  obtain ⟨ht0, hP0, hPm0, hq2_0, hQx0, hQy0, hsd0, hex0, hbl0⟩ :=
    basesC_prefix_spec 2 basesC2Prog d K w (6 * K ^ 4) (by omega) he0
      (by simpa using basesC2Prog_run ![K, w]) (basesC2Prog_safeDiv _)
      ((basesC2Prog_exactSub_iff _).mpr (by simp; omega))
      (by simpa using basesC2Prog_maxStepVal ![K, w] (by simp; omega) (by simp; omega))
  obtain ⟨hU0, hU2, hU4, hsd1, hex1, hbl1⟩ :=
    gTriple_call_spec p0 inp (rQ := 10) (rK := 1) (rt := 3) (by decide) (by decide) (by decide)
      hQx0 (run_input_val p0 inp (i := 1) (by decide) (v := K) rfl) ht0 hK hQx7
      (e := K + K ^ 2) rfl h8K4 he1 ⟨hsd0, hex0, hbl0⟩
  have ht1 : p1.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht0
  have hQy1 : p1.run inp ⟨12, by decide⟩ = Qy := run_call_old_val (by decide) hQy0
  obtain ⟨hV0, hV2, hV4, hsd2, hex2, hbl2⟩ :=
    gTriple_call_spec p1 inp (rQ := 12) (rK := 1) (rt := 3) (by decide) (by decide) (by decide)
      hQy1 (run_input_val p1 inp (i := 1) (by decide) (v := K) rfl) ht1 hK hQy7
      (e := 1 + 2 * K ^ 3) rfl h8K4 he2 ⟨hsd1, hex1, hbl1⟩
  obtain ⟨hd2, hsd3, hex3, hbl3⟩ :=
    call_sqOne_step p2 hw hK
      (Nat.mul_pos (by decide) (Nat.pow_pos ((by decide : 0 < 3).trans_le hK))) ⟨hsd2, hex2, hbl2⟩
  have hpack_bl := (bitLen_packedQC_le hd hK hw).trans_eq
    (mul_two_three_assoc (2 * w) (2 * K + 1) (K ^ 3))
  rw [packedQC_def] at hpack_bl
  have hP1 : p1.run inp ⟨4, by decide⟩ = 2 ^ w := run_call_old_val (by decide) hP0
  have hP2 : p2.run inp ⟨4, by decide⟩ = 2 ^ w := run_call_old_val (by decide) hP1
  have hP3 : p3.run inp ⟨4, by decide⟩ = 2 ^ w := run_call_old_val (by decide) hP2
  have hPm1 : p1.run inp ⟨5, by decide⟩ = 2 ^ w - 1 := run_call_old_val (by decide) hPm0
  have hPm2 : p2.run inp ⟨5, by decide⟩ = 2 ^ w - 1 := run_call_old_val (by decide) hPm1
  have hPm3 : p3.run inp ⟨5, by decide⟩ = 2 ^ w - 1 := run_call_old_val (by decide) hPm2
  have hU0_2 : p2.run inp ⟨18, by decide⟩ = momentSum 0 Qx (K - 1) :=
    run_call_old_val (by decide) hU0
  have hU2_2 : p2.run inp ⟨23, by decide⟩ = momentSum 2 Qx (K - 1) :=
    run_call_old_val (by decide) hU2
  have hU4_2 : p2.run inp ⟨35, by decide⟩ = momentSum 4 Qx (K - 1) :=
    run_call_old_val (by decide) hU4
  obtain ⟨hTq, hsd4, hex4, hbl4⟩ :=
    squaredPack_call_spec p3 d K w Qx Qy ((2 * K + 1) * K ^ 3) (6 * K ^ 4)
      (rd2 := 59) (rP := 4) (rPm := 5) (rU0 := 18) (rU2 := 23) (rU4 := 35)
      (rV0 := 41) (rV2 := 46) (rV4 := 58) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hd (by omega) hw
      (le_trans (by decide) hQx7) (le_trans (by decide) hQy7) hd2 hP3 hPm3
      (run_call_old_val (by decide) hU0_2) (run_call_old_val (by decide) hU2_2)
      (run_call_old_val (by decide) hU4_2) (run_call_old_val (by decide) hV0)
      (run_call_old_val (by decide) hV2) (run_call_old_val (by decide) hV4)
      (le_trans (by decide) hq2_ge) hpack_bl he3 ⟨hsd3, hex3, hbl3⟩
  have hq2_bl : bitLen ((2 ^ (2 * w)) ^ (K ^ 2)) ≤ 2 * w * (6 * K ^ 4) :=
    bitLen_two_pow_mul_sq_le (by decide) hw1 he4
  have hq2_1 : p1.run inp ⟨8, by decide⟩ = (2 ^ (2 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_0
  have hq2_2 : p2.run inp ⟨8, by decide⟩ = (2 ^ (2 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_1
  have hq2_3 : p3.run inp ⟨8, by decide⟩ = (2 ^ (2 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_2
  have hq2_4 : p4.run inp ⟨8, by decide⟩ = (2 ^ (2 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2_3
  obtain ⟨hM, hsd5, hex5, hbl5⟩ :=
    divSubOne_call_spec 2 p4 (rT := 73) (rD := 8) (by decide) (by decide) hTq hq2_4
      (le_trans (by decide) hq2_ge) (by decide) hq2_bl ⟨hsd4, hex4, hbl4⟩
  have ht2 : p2.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht1
  have ht3 : p3.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht2
  have ht4 : p4.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht3
  exact ⟨run_call_old_val (by decide) ht4, hM.trans (packedQC_def d K w).symm, hsd5, hex5,
    hbl5.trans_eq (mul_two_six_eq_twelve w K)⟩

/-- Correctness, safety, exactness, and `bitLen` bound for the shared head `qoPreHead`. -/
theorem qoPreHead_spec {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    let inp : Fin 3 → ℕ := ![d, K, w]
    let q := 2 ^ (2 * w); let Q := q ^ (K + K ^ 2)
    qoPreHead.run inp ⟨3, by decide⟩ = K - 1 ∧ qoPreHead.run inp ⟨4, by decide⟩ = 2 ^ w ∧
      qoPreHead.run inp ⟨5, by decide⟩ = 2 ^ w - 1 ∧
      qoPreHead.run inp ⟨7, by decide⟩ = q ^ K ∧ qoPreHead.run inp ⟨8, by decide⟩ = q ^ (K ^ 2) ∧
      qoPreHead.run inp ⟨15, by decide⟩ = momentSum 0 Q (K - 1) ∧
      qoPreHead.run inp ⟨20, by decide⟩ = momentSum 2 Q (K - 1) ∧
      qoPreHead.run inp ⟨32, by decide⟩ = momentSum 4 Q (K - 1) ∧
      qoPreHead.run inp ⟨37, by decide⟩ = momentSum 0 q (K - 1) ∧
      qoPreHead.run inp ⟨42, by decide⟩ = momentSum 2 q (K - 1) ∧
      qoPreHead.run inp ⟨54, by decide⟩ = momentSum 4 q (K - 1) ∧
      qoPreHead.run inp ⟨55, by decide⟩ = d ^ 2 ∧
      qoPreHead.run inp ⟨69, by decide⟩ =
        cellPacking K Q q (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) ∧
      qoPreHead.SafeDiv inp ∧ qoPreHead.ExactSub inp ∧
      bitLen (qoPreHead.maxStepVal inp) ≤ 8 * w * K ^ 3 := by
  have hw1 := one_le_w_of_sq_hyp hd hK hw
  obtain ⟨he0, he1, he2, he3, -⟩ := qo_exp_bounds hK
  set inp : Fin 3 → ℕ := ![d, K, w]; set q := 2 ^ (2 * w); set Q := q ^ (K + K ^ 2)
  set p0 := (ArithSLP.nil : ArithSLP 3 0).call basesO2Prog ![.reg 1, .reg 2]
  set p1 := p0.call gTripleProg ![.reg 9, .reg 1, .reg 3]
  set p2 := p1.call gTripleGivenZProg ![.reg 6, .reg 1, .reg 3, .reg 7]
  set p3 := p2.call sqOneProg ![.reg 0]
  have hq_eq : q = (2 ^ w) ^ 2 := by dsimp [q]; rw [mul_comm 2 w, pow_mul]
  have hq7 : 7 ≤ q := by
    have : 324 ≤ 2 ^ w := le_trans (by decide : 324 ≤ 2 ^ 2 * 3 ^ 4)
      (le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hd 2) (Nat.pow_le_pow_left hK 4)) hw)
    rw [hq_eq]; nlinarith
  have hQ7 : 7 ≤ Q := le_trans hq7 (Nat.le_self_pow (by nlinarith) q)
  have h8K4 : 8 * K ^ 4 < q := by
    have : 4 * K ^ 4 ≤ d ^ 2 * K ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
    rw [hq_eq]; nlinarith
  have hq2_ge : 7 ≤ (2 ^ (2 * w)) ^ (K ^ 2) := le_trans hq7 (Nat.le_self_pow (by positivity) q)
  obtain ⟨ht0, hP0, hPm0, hq0, hq1_0, hq2_0, hQ0, hsd0, hex0, hbl0⟩ :=
    basesO_prefix_spec 2 basesO2Prog d K w (4 * K ^ 3) (by omega) he0
      (by simpa using basesO2Prog_run ![K, w]) (basesO2Prog_safeDiv _)
      ((basesO2Prog_exactSub_iff _).mpr (by simp; omega))
      (by simpa using basesO2Prog_maxStepVal ![K, w] (by simp; omega) (by simp; omega))
  obtain ⟨hU0, hU2, hU4, hsd1, hex1, hbl1⟩ :=
    gTriple_call_spec p0 inp (rQ := 9) (rK := 1) (rt := 3) (by decide) (by decide) (by decide)
      hQ0 (run_input_val p0 inp (i := 1) (by decide) (v := K) rfl) ht0 hK hQ7
      (e := K + K ^ 2) rfl h8K4 he1 ⟨hsd0, hex0, hbl0⟩
  have ht1 : p1.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht0
  have hq1_1 : p1.run inp ⟨7, by decide⟩ = q ^ K := run_call_old_val (by decide) hq1_0
  obtain ⟨hV0, hV2, hV4, hsd2, hex2, hbl2⟩ :=
    gTripleGivenZ_call_spec p1 inp (rq := 6) (rK := 1) (rt := 3) (rz := 7)
      (by decide) (by decide) (by decide) (by decide) (run_call_old_val (by decide) hq0)
      (run_input_val p1 inp (i := 1) (by decide) (v := K) rfl) ht1 hq1_1
      hK hq7 (e := 1) (pow_one _).symm h8K4 he2 ⟨hsd1, hex1, hbl1⟩
  have hK3_pos : 1 ≤ 4 * K ^ 3 :=
    Nat.mul_pos (by decide) (Nat.pow_pos ((by decide : 0 < 3).trans_le hK))
  obtain ⟨hd2, hsd3, hex3, hbl3⟩ :=
    call_sqOne_step p2 hw hK hK3_pos ⟨hsd2, hex2, hbl2⟩
  have hpack_bl := bitLen_packedQO_le hd hK hw
  rw [packedQO_def] at hpack_bl
  have ht2 : p2.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht1
  have ht3 : p3.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht2
  have hP1 : p1.run inp ⟨4, by decide⟩ = 2 ^ w := run_call_old_val (by decide) hP0
  have hP2 : p2.run inp ⟨4, by decide⟩ = 2 ^ w := run_call_old_val (by decide) hP1
  have hP3 : p3.run inp ⟨4, by decide⟩ = 2 ^ w := run_call_old_val (by decide) hP2
  have hPm1 : p1.run inp ⟨5, by decide⟩ = 2 ^ w - 1 := run_call_old_val (by decide) hPm0
  have hPm2 : p2.run inp ⟨5, by decide⟩ = 2 ^ w - 1 := run_call_old_val (by decide) hPm1
  have hPm3 : p3.run inp ⟨5, by decide⟩ = 2 ^ w - 1 := run_call_old_val (by decide) hPm2
  have hq1_2 : p2.run inp ⟨7, by decide⟩ = q ^ K := run_call_old_val (by decide) hq1_1
  have hq1_3 : p3.run inp ⟨7, by decide⟩ = q ^ K := run_call_old_val (by decide) hq1_2
  have hq2_1 : p1.run inp ⟨8, by decide⟩ = q ^ (K ^ 2) := run_call_old_val (by decide) hq2_0
  have hq2_2 : p2.run inp ⟨8, by decide⟩ = q ^ (K ^ 2) := run_call_old_val (by decide) hq2_1
  have hq2_3 : p3.run inp ⟨8, by decide⟩ = q ^ (K ^ 2) := run_call_old_val (by decide) hq2_2
  have hU0_2 : p2.run inp ⟨15, by decide⟩ = momentSum 0 Q (K - 1) :=
    run_call_old_val (by decide) hU0
  have hU0_3 : p3.run inp ⟨15, by decide⟩ = momentSum 0 Q (K - 1) :=
    run_call_old_val (by decide) hU0_2
  have hU2_2 : p2.run inp ⟨20, by decide⟩ = momentSum 2 Q (K - 1) :=
    run_call_old_val (by decide) hU2
  have hU2_3 : p3.run inp ⟨20, by decide⟩ = momentSum 2 Q (K - 1) :=
    run_call_old_val (by decide) hU2_2
  have hU4_2 : p2.run inp ⟨32, by decide⟩ = momentSum 4 Q (K - 1) :=
    run_call_old_val (by decide) hU4
  have hU4_3 : p3.run inp ⟨32, by decide⟩ = momentSum 4 Q (K - 1) :=
    run_call_old_val (by decide) hU4_2
  have hV0_3 : p3.run inp ⟨37, by decide⟩ = momentSum 0 q (K - 1) :=
    run_call_old_val (by decide) hV0
  have hV2_3 : p3.run inp ⟨42, by decide⟩ = momentSum 2 q (K - 1) :=
    run_call_old_val (by decide) hV2
  have hV4_3 : p3.run inp ⟨54, by decide⟩ = momentSum 4 q (K - 1) :=
    run_call_old_val (by decide) hV4
  obtain ⟨hTx, hsd4, hex4, hbl4⟩ :=
    squaredPack_call_spec p3 d K w Q q (K ^ 3) (4 * K ^ 3)
      (rd2 := 55) (rP := 4) (rPm := 5) (rU0 := 15) (rU2 := 20) (rU4 := 32)
      (rV0 := 37) (rV2 := 42) (rV4 := 54) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hd (by omega) hw
      (le_trans (by decide) hQ7) (le_trans (by decide) hq7) hd2 hP3 hPm3 hU0_3 hU2_3 hU4_3
      hV0_3 hV2_3 hV4_3 (le_trans (by decide) hq2_ge) hpack_bl he3 ⟨hsd3, hex3, hbl3⟩
  exact ⟨run_call_old_val (by decide) ht3, run_call_old_val (by decide) hP3,
    run_call_old_val (by decide) hPm3, run_call_old_val (by decide) hq1_3,
    run_call_old_val (by decide) hq2_3, run_call_old_val (by decide) hU0_3,
    run_call_old_val (by decide) hU2_3, run_call_old_val (by decide) hU4_3,
    run_call_old_val (by decide) hV0_3, run_call_old_val (by decide) hV2_3,
    run_call_old_val (by decide) hV4_3, run_call_old_val (by decide) hd2,
    hTx, hsd4, hex4, hbl4.trans_eq (mul_two_four_eq_eight w K)⟩

/-- Correctness, safety, exactness, and `bitLen` bound for `qoPreProg`. -/
theorem qoPreProg_spec {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    qoPreProg.run ![d, K, w] ⟨3, by decide⟩ = K - 1 ∧
      qoPreProg.run ![d, K, w] ⟨7, by decide⟩ = (2 ^ (2 * w)) ^ K ∧
      qoPreProg.run ![d, K, w] ⟨8, by decide⟩ = (2 ^ (2 * w)) ^ (K ^ 2) ∧
      qoPreProg.run ![d, K, w] ⟨71, by decide⟩ = packedQO d K w ∧
      qoPreProg.SafeDiv ![d, K, w] ∧ qoPreProg.ExactSub ![d, K, w] ∧
      bitLen (qoPreProg.maxStepVal ![d, K, w]) ≤ 8 * w * K ^ 3 := by
  have hw1 := one_le_w_of_sq_hyp hd hK hw
  obtain ⟨-, -, -, -, he4⟩ := qo_exp_bounds hK
  obtain ⟨ht, -, -, hq1, hq2, -, -, -, -, -, -, -, hTx, hsafe, hexact, hbit⟩ :=
    qoPreHead_spec hd hK hw
  set q := 2 ^ (2 * w)
  have hq4 : 4 ≤ q :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hq2_ge : 4 ≤ (2 ^ (2 * w)) ^ (K ^ 2) := le_trans hq4 (Nat.le_self_pow (by positivity) q)
  have hq2_bl : bitLen ((2 ^ (2 * w)) ^ (K ^ 2)) ≤ 2 * w * (4 * K ^ 3) :=
    bitLen_two_pow_mul_sq_le (by decide) hw1 he4
  obtain ⟨hM, hsd, hex, hbl⟩ :=
    divSubOne_call_spec 2 qoPreHead (rT := 69) (rD := 8) (by decide) (by decide) hTx hq2
      (le_trans (by decide) hq2_ge) (by decide) hq2_bl
      ⟨hsafe, hexact, hbit.trans_eq (mul_two_four_eq_eight w K).symm⟩
  exact ⟨run_call_old_val (by decide) ht, run_call_old_val (by decide) hq1,
    run_call_old_val (by decide) hq2, hM.trans (packedQO_def d K w).symm, hsd, hex,
    hbl.trans_eq (mul_two_four_eq_eight w K)⟩

/-- Correctness, safety, exactness, and `bitLen` bound for `qtPreProg`. -/
theorem qtPreProg_spec {d K w : ℕ} (hd : 2 ≤ d) (hK : 3 ≤ K) (hw : d ^ 2 * K ^ 4 ≤ 2 ^ w) :
    qtPreProg.run ![d, K, w] ⟨3, by decide⟩ = K - 1 ∧
      qtPreProg.run ![d, K, w] ⟨85, by decide⟩ = packedQO d K w ∧
      qtPreProg.run ![d, K, w] ⟨86, by decide⟩ = packedQTY d K w ∧
      qtPreProg.SafeDiv ![d, K, w] ∧ qtPreProg.ExactSub ![d, K, w] ∧
      bitLen (qtPreProg.maxStepVal ![d, K, w]) ≤ 8 * w * K ^ 3 := by
  have hw1 := one_le_w_of_sq_hyp hd hK hw
  obtain ⟨-, -, -, he3, he4⟩ := qo_exp_bounds hK
  obtain ⟨ht, hP, hPm, -, hq2, hU0, hU2, hU4, hV0, hV2, hV4, hd2, hTx, hsafe, hexact, hbit⟩ :=
    qoPreHead_spec hd hK hw
  set inp : Fin 3 → ℕ := ![d, K, w]; set q := 2 ^ (2 * w); set Q := q ^ (K + K ^ 2)
  set p1 := qoPreHead.call squaredPackProg ![.reg 0, .reg 55, .reg 4, .reg 5, .reg 37, .reg 42,
    .reg 54, .reg 15, .reg 20, .reg 32]
  have hq4 : 4 ≤ q :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hQ4 : 4 ≤ Q := le_trans hq4 (Nat.le_self_pow (by nlinarith) q)
  have hq2_ge : 4 ≤ (2 ^ (2 * w)) ^ (K ^ 2) := le_trans hq4 (Nat.le_self_pow (by positivity) q)
  have hpack_bl := bitLen_packedQTY_le hd hK hw
  rw [packedQTY_def] at hpack_bl
  obtain ⟨hTy, hsd1, hex1, hbl1⟩ :=
    squaredPack_call_spec qoPreHead d K w q Q (K ^ 3) (4 * K ^ 3)
      (rd2 := 55) (rP := 4) (rPm := 5) (rU0 := 37) (rU2 := 42)
      (rU4 := 54) (rV0 := 15) (rV2 := 20) (rV4 := 32) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hd (by omega) hw (le_trans (by decide) hq4) (le_trans (by decide) hQ4)
      hd2 hP hPm hV0 hV2 hV4 hU0 hU2 hU4
      (le_trans (by decide) hq2_ge) hpack_bl he3
      ⟨hsafe, hexact, hbit.trans_eq (mul_two_four_eq_eight w K).symm⟩
  have hbl1' : bitLen (p1.maxStepVal inp) ≤ 8 * w * K ^ 3 :=
    hbl1.trans_eq (mul_two_four_eq_eight w K)
  have hTy_bl :
      bitLen (cellPacking K q Q (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2))) ≤
        8 * w * K ^ 3 :=
    (bitLen_le_bitLen (le_maxStepVal_of_run p1 inp (r := 83) (by decide) (by decide) hTy)).trans
      hbl1'
  have hTx_bl :
      bitLen (cellPacking K Q q (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2))) ≤
        8 * w * K ^ 3 :=
    (bitLen_le_bitLen (le_maxStepVal_of_run qoPreHead inp
      (r := 69) (by decide) (by decide) hTx)).trans hbit
  have hq2_bl : bitLen ((2 ^ (2 * w)) ^ (K ^ 2)) ≤ 8 * w * K ^ 3 :=
    (bitLen_two_pow_mul_sq_le (by decide) hw1 he4).trans_eq (mul_two_four_eq_eight w K)
  have hTx1 : p1.run inp ⟨69, by decide⟩ =
      cellPacking K Q q (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) :=
    run_call_old_val (by decide) hTx
  have hq2_1 : p1.run inp ⟨8, by decide⟩ = (2 ^ (2 * w)) ^ (K ^ 2) :=
    run_call_old_val (by decide) hq2
  have hwd := wire3_eq hTx1 hTy hq2_1
  obtain ⟨hd_rx, hd_ry, hd_s, hd_e, hd_m⟩ :=
    divSubOnePairProg_spec
      (Tx := cellPacking K Q q (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)))
      (Ty := cellPacking K q Q (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)))
      (D := (2 ^ (2 * w)) ^ (K ^ 2)) (le_trans (by decide) hq2_ge)
  have hs2 := call_chain p1 divSubOnePairProg ![.reg 69, .reg 83, .reg 8] inp _ hwd
    ⟨hsd1, hex1, hbl1'⟩
    ⟨hd_s, hd_e, (bitLen_le_bitLen hd_m).trans (by
      rw [bitLen_max, bitLen_max]; exact max_le (max_le hTx_bl hTy_bl) hq2_bl)⟩
  have ht1 : p1.run inp ⟨3, by decide⟩ = K - 1 := run_call_old_val (by decide) ht
  exact ⟨run_call_old_val (by decide) ht1,
    (run_call_new_val hwd (j := 1) (by decide) rfl hd_rx).trans (packedQO_def d K w).symm,
    (run_call_new_val hwd (j := 2) (by decide) rfl hd_ry).trans (packedQTY_def d K w).symm,
    hs2.1, hs2.2.1, hs2.2.2⟩

end Papers.arxiv_2609_28649.SLP
