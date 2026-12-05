module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_28649.ArithSLP
public import Papers.arxiv_2609_28649.ArithmeticIdentities
public import Papers.arxiv_2609_28649.Counting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2609_28649.Reconstruction

/-!
# Packing, Base, Extraction, and Hua Parameter Subroutines

Formalizes the arithmetic straight-line program subroutines over `ℕ` as concrete `ArithSLP k m`
terms with exact operation counts, output evaluations, `SafeDiv`, `ExactSub`, and `maxStepVal` /
`bitLen` bounds.

## Main declarations

- **Cell-packing**: `signedPackProg` (`ArithSLP 7 8`), `squaredPackProg` (`ArithSLP 10 14`),
  verified against `signedPacking_eq_moments`, `squaredPacking_eq_moments`, and
  `cellPacking` (`signedDigit`, `pellResidual`).
- **Base construction**: `basesC3Prog`, `basesC2Prog` (`ArithSLP 2 10`), `basesO3Prog`,
  `basesO2Prog` (`ArithSLP 2 7`).
- **Coordinate extraction**: `sigmaProg` (`ArithSLP 2 3`), `extractCProg` (`ArithSLP 4 10`),
  `extractCGivenCProg` (`ArithSLP 5 9`), `extractCRestProg` (`ArithSLP 5 5`), `extractOProg`
  (`ArithSLP 4 5`), `extractOGivenSigmaProg` (`ArithSLP 3 2`).
- **Hua parameters**: `huaRootProg` (`ArithSLP 1 8`, `4 ^ d / Nat.choose (2 * d) d`),
  `huaBoxProg` (`ArithSLP 2 2`, `(32 * d) ^ r`).

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- `\label{sec:packing-formulas}` (lines 765–809): `signedPackProg`, `squaredPackProg`.
- `\label{sec:sc}`, `\label{sec:so}` (lines 835–966): `bases*`, `sigmaProg`, `extractCProg`,
  `extractOProg`.
- `\label{sec:parameters}`, `\label{sec:expanded-size}` (lines 1254–1482): `extractCGivenCProg`,
  `extractCRestProg`, `extractOGivenSigmaProg`, `huaRootProg`, `huaBoxProg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

private lemma one_le_momentSum_zero (Q K : ℕ) : 1 ≤ momentSum 0 Q (K - 1) := by
  rw [momentSum_def]
  have hmem : 0 ∈ Finset.range (K - 1 + 1) := Finset.mem_range.mpr (by omega)
  exact le_trans (by simp)
    (Finset.single_le_sum (f := fun j ↦ j ^ 0 * Q ^ j) (fun _ _ ↦ Nat.zero_le _) hmem)

private lemma momentSum_le_K_pow (e Q : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    momentSum e Q (K - 1) ≤ K ^ e * momentSum 0 Q (K - 1) :=
  (momentSum_le_pow_mul_zero e Q (K - 1)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) e))

private lemma sub_one_le_pow_add {k q e : ℕ} (hq : 4 ≤ q) (he : k ≤ e) : k - 1 ≤ q ^ e := by
  have := Nat.lt_two_pow_self (n := k)
  have := Nat.pow_le_pow_left (by omega : 2 ≤ q) k
  have := Nat.pow_le_pow_right (by omega : 1 ≤ q) he
  omega

private lemma le_maxStepVal_at {k m : ℕ} (prog : ArithSLP k m) (inp : Fin k → ℕ)
    (j : Fin m) {r : ℕ} (hr : r = k + j.1) {v : ℕ}
    (hv : prog.run inp ⟨r, by omega⟩ = v) : v ≤ prog.maxStepVal inp := by
  subst hr; exact hv ▸ prog.le_maxStepVal_run inp j

/-! ### Cell-packing subroutines -/

/-- Signed cell packing (`8` operations) on `(d, P, P_-, U_0, U_2, V_0, V_2)`; output in `14`. -/
def signedPackProg : ArithSLP 7 8 :=
  ArithSLP.nil
    |>.step .add (.reg 1) (.const 2) |>.step .mul (.reg 7) (.reg 3)
    |>.step .tsub (.reg 8) (.reg 4) |>.step .mul (.reg 5) (.reg 9)
    |>.step .mul (.reg 0) (.reg 6) |>.step .mul (.reg 3) (.reg 11)
    |>.step .add (.reg 10) (.reg 12) |>.step .mul (.reg 2) (.reg 13)

/-- Output evaluation of `signedPackProg` at register `14`. -/
theorem signedPackProg_run (inp : Fin 7 → ℕ) :
    signedPackProg.run inp ⟨14, by omega⟩ =
      inp 2 * (inp 5 * ((inp 1 + 2) * inp 3 - inp 4) + inp 3 * (inp 0 * inp 6)) := by
  simp [signedPackProg, ArithSLP.run_snoc_apply]

/-- Verifies `signedPackProg` against `signedPacking_eq_moments`. -/
theorem signedPackProg_eq_moments {K w : ℕ} (d Qx Qy : ℕ) (hK : 1 ≤ K)
    (hP : (K - 1) ^ 2 < 2 ^ w) (inp : Fin 7 → ℕ) (h0 : inp 0 = d) (h1 : inp 1 = 2 ^ w)
    (h2 : inp 2 = 2 ^ w - 1) (h3 : inp 3 = momentSum 0 Qx (K - 1))
    (h4 : inp 4 = momentSum 2 Qx (K - 1)) (h5 : inp 5 = momentSum 0 Qy (K - 1))
    (h6 : inp 6 = momentSum 2 Qy (K - 1)) :
    signedPackProg.run inp ⟨14, by omega⟩ =
      ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, Qx ^ x * Qy ^ y *
        (((2 ^ w : ℤ) - 1) *
          ((2 ^ w : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2))).toNat := by
  rw [signedPackProg_run, h0, h1, h2, h3, h4, h5, h6]
  exact (signedPacking_eq_moments d Qx Qy hK hP).2.symm

/-- Verifies `signedPackProg` against `cellPacking` with `signedDigit` and `pellResidual`. -/
theorem signedPackProg_eq_cellPacking {K w : ℕ} (d Qx Qy : ℕ) (hK : 1 ≤ K)
    (hP : (K - 1) ^ 2 < 2 ^ w) (inp : Fin 7 → ℕ) (h0 : inp 0 = d) (h1 : inp 1 = 2 ^ w)
    (h2 : inp 2 = 2 ^ w - 1) (h3 : inp 3 = momentSum 0 Qx (K - 1))
    (h4 : inp 4 = momentSum 2 Qx (K - 1)) (h5 : inp 5 = momentSum 0 Qy (K - 1))
    (h6 : inp 6 = momentSum 2 Qy (K - 1)) :
    signedPackProg.run inp ⟨14, by omega⟩ =
      cellPacking K Qx Qy (fun x y ↦ signedDigit w (pellResidual d x y)) := by
  rw [signedPackProg_eq_moments d Qx Qy hK hP inp h0 h1 h2 h3 h4 h5 h6, cellPacking_def]
  simp_rw [signedDigit_def, pellResidual_def]

/-- `signedPackProg` satisfies `SafeDiv`. -/
theorem signedPackProg_safeDiv (inp : Fin 7 → ℕ) : signedPackProg.SafeDiv inp := by
  simp [signedPackProg]

/-- `signedPackProg` satisfies `ExactSub` if and only if `U_2 ≤ (P + 2) * U_0`. -/
theorem signedPackProg_exactSub_iff (inp : Fin 7 → ℕ) :
    signedPackProg.ExactSub inp ↔ inp 4 ≤ (inp 1 + 2) * inp 3 := by
  simp [signedPackProg, ArithSLP.run_snoc_apply]

/-- `signedPackProg` satisfies `ExactSub` on moment-sum inputs for `1 ≤ K`, `(K - 1)^2 < 2^w`. -/
theorem signedPackProg_exactSub_moments {K w Qx : ℕ} (hK : 1 ≤ K) (hP : (K - 1) ^ 2 < 2 ^ w)
    (inp : Fin 7 → ℕ) (h1 : inp 1 = 2 ^ w) (h3 : inp 3 = momentSum 0 Qx (K - 1))
    (h4 : inp 4 = momentSum 2 Qx (K - 1)) : signedPackProg.ExactSub inp := by
  rw [signedPackProg_exactSub_iff, h1, h3, h4]
  exact (signedPacking_eq_moments 0 Qx 0 hK hP).1

private lemma signedPackProg_steps (inp : Fin 7 → ℕ) :
    let t1 := (inp 1 + 2) * inp 3; let t2 := t1 - inp 4; let t3 := inp 5 * t2
    let t4 := inp 3 * (inp 0 * inp 6)
    signedPackProg.run inp ⟨7, by omega⟩ = inp 1 + 2 ∧ signedPackProg.run inp ⟨8, by omega⟩ = t1 ∧
      signedPackProg.run inp ⟨9, by omega⟩ = t2 ∧ signedPackProg.run inp ⟨10, by omega⟩ = t3 ∧
      signedPackProg.run inp ⟨11, by omega⟩ = inp 0 * inp 6 ∧
      signedPackProg.run inp ⟨12, by omega⟩ = t4 ∧ signedPackProg.run inp ⟨13, by omega⟩ = t3 + t4 ∧
      signedPackProg.run inp ⟨14, by omega⟩ = inp 2 * (t3 + t4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [signedPackProg, ArithSLP.run_snoc_apply]

/-- When `1 ≤ P_-` and `1 ≤ U_0`, `signedPackProg.maxStepVal inp = max ((P + 2) * U_0) out`. -/
theorem signedPackProg_maxStepVal_eq (inp : Fin 7 → ℕ) (hPm : 1 ≤ inp 2) (hU0 : 1 ≤ inp 3) :
    signedPackProg.maxStepVal inp =
      max ((inp 1 + 2) * inp 3) (signedPackProg.run inp ⟨14, by omega⟩) := by
  rcases signedPackProg_steps inp with ⟨h7, h8, h9, h10, h11, h12, h13, h14⟩
  rw [signedPackProg_run]
  refine le_antisymm ?_ (max_le (le_maxStepVal_at _ inp ⟨1, by omega⟩ rfl h8)
    (le_maxStepVal_at _ inp ⟨7, by omega⟩ rfl h14))
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  all_goals first
    | (rw [h7]; exact le_trans (Nat.le_mul_of_pos_right _ hU0) (le_max_left _ _))
    | (rw [h8]; exact le_max_left _ _) | (rw [h14]; exact le_max_right _ _)
    | (rw [h9]; exact le_trans (Nat.sub_le _ _) (le_max_left _ _))
    | (rw [h10]; exact le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_mul_of_pos_left _ hPm) (le_max_right _ _)))
    | (rw [h11]; exact le_trans (Nat.le_mul_of_pos_left _ hU0) (le_trans (Nat.le_add_left _ _)
        (le_trans (Nat.le_mul_of_pos_left _ hPm) (le_max_right _ _))))
    | (rw [h12]; exact le_trans (Nat.le_add_left _ _)
        (le_trans (Nat.le_mul_of_pos_left _ hPm) (le_max_right _ _)))
    | (rw [h13]; exact le_trans (Nat.le_mul_of_pos_left _ hPm) (le_max_right _ _))

/-- Upper bound on every step of `signedPackProg` when `1 ≤ P`, `P_- ≤ P`, `1 ≤ U_0`, `1 ≤ V_0`. -/
theorem signedPackProg_maxStepVal_le (inp : Fin 7 → ℕ) (hP : 1 ≤ inp 1) (hPm : inp 2 ≤ inp 1)
    (hU0 : 1 ≤ inp 3) (hV0 : 1 ≤ inp 5) :
    signedPackProg.maxStepVal inp ≤
      inp 1 * (inp 5 * ((inp 1 + 2) * inp 3) + inp 3 * (inp 0 * inp 6)) := by
  rcases signedPackProg_steps inp with ⟨h7, h8, h9, h10, h11, h12, h13, h14⟩
  rw [ArithSLP.maxStepVal_le_iff]
  set B := inp 1 * (inp 5 * ((inp 1 + 2) * inp 3) + inp 3 * (inp 0 * inp 6))
  have ht1 : (inp 1 + 2) * inp 3 ≤ B := le_trans (Nat.le_mul_of_pos_left _ hV0)
    (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hP))
  have ht4 : inp 3 * (inp 0 * inp 6) ≤ B :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hP)
  intro j; fin_cases j <;> dsimp only
  all_goals first
    | (rw [h7]; exact le_trans (Nat.le_mul_of_pos_right _ hU0) ht1)
    | (rw [h8]; exact ht1) | (rw [h12]; exact ht4) | (rw [h9]; exact le_trans (Nat.sub_le _ _) ht1)
    | (rw [h10]; exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hP)))
    | (rw [h11]; exact le_trans (Nat.le_mul_of_pos_left _ hU0) ht4)
    | (rw [h13]; exact le_trans (add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) le_rfl)
        (Nat.le_mul_of_pos_left _ hP))
    | (rw [h14]; exact Nat.mul_le_mul hPm
        (add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) le_rfl))

/-- When `1 ≤ P_-`, `1 ≤ U_0`, and `(P + 2) * U_0 ≤ out`, `signedPackProg.maxStepVal = out`. -/
theorem signedPackProg_maxStepVal_eq_out (inp : Fin 7 → ℕ) (hPm : 1 ≤ inp 2) (hU0 : 1 ≤ inp 3)
    (hout : (inp 1 + 2) * inp 3 ≤ signedPackProg.run inp ⟨14, by omega⟩) :
    signedPackProg.maxStepVal inp = signedPackProg.run inp ⟨14, by omega⟩ := by
  rw [signedPackProg_maxStepVal_eq inp hPm hU0, max_eq_right hout]

/-- On moment-sum inputs (`1 ≤ K`, `1 ≤ w`, `(K - 1)^2 < 2^w`, `1 ≤ Qy`), `maxStepVal = out`. -/
theorem signedPackProg_maxStepVal_moments {K w : ℕ} (d Qx Qy : ℕ) (hK : 1 ≤ K) (hw : 1 ≤ w)
    (hP : (K - 1) ^ 2 < 2 ^ w) (hQy : 1 ≤ Qy) (inp : Fin 7 → ℕ) (h0 : inp 0 = d)
    (h1 : inp 1 = 2 ^ w) (h2 : inp 2 = 2 ^ w - 1) (h3 : inp 3 = momentSum 0 Qx (K - 1))
    (h4 : inp 4 = momentSum 2 Qx (K - 1)) (h5 : inp 5 = momentSum 0 Qy (K - 1))
    (h6 : inp 6 = momentSum 2 Qy (K - 1)) :
    signedPackProg.maxStepVal inp = signedPackProg.run inp ⟨14, by omega⟩ := by
  have h2w : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw)
  refine signedPackProg_maxStepVal_eq_out inp (by omega) (h3 ▸ one_le_momentSum_zero Qx K) ?_
  rw [signedPackProg_run, h0, h1, h2, h3, h4, h5, h6]
  set P := 2 ^ w; set U0 := momentSum 0 Qx (K - 1); set U2 := momentSum 2 Qx (K - 1)
  set V0 := momentSum 0 Qy (K - 1); set V2 := momentSum 2 Qy (K - 1)
  rcases eq_or_lt_of_le hK with rfl | hK2
  · have hU2 : U2 = 0 := by simp [U2, momentSum_def]
    rw [hU2, Nat.sub_zero]
    exact le_trans (Nat.le_mul_of_pos_left _ (one_le_momentSum_zero Qy 1))
      (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ P - 1)))
  · have hV0 : 2 ≤ V0 := by
      have h01 : ∑ j ∈ Finset.range 2, j ^ 0 * Qy ^ j ≤ momentSum 0 Qy (K - 1) := by
        rw [momentSum_def]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, one_mul, pow_one] at h01; omega
    have hU2 : U2 ≤ (K - 1) ^ 2 * U0 := momentSum_le_pow_mul_zero 2 Qx (K - 1)
    have hmul := Nat.mul_le_mul_right U0 (by omega : (K - 1) ^ 2 + 3 ≤ P + 2)
    rw [Nat.add_mul] at hmul
    have hmulV : 6 * U0 ≤ V0 * ((P + 2) * U0 - U2) := by
      have := Nat.mul_le_mul hV0 (by omega : 3 * U0 ≤ (P + 2) * U0 - U2); omega
    have h6U0 : (P + 2) * U0 ≤ (P - 1) * (6 * U0) := by
      nlinarith [Nat.mul_le_mul_right U0 (by omega : P + 2 ≤ 6 * (P - 1))]
    exact le_trans h6U0 (Nat.mul_le_mul_left _ (le_trans hmulV (Nat.le_add_right _ _)))

/-- Squared cell packing (`14` operations) on `(d, d_2, P, P_-, U_0, U_2, U_4, V_0, V_2, V_4)`. -/
def squaredPackProg : ArithSLP 10 14 :=
  ArithSLP.nil
    |>.step .mul (.reg 0) (.reg 8) |>.step .mul (.reg 2) (.reg 4)
    |>.step .tsub (.reg 11) (.reg 6) |>.step .mul (.reg 7) (.reg 12)
    |>.step .mul (.const 2) (.reg 5) |>.step .add (.reg 7) (.reg 10)
    |>.step .mul (.reg 14) (.reg 15) |>.step .add (.reg 13) (.reg 16)
    |>.step .mul (.const 2) (.reg 10) |>.step .mul (.reg 1) (.reg 9)
    |>.step .add (.reg 18) (.reg 19) |>.step .mul (.reg 4) (.reg 20)
    |>.step .tsub (.reg 17) (.reg 21) |>.step .mul (.reg 3) (.reg 22)

/-- Output evaluation of `squaredPackProg` at register `23`. -/
theorem squaredPackProg_run (inp : Fin 10 → ℕ) :
    squaredPackProg.run inp ⟨23, by omega⟩ =
      inp 3 * ((inp 7 * (inp 2 * inp 4 - inp 6) +
        2 * inp 5 * (inp 7 + inp 0 * inp 8)) -
        inp 4 * (2 * (inp 0 * inp 8) + inp 1 * inp 9)) := by
  simp [squaredPackProg, ArithSLP.run_snoc_apply]

/-- Verifies `squaredPackProg` against `squaredPacking_eq_moments`. -/
theorem squaredPackProg_eq_moments {K d w : ℕ} (Qx Qy : ℕ) (hK : 1 ≤ K) (hd : 1 ≤ d)
    (hP : d ^ 2 * K ^ 4 ≤ 2 ^ w) (inp : Fin 10 → ℕ) (h0 : inp 0 = d) (h1 : inp 1 = d ^ 2)
    (h2 : inp 2 = 2 ^ w) (h3 : inp 3 = 2 ^ w - 1) (h4 : inp 4 = momentSum 0 Qx (K - 1))
    (h5 : inp 5 = momentSum 2 Qx (K - 1)) (h6 : inp 6 = momentSum 4 Qx (K - 1))
    (h7 : inp 7 = momentSum 0 Qy (K - 1)) (h8 : inp 8 = momentSum 2 Qy (K - 1))
    (h9 : inp 9 = momentSum 4 Qy (K - 1)) :
    squaredPackProg.run inp ⟨23, by omega⟩ =
      ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, Qx ^ x * Qy ^ y *
        (((2 ^ w : ℤ) - 1) *
          ((2 ^ w : ℤ) + 1 - ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2)).toNat := by
  rw [squaredPackProg_run, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  exact (squaredPacking_eq_moments Qx Qy hK hd hP).2.2.symm

/-- Verifies `squaredPackProg` against `cellPacking` with `signedDigit` and `pellResidual ^ 2`. -/
theorem squaredPackProg_eq_cellPacking {K d w : ℕ} (Qx Qy : ℕ) (hK : 1 ≤ K) (hd : 1 ≤ d)
    (hP : d ^ 2 * K ^ 4 ≤ 2 ^ w) (inp : Fin 10 → ℕ) (h0 : inp 0 = d) (h1 : inp 1 = d ^ 2)
    (h2 : inp 2 = 2 ^ w) (h3 : inp 3 = 2 ^ w - 1) (h4 : inp 4 = momentSum 0 Qx (K - 1))
    (h5 : inp 5 = momentSum 2 Qx (K - 1)) (h6 : inp 6 = momentSum 4 Qx (K - 1))
    (h7 : inp 7 = momentSum 0 Qy (K - 1)) (h8 : inp 8 = momentSum 2 Qy (K - 1))
    (h9 : inp 9 = momentSum 4 Qy (K - 1)) :
    squaredPackProg.run inp ⟨23, by omega⟩ =
      cellPacking K Qx Qy (fun x y ↦ signedDigit w ((pellResidual d x y) ^ 2)) := by
  rw [squaredPackProg_eq_moments Qx Qy hK hd hP inp h0 h1 h2 h3 h4 h5 h6 h7 h8 h9, cellPacking_def]
  simp_rw [signedDigit_def, pellResidual_def]

/-- `squaredPackProg` satisfies `SafeDiv`. -/
theorem squaredPackProg_safeDiv (inp : Fin 10 → ℕ) : squaredPackProg.SafeDiv inp := by
  simp [squaredPackProg]

/-- `squaredPackProg` satisfies `ExactSub` iff `U_4 ≤ P * U_0` and `rhs ≤ lhs`. -/
theorem squaredPackProg_exactSub_iff (inp : Fin 10 → ℕ) :
    squaredPackProg.ExactSub inp ↔
      inp 6 ≤ inp 2 * inp 4 ∧
        inp 4 * (2 * (inp 0 * inp 8) + inp 1 * inp 9) ≤
          inp 7 * (inp 2 * inp 4 - inp 6) + 2 * inp 5 * (inp 7 + inp 0 * inp 8) := by
  simp [squaredPackProg, ArithSLP.run_snoc_apply, and_comm]

/-- `squaredPackProg` satisfies `ExactSub` on moment-sum inputs (`1 ≤ K`, `1 ≤ d`,
`d^2 * K^4 ≤ 2^w`). -/
theorem squaredPackProg_exactSub_moments {K d w : ℕ} (Qx Qy : ℕ) (hK : 1 ≤ K) (hd : 1 ≤ d)
    (hP : d ^ 2 * K ^ 4 ≤ 2 ^ w) (inp : Fin 10 → ℕ) (h0 : inp 0 = d) (h1 : inp 1 = d ^ 2)
    (h2 : inp 2 = 2 ^ w) (h4 : inp 4 = momentSum 0 Qx (K - 1))
    (h5 : inp 5 = momentSum 2 Qx (K - 1)) (h6 : inp 6 = momentSum 4 Qx (K - 1))
    (h7 : inp 7 = momentSum 0 Qy (K - 1)) (h8 : inp 8 = momentSum 2 Qy (K - 1))
    (h9 : inp 9 = momentSum 4 Qy (K - 1)) : squaredPackProg.ExactSub inp := by
  rw [squaredPackProg_exactSub_iff, h0, h1, h2, h4, h5, h6, h7, h8, h9]
  have hm := squaredPacking_eq_moments Qx Qy hK hd hP; exact ⟨hm.1, hm.2.1⟩

private lemma squaredPack_lt13_aux (inp : Fin 10 → ℕ) (hP : 1 ≤ inp 2)
    (hU0 : 1 ≤ inp 4) (hV0 : 1 ≤ inp 7) {j : Fin 14} (hj : j.1 < 13)
    (h10 : squaredPackProg.run inp ⟨10, by omega⟩ = inp 0 * inp 8)
    (h11 : squaredPackProg.run inp ⟨11, by omega⟩ = inp 2 * inp 4)
    (h12 : squaredPackProg.run inp ⟨12, by omega⟩ = inp 2 * inp 4 - inp 6)
    (h13 : squaredPackProg.run inp ⟨13, by omega⟩ = inp 7 * (inp 2 * inp 4 - inp 6))
    (h14 : squaredPackProg.run inp ⟨14, by omega⟩ = 2 * inp 5)
    (h15 : squaredPackProg.run inp ⟨15, by omega⟩ = inp 7 + inp 0 * inp 8)
    (h16 : squaredPackProg.run inp ⟨16, by omega⟩ = 2 * inp 5 * (inp 7 + inp 0 * inp 8))
    (h17 : squaredPackProg.run inp ⟨17, by omega⟩ =
      inp 7 * (inp 2 * inp 4 - inp 6) + 2 * inp 5 * (inp 7 + inp 0 * inp 8))
    (h18 : squaredPackProg.run inp ⟨18, by omega⟩ = 2 * (inp 0 * inp 8))
    (h19 : squaredPackProg.run inp ⟨19, by omega⟩ = inp 1 * inp 9)
    (h20 : squaredPackProg.run inp ⟨20, by omega⟩ = 2 * (inp 0 * inp 8) + inp 1 * inp 9)
    (h21 : squaredPackProg.run inp ⟨21, by omega⟩ = inp 4 * (2 * (inp 0 * inp 8) + inp 1 * inp 9))
    (h22 : squaredPackProg.run inp ⟨22, by omega⟩ =
      (inp 7 * (inp 2 * inp 4 - inp 6) + 2 * inp 5 * (inp 7 + inp 0 * inp 8)) -
        inp 4 * (2 * (inp 0 * inp 8) + inp 1 * inp 9)) :
    squaredPackProg.run inp ⟨10 + j.1, by omega⟩ ≤
      inp 7 * (inp 2 * inp 4) + 2 * inp 5 * (inp 7 + inp 0 * inp 8) +
        inp 4 * (2 * (inp 0 * inp 8) + inp 1 * inp 9) := by
  set L := inp 7 * (inp 2 * inp 4) + 2 * inp 5 * (inp 7 + inp 0 * inp 8)
  set R := inp 4 * (2 * (inp 0 * inp 8) + inp 1 * inp 9)
  have hPU0 : inp 2 * inp 4 ≤ L := le_trans (Nat.le_mul_of_pos_left _ hV0) (Nat.le_add_right _ _)
  have hD2 : inp 0 * inp 8 ≤ R := le_trans (by omega) (Nat.le_mul_of_pos_left _ hU0)
  have hlhs : inp 7 * (inp 2 * inp 4 - inp 6) + 2 * inp 5 * (inp 7 + inp 0 * inp 8) ≤ L :=
    add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) le_rfl
  fin_cases j <;> dsimp only at hj ⊢
  all_goals first
    | omega | (rw [h21]; exact Nat.le_add_left _ _)
    | (rw [h10]; exact le_trans hD2 (Nat.le_add_left _ _))
    | (rw [h11]; exact le_trans hPU0 (Nat.le_add_right _ _))
    | (rw [h12]; exact le_trans (Nat.sub_le _ _) (le_trans hPU0 (Nat.le_add_right _ _)))
    | (rw [h13]; exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    | (rw [h14]; exact le_trans (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ inp 7 + inp 0 * inp 8))
        (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
    | (rw [h15]; exact add_le_add
        (le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hP hU0)) (Nat.le_add_right _ _)) hD2)
    | (rw [h16]; exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    | (rw [h17]; exact le_trans hlhs (Nat.le_add_right _ _))
    | (rw [h18]; exact le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_mul_of_pos_left _ hU0) (Nat.le_add_left _ _)))
    | (rw [h19]; exact le_trans (Nat.le_add_left _ _)
        (le_trans (Nat.le_mul_of_pos_left _ hU0) (Nat.le_add_left _ _)))
    | (rw [h20]; exact le_trans (Nat.le_mul_of_pos_left _ hU0) (Nat.le_add_left _ _))
    | (rw [h22]; exact le_trans (Nat.sub_le _ _) (le_trans hlhs (Nat.le_add_right _ _)))

/-- Upper bound on every step of `squaredPackProg` when `1 ≤ P`, `P_- ≤ P`, `1 ≤ U_0`, `1 ≤ V_0`. -/
theorem squaredPackProg_maxStepVal_le (inp : Fin 10 → ℕ) (hP : 1 ≤ inp 2) (hPm : inp 3 ≤ inp 2)
    (hU0 : 1 ≤ inp 4) (hV0 : 1 ≤ inp 7) :
    squaredPackProg.maxStepVal inp ≤
      inp 2 * (inp 7 * (inp 2 * inp 4) + 2 * inp 5 * (inp 7 + inp 0 * inp 8) +
        inp 4 * (2 * (inp 0 * inp 8) + inp 1 * inp 9)) := by
  rw [ArithSLP.maxStepVal_le_iff]; intro j
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · rw [show (⟨10 + (Fin.last 13).1, by omega⟩ : Fin 24) = ⟨23, by omega⟩ by rfl,
      squaredPackProg_run]
    exact Nat.mul_le_mul hPm (le_trans (Nat.sub_le _ _)
      (le_trans (add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) le_rfl)
        (Nat.le_add_right _ _)))
  · refine le_trans (squaredPack_lt13_aux inp hP hU0 hV0 (j := j₀.castSucc) j₀.isLt
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (Nat.le_mul_of_pos_left _ hP) <;>
      simp [squaredPackProg, ArithSLP.run_snoc_apply]

private lemma momentSum_zero_le_two_mul_pow {Q K : ℕ} (hQ : 2 ≤ Q) (hK : 1 ≤ K) :
    momentSum 0 Q (K - 1) ≤ 2 * Q ^ (K - 1) := by
  have hint := momentSum_zero_mul_int Q hK
  have hpow : (Q : ℤ) ^ K = (Q : ℤ) * (Q : ℤ) ^ (K - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hK]
  have : (0 : ℤ) ≤ (Q : ℤ) ^ (K - 1) := by positivity
  exact_mod_cast le_of_lt (lt_of_mul_lt_mul_left (by nlinarith :
    ((Q : ℤ) - 1) * (momentSum 0 Q (K - 1) : ℤ) < ((Q : ℤ) - 1) * (2 * (Q : ℤ) ^ (K - 1)))
    (by omega))

private lemma squaredPack_corner_arith {d K P : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K)
    (hP : d ^ 2 * K ^ 4 ≤ P) :
    (((K - 1 : ℕ) : ℤ) ^ 2 - 1 - (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2) ^ 2 ≤
        ((d - 1 : ℕ) : ℤ) ^ 2 * (K : ℤ) ^ 4 ∧
      (2 * d - 1) * P ≤ d ^ 2 * (P - (d - 1) ^ 2 * K ^ 4) ∧ 16 * d ^ 2 ≤ (2 * d - 1) * (P - 1) := by
  have hK1 : 1 ≤ K := by omega
  have hd1 : 1 ≤ d := by omega
  have hsub_d1 : (d - 1) ^ 2 * K ^ 4 ≤ P :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)) hP
  have hF : (((K - 1 : ℕ) : ℤ) ^ 2 - 1 - (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2) ^ 2 ≤
      ((d - 1 : ℕ) : ℤ) ^ 2 * (K : ℤ) ^ 4 := by
    rw [show ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 by rw [Nat.cast_sub hK1]; norm_num,
      show ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 by rw [Nat.cast_sub hd1]; norm_num]
    have : (d - 1 : ℤ) * (K - 1) ^ 2 + 1 ≤ (d - 1 : ℤ) * K ^ 2 := by
      nlinarith [(by exact_mod_cast hK : (2 : ℤ) ≤ K), (by exact_mod_cast hd : (2 : ℤ) ≤ d)]
    have : (0 : ℤ) ≤ (d - 1 : ℤ) * (K - 1) ^ 2 + 1 := by
      nlinarith [(by exact_mod_cast hK : (2 : ℤ) ≤ K), (by exact_mod_cast hd : (2 : ℤ) ≤ d)]
    nlinarith [show ((K - 1 : ℤ) ^ 2 - 1 - (d : ℤ) * (K - 1 : ℤ) ^ 2) ^ 2 =
      ((d - 1 : ℤ) * (K - 1) ^ 2 + 1) ^ 2 by ring,
      show ((d - 1 : ℕ) : ℤ) ^ 2 = (d - 1 : ℤ) ^ 2 by rw [Nat.cast_sub hd1]; norm_num,
      show ((d - 1 : ℤ) * K ^ 2) ^ 2 = (d - 1 : ℤ) ^ 2 * (K : ℤ) ^ 4 by ring]
  have h1 : (2 * d - 1) * P ≤ d ^ 2 * (P - (d - 1) ^ 2 * K ^ 4) := by
    zify [hsub_d1, hd1, (by omega : 1 ≤ 2 * d)]
    nlinarith [sq_nonneg ((d : ℤ) - 1), (by exact_mod_cast hP : (d : ℤ) ^ 2 * (K : ℤ) ^ 4 ≤ P)]
  have h16 : 16 * d ^ 2 ≤ P :=
    le_trans (by ring_nf; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 4)) hP
  have : 4 ≤ d ^ 2 := by nlinarith
  exact ⟨hF, h1, le_trans (by omega : 16 * d ^ 2 ≤ 3 * (P - 1))
    (Nat.mul_le_mul_right (P - 1) (by omega : 3 ≤ 2 * d - 1))⟩

private lemma squaredPack_LR_le {d K P U0 U2 V0 V2 V4 : ℕ} (hd : 2 ≤ d) (hK : 2 ≤ K)
    (hP : d ^ 2 * K ^ 4 ≤ P) (hU2 : U2 ≤ K ^ 2 * U0) (hV2 : V2 ≤ K ^ 2 * V0)
    (hV4 : V4 ≤ K ^ 4 * V0) :
    V0 * (P * U0) + 2 * U2 * (V0 + d * V2) + U0 * (2 * (d * V2) + d ^ 2 * V4) ≤
      4 * P * U0 * V0 := by
  have hK24 : 4 * K ^ 2 ≤ K ^ 4 :=
    le_trans (Nat.mul_le_mul_right _ (by nlinarith : 4 ≤ K ^ 2)) (by ring_nf; rfl)
  have hdK2 : 4 * (d * K ^ 2) ≤ P :=
    calc 4 * (d * K ^ 2) = d * (4 * K ^ 2) := by ring
      _ ≤ d * K ^ 4 := Nat.mul_le_mul_left d hK24
      _ ≤ d ^ 2 * K ^ 4 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) d)
      _ ≤ P := hP
  have h4K2 : 4 * K ^ 2 ≤ P := by nlinarith
  have hhalfK : 2 * K ^ 2 ≤ P / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hhalfdK : 2 * (d * K ^ 2) ≤ P / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have ht3 : 2 * U2 * (V0 + d * V2) ≤ (P / 2 + P) * (U0 * V0) := by
    have hV : V0 + d * V2 ≤ (1 + d * K ^ 2) * V0 :=
      le_trans (add_le_add le_rfl (Nat.mul_le_mul_left d hV2)) (by ring_nf; rfl)
    have h1 : 2 * U2 * (V0 + d * V2) ≤ 2 * K ^ 2 * (1 + d * K ^ 2) * (U0 * V0) :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hU2) hV) (by ring_nf; rfl)
    have h2 : 2 * K ^ 2 * (d * K ^ 2) ≤ P :=
      calc 2 * K ^ 2 * (d * K ^ 2) = 2 * d * K ^ 4 := by ring
        _ ≤ d ^ 2 * K ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ P := hP
    exact le_trans h1 (Nat.mul_le_mul_right _ (by
      nlinarith [show 2 * K ^ 2 * (1 + d * K ^ 2) = 2 * K ^ 2 + 2 * K ^ 2 * (d * K ^ 2) by ring]))
  have hrhs : U0 * (2 * (d * V2) + d ^ 2 * V4) ≤ (P / 2 + P) * (U0 * V0) := by
    have h2d : 2 * (d * V2) ≤ (P / 2) * V0 :=
      le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hV2))
        (le_trans (by ring_nf; rfl) (Nat.mul_le_mul_right V0 hhalfdK))
    have hd4 : d ^ 2 * V4 ≤ P * V0 :=
      le_trans (Nat.mul_le_mul_left _ hV4) (by ring_nf at hP ⊢; nlinarith)
    calc U0 * (2 * (d * V2) + d ^ 2 * V4) ≤ U0 * ((P / 2 + P) * V0) :=
          Nat.mul_le_mul_left U0 (by rw [add_mul]; exact add_le_add h2d hd4)
      _ = (P / 2 + P) * (U0 * V0) := by ring
  nlinarith [show V0 * (P * U0) = P * (U0 * V0) by ring,
    Nat.mul_le_mul_right (U0 * V0) (by omega : P + (P / 2 + P) + (P / 2 + P) ≤ 4 * P)]

/-- On moment-sum inputs (`2 ≤ d`, `2 ≤ K`, `d^2 * K^4 ≤ 2^w`, `2 ≤ Qx`, `2 ≤ Qy`),
`squaredPackProg.maxStepVal` equals its output register `23`. -/
theorem squaredPackProg_maxStepVal_moments {K d w : ℕ} (Qx Qy : ℕ) (hd : 2 ≤ d) (hK : 2 ≤ K)
    (hP : d ^ 2 * K ^ 4 ≤ 2 ^ w) (hQx : 2 ≤ Qx) (hQy : 2 ≤ Qy) (inp : Fin 10 → ℕ)
    (h0 : inp 0 = d) (h1 : inp 1 = d ^ 2) (h2 : inp 2 = 2 ^ w) (h3 : inp 3 = 2 ^ w - 1)
    (h4 : inp 4 = momentSum 0 Qx (K - 1)) (h5 : inp 5 = momentSum 2 Qx (K - 1))
    (h6 : inp 6 = momentSum 4 Qx (K - 1)) (h7 : inp 7 = momentSum 0 Qy (K - 1))
    (h8 : inp 8 = momentSum 2 Qy (K - 1)) (h9 : inp 9 = momentSum 4 Qy (K - 1)) :
    squaredPackProg.maxStepVal inp = squaredPackProg.run inp ⟨23, by omega⟩ := by
  have hK1 : 1 ≤ K := by omega
  set P := 2 ^ w; set U0 := momentSum 0 Qx (K - 1); set V0 := momentSum 0 Qy (K - 1)
  have hP1 : 1 ≤ P := Nat.one_le_pow w 2 (by omega)
  have hcell_out :=
    squaredPackProg_eq_moments Qx Qy hK1 (by omega) hP inp h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hsub_d1 : (d - 1) ^ 2 * K ^ 4 ≤ P :=
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)) hP
  obtain ⟨hF_sq, hmul_d2, h45⟩ := squaredPack_corner_arith hd hK hP
  have hcorner : Qx ^ (K - 1) * Qy ^ (K - 1) * ((P - 1) * (P - (d - 1) ^ 2 * K ^ 4)) ≤
      squaredPackProg.run inp ⟨23, by omega⟩ := by
    have hmemK : K - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hinner := Finset.single_le_sum (f := fun y ↦ Qx ^ (K - 1) * Qy ^ y * (((2 ^ w : ℤ) - 1) *
        ((2 ^ w : ℤ) + 1 - (((K - 1 : ℕ) : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2)).toNat)
      (fun _ _ ↦ Nat.zero_le _) hmemK
    have houter := Finset.single_le_sum (f := fun x ↦ ∑ y ∈ Finset.range K, Qx ^ x * Qy ^ y *
        (((2 ^ w : ℤ) - 1) * ((2 ^ w : ℤ) + 1 -
          ((x : ℤ) ^ 2 - 1 - (d : ℤ) * (y : ℤ) ^ 2) ^ 2)).toNat)
      (fun _ _ ↦ Nat.zero_le _) hmemK
    have hval_ge : (P - 1) * (P - (d - 1) ^ 2 * K ^ 4) ≤ (((2 ^ w : ℤ) - 1) * ((2 ^ w : ℤ) + 1 -
        (((K - 1 : ℕ) : ℤ) ^ 2 - 1 - (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2) ^ 2)).toNat := by
      have hP1Z : (1 : ℤ) ≤ (2 : ℤ) ^ w := by exact_mod_cast hP1
      have hsubZ : ((d - 1 : ℕ) : ℤ) ^ 2 * (K : ℤ) ^ 4 ≤ (2 : ℤ) ^ w := by exact_mod_cast hsub_d1
      have hnn : 0 ≤ ((2 : ℤ) ^ w - 1) * ((2 : ℤ) ^ w + 1 -
          (((K - 1 : ℕ) : ℤ) ^ 2 - 1 - (d : ℤ) * ((K - 1 : ℕ) : ℤ) ^ 2) ^ 2) :=
        mul_nonneg (by linarith) (by linarith)
      zify [hsub_d1, hP1]; rw [show ((2 ^ w : ℕ) : ℤ) = (2 : ℤ) ^ w by push_cast; rfl,
        Int.toNat_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact le_trans (Nat.mul_le_mul_left _ hval_ge) (le_trans hinner (hcell_out ▸ houter))
  have hUV_le : U0 * V0 ≤ 4 * (Qx ^ (K - 1) * Qy ^ (K - 1)) :=
    le_trans (Nat.mul_le_mul (momentSum_zero_le_two_mul_pow hQx hK1)
      (momentSum_zero_le_two_mul_pow hQy hK1)) (by ring_nf; rfl)
  have hout_ge : 4 * P * U0 * V0 ≤ squaredPackProg.run inp ⟨23, by omega⟩ :=
    Nat.le_of_mul_le_mul_left
      (calc 4 * d ^ 2 * (4 * P * U0 * V0) = (16 * d ^ 2) * P * (U0 * V0) := by ring
        _ ≤ (2 * d - 1) * (P - 1) * P * (4 * (Qx ^ (K - 1) * Qy ^ (K - 1))) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ h45) hUV_le
        _ ≤ 4 * (P - 1) * (Qx ^ (K - 1) * Qy ^ (K - 1) * (d ^ 2 * (P - (d - 1) ^ 2 * K ^ 4))) :=
            le_trans (by ring_nf; rfl) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmul_d2))
        _ ≤ 4 * d ^ 2 * squaredPackProg.run inp ⟨23, by omega⟩ :=
            le_trans (by ring_nf; rfl) (Nat.mul_le_mul_left _ hcorner)) (by positivity)
  have hLR_le := squaredPack_LR_le hd hK hP
    (momentSum_le_K_pow 2 Qx hK1) (momentSum_le_K_pow 2 Qy hK1) (momentSum_le_K_pow 4 Qy hK1)
  refine le_antisymm ?_ (le_maxStepVal_at _ inp ⟨13, by omega⟩ rfl rfl)
  rw [ArithSLP.maxStepVal_le_iff]; intro j
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · rw [show (⟨10 + (Fin.last 13).1, by omega⟩ : Fin 24) = ⟨23, by omega⟩ by rfl]
  · dsimp only [Fin.val_castSucc]
    have hs : squaredPackProg.run inp ⟨10 + j₀.1, by omega⟩ ≤
        inp 7 * (inp 2 * inp 4) + 2 * inp 5 * (inp 7 + inp 0 * inp 8) +
          inp 4 * (2 * (inp 0 * inp 8) + inp 1 * inp 9) := by
      refine squaredPack_lt13_aux inp (h2 ▸ hP1) (h4 ▸ one_le_momentSum_zero Qx K)
        (h7 ▸ one_le_momentSum_zero Qy K) (j := j₀.castSucc) j₀.isLt
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [squaredPackProg, ArithSLP.run_snoc_apply]
    rw [h0, h1, h2, h4, h5, h7, h8, h9] at hs; exact le_trans hs (le_trans hLR_le hout_ge)

/-! ### Base-construction subroutines -/

/-- Combined-weight base-`2 ^ (3 * w)` subroutine (`10` ops) returning
`(t, P, P_-, q, q_1, q_2, q_3, Q_x, q3_sq, Q_y)` in registers `2..11`. -/
def basesC3Prog : ArithSLP 2 10 :=
  ArithSLP.nil
    |>.step .tsub (.reg 0) (.const 1) |>.step .pow (.const 2) (.reg 1)
    |>.step .tsub (.reg 3) (.const 1) |>.step .pow (.reg 3) (.const 3)
    |>.step .pow (.reg 5) (.reg 0) |>.step .pow (.reg 6) (.reg 0)
    |>.step .pow (.reg 7) (.reg 0) |>.step .mul (.reg 6) (.reg 7)
    |>.step .mul (.reg 8) (.reg 8) |>.step .mul (.reg 5) (.reg 10)

/-- Combined-weight base-`2 ^ (2 * w)` subroutine (`10` ops) returning
`(t, P, P_-, q, q_1, q_2, q_3, Q_x, q3_sq, Q_y)` in registers `2..11`. -/
def basesC2Prog : ArithSLP 2 10 :=
  ArithSLP.nil
    |>.step .tsub (.reg 0) (.const 1) |>.step .pow (.const 2) (.reg 1)
    |>.step .tsub (.reg 3) (.const 1) |>.step .mul (.reg 3) (.reg 3)
    |>.step .pow (.reg 5) (.reg 0) |>.step .pow (.reg 6) (.reg 0)
    |>.step .pow (.reg 7) (.reg 0) |>.step .mul (.reg 6) (.reg 7)
    |>.step .mul (.reg 8) (.reg 8) |>.step .mul (.reg 5) (.reg 10)

/-- Single-weight base-`2 ^ (3 * w)` subroutine (`7` ops) returning `(t, P, P_-, q, q_1, q_2, Q)`
in registers `2..8`. -/
def basesO3Prog : ArithSLP 2 7 :=
  ArithSLP.nil
    |>.step .tsub (.reg 0) (.const 1) |>.step .pow (.const 2) (.reg 1)
    |>.step .tsub (.reg 3) (.const 1) |>.step .pow (.reg 3) (.const 3)
    |>.step .pow (.reg 5) (.reg 0) |>.step .pow (.reg 6) (.reg 0)
    |>.step .mul (.reg 6) (.reg 7)

/-- Single-weight base-`2 ^ (2 * w)` subroutine (`7` ops) returning `(t, P, P_-, q, q_1, q_2, Q)`
in registers `2..8`. -/
def basesO2Prog : ArithSLP 2 7 :=
  ArithSLP.nil
    |>.step .tsub (.reg 0) (.const 1) |>.step .pow (.const 2) (.reg 1)
    |>.step .tsub (.reg 3) (.const 1) |>.step .mul (.reg 3) (.reg 3)
    |>.step .pow (.reg 5) (.reg 0) |>.step .pow (.reg 6) (.reg 0)
    |>.step .mul (.reg 6) (.reg 7)

private lemma basesC_run_aux (prog : ArithSLP 2 10) (inp : Fin 2 → ℕ) (q : ℕ)
    (h5 : prog.run inp ⟨5, by omega⟩ = q)
    (h6 : prog.run inp ⟨6, by omega⟩ = prog.run inp ⟨5, by omega⟩ ^ inp 0)
    (h7 : prog.run inp ⟨7, by omega⟩ = prog.run inp ⟨6, by omega⟩ ^ inp 0)
    (h8 : prog.run inp ⟨8, by omega⟩ = prog.run inp ⟨7, by omega⟩ ^ inp 0)
    (h9 : prog.run inp ⟨9, by omega⟩ = prog.run inp ⟨6, by omega⟩ * prog.run inp ⟨7, by omega⟩)
    (h10 : prog.run inp ⟨10, by omega⟩ = prog.run inp ⟨8, by omega⟩ * prog.run inp ⟨8, by omega⟩)
    (h11 : prog.run inp ⟨11, by omega⟩ =
      prog.run inp ⟨5, by omega⟩ * prog.run inp ⟨10, by omega⟩) :
    prog.run inp ⟨5, by omega⟩ = q ∧ prog.run inp ⟨6, by omega⟩ = q ^ inp 0 ∧
      prog.run inp ⟨7, by omega⟩ = q ^ (inp 0 ^ 2) ∧ prog.run inp ⟨8, by omega⟩ = q ^ (inp 0 ^ 3) ∧
      prog.run inp ⟨9, by omega⟩ = q ^ (inp 0 + inp 0 ^ 2) ∧
      prog.run inp ⟨10, by omega⟩ = q ^ (2 * inp 0 ^ 3) ∧
      prog.run inp ⟨11, by omega⟩ = q ^ (1 + 2 * inp 0 ^ 3) := by
  have h6' : prog.run inp ⟨6, by omega⟩ = q ^ inp 0 := by rw [h6, h5]
  have h7' : prog.run inp ⟨7, by omega⟩ = q ^ (inp 0 ^ 2) := by rw [h7, h6', ← pow_mul, sq]
  have h8' : prog.run inp ⟨8, by omega⟩ = q ^ (inp 0 ^ 3) := by
    rw [h8, h7', ← pow_mul, show inp 0 ^ 2 * inp 0 = inp 0 ^ 3 by ring]
  exact ⟨h5, h6', h7', h8', by rw [h9, h6', h7', pow_add],
    by rw [h10, h8', ← pow_add, ← two_mul],
    by rw [h11, h5, h10, h8', ← pow_add, ← two_mul, ← pow_succ', add_comm 1]⟩

/-- Evaluation of all outputs `(t, P, P_-, q, q_1, q_2, q_3, Q_x, q3_sq, Q_y)` of `basesC3Prog`. -/
theorem basesC3Prog_run (inp : Fin 2 → ℕ) :
    let q := 2 ^ (3 * inp 1)
    basesC3Prog.run inp ⟨2, by omega⟩ = inp 0 - 1 ∧ basesC3Prog.run inp ⟨3, by omega⟩ = 2 ^ inp 1 ∧
      basesC3Prog.run inp ⟨4, by omega⟩ = 2 ^ inp 1 - 1 ∧ basesC3Prog.run inp ⟨5, by omega⟩ = q ∧
      basesC3Prog.run inp ⟨6, by omega⟩ = q ^ inp 0 ∧
      basesC3Prog.run inp ⟨7, by omega⟩ = q ^ (inp 0 ^ 2) ∧
      basesC3Prog.run inp ⟨8, by omega⟩ = q ^ (inp 0 ^ 3) ∧
      basesC3Prog.run inp ⟨9, by omega⟩ = q ^ (inp 0 + inp 0 ^ 2) ∧
      basesC3Prog.run inp ⟨10, by omega⟩ = q ^ (2 * inp 0 ^ 3) ∧
      basesC3Prog.run inp ⟨11, by omega⟩ = q ^ (1 + 2 * inp 0 ^ 3) := by
  refine ⟨?_, ?_, ?_, basesC_run_aux basesC3Prog inp _ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [basesC3Prog, ArithSLP.run_snoc_apply, ← pow_mul, mul_comm]

/-- `basesC3Prog` satisfies `SafeDiv`. -/
theorem basesC3Prog_safeDiv (inp : Fin 2 → ℕ) : basesC3Prog.SafeDiv inp := by simp [basesC3Prog]

/-- `basesC3Prog` satisfies `ExactSub` if and only if `1 ≤ K`. -/
theorem basesC3Prog_exactSub_iff (inp : Fin 2 → ℕ) : basesC3Prog.ExactSub inp ↔ 1 ≤ inp 0 := by
  simp [basesC3Prog, ArithSLP.run_snoc_apply, Nat.one_le_pow]

/-- Evaluation of all outputs `(t, P, P_-, q, q_1, q_2, q_3, Q_x, q3_sq, Q_y)` of `basesC2Prog`. -/
theorem basesC2Prog_run (inp : Fin 2 → ℕ) :
    let q := 2 ^ (2 * inp 1)
    basesC2Prog.run inp ⟨2, by omega⟩ = inp 0 - 1 ∧ basesC2Prog.run inp ⟨3, by omega⟩ = 2 ^ inp 1 ∧
      basesC2Prog.run inp ⟨4, by omega⟩ = 2 ^ inp 1 - 1 ∧ basesC2Prog.run inp ⟨5, by omega⟩ = q ∧
      basesC2Prog.run inp ⟨6, by omega⟩ = q ^ inp 0 ∧
      basesC2Prog.run inp ⟨7, by omega⟩ = q ^ (inp 0 ^ 2) ∧
      basesC2Prog.run inp ⟨8, by omega⟩ = q ^ (inp 0 ^ 3) ∧
      basesC2Prog.run inp ⟨9, by omega⟩ = q ^ (inp 0 + inp 0 ^ 2) ∧
      basesC2Prog.run inp ⟨10, by omega⟩ = q ^ (2 * inp 0 ^ 3) ∧
      basesC2Prog.run inp ⟨11, by omega⟩ = q ^ (1 + 2 * inp 0 ^ 3) := by
  refine ⟨?_, ?_, ?_, basesC_run_aux basesC2Prog inp _ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [basesC2Prog, ArithSLP.run_snoc_apply, ← pow_add, two_mul]

/-- `basesC2Prog` satisfies `SafeDiv`. -/
theorem basesC2Prog_safeDiv (inp : Fin 2 → ℕ) : basesC2Prog.SafeDiv inp := by simp [basesC2Prog]

/-- `basesC2Prog` satisfies `ExactSub` if and only if `1 ≤ K`. -/
theorem basesC2Prog_exactSub_iff (inp : Fin 2 → ℕ) : basesC2Prog.ExactSub inp ↔ 1 ≤ inp 0 := by
  simp [basesC2Prog, ArithSLP.run_snoc_apply, Nat.one_le_pow]

private lemma basesC_maxStepVal_from_runs {k q p : ℕ} (prog : ArithSLP 2 10) (inp : Fin 2 → ℕ)
    (hk : 1 ≤ k) (hq : 4 ≤ q) (hp : p ≤ q)
    (hrun : prog.run inp ⟨2, by omega⟩ = k - 1 ∧ prog.run inp ⟨3, by omega⟩ = p ∧
      prog.run inp ⟨4, by omega⟩ = p - 1 ∧ prog.run inp ⟨5, by omega⟩ = q ∧
      prog.run inp ⟨6, by omega⟩ = q ^ k ∧ prog.run inp ⟨7, by omega⟩ = q ^ (k ^ 2) ∧
      prog.run inp ⟨8, by omega⟩ = q ^ (k ^ 3) ∧ prog.run inp ⟨9, by omega⟩ = q ^ (k + k ^ 2) ∧
      prog.run inp ⟨10, by omega⟩ = q ^ (2 * k ^ 3) ∧
      prog.run inp ⟨11, by omega⟩ = q ^ (1 + 2 * k ^ 3)) :
    prog.maxStepVal inp = q ^ (1 + 2 * k ^ 3) := by
  rcases hrun with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hq1 : 1 ≤ q := by omega
  have : k ≤ k ^ 3 := le_self_pow₀ hk (by decide)
  have : k ^ 2 ≤ k ^ 3 := by nlinarith
  have hq_le : q ≤ q ^ (1 + 2 * k ^ 3) := Nat.le_self_pow (by omega) q
  refine le_antisymm ?_ (le_maxStepVal_at _ inp ⟨9, by omega⟩ rfl h9)
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  all_goals first
    | (rw [h0]; exact sub_one_le_pow_add hq (by omega))
    | (rw [h1]; exact le_trans hp hq_le) | (rw [h3]; exact hq_le) | rw [h9]
    | (rw [h2]; exact le_trans (Nat.sub_le _ _) (le_trans hp hq_le))
    | ((first | rw [h4] | rw [h5] | rw [h6] | rw [h7] | rw [h8]);
        exact Nat.pow_le_pow_right hq1 (by omega))

/-- For `1 ≤ K` and `1 ≤ w`, `basesC3Prog.maxStepVal inp = Q_y`. -/
theorem basesC3Prog_maxStepVal (inp : Fin 2 → ℕ) (hK : 1 ≤ inp 0) (hw : 1 ≤ inp 1) :
    basesC3Prog.maxStepVal inp = (2 ^ (3 * inp 1)) ^ (1 + 2 * inp 0 ^ 3) :=
  basesC_maxStepVal_from_runs basesC3Prog inp hK
    (le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.pow_le_pow_right (by omega) (by omega)) (basesC3Prog_run inp)

/-- For `1 ≤ K` and `1 ≤ w`, `basesC2Prog.maxStepVal inp = Q_y`. -/
theorem basesC2Prog_maxStepVal (inp : Fin 2 → ℕ) (hK : 1 ≤ inp 0) (hw : 1 ≤ inp 1) :
    basesC2Prog.maxStepVal inp = (2 ^ (2 * inp 1)) ^ (1 + 2 * inp 0 ^ 3) :=
  basesC_maxStepVal_from_runs basesC2Prog inp hK
    (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.pow_le_pow_right (by omega) (by omega)) (basesC2Prog_run inp)

private lemma basesO_run_aux (prog : ArithSLP 2 7) (inp : Fin 2 → ℕ) (q : ℕ)
    (h5 : prog.run inp ⟨5, by omega⟩ = q)
    (h6 : prog.run inp ⟨6, by omega⟩ = prog.run inp ⟨5, by omega⟩ ^ inp 0)
    (h7 : prog.run inp ⟨7, by omega⟩ = prog.run inp ⟨6, by omega⟩ ^ inp 0)
    (h8 : prog.run inp ⟨8, by omega⟩ = prog.run inp ⟨6, by omega⟩ * prog.run inp ⟨7, by omega⟩) :
    prog.run inp ⟨5, by omega⟩ = q ∧ prog.run inp ⟨6, by omega⟩ = q ^ inp 0 ∧
      prog.run inp ⟨7, by omega⟩ = q ^ (inp 0 ^ 2) ∧
      prog.run inp ⟨8, by omega⟩ = q ^ (inp 0 + inp 0 ^ 2) := by
  have h6' : prog.run inp ⟨6, by omega⟩ = q ^ inp 0 := by rw [h6, h5]
  have h7' : prog.run inp ⟨7, by omega⟩ = q ^ (inp 0 ^ 2) := by rw [h7, h6', ← pow_mul, sq]
  exact ⟨h5, h6', h7', by rw [h8, h6', h7', pow_add]⟩

/-- Evaluation of all seven outputs `(t, P, P_-, q, q_1, q_2, Q)` of `basesO3Prog`. -/
theorem basesO3Prog_run (inp : Fin 2 → ℕ) :
    let q := 2 ^ (3 * inp 1)
    basesO3Prog.run inp ⟨2, by omega⟩ = inp 0 - 1 ∧ basesO3Prog.run inp ⟨3, by omega⟩ = 2 ^ inp 1 ∧
      basesO3Prog.run inp ⟨4, by omega⟩ = 2 ^ inp 1 - 1 ∧ basesO3Prog.run inp ⟨5, by omega⟩ = q ∧
      basesO3Prog.run inp ⟨6, by omega⟩ = q ^ inp 0 ∧
      basesO3Prog.run inp ⟨7, by omega⟩ = q ^ (inp 0 ^ 2) ∧
      basesO3Prog.run inp ⟨8, by omega⟩ = q ^ (inp 0 + inp 0 ^ 2) := by
  refine ⟨?_, ?_, ?_, basesO_run_aux basesO3Prog inp _ ?_ ?_ ?_ ?_⟩ <;>
    simp [basesO3Prog, ArithSLP.run_snoc_apply, ← pow_mul, mul_comm]

/-- `basesO3Prog` satisfies `SafeDiv`. -/
theorem basesO3Prog_safeDiv (inp : Fin 2 → ℕ) : basesO3Prog.SafeDiv inp := by simp [basesO3Prog]

/-- `basesO3Prog` satisfies `ExactSub` if and only if `1 ≤ K`. -/
theorem basesO3Prog_exactSub_iff (inp : Fin 2 → ℕ) : basesO3Prog.ExactSub inp ↔ 1 ≤ inp 0 := by
  simp [basesO3Prog, ArithSLP.run_snoc_apply, Nat.one_le_pow]

/-- Evaluation of all seven outputs `(t, P, P_-, q, q_1, q_2, Q)` of `basesO2Prog`. -/
theorem basesO2Prog_run (inp : Fin 2 → ℕ) :
    let q := 2 ^ (2 * inp 1)
    basesO2Prog.run inp ⟨2, by omega⟩ = inp 0 - 1 ∧ basesO2Prog.run inp ⟨3, by omega⟩ = 2 ^ inp 1 ∧
      basesO2Prog.run inp ⟨4, by omega⟩ = 2 ^ inp 1 - 1 ∧ basesO2Prog.run inp ⟨5, by omega⟩ = q ∧
      basesO2Prog.run inp ⟨6, by omega⟩ = q ^ inp 0 ∧
      basesO2Prog.run inp ⟨7, by omega⟩ = q ^ (inp 0 ^ 2) ∧
      basesO2Prog.run inp ⟨8, by omega⟩ = q ^ (inp 0 + inp 0 ^ 2) := by
  refine ⟨?_, ?_, ?_, basesO_run_aux basesO2Prog inp _ ?_ ?_ ?_ ?_⟩ <;>
    simp [basesO2Prog, ArithSLP.run_snoc_apply, ← pow_add, two_mul]

/-- `basesO2Prog` satisfies `SafeDiv`. -/
theorem basesO2Prog_safeDiv (inp : Fin 2 → ℕ) : basesO2Prog.SafeDiv inp := by simp [basesO2Prog]

/-- `basesO2Prog` satisfies `ExactSub` if and only if `1 ≤ K`. -/
theorem basesO2Prog_exactSub_iff (inp : Fin 2 → ℕ) : basesO2Prog.ExactSub inp ↔ 1 ≤ inp 0 := by
  simp [basesO2Prog, ArithSLP.run_snoc_apply, Nat.one_le_pow]

private lemma basesO_maxStepVal_from_runs {k q p : ℕ} (prog : ArithSLP 2 7) (inp : Fin 2 → ℕ)
    (hk : 1 ≤ k) (hq : 4 ≤ q) (hp : p ≤ q)
    (hrun : prog.run inp ⟨2, by omega⟩ = k - 1 ∧ prog.run inp ⟨3, by omega⟩ = p ∧
      prog.run inp ⟨4, by omega⟩ = p - 1 ∧ prog.run inp ⟨5, by omega⟩ = q ∧
      prog.run inp ⟨6, by omega⟩ = q ^ k ∧ prog.run inp ⟨7, by omega⟩ = q ^ (k ^ 2) ∧
      prog.run inp ⟨8, by omega⟩ = q ^ (k + k ^ 2)) :
    prog.maxStepVal inp = q ^ (k + k ^ 2) := by
  rcases hrun with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have hq1 : 1 ≤ q := by omega
  have : 1 ≤ k ^ 2 := by nlinarith
  have hq_le : q ≤ q ^ (k + k ^ 2) := Nat.le_self_pow (by omega) q
  refine le_antisymm ?_ (le_maxStepVal_at _ inp ⟨6, by omega⟩ rfl h6)
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  all_goals first
    | (rw [h0]; exact sub_one_le_pow_add hq (by omega))
    | (rw [h1]; exact le_trans hp hq_le) | (rw [h3]; exact hq_le) | rw [h6]
    | (rw [h2]; exact le_trans (Nat.sub_le _ _) (le_trans hp hq_le))
    | ((first | rw [h4] | rw [h5]); exact Nat.pow_le_pow_right hq1 (by omega))

/-- For `1 ≤ K` and `1 ≤ w`, `basesO3Prog.maxStepVal inp = Q`. -/
theorem basesO3Prog_maxStepVal (inp : Fin 2 → ℕ) (hK : 1 ≤ inp 0) (hw : 1 ≤ inp 1) :
    basesO3Prog.maxStepVal inp = (2 ^ (3 * inp 1)) ^ (inp 0 + inp 0 ^ 2) :=
  basesO_maxStepVal_from_runs basesO3Prog inp hK
    (le_trans (by decide : 4 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.pow_le_pow_right (by omega) (by omega)) (basesO3Prog_run inp)

/-- For `1 ≤ K` and `1 ≤ w`, `basesO2Prog.maxStepVal inp = Q`. -/
theorem basesO2Prog_maxStepVal (inp : Fin 2 → ℕ) (hK : 1 ≤ inp 0) (hw : 1 ≤ inp 1) :
    basesO2Prog.maxStepVal inp = (2 ^ (2 * inp 1)) ^ (inp 0 + inp 0 ^ 2) :=
  basesO_maxStepVal_from_runs basesO2Prog inp hK
    (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.pow_le_pow_right (by omega) (by omega)) (basesO2Prog_run inp)

/-! ### Coordinate-extraction subroutines -/

/-- Subroutine (`3` ops) computing `σ = ⌊K ^ 2 * t / 2⌋` on `(K, t)` in register `4`. -/
def sigmaProg : ArithSLP 2 3 :=
  ArithSLP.nil |>.step .mul (.reg 0) (.reg 0) |>.step .mul (.reg 2) (.reg 1)
    |>.step .div (.reg 3) (.const 2)

/-- Output evaluation of `sigmaProg` at register `4`. -/
theorem sigmaProg_run (inp : Fin 2 → ℕ) :
    sigmaProg.run inp ⟨4, by omega⟩ = inp 0 ^ 2 * inp 1 / 2 := by
  simp [sigmaProg, ArithSLP.run_snoc_apply, sq]

/-- When `t = K - 1`, `sigmaProg` computes `boxWeightSum K`. -/
theorem sigmaProg_eq_boxWeightSum {K : ℕ} (inp : Fin 2 → ℕ) (h0 : inp 0 = K)
    (h1 : inp 1 = K - 1) : sigmaProg.run inp ⟨4, by omega⟩ = boxWeightSum K := by
  rw [sigmaProg_run, h0, h1, boxWeightSum_def]

/-- `sigmaProg` satisfies `SafeDiv`. -/
theorem sigmaProg_safeDiv (inp : Fin 2 → ℕ) : sigmaProg.SafeDiv inp := by simp [sigmaProg]

/-- `sigmaProg` satisfies `ExactSub`. -/
theorem sigmaProg_exactSub (inp : Fin 2 → ℕ) : sigmaProg.ExactSub inp := by simp [sigmaProg]

/-- Exact maximum step value of `sigmaProg`: `max (K ^ 2) (K ^ 2 * t)`. -/
theorem sigmaProg_maxStepVal (inp : Fin 2 → ℕ) :
    sigmaProg.maxStepVal inp = max (inp 0 ^ 2) (inp 0 ^ 2 * inp 1) := by
  have ⟨hr2, hr3, hr4⟩ : sigmaProg.run inp ⟨2, by omega⟩ = inp 0 ^ 2 ∧
      sigmaProg.run inp ⟨3, by omega⟩ = inp 0 ^ 2 * inp 1 ∧
      sigmaProg.run inp ⟨4, by omega⟩ = inp 0 ^ 2 * inp 1 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [sigmaProg, ArithSLP.run_snoc_apply, sq]
  refine le_antisymm ?_ (max_le (le_maxStepVal_at _ inp ⟨0, by omega⟩ rfl hr2)
    (le_maxStepVal_at _ inp ⟨1, by omega⟩ rfl hr3))
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  · rw [hr2]; exact le_max_left _ _
  · rw [hr3]; exact le_max_right _ _
  · rw [hr4]; exact le_trans (Nat.div_le_self _ _) (le_max_right _ _)

/-- When `1 ≤ t`, `sigmaProg.maxStepVal inp = K ^ 2 * t`. -/
theorem sigmaProg_maxStepVal_of_le (inp : Fin 2 → ℕ) (ht : 1 ≤ inp 1) :
    sigmaProg.maxStepVal inp = inp 0 ^ 2 * inp 1 := by
  rw [sigmaProg_maxStepVal, max_eq_right (Nat.le_mul_of_pos_right _ ht)]

private lemma evalPair_mod_div_eq {qH W C A B : ℕ} (hA : A < C) (hH : qH = W + (A + C * B)) :
    ((qH - W) % C, (qH - W) / C) = (A, B) := by
  have hC : 0 < C := by omega
  rw [hH, Nat.add_sub_cancel_left]; ext <;> dsimp only
  · rw [mul_comm C B, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hA]
  · rw [mul_comm C B, Nat.add_mul_div_right _ _ hC, Nat.div_eq_of_lt hA, zero_add]

private lemma extractC_bounds {K t C W : ℕ} (hK : 2 ≤ K) (ht : 1 ≤ t) (hC : 2 ≤ C)
    (hW : W = (C + 1) * (K ^ 2 * t / 2)) :
    K ^ 2 ≤ W ∧ K ^ 2 * t ≤ W ∧ K ^ 2 * t / 2 ≤ W ∧ C + 1 ≤ W := by
  set σ := K ^ 2 * t / 2
  have hK2t : 4 ≤ K ^ 2 * t := by nlinarith
  have hσ2 : 2 ≤ σ := by dsimp [σ]; omega
  have hW_ge : K ^ 2 * t ≤ W := hW ▸ le_trans (by dsimp [σ]; omega : K ^ 2 * t ≤ 3 * σ)
    (Nat.mul_le_mul_right σ (by omega))
  exact ⟨le_trans (Nat.le_mul_of_pos_right _ ht) hW_ge, hW_ge,
    hW ▸ Nat.le_mul_of_pos_left σ (by omega), hW ▸ Nat.le_mul_of_pos_right _ (by omega : 1 ≤ σ)⟩

private lemma extractC9_maxStepVal_aux {k : ℕ} (prog : ArithSLP k 9) (inp : Fin k → ℕ)
    {K t C qH W : ℕ} (hK : 2 ≤ K) (ht : 1 ≤ t) (hC : 2 ≤ C)
    (hW : W = (C + 1) * (K ^ 2 * t / 2)) (h0 : prog.run inp ⟨k + 0, by omega⟩ = K ^ 2)
    (h1 : prog.run inp ⟨k + 1, by omega⟩ = K ^ 2 * t)
    (h2 : prog.run inp ⟨k + 2, by omega⟩ = K ^ 2 * t / 2)
    (h3 : prog.run inp ⟨k + 3, by omega⟩ = C + 1) (h4 : prog.run inp ⟨k + 4, by omega⟩ = W)
    (h5 : prog.run inp ⟨k + 5, by omega⟩ = qH) (h6 : prog.run inp ⟨k + 6, by omega⟩ = qH - W)
    (h7 : prog.run inp ⟨k + 7, by omega⟩ = (qH - W) % C)
    (h8 : prog.run inp ⟨k + 8, by omega⟩ = (qH - W) / C) : prog.maxStepVal inp = max W qH := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := extractC_bounds hK ht hC hW
  refine le_antisymm ?_ (max_le (le_maxStepVal_at _ inp ⟨4, by omega⟩ rfl h4)
    (le_maxStepVal_at _ inp ⟨5, by omega⟩ rfl h5))
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  all_goals first
    | (rw [h0]; exact le_trans hb0 (le_max_left _ _))
    | (rw [h1]; exact le_trans hb1 (le_max_left _ _))
    | (rw [h2]; exact le_trans hb2 (le_max_left _ _))
    | (rw [h3]; exact le_trans hb3 (le_max_left _ _))
    | (rw [h4]; exact le_max_left _ _) | (rw [h5]; exact le_max_right _ _)
    | (rw [h6]; exact le_trans (Nat.sub_le _ _) (le_max_right _ _))
    | (rw [h7]; exact le_trans (le_trans (Nat.mod_le _ _) (Nat.sub_le _ _)) (le_max_right _ _))
    | (rw [h8]; exact le_trans (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
        (le_max_right _ _))

/-- Combined extraction (`10` ops) on `(K, w, t, H_M)`; `(A, B)` in `(12, 13)`. -/
def extractCProg : ArithSLP 4 10 :=
  ArithSLP.nil
    |>.step .mul (.const 2) (.reg 0) |>.step .mul (.reg 0) (.reg 0)
    |>.step .mul (.reg 5) (.reg 2) |>.step .div (.reg 6) (.const 2)
    |>.step .add (.reg 4) (.const 1) |>.step .mul (.reg 8) (.reg 7)
    |>.step .div (.reg 3) (.reg 1) |>.step .tsub (.reg 10) (.reg 9)
    |>.step .mod (.reg 11) (.reg 4) |>.step .div (.reg 11) (.reg 4)

/-- Registers `(4, 7, 8, 9, 12, 13)` of `extractCProg` evaluate `(C, σ, C_+, W_C, A, B)`. -/
theorem extractCProg_run_regs (inp : Fin 4 → ℕ) :
    let C := 2 * inp 0; let σ := inp 0 ^ 2 * inp 2 / 2; let W := (C + 1) * σ
    extractCProg.run inp ⟨4, by omega⟩ = C ∧ extractCProg.run inp ⟨7, by omega⟩ = σ ∧
      extractCProg.run inp ⟨8, by omega⟩ = C + 1 ∧ extractCProg.run inp ⟨9, by omega⟩ = W ∧
      extractCProg.run inp ⟨12, by omega⟩ = (inp 3 / inp 1 - W) % C ∧
      extractCProg.run inp ⟨13, by omega⟩ = (inp 3 / inp 1 - W) / C := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [extractCProg, ArithSLP.run_snoc_apply, sq]

/-- Bundled evaluation of `(A, B)` in registers `(12, 13)` of `extractCProg`. -/
theorem extractCProg_run (inp : Fin 4 → ℕ) :
    extractCProg.evalPair ⟨12, by omega⟩ ⟨13, by omega⟩ inp =
      ((inp 3 / inp 1 - (2 * inp 0 + 1) * (inp 0 ^ 2 * inp 2 / 2)) % (2 * inp 0),
        (inp 3 / inp 1 - (2 * inp 0 + 1) * (inp 0 ^ 2 * inp 2 / 2)) / (2 * inp 0)) := by
  have hr := extractCProg_run_regs inp; rw [ArithSLP.evalPair_def, hr.2.2.2.2.1, hr.2.2.2.2.2]

/-- Correctness of `extractCProg` when `t = K - 1`, `A < 2 * K`, and `H_M / w` matches. -/
theorem extractCProg_evalPair (inp : Fin 4 → ℕ) {A B : ℕ} (hA : A < 2 * inp 0)
    (ht : inp 2 = inp 0 - 1)
    (hH : inp 3 / inp 1 = (2 * inp 0 + 1) * boxWeightSum (inp 0) + (A + 2 * inp 0 * B)) :
    extractCProg.evalPair ⟨12, by omega⟩ ⟨13, by omega⟩ inp = (A, B) := by
  rw [extractCProg_run, ht, ← boxWeightSum_def]; exact evalPair_mod_div_eq hA hH

/-- `extractCProg` satisfies `SafeDiv` if and only if `1 ≤ K` and `1 ≤ w`. -/
theorem extractCProg_safeDiv_iff (inp : Fin 4 → ℕ) :
    extractCProg.SafeDiv inp ↔ 1 ≤ inp 0 ∧ 1 ≤ inp 1 := by
  simp [extractCProg, ArithSLP.run_snoc_apply]; omega

/-- `extractCProg` satisfies `ExactSub` iff `(2 * K + 1) * (K ^ 2 * t / 2) ≤ H_M / w`. -/
theorem extractCProg_exactSub_iff (inp : Fin 4 → ℕ) :
    extractCProg.ExactSub inp ↔ (2 * inp 0 + 1) * (inp 0 ^ 2 * inp 2 / 2) ≤ inp 3 / inp 1 := by
  simp [extractCProg, ArithSLP.run_snoc_apply, sq]

/-- For `2 ≤ K` and `1 ≤ t`, `extractCProg.maxStepVal inp = max W_C (H_M / w)`. -/
theorem extractCProg_maxStepVal (inp : Fin 4 → ℕ) (hK : 2 ≤ inp 0) (ht : 1 ≤ inp 2) :
    extractCProg.maxStepVal inp =
      max ((2 * inp 0 + 1) * (inp 0 ^ 2 * inp 2 / 2)) (inp 3 / inp 1) := by
  set σ := inp 0 ^ 2 * inp 2 / 2; set W := (2 * inp 0 + 1) * σ
  obtain ⟨hb0, hb1, hb2, hb3⟩ := extractC_bounds hK ht (by omega : 2 ≤ 2 * inp 0) (rfl : W = _)
  obtain ⟨h4, h7, h8, h9, h12, h13⟩ := extractCProg_run_regs inp
  have ⟨h5, h6, h10, h11⟩ : extractCProg.run inp ⟨5, by omega⟩ = inp 0 ^ 2 ∧
      extractCProg.run inp ⟨6, by omega⟩ = inp 0 ^ 2 * inp 2 ∧
      extractCProg.run inp ⟨10, by omega⟩ = inp 3 / inp 1 ∧
      extractCProg.run inp ⟨11, by omega⟩ = inp 3 / inp 1 - W := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [extractCProg, ArithSLP.run_snoc_apply, sq, W, σ]
  refine le_antisymm ?_ (max_le (le_maxStepVal_at _ inp ⟨5, by omega⟩ rfl h9)
    (le_maxStepVal_at _ inp ⟨6, by omega⟩ rfl h10))
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  all_goals first
    | (rw [h4]; exact le_trans (by nlinarith : 2 * inp 0 ≤ inp 0 ^ 2)
        (le_trans hb0 (le_max_left _ _)))
    | (rw [h5]; exact le_trans hb0 (le_max_left _ _))
    | (rw [h6]; exact le_trans hb1 (le_max_left _ _))
    | (rw [h7]; exact le_trans hb2 (le_max_left _ _))
    | (rw [h8]; exact le_trans hb3 (le_max_left _ _))
    | (rw [h9]; exact le_max_left _ _) | (rw [h10]; exact le_max_right _ _)
    | (rw [h11]; exact le_trans (Nat.sub_le _ _) (le_max_right _ _))
    | (rw [h12]; exact le_trans (le_trans (Nat.mod_le _ _) (Nat.sub_le _ _)) (le_max_right _ _))
    | (rw [h13]; exact le_trans (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
        (le_max_right _ _))

/-- Under `ExactSub` with `2 ≤ K` and `1 ≤ t`, `extractCProg.maxStepVal inp = H_M / w`. -/
theorem extractCProg_maxStepVal_eq (inp : Fin 4 → ℕ) (hK : 2 ≤ inp 0) (ht : 1 ≤ inp 2)
    (hsub : extractCProg.ExactSub inp) : extractCProg.maxStepVal inp = inp 3 / inp 1 := by
  rw [extractCProg_maxStepVal inp hK ht]
  exact max_eq_right ((extractCProg_exactSub_iff inp).mp hsub)

/-- Combined extraction (`9` ops) on `(K, w, t, H_M, C)` when `C` is given;
`(A, B)` in `(12, 13)`. -/
def extractCGivenCProg : ArithSLP 5 9 :=
  ArithSLP.nil
    |>.step .mul (.reg 0) (.reg 0) |>.step .mul (.reg 5) (.reg 2)
    |>.step .div (.reg 6) (.const 2) |>.step .add (.reg 4) (.const 1)
    |>.step .mul (.reg 8) (.reg 7) |>.step .div (.reg 3) (.reg 1)
    |>.step .tsub (.reg 10) (.reg 9) |>.step .mod (.reg 11) (.reg 4)
    |>.step .div (.reg 11) (.reg 4)

/-- Registers `(7, 8, 9, 12, 13)` of `extractCGivenCProg` evaluate `(σ, C_+, W_C, A, B)`. -/
theorem extractCGivenCProg_run_regs (inp : Fin 5 → ℕ) :
    let σ := inp 0 ^ 2 * inp 2 / 2; let W := (inp 4 + 1) * σ
    extractCGivenCProg.run inp ⟨7, by omega⟩ = σ ∧
      extractCGivenCProg.run inp ⟨8, by omega⟩ = inp 4 + 1 ∧
      extractCGivenCProg.run inp ⟨9, by omega⟩ = W ∧
      extractCGivenCProg.run inp ⟨12, by omega⟩ = (inp 3 / inp 1 - W) % inp 4 ∧
      extractCGivenCProg.run inp ⟨13, by omega⟩ = (inp 3 / inp 1 - W) / inp 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [extractCGivenCProg, ArithSLP.run_snoc_apply, sq]

/-- Bundled evaluation of `(A, B)` in registers `(12, 13)` of `extractCGivenCProg`. -/
theorem extractCGivenCProg_run (inp : Fin 5 → ℕ) :
    extractCGivenCProg.evalPair ⟨12, by omega⟩ ⟨13, by omega⟩ inp =
      ((inp 3 / inp 1 - (inp 4 + 1) * (inp 0 ^ 2 * inp 2 / 2)) % inp 4,
        (inp 3 / inp 1 - (inp 4 + 1) * (inp 0 ^ 2 * inp 2 / 2)) / inp 4) := by
  have hr := extractCGivenCProg_run_regs inp; rw [ArithSLP.evalPair_def, hr.2.2.2.1, hr.2.2.2.2]

/-- Correctness of `extractCGivenCProg` when `t = K - 1`, `A < C`, and `H_M / w` matches. -/
theorem extractCGivenCProg_evalPair (inp : Fin 5 → ℕ) {A B : ℕ} (hA : A < inp 4)
    (ht : inp 2 = inp 0 - 1)
    (hH : inp 3 / inp 1 = (inp 4 + 1) * boxWeightSum (inp 0) + (A + inp 4 * B)) :
    extractCGivenCProg.evalPair ⟨12, by omega⟩ ⟨13, by omega⟩ inp = (A, B) := by
  rw [extractCGivenCProg_run, ht, ← boxWeightSum_def]; exact evalPair_mod_div_eq hA hH

/-- `extractCGivenCProg` satisfies `SafeDiv` if and only if `1 ≤ w` and `1 ≤ C`. -/
theorem extractCGivenCProg_safeDiv_iff (inp : Fin 5 → ℕ) :
    extractCGivenCProg.SafeDiv inp ↔ 1 ≤ inp 1 ∧ 1 ≤ inp 4 := by
  simp [extractCGivenCProg, ArithSLP.run_snoc_apply]; omega

/-- `extractCGivenCProg` satisfies `ExactSub` iff `(C + 1) * (K ^ 2 * t / 2) ≤ H_M / w`. -/
theorem extractCGivenCProg_exactSub_iff (inp : Fin 5 → ℕ) :
    extractCGivenCProg.ExactSub inp ↔ (inp 4 + 1) * (inp 0 ^ 2 * inp 2 / 2) ≤ inp 3 / inp 1 := by
  simp [extractCGivenCProg, ArithSLP.run_snoc_apply, sq]

/-- For `2 ≤ K`, `1 ≤ t`, `2 ≤ C`, `extractCGivenCProg.maxStepVal inp = max W_C (H_M / w)`. -/
theorem extractCGivenCProg_maxStepVal (inp : Fin 5 → ℕ) (hK : 2 ≤ inp 0) (ht : 1 ≤ inp 2)
    (hC : 2 ≤ inp 4) :
    extractCGivenCProg.maxStepVal inp =
      max ((inp 4 + 1) * (inp 0 ^ 2 * inp 2 / 2)) (inp 3 / inp 1) := by
  refine extractC9_maxStepVal_aux extractCGivenCProg inp hK ht hC rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [extractCGivenCProg, ArithSLP.run_snoc_apply, sq]

/-- Under `ExactSub` with `2 ≤ K`, `1 ≤ t`, `2 ≤ C`, `extractCGivenCProg.maxStepVal = H_M / w`. -/
theorem extractCGivenCProg_maxStepVal_eq (inp : Fin 5 → ℕ) (hK : 2 ≤ inp 0) (ht : 1 ≤ inp 2)
    (hC : 2 ≤ inp 4) (hsub : extractCGivenCProg.ExactSub inp) :
    extractCGivenCProg.maxStepVal inp = inp 3 / inp 1 := by
  rw [extractCGivenCProg_maxStepVal inp hK ht hC]
  exact max_eq_right ((extractCGivenCProg_exactSub_iff inp).mp hsub)

/-- Combined extraction tail (`5` ops) on `(w, H_M, C, C_+, σ)`; `(A, B)` in `(8, 9)`. -/
def extractCRestProg : ArithSLP 5 5 :=
  ArithSLP.nil
    |>.step .mul (.reg 3) (.reg 4) |>.step .div (.reg 1) (.reg 0)
    |>.step .tsub (.reg 6) (.reg 5) |>.step .mod (.reg 7) (.reg 2)
    |>.step .div (.reg 7) (.reg 2)

/-- Bundled evaluation of `(A, B)` in registers `(8, 9)` of `extractCRestProg`. -/
theorem extractCRestProg_run (inp : Fin 5 → ℕ) :
    extractCRestProg.evalPair ⟨8, by omega⟩ ⟨9, by omega⟩ inp =
      ((inp 1 / inp 0 - inp 3 * inp 4) % inp 2, (inp 1 / inp 0 - inp 3 * inp 4) / inp 2) := by
  rw [ArithSLP.evalPair_def]
  ext <;> dsimp only <;> simp [extractCRestProg, ArithSLP.run_snoc_apply]

/-- Correctness of `extractCRestProg` when `A < C` and `H_M / w = C_+ * σ + (A + C * B)`. -/
theorem extractCRestProg_evalPair (inp : Fin 5 → ℕ) {A B : ℕ} (hA : A < inp 2)
    (hH : inp 1 / inp 0 = inp 3 * inp 4 + (A + inp 2 * B)) :
    extractCRestProg.evalPair ⟨8, by omega⟩ ⟨9, by omega⟩ inp = (A, B) := by
  rw [extractCRestProg_run]; exact evalPair_mod_div_eq hA hH

/-- `extractCRestProg` satisfies `SafeDiv` if and only if `1 ≤ w` and `1 ≤ C`. -/
theorem extractCRestProg_safeDiv_iff (inp : Fin 5 → ℕ) :
    extractCRestProg.SafeDiv inp ↔ 1 ≤ inp 0 ∧ 1 ≤ inp 2 := by
  simp [extractCRestProg, ArithSLP.run_snoc_apply]; omega

/-- `extractCRestProg` satisfies `ExactSub` if and only if `C_+ * σ ≤ H_M / w`. -/
theorem extractCRestProg_exactSub_iff (inp : Fin 5 → ℕ) :
    extractCRestProg.ExactSub inp ↔ inp 3 * inp 4 ≤ inp 1 / inp 0 := by
  simp [extractCRestProg, ArithSLP.run_snoc_apply]

/-- Exact maximum step value of `extractCRestProg`: `max (C_+ * σ) (H_M / w)`. -/
theorem extractCRestProg_maxStepVal (inp : Fin 5 → ℕ) :
    extractCRestProg.maxStepVal inp = max (inp 3 * inp 4) (inp 1 / inp 0) := by
  have ⟨hr5, hr6, hr7, hr8, hr9⟩ : extractCRestProg.run inp ⟨5, by omega⟩ = inp 3 * inp 4 ∧
      extractCRestProg.run inp ⟨6, by omega⟩ = inp 1 / inp 0 ∧
      extractCRestProg.run inp ⟨7, by omega⟩ = inp 1 / inp 0 - inp 3 * inp 4 ∧
      extractCRestProg.run inp ⟨8, by omega⟩ = (inp 1 / inp 0 - inp 3 * inp 4) % inp 2 ∧
      extractCRestProg.run inp ⟨9, by omega⟩ = (inp 1 / inp 0 - inp 3 * inp 4) / inp 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [extractCRestProg, ArithSLP.run_snoc_apply]
  refine le_antisymm ?_ (max_le (le_maxStepVal_at _ inp ⟨0, by omega⟩ rfl hr5)
    (le_maxStepVal_at _ inp ⟨1, by omega⟩ rfl hr6))
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  all_goals first
    | (rw [hr5]; exact le_max_left _ _) | (rw [hr6]; exact le_max_right _ _)
    | (rw [hr7]; exact le_trans (Nat.sub_le _ _) (le_max_right _ _))
    | (rw [hr8]; exact le_trans (le_trans (Nat.mod_le _ _) (Nat.sub_le _ _)) (le_max_right _ _))
    | (rw [hr9]; exact le_trans (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
        (le_max_right _ _))

/-- Under `ExactSub`, `extractCRestProg.maxStepVal inp = H_M / w`. -/
theorem extractCRestProg_maxStepVal_eq (inp : Fin 5 → ℕ) (hsub : extractCRestProg.ExactSub inp) :
    extractCRestProg.maxStepVal inp = inp 1 / inp 0 := by
  rw [extractCRestProg_maxStepVal, max_eq_right ((extractCRestProg_exactSub_iff inp).mp hsub)]

/-- Single-coordinate extraction (`5` ops) on `(K, w, t, H_M)`; `σ` in `6` and `A` in `8`. -/
def extractOProg : ArithSLP 4 5 :=
  ArithSLP.nil
    |>.step .mul (.reg 0) (.reg 0) |>.step .mul (.reg 4) (.reg 2)
    |>.step .div (.reg 5) (.const 2) |>.step .div (.reg 3) (.reg 1)
    |>.step .tsub (.reg 7) (.reg 6)

/-- Register `6` of `extractOProg` equals `σ = K ^ 2 * t / 2`. -/
theorem extractOProg_run_sigma (inp : Fin 4 → ℕ) :
    extractOProg.run inp ⟨6, by omega⟩ = inp 0 ^ 2 * inp 2 / 2 := by
  simp [extractOProg, ArithSLP.run_snoc_apply, sq]

/-- Output evaluation of `extractOProg` at register `8`. -/
theorem extractOProg_run (inp : Fin 4 → ℕ) :
    extractOProg.run inp ⟨8, by omega⟩ = inp 3 / inp 1 - inp 0 ^ 2 * inp 2 / 2 := by
  simp [extractOProg, ArithSLP.run_snoc_apply, sq]

/-- When `t = K - 1` and `H_M / w = boxWeightSum K + A`, `extractOProg` returns `A` in `8`. -/
theorem extractOProg_evalAt_eq (inp : Fin 4 → ℕ) {A : ℕ} (ht : inp 2 = inp 0 - 1)
    (hH : inp 3 / inp 1 = boxWeightSum (inp 0) + A) :
    extractOProg.run inp ⟨8, by omega⟩ = A := by
  rw [extractOProg_run, ht, ← boxWeightSum_def, hH, Nat.add_sub_cancel_left]

/-- `extractOProg` satisfies `SafeDiv` if and only if `1 ≤ w`. -/
theorem extractOProg_safeDiv_iff (inp : Fin 4 → ℕ) : extractOProg.SafeDiv inp ↔ 1 ≤ inp 1 := by
  simp [extractOProg, ArithSLP.run_snoc_apply]; omega

/-- `extractOProg` satisfies `ExactSub` if and only if `K ^ 2 * t / 2 ≤ H_M / w`. -/
theorem extractOProg_exactSub_iff (inp : Fin 4 → ℕ) :
    extractOProg.ExactSub inp ↔ inp 0 ^ 2 * inp 2 / 2 ≤ inp 3 / inp 1 := by
  simp [extractOProg, ArithSLP.run_snoc_apply, sq]

/-- Exact maximum step value of `extractOProg`: `max (K ^ 2) (max (K ^ 2 * t) (H_M / w))`. -/
theorem extractOProg_maxStepVal (inp : Fin 4 → ℕ) :
    extractOProg.maxStepVal inp = max (inp 0 ^ 2) (max (inp 0 ^ 2 * inp 2) (inp 3 / inp 1)) := by
  have ⟨hr4, hr5, hr6, hr7, hr8⟩ : extractOProg.run inp ⟨4, by omega⟩ = inp 0 ^ 2 ∧
      extractOProg.run inp ⟨5, by omega⟩ = inp 0 ^ 2 * inp 2 ∧
      extractOProg.run inp ⟨6, by omega⟩ = inp 0 ^ 2 * inp 2 / 2 ∧
      extractOProg.run inp ⟨7, by omega⟩ = inp 3 / inp 1 ∧
      extractOProg.run inp ⟨8, by omega⟩ = inp 3 / inp 1 - inp 0 ^ 2 * inp 2 / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [extractOProg, ArithSLP.run_snoc_apply, sq]
  refine le_antisymm ?_ (max_le (le_maxStepVal_at _ inp ⟨0, by omega⟩ rfl hr4)
    (max_le (le_maxStepVal_at _ inp ⟨1, by omega⟩ rfl hr5)
      (le_maxStepVal_at _ inp ⟨3, by omega⟩ rfl hr7)))
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  all_goals first
    | (rw [hr4]; exact le_max_left _ _)
    | (rw [hr5]; exact le_trans (le_max_left _ _) (le_max_right _ _))
    | (rw [hr6]; exact le_trans (Nat.div_le_self _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _)))
    | (rw [hr7]; exact le_trans (le_max_right _ _) (le_max_right _ _))
    | (rw [hr8]; exact le_trans (Nat.sub_le _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- When `1 ≤ t`, `extractOProg.maxStepVal inp = max (K ^ 2 * t) (H_M / w)`. -/
theorem extractOProg_maxStepVal_of_le (inp : Fin 4 → ℕ) (ht : 1 ≤ inp 2) :
    extractOProg.maxStepVal inp = max (inp 0 ^ 2 * inp 2) (inp 3 / inp 1) := by
  rw [extractOProg_maxStepVal, max_eq_right]
  exact le_trans (Nat.le_mul_of_pos_right _ ht) (le_max_left _ _)

/-- Single-coordinate extraction tail (`2` ops) on `(w, H_M, σ)`; `A = ⌊H_M / w⌋ ∸ σ` in `4`. -/
def extractOGivenSigmaProg : ArithSLP 3 2 :=
  ArithSLP.nil |>.step .div (.reg 1) (.reg 0) |>.step .tsub (.reg 3) (.reg 2)

/-- Output evaluation of `extractOGivenSigmaProg` at register `4`. -/
theorem extractOGivenSigmaProg_run (inp : Fin 3 → ℕ) :
    extractOGivenSigmaProg.run inp ⟨4, by omega⟩ = inp 1 / inp 0 - inp 2 := by
  simp [extractOGivenSigmaProg, ArithSLP.run_snoc_apply]

/-- When `H_M / w = σ + A`, `extractOGivenSigmaProg` returns `A` in register `4`. -/
theorem extractOGivenSigmaProg_evalAt_eq (inp : Fin 3 → ℕ) {A : ℕ}
    (hH : inp 1 / inp 0 = inp 2 + A) :
    extractOGivenSigmaProg.run inp ⟨4, by omega⟩ = A := by
  rw [extractOGivenSigmaProg_run, hH, Nat.add_sub_cancel_left]

/-- `extractOGivenSigmaProg` satisfies `SafeDiv` if and only if `1 ≤ w`. -/
theorem extractOGivenSigmaProg_safeDiv_iff (inp : Fin 3 → ℕ) :
    extractOGivenSigmaProg.SafeDiv inp ↔ 1 ≤ inp 0 := by
  simp [extractOGivenSigmaProg, ArithSLP.run_snoc_apply]; omega

/-- `extractOGivenSigmaProg` satisfies `ExactSub` if and only if `σ ≤ H_M / w`. -/
theorem extractOGivenSigmaProg_exactSub_iff (inp : Fin 3 → ℕ) :
    extractOGivenSigmaProg.ExactSub inp ↔ inp 2 ≤ inp 1 / inp 0 := by
  simp [extractOGivenSigmaProg, ArithSLP.run_snoc_apply]

/-- Exact maximum step value of `extractOGivenSigmaProg`: `H_M / w`. -/
theorem extractOGivenSigmaProg_maxStepVal (inp : Fin 3 → ℕ) :
    extractOGivenSigmaProg.maxStepVal inp = inp 1 / inp 0 := by
  have hr3 : extractOGivenSigmaProg.run inp ⟨3, by omega⟩ = inp 1 / inp 0 := by
    simp [extractOGivenSigmaProg, ArithSLP.run_snoc_apply]
  refine le_antisymm ?_ (le_maxStepVal_at _ inp ⟨0, by omega⟩ rfl hr3)
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  · rw [hr3]
  · rw [extractOGivenSigmaProg_run]; exact Nat.sub_le _ _

/-! ### Hua parameter subroutines -/

/-- Hua root parameter (`8` ops, H-P1) computing `r = ⌊4 ^ d / C(2d, d)⌋` on `d` in register `8`,
with `c_d = C(2d, d)` in register `7`. -/
def huaRootProg : ArithSLP 1 8 :=
  ArithSLP.nil
    |>.step .mul (.const 2) (.reg 0) |>.step .pow (.const 2) (.reg 1)
    |>.step .add (.reg 2) (.const 1) |>.step .pow (.reg 3) (.reg 1)
    |>.step .pow (.reg 2) (.reg 0) |>.step .div (.reg 4) (.reg 5)
    |>.step .mod (.reg 6) (.reg 2) |>.step .div (.reg 2) (.reg 7)

/-- For `1 ≤ d`, register `7` of `huaRootProg` equals `Nat.choose (2 * d) d`. -/
theorem huaRootProg_run_c (inp : Fin 1 → ℕ) (hd : 1 ≤ inp 0) :
    huaRootProg.run inp ⟨7, by omega⟩ = Nat.choose (2 * inp 0) (inp 0) := by
  have h7 : huaRootProg.run inp ⟨7, by omega⟩ =
      ((2 ^ (2 * inp 0) + 1) ^ (2 * inp 0) / (2 ^ (2 * inp 0)) ^ inp 0) % 2 ^ (2 * inp 0) := by
    simp [huaRootProg, ArithSLP.run_snoc_apply]
  rw [h7]; exact (choose_two_mul_eq_div_mod hd le_rfl).symm

/-- For `1 ≤ d` (and `2 ≤ d`), register `8` of `huaRootProg` is `4 ^ d / Nat.choose (2 * d) d`. -/
theorem huaRootProg_run (inp : Fin 1 → ℕ) (hd : 1 ≤ inp 0) :
    huaRootProg.run inp ⟨8, by omega⟩ = 4 ^ inp 0 / Nat.choose (2 * inp 0) (inp 0) := by
  rw [show huaRootProg.run inp ⟨8, by omega⟩ = 2 ^ (2 * inp 0) / huaRootProg.run inp ⟨7, by omega⟩
      by simp [huaRootProg, ArithSLP.run_snoc_apply],
    huaRootProg_run_c inp hd, show 2 ^ (2 * inp 0) = 4 ^ inp 0 by rw [pow_mul]; norm_num]

/-- For `2 ≤ d`, `2 ≤ huaRootProg.run inp ⟨8, by omega⟩`. -/
theorem huaRootProg_two_le (inp : Fin 1 → ℕ) (hd : 2 ≤ inp 0) :
    2 ≤ huaRootProg.run inp ⟨8, by omega⟩ := by
  rw [huaRootProg_run inp (by omega)]; exact two_le_rootParameter hd

/-- `huaRootProg` satisfies `SafeDiv` if and only if `1 ≤ d`. -/
theorem huaRootProg_safeDiv_iff (inp : Fin 1 → ℕ) : huaRootProg.SafeDiv inp ↔ 1 ≤ inp 0 := by
  have hs : huaRootProg.SafeDiv inp ↔ 0 < (2 ^ (2 * inp 0)) ^ inp 0 ∧ 0 < 2 ^ (2 * inp 0) ∧
      0 < ((2 ^ (2 * inp 0) + 1) ^ (2 * inp 0) / (2 ^ (2 * inp 0)) ^ inp 0) % 2 ^ (2 * inp 0) := by
    simp [huaRootProg, ArithSLP.run_snoc_apply]
  rw [hs]; constructor
  · intro ⟨_, _, hdiv⟩
    by_contra hd0; rw [show inp 0 = 0 by omega] at hdiv; simp at hdiv
  · intro hd
    exact ⟨by positivity, by positivity,
      (choose_two_mul_eq_div_mod hd le_rfl).symm ▸ Nat.choose_pos (by omega)⟩

/-- For `1 ≤ d` (and `2 ≤ d`), `huaRootProg` satisfies `SafeDiv`. -/
theorem huaRootProg_safeDiv (inp : Fin 1 → ℕ) (hd : 1 ≤ inp 0) : huaRootProg.SafeDiv inp :=
  (huaRootProg_safeDiv_iff inp).mpr hd

/-- `huaRootProg` satisfies `ExactSub`. -/
theorem huaRootProg_exactSub (inp : Fin 1 → ℕ) : huaRootProg.ExactSub inp := by simp [huaRootProg]

/-- For `1 ≤ d` (and `2 ≤ d`), `huaRootProg.maxStepVal inp = (2 ^ (2 * d) + 1) ^ (2 * d)`. -/
theorem huaRootProg_maxStepVal (inp : Fin 1 → ℕ) (hd : 1 ≤ inp 0) :
    huaRootProg.maxStepVal inp = (2 ^ (2 * inp 0) + 1) ^ (2 * inp 0) := by
  set L := 2 ^ (2 * inp 0); set M := (L + 1) ^ (2 * inp 0)
  have hL_le : L ≤ M := le_trans (Nat.le_succ L) (Nat.le_self_pow (by omega) (L + 1))
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :
      huaRootProg.run inp ⟨1, by omega⟩ = 2 * inp 0 ∧ huaRootProg.run inp ⟨2, by omega⟩ = L ∧
      huaRootProg.run inp ⟨3, by omega⟩ = L + 1 ∧ huaRootProg.run inp ⟨4, by omega⟩ = M ∧
      huaRootProg.run inp ⟨5, by omega⟩ = L ^ inp 0 ∧
      huaRootProg.run inp ⟨6, by omega⟩ = M / L ^ inp 0 ∧
      huaRootProg.run inp ⟨7, by omega⟩ = (M / L ^ inp 0) % L ∧
      huaRootProg.run inp ⟨8, by omega⟩ = L / ((M / L ^ inp 0) % L) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [huaRootProg, ArithSLP.run_snoc_apply, L, M]
  refine le_antisymm ?_ (le_maxStepVal_at _ inp ⟨3, by omega⟩ rfl h4)
  rw [ArithSLP.maxStepVal_le_iff]; intro j; fin_cases j <;> dsimp only
  all_goals first
    | (rw [h1]; exact le_trans (Nat.lt_two_pow_self (n := 2 * inp 0)).le hL_le)
    | (rw [h2]; exact hL_le) | (rw [h3]; exact Nat.le_self_pow (by omega) (L + 1)) | rw [h4]
    | (rw [h5]; exact le_trans (Nat.pow_le_pow_right (by positivity) (by omega))
        (Nat.pow_le_pow_left (Nat.le_succ L) (2 * inp 0)))
    | (rw [h6]; exact Nat.div_le_self _ _)
    | (rw [h7]; exact le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _))
    | (rw [h8]; exact le_trans (Nat.div_le_self _ _) hL_le)

/-- For `1 ≤ d` (and `2 ≤ d`), `huaRootProg.maxStepVal inp ≤ (2 ^ (2 * d) + 1) ^ (2 * d)`. -/
theorem huaRootProg_maxStepVal_le (inp : Fin 1 → ℕ) (hd : 1 ≤ inp 0) :
    huaRootProg.maxStepVal inp ≤ (2 ^ (2 * inp 0) + 1) ^ (2 * inp 0) :=
  (huaRootProg_maxStepVal inp hd).le

/-- For `1 ≤ d` (and `2 ≤ d`), `bitLen (huaRootProg.maxStepVal inp) = 4 * d ^ 2 + 1`. -/
theorem huaRootProg_bitLen_maxStepVal (inp : Fin 1 → ℕ) (hd : 1 ≤ inp 0) :
    bitLen (huaRootProg.maxStepVal inp) = 4 * inp 0 ^ 2 + 1 := by
  rw [huaRootProg_maxStepVal inp hd]; exact bitLen_two_pow_add_one_pow_two_mul hd

/-- Hua box parameter (`2` ops, H-P2) computing `K = (32 * d) ^ r` on `(d, r)` in register `3`. -/
def huaBoxProg : ArithSLP 2 2 :=
  ArithSLP.nil |>.step .mul (.const 32) (.reg 0) |>.step .pow (.reg 2) (.reg 1)

/-- Output evaluation of `huaBoxProg` at register `3`. -/
theorem huaBoxProg_run (inp : Fin 2 → ℕ) :
    huaBoxProg.run inp ⟨3, by omega⟩ = (32 * inp 0) ^ inp 1 := by
  simp [huaBoxProg, ArithSLP.run_snoc_apply]

/-- `huaBoxProg` satisfies `SafeDiv`. -/
theorem huaBoxProg_safeDiv (inp : Fin 2 → ℕ) : huaBoxProg.SafeDiv inp := by simp [huaBoxProg]

/-- `huaBoxProg` satisfies `ExactSub`. -/
theorem huaBoxProg_exactSub (inp : Fin 2 → ℕ) : huaBoxProg.ExactSub inp := by simp [huaBoxProg]

/-- For `1 ≤ r`, `huaBoxProg.maxStepVal inp = (32 * d) ^ r`. -/
theorem huaBoxProg_maxStepVal (inp : Fin 2 → ℕ) (hr : 1 ≤ inp 1) :
    huaBoxProg.maxStepVal inp = (32 * inp 0) ^ inp 1 := by
  have hle : 32 * inp 0 ≤ (32 * inp 0) ^ inp 1 := Nat.le_self_pow (by omega) (32 * inp 0)
  simp [huaBoxProg, ArithSLP.run_snoc_apply, max_eq_right hle]

end Papers.arxiv_2609_28649.SLP
