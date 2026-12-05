module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Lewko, "A Fourier-Free
   Density-Increment Proof of Roth's Theorem", arXiv:2605.19310,
   https://arxiv.org/abs/2605.19310v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2605_19310.Energy
public import Papers.arxiv_2605_19310.ModularIncrement
public import Papers.arxiv_2605_19310.Rectification

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Roth's Theorem and Quantitative Bound (arXiv:2605.19310)

This module proves the main density-increment proposition (`prop:increment`), the
double-logarithmic upper bound on three-term progression-free subsets and `rothNumberNat`
(`cor:quantitative`), and Roth's theorem (`thm:roth`), under standard Lean axioms.

## Main declarations

* `energyConst`, `densityIncrementConst`, `lengthIncrementConst`, `thresholdConst`:
  explicit positive constants for the density-increment proposition.
* `exists_arithProg_density_increment`: density increment on a long integer arithmetic
  progression (`prop:increment`).
* `threeAPFree_card_le_div_log_log_rpow`, `rothNumberNat_le_div_log_log_rpow`:
  quantitative bound `r_3(N) ≤ C * N / (log (log N)) ^ (1 / 11)` (`cor:quantitative`).
* `roth_theorem_threeAPFree`, `roth_theorem`: Roth's theorem (`thm:roth`).
* `threeAPFree_witness_range_16`, `not_threeAPFree_zero_one_two`, `roth_witness_example`,
  `exists_nonvacuous_density_increment_input`: concrete non-vacuity witnesses.

## Source correspondence

* `main_3.tex:45-49` (`thm:roth`), `main_3.tex:419-444` (`prop:increment`), and
  `main_3.tex:447-516` (`cor:quantitative` and proof of `thm:roth`) of `arXiv:2605.19310`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_19310

open Finset
open scoped BigOperators

section IncrementConstants

/-- Correlation energy constant `1 / (81 * 2 ^ 36)` appearing in `lem:energy` and
`prop:increment`. -/
noncomputable def energyConst : ℝ := 1 / (81 * 2 ^ 36 : ℝ)

/-- Definitional equality for `energyConst`. -/
theorem energyConst_def : energyConst = 1 / (81 * 2 ^ 36 : ℝ) := by rfl

/-- Positivity of `energyConst`. -/
theorem energyConst_pos : 0 < energyConst := by rw [energyConst_def]; positivity

/-- Density increment constant `energyConst / 16` appearing in `prop:increment`. -/
noncomputable def densityIncrementConst : ℝ := energyConst / 16

/-- Definitional equality for `densityIncrementConst`. -/
theorem densityIncrementConst_def : densityIncrementConst = energyConst / 16 := by rfl

/-- Positivity of `densityIncrementConst`. -/
theorem densityIncrementConst_pos : 0 < densityIncrementConst := by
  rw [densityIncrementConst_def]; have := energyConst_pos; positivity

/-- Progression length constant `densityIncrementConst / (160 * 9 * 2 ^ 18)` appearing in
`prop:increment`. -/
noncomputable def lengthIncrementConst : ℝ := densityIncrementConst / (160 * 9 * 2 ^ 18)

/-- Definitional equality for `lengthIncrementConst`. -/
theorem lengthIncrementConst_def :
    lengthIncrementConst = densityIncrementConst / (160 * 9 * 2 ^ 18) := by rfl

/-- Positivity of `lengthIncrementConst`. -/
theorem lengthIncrementConst_pos : 0 < lengthIncrementConst := by
  rw [lengthIncrementConst_def]; have := densityIncrementConst_pos; positivity

/-- Ambient length threshold constant `6553600 * (81 * 2 ^ 36) ^ 3` appearing in
`prop:increment`. -/
noncomputable def thresholdConst : ℝ := 6553600 * (81 * 2 ^ 36 : ℝ) ^ 3

/-- Definitional equality for `thresholdConst`. -/
theorem thresholdConst_def : thresholdConst = 6553600 * (81 * 2 ^ 36 : ℝ) ^ 3 := by rfl

/-- Positivity of `thresholdConst`. -/
theorem thresholdConst_pos : 0 < thresholdConst := by rw [thresholdConst_def]; positivity

end IncrementConstants

section DensityIncrement

/-- Density increment on a long integer arithmetic progression (`prop:increment`,
`main_3.tex:419-428`). -/
theorem exists_arithProg_density_increment {N : ℕ} {A : Finset ℕ}
    (hAN : A ⊆ Finset.range N) (hAne : A.Nonempty) (hfree : ThreeAPFree (A : Set ℕ))
    (hN_ge : thresholdConst * (((A.card : ℝ) / (N : ℝ)) ^ (-32 : ℤ)) ≤ (N : ℝ)) :
    let α : ℝ := (A.card : ℝ) / (N : ℝ)
    ∃ a₀ r L : ℕ, 0 < r ∧ 1 ≤ L ∧ Finset.arithProg a₀ r L ⊆ Finset.range N ∧
      lengthIncrementConst * α ^ 16 * Real.sqrt (N : ℝ) ≤ (L : ℝ) ∧
      α + densityIncrementConst * α ^ 11 ≤
        ((A ∩ Finset.arithProg a₀ r L).card : ℝ) / (L : ℝ) := by
  intro α
  obtain ⟨a_mem, ha_mem⟩ := hAne
  have hN_pos : 0 < N := by
    have := Finset.mem_range.mp (hAN ha_mem)
    omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hα_pos : 0 < α :=
    div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a_mem, ha_mem⟩)) hNr_pos
  have hα_le : α ≤ 1 := by
    rw [div_le_one hNr_pos]
    exact_mod_cast (Finset.card_le_card hAN).trans_eq (Finset.card_range N)
  obtain ⟨m, hm, h4N, hm8N⟩ := exists_prime_four_mul_lt_lt_eight_mul hN_pos
  have : NeZero m := ⟨hm.ne_zero⟩
  have hNm : N ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.pos
  have hm5 : 5 ≤ m := by omega
  let β : ℝ := energyConst * α ^ 12
  have hβ_pos : 0 < β := mul_pos energyConst_pos (pow_pos hα_pos 12)
  have hE_const_le : energyConst ≤ 1 := by
    rw [energyConst_def]
    norm_num
  have hα10_le : α ^ 10 ≤ 1 := pow_le_one₀ hα_pos.le hα_le
  have hβα : β ≤ α ^ 2 := by
    dsimp only [β]
    calc energyConst * α ^ 12 = (energyConst * α ^ 10) * α ^ 2 := by ring
      _ ≤ (1 * 1) * α ^ 2 := by gcongr
      _ = α ^ 2 := by ring
  have hα32_zpow : α ^ (-32 : ℤ) = (α ^ 32)⁻¹ := by
    rw [show (-32 : ℤ) = -((32 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hN_ge8 : 8 * α ^ (-3 : ℤ) ≤ (N : ℝ) := by
    have hα3_zpow : α ^ (-3 : ℤ) = (α ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    have hpow_le : α ^ 32 ≤ α ^ 3 := by
      have h29 : α ^ 29 ≤ 1 := pow_le_one₀ hα_pos.le hα_le
      calc α ^ 32 = α ^ 3 * α ^ 29 := by ring
        _ ≤ α ^ 3 * 1 := mul_le_mul_of_nonneg_left h29 (pow_nonneg hα_pos.le 3)
        _ = α ^ 3 := mul_one _
    have hinv_le : α ^ (-3 : ℤ) ≤ α ^ (-32 : ℤ) := by
      rw [hα3_zpow, hα32_zpow]
      exact inv_anti₀ (pow_pos hα_pos 32) hpow_le
    have h8_le_th : (8 : ℝ) ≤ thresholdConst := by
      rw [thresholdConst_def]
      norm_num
    have hα32_nn : 0 ≤ α ^ (-32 : ℤ) := zpow_nonneg hα_pos.le _
    calc 8 * α ^ (-3 : ℤ) ≤ 8 * α ^ (-32 : ℤ) := by linarith
      _ ≤ thresholdConst * α ^ (-32 : ℤ) := mul_le_mul_of_nonneg_right h8_le_th hα32_nn
      _ ≤ (N : ℝ) := hN_ge
  have hE : β * (m : ℝ) ^ 3 ≤ corrEnergy (balancedFn N m A) := by
    have h := corrEnergy_balancedFn_ge hm h4N hm8N hAN ⟨a_mem, ha_mem⟩ hfree hN_ge8
    rwa [← energyConst_def] at h
  let η : ℝ := densityIncrementConst * α ^ 11
  have hη_pos : 0 < η := mul_pos densityIncrementConst_pos (pow_pos hα_pos 11)
  have hη_le : η ≤ 1 := by
    have hdc_le : densityIncrementConst ≤ 1 := by
      rw [densityIncrementConst_def, energyConst_def]
      norm_num
    have hα11_le : α ^ 11 ≤ 1 := pow_le_one₀ hα_pos.le hα_le
    calc η = densityIncrementConst * α ^ 11 := rfl
      _ ≤ 1 * 1 := mul_le_mul hdc_le hα11_le (pow_nonneg hα_pos.le 11) zero_le_one
      _ = 1 := one_mul 1
  have hη_eq : η = (1 / 16 : ℝ) * (β / α) := by
    dsimp only [η, β]
    rw [densityIncrementConst_def]
    field_simp [hα_pos.ne']
  let x_len : ℝ := β * (m : ℝ) / (8 * α ^ 2)
  let ℓ : ℕ := Nat.floor x_len
  have hx_nonneg : 0 ≤ x_len := by positivity
  have hx_eq : x_len = (energyConst / 8) * α ^ 10 * (m : ℝ) := by
    dsimp only [x_len, β]
    field_simp [hα_pos.ne']
  have hℓ_ub : (ℓ : ℝ) ≤ x_len := Nat.floor_le hx_nonneg
  have hℓm : ℓ < m / 2 := by
    by_contra hnot
    have hm2_le : m / 2 ≤ ℓ := not_lt.mp hnot
    have h1 : ((m / 2 : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hm2_le
    have h2 : x_len ≤ (m : ℝ) / 8 := by
      dsimp only [x_len]
      have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
      calc β * (m : ℝ) / (8 * α ^ 2) ≤ α ^ 2 * (m : ℝ) / (8 * α ^ 2) := by gcongr
        _ = (m : ℝ) / 8 := by field_simp [hα_pos.ne']
    have h3 : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
    have hm5_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    linarith
  have hη_zpow : η ^ (-2 : ℤ) = (η ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have h_2_6400 : 2 * 6400 * η ^ (-2 : ℤ) < x_len := by
    have hid : 2 * 6400 * η ^ (-2 : ℤ) =
        (energyConst / 8) * α ^ 10 * (4 * (thresholdConst * α ^ (-32 : ℤ))) := by
      rw [hη_zpow, hα32_zpow]
      dsimp only [η]
      rw [densityIncrementConst_def, energyConst_def, thresholdConst_def]
      field_simp [hα_pos.ne']
      ring
    have hm_gt : 4 * (thresholdConst * α ^ (-32 : ℤ)) < (m : ℝ) := by
      have h4N_r : 4 * (N : ℝ) < (m : ℝ) := by exact_mod_cast h4N
      linarith
    have hcoeff_pos : 0 < (energyConst / 8) * α ^ 10 :=
      mul_pos (div_pos energyConst_pos (by norm_num)) (pow_pos hα_pos 10)
    rw [hid, hx_eq]
    exact mul_lt_mul_of_pos_left hm_gt hcoeff_pos
  have hx_ge_two : 2 ≤ x_len := by
    have hη2_le : η ^ 2 ≤ 1 := pow_le_one₀ hη_pos.le hη_le
    have hinv_ge : 1 ≤ η ^ (-2 : ℤ) := by
      rw [hη_zpow]
      exact one_le_inv₀ (pow_pos hη_pos 2) |>.mpr hη2_le
    linarith
  have hx_half_lt : x_len / 2 < (ℓ : ℝ) := by
    have hceil := Nat.lt_floor_add_one x_len
    change x_len < (ℓ : ℝ) + 1 at hceil
    linarith
  have hℓ₁ : 1 ≤ ℓ := by
    have hpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    exact Nat.cast_pos.mp hpos
  have hℓ_lb : 6400 * η ^ (-2 : ℤ) ≤ (ℓ : ℝ) := by
    linarith
  obtain ⟨d, hd, x, hprogSum⟩ :=
    exists_large_progSum_mod hm hN_pos hNm hAN hα_pos hβ_pos hβα hE hℓ₁ hℓm hℓ_ub
  have hprogSum' : η * (ℓ : ℝ) ≤ progSum (balancedFn N m A) ℓ d x := by
    rwa [← hη_eq] at hprogSum
  obtain ⟨a₀, r, L, hr, hL₁, hprog, hL_len, hdens⟩ :=
    exists_arithProg_of_large_progSum hm hN_pos h4N hm8N hAN hℓ₁ hℓm hd hη_pos hη_le
      hprogSum' hℓ_lb
  have hN_le_ℓ : (energyConst / 4) * α ^ 10 * (N : ℝ) ≤ (ℓ : ℝ) := by
    have h4N_r : 4 * (N : ℝ) < (m : ℝ) := by exact_mod_cast h4N
    have hcoeff_pos : 0 < (energyConst / 16) * α ^ 10 :=
      mul_pos (div_pos energyConst_pos (by norm_num)) (pow_pos hα_pos 10)
    have h1 : (energyConst / 4) * α ^ 10 * (N : ℝ) =
        ((energyConst / 16) * α ^ 10) * (4 * (N : ℝ)) := by ring
    have h2 : x_len / 2 = ((energyConst / 16) * α ^ 10) * (m : ℝ) := by
      rw [hx_eq]
      ring
    linarith [mul_lt_mul_of_pos_left h4N_r hcoeff_pos]
  have hsqrt_le : (1 / (2 * 9 * 2 ^ 18 : ℝ)) * α ^ 5 * Real.sqrt (N : ℝ) ≤
      Real.sqrt (ℓ : ℝ) := by
    let u : ℝ := (1 / (2 * 9 * 2 ^ 18 : ℝ)) * α ^ 5 * Real.sqrt (N : ℝ)
    have hu_nn : 0 ≤ u := by positivity
    have hu_sq : u ^ 2 = (energyConst / 4) * α ^ 10 * (N : ℝ) := by
      dsimp only [u]
      rw [energyConst_def]
      calc ((1 / (2 * 9 * 2 ^ 18 : ℝ)) * α ^ 5 * Real.sqrt (N : ℝ)) ^ 2
          = (1 / (4 * 81 * 2 ^ 36 : ℝ)) * α ^ 10 * (Real.sqrt (N : ℝ)) ^ 2 := by ring
        _ = (1 / (4 * 81 * 2 ^ 36 : ℝ)) * α ^ 10 * (N : ℝ) := by
            rw [Real.sq_sqrt hNr_pos.le]
        _ = (1 / (81 * 2 ^ 36 : ℝ) / 4) * α ^ 10 * (N : ℝ) := by ring
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu_nn).symm
      _ ≤ Real.sqrt (ℓ : ℝ) := Real.sqrt_le_sqrt (hu_sq.symm ▸ hN_le_ℓ)
  have hL_final : lengthIncrementConst * α ^ 16 * Real.sqrt (N : ℝ) ≤ (L : ℝ) := by
    have h_eq : lengthIncrementConst * α ^ 16 * Real.sqrt (N : ℝ) =
        (1 / 80 : ℝ) * η * ((1 / (2 * 9 * 2 ^ 18 : ℝ)) * α ^ 5 * Real.sqrt (N : ℝ)) := by
      dsimp only [η]
      rw [lengthIncrementConst_def]
      ring
    have h_mul : (1 / 80 : ℝ) * η * ((1 / (2 * 9 * 2 ^ 18 : ℝ)) * α ^ 5 * Real.sqrt (N : ℝ)) ≤
        (1 / 80 : ℝ) * η * Real.sqrt (ℓ : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    exact h_eq.le.trans (h_mul.trans hL_len)
  exact ⟨a₀, r, L, hr, hL₁, hprog, hL_final, hdens⟩

end DensityIncrement

section QuantitativeAndRoth

private lemma log_log_gt_one_of_le {N : ℕ} (hN : 16 ≤ N) :
    1 < Real.log (Real.log (N : ℝ)) := by
  have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hle : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h16
  have hexp_lt : Real.exp 1 < Real.log (N : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have hlt := Real.log_lt_log (Real.exp_pos 1) hexp_lt
  rwa [Real.log_exp] at hlt

private lemma exists_max_step_nat {P : ℕ → Prop} (h0 : P 0) {M : ℕ} (hM : ¬ P M) :
    ∃ k : ℕ, P k ∧ ¬ P (k + 1) := by
  classical
  have h_ex : ∃ n : ℕ, ¬ P n := ⟨M, hM⟩
  let m : ℕ := Nat.find h_ex
  have hm_spec : ¬ P m := Nat.find_spec h_ex
  have hm_ne : m ≠ 0 := fun hm0 ↦ hm_spec (hm0 ▸ h0)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra hnot
    exact Nat.find_min h_ex (Nat.sub_lt hm_pos Nat.one_pos) hnot
  · rwa [Nat.sub_add_cancel hm_pos]

/-- Quantitative double-logarithmic upper bound for 3AP-free subsets of `[N]`
(`cor:quantitative`, `main_3.tex:468-516`). -/
theorem threeAPFree_card_le_div_log_log_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
      ThreeAPFree (A : Set ℕ) →
      (A.card : ℝ) ≤ C * (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) := by
  let cL : ℝ := min 1 lengthIncrementConst
  let cD : ℝ := densityIncrementConst
  let K_const : ℝ := thresholdConst / cL ^ 2
  let C_exp : ℝ := cD⁻¹ + K_const + 65
  let C : ℝ := C_exp ^ (1 / 11 : ℝ)
  have hcL_pos : 0 < cL := lt_min zero_lt_one lengthIncrementConst_pos
  have hcL_le_one : cL ≤ 1 := min_le_left _ _
  have hcL_le : cL ≤ lengthIncrementConst := min_le_right _ _
  have hcD_pos : 0 < cD := densityIncrementConst_pos
  have hK_pos : 0 < K_const := div_pos thresholdConst_pos (sq_pos_of_pos hcL_pos)
  have hC_exp_pos : 0 < C_exp := by positivity
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hC_exp_pos _
  refine ⟨C, hC_pos, fun N hN A hAN hfree ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hll_gt : 1 < Real.log (Real.log (N : ℝ)) := log_log_gt_one_of_le hN
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := zero_lt_one.trans hll_gt
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hle : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h16
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  by_cases hAne : A.Nonempty
  · obtain ⟨a_mem, ha_mem⟩ := hAne
    let α₀ : ℝ := (A.card : ℝ) / (N : ℝ)
    have hα₀_pos : 0 < α₀ :=
      div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a_mem, ha_mem⟩)) hNr_pos
    have hα₀_le : α₀ ≤ 1 := by
      rw [div_le_one hNr_pos]
      exact_mod_cast (Finset.card_le_card hAN).trans_eq (Finset.card_range N)
    let CanReach : ℕ → Prop := fun k ↦
      ∃ (N' : ℕ) (A' : Finset ℕ),
        A' ⊆ Finset.range N' ∧ ThreeAPFree (A' : Set ℕ) ∧ 0 < N' ∧
        α₀ + (k : ℝ) * (cD * α₀ ^ 11) ≤ (A'.card : ℝ) / (N' : ℝ) ∧
        (cL * α₀ ^ 16) ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ k) ≤ (N' : ℝ)
    have h_reach0 : CanReach 0 := by
      refine ⟨N, A, hAN, hfree, hN_pos, ?_, ?_⟩
      · simp [α₀]
      · have hprod_le : cL * α₀ ^ 16 ≤ 1 := by
          have hα16 : α₀ ^ 16 ≤ 1 := pow_le_one₀ hα₀_pos.le hα₀_le
          calc cL * α₀ ^ 16 ≤ 1 * 1 :=
                mul_le_mul hcL_le_one hα16 (pow_nonneg hα₀_pos.le 16) zero_le_one
            _ = 1 := one_mul 1
        have hsq_le : (cL * α₀ ^ 16) ^ 2 ≤ 1 :=
          pow_le_one₀ (mul_nonneg hcL_pos.le (pow_nonneg hα₀_pos.le 16)) hprod_le
        rw [pow_zero, Real.rpow_one]
        calc (cL * α₀ ^ 16) ^ 2 * (N : ℝ) ≤ 1 * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hsq_le hNr_pos.le
          _ = (N : ℝ) := one_mul _
    let M : ℕ := Nat.floor (1 / (cD * α₀ ^ 11)) + 1
    have h_not_M : ¬ CanReach M := by
      rintro ⟨N', A', hA'N', _, hN'_pos, hdens, _⟩
      have hN'r_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'_pos
      have hα'_le : (A'.card : ℝ) / (N' : ℝ) ≤ 1 := by
        rw [div_le_one hN'r_pos]
        exact_mod_cast (Finset.card_le_card hA'N').trans_eq (Finset.card_range N')
      have hstep_pos : 0 < cD * α₀ ^ 11 := mul_pos hcD_pos (pow_pos hα₀_pos 11)
      have hM_gt : 1 / (cD * α₀ ^ 11) < (M : ℝ) := by
        dsimp only [M]
        push_cast
        exact Nat.lt_floor_add_one _
      have hmul_gt : 1 < (M : ℝ) * (cD * α₀ ^ 11) := by
        have := mul_lt_mul_of_pos_right hM_gt hstep_pos
        rwa [div_mul_cancel₀ _ hstep_pos.ne'] at this
      linarith
    obtain ⟨k, hk_reach, hk_stop⟩ := exists_max_step_nat h_reach0 h_not_M
    obtain ⟨N', A', hA'N', hfree', hN'_pos, hdens', hlen'⟩ := hk_reach
    let α' : ℝ := (A'.card : ℝ) / (N' : ℝ)
    have hN'r_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'_pos
    have hα'_ge : α₀ ≤ α' := by
      have hk_nn : 0 ≤ (k : ℝ) * (cD * α₀ ^ 11) := by positivity
      change α₀ + (k : ℝ) * (cD * α₀ ^ 11) ≤ α' at hdens'
      linarith
    have hα'_pos : 0 < α' := lt_of_lt_of_le hα₀_pos hα'_ge
    have hα'_le : α' ≤ 1 := by
      rw [div_le_one hN'r_pos]
      exact_mod_cast (Finset.card_le_card hA'N').trans_eq (Finset.card_range N')
    have hA'ne : A'.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have h0 : α' = 0 := by simp [α', h_empty]
      linarith
    have hN'_lt : (N' : ℝ) < thresholdConst * α' ^ (-32 : ℤ) := by
      by_contra hnot
      have hN'_ge : thresholdConst * α' ^ (-32 : ℤ) ≤ (N' : ℝ) := not_lt.mp hnot
      obtain ⟨a₀, r, L, hr, hL₁, _, hL_len, hL_dens⟩ :=
        exists_arithProg_density_increment hA'N' hA'ne hfree' hN'_ge
      let A'' : Finset ℕ := (Finset.range L).filter fun j ↦ a₀ + j * r ∈ A'
      apply hk_stop
      refine ⟨L, A'', Finset.filter_subset _ _, threeAPFree_rescale hfree' a₀ hr L, hL₁, ?_, ?_⟩
      · have hcard'' : (A''.card : ℝ) = ((A' ∩ Finset.arithProg a₀ r L).card : ℝ) := by
          exact_mod_cast card_filter_rescale A' a₀ hr L
        have hpow11 : α₀ ^ 11 ≤ α' ^ 11 := pow_le_pow_left₀ hα₀_pos.le hα'_ge 11
        have hstep_le : cD * α₀ ^ 11 ≤ densityIncrementConst * α' ^ 11 := by
          dsimp only [cD]
          exact mul_le_mul_of_nonneg_left hpow11 hcD_pos.le
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
        rw [hcast, hcard'']
        change α₀ + ((k : ℝ) + 1) * (cD * α₀ ^ 11) ≤
          ((A' ∩ Finset.arithProg a₀ r L).card : ℝ) / (L : ℝ)
        linarith
      · have hpow16 : α₀ ^ 16 ≤ α' ^ 16 := pow_le_pow_left₀ hα₀_pos.le hα'_ge 16
        have hc_le : cL * α₀ ^ 16 ≤ lengthIncrementConst * α' ^ 16 :=
          mul_le_mul hcL_le hpow16 (pow_nonneg hα₀_pos.le 16) lengthIncrementConst_pos.le
        have hu_nn : 0 ≤ cL * α₀ ^ 16 := mul_nonneg hcL_pos.le (pow_nonneg hα₀_pos.le 16)
        have hsqrt_N' : (cL * α₀ ^ 16) * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) ≤
            Real.sqrt (N' : ℝ) := by
          have h1 : Real.sqrt ((cL * α₀ ^ 16) ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ k)) ≤
              Real.sqrt (N' : ℝ) := Real.sqrt_le_sqrt hlen'
          have h2 : Real.sqrt ((cL * α₀ ^ 16) ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ k)) =
              (cL * α₀ ^ 16) * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu_nn, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hNr_pos.le, ← pow_succ (1 / 2 : ℝ) k]
          linarith
        have h_rpow_nn : 0 ≤ (cL * α₀ ^ 16) * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) :=
          mul_nonneg hu_nn (Real.rpow_nonneg hNr_pos.le _)
        have h_rhs_nn : 0 ≤ lengthIncrementConst * α' ^ 16 :=
          mul_nonneg lengthIncrementConst_pos.le (pow_nonneg hα'_pos.le 16)
        have hmul : (cL * α₀ ^ 16) * ((cL * α₀ ^ 16) * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1))) ≤
            (lengthIncrementConst * α' ^ 16) * Real.sqrt (N' : ℝ) :=
          mul_le_mul hc_le hsqrt_N' h_rpow_nn h_rhs_nn
        have hlhs : (cL * α₀ ^ 16) ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1)) =
            (cL * α₀ ^ 16) * ((cL * α₀ ^ 16) * (N : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1))) := by ring
        linarith
    have hzpow_le : α' ^ (-32 : ℤ) ≤ α₀ ^ (-32 : ℤ) := by
      have hz1 : α' ^ (-32 : ℤ) = (α' ^ 32)⁻¹ := by
        rw [show (-32 : ℤ) = -((32 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      have hz0 : α₀ ^ (-32 : ℤ) = (α₀ ^ 32)⁻¹ := by
        rw [show (-32 : ℤ) = -((32 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      rw [hz1, hz0]
      exact inv_anti₀ (pow_pos hα₀_pos 32) (pow_le_pow_left₀ hα₀_pos.le hα'_ge 32)
    have hN_pow_lt : (N : ℝ) ^ ((1 / 2 : ℝ) ^ k) < K_const * α₀ ^ (-64 : ℤ) := by
      have hcomb : (cL * α₀ ^ 16) ^ 2 * (N : ℝ) ^ ((1 / 2 : ℝ) ^ k) <
          thresholdConst * α₀ ^ (-32 : ℤ) := by
        have h_th_le : thresholdConst * α' ^ (-32 : ℤ) ≤ thresholdConst * α₀ ^ (-32 : ℤ) :=
          mul_le_mul_of_nonneg_left hzpow_le thresholdConst_pos.le
        linarith
      have hden_pos : 0 < (cL * α₀ ^ 16) ^ 2 := by positivity
      have hdiv := (lt_div_iff₀' hden_pos).mpr hcomb
      have hid : (thresholdConst * α₀ ^ (-32 : ℤ)) / (cL * α₀ ^ 16) ^ 2 =
          K_const * α₀ ^ (-64 : ℤ) := by
        have hz32 : α₀ ^ (-32 : ℤ) = (α₀ ^ 32)⁻¹ := by
          rw [show (-32 : ℤ) = -((32 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
        have hz64 : α₀ ^ (-64 : ℤ) = (α₀ ^ 64)⁻¹ := by
          rw [show (-64 : ℤ) = -((64 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
        dsimp only [K_const]
        rw [hz32, hz64]
        field_simp [hcL_pos.ne', hα₀_pos.ne']
      rwa [hid] at hdiv
    have hα11_inv_ge : 1 ≤ (α₀ ^ 11)⁻¹ :=
      one_le_inv₀ (pow_pos hα₀_pos 11) |>.mpr (pow_le_one₀ hα₀_pos.le hα₀_le)
    have hα_inv_le : α₀⁻¹ ≤ (α₀ ^ 11)⁻¹ := by
      have hpow : α₀ ^ 11 ≤ α₀ := by
        have h10 : α₀ ^ 10 ≤ 1 := pow_le_one₀ hα₀_pos.le hα₀_le
        calc α₀ ^ 11 = α₀ * α₀ ^ 10 := by ring
          _ ≤ α₀ * 1 := mul_le_mul_of_nonneg_left h10 hα₀_pos.le
          _ = α₀ := mul_one _
      exact inv_anti₀ (pow_pos hα₀_pos 11) hpow
    have hlog1 : (1 / 2 : ℝ) ^ k * Real.log (N : ℝ) < (K_const + 64) * (α₀ ^ 11)⁻¹ := by
      have hlhs_pos : 0 < (N : ℝ) ^ ((1 / 2 : ℝ) ^ k) := Real.rpow_pos_of_pos hNr_pos _
      have hlog_lt := Real.log_lt_log hlhs_pos hN_pow_lt
      rw [Real.log_rpow hNr_pos] at hlog_lt
      have hz64 : α₀ ^ (-64 : ℤ) = (α₀⁻¹) ^ 64 := by
        rw [show (-64 : ℤ) = -((64 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_pow]
      have hlog_rhs : Real.log (K_const * α₀ ^ (-64 : ℤ)) =
          Real.log K_const + 64 * Real.log α₀⁻¹ := by
        rw [hz64, Real.log_mul hK_pos.ne' (pow_ne_zero 64 (inv_ne_zero hα₀_pos.ne')),
          Real.log_pow]
        norm_num
      have hlog_K : Real.log K_const ≤ K_const * (α₀ ^ 11)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos hK_pos
        have h2 : K_const ≤ K_const * (α₀ ^ 11)⁻¹ :=
          le_mul_of_one_le_right hK_pos.le hα11_inv_ge
        linarith
      have hlog_α : Real.log α₀⁻¹ ≤ (α₀ ^ 11)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hα₀_pos)
        linarith
      linarith
    have hlogN_lt : Real.log (N : ℝ) < (2 : ℝ) ^ k * ((K_const + 64) * (α₀ ^ 11)⁻¹) := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h := mul_lt_mul_of_pos_left hlog1 h2k_pos
      have hid : (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
        calc (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * Real.log (N : ℝ))
            = ((2 : ℝ) * (1 / 2 : ℝ)) ^ k * Real.log (N : ℝ) := by
              rw [← mul_assoc, ← mul_pow]
          _ = 1 ^ k * Real.log (N : ℝ) := by norm_num
          _ = Real.log (N : ℝ) := by simp
      linarith
    have hk_ub : (k : ℝ) ≤ cD⁻¹ * (α₀ ^ 11)⁻¹ := by
      have h1 : α₀ + (k : ℝ) * (cD * α₀ ^ 11) ≤ 1 := hdens'.trans hα'_le
      have h2 : (k : ℝ) * (cD * α₀ ^ 11) ≤ 1 := by linarith
      have hstep_pos : 0 < cD * α₀ ^ 11 := mul_pos hcD_pos (pow_pos hα₀_pos 11)
      calc (k : ℝ) ≤ 1 / (cD * α₀ ^ 11) := (le_div_iff₀ hstep_pos).mpr h2
        _ = cD⁻¹ * (α₀ ^ 11)⁻¹ := by field_simp [hcD_pos.ne', hα₀_pos.ne']
    have hlog_ll_le : Real.log (Real.log (N : ℝ)) ≤ C_exp / α₀ ^ 11 := by
      have hlog2_lt : Real.log 2 < 1 := by
        have h := Real.log_lt_log (by norm_num) Real.exp_one_gt_two
        rwa [Real.log_exp] at h
      have h2 := Real.log_lt_log hlogN_pos hlogN_lt
      have hprod_pos : (K_const + 64) * (α₀ ^ 11)⁻¹ ≠ 0 := by positivity
      rw [Real.log_mul (pow_ne_zero k (by norm_num)) hprod_pos,
        Real.log_mul (by positivity) (inv_ne_zero (pow_ne_zero 11 hα₀_pos.ne')),
        Real.log_pow] at h2
      have hk_log2 : (k : ℝ) * Real.log 2 ≤ cD⁻¹ * (α₀ ^ 11)⁻¹ := by
        calc (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hlog2_lt.le (Nat.cast_nonneg k)
          _ = (k : ℝ) := mul_one _
          _ ≤ cD⁻¹ * (α₀ ^ 11)⁻¹ := hk_ub
      have hlog_Kc : Real.log (K_const + 64) ≤ (K_const + 64) * (α₀ ^ 11)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < K_const + 64)
        have h3 : K_const + 64 ≤ (K_const + 64) * (α₀ ^ 11)⁻¹ :=
          le_mul_of_one_le_right (by positivity) hα11_inv_ge
        linarith
      have hlog_a11 : Real.log (α₀ ^ 11)⁻¹ ≤ (α₀ ^ 11)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (pow_pos hα₀_pos 11))
        linarith
      have hsum_le : Real.log (Real.log (N : ℝ)) ≤ C_exp * (α₀ ^ 11)⁻¹ := by
        dsimp only [C_exp]
        linarith
      rwa [div_eq_mul_inv]
    have hα11_le : α₀ ^ 11 ≤ C_exp / Real.log (Real.log (N : ℝ)) := by
      have hα11_pos : 0 < α₀ ^ 11 := pow_pos hα₀_pos 11
      rw [le_div_iff₀ hll_pos]
      have hmul := (le_div_iff₀ hα11_pos).mp hlog_ll_le
      linarith
    have hα₀_bound : α₀ ≤ C / (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) := by
      have hrpow_le := Real.rpow_le_rpow (pow_nonneg hα₀_pos.le 11) hα11_le
        (by norm_num : (0 : ℝ) ≤ (1 / 11 : ℝ))
      have hlhs : (α₀ ^ 11) ^ (1 / 11 : ℝ) = α₀ := by
        rw [← Real.rpow_natCast α₀ 11, ← Real.rpow_mul hα₀_pos.le,
          show ((11 : ℕ) : ℝ) * (1 / 11 : ℝ) = 1 by norm_num, Real.rpow_one]
      have hrhs : (C_exp / Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) =
          C / (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) :=
        Real.div_rpow hC_exp_pos.le hll_pos.le (1 / 11 : ℝ)
      linarith
    have hmul_N := mul_le_mul_of_nonneg_right hα₀_bound hNr_pos.le
    have hlhs_card : α₀ * (N : ℝ) = (A.card : ℝ) := by
      dsimp only [α₀]
      field_simp [hNr_pos.ne']
    have hrhs_card : C / (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) * (N : ℝ) =
        C * (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) := by ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    simp only [hAne, Finset.card_empty, Nat.cast_zero]
    have hden_pos : 0 < (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) :=
      Real.rpow_pos_of_pos hll_pos _
    positivity

/-- Quantitative double-logarithmic upper bound on `rothNumberNat N` (`cor:quantitative`,
`main_3.tex:468-474`). -/
theorem rothNumberNat_le_div_log_log_rpow :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (rothNumberNat N : ℝ) ≤ C * (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) := by
  obtain ⟨C, hC_pos, hbound⟩ := threeAPFree_card_le_div_log_log_rpow
  refine ⟨C, hC_pos, 16, fun N hN ↦ ?_⟩
  obtain ⟨t, ht_sub, ht_card, ht_free⟩ := rothNumberNat_spec N
  rw [← ht_card]
  exact hbound N hN t ht_sub ht_free

/-- Roth's theorem in `ThreeAPFree` form (`thm:roth`, `main_3.tex:45-49`). -/
theorem roth_theorem_threeAPFree {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
      α * (N : ℝ) ≤ (A.card : ℝ) → ¬ ThreeAPFree (A : Set ℕ) := by
  obtain ⟨C, hC_pos, hbound⟩ := threeAPFree_card_le_div_log_log_rpow
  let B : ℝ := C / α + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨max 16 (Nat.ceil (Real.exp (Real.exp (B ^ 11))) + 1), fun N hN A hAN hcard hfree ↦ ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge : Real.exp (Real.exp (B ^ 11)) ≤ (N : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp (Real.exp (B ^ 11)))
    have hle : (Nat.ceil (Real.exp (Real.exp (B ^ 11))) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN)
    linarith
  have hlogN : Real.exp (B ^ 11) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hN_ge; rwa [Real.log_exp] at h
  have hloglogN : B ^ 11 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hlogN; rwa [Real.log_exp] at h
  have hrpow_ge : B ≤ (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) := by
    have hpow := Real.rpow_le_rpow (pow_nonneg hB_pos.le 11) hloglogN
      (by norm_num : (0 : ℝ) ≤ (1 / 11 : ℝ))
    have hid : (B ^ 11) ^ (1 / 11 : ℝ) = B := by
      rw [← Real.rpow_natCast B 11, ← Real.rpow_mul hB_pos.le,
        show ((11 : ℕ) : ℝ) * (1 / 11 : ℝ) = 1 by norm_num, Real.rpow_one]
    linarith
  have h_le := hbound N hN16 A hAN hfree
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_div_lt : C / (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) < α := by
    have h1 := div_le_div_of_nonneg_left hC_pos.le hB_pos hrpow_ge
    have h2 : C / B < α := by
      rw [div_lt_iff₀ hB_pos]; dsimp only [B]
      have : α * (C / α + 1) = C + α := by field_simp [hα.ne']
      linarith
    exact lt_of_le_of_lt h1 h2
  have h_prod_lt : C * (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ (1 / 11 : ℝ) < α * (N : ℝ) := by
    rw [mul_div_right_comm]; exact mul_lt_mul_of_pos_right h_div_lt hNr_pos
  linarith

/-- Roth's theorem (`thm:roth`, `main_3.tex:45-49`): every sufficiently dense subset of
`Finset.range N` contains a nontrivial three-term arithmetic progression `x, x + r, x + 2 * r`
with `r ≠ 0`. -/
theorem roth_theorem {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
      α * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ x r : ℕ, r ≠ 0 ∧ x ∈ A ∧ x + r ∈ A ∧ x + 2 * r ∈ A := by
  obtain ⟨N₀, hN₀⟩ := roth_theorem_threeAPFree hα
  refine ⟨N₀, fun N hN A hAN hcard ↦ ?_⟩
  have hnot := hN₀ N hN A hAN hcard
  rw [threeAPFree_iff_eq_right] at hnot
  push Not at hnot
  obtain ⟨a, ha, b, hb, c, hc, heq, hne⟩ := hnot
  rcases lt_or_gt_of_ne hne with hac | hca
  · refine ⟨a, b - a, by omega, ha, ?_, ?_⟩
    · rwa [show a + (b - a) = b by omega]
    · rwa [show a + 2 * (b - a) = c by omega]
  · refine ⟨c, b - c, by omega, hc, ?_, ?_⟩
    · rwa [show c + (b - c) = b by omega]
    · rwa [show c + 2 * (b - c) = a by omega]

end QuantitativeAndRoth

section NonVacuityWitnesses

/-- Concrete 3AP-free witness `{0, 1, 3, 4} ⊆ Finset.range 16`, certifying
`4 ≤ rothNumberNat 16`. -/
theorem threeAPFree_witness_range_16 :
    ({0, 1, 3, 4} : Finset ℕ) ⊆ Finset.range 16 ∧
    ThreeAPFree (({0, 1, 3, 4} : Finset ℕ) : Set ℕ) ∧
    4 ≤ rothNumberNat 16 := by
  have hsub : ({0, 1, 3, 4} : Finset ℕ) ⊆ Finset.range 16 := by decide
  have hfree : ThreeAPFree (({0, 1, 3, 4} : Finset ℕ) : Set ℕ) := by
    intro a ha b hb c hc heq
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;> omega
  have hroth : 4 ≤ rothNumberNat 16 :=
    hfree.le_rothNumberNat ({0, 1, 3, 4} : Finset ℕ)
      (fun x hx ↦ Finset.mem_range.mp (hsub hx)) (by decide)
  exact ⟨hsub, hfree, hroth⟩

/-- Concrete refutation that `{0, 1, 2}` is `ThreeAPFree`. -/
theorem not_threeAPFree_zero_one_two :
    ¬ ThreeAPFree (({0, 1, 2} : Finset ℕ) : Set ℕ) := by
  intro h
  have heq := h (by simp : (0 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
    (by simp : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
    (by simp : (2 : ℕ) ∈ ({0, 1, 2} : Finset ℕ)) (by norm_num : 0 + 2 = 1 + 1)
  omega

/-- Concrete finite check applying `balancedFn`, `corrEnergy`, and `sum_corrFn_mul_nonneg` on
`{0, 1, 3, 4} ⊆ Finset.range 16` with prime modulus `m = 67`. -/
theorem roth_witness_example :
    let A : Finset ℕ := {0, 1, 3, 4}
    Nat.Prime 67 ∧
    (∑ x : ZMod 67, balancedFn 16 67 A x = 0) ∧
    ((9 : ℝ) ≤ corrEnergy (balancedFn 16 67 A)) ∧
    (∀ h k : ZMod 67,
      0 ≤ ∑ d : ZMod 67,
        corrFn (balancedFn 16 67 A) (h * d) * corrFn (balancedFn 16 67 A) (k * d)) := by
  intro A
  have hm : Nat.Prime 67 := by decide
  have : Fact (Nat.Prime 67) := ⟨hm⟩
  have hsub := threeAPFree_witness_range_16.1
  have hsum0 : ∑ x : ZMod 67, balancedFn 16 67 A x = 0 :=
    sum_balancedFn (by omega) (by omega) hsub
  have hcorr0 : corrFn (balancedFn 16 67 A) 0 = 3 := by
    rw [corrFn_zero, sum_sq_balancedFn (by omega) (by omega) hsub]
    have hcard : A.card = 4 := by decide
    rw [hcard]; norm_num
  have hE9 : (9 : ℝ) ≤ corrEnergy (balancedFn 16 67 A) := by
    have h := corrFn_zero_sq_le_corrEnergy (balancedFn 16 67 A)
    rw [hcorr0] at h; linarith
  exact ⟨hm, hsum0, hE9, sum_corrFn_mul_nonneg (balancedFn 16 67 A)⟩

/-- Joint non-vacuity witness for `exists_arithProg_density_increment` (`prop:increment`) and
`corrEnergy_balancedFn_ge` (`lem:energy`): via `Behrend.roth_lower_bound`, there exist `N` and
a nonempty `ThreeAPFree` subset `A ⊆ Finset.range N` satisfying
`thresholdConst * (A.card / N) ^ (-32 : ℤ) ≤ N`. -/
theorem exists_nonvacuous_density_increment_input :
    ∃ N : ℕ, ∃ A : Finset ℕ, A ⊆ Finset.range N ∧ A.Nonempty ∧ ThreeAPFree (A : Set ℕ) ∧
      thresholdConst * (((A.card : ℝ) / (N : ℝ)) ^ (-32 : ℤ)) ≤ (N : ℝ) := by
  let N : ℕ := Nat.ceil (Real.exp (130 ^ 2 : ℝ))
  have hN_exp : Real.exp (130 ^ 2 : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_exp
    exact Nat.cast_pos.mp this
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h_logN : (130 ^ 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hN_exp
    rwa [Real.log_exp] at h
  have h_logN_nn : 0 ≤ Real.log (N : ℝ) := by linarith
  let u : ℝ := Real.sqrt (Real.log (N : ℝ))
  have hu_ge : 130 ≤ u := Real.le_sqrt_of_sq_le h_logN
  have hu_sq : u ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt h_logN_nn
  have h_behrend : (N : ℝ) * Real.exp (-4 * u) ≤ (rothNumberNat N : ℝ) := by
    simpa only [u] using Behrend.roth_lower_bound (N := N)
  have h_roth_pos : 0 < rothNumberNat N := by
    have hpos_r : (0 : ℝ) < (rothNumberNat N : ℝ) :=
      lt_of_lt_of_le (mul_pos hNr_pos (Real.exp_pos _)) h_behrend
    exact Nat.cast_pos.mp hpos_r
  obtain ⟨A, hAN, hcard, hfree⟩ := rothNumberNat_spec N
  have hAne : A.Nonempty := Finset.card_pos.mp (hcard ▸ h_roth_pos)
  let α : ℝ := (A.card : ℝ) / (N : ℝ)
  have hα_ge : Real.exp (-4 * u) ≤ α := by
    dsimp only [α]
    rw [hcard, le_div_iff₀ hNr_pos, mul_comm]
    exact h_behrend
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.exp_pos _) hα_ge
  have hα32_le : α ^ (-32 : ℤ) ≤ Real.exp (128 * u) := by
    have hzpow : α ^ (-32 : ℤ) = (α ^ 32)⁻¹ := by
      rw [show (-32 : ℤ) = -((32 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    have hexp_pow : Real.exp (-4 * u) ^ 32 = Real.exp (-(128 * u)) := by
      rw [← Real.exp_nat_mul (-4 * u) 32]
      congr 1
      ring
    rw [hzpow]
    calc (α ^ 32)⁻¹ ≤ (Real.exp (-4 * u) ^ 32)⁻¹ :=
          inv_anti₀ (pow_pos (Real.exp_pos _) 32)
            (pow_le_pow_left₀ (Real.exp_pos _).le hα_ge 32)
      _ = (Real.exp (-(128 * u)))⁻¹ := by rw [hexp_pow]
      _ = Real.exp (128 * u) := by rw [Real.exp_neg, inv_inv]
  have h_th_le : thresholdConst ≤ Real.exp (152 : ℝ) := by
    have h_num : thresholdConst ≤ (2 : ℝ) ^ 152 := by
      rw [thresholdConst_def]
      norm_num
    have h_two_exp : (2 : ℝ) ^ (152 : ℕ) ≤ Real.exp (152 : ℝ) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      calc (2 : ℝ) ^ (152 : ℕ) ≤ (Real.exp 1) ^ (152 : ℕ) :=
            pow_le_pow_left₀ zero_le_two h1 152
        _ = Real.exp ((152 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 152).symm
        _ = Real.exp (152 : ℝ) := by norm_num
    exact h_num.trans h_two_exp
  have h_exp_sum : (152 : ℝ) + 128 * u ≤ Real.log (N : ℝ) := by
    rw [← hu_sq]
    nlinarith
  have h_prod : thresholdConst * α ^ (-32 : ℤ) ≤ (N : ℝ) := by
    calc thresholdConst * α ^ (-32 : ℤ)
        ≤ Real.exp (152 : ℝ) * Real.exp (128 * u) :=
          mul_le_mul h_th_le hα32_le (zpow_nonneg hα_pos.le _) (Real.exp_pos _).le
      _ = Real.exp (152 + 128 * u) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr h_exp_sum
      _ = (N : ℝ) := Real.exp_log hNr_pos
  exact ⟨N, A, hAN, hAne, hfree, h_prod⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_19310
