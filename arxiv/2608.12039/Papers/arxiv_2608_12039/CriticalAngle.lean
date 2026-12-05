module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Search and Rescue on the Plane", arXiv:2608.12039,
   https://arxiv.org/abs/2608.12039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12039.OptimalCheckpoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Critical Angle `θ^*` and Global Optimality (Theorem `thm:main_general`)

This module formalizes Section 3.3 (`thm:critical_angle`) and Section 1.3 (`alg:optimal_general`,
`thm:main_general`) of *Search and Rescue on the Plane* (`arXiv:2608.12039`), together with the
full boundary cases (`θ = 0`, `θ = π / 2`, `θ = ±π`), Theorem `thm:algorithm_form` on `[-π, π]`,
and concrete intended-domain non-vacuity witnesses.

## Main definitions

* `crA0Closed`: closed-form competitive ratio `(3 + 2 √(1 - cos θ)) / (1 + √(1 - cos θ))²` of `A_0`
  (Equation `eq:cr_a0`).
* `dOptA0`: exact maximizer `(2 + √(1 - cos θ)) / (2 (1 + √(1 - cos θ)))` of `CR(0, d, θ)`
  (Equation `eq:d_opt_a0`).
* `gammaStar`: the unique real root `γ^* = (-8 + ∛(1864 - 312 √33) + 2 ∛(233 + 39 √33)) / 12` of
  `4 γ³ + 8 γ² - 11 = 0` (Equations `eq:critical_cubic` and `eq:gamma_star`).
* `thetaStar`: the critical angle `θ^* = arccos γ^*` (Theorem `thm:critical_angle`).
* `algOptimal`: Algorithm 1 (`alg:optimal_general`) for an agent starting at `P_{θ,r}` (`r > 0`).

## Main results

* `crAs_zero_eq`: `CR(A_0, θ) = (3 + 2 √(1 - cos θ)) / (1 + √(1 - cos θ))²` (Equation `eq:cr_a0`).
* `crAs_kTheta_eq`: `CR(A_{k_θ}, θ) = crKClosed θ` for `θ ∈ (0, π / 2]`.
* `gammaStar_cubic`, `gammaStar_mem_Ioo`, `thetaStar_mem_Ioo`: exact algebraic characterization of
  `γ^*` and `θ^*`.
* `thetaStar_unique`, `algAs_kTheta_isOptimal_of_le_thetaStar`,
  `algAs_zero_isOptimal_of_ge_thetaStar`: **Theorem 3.9 (`thm:critical_angle`)**.
* `exists_algAs_isOptimal`: **Theorem 2.2 (`thm:algorithm_form`)** for all `θ ∈ [-π, π]`.
* `algOptimal_isOptimal`: **Theorem 1.1 (`thm:main_general`)** for all `θ ∈ [-π, π]` and `r > 0`.
-/

public section

namespace Papers.arxiv_2608_12039

open scoped ENNReal

/-- Closed-form competitive ratio `(3 + 2 √(1 - cos θ)) / (1 + √(1 - cos θ))²` of Algorithm `A_0`
(`main.tex`, Equation `eq:cr_a0`). -/
public noncomputable def crA0Closed (θ : ℝ) : ℝ :=
  (3 + 2 * Real.sqrt (1 - Real.cos θ)) / (1 + Real.sqrt (1 - Real.cos θ)) ^ 2

/-- Optimal object distance `(2 + √(1 - cos θ)) / (2 (1 + √(1 - cos θ)))` maximizing `CR(0, d, θ)`
(`main.tex`, Equation `eq:d_opt_a0`, continuously extended across `θ = π / 2`). -/
public noncomputable def dOptA0 (θ : ℝ) : ℝ :=
  (2 + Real.sqrt (1 - Real.cos θ)) / (2 * (1 + Real.sqrt (1 - Real.cos θ)))

/-- Critical cosine `γ^*` (`main.tex`, Equation `eq:gamma_star`), the unique real root of
`4 γ³ + 8 γ² - 11 = 0`:
`(-8 + (1864 - 312 √33)^(1/3) + 2 (233 + 39 √33)^(1/3)) / 12`. -/
public noncomputable def gammaStar : ℝ :=
  (-8 + (1864 - 312 * Real.sqrt 33) ^ ((1 : ℝ) / 3) +
    2 * (233 + 39 * Real.sqrt 33) ^ ((1 : ℝ) / 3)) / 12

/-- Critical angle `θ^* = arccos γ^*` (`main.tex`, Theorem `thm:critical_angle`). -/
public noncomputable def thetaStar : ℝ :=
  Real.arccos gammaStar

section ClosedFormA0

/-- `dOptA0 θ` equals the paper's Equation `eq:d_opt_a0` formula
`(1 + cos θ - √(1 - cos θ)) / (2 cos θ)` whenever `cos θ ≠ 0`. -/
public theorem dOptA0_eq_paper {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    dOptA0 θ = (1 + Real.cos θ - Real.sqrt (1 - Real.cos θ)) / (2 * Real.cos θ) := by
  unfold dOptA0
  set u := Real.sqrt (1 - Real.cos θ)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - Real.cos θ := Real.sq_sqrt (by linarith [Real.cos_le_one θ])
  have hd1 : 2 * (1 + u) ≠ 0 := by linarith
  have hd2 : 2 * Real.cos θ ≠ 0 := mul_ne_zero two_ne_zero hcos
  rw [div_eq_div_iff hd1 hd2]
  have hcos_eq : Real.cos θ = 1 - u ^ 2 := by linarith
  rw [hcos_eq]
  ring

/-- `0 < dOptA0 θ` for all `θ : ℝ`. -/
public theorem dOptA0_pos (θ : ℝ) : 0 < dOptA0 θ := by
  unfold dOptA0
  have hu : 0 ≤ Real.sqrt (1 - Real.cos θ) := Real.sqrt_nonneg _
  positivity

/-- Exact value of `ρ(θ, dOptA0 θ)`. -/
public theorem rho_dOptA0 (θ : ℝ) :
    rho θ (dOptA0 θ) =
      Real.sqrt (1 - Real.cos θ) * (3 + 2 * Real.sqrt (1 - Real.cos θ)) /
        (2 * (1 + Real.sqrt (1 - Real.cos θ))) := by
  set u := Real.sqrt (1 - Real.cos θ)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - Real.cos θ := Real.sq_sqrt (by linarith [Real.cos_le_one θ])
  have hcos_eq : Real.cos θ = 1 - u ^ 2 := by linarith
  have h1u : 1 + u ≠ 0 := by linarith
  rw [rho_eq, Real.sqrt_eq_iff_eq_sq (rho_radicand_nonneg θ (dOptA0 θ)) (by positivity)]
  unfold dOptA0
  change 1 - 2 * ((2 + u) / (2 * (1 + u))) * Real.cos θ + ((2 + u) / (2 * (1 + u))) ^ 2 =
    (u * (3 + 2 * u) / (2 * (1 + u))) ^ 2
  rw [hcos_eq]
  field_simp
  ring

/-- Exact value `CR(0, dOptA0 θ, θ) = crA0Closed θ` for all `θ : ℝ`. -/
public theorem crRatio_zero_dOptA0 (θ : ℝ) :
    crRatio 0 (dOptA0 θ) θ = crA0Closed θ := by
  set u := Real.sqrt (1 - Real.cos θ)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have h1u : 1 + u ≠ 0 := by linarith
  rw [crRatio_eq, alpha_zero, rho_dOptA0 θ]
  unfold dOptA0 crA0Closed
  field_simp
  ring

/-- Algebraic sum-of-squares upper bound: `CR(0, d, θ) ≤ crA0Closed θ` for all `θ` and `d ≥ 0`. -/
public theorem crRatio_zero_le_crA0Closed (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    crRatio 0 d θ ≤ crA0Closed θ := by
  set u := Real.sqrt (1 - Real.cos θ)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - Real.cos θ := Real.sq_sqrt (by linarith [Real.cos_le_one θ])
  have hcos_eq : Real.cos θ = 1 - u ^ 2 := by linarith
  have h2mu2 : 0 ≤ 2 - u ^ 2 := by linarith [Real.neg_one_le_cos θ]
  have hden_pos : 0 < rho θ d + d := lt_of_lt_of_le one_pos (one_le_rho_add θ hd)
  rw [crRatio_eq, alpha_zero, crA0Closed, div_le_div_iff₀ hden_pos (by positivity)]
  have hgoal : (1 + u) ^ 2 + d * (2 * u ^ 2 + 2 * u - 1) ≤ (3 + 2 * u) * rho θ d := by
    by_cases hL : (1 + u) ^ 2 + d * (2 * u ^ 2 + 2 * u - 1) ≤ 0
    · exact le_trans hL (mul_nonneg (by linarith) (rho_nonneg θ d))
    · push Not at hL
      have hsos : ((3 + 2 * u) * rho θ d) ^ 2 -
          ((1 + u) ^ 2 + d * (2 * u ^ 2 + 2 * u - 1)) ^ 2 =
          (2 - u ^ 2) * (2 * (1 + u) * d - (2 + u)) ^ 2 := by
        have hsq : rho θ d ^ 2 = 1 - 2 * d * (1 - u ^ 2) + d ^ 2 := by
          rw [rho_sq, hcos_eq]
        linear_combination (3 + 2 * u) ^ 2 * hsq
      have hsq_ge : ((1 + u) ^ 2 + d * (2 * u ^ 2 + 2 * u - 1)) ^ 2 ≤
          ((3 + 2 * u) * rho θ d) ^ 2 := by
        have : 0 ≤ (2 - u ^ 2) * (2 * (1 + u) * d - (2 + u)) ^ 2 := by positivity
        linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 + 2 * u) (rho_nonneg θ d)]
  linarith

/-- **Equation `eq:cr_a0`**: For every `θ ∈ (0, π)`,
`CR(A_0, θ) = (3 + 2 √(1 - cos θ)) / (1 + √(1 - cos θ))²`. -/
public theorem crAs_zero_eq {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    crAs 0 θ = crA0Closed θ := by
  have hcr : crAs 0 θ = crGt 0 θ := by
    rw [crAs_eq_max, crLeq_zero, max_eq_right (le_trans zero_le_one (one_le_crGt_zero hθ0 hθπ))]
  rw [hcr]
  apply le_antisymm
  · exact crGt_le_of_forall fun d hd ↦ crRatio_zero_le_crA0Closed θ (le_of_lt hd)
  · rw [← crRatio_zero_dOptA0 θ]
    exact crRatio_le_crGt hθ0 hθπ le_rfl (dOptA0_pos θ)

/-- Exact closed form of `CR(A_{k_θ}, θ)` for all `θ ∈ (0, π / 2]`:
`CR(A_{k_θ}, θ) = crKClosed θ = (1 + cos θ + √((1 + cos θ)² + 4)) / 2`. -/
public theorem crAs_kTheta_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ ≤ Real.pi / 2) :
    crAs (kTheta θ) θ = crKClosed θ := by
  have hθπ : θ < Real.pi := by linarith [Real.pi_pos]
  have hg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ2⟩
  have hk_pos : 0 < kTheta θ := kTheta_pos θ
  have hrad : 0 ≤ 1 + alpha (kTheta θ) θ * Real.cos θ := by
    have : 0 ≤ alpha (kTheta θ) θ * Real.cos θ :=
      mul_nonneg (le_of_lt (alpha_pos (le_of_lt hk_pos) θ)) hg
    linarith
  -- Show `dMinus (kTheta θ) θ ≤ kTheta θ`
  have hdm_le : dMinus (kTheta θ) θ ≤ kTheta θ := by
    rcases lt_or_eq_of_le hθ2 with hlt2 | rfl
    · rcases exists_fixedPoint_dMinus hθ0 hθπ with ⟨l, hl_pos, hl_rad, hl_eq⟩
      have hl_lt_k : l < kTheta θ := by
        have hstrict := crRatio_strictMonoOn_le_dMinus hθ0 hθπ (le_of_lt hl_pos)
          (le_of_lt hl_rad)
        have hlt_cr := hstrict ⟨le_rfl, by rw [hl_eq]; exact le_of_lt hl_pos⟩
          ⟨by rw [hl_eq]; exact le_of_lt hl_pos, le_rfl⟩ (by rw [hl_eq]; exact hl_pos)
        have hα_lt : alpha l θ < crRatio l l θ := by simpa [crRatio_zero, hl_eq] using hlt_cr
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith [crRatio_kTheta_self_eq hg]
        · linarith [crRatio_self_lt_alpha_of_gt_kTheta hθ0 hlt2 hgt]
      have hrad_k : 0 < 1 + alpha (kTheta θ) θ * Real.cos θ := by
        have hg_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt2⟩
        have : 0 < alpha (kTheta θ) θ * Real.cos θ := mul_pos (alpha_pos (le_of_lt hk_pos) θ) hg_pos
        linarith
      have hanti := dMinus_strictAntiOn hθ0 hθπ ⟨le_of_lt hl_pos, hl_rad⟩
        ⟨le_of_lt hk_pos, hrad_k⟩ hl_lt_k
      linarith
    · -- `θ = π / 2`: `k = 1 / 2`, `alpha = (1 + √5) / 2`, `dMinus = (4 - α²) / (4 α) < 1 / 2`
      rw [dMinus_pi_div_two (le_of_lt hk_pos), alpha_kTheta_eq hg, crKClosed_eq,
        Real.cos_pi_div_two]
      have hk_half : kTheta (Real.pi / 2) = 1 / 2 := by
        rw [kTheta_eq_of_cos_nonneg (by simp)]
        simp
        norm_num
      rw [hk_half]
      have h5 : 2 < Real.sqrt 5 := by
        calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      rw [show (1 + (0 : ℝ)) ^ 2 + 4 = 5 by norm_num, add_zero]
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  rw [crAs_eq_max_alpha hθ0 hθπ (le_of_lt hk_pos), crGt_eq hθ0 hθπ (le_of_lt hk_pos)]
  have hnot : ¬ (0 ≤ 1 + alpha (kTheta θ) θ * Real.cos θ ∧
      kTheta θ < dMinus (kTheta θ) θ) := fun h ↦ by linarith [h.2]
  simp only [hnot, ↓reduceIte, crRatio_kTheta_self_eq hg, max_self]
  exact alpha_kTheta_eq hg

/-- `crA0Closed` is strictly decreasing on `[0, π]`. -/
public theorem crA0Closed_strictAntiOn : StrictAntiOn crA0Closed (Set.Icc 0 Real.pi) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  have hcos_lt : Real.cos θ₂ < Real.cos θ₁ := Real.strictAntiOn_cos h₁ h₂ hlt
  set u₁ := Real.sqrt (1 - Real.cos θ₁)
  set u₂ := Real.sqrt (1 - Real.cos θ₂)
  have hu₁ : 0 ≤ u₁ := Real.sqrt_nonneg _
  have hu₂ : 0 ≤ u₂ := Real.sqrt_nonneg _
  have hu_lt : u₁ < u₂ :=
    Real.sqrt_lt_sqrt (by linarith [Real.cos_le_one θ₁]) (by linarith)
  have hrew : ∀ u : ℝ, 0 ≤ u → (3 + 2 * u) / (1 + u) ^ 2 = 2 / (1 + u) + 1 / (1 + u) ^ 2 := by
    intro u hu
    have hne : 1 + u ≠ 0 := by linarith
    field_simp
    ring
  unfold crA0Closed
  rw [hrew u₁ hu₁, hrew u₂ hu₂]
  have h1 : 2 / (1 + u₂) < 2 / (1 + u₁) :=
    div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  have h2 : 1 / (1 + u₂) ^ 2 < 1 / (1 + u₁) ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  linarith

end ClosedFormA0

section CriticalCubic

/-- `gammaStar` is a root of the cubic `4 γ³ + 8 γ² - 11 = 0` (`main.tex`, Equation
`eq:critical_cubic`). -/
public theorem gammaStar_cubic :
    4 * gammaStar ^ 3 + 8 * gammaStar ^ 2 - 11 = 0 := by
  have h33_nonneg : (0 : ℝ) ≤ 33 := by norm_num
  have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt h33_nonneg
  have h33_lt : 39 * Real.sqrt 33 < 233 := by
    have hsq : (39 * Real.sqrt 33) ^ 2 < 233 ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 33]
  have hA_pos : 0 < 233 - 39 * Real.sqrt 33 := by linarith
  have hB_pos : 0 < 233 + 39 * Real.sqrt 33 := by linarith [Real.sqrt_nonneg 33]
  set a : ℝ := (233 - 39 * Real.sqrt 33) ^ ((1 : ℝ) / 3)
  set b : ℝ := (233 + 39 * Real.sqrt 33) ^ ((1 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hA_pos _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hB_pos _
  have ha3 : a ^ 3 = 233 - 39 * Real.sqrt 33 := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul (le_of_lt hA_pos)]
    norm_num
  have hb3 : b ^ 3 = 233 + 39 * Real.sqrt 33 := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul (le_of_lt hB_pos)]
    norm_num
  have hab3 : (a * b) ^ 3 = 16 ^ 3 := by
    rw [mul_pow, ha3, hb3]
    nlinarith
  have hab : a * b = 16 := by
    have hsub : (a * b - 16) * ((a * b) ^ 2 + 16 * (a * b) + 256) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h0 | hpos
    · linarith
    · exfalso
      have : 0 < (a * b) ^ 2 + 16 * (a * b) + 256 := by positivity
      linarith
  have h8 : (1864 - 312 * Real.sqrt 33) ^ ((1 : ℝ) / 3) = 2 * a := by
    have hfac : 1864 - 312 * Real.sqrt 33 = 8 * (233 - 39 * Real.sqrt 33) := by ring
    rw [hfac, Real.mul_rpow (by norm_num) (le_of_lt hA_pos)]
    have h8cbrt : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
      have h23 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h23, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h8cbrt]
  have hgs : gammaStar = (-4 + (a + b)) / 6 := by
    unfold gammaStar
    rw [h8]
    ring
  rw [hgs]
  have ht3 : (a + b) ^ 3 = 466 + 48 * (a + b) := by
    calc (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * (a * b) * (a + b) := by ring
      _ = (233 - 39 * Real.sqrt 33) + (233 + 39 * Real.sqrt 33) + 3 * 16 * (a + b) := by
          rw [ha3, hb3, hab]
      _ = 466 + 48 * (a + b) := by ring
  linear_combination (1 / 54 : ℝ) * ht3

/-- Strict monotonicity of the cubic `γ ↦ 4 γ³ + 8 γ² - 11` on `[0, ∞)`. -/
private theorem cubic_strictMonoOn :
    StrictMonoOn (fun g : ℝ ↦ 4 * g ^ 3 + 8 * g ^ 2 - 11) (Set.Ici 0) := by
  intro x hx y hy hlt
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have h1 : x ^ 2 < y ^ 2 := by nlinarith
  have h2 : x ^ 3 < y ^ 3 := by nlinarith
  linarith

/-- `gammaStar ∈ (0, 1)`. -/
public theorem gammaStar_mem_Ioo : 0 < gammaStar ∧ gammaStar < 1 := by
  have h33_nonneg : (0 : ℝ) ≤ 33 := by norm_num
  have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt h33_nonneg
  have h33_lt : 39 * Real.sqrt 33 < 233 := by
    have hsq : (39 * Real.sqrt 33) ^ 2 < 233 ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 33]
  have hA_pos : 0 < 1864 - 312 * Real.sqrt 33 := by linarith
  have hB_gt : 64 < 233 + 39 * Real.sqrt 33 := by linarith [Real.sqrt_nonneg 33]
  have hpos1 : 0 < (1864 - 312 * Real.sqrt 33) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hA_pos _
  have hgt4 : 4 < (233 + 39 * Real.sqrt 33) ^ ((1 : ℝ) / 3) := by
    have h4 : (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := by
      have h64 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h64, ← Real.rpow_natCast (4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]
    exact Real.rpow_lt_rpow (by norm_num) hB_gt (by norm_num)
  have hgs_pos : 0 < gammaStar := by
    unfold gammaStar
    linarith
  have hgs_lt1 : gammaStar < 1 := by
    by_contra hge
    push Not at hge
    have hmono := cubic_strictMonoOn.monotoneOn zero_le_one (le_of_lt hgs_pos) hge
    have hc1 : (4 * (1 : ℝ) ^ 3 + 8 * 1 ^ 2 - 11 : ℝ) = 1 := by norm_num
    linarith [gammaStar_cubic]
  exact ⟨hgs_pos, hgs_lt1⟩

/-- Tight rational enclosure `963 / 1000 < gammaStar < 964 / 1000`. -/
public theorem gammaStar_bounds : (963 : ℝ) / 1000 < gammaStar ∧ gammaStar < 964 / 1000 := by
  have hgs := gammaStar_mem_Ioo
  have hcub := gammaStar_cubic
  constructor
  · by_contra hle
    push Not at hle
    have hmono := cubic_strictMonoOn.monotoneOn (le_of_lt hgs.1) (by norm_num) hle
    norm_num at hmono
    linarith
  · by_contra hge
    push Not at hge
    have hmono := cubic_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hgs.1) hge
    norm_num at hmono
    linarith

/-- `cos thetaStar = gammaStar`. -/
@[simp] public theorem cos_thetaStar : Real.cos thetaStar = gammaStar := by
  unfold thetaStar
  exact Real.cos_arccos (by linarith [gammaStar_mem_Ioo.1]) (le_of_lt gammaStar_mem_Ioo.2)

/-- `thetaStar ∈ (0, π / 2)`. -/
public theorem thetaStar_mem_Ioo : 0 < thetaStar ∧ thetaStar < Real.pi / 2 := by
  unfold thetaStar
  have h := gammaStar_mem_Ioo
  exact ⟨Real.arccos_pos.mpr h.2, Real.arccos_lt_pi_div_two.mpr h.1⟩

/-- Core algebraic sign equivalence on `[0, π / 2]`: the sign of `crA0Closed θ - crKClosed θ`
matches the sign of `4 cos³ θ + 8 cos² θ - 11`. -/
private theorem crA0_vs_crK_sign {θ : ℝ} (hg : 0 ≤ Real.cos θ) :
    (crA0Closed θ = crKClosed θ ↔ 4 * Real.cos θ ^ 3 + 8 * Real.cos θ ^ 2 - 11 = 0) ∧
    (crKClosed θ ≤ crA0Closed θ ↔ 0 ≤ 4 * Real.cos θ ^ 3 + 8 * Real.cos θ ^ 2 - 11) ∧
    (crA0Closed θ ≤ crKClosed θ ↔ 4 * Real.cos θ ^ 3 + 8 * Real.cos θ ^ 2 - 11 ≤ 0) := by
  set g := Real.cos θ
  set u := Real.sqrt (1 - g)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - g := Real.sq_sqrt (by linarith [Real.cos_le_one θ])
  have hu_le1 : u ≤ 1 := by
    have hsq : u ^ 2 ≤ 1 ^ 2 := by linarith
    nlinarith
  have hg_eq : g = 1 - u ^ 2 := by linarith
  set M0 := crA0Closed θ
  set Mk := crKClosed θ
  have hM0_pos : 0 < M0 := by
    dsimp only [M0, crA0Closed]
    have : 0 ≤ Real.sqrt (1 - Real.cos θ) := Real.sqrt_nonneg _
    positivity
  have hMk_pos : 0 < Mk := lt_of_lt_of_le one_pos (crKClosed_bounds θ).1
  have hMk_sq : Mk ^ 2 - (1 + g) * Mk - 1 = 0 := by linarith [crKClosed_sq θ]
  -- `M0² - (1 + g) M0 - 1 = (M0 - Mk) * (M0 + Mk - (1 + g))` with `M0 + Mk - (1 + g) > 0`
  have hfac_M : M0 ^ 2 - (1 + g) * M0 - 1 = (M0 - Mk) * (M0 + Mk - (1 + g)) := by
    linear_combination hMk_sq
  have hsum_pos : 0 < M0 + Mk - (1 + g) := by
    have hM0_ge : 5 / 4 ≤ M0 := by
      have hdef : M0 = (3 + 2 * u) / (1 + u) ^ 2 := rfl
      rw [hdef, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hMk_ge : 1 ≤ Mk := (crKClosed_bounds θ).1
    have hg_le : g ≤ 1 := Real.cos_le_one θ
    linarith
  -- `P(u) = (1 + u)⁴ * (M0² - (1 + g) M0 - 1) = 2 - 8 u - 13 u² + 6 u⁴ + 2 u⁵`
  set P : ℝ := 2 - 8 * u - 13 * u ^ 2 + 6 * u ^ 4 + 2 * u ^ 5
  set Pneg : ℝ := 2 + 8 * u - 13 * u ^ 2 + 6 * u ^ 4 - 2 * u ^ 5
  have hP_eq : P = (1 + u) ^ 4 * (M0 ^ 2 - (1 + g) * M0 - 1) := by
    have h1u : 1 + u ≠ 0 := by linarith
    have hM0_def : M0 = (3 + 2 * u) / (1 + u) ^ 2 := rfl
    rw [hM0_def, hg_eq]
    dsimp only [P]
    field_simp
    ring
  have hPneg_pos : 0 < Pneg := by
    have hrew : Pneg =
        1 + (1 - u) * (1 + 4 * u * (1 - u) + 4 * u * (1 - u ^ 2) + u + 2 * u ^ 4) := by
      dsimp only [Pneg]; ring
    rw [hrew]
    have h1mu : 0 ≤ 1 - u := by linarith
    have h1mu2 : 0 ≤ 1 - u ^ 2 := by nlinarith
    have hinner : 0 < 1 + 4 * u * (1 - u) + 4 * u * (1 - u ^ 2) + u + 2 * u ^ 4 := by
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
    nlinarith
  have hprod : P * Pneg = (1 + g) ^ 2 * (4 * g ^ 3 + 8 * g ^ 2 - 11) := by
    dsimp only [P, Pneg]
    rw [hg_eq]
    ring
  have h1pg2_pos : 0 < (1 + g) ^ 2 := by positivity
  have h1u4_pos : 0 < (1 + u) ^ 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hEq
      have hQ0 : M0 ^ 2 - (1 + g) * M0 - 1 = 0 := by rw [hfac_M, hEq, sub_self, zero_mul]
      have hP0 : P = 0 := by rw [hP_eq, hQ0, mul_zero]
      have h0 : (1 + g) ^ 2 * (4 * g ^ 3 + 8 * g ^ 2 - 11) = 0 := by rw [← hprod, hP0, zero_mul]
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt h1pg2_pos)
    · intro hcub
      have hP0 : P = 0 := by
        have h0 : P * Pneg = 0 := by rw [hprod, hcub, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hPneg_pos)
      have hQ0 : M0 ^ 2 - (1 + g) * M0 - 1 = 0 := by
        have h0 : (1 + u) ^ 4 * (M0 ^ 2 - (1 + g) * M0 - 1) = 0 := by rw [← hP_eq, hP0]
        exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt h1u4_pos)
      rw [hfac_M] at hQ0
      have hsub := (mul_eq_zero.mp hQ0).resolve_right (ne_of_gt hsum_pos)
      linarith
  · constructor
    · intro hle
      have hQ : 0 ≤ M0 ^ 2 - (1 + g) * M0 - 1 := by
        rw [hfac_M]; exact mul_nonneg (by linarith) (le_of_lt hsum_pos)
      have hP : 0 ≤ P := by rw [hP_eq]; exact mul_nonneg (le_of_lt h1u4_pos) hQ
      have hpr : 0 ≤ (1 + g) ^ 2 * (4 * g ^ 3 + 8 * g ^ 2 - 11) := by
        rw [← hprod]; exact mul_nonneg hP (le_of_lt hPneg_pos)
      exact nonneg_of_mul_nonneg_right hpr h1pg2_pos
    · intro hcub
      have hP : 0 ≤ P := by
        have hpr : 0 ≤ P * Pneg := by rw [hprod]; exact mul_nonneg (le_of_lt h1pg2_pos) hcub
        exact nonneg_of_mul_nonneg_left hpr hPneg_pos
      have hQ : 0 ≤ M0 ^ 2 - (1 + g) * M0 - 1 := by
        rw [hP_eq] at hP
        exact nonneg_of_mul_nonneg_right hP h1u4_pos
      rw [hfac_M] at hQ
      have hsub : 0 ≤ M0 - Mk := nonneg_of_mul_nonneg_left hQ hsum_pos
      linarith
  · constructor
    · intro hle
      have hQ : M0 ^ 2 - (1 + g) * M0 - 1 ≤ 0 := by
        rw [hfac_M]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hsum_pos)
      have hP : P ≤ 0 := by rw [hP_eq]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1u4_pos) hQ
      have hpr : (1 + g) ^ 2 * (4 * g ^ 3 + 8 * g ^ 2 - 11) ≤ 0 := by
        rw [← hprod]; exact mul_nonpos_of_nonpos_of_nonneg hP (le_of_lt hPneg_pos)
      exact nonpos_of_mul_nonpos_right hpr h1pg2_pos
    · intro hcub
      have hP : P ≤ 0 := by
        have hpr : P * Pneg ≤ 0 := by
          rw [hprod]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1pg2_pos) hcub
        exact nonpos_of_mul_nonpos_left hpr hPneg_pos
      have hQ : M0 ^ 2 - (1 + g) * M0 - 1 ≤ 0 := by
        rw [hP_eq] at hP
        exact nonpos_of_mul_nonpos_right hP h1u4_pos
      rw [hfac_M] at hQ
      have hsub : M0 - Mk ≤ 0 := nonpos_of_mul_nonpos_left hQ hsum_pos
      linarith

/-- **Theorem 3.9 (`thm:critical_angle`, uniqueness of `θ^*`)**: `thetaStar` is the unique angle in
`(0, π / 2)` satisfying `CR(A_0, θ) = CR(A_{k_θ}, θ)`. -/
public theorem thetaStar_unique :
    (thetaStar ∈ Set.Ioo 0 (Real.pi / 2) ∧ crAs 0 thetaStar = crAs (kTheta thetaStar) thetaStar) ∧
      ∀ θ ∈ Set.Ioo 0 (Real.pi / 2), crAs 0 θ = crAs (kTheta θ) θ → θ = thetaStar := by
  have hts := thetaStar_mem_Ioo
  have htsπ : thetaStar < Real.pi := by linarith [Real.pi_pos]
  constructor
  · refine ⟨hts, ?_⟩
    rw [crAs_zero_eq hts.1 htsπ, crAs_kTheta_eq hts.1 (le_of_lt hts.2)]
    exact (crA0_vs_crK_sign (by rw [cos_thetaStar]; exact le_of_lt gammaStar_mem_Ioo.1)).1.mpr
      (by rw [cos_thetaStar]; exact gammaStar_cubic)
  · intro θ hθ hEq
    have hθπ : θ < Real.pi := by linarith [hθ.2, Real.pi_pos]
    have hg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], le_of_lt hθ.2⟩
    rw [crAs_zero_eq hθ.1 hθπ, crAs_kTheta_eq hθ.1 (le_of_lt hθ.2)] at hEq
    have hcub := (crA0_vs_crK_sign hg).1.mp hEq
    have hcos_eq : Real.cos θ = gammaStar := by
      have hgs := gammaStar_mem_Ioo
      rcases lt_trichotomy (Real.cos θ) gammaStar with hlt | heq | hgt
      · exfalso
        have := cubic_strictMonoOn hg (le_of_lt hgs.1) hlt
        linarith [gammaStar_cubic]
      · exact heq
      · exfalso
        have := cubic_strictMonoOn (le_of_lt hgs.1) hg hgt
        linarith [gammaStar_cubic]
    have hmem1 : θ ∈ Set.Icc 0 Real.pi := ⟨le_of_lt hθ.1, le_of_lt hθπ⟩
    have hmem2 : thetaStar ∈ Set.Icc 0 Real.pi := ⟨le_of_lt hts.1, le_of_lt htsπ⟩
    exact Real.injOn_cos hmem1 hmem2 (hcos_eq.trans cos_thetaStar.symm)

end CriticalCubic

section BoundaryCases

/-- Boundary value `k_0 = (2 + √2) / 2` (`main.tex`, Section 3.3). -/
public theorem kTheta_zero : kTheta 0 = (2 + Real.sqrt 2) / 2 := by
  rw [kTheta_eq_of_cos_nonneg (by simp)]
  simp only [Real.cos_zero, one_pow, one_mul]
  have h8 : Real.sqrt ((1 + 1 : ℝ) ^ 2 + 4) = 2 * Real.sqrt 2 := by
    have : (1 + 1 : ℝ) ^ 2 + 4 = 2 ^ 2 * 2 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h8]
  ring

/-- Boundary value `k_{π / 2} = 1 / 2` (`main.tex`, Section 3.3). -/
public theorem kTheta_pi_div_two : kTheta (Real.pi / 2) = 1 / 2 := by
  rw [kTheta_eq_of_cos_nonneg (by simp)]
  simp
  norm_num

/-- Boundary value `CR(A_0, π / 2) = 5 / 4` (`main.tex`, Section 3.3). -/
public theorem crAs_zero_pi_div_two : crAs 0 (Real.pi / 2) = 5 / 4 := by
  rw [crAs_zero_eq (by positivity) (by linarith [Real.pi_pos]), crA0Closed, Real.cos_pi_div_two]
  norm_num

/-- Boundary value `CR(A_{k_{π / 2}}, π / 2) = (1 + √5) / 2` (`main.tex`, Section 3.3). -/
public theorem crAs_kTheta_pi_div_two :
    crAs (kTheta (Real.pi / 2)) (Real.pi / 2) = (1 + Real.sqrt 5) / 2 := by
  rw [crAs_kTheta_eq (by positivity) le_rfl, crKClosed_eq, Real.cos_pi_div_two]
  norm_num

/-- Helper: `gammaAs s 0 t` stays in `[min 1 s, max 1 s]` on `[0, ρ(0, s)]`. -/
private theorem gammaAs_angle_zero_le {s t : ℝ} (hs : 0 ≤ s) (ht0 : 0 ≤ t) (ht : t ≤ rho 0 s) :
    gammaAs s 0 t 0 ≤ max 1 s := by
  have hdist : dist (startPoint 0 1) (xPoint s) = rho 0 s := dist_startPoint_one_xPoint 0 s
  have hlip := (lipschitzOnWith_gammaAs hs 0).dist_le_mul 0 le_rfl t ht0
  rw [gammaAs_zero, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg ht0] at hlip
  have hx : gammaAs s 0 t 0 - 1 ≤ dist (startPoint 0 1) (gammaAs s 0 t) := by
    have hsq := dist_sq_eq (startPoint 0 1) (gammaAs s 0 t)
    have hp0 : startPoint 0 1 0 = 1 := by simp
    rw [hp0] at hsq
    have hle : (gammaAs s 0 t 0 - 1) ^ 2 ≤ dist (startPoint 0 1) (gammaAs s 0 t) ^ 2 := by
      nlinarith [sq_nonneg (startPoint 0 1 1 - gammaAs s 0 t 1)]
    nlinarith [dist_nonneg (x := startPoint 0 1) (y := gammaAs s 0 t)]
  rw [rho_angle_zero] at ht
  rcases le_total s 1 with hs1 | h1s
  · -- When `s ≤ 1`, combine the distance bounds from `(1, 0)` and `(s, 0)`
    have hlip2 := (lipschitzOnWith_gammaAs hs 0).dist_le_mul t ht0 (rho 0 s) (rho_nonneg 0 s)
    rw [gammaAs_of_mem_return le_rfl (by linarith), sub_self, sub_zero, NNReal.coe_one, one_mul,
      Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by rwa [rho_angle_zero])), neg_sub] at hlip2
    have hsum :
        dist (startPoint 0 1) (gammaAs s 0 t) + dist (gammaAs s 0 t) (xPoint s) ≤ 1 - s := by
      rw [rho_angle_zero, abs_of_nonneg (by linarith)] at hlip2
      linarith
    have hx2 : gammaAs s 0 t 0 - s ≤ dist (gammaAs s 0 t) (xPoint s) := by
      have hsq := dist_sq_eq (gammaAs s 0 t) (xPoint s)
      rw [xPoint_apply_zero] at hsq
      have hle : (gammaAs s 0 t 0 - s) ^ 2 ≤ dist (gammaAs s 0 t) (xPoint s) ^ 2 := by
        nlinarith [sq_nonneg (gammaAs s 0 t 1 - xPoint s 1)]
      nlinarith [dist_nonneg (x := gammaAs s 0 t) (y := xPoint s)]
    have hmax : max 1 s = 1 := max_eq_left hs1
    rw [hmax]
    linarith
  · have hmax : max 1 s = s := max_eq_right h1s
    rw [hmax]
    rw [abs_of_nonpos (by linarith), neg_sub] at ht
    linarith

/-- Helper: for `s ≥ 1` and `0 < t < s - 1`, `1 ≤ gammaAs s 0 t 0`. -/
private theorem one_le_gammaAs_angle_zero {s t : ℝ} (h1s : 1 ≤ s) (ht0 : 0 ≤ t)
    (ht : t ≤ rho 0 s) :
    1 ≤ gammaAs s 0 t 0 := by
  have hs : 0 ≤ s := by linarith
  have hr : rho 0 s = s - 1 := by
    rw [rho_angle_zero, abs_of_nonpos (by linarith), neg_sub]
  have hlip1 := (lipschitzOnWith_gammaAs hs 0).dist_le_mul 0 le_rfl t ht0
  rw [gammaAs_zero, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg ht0] at hlip1
  have hlip2 := (lipschitzOnWith_gammaAs hs 0).dist_le_mul t ht0 (rho 0 s) (rho_nonneg 0 s)
  rw [gammaAs_of_mem_return le_rfl (by linarith), sub_self, sub_zero, NNReal.coe_one, one_mul,
    Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht), neg_sub, hr] at hlip2
  have hx1 : 1 - gammaAs s 0 t 0 ≤ dist (startPoint 0 1) (gammaAs s 0 t) := by
    have hsq := dist_sq_eq (startPoint 0 1) (gammaAs s 0 t)
    have hp0 : startPoint 0 1 0 = 1 := by simp
    rw [hp0] at hsq
    have hle : (1 - gammaAs s 0 t 0) ^ 2 ≤ dist (startPoint 0 1) (gammaAs s 0 t) ^ 2 := by
      nlinarith [sq_nonneg (startPoint 0 1 1 - gammaAs s 0 t 1)]
    nlinarith [dist_nonneg (x := startPoint 0 1) (y := gammaAs s 0 t)]
  have hx2 : s - gammaAs s 0 t 0 ≤ dist (gammaAs s 0 t) (xPoint s) := by
    have hsq := dist_sq_eq (gammaAs s 0 t) (xPoint s)
    rw [xPoint_apply_zero] at hsq
    have hle : (s - gammaAs s 0 t 0) ^ 2 ≤ dist (gammaAs s 0 t) (xPoint s) ^ 2 := by
      nlinarith [sq_nonneg (gammaAs s 0 t 1 - xPoint s 1)]
    nlinarith [dist_nonneg (x := gammaAs s 0 t) (y := xPoint s)]
  linarith

/-- Lower bound `CR(A_s, 0) ≥ 1 + √2` for every `s ≥ 0` (the 1D ray search-and-rescue lower bound
of Coleman et al. 2023 recovered at `θ = 0`, `main.tex`, Section 3.3). -/
public theorem one_add_sqrt_two_le_competitiveRatio_angle_zero {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (1 + Real.sqrt 2) ≤ competitiveRatio (algAs s hs 0) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 < 2 ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg 2]
  by_cases htop : competitiveRatio (algAs s hs 0) = ⊤
  · rw [htop]; exact le_top
  set C := (competitiveRatio (algAs s hs 0)).toReal
  have hC_eq : ENNReal.ofReal C = competitiveRatio (algAs s hs 0) := ENNReal.ofReal_toReal htop
  rw [← hC_eq]
  apply ENNReal.ofReal_le_ofReal
  by_cases hs1 : s ≤ 1
  · -- Case `0 ≤ s ≤ 1`: for `d > 1`, `firstHitTime (gammaAs s 0) d = 1 + d`, giving `C ≥ 3`
    have hr : rho 0 s = 1 - s := by rw [rho_angle_zero, abs_of_nonneg (by linarith)]
    have hle_ev : ∀ n : ℕ, (1 + 2 * (1 + 1 / ((n : ℝ) + 1))) /
        (2 * (1 + 1 / ((n : ℝ) + 1)) - 1) ≤ C := by
      intro n
      set d := 1 + 1 / ((n : ℝ) + 1)
      have hd1 : 1 < d := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hd0 : 0 < d := by linarith
      have hspec := firstHitTime_spec (lipschitzOnWith_gammaAs hs 0).continuousOn
        (gammaAs_visits hs 0 d hd0)
      set t₁ := firstHitTime (gammaAs s 0) d
      have ht₁_ge : 1 + d ≤ t₁ := by
        by_contra hlt
        push Not at hlt
        have hEq0 : gammaAs s 0 t₁ 0 = d := by rw [hspec.2.1, xPoint_apply_zero]
        by_cases h1 : t₁ ≤ rho 0 s
        · have hle := gammaAs_angle_zero_le hs hspec.1 h1
          rw [max_eq_left hs1] at hle
          linarith
        · push Not at h1
          by_cases h2 : t₁ ≤ rho 0 s + s
          · have hval := gammaAs_of_mem_return (le_of_lt h1) h2
            have : s - (t₁ - rho 0 s) = d := xPoint_injective (hval.symm.trans hspec.2.1)
            linarith
          · push Not at h2
            have hval := gammaAs_of_ge_return hs (le_of_lt h2)
            have : t₁ - (rho 0 s + s) = d := xPoint_injective (hval.symm.trans hspec.2.1)
            linarith
      have hsup := ratio_le_competitiveRatio (algAs s hs 0) hd0
      rw [deliveryTime_algAs_eq, offlineTime_one, unitOfflineTime_eq, rho_angle_zero,
        abs_of_nonpos (by linarith), neg_sub] at hsup
      have hoff : d - 1 + d = 2 * d - 1 := by ring
      rw [hoff, ← ENNReal.ofReal_div_of_pos (by linarith), ← hC_eq] at hsup
      have hC_ge := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsup
      have hnum : (1 + 2 * d) / (2 * d - 1) ≤ (t₁ + d) / (2 * d - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      exact le_trans hnum hC_ge
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ (1 + 2 * (1 + 1 / ((n : ℝ) + 1))) / (2 * (1 + 1 / ((n : ℝ) + 1)) - 1))
        Filter.atTop (nhds ((1 + 2 * (1 + 0)) / (2 * (1 + 0) - 1))) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hd_t : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1))
          Filter.atTop (nhds (1 + 0)) := tendsto_const_nhds.add h0
      exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hd_t)).div
        ((tendsto_const_nhds.mul hd_t).sub tendsto_const_nhds) (by norm_num)
    have h3 : 3 ≤ C := by
      have hlim := le_of_tendsto' htend hle_ev
      norm_num at hlim
      exact hlim
    linarith
  · push Not at hs1
    have hr : rho 0 s = s - 1 := by rw [rho_angle_zero, abs_of_nonpos (by linarith), neg_sub]
    by_cases hsk : kTheta 0 ≤ s
    · -- Case `s ≥ k_0`: at `d = 1 / 2 ∈ (0, 1)`, delivery time is `2 s - 1` and offline is `1`
      have hd0 : (0 : ℝ) < 1 / 2 := by norm_num
      have hspec := firstHitTime_spec (lipschitzOnWith_gammaAs hs 0).continuousOn
        (gammaAs_visits hs 0 (1 / 2) hd0)
      set t₁ := firstHitTime (gammaAs s 0) (1 / 2)
      have ht₁_ge : (s - 1) + (s - 1 / 2) ≤ t₁ := by
        by_contra hlt
        push Not at hlt
        have hEq0 : gammaAs s 0 t₁ 0 = 1 / 2 := by rw [hspec.2.1, xPoint_apply_zero]
        by_cases h1 : t₁ ≤ rho 0 s
        · linarith [one_le_gammaAs_angle_zero (le_of_lt hs1) hspec.1 h1]
        · push Not at h1
          have hval := gammaAs_of_mem_return (le_of_lt h1) (by linarith)
          have : s - (t₁ - rho 0 s) = 1 / 2 := xPoint_injective (hval.symm.trans hspec.2.1)
          linarith
      have hsup := ratio_le_competitiveRatio (algAs s hs 0) hd0
      rw [deliveryTime_algAs_eq, offlineTime_one, unitOfflineTime_eq, rho_angle_zero,
        abs_of_nonneg (by norm_num)] at hsup
      have hoff : (1 - (1 / 2 : ℝ)) + 1 / 2 = 1 := by norm_num
      rw [hoff, ENNReal.ofReal_one, div_one, ← hC_eq] at hsup
      have hC_ge := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsup
      rw [kTheta_zero] at hsk
      linarith
    · -- Case `1 < s < k_0`: let `d → s⁺`, getting `(4 s - 1) / (2 s - 1) > 1 + √2`
      push Not at hsk
      have hle_ev : ∀ n : ℕ, (2 * s - 1 + 2 * (s + 1 / ((n : ℝ) + 1))) /
          (2 * (s + 1 / ((n : ℝ) + 1)) - 1) ≤ C := by
        intro n
        set d := s + 1 / ((n : ℝ) + 1)
        have hsd : s < d := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        have hd0 : 0 < d := by linarith
        have hspec := firstHitTime_spec (lipschitzOnWith_gammaAs hs 0).continuousOn
          (gammaAs_visits hs 0 d hd0)
        set t₁ := firstHitTime (gammaAs s 0) d
        have ht₁_ge : (2 * s - 1) + d ≤ t₁ := by
          by_contra hlt
          push Not at hlt
          have hEq0 : gammaAs s 0 t₁ 0 = d := by rw [hspec.2.1, xPoint_apply_zero]
          by_cases h1 : t₁ ≤ rho 0 s
          · have hle := gammaAs_angle_zero_le hs hspec.1 h1
            rw [max_eq_right (le_of_lt hs1)] at hle
            linarith
          · push Not at h1
            by_cases h2 : t₁ ≤ rho 0 s + s
            · have hval := gammaAs_of_mem_return (le_of_lt h1) h2
              have : s - (t₁ - rho 0 s) = d := xPoint_injective (hval.symm.trans hspec.2.1)
              linarith
            · push Not at h2
              have hval := gammaAs_of_ge_return hs (le_of_lt h2)
              have : t₁ - (rho 0 s + s) = d := xPoint_injective (hval.symm.trans hspec.2.1)
              linarith
        have hsup := ratio_le_competitiveRatio (algAs s hs 0) hd0
        rw [deliveryTime_algAs_eq, offlineTime_one, unitOfflineTime_eq, rho_angle_zero,
          abs_of_nonpos (by linarith), neg_sub] at hsup
        have hoff : d - 1 + d = 2 * d - 1 := by ring
        rw [hoff, ← ENNReal.ofReal_div_of_pos (by linarith), ← hC_eq] at hsup
        have hC_ge := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsup
        have hnum : (2 * s - 1 + 2 * d) / (2 * d - 1) ≤ (t₁ + d) / (2 * d - 1) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        exact le_trans hnum hC_ge
      have htend : Filter.Tendsto
          (fun n : ℕ ↦ (2 * s - 1 + 2 * (s + 1 / ((n : ℝ) + 1))) /
            (2 * (s + 1 / ((n : ℝ) + 1)) - 1))
          Filter.atTop (nhds ((2 * s - 1 + 2 * (s + 0)) / (2 * (s + 0) - 1))) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        have hd_t : Filter.Tendsto (fun n : ℕ ↦ s + 1 / ((n : ℝ) + 1))
            Filter.atTop (nhds (s + 0)) := tendsto_const_nhds.add h0
        exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hd_t)).div
          ((tendsto_const_nhds.mul hd_t).sub tendsto_const_nhds) (by linarith)
      have hC_lim : (4 * s - 1) / (2 * s - 1) ≤ C := by
        have hlim := le_of_tendsto' htend hle_ev
        have heq : (2 * s - 1 + 2 * (s + 0)) / (2 * (s + 0) - 1) = (4 * s - 1) / (2 * s - 1) := by
          ring
        rwa [heq] at hlim
      have hge_root : 1 + Real.sqrt 2 ≤ (4 * s - 1) / (2 * s - 1) := by
        rw [le_div_iff₀ (by linarith)]
        rw [kTheta_zero] at hsk
        nlinarith [Real.sqrt_nonneg 2]
      exact le_trans hge_root hC_lim

/-- Exact competitive ratio `CR(A_{k_0}, 0) = 1 + √2` (`main.tex`, Section 3.3). -/
public theorem competitiveRatio_algAs_kTheta_zero :
    competitiveRatio (algAs (kTheta 0) (kTheta_nonneg 0) 0) =
      ENNReal.ofReal (1 + Real.sqrt 2) := by
  have hk : kTheta 0 = (2 + Real.sqrt 2) / 2 := kTheta_zero
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hk_gt1 : 1 < kTheta 0 := by rw [hk]; linarith
  have hrho_k : rho 0 (kTheta 0) + kTheta 0 = 1 + Real.sqrt 2 := by
    rw [rho_angle_zero, abs_of_nonpos (by linarith), neg_sub, hk]
    ring
  apply le_antisymm ?_ (one_add_sqrt_two_le_competitiveRatio_angle_zero (kTheta_nonneg 0))
  rw [competitiveRatio_le_iff]
  intro d hd
  rw [offlineTime_one, unitOfflineTime_eq]
  have hoff_pos : 0 < rho 0 d + d := by
    rw [← unitOfflineTime_eq]
    exact unitOfflineTime_pos hd 0
  by_cases hdk : d ≤ kTheta 0
  · refine le_trans
      (ENNReal.div_le_div_right (deliveryTime_algAs_le_of_le (kTheta_nonneg 0) 0 hd hdk) _) ?_
    rw [hrho_k, ← ENNReal.ofReal_div_of_pos hoff_pos]
    exact ENNReal.ofReal_le_ofReal (div_le_self (by linarith) (one_le_rho_add 0 (le_of_lt hd)))
  · push Not at hdk
    refine le_trans
      (ENNReal.div_le_div_right (deliveryTime_algAs_le_of_gt (kTheta_nonneg 0) 0 hd) _) ?_
    rw [hrho_k, ← ENNReal.ofReal_div_of_pos hoff_pos]
    apply ENNReal.ofReal_le_ofReal
    rw [rho_angle_zero, abs_of_nonpos (by linarith), neg_sub]
    have hoff_eq : d - 1 + d = 2 * d - 1 := by ring
    rw [hoff_eq, div_le_iff₀ (by linarith)]
    rw [hk] at hdk
    nlinarith

/-- Optimality of `A_{k_0}` at `θ = 0` (`main.tex`, Theorem `thm:critical_angle`). -/
public theorem algAs_kTheta_isOptimal_zero :
    IsOptimal (algAs (kTheta 0) (kTheta_nonneg 0) 0) := by
  rw [isOptimal_iff]
  intro B
  rcases exists_algAs_le_competitiveRatio 0 B with ⟨s, hs, hle⟩
  rw [competitiveRatio_algAs_kTheta_zero]
  exact le_trans (one_add_sqrt_two_le_competitiveRatio_angle_zero hs) hle

/-- Optimality of `A_0` at `θ = π` (`main.tex`, Section 3.3). -/
public theorem algAs_zero_isOptimal_pi :
    IsOptimal (algAs 0 le_rfl Real.pi) := by
  rw [isOptimal_iff]
  intro B
  rw [competitiveRatio_algAs_zero_pi]
  exact one_le_competitiveRatio one_pos B

/-- Exact competitive ratio `CR(A_0, 0) = 3` (`main.tex`, Section 3.3). -/
public theorem competitiveRatio_algAs_zero_angle_zero :
    competitiveRatio (algAs 0 le_rfl 0) = ENNReal.ofReal 3 := by
  apply le_antisymm
  · rw [competitiveRatio_le_iff]
    intro d hd
    have hoff_pos : 0 < unitOfflineTime d 0 := unitOfflineTime_pos hd 0
    rw [offlineTime_one]
    refine le_trans (ENNReal.div_le_div_right (deliveryTime_algAs_le_of_gt le_rfl 0 hd) _) ?_
    rw [rho_zero, add_zero, ← ENNReal.ofReal_div_of_pos hoff_pos]
    apply ENNReal.ofReal_le_ofReal
    have hcr := crRatio_zero_le_crA0Closed 0 (le_of_lt hd)
    have hcl : crA0Closed 0 = 3 := by unfold crA0Closed; simp
    rw [crRatio_eq, alpha_zero, hcl] at hcr
    rw [unitOfflineTime_eq]
    exact hcr
  · by_cases htop : competitiveRatio (algAs 0 le_rfl 0) = ⊤
    · rw [htop]; exact le_top
    set C := (competitiveRatio (algAs 0 le_rfl 0)).toReal
    have hC_eq : ENNReal.ofReal C = competitiveRatio (algAs 0 le_rfl 0) :=
      ENNReal.ofReal_toReal htop
    rw [← hC_eq]
    apply ENNReal.ofReal_le_ofReal
    have hle_ev : ∀ n : ℕ, (1 + 2 * (1 + 1 / ((n : ℝ) + 1))) /
        (2 * (1 + 1 / ((n : ℝ) + 1)) - 1) ≤ C := by
      intro n
      set d := 1 + 1 / ((n : ℝ) + 1)
      have hd1 : 1 < d := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hd0 : 0 < d := by linarith
      have hspec := firstHitTime_spec (lipschitzOnWith_gammaAs le_rfl 0).continuousOn
        (gammaAs_visits le_rfl 0 d hd0)
      set t₁ := firstHitTime (gammaAs 0 0) d
      have ht₁_ge : 1 + d ≤ t₁ := by
        by_contra hlt
        push Not at hlt
        have hEq0 : gammaAs 0 0 t₁ 0 = d := by rw [hspec.2.1, xPoint_apply_zero]
        by_cases h1 : t₁ ≤ rho 0 0
        · have hle := gammaAs_angle_zero_le le_rfl hspec.1 h1
          rw [max_eq_left zero_le_one] at hle
          linarith
        · push Not at h1
          have hval := gammaAs_of_ge_return (s := 0) (θ := 0) (t := t₁) le_rfl (by linarith)
          have : t₁ - (rho 0 0 + 0) = d := xPoint_injective (hval.symm.trans hspec.2.1)
          rw [rho_zero, add_zero] at this
          linarith
      have hsup := ratio_le_competitiveRatio (algAs 0 le_rfl 0) hd0
      rw [deliveryTime_algAs_eq, offlineTime_one, unitOfflineTime_eq, rho_angle_zero,
        abs_of_nonpos (by linarith), neg_sub] at hsup
      have hoff : d - 1 + d = 2 * d - 1 := by ring
      rw [hoff, ← ENNReal.ofReal_div_of_pos (by linarith), ← hC_eq] at hsup
      have hC_ge := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsup
      exact le_trans (div_le_div_of_nonneg_right (by linarith) (by linarith)) hC_ge
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ (1 + 2 * (1 + 1 / ((n : ℝ) + 1))) / (2 * (1 + 1 / ((n : ℝ) + 1)) - 1))
        Filter.atTop (nhds ((1 + 2 * (1 + 0)) / (2 * (1 + 0) - 1))) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hd_t : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1))
          Filter.atTop (nhds (1 + 0)) := tendsto_const_nhds.add h0
      exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hd_t)).div
        ((tendsto_const_nhds.mul hd_t).sub tendsto_const_nhds) (by norm_num)
    have hlim := le_of_tendsto' htend hle_ev
    norm_num at hlim
    exact hlim

end BoundaryCases

section MainTheorems

/-- **Theorem 3.9 (`thm:critical_angle`, regime `θ ∈ [0, θ^*]`)**: For `θ ∈ [0, θ^*]`,
Algorithm `A_{k_θ}` is optimal over all online planar search-and-rescue algorithms. -/
public theorem algAs_kTheta_isOptimal_of_le_thetaStar {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθs : θ ≤ thetaStar) :
    IsOptimal (algAs (kTheta θ) (kTheta_nonneg θ) θ) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · exact algAs_kTheta_isOptimal_zero
  · have hts := thetaStar_mem_Ioo
    have hθ2 : θ < Real.pi / 2 := lt_of_le_of_lt hθs hts.2
    have hθπ : θ < Real.pi := by linarith [Real.pi_pos]
    have hg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, le_of_lt hθ2⟩
    have hcos_ge : gammaStar ≤ Real.cos θ := by
      rw [← cos_thetaStar]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hθ0, le_of_lt hθπ⟩
        ⟨le_of_lt hts.1, by linarith [Real.pi_pos]⟩ hθs
    have hcub : 0 ≤ 4 * Real.cos θ ^ 3 + 8 * Real.cos θ ^ 2 - 11 := by
      have hmono := cubic_strictMonoOn.monotoneOn (le_of_lt gammaStar_mem_Ioo.1) hg hcos_ge
      linarith [gammaStar_cubic]
    have hle_cr : crAs (kTheta θ) θ ≤ crAs 0 θ := by
      rw [crAs_zero_eq hpos hθπ, crAs_kTheta_eq hpos (le_of_lt hθ2)]
      exact (crA0_vs_crK_sign hg).2.1.mpr hcub
    rw [isOptimal_iff]
    intro B
    rcases exists_algAs_le_competitiveRatio θ B with ⟨s, hs, hle⟩
    refine le_trans ?_ hle
    rw [competitiveRatio_algAs_eq hpos hθπ (kTheta_nonneg θ),
      competitiveRatio_algAs_eq hpos hθπ hs]
    apply ENNReal.ofReal_le_ofReal
    have hmin := crAs_ge_min hpos hθπ hs
    rwa [min_eq_right hle_cr] at hmin

/-- **Theorem 3.9 (`thm:critical_angle`, regime `θ ∈ [θ^*, π]`)**: For `θ ∈ [θ^*, π]`,
Algorithm `A_0` is optimal over all online planar search-and-rescue algorithms. -/
public theorem algAs_zero_isOptimal_of_ge_thetaStar {θ : ℝ}
    (hθs : thetaStar ≤ θ) (hθπ : θ ≤ Real.pi) :
    IsOptimal (algAs 0 le_rfl θ) := by
  rcases eq_or_lt_of_le hθπ with rfl | hltπ
  · exact algAs_zero_isOptimal_pi
  · have hts := thetaStar_mem_Ioo
    have hpos : 0 < θ := lt_of_lt_of_le hts.1 hθs
    have hle_all : ∀ s : ℝ, 0 ≤ s → crAs 0 θ ≤ crAs s θ := by
      intro s hs
      by_cases hθ2 : θ ≤ Real.pi / 2
      · have hg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ2⟩
        have hcos_le : Real.cos θ ≤ gammaStar := by
          rw [← cos_thetaStar]
          exact Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hts.1, by linarith [Real.pi_pos]⟩
            ⟨le_of_lt hpos, hθπ⟩ hθs
        have hcub : 4 * Real.cos θ ^ 3 + 8 * Real.cos θ ^ 2 - 11 ≤ 0 := by
          have hmono := cubic_strictMonoOn.monotoneOn hg (le_of_lt gammaStar_mem_Ioo.1) hcos_le
          linarith [gammaStar_cubic]
        have hle_cr : crAs 0 θ ≤ crAs (kTheta θ) θ := by
          rw [crAs_zero_eq hpos hltπ, crAs_kTheta_eq hpos hθ2]
          exact (crA0_vs_crK_sign hg).2.2.mpr hcub
        have hmin := crAs_ge_min hpos hltπ hs
        rwa [min_eq_left hle_cr] at hmin
      · push Not at hθ2
        exact crAs_zero_le_of_ge_pi_div_two (le_of_lt hθ2) hltπ hs
    rw [isOptimal_iff]
    intro B
    rcases exists_algAs_le_competitiveRatio θ B with ⟨s, hs, hle⟩
    refine le_trans ?_ hle
    rw [competitiveRatio_algAs_eq hpos hltπ le_rfl, competitiveRatio_algAs_eq hpos hltπ hs]
    exact ENNReal.ofReal_le_ofReal (hle_all s hs)

/-- **Algorithm 1 (`alg:optimal_general`)**: Optimal online algorithm for an agent starting at
`P_{θ,r} = (r cos θ, r sin θ)` (`r > 0`). If `|θ| ≤ θ^*`, the agent moves directly to
`(r · k_{|θ|}, 0)`, returns to the origin `O`, and searches the positive `x`-axis; otherwise the
agent moves directly to `O` and searches the positive `x`-axis. -/
public noncomputable def algOptimal (θ r : ℝ) (hr : 0 < r) : OnlineAlgorithm θ r :=
  if |θ| ≤ thetaStar then algAsScaled (kTheta |θ|) (kTheta_nonneg |θ|) θ r hr
  else algAsScaled 0 le_rfl θ r hr

/-- **Theorem 1.1 (`thm:main_general`)**: For every starting position
`P_{θ,r} = (r cos θ, r sin θ)` with `-π ≤ θ ≤ π` and `r > 0`, Algorithm 1 (`algOptimal`) has
optimal competitive ratio among all online planar search-and-rescue algorithms. -/
public theorem algOptimal_isOptimal {θ r : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hr : 0 < r) :
    IsOptimal (algOptimal θ r hr) := by
  unfold algOptimal
  have hstep : ∀ (s : ℝ) (hs : 0 ≤ s), IsOptimal (algAs s hs |θ|) →
      IsOptimal (algAsScaled s hs θ r hr) := by
    intro s hs hopt
    rw [algAsScaled_eq, isOptimal_scaleUp_iff hr]
    rcases le_total 0 θ with hnonneg | hnonpos
    · rwa [abs_of_nonneg hnonneg] at hopt
    · rw [abs_of_nonpos hnonpos] at hopt
      rw [isOptimal_iff] at hopt ⊢
      intro B
      rw [← competitiveRatio_algAs_neg_angle hs θ, ← competitiveRatio_reflect B]
      exact hopt B.reflect
  split_ifs with hle
  · exact hstep (kTheta |θ|) (kTheta_nonneg |θ|)
      (algAs_kTheta_isOptimal_of_le_thetaStar (abs_nonneg θ) hle)
  · push Not at hle
    have habs_le : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1, hθ.2⟩
    exact hstep 0 le_rfl (algAs_zero_isOptimal_of_ge_thetaStar (le_of_lt hle) habs_le)

/-- **Theorem 2.2 (`thm:algorithm_form`, full `[-π, π]` form)**: For every `θ ∈ [-π, π]`, there
exists `s ≥ 0` for which Algorithm `A_s` is optimal. -/
public theorem exists_algAs_isOptimal {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    ∃ (s : ℝ) (hs : 0 ≤ s), IsOptimal (algAs s hs θ) := by
  have hopt := algOptimal_isOptimal hθ one_pos
  unfold algOptimal at hopt
  split_ifs at hopt with hle
  · refine ⟨kTheta |θ|, kTheta_nonneg |θ|, ?_⟩
    rwa [algAsScaled_eq, isOptimal_scaleUp_iff one_pos] at hopt
  · refine ⟨0, le_rfl, ?_⟩
    rwa [algAsScaled_eq, isOptimal_scaleUp_iff one_pos] at hopt

end MainTheorems

section WitnessesAndNotes

/-- Removable singularity witness at `(θ, s) = (π / 2, 0)` for Lemma `lem:case_d_gt_s`:
the literal fraction `dMinusRaw 0 (π / 2)` divides by `2 cos(π / 2) (α + cos(π / 2)) = 0`
(totalizing to `0` in Lean), giving `CR(0, 0, π / 2) = 1 ≠ 5 / 4 = CR_{d > 0}(0, π / 2)`, whereas
the continuous extension `dMinus 0 (π / 2) = 3 / 4` achieves `CR(0, 3 / 4, π / 2) = 5 / 4`. -/
public theorem dMinusRaw_singularity_pi_div_two :
    dMinusRaw 0 (Real.pi / 2) = 0 ∧
      dMinus 0 (Real.pi / 2) = 3 / 4 ∧
      crRatio 0 (dMinus 0 (Real.pi / 2)) (Real.pi / 2) = 5 / 4 ∧
      crRatio 0 0 (Real.pi / 2) = 1 ∧
      crGt 0 (Real.pi / 2) = 5 / 4 := by
  have hraw : dMinusRaw 0 (Real.pi / 2) = 0 := dMinusRaw_pi_div_two 0
  have hdm : dMinus 0 (Real.pi / 2) = 3 / 4 := by
    rw [dMinus_pi_div_two le_rfl, alpha_zero]
    norm_num
  have hcr_dm : crRatio 0 (3 / 4) (Real.pi / 2) = 5 / 4 := by
    rw [crRatio_eq, alpha_zero, rho_eq, Real.cos_pi_div_two]
    have hsq : Real.sqrt (1 - 2 * (3 / 4 : ℝ) * 0 + (3 / 4) ^ 2) = 5 / 4 := by
      have : (1 - 2 * (3 / 4 : ℝ) * 0 + (3 / 4) ^ 2 : ℝ) = (5 / 4) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  have hcr0 : crRatio 0 0 (Real.pi / 2) = 1 := by
    simp [crRatio_zero]
  have hgt : crGt 0 (Real.pi / 2) = 5 / 4 := by
    rw [crGt_eq (by positivity) (by linarith [Real.pi_pos]) le_rfl]
    simp only [alpha_zero, Real.cos_pi_div_two, mul_zero, add_zero, zero_le_one, true_and, hdm]
    have hpos : (0 : ℝ) < 3 / 4 := by norm_num
    simp only [hpos, ↓reduceIte]
    exact hcr_dm
  exact ⟨hraw, hdm, by rwa [hdm], hcr0, hgt⟩

/-- Concrete non-degenerate intended-domain witness inside the forward cone (`θ = π / 12 < θ^*`,
`r = 2`): `algOptimal (π / 12) 2` uses a strictly positive checkpoint `k_{π / 12}` and is
optimal. -/
public theorem witness_forward_cone :
    Real.pi / 12 ∈ Set.Icc (-Real.pi) Real.pi ∧
      Real.pi / 12 < thetaStar ∧
      0 < kTheta (Real.pi / 12) ∧
      IsOptimal (algOptimal (Real.pi / 12) 2 (by norm_num)) := by
  have hmem : Real.pi / 12 ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  -- `cos (π / 12) = (√6 + √2) / 4 > 964 / 1000 > gammaStar`, so `π / 12 < thetaStar`
  have hcos_gt : gammaStar < Real.cos (Real.pi / 12) := by
    have hcos_pi6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    have hhalf : 2 * Real.cos (Real.pi / 12) ^ 2 - 1 = Real.cos (Real.pi / 6) := by
      have h2 := Real.cos_two_mul (Real.pi / 12)
      have heq : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
      rw [heq] at h2
      linarith
    have hpos_c : 0 < Real.cos (Real.pi / 12) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
      have : ((1732 : ℝ) / 1000) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hc2_gt : ((964 : ℝ) / 1000) ^ 2 < Real.cos (Real.pi / 12) ^ 2 := by
      rw [hcos_pi6] at hhalf
      linarith
    have hc_gt : (964 : ℝ) / 1000 < Real.cos (Real.pi / 12) := by nlinarith
    exact lt_trans gammaStar_bounds.2 hc_gt
  have hlt : Real.pi / 12 < thetaStar := by
    have hts := thetaStar_mem_Ioo
    by_contra hge
    push Not at hge
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨le_of_lt hts.1, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hge
    rw [cos_thetaStar] at hanti
    linarith
  exact ⟨hmem, hlt, kTheta_pos _, algOptimal_isOptimal hmem (by norm_num)⟩

/-- Concrete non-degenerate intended-domain witness outside the forward cone (`θ = π / 3 > θ^*`,
`r = 3`): `algOptimal (π / 3) 3` proceeds directly to the origin (`A_0`) and achieves exact
competitive ratio `CR(A_0, π / 3) = (3 + √2) / (1 + √(1/2))²`. -/
public theorem witness_outside_cone :
    Real.pi / 3 ∈ Set.Icc (-Real.pi) Real.pi ∧
      thetaStar < Real.pi / 3 ∧
      crAs 0 (Real.pi / 3) < crAs (kTheta (Real.pi / 3)) (Real.pi / 3) ∧
      IsOptimal (algOptimal (Real.pi / 3) 3 (by norm_num)) := by
  have hmem : Real.pi / 3 ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_lt : Real.cos (Real.pi / 3) < gammaStar := by
    rw [Real.cos_pi_div_three]
    linarith [gammaStar_bounds.1]
  have hgt : thetaStar < Real.pi / 3 := by
    have hts := thetaStar_mem_Ioo
    by_contra hle
    push Not at hle
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨le_of_lt hts.1, by linarith [Real.pi_pos]⟩ hle
    rw [cos_thetaStar] at hanti
    linarith
  have hcr_lt : crAs 0 (Real.pi / 3) < crAs (kTheta (Real.pi / 3)) (Real.pi / 3) := by
    rw [crAs_zero_eq (by positivity) (by linarith [Real.pi_pos]),
      crAs_kTheta_eq (by positivity) (by linarith [Real.pi_pos])]
    have hg : 0 ≤ Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; norm_num
    have hcub : 4 * Real.cos (Real.pi / 3) ^ 3 + 8 * Real.cos (Real.pi / 3) ^ 2 - 11 < 0 := by
      rw [Real.cos_pi_div_three]; norm_num
    have hle := (crA0_vs_crK_sign hg).2.2.mpr (le_of_lt hcub)
    have hne : crA0Closed (Real.pi / 3) ≠ crKClosed (Real.pi / 3) := fun hEq ↦ by
      have := (crA0_vs_crK_sign hg).1.mp hEq
      linarith
    exact lt_of_le_of_ne hle hne
  exact ⟨hmem, hgt, hcr_lt, algOptimal_isOptimal hmem (by norm_num)⟩

end WitnessesAndNotes

end Papers.arxiv_2608_12039
