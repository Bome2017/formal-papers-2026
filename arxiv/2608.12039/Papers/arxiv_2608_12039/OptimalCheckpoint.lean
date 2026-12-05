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

public import Papers.arxiv_2608_12039.Analysis
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Choice of Checkpoint `s`

This module formalizes Section 3.2 of *Search and Rescue on the Plane* (`arXiv:2608.12039`),
establishing that the minimum competitive ratio over the family `(A_s : s ≥ 0)` is always attained
at either `s = 0` or `s = k_θ`, and consequently proving Theorem `thm:algorithm_form` on `(0, π)`.

## Main definitions

* `kTheta`: the candidate optimal checkpoint distance `k_θ` (Equations `eq:k_theta` and
  `eq:k_theta_def`).
* `crKClosed`: closed-form value `(1 + cos θ + √((1 + cos θ)² + 4)) / 2` of `CR(A_{k_θ}, θ)` for
  `θ ∈ [0, π / 2]`.

## Main results

* `crRatio_dMinus_ge_alpha`, `crRatio_dMinus_ge_crLeq` (Lemma `lem:key_ineq`):
  `CR(s, d_-(s, θ), θ) ≥ CR_{d ≤ s}(s, θ)`.
* `crRatio_dMinus_strictMonoOn` (Lemma `lem:cr_dminus_increasing`):
  `CR(s, d_-(s, θ), θ)` is strictly increasing in `s` wherever `d_-(s, θ) ≥ 0`.
* `crossing_eq_iff`, `crRatio_self_gt_of_lt_kTheta`, `crRatio_self_lt_of_gt_kTheta`
  (Lemma `lem:crossing`): exact characterization of the crossing `CR_{d ≤ s}(s, θ) = CR(s, s, θ)`.
* `crAs_ge_min`, `isLeast_crAs_image` (Theorem `thm:optimal_s`):
  `min_{s ≥ 0} CR(A_s, θ) = min { CR(A_0, θ), CR(A_{k_θ}, θ) }` for all `θ ∈ (0, π)`.
* `crAs_zero_le_of_ge_pi_div_two`: for `θ ∈ [π / 2, π)`, `A_0` minimizes `CR(A_s, θ)` over all
  `s ≥ 0`.
* `exists_algAs_isOptimal_Ioo`: Theorem `thm:algorithm_form` for all `θ ∈ (0, π)`.
-/

public section

namespace Papers.arxiv_2608_12039

open scoped ENNReal

/-- Optimal positive checkpoint distance `k_θ` from `main.tex`, Equations `eq:k_theta` and
`eq:k_theta_def`:
`(5 + 2 cos θ + cos(2 θ) + √(2 cos² θ (11 + 4 cos θ + cos(2 θ)))) / 8`. -/
public noncomputable def kTheta (θ : ℝ) : ℝ :=
  (5 + 2 * Real.cos θ + Real.cos (2 * θ) +
    Real.sqrt (2 * Real.cos θ ^ 2 * (11 + 4 * Real.cos θ + Real.cos (2 * θ)))) / 8

/-- Closed-form competitive ratio `(1 + cos θ + √((1 + cos θ)² + 4)) / 2` attained by `A_{k_θ}` for
`θ ∈ [0, π / 2]`. -/
public noncomputable def crKClosed (θ : ℝ) : ℝ :=
  (1 + Real.cos θ + Real.sqrt ((1 + Real.cos θ) ^ 2 + 4)) / 2

/-- Explicit formula for `crKClosed θ`. -/
public theorem crKClosed_eq (θ : ℝ) :
    crKClosed θ = (1 + Real.cos θ + Real.sqrt ((1 + Real.cos θ) ^ 2 + 4)) / 2 := by rfl

section Lemmas35And36

/-- **Lemma 3.5 (`lem:key_ineq`, continuous form)**: For `θ ∈ (0, π)` and `s ≥ 0`, whenever
`1 + α cos θ ≥ 0` and `d_-(s, θ) ≥ 0`, we have `α(s, θ) ≤ CR(s, d_-(s, θ), θ)`. -/
public theorem crRatio_dMinus_ge_alpha {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hs : 0 ≤ s) (hrad : 0 ≤ 1 + alpha s θ * Real.cos θ) (hdm : 0 ≤ dMinus s θ) :
    alpha s θ ≤ crRatio s (dMinus s θ) θ := by
  simpa [crRatio_zero] using crRatio_le_crRatio_dMinus hθ0 hθπ hs hrad hdm le_rfl

/-- **Lemma 3.5 (`lem:key_ineq`, `s > 0` form)**: For `θ ∈ (0, π)` and `s > 0`,
`CR_{d ≤ s}(s, θ) ≤ CR(s, d_-(s, θ), θ)` wherever `d_-(s, θ)` exists and is nonnegative. -/
public theorem crRatio_dMinus_ge_crLeq {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hs : 0 < s) (hrad : 0 ≤ 1 + alpha s θ * Real.cos θ) (hdm : 0 ≤ dMinus s θ) :
    crLeq s θ ≤ crRatio s (dMinus s θ) θ := by
  rw [crLeq_eq_alpha hs θ]
  exact crRatio_dMinus_ge_alpha hθ0 hθπ (le_of_lt hs) hrad hdm

/-- **Lemma 3.6 (`lem:cr_dminus_increasing`)**: For `θ ∈ (0, π)`, `s ↦ CR(s, d_-(s, θ), θ)` is
strictly increasing on `{s ≥ 0 | 0 ≤ 1 + α(s, θ) cos θ ∧ 0 ≤ d_-(s, θ)}`. -/
public theorem crRatio_dMinus_strictMonoOn {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    StrictMonoOn (fun s ↦ crRatio s (dMinus s θ) θ)
      {s : ℝ | 0 ≤ s ∧ 0 ≤ 1 + alpha s θ * Real.cos θ ∧ 0 ≤ dMinus s θ} := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hα_lt : alpha s₁ θ < alpha s₂ θ := alpha_strictMono_Ioo hθ0 hθπ hlt
  have hden_pos : 0 < rho θ (dMinus s₁ θ) + dMinus s₁ θ :=
    lt_of_lt_of_le one_pos (one_le_rho_add θ hs₁.2.2)
  have h1 : crRatio s₁ (dMinus s₁ θ) θ < crRatio s₂ (dMinus s₁ θ) θ := by
    rw [crRatio_eq, crRatio_eq]
    exact div_lt_div_of_pos_right (by linarith) hden_pos
  have h2 : crRatio s₂ (dMinus s₁ θ) θ ≤ crRatio s₂ (dMinus s₂ θ) θ :=
    crRatio_le_crRatio_dMinus hθ0 hθπ hs₂.1 hs₂.2.1 hs₂.2.2 hs₁.2.2
  exact lt_of_lt_of_le h1 h2

end Lemmas35And36

section KThetaAndCrossing

/-- `kTheta` is an even function of `θ`. -/
public theorem kTheta_neg (θ : ℝ) : kTheta (-θ) = kTheta θ := by
  simp [kTheta, Real.cos_neg]

/-- `kTheta θ > 0` for all `θ : ℝ`. -/
public theorem kTheta_pos (θ : ℝ) : 0 < kTheta θ := by
  unfold kTheta
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hpoly : 0 < 5 + 2 * Real.cos θ + Real.cos (2 * θ) := by
    rw [hcos2]
    nlinarith [sq_nonneg (Real.cos θ + 1 / 2)]
  have hsq : 0 ≤ Real.sqrt (2 * Real.cos θ ^ 2 * (11 + 4 * Real.cos θ + Real.cos (2 * θ))) :=
    Real.sqrt_nonneg _
  linarith

/-- `kTheta θ ≥ 0` for all `θ : ℝ`. -/
public theorem kTheta_nonneg (θ : ℝ) : 0 ≤ kTheta θ :=
  le_of_lt (kTheta_pos θ)

/-- Upper bound `kTheta θ < 2` for all `θ : ℝ`. -/
public theorem kTheta_lt_two (θ : ℝ) : kTheta θ < 2 := by
  unfold kTheta
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hc2_le : Real.cos θ ^ 2 ≤ 1 := by nlinarith
  have hrad_le : 2 * Real.cos θ ^ 2 * (11 + 4 * Real.cos θ + Real.cos (2 * θ)) ≤ 32 := by
    rw [hcos2]; nlinarith
  have hsqrt_lt :
      Real.sqrt (2 * Real.cos θ ^ 2 * (11 + 4 * Real.cos θ + Real.cos (2 * θ))) < 6 := by
    calc Real.sqrt (2 * Real.cos θ ^ 2 * (11 + 4 * Real.cos θ + Real.cos (2 * θ)))
        ≤ Real.sqrt 32 := Real.sqrt_le_sqrt hrad_le
      _ < Real.sqrt (6 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 6 := Real.sqrt_sq (by norm_num)
  have hpoly_le : 5 + 2 * Real.cos θ + Real.cos (2 * θ) ≤ 8 := by
    rw [hcos2]; nlinarith
  linarith

/-- Simplified formula for `kTheta θ` when `cos θ ≥ 0`:
`k_θ = (2 + cos θ + cos² θ + cos θ √((1 + cos θ)² + 4)) / 4`. -/
public theorem kTheta_eq_of_cos_nonneg {θ : ℝ} (hg : 0 ≤ Real.cos θ) :
    kTheta θ = (2 + Real.cos θ + Real.cos θ ^ 2 +
      Real.cos θ * Real.sqrt ((1 + Real.cos θ) ^ 2 + 4)) / 4 := by
  unfold kTheta
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hrad : 2 * Real.cos θ ^ 2 * (11 + 4 * Real.cos θ + Real.cos (2 * θ)) =
      (2 * Real.cos θ) ^ 2 * ((1 + Real.cos θ) ^ 2 + 4) := by
    rw [hcos2]; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), hcos2]
  ring

/-- Quadratic identity satisfied by `crKClosed θ`: `M² = (1 + cos θ) M + 1`. -/
public theorem crKClosed_sq (θ : ℝ) :
    crKClosed θ ^ 2 = (1 + Real.cos θ) * crKClosed θ + 1 := by
  unfold crKClosed
  set R := Real.sqrt ((1 + Real.cos θ) ^ 2 + 4)
  have hR2 : R ^ 2 = (1 + Real.cos θ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hR2

/-- Bounds `1 ≤ crKClosed θ < 3` for all `θ : ℝ`. -/
public theorem crKClosed_bounds (θ : ℝ) : 1 ≤ crKClosed θ ∧ crKClosed θ < 3 := by
  unfold crKClosed
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hR_ge : 2 ≤ Real.sqrt ((1 + Real.cos θ) ^ 2 + 4) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((1 + Real.cos θ) ^ 2 + 4) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 + Real.cos θ)])
  have hR_lt : Real.sqrt ((1 + Real.cos θ) ^ 2 + 4) < 3 := by
    calc Real.sqrt ((1 + Real.cos θ) ^ 2 + 4)
        ≤ Real.sqrt 8 := Real.sqrt_le_sqrt (by nlinarith)
      _ < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- When `cos θ ≥ 0`, `kTheta θ = crKClosed θ * (crKClosed θ - 1) / 2`. -/
public theorem kTheta_eq_crKClosed {θ : ℝ} (hg : 0 ≤ Real.cos θ) :
    kTheta θ = crKClosed θ * (crKClosed θ - 1) / 2 := by
  rw [kTheta_eq_of_cos_nonneg hg, crKClosed]
  set R := Real.sqrt ((1 + Real.cos θ) ^ 2 + 4)
  have hR2 : R ^ 2 = (1 + Real.cos θ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  linear_combination -(1 / 8 : ℝ) * hR2

/-- When `cos θ ≥ 0`, `ρ(θ, k_θ) = crKClosed θ * (3 - crKClosed θ) / 2`. -/
public theorem rho_kTheta_eq {θ : ℝ} (hg : 0 ≤ Real.cos θ) :
    rho θ (kTheta θ) = crKClosed θ * (3 - crKClosed θ) / 2 := by
  set M := crKClosed θ
  have hMsq : M ^ 2 = (1 + Real.cos θ) * M + 1 := crKClosed_sq θ
  have hM_gt : 1 < M := by
    dsimp only [M, crKClosed]
    have hR : 2 ≤ Real.sqrt ((1 + Real.cos θ) ^ 2 + 4) := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((1 + Real.cos θ) ^ 2 + 4) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 + Real.cos θ)])
    linarith
  have hM_lt : M < 3 := (crKClosed_bounds θ).2
  have hnonneg : 0 ≤ M * (3 - M) / 2 := by nlinarith
  rw [rho_eq, Real.sqrt_eq_iff_eq_sq (rho_radicand_nonneg θ (kTheta θ)) hnonneg,
    kTheta_eq_crKClosed hg]
  linear_combination (M ^ 2 - M - 1 + Real.cos θ * M) * hMsq +
    (-(M ^ 2 - M - 1 + Real.cos θ * M) + (M - 1)) * hMsq

/-- When `cos θ ≥ 0`, `α(k_θ, θ) = crKClosed θ`. -/
public theorem alpha_kTheta_eq {θ : ℝ} (hg : 0 ≤ Real.cos θ) :
    alpha (kTheta θ) θ = crKClosed θ := by
  rw [alpha_eq, rho_kTheta_eq hg, kTheta_eq_crKClosed hg]
  ring

/-- When `cos θ ≥ 0`, `CR(k_θ, k_θ, θ) = α(k_θ, θ) = crKClosed θ`. -/
public theorem crRatio_kTheta_self_eq {θ : ℝ} (hg : 0 ≤ Real.cos θ) :
    crRatio (kTheta θ) (kTheta θ) θ = alpha (kTheta θ) θ := by
  rw [crRatio_eq, ← alpha_eq (kTheta θ) θ, alpha_kTheta_eq hg, kTheta_eq_crKClosed hg]
  have hM_pos : 0 < crKClosed θ := lt_of_lt_of_le one_pos (crKClosed_bounds θ).1
  have hMne : crKClosed θ ≠ 0 := ne_of_gt hM_pos
  field_simp
  ring

/-- Auxiliary crossing function `f(s) = (ρ(θ, s) + s)² - (ρ(θ, s) + 3 s)` from `main.tex`,
proof of Lemma `lem:crossing`. -/
private noncomputable def crossingFn (θ s : ℝ) : ℝ :=
  (rho θ s + s) ^ 2 - (rho θ s + 3 * s)

private theorem crossingFn_eq_mul (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    crossingFn θ s = alpha s θ * (alpha s θ - crRatio s s θ) := by
  unfold crossingFn
  rw [crRatio_eq, alpha_eq]
  have hne : rho θ s + s ≠ 0 := by rw [← alpha_eq]; exact ne_of_gt (alpha_pos hs θ)
  field_simp
  ring

private theorem crossingFn_linear (θ s : ℝ) :
    crossingFn θ s = rho θ s * (2 * s - 1) - (-1 + 3 * s + 2 * s * Real.cos θ - 2 * s ^ 2) := by
  unfold crossingFn
  have hsq : rho θ s ^ 2 = 1 - 2 * s * Real.cos θ + s ^ 2 := rho_sq θ s
  linear_combination hsq

private theorem crossingFn_zero_imp {θ s : ℝ} (hzero : crossingFn θ s = 0) :
    s = 0 ∨ 4 * s ^ 2 - 2 * (2 + Real.cos θ + Real.cos θ ^ 2) * s + (1 + Real.cos θ) = 0 := by
  have hlin : rho θ s * (2 * s - 1) = -1 + 3 * s + 2 * s * Real.cos θ - 2 * s ^ 2 := by
    linarith [crossingFn_linear θ s]
  have hsq_eq : (2 * s - 1) ^ 2 * rho θ s ^ 2 =
      (-1 + 3 * s + 2 * s * Real.cos θ - 2 * s ^ 2) ^ 2 := by
    calc (2 * s - 1) ^ 2 * rho θ s ^ 2 = (rho θ s * (2 * s - 1)) ^ 2 := by ring
      _ = (-1 + 3 * s + 2 * s * Real.cos θ - 2 * s ^ 2) ^ 2 := by rw [hlin]
  rw [rho_sq θ s] at hsq_eq
  have hcub : 2 * s * (4 * s ^ 2 - 2 * (2 + Real.cos θ + Real.cos θ ^ 2) * s +
      (1 + Real.cos θ)) = 0 := by
    linear_combination hsq_eq
  rcases mul_eq_zero.mp hcub with h2s | hq
  · left; linarith
  · right; exact hq

/-- **Lemma 3.7 (`lem:crossing`, exact zeros)**: For `θ ∈ (0, π / 2)` and `s ≥ 0`,
`α(s, θ) = CR(s, s, θ)` if and only if `s = 0` or `s = k_θ`. -/
public theorem crossing_eq_iff {θ s : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2) (hs : 0 ≤ s) :
    alpha s θ = crRatio s s θ ↔ s = 0 ∨ s = kTheta θ := by
  have hg_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hg_lt : Real.cos θ < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt Real.pi_pos⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt hθ0, by linarith⟩) hθ0
    simpa [Real.cos_zero] using hlt
  have hα_pos : 0 < alpha s θ := alpha_pos hs θ
  constructor
  · intro hEq
    have hzero : crossingFn θ s = 0 := by
      rw [crossingFn_eq_mul θ hs, hEq, sub_self, mul_zero]
    rcases crossingFn_zero_imp hzero with rfl | hq
    · exact Or.inl rfl
    · right
      set g := Real.cos θ
      set R := Real.sqrt ((1 + g) ^ 2 + 4)
      have hR2 : R ^ 2 = (1 + g) ^ 2 + 4 := Real.sq_sqrt (by positivity)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
      set sm := (2 + g + g ^ 2 - g * R) / 4
      set sp := (2 + g + g ^ 2 + g * R) / 4
      have hsp : sp = kTheta θ := (kTheta_eq_of_cos_nonneg (le_of_lt hg_pos)).symm
      have hfact : 4 * (s - sm) * (s - sp) = 0 := by
        have h1 : 4 * (s - sm) * (s - sp) =
            4 * s ^ 2 - 2 * (2 + g + g ^ 2) * s + (1 + g) -
              (g ^ 2 / 4) * (R ^ 2 - ((1 + g) ^ 2 + 4)) := by
          dsimp only [sm, sp]
          ring
        rw [h1, hR2, sub_self, mul_zero, sub_zero]
        exact hq
      rcases mul_eq_zero.mp hfact with h4m | hp
      · rcases mul_eq_zero.mp h4m with h4 | hm
        · norm_num at h4
        · -- Rule out the extraneous root `s = sm`
          have hs_eq : s = sm := by linarith
          exfalso
          -- Show `sm < 1 / 2`, so `rho θ sm * (2 * sm - 1) < 0`
          have hsm_lt_half : sm < 1 / 2 := by
            dsimp only [sm]
            have hR_gt : 1 + g < R := by
              have hsq : (1 + g) ^ 2 < (1 + g) ^ 2 + 4 := by linarith
              have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
              rwa [Real.sqrt_sq (by linarith)] at this
            nlinarith
          have hsin_ne : Real.sin θ ≠ 0 :=
            ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith))
          have hlhs_neg : rho θ sm * (2 * sm - 1) < 0 :=
            mul_neg_of_pos_of_neg (rho_pos_of_sin_ne_zero hsin_ne sm) (by linarith)
          -- Show `-1 + 3 * sm + 2 * sm * g - 2 * sm ^ 2 > 0`
          have hrhs_pos : 0 < -1 + 3 * sm + 2 * sm * g - 2 * sm ^ 2 := by
            have hid : -1 + 3 * sm + 2 * sm * g - 2 * sm ^ 2 =
                g * ((5 - g ^ 3) - (1 + g - g ^ 2) * R) / 4 := by
              dsimp only [sm]
              linear_combination -(g ^ 2 / 8) * hR2
            rw [hid]
            have h5pos : 0 < 5 - g ^ 3 := by nlinarith [sq_nonneg g]
            have h1pos : 0 < 1 + g - g ^ 2 := by nlinarith
            have hdiff : ((5 - g ^ 3) ^ 2 - ((1 + g - g ^ 2) * R) ^ 2) = 20 - 12 * g := by
              calc (5 - g ^ 3) ^ 2 - ((1 + g - g ^ 2) * R) ^ 2
                  = (5 - g ^ 3) ^ 2 - (1 + g - g ^ 2) ^ 2 * R ^ 2 := by ring
                _ = (5 - g ^ 3) ^ 2 - (1 + g - g ^ 2) ^ 2 * ((1 + g) ^ 2 + 4) := by rw [hR2]
                _ = 20 - 12 * g := by ring
            have hsq_pos : ((1 + g - g ^ 2) * R) ^ 2 < (5 - g ^ 3) ^ 2 := by linarith
            have hlt_inner : (1 + g - g ^ 2) * R < 5 - g ^ 3 := by
              nlinarith [mul_pos h1pos hR_pos]
            exact div_pos (mul_pos hg_pos (by linarith)) (by norm_num)
          have hlin := crossingFn_linear θ sm
          rw [← hs_eq, hzero] at hlin
          rw [hs_eq] at hlin
          change 0 = rho θ sm * (2 * sm - 1) - (-1 + 3 * sm + 2 * sm * g - 2 * sm ^ 2) at hlin
          linarith
      · linarith
  · rintro (rfl | rfl)
    · simp [crRatio_zero]
    · exact (crRatio_kTheta_self_eq (le_of_lt hg_pos)).symm

/-- For `θ ∈ (0, π / 2)`, `1 / 2 < kTheta θ`. -/
public theorem half_lt_kTheta {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2) :
    1 / 2 < kTheta θ := by
  have hg_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  rw [kTheta_eq_of_cos_nonneg (le_of_lt hg_pos)]
  have hR_gt : 0 < Real.sqrt ((1 + Real.cos θ) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  nlinarith [sq_nonneg (Real.cos θ)]

/-- **Lemma 3.7 (`lem:crossing`, sign on `(0, k_θ)`)**: For `θ ∈ (0, π / 2)` and `s ∈ (0, k_θ)`,
`α(s, θ) < CR(s, s, θ)` (equivalently `CR_{d ≤ s}(s, θ) < CR(s, s, θ)`). -/
public theorem alpha_lt_crRatio_self_of_lt_kTheta {θ s : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2)
    (hs0 : 0 < s) (hsk : s < kTheta θ) :
    alpha s θ < crRatio s s θ := by
  have hg_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hhalf_lt : 1 / 2 < kTheta θ := half_lt_kTheta hθ0 hθ2
  have hf_half : crossingFn θ (1 / 2) < 0 := by
    rw [crossingFn_linear]
    linarith
  have hf_ne : ∀ x ∈ Set.Ioo 0 (kTheta θ), crossingFn θ x ≠ 0 := by
    intro x hx h0
    have hα_pos : 0 < alpha x θ := alpha_pos (le_of_lt hx.1) θ
    rw [crossingFn_eq_mul θ (le_of_lt hx.1)] at h0
    rcases mul_eq_zero.mp h0 with hα0 | hsub
    · linarith
    · have hEq : alpha x θ = crRatio x x θ := by linarith
      rcases (crossing_eq_iff hθ0 hθ2 (le_of_lt hx.1)).mp hEq with rfl | rfl
      · linarith [hx.1]
      · linarith [hx.2]
  have hcont : Continuous (crossingFn θ) := by
    unfold crossingFn
    fun_prop
  have hf_neg : crossingFn θ s < 0 := by
    by_contra hge
    push Not at hge
    have hpos : 0 < crossingFn θ s :=
      lt_of_le_of_ne hge (Ne.symm (hf_ne s ⟨hs0, hsk⟩))
    rcases le_total (1 / 2) s with hle | hle
    · rcases intermediate_value_Icc hle hcont.continuousOn ⟨le_of_lt hf_half, le_of_lt hpos⟩ with
        ⟨c, hc, hfc⟩
      exact hf_ne c ⟨by linarith [hc.1], lt_of_le_of_lt hc.2 hsk⟩ hfc
    · rcases intermediate_value_Icc' hle hcont.continuousOn ⟨le_of_lt hf_half, le_of_lt hpos⟩ with
        ⟨c, hc, hfc⟩
      exact hf_ne c ⟨lt_of_lt_of_le hs0 hc.1, lt_of_le_of_lt hc.2 hhalf_lt⟩ hfc
  have hα_pos : 0 < alpha s θ := alpha_pos (le_of_lt hs0) θ
  rw [crossingFn_eq_mul θ (le_of_lt hs0)] at hf_neg
  nlinarith

/-- **Lemma 3.7 (`lem:crossing`, sign on `(k_θ, ∞)`)**: For `θ ∈ (0, π / 2)` and `s > k_θ`,
`CR(s, s, θ) < α(s, θ)` (equivalently `CR(s, s, θ) < CR_{d ≤ s}(s, θ)`). -/
public theorem crRatio_self_lt_alpha_of_gt_kTheta {θ s : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2)
    (hks : kTheta θ < s) :
    crRatio s s θ < alpha s θ := by
  have hs0 : 0 < s := lt_trans (kTheta_pos θ) hks
  have hk_lt4 : kTheta θ < 4 := lt_trans (kTheta_lt_two θ) (by norm_num)
  have hf4 : 0 < crossingFn θ 4 := by
    unfold crossingFn
    have hrho_ge : 3 ≤ rho θ 4 := by
      have hsq : (3 : ℝ) ^ 2 ≤ 1 - 2 * 4 * Real.cos θ + 4 ^ 2 := by
        have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
        nlinarith
      calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - 2 * 4 * Real.cos θ + 4 ^ 2) := Real.sqrt_le_sqrt hsq
        _ = rho θ 4 := (rho_eq θ 4).symm
    have hrho_le : rho θ 4 ≤ 5 := by
      have h := rho_le_one_add θ (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    nlinarith
  have hf_ne : ∀ x ∈ Set.Ioi (kTheta θ), crossingFn θ x ≠ 0 := by
    intro x hx h0
    have hx0 : 0 < x := lt_trans (kTheta_pos θ) hx
    have hα_pos : 0 < alpha x θ := alpha_pos (le_of_lt hx0) θ
    rw [crossingFn_eq_mul θ (le_of_lt hx0)] at h0
    rcases mul_eq_zero.mp h0 with hα0 | hsub
    · linarith
    · have hEq : alpha x θ = crRatio x x θ := by linarith
      rcases (crossing_eq_iff hθ0 hθ2 (le_of_lt hx0)).mp hEq with rfl | rfl
      · linarith
      · exact (ne_of_gt hx) rfl
  have hcont : Continuous (crossingFn θ) := by
    unfold crossingFn
    fun_prop
  have hf_pos : 0 < crossingFn θ s := by
    by_contra hle
    push Not at hle
    have hneg : crossingFn θ s < 0 :=
      lt_of_le_of_ne hle (hf_ne s hks)
    rcases le_total s 4 with h4 | h4
    · rcases intermediate_value_Icc h4 hcont.continuousOn ⟨le_of_lt hneg, le_of_lt hf4⟩ with
        ⟨c, hc, hfc⟩
      exact hf_ne c (lt_of_lt_of_le hks hc.1) hfc
    · rcases intermediate_value_Icc' h4 hcont.continuousOn ⟨le_of_lt hneg, le_of_lt hf4⟩ with
        ⟨c, hc, hfc⟩
      exact hf_ne c (lt_of_lt_of_le hk_lt4 hc.1) hfc
  have hα_pos : 0 < alpha s θ := alpha_pos (le_of_lt hs0) θ
  rw [crossingFn_eq_mul θ (le_of_lt hs0)] at hf_pos
  nlinarith

end KThetaAndCrossing

section OptimalS

/-- Derivative of `s ↦ CR(s, s, θ)`: `2 (1 - s cos θ) / (ρ(θ, s) (ρ(θ, s) + s)²)`
(`main.tex`, proof of Theorem `thm:optimal_s`). -/
public theorem hasDerivAt_crRatio_self {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    HasDerivAt (fun x ↦ crRatio x x θ)
      (2 * (1 - s * Real.cos θ) / (rho θ s * (rho θ s + s) ^ 2)) s := by
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hr_pos : 0 < rho θ s := rho_pos_of_sin_ne_zero hsin s
  have ha_pos : 0 < rho θ s + s := lt_of_lt_of_le one_pos (one_le_rho_add θ hs)
  have hnum : HasDerivAt (fun x ↦ rho θ x + 3 * x) ((s - Real.cos θ) / rho θ s + 3) s :=
    (hasDerivAt_rho hsin s).fun_add (by simpa using (hasDerivAt_id s).const_mul 3)
  have hden : HasDerivAt (fun x ↦ rho θ x + x) ((s - Real.cos θ) / rho θ s + 1) s :=
    (hasDerivAt_rho hsin s).fun_add (hasDerivAt_id s)
  have hq := hnum.fun_div hden (ne_of_gt ha_pos)
  have hfun : (fun x ↦ crRatio x x θ) = (fun x ↦ (rho θ x + 3 * x) / (rho θ x + x)) := by
    ext x
    rw [crRatio_eq, alpha_eq]
    ring
  rw [hfun]
  have heq : (((s - Real.cos θ) / rho θ s + 3) * (rho θ s + s) -
      (rho θ s + 3 * s) * ((s - Real.cos θ) / rho θ s + 1)) / (rho θ s + s) ^ 2 =
      2 * (1 - s * Real.cos θ) / (rho θ s * (rho θ s + s) ^ 2) := by
    have hrne : rho θ s ≠ 0 := ne_of_gt hr_pos
    have hane : rho θ s + s ≠ 0 := ne_of_gt ha_pos
    have hsq := rho_sq θ s
    field_simp
    nlinarith
  rwa [heq] at hq

/-- Continuity of `s ↦ CR(s, s, θ)` on `[0, ∞)`. -/
private theorem continuousOn_crRatio_self (θ : ℝ) :
    ContinuousOn (fun s ↦ crRatio s s θ) (Set.Ici 0) := by
  have hfun : (fun s ↦ crRatio s s θ) = (fun s ↦ (rho θ s + 3 * s) / (rho θ s + s)) := by
    ext s; rw [crRatio_eq, alpha_eq]; ring
  rw [hfun]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
    ne_of_gt (lt_of_lt_of_le one_pos (one_le_rho_add θ hs))

/-- Unimodality endpoint bound on `CR(s, s, θ)`: for `θ ∈ (0, π / 2)` and `0 ≤ a ≤ s ≤ b`,
`min (CR(a, a, θ)) (CR(b, b, θ)) ≤ CR(s, s, θ)` (`main.tex`, proof of Theorem `thm:optimal_s`). -/
private theorem min_le_crRatio_self {θ a b s : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < Real.pi / 2)
    (ha : 0 ≤ a) (has : a ≤ s) (hsb : s ≤ b) :
    min (crRatio a a θ) (crRatio b b θ) ≤ crRatio s s θ := by
  have hθπ : θ < Real.pi := by linarith
  have hg_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  set c := 1 / Real.cos θ
  have hc_pos : 0 < c := by positivity
  have hmono : MonotoneOn (fun x ↦ crRatio x x θ) (Set.Icc 0 c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      ((continuousOn_crRatio_self θ).mono fun x hx ↦ hx.1) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      exact (hasDerivAt_crRatio_self hθ0 hθπ hx0).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_crRatio_self hθ0 hθπ (le_of_lt hx.1)).deriv]
      have hnum : 0 ≤ 1 - x * Real.cos θ := by
        have hxle : x ≤ 1 / Real.cos θ := le_of_lt hx.2
        have := (le_div_iff₀ hg_pos).mp hxle
        linarith
      have hden : 0 < rho θ x * (rho θ x + x) ^ 2 :=
        mul_pos (rho_pos_of_sin_ne_zero hsin x)
          (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_rho_add θ (le_of_lt hx.1))))
      exact div_nonneg (by linarith) (le_of_lt hden)
  have hanti : AntitoneOn (fun x ↦ crRatio x x θ) (Set.Ici c) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici c)
      ((continuousOn_crRatio_self θ).mono fun x hx ↦ le_trans (le_of_lt hc_pos) hx) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_trans (le_of_lt hc_pos) (le_of_lt hx)
      exact (hasDerivAt_crRatio_self hθ0 hθπ hx0).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_trans (le_of_lt hc_pos) (le_of_lt hx)
      rw [(hasDerivAt_crRatio_self hθ0 hθπ hx0).deriv]
      have hnum : 1 - x * Real.cos θ ≤ 0 := by
        have hxge : 1 / Real.cos θ ≤ x := le_of_lt hx
        have := (div_le_iff₀ hg_pos).mp hxge
        linarith
      have hden : 0 < rho θ x * (rho θ x + x) ^ 2 :=
        mul_pos (rho_pos_of_sin_ne_zero hsin x)
          (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_rho_add θ hx0)))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
  rcases le_total s c with hsc | hcs
  · exact le_trans (min_le_left _ _) (hmono ⟨ha, le_trans has hsc⟩ ⟨le_trans ha has, hsc⟩ has)
  · exact le_trans (min_le_right _ _) (hanti hcs (le_trans hcs hsb) hsb)

/-- For `θ ∈ [π / 2, π)`, `s ↦ CR(s, s, θ)` is monotone increasing on `[0, ∞)`. -/
private theorem monotoneOn_crRatio_self_of_ge_pi_div_two {θ : ℝ}
    (hθ2 : Real.pi / 2 ≤ θ) (hθπ : θ < Real.pi) :
    MonotoneOn (fun x ↦ crRatio x x θ) (Set.Ici 0) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ2
  have hg_le : Real.cos θ ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ2 (by linarith [Real.pi_pos])
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_crRatio_self θ) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_crRatio_self hθ0 hθπ (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    rw [(hasDerivAt_crRatio_self hθ0 hθπ (le_of_lt hx_pos)).deriv]
    have hnum : 0 ≤ 1 - x * Real.cos θ := by nlinarith
    have hden : 0 < rho θ x * (rho θ x + x) ^ 2 :=
      mul_pos (rho_pos_of_sin_ne_zero hsin x)
        (sq_pos_of_pos (lt_of_lt_of_le one_pos (one_le_rho_add θ (le_of_lt hx_pos))))
    exact div_nonneg (by linarith) (le_of_lt hden)

/-- At `s = 0`, `0 < dMinus 0 θ < 1` for every `θ ∈ (0, π)`. -/
public theorem dMinus_zero_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    0 < dMinus 0 θ ∧ dMinus 0 θ < 1 := by
  have hcos_gt : -1 < Real.cos θ := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_of_lt hθ0, le_of_lt hθπ⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt Real.pi_pos, le_rfl⟩) hθπ
    simpa [Real.cos_pi] using hlt
  have hcos_lt : Real.cos θ < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt Real.pi_pos⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt hθ0, le_of_lt hθπ⟩) hθ0
    simpa [Real.cos_zero] using hlt
  have hden := dMinus_denom_pos hθ0 hθπ le_rfl
  constructor
  · rw [dMinus_eq, alpha_zero]
    refine div_pos ?_ (by simpa [alpha_zero] using hden)
    nlinarith
  · rw [dMinus_eq, alpha_zero, div_lt_one (by simpa [alpha_zero] using hden)]
    have h1mg2 : 0 < 1 - Real.cos θ ^ 2 := by nlinarith
    have h1pg : 0 < 1 + 1 * Real.cos θ := by linarith
    have hrad : 0 < (1 - Real.cos θ ^ 2) * (1 + 1 * Real.cos θ) := mul_pos h1mg2 h1pg
    have hsq2 : (1 - Real.cos θ ^ 2) ^ 2 < 4 * ((1 - Real.cos θ ^ 2) * (1 + 1 * Real.cos θ)) := by
      have hfac : 4 * ((1 - Real.cos θ ^ 2) * (1 + 1 * Real.cos θ)) - (1 - Real.cos θ ^ 2) ^ 2 =
          (1 - Real.cos θ ^ 2) * (1 + Real.cos θ) * (3 + Real.cos θ) := by ring
      have hpos : 0 < (1 - Real.cos θ ^ 2) * (1 + Real.cos θ) * (3 + Real.cos θ) :=
        mul_pos (mul_pos h1mg2 (by linarith)) (by linarith)
      linarith
    have hsqrt_gt :
        1 - Real.cos θ ^ 2 < 2 * Real.sqrt ((1 - Real.cos θ ^ 2) * (1 + 1 * Real.cos θ)) := by
      have h := Real.sq_sqrt (le_of_lt hrad)
      nlinarith [Real.sqrt_nonneg ((1 - Real.cos θ ^ 2) * (1 + 1 * Real.cos θ))]
    linarith

/-- Existence of the unique fixed point `ℓ_θ > 0` with `d_-(ℓ_θ, θ) = ℓ_θ` and
`0 < 1 + α(ℓ_θ, θ) cos θ` for every `θ ∈ (0, π)`. -/
public theorem exists_fixedPoint_dMinus {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ∃ l : ℝ, 0 < l ∧ 0 < 1 + alpha l θ * Real.cos θ ∧ dMinus l θ = l := by
  have hdm0 := dMinus_zero_bounds hθ0 hθπ
  have hg_gt : -1 < Real.cos θ := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_of_lt hθ0, le_of_lt hθπ⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt Real.pi_pos, le_rfl⟩) hθπ
    simpa [Real.cos_pi] using hlt
  rcases le_or_gt 0 (Real.cos θ) with hg | hg
  · -- `cos θ ≥ 0`: `1 + α cos θ ≥ 1` everywhere on `[0, 1]`
    have hrad : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + alpha s θ * Real.cos θ := fun s hs ↦ by
      have : 0 ≤ alpha s θ * Real.cos θ := mul_nonneg (le_of_lt (alpha_pos hs.1 θ)) hg
      linarith
    have hcont : ContinuousOn (fun s ↦ dMinus s θ - s) (Set.Icc 0 1) :=
      ((continuousOn_dMinus hθ0 hθπ).mono
        (fun s (hs : s ∈ Set.Icc 0 1) ↦ ⟨hs.1, hrad s hs⟩)).sub continuousOn_id
    have h0 : 0 < dMinus 0 θ - 0 := by linarith [hdm0.1]
    have h1 : dMinus 1 θ - 1 < 0 := by
      have hrad0 : 0 < 1 + alpha 0 θ * Real.cos θ := by rw [alpha_zero]; linarith
      have hrad1 : 0 < 1 + alpha 1 θ * Real.cos θ := by
        have := mul_nonneg (le_of_lt (alpha_pos zero_le_one θ)) hg; linarith
      have hanti := dMinus_strictAntiOn hθ0 hθπ ⟨le_rfl, hrad0⟩ ⟨zero_le_one, hrad1⟩ zero_lt_one
      linarith [hdm0.2]
    rcases intermediate_value_Icc' zero_le_one hcont ⟨le_of_lt h1, le_of_lt h0⟩ with ⟨l, hl, hfl⟩
    have hl_pos : 0 < l := lt_of_le_of_ne hl.1 fun heq ↦ by
      rw [← heq] at hfl; linarith
    have hl_rad : 0 < 1 + alpha l θ * Real.cos θ := by
      have : 0 ≤ alpha l θ * Real.cos θ := mul_nonneg (le_of_lt (alpha_pos hl.1 θ)) hg
      linarith
    exact ⟨l, hl_pos, hl_rad, by linarith⟩
  · -- `cos θ < 0`: find `s_lim > 0` where `1 + α(s_lim, θ) cos θ = 0`
    have hα0 : 0 < 1 + alpha 0 θ * Real.cos θ := by rw [alpha_zero]; linarith
    set b : ℝ := -1 / Real.cos θ + 1
    have hb_pos : 0 < b := by
      have : 0 < -1 / Real.cos θ := div_pos_of_neg_of_neg (by norm_num) hg
      linarith
    have hαb : 1 + alpha b θ * Real.cos θ < 0 := by
      have hge : b ≤ alpha b θ := by
        rw [alpha_eq]; linarith [rho_nonneg θ b]
      have hmul : alpha b θ * Real.cos θ ≤ b * Real.cos θ :=
        mul_le_mul_of_nonpos_right hge (le_of_lt hg)
      have hbc : b * Real.cos θ = -1 + Real.cos θ := by
        dsimp only [b]; field_simp [ne_of_lt hg]
      linarith
    have hcont_r : ContinuousOn (fun s ↦ 1 + alpha s θ * Real.cos θ) (Set.Icc 0 b) := by
      fun_prop
    rcases intermediate_value_Icc' (le_of_lt hb_pos) hcont_r ⟨le_of_lt hαb, le_of_lt hα0⟩ with
      ⟨slim, hsl_mem, hsl_eq⟩
    have hsl_pos : 0 < slim := lt_of_le_of_ne hsl_mem.1 fun heq ↦ by
      rw [← heq] at hsl_eq; linarith
    have hrad : ∀ s ∈ Set.Icc 0 slim, 0 ≤ 1 + alpha s θ * Real.cos θ := by
      intro s hs
      have hmono := (alpha_strictMono_Ioo hθ0 hθπ).monotone hs.2
      nlinarith
    have hdm_slim_neg : dMinus slim θ < 0 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · have hden := dMinus_denom_pos hθ0 hθπ hsl_mem.1
        have hnum : 4 + 4 * alpha slim θ * Real.cos θ -
            alpha slim θ ^ 2 * (1 - Real.cos θ ^ 2) = 0 := by
          rw [dMinus_eq] at h0
          exact (div_eq_zero_iff.mp h0.symm).resolve_right (ne_of_gt hden)
        have h1mg2 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
          have hcs := Real.cos_sq_add_sin_sq θ; linarith
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
        have ha_pos : 0 < alpha slim θ := alpha_pos hsl_mem.1 θ
        rw [h1mg2] at hnum
        nlinarith [sq_pos_of_pos ha_pos, sq_pos_of_pos hsin_pos]
      · have hstrict := one_add_alpha_cos_pos_of_dMinus_pos hθ0 hθπ hsl_mem.1 (by linarith) hpos
        linarith
    have hcont : ContinuousOn (fun s ↦ dMinus s θ - s) (Set.Icc 0 slim) :=
      ((continuousOn_dMinus hθ0 hθπ).mono
        (fun s (hs : s ∈ Set.Icc 0 slim) ↦ ⟨hs.1, hrad s hs⟩)).sub continuousOn_id
    have h0 : 0 < dMinus 0 θ - 0 := by linarith [hdm0.1]
    have h1 : dMinus slim θ - slim < 0 := by linarith
    rcases intermediate_value_Icc' (le_of_lt hsl_pos) hcont ⟨le_of_lt h1, le_of_lt h0⟩ with
      ⟨l, hl, hfl⟩
    have hl_pos : 0 < l := lt_of_le_of_ne hl.1 fun heq ↦ by
      rw [← heq] at hfl; linarith
    have hl_lt : l < slim := lt_of_le_of_ne hl.2 fun heq ↦ by
      rw [heq] at hfl; linarith
    have hl_rad : 0 < 1 + alpha l θ * Real.cos θ := by
      have hlt := alpha_strictMono_Ioo hθ0 hθπ hl_lt
      nlinarith
    exact ⟨l, hl_pos, hl_rad, by linarith⟩

/-- For `θ ∈ [π / 2, π)`, `CR(A_0, θ) ≤ CR(A_s, θ)` for every `s ≥ 0`. -/
public theorem crAs_zero_le_of_ge_pi_div_two {θ s : ℝ}
    (hθ2 : Real.pi / 2 ≤ θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    crAs 0 θ ≤ crAs s θ := by
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ2
  have hg_le : Real.cos θ ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hθ2 (by linarith [Real.pi_pos])
  rcases exists_fixedPoint_dMinus hθ0 hθπ with ⟨l, hl_pos, hl_rad, hl_eq⟩
  have hdm0 := dMinus_zero_bounds hθ0 hθπ
  have hrad0 : 0 ≤ 1 + alpha 0 θ * Real.cos θ := by
    rw [alpha_zero]
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_of_lt hθ0, le_of_lt hθπ⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt Real.pi_pos, le_rfl⟩) hθπ
    rw [Real.cos_pi] at hlt
    linarith
  have hcr0 : crAs 0 θ = crRatio 0 (dMinus 0 θ) θ := by
    rw [crAs_eq_max_alpha hθ0 hθπ le_rfl, crGt_eq hθ0 hθπ le_rfl]
    simp only [hrad0, hdm0.1, and_self, ↓reduceIte]
    exact max_eq_right (crRatio_dMinus_ge_alpha hθ0 hθπ le_rfl hrad0 (le_of_lt hdm0.1))
  rcases le_or_gt s l with hsl | hls
  · -- `0 ≤ s ≤ l`: `dMinus s θ ≥ l ≥ s`, so `crAs s θ ≥ crRatio s (dMinus s θ) θ ≥ crAs 0 θ`
    have hs_rad : 0 < 1 + alpha s θ * Real.cos θ := by
      have hmono := (alpha_strictMono_Ioo hθ0 hθπ).monotone hsl
      nlinarith
    have hdm_ge : l ≤ dMinus s θ := by
      rcases eq_or_lt_of_le hsl with rfl | hlt
      · exact le_of_eq hl_eq.symm
      · rw [← hl_eq]
        exact le_of_lt (dMinus_strictAntiOn hθ0 hθπ ⟨hs, hs_rad⟩ ⟨le_of_lt hl_pos, hl_rad⟩ hlt)
    have hcr_s_ge : crRatio s (dMinus s θ) θ ≤ crAs s θ := by
      rw [crAs_eq_max_alpha hθ0 hθπ hs, crGt_eq hθ0 hθπ hs]
      rcases eq_or_lt_of_le hsl with rfl | hlt
      · rw [hl_eq]
        exact le_trans (by split_ifs <;> rfl) (le_max_right _ _)
      · have hs_lt_dm : s < dMinus s θ := lt_of_lt_of_le hlt hdm_ge
        simp only [le_of_lt hs_rad, hs_lt_dm, and_self, ↓reduceIte]
        exact le_max_right _ _
    have hmono := (crRatio_dMinus_strictMonoOn hθ0 hθπ).monotoneOn
      ⟨le_rfl, hrad0, le_of_lt hdm0.1⟩
      ⟨hs, le_of_lt hs_rad, le_trans (le_of_lt hl_pos) hdm_ge⟩ hs
    linarith
  · -- `l < s`: `crAs s θ ≥ crRatio s s θ ≥ crRatio l l θ = crRatio l (dMinus l θ) θ ≥ crAs 0 θ`
    have h1 : crAs 0 θ ≤ crRatio l (dMinus l θ) θ := by
      rw [hcr0]
      exact le_of_lt (crRatio_dMinus_strictMonoOn hθ0 hθπ
        ⟨le_rfl, hrad0, le_of_lt hdm0.1⟩
        ⟨le_of_lt hl_pos, le_of_lt hl_rad, by rw [hl_eq]; exact le_of_lt hl_pos⟩ hl_pos)
    have h2 : crRatio l l θ ≤ crRatio s s θ :=
      monotoneOn_crRatio_self_of_ge_pi_div_two hθ2 hθπ (le_of_lt hl_pos) hs (le_of_lt hls)
    have h3 : crRatio s s θ ≤ crAs s θ := by
      rw [crAs_eq_max_alpha hθ0 hθπ hs]
      exact le_trans (crRatio_self_le_crGt hθ0 hθπ hs) (le_max_right _ _)
    rw [hl_eq] at h1
    linarith

/-- **Theorem 3.8 (`thm:optimal_s`, inequality form)**: For every `θ ∈ (0, π)` and `s ≥ 0`,
`min { CR(A_0, θ), CR(A_{k_θ}, θ) } ≤ CR(A_s, θ)`. -/
public theorem crAs_ge_min {θ s : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hs : 0 ≤ s) :
    min (crAs 0 θ) (crAs (kTheta θ) θ) ≤ crAs s θ := by
  by_cases hθ2 : θ < Real.pi / 2
  · have hg_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
    have hrad_all : ∀ x : ℝ, 0 ≤ x → 0 < 1 + alpha x θ * Real.cos θ := fun x hx ↦ by
      have : 0 < alpha x θ * Real.cos θ := mul_pos (alpha_pos hx θ) hg_pos
      linarith
    rcases exists_fixedPoint_dMinus hθ0 hθπ with ⟨l, hl_pos, hl_rad, hl_eq⟩
    have hdm0 := dMinus_zero_bounds hθ0 hθπ
    have hcr0 : crAs 0 θ = crRatio 0 (dMinus 0 θ) θ := by
      rw [crAs_eq_max_alpha hθ0 hθπ le_rfl, crGt_eq hθ0 hθπ le_rfl]
      simp only [le_of_lt (hrad_all 0 le_rfl), hdm0.1, and_self, ↓reduceIte]
      exact max_eq_right (crRatio_dMinus_ge_alpha hθ0 hθπ le_rfl
        (le_of_lt (hrad_all 0 le_rfl)) (le_of_lt hdm0.1))
    -- Show `l < kTheta θ`: at `s = l`, `alpha l θ < crRatio l l θ`
    have hl_lt_k : l < kTheta θ := by
      have hα_lt_ll : alpha l θ < crRatio l l θ := by
        have hstrict := crRatio_strictMonoOn_le_dMinus hθ0 hθπ (le_of_lt hl_pos)
          (le_of_lt hl_rad)
        have hlt_cr := hstrict ⟨le_rfl, by rw [hl_eq]; exact le_of_lt hl_pos⟩
          ⟨by rw [hl_eq]; exact le_of_lt hl_pos, le_rfl⟩ (by rw [hl_eq]; exact hl_pos)
        simpa [crRatio_zero, hl_eq] using hlt_cr
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · have hEq := crRatio_kTheta_self_eq (le_of_lt hg_pos)
        linarith
      · have hlt := crRatio_self_lt_alpha_of_gt_kTheta hθ0 hθ2 hgt
        linarith
    -- Compute `crAs (kTheta θ) θ = alpha (kTheta θ) θ = crRatio (kTheta θ) (kTheta θ) θ`
    have hdm_k_le : dMinus (kTheta θ) θ < kTheta θ := by
      have hanti := dMinus_strictAntiOn hθ0 hθπ
        ⟨le_of_lt hl_pos, hl_rad⟩
        ⟨kTheta_nonneg θ, hrad_all (kTheta θ) (kTheta_nonneg θ)⟩ hl_lt_k
      linarith
    have hcr_k : crAs (kTheta θ) θ = alpha (kTheta θ) θ := by
      rw [crAs_eq_max_alpha hθ0 hθπ (kTheta_nonneg θ), crGt_eq hθ0 hθπ (kTheta_nonneg θ)]
      have hnot : ¬ (0 ≤ 1 + alpha (kTheta θ) θ * Real.cos θ ∧
          kTheta θ < dMinus (kTheta θ) θ) := fun h ↦ by linarith [h.2]
      simp only [hnot, ↓reduceIte, crRatio_kTheta_self_eq (le_of_lt hg_pos), max_self]
    -- Case split on the three regimes `[0, l]`, `[l, k_θ]`, `[k_θ, ∞)`
    by_cases hsl : s ≤ l
    · -- Regime 1: `s ∈ [0, l]`
      have hdm_ge : l ≤ dMinus s θ := by
        rcases eq_or_lt_of_le hsl with rfl | hlt
        · exact le_of_eq hl_eq.symm
        · rw [← hl_eq]
          exact le_of_lt (dMinus_strictAntiOn hθ0 hθπ
            ⟨hs, hrad_all s hs⟩ ⟨le_of_lt hl_pos, hl_rad⟩ hlt)
      have hcr_s_ge : crRatio s (dMinus s θ) θ ≤ crAs s θ := by
        rw [crAs_eq_max_alpha hθ0 hθπ hs, crGt_eq hθ0 hθπ hs]
        rcases eq_or_lt_of_le hsl with rfl | hlt
        · rw [hl_eq]
          exact le_trans (by split_ifs <;> rfl) (le_max_right _ _)
        · have hs_lt_dm : s < dMinus s θ := lt_of_lt_of_le hlt hdm_ge
          simp only [le_of_lt (hrad_all s hs), hs_lt_dm, and_self, ↓reduceIte]
          exact le_max_right _ _
      have hmono := (crRatio_dMinus_strictMonoOn hθ0 hθπ).monotoneOn
        ⟨le_rfl, le_of_lt (hrad_all 0 le_rfl), le_of_lt hdm0.1⟩
        ⟨hs, le_of_lt (hrad_all s hs), le_trans (le_of_lt hl_pos) hdm_ge⟩ hs
      exact le_trans (min_le_left _ _) (by linarith)
    · push Not at hsl
      by_cases hsk : s ≤ kTheta θ
      · -- Regime 2: `s ∈ (l, k_θ]`
        have hcr_s_ge : crRatio s s θ ≤ crAs s θ := by
          rw [crAs_eq_max_alpha hθ0 hθπ hs]
          exact le_trans (crRatio_self_le_crGt hθ0 hθπ hs) (le_max_right _ _)
        have hunim := min_le_crRatio_self hθ0 hθ2 (le_of_lt hl_pos) (le_of_lt hsl) hsk
        have hcr0_le_l : crAs 0 θ ≤ crRatio l l θ := by
          have hlt := crRatio_dMinus_strictMonoOn hθ0 hθπ
            ⟨le_rfl, le_of_lt (hrad_all 0 le_rfl), le_of_lt hdm0.1⟩
            ⟨le_of_lt hl_pos, le_of_lt hl_rad, by rw [hl_eq]; exact le_of_lt hl_pos⟩ hl_pos
          rw [hcr0]
          have hlt' : crRatio 0 (dMinus 0 θ) θ < crRatio l l θ := by simpa [hl_eq] using hlt
          exact le_of_lt hlt'
        have hcrk_eq : crRatio (kTheta θ) (kTheta θ) θ = crAs (kTheta θ) θ := by
          rw [hcr_k, crRatio_kTheta_self_eq (le_of_lt hg_pos)]
        rw [hcrk_eq] at hunim
        have hmin_le : min (crAs 0 θ) (crAs (kTheta θ) θ) ≤
            min (crRatio l l θ) (crAs (kTheta θ) θ) := min_le_min_right _ hcr0_le_l
        linarith
      · -- Regime 3: `s > k_θ`
        push Not at hsk
        have hmono : alpha (kTheta θ) θ < alpha s θ := alpha_strictMono_Ioo hθ0 hθπ hsk
        have hα_le : alpha s θ ≤ crAs s θ := by
          rw [crAs_eq_max_alpha hθ0 hθπ hs]
          exact le_max_left _ _
        exact le_trans (min_le_right _ _) (by linarith)
  · push Not at hθ2
    exact le_trans (min_le_left _ _) (crAs_zero_le_of_ge_pi_div_two hθ2 hθπ hs)

/-- **Theorem 3.8 (`thm:optimal_s`, `IsLeast` form)**: For every `θ ∈ (0, π)`, the minimum of
`CR(A_s, θ)` over `s ≥ 0` is attained and equals `min { CR(A_0, θ), CR(A_{k_θ}, θ) }`. -/
public theorem isLeast_crAs_image {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    IsLeast ((fun s ↦ crAs s θ) '' Set.Ici 0) (min (crAs 0 θ) (crAs (kTheta θ) θ)) := by
  constructor
  · rcases le_total (crAs 0 θ) (crAs (kTheta θ) θ) with h | h
    · rw [min_eq_left h]
      exact ⟨0, le_rfl, rfl⟩
    · rw [min_eq_right h]
      exact ⟨kTheta θ, kTheta_nonneg θ, rfl⟩
  · rintro y ⟨s, hs, rfl⟩
    exact crAs_ge_min hθ0 hθπ hs

/-- **Theorem 2.2 (`thm:algorithm_form`, for `θ ∈ (0, π)`)**: There exists `s ≥ 0` for which
Algorithm `A_s` is optimal over all online planar search-and-rescue algorithms. -/
public theorem exists_algAs_isOptimal_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ∃ (s : ℝ) (hs : 0 ≤ s), IsOptimal (algAs s hs θ) := by
  rcases le_total (crAs 0 θ) (crAs (kTheta θ) θ) with h | h
  · refine ⟨0, le_rfl, (isOptimal_iff _).mpr fun B ↦ ?_⟩
    rcases exists_algAs_le_competitiveRatio θ B with ⟨s, hs, hle⟩
    refine le_trans ?_ hle
    rw [competitiveRatio_algAs_eq hθ0 hθπ le_rfl, competitiveRatio_algAs_eq hθ0 hθπ hs]
    apply ENNReal.ofReal_le_ofReal
    have hmin := crAs_ge_min hθ0 hθπ hs
    rwa [min_eq_left h] at hmin
  · refine ⟨kTheta θ, kTheta_nonneg θ, (isOptimal_iff _).mpr fun B ↦ ?_⟩
    rcases exists_algAs_le_competitiveRatio θ B with ⟨s, hs, hle⟩
    refine le_trans ?_ hle
    rw [competitiveRatio_algAs_eq hθ0 hθπ (kTheta_nonneg θ), competitiveRatio_algAs_eq hθ0 hθπ hs]
    apply ENNReal.ofReal_le_ofReal
    have hmin := crAs_ge_min hθ0 hθπ hs
    rwa [min_eq_right h] at hmin

end OptimalS

end Papers.arxiv_2608_12039
