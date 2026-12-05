module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01502.Defs
public import Papers.arxiv_2601_01502.MainConvergence
public import Papers.arxiv_2601_01502.MainConvergenceErrata

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample for the Small-Mixing-Constant Regime (`0 < C < μ / 18`, `τ_M < 0`)

This module constructs a concrete, non-degenerate stochastic variational inequality instance on `ℝ`
satisfying all standing assumptions of `arXiv:2601.01502` with strictly positive mixing constants
`CM, CB > 0` in the fast-mixing regime `0 < C < μ / 18` (`τ_M < 0`), certifying the necessity of
the explicit hypothesis `C = 0 ∨ μ ≤ 18 * C` in `Claim 1`, `Proposition 1`, and `Theorem 1`.

## Main declarations

- `erratum_small_mixing_neg_tauM_counterexample`: concrete i.i.d. Rademacher stochastic VI on `ℝ`
  with `CM = (20 / 9) * 2 ^ (-(20 : ℤ)) > 0`, `CB = 1023 / (18 * 2 ^ 20) > 0`, `ρ₁ = ρ₂ = 1 / 2`,
  and `μ = 1` (`C = 2 ^ (-10) / 18 < μ / 18`, `τ_M = -10 < 0`, `Q₀ = 8 * M / 9 > 1`), where at
  epoch `k = 1` with `B = 4` (`T_1 = 2`, `τ_1 = 2`, `α_1 = -5 < -1`), all standing assumptions
  (including `μ ≤ Lbar`, `1 ≤ Q₀`, and `A * Real.log A ≤ B`) hold, yet both the Claim 1
  step-size inequality (`claim:eta`) and the Theorem 1 bound (`eq:main_bound`, with both
  denominators `8 * (α_1 + 1)` and `16 * (α_1 + 1)`) fail.

## Source correspondence

- `\label{assmp:optimal_condition}`,
  `\label{claim:eta}`:
  `erratum_small_mixing_neg_tauM_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped InnerProductSpace MeasureTheory Topology ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2601_01502

section SmallMixingRegimeCounterexample

/-- Concrete i.i.d. Rademacher stochastic variational inequality instance on `ℝ` with strictly
positive mixing parameters `CM, CB > 0` satisfying `0 < C < μ / 18` (`τ_M = -10 < 0`): all
standing VI, noise, boundedness, and mixing assumptions, together with `μ ≤ Lbar`, `1 ≤ Q₀`,
`2 ^ k ≤ B`, `2 ^ k ∣ B`, and `A * Real.log A ≤ B`, hold at `B = 4` and `k = 1` (`T_k = 2`,
`τ_k = 2`, `α_k = -5`), yet `3 * μ / (8 * (α_k + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) < η k` and both
right-hand sides of the finite-time error bound (with deterministic-rate denominator `8 * (α_k + 1)`
and `16 * (α_k + 1)`) are strictly less than `-1 < 0 ≤ E[‖merIterate ... - xStar‖ ^ 2]`. -/
theorem erratum_small_mixing_neg_tauM_counterexample :
    let P := rademacherStreamMeasure
    let ℱ := coordFiltration
    let X : Set ℝ := Set.univ
    let F : ℝ → ℝ := id
    let Ftilde : ℝ → ℝ → ℝ := fun x z ↦ x + z / 6
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    let xStar : ℝ := 0
    let xInit : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
    let L : ℝ := 1
    let L1Tilde : ℝ := 1
    let μ : ℝ := 1
    let σ : ℝ := 1 / 4
    let ζ : ℝ := 0
    let CM : ℝ := (20 / 9 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ))
    let CB : ℝ := (1023 : ℝ) / (18 * (2 : ℝ) ^ 20)
    let ρ1 : ℝ := 1 / 2
    let ρ2 : ℝ := 1 / 2
    let D : ℝ := 1
    let B : ℕ := 4
    let k : ℕ := 1
    let Lbar := combinedLipschitz L L1Tilde
    let C := combinedMixingConst CM CB
    let ρ := max ρ1 ρ2
    let M := detPrefactor C CM μ
    let τM := effectiveMixingTime C μ ρ
    let T_k := epochSteps k
    let τk := replayGap B k
    let αk := alphaParam τM (τk : ℝ)
    let p1 := logExponent μ M D σ ‖F xStar‖ 1
    let pk := logExponent μ M D σ ‖F xStar‖ k
    let A := 32 * p1 * τM * (ζ ^ 2 + 16 * Lbar ^ 2) / (3 * μ ^ 2)
    let η : ℕ → ℝ := fun j ↦
      merStepSize μ ζ Lbar (logExponent μ M D σ ‖F xStar‖ j) (epochSteps j : ℝ)
    IsClosed X ∧ Convex ℝ X ∧ IsVISolution X F xStar ∧
    IsLipschitzOnSet X F L ∧ IsGenStronglyMonotone X F xStar μ ∧ μ ≤ Lbar ∧
    IsStochasticLipschitz1 Ftilde L1Tilde ∧ (∀ n, 1 ≤ n → Measurable[ℱ n] (ξ n)) ∧
    HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ ∧
    0 < CM ∧ HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1 ∧
    0 < CB ∧ HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2 ∧
    HasBoundedDomainAndInit X xStar (xInit k) D ∧
    0 < C ∧ 18 * C < μ ∧ τM < 0 ∧
    1 ≤ μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)) ∧
    A * Real.log A ≤ (B : ℝ) ∧
    1 ≤ k ∧ 2 ^ k ≤ B ∧ 2 ^ k ∣ B ∧
    3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) < η k ∧
    M * (1 + 3 * μ ^ 2 / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
        (D ^ 2 + 1) +
      20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
      (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * (αk + 1) *
        (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) <
      ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) -
        xStar‖ ^ 2 ∂P ∧
    M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
        (D ^ 2 + 1) +
      20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
      (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * (αk + 1) *
        (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) <
      ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) -
        xStar‖ ^ 2 ∂P := by
  intro P ℱ X F Ftilde ξ xStar xInit L L1Tilde μ σ ζ CM CB ρ1 ρ2 D B k
    Lbar C ρ M τM T_k τk αk p1 pk A η
  have hLbar_eq : Lbar = 2 := by simp only [Lbar, combinedLipschitz_def, L, L1Tilde]; norm_num
  have hC_eq : C = (2 : ℝ) ^ (-(10 : ℤ)) / 18 := by
    simp only [C, combinedMixingConst_def, CM, CB]
    norm_num
  have hρ_eq : ρ = 1 / 2 := by dsimp only [ρ]; norm_num [ρ1, ρ2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hτM_eq : τM = -10 := by
    dsimp only [τM]; rw [effectiveMixingTime_def, hC_eq, hρ_eq]
    have h18 : 18 * ((2 : ℝ) ^ (-(10 : ℤ)) / 18) / μ = (2 : ℝ) ^ (-(10 : ℤ)) := by
      simp only [μ, div_one]; ring
    have hinv : 1 / (1 / 2 : ℝ) = 2 := by norm_num
    rw [h18, hinv, ← Real.rpow_intCast (2 : ℝ) (-10), Real.log_rpow (by norm_num)]
    field_simp [hlog2_pos.ne']
    norm_num
  have hTk_eq : T_k = 2 := by dsimp only [T_k]; rw [epochSteps_def]; norm_num [k]
  have hτk_eq : τk = 2 := by dsimp only [τk]; rw [replayGap_def]; norm_num [B, k]
  have hα_eq : αk = -5 := by dsimp only [αk]; rw [alphaParam_def, hτM_eq, hτk_eq]; norm_num
  have hM_gt2 : 2 < M := by
    dsimp only [M]; rw [detPrefactor_def, hC_eq]
    have hC_pos : (0 : ℝ) < (2 : ℝ) ^ (-(10 : ℤ)) / 18 := by positivity
    have hl : 2 + 4 * ((2 : ℝ) ^ (-(10 : ℤ)) / 18) / μ ≤
        max (2 + 4 * ((2 : ℝ) ^ (-(10 : ℤ)) / 18) / μ) (40 * CM / μ) := le_max_left _ _
    simp only [μ, div_one] at hl ⊢
    linarith
  have hM_lt3 : M < 201 / 100 := by
    dsimp only [M]; rw [detPrefactor_def, hC_eq]
    have hpow20 : (2 : ℝ) ^ (-(20 : ℤ)) ≤ 1 := by norm_num
    have hpow10 : (2 : ℝ) ^ (-(10 : ℤ)) ≤ 2 ^ (-10 : ℤ) := le_rfl
    exact max_lt (by simp only [μ]; norm_num) (by simp only [CM, μ]; norm_num)
  have hQ_eq : μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)) =
      8 * M / 9 := by
    simp only [F, xStar, id_eq, norm_zero, μ, D, σ]
    have hmax1 : max (1 : ℝ) (1 ^ 2) = 1 := by norm_num
    rw [hmax1]
    ring
  have hQ_ge1 : 1 ≤ μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)) := by
    rw [hQ_eq]; linarith [hM_gt2]
  have hQ_lt3 : μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)) < 3 := by
    rw [hQ_eq]; linarith [hM_lt3]
  have hp1_ge1 : 1 ≤ p1 := by
    dsimp only [p1]; rw [logExponent_def]
    have hlogTk : 0 < Real.log (2 ^ 1 : ℝ) := Real.log_pos (by norm_num)
    have hlogQ : 0 ≤ Real.log
        (μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2))) :=
      Real.log_nonneg hQ_ge1
    nlinarith [inv_pos.mpr hlogTk]
  have hpk_eq_p1 : pk = p1 := by dsimp only [pk, p1, k]
  have hA_neg : A < 0 := by
    dsimp only [A]; rw [hτM_eq, hLbar_eq]; simp only [ζ, μ]
    have h1 : 0 < 32 * p1 * 10 * (0 ^ 2 + 16 * 2 ^ 2) / (3 * 1 ^ 2) := by positivity
    linarith
  have hA_lt_neg1 : A < -1 := by
    dsimp only [A]; rw [hτM_eq, hLbar_eq]; simp only [ζ, μ]
    linarith [hp1_ge1]
  have hmean_ftilde : ∀ x : ℝ, ∫ z : ℝ, Ftilde x z ∂rademacherLaw = x := by
    intro x
    rw [integral_rademacherLaw (fun z ↦ x + z / 6)]
    simp only [smul_eq_mul]; ring
  have hce_ftilde : ∀ (x : ℝ) (t t' : ℕ), 1 ≤ t → t ≤ t' →
      P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)] =ᵐ[P] fun _ ↦ x := by
    intro x t t' ht htt'
    have hgt : t - 1 < t' := by omega
    have hg : StronglyMeasurable (fun z : ℝ ↦ Ftilde x z) :=
      (continuous_const.add (continuous_id.div_const 6)).stronglyMeasurable
    filter_upwards [condExp_coord_gt_eq_integral hgt hg] with ω hω
    dsimp only [P, ℱ, ξ] at hω ⊢
    rw [hω, hmean_ftilde]
  have hlogTk_pos : 0 < Real.log (T_k : ℝ) := by
    rw [hTk_eq]; exact Real.log_pos (by norm_num)
  have hηk_eq : η k = 3 / 1024 := by
    dsimp only [η]; rw [merStepSize_def, hLbar_eq]
    change min (3 * μ / (16 * (ζ ^ 2 + 16 * 2 ^ 2)))
      (pk * Real.log (T_k : ℝ) / (μ * (T_k : ℝ))) = 3 / 1024
    rw [hTk_eq]
    simp only [μ, ζ, Nat.cast_ofNat]
    have hleft : 3 * (1 : ℝ) / (16 * (0 ^ 2 + 16 * 2 ^ 2)) = 3 / 1024 := by norm_num
    rw [hleft, min_eq_left_iff]
    have hpk1 : 1 ≤ pk := hpk_eq_p1 ▸ hp1_ge1
    have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    calc (3 / 1024 : ℝ) ≤ 1 * (69 / 100) / (1 * 2) := by norm_num
      _ ≤ pk * Real.log 2 / (1 * 2) := by gcongr
  have hhint_nn : 0 ≤ ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω)
      k (T_k + 1) - xStar‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hcm_term_ub : 20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) ≤
      1 / 10 := by
    rw [hτM_eq, hτk_eq, hα_eq, hρ_eq]
    simp only [CM, μ, Nat.cast_ofNat]
    have hrpow : (1 / 2 : ℝ) ^ ((-10 : ℝ) + 2 - 1) = (2 : ℝ) ^ 9 := by
      have harg : (-10 : ℝ) + 2 - 1 = (-9 : ℤ) := by norm_num
      rw [harg, Real.rpow_intCast]
      norm_num
    have hpow20 : (2 : ℝ) ^ (-(20 : ℤ)) * (2 : ℝ) ^ 9 = (2 : ℝ) ^ (-(11 : ℤ)) := by norm_num
    rw [hrpow]
    have hbr : (1 : ℝ) + 3 / (128 * (-5 + 1)) = 509 / 512 := by norm_num
    rw [hbr, div_one, mul_assoc ((20 / 9 : ℝ)) _ _, hpow20]
    norm_num
  have hdet8_ub : M * (1 + 3 * μ ^ 2 / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
      (D ^ 2 + 1) ≤ 9 / 2 := by
    rw [hα_eq, hLbar_eq, hTk_eq]
    simp only [μ, ζ, D, Nat.cast_ofNat]
    have hbase : (1 + 3 * (1 : ℝ) ^ 2 / (8 * (-5 + 1) * (0 ^ 2 + 16 * 2 ^ 2))) =
        2045 / 2048 := by norm_num
    rw [hbase]
    have hrpow : (2045 / 2048 : ℝ) ^ (-(2 : ℝ)) = (2048 / 2045 : ℝ) ^ 2 := by
      rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [hrpow]
    have hsq : (2048 / 2045 : ℝ) ^ 2 ≤ 11 / 10 := by norm_num
    nlinarith [hM_gt2, hM_lt3]
  have hdet16_ub :
      M * (1 + 3 * μ ^ 2 / (16 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
        (D ^ 2 + 1) ≤ 9 / 2 := by
    rw [hα_eq, hLbar_eq, hTk_eq]
    simp only [μ, ζ, D, Nat.cast_ofNat]
    have hbase : (1 + 3 * (1 : ℝ) ^ 2 / (16 * (-5 + 1) * (0 ^ 2 + 16 * 2 ^ 2))) =
        4093 / 4096 := by norm_num
    rw [hbase]
    have hrpow : (4093 / 4096 : ℝ) ^ (-(2 : ℝ)) = (4096 / 4093 : ℝ) ^ 2 := by
      rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [hrpow]
    have hsq : (4096 / 4093 : ℝ) ^ 2 ≤ 11 / 10 := by norm_num
    nlinarith [hM_gt2, hM_lt3]
  have hstoch_ub :
      (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * (αk + 1) *
        (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) < -6 := by
    rw [hα_eq, hTk_eq, hτk_eq, hρ_eq]
    simp only [F, xStar, id_eq, norm_zero, μ, σ, CM, Nat.cast_ofNat]
    have hpk_log_lb : 1 < pk * Real.log 2 := by
      have hlogQ_pos : 0 < Real.log (8 * M / 9) := Real.log_pos (by linarith [hM_gt2])
      have heq : pk * Real.log 2 = Real.log 2 + Real.log (8 * M / 9) := by
        dsimp only [pk]; rw [logExponent_def, hQ_eq, show k = 1 by rfl, pow_one]
        field_simp [hlog2_pos.ne']
      have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hlogQ_gt : (1 / 2 : ℝ) < Real.log (8 * M / 9) := by
        have hQM : (16 / 9 : ℝ) < 8 * M / 9 := by linarith [hM_gt2]
        have he1 : Real.exp (1 / 2 : ℝ) < 16 / 9 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have he1' : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        rw [← Real.log_exp (1 / 2 : ℝ)]
        exact Real.log_lt_log (Real.exp_pos _) (he1.trans hQM)
      linarith
    have hnoise_lb : (3 / 8 : ℝ) ≤
        6 * (1 / 4 : ℝ) ^ 2 + 25 * ((20 / 9 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ))) ^ 2 *
          (1 / 2 : ℝ) ^ (2 * (2 - 1)) + 4 * (0 : ℝ) ^ 2 := by
      have hnn : 0 ≤ 25 * ((20 / 9 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ))) ^ 2 *
          (1 / 2 : ℝ) ^ (2 * (2 - 1)) := by positivity
      linarith
    have hfirst_lb : (9 / 2 : ℝ) < 3 * (2 + pk * Real.log 2) / (1 ^ 2 * 2) := by linarith
    have hprod_lb : (27 / 16 : ℝ) <
        (3 * (2 + pk * Real.log 2) / (1 ^ 2 * 2)) *
          (6 * (1 / 4 : ℝ) ^ 2 + 25 * ((20 / 9 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ))) ^ 2 *
            (1 / 2 : ℝ) ^ (2 * (2 - 1)) + 4 * (0 : ℝ) ^ 2) := by
      nlinarith
    have hmul_eq : (3 * (2 + pk * Real.log 2) / (1 ^ 2 * 2)) * (-5 + 1) *
        (6 * (1 / 4 : ℝ) ^ 2 + 25 * ((20 / 9 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ))) ^ 2 *
          (1 / 2 : ℝ) ^ (2 * (2 - 1)) + 4 * (0 : ℝ) ^ 2) =
        -4 * ((3 * (2 + pk * Real.log 2) / (1 ^ 2 * 2)) *
          (6 * (1 / 4 : ℝ) ^ 2 + 25 * ((20 / 9 : ℝ) * (2 : ℝ) ^ (-(20 : ℤ))) ^ 2 *
            (1 / 2 : ℝ) ^ (2 * (2 - 1)) + 4 * (0 : ℝ) ^ 2)) := by ring
    rw [hmul_eq]
    linarith
  refine ⟨isClosed_univ, convex_univ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num [CM], ?_,
    by norm_num [CB], ?_, ?_, by rw [hC_eq]; positivity, by rw [hC_eq]; norm_num [μ],
    by rw [hτM_eq]; norm_num, hQ_ge1, ?_, by norm_num [k], by norm_num [B, k], by norm_num [B, k],
    ?_, ?_, ?_⟩
  · exact ⟨Set.mem_univ _, fun y _ ↦ by simp [F, xStar]⟩
  · intro x _ y _; simp [F, L]
  · intro x _; simp [F, xStar, μ, sq]
  · rw [hLbar_eq]; norm_num [μ]
  · intro x₁ x₂ z; simp [Ftilde, L1Tilde]
  · intro n hn
    dsimp only [ℱ, ξ]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact coord_adapted m
  · intro x _ t t' ht htt'
    have hgt : t - 1 < t' := by omega
    have hce1 := hce_ftilde x t t' ht htt'
    have hsq_eq : (fun ω' : ℕ → ℝ ↦
        ‖Ftilde x (ξ t' ω') - (P[fun ω'' ↦ Ftilde x (ξ t' ω'') | ℱ (t - 1)]) ω'‖ ^ 2) =ᵐ[P]
        fun ω' ↦ (ω' t' / 6) ^ 2 := by
      filter_upwards [hce1] with ω' hω'
      rw [hω']
      simp only [Ftilde, ξ, Real.norm_eq_abs, sq_abs]
      ring
    have hce2 := condExp_congr_ae (μ := P) (m := ℱ (t - 1)) hsq_eq
    have hg_sq : StronglyMeasurable (fun z : ℝ ↦ (z / 6) ^ 2) :=
      ((continuous_id.div_const 6).pow 2).stronglyMeasurable
    have hce3 := condExp_coord_gt_eq_integral hgt hg_sq
    filter_upwards [hce2, hce3] with ω h2 h3
    dsimp only [P, ℱ] at h2 h3 ⊢
    rw [h2, h3, integral_rademacherLaw (fun z : ℝ ↦ (z / 6) ^ 2)]
    norm_num [σ, ζ]
  · intro t t' ht htt'
    filter_upwards [hce_ftilde xStar t t' ht htt'] with ω hω
    rw [hω]
    simp only [F, id_eq, sub_self, norm_zero]
    positivity
  · intro x _ y _ t t' ht htt'
    filter_upwards [hce_ftilde x t t' ht htt', hce_ftilde y t t' ht htt'] with ω hx hy
    rw [hx, hy]
    simp only [F, id_eq, sub_self, zero_sub, neg_add_cancel, norm_zero]
    positivity
  · refine ⟨Set.mem_univ _, by norm_num [xStar, D], fun _ ↦ Set.mem_univ _,
      fun _ ↦ by norm_num [xInit, D]⟩
  · have hpos_abs : 1 < |A| := by rw [abs_of_neg hA_neg]; linarith
    have hlog_eq : Real.log A = Real.log |A| := (Real.log_abs A).symm
    have hlog_pos : 0 < Real.log A := by rw [hlog_eq]; exact Real.log_pos hpos_abs
    have hprod_neg : A * Real.log A < 0 := mul_neg_of_neg_of_pos hA_neg hlog_pos
    exact hprod_neg.le.trans (by norm_num [B])
  · rw [hηk_eq, hα_eq, hLbar_eq]
    norm_num [μ, ζ]
  · linarith
  · linarith

end SmallMixingRegimeCounterexample

end Papers.arxiv_2601_01502
