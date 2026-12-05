module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis S. Grebenkov, "Survival in a
   partially reactive wedge", arXiv:2609.02665 (v1), https://arxiv.org/abs/2609.02665. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02665.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Outer Absorbing Mode, Scaling, Matching, and Integer-Ratio Wedge Coefficients

Formalization of Sections 2.1–2.2 and the coefficient recurrence / termination / uniqueness
portion of Section 2.3 in Denis S. Grebenkov, *Survival in a partially reactive wedge*
(`arXiv:2609.02665v1`).

## Main declarations

- `Papers.arxiv_2609_02665.absorbingAmplitude_pos`,
  `Papers.arxiv_2609_02665.absorbingAmplitude_one`,
  `Papers.arxiv_2609_02665.absorbingAmplitude_two`,
  `Papers.arxiv_2609_02665.absorbingOuterAsymptotic_eq_persistenceExponent`,
  `Papers.arxiv_2609_02665.absorbingOuterAsymptotic_upper_boundary`,
  `Papers.arxiv_2609_02665.absorbingOuterAsymptotic_lower_boundary`,
  `Papers.arxiv_2609_02665.absorbingOuterAsymptotic_apex_eq_zero`:
  Outer absorbing-wedge amplitude and asymptotic mode properties.
- `Papers.arxiv_2609_02665.robinBoundaryUpper_diffusion_scale`,
  `Papers.arxiv_2609_02665.robinBoundaryUpper_inner_scale`,
  `Papers.arxiv_2609_02665.robinBoundaryLower_inner_scale`,
  `Papers.arxiv_2609_02665.matchedInnerTimeFactor_matching_eq`,
  `Papers.arxiv_2609_02665.tendsto_overlap_matching_iff`:
  Diffusion-scale and inner-scale Robin boundary transformations and overlap matching uniqueness.
- `Papers.arxiv_2609_02665.wedgeCoeff_zero`,
  `Papers.arxiv_2609_02665.wedgeCoeff_succ_of_lt`,
  `Papers.arxiv_2609_02665.wedgeCoeff_eq_zero_of_gt`,
  `Papers.arxiv_2609_02665.wedgeCoeff_recurrence`,
  `Papers.arxiv_2609_02665.wedgeCoeff_self`,
  `Papers.arxiv_2609_02665.wedgeCoeff_pos_of_le`,
  `Papers.arxiv_2609_02665.hasSum_wedgeCoeff_term`,
  `Papers.arxiv_2609_02665.eq_wedgeCoeff_of_recurrence`:
  Coefficient recurrence, exact cancellation `c_n = 1 / n!`, series termination, positivity,
  infinite-series collapse, and recurrence uniqueness.
-/

public section

namespace Papers.arxiv_2609_02665

open Complex Real Finset Filter Asymptotics
open scoped Topology Papers.arxiv_2609_02665

/-! ### 1. Outer Absorbing Mode, Rescaling Identities, and Overlap Matching (Sections 2.1–2.2) -/

/-- For every `ν > 0`, the outer absorbing-wedge amplitude `A_ν` is strictly positive
(Eq. (5)). -/
theorem absorbingAmplitude_pos {ν : ℝ} (hν : 0 < ν) :
    0 < absorbingAmplitude ν := by
  rw [absorbingAmplitude_def]
  have h1 : 0 < (2 : ℝ) ^ (2 - ν) := Real.rpow_pos_of_pos zero_lt_two _
  have h2 : 0 < Real.Gamma (1 + ν / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.pi := Real.pi_pos
  have h4 : 0 < Real.Gamma (1 + ν) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Half-plane (`ν = 1`, `α = π`) absorbing amplitude `A_1 = 1 / √π`. -/
theorem absorbingAmplitude_one :
    absorbingAmplitude 1 = 1 / Real.sqrt Real.pi := by
  rw [absorbingAmplitude_def]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  have h2 : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by norm_num
  have h3 : (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  rw [h1, h2, h3, Real.rpow_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    Real.Gamma_nat_eq_factorial 1]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_nonneg
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  simp only [Nat.factorial_one, Nat.cast_one, mul_one]
  calc
    2 * (1 / 2 * Real.sqrt Real.pi) / Real.pi
      = Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
          rw [hsq]
          ring
    _ = 1 / Real.sqrt Real.pi := by field_simp

/-- Quadrant (`ν = 2`, `α = π / 2`) absorbing amplitude `A_2 = 1 / (2 π)`. -/
theorem absorbingAmplitude_two :
    absorbingAmplitude 2 = 1 / (2 * Real.pi) := by
  rw [absorbingAmplitude_def]
  have h1 : (2 : ℝ) - 2 = 0 := by norm_num
  have h2 : (1 : ℝ) + 2 / 2 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  have h3 : (1 : ℝ) + 2 = ((2 : ℕ) : ℝ) + 1 := by norm_num
  rw [h1, h2, h3, Real.rpow_zero, Real.Gamma_nat_eq_factorial 1, Real.Gamma_nat_eq_factorial 2]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.zero_add, Nat.mul_one, Nat.cast_one]
  ring

/-- Algebraic persistence power-law factorization of `absorbingOuterAsymptotic` with exponent
`persistenceExponent α = π / (2 α)` (Eqs. (1) and (4)). -/
theorem absorbingOuterAsymptotic_eq_persistenceExponent
    {α D t r φ : ℝ} (hD : 0 < D) (ht : 0 < t) (hr : 0 ≤ r) :
    absorbingOuterAsymptotic α D t r φ =
      (absorbingAmplitude (wedgeExponent α) * r ^ wedgeExponent α *
          D ^ (-persistenceExponent α) * Real.cos (wedgeExponent α * φ)) *
        t ^ (-persistenceExponent α) := by
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
  have hDt_pos : 0 < D * t := mul_pos hD ht
  rw [absorbingOuterAsymptotic_def, Real.div_rpow hr (le_of_lt hs_pos), div_eq_mul_inv,
    ← Real.rpow_neg (le_of_lt hs_pos), Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hDt_pos),
    Real.mul_rpow (le_of_lt hD) (le_of_lt ht), persistenceExponent_eq_half_wedgeExponent]
  have hexp : (1 : ℝ) / 2 * -wedgeExponent α = -(wedgeExponent α / 2) := by ring
  rw [hexp]
  ring

/-- The outer absorbing-wedge mode vanishes on the upper side `φ = α / 2` (Dirichlet condition). -/
theorem absorbingOuterAsymptotic_upper_boundary
    {α : ℝ} (hα : α ≠ 0) (D t r : ℝ) :
    absorbingOuterAsymptotic α D t r (α / 2) = 0 := by
  rw [absorbingOuterAsymptotic_def, wedgeExponent_def]
  have harg : Real.pi / α * (α / 2) = Real.pi / 2 := by field_simp
  rw [harg, Real.cos_pi_div_two, mul_zero]

/-- The outer absorbing-wedge mode vanishes on the lower side `φ = -α / 2` (Dirichlet condition). -/
theorem absorbingOuterAsymptotic_lower_boundary
    {α : ℝ} (hα : α ≠ 0) (D t r : ℝ) :
    absorbingOuterAsymptotic α D t r (-α / 2) = 0 := by
  rw [absorbingOuterAsymptotic_def, wedgeExponent_def]
  have harg : Real.pi / α * (-α / 2) = -(Real.pi / 2) := by field_simp
  rw [harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

/-- For any perfectly absorbing wedge (`α > 0`), a particle started at the apex `r = 0` has
vanishing outer survival probability `S_∞(t | 0) = 0` (Section 3, lines 651–653). -/
theorem absorbingOuterAsymptotic_apex_eq_zero
    {α : ℝ} (hα : 0 < α) (D t φ : ℝ) :
    absorbingOuterAsymptotic α D t 0 φ = 0 := by
  have hν_ne : wedgeExponent α ≠ 0 := ne_of_gt (div_pos Real.pi_pos hα)
  rw [absorbingOuterAsymptotic_def, zero_div, Real.zero_rpow hν_ne, mul_zero, zero_mul]

/-- Diffusion-scale rewriting of the upper Robin boundary condition (Section 2.1, line 199):
for `S(r, φ) = Ŝ(r / s, φ)` at diffusion scale `s = √(D t) > 0`, the dimensional Robin residual
equals `q * ((1 / (q * s)) * ((1 / r̂) ∂_φ Ŝ) + Ŝ)`, so `q √(D t) ≫ 1` suppresses the normal
derivative by `(q √(D t))⁻¹`. -/
theorem robinBoundaryUpper_diffusion_scale
    {S S_hat : ℝ → ℝ → ℝ} {α q s r : ℝ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hS : ∀ r' ψ : ℝ, S r' ψ = S_hat (r' / s) ψ) :
    robinBoundaryUpper S α q r =
      q * ((1 / (q * s)) * ((1 / (r / s)) * deriv (fun ψ ↦ S_hat (r / s) ψ) (α / 2)) +
        S_hat (r / s) (α / 2)) := by
  have hfn : (fun ψ ↦ S r ψ) = fun ψ ↦ S_hat (r / s) ψ := funext (hS r)
  rw [robinBoundaryUpper_def, hfn, hS r (α / 2)]
  by_cases hr : r = 0
  · simp [hr]
  · field_simp

/-- Inner-scale rescaling of the upper Robin boundary condition (`ρ = q r`, Eqs. (6)–(8)):
for `S(r, φ) = K * u(q r, φ)`, `robinBoundaryUpper S α q r = q * K * innerRobinUpper u α (q * r)`.
-/
theorem robinBoundaryUpper_inner_scale
    {u : ℝ → ℝ → ℝ} (α q K r : ℝ) (hq : q ≠ 0) :
    robinBoundaryUpper (fun r' ψ ↦ K * u (q * r') ψ) α q r =
      q * K * innerRobinUpper u α (q * r) := by
  rw [robinBoundaryUpper_def, innerRobinUpper_def, deriv_const_mul_field]
  by_cases hr : r = 0
  · simp [hr, mul_assoc]
  · field_simp

/-- Inner-scale rescaling of the lower Robin boundary condition (`ρ = q r`, Eqs. (6)–(8)):
for `S(r, φ) = K * u(q r, φ)`, `robinBoundaryLower S α q r = q * K * innerRobinLower u α (q * r)`.
-/
theorem robinBoundaryLower_inner_scale
    {u : ℝ → ℝ → ℝ} (α q K r : ℝ) (hq : q ≠ 0) :
    robinBoundaryLower (fun r' ψ ↦ K * u (q * r') ψ) α q r =
      q * K * innerRobinLower u α (q * r) := by
  rw [robinBoundaryLower_def, innerRobinLower_def, deriv_const_mul_field]
  by_cases hr : r = 0
  · simp [hr, mul_assoc]
  · field_simp

/-- Matching relation (Section 2.2, line 243): `K(t) * b_ν * q^ν = A_ν * (D t)^{-ν / 2}`. -/
theorem matchedInnerTimeFactor_matching_eq
    {α b_ν q D t : ℝ} (hb : b_ν ≠ 0) (hq : 0 < q) (hD : 0 < D) (ht : 0 < t) :
    matchedInnerTimeFactor α b_ν q D t * b_ν * q ^ wedgeExponent α =
      absorbingAmplitude (wedgeExponent α) * (D * t) ^ (-persistenceExponent α) := by
  have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
  have hDt_pos : 0 < D * t := mul_pos hD ht
  have hq_pow_ne : q ^ wedgeExponent α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq _)
  rw [matchedInnerTimeFactor_def, Real.mul_rpow (le_of_lt hq) (le_of_lt hs_pos),
    Real.rpow_neg (le_of_lt hq), persistenceExponent_eq_half_wedgeExponent, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (le_of_lt hDt_pos)]
  have hexp : (1 : ℝ) / 2 * -wedgeExponent α = -(wedgeExponent α / 2) := by ring
  rw [hexp]
  field_simp

/-- Substituting `K(t) = matchedInnerTimeFactor α b_ν q D t` into `K(t) u_ν(q r, φ)`
produces `matchedSurvivalAsymptotic` (Eqs. (3), (6), and (10)). -/
theorem matchedInnerTimeFactor_mul_eq_matchedSurvivalAsymptotic
    (α b_ν : ℝ) (u_ν : ℝ → ℝ → ℝ) (q D t r φ : ℝ) :
    matchedInnerTimeFactor α b_ν q D t * u_ν (q * r) φ =
      matchedSurvivalAsymptotic α b_ν u_ν q D t r φ := by
  rw [matchedInnerTimeFactor_def, matchedSurvivalAsymptotic_def, matchedPrefactor_def]
  ring

/-- Overlap matching uniqueness (Section 2.2, lines 233–246): along any intermediate radial scale
`r(t) > 0` with `q * r(t) → ∞` as `t → ∞`, if `u_ν(ρ, φ) / (ρ^ν cos(ν φ)) → b_ν ≠ 0`, then the
inner ansatz `K(t) u_ν(q r(t), φ)` is asymptotic to `absorbingOuterAsymptotic α D t (r t) φ` if
and only if `K(t)` is asymptotic to `matchedInnerTimeFactor α b_ν q D t`. -/
theorem tendsto_overlap_matching_iff
    {α b_ν q D φ : ℝ} {u_ν : ℝ → ℝ → ℝ} {K r : ℝ → ℝ}
    (hα : 0 < α) (hb : b_ν ≠ 0) (hq : 0 < q) (hD : 0 < D)
    (hcos : Real.cos (wedgeExponent α * φ) ≠ 0)
    (hr_pos : ∀ᶠ t in Filter.atTop, 0 < r t)
    (hr_atTop : Filter.Tendsto (fun t ↦ q * r t) Filter.atTop Filter.atTop)
    (hu_far : Filter.Tendsto
      (fun ρ ↦ u_ν ρ φ / (ρ ^ wedgeExponent α * Real.cos (wedgeExponent α * φ)))
      Filter.atTop (nhds b_ν)) :
    Filter.Tendsto
        (fun t ↦ (K t * u_ν (q * r t) φ) / absorbingOuterAsymptotic α D t (r t) φ)
        Filter.atTop (nhds 1) ↔
      Filter.Tendsto
        (fun t ↦ K t / matchedInnerTimeFactor α b_ν q D t)
        Filter.atTop (nhds 1) := by
  have hν_pos : 0 < wedgeExponent α := div_pos Real.pi_pos hα
  have hA_ne : absorbingAmplitude (wedgeExponent α) ≠ 0 :=
    ne_of_gt (absorbingAmplitude_pos hν_pos)
  have hu_ratio :
      Filter.Tendsto
        (fun t ↦
          u_ν (q * r t) φ /
            (b_ν * ((q * r t) ^ wedgeExponent α * Real.cos (wedgeExponent α * φ))))
        Filter.atTop (nhds 1) := by
    have hcomp := (hu_far.comp hr_atTop).div_const b_ν
    rw [div_self hb] at hcomp
    refine hcomp.congr fun t ↦ ?_
    rw [Function.comp_apply, div_div, mul_comm _ b_ν]
  have hident :
      ∀ᶠ t in Filter.atTop,
        (K t * u_ν (q * r t) φ) / absorbingOuterAsymptotic α D t (r t) φ =
          (K t / matchedInnerTimeFactor α b_ν q D t) *
            (u_ν (q * r t) φ /
              (b_ν * ((q * r t) ^ wedgeExponent α * Real.cos (wedgeExponent α * φ)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hr_pos] with t ht hrt
    have hs_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
    have hqr_pow : (q * r t) ^ wedgeExponent α = q ^ wedgeExponent α * (r t) ^ wedgeExponent α :=
      Real.mul_rpow (le_of_lt hq) (le_of_lt hrt)
    have hdiv_pow :
        (r t / Real.sqrt (D * t)) ^ wedgeExponent α =
          (r t) ^ wedgeExponent α / (Real.sqrt (D * t)) ^ wedgeExponent α :=
      Real.div_rpow (le_of_lt hrt) (le_of_lt hs_pos) (wedgeExponent α)
    have hqs_pow :
        (q * Real.sqrt (D * t)) ^ (-wedgeExponent α) =
          (q ^ wedgeExponent α * (Real.sqrt (D * t)) ^ wedgeExponent α)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt (mul_pos hq hs_pos)),
        Real.mul_rpow (le_of_lt hq) (le_of_lt hs_pos)]
    have hq_ne : q ^ wedgeExponent α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq _)
    have hr_ne : (r t) ^ wedgeExponent α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hrt _)
    have hs_ne : (Real.sqrt (D * t)) ^ wedgeExponent α ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hs_pos _)
    rw [absorbingOuterAsymptotic_def, matchedInnerTimeFactor_def, hqr_pow, hdiv_pow, hqs_pow]
    field_simp
  constructor
  · intro hmatch
    have hdiv := hmatch.div hu_ratio one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hident, hu_ratio.eventually_ne one_ne_zero] with t ht hne
    change ((K t * u_ν (q * r t) φ) / absorbingOuterAsymptotic α D t (r t) φ) /
        (u_ν (q * r t) φ /
          (b_ν * ((q * r t) ^ wedgeExponent α * Real.cos (wedgeExponent α * φ)))) =
      K t / matchedInnerTimeFactor α b_ν q D t
    rw [ht, mul_div_cancel_right₀ _ hne]
  · intro hK
    have hmul := hK.mul hu_ratio
    rw [mul_one] at hmul
    exact hmul.congr' (hident.mono fun _ ht ↦ ht.symm)

/-! ### 2. Coefficient Recurrence, Termination, Positivity, and Uniqueness -/

/-- At `m = 0`, the series coefficient satisfies `c_0 = 1` (Eq. (11)). -/
@[simp]
theorem wedgeCoeff_zero (n : ℕ) : wedgeCoeff n 0 = 1 := by
  simp [wedgeCoeff_def]

private theorem wedgeCoeff_succ_eq {n m : ℕ} (hm : m < n) :
    wedgeCoeff n (m + 1) =
      wedgeCoeff n m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) /
        ((m + 1 : ℝ) * Real.sin ((m + 1 : ℝ) * Real.pi / (2 * (n : ℝ)))) := by
  have hm1_le : m + 1 ≤ n := hm
  have hm_le : m ≤ n := le_of_lt hm
  rw [wedgeCoeff_def, wedgeCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm1_le h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hm_le h), Nat.factorial_succ, Finset.prod_range_succ,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Recurrence ratio `c_{m+1} = c_m cos(m π / (2n)) / ((m + 1) sin((m + 1) π / (2n)))`
for `0 ≤ m < n` (Section 2.3, line 285; Eq. (11)). -/
theorem wedgeCoeff_succ_of_lt {n m : ℕ} (hm : m < n) :
    wedgeCoeff n (m + 1) =
      wedgeCoeff n m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) /
        (((m + 1 : ℝ) * Real.sin (((m + 1 : ℝ)) * Real.pi / (2 * (n : ℝ))))) :=
  wedgeCoeff_succ_eq hm

/-- For `m > n`, the series coefficient vanishes (`c_m = 0`, Section 2.3, line 306). -/
theorem wedgeCoeff_eq_zero_of_gt {n m : ℕ} (hm : n < m) :
    wedgeCoeff n m = 0 := by
  rw [wedgeCoeff_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Linear recurrence `-(m + 1) c_{m+1} sin((m + 1) π / (2n)) + c_m cos(m π / (2n)) = 0`
for all `m ≥ 0` when `1 ≤ n` (Section 2.3, line 281). -/
theorem wedgeCoeff_recurrence {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    -(((m + 1 : ℝ)) * wedgeCoeff n (m + 1) *
        Real.sin (((m + 1 : ℝ)) * Real.pi / (2 * (n : ℝ)))) +
      wedgeCoeff n m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) = 0 := by
  rcases lt_trichotomy m n with hm | rfl | hm
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have harg_pos : 0 < (m + 1 : ℝ) * Real.pi / (2 * (n : ℝ)) := by
      positivity
    have harg_lt : (m + 1 : ℝ) * Real.pi / (2 * (n : ℝ)) < Real.pi := by
      have hm1_le : (m + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
      have hhalf : (m + 1 : ℝ) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    have hsin_ne : Real.sin ((m + 1 : ℝ) * Real.pi / (2 * (n : ℝ))) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)
    have hden_ne : (m + 1 : ℝ) * Real.sin ((m + 1 : ℝ) * Real.pi / (2 * (n : ℝ))) ≠ 0 :=
      mul_ne_zero (ne_of_gt hm1_pos) hsin_ne
    rw [wedgeCoeff_succ_of_lt hm]
    field_simp
    ring
  · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (m : ℝ) * Real.pi / (2 * (m : ℝ)) = Real.pi / 2 := by
      field_simp
    rw [wedgeCoeff_eq_zero_of_gt (Nat.lt_succ_self m), harg, Real.cos_pi_div_two]
    ring
  · rw [wedgeCoeff_eq_zero_of_gt (Nat.lt_succ_of_lt hm), wedgeCoeff_eq_zero_of_gt hm]
    ring

/-- At `m = n ≥ 1`, numerator cosine and denominator sine products cancel, yielding
`c_n = 1 / n!` (Section 2.3, line 303). -/
theorem wedgeCoeff_self {n : ℕ} (hn : 1 ≤ n) : wedgeCoeff n n = 1 / (n.factorial : ℝ) := by
  rw [wedgeCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum :
      (∏ j ∈ range n, Real.cos ((j : ℝ) * Real.pi / (2 * (n : ℝ)))) =
        ∏ j ∈ range n, Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))) := by
    rw [← Finset.prod_range_reflect
      (fun j ↦ Real.cos ((j : ℝ) * Real.pi / (2 * (n : ℝ)))) n]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hsub : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - ((j + 1 : ℕ) : ℝ) := by
      have : n - 1 - j + (j + 1) = n := by omega
      have hcast : ((n - 1 - j + (j + 1) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢
      linarith
    have harg :
        ((n - 1 - j : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) =
          Real.pi / 2 - ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) := by
      rw [hsub]
      field_simp
    rw [harg, Real.cos_pi_div_two_sub]
  have hden :
      (∏ j ∈ Icc 1 n, Real.sin ((j : ℝ) * Real.pi / (2 * (n : ℝ)))) =
        ∏ j ∈ range n, Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))) := by
    have himg : Icc 1 n = (range n).image (· + 1) := by
      ext k
      simp only [mem_Icc, mem_image, mem_range]
      constructor
      · rintro ⟨hk1, hkn⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [himg, Finset.prod_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
  have hden_pos :
      0 < ∏ j ∈ range n, Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ))) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have harg_pos : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) := by positivity
    have harg_lt : ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) < Real.pi := by
      have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_lt
      have hhalf : ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  rw [hnum, hden, div_self (ne_of_gt hden_pos), mul_one]

/-- Every nonvanishing coefficient `c_m` (`0 ≤ m ≤ n`) is strictly positive (Eq. (11)). -/
theorem wedgeCoeff_pos_of_le {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) :
    0 < wedgeCoeff n m := by
  rw [wedgeCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : 0 < 1 / (m.factorial : ℝ) := by positivity
  have hnum : 0 < ∏ j ∈ range m, Real.cos ((j : ℝ) * Real.pi / (2 * (n : ℝ))) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have harg_nonneg : 0 ≤ (j : ℝ) * Real.pi / (2 * (n : ℝ)) := by positivity
    have harg_lt : (j : ℝ) * Real.pi / (2 * (n : ℝ)) < Real.pi / 2 := by
      have hj_lt_n : (j : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hj_lt hm
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Real.pi_pos]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
  have hden : 0 < ∏ j ∈ Icc 1 m, Real.sin ((j : ℝ) * Real.pi / (2 * (n : ℝ))) := by
    refine Finset.prod_pos fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg_pos : 0 < (j : ℝ) * Real.pi / (2 * (n : ℝ)) := by positivity
    have harg_lt : (j : ℝ) * Real.pi / (2 * (n : ℝ)) < Real.pi := by
      have hj_le_n : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hjm hm
      have hhalf : (j : ℝ) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  exact mul_pos hfac (div_pos hnum hden)

/-- Because `c_m = 0` for all `m > n`, the infinite harmonic expansion `∑_{m=0}^∞ c_m ρ^m cos(m φ)`
(Section 2.3, line 275) converges and collapses to the degree-`n` polynomial `exactInnerPoly n ρ φ`
(Eq. (12)). -/
theorem hasSum_wedgeCoeff_term (n : ℕ) (ρ φ : ℝ) :
    HasSum (fun m : ℕ ↦ wedgeCoeff n m * ρ ^ m * Real.cos ((m : ℝ) * φ))
      (exactInnerPoly n ρ φ) := by
  rw [exactInnerPoly_def]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  have hgt : n < m := by
    rw [Finset.mem_range] at hm
    omega
  rw [wedgeCoeff_eq_zero_of_gt hgt, zero_mul, zero_mul]

/-- Uniqueness of the coefficient recurrence: any sequence `d : ℕ → ℝ` with `d 0 = 1` satisfying
the boundary recurrence `-(m + 1) d (m + 1) sin((m + 1) π / (2 n)) + d m cos(m π / (2 n)) = 0` for
`0 ≤ m < n` agrees with `wedgeCoeff n m` for all `0 ≤ m ≤ n`. -/
theorem eq_wedgeCoeff_of_recurrence {n : ℕ} (hn : 1 ≤ n) {d : ℕ → ℝ}
    (hd0 : d 0 = 1)
    (hrec : ∀ m < n,
      -((m + 1 : ℝ) * d (m + 1) * Real.sin ((m + 1 : ℝ) * Real.pi / (2 * (n : ℝ)))) +
        d m * Real.cos ((m : ℝ) * Real.pi / (2 * (n : ℝ))) = 0) :
    ∀ m ≤ n, d m = wedgeCoeff n m := by
  intro m hm
  induction m with
  | zero =>
    rw [hd0, wedgeCoeff_zero]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hm
    have hk_eq : d k = wedgeCoeff n k := ih (le_of_lt hk_lt)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have harg_pos : 0 < (k + 1 : ℝ) * Real.pi / (2 * (n : ℝ)) := by positivity
    have harg_lt : (k + 1 : ℝ) * Real.pi / (2 * (n : ℝ)) < Real.pi := by
      have hk1_le : (k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
      have hhalf : (k + 1 : ℝ) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    have hsin_ne : Real.sin ((k + 1 : ℝ) * Real.pi / (2 * (n : ℝ))) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)
    have hden_ne : (k + 1 : ℝ) * Real.sin ((k + 1 : ℝ) * Real.pi / (2 * (n : ℝ))) ≠ 0 :=
      mul_ne_zero (ne_of_gt hk1_pos) hsin_ne
    have hr1 := hrec k hk_lt
    have hr2 := wedgeCoeff_recurrence hn k
    rw [hk_eq] at hr1
    have hdiff :
        ((k + 1 : ℝ) * Real.sin ((k + 1 : ℝ) * Real.pi / (2 * (n : ℝ)))) *
          (d (k + 1) - wedgeCoeff n (k + 1)) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hden_ne)

end Papers.arxiv_2609_02665
