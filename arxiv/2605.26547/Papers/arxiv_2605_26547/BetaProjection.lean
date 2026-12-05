module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Papers.arxiv_2605_26547.Concentration
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Beta Law and Moments of Normalized Gaussian Projections

Exact Beta distribution law and moment estimates for squared normalized isotropic Gaussian
directional projections.

## Main declarations

* `Papers.arxiv_2605_26547.sq_inner_div_norm_sq_ae_eq_one_of_dim_one`,
  `Papers.arxiv_2605_26547.hasLaw_sq_inner_div_norm_sq_betaMeasure`,
  `Papers.arxiv_2605_26547.integral_eq_div_of_hasLaw_betaMeasure`,
  `Papers.arxiv_2605_26547.variance_eq_of_hasLaw_betaMeasure`,
  `Papers.arxiv_2605_26547.integral_pow_eq_prod_of_hasLaw_betaMeasure`,
  `Papers.arxiv_2605_26547.integral_betaProjMeasure_eq`,
  `Papers.arxiv_2605_26547.integral_sub_mean_sq_betaProjMeasure_le`,
  `Papers.arxiv_2605_26547.integral_abs_sub_mean_pow_betaProjMeasure_le`.

## Source correspondence

* `\label{lem:beta_projection}`:
  `Papers.arxiv_2605_26547.sq_inner_div_norm_sq_ae_eq_one_of_dim_one`,
  `Papers.arxiv_2605_26547.hasLaw_sq_inner_div_norm_sq_betaMeasure`.
* `\label{lem:beta}`:
  `Papers.arxiv_2605_26547.integral_eq_div_of_hasLaw_betaMeasure`,
  `Papers.arxiv_2605_26547.variance_eq_of_hasLaw_betaMeasure`,
  `Papers.arxiv_2605_26547.integral_pow_eq_prod_of_hasLaw_betaMeasure`,
  `Papers.arxiv_2605_26547.integral_betaProjMeasure_eq`,
  `Papers.arxiv_2605_26547.integral_sub_mean_sq_betaProjMeasure_le`,
  `Papers.arxiv_2605_26547.integral_abs_sub_mean_pow_betaProjMeasure_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

section BetaProjection

/-- In dimension `d = 1`, for any unit vector `a : EuclideanSpace ℝ (Fin d)` and standard Gaussian
random vector `u`, the squared normalized inner product `⟪u ω, a⟫ ^ 2 / ‖u ω‖ ^ 2` equals `1`
almost surely. -/
theorem sq_inner_div_norm_sq_ae_eq_one_of_dim_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : d = 1) {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1)
    {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ProbabilityTheory.HasLaw u
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, ⟪u ω, a⟫_ℝ ^ 2 / ‖u ω‖ ^ 2 = 1 := by
  subst hd
  have ha_sq : a 0 ^ 2 = 1 := by
    have hnorm := EuclideanSpace.real_norm_sq_eq a
    rw [Fin.sum_univ_one, ha, one_pow] at hnorm
    exact hnorm.symm
  filter_upwards [ae_ne_zero_of_hasLaw_stdGaussian le_rfl hu] with ω hω
  have hnorm_ne : ‖u ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hω)
  have hnum : ⟪u ω, a⟫_ℝ ^ 2 = ‖u ω‖ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    calc (a 0 * u ω 0) ^ 2 = u ω 0 ^ 2 * a 0 ^ 2 := by ring
      _ = u ω 0 ^ 2 := by rw [ha_sq, mul_one]
  rw [hnum, div_self hnorm_ne]

/-- In dimension `d ≥ 2`, for any fixed unit vector `a : EuclideanSpace ℝ (Fin d)` and standard
Gaussian random vector `u`, the squared normalized inner product `⟪u ω, a⟫ ^ 2 / ‖u ω‖ ^ 2` has law
`Beta(1 / 2, (d - 1) / 2)`. -/
theorem hasLaw_sq_inner_div_norm_sq_betaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d) {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1)
    {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ProbabilityTheory.HasLaw u
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ ⟪u ω, a⟫_ℝ ^ 2 / ‖u ω‖ ^ 2)
      (ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) P := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨a, by simp [ha]⟩
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hdir := (hu.sphereDirection_stdGaussian e).sq_inner_uniformSphereMeasure hfin a
  simp only [finrank_euclideanSpace_fin, ha, one_pow, one_mul, Measure.map_id'] at hdir
  refine hdir.congr ?_
  filter_upwards [ae_ne_zero_of_hasLaw_stdGaussian (by omega : 1 ≤ d) hu] with ω hω
  have hsmul := TauCeti.norm_smul_sphereDirection e (u ω)
  have hinner : ⟪u ω, a⟫_ℝ = ‖u ω‖ * ⟪a, (TauCeti.sphereDirection e (u ω) :
      EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    calc ⟪u ω, a⟫_ℝ = ⟪‖u ω‖ • (TauCeti.sphereDirection e (u ω) :
            EuclideanSpace ℝ (Fin d)), a⟫_ℝ := by rw [hsmul]
      _ = ‖u ω‖ * ⟪a, (TauCeti.sphereDirection e (u ω) : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_comm]
  have hnorm_ne : ‖u ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hω)
  rw [hinner, mul_pow, mul_div_cancel_left₀ _ hnorm_ne]

/-- Mean of a random variable `X` with law `betaMeasure α β` (`α > 0`, `β > 0`):
`∫ ω, X ω ∂P = α / (α + β)`. -/
theorem integral_eq_div_of_hasLaw_betaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.betaMeasure α β) P) :
    ∫ ω, X ω ∂P = α / (α + β) := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_betaMeasure hα hβ]

/-- Variance of a random variable `X` with law `betaMeasure α β` (`α > 0`, `β > 0`):
`variance X P = α * β / ((α + β) ^ 2 * (α + β + 1))`. -/
theorem variance_eq_of_hasLaw_betaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.betaMeasure α β) P) :
    ProbabilityTheory.variance X P = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
  rw [← variance_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.variance_id_betaMeasure hα hβ]

/-- Natural raw moments of a random variable `X` with law `betaMeasure α β` (`α > 0`, `β > 0`):
`∫ ω, X ω ^ m ∂P = ∏ k ∈ Finset.range m, (α + k) / (α + β + k)`. -/
theorem integral_pow_eq_prod_of_hasLaw_betaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.betaMeasure α β) P) (m : ℕ) :
    ∫ ω, X ω ^ m ∂P = ∏ k ∈ Finset.range m, (α + (k : ℝ)) / (α + β + (k : ℝ)) := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ m) ∘ X) ω ∂P = _
  rw [hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ m]

/-- First moment of the projection Beta law `betaMeasure (1 / 2) ((d - 1) / 2)` for `d ≥ 2`:
`∫ x, x ∂betaMeasure (1 / 2) ((d - 1) / 2) = 1 / d`. -/
theorem integral_betaProjMeasure_eq {d : ℕ} (hd : 2 ≤ d) :
    ∫ x, x ∂ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) = 1 / (d : ℝ) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have hd' : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    linarith
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  rw [TauCeti.Probability.integral_id_betaMeasure hα hβ]
  field_simp [hd_ne]
  ring

/-- Centered second-moment upper bound `≤ 2 / d ^ 2` for `betaMeasure (1 / 2) ((d - 1) / 2)`
when `d ≥ 2`. -/
theorem integral_sub_mean_sq_betaProjMeasure_le {d : ℕ} (hd : 2 ≤ d) :
    ∫ x, (1 / (d : ℝ) - x) ^ 2
        ∂ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) ≤
      2 / (d : ℝ) ^ 2 := by
  let μ := ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)
  have hd' : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta hα hβ
  have hvar := TauCeti.Probability.variance_id_betaMeasure hα hβ
  rw [variance_eq_integral aemeasurable_id] at hvar
  have hmean : ∫ y, y ∂μ = 1 / (d : ℝ) := integral_betaProjMeasure_eq hd
  have hcongr : (fun x : ℝ ↦ (1 / (d : ℝ) - x) ^ 2) = fun x ↦ (x - ∫ y, y ∂μ) ^ 2 := by
    ext x; rw [hmean]; ring
  change ∫ x, (1 / (d : ℝ) - x) ^ 2 ∂μ ≤ 2 / (d : ℝ) ^ 2
  rw [hcongr]
  change (∫ x, (id x - ∫ y, id y ∂μ) ^ 2 ∂μ) ≤ 2 / (d : ℝ) ^ 2
  rw [hvar]
  have hsimp : (1 / 2 : ℝ) * (((d : ℝ) - 1) / 2) /
      ((1 / 2 + ((d : ℝ) - 1) / 2) ^ 2 * (1 / 2 + ((d : ℝ) - 1) / 2 + 1)) =
      2 * ((d : ℝ) - 1) / ((d : ℝ) ^ 2 * ((d : ℝ) + 2)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Bernstein centered-moment bound for `betaMeasure (1 / 2) ((d - 1) / 2)` (`d ≥ 2`, `m ≥ 2`):
`∫ x, |x - 1 / d| ^ m ∂betaMeasure (1 / 2) ((d - 1) / 2) ≤
  (m! / 2) * (32 / d ^ 2) * (4 / d) ^ (m - 2)`. -/
theorem integral_abs_sub_mean_pow_betaProjMeasure_le {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    ∫ x, |x - 1 / (d : ℝ)| ^ m
        ∂ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) ≤
      (m.factorial : ℝ) / 2 * (32 / (d : ℝ) ^ 2) * (4 / (d : ℝ)) ^ (m - 2) := by
  let μ := ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)
  have hd' : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := by positivity
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  let _ : IsProbabilityMeasure μ := isProbabilityMeasureBeta hα hβ
  have hraw : ∫ x, x ^ m ∂μ ≤ (m.factorial : ℝ) * (2 / (d : ℝ)) ^ m := by
    rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ m]
    have hprod_le : ∏ r ∈ Finset.range m, ((1 / 2 : ℝ) + (r : ℝ)) /
          (1 / 2 + ((d : ℝ) - 1) / 2 + (r : ℝ)) ≤
        ∏ r ∈ Finset.range m, (((r + 1 : ℕ) : ℝ) * (2 / (d : ℝ))) := by
      refine Finset.prod_le_prod₀ (fun r _ ↦ by positivity) fun r _ ↦ ?_
      have _hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hterm : ((1 / 2 : ℝ) + (r : ℝ)) / (1 / 2 + ((d : ℝ) - 1) / 2 + (r : ℝ)) =
          (2 * (r : ℝ) + 1) / ((d : ℝ) + 2 * (r : ℝ)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hterm, show ((r + 1 : ℕ) : ℝ) * (2 / (d : ℝ)) = (2 * (r : ℝ) + 2) / (d : ℝ) by
        push_cast; ring]
      rw [div_le_div_iff₀ (by positivity) hd_pos]
      nlinarith
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    exact_mod_cast Finset.prod_range_add_one_eq_factorial m
  have hint_lhs : Integrable (fun x : ℝ ↦ |x - 1 / (d : ℝ)| ^ m) μ := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)]
      with x hx
    have h1d0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    have h1d1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hd_pos.le
    have habs : |x - 1 / (d : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
    exact pow_le_one₀ (abs_nonneg _) habs
  have hint_rhs : Integrable (fun x : ℝ ↦ x ^ m + (1 / (d : ℝ)) ^ m) μ :=
    (TauCeti.Probability.integrable_pow_betaMeasure hα hβ m).add (integrable_const _)
  have hpt : (fun x : ℝ ↦ |x - 1 / (d : ℝ)| ^ m) ≤ᵐ[μ]
      fun x ↦ x ^ m + (1 / (d : ℝ)) ^ m := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)]
      with x hx
    have h1d0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    have habs : |x - 1 / (d : ℝ)| ≤ max x (1 / (d : ℝ)) :=
      abs_le.mpr ⟨by linarith [hx.1, le_max_right x (1 / (d : ℝ))],
        by linarith [h1d0, le_max_left x (1 / (d : ℝ))]⟩
    calc |x - 1 / (d : ℝ)| ^ m ≤ (max x (1 / (d : ℝ))) ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) habs m
      _ ≤ x ^ m + (1 / (d : ℝ)) ^ m := by
          rcases le_total x (1 / (d : ℝ)) with hle | hge
          · rw [max_eq_right hle]
            exact le_add_of_nonneg_left (pow_nonneg hx.1 m)
          · rw [max_eq_left hge]
            exact le_add_of_nonneg_right (pow_nonneg h1d0 m)
  have hint_le : ∫ x, |x - 1 / (d : ℝ)| ^ m ∂μ ≤
      (∫ x, x ^ m ∂μ) + (1 / (d : ℝ)) ^ m := by
    refine (integral_mono_ae hint_lhs hint_rhs hpt).trans_eq ?_
    rw [integral_add (TauCeti.Probability.integrable_pow_betaMeasure hα hβ m) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have h1d_le : (1 / (d : ℝ)) ^ m ≤ (m.factorial : ℝ) * (2 / (d : ℝ)) ^ m := by
    have hpow : (1 / (d : ℝ)) ^ m ≤ (2 / (d : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) m
    have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    calc (1 / (d : ℝ)) ^ m ≤ 1 * (2 / (d : ℝ)) ^ m := by simpa using hpow
      _ ≤ (m.factorial : ℝ) * (2 / (d : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
  have htwo_le : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by ring
      _ ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (by omega)
  calc ∫ x, |x - 1 / (d : ℝ)| ^ m ∂μ
      ≤ (m.factorial : ℝ) * (2 / (d : ℝ)) ^ m + (m.factorial : ℝ) * (2 / (d : ℝ)) ^ m :=
        hint_le.trans (add_le_add hraw h1d_le)
    _ = 2 * ((m.factorial : ℝ) * (2 / (d : ℝ)) ^ m) := by ring
    _ ≤ 2 ^ m * ((m.factorial : ℝ) * (2 / (d : ℝ)) ^ m) :=
        mul_le_mul_of_nonneg_right htwo_le (by positivity)
    _ = (m.factorial : ℝ) * (4 / (d : ℝ)) ^ m := by
        rw [mul_left_comm, ← mul_pow]
        congr 2; ring
    _ = (m.factorial : ℝ) / 2 * (32 / (d : ℝ) ^ 2) * (4 / (d : ℝ)) ^ (m - 2) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        simp only [Nat.add_sub_cancel, pow_add]
        field_simp [hd_pos.ne']
        ring

end BetaProjection

end Papers.arxiv_2605_26547

end
