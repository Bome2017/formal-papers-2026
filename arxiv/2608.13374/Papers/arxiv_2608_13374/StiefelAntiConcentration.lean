module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2608_13374.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Small-Ball Anti-Concentration for Random Orthogonal Prefix Projections

This module establishes the analytic and probabilistic core of the Stiefel small-ball
anti-concentration inequality:

1. **Gamma ratio upper bound**: for `1 ≤ k < d`, integrating the digamma bound `ψ(u) ≤ log u`
   yields `Γ(d / 2) ≤ (d / 2) ^ (k / 2) * Γ((d - k) / 2)`.
2. **Beta small-ball tail bound**: with the explicit universal constant
   `stiefelAntiConcConst = 2 * exp (1 / 2)`, combining the Gamma ratio bound and the continuous
   Stirling lower bound gives
   `betaMeasure (k / 2) ((d - k) / 2) (Iic ((k / d) * t ^ 2)) ≤ (stiefelAntiConcConst * t) ^ k`
   (and the corresponding strict open-ray bound on `Iio`) for every `0 < t`.
3. **Uniform sphere coordinate-block law and anti-concentration**: for `1 ≤ k < d`, pushing
   `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))` forward along the sum of
   the first `k` squared coordinates produces `betaMeasure (k / 2) ((d - k) / 2)`, giving the
   small-ball bound on the unit sphere.
4. **Orthogonal orbit law and general-vector anti-concentration**:
   unimodularity of the compact group `O(d)` gives right-invariance of
   `TauCeti.orthogonalGroupMeasure d`; transitive right action on `S^{d-1}` identifies the orbit law
   of any unit vector `v ∈ ℝ^d` under `orthogonalGroupProbMeasure d` with
   `uniformSphereMeasure`; and homogeneity yields the prefix Euclidean-norm anti-concentration
   bounds for all `v ∈ ℝ^d` (strict `<`) and all `v ≠ 0` (non-strict `≤`), together with the row
   inner-product identity for matrix-vector multiplication.

## Main declarations

* `gamma_div_gamma_le_rpow`: Gamma ratio inequality
  `Γ(d / 2) ≤ (d / 2) ^ (k / 2) * Γ((d - k) / 2)` for `1 ≤ k < d`.
* `stiefelAntiConcConst`, `stiefelAntiConcConst_def`,
  `stiefelAntiConcConst_pos`: explicit universal constant `2 * exp (1 / 2) > 0`.
* `betaMeasure_Iic_le_antiConc`,
  `betaMeasure_Iio_le_antiConc`: closed- and open-tail small-ball bounds for
  `ProbabilityTheory.betaMeasure ((k : ℝ) / 2) (((d - k : ℕ) : ℝ) / 2)`.
* `map_prefix_sum_sq_uniformSphereMeasure`,
  `uniformSphereMeasure_prefix_sum_sq_le_antiConc`,
  `uniformSphereMeasure_prefix_sum_sq_lt_antiConc`: Beta law and small-ball bounds
  for the first `k` squared coordinates on `S^{d-1}`.
* `instIsMulRightInvariantOrthogonalGroupMeasure`,
  `map_unitVec_orthogonalGroupProbMeasure`: right-invariance of
  `TauCeti.orthogonalGroupMeasure d` on `O(d)` and orbit pushforward of
  `orthogonalGroupProbMeasure d` at any unit vector `v` to `uniformSphereMeasure`.
* `mulVec_ofLp_eq_inner_row`, `inner_row_eq_mulVec_ofLp`,
  `norm_toLp_inner_row_eq_sqrt_sum_mulVec_sq`: matrix-vector coordinates as
  Euclidean inner products with matrix rows.
* `orthogonalGroup_prefix_norm_lt_le`,
  `orthogonalGroup_prefix_norm_le_le`: small-ball anti-concentration on `O(d)` for
  all `v ∈ ℝ^d` (`<`) and all `v ≠ 0` (`≤`).

## Source correspondence (`arXiv:2608.13374v1`)

* `main_ams.tex`, `\label{lem: anti conc}` (lines 633–685):
  * Gamma ratio step (`lines 676–677`): `gamma_div_gamma_le_rpow`.
  * Beta small-ball bound (`lines 671–680`): `stiefelAntiConcConst`,
    `betaMeasure_Iic_le_antiConc`, `betaMeasure_Iio_le_antiConc`.
  * Sphere block-projection law (`line 670`):
    `map_prefix_sum_sq_uniformSphereMeasure`,
    `uniformSphereMeasure_prefix_sum_sq_le_antiConc`,
    `uniformSphereMeasure_prefix_sum_sq_lt_antiConc`.
  * Rotational reduction and Stiefel/orthogonal anti-concentration (`lines 633–638, 669–681`):
    `map_unitVec_orthogonalGroupProbMeasure`,
    `mulVec_ofLp_eq_inner_row`,
    `orthogonalGroup_prefix_norm_lt_le`,
    `orthogonalGroup_prefix_norm_le_le`.

-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2608_13374

/-! ### 1. Gamma Ratio Bound -/

private lemma ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := by
  intro m
  have hm := Nat.cast_nonneg (α := ℝ) m
  linarith

/-- For integers `1 ≤ k < d`, Euler's Gamma function satisfies
`Γ(d / 2) ≤ (d / 2) ^ (k / 2) * Γ((d - k) / 2)`. -/
theorem gamma_div_gamma_le_rpow {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) :
    Real.Gamma ((d : ℝ) / 2) ≤
      ((d : ℝ) / 2) ^ ((k : ℝ) / 2) * Real.Gamma (((d - k : ℕ) : ℝ) / 2) := by
  set a : ℝ := ((d - k : ℕ) : ℝ) / 2
  set b : ℝ := (d : ℝ) / 2
  have hsub_pos : 0 < d - k := Nat.sub_pos_of_lt hkd
  have ha_pos : 0 < a := by
    have : (0 : ℝ) < (d - k : ℕ) := Nat.cast_pos.mpr hsub_pos
    positivity
  have hba_eq : b - a = (k : ℝ) / 2 := by
    simp only [a, b, Nat.cast_sub hkd.le]
    ring
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hab : a < b := by linarith
  have hb_pos : 0 < b := ha_pos.trans hab
  have hderiv : ∀ x ∈ Icc a b, HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma x) x :=
    fun x hx ↦ Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos (ha_pos.trans_le hx.1))
  have hcont : ContinuousOn (Real.log ∘ Real.Gamma) (Icc a b) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (Real.log ∘ Real.Gamma) (Ioo a b) :=
    fun x hx ↦ (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (Real.log ∘ Real.Gamma) hab hcont hdiff
  have hc_pos : 0 < c := ha_pos.trans hc.1
  have hc_digamma : deriv (Real.log ∘ Real.Gamma) c = Real.digamma c :=
    (Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos hc_pos)).deriv
  have hslope_le :
      (Real.log (Real.Gamma b) - Real.log (Real.Gamma a)) / (b - a) ≤ Real.log b := by
    simp only [Function.comp_apply] at hc_eq
    rw [← hc_eq, hc_digamma]
    exact (Real.digamma_le_log_le hc_pos).1.trans (Real.log_le_log hc_pos hc.2.le)
  have hlog_sub :
      Real.log (Real.Gamma b) - Real.log (Real.Gamma a) ≤ Real.log b * ((k : ℝ) / 2) := by
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hmul := (div_le_iff₀ hba_pos).mp hslope_le
    rwa [hba_eq] at hmul
  have hlog_le :
      Real.log (Real.Gamma b) ≤ Real.log b * ((k : ℝ) / 2) + Real.log (Real.Gamma a) := by
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (Real.Gamma_pos_of_pos hb_pos), Real.exp_add,
    ← Real.rpow_def_of_pos hb_pos, Real.exp_log (Real.Gamma_pos_of_pos ha_pos)] at hexp

/-! ### 2. Beta Small-Ball Tail Bound -/

/-- Explicit universal constant `2 * exp (1 / 2)` in the Stiefel and Beta small-ball
anti-concentration inequalities. -/
noncomputable def stiefelAntiConcConst : ℝ := 2 * Real.exp (1 / 2)

/-- Definitional equation for `stiefelAntiConcConst`. -/
theorem stiefelAntiConcConst_def : stiefelAntiConcConst = 2 * Real.exp (1 / 2) := (rfl)

/-- `stiefelAntiConcConst` is strictly positive. -/
theorem stiefelAntiConcConst_pos : 0 < stiefelAntiConcConst := by
  rw [stiefelAntiConcConst_def]
  positivity

private lemma two_lt_stiefelAntiConcConst : 2 < stiefelAntiConcConst := by
  have hexp : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  rw [stiefelAntiConcConst_def]
  linarith

private lemma one_sub_rpow_le_two {u β : ℝ} (hu_pos : 0 < u) (hu_lt : u < 1 / 4)
    (hβ : 1 / 2 ≤ β) : (1 - u) ^ (β - 1) ≤ 2 := by
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_le : 1 - u ≤ 1 := by linarith
  have hquarter : (1 / 4 : ℝ) ≤ 1 - u := by linarith
  have h1 : (1 - u) ^ (β - 1) ≤ (1 - u) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge h1u_pos h1u_le (by linarith)
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - u) := by
    have hsq : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    exact Real.sqrt_le_sqrt hquarter
  have h2 : (1 - u) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    rw [Real.rpow_neg h1u_pos.le, ← Real.sqrt_eq_rpow]
    calc (Real.sqrt (1 - u))⁻¹
        ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt
      _ = 2 := by norm_num
  exact h1.trans h2

private lemma betaMeasure_Iic_le_of_lt_quarter {α β η : ℝ} (hα : 0 < α) (hβ_half : 1 / 2 ≤ β)
    (hη_pos : 0 < η) (hη_lt : η < 1 / 4) :
    betaMeasure α β (Iic η) ≤ ENNReal.ofReal (2 / beta α β * (η ^ α / α)) := by
  have hβ : 0 < β := by linarith
  have hb_pos : 0 < beta α β := beta_pos hα hβ
  rw [betaMeasure, withDensity_apply _ measurableSet_Iic, ← Iic_union_Ioc_eq_Iic hη_pos.le,
    lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
    setLIntegral_eq_zero measurableSet_Iic (fun x hx ↦ betaPDF_eq_zero_of_nonpos hx), zero_add,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hmono : ∫⁻ x in Ioo 0 η, betaPDF α β x ≤
      ∫⁻ x in Ioo 0 η, ENNReal.ofReal ((2 / beta α β) * x ^ (α - 1)) := by
    refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
    rw [betaPDF_of_pos_lt_one hx.1 (by linarith [hx.2])]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_nonneg : 0 ≤ (1 / beta α β) * x ^ (α - 1) :=
      mul_nonneg (one_div_nonneg.mpr hb_pos.le) (Real.rpow_nonneg hx.1.le _)
    have hsub := one_sub_rpow_le_two hx.1 (hx.2.trans hη_lt) hβ_half
    calc (1 / beta α β) * x ^ (α - 1) * (1 - x) ^ (β - 1)
        ≤ (1 / beta α β) * x ^ (α - 1) * 2 := mul_le_mul_of_nonneg_left hsub hpow_nonneg
      _ = (2 / beta α β) * x ^ (α - 1) := by ring
  refine hmono.trans ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (α - 1)) volume 0 η :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint : IntegrableOn (fun x : ℝ ↦ (2 / beta α β) * x ^ (α - 1)) (Ioc 0 η) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hη_pos.le).mp (hint_rpow.const_mul _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 η)] fun x : ℝ ↦ (2 / beta α β) * x ^ (α - 1) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    exact mul_nonneg (div_nonneg zero_le_two hb_pos.le) (Real.rpow_nonneg hx.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hη_pos.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma beta_small_ball_algebraic_bound {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) {t : ℝ}
    (ht : 0 < t) :
    2 / beta ((k : ℝ) / 2) (((d - k : ℕ) : ℝ) / 2) *
        ((((k : ℝ) / d * t ^ 2) ^ ((k : ℝ) / 2)) / ((k : ℝ) / 2)) ≤
      (stiefelAntiConcConst * t) ^ k := by
  set α : ℝ := (k : ℝ) / 2
  set β : ℝ := ((d - k : ℕ) : ℝ) / 2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := by positivity
  have hα_half : (1 / 2 : ℝ) ≤ α := by
    simp only [α]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hβ_pos : 0 < β := by
    have : (0 : ℝ) < (d - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkd)
    positivity
  have hsum : α + β = (d : ℝ) / 2 := by
    simp only [α, β, Nat.cast_sub hkd.le]
    ring
  have hinv_beta : 1 / beta α β ≤ ((d : ℝ) / 2) ^ α / Real.Gamma α := by
    rw [beta, hsum, one_div, inv_div]
    have hgam := gamma_div_gamma_le_rpow hk hkd
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα_pos
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ_pos
    rw [div_le_div_iff₀ (mul_pos hGα hGβ) hGα]
    calc Real.Gamma ((d : ℝ) / 2) * Real.Gamma α
        ≤ (((d : ℝ) / 2) ^ α * Real.Gamma β) * Real.Gamma α :=
          mul_le_mul_of_nonneg_right hgam hGα.le
      _ = ((d : ℝ) / 2) ^ α * (Real.Gamma α * Real.Gamma β) := by ring
  have hprod_eta : ((d : ℝ) / 2) ^ α * ((k : ℝ) / d * t ^ 2) ^ α = α ^ α * t ^ k := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hmul : (d : ℝ) / 2 * ((k : ℝ) / d * t ^ 2) = α * t ^ 2 := by
      simp only [α]
      field_simp [hd_pos.ne']
    rw [hmul, Real.mul_rpow hα_pos.le (sq_nonneg t)]
    congr 1
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    push_cast
    rw [show (2 : ℝ) * α = (k : ℝ) by simp [α]; ring, Real.rpow_natCast]
  have hstirling := Real.sqrt_two_pi_mul_rpow_le_Gamma hα_pos
  have hst_pos : 0 < Real.sqrt (2 * Real.pi) * α ^ (α - 1 / 2) * Real.exp (-α) := by positivity
  have hratio_stirling : α ^ α / Real.Gamma α ≤
      Real.sqrt α / Real.sqrt (2 * Real.pi) * Real.exp α := by
    have h1 : α ^ α / Real.Gamma α ≤
        α ^ α / (Real.sqrt (2 * Real.pi) * α ^ (α - 1 / 2) * Real.exp (-α)) :=
      div_le_div_of_nonneg_left (by positivity) hst_pos hstirling
    refine h1.trans (le_of_eq ?_)
    have hsplit : α ^ α = Real.sqrt α * α ^ (α - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα_pos]
      congr 1
      ring
    have ha_ne : α ^ (α - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp_ne : Real.exp α ≠ 0 := (Real.exp_pos α).ne'
    rw [hsplit, Real.exp_neg]
    field_simp [ha_ne, hpi_ne, hexp_ne]
  have hcoeff_le_two : (2 / α) * (Real.sqrt α / Real.sqrt (2 * Real.pi)) ≤ 2 := by
    have hsqrt_prod : 1 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt α := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
        _ = Real.sqrt (2 * Real.pi * (1 / 2)) := by congr 1; ring
        _ = Real.sqrt (2 * Real.pi) * Real.sqrt (1 / 2) := Real.sqrt_mul (by positivity) _
        _ ≤ Real.sqrt (2 * Real.pi) * Real.sqrt α :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hα_half) (Real.sqrt_nonneg _)
    have hden_pos : 0 < α * Real.sqrt (2 * Real.pi) := by positivity
    rw [div_mul_div_comm, div_le_iff₀ hden_pos]
    have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
    calc 2 * Real.sqrt α
        = 2 * (1 * Real.sqrt α) := by ring
      _ ≤ 2 * ((Real.sqrt (2 * Real.pi) * Real.sqrt α) * Real.sqrt α) := by gcongr
      _ = 2 * (α * Real.sqrt (2 * Real.pi)) := by
        rw [mul_assoc (Real.sqrt (2 * Real.pi)), hsqα]
        ring
  have h2_le_pow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hexp_pow : Real.exp α = Real.exp (1 / 2) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [α]
    ring
  calc 2 / beta α β * ((((k : ℝ) / d * t ^ 2) ^ α) / α)
      = 2 * (1 / beta α β) * ((((k : ℝ) / d * t ^ 2) ^ α) / α) := by ring
    _ ≤ 2 * (((d : ℝ) / 2) ^ α / Real.Gamma α) * ((((k : ℝ) / d * t ^ 2) ^ α) / α) := by gcongr
    _ = (2 / α) * ((((d : ℝ) / 2) ^ α * ((k : ℝ) / d * t ^ 2) ^ α) / Real.Gamma α) := by ring
    _ = (2 / α) * (α ^ α / Real.Gamma α) * t ^ k := by rw [hprod_eta]; ring
    _ ≤ (2 / α) * (Real.sqrt α / Real.sqrt (2 * Real.pi) * Real.exp α) * t ^ k := by gcongr
    _ = ((2 / α) * (Real.sqrt α / Real.sqrt (2 * Real.pi))) * Real.exp α * t ^ k := by ring
    _ ≤ (2 : ℝ) ^ k * Real.exp α * t ^ k := by
      have := hcoeff_le_two.trans h2_le_pow
      gcongr
    _ = (stiefelAntiConcConst * t) ^ k := by
      rw [hexp_pow, stiefelAntiConcConst_def, mul_pow, mul_pow]

/-- Closed-ray small-ball tail bound for `Beta(k / 2, (d - k) / 2)`: for `1 ≤ k < d` and `0 < t`,
`betaMeasure (k / 2) ((d - k) / 2) (Iic ((k / d) * t ^ 2)) ≤ ENNReal.ofReal ((C₀ * t) ^ k)`. -/
theorem betaMeasure_Iic_le_antiConc {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) {t : ℝ} (ht : 0 < t) :
    betaMeasure ((k : ℝ) / 2) (((d - k : ℕ) : ℝ) / 2) (Iic ((k : ℝ) / d * t ^ 2)) ≤
      ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k) := by
  set α : ℝ := (k : ℝ) / 2
  set β : ℝ := ((d - k : ℕ) : ℝ) / 2
  have hα : 0 < α := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hβ_half : 1 / 2 ≤ β := by
    simp only [β]
    have : (1 : ℝ) ≤ ((d - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkd
    linarith
  have hβ : 0 < β := by linarith
  rcases le_or_gt (1 / 2 : ℝ) t with ht_half | ht_half
  · have hprob : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
    have h1 : (1 : ℝ) ≤ stiefelAntiConcConst * t := by
      nlinarith [two_lt_stiefelAntiConcConst]
    have hpow : (1 : ℝ) ≤ (stiefelAntiConcConst * t) ^ k := one_le_pow₀ h1
    calc betaMeasure α β (Iic ((k : ℝ) / d * t ^ 2))
        ≤ betaMeasure α β univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k) := ENNReal.ofReal_le_ofReal hpow
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hkd_lt : (k : ℝ) / d < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hkd)
    have hη_pos : 0 < (k : ℝ) / d * t ^ 2 := by positivity
    have ht2_lt : t ^ 2 < 1 / 4 := by nlinarith
    have hη_lt : (k : ℝ) / d * t ^ 2 < 1 / 4 := by nlinarith [div_pos hk_pos hd_pos]
    exact (betaMeasure_Iic_le_of_lt_quarter hα hβ_half hη_pos hη_lt).trans
      (ENNReal.ofReal_le_ofReal (beta_small_ball_algebraic_bound hk hkd ht))

/-- Open-ray small-ball tail bound for `Beta(k / 2, (d - k) / 2)`: for `1 ≤ k < d` and `0 < t`,
`betaMeasure (k / 2) ((d - k) / 2) (Iio ((k / d) * t ^ 2)) ≤ ENNReal.ofReal ((C₀ * t) ^ k)`. -/
theorem betaMeasure_Iio_le_antiConc {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) {t : ℝ} (ht : 0 < t) :
    betaMeasure ((k : ℝ) / 2) (((d - k : ℕ) : ℝ) / 2) (Iio ((k : ℝ) / d * t ^ 2)) ≤
      ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k) :=
  (measure_mono Iio_subset_Iic_self).trans (betaMeasure_Iic_le_antiConc hk hkd ht)

/-! ### 3. Uniform Sphere Coordinate-Block Projection Law and Anti-Concentration -/

private lemma measurable_prefix_sum_sq {d k : ℕ} (hkd : k ≤ d) :
    Measurable fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∑ i : Fin k, (θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) ^ 2 := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hcoord : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd⟩ :=
    (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val
  exact (hcoord.pow 2).measurable

/-- For `1 ≤ k < d`, the sum of the first `k` squared coordinates of a uniform random vector on the
unit sphere in `EuclideanSpace ℝ (Fin d)` has distribution `Beta(k / 2, (d - k) / 2)`. -/
theorem map_prefix_sum_sq_uniformSphereMeasure {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun θ ↦ ∑ i : Fin k, (θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2) =
      betaMeasure ((k : ℝ) / 2) (((d - k : ℕ) : ℝ) / 2) := by
  let emb : Fin k ↪ Fin d :=
    ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩, fun i j hij ↦ Fin.ext (Fin.mk.inj hij)⟩
  set s : Finset (Fin d) := Finset.univ.map emb
  have hs_card : s.card = k := by simp [s]
  have hsc_card : sᶜ.card = d - k := by simp [Finset.card_compl, hs_card]
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hsc_ne : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hlaw := TauCeti.Probability.map_sum_sq_uniformSphereMeasure (ι := Fin d) hs_ne hsc_ne
  have hfun : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ∑ j ∈ s, (u.val j) ^ 2) =
      (fun θ ↦ ∑ i : Fin k, (θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2) := by
    funext θ
    rw [Finset.sum_map]
    rfl
  rwa [hfun, hs_card, hsc_card] at hlaw

/-- Closed small-ball bound for the sum of the first `k` squared coordinates on the unit sphere
(`1 ≤ k < d`, `0 < t`). -/
theorem uniformSphereMeasure_prefix_sum_sq_le_antiConc {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {t : ℝ} (ht : 0 < t) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        {θ | ∑ i : Fin k, (θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2 ≤ (k : ℝ) / d * t ^ 2} ≤
      ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k) := by
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ (Iic ((k : ℝ) / d * t ^ 2)))
    (map_prefix_sum_sq_uniformSphereMeasure hk hkd)
  rw [Measure.map_apply (measurable_prefix_sum_sq hkd.le) measurableSet_Iic] at hmap
  exact hmap.le.trans (betaMeasure_Iic_le_antiConc hk hkd ht)

/-- Strict small-ball bound for the sum of the first `k` squared coordinates on the unit sphere
(`1 ≤ k < d`, `0 < t`). -/
theorem uniformSphereMeasure_prefix_sum_sq_lt_antiConc {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {t : ℝ} (ht : 0 < t) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        {θ | ∑ i : Fin k, (θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2 < (k : ℝ) / d * t ^ 2} ≤
      ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k) := by
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ (Iio ((k : ℝ) / d * t ^ 2)))
    (map_prefix_sum_sq_uniformSphereMeasure hk hkd)
  rw [Measure.map_apply (measurable_prefix_sum_sq hkd.le) measurableSet_Iio] at hmap
  exact hmap.le.trans (betaMeasure_Iio_le_antiConc hk hkd ht)

/-! ### 4. Haar Probability Measure on `O(d)` and General-Vector Anti-Concentration -/

private lemma orthogonalGroupMeasure_univ_ne_zero (d : ℕ) :
    TauCeti.orthogonalGroupMeasure d univ ≠ 0 := by
  intro h0
  have hv := TauCeti.orthogonalGroupVolume_pos d
  rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero] at hv
  exact lt_irrefl 0 hv

/-- By unimodularity of the compact Hausdorff group `O(d)`, `TauCeti.orthogonalGroupMeasure d` is
right-invariant. -/
scoped instance instIsMulRightInvariantOrthogonalGroupMeasure (d : ℕ) :
    (TauCeti.orthogonalGroupMeasure d).IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  set μ := TauCeti.orthogonalGroupMeasure d
  have hmg : Measurable (· * g : Matrix.orthogonalGroup (Fin d) ℝ → _) :=
    (continuous_id.mul continuous_const).measurable
  have hfin : IsFiniteMeasure (μ.map (· * g)) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hmg MeasurableSet.univ, preimage_univ]
    exact measure_lt_top μ univ
  have hsmul : μ.map (· * g) = Measure.haarScalarFactor (μ.map (· * g)) μ • μ :=
    Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (· * g)) μ
  have huniv : (μ.map (· * g)) univ = μ univ := by
    rw [Measure.map_apply hmg MeasurableSet.univ, preimage_univ]
  have hc : (Measure.haarScalarFactor (μ.map (· * g)) μ : ℝ≥0∞) = 1 := by
    have h1 := congrArg (fun ν : Measure (Matrix.orthogonalGroup (Fin d) ℝ) ↦ ν univ) hsmul
    rw [huniv, smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
    exact (ENNReal.mul_eq_right (orthogonalGroupMeasure_univ_ne_zero d)
      (measure_ne_top μ univ)).mp h1.symm
  have hc_nn : Measure.haarScalarFactor (μ.map (· * g)) μ = 1 := by exact_mod_cast hc
  rw [hsmul, hc_nn, one_smul]

private lemma unitVec_mem_sphere {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv g v ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hv]

private lemma continuous_unitVecOrbit {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    Continuous fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦
      (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g v, unitVec_mem_sphere g hv⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine Continuous.subtype_mk ?_ _
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)

/-- For any unit vector `v` in `EuclideanSpace ℝ (Fin d)` (`‖v‖ = 1`), the orbit map
`g ↦ ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g v, _⟩` pushes `orthogonalGroupProbMeasure d`
forward to `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem map_unitVec_orthogonalGroupProbMeasure {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) :
    (orthogonalGroupProbMeasure d).map
        (fun g ↦ (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g v,
          by rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hv]⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have hd_ne : d ≠ 0 := by
    rintro rfl
    have hv0 : v = 0 := Subsingleton.elim _ _
    simp [hv0] at hv
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨v, by rw [mem_sphere_zero_iff_norm, hv]⟩
  obtain ⟨h, hh⟩ := TauCeti.orthogonalGroupLastColumn_surjective n u
  have hv_eq : Matrix.UnitaryGroup.toLinearIsometryEquiv h
      (EuclideanSpace.single (Fin.last n) 1) = v := by
    simpa [u] using congrArg Subtype.val hh
  have horbit :
      (fun g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦
          (⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g v,
            by rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hv]⟩ :
              Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =
        TauCeti.orthogonalGroupLastColumn n ∘ (· * h) := by
    funext g
    apply Subtype.ext
    simp only [Function.comp_apply, TauCeti.coe_orthogonalGroupLastColumn,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hv_eq]
  have hmh : Measurable (· * h : Matrix.orthogonalGroup (Fin (n + 1)) ℝ → _) :=
    (continuous_id.mul continuous_const).measurable
  have hmlast : Measurable (TauCeti.orthogonalGroupLastColumn n) :=
    (TauCeti.continuous_orthogonalGroupLastColumn n).measurable
  rw [horbit, ← Measure.map_map hmlast hmh, map_mul_right_eq_self, orthogonalGroupProbMeasure_def,
    Measure.map_smul _ hmlast.aemeasurable,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure,
    TauCeti.orthogonalGroupMeasure_univ_succ,
    TauCeti.Probability.uniformSphereMeasure_def, smul_smul]
  congr 1
  set a := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere univ
  set b := TauCeti.orthogonalGroupMeasure n univ
  have hb0 : b ≠ 0 := orthogonalGroupMeasure_univ_ne_zero n
  have hbt : b ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.mul_inv (Or.inr hbt) (Or.inr hb0), mul_assoc, ENNReal.inv_mul_cancel hb0 hbt,
    mul_one]

/-- Coordinate `j` of `A.mulVec v.ofLp` equals the Euclidean inner product of row `j` of `A`
(`WithLp.toLp 2 (A j)`) with `v`. -/
theorem mulVec_ofLp_eq_inner_row {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    A.mulVec v.ofLp j = ⟪WithLp.toLp 2 (A j), v⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact mul_comm _ _

/-- The Euclidean inner product of row `j` of `A` with `v` equals `A.mulVec v.ofLp j`. -/
theorem inner_row_eq_mulVec_ofLp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ⟪WithLp.toLp 2 (A j), v⟫_ℝ = A.mulVec v.ofLp j :=
  (mulVec_ofLp_eq_inner_row A v j).symm

/-- The Euclidean norm in `ℝ^k` of the vector of inner products with the first `k` rows of `A`
equals `√(∑ i : Fin k, (A.mulVec v.ofLp i) ^ 2)`. -/
theorem norm_toLp_inner_row_eq_sqrt_sum_mulVec_sq {d k : ℕ} (hkd : k ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (fun i : Fin k ↦
        ⟪WithLp.toLp 2 (A ⟨i.1, lt_of_lt_of_le i.2 hkd⟩), v⟫_ℝ) :
          EuclideanSpace ℝ (Fin k))‖ =
      Real.sqrt (∑ i : Fin k, (A.mulVec v.ofLp ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, inner_row_eq_mulVec_ofLp, Real.norm_eq_abs, sq_abs]

private lemma prefix_norm_smul_eq {d k : ℕ} (hkd : k ≤ d)
    (g : Matrix.orthogonalGroup (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (∑ i : Fin k,
        ((g : Matrix (Fin d) (Fin d) ℝ).mulVec (r • u).ofLp
          ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) ^ 2) =
      r * Real.sqrt (∑ i : Fin k,
        ((g : Matrix (Fin d) (Fin d) ℝ).mulVec u.ofLp
          ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) ^ 2) := by
  have hsum : (∑ i : Fin k,
      ((g : Matrix (Fin d) (Fin d) ℝ).mulVec (r • u).ofLp ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) ^ 2) =
      r ^ 2 * ∑ i : Fin k,
        ((g : Matrix (Fin d) (Fin d) ℝ).mulVec u.ofLp ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- Small-ball anti-concentration on `O(d)` (strict inequality, all `v ∈ ℝ^d`): for `1 ≤ k < d`,
any `v : EuclideanSpace ℝ (Fin d)`, and any `0 < t`,
`orthogonalGroupProbMeasure d {g | √(∑_{i < k} ((g v)_i)^2) < t * √(k / d) * ‖v‖}`
is bounded above by `ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k)`. -/
theorem orthogonalGroup_prefix_norm_lt_le {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    (v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    orthogonalGroupProbMeasure d
        {g | Real.sqrt (∑ i : Fin k,
          ((g : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp
            ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2) <
            t * Real.sqrt ((k : ℝ) / d) * ‖v‖} ≤
      ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hnorm_pos.ne']
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, hnorm_pos.ne']
    let orbitU : Matrix.orthogonalGroup (Fin d) ℝ →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      fun g ↦ ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g u, unitVec_mem_sphere g hu_norm⟩
    have hkd_pos : 0 < (k : ℝ) / d := by
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      positivity
    have hset :
        {g : Matrix.orthogonalGroup (Fin d) ℝ |
          Real.sqrt (∑ i : Fin k,
            ((g : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp
              ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2) <
              t * Real.sqrt ((k : ℝ) / d) * ‖v‖} =
        orbitU ⁻¹' {θ | ∑ i : Fin k,
          (θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2 < (k : ℝ) / d * t ^ 2} := by
      ext g
      simp only [mem_preimage, Set.mem_ofPred_eq]
      rw [hv_eq, prefix_norm_smul_eq hkd.le g u hnorm_pos.le,
        show t * Real.sqrt ((k : ℝ) / d) * ‖‖v‖ • u‖ =
          ‖v‖ * (t * Real.sqrt ((k : ℝ) / d)) by
          rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hnorm_pos.le]; ring,
        mul_lt_mul_iff_right₀ hnorm_pos]
      have hrhs_pos : 0 < t * Real.sqrt ((k : ℝ) / d) := by positivity
      rw [Real.sqrt_lt' hrhs_pos, mul_pow, Real.sq_sqrt hkd_pos.le, mul_comm (t ^ 2)]
      simp only [orbitU, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
    have hmeas_set : MeasurableSet
        {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ∑ i : Fin k, (θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2 < (k : ℝ) / d * t ^ 2} :=
      measurableSet_lt (measurable_prefix_sum_sq hkd.le) measurable_const
    rw [hset, ← Measure.map_apply (continuous_unitVecOrbit hu_norm).measurable hmeas_set,
      map_unitVec_orthogonalGroupProbMeasure hu_norm]
    exact uniformSphereMeasure_prefix_sum_sq_lt_antiConc hk hkd ht

/-- Small-ball anti-concentration on `O(d)` (non-strict inequality, nonzero `v ≠ 0`): for
`1 ≤ k < d`, any nonzero `v : EuclideanSpace ℝ (Fin d)`, and any `0 < t`,
`orthogonalGroupProbMeasure d {g | √(∑_{i < k} ((g v)_i)^2) ≤ t * √(k / d) * ‖v‖}`
is bounded above by `ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k)`. -/
theorem orthogonalGroup_prefix_norm_le_le {d k : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) :
    orthogonalGroupProbMeasure d
        {g | Real.sqrt (∑ i : Fin k,
          ((g : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp
            ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2) ≤
            t * Real.sqrt ((k : ℝ) / d) * ‖v‖} ≤
      ENNReal.ofReal ((stiefelAntiConcConst * t) ^ k) := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hnorm_pos.ne']
  have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, hnorm_pos.ne']
  let orbitU : Matrix.orthogonalGroup (Fin d) ℝ →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun g ↦ ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g u, unitVec_mem_sphere g hu_norm⟩
  have hset :
      {g : Matrix.orthogonalGroup (Fin d) ℝ |
        Real.sqrt (∑ i : Fin k,
          ((g : Matrix (Fin d) (Fin d) ℝ).mulVec v.ofLp
            ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2) ≤
            t * Real.sqrt ((k : ℝ) / d) * ‖v‖} =
      orbitU ⁻¹' {θ | ∑ i : Fin k,
        (θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2 ≤ (k : ℝ) / d * t ^ 2} := by
    ext g
    simp only [mem_preimage, Set.mem_ofPred_eq]
    rw [hv_eq, prefix_norm_smul_eq hkd.le g u hnorm_pos.le,
      show t * Real.sqrt ((k : ℝ) / d) * ‖‖v‖ • u‖ =
        ‖v‖ * (t * Real.sqrt ((k : ℝ) / d)) by
        rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hnorm_pos.le]; ring,
      mul_le_mul_iff_right₀ hnorm_pos]
    have hkd_nn : 0 ≤ (k : ℝ) / d := by positivity
    have hrhs_nn : 0 ≤ t * Real.sqrt ((k : ℝ) / d) := by positivity
    rw [Real.sqrt_le_iff, and_iff_right hrhs_nn, mul_pow, Real.sq_sqrt hkd_nn, mul_comm (t ^ 2)]
    simp only [orbitU, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
  have hmeas_set : MeasurableSet
      {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∑ i : Fin k, (θ.1 ⟨i.1, lt_of_lt_of_le i.2 hkd.le⟩) ^ 2 ≤ (k : ℝ) / d * t ^ 2} :=
    measurableSet_le (measurable_prefix_sum_sq hkd.le) measurable_const
  rw [hset, ← Measure.map_apply (continuous_unitVecOrbit hu_norm).measurable hmeas_set,
    map_unitVec_orthogonalGroupProbMeasure hu_norm]
  exact uniformSphereMeasure_prefix_sum_sq_le_antiConc hk hkd ht

end Papers.arxiv_2608_13374
