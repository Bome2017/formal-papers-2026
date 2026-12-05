module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kewei Wang and Georg Stadler,
"Infinite-dimensional spherical-radial decomposition for probabilistic functions, with
application to constrained optimal control and Gaussian process regression",
arXiv:2603.19907 (v1), https://arxiv.org/abs/2603.19907.
Original paper copyright (c) 2026 Kewei Wang and Georg Stadler, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2603_19907/README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Hybrid Infinite-Dimensional Spherical-Radial Decomposition: Core Definitions and KL Bridge

This module formalizes the extended Chi cumulative distribution and density functions, interval
mass of `TauCeti.Probability.chiMeasure`, probabilistic constraint functions, finite-dimensional
spherical-radial decomposition (SRD) with sample unbiasedness, and the Karhunen–Loève
truncation-tail decomposition on separable real Hilbert spaces from `arXiv:2603.19907v1`
(Sections 1, 2.1, and 3.1).

## Main declarations

- **Extended Chi CDF, continuous-at-zero Chi density, and interval mass**:
  `extendedChiCDF`, `monotone_extendedChiCDF`, `strictMono_extendedChiCDF`,
  `hasStrictDerivAt_cdf_chiMeasure`, `chiDensity`, `extendedChiDensity`,
  `chiDensity_eq_chiPDFReal_of_pos`, `chiDensity_one_zero`, `chiDensity_zero_of_two_le`,
  `measureReal_chiMeasure_ordConnected_eq`, `measureReal_chiMeasure_ordConnected_of_zero_mem`.
- **Probabilistic constraint function and finite-dimensional SRD**:
  `probFunc`, `IsChanceFeasible`, `probFunc_gaussian_eq_integral_sphere`, `srdRayLength`,
  `probFunc_gaussian_eq_integral_extendedChiCDF`, `neg_mean_of_half_lt_probFunc`, `srdEstimator`,
  `integral_srdEstimator_eq_probFunc`.
- **Karhunen–Loève truncation-tail bridge**:
  `klSubspaceMap`, `klTruncatedSum`, `klTailSum`, `ae_summable_klSeries`, `ae_klSeries_eq_add`,
  `indepFun_klTruncatedSum_klTailSum`, `isGaussian_map_klTailSum`, `map_klSeries_eq_map_prod`.

## Source correspondence

- `\eqref{eq:Jopt}`, `\eqref{Eq:phi_u}`, `\eqref{Eq:probfunc}`: `probFunc`, `IsChanceFeasible`.
- `\label{subsec:finite-dim-SRD}`, `\eqref{eq:phi(u)}`, `\eqref{Eq:probfuncsimp2}`,
  `\eqref{eq:phiN(u)}`: `probFunc_gaussian_eq_integral_sphere`, `srdRayLength`,
  `probFunc_gaussian_eq_integral_extendedChiCDF`, `neg_mean_of_half_lt_probFunc`,
  `srdEstimator`, `integral_srdEstimator_eq_probFunc`.
- `\eqref{eq:inf-xi}`, `\label{sec:hiSRD}` (Karhunen–Loève orthogonal decomposition):
  `klSubspaceMap`, `klTruncatedSum`, `klTailSum`, `ae_summable_klSeries`, `ae_klSeries_eq_add`,
  `indepFun_klTruncatedSum_klTailSum`, `isGaussian_map_klTailSum`, `map_klSeries_eq_map_prod`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2603_19907

/-! ### 1. Extended Chi CDF, Continuous-at-Zero Chi Density, and Interval Mass -/

section ExtendedChi

/-- Extended cumulative distribution function of the unit-scale Chi law with `K` degrees of freedom
on `[0, ∞]`, taking value `1` at `⊤` and `cdf (chiMeasure K 1) r.toReal` at finite radii. -/
noncomputable def extendedChiCDF (K : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 1 else cdf (chiMeasure K 1) r.toReal

theorem extendedChiCDF_def (K : ℕ) (r : ℝ≥0∞) :
    extendedChiCDF K r = if r = ⊤ then 1 else cdf (chiMeasure K 1) r.toReal := by rfl

@[simp, grind =] theorem extendedChiCDF_top (K : ℕ) : extendedChiCDF K ⊤ = 1 := by
  simp [extendedChiCDF_def]

/-- At finite radii `r ≠ ⊤`, `extendedChiCDF K r` evaluates `cdf (chiMeasure K 1)` at `r.toReal`. -/
theorem extendedChiCDF_of_ne_top (K : ℕ) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    extendedChiCDF K r = cdf (chiMeasure K 1) r.toReal := by simp [extendedChiCDF_def, hr]

@[simp, grind =] theorem extendedChiCDF_ofReal (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    extendedChiCDF K (ENNReal.ofReal x) = cdf (chiMeasure K 1) x := by
  rw [extendedChiCDF_of_ne_top K ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

@[simp, grind =] theorem extendedChiCDF_zero {K : ℕ} (hK : 1 ≤ K) : extendedChiCDF K 0 = 0 := by
  rw [extendedChiCDF_of_ne_top K ENNReal.zero_ne_top, ENNReal.toReal_zero,
    cdf_chiMeasure_eq (Nat.cast_pos.2 hK) one_pos]
  simp [regularizedGamma_eq_zero_of_nonpos_right]

/-- `extendedChiCDF K r` is nonnegative for all `K` and `r`. -/
theorem extendedChiCDF_nonneg (K : ℕ) (r : ℝ≥0∞) : 0 ≤ extendedChiCDF K r := by
  by_cases hr : r = ⊤ <;> simp [extendedChiCDF_def, hr, cdf_nonneg]

/-- `extendedChiCDF K r` is bounded above by `1` for all `K` and `r`. -/
theorem extendedChiCDF_le_one (K : ℕ) (r : ℝ≥0∞) : extendedChiCDF K r ≤ 1 := by
  by_cases hr : r = ⊤ <;> simp [extendedChiCDF_def, hr, cdf_le_one]

/-- `extendedChiCDF K` is monotone on `ℝ≥0∞`. -/
theorem monotone_extendedChiCDF (K : ℕ) : Monotone (extendedChiCDF K) := fun r₁ r₂ hle ↦ by
  by_cases hr₂ : r₂ = ⊤
  · exact hr₂ ▸ (extendedChiCDF_le_one K r₁).trans_eq (extendedChiCDF_top K).symm
  · rw [extendedChiCDF_of_ne_top K (ne_top_of_le_ne_top hr₂ hle), extendedChiCDF_of_ne_top K hr₂]
    exact monotone_cdf _ (ENNReal.toReal_mono hr₂ hle)

/-- For `1 ≤ K`, `extendedChiCDF K` is strictly increasing on `ℝ≥0∞`. -/
theorem strictMono_extendedChiCDF {K : ℕ} (hK : 1 ≤ K) : StrictMono (extendedChiCDF K) := by
  have hKp : (0 : ℝ) < K := Nat.cast_pos.2 hK
  intro r₁ r₂ hlt
  by_cases hr₂ : r₂ = ⊤
  · rw [hr₂, extendedChiCDF_top, extendedChiCDF_of_ne_top K (hr₂ ▸ hlt).ne,
      cdf_chiMeasure_eq hKp one_pos]
    split_ifs; exacts [zero_lt_one, regularizedGamma_lt_one _ _]
  · have hr₁ : r₁ ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
    have hxlt : r₁.toReal < r₂.toReal := (ENNReal.toReal_lt_toReal hr₁ hr₂).2 hlt
    rw [extendedChiCDF_of_ne_top K hr₁, extendedChiCDF_of_ne_top K hr₂,
      cdf_chiMeasure_eq hKp one_pos, cdf_chiMeasure_eq hKp one_pos,
      ite_eq_right (not_lt.2 ENNReal.toReal_nonneg), ite_eq_right (not_lt.2 ENNReal.toReal_nonneg)]
    refine strictMonoOn_regularizedGamma (half_pos hKp) (mem_Ici.2 (by positivity))
      (mem_Ici.2 (by positivity)) ?_
    simp only [div_one]; nlinarith [ENNReal.toReal_nonneg (a := r₁)]

/-- `extendedChiCDF K` is Borel measurable on `ℝ≥0∞`. -/
@[fun_prop] theorem measurable_extendedChiCDF (K : ℕ) : Measurable (extendedChiCDF K) :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    ((monotone_cdf _).measurable.comp ENNReal.measurable_toReal)

/-- At positive degrees `1 ≤ K` and strictly positive radius `0 < x`, the Chi cumulative
distribution function `cdf (chiMeasure K 1)` has strict derivative `chiPDFReal K 1 x`. -/
theorem hasStrictDerivAt_cdf_chiMeasure {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 0 < x) :
    HasStrictDerivAt (cdf (chiMeasure K 1)) (chiPDFReal K 1 x) x := by
  have hKp : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hder_pos : ∀ y : ℝ, 0 < y →
      HasDerivAt (cdf (chiMeasure K 1)) (chiPDFReal K 1 y) y := fun y hy ↦ by
    have hinner : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
      simpa using (hasDerivAt_pow 2 y).div_const (2 : ℝ)
    have houter := hasDerivAt_regularizedGamma (s := (K : ℝ) / 2) (x := y ^ 2 / 2)
      (half_pos hKp) (by positivity)
    have hcomp : HasDerivAt (cdf (chiMeasure K 1)) ((y ^ 2 / 2) ^ ((K : ℝ) / 2 - 1) *
        Real.exp (-(y ^ 2 / 2)) / Real.Gamma ((K : ℝ) / 2) * y) y :=
      (houter.comp y hinner).congr_of_eventuallyEq <| by
        filter_upwards [eventually_gt_nhds hy] with z hz
        simp [cdf_chiMeasure_eq hKp one_pos z, not_lt.2 hz.le]
    convert hcomp using 1
    rw [chiPDFReal_of_pos hKp one_pos hy]; simp only [div_one]
    have hpow : (y ^ 2 / 2) ^ ((K : ℝ) / 2 - 1) * y =
        (2 : ℝ) ^ (1 - (K : ℝ) / 2) * y ^ ((K : ℝ) - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg y) (by norm_num),
        ← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le,
        show ((2 : ℝ)⁻¹) ^ ((K : ℝ) / 2 - 1) = (2 : ℝ) ^ (1 - (K : ℝ) / 2) by
          rw [← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two]; congr 1; ring]
      calc y ^ ((2 : ℕ) * ((K : ℝ) / 2 - 1)) * (2 : ℝ) ^ (1 - (K : ℝ) / 2) * y
          = (2 : ℝ) ^ (1 - (K : ℝ) / 2) * (y ^ ((K : ℝ) - 2) * y ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            have he : ((2 : ℕ) : ℝ) * ((K : ℝ) / 2 - 1) = (K : ℝ) - 2 := by push_cast; ring
            rw [he]; ring
        _ = (2 : ℝ) ^ (1 - (K : ℝ) / 2) * y ^ ((K : ℝ) - 1) := by
            rw [← Real.rpow_add hy]; congr 2; ring
    calc (2 : ℝ) ^ (1 - (K : ℝ) / 2) / Real.Gamma ((K : ℝ) / 2) *
          y ^ ((K : ℝ) - 1) * Real.exp (-y ^ 2 / 2)
        = ((2 : ℝ) ^ (1 - (K : ℝ) / 2) * y ^ ((K : ℝ) - 1)) *
            Real.exp (-(y ^ 2 / 2)) / Real.Gamma ((K : ℝ) / 2) := by rw [neg_div]; ring
      _ = (y ^ 2 / 2) ^ ((K : ℝ) / 2 - 1) * Real.exp (-(y ^ 2 / 2)) /
            Real.Gamma ((K : ℝ) / 2) * y := by rw [← hpow]; ring
  have hcont : ContinuousAt (chiPDFReal K 1) x := by
    have hfun : ContinuousAt (fun y : ℝ ↦ (2 : ℝ) ^ (1 - (K : ℝ) / 2) / Real.Gamma ((K : ℝ) / 2) *
        (y / 1) ^ ((K : ℝ) - 1) * Real.exp (-(y / 1) ^ 2 / 2) / 1) x := by
      refine ((continuousAt_const.mul ?_).mul (Continuous.continuousAt (by fun_prop))).div_const 1
      simpa using Real.continuousAt_rpow_const x ((K : ℝ) - 1) (Or.inl hx.ne')
    exact hfun.congr
      ((eventually_gt_nhds hx).mono fun y hy ↦ (chiPDFReal_of_pos hKp one_pos hy).symm)
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((eventually_gt_nhds hx).mono hder_pos) hcont

/-- Unit-scale Chi probability density function on `ℝ` extended continuously from the right to `0`
via natural-number power `x ^ (K - 1)` (taking value `√(2 / π) > 0` at `x = 0` when `K = 1` and
`0` at `x = 0` when `2 ≤ K`). -/
noncomputable def chiDensity (K : ℕ) (x : ℝ) : ℝ :=
  if K = 0 ∨ x < 0 then 0
  else (2 : ℝ) ^ (1 - (K : ℝ) / 2) / Real.Gamma ((K : ℝ) / 2) * x ^ (K - 1) * Real.exp (-x ^ 2 / 2)

theorem chiDensity_def (K : ℕ) (x : ℝ) :
    chiDensity K x = if K = 0 ∨ x < 0 then 0
      else (2 : ℝ) ^ (1 - (K : ℝ) / 2) / Real.Gamma ((K : ℝ) / 2) *
        x ^ (K - 1) * Real.exp (-x ^ 2 / 2) := by rfl

/-- Extended Chi density on `[0, ∞]`, vanishing at `⊤` (`f_{χ_K}(∞) = 0`) and agreeing with
`chiDensity K r.toReal` at finite radii. -/
noncomputable def extendedChiDensity (K : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 0 else chiDensity K r.toReal

theorem extendedChiDensity_def (K : ℕ) (r : ℝ≥0∞) :
    extendedChiDensity K r = if r = ⊤ then 0 else chiDensity K r.toReal := by rfl

@[simp, grind =] theorem extendedChiDensity_top (K : ℕ) : extendedChiDensity K ⊤ = 0 := by
  simp [extendedChiDensity_def]

/-- At finite radii `r ≠ ⊤`, `extendedChiDensity K r` agrees with `chiDensity K r.toReal`. -/
theorem extendedChiDensity_of_ne_top (K : ℕ) {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    extendedChiDensity K r = chiDensity K r.toReal := by simp [extendedChiDensity_def, hr]

@[simp, grind =] theorem extendedChiDensity_ofReal (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    extendedChiDensity K (ENNReal.ofReal x) = chiDensity K x := by
  rw [extendedChiDensity_of_ne_top K ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

/-- On `(0, ∞)` with `1 ≤ K`, `chiDensity K x` coincides with `chiPDFReal K 1 x`. -/
theorem chiDensity_eq_chiPDFReal_of_pos {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : 0 < x) :
    chiDensity K x = chiPDFReal K 1 x := by
  have hnot : ¬ (K = 0 ∨ x < 0) := by push Not; exact ⟨by omega, hx.le⟩
  rw [chiDensity_def, ite_eq_right hnot, chiPDFReal_of_pos (Nat.cast_pos.2 hK) one_pos hx]
  simp only [div_one]; congr 2; rw [← Real.rpow_natCast x (K - 1), Nat.cast_sub hK, Nat.cast_one]

/-- At degree `K = 1` (the half-normal law), the right-continuous Chi density at `0` equals
`√(2 / π)`. -/
theorem chiDensity_one_zero : chiDensity 1 0 = √(2 / Real.pi) := by
  rw [chiDensity_def]
  simp only [one_ne_zero, lt_self_iff_false, or_self, ↓reduceIte, Nat.cast_one, tsub_self, pow_zero,
    mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two]

/-- At degree `K = 1`, `chiDensity 1 0` is strictly positive (`f_{χ_1}(0) > 0`). -/
theorem chiDensity_one_zero_pos : 0 < chiDensity 1 0 :=
  chiDensity_one_zero ▸ Real.sqrt_pos.2 (div_pos two_pos Real.pi_pos)

/-- For `2 ≤ K`, the Chi density vanishes at `0` (`f_{χ_K}(0) = 0`). -/
theorem chiDensity_zero_of_two_le {K : ℕ} (hK : 2 ≤ K) : chiDensity K 0 = 0 := by
  have hnot : ¬ (K = 0 ∨ (0 : ℝ) < 0) := by push Not; exact ⟨by omega, le_rfl⟩
  rw [chiDensity_def, ite_eq_right hnot, zero_pow (by omega)]; ring

private theorem nullSingletonClass_chiMeasure {K : ℕ} (hK : 1 ≤ K) :
    NullSingletonClass (chiMeasure K 1) :=
  ⟨fun x ↦ chiMeasure_eq_withDensity (Nat.cast_pos.2 hK) (s := 1) ▸
    withDensity_absolutelyContinuous volume (chiPDF K 1) (measure_singleton x)⟩

private lemma mem_ordConnected_of_sInf_lt_lt_sSup {S : Set ℝ} (hS : S.OrdConnected) {y : ℝ}
    (hy_nn : 0 ≤ y) (h_in : sInf {r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ S} < ENNReal.ofReal y)
    (h_out : ENNReal.ofReal y < sSup {r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ S}) : y ∈ S := by
  obtain ⟨r₁, hr₁E, hr₁_lt⟩ := sInf_lt_iff.1 h_in
  obtain ⟨r₂, hr₂E, hr₂_gt⟩ := lt_sSup_iff.1 h_out
  have hx₁ : r₁.toReal < y := by
    simpa [ENNReal.toReal_ofReal hy_nn] using
      (ENNReal.toReal_lt_toReal hr₁E.1 ENNReal.ofReal_ne_top).2 hr₁_lt
  have hx₂ : y < r₂.toReal := by
    simpa [ENNReal.toReal_ofReal hy_nn] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hr₂E.1).2 hr₂_gt
  exact hS.out hr₁E.2 hr₂E.2 ⟨hx₁.le, hx₂.le⟩

/-- **Interval mass of `chiMeasure K 1` on order-connected subsets of `[0, ∞)`.** For `1 ≤ K` and
any order-connected set `S ⊆ Set.Ici (0 : ℝ)` (in particular any convex subset of `[0, ∞)`), the
`chiMeasure K 1` probability of `S` equals `max 0 (extendedChiCDF K r_out - extendedChiCDF K r_in)`,
where `r_in` and `r_out` are the infimum and supremum of `{r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ S}`. -/
theorem measureReal_chiMeasure_ordConnected_eq {K : ℕ} (hK : 1 ≤ K) {S : Set ℝ}
    (hS : S.OrdConnected) (hS0 : S ⊆ Ici 0) :
    (chiMeasure K 1).real S = max 0 (extendedChiCDF K (sSup {r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ S}) -
      extendedChiCDF K (sInf {r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ S})) := by
  let μ := chiMeasure K 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg K) one_pos
  have : NullSingletonClass μ := nullSingletonClass_chiMeasure hK
  let E : Set ℝ≥0∞ := {r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ S}
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hE : E = ∅ := by ext r; simp [E]
    change μ.real ∅ = max 0 (extendedChiCDF K (sSup E) - extendedChiCDF K (sInf E))
    rw [hE, sSup_empty, bot_eq_zero, sInf_empty, extendedChiCDF_zero hK, extendedChiCDF_top,
      measureReal_empty, zero_sub, max_eq_left (by norm_num)]
  · have hr₀_mem : ENNReal.ofReal x₀ ∈ E :=
      ⟨ENNReal.ofReal_ne_top, by rwa [ENNReal.toReal_ofReal (hS0 hx₀)]⟩
    set r_in := sInf E; set r_out := sSup E
    have hrin_ne_top : r_in ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_le hr₀_mem)
    have hrin_le_rout : r_in ≤ r_out := (sInf_le hr₀_mem).trans (le_sSup hr₀_mem)
    change μ.real S = max 0 (extendedChiCDF K r_out - extendedChiCDF K r_in)
    rw [max_eq_right (sub_nonneg.2 (monotone_extendedChiCDF K hrin_le_rout))]
    set a := r_in.toReal; have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
    have hofReal_a : ENNReal.ofReal a = r_in := ENNReal.ofReal_toReal hrin_ne_top
    have hS_lower : S ⊆ Ici a := fun x hx ↦ by
      have hmem : ENNReal.ofReal x ∈ E :=
        ⟨ENNReal.ofReal_ne_top, by rwa [ENNReal.toReal_ofReal (hS0 hx)]⟩
      simpa [a, ENNReal.toReal_ofReal (hS0 hx)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (sInf_le hmem)
    by_cases hrout : r_out = ⊤
    · have hIoi_sub : Ioi a ⊆ S := fun y hy ↦
        mem_ordConnected_of_sInf_lt_lt_sSup hS (ha_nn.trans hy.le)
          (by change r_in < _; rw [← hofReal_a]
              exact (ENNReal.ofReal_lt_ofReal_iff (ha_nn.trans_lt hy)).2 hy)
          (by change _ < r_out; rw [hrout]; exact ENNReal.ofReal_lt_top)
      have hμ_eq : μ S = μ (Ioi a) := le_antisymm
        ((measure_mono hS_lower).trans_eq (measure_congr Ioi_ae_eq_Ici.symm))
        (measure_mono hIoi_sub)
      rw [hrout, extendedChiCDF_top, extendedChiCDF_of_ne_top K hrin_ne_top,
        measureReal_def, hμ_eq, ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf]
    · set b := r_out.toReal; have hab : a ≤ b := ENNReal.toReal_mono hrout hrin_le_rout
      have hofReal_b : ENNReal.ofReal b = r_out := ENNReal.ofReal_toReal hrout
      have hS_upper : ∀ x ∈ S, x ≤ b := fun x hx ↦ by
        have hmem : ENNReal.ofReal x ∈ E :=
          ⟨ENNReal.ofReal_ne_top, by rwa [ENNReal.toReal_ofReal (hS0 hx)]⟩
        simpa [b, ENNReal.toReal_ofReal (hS0 hx)] using ENNReal.toReal_mono hrout (le_sSup hmem)
      have hIoo_sub : Ioo a b ⊆ S := fun y hy ↦
        mem_ordConnected_of_sInf_lt_lt_sSup hS (ha_nn.trans hy.1.le)
          (by change r_in < _; rw [← hofReal_a]
              exact (ENNReal.ofReal_lt_ofReal_iff (ha_nn.trans_lt hy.1)).2 hy.1)
          (by change _ < r_out; rw [← hofReal_b]
              exact (ENNReal.ofReal_lt_ofReal_iff ((ha_nn.trans hy.1.le).trans_lt hy.2)).2 hy.2)
      have hS_sub_Icc : S ⊆ Icc a b := fun x hx ↦ ⟨hS_lower hx, hS_upper x hx⟩
      have hμ_eq : μ S = μ (Ioc a b) := le_antisymm
        ((measure_mono hS_sub_Icc).trans_eq (measure_congr Ioc_ae_eq_Icc.symm))
        ((measure_congr Ioo_ae_eq_Ioc).symm.trans_le (measure_mono hIoo_sub))
      rw [extendedChiCDF_of_ne_top K hrout, extendedChiCDF_of_ne_top K hrin_ne_top,
        measureReal_def, hμ_eq, ← measureReal_def, Measure.measureReal_Ioc_eq_cdf_sub _ hab]

/-- When `(0 : ℝ) ∈ S`, the `chiMeasure K 1` probability of an order-connected subset
`S ⊆ Set.Ici 0` simplifies to `extendedChiCDF K r_out`. -/
theorem measureReal_chiMeasure_ordConnected_of_zero_mem {K : ℕ} (hK : 1 ≤ K) {S : Set ℝ}
    (hS : S.OrdConnected) (hS0 : S ⊆ Ici 0) (h0 : (0 : ℝ) ∈ S) :
    (chiMeasure K 1).real S = extendedChiCDF K (sSup {r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ S}) := by
  let E : Set ℝ≥0∞ := {r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ S}
  have h0E : (0 : ℝ≥0∞) ∈ E := ⟨ENNReal.zero_ne_top, by simpa using h0⟩
  have hinf : sInf E = 0 := eq_bot_iff.2 (sInf_le h0E)
  rw [measureReal_chiMeasure_ordConnected_eq hK hS hS0, hinf, extendedChiCDF_zero hK, sub_zero,
    max_eq_right (extendedChiCDF_nonneg K _)]

end ExtendedChi

/-! ### 2. Probabilistic Constraint Function and Finite-Dimensional SRD -/

section ProbFunc

variable {U E : Type*} [MeasurableSpace E]

/-- Probabilistic constraint function `φ(u) = μ.real {ξ | g u ξ ≤ 0}` measuring the probability of
the sublevel set `{ξ | g u ξ ≤ 0}` under a measure `μ`. -/
noncomputable def probFunc (g : U → E → ℝ) (μ : Measure E) (u : U) : ℝ := μ.real {ξ | g u ξ ≤ 0}

theorem probFunc_def (g : U → E → ℝ) (μ : Measure E) (u : U) :
    probFunc g μ u = μ.real {ξ | g u ξ ≤ 0} := by rfl

/-- `probFunc g μ u` is nonnegative. -/
theorem probFunc_nonneg (g : U → E → ℝ) (μ : Measure E) (u : U) : 0 ≤ probFunc g μ u :=
  measureReal_nonneg

/-- Under a probability measure `μ`, `probFunc g μ u ≤ 1`. -/
theorem probFunc_le_one (g : U → E → ℝ) (μ : Measure E) [IsProbabilityMeasure μ] (u : U) :
    probFunc g μ u ≤ 1 := measureReal_le_one

/-- Chance-constraint feasibility predicate `p ≤ probFunc g μ u` at probability threshold `p`. -/
def IsChanceFeasible (g : U → E → ℝ) (μ : Measure E) (p : ℝ) (u : U) : Prop := p ≤ probFunc g μ u

theorem isChanceFeasible_def (g : U → E → ℝ) (μ : Measure E) (p : ℝ) (u : U) :
    IsChanceFeasible g μ p u = (p ≤ probFunc g μ u) := by rfl

@[simp, grind =] theorem isChanceFeasible_iff {g : U → E → ℝ} {μ : Measure E} {p : ℝ} {u : U} :
    IsChanceFeasible g μ p u ↔ p ≤ probFunc g μ u := Iff.rfl

end ProbFunc

private lemma measureReal_eq_integral_indicator_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    μ.real s = ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
  simpa using (integral_indicator_const (1 : ℝ) hs).symm

private lemma nontrivial_euclideanSpace_of_one_le {K : ℕ} (hK : 1 ≤ K) :
    Nontrivial (EuclideanSpace ℝ (Fin K)) :=
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := ⟨EuclideanSpace.single ⟨0, hK⟩ 1, by simp⟩
  ⟨⟨e₀.1, 0, ne_zero_of_mem_sphere one_ne_zero e₀⟩⟩

private lemma integral_sampleMean_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {ν : Measure α} [IsProbabilityMeasure ν] {N : ℕ} (hN : 1 ≤ N) {ψ : α → ℝ}
    (hψ_meas : Measurable ψ) (hψ_nn : ∀ y, 0 ≤ ψ y) (hψ_le : ∀ y, ψ y ≤ 1) {X : Fin N → Ω → α}
    (hX : ∀ i : Fin N, HasLaw (X i) ν P) :
    ∫ ω, (N : ℝ)⁻¹ * ∑ i : Fin N, ψ (X i ω) ∂P = ∫ y, ψ y ∂ν := by
  have : IsProbabilityMeasure P := (hX ⟨0, hN⟩).isProbabilityMeasure
  have hint (i : Fin N) : Integrable (fun ω ↦ ψ (X i ω)) P :=
    Integrable.of_bound (hψ_meas.comp_aemeasurable (hX i).aemeasurable).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hψ_nn _)]; exact hψ_le _)
  have hterm (i : Fin N) : ∫ ω, ψ (X i ω) ∂P = ∫ y, ψ y ∂ν := by
    rw [← integral_map (hX i).aemeasurable hψ_meas.aestronglyMeasurable, (hX i).map_eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_mul]

section FiniteDimSRDDefs

variable {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma convex_raySublevel {g : E → ℝ} (h_conv : ConvexOn ℝ univ g) (x₀ w : E) :
    Convex ℝ {r : ℝ | 0 ≤ r ∧ g (x₀ + r • w) ≤ 0} := by
  rintro r₁ ⟨hr₁, hg₁⟩ r₂ ⟨hr₂, hg₂⟩ a b ha hb hab
  refine ⟨by positivity, ?_⟩
  have hcomb : x₀ + (a • r₁ + b • r₂) • w = a • (x₀ + r₁ • w) + b • (x₀ + r₂ • w) := by
    simp only [smul_eq_mul]
    rw [add_smul, mul_smul, mul_smul, smul_add, smul_add,
      show x₀ + (a • r₁ • w + b • r₂ • w) = (a + b) • x₀ + (a • r₁ • w + b • r₂ • w) by
        rw [hab, one_smul], add_smul]
    abel
  rw [hcomb]
  have hle := h_conv.2 (mem_univ (x₀ + r₁ • w)) (mem_univ (x₀ + r₂ • w)) ha hb hab
  simp only [smul_eq_mul] at hle; nlinarith

private lemma ray_setOf_toReal_eq (g : E → ℝ) (x₀ w : E) :
    {r : ℝ≥0∞ | r ≠ ⊤ ∧ r.toReal ∈ {t : ℝ | 0 ≤ t ∧ g (x₀ + t • w) ≤ 0}} =
      {r : ℝ≥0∞ | r ≠ ⊤ ∧ g (x₀ + r.toReal • w) ≤ 0} := by ext r; simp [ENNReal.toReal_nonneg]

/-- Ray length `ρ(u, v)` from `ζ_bar` along direction `L_K v` within `{ξ | g u ξ ≤ 0}`, valued in
`[0, ∞]`. -/
noncomputable def srdRayLength {K : ℕ} (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | r ≠ ⊤ ∧ g u (ζ_bar + r.toReal • L_K v.1) ≤ 0}

theorem srdRayLength_def {K : ℕ} (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U)
    (v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1) :
    srdRayLength g ζ_bar L_K u v =
      sSup {r : ℝ≥0∞ | r ≠ ⊤ ∧ g u (ζ_bar + r.toReal • L_K v.1) ≤ 0} := by rfl

/-- Finite-dimensional sample SRD estimator `φ̃_N(u) = N⁻¹ * ∑ i, F_{χ_K}(ρ(u, v_i))`. -/
noncomputable def srdEstimator {K : ℕ} (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (u : U) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, extendedChiCDF K (srdRayLength g ζ_bar L_K u (v i))

theorem srdEstimator_def {K : ℕ} (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (N : ℕ)
    (v : Fin N → sphere (0 : EuclideanSpace ℝ (Fin K)) 1) (u : U) :
    srdEstimator g ζ_bar L_K N v u =
      (N : ℝ)⁻¹ * ∑ i : Fin N, extendedChiCDF K (srdRayLength g ζ_bar L_K u (v i)) := by rfl

end FiniteDimSRDDefs

section FiniteDimSRD

variable {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Finite-dimensional spherical-radial decomposition of `probFunc`.** For `1 ≤ K` and an affine
image `ζ = ζ_bar + L_K x` of a standard `K`-dimensional Gaussian vector `x`, the probability of any
measurable sublevel set `{ξ | g u ξ ≤ 0}` equals the average over the unit sphere of the one-ray
`chiMeasure K 1` mass. -/
theorem probFunc_gaussian_eq_integral_sphere {K : ℕ} (hK : 1 ≤ K) (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U) (h_meas : MeasurableSet {ξ : E | g u ξ ≤ 0}) :
    probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun x ↦ ζ_bar + L_K x)) u =
      ∫ v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1,
        (chiMeasure K 1).real {r : ℝ | 0 ≤ r ∧ g u (ζ_bar + r • L_K v.1) ≤ 0}
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := ⟨EuclideanSpace.single ⟨0, hK⟩ 1, by simp⟩
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) : ℝ) = K := by simp
  have := nontrivial_euclideanSpace_of_one_le hK
  have : IsProbabilityMeasure (chiMeasure K 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg K) one_pos
  let Ψ : EuclideanSpace ℝ (Fin K) → sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × ℝ :=
    fun x ↦ (sphereDirection e₀ x, ‖x‖)
  have hΨ : Measurable Ψ := (measurable_sphereDirection e₀).prodMk measurable_norm
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × ℝ → E := fun p ↦ ζ_bar + p.2 • L_K p.1.1
  have hΦ : Measurable Φ :=
    (continuous_const.add (continuous_snd.smul
      (L_K.continuous.comp (continuous_subtype_val.comp continuous_fst)))).measurable
  let T : Set (sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × ℝ) :=
    {p | 0 ≤ p.2 ∧ Φ p ∈ {ξ : E | g u ξ ≤ 0}}
  have hT_meas : MeasurableSet T :=
    (measurableSet_Ici.preimage measurable_snd).inter (h_meas.preimage hΦ)
  have hpre : (fun x : EuclideanSpace ℝ (Fin K) ↦ ζ_bar + L_K x) ⁻¹' {ξ : E | g u ξ ≤ 0} =
      Ψ ⁻¹' T := by
    ext x
    change g u (ζ_bar + L_K x) ≤ 0 ↔ 0 ≤ ‖x‖ ∧ g u (ζ_bar + ‖x‖ • L_K (sphereDirection e₀ x).1) ≤ 0
    rw [← map_smul, norm_smul_sphereDirection]; exact ⟨fun h ↦ ⟨norm_nonneg x, h⟩, And.right⟩
  have hpolar : (stdGaussian (EuclideanSpace ℝ (Fin K))).map Ψ =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin K))).prod (chiMeasure K 1) := by
    simpa [Ψ, hfin] using stdGaussian_map_sphereDirection_prod_norm e₀
  rw [probFunc_def, map_measureReal_apply (by fun_prop) h_meas, hpre,
    ← map_measureReal_apply hΨ hT_meas, hpolar,
    measureReal_eq_integral_indicator_const _ hT_meas,
    integral_prod _ ((integrable_const (1 : ℝ)).indicator hT_meas)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
  have hv_meas : MeasurableSet {r : ℝ | 0 ≤ r ∧ g u (ζ_bar + r • L_K v.1) ≤ 0} :=
    hT_meas.preimage measurable_prodMk_left
  have h_ind : (fun r : ℝ ↦ T.indicator (fun _ ↦ (1 : ℝ)) (v, r)) =
      {r : ℝ | 0 ≤ r ∧ g u (ζ_bar + r • L_K v.1) ≤ 0}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext r; by_cases hr : 0 ≤ r ∧ g u (ζ_bar + r • L_K v.1) ≤ 0 <;> simp [T, Φ, hr]
  rw [h_ind, ← measureReal_eq_integral_indicator_const _ hv_meas]

/-- **Convex simplification of finite-dimensional SRD.** When `1 ≤ K`, `g u` is convex, and
`g u ζ_bar ≤ 0`, the Gaussian sublevel probability equals the spherical expectation of
`extendedChiCDF K (srdRayLength g ζ_bar L_K u v)`. -/
theorem probFunc_gaussian_eq_integral_extendedChiCDF {K : ℕ} (hK : 1 ≤ K) (g : U → E → ℝ)
    (ζ_bar : E) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U)
    (h_meas : MeasurableSet {ξ : E | g u ξ ≤ 0}) (h_conv : ConvexOn ℝ univ (g u))
    (h_center : g u ζ_bar ≤ 0) :
    probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun x ↦ ζ_bar + L_K x)) u =
      ∫ v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1,
        extendedChiCDF K (srdRayLength g ζ_bar L_K u v)
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) := by
  rw [probFunc_gaussian_eq_integral_sphere hK g ζ_bar L_K u h_meas]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
  rw [measureReal_chiMeasure_ordConnected_of_zero_mem hK
      (convex_raySublevel h_conv ζ_bar (L_K v.1)).ordConnected
      (fun _ hr ↦ hr.1) ⟨le_rfl, by simpa using h_center⟩,
    ray_setOf_toReal_eq (g u) ζ_bar (L_K v.1), ← srdRayLength_def]

/-- Strict-interior specialization of `probFunc_gaussian_eq_integral_extendedChiCDF` when
`g u ζ_bar < 0`. -/
theorem probFunc_gaussian_eq_integral_extendedChiCDF_of_neg {K : ℕ} (hK : 1 ≤ K) (g : U → E → ℝ)
    (ζ_bar : E) (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U)
    (h_meas : MeasurableSet {ξ : E | g u ξ ≤ 0}) (h_conv : ConvexOn ℝ univ (g u))
    (h_center : g u ζ_bar < 0) :
    probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun x ↦ ζ_bar + L_K x)) u =
      ∫ v : sphere (0 : EuclideanSpace ℝ (Fin K)) 1,
        extendedChiCDF K (srdRayLength g ζ_bar L_K u v)
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) :=
  probFunc_gaussian_eq_integral_extendedChiCDF hK g ζ_bar L_K u h_meas h_conv h_center.le

/-- **Symmetry median bound for convex sublevel sets.** If `g u` is convex, `{ξ | g u ξ ≤ 0}` is
measurable, and the Gaussian sublevel probability strictly exceeds `1 / 2`, then `g u ζ_bar ≤ 0`. -/
theorem nonpos_mean_of_half_lt_probFunc {K : ℕ} (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U) (h_meas : MeasurableSet {ξ : E | g u ξ ≤ 0})
    (h_conv : ConvexOn ℝ univ (g u)) (h_prob : 1 / 2 < probFunc g
      ((stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun x ↦ ζ_bar + L_K x)) u) :
    g u ζ_bar ≤ 0 := by
  by_contra h_pos; push Not at h_pos
  let μ := stdGaussian (EuclideanSpace ℝ (Fin K))
  let A : Set (EuclideanSpace ℝ (Fin K)) := {x | g u (ζ_bar + L_K x) ≤ 0}
  have hA_meas : MeasurableSet A := h_meas.preimage (by fun_prop)
  have hneg_map : μ.map Neg.neg = μ :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin K)))
  have hdisj : Disjoint A (Neg.neg ⁻¹' A) := Set.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    have hmid : (2⁻¹ : ℝ) • (ζ_bar + L_K x) + (2⁻¹ : ℝ) • (ζ_bar + L_K (-x)) = ζ_bar := by
      rw [map_neg, smul_add, smul_add, smul_neg,
        show (2⁻¹ : ℝ) • ζ_bar + (2⁻¹ : ℝ) • L_K x + ((2⁻¹ : ℝ) • ζ_bar + -((2⁻¹ : ℝ) • L_K x)) =
          ((2⁻¹ : ℝ) + 2⁻¹) • ζ_bar by rw [add_smul]; abel]
      norm_num
    have hle := h_conv.2 (mem_univ (ζ_bar + L_K x)) (mem_univ (ζ_bar + L_K (-x)))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    rw [hmid] at hle; simp only [smul_eq_mul] at hle
    have hx₁' : g u (ζ_bar + L_K x) ≤ 0 := hx₁
    have hx₂' : g u (ζ_bar + L_K (-x)) ≤ 0 := hx₂
    linarith
  have hprob_eq : probFunc g (μ.map (fun x ↦ ζ_bar + L_K x)) u = μ.real A :=
    map_measureReal_apply (by fun_prop) h_meas
  have hneg_eq : μ.real (Neg.neg ⁻¹' A) = μ.real A := by
    rw [← map_measureReal_apply measurable_neg hA_meas, hneg_map]
  have hsum : μ.real A + μ.real (Neg.neg ⁻¹' A) ≤ 1 := by
    rw [← measureReal_union hdisj (hA_meas.preimage measurable_neg)]; exact measureReal_le_one
  linarith

/-- **Slater and Gaussian-median strict interiority.** If `g u` is convex and continuous, `L_K` is
surjective, the Gaussian sublevel probability strictly exceeds `1 / 2`, and there exists a Slater
point `z` with `g u z < 0`, then `g u ζ_bar < 0`. -/
theorem neg_mean_of_half_lt_probFunc {K : ℕ} (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U) (h_conv : ConvexOn ℝ univ (g u))
    (h_cont : Continuous (g u)) (h_surj : Function.Surjective L_K)
    (h_prob : 1 / 2 < probFunc g
      ((stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun x ↦ ζ_bar + L_K x)) u)
    (h_slater : ∃ z : E, g u z < 0) : g u ζ_bar < 0 := by
  by_contra h_nonneg; push Not at h_nonneg
  obtain ⟨z, hz⟩ := h_slater
  let U_neg : Set E := {ξ : E | g u ξ < 0}
  have hU_conv : Convex ℝ U_neg := by
    rintro x hx y hy a b ha hb hab
    have hle := h_conv.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hle; change g u (a • x + b • y) < 0
    rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; have hy' : g u y < 0 := hy; linarith
    · have hx' : g u x < 0 := hx
      linarith [mul_neg_of_pos_of_neg ha' hx', mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy)]
  obtain ⟨f, hf_sep⟩ := geometric_hahn_banach_open_point hU_conv
    (isOpen_lt h_cont continuous_const) (not_lt.2 h_nonneg)
  have hf_sublevel : ∀ ξ : E, g u ξ ≤ 0 → f ξ ≤ f ζ_bar := fun ξ hξ ↦ by
    by_contra hlt; push Not at hlt
    let t : ℝ := min (2⁻¹ : ℝ) ((f ξ - f ζ_bar) / (2 * (|f ξ - f z| + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by positivity))
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hmem : t • z + (1 - t) • ξ ∈ U_neg := by
      have hle := h_conv.2 (mem_univ z) (mem_univ ξ) ht_pos.le (sub_nonneg.2 ht_lt1.le) (by ring)
      simp only [smul_eq_mul] at hle; change g u (t • z + (1 - t) • ξ) < 0
      linarith [mul_neg_of_pos_of_neg ht_pos hz,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht_lt1.le) hξ]
    have hsep := hf_sep _ hmem; simp only [map_add, map_smul, smul_eq_mul] at hsep
    have ht_le : t * |f ξ - f z| ≤ (f ξ - f ζ_bar) / 2 := by
      have hden : 0 < 2 * (|f ξ - f z| + 1) := by positivity
      calc t * |f ξ - f z|
          ≤ (f ξ - f ζ_bar) / (2 * (|f ξ - f z| + 1)) * |f ξ - f z| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        _ ≤ (f ξ - f ζ_bar) / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hden two_pos]
            nlinarith [sub_pos.2 hlt, abs_nonneg (f ξ - f z)]
    nlinarith [le_abs_self (f ξ - f z)]
  obtain ⟨x₀, hx₀⟩ := h_surj (z - ζ_bar)
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin K)) := f.comp L_K
  have hℓ_x₀ : ℓ x₀ < 0 := by
    have hfz : f z < f ζ_bar := hf_sep z hz; change f (L_K x₀) < 0; rw [hx₀, map_sub]; linarith
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by simp [h0] at hℓ_x₀
  let v : ℝ≥0 := (‖ℓ‖ ^ 2).toNNReal
  have hv_ne : v ≠ 0 := (Real.toNNReal_pos.2 (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hℓ_ne))).ne'
  let μ := stdGaussian (EuclideanSpace ℝ (Fin K))
  have hmap_ℓ : μ.map ℓ = gaussianReal 0 v := by
    have hm := IsGaussian.map_eq_gaussianReal (μ := μ) ℓ
    rwa [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at hm
  have hhalf : μ.real {x | ℓ x ≤ 0} = 1 / 2 := by
    have hcdf : cdf (μ.map ℓ) 0 = 1 / 2 := hmap_ℓ ▸ cdf_gaussianReal_self 0 hv_ne
    rwa [Measure.cdf_map μ ℓ ℓ.continuous.measurable.aemeasurable] at hcdf
  have hsub : (fun x ↦ ζ_bar + L_K x) ⁻¹' {ξ : E | g u ξ ≤ 0} ⊆ {x | ℓ x ≤ 0} := fun x hx ↦ by
    have hfx := hf_sublevel (ζ_bar + L_K x) hx; rw [map_add] at hfx; change f (L_K x) ≤ 0; linarith
  have hle : probFunc g (μ.map (fun x ↦ ζ_bar + L_K x)) u ≤ 1 / 2 := by
    rw [probFunc_def, map_measureReal_apply (by fun_prop)
      (isClosed_le h_cont continuous_const).measurableSet, ← hhalf]
    exact measureReal_mono hsub
  linarith

/-- **Unbiasedness of `srdEstimator`.** When `1 ≤ N`, `1 ≤ K`, `g u` is convex with `g u ζ_bar ≤ 0`
and measurable sublevel set `{ξ | g u ξ ≤ 0}`, and each sample `v i` has marginal law
`uniformSphereMeasure (EuclideanSpace ℝ (Fin K))`, the expectation of `srdEstimator` equals
`probFunc`. -/
theorem integral_srdEstimator_eq_probFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (g : U → E → ℝ) (ζ_bar : E)
    (L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] E) (u : U) (h_conv : ConvexOn ℝ univ (g u))
    (h_center : g u ζ_bar ≤ 0) (h_meas : MeasurableSet {ξ : E | g u ξ ≤ 0})
    {v : Fin N → Ω → sphere (0 : EuclideanSpace ℝ (Fin K)) 1}
    (hv : ∀ i : Fin N, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin K))) P) :
    ∫ ω, srdEstimator g ζ_bar L_K N (fun i ↦ v i ω) u ∂P =
      probFunc g ((stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun x ↦ ζ_bar + L_K x)) u := by
  have := nontrivial_euclideanSpace_of_one_le hK
  have : IsProbabilityMeasure (chiMeasure K 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg K) one_pos
  let T : Set (sphere (0 : EuclideanSpace ℝ (Fin K)) 1 × ℝ) :=
    {p | 0 ≤ p.2 ∧ g u (ζ_bar + p.2 • L_K p.1.1) ≤ 0}
  have hT : MeasurableSet T :=
    (measurableSet_Ici.preimage measurable_snd).inter (h_meas.preimage
      (continuous_const.add (continuous_snd.smul
        (L_K.continuous.comp (continuous_subtype_val.comp continuous_fst)))).measurable)
  let ψ : sphere (0 : EuclideanSpace ℝ (Fin K)) 1 → ℝ :=
    fun w ↦ extendedChiCDF K (srdRayLength g ζ_bar L_K u w)
  have hψ_eq : ψ = fun w ↦ ∫ r : ℝ, T.indicator (fun _ ↦ (1 : ℝ)) (w, r) ∂(chiMeasure K 1) := by
    ext w
    have hw_meas : MeasurableSet {r : ℝ | 0 ≤ r ∧ g u (ζ_bar + r • L_K w.1) ≤ 0} :=
      hT.preimage measurable_prodMk_left
    have h_ind : (fun r : ℝ ↦ T.indicator (fun _ ↦ (1 : ℝ)) (w, r)) =
        {r : ℝ | 0 ≤ r ∧ g u (ζ_bar + r • L_K w.1) ≤ 0}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext r; by_cases hr : 0 ≤ r ∧ g u (ζ_bar + r • L_K w.1) ≤ 0 <;> simp [T, hr]
    rw [h_ind, ← measureReal_eq_integral_indicator_const _ hw_meas,
      measureReal_chiMeasure_ordConnected_of_zero_mem hK
        (convex_raySublevel h_conv ζ_bar (L_K w.1)).ordConnected
        (fun _ hr ↦ hr.1) ⟨le_rfl, by simpa using h_center⟩,
      ray_setOf_toReal_eq (g u) ζ_bar (L_K w.1), ← srdRayLength_def]
  have hψ_meas : Measurable ψ := hψ_eq ▸
    ((measurable_const : Measurable fun _ ↦ (1 : ℝ)).indicator
      hT).stronglyMeasurable.integral_prod_right'.measurable
  simp only [srdEstimator_def]
  rw [integral_sampleMean_eq hN hψ_meas (fun _ ↦ extendedChiCDF_nonneg K _)
    (fun _ ↦ extendedChiCDF_le_one K _) hv,
    probFunc_gaussian_eq_integral_extendedChiCDF hK g ζ_bar L_K u h_meas h_conv h_center]

end FiniteDimSRD

/-! ### 3. Karhunen–Loève Truncation-Tail Bridge on Separable Hilbert Spaces -/

section KarhunenLoeveDefs

variable {Ω H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Continuous linear map `L_K : EuclideanSpace ℝ (Fin K) →L[ℝ] H` sending `x` to the truncated
expansion `∑ k : Fin K, x.ofLp k • ϕ k`. -/
noncomputable def klSubspaceMap (ϕ : ℕ → H) (K : ℕ) : EuclideanSpace ℝ (Fin K) →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ k : Fin K, x.ofLp k • ϕ k
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_smul, Finset.smul_sum] }

theorem klSubspaceMap_def (ϕ : ℕ → H) (K : ℕ) :
    klSubspaceMap ϕ K = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ∑ k : Fin K, x.ofLp k • ϕ k
        map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [mul_smul, Finset.smul_sum] } := by rfl

@[simp, grind =] theorem klSubspaceMap_apply (ϕ : ℕ → H) (K : ℕ) (x : EuclideanSpace ℝ (Fin K)) :
    klSubspaceMap ϕ K x = ∑ k : Fin K, x.ofLp k • ϕ k := by rfl

/-- Truncated `K`-mode Karhunen–Loève sum `ξ_K(ω) = ∑ k : Fin K, ξ_seq k ω • ϕ k`. -/
noncomputable def klTruncatedSum (ϕ : ℕ → H) (ξ_seq : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : H :=
  ∑ k : Fin K, ξ_seq k ω • ϕ k

theorem klTruncatedSum_def (ϕ : ℕ → H) (ξ_seq : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) :
    klTruncatedSum ϕ ξ_seq K ω = ∑ k : Fin K, ξ_seq k ω • ϕ k := by rfl

/-- Karhunen–Loève remainder series `ξ_R(ω) = ∑' k : ℕ, ξ_seq (K + k) ω • ϕ (K + k)`. -/
noncomputable def klTailSum (ϕ : ℕ → H) (ξ_seq : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : H :=
  ∑' k : ℕ, ξ_seq (K + k) ω • ϕ (K + k)

theorem klTailSum_def (ϕ : ℕ → H) (ξ_seq : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) :
    klTailSum ϕ ξ_seq K ω = ∑' k : ℕ, ξ_seq (K + k) ω • ϕ (K + k) := by rfl

end KarhunenLoeveDefs

section KarhunenLoeveOrthogonal

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

private lemma summable_smul_iff_summable_sq {ψ : ℕ → H}
    (horth : Pairwise fun i j ↦ ⟪ψ i, ψ j⟫_ℝ = 0) (a : ℕ → ℝ) :
    Summable (fun k : ℕ ↦ a k • ψ k) ↔ Summable (fun k : ℕ ↦ a k ^ 2 * ‖ψ k‖ ^ 2) := by
  have hnorm_sq (t : Finset ℕ) : ‖∑ k ∈ t, a k • ψ k‖ ^ 2 = ∑ k ∈ t, a k ^ 2 * ‖ψ k‖ ^ 2 := by
    rw [norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ) fun i _ j _ hij ↦ by
      dsimp only
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth hij, mul_zero, mul_zero]]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [summable_iff_vanishing_norm, summable_iff_vanishing_norm]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨s₀, hs₀⟩ := h (√ε) (Real.sqrt_pos.2 hε)
    refine ⟨s₀, fun t ht ↦ ?_⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity), ← hnorm_sq t]
    exact (pow_lt_pow_left₀ (hs₀ t ht) (norm_nonneg _) two_ne_zero).trans_eq (Real.sq_sqrt hε.le)
  · obtain ⟨s₀, hs₀⟩ := h (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s₀, fun t ht ↦ ?_⟩
    have hlt := hs₀ t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity), ← hnorm_sq t] at hlt
    nlinarith [norm_nonneg (∑ k ∈ t, a k • ψ k)]

/-- **Almost-sure summability of orthogonal Gaussian Karhunen–Loève series.** For pairwise
orthogonal modes `ϕ : ℕ → H` with `Summable (fun k ↦ ‖ϕ k‖ ^ 2)` and standard Gaussian scalar
variables `ξ_seq : ℕ → Ω → ℝ`, `fun k ↦ ξ_seq k ω • ϕ k` is unconditionally summable in `H` for
`P`-almost every `ω`. -/
theorem ae_summable_klSeries {P : Measure Ω} {ϕ : ℕ → H}
    (h_ortho : Pairwise fun i j ↦ ⟪ϕ i, ϕ j⟫_ℝ = 0) (h_sum : Summable fun k : ℕ ↦ ‖ϕ k‖ ^ 2)
    {ξ_seq : ℕ → Ω → ℝ} (h_law : ∀ k : ℕ, HasLaw (ξ_seq k) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ ξ_seq k ω • ϕ k := by
  have : IsProbabilityMeasure P := (h_law 0).isProbabilityMeasure
  let f : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal ((ξ_seq k ω) ^ 2 * ‖ϕ k‖ ^ 2)
  have hf_meas (k : ℕ) : AEMeasurable (f k) P :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).mul_const _)).comp_aemeasurable
      (h_law k).aemeasurable
  let C : ℝ := ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)
  have hC_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (2 : ℝ≥0) (μ := 0) (v := 1)).integrable_norm_pow (by norm_num)
  have hlint_k (k : ℕ) : ∫⁻ ω, f k ω ∂P = ENNReal.ofReal (C * ‖ϕ k‖ ^ 2) := by
    have hmap := lintegral_map'
      (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).mul_const (‖ϕ k‖ ^ 2))
        |>.aemeasurable) (h_law k).aemeasurable
    dsimp only [Function.comp_apply, id_eq] at hmap; dsimp only [f]
    rw [← hmap, (h_law k).map_eq, ← ofReal_integral_eq_lintegral_ofReal (hC_int.mul_const _)
      (ae_of_all _ fun _ ↦ by positivity), integral_mul_const]
  have htsum_lt : ∫⁻ ω, (∑' k : ℕ, f k ω) ∂P < ⊤ := by
    rw [lintegral_tsum hf_meas]; simp_rw [hlint_k]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (integral_nonneg fun x ↦ sq_nonneg x) (sq_nonneg _))
      (h_sum.mul_left C)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hf_meas) htsum_lt.ne] with ω hω
  exact (summable_smul_iff_summable_sq h_ortho _).2
    ((ENNReal.summable_toReal hω.ne).congr fun _ ↦ ENNReal.toReal_ofReal (by positivity))

/-- **Almost-sure Karhunen–Loève truncation-tail decomposition.** Under the hypotheses of
`ae_summable_klSeries`, `ξ_bar + ∑' k, ξ_seq k ω • ϕ k = ξ_bar + klTruncatedSum ϕ ξ_seq K ω +
klTailSum ϕ ξ_seq K ω` holds `P`-almost surely. -/
theorem ae_klSeries_eq_add {P : Measure Ω} (ξ_bar : H) {ϕ : ℕ → H}
    (h_ortho : Pairwise fun i j ↦ ⟪ϕ i, ϕ j⟫_ℝ = 0) (h_sum : Summable fun k : ℕ ↦ ‖ϕ k‖ ^ 2)
    {ξ_seq : ℕ → Ω → ℝ} (h_law : ∀ k : ℕ, HasLaw (ξ_seq k) (gaussianReal 0 1) P) (K : ℕ) :
    ∀ᵐ ω ∂P, ξ_bar + (∑' k : ℕ, ξ_seq k ω • ϕ k) =
      ξ_bar + klTruncatedSum ϕ ξ_seq K ω + klTailSum ϕ ξ_seq K ω := by
  filter_upwards [ae_summable_klSeries h_ortho h_sum h_law] with ω hω
  rw [add_assoc]; congr 1
  rw [← hω.sum_add_tsum_nat_add K, ← Fin.sum_univ_eq_sum_range, klTruncatedSum_def, klTailSum_def]
  exact congrArg _ (tsum_congr fun k ↦ by rw [add_comm])

end KarhunenLoeveOrthogonal

section KarhunenLoeveBridge

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

private lemma exists_measurable_klSeq {P : Measure Ω} {ξ_seq : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ξ_seq P) (h_law : ∀ k : ℕ, HasLaw (ξ_seq k) (gaussianReal 0 1) P) :
    ∃ ξ' : ℕ → Ω → ℝ, (∀ k, Measurable (ξ' k)) ∧ (∀ᵐ ω ∂P, ∀ k, ξ' k ω = ξ_seq k ω) ∧
      iIndepFun ξ' P ∧ ∀ k, HasLaw (ξ' k) (gaussianReal 0 1) P := by
  let ξ' : ℕ → Ω → ℝ := fun k ↦ (h_law k).aemeasurable.mk (ξ_seq k)
  refine ⟨ξ', fun k ↦ (h_law k).aemeasurable.measurable_mk,
    ae_all_iff.2 fun k ↦ (h_law k).aemeasurable.ae_eq_mk.symm,
    h_indep.congr fun k ↦ (h_law k).aemeasurable.ae_eq_mk, fun k ↦
      ⟨(h_law k).aemeasurable.measurable_mk.aemeasurable,
        (Measure.map_congr (h_law k).aemeasurable.ae_eq_mk.symm).trans (h_law k).map_eq⟩⟩

private lemma indepFun_klCoeffVec_klTailSum {P : Measure Ω} (ϕ : ℕ → H) {ξ_seq : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ξ_seq P) (h_law : ∀ k : ℕ, HasLaw (ξ_seq k) (gaussianReal 0 1) P)
    (K : ℕ) :
    IndepFun (fun ω ↦ WithLp.toLp 2 (fun k : Fin K ↦ ξ_seq k ω)) (klTailSum ϕ ξ_seq K) P := by
  obtain ⟨ξ', hξ'_meas, hae_all, hind', -⟩ := exists_measurable_klSeq h_indep h_law
  have hset := hind'.indepFun_set (Iio K) (Ici K) (Iio_disjoint_Ici le_rfl) hξ'_meas
  have hcomp := hset.comp
    (φ := fun (z : Iio K → ℝ) ↦ WithLp.toLp 2 (fun k : Fin K ↦ z ⟨k, k.isLt⟩))
    (ψ := fun (z : Ici K → ℝ) ↦ ∑' k : ℕ, z ⟨K + k, Nat.le_add_right K k⟩ • ϕ (K + k))
    (by fun_prop) (Measurable.tsum fun k ↦ by fun_prop)
  exact hcomp.congr (hae_all.mono fun ω hω ↦ by ext k; exact hω k)
    (hae_all.mono fun ω hω ↦ by simp [klTailSum_def, hω])

/-- **Independence of `klTruncatedSum` and `klTailSum`.** For independent standard Gaussian
coordinates `ξ_seq`, the truncated `K`-mode sum and the tail series are independent under `P`. -/
theorem indepFun_klTruncatedSum_klTailSum {P : Measure Ω} (ϕ : ℕ → H) {ξ_seq : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ξ_seq P) (h_law : ∀ k : ℕ, HasLaw (ξ_seq k) (gaussianReal 0 1) P)
    (K : ℕ) : IndepFun (klTruncatedSum ϕ ξ_seq K) (klTailSum ϕ ξ_seq K) P :=
  ((indepFun_klCoeffVec_klTailSum ϕ h_indep h_law K).comp
    (klSubspaceMap ϕ K).continuous.measurable measurable_id).congr
    (ae_of_all _ fun ω ↦ by simp [klTruncatedSum_def]) (ae_of_all _ fun _ ↦ rfl)

/-- **Gaussianity of the Karhunen–Loève remainder law.** Under the hypotheses of
`ae_summable_klSeries` with mutually independent `ξ_seq`, the remainder pushforward measure
`P.map (klTailSum ϕ ξ_seq K)` is a Gaussian Borel probability measure on `H`. -/
theorem isGaussian_map_klTailSum {P : Measure Ω} {ϕ : ℕ → H}
    (h_ortho : Pairwise fun i j ↦ ⟪ϕ i, ϕ j⟫_ℝ = 0) (h_sum : Summable fun k : ℕ ↦ ‖ϕ k‖ ^ 2)
    {ξ_seq : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ_seq P)
    (h_law : ∀ k : ℕ, HasLaw (ξ_seq k) (gaussianReal 0 1) P) (K : ℕ) :
    IsGaussian (P.map (klTailSum ϕ ξ_seq K)) := by
  have : IsProbabilityMeasure P := (h_law 0).isProbabilityMeasure
  obtain ⟨ξ', hξ'_meas, hae_all, hind', hlaw'⟩ := exists_measurable_klSeq h_indep h_law
  rw [show P.map (klTailSum ϕ ξ_seq K) = P.map (klTailSum ϕ ξ' K) from
    Measure.map_congr (hae_all.mono fun ω hω ↦ by simp [klTailSum_def, hω])]
  have htail_meas : Measurable (klTailSum ϕ ξ' K) :=
    Measurable.tsum fun k ↦
      (continuous_id.smul continuous_const).measurable.comp (hξ'_meas (K + k))
  let opTerm : ℕ → H →L[ℝ] H := fun k ↦ (innerSL ℝ (ϕ (K + k))).smulRight (ϕ (K + k))
  have hop_sum : Summable opTerm := .of_norm_bounded
    ((summable_nat_add_iff K).2 h_sum |>.congr fun k ↦ by rw [add_comm]) fun k ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
        dsimp only [opTerm, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
        rw [norm_smul, Real.norm_eq_abs]
        calc |⟪ϕ (K + k), x⟫_ℝ| * ‖ϕ (K + k)‖
            ≤ (‖ϕ (K + k)‖ * ‖x‖) * ‖ϕ (K + k)‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖ϕ (K + k)‖ ^ 2 * ‖x‖ := by ring
  obtain ⟨C_R, hop_has⟩ := hop_sum
  let B : H →L[ℝ] H →L[ℝ] ℝ := (InnerProductSpace.toDualMap ℝ H).toContinuousLinearMap.comp C_R
  have hB_apply (x y : H) : B x y = ∑' k : ℕ, ⟪ϕ (K + k), x⟫_ℝ * ⟪ϕ (K + k), y⟫_ℝ := by
    have h1 := (innerSL ℝ y).hasSum ((ContinuousLinearMap.apply ℝ H x).hasSum hop_has)
    have hhas : HasSum (fun k : ℕ ↦ ⟪opTerm k x, y⟫_ℝ) ⟪C_R x, y⟫_ℝ := by
      rw [real_inner_comm y (C_R x)]
      exact h1.congr_fun fun k ↦ real_inner_comm y (opTerm k x)
    change ⟪C_R x, y⟫_ℝ = _; rw [← hhas.tsum_eq]
    exact tsum_congr fun k ↦ by simp [opTerm, inner_smul_left]
  have hB_psd : B.toBilinForm.IsPosSemidef :=
    ⟨⟨fun x y ↦ by
        change B x y = B y x; rw [hB_apply, hB_apply]; exact tsum_congr fun _ ↦ mul_comm _ _⟩,
      ⟨fun x ↦ by change 0 ≤ B x x; rw [hB_apply]; exact tsum_nonneg fun _ ↦ mul_self_nonneg _⟩⟩
  refine isGaussian_iff_gaussian_charFun.2 ⟨0, B, hB_psd, fun t ↦ ?_⟩
  rw [charFun_apply, integral_map htail_meas.aemeasurable (by fun_prop)]
  let S_N : ℕ → Ω → H := fun N ω ↦ ∑ k ∈ Finset.range N, ξ' (K + k) ω • ϕ (K + k)
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ Complex.exp ((⟪S_N N ω, t⟫_ℝ : ℂ) * Complex.I))
      atTop (𝓝 (Complex.exp ((⟪klTailSum ϕ ξ' K ω, t⟫_ℝ : ℂ) * Complex.I))) := by
    filter_upwards [ae_summable_klSeries h_ortho h_sum hlaw'] with ω hω
    have htail_sum : Summable (fun k : ℕ ↦ ξ' (K + k) ω • ϕ (K + k)) :=
      ((summable_nat_add_iff K).2 hω).congr fun k ↦ by rw [add_comm]
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).tendsto _).comp htail_sum.hasSum.tendsto_sum_nat
  have hdom : Tendsto (fun N : ℕ ↦ ∫ ω, Complex.exp ((⟪S_N N ω, t⟫_ℝ : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp ((⟪klTailSum ϕ ξ' K ω, t⟫_ℝ : ℂ) * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun N ↦ ?_)
      (integrable_const 1) (fun _ ↦ ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      hae_lim
    have hSN_meas : Measurable (S_N N) := Finset.measurable_sum _ fun k _ ↦
      (continuous_id.smul continuous_const).measurable.comp (hξ'_meas (K + k))
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).measurable.comp hSN_meas).aestronglyMeasurable
  have hN_eq (N : ℕ) : ∫ ω, Complex.exp ((⟪S_N N ω, t⟫_ℝ : ℂ) * Complex.I) ∂P =
      Complex.exp (- (((∑ k ∈ Finset.range N, ⟪ϕ (K + k), t⟫_ℝ ^ 2 : ℝ) : ℂ) / 2)) := by
    have hind_sub : iIndepFun (fun (k : Fin N) (ω : Ω) ↦ ξ' (K + k.1) ω) P :=
      hind'.precomp (g := fun k : Fin N ↦ K + k.1) (fun i j h ↦ Fin.ext (Nat.add_left_cancel h))
    have hind_N : iIndepFun
        (fun (k : Fin N) (ω : Ω) ↦
          Complex.exp (((ξ' (K + k.1) ω * ⟪ϕ (K + k.1), t⟫_ℝ : ℝ) : ℂ) * Complex.I)) P :=
      hind_sub.comp (fun (k : Fin N) (u : ℝ) ↦
        Complex.exp (((u * ⟪ϕ (K + k.1), t⟫_ℝ : ℝ) : ℂ) * Complex.I)) (fun _ ↦ by fun_prop)
    have hpt (ω : Ω) : Complex.exp ((⟪S_N N ω, t⟫_ℝ : ℂ) * Complex.I) =
        ∏ k : Fin N,
          Complex.exp (((ξ' (K + k.1) ω * ⟪ϕ (K + k.1), t⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      simp only [S_N, sum_inner, inner_smul_left, RCLike.conj_to_real]
      rw [← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    simp_rw [hpt]
    rw [hind_N.integral_fun_prod_eq_prod_integral fun k ↦
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
          continuous_const)).measurable.comp (hξ'_meas (K + k.1))).aestronglyMeasurable]
    have hfac (k : Fin N) :
        ∫ ω, Complex.exp (((ξ' (K + k.1) ω * ⟪ϕ (K + k.1), t⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂P =
          Complex.exp (- (((⟪ϕ (K + k.1), t⟫_ℝ ^ 2 : ℝ) : ℂ) / 2)) := by
      have hcf : ∫ ω,
          Complex.exp (((ξ' (K + k.1) ω * ⟪ϕ (K + k.1), t⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂P =
          charFun (P.map (ξ' (K + k.1))) ⟪ϕ (K + k.1), t⟫_ℝ := by
        rw [charFun_apply_real, integral_map (hξ'_meas (K + k.1)).aemeasurable (by fun_prop)]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring_nf)
      rw [hcf, (hlaw' (K + k.1)).map_eq, charFun_gaussianReal]; congr 1; simp
    simp_rw [hfac]; rw [← Complex.exp_sum, ← Fin.sum_univ_eq_sum_range]; congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, Complex.ofReal_sum]
  simp_rw [hN_eq] at hdom
  have hsum_t : Summable (fun k : ℕ ↦ ⟪ϕ (K + k), t⟫_ℝ ^ 2) := .of_norm_bounded
    (((summable_nat_add_iff K).2 h_sum |>.congr fun k ↦ by rw [add_comm]).mul_right (‖t‖ ^ 2))
    fun k ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs ⟪ϕ (K + k), t⟫_ℝ, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hlim2 : Tendsto
      (fun N : ℕ ↦ Complex.exp (- (((∑ k ∈ Finset.range N, ⟪ϕ (K + k), t⟫_ℝ ^ 2 : ℝ) : ℂ) / 2)))
      atTop (𝓝 (Complex.exp (⟪t, (0 : H)⟫_ℝ * Complex.I - B t t / 2))) := by
    have hBt : B t t = ∑' k : ℕ, ⟪ϕ (K + k), t⟫_ℝ ^ 2 :=
      (hB_apply t t).trans (tsum_congr fun _ ↦ (sq _).symm)
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hBt]
    exact ((Complex.continuous_exp.comp
      (continuous_neg.comp (Complex.continuous_ofReal.div_const 2))).tendsto _).comp
      hsum_t.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hdom hlim2

/-- **Karhunen–Loève joint-law decomposition for hybrid infinite-dimensional SRD.** For pairwise
orthogonal `ϕ : ℕ → H` with `Summable (fun k ↦ ‖ϕ k‖ ^ 2)` and independent standard Gaussian
variables `ξ_seq : ℕ → Ω → ℝ`, the law of `ω ↦ ξ_bar + ∑' k, ξ_seq k ω • ϕ k` equals
`((stdGaussian (EuclideanSpace ℝ (Fin K))).prod (P.map (klTailSum ϕ ξ_seq K))).map
  (fun p ↦ ξ_bar + klSubspaceMap ϕ K p.1 + p.2)`. -/
theorem map_klSeries_eq_map_prod {P : Measure Ω} (ξ_bar : H) {ϕ : ℕ → H}
    (h_ortho : Pairwise fun i j ↦ ⟪ϕ i, ϕ j⟫_ℝ = 0) (h_sum : Summable fun k : ℕ ↦ ‖ϕ k‖ ^ 2)
    {ξ_seq : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ_seq P)
    (h_law : ∀ k : ℕ, HasLaw (ξ_seq k) (gaussianReal 0 1) P) (K : ℕ) :
    P.map (fun ω ↦ ξ_bar + ∑' k : ℕ, ξ_seq k ω • ϕ k) =
      ((stdGaussian (EuclideanSpace ℝ (Fin K))).prod (P.map (klTailSum ϕ ξ_seq K))).map
        (fun p ↦ ξ_bar + klSubspaceMap ϕ K p.1 + p.2) := by
  have : IsProbabilityMeasure P := (h_law 0).isProbabilityMeasure
  obtain ⟨ξ', hξ'_meas, hae_all, hind', hlaw'⟩ := exists_measurable_klSeq h_indep h_law
  let vec_K' : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ WithLp.toLp 2 (fun k : Fin K ↦ ξ' k ω)
  have hvec'_meas : Measurable vec_K' := by fun_prop
  have htail'_meas : Measurable (klTailSum ϕ ξ' K) :=
    Measurable.tsum fun k ↦
      (continuous_id.smul continuous_const).measurable.comp (hξ'_meas (K + k))
  have hlaw_vec : HasLaw vec_K' (stdGaussian (EuclideanSpace ℝ (Fin K))) P :=
    (HasLaw.mk (by fun_prop) map_pi_eq_stdGaussian).fun_comp
      ((hind'.precomp Fin.val_injective).hasLaw_pi fun k : Fin K ↦ hlaw' k)
  have hprod : P.map (fun ω ↦ (vec_K' ω, klTailSum ϕ ξ' K ω)) =
      (stdGaussian (EuclideanSpace ℝ (Fin K))).prod (P.map (klTailSum ϕ ξ' K)) := by
    rw [(indepFun_klCoeffVec_klTailSum ϕ hind' hlaw' K).map_prod_eq_prod_map_map
      hvec'_meas.aemeasurable htail'_meas.aemeasurable, hlaw_vec.map_eq]
  have htail_eq : P.map (klTailSum ϕ ξ_seq K) = P.map (klTailSum ϕ ξ' K) :=
    Measure.map_congr (hae_all.mono fun ω hω ↦ by simp [klTailSum_def, hω])
  let F : EuclideanSpace ℝ (Fin K) × H → H := fun p ↦ ξ_bar + klSubspaceMap ϕ K p.1 + p.2
  have hF_meas : Measurable F :=
    ((continuous_const.add ((klSubspaceMap ϕ K).continuous.comp continuous_fst)).add
      continuous_snd).measurable
  rw [htail_eq, ← hprod, Measure.map_map hF_meas (hvec'_meas.prodMk htail'_meas)]
  refine Measure.map_congr ?_
  filter_upwards [ae_klSeries_eq_add ξ_bar h_ortho h_sum h_law K, hae_all] with ω hdecomp hω
  rw [hdecomp]; simp [F, vec_K', klTruncatedSum_def, klTailSum_def, hω]

end KarhunenLoeveBridge

end Papers.arxiv_2603_19907
