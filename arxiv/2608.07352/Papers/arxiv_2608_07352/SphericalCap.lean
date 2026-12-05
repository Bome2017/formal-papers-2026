module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Surface Area Bounds for Spherical Caps

This module proves Lemma `lem:spherical-cap` (Appendix A, `sec:spherical-cap` of
arXiv:2608.07352) together with supporting atomlessness and numerical exponent inequalities used
in Section 3 (`EuclideanLowerBounds`):

* `spherical_cap_uniform_bound`: for every $0 < \tau \le 1$, dimension $d \ge 2$, and nonzero
  direction $v \in \mathbb{R}^d$, the uniform sphere probability of the cap
  $\{u \in \mathbb{S}^{d-1} : \langle u, v \rangle / \|v\| \ge \tau\}$ is at most
  $c_\tau \sqrt{1 / d} (1 - \tau^2)^{d/2}$ with explicit $c_\tau = (\tau \sqrt{\pi(1-\tau^2)})^{-1}$
  for $\tau < 1$.
* `spherical_cap_surface_area_bound` (Lemma `lem:spherical-cap`): normalized $(d-1)$-dimensional
  Hausdorff surface area ratio $\mathrm{vol}_{d-1}(A) / \mathrm{vol}_{d-1}(\mathbb{S}^{d-1})
  \le c_\tau \sqrt{1/d} (1 - \tau^2)^{d/2}$.
* `uniformSphereMeasure_singleton_eq_zero`: in dimension $\ge 2$, every singleton has zero
  uniform sphere measure.
* `two_rpow_02075_le_four_thirds_rpow` and `two_rpow_00156_le_cone_base_rpow`: verified numerical
  exponent inequalities for Theorem `thm:lower-bound-nice-domains`.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_07352

section SphericalCap

/-- Explicit constant `c_τ > 0` for Lemma `lem:spherical-cap`: `1 / (τ * √(π * (1 - τ^2)))` for
`0 < τ < 1`, and `1` for `τ = 1`. -/
noncomputable def sphericalCapConst (τ : ℝ) : ℝ :=
  if τ < 1 then 1 / (τ * Real.sqrt (Real.pi * (1 - τ ^ 2))) else 1

theorem sphericalCapConst_pos {τ : ℝ} (hτ0 : 0 < τ) : 0 < sphericalCapConst τ := by
  dsimp only [sphericalCapConst]
  split_ifs with hlt
  · have hsq : 0 < 1 - τ ^ 2 := by nlinarith
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · exact zero_lt_one

/-- Log-convexity Gamma ratio bound (Appendix A of arXiv:2608.07352): for `a > 0`,
`Γ(a + 1/2) / Γ(a) ≤ √a`. -/
private theorem gamma_add_half_div_gamma_le_sqrt {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) / Real.Gamma a ≤ Real.sqrt a := by
  have hga : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hgah : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hga1 : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hconv := Real.convexOn_log_Gamma.2 (show a ∈ Ioi (0 : ℝ) from ha)
    (show a + 1 ∈ Ioi (0 : ℝ) from by change (0 : ℝ) < a + 1; linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  have hmid : (1 : ℝ) / 2 * a + (1 : ℝ) / 2 * (a + 1) = a + 1 / 2 := by ring
  simp only [Function.comp_apply, smul_eq_mul, hmid] at hconv
  have hlog : Real.log (Real.Gamma (a + 1 / 2) ^ 2) ≤
      Real.log (Real.Gamma a * Real.Gamma (a + 1)) := by
    rw [Real.log_pow, Real.log_mul hga.ne' hga1.ne']
    push_cast
    linarith
  have hsq : Real.Gamma (a + 1 / 2) ^ 2 ≤ Real.Gamma a * Real.Gamma (a + 1) :=
    (Real.log_le_log_iff (sq_pos_of_pos hgah) (mul_pos hga hga1)).mp hlog
  rw [Real.Gamma_add_one ha.ne'] at hsq
  have hdiv_sq : (Real.Gamma (a + 1 / 2) / Real.Gamma a) ^ 2 ≤ a := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hga)]
    nlinarith
  have h1 := Real.sqrt_le_sqrt hdiv_sq
  rwa [Real.sqrt_sq (div_nonneg hgah.le hga.le)] at h1

/-- Core analytic bound for Appendix A (`sec:spherical-cap`): for `d ≥ 2` and `0 < τ ≤ 1`,
with `a = (d - 1) / 2`,
`I_{(1-τ)/2}(a, a) ≤ sphericalCapConst τ * √(1 / d) * (1 - τ^2) ^ (d / 2)`. -/
private theorem regularizedIncompleteBeta_cap_bound {d : ℕ} (hd : 2 ≤ d)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    TauCeti.regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) ((1 - τ) / 2) ≤
      sphericalCapConst τ * Real.sqrt (1 / (d : ℝ)) * (1 - τ ^ 2) ^ ((d : ℝ) / 2) := by
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha : 0 < a := by dsimp only [a]; linarith
  by_cases hτ_eq : τ = 1
  · subst hτ_eq
    have h0 : ((1 : ℝ) - 1) / 2 = 0 := by norm_num
    rw [h0, TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha ha ⟨le_rfl, zero_le_one⟩,
      intervalIntegral.integral_same, zero_div]
    have hpow : (1 - (1 : ℝ) ^ 2) ^ ((d : ℝ) / 2) = 0 := by
      rw [one_pow, sub_self, Real.zero_rpow (by linarith)]
    rw [hpow, mul_zero]
  · have hτlt : τ < 1 := lt_of_le_of_ne hτ1 hτ_eq
    set u : ℝ := (1 - τ) / 2
    have hu0 : 0 < u := by dsimp only [u]; linarith
    have hu_half : u < 1 / 2 := by dsimp only [u]; linarith
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, by linarith⟩
    rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha ha hu_mem]
    -- Bound the interval integral via `1 ≤ (1 - 2 * t) / τ` on `(0, u)` and exact FTC primitive
    -- `F(t) = t ^ a * (1 - t) ^ a / a`.
    let f : ℝ → ℝ := fun t ↦ t ^ (a - 1) * (1 - t) ^ (a - 1)
    let g : ℝ → ℝ := fun t ↦ (1 / τ) * (t ^ (a - 1) * (1 - t) ^ a - t ^ a * (1 - t) ^ (a - 1))
    let F : ℝ → ℝ := fun t ↦ (1 / (τ * a)) * (t ^ a * (1 - t) ^ a)
    have hf_le_g : ∀ t ∈ Ioo 0 u, f t ≤ g t := by
      intro t ⟨ht0, htu⟩
      have h1t : 0 < 1 - t := by linarith
      have h12t : τ ≤ 1 - 2 * t := by dsimp only [u] at htu; linarith
      have hsub : t ^ (a - 1) * (1 - t) ^ a - t ^ a * (1 - t) ^ (a - 1) =
          (1 - 2 * t) * (t ^ (a - 1) * (1 - t) ^ (a - 1)) := by
        have hr1 : (1 - t) ^ a = (1 - t) ^ (a - 1) * (1 - t) := by
          conv_lhs => rw [show a = (a - 1) + 1 by ring]
          exact Real.rpow_add_one h1t.ne' (a - 1)
        have hr2 : t ^ a = t ^ (a - 1) * t := by
          conv_lhs => rw [show a = (a - 1) + 1 by ring]
          exact Real.rpow_add_one ht0.ne' (a - 1)
        rw [hr1, hr2]
        ring
      dsimp only [f, g]
      rw [hsub, ← mul_assoc]
      have hratio : 1 ≤ (1 / τ) * (1 - 2 * t) := by
        rw [one_div_mul_eq_div, one_le_div hτ0]
        exact h12t
      have hpos : 0 ≤ t ^ (a - 1) * (1 - t) ^ (a - 1) := by positivity
      calc
        t ^ (a - 1) * (1 - t) ^ (a - 1) = 1 * (t ^ (a - 1) * (1 - t) ^ (a - 1)) := (one_mul _).symm
        _ ≤ ((1 / τ) * (1 - 2 * t)) * (t ^ (a - 1) * (1 - t) ^ (a - 1)) :=
            mul_le_mul_of_nonneg_right hratio hpos
    have hg_nonneg : ∀ t ∈ Ioo 0 u, 0 ≤ g t := fun t ht ↦ by
      have hf_nn : 0 ≤ f t := by
        dsimp only [f]
        have h1t : 0 ≤ 1 - t := by linarith [ht.2, hu_half]
        exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t _)
      exact hf_nn.trans (hf_le_g t ht)
    have hF_cont : ContinuousOn F (Icc 0 u) := by
      have hc : Continuous F :=
        continuous_const.mul ((continuous_id.rpow_const fun _ ↦ Or.inr ha.le).mul
          ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr ha.le))
      exact hc.continuousOn
    have hF_deriv : ∀ t ∈ Ioo 0 u, HasDerivAt F (g t) t := by
      intro t ⟨ht0, htu⟩
      have hd1 := TauCeti.hasDerivAt_rpow_mul_one_sub_rpow a a (Or.inl ht0.ne')
        (Or.inl (by linarith : t ≠ 1))
      have hd2 := hd1.const_mul (1 / (τ * a))
      convert hd2 using 1
      dsimp only [g]
      field_simp [hτ0.ne', ha.ne']
    have hint_g : ∫ t in (0 : ℝ)..u, g t = F u - F 0 :=
      TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hu0.le hF_cont
        hF_deriv hg_nonneg
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      rw [Real.zero_rpow ha.ne', zero_mul, mul_zero]
    have hFu : F u = (1 - τ ^ 2) ^ a / (τ * a * (2 : ℝ) ^ (2 * a)) := by
      have hu1u : u * (1 - u) = (1 - τ ^ 2) / 4 := by dsimp only [u]; ring
      have h1τ2 : 0 < 1 - τ ^ 2 := by nlinarith
      dsimp only [F]
      rw [← Real.mul_rpow hu0.le (by linarith : 0 ≤ 1 - u), hu1u,
        Real.div_rpow h1τ2.le (by norm_num : (0 : ℝ) ≤ 4)]
      have h4 : (4 : ℝ) ^ a = (2 : ℝ) ^ (2 * a) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      rw [h4]
      rw [one_div_mul_eq_div, div_div, mul_comm ((2 : ℝ) ^ (2 * a))]
    have hint_f_int : IntervalIntegrable f volume 0 u :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha ha ⟨le_rfl, zero_le_one⟩ hu_mem
    have hint_g_int : IntervalIntegrable g volume 0 u := by
      have h1 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha (by linarith : 0 < a + 1)
        ⟨le_rfl, zero_le_one⟩ hu_mem
      have h2 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by linarith : 0 < a + 1) ha
        ⟨le_rfl, zero_le_one⟩ hu_mem
      have hsub_int : IntervalIntegrable (fun t ↦ t ^ (a - 1) * (1 - t) ^ a -
          t ^ a * (1 - t) ^ (a - 1)) volume 0 u := by
        simpa [add_sub_cancel_right] using h1.sub h2
      exact hsub_int.const_mul (1 / τ)
    have hint_le : ∫ t in (0 : ℝ)..u, f t ≤ (1 - τ ^ 2) ^ a / (τ * a * (2 : ℝ) ^ (2 * a)) := by
      have hle_ae : ∀ᵐ t ∂volume, t ∈ Icc (0 : ℝ) u → f t ≤ g t := by
        have hnull : volume ({(0 : ℝ), u} : Set ℝ) = 0 :=
          measure_union_null Real.volume_singleton Real.volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht hmem
        have ht0 : 0 < t := lt_of_le_of_ne hmem.1 (fun h ↦ ht (Or.inl h.symm))
        have htu : t < u := lt_of_le_of_ne hmem.2 (fun h ↦ ht (Or.inr h))
        exact hf_le_g t ⟨ht0, htu⟩
      have hmono := intervalIntegral.integral_mono_ae_restrict hu0.le hint_f_int hint_g_int
        ((ae_restrict_iff' measurableSet_Icc).mpr hle_ae)
      rw [hint_g, hF0, sub_zero, hFu] at hmono
      exact hmono
    -- Express `1 / beta a a` via Legendre duplication.
    have hbeta_pos : 0 < ProbabilityTheory.beta a a := ProbabilityTheory.beta_pos ha ha
    have hdup : ProbabilityTheory.beta (1 / 2) a =
        (2 : ℝ) ^ (2 * a - 1) * ProbabilityTheory.beta a a :=
      ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self a
    have hbeta_half : ProbabilityTheory.beta (1 / 2) a =
        Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) := by
      rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ) a]
    have hga : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hgah : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1τ2 : 0 < 1 - τ ^ 2 := by nlinarith
    have hinv_beta : 1 / ProbabilityTheory.beta a a =
        (2 : ℝ) ^ (2 * a - 1) * Real.Gamma (a + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma a) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * a - 1) := by positivity
      have h1 : ProbabilityTheory.beta a a =
          (Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2)) / (2 : ℝ) ^ (2 * a - 1) := by
        rw [← hbeta_half, hdup]
        field_simp [h2pos.ne']
      rw [h1]
      field_simp [h2pos.ne', hga.ne', hgah.ne', (Real.sqrt_pos.mpr hpi_pos).ne']
    have h2pow : (2 : ℝ) ^ (2 * a - 1) / (2 : ℝ) ^ (2 * a) = 1 / 2 := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hgam := gamma_add_half_div_gamma_le_sqrt ha
    have hstep1 : (∫ t in (0 : ℝ)..u, f t) / ProbabilityTheory.beta a a ≤
        (1 - τ ^ 2) ^ a / (τ * Real.sqrt (4 * Real.pi * a)) := by
      have hdiv := div_le_div_of_nonneg_right hint_le hbeta_pos.le
      have hrhs_eq :
          ((1 - τ ^ 2) ^ a / (τ * a * (2 : ℝ) ^ (2 * a))) / ProbabilityTheory.beta a a =
            (Real.Gamma (a + 1 / 2) / Real.Gamma a) *
              ((1 - τ ^ 2) ^ a / (2 * τ * a * Real.sqrt Real.pi)) := by
        rw [div_eq_mul_one_div _ (ProbabilityTheory.beta a a), hinv_beta]
        have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
        have h2 : (2 : ℝ) ^ (2 * a - 1) = (1 / 2) * (2 : ℝ) ^ (2 * a) := by
          have := h2pow
          field_simp [h2a_pos.ne'] at this ⊢
          linarith
        rw [h2]
        field_simp [hτ0.ne', ha.ne', h2a_pos.ne', hga.ne', (Real.sqrt_pos.mpr hpi_pos).ne']
      rw [hrhs_eq] at hdiv
      have hstep2 :
          (Real.Gamma (a + 1 / 2) / Real.Gamma a) *
              ((1 - τ ^ 2) ^ a / (2 * τ * a * Real.sqrt Real.pi)) ≤
            Real.sqrt a * ((1 - τ ^ 2) ^ a / (2 * τ * a * Real.sqrt Real.pi)) :=
        mul_le_mul_of_nonneg_right hgam (by positivity)
      have hsimp : Real.sqrt a * ((1 - τ ^ 2) ^ a / (2 * τ * a * Real.sqrt Real.pi)) =
          (1 - τ ^ 2) ^ a / (τ * Real.sqrt (4 * Real.pi * a)) := by
        have h4 : Real.sqrt (4 * Real.pi * a) = 2 * Real.sqrt Real.pi * Real.sqrt a := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h4]
        have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
        field_simp [hτ0.ne', ha.ne', (Real.sqrt_pos.mpr hpi_pos).ne', (Real.sqrt_pos.mpr ha).ne']
        nlinarith [hsqa]
      exact hdiv.trans (hstep2.trans hsimp.le)
    -- Use `4 * a = 2 * (d - 1) ≥ d` and `(1 - τ^2)^a = (1 - τ^2)^(d/2) / √(1 - τ^2)`.
    have h4a_ge : (d : ℝ) ≤ 4 * a := by dsimp only [a]; linarith
    have hsqrt_le : Real.sqrt (Real.pi * (d : ℝ)) ≤ Real.sqrt (4 * Real.pi * a) := by
      refine Real.sqrt_le_sqrt ?_
      nlinarith
    have hfinal :
        (1 - τ ^ 2) ^ a / (τ * Real.sqrt (4 * Real.pi * a)) ≤
          sphericalCapConst τ * Real.sqrt (1 / (d : ℝ)) * (1 - τ ^ 2) ^ ((d : ℝ) / 2) := by
      simp only [sphericalCapConst, hτlt, ↓reduceIte]
      have hpow_split : (1 - τ ^ 2) ^ ((d : ℝ) / 2) =
          (1 - τ ^ 2) ^ a * Real.sqrt (1 - τ ^ 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1τ2]
        congr 1
        dsimp only [a]; ring
      have hrhs_eq :
          1 / (τ * Real.sqrt (Real.pi * (1 - τ ^ 2))) * Real.sqrt (1 / (d : ℝ)) *
              (1 - τ ^ 2) ^ ((d : ℝ) / 2) =
            (1 - τ ^ 2) ^ a / (τ * Real.sqrt (Real.pi * (d : ℝ))) := by
        rw [hpow_split, Real.sqrt_mul hpi_pos.le, Real.sqrt_mul hpi_pos.le,
          Real.sqrt_div zero_le_one, Real.sqrt_one]
        field_simp [hτ0.ne', (Real.sqrt_pos.mpr hpi_pos).ne',
          (Real.sqrt_pos.mpr h1τ2).ne', (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (d : ℝ))).ne']
      rw [hrhs_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsqrt_le hτ0.le)
    exact hstep1.trans hfinal

/-- In any real inner product space of dimension at least 2, every singleton on the unit sphere has
zero uniform sphere measure. -/
theorem uniformSphereMeasure_singleton_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) (x : Metric.sphere (0 : E) 1) :
    TauCeti.Probability.uniformSphereMeasure E {x} = 0 := by
  have hxnorm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  let f : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ ⟪(x : E), (u : E)⟫
  have hf_meas : Measurable f :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hsub : ({x} : Set (Metric.sphere (0 : E) 1)) ⊆ f ⁻¹' {1} := by
    intro u hu
    rw [mem_singleton_iff] at hu
    subst hu
    simp only [mem_preimage, mem_singleton_iff, f, real_inner_self_eq_norm_sq, hxnorm, one_pow]
  refine le_antisymm ?_ zero_le
  calc
    TauCeti.Probability.uniformSphereMeasure E {x}
        ≤ TauCeti.Probability.uniformSphereMeasure E (f ⁻¹' {1}) := measure_mono hsub
    _ = ((TauCeti.Probability.uniformSphereMeasure E).map f) {1} :=
          (Measure.map_apply hf_meas (measurableSet_singleton 1)).symm
    _ = ((betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
          (((Module.finrank ℝ E : ℝ) - 1) / 2)).map (fun t ↦ ‖(x : E)‖ * (-1 + 2 * t))) {1} := by
          rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd (x : E)]
    _ = betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
          (((Module.finrank ℝ E : ℝ) - 1) / 2)
          ((fun t : ℝ ↦ ‖(x : E)‖ * (-1 + 2 * t)) ⁻¹' {1}) := by
          rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 1)]
    _ = 0 := by
          have hpre : (fun t : ℝ ↦ ‖(x : E)‖ * (-1 + 2 * t)) ⁻¹' {1} = {1} := by
            ext t
            simp only [mem_preimage, mem_singleton_iff, hxnorm, one_mul]
            constructor <;> intro h <;> linarith
          rw [hpre, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
          exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

/-- Exact identity for the uniform sphere probability of a coordinate cap `{u | τ ≤ u.val i}` in
dimension `d ≥ 2`. -/
theorem uniformSphereMeasure_coord_cap_toReal {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (τ : ℝ) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | τ ≤ u.val i}).toReal =
      TauCeti.regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) ((1 - τ) / 2) := by
  have _ : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  set a : ℝ := ((d : ℝ) - 1) / 2
  have ha : 0 < a := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [a]; linarith
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  -- Antipodal symmetry `u ↦ -u` converts `{u | τ ≤ u i}` into `{u | u i ≤ -τ}`.
  let negSph : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) (fun x hx ↦ by simpa using hx)
  have hneg_meas : Measurable negSph :=
    (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
  have hneg_map :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map negSph =
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
  have hcap_meas : MeasurableSet
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | τ ≤ u.val i} :=
    measurableSet_le measurable_const
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp measurable_subtype_coe)
  have hpre_neg : negSph ⁻¹' {u | τ ≤ u.val i} = {u | (u.val i + 1) / 2 ≤ (1 - τ) / 2} := by
    ext u
    have hval : (negSph u).val i = -(u.val i) := rfl
    simp only [mem_preimage, mem_ofPred_eq, hval]
    constructor <;> intro h <;> linarith
  have hmap_beta :=
    TauCeti.Probability.map_add_one_div_two_eval_uniformSphereMeasure (ι := Fin d) i
  simp only [Fintype.card_fin] at hmap_beta
  have hmeas_eq :
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) {u | τ ≤ u.val i} =
        betaMeasure a a (Iic ((1 - τ) / 2)) := by
    calc
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) {u | τ ≤ u.val i}
          = ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map negSph)
              {u | τ ≤ u.val i} := by rw [hneg_map]
      _ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
            (negSph ⁻¹' {u | τ ≤ u.val i}) := Measure.map_apply hneg_meas hcap_meas
      _ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
            ((fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ (u.val i + 1) / 2) ⁻¹'
              Iic ((1 - τ) / 2)) := by rw [hpre_neg]; rfl
      _ = ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
            (fun u ↦ (u.val i + 1) / 2)) (Iic ((1 - τ) / 2)) :=
            (Measure.map_apply (by fun_prop) measurableSet_Iic).symm
      _ = betaMeasure a a (Iic ((1 - τ) / 2)) := by rw [hmap_beta]
  rw [hmeas_eq]
  change (betaMeasure a a).real (Iic ((1 - τ) / 2)) = _
  rw [← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_betaMeasure_eq ha ha]

/-- **Spherical Cap Uniform Measure Bound** (for any direction `v ≠ 0` in `ℝ^d`, `d ≥ 2`):
for `0 < τ ≤ 1`,
`uniformSphereMeasure {u | τ ≤ ⟪u, v⟫ / ‖v‖} ≤ sphericalCapConst τ * √(1 / d) * (1 - τ^2)^(d/2)`. -/
theorem spherical_cap_uniform_bound {d : ℕ} (hd : 2 ≤ d) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        τ ≤ ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫ / ‖v‖}).toReal ≤
      sphericalCapConst τ * Real.sqrt (1 / (d : ℝ)) * (1 - τ ^ 2) ^ ((d : ℝ) / 2) := by
  let m : ℕ := Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
  have hm_eq : m = d := finrank_euclideanSpace_fin
  have hm2 : 2 ≤ m := hm_eq ▸ hd
  let i₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨f, hcoord⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval v i₀
  let fs : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    Subtype.map f (fun x hx ↦ by simpa using hx)
  have hfs_meas : Measurable fs := f.continuous.measurable.subtype_map _
  have hfs_map :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map fs =
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) :=
    f.map_uniformSphereMeasure
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hpre :
      fs ⁻¹' {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 | τ ≤ u.val i₀} =
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          τ ≤ ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫ / ‖v‖} := by
    ext u
    simp only [mem_preimage, mem_ofPred_eq, fs, Subtype.map_coe]
    have hinner : ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫ = ‖v‖ * (f u) i₀ := by
      rw [real_inner_comm]
      exact hcoord u
    rw [hinner, mul_div_cancel_left₀ _ hvpos.ne']
  have hcap_meas : MeasurableSet
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 | τ ≤ u.val i₀} :=
    measurableSet_le measurable_const
      ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i₀).measurable.comp measurable_subtype_coe)
  have hEq :
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        {u | τ ≤ ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫ / ‖v‖} =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) {u | τ ≤ u.val i₀} := by
    rw [← hpre, ← Measure.map_apply hfs_meas hcap_meas, hfs_map]
  rw [hEq, uniformSphereMeasure_coord_cap_toReal hm2 i₀ τ]
  simpa only [hm_eq] using regularizedIncompleteBeta_cap_bound hm2 hτ0 hτ1

/-- **Lemma `lem:spherical-cap` (Surface Area of a Spherical Cap, Appendix A)**:
Fix `0 < τ ≤ 1`. There exists `c > 0` depending only on `τ` such that for every integer `d ≥ 2`,
for `A = {x ∈ S^{d-1} | x_0 ≥ τ}`,
`vol_{d-1}(A) / vol_{d-1}(S^{d-1}) ≤ c * √(1 / d) * (1 - τ ^ 2) ^ (d / 2)`. -/
theorem spherical_cap_surface_area_bound {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ c > (0 : ℝ), ∀ (d : ℕ) (hd : 2 ≤ d),
      let A : Set (EuclideanSpace ℝ (Fin d)) :=
        {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | τ ≤ x ⟨0, by omega⟩}
      (μHE[d - 1] A / μHE[d - 1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ≤
        c * Real.sqrt (1 / (d : ℝ)) * (1 - τ ^ 2) ^ ((d : ℝ) / 2) := by
  refine ⟨sphericalCapConst τ, sphericalCapConst_pos hτ0, fun d hd ↦ ?_⟩
  set S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ S | τ ≤ x ⟨0, by omega⟩}
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hrestrict : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict S =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map Subtype.val := by
    simpa [hfinrank, S] using
      TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := EuclideanSpace ℝ (Fin d))
  have hA_meas : MeasurableSet A :=
    isClosed_sphere.measurableSet.inter
      (measurableSet_le measurable_const
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (⟨0, by omega⟩ : Fin d)).measurable)
  have hμA : μHE[d - 1] A =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | τ ≤ u.val ⟨0, by omega⟩} := by
    have hsub : A ⊆ S := fun x hx ↦ hx.1
    have h1 : μHE[d - 1] A = ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict S) A := by
      rw [Measure.restrict_apply hA_meas, Set.inter_eq_left.mpr hsub]
    rw [h1, hrestrict, Measure.map_apply measurable_subtype_coe hA_meas]
    congr 1
    ext u
    simp [A, S]
  have hμS : μHE[d - 1] S = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ := by
    have h1 : μHE[d - 1] S = ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict S) S := by
      rw [Measure.restrict_apply isClosed_sphere.measurableSet, Set.inter_self]
    rw [h1, hrestrict, Measure.map_apply measurable_subtype_coe isClosed_sphere.measurableSet]
    congr 1
    ext u
    simp
  have hratio : μHE[d - 1] A / μHE[d - 1] S =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | τ ≤ u.val ⟨0, by omega⟩} := by
    rw [hμA, hμS, TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul,
      ENNReal.div_eq_inv_mul]
  dsimp only
  rw [hratio, uniformSphereMeasure_coord_cap_toReal hd ⟨0, by omega⟩ τ]
  exact regularizedIncompleteBeta_cap_bound hd hτ0 hτ1

/-! ### Verified Numerical Exponent Inequalities -/

/-- Numerical exponent inequality for the ball in Theorem `thm:lower-bound-nice-domains`:
`2 ^ (0.2075 * d) ≤ (4 / 3) ^ (d / 2)` for all `d : ℕ`. -/
theorem two_rpow_02075_le_four_thirds_rpow (d : ℕ) :
    (2 : ℝ) ^ ((0.2075 : ℝ) * (d : ℝ)) ≤ ((4 : ℝ) / 3) ^ ((d : ℝ) / 2) := by
  have hbase : (2 : ℝ) ^ (0.2075 : ℝ) ≤ ((4 : ℝ) / 3) ^ ((1 : ℝ) / 2) := by
    have hpow : ((2 : ℝ) ^ (0.2075 : ℝ)) ^ (400 : ℕ) ≤
        (((4 : ℝ) / 3) ^ ((1 : ℝ) / 2)) ^ (400 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (0.2075 : ℝ)) 400,
        ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (((4 : ℝ) / 3) ^ ((1 : ℝ) / 2)) 400,
        ← Real.rpow_mul (by norm_num)]
      have h1 : (0.2075 : ℝ) * (400 : ℕ) = (83 : ℕ) := by norm_num
      have h2 : ((1 : ℝ) / 2) * (400 : ℕ) = (200 : ℕ) := by norm_num
      rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (400 : ℕ) ≠ 0) (by positivity) hpow
  calc
    (2 : ℝ) ^ ((0.2075 : ℝ) * (d : ℝ))
        = ((2 : ℝ) ^ (0.2075 : ℝ)) ^ (d : ℝ) := Real.rpow_mul (by norm_num) _ _
    _ ≤ (((4 : ℝ) / 3) ^ ((1 : ℝ) / 2)) ^ (d : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg d)
    _ = ((4 : ℝ) / 3) ^ ((d : ℝ) / 2) := by
          rw [← Real.rpow_mul (by norm_num)]
          congr 1; ring

/-- Numerical exponent inequality for the cone in Theorem `thm:lower-bound-nice-domains`:
for `γ = 1 + √2` and `τ = 1 / (2 * (1 + γ))`,
`2 ^ (0.0156 * d) ≤ (1 - τ ^ 2)⁻¹ ^ (d / 2)` for all `d : ℕ`. -/
theorem two_rpow_00156_le_cone_base_rpow (d : ℕ) :
    let τ : ℝ := 1 / (2 * (2 + Real.sqrt 2))
    (2 : ℝ) ^ ((0.0156 : ℝ) * (d : ℝ)) ≤ (1 - τ ^ 2)⁻¹ ^ ((d : ℝ) / 2) := by
  intro τ
  have hsqrt2_lt : Real.sqrt 2 < 1.4143 := by
    have hsq : (2 : ℝ) < (1.4143 : ℝ) ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hden_lt : 4 * (2 + Real.sqrt 2) ^ 2 < 46.63 := by
    have hsq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hτ2_gt : (1 : ℝ) / 46.63 < τ ^ 2 := by
    have hτ2 : τ ^ 2 = 1 / (4 * (2 + Real.sqrt 2) ^ 2) := by
      dsimp only [τ]
      rw [one_div, inv_pow, ← one_div]
      congr 1
      ring
    rw [hτ2]
    exact one_div_lt_one_div_of_lt (by positivity) hden_lt
  have h1τ2_pos : 0 < 1 - τ ^ 2 := by
    have hτ_lt : τ < 1 / 4 := by
      dsimp only [τ]
      have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
    nlinarith
  have hinv_gt : (4663 : ℝ) / 4563 < (1 - τ ^ 2)⁻¹ := by
    have h1 : 1 - τ ^ 2 < (4563 : ℝ) / 4663 := by linarith
    calc
      (4663 : ℝ) / 4563 = ((4563 : ℝ) / 4663)⁻¹ := by norm_num
      _ < (1 - τ ^ 2)⁻¹ := inv_strictAnti₀ h1τ2_pos h1
  have hbase : (2 : ℝ) ^ (0.0156 : ℝ) ≤ (1 - τ ^ 2)⁻¹ ^ ((1 : ℝ) / 2) := by
    have h2_le : (2 : ℝ) ^ (0.0156 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 64) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h32 : (2 : ℝ) ≤ ((4663 : ℝ) / 4563) ^ (32 : ℕ) := by norm_num
    have hpow64 : ((2 : ℝ) ^ ((1 : ℝ) / 64)) ^ (64 : ℕ) ≤
        (((4663 : ℝ) / 4563) ^ ((1 : ℝ) / 2)) ^ (64 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 64)) 64,
        ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (((4663 : ℝ) / 4563) ^ ((1 : ℝ) / 2)) 64,
        ← Real.rpow_mul (by norm_num)]
      have h1 : ((1 : ℝ) / 64) * (64 : ℕ) = 1 := by norm_num
      have h2 : ((1 : ℝ) / 2) * (64 : ℕ) = (32 : ℕ) := by norm_num
      rw [h1, h2, Real.rpow_one, Real.rpow_natCast]
      exact h32
    have h64 : (2 : ℝ) ^ ((1 : ℝ) / 64) ≤ ((4663 : ℝ) / 4563) ^ ((1 : ℝ) / 2) :=
      le_of_pow_le_pow_left₀ (by norm_num : (64 : ℕ) ≠ 0) (by positivity) hpow64
    have hmono : ((4663 : ℝ) / 4563) ^ ((1 : ℝ) / 2) ≤ (1 - τ ^ 2)⁻¹ ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hinv_gt.le (by norm_num)
    exact h2_le.trans (h64.trans hmono)
  calc
    (2 : ℝ) ^ ((0.0156 : ℝ) * (d : ℝ))
        = ((2 : ℝ) ^ (0.0156 : ℝ)) ^ (d : ℝ) := Real.rpow_mul (by norm_num) _ _
    _ ≤ ((1 - τ ^ 2)⁻¹ ^ ((1 : ℝ) / 2)) ^ (d : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg d)
    _ = (1 - τ ^ 2)⁻¹ ^ ((d : ℝ) / 2) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1; ring

end SphericalCap

end Papers.arxiv_2608_07352
