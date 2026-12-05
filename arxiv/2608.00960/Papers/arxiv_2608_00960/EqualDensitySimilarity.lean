module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_00960.EqualDensityODE

/-!
# Equal-Density Mushy Stefan Flux Continuity and Global Root Uniqueness

Interfacial heat-flux continuity equivalence with the coupled Gaussian–error-function
transcendental system, shifted Gaussian integral identities and strict monotonicity bounds,
global existence and uniqueness of the similarity constants $(\lambda_s, \lambda_l)$, and
instantiation on the equal-density aluminum solidification benchmark under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00960.IsMatchedTranscendentalRoot`, `flux_continuity_matched_iff`
- `Papers.arxiv_2608_00960.exp_sq_mul_erf_sub_erf`, `exp_sq_right_mul_erf_sub_erf`,
  `exp_sq_mul_erfc`, `exp_sq_mul_erfc_strictAntiOn`, `exp_sq_mul_erfc_le_inv`,
  `integral_exp_linear_sub_sq_lt`, `exp_sq_right_mul_erf_sub_erf_lt`
- `Papers.arxiv_2608_00960.matchedG`, `matchedG_strict_Ici`, `existsUnique_matchedG_root`,
  `existsUnique_reduced_matched_root`, `existsUnique_matchedTranscendentalRoot`,
  `existsUnique_matchedTranscendentalRoot_boundaryTemp`,
  `aluminumEqualDensity_has_unique_similarity_root`

## Source correspondence

Compiled source `paper.tex` (`arXiv:2608.00960`,
`subsec_matched_density_mushy_stefan`, `subsec_sharpvsmushy_results`, `subsec_no_volume_change`):
- `\label{eqn_flux_conditions_matched}`, `\label{eqn_lambda_l_matched}`:
  `IsMatchedTranscendentalRoot`,
  `flux_continuity_matched_iff`, shifted Gaussian integral identities and monotonicity bounds,
  `existsUnique_matchedTranscendentalRoot`, `existsUnique_matchedTranscendentalRoot_boundaryTemp`.
- `\label{tab_thermophys_properties_Al}`, `\label{eqn_st_pc}`:
  `aluminumEqualDensity_has_unique_similarity_root`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter MeasureTheory Set TauCeti.Real
open scoped Topology

/-! ### 1. Interfacial Heat-Flux Continuity and Coupled Transcendental System -/

/-- Coupled transcendental system for the equal-density similarity constants
$(\lambda_s, \lambda_l)$ with $0 < \lambda_s < \lambda_l$ expressing heat-flux continuity across
the solidus and liquidus fronts. -/
def IsMatchedTranscendentalRoot (p : ThermophysicalParams) (T0 Ti lambdas lambdal : ℝ) : Prop :=
  0 < lambdas ∧ lambdas < lambdal ∧
  p.κS * (p.Tsol - T0) / Real.sqrt p.αS *
      (Real.exp (-(lambdas ^ 2 / p.αS)) / erf (lambdas / Real.sqrt p.αS)) =
    p.κM * p.ΔT / Real.sqrt p.αM * (Real.exp (-(lambdas ^ 2 / p.αM)) /
      (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM))) ∧
  p.κM * p.ΔT / Real.sqrt p.αM * (Real.exp (-(lambdal ^ 2 / p.αM)) /
      (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM))) =
    p.κL * (Ti - p.Tliq) / Real.sqrt p.αL *
      (Real.exp (-(lambdal ^ 2 / p.αL)) / erfc (lambdal / Real.sqrt p.αL))
lemma isMatchedTranscendentalRoot_def (p : ThermophysicalParams) (T0 Ti lambdas lambdal : ℝ) :
    IsMatchedTranscendentalRoot p T0 Ti lambdas lambdal = (0 < lambdas ∧ lambdas < lambdal ∧
      p.κS * (p.Tsol - T0) / Real.sqrt p.αS *
          (Real.exp (-(lambdas ^ 2 / p.αS)) / erf (lambdas / Real.sqrt p.αS)) =
        p.κM * p.ΔT / Real.sqrt p.αM * (Real.exp (-(lambdas ^ 2 / p.αM)) /
          (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM))) ∧
      p.κM * p.ΔT / Real.sqrt p.αM * (Real.exp (-(lambdal ^ 2 / p.αM)) /
          (erf (lambdal / Real.sqrt p.αM) - erf (lambdas / Real.sqrt p.αM))) =
        p.κL * (Ti - p.Tliq) / Real.sqrt p.αL *
          (Real.exp (-(lambdal ^ 2 / p.αL)) / erfc (lambdal / Real.sqrt p.αL))) := by rfl

/-- Equivalence between interfacial heat-flux continuity at $\eta = \lambda_s$ and
$\eta = \lambda_l$ and `IsMatchedTranscendentalRoot` when $0 < \lambda_s < \lambda_l$. -/
theorem flux_continuity_matched_iff (p : BoundaryTempParams) {lambdas lambdal : ℝ}
    (hs : 0 < lambdas) (hlam : lambdas < lambdal) :
    (p.κS * deriv (thetaSolid p lambdas) lambdas =
        p.κM * deriv (thetaMush p lambdas lambdal) lambdas ∧
      p.κM * deriv (thetaMush p lambdas lambdal) lambdal =
        p.κL * deriv (thetaLiquidEqual p lambdal) lambdal) ↔
      IsMatchedTranscendentalRoot p.toThermophysicalParams p.T0 p.Ti lambdas lambdal := by
  rw [(hasDerivAt_thetaSolid p lambdas lambdas).deriv,
    (hasDerivAt_thetaMush p lambdas lambdal lambdas).deriv,
    (hasDerivAt_thetaMush p lambdas lambdal lambdal).deriv,
    (hasDerivAt_thetaLiquidEqual p lambdal lambdal).deriv, thetaSolidDeriv_def,
    thetaMushDeriv_def, thetaMushDeriv_def, thetaLiquidEqualDeriv_def,
    isMatchedTranscendentalRoot_def]
  have hpi : 2 / Real.sqrt Real.pi ≠ 0 := by positivity
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hs, hlam, ?_, ?_⟩, fun ⟨_, _, h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · refine (mul_right_inj' hpi).mp ?_; linear_combination h1
  · refine (mul_right_inj' hpi).mp ?_; linear_combination h2
  · linear_combination (2 / Real.sqrt Real.pi) * h1
  · linear_combination (2 / Real.sqrt Real.pi) * h2

/-! ### 2. Shifted Gaussian Integral Identities and Monotonicity Bounds -/

private lemma intervalIntegrable_exp_neg_sq (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume a b :=
  (show Continuous fun t : ℝ ↦ Real.exp (-t ^ 2) by fun_prop).intervalIntegrable a b
private lemma integral_exp_neg_sq_sub (u v : ℝ) : (∫ t in (0 : ℝ)..v, Real.exp (-t ^ 2)) -
    ∫ t in (0 : ℝ)..u, Real.exp (-t ^ 2) = ∫ t in u..v, Real.exp (-t ^ 2) := by
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_neg_sq 0 u) (intervalIntegrable_exp_neg_sq u v)]

/-- Left-endpoint shifted Gaussian integral identity $\exp(u^2)(\mathrm{erf}\,v - \mathrm{erf}\,u)
= \frac{2}{\sqrt{\pi}} \int_0^{v - u} \exp(-2ut - t^2)\,\mathrm{d}t$. -/
theorem exp_sq_mul_erf_sub_erf (u v : ℝ) : Real.exp (u ^ 2) * (erf v - erf u) =
    (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(v - u), Real.exp (-2 * u * t - t ^ 2) := by
  rw [erf_def, erf_def, ← mul_sub, integral_exp_neg_sq_sub]
  have hshift := (intervalIntegral.integral_comp_add_right
    (fun t : ℝ ↦ Real.exp (-t ^ 2)) u (a := 0) (b := v - u)).symm
  simp only [zero_add, sub_add_cancel] at hshift
  rw [hshift, ← mul_assoc, mul_comm (Real.exp (u ^ 2)), mul_assoc,
    ← intervalIntegral.integral_const_mul]
  congr 2; ext t; rw [← Real.exp_add]; ring_nf

/-- Right-endpoint shifted Gaussian integral identity $\exp(v^2)(\mathrm{erf}\,v -
\mathrm{erf}\,u) = \frac{2}{\sqrt{\pi}} \int_0^{v - u} \exp(2vt - t^2)\,\mathrm{d}t$. -/
theorem exp_sq_right_mul_erf_sub_erf (u v : ℝ) : Real.exp (v ^ 2) * (erf v - erf u) =
    (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(v - u), Real.exp (2 * v * t - t ^ 2) := by
  rw [erf_def, erf_def, ← mul_sub, integral_exp_neg_sq_sub]
  have hshift := (intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ Real.exp (-t ^ 2)) v (a := 0) (b := v - u)).symm
  simp only [sub_zero, sub_sub_cancel] at hshift
  rw [hshift, ← mul_assoc, mul_comm (Real.exp (v ^ 2)), mul_assoc,
    ← intervalIntegral.integral_const_mul]
  congr 2; ext t; rw [← Real.exp_add]; ring_nf

private lemma integrableOn_exp_neg_sq_shift (y : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * y * t - t ^ 2)) (Ioi 0) volume := by
  refine (((integrable_exp_neg_mul_sq one_pos).comp_add_right y).const_mul
    (Real.exp (y ^ 2))).integrableOn.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [← Real.exp_add]; ring_nf

/-- Improper Gaussian integral identity $\exp(y^2)\,\mathrm{erfc}(y) =
\frac{2}{\sqrt{\pi}} \int_0^\infty \exp(-2yt - t^2)\,\mathrm{d}t$. -/
theorem exp_sq_mul_erfc (y : ℝ) : Real.exp (y ^ 2) * erfc y =
    (2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), Real.exp (-2 * y * t - t ^ 2) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t + y) ^ 2)) (Ioi 0) volume := by
    simpa [one_mul, neg_mul] using
      ((integrable_exp_neg_mul_sq one_pos).comp_add_right y).integrableOn
  have htend_int : Tendsto (fun M : ℝ ↦
      (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(M - y), Real.exp (-(t + y) ^ 2))
      atTop (𝓝 ((2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), Real.exp (-(t + y) ^ 2))) :=
    tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 0 hint
      (tendsto_atTop_add_const_right atTop (-y) tendsto_id))
  have heq : (fun M : ℝ ↦ erf M - erf y) =
      fun M : ℝ ↦ (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(M - y), Real.exp (-(t + y) ^ 2) := by
    ext M; rw [erf_def, erf_def, ← mul_sub, integral_exp_neg_sq_sub]; congr 1
    simpa [zero_add, sub_add_cancel] using (intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ Real.exp (-t ^ 2)) y (a := 0) (b := M - y)).symm
  have herfc_eq : erfc y =
      (2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), Real.exp (-(t + y) ^ 2) :=
    erfc_def y ▸ tendsto_nhds_unique (heq ▸ tendsto_erf_atTop.sub tendsto_const_nhds) htend_int
  rw [herfc_eq, ← mul_assoc, mul_comm (Real.exp (y ^ 2)), mul_assoc, ← integral_const_mul]
  congr 2; ext t; rw [← Real.exp_add]; ring_nf

/-- Strict antitonicity of $y \mapsto \exp(y^2)\,\mathrm{erfc}(y)$ on $[0, \infty)$. -/
theorem exp_sq_mul_erfc_strictAntiOn :
    StrictAntiOn (fun y : ℝ ↦ Real.exp (y ^ 2) * erfc y) (Ici 0) := by
  intro y1 _ y2 _ hy; dsimp only; rw [exp_sq_mul_erfc, exp_sq_mul_erfc]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have h1 := integrableOn_exp_neg_sq_shift y1; have h2 := integrableOn_exp_neg_sq_shift y2
  have hdiff : 0 < ∫ t in Ioi (0 : ℝ),
      (Real.exp (-2 * y1 * t - t ^ 2) - Real.exp (-2 * y2 * t - t ^ 2)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le (by simp) (measure_mono fun t (ht : t ∈ Ioi 0) ↦
        ⟨sub_ne_zero.mpr (Real.exp_strictMono (by nlinarith [ht.out])).ne', ht⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [ht.out]))
    · exact h1.sub h2
  rw [integral_sub h1 h2] at hdiff; linarith

/-- Mills-ratio upper bound $\exp(y^2)\,\mathrm{erfc}(y) \le (\sqrt{\pi}\,y)^{-1}$ for $y > 0$. -/
theorem exp_sq_mul_erfc_le_inv {y : ℝ} (hy : 0 < y) :
    Real.exp (y ^ 2) * erfc y ≤ 1 / (Real.sqrt Real.pi * y) := by
  rw [exp_sq_mul_erfc]
  have hbound : ∫ t in Ioi (0 : ℝ), Real.exp (-2 * y * t - t ^ 2) ≤ 1 / (2 * y) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_exp_neg_sq_shift y) tendsto_id) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    have hle := intervalIntegral.integral_mono_on hM
      (Continuous.intervalIntegrable (by fun_prop) (μ := volume) 0 M)
      (Continuous.intervalIntegrable (by fun_prop) (μ := volume) 0 M) fun t _ ↦
      Real.exp_le_exp.mpr (by linarith [sq_nonneg t] : -2 * y * t - t ^ 2 ≤ -2 * y * t)
    have hint_eval : ∫ t in (0 : ℝ)..M, Real.exp (-2 * y * t) =
        (1 - Real.exp (-2 * y * M)) / (2 * y) := by
      have hderiv : ∀ t ∈ uIcc 0 M, HasDerivAt
          (fun s : ℝ ↦ -(1 / (2 * y)) * Real.exp (-2 * y * s)) (Real.exp (-2 * y * t)) t := by
        intro t _
        convert (((hasDerivAt_id' t).const_mul (-2 * y)).exp).const_mul (-(1 / (2 * y))) using 1
        field_simp [hy.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 M)]
      simp only [mul_zero, Real.exp_zero, mul_one]; field_simp [hy.ne']; ring
    have hdiv : (1 - Real.exp (-2 * y * M)) / (2 * y) ≤ 1 / (2 * y) :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * y * M)]) (by positivity)
    change ∫ t in (0 : ℝ)..M, Real.exp (-2 * y * t - t ^ 2) ≤ 1 / (2 * y); linarith
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_; field_simp [hy.ne']

/-- Strict comparison inequality for shifted Gaussian integrals with $0 < d_1 \le d_2$ and
$c_1 < c_2$. -/
theorem integral_exp_linear_sub_sq_lt {c1 c2 d1 d2 : ℝ} (hd1 : 0 < d1) (hd12 : d1 ≤ d2)
    (hc : c1 < c2) : ∫ t in (0 : ℝ)..d1, Real.exp (c1 * t - t ^ 2) <
      ∫ t in (0 : ℝ)..d2, Real.exp (c2 * t - t ^ 2) := by
  have h1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hd1
    (f := fun t : ℝ ↦ Real.exp (c1 * t - t ^ 2)) (g := fun t : ℝ ↦ Real.exp (c2 * t - t ^ 2))
    (by fun_prop) (by fun_prop) (fun t ht ↦ Real.exp_le_exp.mpr (by nlinarith [ht.1]))
    ⟨d1 / 2, ⟨(half_pos hd1).le, (half_lt_self hd1).le⟩,
      Real.exp_strictMono (by nlinarith [half_pos hd1])⟩
  have hpos : 0 ≤ ∫ t in d1..d2, Real.exp (c2 * t - t ^ 2) :=
    intervalIntegral.integral_nonneg hd12 fun t _ ↦ (Real.exp_pos _).le
  linarith [intervalIntegral.integral_add_adjacent_intervals
    ((show Continuous fun t : ℝ ↦ Real.exp (c2 * t - t ^ 2)
      by fun_prop).intervalIntegrable (μ := volume) 0 d1)
    ((show Continuous fun t : ℝ ↦ Real.exp (c2 * t - t ^ 2)
      by fun_prop).intervalIntegrable (μ := volume) d1 d2)]

/-- Strict monotonicity of $v \mapsto \exp(v^2)(\mathrm{erf}\,v - \mathrm{erf}\,u)$ on
$[u, \infty)$. -/
theorem exp_sq_right_mul_erf_sub_erf_lt {u v1 v2 : ℝ} (h1 : u ≤ v1) (h12 : v1 < v2) :
    Real.exp (v1 ^ 2) * (erf v1 - erf u) < Real.exp (v2 ^ 2) * (erf v2 - erf u) := by
  rw [exp_sq_right_mul_erf_sub_erf, exp_sq_right_mul_erf_sub_erf]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [sub_self, intervalIntegral.integral_same]
    exact intervalIntegral.integral_pos (sub_pos.mpr h12)
      ((show Continuous fun t : ℝ ↦ Real.exp (2 * v2 * t - t ^ 2) by fun_prop).continuousOn)
      (fun t _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, (sub_pos.mpr h12).le⟩, Real.exp_pos _⟩
  · exact integral_exp_linear_sub_sq_lt (sub_pos.mpr hlt) (by linarith) (by linarith)

/-! ### 3. Global Existence and Uniqueness of the Similarity Root -/

/-- Auxiliary liquidus-balance residual $G(v) = \exp(v^2)(\mathrm{erf}\,v - \mathrm{erf}\,u) -
A_2^{-1} \exp((bv)^2)\,\mathrm{erfc}(bv)$ parameterized by reduced solidus coordinate $u$. -/
noncomputable def matchedG (A2 b u v : ℝ) : ℝ :=
  Real.exp (v ^ 2) * (erf v - erf u) - (1 / A2) * (Real.exp ((b * v) ^ 2) * erfc (b * v))
lemma matchedG_def (A2 b u v : ℝ) : matchedG A2 b u v = Real.exp (v ^ 2) * (erf v - erf u) -
    (1 / A2) * (Real.exp ((b * v) ^ 2) * erfc (b * v)) := by rfl

/-- Strict monotonicity of `matchedG A2 b u` on $[u, \infty)$ for $A_2 > 0$ and $b > 0$. -/
theorem matchedG_strict_Ici {A2 b u : ℝ} (hA2 : 0 < A2) (hb : 0 < b) :
    StrictMonoOn (matchedG A2 b u) (Ici u) := by
  intro v1 hv1 v2 _ h12
  have h_left := exp_sq_right_mul_erf_sub_erf_lt hv1 h12
  have h_right : (1 / A2) * (Real.exp ((b * v2) ^ 2) * erfc (b * v2)) <
      (1 / A2) * (Real.exp ((b * v1) ^ 2) * erfc (b * v1)) := by
    refine mul_lt_mul_of_pos_left ?_ (div_pos one_pos hA2)
    rcases le_or_gt 0 v1 with hv1_pos | hv1_neg
    · exact exp_sq_mul_erfc_strictAntiOn (mul_nonneg hb.le hv1_pos)
        (mul_nonneg hb.le (hv1_pos.trans h12.le)) (mul_lt_mul_of_pos_left h12 hb)
    · rcases le_or_gt 0 v2 with hv2_pos | hv2_neg
      · have h0 : Real.exp ((b * v2) ^ 2) * erfc (b * v2) ≤ 1 := by
          simpa using exp_sq_mul_erfc_strictAntiOn.antitoneOn (le_refl 0)
            (mul_nonneg hb.le hv2_pos) (mul_nonneg hb.le hv2_pos)
        have herf : erf (b * v1) < 0 := by
          have := erf_pos (by nlinarith [hb, hv1_neg] : 0 < -(b * v1)); rw [erf_neg] at this
          linarith
        refine h0.trans_lt (by rw [erfc_def]; nlinarith [Real.one_le_exp (sq_nonneg (b * v1))])
      · have hbv : b * v1 < b * v2 := mul_lt_mul_of_pos_left h12 hb
        have hbv2 : b * v2 < 0 := mul_neg_of_pos_of_neg hb hv2_neg
        exact mul_lt_mul'' (Real.exp_strictMono (by nlinarith [hbv, hbv2]))
          (strictAnti_erfc hbv) (Real.exp_pos _).le (erfc_pos _).le
  rw [matchedG_def, matchedG_def]; linarith

/-- For every $u \in \mathbb{R}$, $A_2 > 0$, and $b > 0$, there exists a unique $v > u$ solving
`matchedG A2 b u v = 0`. -/
theorem existsUnique_matchedG_root {A2 b : ℝ} (hA2 : 0 < A2) (hb : 0 < b) (u : ℝ) :
    ∃! v : ℝ, u < v ∧ matchedG A2 b u v = 0 := by
  have hG_cont : Continuous (matchedG A2 b u) := by
    rw [funext (matchedG_def A2 b u)]
    exact ((Real.continuous_exp.comp (continuous_pow 2)).mul
      (continuous_erf.sub continuous_const)).sub (continuous_const.mul
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).pow 2)).mul
        (continuous_erfc.comp (continuous_const.mul continuous_id))))
  have hG_at_u : matchedG A2 b u u < 0 := by
    rw [matchedG_def, sub_self, mul_zero, zero_sub, neg_lt_zero]
    exact mul_pos (div_pos one_pos hA2) (mul_pos (Real.exp_pos _) (erfc_pos _))
  have hG_tendsto : Tendsto (matchedG A2 b u) atTop atTop := by
    have h1 : Tendsto (fun v : ℝ ↦ Real.exp (v ^ 2) * (erf v - erf u)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ ((Real.tendsto_exp_atTop.comp
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atTop_mul_const
        (sub_pos.mpr (strictMono_erf (lt_add_one u))))
      filter_upwards [eventually_ge_atTop (u + 1)] with v hv
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (strictMono_erf.monotone hv) _)
        (Real.exp_pos _).le
    have h2 : ∀ᶠ v in atTop, (1 / A2) * (Real.exp ((b * v) ^ 2) * erfc (b * v)) ≤ 1 := by
      have ht : Tendsto (fun v : ℝ ↦ (1 / A2) * (1 / (Real.sqrt Real.pi * (b * v))))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (((tendsto_id.const_mul_atTop hb).const_mul_atTop
          (Real.sqrt_pos.mpr Real.pi_pos)).const_div_atTop 1)
      filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds one_pos)] with v hv1 hv2
      exact (mul_le_mul_of_nonneg_left (exp_sq_mul_erfc_le_inv (mul_pos hb hv1))
        (div_pos one_pos hA2).le).trans hv2
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) h1)
    filter_upwards [h2] with v hv; rw [matchedG_def]; linarith
  obtain ⟨M, hM_gt, hM_pos⟩ :=
    ((eventually_gt_atTop u).and (hG_tendsto.eventually (eventually_ge_atTop 1))).exists
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hM_gt.le hG_cont.continuousOn
    (show (0 : ℝ) ∈ Icc (matchedG A2 b u u) (matchedG A2 b u M) from ⟨hG_at_u.le, by linarith⟩)
  have hv_gt : u < v := (eq_or_lt_of_le hv_mem.1).resolve_left fun h ↦ by
    rw [← h] at hv_eq; linarith
  refine ⟨v, ⟨hv_gt, hv_eq⟩, fun w hw ↦ ?_⟩
  rcases lt_trichotomy w v with hlt | rfl | hgt
  · exfalso; linarith [matchedG_strict_Ici hA2 hb hw.1.le hv_gt.le hlt, hw.2, hv_eq]
  · rfl
  · exfalso; linarith [matchedG_strict_Ici hA2 hb hv_gt.le hw.1.le hgt, hw.2, hv_eq]

private lemma matchedG_root_curve_props {A2 b : ℝ} (hA2 : 0 < A2) (hb : 0 < b) {ψ : ℝ → ℝ}
    (hψ_gt : ∀ u, u < ψ u) (hψ_eq : ∀ u, matchedG A2 b u (ψ u) = 0) :
    StrictMonoOn ψ (Ici 0) ∧ StrictAntiOn (fun u ↦ ψ u - u) (Ici 0) ∧
      ContinuousOn ψ (Ici 0) := by
  have hψ_mono : StrictMonoOn ψ (Ici 0) := fun u1 _ u2 _ h12 ↦ by
    rcases le_or_gt (ψ u1) u2 with hle | hgt
    · exact hle.trans_lt (hψ_gt u2)
    · have hG_lt : matchedG A2 b u2 (ψ u1) < matchedG A2 b u1 (ψ u1) := by
        rw [matchedG_def, matchedG_def]; linarith [mul_lt_mul_of_pos_left
          (sub_lt_sub_left (strictMono_erf h12) (erf (ψ u1))) (Real.exp_pos (ψ u1 ^ 2))]
      by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
      · have h0 : matchedG A2 b u2 (ψ u1) = 0 := by rw [← heq, hψ_eq u2]
        rw [h0, hψ_eq u1] at hG_lt; exact lt_irrefl 0 hG_lt
      · linarith [matchedG_strict_Ici hA2 hb (hψ_gt u2).le hgt.le hlt, hψ_eq u2, hψ_eq u1]
  have hδ_anti : StrictAntiOn (fun u ↦ ψ u - u) (Ici 0) := fun u1 hu1 u2 hu2 h12 ↦ by
    dsimp only; by_contra hnot; push Not at hnot
    have h_rhs := mul_lt_mul_of_pos_left (exp_sq_mul_erfc_strictAntiOn
      (mul_nonneg hb.le (hu1.trans (hψ_gt u1).le)) (mul_nonneg hb.le (hu2.trans (hψ_gt u2).le))
      (mul_lt_mul_of_pos_left (hψ_mono hu1 hu2 h12) hb)) (div_pos one_pos hA2)
    have h_lhs : Real.exp (ψ u1 ^ 2) * (erf (ψ u1) - erf u1) <
        Real.exp (ψ u2 ^ 2) * (erf (ψ u2) - erf u2) := by
      rw [exp_sq_right_mul_erf_sub_erf, exp_sq_right_mul_erf_sub_erf]
      exact mul_lt_mul_of_pos_left (integral_exp_linear_sub_sq_lt
        (sub_pos.mpr (hψ_gt u1)) hnot (by linarith [hψ_mono hu1 hu2 h12])) (by positivity)
    have he1 := hψ_eq u1; have he2 := hψ_eq u2; rw [matchedG_def] at he1 he2; linarith
  refine ⟨hψ_mono, hδ_anti, Metric.continuousOn_iff.mpr fun u0 _ ε hε ↦ ?_⟩
  let ε' : ℝ := min (ε / 2) ((ψ u0 - u0) / 2)
  have hε' : 0 < ε' := lt_min (by linarith) (div_pos (sub_pos.mpr (hψ_gt u0)) (by norm_num))
  let vm : ℝ := ψ u0 - ε'; let vp : ℝ := ψ u0 + ε'
  have hvm_gt : u0 < vm := by dsimp [vm, ε']; linarith [min_le_right (ε / 2) ((ψ u0 - u0) / 2)]
  have hvp_gt : u0 ≤ vp := by dsimp only [vp]; linarith [hε', hψ_gt u0]
  have hGm : matchedG A2 b u0 vm < 0 := hψ_eq u0 ▸ matchedG_strict_Ici hA2 hb hvm_gt.le
    (hψ_gt u0).le (by dsimp [vm]; linarith [hε'])
  have hGp : 0 < matchedG A2 b u0 vp := hψ_eq u0 ▸ matchedG_strict_Ici hA2 hb (hψ_gt u0).le
    hvp_gt (by dsimp [vp]; linarith [hε'])
  have hG_cont_u : ∀ v, Continuous (fun u ↦ matchedG A2 b u v) := fun v ↦ by
    have heq : (fun u ↦ matchedG A2 b u v) = fun u ↦ Real.exp (v ^ 2) * (erf v - erf u) -
        (1 / A2) * (Real.exp ((b * v) ^ 2) * erfc (b * v)) := funext fun _ ↦ matchedG_def _ _ _ _
    exact heq ▸ (continuous_const.mul (continuous_const.sub continuous_erf)).sub continuous_const
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.continuousAt_iff.mp (hG_cont_u vm).continuousAt
    (|matchedG A2 b u0 vm| / 2) (div_pos (abs_pos.mpr hGm.ne) (by norm_num))
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuousAt_iff.mp (hG_cont_u vp).continuousAt
    (|matchedG A2 b u0 vp| / 2) (div_pos (abs_pos.mpr hGp.ne') (by norm_num))
  refine ⟨min (min δ1 δ2) (vm - u0), lt_min (lt_min hδ1 hδ2) (sub_pos.mpr hvm_gt),
    fun u _ hd ↦ ?_⟩
  have hu_vm : u < vm := by
    have hdu := hd.trans_le (min_le_right _ _); rw [Real.dist_eq, abs_lt] at hdu; linarith
  have hu_vp : u < vp := hu_vm.trans (by dsimp [vm, vp]; linarith [hε'])
  have hGm_u : matchedG A2 b u vm < 0 := by
    have h := hb1 (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq, abs_lt] at h; linarith [abs_of_neg hGm]
  have hGp_u : 0 < matchedG A2 b u vp := by
    have h := hb2 (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq, abs_lt] at h; linarith [abs_of_pos hGp]
  have hvm_lt : vm < ψ u := by
    by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
    · rw [← heq, hψ_eq u] at hGm_u; exact lt_irrefl 0 hGm_u
    · linarith [matchedG_strict_Ici hA2 hb (hψ_gt u).le hu_vm.le hlt, hψ_eq u]
  have hlt_vp : ψ u < vp := by
    by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
    · rw [heq, hψ_eq u] at hGp_u; exact lt_irrefl 0 hGp_u
    · linarith [matchedG_strict_Ici hA2 hb hu_vp.le (hψ_gt u).le hlt, hψ_eq u]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (ε / 2) ((ψ u0 - u0) / 2)]

/-- Existence and uniqueness of a positive ordered solution $(q_1, q_2)$ with $0 < q_1 < q_2$ to
the dimensionless coupled Gaussian–error-function system for $A_1, A_2, a, b > 0$. -/
theorem existsUnique_reduced_matched_root {A1 A2 a b : ℝ}
    (hA1 : 0 < A1) (hA2 : 0 < A2) (ha : 0 < a) (hb : 0 < b) :
    ∃! q : ℝ × ℝ, 0 < q.1 ∧ q.1 < q.2 ∧
      A1 * (Real.exp (-(a * q.1) ^ 2) / erf (a * q.1)) =
        Real.exp (-q.1 ^ 2) / (erf q.2 - erf q.1) ∧
      Real.exp (-q.2 ^ 2) / (erf q.2 - erf q.1) =
        A2 * (Real.exp (-(b * q.2) ^ 2) / erfc (b * q.2)) := by
  choose ψ hψ_spec hψ_uniq using fun u : ℝ ↦ existsUnique_matchedG_root hA2 hb u
  have hψ_gt : ∀ u, u < ψ u := fun u ↦ (hψ_spec u).1
  have hψ_eq : ∀ u, matchedG A2 b u (ψ u) = 0 := fun u ↦ (hψ_spec u).2
  obtain ⟨_, hδ_anti, hψ_cont⟩ := matchedG_root_curve_props hA2 hb hψ_gt hψ_eq
  let L : ℝ → ℝ := fun u ↦ A1 * (Real.exp (-(a * u) ^ 2) / erf (a * u))
  let R : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2) / (erf (ψ u) - erf u)
  have hL_anti : StrictAntiOn L (Ioi 0) := fun u1 hu1 u2 hu2 h12 ↦ by
    dsimp only [L]; refine mul_lt_mul_of_pos_left ?_ hA1
    have h1 : 0 < u1 := hu1; have h2 : 0 < u2 := hu2
    have hnum := Real.exp_strictMono (neg_lt_neg (sq_lt_sq' (a := a * u1) (b := a * u2)
      (by nlinarith) (by nlinarith)))
    have hp1 : 0 < erf (a * u1) := erf_pos (mul_pos ha h1)
    exact (div_lt_div_of_pos_left (Real.exp_pos (-(a * u2) ^ 2)) hp1
      (strictMono_erf (mul_lt_mul_of_pos_left h12 ha))).trans (div_lt_div_of_pos_right hnum hp1)
  have hR_inv : ∀ u, R u = (Real.exp (u ^ 2) * (erf (ψ u) - erf u))⁻¹ := fun u ↦ by
    dsimp only [R]; rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
  have hR_mono : StrictMonoOn R (Ici 0) := fun u1 hu1 u2 hu2 h12 ↦ by
    rw [hR_inv u1, hR_inv u2, inv_lt_inv₀
      (mul_pos (Real.exp_pos _) (sub_pos.mpr (strictMono_erf (hψ_gt u1))))
      (mul_pos (Real.exp_pos _) (sub_pos.mpr (strictMono_erf (hψ_gt u2)))),
      exp_sq_mul_erf_sub_erf, exp_sq_mul_erf_sub_erf]
    exact mul_lt_mul_of_pos_left (integral_exp_linear_sub_sq_lt
      (sub_pos.mpr (hψ_gt u2)) (hδ_anti hu1 hu2 h12).le (by linarith)) (by positivity)
  have hL_cont : ContinuousOn L (Ioi 0) := ContinuousOn.mul continuousOn_const (ContinuousOn.div
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).pow 2).neg).continuousOn
    (continuous_erf.comp (continuous_const.mul continuous_id)).continuousOn
    fun u hu ↦ (erf_pos (mul_pos ha hu)).ne')
  have hR_cont : ContinuousOn R (Ici 0) := (Real.continuous_exp.comp
    (continuous_pow 2).neg).continuousOn.div ((continuous_erf.continuousOn.comp hψ_cont
      fun _ _ ↦ mem_univ _).sub continuous_erf.continuousOn) fun u _ ↦
      (sub_pos.mpr (strictMono_erf (hψ_gt u))).ne'
  have hL_top : Tendsto L (𝓝[>] 0) atTop := by
    have hnum : Tendsto (fun u : ℝ ↦ A1 * Real.exp (-(a * u) ^ 2)) (𝓝[>] 0) (𝓝 A1) := by
      simpa using (show ContinuousAt (fun u : ℝ ↦ A1 * Real.exp (-(a * u) ^ 2)) 0 by
        fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun u : ℝ ↦ erf (a * u)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (show ContinuousAt (fun u : ℝ ↦ erf (a * u)) 0
        by fun_prop).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ hu ↦ erf_pos (mul_pos ha hu)⟩
    refine (hnum.pos_mul_atTop hA1 (tendsto_inv_nhdsGT_zero.comp hden)).congr fun u ↦ ?_
    dsimp [L, Function.comp_def]; rw [div_eq_mul_inv, mul_assoc]
  have hL_bot : Tendsto L atTop (𝓝 0) := by
    have hnum : Tendsto (fun u : ℝ ↦ A1 * Real.exp (-(a * u) ^ 2)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.const_mul_atTop ha))))
    have hdiv := hnum.div (tendsto_erf_atTop.comp (tendsto_id.const_mul_atTop ha)) one_ne_zero
    rw [zero_div] at hdiv; exact hdiv.congr fun u ↦ by dsimp [L]; rw [mul_div_assoc]
  have hR_top : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr Real.pi_pos))
    filter_upwards [eventually_gt_atTop 0] with u hu
    have herfc_gt : erf (ψ u) - erf u < erfc u := by rw [erfc_def]; linarith [erf_lt_one (ψ u)]
    have hle1 : Real.sqrt Real.pi * u ≤ (Real.exp (u ^ 2) * erfc u)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (mul_pos (Real.exp_pos _) (erfc_pos _))]
      simpa [one_div] using exp_sq_mul_erfc_le_inv hu
    have hle2 : (Real.exp (u ^ 2) * erfc u)⁻¹ < R u := by
      rw [hR_inv u, inv_lt_inv₀ (mul_pos (Real.exp_pos _) (erfc_pos _))
        (mul_pos (Real.exp_pos _) (sub_pos.mpr (strictMono_erf (hψ_gt u))))]
      exact mul_lt_mul_of_pos_left herfc_gt (Real.exp_pos _)
    exact hle1.trans hle2.le
  obtain ⟨u1, h1, h2⟩ := ((hL_top.eventually (eventually_gt_atTop (R 1))).and
    (Ioc_mem_nhdsGT (a := (1 : ℝ)) (b := (0 : ℝ)) one_pos)).exists
  have hR_u1 : R u1 ≤ R 1 := hR_mono.monotoneOn h2.1.le zero_le_one h2.2
  obtain ⟨u2, hu2_ge, hL1, hR1⟩ := ((eventually_ge_atTop u1).and ((hL_bot.eventually
    (gt_mem_nhds one_pos)).and (hR_top.eventually (eventually_ge_atTop 1)))).exists
  have hF_cont : ContinuousOn (fun u ↦ L u - R u) (Icc u1 u2) :=
    (hL_cont.mono fun u (hu : u ∈ Icc u1 u2) ↦ h2.1.trans_le hu.1).sub
      (hR_cont.mono fun u (hu : u ∈ Icc u1 u2) ↦ h2.1.le.trans hu.1)
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hu2_ge hF_cont
    (show (0 : ℝ) ∈ Icc (L u2 - R u2) (L u1 - R u1) from ⟨by linarith, by linarith⟩)
  have hu_pos : 0 < u := h2.1.trans_le hu_mem.1
  have hG_eq_iff : ∀ w1 w2 : ℝ, w1 < w2 → (Real.exp (-w2 ^ 2) / (erf w2 - erf w1) =
      A2 * (Real.exp (-(b * w2) ^ 2) / erfc (b * w2)) ↔ matchedG A2 b w1 w2 = 0) := by
    intro w1 w2 _
    have hL_id : Real.exp (-w2 ^ 2) / (erf w2 - erf w1) =
        (Real.exp (w2 ^ 2) * (erf w2 - erf w1))⁻¹ := by rw [Real.exp_neg, mul_inv, div_eq_mul_inv]
    have hR_id : A2 * (Real.exp (-(b * w2) ^ 2) / erfc (b * w2)) =
        (1 / A2 * (Real.exp ((b * w2) ^ 2) * erfc (b * w2)))⁻¹ := by
      rw [Real.exp_neg, one_div, mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
    rw [hL_id, hR_id, inv_inj, matchedG_def]; exact sub_eq_zero.symm
  refine ⟨(u, ψ u), ⟨hu_pos, hψ_gt u, sub_eq_zero.mp hu_eq,
    (hG_eq_iff u (ψ u) (hψ_gt u)).mpr (hψ_eq u)⟩, ?_⟩
  rintro ⟨w1, w2⟩ ⟨hw1_pos, hw12, hw_eq1, hw_eq2⟩
  have hw2 : w2 = ψ w1 := hψ_uniq w1 w2 ⟨hw12, (hG_eq_iff w1 w2 hw12).mp hw_eq2⟩
  subst hw2
  have hw1_eq_u : w1 = u := by
    have hLR_w1 : L w1 - R w1 = 0 := sub_eq_zero.mpr hw_eq1
    rcases lt_trichotomy w1 u with hlt | rfl | hgt
    · exfalso; linarith [hL_anti hw1_pos hu_pos hlt, hR_mono hw1_pos.le hu_pos.le hlt]
    · rfl
    · exfalso; linarith [hL_anti hu_pos hw1_pos hgt, hR_mono hu_pos.le hw1_pos.le hgt]
  subst hw1_eq_u; rfl

/-- Global existence and uniqueness of the equal-density similarity constants
$(\lambda_s, \lambda_l)$ for arbitrary positive thermophysical parameters and boundary/initial
temperatures $T_0 < T^{\mathrm{sol}}$ and $T^{\mathrm{liq}} < T_i$. -/
theorem existsUnique_matchedTranscendentalRoot (p : ThermophysicalParams) {T0 Ti : ℝ}
    (hT0 : T0 < p.Tsol) (hTi : p.Tliq < Ti) :
    ∃! pair : ℝ × ℝ, IsMatchedTranscendentalRoot p T0 Ti pair.1 pair.2 := by
  have hαS := Real.sqrt_pos.mpr p.αS_pos; have hαM := Real.sqrt_pos.mpr p.αM_pos
  have hαL := Real.sqrt_pos.mpr p.αL_pos
  let KS : ℝ := p.κS * (p.Tsol - T0) / Real.sqrt p.αS; let KM : ℝ := p.κM * p.ΔT / Real.sqrt p.αM
  let KL : ℝ := p.κL * (Ti - p.Tliq) / Real.sqrt p.αL
  have hKS : 0 < KS := div_pos (mul_pos p.hκS (sub_pos.mpr hT0)) hαS
  have hKM : 0 < KM := div_pos (mul_pos p.hκM p.ΔT_pos) hαM
  have hKL : 0 < KL := div_pos (mul_pos p.hκL (sub_pos.mpr hTi)) hαL
  let A1 : ℝ := KS / KM; let A2 : ℝ := KL / KM
  let a : ℝ := Real.sqrt p.αM / Real.sqrt p.αS; let b : ℝ := Real.sqrt p.αM / Real.sqrt p.αL
  obtain ⟨q, hq, hq_uniq⟩ := existsUnique_reduced_matched_root
    (div_pos hKS hKM) (div_pos hKL hKM) (div_pos hαM hαS) (div_pos hαM hαL)
  have hiff : ∀ ls ll : ℝ, IsMatchedTranscendentalRoot p T0 Ti ls ll ↔
      (0 < ls / Real.sqrt p.αM ∧ ls / Real.sqrt p.αM < ll / Real.sqrt p.αM ∧
        A1 * (Real.exp (-(a * (ls / Real.sqrt p.αM)) ^ 2) / erf (a * (ls / Real.sqrt p.αM))) =
          Real.exp (-(ls / Real.sqrt p.αM) ^ 2) /
            (erf (ll / Real.sqrt p.αM) - erf (ls / Real.sqrt p.αM)) ∧
        Real.exp (-(ll / Real.sqrt p.αM) ^ 2) /
          (erf (ll / Real.sqrt p.αM) - erf (ls / Real.sqrt p.αM)) =
          A2 * (Real.exp (-(b * (ll / Real.sqrt p.αM)) ^ 2) /
            erfc (b * (ll / Real.sqrt p.αM)))) := fun ls ll ↦ by
    rw [isMatchedTranscendentalRoot_def, show a * (ls / Real.sqrt p.αM) = ls / Real.sqrt p.αS by
      dsimp [a]; field_simp [hαM.ne', hαS.ne'], show b * (ll / Real.sqrt p.αM) =
      ll / Real.sqrt p.αL by dsimp [b]; field_simp [hαM.ne', hαL.ne']]
    simp only [div_pow, Real.sq_sqrt p.αS_pos.le, Real.sq_sqrt p.αL_pos.le,
      Real.sq_sqrt p.αM_pos.le]
    refine and_congr (div_pos_iff_of_pos_right hαM).symm
      (and_congr (div_lt_div_iff_of_pos_right hαM).symm (and_congr ?_ ?_))
    · change KS * _ = KM * _ ↔ A1 * _ = _
      exact ⟨fun h ↦ by dsimp [A1]; rw [div_mul_eq_mul_div, h]; field_simp [hKM.ne'], fun h ↦ by
        dsimp [A1] at h; rw [div_mul_eq_mul_div, div_eq_iff hKM.ne'] at h; rw [h, mul_comm _ KM]⟩
    · change KM * _ = KL * _ ↔ _ = A2 * _
      refine ⟨fun h ↦ by dsimp [A2]; rw [div_mul_eq_mul_div, ← h]; field_simp [hKM.ne'],
        fun h ↦ ?_⟩
      dsimp [A2] at h; rw [div_mul_eq_mul_div, eq_div_iff hKM.ne'] at h; rw [← h, mul_comm _ KM]
  refine ⟨(Real.sqrt p.αM * q.1, Real.sqrt p.αM * q.2), ?_, ?_⟩
  · dsimp only; rw [hiff, mul_div_cancel_left₀ _ hαM.ne', mul_div_cancel_left₀ _ hαM.ne']
    exact hq
  · rintro ⟨ls, ll⟩ hroot; rw [hiff] at hroot
    have heq := hq_uniq (ls / Real.sqrt p.αM, ll / Real.sqrt p.αM) hroot
    exact Prod.ext (((div_eq_iff hαM.ne').mp (congrArg Prod.fst heq)).trans (mul_comm _ _))
      (((div_eq_iff hαM.ne').mp (congrArg Prod.snd heq)).trans (mul_comm _ _))

/-- Existence and uniqueness of the equal-density similarity constants $(\lambda_s, \lambda_l)$
for any `BoundaryTempParams`. -/
theorem existsUnique_matchedTranscendentalRoot_boundaryTemp (p : BoundaryTempParams) :
    ∃! pair : ℝ × ℝ,
      IsMatchedTranscendentalRoot p.toThermophysicalParams p.T0 p.Ti pair.1 pair.2 :=
  existsUnique_matchedTranscendentalRoot p.toThermophysicalParams p.hT0 p.hTi

/-- Concrete benchmark instantiation: for every $\Delta T \in (0, 90)$, the equal-density
aluminum benchmark `aluminumEqualDensity` admits a unique similarity root
$(\lambda_s, \lambda_l)$ satisfying $0 < \lambda_s < \lambda_m < \lambda_l$. -/
theorem aluminumEqualDensity_has_unique_similarity_root (ΔT : ℝ) (hΔT : 0 < ΔT)
    (hΔT_lt : ΔT < 90) :
    ∃! pair : ℝ × ℝ, IsMatchedTranscendentalRoot
        (aluminumEqualDensity ΔT hΔT hΔT_lt).toThermophysicalParams
        (aluminumEqualDensity ΔT hΔT hΔT_lt).T0 (aluminumEqualDensity ΔT hΔT hΔT_lt).Ti
        pair.1 pair.2 ∧ 0 < pair.1 ∧
      pair.1 < lambdaMMatched (aluminumEqualDensity ΔT hΔT hΔT_lt) pair.1 pair.2 ∧
      lambdaMMatched (aluminumEqualDensity ΔT hΔT hΔT_lt) pair.1 pair.2 < pair.2 := by
  let p := aluminumEqualDensity ΔT hΔT hΔT_lt
  obtain ⟨pair, hroot, huniq⟩ := existsUnique_matchedTranscendentalRoot_boundaryTemp p
  have hroot' := hroot; rw [isMatchedTranscendentalRoot_def] at hroot'
  refine ⟨pair, ⟨hroot, hroot'.1, lambdas_lt_lambdaMMatched p hroot'.2.1,
    lambdaMMatched_lt_lambdal p hroot'.2.1⟩, fun q hq ↦ huniq q hq.1⟩

end Papers.arxiv_2608_00960
