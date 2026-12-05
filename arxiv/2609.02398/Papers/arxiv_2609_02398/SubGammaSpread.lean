module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
"Convex Order Comparisons for Sub-Gamma Random Variables",
arXiv:2609.02398 (2026-09-02), https://arxiv.org/abs/2609.02398v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Probability.Concentration.KearnsSaul
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_02398.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2609_02398.FiniteWindowKearnsSaul
import Papers.arxiv_2609_02398.Hinge
import Papers.arxiv_2609_02398.LaplaceTransport
import Papers.arxiv_2609_02398.TwoPointEdge

/-!
# Sub-Gamma Two-Point Spread Bounds, Variational Identity, and Binding Geometry

This module formalizes the two-point spread bounds, variational characterization of the optimal
Laplace comparison constant, fixed-weight cumulant-inversion representation, interior enlargement,
binding dichotomy, and explicit upper-bound evaluation for the two-sided sub-Gamma class
(`arXiv:2609.02398v1`, Appendix B):

1. **Three spread bounds (`lem:sgspread`, `eqn:sgvariance`, `eqn:sginterior`, `eqn:sgquad`)**:
   `subGamma_mul_one_sub_mul_spread_sq_le_one`, `subGamma_spread_le_variance`,
   `subGamma_spread_le_interior`, `subGamma_spread_le_quadratic`, and
   `subGamma_spread_le_two_of_half`.
2. **Variational identity (`prop:sgvar`, `eqn:sgnumax`, `eqn:sgvarcond`, `eqn:sgvarformula`)**:
   `subGammaMaxSpread`, `subGammaRatio`, interval structure and attainment, reflection and
   monotonicity, `isAdmissibleSubGamma_one_iff_forall_le`, `bddAbove_subGammaRatio`,
   `subGammaOptConst_one_eq_sSup`, `isAdmissibleSubGamma_subGammaOptConst`, and
   `isLeast_isAdmissibleSubGamma`.
3. **Exact fixed-weight formula (`prop:sgfixedp`, `eqn:sgfixedp`, `eqn:sgnested`)**:
   `bernoulliCgfInv`, `subGammaMaxSpread_eq_iInf_freq`, `subGammaMaxSpread_eq_iInf_theta`, and
   `subGammaOptConst_one_eq_nested`.
4. **Interior enlargement and binding dichotomy (`lem:sgenlarge`, `lem:sgbinding`)**:
   `exists_gt_one_hasTwoSidedSubGammaMGF_mul`, `subGammaMaxSpread_half`, and
   `subGammaMaxSpread_binding`.
5. **Closed-form upper-bound evaluation (`lem:sgMeval`, `eqn:sgM`, `eqn:sgMpiecewise`)**:
   `sgLogThresholdA0`, `sgUpperFun`, `bddAbove_sgUpperFun_range`, `div_le_sgUpperFun_of_mem_Ici`,
   and `sgUpperFun_eq_piecewise`.

## Main declarations

* `subGamma_mul_one_sub_mul_spread_sq_le_one`, `subGamma_spread_le_variance`,
  `subGamma_spread_le_interior`, `subGamma_spread_le_quadratic`, `subGamma_spread_le_two_of_half`
* `subGammaMaxSpread`, `subGammaMaxSpread_def`, `subGammaMaxSpread_apply`, `subGammaRatio`,
  `subGammaRatio_def`, `subGammaRatio_apply`, `subGammaRatio_half`, `subGammaMaxSpread_bddAbove`,
  `two_le_subGammaMaxSpread`, `subGammaMaxSpread_pos`, `subGammaMaxSpread_le_variance`,
  `hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread`,
  `hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread`, `subGammaMaxSpread_one_sub`,
  `monotoneOn_subGammaMaxSpread_right`, `isAdmissibleSubGamma_one_iff_forall_le`,
  `isAdmissibleSubGamma_one_iff_forall_subGammaRatio_le`, `subGammaRatio_le_add_sqrt`,
  `bddAbove_subGammaRatio`, `subGammaOptConst_one_eq_sSup`,
  `isAdmissibleSubGamma_subGammaOptConst`, `isLeast_isAdmissibleSubGamma`
* `bernoulliCgfInv`, `bernoulliCgfInv_def`, `bernoulliCgfInv_apply`,
  `bernoulliCenteredCgf_bernoulliCgfInv`, `bernoulliCgfInv_bernoulliCenteredCgf`,
  `bernoulliCenteredCgf_le_iff_le_bernoulliCgfInv`, `subGammaMaxSpread_eq_iInf_freq`,
  `subGammaMaxSpread_eq_iInf_theta`, `subGammaOptConst_one_eq_nested`
* `exists_gt_one_hasTwoSidedSubGammaMGF_mul`, `subGammaMaxSpread_half`,
  `subGammaMaxSpread_binding`
* `sgLogThresholdA0`, `sgLogThresholdA0_def`, `sgLogThresholdA0_pos`, `sgUpperFun`,
  `sgUpperFun_def`, `bddAbove_sgUpperFun_range`, `div_le_sgUpperFun_of_mem_Ici`,
  `sgUpperFun_eq_piecewise`

## Source correspondence

Read against `sections/app_sg.tex` and
`sections/results_sg.tex` (`arXiv:2609.02398v1`):

* `\label{lem:sgspread}`,
  `\label{eqn:sgquad}`: `subGamma_mul_one_sub_mul_spread_sq_le_one`,
  `subGamma_spread_le_variance`, `subGamma_spread_le_interior`, `subGamma_spread_le_quadratic`,
  `subGamma_spread_le_two_of_half`.
* `\label{prop:sgvar}`,
  `\label{eqn:sgvarformula}`: `subGammaMaxSpread`, `subGammaRatio`,
  `isAdmissibleSubGamma_one_iff_forall_le`, `bddAbove_subGammaRatio`,
  `subGammaOptConst_one_eq_sSup`, `isAdmissibleSubGamma_subGammaOptConst`,
  `isLeast_isAdmissibleSubGamma`.
* `\label{prop:sgfixedp}`,
  `\label{eqn:sgnestedbody}`: `bernoulliCgfInv`, `subGammaMaxSpread_eq_iInf_freq`,
  `subGammaMaxSpread_eq_iInf_theta`, `subGammaOptConst_one_eq_nested`.
* `\label{lem:sgenlarge}`, `\label{eqn:sgslack}`: `exists_gt_one_hasTwoSidedSubGammaMGF_mul`.
* `\label{lem:sgbinding}`, `\label{eqn:sgtangder}`:
  `subGammaMaxSpread_half`, `subGammaMaxSpread_binding`.
* `\label{lem:sgMeval}`, `\label{eqn:sgMpiecewise}`: `sgLogThresholdA0`,
  `sgUpperFun`, `sgUpperFun_eq_piecewise`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2609_02398

section CgfTaylorHelpers

private lemma integrableExpSet_eq_univ_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : AEMeasurable Y P)
    {M : ℝ} (hM : ∀ᵐ ω ∂P, |Y ω| ≤ M) :
    integrableExpSet Y P = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true]
  change Integrable (fun ω ↦ Real.exp (t * Y ω)) P
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (t * Y ω)) P :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
      hY_meas).aestronglyMeasurable
  refine Integrable.of_bound hm (Real.exp (|t| * max M 0)) ?_
  filter_upwards [hM] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc t * Y ω ≤ |t * Y ω| := le_abs_self _
    _ = |t| * |Y ω| := abs_mul t (Y ω)
    _ ≤ |t| * max M 0 := mul_le_mul_of_nonneg_left (hω.trans (le_max_left M 0)) (abs_nonneg t)

private lemma integrable_exp_mul_of_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (huniv : integrableExpSet Y P = Set.univ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
  have ht : t ∈ integrableExpSet Y P := huniv ▸ Set.mem_univ t
  exact ht

private lemma continuous_cgf_of_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (huniv : integrableExpSet Y P = Set.univ) : Continuous (cgf Y P) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (analyticAt_cgf (by rw [huniv, interior_univ]; trivial)).continuousAt

private lemma continuous_iteratedDeriv_two_cgf_of_univ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (huniv : integrableExpSet Y P = Set.univ) :
    Continuous (iteratedDeriv 2 (cgf Y P)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have han : AnalyticOnNhd ℝ (iteratedDeriv 2 (cgf Y P)) (interior (integrableExpSet Y P)) := by
    rw [iteratedDeriv_eq_iterate]
    exact analyticOnNhd_cgf.iterated_deriv 2
  exact (han t (by rw [huniv, interior_univ]; trivial)).continuousAt

private lemma iteratedDeriv_two_cgf_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (huniv : integrableExpSet Y P = Set.univ)
    (hmean : ∫ ω, Y ω ∂P = 0) :
    iteratedDeriv 2 (cgf Y P) 0 = ∫ ω, Y ω ^ 2 ∂P := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet Y P) := by
    rw [huniv, interior_univ]; trivial
  rw [iteratedDeriv_two_cgf h0, deriv_cgf_zero h0, hmean, zero_div, sq, mul_zero, sub_zero]
  simp [mgf]

private lemma sqrt_two_mul_div_le {u c : ℝ} (hc : 0 < c) (hcu : c ≤ u) :
    Real.sqrt (2 * u) / (u + (1 - Real.log 2)) ≤ Real.sqrt (2 / c) := by
  have hu : 0 < u := hc.trans_le hcu
  have hd : 0 < 1 - Real.log 2 := by
    have hlt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp one_ne_zero]
    exact sub_pos.mpr hlt
  have hsqrt_eq : Real.sqrt (2 * u) / u = Real.sqrt (2 / u) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * u) / u), div_pow,
      Real.sq_sqrt (by positivity), show 2 * u / u ^ 2 = 2 / u by field_simp [hu.ne']]
  calc Real.sqrt (2 * u) / (u + (1 - Real.log 2))
      ≤ Real.sqrt (2 * u) / u := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hu (by linarith)
    _ = Real.sqrt (2 / u) := hsqrt_eq
    _ ≤ Real.sqrt (2 / c) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hc hcu)

end CgfTaylorHelpers

/-! ### 1. Three spread bounds (`lem:sgspread`, `eqn:sgvariance`, `eqn:sginterior`, `eqn:sgquad`) -/

section SpreadBounds

private lemma integrableExpSet_twoPointLaw (p ν : ℝ) :
    integrableExpSet id (twoPointLaw p ν) = Set.univ := by
  ext l; simp only [Set.mem_univ, iff_true]; exact integrable_twoPointLaw p ν _

private lemma cgf_id_twoPointLaw_eq {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (ν l : ℝ) :
    cgf id (twoPointLaw p ν) l = bernoulliCenteredCgf p (l * ν) := by
  rw [cgf, mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hp ν l, Real.log_exp]

/-- Variance-limit spread bound (`lem:sgspread`): for `p ∈ (0, 1)`, `ν > 0`, `a > 0`,
if `twoPointLaw p ν ∈ SG(1, a)`, then `p * (1 - p) * ν ^ 2 ≤ 1`. -/
theorem subGamma_mul_one_sub_mul_spread_sq_le_one {p ν a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (_hν : 0 < ν) (ha : 0 < a)
    (h : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)) :
    p * (1 - p) * ν ^ 2 ≤ 1 := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  have huniv := integrableExpSet_twoPointLaw p ν
  have hmean : ∫ x, x ∂twoPointLaw p ν = 0 := integral_id_twoPointLaw hpIcc ν
  have h0 : iteratedDeriv 2 (cgf id (twoPointLaw p ν)) 0 = p * (1 - p) * ν ^ 2 := by
    rw [iteratedDeriv_two_cgf_zero huniv hmean]
    simpa only [id_eq] using integral_sq_twoPointLaw hpIcc ν
  have hcont : ContinuousAt (iteratedDeriv 2 (cgf id (twoPointLaw p ν))) 0 :=
    (continuous_iteratedDeriv_two_cgf_of_univ huniv).continuousAt
  by_contra! hgt
  set η : ℝ := (1 + p * (1 - p) * ν ^ 2) / 2
  have h1_lt : 1 < η := by dsimp [η]; linarith
  have hη_lt : η < p * (1 - p) * ν ^ 2 := by dsimp [η]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (p * (1 - p) * ν ^ 2 - η)
    (sub_pos.mpr hη_lt)
  have hη_inv : 0 < 1 - η⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h1_lt)
  set t : ℝ := min (δ / 2) ((1 - η⁻¹) / (2 * a))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have hat_lt : a * t < 1 - η⁻¹ := by
    calc a * t ≤ a * ((1 - η⁻¹) / (2 * a)) := mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
      _ = (1 - η⁻¹) / 2 := by field_simp [ha.ne']
      _ < 1 - η⁻¹ := by linarith
  have hat_lt1 : (Real.toNNReal a : ℝ) * t < 1 := by
    rw [Real.coe_toNNReal a ha.le]; linarith [inv_pos.mpr (zero_lt_one.trans h1_lt)]
  have hs : Set.Icc 0 t ⊆ interior (integrableExpSet id (twoPointLaw p ν)) := by
    rw [huniv, interior_univ]; exact Set.subset_univ _
  obtain ⟨u, hu, hu_eq⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht_pos hmean hs
  have hcgf_le : cgf id (twoPointLaw p ν) t ≤ t ^ 2 / (2 * (1 - a * t)) := by
    have h1 := h.right.cgf_le ht_pos.le hat_lt1
    rwa [Real.coe_toNNReal a ha.le, NNReal.coe_one, one_mul] at h1
  have hu_eq' : cgf id (twoPointLaw p ν) t =
      iteratedDeriv 2 (cgf id (twoPointLaw p ν)) u * t ^ 2 / 2 := hu_eq
  rw [hu_eq'] at hcgf_le
  have h1at : 0 < 1 - a * t := by
    rw [Real.coe_toNNReal a ha.le] at hat_lt1; exact sub_pos.mpr hat_lt1
  have hderiv_le : iteratedDeriv 2 (cgf id (twoPointLaw p ν)) u ≤ (1 - a * t)⁻¹ := by
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    refine le_of_mul_le_mul_right ?_ ht2
    calc iteratedDeriv 2 (cgf id (twoPointLaw p ν)) u * (t ^ 2 / 2)
        = iteratedDeriv 2 (cgf id (twoPointLaw p ν)) u * t ^ 2 / 2 := by ring
      _ ≤ t ^ 2 / (2 * (1 - a * t)) := hcgf_le
      _ = (1 - a * t)⁻¹ * (t ^ 2 / 2) := by field_simp [h1at.ne']
  have hinv_lt_η : (1 - a * t)⁻¹ < η :=
    (inv_lt_comm₀ h1at (zero_lt_one.trans h1_lt)).mpr (by linarith)
  have hu_dist : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2.trans ((min_le_left _ _).trans_lt (by linarith))
  have hdu := hδ hu_dist
  rw [Real.dist_eq, h0] at hdu
  linarith [(abs_lt.mp hdu).1]

/-- Variance spread bound (`eqn:sgvariance`): for `p ∈ (0, 1)`, `ν > 0`, `a > 0`,
if `twoPointLaw p ν ∈ SG(1, a)`, then `ν ≤ (Real.sqrt (p * (1 - p)))⁻¹`. -/
theorem subGamma_spread_le_variance {p ν a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hν : 0 < ν)
    (ha : 0 < a) (h : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)) :
    ν ≤ (Real.sqrt (p * (1 - p)))⁻¹ := by
  have hp1p : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hsq : p * (1 - p) * ν ^ 2 ≤ 1 :=
    subGamma_mul_one_sub_mul_spread_sq_le_one hp hν ha h
  have hν_sq : ν ^ 2 ≤ (p * (1 - p))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hp1p]; linarith
  calc ν = Real.sqrt (ν ^ 2) := (Real.sqrt_sq hν.le).symm
    _ ≤ Real.sqrt ((p * (1 - p))⁻¹) := Real.sqrt_le_sqrt hν_sq
    _ = (Real.sqrt (p * (1 - p)))⁻¹ := Real.sqrt_inv _

/-- Optimized interior-frequency spread bound (`eqn:sginterior`): for `p ∈ (0, 1)`, `a > 0`,
if `twoPointLaw p ν ∈ SG(1, a)`, then
`(1 - p) * ν ≤ a * Real.log (1 / p) + Real.sqrt (2 * Real.log (1 / p))`. -/
theorem subGamma_spread_le_interior {p ν a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 < a) (h : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)) :
    (1 - p) * ν ≤ a * Real.log (1 / p) + Real.sqrt (2 * Real.log (1 / p)) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  set ℓ : ℝ := Real.log (1 / p)
  have hℓ : 0 < ℓ := Real.log_pos ((one_lt_div hp.1).mpr hp.2)
  set x : ℝ := a * Real.sqrt (2 * ℓ)
  have hx : 0 < x := mul_pos ha (Real.sqrt_pos.mpr (by positivity))
  set θ : ℝ := x / (1 + x)
  have hθ0 : 0 < θ := div_pos hx (by positivity)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1θ : 1 - θ = (1 + x)⁻¹ := by dsimp [θ]; field_simp [(by positivity : 1 + x ≠ 0)]; ring
  have hca : (Real.toNNReal a : ℝ) * (θ / a) < 1 := by
    rw [Real.coe_toNNReal a ha.le, mul_div_cancel₀ _ ha.ne']; exact hθ1
  have hmgf := h.right.mgf_le (div_pos hθ0 ha).le hca
  rw [NNReal.coe_one, Real.coe_toNNReal a ha.le, one_mul, mgf_id_twoPointLaw hpIcc ν (θ / a)]
    at hmgf
  have hlow : p * Real.exp (θ / a * (1 - p) * ν) ≤
      Real.exp ((θ / a) ^ 2 / (2 * (1 - a * (θ / a)))) := by
    linarith [mul_nonneg (sub_pos.mpr hp.2).le (Real.exp_pos (-(θ / a) * p * ν)).le]
  have hexp_le : Real.exp (θ / a * (1 - p) * ν) ≤
      Real.exp ((θ / a) ^ 2 / (2 * (1 - θ))) / p := by
    rw [le_div_iff₀' hp.1]; exact hlow.trans_eq (by congr 2; field_simp [ha.ne'])
  have hlog_le : θ / a * (1 - p) * ν ≤ (θ / a) ^ 2 / (2 * (1 - θ)) + ℓ := by
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_div (Real.exp_pos _).ne' hp.1.ne', Real.log_exp] at hlog
    have hℓ_eq : -Real.log p = ℓ := by simp [ℓ, one_div]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_le (div_pos ha hθ0).le
  have hstep : (1 - p) * ν ≤ θ / (2 * a * (1 - θ)) + a * ℓ / θ := by
    refine le_trans (le_of_eq (by field_simp [ha.ne', hθ0.ne'])) (hmul.trans_eq ?_)
    field_simp [ha.ne', hθ0.ne', (sub_pos.mpr hθ1).ne']
  have h1 : θ / (2 * a * (1 - θ)) = Real.sqrt (2 * ℓ) / 2 := by
    rw [h1θ]; dsimp [θ, x]; field_simp [ha.ne', (by positivity : 1 + a * Real.sqrt (2 * ℓ) ≠ 0)]
  have h2 : a * ℓ / θ = a * ℓ + Real.sqrt (2 * ℓ) / 2 := by
    dsimp [θ, x]
    have hsq : Real.sqrt (2 * ℓ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnum : a * ℓ / (a * Real.sqrt (2 * ℓ) / (1 + a * Real.sqrt (2 * ℓ))) =
        (ℓ * (1 + a * Real.sqrt (2 * ℓ))) / Real.sqrt (2 * ℓ) := by field_simp [ha.ne', hsq]
    rw [hnum, eq_comm]
    calc a * ℓ + Real.sqrt (2 * ℓ) / 2
        = (2 * a * ℓ * Real.sqrt (2 * ℓ) + (Real.sqrt (2 * ℓ)) ^ 2) / (2 * Real.sqrt (2 * ℓ)) := by
            field_simp [hsq]
      _ = (2 * a * ℓ * Real.sqrt (2 * ℓ) + 2 * ℓ) / (2 * Real.sqrt (2 * ℓ)) := by
            rw [Real.sq_sqrt (by positivity)]
      _ = (ℓ * (1 + a * Real.sqrt (2 * ℓ))) / Real.sqrt (2 * ℓ) := by ring
  linarith [hstep]

/-- Kearns–Saul quadratic spread bound (`eqn:sgquad`): for `p ∈ (0, 1 / 2)`, `ν > 0`, `a > 0`,
if `twoPointLaw p ν ∈ SG(1, a)`, then `ν ≤ a * bernoulliLogOdds p + √(...)`. -/
theorem subGamma_spread_le_quadratic {p ν a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hν : 0 < ν) (ha : 0 < a)
    (h : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)) :
    ν ≤ a * ProbabilityTheory.bernoulliLogOdds p +
      Real.sqrt (a ^ 2 * ProbabilityTheory.bernoulliLogOdds p ^ 2 +
        2 * ProbabilityTheory.bernoulliLogOdds p / (1 - 2 * p)) := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo
  set β : ℝ := ProbabilityTheory.bernoulliLogOdds p
  have hβ : 0 < β := bernoulliLogOdds_pos hp
  have hd : 0 < 1 - 2 * p := by linarith [hp.2]
  set lStar : ℝ := 2 * β / ν
  have hlStar : 0 < lStar := div_pos (mul_pos two_pos hβ) hν
  by_cases hwin : a⁻¹ ≤ lStar
  · have hν_le : ν ≤ 2 * a * β := by
      have h1 : a⁻¹ ≤ 2 * β / ν := hwin
      rw [le_div_iff₀ hν, inv_mul_le_iff₀ ha] at h1; linarith
    have hlt_sqrt : a * β < Real.sqrt (a ^ 2 * β ^ 2 + 2 * β / (1 - 2 * p)) := by
      rw [Real.lt_sqrt (mul_nonneg ha.le hβ.le)]
      have hpos : 0 < 2 * β / (1 - 2 * p) := div_pos (mul_pos two_pos hβ) hd
      linarith [show (a * β) ^ 2 = a ^ 2 * β ^ 2 by ring]
    linarith
  · have hl_lt : lStar < a⁻¹ := not_le.mp hwin
    have hca : (Real.toNNReal a : ℝ) * lStar < 1 := by
      rw [Real.coe_toNNReal a ha.le]; exact (lt_div_iff₀' ha).mp (by simpa [one_div] using hl_lt)
    have hcgf := h.right.cgf_le hlStar.le hca
    rw [Real.coe_toNNReal a ha.le, NNReal.coe_one, one_mul,
      cgf_id_twoPointLaw_eq hpIcc ν lStar, show lStar * ν = 2 * β from div_mul_cancel₀ _ hν.ne',
      bernoulliCenteredCgf_two_mul_bernoulliLogOdds hpIoo] at hcgf
    have hden_pos : 0 < 1 - a * lStar := by
      rw [Real.coe_toNNReal a ha.le] at hca; exact sub_pos.mpr hca
    have hmul : (1 - 2 * p) * β * (2 * (1 - a * lStar)) ≤ lStar ^ 2 :=
      (le_div_iff₀ (mul_pos two_pos hden_pos)).mp hcgf
    have hmul2 : ν ^ 2 * ((1 - 2 * p) * β * (2 * (1 - 2 * a * β / ν))) ≤
        ν ^ 2 * (2 * β / ν) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ν)
      simpa only [lStar, show a * (2 * β / ν) = 2 * a * β / ν by ring] using hmul
    have hsimp1 : ν ^ 2 * ((1 - 2 * p) * β * (2 * (1 - 2 * a * β / ν))) =
        2 * β * ((1 - 2 * p) * (ν ^ 2 - 2 * a * β * ν)) := by field_simp [hν.ne']
    have hsimp2 : ν ^ 2 * (2 * β / ν) ^ 2 = 2 * β * (2 * β) := by field_simp [hν.ne']
    rw [hsimp1, hsimp2] at hmul2
    have hdiv : ν ^ 2 - 2 * a * β * ν ≤ 2 * β / (1 - 2 * p) := by
      rw [le_div_iff₀ hd]
      have h2 := le_of_mul_le_mul_left hmul2 (mul_pos two_pos hβ)
      linarith
    have hsqrt : ν - a * β ≤ Real.sqrt (a ^ 2 * β ^ 2 + 2 * β / (1 - 2 * p)) :=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith

/-- Symmetric variance spread bound at `p = 1 / 2` (`lem:sgspread`): for `ν > 0`, `a > 0`,
if `twoPointLaw (1 / 2) ν ∈ SG(1, a)`, then `ν ≤ 2`. -/
theorem subGamma_spread_le_two_of_half {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (h : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw (1 / 2) ν)) : ν ≤ 2 := by
  have hle := subGamma_spread_le_variance (p := (1 / 2 : ℝ)) (by norm_num) hν ha h
  have hval : (Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)))⁻¹ = 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  linarith

end SpreadBounds

/-! ### 2. Variational identity (`prop:sgvar`, `eqn:sgnumax`, `eqn:sgvarcond`) -/

section VariationalIdentity

/-- Maximal spread `ν_{\max}^{\SG}(p, a)` of `Y_{p, ν} ∈ SG(1, a)` (`eqn:sgnumax`). -/
noncomputable def subGammaMaxSpread (p a : ℝ) : ℝ :=
  sSup {ν : ℝ | 0 < ν ∧ HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)}

/-- Function-level definitional unfolding of `subGammaMaxSpread`. -/
theorem subGammaMaxSpread_def :
    subGammaMaxSpread = fun p a ↦ sSup {ν : ℝ | 0 < ν ∧
      HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)} := by rfl

/-- Pointwise evaluation formula for `subGammaMaxSpread`. -/
theorem subGammaMaxSpread_apply (p a : ℝ) :
    subGammaMaxSpread p a = sSup {ν : ℝ | 0 < ν ∧
      HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)} := by rfl

/-- Normalized sub-Gamma ratio `R^{\SG}(p, a)` (`eqn:sgvarformula`). -/
noncomputable def subGammaRatio (p a : ℝ) : ℝ :=
  (1 - p) * subGammaMaxSpread p a / (1 + Real.log (1 / (2 * p)))

/-- Function-level definitional unfolding of `subGammaRatio`. -/
theorem subGammaRatio_def :
    subGammaRatio =
      fun p a ↦ (1 - p) * subGammaMaxSpread p a / (1 + Real.log (1 / (2 * p))) := by rfl

/-- Pointwise evaluation formula for `subGammaRatio`. -/
theorem subGammaRatio_apply (p a : ℝ) :
    subGammaRatio p a =
      (1 - p) * subGammaMaxSpread p a / (1 + Real.log (1 / (2 * p))) := by rfl

private lemma two_mem_subGammaSpreadSet {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    2 ∈ {ν : ℝ | 0 < ν ∧ HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)} := by
  have h2se := (inSubExpClass_twoPointLaw_iff_le_subExpMaxSpread hp ha (by norm_num)).mpr
    (two_le_subExpMaxSpread hp ha)
  have h2sg := h2se.hasTwoSidedSubGammaMGF
  rw [Real.toNNReal_one] at h2sg
  exact ⟨by norm_num, h2sg⟩

/-- Boundedness above of the feasible sub-Gamma spread set (`prop:sgvar`). -/
theorem subGammaMaxSpread_bddAbove {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    BddAbove {ν : ℝ | 0 < ν ∧
      HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)} :=
  ⟨(Real.sqrt (p * (1 - p)))⁻¹, fun _ hν ↦ subGamma_spread_le_variance hp hν.1 ha hν.2⟩

/-- Hoeffding lower bound (`prop:sgvar`): `2 ≤ subGammaMaxSpread p a` for `p ∈ (0, 1)` and `a > 0`.
-/
theorem two_le_subGammaMaxSpread {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    2 ≤ subGammaMaxSpread p a :=
  le_csSup (subGammaMaxSpread_bddAbove hp ha) (two_mem_subGammaSpreadSet hp ha)

/-- Positivity of `subGammaMaxSpread p a` for `p ∈ (0, 1)` and `a > 0`. -/
theorem subGammaMaxSpread_pos {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    0 < subGammaMaxSpread p a :=
  lt_of_lt_of_le (by norm_num) (two_le_subGammaMaxSpread hp ha)

/-- Variance upper bound on `subGammaMaxSpread` (`prop:sgvar`): for `p ∈ (0, 1)` and `a > 0`,
`subGammaMaxSpread p a ≤ (Real.sqrt (p * (1 - p)))⁻¹`. -/
theorem subGammaMaxSpread_le_variance {p a : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    subGammaMaxSpread p a ≤ (Real.sqrt (p * (1 - p)))⁻¹ :=
  csSup_le ⟨2, two_mem_subGammaSpreadSet hp ha⟩ fun _ hν ↦
    subGamma_spread_le_variance hp hν.1 ha hν.2

/-- Attainment of the supremum in `subGammaMaxSpread` (`prop:sgvar`):
`twoPointLaw p (subGammaMaxSpread p a) ∈ SG(1, a)` for `p ∈ (0, 1)` and `a > 0`. -/
theorem hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread {p a : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p (subGammaMaxSpread p a)) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  let S : Set ℝ :=
    {ν : ℝ | 0 < ν ∧ HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν)}
  have hmem_clos : subGammaMaxSpread p a ∈ closure S :=
    csSup_mem_closure ⟨2, two_mem_subGammaSpreadSet hp ha⟩ (subGammaMaxSpread_bddAbove hp ha)
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun _ _ ↦ integrable_twoPointLaw _ _ _, fun l hl ↦ ?_⟩
  let C : Set ℝ := {ν : ℝ |
    p * Real.exp (l * (1 - p) * ν) + (1 - p) * Real.exp (-l * p * ν) ≤
      Real.exp (((1 : ℝ≥0) : ℝ) * l ^ 2 / (2 * (1 - ((Real.toNNReal a : ℝ≥0) : ℝ) * |l|)))}
  have hC_closed : IsClosed C := isClosed_le (by fun_prop) continuous_const
  have hS_sub : S ⊆ C := fun ν hν ↦ by
    have hle := hν.2.mgf_le hl; rwa [mgf_id_twoPointLaw hpIcc ν l] at hle
  rw [mgf_id_twoPointLaw hpIcc (subGammaMaxSpread p a) l]
  exact hC_closed.closure_subset_iff.mpr hS_sub hmem_clos

/-- Exact interval characterization of feasible sub-Gamma spreads (`prop:sgvar`): for `p ∈ (0, 1)`,
`a > 0`, and `ν > 0`, `twoPointLaw p ν ∈ SG(1, a) ↔ ν ≤ subGammaMaxSpread p a`. -/
theorem hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread {p a ν : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) (hν : 0 < ν) :
    HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν) ↔
      ν ≤ subGammaMaxSpread p a := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  refine ⟨fun h ↦ le_csSup (subGammaMaxSpread_bddAbove hp ha) ⟨hν, h⟩, fun hle ↦ ?_⟩
  have hmax := hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hp ha
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun _ _ ↦ integrable_twoPointLaw _ _ _, fun l hl ↦ ?_⟩
  by_cases hl0 : l = 0
  · simp [hl0, mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc]
  · have hmono := (strictMonoOn_mgf_id_twoPointLaw_spread hp hl0).monotoneOn
      (Set.mem_Ioi.mpr hν) (Set.mem_Ioi.mpr (subGammaMaxSpread_pos hp ha)) hle
    exact hmono.trans (hmax.mgf_le hl)

/-- Complement symmetry of `subGammaMaxSpread` (`prop:sgvar`):
`subGammaMaxSpread (1 - p) a = subGammaMaxSpread p a`. -/
theorem subGammaMaxSpread_one_sub (p a : ℝ) :
    subGammaMaxSpread (1 - p) a = subGammaMaxSpread p a := by
  rw [subGammaMaxSpread_apply, subGammaMaxSpread_apply]
  congr 1
  ext ν
  have heq : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw (1 - p) ν) ↔
      HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν) := by
    rw [← twoPointLaw_map_neg, HasTwoSidedSubGammaMGF.id_map_iff measurable_neg.aemeasurable]
    exact ⟨fun h ↦ h.symm.congr (.of_forall fun x ↦ neg_neg x), fun h ↦ h.symm⟩
  simp only [Set.mem_ofPred_eq, heq]

/-- Monotonicity of `subGammaMaxSpread` in the scale parameter `a > 0`. -/
theorem monotoneOn_subGammaMaxSpread_right {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    MonotoneOn (subGammaMaxSpread p) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := Set.mem_Ioi.mp ha
  have hb_pos : 0 < b := Set.mem_Ioi.mp hb
  have hmax := (hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hp ha_pos).mono
    le_rfl (Real.toNNReal_le_toNNReal hab)
  exact (hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread hp hb_pos
    (subGammaMaxSpread_pos hp ha_pos)).mp hmax

/-- Value of `subGammaRatio` at `p = 1 / 2`: `subGammaRatio (1 / 2) a = 1` for `0 < a`. -/
theorem subGammaRatio_half {a : ℝ} (ha : 0 < a) : subGammaRatio (1 / 2) a = 1 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h2 : subGammaMaxSpread (1 / 2) a = 2 := by
    have hlo := two_le_subGammaMaxSpread hp ha
    have hhi := subGamma_spread_le_two_of_half (subGammaMaxSpread_pos hp ha) ha
      (hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hp ha)
    linarith
  rw [subGammaRatio_apply, h2]; norm_num

private lemma pos_of_isAdmissibleSubGamma {a c : ℝ} (ha : 0 < a)
    (hc : IsAdmissibleSubGamma 1 a c) : 0 < c := by
  by_contra! hle
  have h2sg : HasTwoSidedSubGammaMGF id (Real.toNNReal ((1 : ℝ) ^ 2)) (Real.toNNReal a)
      (twoPointLaw (1 / 2) 2) := by
    simpa only [one_pow, Real.toNNReal_one] using
      (two_mem_subGammaSpreadSet (p := (1 / 2 : ℝ)) (by norm_num) ha).2
  have hcx := hc.isConvexOrderLe h2sg
  rw [Measure.map_id, TauCeti.Probability.laplaceMeasure_of_nonpos hle 0] at hcx
  have h1 := hcx.integral_le (convexOn_const (1 : ℝ) convex_univ) (integrable_const _)
    integrable_zero_measure
  simp at h1; norm_num at h1

/-- Variational admissibility criterion (`eqn:sgvarcond`): for `a > 0` and `c > 0`,
`IsAdmissibleSubGamma 1 a c` holds iff
`(1 - p) * subGammaMaxSpread p a ≤ c * (1 + log (1 / (2 * p)))`
for every `p ∈ (0, 1 / 2]`. -/
theorem isAdmissibleSubGamma_one_iff_forall_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsAdmissibleSubGamma 1 a c ↔
      ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2),
        (1 - p) * subGammaMaxSpread p a ≤ c * (1 + Real.log (1 / (2 * p))) := by
  constructor
  · intro hadm p hp
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
    have hsg : HasTwoSidedSubGammaMGF id (Real.toNNReal ((1 : ℝ) ^ 2)) (Real.toNNReal a)
        (twoPointLaw p (subGammaMaxSpread p a)) := by
      simpa only [one_pow, Real.toNNReal_one] using
        hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hpIoo ha
    have hcx := hadm.isConvexOrderLe hsg
    rw [Measure.map_id] at hcx
    have hrat := le_of_twoPointLaw_isConvexOrderLe_laplaceMeasure hp
      (subGammaMaxSpread_pos hpIoo ha) hc hcx
    exact (div_le_iff₀ (one_add_log_one_div_two_mul_pos hp.1 hp.2)).mp hrat
  · intro hcond
    rw [isAdmissibleSubGamma_iff_forall_callPriceMeasure zero_lt_one ha hc]
    intro μ hμ_prob hμ_sg t ht
    have hμ_sg' : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) μ := by
      simpa only [one_pow, Real.toNNReal_one] using hμ_sg
    by_cases hp0 : μ.real (Set.Ioi t) = 0
    · rw [callPriceMeasure_eq_zero_of_measureReal_Ioi_eq_zero hp0]
      exact (callPriceMeasure_laplaceMeasure_ge_max hc t).2.le
    · have hp_pos : 0 < μ.real (Set.Ioi t) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
      obtain ⟨ν, hν_pos, hp_Ioo, _, _, hν_sg, hcall_eq⟩ :=
        exists_twoPointLaw_projection_of_hasTwoSidedSubGammaMGF hμ_sg' ht hp_pos
      set p : ℝ := μ.real (Set.Ioi t)
      have hp_set : μ.real {ω | t < id ω} = p := rfl
      rw [hp_set] at hp_Ioo hν_sg hcall_eq
      have hν_le : ν ≤ subGammaMaxSpread p a :=
        (hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread hp_Ioo ha hν_pos).mp hν_sg
      rw [Measure.map_id] at hcall_eq
      rw [← hcall_eq, callPriceMeasure_twoPointLaw_eq (Set.Ioo_subset_Icc_self hp_Ioo) hν_pos.le t]
      refine max_le (callPriceMeasure_laplaceMeasure_ge_max hc t).1 ?_
      rcases le_or_gt p (1 / 2) with hp_le | hp_gt
      · have hp_Ioc : p ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp_pos, hp_le⟩
        have h1p : 0 < 1 - p := sub_pos.mpr hp_Ioo.2
        calc p * ((1 - p) * ν - t)
            = p * ((1 - p) * ν) - p * t := by ring
          _ ≤ p * ((1 - p) * subGammaMaxSpread p a) - p * t :=
              sub_le_sub_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hν_le h1p.le) hp_pos.le) (p * t)
          _ ≤ p * (c * (1 + Real.log (1 / (2 * p)))) - p * t :=
              sub_le_sub_right (mul_le_mul_of_nonneg_left (hcond p hp_Ioc) hp_pos.le) (p * t)
          _ = c * tangentFun p - p * t := by rw [tangentFun_apply]; ring
          _ ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) t :=
              callPriceMeasure_laplaceMeasure_ge_tangentFun hc hp_Ioc t
      · set p' : ℝ := 1 - p
        have hp'_pos : 0 < p' := sub_pos.mpr hp_Ioo.2
        have hp'_Ioc : p' ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hp'_pos, by dsimp [p']; linarith⟩
        have hν_le' : ν ≤ subGammaMaxSpread p' a := by
          rw [show p' = 1 - p from rfl, subGammaMaxSpread_one_sub]; exact hν_le
        have h1p' : 0 < 1 - p' := by dsimp [p']; linarith
        have hprod_le : p * (1 - p) * ν ≤ c / 2 := by
          calc p * (1 - p) * ν
              = p' * (1 - p') * ν := by dsimp [p']; ring
            _ ≤ p' * ((1 - p') * subGammaMaxSpread p' a) := by
                rw [mul_assoc p']
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν_le' h1p'.le)
                  hp'_pos.le
            _ ≤ p' * (c * (1 + Real.log (1 / (2 * p')))) :=
                mul_le_mul_of_nonneg_left (hcond p' hp'_Ioc) hp'_pos.le
            _ = c * tangentFun p' := by rw [tangentFun_apply]; ring
            _ ≤ c * (1 / 2) := mul_le_mul_of_nonneg_left (tangentFun_le_half hp'_Ioc) hc.le
            _ = c / 2 := by ring
        have hexp_ge : 1 - t / c ≤ Real.exp (-t / c) := by
          calc 1 - t / c = -t / c + 1 := by ring
            _ ≤ Real.exp (-t / c) := Real.add_one_le_exp (-t / c)
        have hL_ge : c / 2 - p * t ≤
            callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 c) t := by
          rw [callPriceMeasure_laplaceMeasure_eq hc ht]
          have h1 : c / 2 - t / 2 ≤ c / 2 * Real.exp (-t / c) := by
            have h2 := mul_le_mul_of_nonneg_left hexp_ge (half_pos hc).le
            refine le_trans (le_of_eq ?_) h2
            field_simp [hc.ne']
          exact (show c / 2 - p * t ≤ c / 2 - t / 2 by nlinarith).trans h1
        linarith [show p * ((1 - p) * ν - t) = p * (1 - p) * ν - p * t by ring]

/-- Ratio form of the variational admissibility criterion (`eqn:sgvarcond`, `eqn:sgvarformula`). -/
theorem isAdmissibleSubGamma_one_iff_forall_subGammaRatio_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsAdmissibleSubGamma 1 a c ↔
      ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2), subGammaRatio p a ≤ c := by
  rw [isAdmissibleSubGamma_one_iff_forall_le ha hc]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [subGammaRatio_apply, div_le_iff₀ (one_add_log_one_div_two_mul_pos hp.1 hp.2)]; exact h p hp
  · rw [← div_le_iff₀ (one_add_log_one_div_two_mul_pos hp.1 hp.2)]; exact h p hp

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.add_one_lt_exp one_ne_zero]

/-- Explicit upper bound on `subGammaRatio p a` for `p ∈ (0, 1 / 2]` (`prop:sgvar`). -/
theorem subGammaRatio_le_add_sqrt {p a : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ha : 0 < a) :
    subGammaRatio p a ≤ a + Real.sqrt (2 / Real.log 2) := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hint := subGamma_spread_le_interior hpIoo ha
    (hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hpIoo ha)
  set ℓ : ℝ := Real.log (1 / p)
  set d₀ : ℝ := 1 - Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hℓ_ge : Real.log 2 ≤ ℓ := by
    apply Real.log_le_log (by norm_num); rw [le_div_iff₀ hp.1]; linarith [hp.2]
  have hd₀_pos : 0 < d₀ := sub_pos.mpr log_two_lt_one
  have hden_pos : 0 < ℓ + d₀ := by linarith [hlog2_pos.trans_le hℓ_ge]
  rw [subGammaRatio_apply, one_add_log_one_div_two_mul_eq hp.1]
  have h1 : (1 - p) * subGammaMaxSpread p a / (ℓ + d₀) ≤
      (a * ℓ + Real.sqrt (2 * ℓ)) / (ℓ + d₀) := div_le_div_of_nonneg_right hint hden_pos.le
  have h2 : a * ℓ / (ℓ + d₀) ≤ a := by rw [div_le_iff₀ hden_pos]; nlinarith [hd₀_pos]
  have h3 := sqrt_two_mul_div_le hlog2_pos hℓ_ge
  linarith [show (a * ℓ + Real.sqrt (2 * ℓ)) / (ℓ + d₀) =
    a * ℓ / (ℓ + d₀) + Real.sqrt (2 * ℓ) / (ℓ + d₀) by ring]

/-- Boundedness above of the image of `subGammaRatio · a` over `(0, 1 / 2]` (`prop:sgvar`). -/
theorem bddAbove_subGammaRatio {a : ℝ} (ha : 0 < a) :
    BddAbove ((fun p ↦ subGammaRatio p a) '' Set.Ioc (0 : ℝ) (1 / 2)) :=
  ⟨a + Real.sqrt (2 / Real.log 2), by rintro _ ⟨p, hp, rfl⟩; exact subGammaRatio_le_add_sqrt hp ha⟩

/-- Boundedness above of the subtype range of `subGammaRatio · a` over `(0, 1 / 2]`. -/
theorem bddAbove_subGammaRatio_range {a : ℝ} (ha : 0 < a) :
    BddAbove (Set.range fun p : Set.Ioc (0 : ℝ) (1 / 2) ↦ subGammaRatio p a) :=
  ⟨a + Real.sqrt (2 / Real.log 2), by
    rintro _ ⟨⟨p, hp⟩, rfl⟩; exact subGammaRatio_le_add_sqrt hp ha⟩

/-- Variational supremum formula for `c^{\SG}(1, a)` (`eqn:sgvarformula`): for `a > 0`,
`subGammaOptConst 1 a = sSup ((fun p ↦ subGammaRatio p a) '' Set.Ioc 0 (1 / 2))`. -/
theorem subGammaOptConst_one_eq_sSup {a : ℝ} (ha : 0 < a) :
    subGammaOptConst 1 a = sSup ((fun p ↦ subGammaRatio p a) '' Set.Ioc (0 : ℝ) (1 / 2)) := by
  set S : Set ℝ := (fun p ↦ subGammaRatio p a) '' Set.Ioc (0 : ℝ) (1 / 2)
  set c₀ : ℝ := sSup S
  have h1_mem : (1 : ℝ) ∈ S := ⟨1 / 2, by norm_num, subGammaRatio_half ha⟩
  have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le (le_csSup (bddAbove_subGammaRatio ha) h1_mem)
  have hc₀_adm : IsAdmissibleSubGamma 1 a c₀ := by
    rw [isAdmissibleSubGamma_one_iff_forall_subGammaRatio_le ha hc₀_pos]
    intro p hp; exact le_csSup (bddAbove_subGammaRatio ha) ⟨p, hp, rfl⟩
  have hc₀_least : IsLeast {c : ℝ | IsAdmissibleSubGamma 1 a c} c₀ := by
    refine ⟨hc₀_adm, fun c hc ↦ ?_⟩
    have hc' : IsAdmissibleSubGamma 1 a c := hc
    rw [isAdmissibleSubGamma_one_iff_forall_subGammaRatio_le ha
      (pos_of_isAdmissibleSubGamma ha hc')] at hc'
    exact csSup_le ⟨1, h1_mem⟩ fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hc' p hp
  rw [subGammaOptConst_def]
  exact hc₀_least.csInf_eq

/-- Subtype `iSup` form of `subGammaOptConst_one_eq_sSup` (`eqn:sgvarformula`). -/
theorem subGammaOptConst_one_eq_iSup {a : ℝ} (ha : 0 < a) :
    subGammaOptConst 1 a = ⨆ p : Set.Ioc (0 : ℝ) (1 / 2), subGammaRatio p a := by
  rw [subGammaOptConst_one_eq_sSup ha, iSup]; congr 1; ext y; simp

/-- Attainment of the infimum in `eqn:defcSG` (`prop:sgvar`): for `σ > 0` and `α > 0`,
`subGammaOptConst σ α` is itself admissible. -/
theorem isAdmissibleSubGamma_subGammaOptConst {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsAdmissibleSubGamma σ α (subGammaOptConst σ α) := by
  set a : ℝ := α / σ
  have ha : 0 < a := div_pos hα hσ
  have h1_mem : (1 : ℝ) ∈ (fun p ↦ subGammaRatio p a) '' Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨1 / 2, by norm_num, subGammaRatio_half ha⟩
  have hopt_pos : 0 < subGammaOptConst 1 a := by
    rw [subGammaOptConst_one_eq_sSup ha]
    exact zero_lt_one.trans_le (le_csSup (bddAbove_subGammaRatio ha) h1_mem)
  have hadm1 : IsAdmissibleSubGamma 1 a (subGammaOptConst 1 a) := by
    rw [isAdmissibleSubGamma_one_iff_forall_subGammaRatio_le ha hopt_pos,
      subGammaOptConst_one_eq_sSup ha]
    intro p hp; exact le_csSup (bddAbove_subGammaRatio ha) ⟨p, hp, rfl⟩
  rw [subGammaOptConst_eq hσ hα, isAdmissibleSubGamma_iff_div hσ hα]
  simpa only [mul_div_cancel_left₀ _ hσ.ne'] using hadm1

/-- Minimum characterization of `subGammaOptConst σ α` (`prop:sgvar`): for `σ > 0` and `α > 0`,
`subGammaOptConst σ α` is the least element of `{c : ℝ | IsAdmissibleSubGamma σ α c}`. -/
theorem isLeast_isAdmissibleSubGamma {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsLeast {c : ℝ | IsAdmissibleSubGamma σ α c} (subGammaOptConst σ α) := by
  refine ⟨isAdmissibleSubGamma_subGammaOptConst hσ hα, fun c hc ↦ ?_⟩
  have ha : 0 < α / σ := div_pos hα hσ
  have hc1 := (isAdmissibleSubGamma_iff_div hσ hα).mp hc
  rw [isAdmissibleSubGamma_one_iff_forall_subGammaRatio_le ha
    (pos_of_isAdmissibleSubGamma ha hc1)] at hc1
  have hle1 : subGammaOptConst 1 (α / σ) ≤ c / σ := by
    rw [subGammaOptConst_one_eq_sSup ha]
    exact csSup_le ⟨1, 1 / 2, by norm_num, subGammaRatio_half ha⟩
      fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hc1 p hp
  rw [subGammaOptConst_eq hσ hα]
  exact (le_div_iff₀' hσ).mp hle1

end VariationalIdentity

/-! ### 3. Fixed-weight inversion formula (`prop:sgfixedp`, `eqn:sgfixedp`, `eqn:sgnested`) -/

section FixedWeightFormula

/-- Inverse `g_p^{-1}(y)` of the restriction of `bernoulliCenteredCgf p` to `[0, ∞)`
(`prop:sgfixedp`). -/
noncomputable def bernoulliCgfInv (p y : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ProbabilityTheory.bernoulliCenteredCgf p s = y}

/-- Function-level definitional unfolding of `bernoulliCgfInv`. -/
theorem bernoulliCgfInv_def :
    bernoulliCgfInv =
      fun p y ↦ sInf {s : ℝ | 0 ≤ s ∧ ProbabilityTheory.bernoulliCenteredCgf p s = y} := by rfl

/-- Pointwise evaluation formula for `bernoulliCgfInv`. -/
theorem bernoulliCgfInv_apply (p y : ℝ) :
    bernoulliCgfInv p y =
      sInf {s : ℝ | 0 ≤ s ∧ ProbabilityTheory.bernoulliCenteredCgf p s = y} := by rfl

/-- Nonnegativity of `bernoulliCgfInv p y`. -/
theorem bernoulliCgfInv_nonneg (p y : ℝ) : 0 ≤ bernoulliCgfInv p y :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

private lemma bernoulliCgfInv_spec {p y : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hy : 0 ≤ y) :
    0 ≤ bernoulliCgfInv p y ∧
      ProbabilityTheory.bernoulliCenteredCgf p (bernoulliCgfInv p y) = y := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
  obtain ⟨S₀, hS₀⟩ := tendsto_atTop_atTop.mp (tendsto_bernoulliCenteredCgf_atTop hp) y
  set S : ℝ := max S₀ 0
  have h0_le : ProbabilityTheory.bernoulliCenteredCgf p 0 ≤ y := by
    rw [bernoulliCenteredCgf_zero]; exact hy
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc (le_max_right S₀ 0)
    (continuous_bernoulliCenteredCgf hpIcc).continuousOn ⟨h0_le, hS₀ S (le_max_left S₀ 0)⟩
  have hset : {s : ℝ | 0 ≤ s ∧ ProbabilityTheory.bernoulliCenteredCgf p s = y} = {s₀} := by
    ext s
    refine ⟨fun ⟨hs, heq⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨hs₀_mem.1, hs₀_eq⟩⟩
    exact (strictMonoOn_bernoulliCenteredCgf hp).injOn hs hs₀_mem.1 (heq.trans hs₀_eq.symm)
  rw [bernoulliCgfInv_apply, hset, csInf_singleton]
  exact ⟨hs₀_mem.1, hs₀_eq⟩

/-- Right inverse property `g_p(g_p^{-1}(y)) = y` for `p ∈ (0, 1)` and `y ≥ 0`. -/
theorem bernoulliCenteredCgf_bernoulliCgfInv {p y : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hy : 0 ≤ y) :
    ProbabilityTheory.bernoulliCenteredCgf p (bernoulliCgfInv p y) = y :=
  (bernoulliCgfInv_spec hp hy).2

/-- Left inverse property `g_p^{-1}(g_p(s)) = s` for `p ∈ (0, 1)` and `s ≥ 0`. -/
theorem bernoulliCgfInv_bernoulliCenteredCgf {p s : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hs : 0 ≤ s) :
    bernoulliCgfInv p (ProbabilityTheory.bernoulliCenteredCgf p s) = s := by
  have hy : 0 ≤ ProbabilityTheory.bernoulliCenteredCgf p s := by
    rw [← bernoulliCenteredCgf_zero p]
    exact (strictMonoOn_bernoulliCenteredCgf hp).monotoneOn le_rfl hs hs
  have hspec := bernoulliCgfInv_spec hp hy
  exact (strictMonoOn_bernoulliCenteredCgf hp).injOn hspec.1 hs hspec.2

/-- Monotone equivalence `g_p(s) ≤ y ↔ s ≤ g_p^{-1}(y)` for `p ∈ (0, 1)`, `s ≥ 0`, `y ≥ 0`. -/
theorem bernoulliCenteredCgf_le_iff_le_bernoulliCgfInv {p s y : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hs : 0 ≤ s) (hy : 0 ≤ y) :
    ProbabilityTheory.bernoulliCenteredCgf p s ≤ y ↔ s ≤ bernoulliCgfInv p y := by
  have hspec := bernoulliCgfInv_spec hp hy
  conv_lhs => rw [← hspec.2]
  exact (strictMonoOn_bernoulliCenteredCgf hp).le_iff_le hs hspec.1

private lemma hasTwoSidedSubGammaMGF_twoPointLaw_iff_forall_Ioo {p ν a : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hν : 0 < ν) (ha : 0 < a) :
    HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p ν) ↔
      ∀ l ∈ Set.Ioo (0 : ℝ) a⁻¹,
        ProbabilityTheory.bernoulliCenteredCgf p (l * ν) ≤ l ^ 2 / (2 * (1 - a * l)) := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo
  refine ⟨fun h l hl ↦ ?_, fun hIoo ↦ ?_⟩
  · have hca : (Real.toNNReal a : ℝ) * l < 1 := by
      rw [Real.coe_toNNReal a ha.le]; exact (lt_div_iff₀' ha).mp (by simpa [one_div] using hl.2)
    have hcgf := h.right.cgf_le hl.1.le hca
    rwa [Real.coe_toNNReal a ha.le, NNReal.coe_one, one_mul,
      cgf_id_twoPointLaw_eq hpIcc ν l] at hcgf
  · rw [hasTwoSidedSubGammaMGF_iff_abs]
    refine ⟨fun _ _ ↦ integrable_twoPointLaw _ _ _, fun l hl ↦ ?_⟩
    rw [Real.coe_toNNReal a ha.le] at hl ⊢
    rw [NNReal.coe_one, one_mul]
    rcases lt_trichotomy l 0 with hl_neg | rfl | hl_pos
    · have hl_pos' : 0 < -l := neg_pos.mpr hl_neg
      have hl_mem : -l ∈ Set.Ioo 0 a⁻¹ := by
        refine ⟨hl_pos', ?_⟩
        rw [inv_eq_one_div, lt_div_iff₀' ha]
        rwa [abs_of_neg hl_neg] at hl
      have hpos_bound : mgf id (twoPointLaw p ν) (-l) ≤
          Real.exp ((-l) ^ 2 / (2 * (1 - a * (-l)))) := by
        rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν (-l), Real.exp_le_exp]
        exact hIoo (-l) hl_mem
      calc mgf id (twoPointLaw p ν) l
          = mgf id (twoPointLaw p ν) (-(-l)) := by rw [neg_neg]
        _ ≤ mgf id (twoPointLaw p ν) (-l) := mgf_id_twoPointLaw_neg_le hp hν hl_pos'.le
        _ ≤ Real.exp ((-l) ^ 2 / (2 * (1 - a * (-l)))) := hpos_bound
        _ = Real.exp (l ^ 2 / (2 * (1 - a * |l|))) := by rw [neg_sq, abs_of_neg hl_neg]
    · simp [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc]
    · have hl_mem : l ∈ Set.Ioo 0 a⁻¹ := by
        refine ⟨hl_pos, ?_⟩
        rw [inv_eq_one_div, lt_div_iff₀' ha]
        rwa [abs_of_pos hl_pos] at hl
      rw [mgf_id_twoPointLaw_eq_bernoulliCenteredCgf hpIcc ν l, abs_of_pos hl_pos, Real.exp_le_exp]
      exact hIoo l hl_mem

/-- Exact fixed-weight frequency infimum formula (`eqn:sgfixedp`, first equality): for
`p ∈ (0, 1 / 2]` and `a > 0`,
`subGammaMaxSpread p a = ⨅ l : Set.Ioo 0 a⁻¹, l⁻¹ * bernoulliCgfInv p (l ^ 2 / (2 * (1 - a * l)))`.
-/
theorem subGammaMaxSpread_eq_iInf_freq {p a : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ha : 0 < a) :
    subGammaMaxSpread p a =
      ⨅ l : Set.Ioo (0 : ℝ) a⁻¹,
        (l : ℝ)⁻¹ * bernoulliCgfInv p ((l : ℝ) ^ 2 / (2 * (1 - a * (l : ℝ)))) := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  set ν_star : ℝ := subGammaMaxSpread p a
  have hν_pos : 0 < ν_star := subGammaMaxSpread_pos hpIoo ha
  have hmax := (hasTwoSidedSubGammaMGF_twoPointLaw_iff_forall_Ioo hp hν_pos ha).mp
    (hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hpIoo ha)
  let f : Set.Ioo (0 : ℝ) a⁻¹ → ℝ := fun l ↦
    (l : ℝ)⁻¹ * bernoulliCgfInv p ((l : ℝ) ^ 2 / (2 * (1 - a * (l : ℝ))))
  have hf_ge : ∀ l : Set.Ioo (0 : ℝ) a⁻¹, ν_star ≤ f l := fun l ↦ by
    have hl0 : 0 < (l : ℝ) := l.2.1
    have hden : 0 < 1 - a * (l : ℝ) := sub_pos.mpr ((lt_div_iff₀' ha).mp
      (by simpa [one_div] using l.2.2))
    have hcgf := (bernoulliCenteredCgf_le_iff_le_bernoulliCgfInv hpIoo
      (mul_pos hl0 hν_pos).le (by positivity)).mp (hmax l l.2)
    exact (le_inv_mul_iff₀ hl0).mpr hcgf
  have hne : Nonempty (Set.Ioo (0 : ℝ) a⁻¹) :=
    ⟨⟨(2 * a)⁻¹, by positivity, by rw [inv_lt_inv₀ (by positivity) ha]; linarith⟩⟩
  have hbdd : BddBelow (Set.range f) := ⟨ν_star, by rintro _ ⟨l, rfl⟩; exact hf_ge l⟩
  have hle_iInf : ν_star ≤ ⨅ l, f l := le_ciInf hf_ge
  have hM_pos : 0 < ⨅ l, f l := hν_pos.trans_le hle_iInf
  have hM_feas : HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p (⨅ l, f l)) := by
    rw [hasTwoSidedSubGammaMGF_twoPointLaw_iff_forall_Ioo hp hM_pos ha]
    intro l hl
    have hden : 0 < 1 - a * l := sub_pos.mpr ((lt_div_iff₀' ha).mp (by simpa [one_div] using hl.2))
    rw [bernoulliCenteredCgf_le_iff_le_bernoulliCgfInv hpIoo (mul_pos hl.1 hM_pos).le
      (by positivity), ← le_inv_mul_iff₀ hl.1]
    exact ciInf_le hbdd ⟨l, hl⟩
  exact le_antisymm hle_iInf
    ((hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread hpIoo ha hM_pos).mp hM_feas)

/-- Exact fixed-weight `θ = a * λ` infimum formula (`eqn:sgfixedp`, second equality). -/
theorem subGammaMaxSpread_eq_iInf_theta {p a : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (ha : 0 < a) :
    subGammaMaxSpread p a =
      a * ⨅ θ : Set.Ioo (0 : ℝ) 1,
        (θ : ℝ)⁻¹ * bernoulliCgfInv p ((θ : ℝ) ^ 2 / (2 * a ^ 2 * (1 - (θ : ℝ)))) := by
  have hfreq := subGammaMaxSpread_eq_iInf_freq hp ha
  let f : Set.Ioo (0 : ℝ) a⁻¹ → ℝ := fun l ↦
    (l : ℝ)⁻¹ * bernoulliCgfInv p ((l : ℝ) ^ 2 / (2 * (1 - a * (l : ℝ))))
  let g : Set.Ioo (0 : ℝ) 1 → ℝ := fun θ ↦
    (θ : ℝ)⁻¹ * bernoulliCgfInv p ((θ : ℝ) ^ 2 / (2 * a ^ 2 * (1 - (θ : ℝ))))
  have hne_l : Nonempty (Set.Ioo (0 : ℝ) a⁻¹) :=
    ⟨⟨(2 * a)⁻¹, by positivity, by rw [inv_lt_inv₀ (by positivity) ha]; linarith⟩⟩
  have hne_θ : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  have hbdd_f : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨l', rfl⟩
    exact mul_nonneg (inv_pos.mpr l'.2.1).le (bernoulliCgfInv_nonneg _ _)⟩
  have hbdd_g : BddBelow (Set.range g) := ⟨0, by
    rintro _ ⟨θ', rfl⟩
    exact mul_nonneg (inv_pos.mpr θ'.2.1).le (bernoulliCgfInv_nonneg _ _)⟩
  have h1 : subGammaMaxSpread p a / a ≤ ⨅ θ, g θ := by
    refine le_ciInf fun θ ↦ ?_
    let l : Set.Ioo (0 : ℝ) a⁻¹ := ⟨(θ : ℝ) / a, div_pos θ.2.1 ha,
      by rw [div_lt_iff₀ ha, inv_mul_cancel₀ ha.ne']; exact θ.2.2⟩
    have hfl : f l = a * g θ := by
      dsimp [f, g, l]
      rw [mul_div_cancel₀ _ ha.ne',
        show ((θ : ℝ) / a) ^ 2 / (2 * (1 - (θ : ℝ))) =
          (θ : ℝ) ^ 2 / (2 * a ^ 2 * (1 - (θ : ℝ))) by field_simp [ha.ne'],
        inv_div, div_eq_mul_inv]
      ring
    rw [div_le_iff₀' ha, ← hfl, hfreq]
    exact ciInf_le hbdd_f l
  have h2 : a * ⨅ θ, g θ ≤ subGammaMaxSpread p a := by
    rw [hfreq]
    refine le_ciInf fun l ↦ ?_
    let θ : Set.Ioo (0 : ℝ) 1 := ⟨a * (l : ℝ), mul_pos ha l.2.1,
      by rw [← lt_div_iff₀' ha, one_div]; exact l.2.2⟩
    have hgt : a * g θ = f l := by
      dsimp [f, g, θ]
      rw [show (a * (l : ℝ)) ^ 2 / (2 * a ^ 2 * (1 - a * (l : ℝ))) =
        (l : ℝ) ^ 2 / (2 * (1 - a * (l : ℝ))) by field_simp [ha.ne'], mul_inv]
      field_simp [ha.ne']
    exact (mul_le_mul_of_nonneg_left (ciInf_le hbdd_g θ) ha.le).trans_eq hgt
  exact le_antisymm ((div_le_iff₀' ha).mp h1) h2

/-- Nested minimax representation of `c^{\SG}(1, a)` (`eqn:sgnested`, `eqn:sgnestedbody`). -/
theorem subGammaOptConst_one_eq_nested {a : ℝ} (ha : 0 < a) :
    subGammaOptConst 1 a =
      ⨆ p : Set.Ioc (0 : ℝ) (1 / 2),
        (a * (1 - (p : ℝ)) / (1 + Real.log (1 / (2 * (p : ℝ))))) *
          ⨅ θ : Set.Ioo (0 : ℝ) 1,
            (θ : ℝ)⁻¹ * bernoulliCgfInv p ((θ : ℝ) ^ 2 / (2 * a ^ 2 * (1 - (θ : ℝ)))) := by
  rw [subGammaOptConst_one_eq_iSup ha]
  congr 1; ext ⟨p, hp⟩
  rw [subGammaRatio_apply, subGammaMaxSpread_eq_iInf_theta hp ha]
  ring

end FixedWeightFormula

/-! ### 4. Interior enlargement (`lem:sgenlarge`) and binding dichotomy (`lem:sgbinding`) -/

section EnlargementAndBinding

private lemma cgf_mul_lt_half_sq_of_near_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (huniv : integrableExpSet X P = Set.univ)
    (hmean : ∫ ω, X ω ∂P = 0) {η r₁ r l₀ δ s : ℝ} (hη_nn : 0 ≤ η) (hr₁_sq : r₁ ^ 2 * η < 1)
    (hr_pos : 0 < r) (hr_le : r ≤ r₁) (hs_pos : 0 < s) (hs_le : s ≤ l₀) (hrl : r₁ * l₀ < δ)
    (hδ : ∀ u : ℝ, dist u 0 < δ → iteratedDeriv 2 (cgf X P) u ≤ η) :
    cgf X P (r * s) < s ^ 2 / 2 := by
  have hs_set : Set.Icc 0 (r * s) ⊆ interior (integrableExpSet X P) := by
    rw [huniv, interior_univ]; exact Set.subset_univ _
  obtain ⟨u, hu, hu_eq⟩ :=
    exists_cgf_eq_iteratedDeriv_two_cgf_mul (mul_pos hr_pos hs_pos) hmean hs_set
  have hu_dist : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    have hle : r * s ≤ r₁ * l₀ := mul_le_mul hr_le hs_le hs_pos.le (hr_pos.le.trans hr_le)
    exact hu.2.trans_le (hle.trans hrl.le)
  have hu_le : iteratedDeriv 2 (cgf X P) u ≤ η := hδ u hu_dist
  rw [hu_eq]
  calc iteratedDeriv 2 (cgf X P) u * (r * s) ^ 2 / 2
      ≤ η * (r * s) ^ 2 / 2 := by gcongr
    _ = (r ^ 2 * η) * (s ^ 2 / 2) := by ring
    _ ≤ (r₁ ^ 2 * η) * (s ^ 2 / 2) := by gcongr
    _ < 1 * (s ^ 2 / 2) := mul_lt_mul_of_pos_right hr₁_sq (by positivity)
    _ = s ^ 2 / 2 := one_mul _

/-- Interior enlargement (`lem:sgenlarge`, `eqn:sgslack`): any bounded centered random variable `Y`
with `E[Y^2] < 1` and strict CGF slack `cgf Y P l < l ^ 2 / (2 * (1 - a * |l|))` on
`0 < |l| < a⁻¹` admits `r > 1` with `r * Y ∈ SG(1, a)`. -/
theorem exists_gt_one_hasTwoSidedSubGammaMGF_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hY_meas : AEMeasurable Y P)
    (hY_bdd : ∃ M : ℝ, ∀ᵐ ω ∂P, |Y ω| ≤ M) (hY_mean : ∫ ω, Y ω ∂P = 0)
    (hY_var : ∫ ω, Y ω ^ 2 ∂P < 1)
    (h_slack : ∀ l : ℝ, 0 < |l| → |l| < a⁻¹ →
      cgf Y P l < l ^ 2 / (2 * (1 - a * |l|))) :
    ∃ r > 1, HasTwoSidedSubGammaMGF (fun ω ↦ r * Y ω) 1 (Real.toNNReal a) P := by
  obtain ⟨M, hM⟩ := hY_bdd
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM₀ : ∀ᵐ ω ∂P, |Y ω| ≤ M₀ := hM.mono fun _ hω ↦ hω.trans (le_max_left M 1)
  have hM₀_neg : ∀ᵐ ω ∂P, |-Y ω| ≤ M₀ := hM₀.mono fun _ hω ↦ by rwa [abs_neg]
  have huniv := integrableExpSet_eq_univ_of_ae_abs_le hY_meas hM₀
  have huniv_neg := integrableExpSet_eq_univ_of_ae_abs_le hY_meas.neg hM₀_neg
  have hcont_cgf := continuous_cgf_of_univ huniv
  have hmean_neg : ∫ ω, (-Y) ω ∂P = 0 := by simp [integral_neg, hY_mean]
  have hd2_0 : iteratedDeriv 2 (cgf Y P) 0 = ∫ ω, Y ω ^ 2 ∂P :=
    iteratedDeriv_two_cgf_zero huniv hY_mean
  have hd2_neg_0 : iteratedDeriv 2 (cgf (-Y) P) 0 = ∫ ω, Y ω ^ 2 ∂P := by
    rw [iteratedDeriv_two_cgf_zero huniv_neg hmean_neg]; simp [Pi.neg_apply]
  have hvar_nn : 0 ≤ ∫ ω, Y ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  set η : ℝ := (1 + ∫ ω, Y ω ^ 2 ∂P) / 2
  have hvar_lt_η : ∫ ω, Y ω ^ 2 ∂P < η := by dsimp [η]; linarith
  have hη_lt1 : η < 1 := by dsimp [η]; linarith
  have hη_pos : 0 < η := by dsimp [η]; linarith
  set r₁ : ℝ := Real.sqrt ((1 + η⁻¹) / 2)
  have hr₁_gt1 : 1 < r₁ :=
    Real.lt_sqrt_of_sq_lt (by linarith [(one_lt_inv₀ hη_pos).mpr hη_lt1])
  have hr₁_sq : r₁ ^ 2 * η < 1 := by
    rw [Real.sq_sqrt (by positivity)]
    calc (1 + η⁻¹) / 2 * η = (η + 1) / 2 := by field_simp [hη_pos.ne']
      _ < 1 := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (continuous_iteratedDeriv_two_cgf_of_univ huniv).continuousAt
    (η - ∫ ω, Y ω ^ 2 ∂P) (sub_pos.mpr hvar_lt_η)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (continuous_iteratedDeriv_two_cgf_of_univ huniv_neg).continuousAt
    (η - ∫ ω, Y ω ^ 2 ∂P) (sub_pos.mpr hvar_lt_η)
  set δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  set l₀ : ℝ := min (δ / (2 * r₁)) ((2 * a)⁻¹)
  have hl₀_pos : 0 < l₀ := lt_min (by positivity) (by positivity)
  have hl₀_lt_inv : l₀ < a⁻¹ :=
    (min_le_right _ _).trans_lt (by rw [inv_lt_inv₀ (by positivity) ha]; linarith)
  have hr₁l₀_lt_δ : r₁ * l₀ < δ := by
    calc r₁ * l₀ ≤ r₁ * (δ / (2 * r₁)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le_one.trans hr₁_gt1.le)
      _ = δ / 2 := by field_simp [(zero_lt_one.trans hr₁_gt1).ne']
      _ < δ := by linarith
  set B : ℝ := (r₁ / a) * M₀
  have hB_pos : 0 < B := by positivity
  set δ_end : ℝ := min (1 / 2) (l₀ ^ 2 / (4 * B))
  have hδ_end_pos : 0 < δ_end := lt_min (by norm_num) (by positivity)
  have hδ_end_lt1 : δ_end < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set l₁ : ℝ := max l₀ ((1 - δ_end) / a)
  have hl₁_lt_inv : l₁ < a⁻¹ :=
    max_lt hl₀_lt_inv (by rw [div_lt_iff₀ ha, inv_mul_cancel₀ ha.ne']; linarith)
  let K : Set ℝ := Set.Icc (-l₁) (-l₀) ∪ Set.Icc l₀ l₁
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_mem : ∀ l ∈ K, l₀ ≤ |l| ∧ |l| ≤ l₁ := fun l hl ↦ by
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (hl₀_pos.le.trans h1)]; exact ⟨h1, h2⟩
  let gap : ℝ → ℝ := fun l ↦ l ^ 2 / (2 * (1 - a * |l|)) - cgf Y P l
  have hgap_cont : ContinuousOn gap K := by
    refine ContinuousOn.sub (ContinuousOn.div (continuous_pow 2).continuousOn
      (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_const.mul continuous_abs.continuousOn))) fun l hl ↦ ?_) hcont_cgf.continuousOn
    have ha_lt : a * |l| < 1 := by
      calc a * |l| ≤ a * l₁ := mul_le_mul_of_nonneg_left (hK_mem l hl).2 ha.le
        _ < a * a⁻¹ := mul_lt_mul_of_pos_left hl₁_lt_inv ha
        _ = 1 := mul_inv_cancel₀ ha.ne'
    linarith
  obtain ⟨l_min, hl_min_mem, hl_min⟩ :=
    hK_comp.exists_isMinOn ⟨l₀, Or.inr ⟨le_rfl, le_max_left _ _⟩⟩ hgap_cont
  have hm_pos : 0 < gap l_min :=
    sub_pos.mpr (h_slack l_min (hl₀_pos.trans_le (hK_mem l_min hl_min_mem).1)
      ((hK_mem l_min hl_min_mem).2.trans_lt hl₁_lt_inv))
  let S : Set (ℝ × ℝ) := Set.Icc 1 r₁ ×ˢ K
  have hS_uc : UniformContinuousOn (fun p : ℝ × ℝ ↦ cgf Y P (p.1 * p.2)) S :=
    (isCompact_Icc.prod hK_comp).uniformContinuousOn_of_continuous
      (hcont_cgf.comp (continuous_fst.mul continuous_snd)).continuousOn
  obtain ⟨δ_r, hδ_r_pos, hδ_r⟩ := Metric.uniformContinuousOn_iff.mp hS_uc (gap l_min) hm_pos
  set r : ℝ := min r₁ (1 + δ_r / 2)
  have hr_gt1 : 1 < r := lt_min hr₁_gt1 (by linarith)
  have hr_le_r₁ : r ≤ r₁ := min_le_left _ _
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hcgf_abs_le : ∀ t : ℝ, |cgf Y P t| ≤ |t| * M₀ := fun t ↦ by
    have hint_t : Integrable (fun ω ↦ Real.exp (t * Y ω)) P :=
      integrable_exp_mul_of_univ huniv t
    have hhi : mgf Y P t ≤ Real.exp (|t| * M₀) := by
      have hae : ∀ᵐ ω ∂P, Real.exp (t * Y ω) ≤ Real.exp (|t| * M₀) := by
        filter_upwards [hM₀] with ω hω
        rw [Real.exp_le_exp]
        exact (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg t))
      calc mgf Y P t = ∫ ω, Real.exp (t * Y ω) ∂P := rfl
        _ ≤ ∫ _ : Ω, Real.exp (|t| * M₀) ∂P := integral_mono_ae hint_t (integrable_const _) hae
        _ = Real.exp (|t| * M₀) := by simp [integral_const]
    have hlo : Real.exp (-(|t| * M₀)) ≤ mgf Y P t := by
      have hae : ∀ᵐ ω ∂P, Real.exp (-(|t| * M₀)) ≤ Real.exp (t * Y ω) := by
        filter_upwards [hM₀] with ω hω
        rw [Real.exp_le_exp]
        have h1 : |t * Y ω| ≤ |t| * M₀ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg t)
        linarith [(abs_le.mp h1).1]
      calc Real.exp (-(|t| * M₀)) = ∫ _ : Ω, Real.exp (-(|t| * M₀)) ∂P := by simp [integral_const]
        _ ≤ ∫ ω, Real.exp (t * Y ω) ∂P := integral_mono_ae (integrable_const _) hint_t hae
    have hmgf_pos : 0 < mgf Y P t := mgf_pos hint_t
    rw [abs_le, cgf]
    exact ⟨(Real.le_log_iff_exp_le hmgf_pos).mpr hlo, (Real.log_le_iff_le_exp hmgf_pos).mpr hhi⟩
  refine ⟨r, hr_gt1, ?_⟩
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun l _ ↦ by
      have h_eq : (fun ω ↦ Real.exp (l * (r * Y ω))) = fun ω ↦ Real.exp ((l * r) * Y ω) := by
        ext ω; ring_nf
      rw [h_eq]; exact integrable_exp_mul_of_univ huniv (l * r),
    fun l hl ↦ ?_⟩
  rw [Real.coe_toNNReal a ha.le] at hl ⊢
  rw [NNReal.coe_one, one_mul]
  have hmgf_eq : mgf (fun ω ↦ r * Y ω) P l = Real.exp (cgf Y P (r * l)) := by
    have h1 : mgf (fun ω ↦ r * Y ω) P l = mgf Y P (r * l) := by
      rw [mgf, mgf]; congr 1; ext ω; ring_nf
    rw [h1, cgf, Real.exp_log (mgf_pos (integrable_exp_mul_of_univ huniv (r * l)))]
  rw [hmgf_eq, Real.exp_le_exp]
  have hl_lt_inv : |l| < a⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀' ha]; exact hl
  have hden_pos : 0 < 1 - a * |l| := sub_pos.mpr hl
  rcases eq_or_ne |l| 0 with hl0 | hl_pos
  · rw [abs_eq_zero.mp hl0]; simp [cgf_zero]
  · have h_abs_pos : 0 < |l| := lt_of_le_of_ne (abs_nonneg l) (Ne.symm hl_pos)
    rcases le_or_gt |l| l₀ with h1 | h1
    · have h_lt_half : cgf Y P (r * l) < l ^ 2 / 2 := by
        rcases lt_or_gt_of_ne (abs_pos.mp h_abs_pos) with hl_neg | hl_pos'
        · have hcgf_neg : cgf Y P (r * l) = cgf (-Y) P (r * (-l)) := by
            rw [cgf, cgf, mgf, mgf]; congr 2; ext ω; simp
          rw [hcgf_neg, show l ^ 2 / 2 = (-l) ^ 2 / 2 by ring]
          exact cgf_mul_lt_half_sq_of_near_zero huniv_neg hmean_neg hη_pos.le hr₁_sq hr_pos
            hr_le_r₁ (neg_pos.mpr hl_neg) (by rwa [← abs_of_neg hl_neg])
            (hr₁l₀_lt_δ.trans_le (min_le_right _ _)) fun u hu ↦ by
              have hdu := hδ₂ hu; rw [Real.dist_eq, hd2_neg_0] at hdu; linarith [(abs_lt.mp hdu).2]
        · exact cgf_mul_lt_half_sq_of_near_zero huniv hY_mean hη_pos.le hr₁_sq hr_pos hr_le_r₁
            hl_pos' (by rwa [← abs_of_pos hl_pos'])
            (hr₁l₀_lt_δ.trans_le (min_le_left _ _)) fun u hu ↦ by
              have hdu := hδ₁ hu; rw [Real.dist_eq, hd2_0] at hdu; linarith [(abs_lt.mp hdu).2]
      exact h_lt_half.le.trans (div_le_div_of_nonneg_left (sq_nonneg l) (by positivity)
        (by nlinarith [mul_nonneg ha.le (abs_nonneg l)]))
    · rcases le_or_gt |l| l₁ with h2 | h2
      · have hl_K : l ∈ K := by
          rcases le_total l 0 with hl_np | hl_nn
          · left; refine ⟨?_, ?_⟩ <;> linarith [abs_of_nonpos hl_np]
          · right; refine ⟨?_, ?_⟩ <;> linarith [abs_of_nonneg hl_nn]
        have hdist : dist (r, l) (1, l) < δ_r := by
          rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _),
            abs_of_pos (sub_pos.mpr hr_gt1)]
          linarith [min_le_right r₁ (1 + δ_r / 2)]
        have huc := hδ_r (r, l) ⟨⟨hr_gt1.le, hr_le_r₁⟩, hl_K⟩ (1, l)
          ⟨⟨le_rfl, hr₁_gt1.le⟩, hl_K⟩ hdist
        dsimp only at huc
        rw [Real.dist_eq, one_mul] at huc
        have hgap_ge : gap l_min ≤ gap l := hl_min hl_K
        linarith [(abs_lt.mp huc).2, hgap_ge,
          show gap l = l ^ 2 / (2 * (1 - a * |l|)) - cgf Y P l from rfl]
      · have hl₀_lt_l : l₀ ≤ |l| := (le_max_left _ _).trans h2.le
        have h1al' : 1 - a * |l| ≤ l₀ ^ 2 / (4 * B) := by
          have := (div_le_iff₀' ha).mp ((le_max_right _ _).trans h2.le)
          linarith [min_le_right (1 / 2 : ℝ) (l₀ ^ 2 / (4 * B))]
        have hcgf_le_B : cgf Y P (r * l) ≤ B := by
          calc cgf Y P (r * l) ≤ |cgf Y P (r * l)| := le_abs_self _
            _ ≤ |r * l| * M₀ := hcgf_abs_le (r * l)
            _ = r * |l| * M₀ := by rw [abs_mul, abs_of_pos hr_pos]
            _ ≤ r₁ * a⁻¹ * M₀ := by gcongr
            _ = B := by dsimp [B]; rw [div_eq_mul_inv]
        have hl2 : l₀ ^ 2 ≤ l ^ 2 := by
          rw [← sq_abs l]; exact pow_le_pow_left₀ hl₀_pos.le hl₀_lt_l 2
        have hB_lt_env : B < l ^ 2 / (2 * (1 - a * |l|)) :=
          calc B < 2 * B := by linarith
            _ = l₀ ^ 2 / (2 * (l₀ ^ 2 / (4 * B))) := by field_simp [hl₀_pos.ne', hB_pos.ne']; ring
            _ ≤ l ^ 2 / (2 * (1 - a * |l|)) :=
                div_le_div₀ (sq_nonneg l) hl2 (by positivity) (by linarith)
        exact hcgf_le_B.trans hB_lt_env.le

/-- Symmetric maximal spread (`lem:sgbinding`): `subGammaMaxSpread (1 / 2) a = 2` for `a > 0`. -/
theorem subGammaMaxSpread_half {a : ℝ} (ha : 0 < a) : subGammaMaxSpread (1 / 2) a = 2 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlo := two_le_subGammaMaxSpread hp ha
  have hhi := subGamma_spread_le_two_of_half (subGammaMaxSpread_pos hp ha) ha
    (hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hp ha)
  linarith

/-- Binding dichotomy (`lem:sgbinding`, `eqn:sgtangeq`, `eqn:sgtangder`): for `p ∈ (0, 1 / 2]` and
`a > 0`, `ν_* = subGammaMaxSpread p a` either hits the variance cap `(√(p (1 - p)))⁻¹` or satisfies
`p < 1 / 2`, `ν_* < (√(p (1 - p)))⁻¹`, and touches the sub-Gamma envelope tangentially at an
interior frequency `l ∈ (0, a⁻¹)`. -/
theorem subGammaMaxSpread_binding {p a : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ha : 0 < a) :
    subGammaMaxSpread p a = (Real.sqrt (p * (1 - p)))⁻¹ ∨
      (p < 1 / 2 ∧ subGammaMaxSpread p a < (Real.sqrt (p * (1 - p)))⁻¹ ∧
        ∃ l ∈ Set.Ioo (0 : ℝ) a⁻¹,
          ProbabilityTheory.bernoulliCenteredCgf p (l * subGammaMaxSpread p a) =
            l ^ 2 / (2 * (1 - a * l)) ∧
          subGammaMaxSpread p a *
              deriv (ProbabilityTheory.bernoulliCenteredCgf p) (l * subGammaMaxSpread p a) =
            l * (2 - a * l) / (2 * (1 - a * l) ^ 2)) := by
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hpIoo
  set ν_star : ℝ := subGammaMaxSpread p a
  have hν_pos : 0 < ν_star := subGammaMaxSpread_pos hpIoo ha
  have hvar_le : ν_star ≤ (Real.sqrt (p * (1 - p)))⁻¹ := subGammaMaxSpread_le_variance hpIoo ha
  rcases hvar_le.eq_or_lt with heq | hlt
  · exact Or.inl heq
  · right
    have hp_lt : p < 1 / 2 := by
      by_contra hge
      have hp_half : p = 1 / 2 := le_antisymm hp.2 (not_lt.mp hge)
      subst hp_half
      dsimp [ν_star] at hlt
      rw [subGammaMaxSpread_half ha,
        show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] at hlt
      norm_num at hlt
    refine ⟨hp_lt, hlt, ?_⟩
    have hmax := hasTwoSidedSubGammaMGF_twoPointLaw_subGammaMaxSpread hpIoo ha
    have h_exists : ∃ l ∈ Set.Ioo (0 : ℝ) a⁻¹,
        ProbabilityTheory.bernoulliCenteredCgf p (l * ν_star) = l ^ 2 / (2 * (1 - a * l)) := by
      by_contra! h_ne
      have h_slack : ∀ l : ℝ, 0 < |l| → |l| < a⁻¹ →
          cgf id (twoPointLaw p ν_star) l < l ^ 2 / (2 * (1 - a * |l|)) := by
        intro l hl_abs hl_lt
        have hl_ca : (Real.toNNReal a : ℝ) * |l| < 1 := by
          rw [Real.coe_toNNReal a ha.le]
          rw [inv_eq_one_div, lt_div_iff₀' ha] at hl_lt
          exact hl_lt
        rcases lt_or_gt_of_ne (abs_pos.mp hl_abs) with hl_neg | hl_pos
        · have hlt_mgf := mgf_id_twoPointLaw_neg_lt ⟨hp.1, hp_lt⟩ hν_pos (neg_pos.mpr hl_neg)
          rw [neg_neg] at hlt_mgf
          have hle_mgf := hmax.mgf_le (t := -l) (by simpa [abs_neg] using hl_ca)
          rw [Real.coe_toNNReal a ha.le, NNReal.coe_one, one_mul, neg_sq] at hle_mgf
          simp only [abs_neg, abs_of_neg hl_neg] at hle_mgf
          have hlt_exp : mgf id (twoPointLaw p ν_star) l <
              Real.exp (l ^ 2 / (2 * (1 - a * |l|))) := by
            rw [abs_of_neg hl_neg]; exact hlt_mgf.trans_le hle_mgf
          rwa [cgf, Real.log_lt_iff_lt_exp (mgf_pos (integrable_twoPointLaw _ _ _))]
        · have hle := hmax.cgf_le hl_ca
          rw [Real.coe_toNNReal a ha.le, NNReal.coe_one, one_mul, abs_of_pos hl_pos] at hle
          rw [abs_of_pos hl_pos]
          refine lt_of_le_of_ne hle ?_
          rw [cgf_id_twoPointLaw_eq hpIcc ν_star l]
          exact h_ne l ⟨hl_pos, by rwa [← abs_of_pos hl_pos]⟩
      have hvar_lt : ∫ x, x ^ 2 ∂twoPointLaw p ν_star < 1 := by
        rw [integral_sq_twoPointLaw hpIcc ν_star]
        have hp1p : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hpIoo.2)
        have hsq_lt : ν_star ^ 2 < ((Real.sqrt (p * (1 - p)))⁻¹) ^ 2 :=
          pow_lt_pow_left₀ hlt hν_pos.le two_ne_zero
        rw [inv_pow, Real.sq_sqrt hp1p.le] at hsq_lt
        exact (mul_lt_mul_of_pos_left hsq_lt hp1p).trans_eq (mul_inv_cancel₀ hp1p.ne')
      have hbdd : ∃ M : ℝ, ∀ᵐ x ∂twoPointLaw p ν_star, |x| ≤ M :=
        ⟨ν_star, (twoPointLaw_ae_mem_Icc hpIcc hν_pos.le).mono fun x hx ↦
          abs_le.mpr ⟨by nlinarith [hp.1, hpIoo.2, hν_pos, hx.1],
            by nlinarith [hp.1, hpIoo.2, hν_pos, hx.2]⟩⟩
      obtain ⟨r, hr_gt1, hr_sg⟩ := exists_gt_one_hasTwoSidedSubGammaMGF_mul ha aemeasurable_id
        hbdd (integral_id_twoPointLaw hpIcc ν_star) hvar_lt h_slack
      have hm_meas : Measurable (fun x : ℝ ↦ r * x) := measurable_const.mul measurable_id
      have hmap_eq : (twoPointLaw p ν_star).map (fun x ↦ r * x) = twoPointLaw p (r * ν_star) := by
        have hm1 : Measurable (fun x : ℝ ↦ ν_star * (x - p)) :=
          measurable_const.mul (measurable_id.sub measurable_const)
        rw [twoPointLaw_eq_map_bernoulliMeasure hpIcc ν_star,
          twoPointLaw_eq_map_bernoulliMeasure hpIcc (r * ν_star), Measure.map_map hm_meas hm1]
        congr 1; funext x; simp only [Function.comp_apply]; ring
      have hr_sg_two :
          HasTwoSidedSubGammaMGF id 1 (Real.toNNReal a) (twoPointLaw p (r * ν_star)) := by
        rw [← hmap_eq, HasTwoSidedSubGammaMGF.id_map_iff hm_meas.aemeasurable]; exact hr_sg
      have hr_le := (hasTwoSidedSubGammaMGF_twoPointLaw_iff_le_subGammaMaxSpread hpIoo ha
        (mul_pos (zero_lt_one.trans hr_gt1) hν_pos)).mp hr_sg_two
      nlinarith [hν_pos]
    obtain ⟨l, hl_mem, hl_eq⟩ := h_exists
    refine ⟨l, hl_mem, hl_eq, ?_⟩
    let Δ : ℝ → ℝ := fun u ↦
      ProbabilityTheory.bernoulliCenteredCgf p (u * ν_star) - u ^ 2 / (2 * (1 - a * u))
    have hΔ_max : IsLocalMax Δ l := by
      refine Eventually.mono (Ioo_mem_nhds hl_mem.1 hl_mem.2) fun u hu ↦ ?_
      have hca : (Real.toNNReal a : ℝ) * |u| < 1 := by
        rw [Real.coe_toNNReal a ha.le, abs_of_pos hu.1]
        have hu2 := hu.2
        rw [inv_eq_one_div, lt_div_iff₀' ha] at hu2
        exact hu2
      have hle := hmax.cgf_le hca
      rw [Real.coe_toNNReal a ha.le, NNReal.coe_one, one_mul, abs_of_pos hu.1,
        cgf_id_twoPointLaw_eq hpIcc ν_star u] at hle
      linarith [sub_nonpos.mpr hle, sub_eq_zero.mpr hl_eq]
    have hcgf_diff :
        DifferentiableAt ℝ (ProbabilityTheory.bernoulliCenteredCgf p) (l * ν_star) := by
      rw [show ProbabilityTheory.bernoulliCenteredCgf p =
          cgf (fun x : ℝ ↦ x - p) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hpIcc⟩) from
          funext fun s ↦ bernoulliCenteredCgf_eq_cgf ⟨p, hpIcc⟩ s]
      have huniv_b : integrableExpSet (fun x : ℝ ↦ x - p) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hpIcc⟩) =
          Set.univ := by
        ext s; simp only [Set.mem_univ, iff_true]; exact integrable_bernoulliMeasure _ _ _ _
      exact (analyticAt_cgf (by rw [huniv_b, interior_univ]; trivial)).differentiableAt
    have hd1 : HasDerivAt (fun u : ℝ ↦ ProbabilityTheory.bernoulliCenteredCgf p (u * ν_star))
        (deriv (ProbabilityTheory.bernoulliCenteredCgf p) (l * ν_star) * ν_star) l :=
      hcgf_diff.hasDerivAt.comp l (by simpa using (hasDerivAt_id l).mul_const ν_star)
    have h1al : 1 - a * l ≠ 0 := by
      have h1 : a * l < 1 := (lt_div_iff₀' ha).mp (by simpa [one_div] using hl_mem.2)
      linarith
    have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * (1 - a * u)))
        (l * (2 - a * l) / (2 * (1 - a * l) ^ 2)) l := by
      have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * l) l := by
        simpa using hasDerivAt_pow 2 l
      have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 - a * u)) (-2 * a) l := by
        simpa using (((hasDerivAt_id l).const_mul a).const_sub 1 |>.const_mul 2).congr_deriv
          (by ring)
      refine (hnum.div hden (mul_ne_zero two_ne_zero h1al)).congr_deriv ?_
      field_simp [h1al]; ring
    linarith [hΔ_max.hasDerivAt_eq_zero (hd1.sub hd2)]

end EnlargementAndBinding

/-! ### 5. Exact evaluation of `sgUpperFun` (`lem:sgMeval`, `eqn:sgM`, `eqn:sgMpiecewise`) -/

section UpperFunEval

/-- Threshold constant `a_0 = (2 * log 2 - 1) / ((1 - log 2) * √(2 * log 2))` (`lem:sgMeval`). -/
noncomputable def sgLogThresholdA0 : ℝ :=
  (2 * Real.log 2 - 1) / ((1 - Real.log 2) * Real.sqrt (2 * Real.log 2))

/-- Definitional unfolding of `sgLogThresholdA0`. -/
theorem sgLogThresholdA0_def :
    sgLogThresholdA0 =
      (2 * Real.log 2 - 1) / ((1 - Real.log 2) * Real.sqrt (2 * Real.log 2)) := by rfl

/-- Positivity of `sgLogThresholdA0` (`lem:sgMeval`). -/
theorem sgLogThresholdA0_pos : 0 < sgLogThresholdA0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1_lt : 1 < 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have hlog4 : 1 < Real.log 4 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_three.trans (by norm_num))
    rw [h4, Real.log_pow] at hlog4; simpa using hlog4
  rw [sgLogThresholdA0_def]
  exact div_pos (sub_pos.mpr h1_lt)
    (mul_pos (sub_pos.mpr log_two_lt_one) (Real.sqrt_pos.mpr (by positivity)))

/-- Upper bound functional `U(a) = sup_{u ≥ log 2} (a * u + √(2 * u)) / (u + 1 - log 2)`
(`eqn:sgM`). -/
noncomputable def sgUpperFun (a : ℝ) : ℝ :=
  ⨆ u : Set.Ici (Real.log 2),
    (a * (u : ℝ) + Real.sqrt (2 * (u : ℝ))) / ((u : ℝ) + (1 - Real.log 2))

/-- Definitional unfolding of `sgUpperFun`. -/
theorem sgUpperFun_def :
    sgUpperFun = fun a ↦
      ⨆ u : Set.Ici (Real.log 2),
        (a * (u : ℝ) + Real.sqrt (2 * (u : ℝ))) / ((u : ℝ) + (1 - Real.log 2)) := by rfl

/-- Pointwise evaluation formula for `sgUpperFun`. -/
theorem sgUpperFun_apply (a : ℝ) :
    sgUpperFun a =
      ⨆ u : Set.Ici (Real.log 2),
        (a * (u : ℝ) + Real.sqrt (2 * (u : ℝ))) / ((u : ℝ) + (1 - Real.log 2)) := by rfl

/-- Boundedness above of the range defining `sgUpperFun a`. -/
theorem bddAbove_sgUpperFun_range (a : ℝ) :
    BddAbove (Set.range fun u : Set.Ici (Real.log 2) ↦
      (a * (u : ℝ) + Real.sqrt (2 * (u : ℝ))) / ((u : ℝ) + (1 - Real.log 2))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd₀_pos : 0 < 1 - Real.log 2 := sub_pos.mpr log_two_lt_one
  refine ⟨|a| + Real.sqrt (2 / Real.log 2), ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have hu' : Real.log 2 ≤ u := hu
  have hu_pos : 0 < u := hlog2_pos.trans_le hu'
  have hden_pos : 0 < u + (1 - Real.log 2) := by linarith
  have h1 : a * u / (u + (1 - Real.log 2)) ≤ |a| := by
    rw [div_le_iff₀ hden_pos]
    calc a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu_pos.le
      _ ≤ |a| * (u + (1 - Real.log 2)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)
  have h2 := sqrt_two_mul_div_le hlog2_pos hu'
  linarith [show (a * u + Real.sqrt (2 * u)) / (u + (1 - Real.log 2)) =
    a * u / (u + (1 - Real.log 2)) + Real.sqrt (2 * u) / (u + (1 - Real.log 2)) by ring]

/-- Pointwise dominance by `sgUpperFun a` on `[log 2, ∞)`. -/
theorem div_le_sgUpperFun_of_mem_Ici {a u : ℝ} (hu : Real.log 2 ≤ u) :
    (a * u + Real.sqrt (2 * u)) / (u + (1 - Real.log 2)) ≤ sgUpperFun a :=
  le_ciSup (bddAbove_sgUpperFun_range a) ⟨u, hu⟩

/-- Closed-form piecewise evaluation of `sgUpperFun` (`lem:sgMeval`, `eqn:sgMpiecewise`). -/
theorem sgUpperFun_eq_piecewise {a : ℝ} (ha : 0 < a) :
    sgUpperFun a =
      if a ≤ sgLogThresholdA0 then
        a * Real.log 2 + Real.sqrt (2 * Real.log 2)
      else
        a + 1 / (a * (1 - Real.log 2) +
          Real.sqrt (a ^ 2 * (1 - Real.log 2) ^ 2 + 2 * (1 - Real.log 2))) := by
  set d₀ : ℝ := 1 - Real.log 2
  set y₀ : ℝ := Real.sqrt (2 * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd₀_pos : 0 < d₀ := sub_pos.mpr log_two_lt_one
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by positivity)
  have hy₀_sq : y₀ ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
  have ha0_eq : d₀ * y₀ * sgLogThresholdA0 = 2 * Real.log 2 - 1 := by
    rw [sgLogThresholdA0_def]
    change d₀ * y₀ * ((2 * Real.log 2 - 1) / (d₀ * y₀)) = 2 * Real.log 2 - 1
    field_simp [hd₀_pos.ne', hy₀_pos.ne']
  split_ifs with hbr
  · set M₁ : ℝ := a * Real.log 2 + y₀
    have hM₁_sub : M₁ - a = y₀ - a * d₀ := by dsimp [M₁, d₀]; ring
    have hkey : 2 * y₀ * (M₁ - a) - 2 = 2 * d₀ * y₀ * (sgLogThresholdA0 - a) := by
      calc 2 * y₀ * (M₁ - a) - 2
          = 2 * y₀ ^ 2 - 2 * a * d₀ * y₀ - 2 := by rw [hM₁_sub]; ring
        _ = 2 * (2 * Real.log 2 - 1) - 2 * a * d₀ * y₀ := by rw [hy₀_sq]; ring
        _ = 2 * d₀ * y₀ * (sgLogThresholdA0 - a) := by rw [← ha0_eq]; ring
    have h_diff_nn : 0 ≤ 2 * y₀ * (M₁ - a) - 2 := by
      rw [hkey]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hbr)
    have hM₁_a_pos : 0 < M₁ - a := by nlinarith [hy₀_pos]
    have hle : sgUpperFun a ≤ M₁ := by
      refine ciSup_le fun ⟨u, hu⟩ ↦ ?_
      have hu' : Real.log 2 ≤ u := hu
      have hden_pos : 0 < u + d₀ := by linarith
      have hu_nn : 0 ≤ u := hlog2_pos.le.trans hu'
      set y : ℝ := Real.sqrt (2 * u)
      have hy_ge : y₀ ≤ y := Real.sqrt_le_sqrt (by linarith)
      have hy_sq : y ^ 2 = 2 * u := Real.sq_sqrt (by linarith)
      have hbase : 2 * d₀ * M₁ = 2 * y₀ - (M₁ - a) * y₀ ^ 2 := by
        rw [hM₁_sub, hy₀_sq]; dsimp [M₁, d₀]; ring
      have h_id : M₁ * (y ^ 2 + 2 * d₀) - (a * y ^ 2 + 2 * y) =
          (y - y₀) * ((M₁ - a) * (y + y₀) - 2) := by
        calc M₁ * (y ^ 2 + 2 * d₀) - (a * y ^ 2 + 2 * y)
            = (M₁ - a) * y ^ 2 - 2 * y + (2 * y₀ - (M₁ - a) * y₀ ^ 2) := by rw [← hbase]; ring
          _ = (y - y₀) * ((M₁ - a) * (y + y₀) - 2) := by ring
      have hnum_nn : 0 ≤ M₁ * (y ^ 2 + 2 * d₀) - (a * y ^ 2 + 2 * y) := by
        rw [h_id]
        exact mul_nonneg (sub_nonneg.mpr hy_ge) (by nlinarith [h_diff_nn, hM₁_a_pos, hy_ge])
      rw [div_le_iff₀ hden_pos]
      have h2u : 2 * (M₁ * (u + d₀) - (a * u + y)) =
          M₁ * (y ^ 2 + 2 * d₀) - (a * y ^ 2 + 2 * y) := by rw [hy_sq]; ring
      linarith
    have hge : M₁ ≤ sgUpperFun a := by
      have hval := div_le_sgUpperFun_of_mem_Ici (a := a) (u := Real.log 2) le_rfl
      have hden1 : Real.log 2 + (1 - Real.log 2) = 1 := by ring
      rwa [hden1, div_one] at hval
    exact le_antisymm hle hge
  · have hlt : sgLogThresholdA0 < a := not_le.mp hbr
    set γ : ℝ := (a * d₀ + Real.sqrt (a ^ 2 * d₀ ^ 2 + 2 * d₀))⁻¹
    have hrad_pos : 0 < a ^ 2 * d₀ ^ 2 + 2 * d₀ := by positivity
    have hγ_inv : γ⁻¹ = a * d₀ + Real.sqrt (a ^ 2 * d₀ ^ 2 + 2 * d₀) := inv_inv _
    have hγ_pos : 0 < γ := inv_pos.mpr (by positivity)
    have hγ_eq : 2 * d₀ * (a + γ) = γ⁻¹ := by
      have hsqrt_sq : (γ⁻¹ - a * d₀) ^ 2 = a ^ 2 * d₀ ^ 2 + 2 * d₀ := by
        rw [hγ_inv, add_sub_cancel_left, Real.sq_sqrt hrad_pos.le]
      have hquad : (γ⁻¹) ^ 2 - 2 * a * d₀ * γ⁻¹ - 2 * d₀ = 0 := by linarith
      have h2 : γ⁻¹ - 2 * a * d₀ - 2 * d₀ * γ = 0 := by
        calc γ⁻¹ - 2 * a * d₀ - 2 * d₀ * γ
            = ((γ⁻¹) ^ 2 - 2 * a * d₀ * γ⁻¹ - 2 * d₀) * γ := by field_simp [hγ_pos.ne']
          _ = 0 := by rw [hquad, zero_mul]
      linarith
    have hle : sgUpperFun a ≤ a + γ := by
      refine ciSup_le fun ⟨u, hu⟩ ↦ ?_
      have hu' : Real.log 2 ≤ u := hu
      have hu_nn : 0 ≤ u := hlog2_pos.le.trans hu'
      have hden_pos : 0 < u + d₀ := by linarith [hlog2_pos.trans_le hu']
      set y : ℝ := Real.sqrt (2 * u)
      have hy_sq : y ^ 2 = 2 * u := Real.sq_sqrt (by linarith)
      have h_id : (a + γ) * (y ^ 2 + 2 * d₀) - (a * y ^ 2 + 2 * y) = γ * (y - γ⁻¹) ^ 2 := by
        calc (a + γ) * (y ^ 2 + 2 * d₀) - (a * y ^ 2 + 2 * y)
            = γ * y ^ 2 - 2 * y + 2 * d₀ * (a + γ) := by ring
          _ = γ * y ^ 2 - 2 * y + γ⁻¹ := by rw [hγ_eq]
          _ = γ * (y - γ⁻¹) ^ 2 := by field_simp [hγ_pos.ne']; ring
      have hnn : 0 ≤ (a + γ) * (y ^ 2 + 2 * d₀) - (a * y ^ 2 + 2 * y) := by
        rw [h_id]; exact mul_nonneg hγ_pos.le (sq_nonneg _)
      rw [div_le_iff₀ hden_pos]
      have h2u : 2 * ((a + γ) * (u + d₀) - (a * u + y)) =
          (a + γ) * (y ^ 2 + 2 * d₀) - (a * y ^ 2 + 2 * y) := by rw [hy_sq]; ring
      linarith
    have hy₀_lt_inv : y₀ < γ⁻¹ := by
      rw [hγ_inv]
      by_cases had : y₀ ≤ a * d₀
      · linarith [Real.sqrt_pos.mpr hrad_pos]
      · have hkey : y₀ ^ 2 - 2 * a * d₀ * y₀ - 2 * d₀ = 2 * d₀ * y₀ * (sgLogThresholdA0 - a) := by
          rw [hy₀_sq, show 2 * Real.log 2 - 2 * a * d₀ * y₀ - 2 * d₀ =
            2 * (2 * Real.log 2 - 1) - 2 * a * d₀ * y₀ by dsimp [d₀]; ring, ← ha0_eq]; ring
        have hlt_sq : (y₀ - a * d₀) ^ 2 < a ^ 2 * d₀ ^ 2 + 2 * d₀ := by
          linarith [hkey, mul_neg_of_pos_of_neg (by positivity : 0 < 2 * d₀ * y₀) (sub_neg.mpr hlt)]
        linarith [(Real.lt_sqrt (sub_pos.mpr (not_le.mp had)).le).mpr hlt_sq]
    set u_star : ℝ := (γ⁻¹) ^ 2 / 2
    have hu_star_mem : Real.log 2 ≤ u_star := by
      have hsq_lt := pow_lt_pow_left₀ hy₀_lt_inv hy₀_pos.le two_ne_zero
      rw [hy₀_sq] at hsq_lt; dsimp [u_star]; linarith
    have hval_u_star : (a * u_star + Real.sqrt (2 * u_star)) / (u_star + d₀) = a + γ := by
      have hsqrt_u : Real.sqrt (2 * u_star) = γ⁻¹ := by
        dsimp [u_star]; rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (inv_pos.mpr hγ_pos).le]
      have hden_pos : 0 < u_star + d₀ := by linarith [hlog2_pos.trans_le hu_star_mem]
      rw [hsqrt_u, div_eq_iff hden_pos.ne']
      have h2u : 2 * ((a + γ) * (u_star + d₀) - (a * u_star + γ⁻¹)) = 0 := by
        calc 2 * ((a + γ) * (u_star + d₀) - (a * u_star + γ⁻¹))
            = γ * (γ⁻¹) ^ 2 - 2 * γ⁻¹ + 2 * d₀ * (a + γ) := by dsimp [u_star]; ring
          _ = γ * (γ⁻¹) ^ 2 - 2 * γ⁻¹ + γ⁻¹ := by rw [hγ_eq]
          _ = 0 := by field_simp [hγ_pos.ne']; ring
      linarith
    have hge : a + γ ≤ sgUpperFun a := by
      rw [← hval_u_star]; exact div_le_sgUpperFun_of_mem_Ici hu_star_mem
    simpa only [one_div] using le_antisymm hle hge

end UpperFunEval

end Papers.arxiv_2609_02398
