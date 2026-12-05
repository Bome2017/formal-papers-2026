module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, Sibusiso Sibisi,
   "Representation-free Densities of Ratios and Powers of Stable Variables", arXiv:2609.22952,
   https://arxiv.org/abs/2609.22952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22952.StableDistribution

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inverse Moments, Mittag-Leffler Transforms, and Feller's Double Integral

Formalizes Proposition 1 (`prop:stablePower`) and the Laplace-transform proof of Proposition 2
(`prop:stablePowerDensity`, equation `eq:MLLT1`) from Section 2 (`sec:prelim`) of Sibisi and
Sibisi, *Representation-free Densities of Ratios and Powers of Stable Variables*
(`arXiv:2609.22952`).

## Main declarations

* `Papers.arxiv_2609_22952.integral_rpow_neg_mul_fα_eq_double`: Janson's double-integral
  identity $\Gamma(\beta)\int_0^\infty t^{-\beta} f_\alpha(t \mid z)\,dt =
  \int_0^\infty u^{\beta - 1} e^{-z u^\alpha}\,du$.
* `Papers.arxiv_2609_22952.moment_neg_fα`, `Papers.arxiv_2609_22952.moment_neg_stableLaw`:
  fractional inverse moments `eq:stablePowerMoment`.
* `Papers.arxiv_2609_22952.moment_mlLaw`, `Papers.arxiv_2609_22952.laplace_mlLaw`,
  `Papers.arxiv_2609_22952.laplace_mlLaw_eq_tsum`: integer moments `eq:MLMoment` and
  Laplace transform `eq:MLLT` of $M_{\alpha;z}$.
* `Papers.arxiv_2609_22952.laplace_fα_one_div_time`,
  `Papers.arxiv_2609_22952.laplace_mlDensity`,
  `Papers.arxiv_2609_22952.laplace_fα_scale_div_time`,
  `Papers.arxiv_2609_22952.laplace_mul_fα_inner`,
  `Papers.arxiv_2609_22952.feller_double_laplace_eq`: density Laplace identity `eq:MLLT1` and
  Feller's two-dimensional Laplace-transform argument.

## Source correspondence

* `Stable_rv_Products_2026.tex`:
  - `prop:stablePower`, `eq:stablePowerMoment`, `eq:MLMoment`, `eq:MLLT` (L271-328)
  - `prop:stablePowerDensity`, `eq:MLLT1`, `proof:stablePowerDensity` (L364-409)

## Formalization Notes

None in Propositions 1–2.
-/

public section

namespace Papers.arxiv_2609_22952

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_aux {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-(r * u))) (Ioi 0) := by
  have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (a - 1) * Real.exp (-w)) (Ioi 0) := by
    simpa [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := a - 1) (by linarith) one_pos
  have hind : Integrable (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator
      (fun w : ℝ ↦ w ^ (a - 1) * Real.exp (-w)) (u * r)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr h0).comp_mul_right' hr.ne'
  have h1 : IntegrableOn (fun u : ℝ ↦ (u * r) ^ (a - 1) * Real.exp (-(u * r))) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hind.congr (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 < u
    · simp [hu, mul_pos hu hr]
    · have hur : ¬ 0 < u * r := fun h ↦ hu ((mul_pos_iff_of_pos_right hr).mp h)
      simp [hu, hur]
  refine IntegrableOn.congr_fun (h1.const_mul (r ^ (a - 1))⁻¹) (fun u hu ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hu.le hr.le]
  have hra : r ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  rw [show -(r * u) = -(u * r) by ring]; field_simp [hra]

private lemma rpow_neg_eq_gamma_inv_mul_integral {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    t ^ (-β) = (Real.Gamma β)⁻¹ * ∫ u in Ioi 0, u ^ (β - 1) * Real.exp (-(t * u)) := by
  have heq : (∫ u in Ioi 0, u ^ (β - 1) * Real.exp (-(t * u))) = (1 / t) ^ β * Real.Gamma β :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hβ ht
  rw [heq, one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, mul_comm (t ^ (-β)),
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hβ).ne']

/-- Janson double-integral step in Proposition 1 (`proof:stablePower`):
$\Gamma(\beta)\int_0^\infty t^{-\beta} f_\alpha(t \mid z)\,dt =
\int_0^\infty u^{\beta - 1} e^{-z u^\alpha}\,du$. -/
theorem integral_rpow_neg_mul_fα_eq_double {α z β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hβ : 0 < β) :
    Real.Gamma β * ∫ t in Ioi 0, t ^ (-β) * fα α z t =
      ∫ u in Ioi 0, u ^ (β - 1) * Real.exp (-(z * u ^ α)) := by
  have hΓ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hint_t := integrableOn_rpow_neg_mul_fα hα0 hα1 hz hβ
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.2 ^ (β - 1) * Real.exp (-(p.1 * p.2)) * fα α z p.1)) := by
    refine Measurable.ennreal_ofReal ?_
    exact ((measurable_snd.pow_const (β - 1)).mul
      (Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg)).mul
      ((measurable_fα α z).comp measurable_fst)
  have hswap : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (-β) * fα α z t) =
      ENNReal.ofReal (Real.Gamma β)⁻¹ *
        ∫⁻ u in Ioi 0, ENNReal.ofReal (u ^ (β - 1) * Real.exp (-(z * u ^ α))) := by
    have hmeas_in : Measurable (fun t : ℝ ↦ ∫⁻ u in Ioi 0,
        ENNReal.ofReal (u ^ (β - 1) * Real.exp (-(t * u)) * fα α z t)) :=
      hmeas_prod.lintegral_prod_right' (ν := volume.restrict (Ioi 0))
    have h1 : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (-β) * fα α z t) =
        ENNReal.ofReal (Real.Gamma β)⁻¹ * ∫⁻ t in Ioi 0, ∫⁻ u in Ioi 0,
          ENNReal.ofReal (u ^ (β - 1) * Real.exp (-(t * u)) * fα α z t) := by
      rw [← lintegral_const_mul _ hmeas_in]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [rpow_neg_eq_gamma_inv_mul_integral hβ ht]
      have hmul_int := (integrableOn_rpow_mul_exp_neg_mul_Ioi_aux hβ ht).mul_const (fα α z t)
      rw [mul_assoc, ← integral_mul_const, ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le),
        ofReal_integral_eq_lintegral_ofReal hmul_int (ae_restrict_of_forall_mem measurableSet_Ioi
          fun u hu ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
            (fα_nonneg α z t))]
    rw [h1, lintegral_lintegral_swap hmeas_prod.aemeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_t : Measurable (fun t : ℝ ↦ Real.exp (-(u * t)) * fα α z t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_fα α z)
    have hint_s : IntegrableOn (fun t : ℝ ↦ Real.exp (-(u * t)) * fα α z t) (Ioi 0) := by
      refine (integrableOn_fα α z).mono' hm_t.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fα_nonneg α z t))]
      exact mul_le_of_le_one_left (fα_nonneg α z t)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, ht.le]))
    have hmul : ∫⁻ t in Ioi 0,
          ENNReal.ofReal (u ^ (β - 1) * Real.exp (-(t * u)) * fα α z t) =
        ENNReal.ofReal (u ^ (β - 1)) * ∫⁻ t in Ioi 0,
          ENNReal.ofReal (Real.exp (-(u * t)) * fα α z t) := by
      rw [← lintegral_const_mul _ hm_t.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_comm t u, mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hint_s (ae_restrict_of_forall_mem
        measurableSet_Ioi fun t _ ↦ mul_nonneg (Real.exp_pos _).le (fα_nonneg α z t)),
      laplace_fα hα0 hα1 hz hu.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  have houter : IntegrableOn (fun u : ℝ ↦ u ^ (β - 1) * Real.exp (-(z * u ^ α))) (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_rpow (p := α) (s := β - 1) (by linarith) hα0
    set c : ℝ := z ^ (1 / α)
    have hc : 0 < c := Real.rpow_pos_of_pos hz _
    have hind : Integrable (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun w : ℝ ↦ w ^ (β - 1) * Real.exp (-w ^ α)) (u * c)) volume :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr h0).comp_mul_right' hc.ne'
    have h1 : IntegrableOn (fun u : ℝ ↦ (u * c) ^ (β - 1) * Real.exp (-(u * c) ^ α)) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine hind.congr (ae_of_all _ fun u ↦ ?_)
      by_cases hu : 0 < u
      · simp [hu, mul_pos hu hc]
      · have huc : ¬ 0 < u * c := fun h ↦ hu ((mul_pos_iff_of_pos_right hc).mp h)
        simp [hu, huc]
    refine IntegrableOn.congr_fun (h1.const_mul (c ^ (β - 1))⁻¹) (fun u hu ↦ ?_)
      measurableSet_Ioi
    rw [Real.mul_rpow hu.le hc.le, Real.mul_rpow hu.le hc.le]
    have hca : c ^ α = z := by
      dsimp [c]; rw [← Real.rpow_mul hz.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hcb : c ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [hca, mul_comm (u ^ α) z]
    field_simp [hcb]
  have h_nn_t : ∀ᵐ t ∂(volume.restrict (Ioi 0)), 0 ≤ t ^ (-β) * fα α z t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.le _) (fα_nonneg α z t)
  have h_nn_u : ∀ᵐ u ∂(volume.restrict (Ioi 0)), 0 ≤ u ^ (β - 1) * Real.exp (-(z * u ^ α)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae h_nn_t hint_t.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae h_nn_u houter.aestronglyMeasurable, hswap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hΓ.le)]
  rw [← mul_assoc, mul_inv_cancel₀ hΓ.ne', one_mul]

/-- Proposition 1 (`prop:stablePower`, `eq:stablePowerMoment`): fractional inverse moments
$\int_0^\infty t^{-\beta} f_\alpha(t \mid z)\,dt =
z^{-\beta/\alpha} \frac{\Gamma(\beta/\alpha + 1)}{\Gamma(\beta + 1)}$ for $\beta > 0$. -/
theorem moment_neg_fα {α z β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hβ : 0 < β) :
    ∫ t in Ioi 0, t ^ (-β) * fα α z t =
      z ^ (-β / α) * Real.Gamma (β / α + 1) / Real.Gamma (β + 1) := by
  have hdbl := integral_rpow_neg_mul_fα_eq_double hα0 hα1 hz hβ
  let ψ : ℝ → ℝ := fun u ↦ u ^ α
  let ψ' : ℝ → ℝ := fun u ↦ α * u ^ (α - 1)
  have hψ_inj : InjOn ψ (Ioi 0) := fun a ha b hb hab ↦ by
    have h1 := congrArg (fun x : ℝ ↦ x ^ (1 / α)) hab
    dsimp [ψ] at h1
    rw [← Real.rpow_mul ha.out.le, ← Real.rpow_mul hb.out.le,
      mul_one_div_cancel hα0.ne', Real.rpow_one, Real.rpow_one] at h1
    exact h1
  have hψ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Ioi 0) u :=
    fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.out.ne')).hasDerivWithinAt
  have hψ_im : ψ '' Ioi (0 : ℝ) = Ioi 0 := by
    ext v; refine ⟨?_, fun hv ↦ ⟨v ^ (1 / α), Real.rpow_pos_of_pos hv _, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩; exact Real.rpow_pos_of_pos hu _
    · dsimp [ψ]; rw [← Real.rpow_mul hv.out.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hψ_deriv hψ_inj (fun v : ℝ ↦ α⁻¹ * (v ^ (β / α - 1) * Real.exp (-(z * v))))
  rw [hψ_im] at hchg
  have hrhs_congr : (∫ u in Ioi 0, u ^ (β - 1) * Real.exp (-(z * u ^ α))) =
      ∫ u in Ioi 0, |ψ' u| • (α⁻¹ * (ψ u ^ (β / α - 1) * Real.exp (-(z * ψ u)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have habs : |ψ' u| = α * u ^ (α - 1) := by
      dsimp [ψ']; rw [abs_mul, abs_of_pos hα0, abs_of_pos (Real.rpow_pos_of_pos hu _)]
    rw [habs, smul_eq_mul]
    dsimp [ψ]
    rw [← Real.rpow_mul hu.out.le, show α * (β / α - 1) = β - α by field_simp [hα0.ne']]
    calc u ^ (β - 1) * Real.exp (-(z * u ^ α))
        = (α * α⁻¹) * ((u ^ (α - 1) * u ^ (β - α)) * Real.exp (-(z * u ^ α))) := by
          rw [mul_inv_cancel₀ hα0.ne', one_mul, ← Real.rpow_add hu,
            show α - 1 + (β - α) = β - 1 by ring]
      _ = α * u ^ (α - 1) * (α⁻¹ * (u ^ (β - α) * Real.exp (-(z * u ^ α)))) := by ring
  rw [hrhs_congr, ← hchg, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (div_pos hβ hα0) hz,
    one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le] at hdbl
  have hΓβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hba : β / α ≠ 0 := (div_pos hβ hα0).ne'
  have hval : ∫ t in Ioi 0, t ^ (-β) * fα α z t =
      (Real.Gamma β)⁻¹ * (α⁻¹ * (z ^ (-(β / α)) * Real.Gamma (β / α))) := by
    rw [← hdbl, inv_mul_cancel_left₀ hΓβ.ne']
  rw [hval, Real.Gamma_add_one hβ.ne', Real.Gamma_add_one hba]
  have hne1 : α * Real.Gamma (β / α) ≠ 0 := by positivity
  rw [show -β / α = -(β / α) by ring]
  field_simp [hα0.ne', hβ.ne', hΓβ.ne']

/-- Proposition 1 (`prop:stablePower`, `eq:stablePowerMoment`): measure-theoretic moment
$\mathbb{E}[S_{\alpha;z}^{-\beta}]$. -/
theorem moment_neg_stableLaw {α z β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hβ : 0 < β) :
    ∫ t, t ^ (-β) ∂(stableLaw α z) =
      z ^ (-β / α) * Real.Gamma (β / α + 1) / Real.Gamma (β + 1) := by
  rw [integral_stableLaw_eq hα0 hα1 hz]
  exact moment_neg_fα hα0 hα1 hz hβ

/-- Proposition 1 (`prop:stablePower`, `eq:MLMoment`): moments of
$M_{\alpha;z} = S_{\alpha;z}^{-\alpha}$,
$\mathbb{E}[M_{\alpha;z}^k] = z^{-k} \frac{k!}{\Gamma(\alpha k + 1)}$. -/
theorem moment_mlLaw {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (k : ℕ) :
    ∫ u, u ^ k ∂(mlLaw α z) = z ^ (-(k : ℝ)) * (Nat.factorial k : ℝ) / Real.Gamma (α * k + 1) := by
  rw [integral_mlLaw_eq_mWright hα0 hα1 hz]
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi
    (fun w : ℝ ↦ (w / z) ^ k * Real.mWright α w) 0 hz
  simp only [zero_mul, smul_eq_mul] at hchg
  have hrew : ∫ u in Ioi 0, u ^ k * (z * Real.mWright α (z * u)) =
      z * ∫ u in Ioi 0, ((u * z) / z) ^ k * Real.mWright α (u * z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [mul_div_cancel_right₀ u hz.ne', mul_comm z u]; ring
  rw [hrew, hchg]
  have hpow : ∫ w in Ioi 0, (w / z) ^ k * Real.mWright α w =
      z ^ (-(k : ℝ)) * ∫ w in Ioi 0, w ^ k * Real.mWright α w := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [div_pow, ← Real.rpow_natCast z k, Real.rpow_neg hz.le]
    ring
  rw [hpow, Real.integral_pow_mul_mWright_Ioi hα0 hα1 k]
  field_simp [hz.ne']

/-- Proposition 1 (`prop:stablePower`, `eq:MLLT`) & Proposition 2 (`eq:MLLT1`): Laplace transform of
$M_{\alpha;z}$ equals $E_\alpha(-x/z)$ for $x \ge 0$. -/
theorem laplace_mlLaw {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ u, Real.exp (-(x * u)) ∂(mlLaw α z) = Real.mittagLefflerOne α (-x / z) := by
  rw [integral_mlLaw_eq_mWright hα0 hα1 hz]
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi
    (fun w : ℝ ↦ Real.exp (-((x / z) * w)) * Real.mWright α w) 0 hz
  simp only [zero_mul, smul_eq_mul] at hchg
  have hrew : ∫ u in Ioi 0, Real.exp (-(x * u)) * (z * Real.mWright α (z * u)) =
      z * ∫ u in Ioi 0, Real.exp (-((x / z) * (u * z))) * Real.mWright α (u * z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show x / z * (u * z) = x * u by field_simp [hz.ne'], mul_comm u z]; ring
  rw [hrew, hchg, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul,
    Real.laplace_mWright_eq_mittagLefflerOne hα0 hα1 (div_nonneg hx hz.le), neg_div]

/-- Proposition 1 (`prop:stablePower`, `eq:MLLT`): power-series expansion of the Laplace
transform of $M_{\alpha;z}$. -/
theorem laplace_mlLaw_eq_tsum {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ u, Real.exp (-(x * u)) ∂(mlLaw α z) =
      ∑' k : ℕ, (-x / z) ^ k / Real.Gamma (α * k + 1) := by
  rw [laplace_mlLaw hα0 hα1 hz hx, Real.mittagLefflerOne_def,
    ← (Real.hasSum_mittagLeffler hα0 1 (-x / z)).tsum_eq]

/-- Proposition 2 (`prop:stablePowerDensity`, `eq:MLLT1`): density integral form
$\frac{1}{\alpha}\int_0^\infty e^{-x t} f_\alpha(1 \mid z t)\,\frac{dt}{t} = E_\alpha(-x/z)$. -/
theorem laplace_fα_one_div_time {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hx : 0 ≤ x) :
    α⁻¹ * ∫ t in Ioi 0, Real.exp (-(x * t)) * fα α (z * t) 1 / t =
      Real.mittagLefflerOne α (-x / z) := by
  have hml := laplace_mlLaw hα0 hα1 hz hx
  rw [integral_mlLaw_eq hα0 hα1 hz] at hml
  rw [← hml, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [mlDensity_eq_fα_one hα0 hα1 hz ht]
  field_simp [hα0.ne', ht.ne']

/-- Density integral `mlDensity α z` Laplace transform equals `E_\alpha(-x/z)`. -/
theorem laplace_mlDensity {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) * mlDensity α z t = Real.mittagLefflerOne α (-x / z) := by
  rw [← integral_mlLaw_eq hα0 hα1 hz]
  exact laplace_mlLaw hα0 hα1 hz hx

/-- Proposition 2 (`proof:stablePowerDensity`): scaling identity at general $u > 0$,
$\frac{u}{\alpha}\int_0^\infty e^{-x t} f_\alpha(u \mid z t)\,\frac{dt}{t} =
E_\alpha(-x u^\alpha / z)$. -/
theorem laplace_fα_scale_div_time {α z u x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hu : 0 < u) (hx : 0 ≤ x) :
    (u / α) * ∫ t in Ioi 0, Real.exp (-(x * t)) * fα α (z * t) u / t =
      Real.mittagLefflerOne α (-x * u ^ α / z) := by
  set c : ℝ := u ^ α
  have hc : 0 < c := Real.rpow_pos_of_pos hu α
  have hcongr : ∫ t in Ioi 0, Real.exp (-(x * t)) * fα α (z * t) u / t =
      (u * c)⁻¹ * ∫ t in Ioi 0, Real.exp (-((x * c) * (t * c⁻¹))) * fα α (z * (t * c⁻¹)) 1 /
        (t * c⁻¹) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hzt : 0 < z * t := mul_pos hz ht
    have hsc := fα_scaling hα0 hα1 hzt u
    have hsc1 : fα α (z * (t * c⁻¹)) 1 =
        fα α 1 ((z * t * c⁻¹) ^ (-(1 / α))) * (z * t * c⁻¹) ^ (-(1 / α)) := by
      rw [← mul_assoc z t c⁻¹, fα_scaling hα0 hα1 (mul_pos hzt (inv_pos.mpr hc)) 1, one_mul]
    have hpow_c : (c⁻¹) ^ (-(1 / α)) = u := by
      dsimp [c]
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (Real.rpow_nonneg hu.le α),
        ← Real.rpow_mul hu.le, show α * (-1 * -(1 / α)) = 1 by field_simp [hα0.ne'],
        Real.rpow_one]
    have hpow_zt : (z * t * c⁻¹) ^ (-(1 / α)) = u * (z * t) ^ (-(1 / α)) := by
      rw [Real.mul_rpow hzt.le (inv_nonneg.mpr hc.le), hpow_c, mul_comm]
    have hfactor : fα α (z * t) u = u⁻¹ * fα α (z * (t * c⁻¹)) 1 := by
      rw [hsc, hsc1, hpow_zt]
      field_simp [hu.ne']
    rw [hfactor]
    have heq_x : x * c * (t * c⁻¹) = x * t := by field_simp [hc.ne']
    rw [heq_x]
    field_simp [hu.ne', hc.ne', ht.ne']
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi
    (fun w : ℝ ↦ Real.exp (-((x * c) * w)) * fα α (z * w) 1 / w) 0 (inv_pos.mpr hc)
  simp only [zero_mul, smul_eq_mul, inv_inv] at hchg
  set I : ℝ := ∫ w in Ioi 0, Real.exp (-((x * c) * w)) * fα α (z * w) 1 / w
  have hcoef : (u / α) * ((u * c)⁻¹ * (c * I)) = α⁻¹ * I := by
    field_simp [hu.ne', hc.ne', hα0.ne']
  rw [hcongr, hchg, hcoef]
  dsimp [I]
  rw [laplace_fα_one_div_time hα0 hα1 hz (mul_nonneg hx hc.le)]
  congr 1; dsimp [c]; ring

/-- Proposition 2 (`proof:stablePowerDensity`, Feller inner Laplace transform): for `0 < α < 1`,
`z > 0`, `t > 0`, and `s > 0`,
$$\frac{1}{\alpha t} \int_0^\infty e^{-s u}\, u\, f_\alpha(u \mid z t)\,du =
z s^{\alpha - 1} e^{-z t s^\alpha}.$$ -/
theorem laplace_mul_fα_inner {α z t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (ht : 0 < t) (hs : 0 < s) :
    ∫ u in Ioi 0, Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t)) =
      z * s ^ (α - 1) * Real.exp (-(z * t * s ^ α)) := by
  have hzt : 0 < z * t := mul_pos hz ht
  let F : ℝ → ℝ → ℝ := fun r u ↦ Real.exp (-(r * u)) * fα α (z * t) u
  let F' : ℝ → ℝ → ℝ := fun r u ↦ -(u * Real.exp (-(r * u)) * fα α (z * t) u)
  let bound : ℝ → ℝ := fun u ↦ (s / 2)⁻¹ * fα α (z * t) u
  have hs2 : 0 < s / 2 := half_pos hs
  have h_eq_on : EqOn (fun r : ℝ ↦ ∫ u in Ioi 0, F r u)
      (fun r : ℝ ↦ Real.exp (-(z * t * r ^ α))) (Ioi 0) :=
    fun r hr ↦ laplace_fα hα0 hα1 hzt hr.out.le
  have hmeas_F : ∀ r : ℝ, Measurable (F r) := fun r ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_fα α (z * t))
  have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) :=
    Filter.Eventually.of_forall fun r ↦ (hmeas_F r).aestronglyMeasurable
  have hF_int : Integrable (F s) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_fα α (z * t)).mono' (hmeas_F s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (fα_nonneg α (z * t) u))]
    exact mul_le_of_le_one_left (fα_nonneg α (z * t) u)
      (Real.exp_le_one_iff.mpr (by nlinarith [hs.le, hu.out.le]))
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) := by
    have hm : Measurable (F' s) := by
      dsimp only [F']
      fun_prop
    exact hm.aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_fα α (z * t)).const_mul _
  have h_bound : ∀ᵐ u ∂(volume.restrict (Ioi 0)), ∀ r ∈ Metric.ball s (s / 2),
      ‖F' r u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu r hr
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
    have hr_ge : s / 2 ≤ r := by linarith
    have hu0 : 0 < u := hu
    have hre_le : u * Real.exp (-(r * u)) ≤ (s / 2)⁻¹ := by
      have hle1 : s / 2 * u ≤ Real.exp (s / 2 * u) := by
        linarith [Real.add_one_le_exp (s / 2 * u)]
      have hmul1 : u * Real.exp (-(s / 2 * u)) ≤ (s / 2)⁻¹ := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        calc u = (s / 2)⁻¹ * (s / 2 * u) := by field_simp [hs2.ne']
          _ ≤ (s / 2)⁻¹ * Real.exp (s / 2 * u) := by gcongr
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hu0.le) hmul1
      nlinarith
    have hnn : 0 ≤ u * Real.exp (-(r * u)) * fα α (z * t) u :=
      mul_nonneg (mul_nonneg hu0.le (Real.exp_pos _).le) (fα_nonneg α (z * t) u)
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right hre_le (fα_nonneg α (z * t) u)
  have h_diff : ∀ᵐ u ∂(volume.restrict (Ioi 0)), ∀ r ∈ Metric.ball s (s / 2),
      HasDerivAt (fun x ↦ F x u) (F' r u) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ r _
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(x * u)) (-u) r :=
      ((hasDerivAt_id' r).mul_const u).neg.congr_deriv (by ring)
    have hd2 := hd1.exp.mul_const (fα α (z * t) u)
    refine hd2.congr_deriv ?_
    dsimp only [F']
    ring
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (Metric.ball_mem_nhds s hs2) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hd_rhs : HasDerivAt (fun r : ℝ ↦ Real.exp (-(z * t * r ^ α)))
      (-(z * t * α * s ^ (α - 1)) * Real.exp (-(z * t * s ^ α))) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(z * t * r ^ α)) (-(z * t * (α * s ^ (α - 1)))) s :=
      ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul (z * t)).neg
    exact h1.exp.congr_deriv (by ring)
  have hd_lhs : HasDerivAt (fun r : ℝ ↦ Real.exp (-(z * t * r ^ α))) (∫ u in Ioi 0, F' s u) s := by
    refine hd_int.2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
    exact (h_eq_on hr).symm
  have heq_deriv := hd_lhs.unique hd_rhs
  have hneg : ∫ u in Ioi 0, u * Real.exp (-(s * u)) * fα α (z * t) u =
      z * t * α * s ^ (α - 1) * Real.exp (-(z * t * s ^ α)) := by
    have : (∫ u in Ioi 0, -(u * Real.exp (-(s * u)) * fα α (z * t) u)) =
        -(∫ u in Ioi 0, u * Real.exp (-(s * u)) * fα α (z * t) u) := integral_neg _
    dsimp only [F'] at heq_deriv
    linarith
  have hrew : ∫ u in Ioi 0, Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t)) =
      (α * t)⁻¹ * ∫ u in Ioi 0, u * Real.exp (-(s * u)) * fα α (z * t) u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  rw [hrew, hneg]
  field_simp [hα0.ne', ht.ne']

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_Ioi_aux one_pos hr).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  simp

private lemma integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi 0, Real.exp (-(r * t)) = r⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos hr
  simp only [sub_self, Real.rpow_zero, one_mul, one_div, Real.rpow_one, Real.Gamma_one,
    mul_one] at h
  exact h

/-- Feller's double-integral identity (`proof:stablePowerDensity`, L398-403): for `0 < α < 1`,
`z > 0`, `s > 0`, and `x ≥ 0`, both orders of integration of the 2D density against
$e^{-s u} e^{-x t}$ equal $z s^{\alpha - 1} / (x + z s^\alpha)$, establishing
$\int_0^\infty e^{-s u} E_\alpha(-x u^\alpha / z)\,du = z s^{\alpha - 1} / (x + z s^\alpha)$
for all $x \ge 0, s > 0$. -/
theorem feller_double_laplace_eq {α z s x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (_hx : 0 ≤ x) :
    (∫ t in Ioi 0, Real.exp (-(x * t)) *
        ∫ u in Ioi 0, Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t))) =
      z * s ^ (α - 1) / (x + z * s ^ α) ∧
    (∫ u in Ioi 0, Real.exp (-(s * u)) *
        ((u / α) * ∫ t in Ioi 0, Real.exp (-(x * t)) * fα α (z * t) u / t)) =
      z * s ^ (α - 1) / (x + z * s ^ α) := by
  have hrate : 0 < x + z * s ^ α := by positivity
  have h1 : (∫ t in Ioi 0, Real.exp (-(x * t)) *
      ∫ u in Ioi 0, Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t))) =
      z * s ^ (α - 1) / (x + z * s ^ α) := by
    have hcongr : ∫ t in Ioi 0, Real.exp (-(x * t)) *
        ∫ u in Ioi 0, Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t)) =
        (z * s ^ (α - 1)) * ∫ t in Ioi 0, Real.exp (-((x + z * s ^ α) * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [laplace_mul_fα_inner hα0 hα1 hz ht hs, ← mul_assoc, mul_comm (Real.exp (-(x * t))),
        mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hcongr, integral_exp_neg_mul_Ioi hrate]
    ring
  refine ⟨h1, ?_⟩
  have hswap : ∫ u in Ioi 0, Real.exp (-(s * u)) *
      ((u / α) * ∫ t in Ioi 0, Real.exp (-(x * t)) * fα α (z * t) u / t) =
      ∫ t in Ioi 0, Real.exp (-(x * t)) *
        ∫ u in Ioi 0, Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t)) := by
    let g : ℝ → ℝ → ℝ := fun t u ↦
      Real.exp (-(x * t)) * Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t))
    have hg_meas : Measurable (Function.uncurry g) := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-(x * p.1)) * Real.exp (-(s * p.2))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).measurable.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_snd).neg).measurable
      have hm2 : Measurable (fun p : ℝ × ℝ ↦ fα α (z * p.1) p.2) :=
        (measurable_uncurry_fα hα0 hα1).comp ((measurable_const.mul measurable_fst).prodMk
          measurable_snd)
      exact hm1.mul ((measurable_snd.mul hm2).div (measurable_const.mul measurable_fst))
    have hg_nn : ∀ t ∈ Ioi (0 : ℝ), ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g t u := fun t ht u hu ↦ by
      refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
      exact div_nonneg (mul_nonneg hu.out.le (fα_nonneg α (z * t) u)) (mul_pos hα0 ht).le
    have h_inner_t : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ u in Ioi 0, ENNReal.ofReal (g t u) =
          ENNReal.ofReal (Real.exp (-(x * t)) * (z * s ^ (α - 1) * Real.exp (-(z * t * s ^ α)))) :=
      fun t ht ↦ by
      have h_eq : EqOn (fun u ↦ ENNReal.ofReal (g t u)) (fun u ↦ ENNReal.ofReal
          (Real.exp (-(x * t))) * ENNReal.ofReal
            (Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t)))) (Ioi 0) := fun u _ ↦ by
        dsimp only [g]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi h_eq,
        lintegral_const_mul _ (by fun_prop)]
      have hint_u : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t)))
          (Ioi 0) := by
        have hm_u : Measurable (fun u ↦ Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t))) :=
          by fun_prop
        refine (integrableOn_fα α (z * t)).const_mul ((s / 2)⁻¹ * (α * t)⁻¹) |>.mono'
          hm_u.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have h_est : u * Real.exp (-(s * u)) ≤ (s / 2)⁻¹ := by
          have hle1 : s / 2 * u ≤ Real.exp (s / 2 * u) := by
            linarith [Real.add_one_le_exp (s / 2 * u)]
          have hmul1 : u * Real.exp (-(s / 2 * u)) ≤ (s / 2)⁻¹ := by
            rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
            calc u = (s / 2)⁻¹ * (s / 2 * u) := by field_simp [(half_pos hs).ne']
              _ ≤ (s / 2)⁻¹ * Real.exp (s / 2 * u) := by gcongr
          refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hu.out.le) hmul1
          nlinarith [hu.out.le, hs.le]
        have hnn : 0 ≤ Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t)) :=
          mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg hu.out.le (fα_nonneg _ _ _))
            (mul_pos hα0 ht).le)
        rw [Real.norm_of_nonneg hnn]
        calc Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t))
            = (u * Real.exp (-(s * u))) * (α * t)⁻¹ * fα α (z * t) u := by ring
          _ ≤ (s / 2)⁻¹ * (α * t)⁻¹ * fα α (z * t) u :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h_est (inv_nonneg.mpr (mul_pos hα0 ht).le))
              (fα_nonneg _ _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u (ae_restrict_of_forall_mem measurableSet_Ioi
          fun u hu ↦ mul_nonneg (Real.exp_pos _).le (div_nonneg
            (mul_nonneg hu.out.le (fα_nonneg _ _ _)) (mul_pos hα0 ht).le)),
        laplace_mul_fα_inner hα0 hα1 hz ht hs,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hlt_top : (∫⁻ t in Ioi 0, ∫⁻ u in Ioi 0, ENNReal.ofReal (g t u)) < ⊤ := by
      rw [setLIntegral_congr_fun measurableSet_Ioi h_inner_t]
      have h_dom : IntegrableOn (fun t ↦ Real.exp (-(x * t)) *
          (z * s ^ (α - 1) * Real.exp (-(z * t * s ^ α)))) (Ioi 0) := by
        refine IntegrableOn.congr_fun
          ((integrableOn_exp_neg_mul_Ioi hrate).const_mul (z * s ^ (α - 1)))
          (fun t _ ↦ ?_) measurableSet_Ioi
        have he : Real.exp (-((x + z * s ^ α) * t)) =
            Real.exp (-(x * t)) * Real.exp (-(z * t * s ^ α)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he]; ring
      have hf := h_dom.hasFiniteIntegral
      rw [HasFiniteIntegral] at hf
      refine lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t _ ↦ ?_)) hf
      rw [Real.eNorm_eq_ofReal (by positivity)]
    have h_enorm : Integrable (Function.uncurry g)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hg_meas.eNorm.aemeasurable]
      refine lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht ↦ ?_)) hlt_top
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      rw [Function.uncurry_apply_pair, Real.eNorm_eq_ofReal (hg_nn t ht u hu)]
    have hint_prod := MeasureTheory.integral_integral_swap h_enorm
    have h_lhs : (∫ u in Ioi 0, ∫ t in Ioi 0, g t u) =
        ∫ u in Ioi 0, Real.exp (-(s * u)) *
          ((u / α) * ∫ t in Ioi 0, Real.exp (-(x * t)) * fα α (z * t) u / t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [g]; ring
    have h_rhs : (∫ t in Ioi 0, ∫ u in Ioi 0, g t u) =
        ∫ t in Ioi 0, Real.exp (-(x * t)) *
          ∫ u in Ioi 0, Real.exp (-(s * u)) * (u * fα α (z * t) u / (α * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [g]; ring
    rw [← h_lhs, ← h_rhs, hint_prod]
  rw [hswap, h1]

end

end Papers.arxiv_2609_22952
