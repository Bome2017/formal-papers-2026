module

public import Papers.arxiv_2607_05922.Defs
public import Mathlib.Analysis.Normed.Group.RadialFunction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Closed-Form Radial Solution Witness for the Reversed Stein–Weiss System

Explicit closed-form radial solution pair on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) for
the reversed Stein–Weiss Euler–Lagrange integral system, establishing joint intended-domain
satisfiability for $0 < \alpha + \beta$.

## Main declarations

* `Papers.arxiv_2607_05922.steinWeissRadialWitness`,
  `Papers.arxiv_2607_05922.steinWeissRadialWitness_def`,
  `Papers.arxiv_2607_05922.steinWeissRadialWitness_apply`,
  `Papers.arxiv_2607_05922.steinWeissRadialWitness_zero`: the radial solution witness
  $u(x) = v(x) = (\pi^2 / 2)^{1/3} \|x\| (1 + \|x\|^2)$ on $\mathbb{R}^2$ for
  $\alpha = \beta = 1$, $p_1 = p_2 = 2$, $\Lambda = 2$.
* `Papers.arxiv_2607_05922.isPositiveSteinWeissSolution_steinWeissRadialWitness` and
  `Papers.arxiv_2607_05922.isAEPositiveSteinWeissSolution_steinWeissRadialWitness`: verification
  that `steinWeissRadialWitness` solves the reversed Stein–Weiss system pointwise and a.e.
* `Papers.arxiv_2607_05922.steinWeissRadialWitness_satisfies_hypotheses`: joint satisfaction of
  all parameter hypotheses and the pointwise positive solution predicate.
* `Papers.arxiv_2607_05922.isRadial_steinWeissRadialWitness`,
  `Papers.arxiv_2607_05922.steinWeissRadialWitness_radialSymm`, and
  `Papers.arxiv_2607_05922.steinWeissRadialWitness_radialMono`: radial symmetry and radial
  monotonicity about the origin.

## Source correspondence

* `arXiv:2607.05922v1`, Theorem 1.1 (`\label{Rth3}`, equations `(1.13)`–`(1.14)`):
  intended-domain non-vacuity witness (`steinWeissRadialWitness`) for $0 < \alpha + \beta$.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_05922

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Common `ℝ²` polar and odd-symmetry integration helpers -/

private lemma volume_real_ball_fin_two :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_nonneg]

private lemma integrable_norm_r2_iff {f : ℝ → ℝ} :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ f ‖y‖) volume ↔
      IntegrableOn (fun r : ℝ ↦ r * f r) (Ioi 0) := by
  rw [integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
  simp

private lemma integral_norm_r2 (f : ℝ → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin 2), f ‖y‖ =
      (2 * Real.pi) * ∫ r in Ioi (0 : ℝ), r * f r := by
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin,
    volume_real_ball_fin_two]
  simp [mul_assoc]

private lemma integrable_and_integral_inner_mul_radial {k : ℝ → ℝ}
    (hk : Measurable k) {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Integrable g volume)
    (hdom : ∀ y, |k ‖y‖| * ‖y‖ ≤ g y) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y ↦ inner ℝ x y * k ‖y‖) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin 2), inner ℝ x y * k ‖y‖ = 0 := by
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x y * k ‖y‖)
      volume :=
    ((continuous_const.inner continuous_id).measurable.mul
      (hk.comp continuous_norm.measurable)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume, ‖inner ℝ x y * k ‖y‖‖ ≤ ‖x‖ * g y := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |inner ℝ x y| * |k ‖y‖| ≤ (‖x‖ * ‖y‖) * |k ‖y‖| :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x y) (abs_nonneg _)
      _ = ‖x‖ * (|k ‖y‖| * ‖y‖) := by ring
      _ ≤ ‖x‖ * g y := mul_le_mul_of_nonneg_left (hdom y) (norm_nonneg x)
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x y * k ‖y‖) volume :=
    (hg.const_mul ‖x‖).mono' hmeas hbound
  have hneg : ∫ y : EuclideanSpace ℝ (Fin 2), inner ℝ x y * k ‖y‖ =
      -(∫ y : EuclideanSpace ℝ (Fin 2), inner ℝ x y * k ‖y‖) := by
    calc
      ∫ y : EuclideanSpace ℝ (Fin 2), inner ℝ x y * k ‖y‖
          = ∫ y : EuclideanSpace ℝ (Fin 2), inner ℝ x (-y) * k ‖-y‖ :=
        (integral_neg_eq_self (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ x y * k ‖y‖)
          volume).symm
      _ = ∫ y : EuclideanSpace ℝ (Fin 2), -(inner ℝ x y * k ‖y‖) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp [inner_neg_right, norm_neg]
      _ = -(∫ y : EuclideanSpace ℝ (Fin 2), inner ℝ x y * k ‖y‖) := integral_neg _
  exact ⟨hint, by linarith⟩

private lemma tendsto_div_one_add_sq_atTop :
    Tendsto (fun r : ℝ ↦ r / (1 + r ^ 2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [div_le_iff₀ (by positivity)]
    calc
      r = r⁻¹ * r ^ 2 := by field_simp
      _ ≤ r⁻¹ * (1 + r ^ 2) := by
        gcongr
        linarith

private lemma integral_const_mul_sub_add {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {h₁ h₂ h₃ : E → ℝ} (hh₁ : Integrable h₁ μ) (hh₂ : Integrable h₂ μ) (hh₃ : Integrable h₃ μ)
    (c a : ℝ) :
    ∫ y, c * (a * h₁ y - 2 * h₂ y + h₃ y) ∂μ =
      c * (a * ∫ y, h₁ y ∂μ - 2 * ∫ y, h₂ y ∂μ + ∫ y, h₃ y ∂μ) := by
  have h12 : Integrable (fun y ↦ a * h₁ y - 2 * h₂ y) μ :=
    (hh₁.const_mul a).sub (hh₂.const_mul 2)
  have hadd : ∫ y, (a * h₁ y - 2 * h₂ y + h₃ y) ∂μ =
      (∫ y, (a * h₁ y - 2 * h₂ y) ∂μ) + ∫ y, h₃ y ∂μ :=
    integral_add h12 hh₃
  have hsub : ∫ y, (a * h₁ y - 2 * h₂ y) ∂μ =
      (∫ y, a * h₁ y ∂μ) - ∫ y, 2 * h₂ y ∂μ :=
    integral_sub (hh₁.const_mul a) (hh₂.const_mul 2)
  rw [integral_const_mul, hadd, hsub, integral_const_mul, integral_const_mul]

/-! ### Closed-form radial solution witness for `0 < α + β` -/

section RadialWitness

/-- Closed-form radial solution witness
$u(x) = (\pi^2 / 2)^{1/3} \|x\| (1 + \|x\|^2)$ on $\mathbb{R}^2$. -/
def steinWeissRadialWitness (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) * ‖x‖ * (1 + ‖x‖ ^ 2)

theorem steinWeissRadialWitness_def :
    steinWeissRadialWitness =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) * ‖x‖ * (1 + ‖x‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem steinWeissRadialWitness_apply (x : EuclideanSpace ℝ (Fin 2)) :
    steinWeissRadialWitness x =
      (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) * ‖x‖ * (1 + ‖x‖ ^ 2) := by
  rfl

/-- The radial witness vanishes at the origin. -/
theorem steinWeissRadialWitness_zero : steinWeissRadialWitness 0 = 0 := by
  simp

private lemma radialConst_pos : 0 < (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma radialWitness_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ steinWeissRadialWitness x := by
  rw [steinWeissRadialWitness_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma radialWitness_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < steinWeissRadialWitness x := by
  rw [steinWeissRadialWitness_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  positivity

private lemma continuous_steinWeissRadialWitness : Continuous steinWeissRadialWitness := by
  rw [steinWeissRadialWitness_def]
  fun_prop

private lemma hasDerivAt_radialAntiderivOne (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t / (1 + t ^ 2) + Real.arctan t) / 2)
      (1 / (1 + r ^ 2) ^ 2) r := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2))
      ((1 * (1 + r ^ 2) - r * (2 * r)) / (1 + r ^ 2) ^ 2) r := by
    refine (hasDerivAt_id r).div ?_ hden
    simpa using ((hasDerivAt_id r).pow 2).const_add 1
  have h2 := Real.hasDerivAt_arctan r
  have hsum := (h1.add h2).div_const 2
  convert hsum using 1
  field_simp
  ring

private lemma hasDerivAt_radialAntiderivTwo (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (-t / (1 + t ^ 2) + Real.arctan t) / 2)
      (r ^ 2 / (1 + r ^ 2) ^ 2) r := by
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ -t / (1 + t ^ 2))
      ((-1 * (1 + r ^ 2) - (-r) * (2 * r)) / (1 + r ^ 2) ^ 2) r := by
    refine (hasDerivAt_id r).neg.div ?_ hden
    simpa using ((hasDerivAt_id r).pow 2).const_add 1
  have h2 := Real.hasDerivAt_arctan r
  have hsum := (h1.add h2).div_const 2
  convert hsum using 1
  field_simp
  ring

private lemma integrable_and_integral_radialInv :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖⁻¹ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) = Real.pi ^ 2 / 2 := by
  have htend : Tendsto (fun t : ℝ ↦ (t / (1 + t ^ 2) + Real.arctan t) / 2)
      atTop (𝓝 (Real.pi / 4)) := by
    have harctan : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have hcomb := (tendsto_div_one_add_sq_atTop.add harctan).div_const (2 : ℝ)
    convert hcomb using 2
    ring
  have hint_oi : IntegrableOn (fun r : ℝ ↦ 1 / (1 + r ^ 2) ^ 2) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hasDerivAt_radialAntiderivOne r)
      (fun r _ ↦ by positivity) htend
  have hint_eq : ∫ r in Ioi (0 : ℝ), 1 / (1 + r ^ 2) ^ 2 = Real.pi / 4 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
      (fun r _ ↦ hasDerivAt_radialAntiderivOne r) (fun r _ ↦ by positivity) htend
    simpa using h
  have hfun_eq : ∀ r ∈ Ioi (0 : ℝ),
      r * (r⁻¹ * (1 + r ^ 2) ^ (-2 : ℝ)) = 1 / (1 + r ^ 2) ^ 2 := by
    intro r hr
    have hr0 : r ≠ 0 := hr.out.ne'
    have hrpow : (1 + r ^ 2) ^ (-2 : ℝ) = ((1 + r ^ 2) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    rw [hrpow]
    field_simp
  have hint_oi' : IntegrableOn (fun r : ℝ ↦ r * (r⁻¹ * (1 + r ^ 2) ^ (-2 : ℝ))) (Ioi 0) :=
    hint_oi.congr_fun (fun r hr ↦ (hfun_eq r hr).symm) measurableSet_Ioi
  have hint_r2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖y‖⁻¹ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) volume :=
    integrable_norm_r2_iff.mpr hint_oi'
  have hval : ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖⁻¹ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) =
      Real.pi ^ 2 / 2 := by
    rw [integral_norm_r2 (fun r : ℝ ↦ r⁻¹ * (1 + r ^ 2) ^ (-2 : ℝ)),
      setIntegral_congr_fun measurableSet_Ioi hfun_eq, hint_eq]
    ring
  exact ⟨hint_r2, hval⟩

private lemma integrable_and_integral_radialSq :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) = Real.pi ^ 2 / 2 := by
  have htend : Tendsto (fun t : ℝ ↦ (-t / (1 + t ^ 2) + Real.arctan t) / 2)
      atTop (𝓝 (Real.pi / 4)) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t / (1 + t ^ 2)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_div_one_add_sq_atTop.neg
    have harctan : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have hcomb := (hneg.add harctan).div_const (2 : ℝ)
    convert hcomb using 2
    ring
  have hint_oi : IntegrableOn (fun r : ℝ ↦ r ^ 2 / (1 + r ^ 2) ^ 2) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hasDerivAt_radialAntiderivTwo r)
      (fun r _ ↦ by positivity) htend
  have hint_eq : ∫ r in Ioi (0 : ℝ), r ^ 2 / (1 + r ^ 2) ^ 2 = Real.pi / 4 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
      (fun r _ ↦ hasDerivAt_radialAntiderivTwo r) (fun r _ ↦ by positivity) htend
    simpa using h
  have hfun_eq : ∀ r ∈ Ioi (0 : ℝ),
      r * (r * (1 + r ^ 2) ^ (-2 : ℝ)) = r ^ 2 / (1 + r ^ 2) ^ 2 := by
    intro r _
    have hrpow : (1 + r ^ 2) ^ (-2 : ℝ) = ((1 + r ^ 2) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    rw [hrpow]
    field_simp
  have hint_oi' : IntegrableOn (fun r : ℝ ↦ r * (r * (1 + r ^ 2) ^ (-2 : ℝ))) (Ioi 0) :=
    hint_oi.congr_fun (fun r hr ↦ (hfun_eq r hr).symm) measurableSet_Ioi
  have hint_r2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖y‖ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) volume :=
    integrable_norm_r2_iff.mpr hint_oi'
  have hval : ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) =
      Real.pi ^ 2 / 2 := by
    rw [integral_norm_r2 (fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-2 : ℝ)),
      setIntegral_congr_fun measurableSet_Ioi hfun_eq, hint_eq]
    ring
  exact ⟨hint_r2, hval⟩

private lemma integrable_and_integral_radialCross (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      inner ℝ x y * (‖y‖⁻¹ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ))) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin 2),
        inner ℝ x y * (‖y‖⁻¹ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) = 0 := by
  let k : ℝ → ℝ := fun r ↦ r⁻¹ * (1 + r ^ 2) ^ (-2 : ℝ)
  have hk_meas : Measurable k := by
    refine measurable_inv.mul ?_
    exact (measurable_const.add (measurable_id.pow_const 2)).pow_const (-2)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ (‖y‖⁻¹ + ‖y‖) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
  have hg_eq : g = fun y ↦ ‖y‖⁻¹ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) +
      ‖y‖ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
    ext y
    ring
  have hg_int : Integrable g volume := by
    rw [hg_eq]
    exact integrable_and_integral_radialInv.1.add integrable_and_integral_radialSq.1
  have hdom : ∀ y : EuclideanSpace ℝ (Fin 2), |k ‖y‖| * ‖y‖ ≤ g y := by
    intro y
    have hpow_pos : 0 ≤ (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by positivity
    have hnonneg : 0 ≤ k ‖y‖ := mul_nonneg (inv_nonneg.mpr (norm_nonneg y)) hpow_pos
    rw [abs_of_nonneg hnonneg]
    by_cases hy : y = 0
    · subst hy
      simp [k, g]
    · have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hmul : k ‖y‖ * ‖y‖ = (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
        dsimp [k]
        field_simp
      have hone : (1 : ℝ) ≤ ‖y‖⁻¹ + ‖y‖ := by
        rcases le_total ‖y‖ 1 with hle | hge
        · have : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ hypos).mpr hle
          linarith [norm_nonneg y]
        · linarith [inv_nonneg.mpr (norm_nonneg y)]
      rw [hmul]
      calc
        (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) = 1 * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := (one_mul _).symm
        _ ≤ (‖y‖⁻¹ + ‖y‖) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right hone hpow_pos
  exact integrable_and_integral_inner_mul_radial hk_meas hg_int hdom x

private lemma radialConst_rpow_neg_two_mul :
    ((Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3)) ^ (-2 : ℝ) * (Real.pi ^ 2 / 2) =
      (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) := by
  have hA : 0 < Real.pi ^ 2 / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [← Real.rpow_mul hA.le]
  conv_lhs => rhs; rw [← Real.rpow_one (Real.pi ^ 2 / 2)]
  rw [← Real.rpow_add hA]
  norm_num

private lemma radialWitness_integrable_and_pot (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y ↦ ‖x - y‖ ^ (2 : ℝ) * (steinWeissRadialWitness y) ^ (-2 : ℝ) *
      ‖y‖ ^ (1 : ℝ)) volume ∧
      steinWeissRadialWitness x = ‖x‖ ^ (1 : ℝ) * reversedSteinWeissPot 2 1 2
        steinWeissRadialWitness x := by
  let c₁ : ℝ := (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3)
  let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖⁻¹ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
  let h₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ inner ℝ x y * (‖y‖⁻¹ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ))
  let h₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
  let expanded : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ c₁ ^ (-2 : ℝ) * (‖x‖ ^ 2 * h₁ y - 2 * h₂ y + h₃ y)
  have hh₁ := integrable_and_integral_radialInv
  have hh₂ := integrable_and_integral_radialCross x
  have hh₃ := integrable_and_integral_radialSq
  have hexp_int : Integrable expanded volume :=
    (((hh₁.1.const_mul (‖x‖ ^ 2)).sub (hh₂.1.const_mul 2)).add hh₃.1).const_mul (c₁ ^ (-2 : ℝ))
  have hae_ne : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp
  have hae_eq :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖x - y‖ ^ (2 : ℝ) * (steinWeissRadialWitness y) ^ (-2 : ℝ) * ‖y‖ ^ (1 : ℝ)) =ᵐ[volume]
        expanded := by
    filter_upwards [hae_ne] with y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hc₁pos : 0 < c₁ := radialConst_pos
    have h1pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hnorm_sq : ‖x - y‖ ^ (2 : ℝ) = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
      rw [Real.rpow_two, norm_sub_sq_real]
    have hpow_y : (steinWeissRadialWitness y) ^ (-2 : ℝ) * ‖y‖ ^ (1 : ℝ) =
        c₁ ^ (-2 : ℝ) * h₁ y := by
      rw [steinWeissRadialWitness_apply]
      change (c₁ * ‖y‖ * (1 + ‖y‖ ^ 2)) ^ (-2 : ℝ) * ‖y‖ ^ (1 : ℝ) = c₁ ^ (-2 : ℝ) * h₁ y
      rw [Real.mul_rpow (mul_nonneg hc₁pos.le hypos.le) h1pos.le,
        Real.mul_rpow hc₁pos.le hypos.le, mul_assoc, mul_assoc]
      congr 1
      rw [← mul_assoc,
        mul_right_comm (‖y‖ ^ (-2 : ℝ)) ((1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) (‖y‖ ^ (1 : ℝ)),
        ← Real.rpow_add hypos]
      norm_num [Real.rpow_neg_one, h₁]
    have hnorm2_mul : ‖y‖ ^ 2 * h₁ y = h₃ y := by
      have hy0 : ‖y‖ ≠ 0 := hypos.ne'
      dsimp [h₁, h₃]
      field_simp
    calc
      ‖x - y‖ ^ (2 : ℝ) * (steinWeissRadialWitness y) ^ (-2 : ℝ) * ‖y‖ ^ (1 : ℝ)
          = ‖x - y‖ ^ (2 : ℝ) *
              ((steinWeissRadialWitness y) ^ (-2 : ℝ) * ‖y‖ ^ (1 : ℝ)) := by ring
      _ = (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) * (c₁ ^ (-2 : ℝ) * h₁ y) := by
        rw [hnorm_sq, hpow_y]
      _ = c₁ ^ (-2 : ℝ) * (‖x‖ ^ 2 * h₁ y - 2 * h₂ y + ‖y‖ ^ 2 * h₁ y) := by
        dsimp [h₁, h₂]
        ring
      _ = expanded y := by
        dsimp [expanded]
        rw [hnorm2_mul]
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖x - y‖ ^ (2 : ℝ) * (steinWeissRadialWitness y) ^ (-2 : ℝ) * ‖y‖ ^ (1 : ℝ)) volume :=
    hexp_int.congr hae_eq.symm
  have hintegral_exp : ∫ y : EuclideanSpace ℝ (Fin 2), expanded y = c₁ * (1 + ‖x‖ ^ 2) := by
    have hlin := integral_const_mul_sub_add hh₁.1 hh₂.1 hh₃.1 (c₁ ^ (-2 : ℝ)) (‖x‖ ^ 2)
    rw [show (∫ y, expanded y) =
        c₁ ^ (-2 : ℝ) * ((‖x‖ ^ 2 * ∫ y, h₁ y) - 2 * (∫ y, h₂ y) + (∫ y, h₃ y)) from hlin,
      hh₁.2, hh₂.2, hh₃.2]
    calc
      c₁ ^ (-2 : ℝ) * (‖x‖ ^ 2 * (Real.pi ^ 2 / 2) - 2 * 0 + Real.pi ^ 2 / 2)
          = (c₁ ^ (-2 : ℝ) * (Real.pi ^ 2 / 2)) * (1 + ‖x‖ ^ 2) := by ring
      _ = c₁ * (1 + ‖x‖ ^ 2) := by rw [radialConst_rpow_neg_two_mul]
  have hpot : reversedSteinWeissPot 2 1 2 steinWeissRadialWitness x = c₁ * (1 + ‖x‖ ^ 2) := by
    rw [reversedSteinWeissPot_def, integral_congr_ae hae_eq, hintegral_exp]
  refine ⟨hint, ?_⟩
  rw [hpot, Real.rpow_one, steinWeissRadialWitness_apply]
  change c₁ * ‖x‖ * (1 + ‖x‖ ^ 2) = ‖x‖ * (c₁ * (1 + ‖x‖ ^ 2))
  ring

/-- `steinWeissRadialWitness` is a pointwise positive solution pair of the reversed Stein–Weiss
system with $\alpha = \beta = 1$, $p_1 = p_2 = 2$, and $\Lambda = 2$ on $\mathbb{R}^2$. -/
theorem isPositiveSteinWeissSolution_steinWeissRadialWitness :
    IsPositiveSteinWeissSolution 1 1 2 2 2
      steinWeissRadialWitness steinWeissRadialWitness := by
  rw [isPositiveSteinWeissSolution_iff]
  refine ⟨⟨MemLocLinfty.of_continuous continuous_steinWeissRadialWitness,
      MemLocLinfty.of_continuous continuous_steinWeissRadialWitness⟩,
    ⟨radialWitness_nonneg, radialWitness_nonneg⟩,
    fun x hx ↦ ⟨radialWitness_pos hx, radialWitness_pos hx⟩,
    radialWitness_integrable_and_pot, radialWitness_integrable_and_pot⟩

/-- `steinWeissRadialWitness` is an almost-everywhere positive solution pair of the reversed
Stein–Weiss system with $\alpha = \beta = 1$, $p_1 = p_2 = 2$, and $\Lambda = 2$ on
$\mathbb{R}^2$. -/
theorem isAEPositiveSteinWeissSolution_steinWeissRadialWitness :
    IsAEPositiveSteinWeissSolution 1 1 2 2 2
      steinWeissRadialWitness steinWeissRadialWitness :=
  isPositiveSteinWeissSolution_steinWeissRadialWitness.isAEPositiveSteinWeissSolution

/-- Joint satisfaction of all parameter bounds (including $0 < \alpha + \beta$) and the
pointwise reversed Stein–Weiss solution predicate for `steinWeissRadialWitness`. -/
theorem steinWeissRadialWitness_satisfies_hypotheses :
    (1 ≤ (2 : ℕ) ∧ (0 : ℝ) < 2 ∧ 1 < min (2 : ℝ) 2 ∧
      (0 ≤ (1 : ℝ) ∧ (1 : ℝ) < (2 : ℝ) / (2 - 1)) ∧
      (0 ≤ (1 : ℝ) ∧ (1 : ℝ) < (2 : ℝ) / (2 - 1)) ∧
      1 / ((2 : ℝ) - 1) + 1 / ((2 : ℝ) - 1) ≤ (1 + 1 + (2 : ℝ)) / 2 ∧
      (0 : ℝ) < 1 + 1) ∧
      IsPositiveSteinWeissSolution 1 1 2 2 2
        steinWeissRadialWitness steinWeissRadialWitness := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
    isPositiveSteinWeissSolution_steinWeissRadialWitness⟩

/-- `steinWeissRadialWitness` is a radial function on $\mathbb{R}^2$. -/
theorem isRadial_steinWeissRadialWitness : Function.IsRadial steinWeissRadialWitness := by
  rw [Function.isRadial_def]
  intro x y hxy
  simp [hxy]

/-- `steinWeissRadialWitness` is radially symmetric about the origin. -/
theorem steinWeissRadialWitness_radialSymm (x y : EuclideanSpace ℝ (Fin 2))
    (hxy : ‖x‖ = ‖y‖) :
    steinWeissRadialWitness x = steinWeissRadialWitness y := by
  simp [hxy]

/-- `steinWeissRadialWitness` is radially increasing about the origin. -/
theorem steinWeissRadialWitness_radialMono (x y : EuclideanSpace ℝ (Fin 2))
    (hxy : ‖x‖ ≤ ‖y‖) :
    steinWeissRadialWitness x ≤ steinWeissRadialWitness y := by
  rw [steinWeissRadialWitness_apply, steinWeissRadialWitness_apply]
  have hc : 0 ≤ (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) := radialConst_pos.le
  have h1 : 1 + ‖x‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 := by gcongr
  have hx0 : 0 ≤ (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) * ‖x‖ :=
    mul_nonneg hc (norm_nonneg x)
  have hsq : 0 ≤ 1 + ‖y‖ ^ 2 := by positivity
  calc
    (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) * ‖x‖ * (1 + ‖x‖ ^ 2)
        ≤ (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) * ‖x‖ * (1 + ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hx0
    _ ≤ (Real.pi ^ 2 / 2) ^ ((1 : ℝ) / 3) * ‖y‖ * (1 + ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hc) hsq

end RadialWitness

end Papers.arxiv_2607_05922
