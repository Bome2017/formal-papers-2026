module

public import Papers.arxiv_2607_05922.Defs
public import Papers.arxiv_2607_05922.MovingPlaneGeom
public import Mathlib.Analysis.Normed.Group.RadialFunction

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Shifted-Bubble Boundary Counterexample for the Reversed Stein–Weiss System

Explicit closed-form shifted-bubble solution on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) for
the reversed Stein–Weiss Euler–Lagrange integral system at the boundary parameters
$\alpha = \beta = 0$, $p_1 = p_2 = 3$, and $\Lambda = 2$.

## Main declarations

* `Papers.arxiv_2607_05922.steinWeissShiftedCenter` and
  `Papers.arxiv_2607_05922.steinWeissShiftedBubble`: the shifted center $e_1 \in \mathbb{R}^2$
  and closed-form solution $u(x) = (\pi / 2)^{1/4} (1 + \|x - e_1\|^2)$.
* `Papers.arxiv_2607_05922.isPositiveSteinWeissSolution_steinWeissShiftedBubble` and
  `Papers.arxiv_2607_05922.isAEPositiveSteinWeissSolution_steinWeissShiftedBubble`: verification
  that `steinWeissShiftedBubble` solves the reversed Stein–Weiss system pointwise and a.e.
* `Papers.arxiv_2607_05922.not_isRadial_steinWeissShiftedBubble`,
  `Papers.arxiv_2607_05922.steinWeissShiftedBubble_not_radialSymm`, and
  `Papers.arxiv_2607_05922.steinWeissShiftedBubble_not_radialMono`: refutations of pointwise
  origin-centered radial symmetry and radial monotonicity.
* `Papers.arxiv_2607_05922.steinWeissShiftedBubble_not_ae_radialSymm`,
  `Papers.arxiv_2607_05922.steinWeissShiftedBubble_not_ae_isRadial`,
  `Papers.arxiv_2607_05922.steinWeissShiftedBubble_not_ae_radialMono`, and
  `Papers.arxiv_2607_05922.steinWeissShiftedBubble_counterexample`: refutations of
  origin-centered radial symmetry and monotonicity up to Lebesgue null sets, together with
  satisfaction of all printed parameter inequalities.

## Source correspondence

* `arXiv:2607.05922v1`, Theorem 1.1 (`\label{Rth3}`, equations `(1.13)`–`(1.14)`): boundary
  counterexample at $\alpha = \beta = 0$, under standard Lean axioms; see
  `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_05922

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### `ℝ²` polar and odd-symmetry integration helpers -/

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
    refine Eventually.of_forall fun y ↦ ?_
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
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp [inner_neg_right, norm_neg]
      _ = -(∫ y : EuclideanSpace ℝ (Fin 2), inner ℝ x y * k ‖y‖) := integral_neg _
  exact ⟨hint, by linarith⟩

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

/-! ### Shifted-bubble counterexample at `α = 0` and `β = 0` -/

section ShiftedBubble

/-- The first standard basis vector $e_1 \in \mathbb{R}^2$, serving as the bubble center. -/
def steinWeissShiftedCenter : EuclideanSpace ℝ (Fin 2) :=
  stdUnitVec (by decide : 1 ≤ 2)

theorem steinWeissShiftedCenter_def :
    steinWeissShiftedCenter = stdUnitVec (by decide : 1 ≤ 2) := by
  rfl

@[simp, grind =]
theorem norm_steinWeissShiftedCenter : ‖steinWeissShiftedCenter‖ = 1 := by
  rw [steinWeissShiftedCenter_def, norm_stdUnitVec]

/-- Closed-form shifted-bubble solution
$u(x) = (\pi / 2)^{1/4} (1 + \|x - e_1\|^2)$ on $\mathbb{R}^2$. -/
def steinWeissShiftedBubble (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.pi / 2) ^ ((1 : ℝ) / 4) * (1 + ‖x - steinWeissShiftedCenter‖ ^ 2)

theorem steinWeissShiftedBubble_def (x : EuclideanSpace ℝ (Fin 2)) :
    steinWeissShiftedBubble x =
      (Real.pi / 2) ^ ((1 : ℝ) / 4) * (1 + ‖x - steinWeissShiftedCenter‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem steinWeissShiftedBubble_apply (x : EuclideanSpace ℝ (Fin 2)) :
    steinWeissShiftedBubble x =
      (Real.pi / 2) ^ ((1 : ℝ) / 4) * (1 + ‖x - steinWeissShiftedCenter‖ ^ 2) := by
  rfl

private lemma shiftedConst_pos : 0 < (Real.pi / 2) ^ ((1 : ℝ) / 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma shiftedBubble_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < steinWeissShiftedBubble x := by
  rw [steinWeissShiftedBubble_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma continuous_steinWeissShiftedBubble : Continuous steinWeissShiftedBubble := by
  have hfun : steinWeissShiftedBubble = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Real.pi / 2) ^ ((1 : ℝ) / 4) * (1 + ‖x - steinWeissShiftedCenter‖ ^ 2) :=
    funext steinWeissShiftedBubble_def
  rw [hfun]
  fun_prop

private lemma hasDerivAt_shiftedAntiderivOne (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -1 / (4 * (1 + t ^ 2) ^ 2))
      (r / (1 + r ^ 2) ^ 3) r := by
  have hden : 4 * (1 + r ^ 2) ^ 2 ≠ 0 := by positivity
  have hpoly : HasDerivAt (fun t : ℝ ↦ 4 * (1 + t ^ 2) ^ 2)
      (4 * (2 * (1 + r ^ 2) ^ 1 * (2 * r))) r := by
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    refine (hinner.pow 2).const_mul 4 |>.congr_deriv ?_
    ring
  have hq := (hasDerivAt_const r (-1 : ℝ)).div hpoly hden
  convert hq using 1
  field_simp
  ring

private lemma hasDerivAt_shiftedAntiderivTwo (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -1 / (2 * (1 + t ^ 2)) + 1 / (4 * (1 + t ^ 2) ^ 2))
      (r ^ 3 / (1 + r ^ 2) ^ 3) r := by
  have hden1 : 2 * (1 + r ^ 2) ≠ 0 := by positivity
  have hden2 : 4 * (1 + r ^ 2) ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have hp1 : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t ^ 2)) (2 * (2 * r)) r :=
    hinner.const_mul 2
  have hp2 : HasDerivAt (fun t : ℝ ↦ 4 * (1 + t ^ 2) ^ 2)
      (4 * (2 * (1 + r ^ 2) * (2 * r))) r := by
    refine (hinner.pow 2).const_mul 4 |>.congr_deriv ?_
    ring
  have hd1 := (hasDerivAt_const r (-1 : ℝ)).div hp1 hden1
  have hd2 := (hasDerivAt_const r (1 : ℝ)).div hp2 hden2
  convert hd1.add hd2 using 1
  field_simp
  ring

private lemma tendsto_one_add_sq_atTop :
    Tendsto (fun t : ℝ ↦ 1 + t ^ 2) atTop atTop :=
  tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))

private lemma tendsto_two_mul_one_add_sq_atTop :
    Tendsto (fun t : ℝ ↦ 2 * (1 + t ^ 2)) atTop atTop :=
  tendsto_one_add_sq_atTop.const_mul_atTop (by norm_num)

private lemma tendsto_four_mul_one_add_sq_sq_atTop :
    Tendsto (fun t : ℝ ↦ 4 * (1 + t ^ 2) ^ 2) atTop atTop :=
  ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_one_add_sq_atTop).const_mul_atTop
    (by norm_num)

private lemma integrable_and_integral_shiftedOne :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin 2), (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) = Real.pi / 2 := by
  have htend : Tendsto (fun t : ℝ ↦ -1 / (4 * (1 + t ^ 2) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_four_mul_one_add_sq_sq_atTop
  have hint_oi : IntegrableOn (fun r : ℝ ↦ r / (1 + r ^ 2) ^ 3) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hasDerivAt_shiftedAntiderivOne r)
      (fun r hr ↦ div_nonneg hr.out.le (by positivity)) htend
  have hint_eq : ∫ r in Ioi (0 : ℝ), r / (1 + r ^ 2) ^ 3 = 1 / 4 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun r _ ↦ hasDerivAt_shiftedAntiderivOne r)
      (fun r hr ↦ div_nonneg hr.out.le (by positivity)) htend
    norm_num at h
    exact h
  have hfun_eq : ∀ r ∈ Ioi (0 : ℝ),
      r * (1 + r ^ 2) ^ (-3 : ℝ) = r / (1 + r ^ 2) ^ 3 := by
    intro r _
    have hrpow : (1 + r ^ 2) ^ (-3 : ℝ) = ((1 + r ^ 2) ^ (3 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [hrpow, div_eq_mul_inv]
  have hint_oi' : IntegrableOn (fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-3 : ℝ)) (Ioi 0) :=
    hint_oi.congr_fun (fun r hr ↦ (hfun_eq r hr).symm) measurableSet_Ioi
  have hint_r2 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)) volume :=
    integrable_norm_r2_iff.mpr hint_oi'
  have hval : ∫ z : EuclideanSpace ℝ (Fin 2), (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) = Real.pi / 2 := by
    rw [integral_norm_r2 (fun r : ℝ ↦ (1 + r ^ 2) ^ (-3 : ℝ)),
      setIntegral_congr_fun measurableSet_Ioi hfun_eq, hint_eq]
    ring
  exact ⟨hint_r2, hval⟩

private lemma integrable_and_integral_shiftedSq :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) = Real.pi / 2 := by
  have htend : Tendsto (fun t : ℝ ↦ -1 / (2 * (1 + t ^ 2)) + 1 / (4 * (1 + t ^ 2) ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -1 / (2 * (1 + t ^ 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_two_mul_one_add_sq_atTop
    have h2 : Tendsto (fun t : ℝ ↦ 1 / (4 * (1 + t ^ 2) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_four_mul_one_add_sq_sq_atTop
    simpa using h1.add h2
  have hint_oi : IntegrableOn (fun r : ℝ ↦ r ^ 3 / (1 + r ^ 2) ^ 3) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hasDerivAt_shiftedAntiderivTwo r)
      (fun r hr ↦ div_nonneg (pow_nonneg hr.out.le 3) (by positivity)) htend
  have hint_eq : ∫ r in Ioi (0 : ℝ), r ^ 3 / (1 + r ^ 2) ^ 3 = 1 / 4 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun r _ ↦ hasDerivAt_shiftedAntiderivTwo r)
      (fun r hr ↦ div_nonneg (pow_nonneg hr.out.le 3) (by positivity)) htend
    norm_num at h
    exact h
  have hfun_eq : ∀ r ∈ Ioi (0 : ℝ),
      r * (r ^ 2 * (1 + r ^ 2) ^ (-3 : ℝ)) = r ^ 3 / (1 + r ^ 2) ^ 3 := by
    intro r _
    have hrpow : (1 + r ^ 2) ^ (-3 : ℝ) = ((1 + r ^ 2) ^ (3 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      norm_cast
    rw [hrpow, div_eq_mul_inv]
    ring
  have hint_oi' : IntegrableOn (fun r : ℝ ↦ r * (r ^ 2 * (1 + r ^ 2) ^ (-3 : ℝ))) (Ioi 0) :=
    hint_oi.congr_fun (fun r hr ↦ (hfun_eq r hr).symm) measurableSet_Ioi
  have hint_r2 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ‖z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)) volume :=
    integrable_norm_r2_iff.mpr hint_oi'
  have hval : ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) =
      Real.pi / 2 := by
    rw [integral_norm_r2 (fun r : ℝ ↦ r ^ 2 * (1 + r ^ 2) ^ (-3 : ℝ)),
      setIntegral_congr_fun measurableSet_Ioi hfun_eq, hint_eq]
    ring
  exact ⟨hint_r2, hval⟩

private lemma integrable_and_integral_shiftedCross (x' : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      inner ℝ x' z * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin 2), inner ℝ x' z * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) = 0 := by
  let k : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-3 : ℝ)
  have hk_meas : Measurable k :=
    (measurable_const.add (measurable_id.pow_const 2)).pow_const (-3)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) + ‖z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)
  have hg_int : Integrable g volume :=
    integrable_and_integral_shiftedOne.1.add integrable_and_integral_shiftedSq.1
  have hdom : ∀ z : EuclideanSpace ℝ (Fin 2), |k ‖z‖| * ‖z‖ ≤ g z := by
    intro z
    have hpow_pos : 0 ≤ (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) := by positivity
    rw [abs_of_nonneg hpow_pos]
    have hle : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by
      nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
    calc
      (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) * ‖z‖
          ≤ (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) * (1 + ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle hpow_pos
      _ = g z := by
        dsimp [g]
        ring
  exact integrable_and_integral_inner_mul_radial hk_meas hg_int hdom x'

private lemma shiftedConst_rpow_neg_three_mul :
    ((Real.pi / 2) ^ ((1 : ℝ) / 4)) ^ (-3 : ℝ) * (Real.pi / 2) =
      (Real.pi / 2) ^ ((1 : ℝ) / 4) := by
  have hB : 0 < Real.pi / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [← Real.rpow_mul hB.le]
  conv_lhs => rhs; rw [← Real.rpow_one (Real.pi / 2)]
  rw [← Real.rpow_add hB]
  norm_num

private lemma shiftedBubble_integrable_and_pot (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y ↦ ‖x - y‖ ^ (2 : ℝ) * (steinWeissShiftedBubble y) ^ (-3 : ℝ) *
      ‖y‖ ^ (0 : ℝ)) volume ∧
      steinWeissShiftedBubble x = ‖x‖ ^ (0 : ℝ) * reversedSteinWeissPot 2 0 3
        steinWeissShiftedBubble x := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := steinWeissShiftedCenter
  let c₂ : ℝ := (Real.pi / 2) ^ ((1 : ℝ) / 4)
  let x' : EuclideanSpace ℝ (Fin 2) := x - x₀
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ ‖x - y‖ ^ (2 : ℝ) * (steinWeissShiftedBubble y) ^ (-3 : ℝ) * ‖y‖ ^ (0 : ℝ)
  let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)
  let h₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ inner ℝ x' z * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)
  let h₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)
  let expanded : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ c₂ ^ (-3 : ℝ) * (‖x'‖ ^ 2 * h₁ z - 2 * h₂ z + h₃ z)
  have hh₁ := integrable_and_integral_shiftedOne
  have hh₂ := integrable_and_integral_shiftedCross x'
  have hh₃ := integrable_and_integral_shiftedSq
  have hexp_int : Integrable expanded volume :=
    (((hh₁.1.const_mul (‖x'‖ ^ 2)).sub (hh₂.1.const_mul 2)).add hh₃.1).const_mul (c₂ ^ (-3 : ℝ))
  have hshift_eq : (fun z ↦ f (z + x₀)) = expanded := by
    ext z
    have hc₂pos : 0 < c₂ := shiftedConst_pos
    have h1pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hsub : x - (z + x₀) = x' - z := by
      dsimp [x']
      abel
    have hadd_sub : (z + x₀) - x₀ = z := add_sub_cancel_right z x₀
    have hnorm_sq : ‖x' - z‖ ^ (2 : ℝ) = ‖x'‖ ^ 2 - 2 * inner ℝ x' z + ‖z‖ ^ 2 := by
      rw [Real.rpow_two, norm_sub_sq_real]
    have hbub : (steinWeissShiftedBubble (z + x₀)) ^ (-3 : ℝ) =
        c₂ ^ (-3 : ℝ) * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ) := by
      rw [steinWeissShiftedBubble_def]
      change (c₂ * (1 + ‖(z + x₀) - x₀‖ ^ 2)) ^ (-3 : ℝ) =
        c₂ ^ (-3 : ℝ) * (1 + ‖z‖ ^ 2) ^ (-3 : ℝ)
      rw [hadd_sub, Real.mul_rpow hc₂pos.le h1pos.le]
    dsimp only [f, expanded]
    rw [hsub, hnorm_sq, hbub, Real.rpow_zero, mul_one]
    dsimp only [h₁, h₂, h₃]
    ring
  have hint_shift : Integrable (fun z ↦ f (z + x₀)) volume := by
    rw [hshift_eq]
    exact hexp_int
  have hint : Integrable f volume := by
    have hback := hint_shift.comp_add_right (-x₀)
    refine hback.congr (Eventually.of_forall fun y ↦ ?_)
    simp
  have hintegral_exp : ∫ z : EuclideanSpace ℝ (Fin 2), expanded z = c₂ * (1 + ‖x'‖ ^ 2) := by
    have hlin := integral_const_mul_sub_add hh₁.1 hh₂.1 hh₃.1 (c₂ ^ (-3 : ℝ)) (‖x'‖ ^ 2)
    rw [show (∫ z, expanded z) =
        c₂ ^ (-3 : ℝ) * ((‖x'‖ ^ 2 * ∫ z, h₁ z) - 2 * (∫ z, h₂ z) + (∫ z, h₃ z)) from hlin,
      hh₁.2, hh₂.2, hh₃.2]
    calc
      c₂ ^ (-3 : ℝ) * (‖x'‖ ^ 2 * (Real.pi / 2) - 2 * 0 + Real.pi / 2)
          = (c₂ ^ (-3 : ℝ) * (Real.pi / 2)) * (1 + ‖x'‖ ^ 2) := by ring
      _ = c₂ * (1 + ‖x'‖ ^ 2) := by rw [shiftedConst_rpow_neg_three_mul]
  have hpot : reversedSteinWeissPot 2 0 3 steinWeissShiftedBubble x = c₂ * (1 + ‖x'‖ ^ 2) := by
    rw [reversedSteinWeissPot_def]
    calc
      ∫ y, f y = ∫ z, f (z + x₀) := (integral_add_right_eq_self f x₀).symm
      _ = ∫ z, expanded z := by rw [hshift_eq]
      _ = c₂ * (1 + ‖x'‖ ^ 2) := hintegral_exp
  refine ⟨hint, ?_⟩
  rw [hpot, Real.rpow_zero, one_mul, steinWeissShiftedBubble_def]

/-- `steinWeissShiftedBubble` is a pointwise positive solution pair of the reversed Stein–Weiss
system with $\alpha = \beta = 0$, $p_1 = p_2 = 3$, and $\Lambda = 2$ on $\mathbb{R}^2$. -/
theorem isPositiveSteinWeissSolution_steinWeissShiftedBubble :
    IsPositiveSteinWeissSolution 0 0 3 3 2
      steinWeissShiftedBubble steinWeissShiftedBubble := by
  rw [isPositiveSteinWeissSolution_iff]
  refine ⟨⟨MemLocLinfty.of_continuous continuous_steinWeissShiftedBubble,
      MemLocLinfty.of_continuous continuous_steinWeissShiftedBubble⟩,
    ⟨fun x ↦ (shiftedBubble_pos x).le, fun x ↦ (shiftedBubble_pos x).le⟩,
    fun x _ ↦ ⟨shiftedBubble_pos x, shiftedBubble_pos x⟩,
    shiftedBubble_integrable_and_pot, shiftedBubble_integrable_and_pot⟩

/-- `steinWeissShiftedBubble` is an almost-everywhere positive solution pair of the reversed
Stein–Weiss system with $\alpha = \beta = 0$, $p_1 = p_2 = 3$, and $\Lambda = 2$ on
$\mathbb{R}^2$. -/
theorem isAEPositiveSteinWeissSolution_steinWeissShiftedBubble :
    IsAEPositiveSteinWeissSolution 0 0 3 3 2
      steinWeissShiftedBubble steinWeissShiftedBubble :=
  isPositiveSteinWeissSolution_steinWeissShiftedBubble.isAEPositiveSteinWeissSolution

/-- The shifted-bubble solution fails pointwise radial symmetry about the origin. -/
theorem steinWeissShiftedBubble_not_radialSymm :
    ‖-steinWeissShiftedCenter‖ = ‖steinWeissShiftedCenter‖ ∧
      steinWeissShiftedBubble (-steinWeissShiftedCenter) ≠
        steinWeissShiftedBubble steinWeissShiftedCenter := by
  refine ⟨norm_neg steinWeissShiftedCenter, ?_⟩
  rw [steinWeissShiftedBubble_def, steinWeissShiftedBubble_def, sub_self, norm_zero,
    zero_pow two_ne_zero, add_zero, mul_one]
  have htwo : ‖-steinWeissShiftedCenter - steinWeissShiftedCenter‖ = 2 := by
    have hvec : -steinWeissShiftedCenter - steinWeissShiftedCenter =
        (-2 : ℝ) • steinWeissShiftedCenter := by
      rw [neg_smul, two_smul]
      abel
    rw [hvec, norm_smul, Real.norm_eq_abs, norm_steinWeissShiftedCenter]
    norm_num
  rw [htwo]
  have hc : 0 < (Real.pi / 2) ^ ((1 : ℝ) / 4) := shiftedConst_pos
  linarith

/-- `steinWeissShiftedBubble` is not a radial function about the origin (`Function.IsRadial`). -/
theorem not_isRadial_steinWeissShiftedBubble :
    ¬ Function.IsRadial steinWeissShiftedBubble := by
  rw [Function.isRadial_def]
  intro hrad
  exact steinWeissShiftedBubble_not_radialSymm.2
    (hrad steinWeissShiftedBubble_not_radialSymm.1)

/-- The shifted-bubble solution fails pointwise radial monotonicity about the origin. -/
theorem steinWeissShiftedBubble_not_radialMono :
    ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < ‖steinWeissShiftedCenter‖ ∧
      steinWeissShiftedBubble steinWeissShiftedCenter < steinWeissShiftedBubble 0 := by
  refine ⟨by simp, ?_⟩
  rw [steinWeissShiftedBubble_def, steinWeissShiftedBubble_def, sub_self, norm_zero, zero_sub,
    norm_neg, norm_steinWeissShiftedCenter]
  have hc : 0 < (Real.pi / 2) ^ ((1 : ℝ) / 4) := shiftedConst_pos
  linarith

/-- No function equal almost everywhere to `steinWeissShiftedBubble` is radially symmetric about
the origin. -/
theorem steinWeissShiftedBubble_not_ae_radialSymm :
    ¬ ∃ u' : EuclideanSpace ℝ (Fin 2) → ℝ,
      u' =ᵐ[volume] steinWeissShiftedBubble ∧
        ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → u' x = u' y := by
  rintro ⟨u', hu_ae, hu_rad⟩
  have hneg_mp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) volume volume :=
    (LinearIsometryEquiv.neg ℝ).measurePreserving
  have hu_neg_ae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ u' (-x)) =ᵐ[volume]
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ steinWeissShiftedBubble (-x)) :=
    hneg_mp.quasiMeasurePreserving.ae_eq_comp hu_ae
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      steinWeissShiftedBubble (-x) = steinWeissShiftedBubble x := by
    filter_upwards [hu_ae, hu_neg_ae] with x hx hnx
    rw [← hnx, ← hx]
    exact hu_rad (-x) x (norm_neg x)
  have hnull : volume {x : EuclideanSpace ℝ (Fin 2) |
      steinWeissShiftedBubble (-x) ≠ steinWeissShiftedBubble x} = 0 :=
    ae_iff.mp hae
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball steinWeissShiftedCenter (1 / 4 : ℝ)
  have hB_pos : 0 < volume B :=
    Metric.measure_ball_pos volume steinWeissShiftedCenter (by norm_num)
  have hex : ∃ x ∈ B, steinWeissShiftedBubble (-x) = steinWeissShiftedBubble x := by
    by_contra hno
    push Not at hno
    have hsub : B ⊆ {x : EuclideanSpace ℝ (Fin 2) |
        steinWeissShiftedBubble (-x) ≠ steinWeissShiftedBubble x} :=
      fun x hx ↦ hno x hx
    exact hB_pos.ne' (measure_mono_null hsub hnull)
  rcases hex with ⟨x, hxB, hxeq⟩
  have hx_lt : ‖x - steinWeissShiftedCenter‖ < 1 / 4 := by
    simpa only [B, Metric.mem_ball, dist_eq_norm] using hxB
  have hsum : (-x - steinWeissShiftedCenter) + (x - steinWeissShiftedCenter) =
      (-2 : ℝ) • steinWeissShiftedCenter := by
    rw [neg_smul, two_smul]
    abel
  have h2_le : 2 ≤ ‖-x - steinWeissShiftedCenter‖ + ‖x - steinWeissShiftedCenter‖ := by
    calc
      2 = ‖(-2 : ℝ) • steinWeissShiftedCenter‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_steinWeissShiftedCenter]
        norm_num
      _ = ‖(-x - steinWeissShiftedCenter) + (x - steinWeissShiftedCenter)‖ := by rw [hsum]
      _ ≤ ‖-x - steinWeissShiftedCenter‖ + ‖x - steinWeissShiftedCenter‖ := norm_add_le _ _
  have hneg_gt : ‖x - steinWeissShiftedCenter‖ < ‖-x - steinWeissShiftedCenter‖ := by
    linarith
  have hsq_lt : ‖x - steinWeissShiftedCenter‖ ^ 2 < ‖-x - steinWeissShiftedCenter‖ ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (x - steinWeissShiftedCenter)]) hneg_gt
  have hlt : steinWeissShiftedBubble x < steinWeissShiftedBubble (-x) := by
    rw [steinWeissShiftedBubble_def, steinWeissShiftedBubble_def]
    have hc : 0 < (Real.pi / 2) ^ ((1 : ℝ) / 4) := shiftedConst_pos
    exact mul_lt_mul_of_pos_left (by linarith) hc
  exact hlt.ne' hxeq

/-- No function equal almost everywhere to `steinWeissShiftedBubble` satisfies
`Function.IsRadial`. -/
theorem steinWeissShiftedBubble_not_ae_isRadial :
    ¬ ∃ u' : EuclideanSpace ℝ (Fin 2) → ℝ,
      u' =ᵐ[volume] steinWeissShiftedBubble ∧ Function.IsRadial u' := by
  rintro ⟨u', hu_ae, hu_rad⟩
  rw [Function.isRadial_def] at hu_rad
  exact steinWeissShiftedBubble_not_ae_radialSymm ⟨u', hu_ae, fun _ _ hxy ↦ hu_rad hxy⟩

/-- No function equal almost everywhere to `steinWeissShiftedBubble` is radially increasing about
the origin. -/
theorem steinWeissShiftedBubble_not_ae_radialMono :
    ¬ ∃ u' : EuclideanSpace ℝ (Fin 2) → ℝ,
      u' =ᵐ[volume] steinWeissShiftedBubble ∧
        ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ ‖y‖ → u' x ≤ u' y := by
  rintro ⟨u', hu_ae, hu_mono⟩
  exact steinWeissShiftedBubble_not_ae_radialSymm
    ⟨u', hu_ae, fun x y hxy ↦ le_antisymm (hu_mono x y hxy.le) (hu_mono y x hxy.ge)⟩

/-- Counterexample package for the boundary case $\alpha = \beta = 0$: `steinWeissShiftedBubble`
satisfies all parameter inequalities and solves the reversed Stein–Weiss system both pointwise
and almost everywhere, yet violates origin-centered radial symmetry and monotonicity even up to
Lebesgue null sets. -/
theorem steinWeissShiftedBubble_counterexample :
    (1 ≤ (2 : ℕ) ∧ (0 : ℝ) < 2 ∧ 1 < min (3 : ℝ) 3 ∧
      (0 ≤ (0 : ℝ) ∧ (0 : ℝ) < (2 : ℝ) / (3 - 1)) ∧
      (0 ≤ (0 : ℝ) ∧ (0 : ℝ) < (2 : ℝ) / (3 - 1)) ∧
      1 / ((3 : ℝ) - 1) + 1 / ((3 : ℝ) - 1) ≤ (0 + 0 + (2 : ℝ)) / 2) ∧
      IsPositiveSteinWeissSolution 0 0 3 3 2
        steinWeissShiftedBubble steinWeissShiftedBubble ∧
      IsAEPositiveSteinWeissSolution 0 0 3 3 2
        steinWeissShiftedBubble steinWeissShiftedBubble ∧
      (‖-steinWeissShiftedCenter‖ = ‖steinWeissShiftedCenter‖ ∧
        steinWeissShiftedBubble (-steinWeissShiftedCenter) ≠
          steinWeissShiftedBubble steinWeissShiftedCenter) ∧
      (‖(0 : EuclideanSpace ℝ (Fin 2))‖ < ‖steinWeissShiftedCenter‖ ∧
        steinWeissShiftedBubble steinWeissShiftedCenter < steinWeissShiftedBubble 0) ∧
      (¬ ∃ u' : EuclideanSpace ℝ (Fin 2) → ℝ,
        u' =ᵐ[volume] steinWeissShiftedBubble ∧
          ∀ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ = ‖y‖ → u' x = u' y) :=
  ⟨⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, by norm_num⟩,
    isPositiveSteinWeissSolution_steinWeissShiftedBubble,
    isAEPositiveSteinWeissSolution_steinWeissShiftedBubble,
    steinWeissShiftedBubble_not_radialSymm,
    steinWeissShiftedBubble_not_radialMono,
    steinWeissShiftedBubble_not_ae_radialSymm⟩

end ShiftedBubble

end Papers.arxiv_2607_05922
