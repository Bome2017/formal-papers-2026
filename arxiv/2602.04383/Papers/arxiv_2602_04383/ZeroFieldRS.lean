module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Christophe Mourrat and Adrien Schertzer, "On the local nature of the de Almeida-Thouless
line for mixed p-spin glasses", arXiv:2602.04383 (v1), https://arxiv.org/abs/2602.04383.
Original paper copyright (c) 2026 Jean-Christophe Mourrat and Adrien Schertzer, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_04383.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Zero-Field AT Instability of Nonzero Fixed Points (`arXiv:2602.04383v1`)

Formalizes the zero-field de Almeida–Thouless instability of nonzero fixed points
(Section 2, Step 2; Auffinger–Chen zero-field support property) from Jean-Christophe Mourrat and
Adrien Schertzer, *"On the local nature of the de Almeida-Thouless line for mixed $p$-spin
glasses"* (`arXiv:2602.04383v1`):

1. **Zero-field AT instability (`one_lt_atCoeff_of_mem_atFixedPoints_zero_pos`)**:
   if $\xi_0(1) > 0$, $\beta \ne 0$, and $q \in Q^*(\beta, 0)$ satisfies $q > 0$, then
   $\alpha(q, \beta, 0) > 1$.
2. **RS support exclusion (`parisiDirac_eq_zero_of_atFixedPoints_of_atCoeff_le_one`)**:
   if $\xi_0(1) > 0$, $\beta \ne 0$, $q \in Q^*(\beta, 0)$, and $\alpha(q, \beta, 0) \le 1$, then
   $q = 0$.
-/

public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section HyperbolicHelpers

private lemma continuous_real_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  have h1 : Real.tanh x ^ 2 ≤ 1 := (tanh_sq_lt_one x).le
  nlinarith [abs_nonneg (Real.tanh x), sq_abs (Real.tanh x)]

private lemma sechSq_pos (x : ℝ) : 0 < (Real.cosh x)⁻¹ ^ 2 :=
  sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos x))

private lemma sechSq_le_one (x : ℝ) : (Real.cosh x)⁻¹ ^ 2 ≤ 1 :=
  pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos x).le) (inv_le_one_of_one_le₀ (Real.one_le_cosh x))

private lemma abs_sechSq_le_one (x : ℝ) : |(Real.cosh x)⁻¹ ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sechSq_pos x).le]
  exact sechSq_le_one x

private lemma continuous_sechSq_affine (a b : ℝ) :
    Continuous (fun z : ℝ ↦ (Real.cosh (a + b * z))⁻¹ ^ 2) :=
  ((Real.continuous_cosh.comp (continuous_const.add (continuous_const.mul continuous_id))).inv₀
    fun _ ↦ (Real.cosh_pos _).ne').pow 2

private lemma continuous_sechSq_deriv_affine (a b : ℝ) :
    Continuous (fun z : ℝ ↦ -2 * Real.tanh (a + b * z) * (Real.cosh (a + b * z))⁻¹ ^ 2) :=
  (continuous_const.mul (continuous_real_tanh.comp
    (continuous_const.add (continuous_const.mul continuous_id)))).mul
    (continuous_sechSq_affine a b)

private lemma hasDerivAt_tanh_sechSq (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  have h := Real.cosh_sq_sub_sinh_sq x
  rw [inv_pow]
  field_simp [(Real.cosh_pos x).ne']
  linarith

private lemma hasDerivAt_sechSq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 2)
      (-2 * Real.tanh x * (Real.cosh x)⁻¹ ^ 2) x := by
  have hinv : HasDerivAt (fun y : ℝ ↦ (Real.cosh y)⁻¹) (-Real.sinh x / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
  convert hinv.pow 2 using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

private lemma abs_sechSq_deriv_le_two (x : ℝ) :
    |-2 * Real.tanh x * (Real.cosh x)⁻¹ ^ 2| ≤ 2 := by
  have h1 : |-2 * Real.tanh x * (Real.cosh x)⁻¹ ^ 2| =
      2 * |Real.tanh x| * ((Real.cosh x)⁻¹ ^ 2) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg (sechSq_pos x).le]
  rw [h1]
  nlinarith [abs_tanh_le_one x, sechSq_le_one x, abs_nonneg (Real.tanh x)]

private lemma contDiff_sechSq : ContDiff ℝ 1 (fun x : ℝ ↦ (Real.cosh x)⁻¹ ^ 2) :=
  (Real.contDiff_cosh.inv fun x ↦ (Real.cosh_pos x).ne').pow 2

private lemma sq_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  nlinarith [sq_abs x, abs_nonneg x]

private lemma hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt ((2 * Real.sqrt x)⁻¹) x := by
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ ((1 : ℝ) / 2))
      (1 * ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2 - 1)) x :=
    HasDerivAt.rpow_const (hasDerivAt_id x) (Or.inl hx.ne')
  have hpow : x ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hx.le,
      Real.sqrt_eq_rpow]
  rw [hpow] at hrpow
  rw [show Real.sqrt = fun r : ℝ ↦ r ^ ((1 : ℝ) / 2) from funext Real.sqrt_eq_rpow]
  exact hrpow.congr_deriv (by rw [Real.sqrt_eq_rpow]; ring)

private lemma hasDerivAt_sqrt_sub {vq v : ℝ} (hvq : v < vq) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (vq - u)) (-(2 * Real.sqrt (vq - v))⁻¹) v := by
  have hsub : HasDerivAt (fun u : ℝ ↦ vq - u) (-1) v := by
    simpa using (hasDerivAt_const v vq).fun_sub (hasDerivAt_id v)
  exact ((hasDerivAt_sqrt_pos (sub_pos.mpr hvq)).comp v hsub).congr_deriv (by ring)

end HyperbolicHelpers

section ZeroFieldInterpolation

private noncomputable def zeroFieldG (vq v x : ℝ) : ℝ :=
  ∫ z₂, Real.tanh (x + Real.sqrt (vq - v) * z₂) ∂gaussianReal 0 1

private noncomputable def zeroFieldG₁ (vq v x : ℝ) : ℝ :=
  ∫ z₂, (Real.cosh (x + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2 ∂gaussianReal 0 1

private noncomputable def zeroFieldG₂ (vq v x : ℝ) : ℝ :=
  ∫ z₂, -2 * Real.tanh (x + Real.sqrt (vq - v) * z₂) *
    (Real.cosh (x + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2 ∂gaussianReal 0 1

private noncomputable def zeroFieldPsi (vq v : ℝ) : ℝ :=
  ∫ z₁, (zeroFieldG vq v (Real.sqrt v * z₁)) ^ 2 ∂gaussianReal 0 1

private lemma abs_zeroFieldG_le_one (vq v x : ℝ) : |zeroFieldG vq v x| ≤ 1 := by
  have hint : Integrable (fun z₂ : ℝ ↦ Real.tanh (x + Real.sqrt (vq - v) * z₂))
      (gaussianReal 0 1) :=
    Integrable.of_bound
      ((continuous_real_tanh.comp
        (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
      1 (Eventually.of_forall fun z₂ ↦ by rw [Real.norm_eq_abs]; exact abs_tanh_le_one _)
  calc |zeroFieldG vq v x|
    _ ≤ ∫ z₂, |Real.tanh (x + Real.sqrt (vq - v) * z₂)| ∂gaussianReal 0 1 :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
      integral_mono hint.abs (integrable_const 1) fun z₂ ↦ abs_tanh_le_one _
    _ = 1 := by simp

private lemma zeroFieldG₁_nonneg (vq v x : ℝ) : 0 ≤ zeroFieldG₁ vq v x :=
  integral_nonneg fun _ ↦ (sechSq_pos _).le

private lemma zeroFieldG₁_le_one (vq v x : ℝ) : zeroFieldG₁ vq v x ≤ 1 := by
  have hint : Integrable (fun z₂ : ℝ ↦ (Real.cosh (x + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2)
      (gaussianReal 0 1) :=
    Integrable.of_bound (continuous_sechSq_affine x (Real.sqrt (vq - v))).aestronglyMeasurable 1
      (Eventually.of_forall fun z₂ ↦ by rw [Real.norm_eq_abs]; exact abs_sechSq_le_one _)
  calc zeroFieldG₁ vq v x
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
      integral_mono hint (integrable_const 1) fun z₂ ↦ sechSq_le_one _
    _ = 1 := by simp

private lemma abs_zeroFieldG₁_le_one (vq v x : ℝ) : |zeroFieldG₁ vq v x| ≤ 1 := by
  rw [abs_of_nonneg (zeroFieldG₁_nonneg vq v x)]
  exact zeroFieldG₁_le_one vq v x

private lemma abs_zeroFieldG₂_le_two (vq v x : ℝ) : |zeroFieldG₂ vq v x| ≤ 2 := by
  have hint : Integrable (fun z₂ : ℝ ↦ -2 * Real.tanh (x + Real.sqrt (vq - v) * z₂) *
      (Real.cosh (x + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound
      (continuous_sechSq_deriv_affine x (Real.sqrt (vq - v))).aestronglyMeasurable 2
      (Eventually.of_forall fun z₂ ↦ by rw [Real.norm_eq_abs]; exact abs_sechSq_deriv_le_two _)
  calc |zeroFieldG₂ vq v x|
    _ ≤ ∫ z₂, |-2 * Real.tanh (x + Real.sqrt (vq - v) * z₂) *
        (Real.cosh (x + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2| ∂gaussianReal 0 1 :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ, (2 : ℝ) ∂gaussianReal 0 1 :=
      integral_mono hint.abs (integrable_const 2) fun z₂ ↦ abs_sechSq_deriv_le_two _
    _ = 2 := by simp

private lemma hasDerivAt_zeroFieldG (vq v x : ℝ) :
    HasDerivAt (zeroFieldG vq v) (zeroFieldG₁ vq v x) x := by
  have hmeas : ∀ y : ℝ, AEStronglyMeasurable
      (fun z₂ : ℝ ↦ Real.tanh (y + Real.sqrt (vq - v) * z₂)) (gaussianReal 0 1) := fun y ↦
    (continuous_real_tanh.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hint : Integrable (fun z₂ : ℝ ↦ Real.tanh (x + Real.sqrt (vq - v) * z₂))
      (gaussianReal 0 1) :=
    Integrable.of_bound (hmeas x) 1 (Eventually.of_forall fun z₂ ↦ by
      rw [Real.norm_eq_abs]; exact abs_tanh_le_one _)
  let F' : ℝ → ℝ → ℝ := fun y z₂ ↦ (Real.cosh (y + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2
  have hpt : ∀ z₂ y : ℝ, y ∈ (Set.univ : Set ℝ) →
      HasDerivAt (fun u ↦ Real.tanh (u + Real.sqrt (vq - v) * z₂)) (F' y z₂) y := fun z₂ y _ ↦ by
    have h1 := (hasDerivAt_tanh_sechSq (y + Real.sqrt (vq - v) * z₂)).comp y
      ((hasDerivAt_id y).add_const (Real.sqrt (vq - v) * z₂))
    exact h1.congr_deriv (mul_one _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y z₂ ↦ Real.tanh (y + Real.sqrt (vq - v) * z₂)) (F' := F')
    Filter.univ_mem (Eventually.of_forall hmeas) hint
    (continuous_sechSq_affine x (Real.sqrt (vq - v))).aestronglyMeasurable
    (Eventually.of_forall fun z₂ y _ ↦ by rw [Real.norm_eq_abs]; exact abs_sechSq_le_one _)
    (integrable_const 1) (Eventually.of_forall hpt)).2

private lemma hasDerivAt_zeroFieldG₁ (vq v x : ℝ) :
    HasDerivAt (zeroFieldG₁ vq v) (zeroFieldG₂ vq v x) x := by
  have hmeas : ∀ y : ℝ, AEStronglyMeasurable
      (fun z₂ : ℝ ↦ (Real.cosh (y + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2) (gaussianReal 0 1) :=
    fun y ↦ (continuous_sechSq_affine y (Real.sqrt (vq - v))).aestronglyMeasurable
  have hint : Integrable (fun z₂ : ℝ ↦ (Real.cosh (x + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2)
      (gaussianReal 0 1) :=
    Integrable.of_bound (hmeas x) 1 (Eventually.of_forall fun z₂ ↦ by
      rw [Real.norm_eq_abs]; exact abs_sechSq_le_one _)
  let F' : ℝ → ℝ → ℝ := fun y z₂ ↦
    -2 * Real.tanh (y + Real.sqrt (vq - v) * z₂) *
      (Real.cosh (y + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2
  have hpt : ∀ z₂ y : ℝ, y ∈ (Set.univ : Set ℝ) →
      HasDerivAt (fun u ↦ (Real.cosh (u + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2) (F' y z₂) y :=
    fun z₂ y _ ↦ by
      have h1 := (hasDerivAt_sechSq (y + Real.sqrt (vq - v) * z₂)).comp y
        ((hasDerivAt_id y).add_const (Real.sqrt (vq - v) * z₂))
      exact h1.congr_deriv (mul_one _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y z₂ ↦ (Real.cosh (y + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2) (F' := F')
    Filter.univ_mem (Eventually.of_forall hmeas) hint
    (continuous_sechSq_deriv_affine x (Real.sqrt (vq - v))).aestronglyMeasurable
    (Eventually.of_forall fun z₂ y _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_sechSq_deriv_le_two _)
    (integrable_const 2) (Eventually.of_forall hpt)).2

private lemma continuous_zeroFieldG₂ (vq v : ℝ) : Continuous (zeroFieldG₂ vq v) := by
  refine continuous_of_dominated
    (F := fun x z₂ ↦ -2 * Real.tanh (x + Real.sqrt (vq - v) * z₂) *
      (Real.cosh (x + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2)
    (bound := fun _ ↦ (2 : ℝ))
    (fun x ↦ (continuous_sechSq_deriv_affine x (Real.sqrt (vq - v))).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun z₂ ↦ by
      rw [Real.norm_eq_abs]; exact abs_sechSq_deriv_le_two _)
    (integrable_const 2)
    (Eventually.of_forall fun z₂ ↦ ?_)
  exact (continuous_const.mul (continuous_real_tanh.comp
    (continuous_id.add continuous_const))).mul
    (((Real.continuous_cosh.comp (continuous_id.add continuous_const)).inv₀
      fun _ ↦ (Real.cosh_pos _).ne').pow 2)

private lemma contDiff_zeroFieldG (vq v : ℝ) : ContDiff ℝ 1 (zeroFieldG vq v) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_zeroFieldG vq v x).differentiableAt, ?_⟩
  rw [show deriv (zeroFieldG vq v) = zeroFieldG₁ vq v from
    funext fun x ↦ (hasDerivAt_zeroFieldG vq v x).deriv]
  exact continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_zeroFieldG₁ vq v x).continuousAt

private lemma contDiff_zeroFieldG₁ (vq v : ℝ) : ContDiff ℝ 1 (zeroFieldG₁ vq v) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_zeroFieldG₁ vq v x).differentiableAt, ?_⟩
  rw [show deriv (zeroFieldG₁ vq v) = zeroFieldG₂ vq v from
    funext fun x ↦ (hasDerivAt_zeroFieldG₁ vq v x).deriv]
  exact continuous_zeroFieldG₂ vq v

private lemma continuous_zeroFieldPsi (vq : ℝ) : Continuous (zeroFieldPsi vq) := by
  have hGcont : ∀ z₁ : ℝ, Continuous fun v : ℝ ↦ zeroFieldG vq v (Real.sqrt v * z₁) := fun z₁ ↦ by
    refine continuous_of_dominated
      (F := fun v z₂ ↦ Real.tanh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))
      (bound := fun _ ↦ (1 : ℝ))
      (fun v ↦ (continuous_real_tanh.comp
        (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (fun v ↦ Eventually.of_forall fun z₂ ↦ by rw [Real.norm_eq_abs]; exact abs_tanh_le_one _)
      (integrable_const 1)
      (Eventually.of_forall fun z₂ ↦ ?_)
    exact continuous_real_tanh.comp
      ((continuous_id.sqrt.mul continuous_const).add
        ((continuous_const.sub continuous_id).sqrt.mul continuous_const))
  refine continuous_of_dominated
    (F := fun v z₁ ↦ (zeroFieldG vq v (Real.sqrt v * z₁)) ^ 2)
    (bound := fun _ ↦ (1 : ℝ))
    (fun v ↦ (((contDiff_zeroFieldG vq v).continuous.comp
      (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable)
    (fun v ↦ Eventually.of_forall fun z₁ ↦ ?_)
    (integrable_const 1)
    (Eventually.of_forall fun z₁ ↦ (hGcont z₁).pow 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_one_of_abs_le_one (abs_zeroFieldG_le_one _ _ _)

private lemma zeroFieldPsi_zero (vq : ℝ) : zeroFieldPsi vq 0 = 0 := by
  have hg0 : zeroFieldG vq 0 0 = 0 := by
    have hsym : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hcont : Continuous fun z₂ : ℝ ↦ Real.tanh (0 + Real.sqrt (vq - 0) * z₂) :=
      continuous_real_tanh.comp (continuous_const.add (continuous_const.mul continuous_id))
    have heq : zeroFieldG vq 0 0 = -zeroFieldG vq 0 0 := by
      calc zeroFieldG vq 0 0
        _ = ∫ z₂, Real.tanh (0 + Real.sqrt (vq - 0) * z₂)
              ∂((gaussianReal 0 1).map fun z : ℝ ↦ -z) := by rw [zeroFieldG, hsym]
        _ = ∫ z₂, Real.tanh (0 + Real.sqrt (vq - 0) * (-z₂)) ∂gaussianReal 0 1 := by
          rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
        _ = ∫ z₂, -Real.tanh (0 + Real.sqrt (vq - 0) * z₂) ∂gaussianReal 0 1 := by
          congr 1; ext z₂; rw [← Real.tanh_neg]; congr 1; ring
        _ = -zeroFieldG vq 0 0 := by rw [integral_neg, zeroFieldG]
    linarith
  simp [zeroFieldPsi, Real.sqrt_zero, zero_mul, hg0]

private lemma zeroFieldPsi_self {c : ℕ → ℝ} {β q : ℝ} (hq_fp : q ∈ atFixedPoints c β 0) :
    zeroFieldPsi (xiDeriv c β q) (xiDeriv c β q) = q := by
  have hg : ∀ x : ℝ, zeroFieldG (xiDeriv c β q) (xiDeriv c β q) x = Real.tanh x := fun x ↦ by
    simp [zeroFieldG, sub_self, Real.sqrt_zero]
  simp_rw [zeroFieldPsi, hg]
  simpa using hq_fp.2

private lemma hasDerivAt_zeroFieldG_comp_sqrt {vq v : ℝ} (hv : 0 < v) (hvq : v < vq) (z₁ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ zeroFieldG vq u (Real.sqrt u * z₁))
      ((2 * Real.sqrt v)⁻¹ * z₁ * zeroFieldG₁ vq v (Real.sqrt v * z₁) -
        (1 / 2) * zeroFieldG₂ vq v (Real.sqrt v * z₁)) v := by
  let δ : ℝ := min v (vq - v) / 2
  have hδ : 0 < δ := half_pos (lt_min hv (sub_pos.mpr hvq))
  let c₁ : ℝ := (2 * Real.sqrt (v / 2))⁻¹
  let c₂ : ℝ := (2 * Real.sqrt ((vq - v) / 2))⁻¹
  have hball : ∀ u ∈ Metric.ball v δ, 0 < u ∧ u < vq ∧ v / 2 < u ∧ (vq - v) / 2 < vq - u := by
    intro u hu
    have hdist : |u - v| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have h1 : δ ≤ v / 2 := by dsimp [δ]; linarith [min_le_left v (vq - v)]
    have h2 : δ ≤ (vq - v) / 2 := by dsimp [δ]; linarith [min_le_right v (vq - v)]
    exact ⟨by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2],
      by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2]⟩
  have hFmeas : ∀ u : ℝ, AEStronglyMeasurable
      (fun z₂ : ℝ ↦ Real.tanh (Real.sqrt u * z₁ + Real.sqrt (vq - u) * z₂))
      (gaussianReal 0 1) := fun u ↦
    (continuous_real_tanh.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hFint : Integrable
      (fun z₂ : ℝ ↦ Real.tanh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))
      (gaussianReal 0 1) :=
    Integrable.of_bound (hFmeas v) 1 (Eventually.of_forall fun z₂ ↦ by
      rw [Real.norm_eq_abs]; exact abs_tanh_le_one _)
  let F' : ℝ → ℝ → ℝ := fun u z₂ ↦
    (Real.cosh (Real.sqrt u * z₁ + Real.sqrt (vq - u) * z₂))⁻¹ ^ 2 *
      ((2 * Real.sqrt u)⁻¹ * z₁ - (2 * Real.sqrt (vq - u))⁻¹ * z₂)
  have hF'meas : AEStronglyMeasurable (F' v) (gaussianReal 0 1) :=
    ((continuous_sechSq_affine (Real.sqrt v * z₁) (Real.sqrt (vq - v))).mul
      (continuous_const.sub (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hboundInt : Integrable (fun z₂ : ℝ ↦ c₁ * |z₁| + c₂ * |z₂|) (gaussianReal 0 1) :=
    (integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul c₂)
  have hderivInt : HasDerivAt
      (fun u : ℝ ↦ zeroFieldG vq u (Real.sqrt u * z₁))
      (∫ z₂, F' v z₂ ∂gaussianReal 0 1) v := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u z₂ ↦ Real.tanh (Real.sqrt u * z₁ + Real.sqrt (vq - u) * z₂))
      (F' := F') (Metric.ball_mem_nhds v hδ)
      (Eventually.of_forall hFmeas) hFint hF'meas
      (Eventually.of_forall fun z₂ u hu ↦ ?_) hboundInt
      (Eventually.of_forall fun z₂ u hu ↦ ?_)).2
    · obtain ⟨_, _, hu1, hu2⟩ := hball u hu
      have hc₁ : (2 * Real.sqrt u)⁻¹ ≤ c₁ := inv_anti₀
        (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos hv)))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu1.le) two_pos.le)
      have hc₂ : (2 * Real.sqrt (vq - u))⁻¹ ≤ c₂ := inv_anti₀
        (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos (sub_pos.mpr hvq))))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu2.le) two_pos.le)
      have hdiff : |(2 * Real.sqrt u)⁻¹ * z₁ - (2 * Real.sqrt (vq - u))⁻¹ * z₂| ≤
          c₁ * |z₁| + c₂ * |z₂| := by
        calc |(2 * Real.sqrt u)⁻¹ * z₁ - (2 * Real.sqrt (vq - u))⁻¹ * z₂|
          _ ≤ |(2 * Real.sqrt u)⁻¹ * z₁| + |(2 * Real.sqrt (vq - u))⁻¹ * z₂| := abs_sub _ _
          _ = (2 * Real.sqrt u)⁻¹ * |z₁| + (2 * Real.sqrt (vq - u))⁻¹ * |z₂| := by
            rw [abs_mul, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le (Real.sqrt_nonneg _))),
              abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le (Real.sqrt_nonneg _)))]
          _ ≤ c₁ * |z₁| + c₂ * |z₂| := by gcongr
      rw [Real.norm_eq_abs, abs_mul]
      calc |(Real.cosh (Real.sqrt u * z₁ + Real.sqrt (vq - u) * z₂))⁻¹ ^ 2| *
            |(2 * Real.sqrt u)⁻¹ * z₁ - (2 * Real.sqrt (vq - u))⁻¹ * z₂|
        _ ≤ 1 * (c₁ * |z₁| + c₂ * |z₂|) :=
          mul_le_mul (abs_sechSq_le_one _) hdiff (abs_nonneg _) zero_le_one
        _ = c₁ * |z₁| + c₂ * |z₂| := one_mul _
    · obtain ⟨huPos, huVq, _, _⟩ := hball u hu
      have harg : HasDerivAt (fun w : ℝ ↦ Real.sqrt w * z₁ + Real.sqrt (vq - w) * z₂)
          ((2 * Real.sqrt u)⁻¹ * z₁ - (2 * Real.sqrt (vq - u))⁻¹ * z₂) u :=
        (((hasDerivAt_sqrt_pos huPos).mul_const z₁).fun_add
          ((hasDerivAt_sqrt_sub huVq).mul_const z₂)).congr_deriv (by ring)
      exact (hasDerivAt_tanh_sechSq _).comp u harg
  have hsplit : F' v = fun z₂ : ℝ ↦
      ((2 * Real.sqrt v)⁻¹ * z₁) *
        ((Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2) -
      (2 * Real.sqrt (vq - v))⁻¹ *
        (z₂ * (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2) := by
    ext z₂; dsimp [F']; ring
  have hint1 : Integrable (fun z₂ : ℝ ↦ ((2 * Real.sqrt v)⁻¹ * z₁) *
      ((Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2)) (gaussianReal 0 1) := by
    refine Integrable.of_bound
      (continuous_const.mul (continuous_sechSq_affine _ _)).aestronglyMeasurable
      |(2 * Real.sqrt v)⁻¹ * z₁| (Eventually.of_forall fun z₂ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sechSq_le_one _)
  have hint2 : Integrable (fun z₂ : ℝ ↦ (2 * Real.sqrt (vq - v))⁻¹ *
      (z₂ * (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2))
      (gaussianReal 0 1) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
      (2 * Real.sqrt (vq - v))⁻¹).mono'
      (continuous_const.mul (continuous_id.mul (continuous_sechSq_affine _ _))).aestronglyMeasurable
      (Eventually.of_forall fun z₂ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le (Real.sqrt_nonneg _))), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (abs_sechSq_le_one _))
      (inv_nonneg.mpr (mul_nonneg two_pos.le (Real.sqrt_nonneg _)))
  have hibp := TauCeti.Probability.integral_mul_comp_affine_gaussianReal contDiff_sechSq
    abs_sechSq_le_one
    (fun y ↦ by rw [(hasDerivAt_sechSq y).deriv]; exact abs_sechSq_deriv_le_two y)
    (Real.sqrt v * z₁) (Real.sqrt (vq - v))
  have hder : (fun y : ℝ ↦ deriv (fun w : ℝ ↦ (Real.cosh w)⁻¹ ^ 2)
      (Real.sqrt v * z₁ + Real.sqrt (vq - v) * y)) = fun y : ℝ ↦
      -2 * Real.tanh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * y) *
        (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * y))⁻¹ ^ 2 := by
    ext y; exact (hasDerivAt_sechSq _).deriv
  rw [hder] at hibp
  refine hderivInt.congr_deriv ?_
  rw [hsplit, integral_sub hint1 hint2, integral_const_mul, integral_const_mul, hibp]
  have hsq : Real.sqrt (vq - v) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hvq)).ne'
  have hcoeff : (2 * Real.sqrt (vq - v))⁻¹ * Real.sqrt (vq - v) = 1 / 2 := by field_simp [hsq]
  rw [← mul_assoc, hcoeff]
  rfl

private lemma hasDerivAt_zeroFieldPsi {vq v : ℝ} (hv : 0 < v) (hvq : v < vq) :
    HasDerivAt (zeroFieldPsi vq)
      (∫ z₁, (zeroFieldG₁ vq v (Real.sqrt v * z₁)) ^ 2 ∂gaussianReal 0 1) v := by
  let δ : ℝ := min v (vq - v) / 2
  have hδ : 0 < δ := half_pos (lt_min hv (sub_pos.mpr hvq))
  let c₁ : ℝ := (2 * Real.sqrt (v / 2))⁻¹
  have hball : ∀ u ∈ Metric.ball v δ, 0 < u ∧ u < vq ∧ v / 2 < u := by
    intro u hu
    have hdist : |u - v| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have h1 : δ ≤ v / 2 := by dsimp [δ]; linarith [min_le_left v (vq - v)]
    have h2 : δ ≤ (vq - v) / 2 := by dsimp [δ]; linarith [min_le_right v (vq - v)]
    exact ⟨by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2],
      by linarith [(abs_lt.mp hdist).1]⟩
  have hFmeas : ∀ u : ℝ, AEStronglyMeasurable
      (fun z₁ : ℝ ↦ (zeroFieldG vq u (Real.sqrt u * z₁)) ^ 2) (gaussianReal 0 1) := fun u ↦
    (((contDiff_zeroFieldG vq u).continuous.comp
      (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable
  have hFint : Integrable (fun z₁ : ℝ ↦ (zeroFieldG vq v (Real.sqrt v * z₁)) ^ 2)
      (gaussianReal 0 1) :=
    Integrable.of_bound (hFmeas v) 1 (Eventually.of_forall fun z₁ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_one_of_abs_le_one (abs_zeroFieldG_le_one _ _ _))
  let F' : ℝ → ℝ → ℝ := fun u z₁ ↦
    2 * zeroFieldG vq u (Real.sqrt u * z₁) *
      ((2 * Real.sqrt u)⁻¹ * z₁ * zeroFieldG₁ vq u (Real.sqrt u * z₁) -
        (1 / 2) * zeroFieldG₂ vq u (Real.sqrt u * z₁))
  have hF'meas : AEStronglyMeasurable (F' v) (gaussianReal 0 1) := by
    have hcont : Continuous (F' v) := by
      dsimp [F']
      exact (continuous_const.mul ((contDiff_zeroFieldG vq v).continuous.comp
        (continuous_const.mul continuous_id))).mul
        (((continuous_const.mul continuous_id).mul ((contDiff_zeroFieldG₁ vq v).continuous.comp
          (continuous_const.mul continuous_id))).sub
          (continuous_const.mul ((continuous_zeroFieldG₂ vq v).comp
            (continuous_const.mul continuous_id))))
    exact hcont.aestronglyMeasurable
  have hboundInt : Integrable (fun z₁ : ℝ ↦ 2 * (c₁ * |z₁| + 1)) (gaussianReal 0 1) :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul c₁ |>.add
      (integrable_const 1)).const_mul 2
  have hderivInt : HasDerivAt (zeroFieldPsi vq) (∫ z₁, F' v z₁ ∂gaussianReal 0 1) v := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u z₁ ↦ (zeroFieldG vq u (Real.sqrt u * z₁)) ^ 2)
      (F' := F') (Metric.ball_mem_nhds v hδ)
      (Eventually.of_forall hFmeas) hFint hF'meas
      (Eventually.of_forall fun z₁ u hu ↦ ?_) hboundInt
      (Eventually.of_forall fun z₁ u hu ↦ ?_)).2
    · obtain ⟨_, _, hu1⟩ := hball u hu
      have hc₁ : (2 * Real.sqrt u)⁻¹ ≤ c₁ := inv_anti₀
        (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos hv)))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu1.le) two_pos.le)
      have hinner : |(2 * Real.sqrt u)⁻¹ * z₁ * zeroFieldG₁ vq u (Real.sqrt u * z₁) -
          (1 / 2) * zeroFieldG₂ vq u (Real.sqrt u * z₁)| ≤ c₁ * |z₁| + 1 := by
        calc |(2 * Real.sqrt u)⁻¹ * z₁ * zeroFieldG₁ vq u (Real.sqrt u * z₁) -
              (1 / 2) * zeroFieldG₂ vq u (Real.sqrt u * z₁)|
          _ ≤ |(2 * Real.sqrt u)⁻¹ * z₁ * zeroFieldG₁ vq u (Real.sqrt u * z₁)| +
              |(1 / 2) * zeroFieldG₂ vq u (Real.sqrt u * z₁)| := abs_sub _ _
          _ = (2 * Real.sqrt u)⁻¹ * |z₁| * |zeroFieldG₁ vq u (Real.sqrt u * z₁)| +
              (1 / 2) * |zeroFieldG₂ vq u (Real.sqrt u * z₁)| := by
            rw [abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le (Real.sqrt_nonneg _))),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          _ ≤ c₁ * |z₁| * 1 + (1 / 2) * 2 := by
            gcongr; exacts [abs_zeroFieldG₁_le_one _ _ _, abs_zeroFieldG₂_le_two _ _ _]
          _ = c₁ * |z₁| + 1 := by ring
      rw [Real.norm_eq_abs]; dsimp [F']; rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have h2 := mul_le_mul (abs_zeroFieldG_le_one vq u (Real.sqrt u * z₁)) hinner
        (abs_nonneg _) zero_le_one
      linarith
    · obtain ⟨huPos, huVq, _⟩ := hball u hu
      exact (hasDerivAt_zeroFieldG_comp_sqrt huPos huVq z₁).pow 2 |>.congr_deriv (by
        dsimp [F']; ring)
  have hsplit : F' v = fun z₁ : ℝ ↦
      (Real.sqrt v)⁻¹ * (z₁ * (zeroFieldG vq v (Real.sqrt v * z₁) *
        zeroFieldG₁ vq v (Real.sqrt v * z₁))) -
      zeroFieldG vq v (Real.sqrt v * z₁) * zeroFieldG₂ vq v (Real.sqrt v * z₁) := by
    ext z₁; dsimp [F']; ring
  let prodG : ℝ → ℝ := fun x ↦ zeroFieldG vq v x * zeroFieldG₁ vq v x
  have hprodCD : ContDiff ℝ 1 prodG := (contDiff_zeroFieldG vq v).mul (contDiff_zeroFieldG₁ vq v)
  have hprodDeriv : ∀ x : ℝ,
      HasDerivAt prodG ((zeroFieldG₁ vq v x) ^ 2 + zeroFieldG vq v x * zeroFieldG₂ vq v x) x :=
    fun x ↦ ((hasDerivAt_zeroFieldG vq v x).mul (hasDerivAt_zeroFieldG₁ vq v x)).congr_deriv
      (by ring)
  have hprodBound : ∀ x : ℝ, |prodG x| ≤ 1 := fun x ↦ by
    dsimp [prodG]; rw [abs_mul]
    calc |zeroFieldG vq v x| * |zeroFieldG₁ vq v x| ≤ 1 * 1 :=
          mul_le_mul (abs_zeroFieldG_le_one _ _ _) (abs_zeroFieldG₁_le_one _ _ _)
            (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hprodDerivBound : ∀ x : ℝ, |deriv prodG x| ≤ 3 := fun x ↦ by
    rw [(hprodDeriv x).deriv]
    have hsq : |zeroFieldG₁ vq v x ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_one_of_abs_le_one (abs_zeroFieldG₁_le_one _ _ _)
    have hmul : |zeroFieldG vq v x * zeroFieldG₂ vq v x| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_zeroFieldG_le_one _ _ _) (abs_zeroFieldG₂_le_two _ _ _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
    calc |zeroFieldG₁ vq v x ^ 2 + zeroFieldG vq v x * zeroFieldG₂ vq v x|
      _ ≤ |zeroFieldG₁ vq v x ^ 2| + |zeroFieldG vq v x * zeroFieldG₂ vq v x| := abs_add_le _ _
      _ ≤ 1 + 2 := add_le_add hsq hmul
      _ = 3 := by norm_num
  have hibp := TauCeti.Probability.integral_mul_comp_affine_gaussianReal hprodCD hprodBound
    hprodDerivBound 0 (Real.sqrt v)
  simp only [zero_add] at hibp
  have hintA : Integrable (fun z₁ : ℝ ↦
      (Real.sqrt v)⁻¹ * (z₁ * prodG (Real.sqrt v * z₁))) (gaussianReal 0 1) := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
      (Real.sqrt v)⁻¹).mono'
      ((continuous_const.mul (continuous_id.mul (hprodCD.continuous.comp
        (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun z₁ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (hprodBound _))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hintB : Integrable (fun z₁ : ℝ ↦
      zeroFieldG vq v (Real.sqrt v * z₁) * zeroFieldG₂ vq v (Real.sqrt v * z₁))
      (gaussianReal 0 1) := by
    have hcont : Continuous fun z₁ : ℝ ↦
        zeroFieldG vq v (Real.sqrt v * z₁) * zeroFieldG₂ vq v (Real.sqrt v * z₁) :=
      ((contDiff_zeroFieldG vq v).continuous.comp (continuous_const.mul continuous_id)).mul
        ((continuous_zeroFieldG₂ vq v).comp (continuous_const.mul continuous_id))
    refine Integrable.of_bound hcont.aestronglyMeasurable 2 (Eventually.of_forall fun z₁ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_zeroFieldG_le_one _ _ _) (abs_zeroFieldG₂_le_two _ _ _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have hintG₁sq : Integrable (fun z₁ : ℝ ↦ (zeroFieldG₁ vq v (Real.sqrt v * z₁)) ^ 2)
      (gaussianReal 0 1) := by
    have hcont : Continuous fun z₁ : ℝ ↦ (zeroFieldG₁ vq v (Real.sqrt v * z₁)) ^ 2 :=
      ((contDiff_zeroFieldG₁ vq v).continuous.comp (continuous_const.mul continuous_id)).pow 2
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun z₁ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_one_of_abs_le_one (abs_zeroFieldG₁_le_one _ _ _)
  refine hderivInt.congr_deriv ?_
  rw [hsplit]
  change ∫ z₁, ((Real.sqrt v)⁻¹ * (z₁ * prodG (Real.sqrt v * z₁)) -
      zeroFieldG vq v (Real.sqrt v * z₁) * zeroFieldG₂ vq v (Real.sqrt v * z₁))
      ∂gaussianReal 0 1 = _
  rw [integral_sub hintA hintB, integral_const_mul, hibp]
  have hderProd : (fun z₁ : ℝ ↦ deriv prodG (Real.sqrt v * z₁)) = fun z₁ : ℝ ↦
      (zeroFieldG₁ vq v (Real.sqrt v * z₁)) ^ 2 +
        zeroFieldG vq v (Real.sqrt v * z₁) * zeroFieldG₂ vq v (Real.sqrt v * z₁) := by
    ext z₁; exact (hprodDeriv _).deriv
  rw [hderProd, integral_add hintG₁sq hintB]
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hv).ne', one_mul]
  ring

private lemma sq_integral_sechSq_lt_integral_sech4 {vq v : ℝ} (hvq : v < vq) (z₁ : ℝ) :
    (zeroFieldG₁ vq v (Real.sqrt v * z₁)) ^ 2 <
      ∫ z₂, (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4
        ∂gaussianReal 0 1 := by
  let φ : ℝ → ℝ := fun z₂ ↦ (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 2
  let m : ℝ := ∫ z₂, φ z₂ ∂gaussianReal 0 1
  have hm : zeroFieldG₁ vq v (Real.sqrt v * z₁) = m := rfl
  have hφCont : Continuous φ := continuous_sechSq_affine (Real.sqrt v * z₁) (Real.sqrt (vq - v))
  have hφSq : (fun z₂ : ℝ ↦ φ z₂ ^ 2) = fun z₂ : ℝ ↦
      (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4 := by
    ext z₂; dsimp [φ]; ring
  have hintφ : Integrable φ (gaussianReal 0 1) :=
    Integrable.of_bound hφCont.aestronglyMeasurable 1 (Eventually.of_forall fun z₂ ↦ by
      rw [Real.norm_eq_abs]; exact abs_sechSq_le_one _)
  have hintφSq : Integrable (fun z₂ ↦ φ z₂ ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound (hφCont.pow 2).aestronglyMeasurable 1 (Eventually.of_forall fun z₂ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_one_of_abs_le_one (abs_sechSq_le_one _))
  have hint12 : Integrable (fun z₂ ↦ φ z₂ ^ 2 - 2 * m * φ z₂) (gaussianReal 0 1) :=
    hintφSq.sub (hintφ.const_mul (2 * m))
  have hintVar : Integrable (fun z₂ ↦ (φ z₂ - m) ^ 2) (gaussianReal 0 1) :=
    (hint12.add (integrable_const (m ^ 2))).congr (Eventually.of_forall fun z₂ ↦ by
      dsimp only [Pi.add_apply]; ring)
  have hvarEq : ∫ z₂, (φ z₂ - m) ^ 2 ∂gaussianReal 0 1 =
      (∫ z₂, φ z₂ ^ 2 ∂gaussianReal 0 1) - m ^ 2 := by
    have heq : (fun z₂ : ℝ ↦ (φ z₂ - m) ^ 2) =
        fun z₂ : ℝ ↦ (φ z₂ ^ 2 - 2 * m * φ z₂) + m ^ 2 := by
      ext z₂; ring
    rw [heq, integral_add hint12 (integrable_const (m ^ 2)),
      integral_sub hintφSq (hintφ.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change _ - 2 * m * m + m ^ 2 = _
    ring
  have hsPos : 0 < Real.sqrt (vq - v) := Real.sqrt_pos.mpr (sub_pos.mpr hvq)
  let z₂₁ : ℝ := -(Real.sqrt v * z₁) / Real.sqrt (vq - v)
  let z₂₂ : ℝ := (1 - Real.sqrt v * z₁) / Real.sqrt (vq - v)
  have hφ1 : φ z₂₁ = 1 := by
    have harg : Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂₁ = 0 := by
      dsimp [z₂₁]; field_simp [hsPos.ne']; ring
    simp [φ, harg]
  have hφ2 : φ z₂₂ < 1 := by
    have harg : Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂₂ = 1 := by
      dsimp [z₂₂]; field_simp [hsPos.ne']; ring
    have hcosh1 : 1 < Real.cosh 1 := by
      rw [Real.cosh_eq]
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero]
      have hexpNeg1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
      linarith
    have hinv : (Real.cosh 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcosh1
    have hinv0 : 0 ≤ (Real.cosh 1)⁻¹ := inv_nonneg.mpr (Real.cosh_pos 1).le
    change (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂₂))⁻¹ ^ 2 < 1
    rw [harg]
    nlinarith
  have hexPos : ∃ z₀ : ℝ, 0 < (φ z₀ - m) ^ 2 := by
    by_cases hm1 : m = 1
    · exact ⟨z₂₂, sq_pos_of_ne_zero (sub_ne_zero.mpr (by linarith))⟩
    · exact ⟨z₂₁, sq_pos_of_ne_zero (sub_ne_zero.mpr (by rw [hφ1]; exact Ne.symm hm1))⟩
  obtain ⟨z₀, hz₀⟩ := hexPos
  have hopenPos : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hvarPos : 0 < ∫ z₂, (φ z₂ - m) ^ 2 ∂gaussianReal 0 1 := by
    refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hintVar).mpr ?_
    have hsupp : Function.support (fun z₂ : ℝ ↦ (φ z₂ - m) ^ 2) =
        {z₂ : ℝ | 0 < (φ z₂ - m) ^ 2} := by
      ext z₂
      simp only [Function.mem_support, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ lt_of_le_of_ne (sq_nonneg _) h.symm, fun h ↦ h.ne'⟩
    rw [hsupp]
    have hopen : IsOpen {z₂ : ℝ | 0 < (φ z₂ - m) ^ 2} :=
      isOpen_lt continuous_const ((hφCont.sub continuous_const).pow 2)
    exact hopen.measure_pos (gaussianReal 0 1) ⟨z₀, hz₀⟩
  rw [hvarEq, hφSq] at hvarPos
  rw [hm]
  linarith

private lemma integral_gaussianReal_add_sqrt_sech4 {vq v : ℝ} (hv : 0 ≤ v) (hvq : v < vq) :
    (∫ z₁, ∫ z₂, (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4
        ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
      ∫ z, (Real.cosh (Real.sqrt vq * z))⁻¹ ^ 4 ∂gaussianReal 0 1 := by
  let μ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let f : ℝ → ℝ := fun y ↦ (Real.cosh y)⁻¹ ^ 4
  have hfCont : Continuous f := by fun_prop (disch := intro y; exact (Real.cosh_pos y).ne')
  have hint₂ : Integrable (fun p : ℝ × ℝ ↦ f (p.1 * Real.sqrt v + p.2 * Real.sqrt (vq - v))) μ₂ :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sech4_le_one _)
  have hlaw : μ₂.map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v + p.2 * Real.sqrt (vq - v)) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt vq) := by
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    have hcf₁ : charFun (μ₂.map (fun p : ℝ × ℝ ↦
          p.1 * Real.sqrt v + p.2 * Real.sqrt (vq - v))) t =
        Complex.exp (-((vq : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      have hsplit : (fun p : ℝ × ℝ ↦ Complex.exp ((t : ℂ) *
            ((p.1 * Real.sqrt v + p.2 * Real.sqrt (vq - v) : ℝ) : ℂ) * Complex.I)) =
          fun p : ℝ × ℝ ↦
            Complex.exp (((t * Real.sqrt v : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I) *
              Complex.exp (((t * Real.sqrt (vq - v) : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
        ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsplit]
      have hprod := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun z₁ : ℝ ↦ Complex.exp (((t * Real.sqrt v : ℝ) : ℂ) * (z₁ : ℂ) * Complex.I))
        (fun z₂ : ℝ ↦ Complex.exp (((t * Real.sqrt (vq - v) : ℝ) : ℂ) * (z₂ : ℂ) * Complex.I))
      dsimp only [μ₂]
      rw [hprod, ← charFun_apply_real, ← charFun_apply_real,
        charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul, Complex.ofReal_mul]
      have hsq₁ : (Real.sqrt v : ℂ) ^ 2 = (v : ℂ) := by exact_mod_cast Real.sq_sqrt hv
      have hsq₂ : (Real.sqrt (vq - v) : ℂ) ^ 2 = ((vq - v : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hvq.le)
      calc -(((t : ℂ) * Real.sqrt v) ^ 2 / 2) + -(((t : ℂ) * Real.sqrt (vq - v)) ^ 2 / 2)
        _ = -(((t : ℂ) ^ 2 * ((Real.sqrt v : ℂ) ^ 2 + (Real.sqrt (vq - v) : ℂ) ^ 2)) / 2) := by
          ring
        _ = -((vq : ℂ) * (t : ℂ) ^ 2 / 2) := by rw [hsq₁, hsq₂]; push_cast; ring
    have hcf₂ : charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt vq)) t =
        Complex.exp (-((vq : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      have heq : (fun z : ℝ ↦ Complex.exp ((t : ℂ) * ((z * Real.sqrt vq : ℝ) : ℂ) * Complex.I)) =
          fun z : ℝ ↦ Complex.exp (((t * Real.sqrt vq : ℝ) : ℂ) * (z : ℂ) * Complex.I) := by
        ext z; congr 1; push_cast; ring
      rw [heq, ← charFun_apply_real, charFun_gaussianReal]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul, Complex.ofReal_mul]
      have hsq : (Real.sqrt vq : ℂ) ^ 2 = (vq : ℂ) := by
        exact_mod_cast Real.sq_sqrt (hv.trans hvq.le)
      calc -(((t : ℂ) * Real.sqrt vq) ^ 2 / 2)
        _ = -((Real.sqrt vq : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) := by ring
        _ = -((vq : ℂ) * (t : ℂ) ^ 2 / 2) := by rw [hsq]
    exact hcf₁.trans hcf₂.symm
  have heq₁ : (∫ z₁, ∫ z₂, (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4
        ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
      ∫ z₁, ∫ z₂, f (z₁ * Real.sqrt v + z₂ * Real.sqrt (vq - v))
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
    refine integral_congr_ae (Eventually.of_forall fun z₁ ↦ integral_congr_ae
      (Eventually.of_forall fun z₂ ↦ ?_))
    dsimp [f]; ring_nf
  have heq₂ : ∫ z, f (z * Real.sqrt vq) ∂gaussianReal 0 1 =
      ∫ z, (Real.cosh (Real.sqrt vq * z))⁻¹ ^ 4 ∂gaussianReal 0 1 :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp [f]; ring_nf)
  calc (∫ z₁, ∫ z₂, (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4
        ∂gaussianReal 0 1 ∂gaussianReal 0 1)
    _ = ∫ z₁, ∫ z₂, f (z₁ * Real.sqrt v + z₂ * Real.sqrt (vq - v))
          ∂gaussianReal 0 1 ∂gaussianReal 0 1 := heq₁
    _ = ∫ p : ℝ × ℝ, f (p.1 * Real.sqrt v + p.2 * Real.sqrt (vq - v)) ∂μ₂ :=
      (integral_prod _ hint₂).symm
    _ = ∫ y : ℝ, f y ∂(μ₂.map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v + p.2 * Real.sqrt (vq - v))) := by
      rw [integral_map (by fun_prop) hfCont.aestronglyMeasurable]
    _ = ∫ y : ℝ, f y ∂((gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt vq)) := by rw [hlaw]
    _ = ∫ z, f (z * Real.sqrt vq) ∂gaussianReal 0 1 := by
      rw [integral_map (by fun_prop) hfCont.aestronglyMeasurable]
    _ = ∫ z, (Real.cosh (Real.sqrt vq * z))⁻¹ ^ 4 ∂gaussianReal 0 1 := heq₂

private lemma integral_sq_zeroFieldG₁_lt {vq v : ℝ} (hv : 0 ≤ v) (hvq : v < vq) :
    (∫ z₁, (zeroFieldG₁ vq v (Real.sqrt v * z₁)) ^ 2 ∂gaussianReal 0 1) <
      ∫ z, (Real.cosh (Real.sqrt vq * z))⁻¹ ^ 4 ∂gaussianReal 0 1 := by
  let L : ℝ → ℝ := fun z₁ ↦ (zeroFieldG₁ vq v (Real.sqrt v * z₁)) ^ 2
  let R : ℝ → ℝ := fun z₁ ↦
    ∫ z₂, (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4 ∂gaussianReal 0 1
  have hLcont : Continuous L :=
    ((contDiff_zeroFieldG₁ vq v).continuous.comp (continuous_const.mul continuous_id)).pow 2
  have hRcont : Continuous R := by
    refine continuous_of_dominated
      (F := fun z₁ z₂ ↦ (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4)
      (bound := fun _ ↦ (1 : ℝ))
      (fun z₁ ↦ by
        have hcont : Continuous fun z₂ : ℝ ↦
            (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4 := by
          fun_prop (disch := intro z₂; exact (Real.cosh_pos _).ne')
        exact hcont.aestronglyMeasurable)
      (fun z₁ ↦ Eventually.of_forall fun z₂ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sech4_le_one _)
      (integrable_const 1)
      (Eventually.of_forall fun z₂ ↦ by
        fun_prop (disch := intro z₁; exact (Real.cosh_pos _).ne'))
  have hintL : Integrable L (gaussianReal 0 1) :=
    Integrable.of_bound hLcont.aestronglyMeasurable 1 (Eventually.of_forall fun z₁ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_one_of_abs_le_one (abs_zeroFieldG₁_le_one _ _ _))
  have hintR : Integrable R (gaussianReal 0 1) :=
    Integrable.of_bound hRcont.aestronglyMeasurable 1 (Eventually.of_forall fun z₁ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
      have hint2 : Integrable
          (fun z₂ : ℝ ↦ (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4)
          (gaussianReal 0 1) := by
        have hcont : Continuous fun z₂ : ℝ ↦
            (Real.cosh (Real.sqrt v * z₁ + Real.sqrt (vq - v) * z₂))⁻¹ ^ 4 := by
          fun_prop (disch := intro z₂; exact (Real.cosh_pos _).ne')
        exact Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun z₂ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sech4_le_one _)
      calc R z₁ ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
            integral_mono hint2 (integrable_const 1) fun z₂ ↦ sech4_le_one _
        _ = 1 := by simp)
  have hdiffPos : 0 < ∫ z₁, (R z₁ - L z₁) ∂gaussianReal 0 1 := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun z₁ ↦ (sub_pos.mpr (sq_integral_sechSq_lt_integral_sech4 hvq z₁)).le)
      (hintR.sub hintL)).mpr ?_
    have hsupp : Function.support (fun z₁ : ℝ ↦ R z₁ - L z₁) = Set.univ := by
      ext z₁
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]
      exact (sub_pos.mpr (sq_integral_sechSq_lt_integral_sech4 hvq z₁)).ne'
    rw [hsupp, measure_univ]; norm_num
  rw [integral_sub hintR hintL] at hdiffPos
  rw [integral_gaussianReal_add_sqrt_sech4 hv hvq] at hdiffPos
  linarith

end ZeroFieldInterpolation

section ZeroFieldATInstability

private lemma monotoneOn_xi0SecondDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    MonotoneOn (xi0SecondDeriv c) (Set.Ici 0) := by
  intro r hr s hs hrs
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  rw [xi0SecondDeriv_eq_sum hc hP r, xi0SecondDeriv_eq_sum hc hP s]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcoeff : 0 ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hc.nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs k) hcoeff

private lemma monotoneOn_xiSecondDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ) :
    MonotoneOn (xiSecondDeriv c β) (Set.Ici 0) := by
  intro r hr s hs hrs
  rw [xiSecondDeriv_eq_sq_mul_xi0SecondDeriv, xiSecondDeriv_eq_sq_mul_xi0SecondDeriv]
  exact mul_le_mul_of_nonneg_left (monotoneOn_xi0SecondDeriv hc hr hs hrs) (sq_nonneg β)

private lemma strictMonoOn_xiDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) :
    StrictMonoOn (xiDeriv c β) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_xiDeriv hc β).continuousOn ?_
  intro r hr
  rw [interior_Ici] at hr
  rw [(hasDerivAt_xiDeriv hc β r).deriv, xiSecondDeriv_eq_sq_mul_xi0SecondDeriv]
  exact mul_pos (sq_pos_of_ne_zero hβ) (hc.xi0SecondDeriv_pos_of_pos hxi hr)

/-- **Section 2, Step 2 (Auffinger–Chen zero-field support property)**:
if $\xi_0(1) > 0$ and $\beta \ne 0$, then every strictly positive self-consistency fixed point
$q \in Q^*(\beta, 0)$ satisfies $\alpha(q, \beta, 0) > 1$. -/
theorem one_lt_atCoeff_of_mem_atFixedPoints_zero_pos {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0)
    {q : ℝ} (hq_fp : q ∈ atFixedPoints c β 0) (hq_pos : 0 < q) :
    1 < atCoeff c q β 0 := by
  set vq : ℝ := xiDeriv c β q
  let Φ : ℝ → ℝ := fun r ↦ zeroFieldPsi vq (xiDeriv c β r) - atCoeff c q β 0 * r
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 q) :=
    ((continuous_zeroFieldPsi vq).comp (continuous_xiDeriv hc β) |>.sub
      (continuous_const.mul continuous_id)).continuousOn
  have hΦ0 : Φ 0 = 0 := by simp [Φ, zeroFieldPsi_zero]
  have hΦq : Φ q = q * (1 - atCoeff c q β 0) := by
    have hpsi : zeroFieldPsi vq (xiDeriv c β q) = q := zeroFieldPsi_self hq_fp
    dsimp [Φ]; rw [hpsi]; ring
  have hΦ_deriv_neg : ∀ r ∈ interior (Set.Icc 0 q), deriv Φ r < 0 := by
    intro r hr
    rw [interior_Icc] at hr
    have huPos : 0 < xiDeriv c β r := by
      rw [xiDeriv_eq_sq_mul_xi0Deriv]
      exact mul_pos (sq_pos_of_ne_zero hβ) (hc.xi0Deriv_pos_of_pos hxi hr.1)
    have huLt : xiDeriv c β r < vq :=
      strictMonoOn_xiDeriv hc hxi hβ (Set.mem_Ici.mpr hr.1.le) (Set.mem_Ici.mpr hq_pos.le) hr.2
    have hxi2Pos : 0 < xiSecondDeriv c β r := by
      rw [xiSecondDeriv_eq_sq_mul_xi0SecondDeriv]
      exact mul_pos (sq_pos_of_ne_zero hβ) (hc.xi0SecondDeriv_pos_of_pos hxi hr.1)
    have hxi2Le : xiSecondDeriv c β r ≤ xiSecondDeriv c β q :=
      monotoneOn_xiSecondDeriv hc β (Set.mem_Ici.mpr hr.1.le) (Set.mem_Ici.mpr hq_pos.le) hr.2.le
    let ψ' : ℝ := ∫ z₁, (zeroFieldG₁ vq (xiDeriv c β r)
      (Real.sqrt (xiDeriv c β r) * z₁)) ^ 2 ∂gaussianReal 0 1
    have hderivΦ : HasDerivAt Φ (ψ' * xiSecondDeriv c β r - atCoeff c q β 0) r := by
      have hd1 := (hasDerivAt_zeroFieldPsi huPos huLt).comp r (hasDerivAt_xiDeriv hc β r)
      have hd2 : HasDerivAt (fun s : ℝ ↦ atCoeff c q β 0 * s) (atCoeff c q β 0) r := by
        simpa using (hasDerivAt_id r).const_mul (atCoeff c q β 0)
      exact hd1.sub hd2
    rw [hderivΦ.deriv]
    let I₄ : ℝ := ∫ z, (Real.cosh (Real.sqrt vq * z))⁻¹ ^ 4 ∂gaussianReal 0 1
    have hψ'_lt : ψ' < I₄ := integral_sq_zeroFieldG₁_lt huPos.le huLt
    have hI₄_nn : 0 ≤ I₄ := integral_nonneg fun _ ↦ by positivity
    have hmul_lt : ψ' * xiSecondDeriv c β r < I₄ * xiSecondDeriv c β r :=
      mul_lt_mul_of_pos_right hψ'_lt hxi2Pos
    have hmul_le : I₄ * xiSecondDeriv c β r ≤ I₄ * xiSecondDeriv c β q :=
      mul_le_mul_of_nonneg_left hxi2Le hI₄_nn
    have hAT : I₄ * xiSecondDeriv c β q = atCoeff c q β 0 := by
      rw [atCoeff_def]; simp only [add_zero, mul_comm, vq, I₄]
    linarith
  have hanti : StrictAntiOn Φ (Set.Icc 0 q) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 q) hΦ_cont hΦ_deriv_neg
  have hlt : Φ q < Φ 0 := hanti ⟨le_rfl, hq_pos.le⟩ ⟨hq_pos.le, le_rfl⟩ hq_pos
  rw [hΦ0, hΦq] at hlt
  have h1 : 1 - atCoeff c q β 0 < 0 := by
    by_contra hge
    push Not at hge
    exact absurd hlt (not_lt.mpr (mul_nonneg hq_pos.le hge))
  linarith

/-- If $\xi_0(1) > 0$, $\beta \ne 0$, $q \in Q^*(\beta, 0)$, and $\alpha(q, \beta, 0) \le 1$,
then necessarily $q = 0$. -/
theorem parisiDirac_eq_zero_of_atFixedPoints_of_atCoeff_le_one {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0)
    {q : ℝ} (hq_fp : q ∈ atFixedPoints c β 0) (hat : atCoeff c q β 0 ≤ 1) :
    q = 0 := by
  rcases hq_fp.1.1.eq_or_lt with rfl | hq_pos
  · rfl
  · exact absurd (one_lt_atCoeff_of_mem_atFixedPoints_zero_pos hc hxi hβ hq_fp hq_pos)
      (not_lt.mpr hat)

end ZeroFieldATInstability

end Papers.arxiv_2602_04383
