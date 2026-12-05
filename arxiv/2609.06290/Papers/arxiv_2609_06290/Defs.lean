module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Definitions, Collision Kinematics, and Two-Temperature Mixtures for the Kac Equation

Core definitions and foundational properties for the spatially homogeneous 1D Kac equation
with uniform angular measure: post-collisional velocities, angular averages, Kac gain and
collision operators, entropy production, the logarithmic collision functional $L_f$, and the
two-temperature Gaussian mixture $f_R = (1 - p) M_1 + p M_R$.

## Main declarations

- `kacVel'`, `kacVelStar'`: post-collisional velocity pair $(v', v_*')$ under rotation by
  $\theta$ (`eq:rotation`).
- `angularAvg`: uniform angular average $\langle a \rangle_\theta = \frac{1}{2\pi}\int_0^{2\pi} a$.
- `kacGain`, `kacCollision`: Kac gain operator $P(g, h)$ and collision operator $Q(g, h)$
  (`eq:kac`).
- `kacEntropyProd`, `kacEntropyProdDeriv`: entropy production functional $D(f)$ (`eq:entropy`)
  and its time derivative $\frac{\mathrm{d}}{\mathrm{d}t} D(f(t))$ (right derivative at $t = 0$).
- `kacLOp`: auxiliary logarithmic collision operator $L_f$ (`eq:L`).
- `twoTempMixture`: even two-temperature Gaussian mixture $f_R = (1 - p) M_1 + p M_R$
  (`eq:mixture`), with positivity, evenness, smoothness, probability density, and second moment
  $1 - p + pR$.

## Source correspondence

- `main0905.tex` (`arXiv:2609.06290v1`): Equations `\eqref{eq:kac}`,
  `\eqref{eq:rotation}`, `\eqref{eq:entropy}`, `\eqref{eq:mixture}`, `\eqref{eq:L}`, and
  Sections 1–2 definitions.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_06290

/-! ### 1. Collision kinematics -/

/-- Post-collisional primary velocity $v' = v\cos\theta - v_*\sin\theta$. -/
def kacVel' (v vStar θ : ℝ) : ℝ := v * Real.cos θ - vStar * Real.sin θ

/-- Post-collisional partner velocity $v_*' = v\sin\theta + v_*\cos\theta$. -/
def kacVelStar' (v vStar θ : ℝ) : ℝ := v * Real.sin θ + vStar * Real.cos θ

theorem kacVel'_def :
    kacVel' = fun v vStar θ ↦ v * Real.cos θ - vStar * Real.sin θ := by
  ext v vStar θ; rw [kacVel']

theorem kacVelStar'_def :
    kacVelStar' = fun v vStar θ ↦ v * Real.sin θ + vStar * Real.cos θ := by
  ext v vStar θ; rw [kacVelStar']

theorem kacVel'_apply (v vStar θ : ℝ) :
    kacVel' v vStar θ = v * Real.cos θ - vStar * Real.sin θ := by
  rw [kacVel']

theorem kacVelStar'_apply (v vStar θ : ℝ) :
    kacVelStar' v vStar θ = v * Real.sin θ + vStar * Real.cos θ := by
  rw [kacVelStar']

/-- Microscopic kinetic energy conservation: $(v')^2 + (v_*')^2 = v^2 + v_*^2$. -/
theorem kacVel'_sq_add_kacVelStar'_sq (v vStar θ : ℝ) :
    kacVel' v vStar θ ^ 2 + kacVelStar' v vStar θ ^ 2 = v ^ 2 + vStar ^ 2 := by
  simp only [kacVel'_apply, kacVelStar'_apply]
  have h : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (v * Real.cos θ - vStar * Real.sin θ) ^ 2 + (v * Real.sin θ + vStar * Real.cos θ) ^ 2
        = v ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          vStar ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = v ^ 2 + vStar ^ 2 := by rw [h]; ring

/-- Negating both pre-collisional velocities negates both post-collisional velocities. -/
theorem kacVel'_neg_neg (v vStar θ : ℝ) :
    kacVel' (-v) (-vStar) θ = -kacVel' v vStar θ := by
  simp only [kacVel'_apply]; ring

theorem kacVelStar'_neg_neg (v vStar θ : ℝ) :
    kacVelStar' (-v) (-vStar) θ = -kacVelStar' v vStar θ := by
  simp only [kacVelStar'_apply]; ring

/-- Scaling both pre-collisional velocities scales both post-collisional velocities. -/
theorem kacVel'_smul (a v vStar θ : ℝ) :
    kacVel' (a * v) (a * vStar) θ = a * kacVel' v vStar θ := by
  simp only [kacVel'_apply]; ring

theorem kacVelStar'_smul (a v vStar θ : ℝ) :
    kacVelStar' (a * v) (a * vStar) θ = a * kacVelStar' v vStar θ := by
  simp only [kacVelStar'_apply]; ring

/-- Shifting $\theta \mapsto \theta + \pi/2$ maps $(v', v_*')$ to $(-v_*', v')$. -/
theorem kacVel'_add_pi_div_two (v vStar θ : ℝ) :
    kacVel' v vStar (θ + π / 2) = -kacVelStar' v vStar θ := by
  simp only [kacVel'_apply, kacVelStar'_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem kacVelStar'_add_pi_div_two (v vStar θ : ℝ) :
    kacVelStar' v vStar (θ + π / 2) = kacVel' v vStar θ := by
  simp only [kacVel'_apply, kacVelStar'_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

/-- Periodicity of $(v', v_*')$ in $\theta$ with period $2\pi$. -/
theorem kacVel'_periodic (v vStar : ℝ) : Function.Periodic (kacVel' v vStar) (2 * π) := by
  intro θ
  simp only [kacVel'_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem kacVelStar'_periodic (v vStar : ℝ) :
    Function.Periodic (kacVelStar' v vStar) (2 * π) := by
  intro θ
  simp only [kacVelStar'_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Negating $\theta$ maps $(v', v_*')$ to the inverse rotation. -/
theorem kacVel'_neg_theta (v vStar θ : ℝ) :
    kacVel' v vStar (-θ) = v * Real.cos θ + vStar * Real.sin θ := by
  simp only [kacVel'_apply, Real.cos_neg, Real.sin_neg]; ring

theorem kacVelStar'_neg_theta (v vStar θ : ℝ) :
    kacVelStar' v vStar (-θ) = -v * Real.sin θ + vStar * Real.cos θ := by
  simp only [kacVelStar'_apply, Real.cos_neg, Real.sin_neg]; ring

/-- Applying inverse rotation after rotation recovers $(v, v_*)$. -/
theorem kacVel'_inv_comp (v vStar θ : ℝ) :
    kacVel' (kacVel' v vStar θ) (kacVelStar' v vStar θ) (-θ) = v := by
  simp only [kacVel'_apply, kacVelStar'_apply, Real.cos_neg, Real.sin_neg]
  have h : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (v * Real.cos θ - vStar * Real.sin θ) * Real.cos θ -
        (v * Real.sin θ + vStar * Real.cos θ) * (-Real.sin θ)
        = v * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = v := by rw [h, mul_one]

theorem kacVelStar'_inv_comp (v vStar θ : ℝ) :
    kacVelStar' (kacVel' v vStar θ) (kacVelStar' v vStar θ) (-θ) = vStar := by
  simp only [kacVel'_apply, kacVelStar'_apply, Real.cos_neg, Real.sin_neg]
  have h : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (v * Real.cos θ - vStar * Real.sin θ) * (-Real.sin θ) +
        (v * Real.sin θ + vStar * Real.cos θ) * Real.cos θ
        = vStar * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = vStar := by rw [h, mul_one]

/-! ### 2. Uniform angular average -/

/-- Uniform angular average
$\langle a \rangle_\theta = \frac{1}{2\pi} \int_0^{2\pi} a(\theta)\,d\theta$. -/
def angularAvg (a : ℝ → ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), a θ

theorem angularAvg_def :
    angularAvg = fun a : ℝ → ℝ ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), a θ := by
  ext a; rw [angularAvg]

theorem angularAvg_apply (a : ℝ → ℝ) :
    angularAvg a = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), a θ := by
  rw [angularAvg]

@[simp] theorem angularAvg_const (c : ℝ) : angularAvg (fun _ ↦ c) = c := by
  rw [angularAvg_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem angularAvg_zero : angularAvg (fun _ ↦ (0 : ℝ)) = 0 := angularAvg_const 0

theorem angularAvg_neg (a : ℝ → ℝ) : angularAvg (fun θ ↦ -a θ) = -angularAvg a := by
  rw [angularAvg_apply, angularAvg_apply, intervalIntegral.integral_neg, mul_neg]

theorem angularAvg_const_mul (c : ℝ) (a : ℝ → ℝ) :
    angularAvg (fun θ ↦ c * a θ) = c * angularAvg a := by
  rw [angularAvg_apply, angularAvg_apply, intervalIntegral.integral_const_mul]
  ring

theorem angularAvg_add {a b : ℝ → ℝ}
    (ha : IntervalIntegrable a volume 0 (2 * π))
    (hb : IntervalIntegrable b volume 0 (2 * π)) :
    angularAvg (fun θ ↦ a θ + b θ) = angularAvg a + angularAvg b := by
  rw [angularAvg_apply, angularAvg_apply, angularAvg_apply,
    intervalIntegral.integral_add ha hb, mul_add]

theorem angularAvg_sub {a b : ℝ → ℝ}
    (ha : IntervalIntegrable a volume 0 (2 * π))
    (hb : IntervalIntegrable b volume 0 (2 * π)) :
    angularAvg (fun θ ↦ a θ - b θ) = angularAvg a - angularAvg b := by
  rw [angularAvg_apply, angularAvg_apply, angularAvg_apply,
    intervalIntegral.integral_sub ha hb, mul_sub]

theorem angularAvg_nonneg {a : ℝ → ℝ} (ha : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ a θ) :
    0 ≤ angularAvg a := by
  rw [angularAvg_apply]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (by positivity) (fun θ hθ ↦ ha θ hθ)

theorem angularAvg_mono {a b : ℝ → ℝ}
    (ha : IntervalIntegrable a volume 0 (2 * π))
    (hb : IntervalIntegrable b volume 0 (2 * π))
    (hab : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), a θ ≤ b θ) :
    angularAvg a ≤ angularAvg b := by
  rw [angularAvg_apply, angularAvg_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.integral_mono_on (by positivity) ha hb hab

theorem abs_angularAvg_le (a : ℝ → ℝ) :
    |angularAvg a| ≤ angularAvg (fun θ ↦ |a θ|) := by
  rw [angularAvg_apply, angularAvg_apply, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := a)
      (by positivity : (0 : ℝ) ≤ 2 * π)

theorem angularAvg_add_right {a : ℝ → ℝ} (ha : Function.Periodic a (2 * π)) (d : ℝ) :
    angularAvg (fun θ ↦ a (θ + d)) = angularAvg a := by
  rw [angularAvg_apply, angularAvg_apply, intervalIntegral.integral_comp_add_right a d,
    zero_add, add_comm (2 * π) d, ha.intervalIntegral_add_eq d 0, zero_add]

theorem angularAvg_neg_theta {a : ℝ → ℝ} (ha : Function.Periodic a (2 * π)) :
    angularAvg (fun θ ↦ a (-θ)) = angularAvg a := by
  rw [angularAvg_apply, angularAvg_apply, intervalIntegral.integral_comp_neg a, neg_zero]
  have hper := ha.intervalIntegral_add_eq (-(2 * π)) 0
  rw [neg_add_cancel, zero_add] at hper
  rw [hper]

theorem angularAvg_congr {a b : ℝ → ℝ} (hab : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), a θ = b θ) :
    angularAvg a = angularAvg b := by
  rw [angularAvg_apply, angularAvg_apply]
  congr 1
  exact intervalIntegral.integral_congr (fun θ hθ ↦
    hab θ (by rwa [Set.uIcc_of_le (by positivity)] at hθ))

/-! ### 3. Kac gain, collision, entropy production, and `L_f` operators -/

/-- Kac gain operator
$P(g, h)(v) = \frac{1}{2\pi} \int_0^{2\pi} \int_{\mathbb{R}} g(v') h(v_*')\,dv_*\,d\theta$. -/
def kacGain (g h : ℝ → ℝ) (v : ℝ) : ℝ :=
  angularAvg fun θ ↦ ∫ vStar : ℝ, g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ)

theorem kacGain_def :
    kacGain = fun g h v ↦
      angularAvg fun θ ↦ ∫ vStar : ℝ, g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ) := by
  ext g h v; rw [kacGain]

theorem kacGain_apply (g h : ℝ → ℝ) (v : ℝ) :
    kacGain g h v =
      angularAvg fun θ ↦ ∫ vStar : ℝ, g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ) := by
  rw [kacGain]

/-- Kac collision operator
$Q(g, h)(v) = \frac{1}{2\pi} \int_0^{2\pi} \int_{\mathbb{R}}
(g(v') h(v_*') - g(v) h(v_*))\,dv_*\,d\theta$. -/
def kacCollision (g h : ℝ → ℝ) (v : ℝ) : ℝ :=
  angularAvg fun θ ↦
    ∫ vStar : ℝ, (g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ) - g v * h vStar)

theorem kacCollision_def :
    kacCollision = fun g h v ↦ angularAvg fun θ ↦
      ∫ vStar : ℝ, (g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ) - g v * h vStar) := by
  ext g h v; rw [kacCollision]

theorem kacCollision_apply (g h : ℝ → ℝ) (v : ℝ) :
    kacCollision g h v = angularAvg fun θ ↦
      ∫ vStar : ℝ, (g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ) - g v * h vStar) := by
  rw [kacCollision]

/-- Splitting $Q(g, h)(v) = P(g, h)(v) - g(v) \int_{\mathbb{R}} h(v_*)\,dv_*$
under integrability. -/
theorem kacCollision_eq_kacGain_sub {g h : ℝ → ℝ} {v : ℝ}
    (hh : Integrable h)
    (hgh : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      Integrable (fun vStar ↦ g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ)))
    (hint : IntervalIntegrable
      (fun θ ↦ ∫ vStar : ℝ, g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ))
      volume 0 (2 * π)) :
    kacCollision g h v = kacGain g h v - g v * ∫ vStar : ℝ, h vStar := by
  have hrew : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      (∫ vStar : ℝ, (g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ) - g v * h vStar)) =
        (∫ vStar : ℝ, g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ)) -
          g v * ∫ vStar : ℝ, h vStar := by
    intro θ hθ
    rw [integral_sub (hgh θ hθ) (hh.const_mul (g v)), integral_const_mul]
  rw [kacCollision_apply, angularAvg_congr hrew,
    angularAvg_sub hint intervalIntegrable_const, angularAvg_const, kacGain_apply]

/-- Entropy production functional $D(f) = -\int_{\mathbb{R}} Q(f, f)(v) \log f(v)\,dv$. -/
def kacEntropyProd (f : ℝ → ℝ) : ℝ := -∫ v : ℝ, kacCollision f f v * Real.log (f v)

theorem kacEntropyProd_def :
    kacEntropyProd = fun f ↦ -∫ v : ℝ, kacCollision f f v * Real.log (f v) := by
  ext f; rw [kacEntropyProd]

theorem kacEntropyProd_apply (f : ℝ → ℝ) :
    kacEntropyProd f = -∫ v : ℝ, kacCollision f f v * Real.log (f v) := by
  rw [kacEntropyProd]

/-- Time derivative of entropy production along a trajectory $t \mapsto f(t)$, understood as
the right derivative on $[0, \infty)$ at $t = 0$. -/
def kacEntropyProdDeriv (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun s ↦ kacEntropyProd (f s)) (Set.Ici 0) t

theorem kacEntropyProdDeriv_def :
    kacEntropyProdDeriv = fun f t ↦
      derivWithin (fun s ↦ kacEntropyProd (f s)) (Set.Ici 0) t := by
  ext f t; rw [kacEntropyProdDeriv]

theorem kacEntropyProdDeriv_apply (f : ℝ → ℝ → ℝ) (t : ℝ) :
    kacEntropyProdDeriv f t = derivWithin (fun s ↦ kacEntropyProd (f s)) (Set.Ici 0) t := by
  rw [kacEntropyProdDeriv]

/-- Auxiliary logarithmic collision functional
$L_f(v) = \left\langle \int_{\mathbb{R}} f(v_*) \log
\frac{f(v) f(v_*)}{f(v') f(v_*')}\,dv_* \right\rangle_\theta$. -/
def kacLOp (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  angularAvg fun θ ↦ ∫ vStar : ℝ, f vStar *
    Real.log (f v * f vStar / (f (kacVel' v vStar θ) * f (kacVelStar' v vStar θ)))

theorem kacLOp_def :
    kacLOp = fun f v ↦ angularAvg fun θ ↦ ∫ vStar : ℝ, f vStar *
      Real.log (f v * f vStar / (f (kacVel' v vStar θ) * f (kacVelStar' v vStar θ))) := by
  ext f v; rw [kacLOp]

theorem kacLOp_apply (f : ℝ → ℝ) (v : ℝ) :
    kacLOp f v = angularAvg fun θ ↦ ∫ vStar : ℝ, f vStar *
      Real.log (f v * f vStar / (f (kacVel' v vStar θ) * f (kacVelStar' v vStar θ))) := by
  rw [kacLOp]

/-! ### 4. Gaussian densities and the two-temperature mixture $f_R$ -/

/-- Closed-form expression for the 1D centered Gaussian density `isotropicGaussianPDF T`
($T > 0$): $M_T(v) = (2\pi T)^{-1/2} \exp(-v^2 / (2T))$. -/
theorem isotropicGaussianPDF_real_apply {T : ℝ} (hT : 0 < T) (v : ℝ) :
    InformationTheory.isotropicGaussianPDF T v =
      (Real.sqrt (2 * π * T))⁻¹ * Real.exp (-v ^ 2 / (2 * T)) := by
  rw [InformationTheory.isotropicGaussianPDF_apply hT]
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow]

/-- Exact equality between `InformationTheory.isotropicGaussianPDF T` and Mathlib's
`ProbabilityTheory.gaussianPDFReal 0 T.toNNReal` for `0 < T`. -/
theorem isotropicGaussianPDF_eq_gaussianPDFReal {T : ℝ} (hT : 0 < T) (v : ℝ) :
    InformationTheory.isotropicGaussianPDF T v = gaussianPDFReal 0 T.toNNReal v := by
  rw [isotropicGaussianPDF_real_apply hT, gaussianPDFReal_def]
  simp [Real.coe_toNNReal T hT.le, neg_div]

/-- Even two-temperature mixture $f_R = (1 - p) M_1 + p M_R$. -/
def twoTempMixture (p R : ℝ) (v : ℝ) : ℝ :=
  (1 - p) * InformationTheory.isotropicGaussianPDF 1 v +
    p * InformationTheory.isotropicGaussianPDF R v

theorem twoTempMixture_def :
    twoTempMixture = fun p R v ↦
      (1 - p) * InformationTheory.isotropicGaussianPDF 1 v +
        p * InformationTheory.isotropicGaussianPDF R v := by
  ext p R v; rw [twoTempMixture]

theorem twoTempMixture_apply (p R v : ℝ) :
    twoTempMixture p R v =
      (1 - p) * InformationTheory.isotropicGaussianPDF 1 v +
        p * InformationTheory.isotropicGaussianPDF R v := by
  rw [twoTempMixture]

theorem twoTempMixture_pos {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) (v : ℝ) :
    0 < twoTempMixture p R v := by
  rw [twoTempMixture_apply]
  exact add_pos (mul_pos (sub_pos.mpr hp1) (InformationTheory.isotropicGaussianPDF_pos one_pos v))
    (mul_pos hp0 (InformationTheory.isotropicGaussianPDF_pos hR v))

theorem twoTempMixture_nonneg {p R : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ℝ) :
    0 ≤ twoTempMixture p R v := by
  rw [twoTempMixture_apply]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hp1) (InformationTheory.isotropicGaussianPDF_nonneg 1 v))
    (mul_nonneg hp0 (InformationTheory.isotropicGaussianPDF_nonneg R v))

theorem twoTempMixture_even (p R v : ℝ) :
    twoTempMixture p R (-v) = twoTempMixture p R v := by
  simp only [twoTempMixture_apply, InformationTheory.isotropicGaussianPDF_neg]

theorem contDiff_twoTempMixture (p R : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (twoTempMixture p R) := by
  have hfun : twoTempMixture p R =
      (fun v ↦ (1 - p) * InformationTheory.isotropicGaussianPDF 1 v +
        p * InformationTheory.isotropicGaussianPDF R v) := funext (twoTempMixture_apply p R)
  rw [hfun]
  exact (contDiff_const.mul (InformationTheory.contDiff_isotropicGaussianPDF 1)).add
    (contDiff_const.mul (InformationTheory.contDiff_isotropicGaussianPDF R))

theorem integrable_twoTempMixture (p R : ℝ) : Integrable (twoTempMixture p R) volume := by
  have hfun : twoTempMixture p R =
      (fun v ↦ (1 - p) * InformationTheory.isotropicGaussianPDF 1 v +
        p * InformationTheory.isotropicGaussianPDF R v) := funext (twoTempMixture_apply p R)
  rw [hfun]
  exact ((InformationTheory.integrable_isotropicGaussianPDF 1).const_mul (1 - p)).add
    ((InformationTheory.integrable_isotropicGaussianPDF R).const_mul p)

theorem integral_twoTempMixture (p R : ℝ) (hR : 0 < R) :
    ∫ v : ℝ, twoTempMixture p R v = 1 := by
  have hfun : twoTempMixture p R =
      (fun v ↦ (1 - p) * InformationTheory.isotropicGaussianPDF 1 v +
        p * InformationTheory.isotropicGaussianPDF R v) := funext (twoTempMixture_apply p R)
  rw [hfun, integral_add
    ((InformationTheory.integrable_isotropicGaussianPDF 1).const_mul (1 - p))
    ((InformationTheory.integrable_isotropicGaussianPDF R).const_mul p),
    integral_const_mul, integral_const_mul,
    InformationTheory.integral_isotropicGaussianPDF one_pos,
    InformationTheory.integral_isotropicGaussianPDF hR]
  ring

theorem isProbabilityDensity_twoTempMixture {p R : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR : 0 < R) :
    InformationTheory.IsProbabilityDensity (twoTempMixture p R) :=
  ⟨twoTempMixture_nonneg hp0 hp1, integrable_twoTempMixture p R, integral_twoTempMixture p R hR⟩

theorem hasFiniteSecondMoment_twoTempMixture {p R : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR : 0 < R) :
    InformationTheory.HasFiniteSecondMoment (twoTempMixture p R) := by
  refine ⟨isProbabilityDensity_twoTempMixture hp0 hp1 hR, ?_⟩
  have hfun : (fun v : ℝ ↦ ‖v‖ ^ 2 * twoTempMixture p R v) =
      fun v ↦ (1 - p) * (‖v‖ ^ 2 * InformationTheory.isotropicGaussianPDF 1 v) +
        p * (‖v‖ ^ 2 * InformationTheory.isotropicGaussianPDF R v) := funext fun v ↦ by
    rw [twoTempMixture_apply]; ring
  rw [hfun]
  exact ((InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF 1).const_mul _).add
    ((InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF R).const_mul _)

theorem densitySecondMoment_twoTempMixture (p R : ℝ) (hR : 0 < R) :
    InformationTheory.densitySecondMoment (twoTempMixture p R) = 1 - p + p * R := by
  rw [InformationTheory.densitySecondMoment_def]
  have hfun : (fun v : ℝ ↦ ‖v‖ ^ 2 * twoTempMixture p R v) =
      fun v ↦ (1 - p) * (‖v‖ ^ 2 * InformationTheory.isotropicGaussianPDF 1 v) +
        p * (‖v‖ ^ 2 * InformationTheory.isotropicGaussianPDF R v) := funext fun v ↦ by
    rw [twoTempMixture_apply]; ring
  rw [hfun, integral_add
    ((InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF 1).const_mul _)
    ((InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF R).const_mul _),
    integral_const_mul, integral_const_mul, ← InformationTheory.densitySecondMoment_def,
    ← InformationTheory.densitySecondMoment_def,
    InformationTheory.densitySecondMoment_isotropicGaussianPDF one_pos,
    InformationTheory.densitySecondMoment_isotropicGaussianPDF hR]
  simp only [Module.finrank_self, Nat.cast_one, one_mul]
  ring

end Papers.arxiv_2609_06290
