module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.GaussianFeynmanKac

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Non-Stationary 1D Gaussian Wasserstein--Fisher--Rao Gradient-Flow Witness

This module constructs an explicit non-stationary 1D Gaussian solution `gaussianWFRPotential` of the
Wasserstein--Fisher--Rao gradient-flow PDE from $V_0(x) = x^2 / 2$ toward $V_\pi(x) = x^2 / 4$,
verifies its closed-form precision and shift ODEs, proves `SolvesWFRGradientFlowPDE`
(`solvesWFRGradientFlowPDE_gaussian`), and proves strict positivity of initial Jeffreys' divergence
$J(\mu_0, \pi) > 0$ (`jeffreysDiv_gaussian_initial_pos`).

## Main declarations

- `Papers.arxiv_2609_18118.gaussianWFRPrecision`: exact precision modulus
  $a(t) = \mathrm{wfrAlpha}(1/2, 5/8, 1/2, 5/8, 1/2, t) = \frac{3 + e^{-2t}}{2(3 - e^{-2t})}$.
- `Papers.arxiv_2609_18118.gaussianWFRShift`: normalizing potential shift $\gamma(t)$ solving
  $\gamma'(t) = -\gamma(t) + (a(t) - 1/2)$.
- `Papers.arxiv_2609_18118.gaussianWFRPotential`: non-stationary Gaussian potential
  $V(t, x) = \gamma(t) + \frac{a(t)}{2} x^2$.
- `Papers.arxiv_2609_18118.solvesWFRGradientFlowPDE_gaussian`: verification that
  $\rho_t = \mathrm{logConcaveDensity}(V_t)$ solves `SolvesWFRGradientFlowPDE`.
- `Papers.arxiv_2609_18118.jeffreysDiv_gaussian_initial_pos`: strict positivity
  $J(\mu_0, \pi) > 0$ (exact value $1/4$).

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 3 (`\label{theo:logconc}`, Remark 1) & Section 4:
    non-stationary Gaussian WFR witness confirming strict non-vacuity of the PDE and divergence
    decay theorems.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ODE Set Topology
open scoped Gradient Laplacian

namespace Papers.arxiv_2609_18118

section GaussianWFRFlowWitness

/-- Exact WFR strong log-concavity modulus
$a(t) = \mathrm{wfrAlpha}(1/2, 5/8, 1/2, 5/8, 1/2, t) = \frac{3 + e^{-2t}}{2(3 - e^{-2t})}$
for the 1D Gaussian pair $V_\pi(x) = x^2 / 4$, $V_0(x) = x^2 / 2$. -/
@[expose] def gaussianWFRPrecision (t : ℝ) : ℝ :=
  wfrAlpha (1 / 2) (5 / 8) (1 / 2) (5 / 8) (1 / 2) t

/-- Definitional unfolding lemma for `gaussianWFRPrecision`. -/
theorem gaussianWFRPrecision_def (t : ℝ) :
    gaussianWFRPrecision t = wfrAlpha (1 / 2) (5 / 8) (1 / 2) (5 / 8) (1 / 2) t :=
  rfl

/-- Closed-form expression $a(t) = \frac{3 + e^{-2t}}{2(3 - e^{-2t})}$. -/
theorem gaussianWFRPrecision_eq (t : ℝ) :
    gaussianWFRPrecision t = (3 + Real.exp (-2 * t)) / (2 * (3 - Real.exp (-2 * t))) := by
  rw [gaussianWFRPrecision_def, wfrAlpha_def, wfrRateParam_def, wfrCZero_def, riccatiSplitSol_def,
    riccatiSplitMParam_def, riccatiWHypSol_def]
  have hm : Real.sqrt (1 / 2 * (1 / 8 + (1 / 2 / 2 + (5 / 8 - 1 / 2)))) = 1 / 2 := by
    rw [show (1 / 2 * (1 / 8 + (1 / 2 / 2 + (5 / 8 - 1 / 2))) : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hm]
  have hc1 : (1 / 2 + (5 / 8 + 1 / 2 / 2 * (1 / 2) + 1 / 4) : ℝ) = 3 / 2 := by norm_num
  have hc2 : (1 / 2 - (5 / 8 + 1 / 2 / 2 * (1 / 2) + 1 / 4) : ℝ) = -1 / 2 := by norm_num
  have h4t : (-4 : ℝ) * (1 / 2) * t = -2 * t := by ring
  rw [hc1, hc2, h4t]
  by_cases hden : 3 - Real.exp (-2 * t) = 0
  · have hexp : Real.exp (-2 * t) = 3 := by linarith
    rw [hexp]
    norm_num
  · have hden2 : (3 / 2 : ℝ) + Real.exp (-2 * t) * (-1 / 2) ≠ 0 := by
      intro h0
      apply hden
      linarith
    field_simp [hden, hden2]
    ring

/-- Initial value $a(0) = 1$. -/
@[simp]
theorem gaussianWFRPrecision_zero : gaussianWFRPrecision 0 = 1 := by
  rw [gaussianWFRPrecision_eq]
  norm_num

/-- Uniform bounds $\frac{1}{2} < a(t) \le 1$ for all $t \ge 0$. -/
theorem gaussianWFRPrecision_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 < gaussianWFRPrecision t ∧ gaussianWFRPrecision t ≤ 1 := by
  rw [gaussianWFRPrecision_eq]
  have hE_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hE_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden : 0 < 2 * (3 - Real.exp (-2 * t)) := by linarith
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_le_one hden).mpr (by linarith)⟩

/-- Riccati ODE $\frac{d}{dt} a(t) = -2 a(t)^2 + \frac{1}{2}$ on $t > -\frac{1}{2}\log 3$
(in particular for all $t \ge 0$). -/
theorem hasDerivAt_gaussianWFRPrecision {t : ℝ} (hpos : 0 < 3 - Real.exp (-2 * t)) :
    HasDerivAt gaussianWFRPrecision (-2 * gaussianWFRPrecision t ^ 2 + 1 / 2) t := by
  have heq : gaussianWFRPrecision =
      fun s : ℝ ↦ (3 + Real.exp (-2 * s)) / (2 * (3 - Real.exp (-2 * s))) :=
    funext gaussianWFRPrecision_eq
  rw [heq]
  have hE_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2)).exp
  have hd := (hE_d.const_add 3).div ((hE_d.const_sub 3).const_mul 2) (by linarith)
  refine hd.congr_deriv ?_
  set E : ℝ := Real.exp (-2 * t)
  have hne : 2 * (3 - E) ≠ 0 := by linarith
  calc (-2 * E * (2 * (3 - E)) - (3 + E) * (2 * -(-2 * E))) / (2 * (3 - E)) ^ 2
      = (-2 * (3 + E) ^ 2 + (1 / 2) * (2 * (3 - E)) ^ 2) / (2 * (3 - E)) ^ 2 := by
          congr 1; ring
    _ = -2 * ((3 + E) / (2 * (3 - E))) ^ 2 + 1 / 2 := by
          rw [add_div, mul_div_assoc (-2 : ℝ), ← div_pow,
            mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]

/-- Exact normalizing potential shift $\gamma(t)$ matching the continuous limit of the
Lie--Trotter W--FR splitting constant terms for $V_\pi(x) = x^2/4$, $V_0(x) = x^2/2$:
$$\gamma(t) = \frac{e^{-t}}{2\sqrt{3}} \Bigl(\log\frac{\sqrt{3} + 1}{\sqrt{3} - 1} -
  \log\frac{\sqrt{3} + e^{-t}}{\sqrt{3} - e^{-t}}\Bigr).$$ -/
@[expose] def gaussianWFRShift (t : ℝ) : ℝ :=
  Real.exp (-t) / (2 * Real.sqrt 3) *
    (Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) -
      Real.log ((Real.sqrt 3 + Real.exp (-t)) / (Real.sqrt 3 - Real.exp (-t))))

/-- Definitional unfolding lemma for `gaussianWFRShift`. -/
theorem gaussianWFRShift_def (t : ℝ) :
    gaussianWFRShift t =
      Real.exp (-t) / (2 * Real.sqrt 3) *
        (Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) -
          Real.log ((Real.sqrt 3 + Real.exp (-t)) / (Real.sqrt 3 - Real.exp (-t)))) :=
  rfl

/-- Initial shift $\gamma(0) = 0$. -/
@[simp]
theorem gaussianWFRShift_zero : gaussianWFRShift 0 = 0 := by
  simp [gaussianWFRShift_def]

/-- Linear ODE $\frac{d}{dt}\gamma(t) = -\gamma(t) + (a(t) - \frac{1}{2})$ for $t \ge 0$. -/
theorem hasDerivAt_gaussianWFRShift {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt gaussianWFRShift (-gaussianWFRShift t + (gaussianWFRPrecision t - 1 / 2)) t := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1_lt_sq3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hE_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have hE_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub_pos : 0 < Real.sqrt 3 - Real.exp (-t) := by linarith
  have hadd_pos : 0 < Real.sqrt 3 + Real.exp (-t) := by linarith
  have hE2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3_pos : 0 < 3 - Real.exp (-t) ^ 2 := by
    have : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hE_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hquot_d : HasDerivAt
      (fun s : ℝ ↦ (Real.sqrt 3 + Real.exp (-s)) / (Real.sqrt 3 - Real.exp (-s)))
      ((-Real.exp (-t) * (Real.sqrt 3 - Real.exp (-t)) -
        (Real.sqrt 3 + Real.exp (-t)) * Real.exp (-t)) / (Real.sqrt 3 - Real.exp (-t)) ^ 2) t :=
    ((hE_d.const_add _).div (hE_d.const_sub _) hsub_pos.ne').congr_deriv (by ring)
  have hlog_d : HasDerivAt
      (fun s : ℝ ↦ Real.log ((Real.sqrt 3 + Real.exp (-s)) / (Real.sqrt 3 - Real.exp (-s))))
      ((-2 * Real.sqrt 3 * Real.exp (-t)) / (3 - Real.exp (-t) ^ 2)) t := by
    refine (hquot_d.log (div_pos hadd_pos hsub_pos).ne').congr_deriv ?_
    field_simp [hadd_pos.ne', hsub_pos.ne', h3_pos.ne']
    nlinarith [hsq3]
  have hprod := (hE_d.div_const (2 * Real.sqrt 3)).mul
    (hlog_d.const_sub (Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1))))
  refine hprod.congr_deriv ?_
  rw [gaussianWFRShift_def, gaussianWFRPrecision_eq, hE2]
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (by linarith : 0 < Real.sqrt 3).ne'
  field_simp [hsq3_ne, h3_pos.ne']
  ring

/-- Time-evolving 1D Gaussian potential $V(t, x) = \gamma(t) + \frac{a(t)}{2} x^2$ along the WFR
gradient flow from $V_0(x) = x^2 / 2$ toward $V_\pi(x) = x^2 / 4$. -/
@[expose] def gaussianWFRPotential (t x : ℝ) : ℝ :=
  gaussianWFRShift t + (gaussianWFRPrecision t / 2) * x ^ 2

/-- Definitional unfolding lemma for `gaussianWFRPotential`. -/
theorem gaussianWFRPotential_def (t x : ℝ) :
    gaussianWFRPotential t x = gaussianWFRShift t + (gaussianWFRPrecision t / 2) * x ^ 2 :=
  rfl

/-- At $t = 0$, `gaussianWFRPotential 0` equals $V_0(x) = x^2 / 2$. -/
@[simp]
theorem gaussianWFRPotential_zero :
    gaussianWFRPotential 0 = quadraticInitialPotential 1 := by
  ext x
  simp [gaussianWFRPotential_def]
  ring

/-- The potential `gaussianWFRPotential t` is $C^2$ with Hessian quadratic bound
$\nabla^2 V_t(x)[v, v] \le a(t) \|v\|^2$. -/
theorem gaussianWFRPotential_smooth (t : ℝ) :
    ContDiff ℝ 2 (gaussianWFRPotential t) ∧
      ∃ L_t : ℝ, ∀ x v : ℝ, hessianPotential (gaussianWFRPotential t) x v v ≤ L_t * ‖v‖ ^ 2 := by
  have hC2 : ContDiff ℝ 2 (gaussianWFRPotential t) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  refine ⟨hC2, gaussianWFRPrecision t, fun x v ↦ ?_⟩
  have hd1 : deriv (gaussianWFRPotential t) = fun y : ℝ ↦ gaussianWFRPrecision t * y := by
    ext y
    refine ((((hasDerivAt_pow 2 y).const_mul (gaussianWFRPrecision t / 2)).const_add
      (gaussianWFRShift t)).congr_deriv ?_).deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hd2 : deriv (deriv (gaussianWFRPotential t)) x = gaussianWFRPrecision t := by
    rw [hd1]
    exact (((hasDerivAt_id x).const_mul (gaussianWFRPrecision t)).congr_deriv (by simp)).deriv
  rw [hessianPotential_real_apply, hd2]

/-- Exact Gaussian second-moment integral $\int x^2 e^{-b x^2}\,dx = \frac{1}{2b}\sqrt{\pi / b}$
for $b > 0$. -/
theorem gaussian_second_moment {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) ∂volume = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have h_bound_int : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(b / 2) * x ^ 2)) volume := by
    have hV : StrongConvexOn Set.univ (2 * (b / 2)) (fun x : ℝ ↦ (0 : ℝ) + (b / 2) * x ^ 2) :=
      quad_add_const_strongConvexOn (b := 0) le_rfl
    have h1 := integrable_norm_pow_mul_logConcaveDensity (by linarith : 0 < 2 * (b / 2)) hV 2
    set Z : ℝ := logConcavePartition (fun x : ℝ ↦ (0 : ℝ) + (b / 2) * x ^ 2)
    have hZ : 0 < Z := hV.logConcavePartition_pos (by linarith : 0 < 2 * (b / 2))
    refine (h1.const_mul Z).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [logConcaveDensity_apply, Real.norm_eq_abs, sq_abs]
    calc Z * (x ^ 2 * (Z⁻¹ * Real.exp (-(0 + b / 2 * x ^ 2))))
        = (Z * Z⁻¹) * (x ^ 2 * Real.exp (-(0 + b / 2 * x ^ 2))) := by ring
      _ = x ^ 2 * Real.exp (-(b / 2) * x ^ 2) := by
            rw [mul_inv_cancel₀ hZ.ne', one_mul, zero_add]
            ring_nf
  have h_deriv : HasDerivAt (fun c : ℝ ↦ ∫ x : ℝ, Real.exp (-c * x ^ 2) ∂volume)
      (∫ x : ℝ, -x ^ 2 * Real.exp (-b * x ^ 2) ∂volume) b := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun c x : ℝ ↦ Real.exp (-c * x ^ 2))
      (F' := fun c x : ℝ ↦ -x ^ 2 * Real.exp (-c * x ^ 2))
      (Metric.ball_mem_nhds b (half_pos hb))
      (Eventually.of_forall fun c ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (integrable_exp_neg_mul_sq hb)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x c hc ↦ ?_)
      h_bound_int
      (ae_of_all _ fun x c _ ↦ ?_)).2
    · have hc_lo : b / 2 < c := by
        have := (abs_lt.mp (by simpa [Real.dist_eq] using hc)).1; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg x),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x]))
        (sq_nonneg x)
    · have hd := ((hasDerivAt_id' c).const_mul (-(x ^ 2))).exp
      refine (hd.congr_of_eventuallyEq (.of_forall fun y ↦ by dsimp only; ring_nf)).congr_deriv ?_
      ring
  have h_eq : (fun c : ℝ ↦ ∫ x : ℝ, Real.exp (-c * x ^ 2) ∂volume) =
      fun c : ℝ ↦ Real.sqrt (Real.pi / c) := funext integral_gaussian
  have h_rhs : HasDerivAt (fun c : ℝ ↦ Real.sqrt (Real.pi / c))
      (-(1 / 2) * Real.sqrt (Real.pi / b) / b) b := by
    have hd := ((hasDerivAt_inv hb.ne').const_mul Real.pi).sqrt (div_pos Real.pi_pos hb).ne'
    have hd' : HasDerivAt (fun c : ℝ ↦ Real.sqrt (Real.pi / c))
        (Real.pi * -(b ^ 2)⁻¹ / (2 * Real.sqrt (Real.pi / b))) b := by
      simpa only [← div_eq_mul_inv] using hd
    refine hd'.congr_deriv ?_
    have hsq : b * Real.sqrt (Real.pi / b) ^ 2 = Real.pi := by
      rw [Real.sq_sqrt (div_pos Real.pi_pos hb).le, mul_div_cancel₀ _ hb.ne']
    have hsq_pos : 0 < Real.sqrt (Real.pi / b) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
    field_simp [hb.ne', hsq_pos.ne']
    nlinarith [hsq]
  have h_int_eq := h_deriv.unique (h_eq ▸ h_rhs)
  rw [show (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) =
      fun x : ℝ ↦ -(-x ^ 2 * Real.exp (-b * x ^ 2)) from funext fun _ ↦ by ring,
    integral_neg, h_int_eq]
  ring

/-- Normalized Gaussian density for a 1D quadratic potential $y \mapsto d + \frac{c}{2} y^2$
with $c > 0$. -/
theorem logConcaveDensity_quad {c : ℝ} (hc : 0 < c) (d x : ℝ) :
    logConcaveDensity (fun y : ℝ ↦ d + (c / 2) * y ^ 2) x =
      Real.sqrt (c / (2 * Real.pi)) * Real.exp (-(c / 2) * x ^ 2) := by
  have hZ : logConcavePartition (fun y : ℝ ↦ d + (c / 2) * y ^ 2) =
      Real.exp (-d) * Real.sqrt (2 * Real.pi / c) := by
    rw [logConcavePartition_def]
    have hpt : (fun y : ℝ ↦ Real.exp (-(d + (c / 2) * y ^ 2))) =
        fun y : ℝ ↦ Real.exp (-d) * Real.exp (-(c / 2) * y ^ 2) := by
      ext y; rw [show -(d + (c / 2) * y ^ 2) = -d + (-(c / 2) * y ^ 2) by ring, Real.exp_add]
    rw [hpt, integral_const_mul, integral_gaussian (c / 2)]
    congr 1; field_simp
  rw [logConcaveDensity_apply, hZ,
    show -(d + (c / 2) * x ^ 2) = -d + (-(c / 2) * x ^ 2) by ring, Real.exp_add]
  have hsq : (Real.sqrt (2 * Real.pi / c))⁻¹ = Real.sqrt (c / (2 * Real.pi)) := by
    rw [← Real.sqrt_inv, inv_div]
  calc (Real.exp (-d) * Real.sqrt (2 * Real.pi / c))⁻¹ *
          (Real.exp (-d) * Real.exp (-(c / 2) * x ^ 2))
      = (Real.sqrt (2 * Real.pi / c))⁻¹ *
          ((Real.exp (-d))⁻¹ * Real.exp (-d)) * Real.exp (-(c / 2) * x ^ 2) := by ring
    _ = Real.sqrt (c / (2 * Real.pi)) * Real.exp (-(c / 2) * x ^ 2) := by
          rw [hsq, inv_mul_cancel₀ (Real.exp_pos (-d)).ne', mul_one]

/-- Non-stationary 1D Gaussian WFR gradient-flow PDE theorem:
$\rho_t(x) = \mathrm{logConcaveDensity}(V_t)(x)$ with
$V_t(x) = \gamma(t) + \frac{a(t)}{2} x^2$ solves
$\partial_t \rho_t = f_{\mathrm{W}}(\rho_t) + f_{\mathrm{FR}}(\rho_t)$ for all $t \ge 0$. -/
theorem solvesWFRGradientFlowPDE_gaussian :
    SolvesWFRGradientFlowPDE (quadraticInitialPotential 2)
      (fun t ↦ logConcaveDensity (gaussianWFRPotential t)) := by
  intro t ht x
  set a_t : ℝ := gaussianWFRPrecision t
  have ha_t_b := gaussianWFRPrecision_bounds ht
  have ha_t_pos : 0 < a_t := by linarith [ha_t_b.1]
  have h3_pos : 0 < 3 - Real.exp (-2 * t) := by
    have : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have ha_ev : ∀ᶠ s in 𝓝 t, 0 < gaussianWFRPrecision s := by
    have hcont : ContinuousAt gaussianWFRPrecision t :=
      (hasDerivAt_gaussianWFRPrecision h3_pos).continuousAt
    exact hcont.eventually (Ioi_mem_nhds ha_t_pos)
  have hρ_ev : (fun s : ℝ ↦ logConcaveDensity (gaussianWFRPotential s) x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Real.sqrt (gaussianWFRPrecision s / (2 * Real.pi)) *
        Real.exp (-(gaussianWFRPrecision s / 2) * x ^ 2) :=
    ha_ev.mono fun s hs ↦ logConcaveDensity_quad hs (gaussianWFRShift s) x
  have ha_d := hasDerivAt_gaussianWFRPrecision h3_pos
  have hsqrt_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (gaussianWFRPrecision s / (2 * Real.pi)))
      ((-2 * a_t ^ 2 + 1 / 2) / (2 * a_t) * Real.sqrt (a_t / (2 * Real.pi))) t := by
    have hd := (ha_d.div_const (2 * Real.pi)).sqrt (div_pos ha_t_pos (by positivity)).ne'
    refine hd.congr_deriv ?_
    have hsq : 2 * Real.pi * Real.sqrt (a_t / (2 * Real.pi)) ^ 2 = a_t := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']
    have hsq_pos : 0 < Real.sqrt (a_t / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    change ((-2 * a_t ^ 2 + 1 / 2) / (2 * Real.pi)) / (2 * Real.sqrt (a_t / (2 * Real.pi))) = _
    field_simp [ha_t_pos.ne', hsq_pos.ne']
    nlinarith [hsq]
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-(gaussianWFRPrecision s / 2) * x ^ 2))
      ((-((-2 * a_t ^ 2 + 1 / 2) / 2) * x ^ 2) * Real.exp (-(a_t / 2) * x ^ 2)) t := by
    have hd := ((ha_d.div_const 2).neg.mul_const (x ^ 2)).exp
    refine hd.congr_deriv ?_
    simp only [Pi.neg_apply]
    dsimp only [a_t]
    ring
  have hρ_d := (hsqrt_d.mul hexp_d).congr_of_eventuallyEq hρ_ev
  refine hρ_d.congr_deriv ?_
  have hpot : gaussianWFRPotential t =
      fun y : ℝ ↦ gaussianWFRShift t + (a_t / 2) * y ^ 2 :=
    funext (gaussianWFRPotential_def t)
  have hρt : ∀ y : ℝ, logConcaveDensity (gaussianWFRPotential t) y =
      Real.sqrt (a_t / (2 * Real.pi)) * Real.exp (-(a_t / 2) * y ^ 2) := fun y ↦ by
    rw [hpot]; exact logConcaveDensity_quad ha_t_pos (gaussianWFRShift t) y
  have hsc_t : StrongConvexOn Set.univ a_t (gaussianWFRPotential t) := by
    rw [hpot]
    have hsc : StrongConvexOn Set.univ (2 * (a_t / 2))
        (fun y : ℝ ↦ gaussianWFRShift t + (a_t / 2) * y ^ 2) :=
      quad_add_const_strongConvexOn le_rfl
    simpa [show (2 : ℝ) * (a_t / 2) = a_t by ring] using hsc
  have hC2_t : ContDiff ℝ 2 (gaussianWFRPotential t) := (gaussianWFRPotential_smooth t).1
  have hV_π : StrongConvexOn Set.univ (1 / 2 : ℝ) (quadraticInitialPotential 2) :=
    (quadraticInitialPotential_strongLogConcaveSmooth (by norm_num : (0 : ℝ) < 2)).2.2.2.1
  have hC2_π : ContDiff ℝ 2 (quadraticInitialPotential 2) :=
    contDiff_quadraticInitialPotential 2
  have h_w : wassersteinFlowOp (quadraticInitialPotential 2)
      (logConcaveDensity (gaussianWFRPotential t)) x =
      logConcaveDensity (gaussianWFRPotential t) x * ((a_t - 1 / 2) * (a_t * x ^ 2 - 1)) := by
    rw [wassersteinFlowOp_logConcaveDensity ha_t_pos hsc_t hC2_t (by norm_num) hV_π hC2_π x]
    have hgrad_t : ∇ (gaussianWFRPotential t) x = a_t * x := by
      rw [gradient_real_eq_deriv]
      exact ((((hasDerivAt_pow 2 x).const_mul (a_t / 2)).const_add
        (gaussianWFRShift t)).congr_deriv (by simp; ring)).deriv
    have hlap_t : Δ (gaussianWFRPotential t) x = a_t := by
      rw [laplacian_real_eq_deriv2]
      have hd1 : deriv (gaussianWFRPotential t) = fun y : ℝ ↦ a_t * y := by
        ext y
        exact ((((hasDerivAt_pow 2 y).const_mul (a_t / 2)).const_add
          (gaussianWFRShift t)).congr_deriv (by simp; ring)).deriv
      rw [hd1]
      exact (((hasDerivAt_id x).const_mul a_t).congr_deriv (by simp)).deriv
    have hgrad_π : ∇ (quadraticInitialPotential 2) x = (1 / 2) * x := by
      rw [gradient_real_eq_deriv, deriv_quadraticInitialPotential]; ring
    have hlap_π : Δ (quadraticInitialPotential 2) x = 1 / 2 := by
      rw [laplacian_real_eq_deriv2, deriv2_quadraticInitialPotential]
    rw [hgrad_t, hlap_t, hgrad_π, hlap_π, RCLike.inner_apply, conj_trivial]
    change logConcaveDensity (gaussianWFRPotential t) x *
        (-((1 / 2 * x - a_t * x) * (a_t * x)) + (1 / 2 - a_t)) = _
    ring
  have h_fr : fisherRaoFlowOp (quadraticInitialPotential 2)
      (logConcaveDensity (gaussianWFRPotential t)) x =
      logConcaveDensity (gaussianWFRPotential t) x *
        ((a_t - 1 / 2) / (2 * a_t) * (a_t * x ^ 2 - 1)) := by
    rw [fisherRaoFlowOp_def]
    have hlog_pt : ∀ y : ℝ, Real.log (logConcaveDensity (gaussianWFRPotential t) y /
        logConcaveDensity (quadraticInitialPotential 2) y) =
        Real.log (Real.sqrt (a_t / (2 * Real.pi)) / Real.sqrt ((1 / 2) / (2 * Real.pi))) +
          ((1 / 2 - a_t) / 2) * y ^ 2 := by
      intro y
      rw [hρt y,
        show quadraticInitialPotential 2 = fun z : ℝ ↦ 0 + ((1 / 2 : ℝ) / 2) * z ^ 2 by
          ext z; simp [quadraticInitialPotential_apply]; ring,
        logConcaveDensity_quad (by norm_num : (0 : ℝ) < 1 / 2) 0 y]
      have hsq_t : 0 < Real.sqrt (a_t / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
      have hsq_π : 0 < Real.sqrt ((1 / 2) / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
      have hdiv : (Real.sqrt (a_t / (2 * Real.pi)) * Real.exp (-(a_t / 2) * y ^ 2)) /
          (Real.sqrt ((1 / 2) / (2 * Real.pi)) * Real.exp (-((1 / 2) / 2) * y ^ 2)) =
          (Real.sqrt (a_t / (2 * Real.pi)) / Real.sqrt ((1 / 2) / (2 * Real.pi))) *
            Real.exp (((1 / 2 - a_t) / 2) * y ^ 2) := by
        rw [← div_mul_div_comm, ← Real.exp_sub]
        have harg : -(a_t / 2) * y ^ 2 - -((1 / 2) / 2) * y ^ 2 = ((1 / 2 - a_t) / 2) * y ^ 2 := by
          ring
        rw [harg]
      rw [hdiv, Real.log_mul (div_pos hsq_t hsq_π).ne' (Real.exp_pos _).ne', Real.log_exp]
    set C_log : ℝ := Real.log (Real.sqrt (a_t / (2 * Real.pi)) /
      Real.sqrt ((1 / 2) / (2 * Real.pi)))
    have h_y2 :
        ∫ y : ℝ, y ^ 2 * logConcaveDensity (gaussianWFRPotential t) y ∂volume = 1 / a_t := by
      have hpt : (fun y : ℝ ↦ y ^ 2 * logConcaveDensity (gaussianWFRPotential t) y) =
          fun y : ℝ ↦
            Real.sqrt (a_t / (2 * Real.pi)) * (y ^ 2 * Real.exp (-(a_t / 2) * y ^ 2)) := by
        ext y; rw [hρt y]; ring
      rw [hpt, integral_const_mul, gaussian_second_moment (half_pos ha_t_pos)]
      have hprod : Real.sqrt (a_t / (2 * Real.pi)) * Real.sqrt (Real.pi / (a_t / 2)) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : a_t / (2 * Real.pi) * (Real.pi / (a_t / 2)) = 1 := by
          field_simp [ha_t_pos.ne', Real.pi_pos.ne']
        rw [this, Real.sqrt_one]
      calc Real.sqrt (a_t / (2 * Real.pi)) * (1 / (2 * (a_t / 2)) * Real.sqrt (Real.pi / (a_t / 2)))
          = (1 / a_t) * (Real.sqrt (a_t / (2 * Real.pi)) * Real.sqrt (Real.pi / (a_t / 2))) := by
              ring
        _ = 1 / a_t := by rw [hprod, mul_one]
    have h_int1 : Integrable (fun y : ℝ ↦ C_log * logConcaveDensity (gaussianWFRPotential t) y)
        volume := (hsc_t.integrable_logConcaveDensity ha_t_pos).const_mul C_log
    have h_int2 : Integrable
        (fun y : ℝ ↦ ((1 / 2 - a_t) / 2) * (y ^ 2 * logConcaveDensity (gaussianWFRPotential t) y))
        volume := by
      have h2 := integrable_norm_pow_mul_logConcaveDensity ha_t_pos hsc_t 2
      have heq : (fun y : ℝ ↦ ‖y‖ ^ 2 * logConcaveDensity (gaussianWFRPotential t) y) =
          fun y : ℝ ↦ y ^ 2 * logConcaveDensity (gaussianWFRPotential t) y := by
        ext y; rw [Real.norm_eq_abs, sq_abs]
      rw [heq] at h2
      exact h2.const_mul _
    have h_E_eq : ∫ y : ℝ, Real.log (logConcaveDensity (gaussianWFRPotential t) y /
        logConcaveDensity (quadraticInitialPotential 2) y) *
        logConcaveDensity (gaussianWFRPotential t) y ∂volume =
        C_log + ((1 / 2 - a_t) / 2) * (1 / a_t) := by
      have hpt : (fun y : ℝ ↦ Real.log (logConcaveDensity (gaussianWFRPotential t) y /
          logConcaveDensity (quadraticInitialPotential 2) y) *
          logConcaveDensity (gaussianWFRPotential t) y) =
          fun y : ℝ ↦ C_log * logConcaveDensity (gaussianWFRPotential t) y +
            ((1 / 2 - a_t) / 2) * (y ^ 2 * logConcaveDensity (gaussianWFRPotential t) y) := by
        ext y; rw [hlog_pt y]; ring
      rw [hpt, integral_add h_int1 h_int2, integral_const_mul,
        hsc_t.integral_logConcaveDensity ha_t_pos, mul_one, integral_const_mul, h_y2]
    rw [h_E_eq, hlog_pt x]
    field_simp [ha_t_pos.ne']
    ring
  rw [h_w, h_fr, hρt x]
  rw [show gaussianWFRPrecision t = a_t from rfl]
  field_simp [ha_t_pos.ne']
  ring

/-- Non-vacuity of initial Jeffreys' divergence $J(\mu_0, \pi) > 0$ for the 1D Gaussian pair
$V_0(x) = x^2 / 2$, $V_\pi(x) = x^2 / 4$ (with exact value $J(\mu_0, \pi) = 1/4$). -/
theorem jeffreysDiv_gaussian_initial_pos :
    0 < (InformationTheory.jeffreysDiv
      (logConcaveMeasure (gaussianWFRPotential 0))
      (logConcaveMeasure (quadraticInitialPotential 2))).toReal := by
  have h0 : gaussianWFRPotential 0 = quadraticInitialPotential 1 := gaussianWFRPotential_zero
  rw [h0]
  have hV0 := quadraticInitialPotential_strongLogConcaveSmooth (by norm_num : (0 : ℝ) < 1)
  have hVπ := quadraticInitialPotential_strongLogConcaveSmooth (by norm_num : (0 : ℝ) < 2)
  rw [hV0.toReal_jeffreysDiv hVπ]
  have hρ0 : ∀ y : ℝ, logConcaveDensity (quadraticInitialPotential 1) y =
      Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-(1 / 2) * y ^ 2) := fun y ↦ by
    have heq : quadraticInitialPotential 1 = fun z : ℝ ↦ 0 + ((1 : ℝ) / 2) * z ^ 2 := by
      ext z; simp [quadraticInitialPotential_apply]; ring
    rw [heq]
    exact logConcaveDensity_quad one_pos 0 y
  have hρπ : ∀ y : ℝ, logConcaveDensity (quadraticInitialPotential 2) y =
      Real.sqrt ((1 / 2) / (2 * Real.pi)) * Real.exp (-((1 / 2) / 2) * y ^ 2) := fun y ↦ by
    have heq : quadraticInitialPotential 2 = fun z : ℝ ↦ 0 + ((1 / 2 : ℝ) / 2) * z ^ 2 := by
      ext z; simp [quadraticInitialPotential_apply]; ring
    rw [heq]
    exact logConcaveDensity_quad (by norm_num) 0 y
  set C_r : ℝ := Real.log (Real.sqrt (1 / (2 * Real.pi)) / Real.sqrt ((1 / 2) / (2 * Real.pi)))
  have hlog_pt : ∀ y : ℝ,
      Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
        logConcaveDensity (quadraticInitialPotential 2) y) =
      C_r - (1 / 4) * y ^ 2 := fun y ↦ by
    rw [hρ0 y, hρπ y]
    have hsq1 : 0 < Real.sqrt (1 / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    have hsq2 : 0 < Real.sqrt ((1 / 2) / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    have hdiv : (Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-(1 / 2) * y ^ 2)) /
        (Real.sqrt ((1 / 2) / (2 * Real.pi)) * Real.exp (-((1 / 2) / 2) * y ^ 2)) =
        (Real.sqrt (1 / (2 * Real.pi)) / Real.sqrt ((1 / 2) / (2 * Real.pi))) *
          Real.exp (-(1 / 4) * y ^ 2) := by
      rw [← div_mul_div_comm, ← Real.exp_sub]
      have : -(1 / 2) * y ^ 2 - -((1 / 2) / 2) * y ^ 2 = -(1 / 4) * y ^ 2 := by ring
      rw [this]
    rw [hdiv, Real.log_mul (div_pos hsq1 hsq2).ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [C_r]; ring
  have h_y2_0 : ∫ y : ℝ, y ^ 2 * logConcaveDensity (quadraticInitialPotential 1) y ∂volume = 1 := by
    have hpt : (fun y : ℝ ↦ y ^ 2 * logConcaveDensity (quadraticInitialPotential 1) y) =
        fun y : ℝ ↦ Real.sqrt (1 / (2 * Real.pi)) * (y ^ 2 * Real.exp (-(1 / 2) * y ^ 2)) := by
      ext y; rw [hρ0 y]; ring
    rw [hpt, integral_const_mul, gaussian_second_moment (by norm_num : (0 : ℝ) < 1 / 2)]
    have hprod : Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / (1 / 2)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show 1 / (2 * Real.pi) * (Real.pi / (1 / 2)) = 1 by field_simp [Real.pi_pos.ne'],
        Real.sqrt_one]
    linarith [show Real.sqrt (1 / (2 * Real.pi)) *
        (1 / (2 * (1 / 2)) * Real.sqrt (Real.pi / (1 / 2))) =
        Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / (1 / 2)) by ring]
  have h_y2_π : ∫ y : ℝ, y ^ 2 * logConcaveDensity (quadraticInitialPotential 2) y ∂volume = 2 := by
    have hpt : (fun y : ℝ ↦ y ^ 2 * logConcaveDensity (quadraticInitialPotential 2) y) =
        fun y : ℝ ↦ Real.sqrt ((1 / 2) / (2 * Real.pi)) *
          (y ^ 2 * Real.exp (-((1 / 2) / 2) * y ^ 2)) := by
      ext y; rw [hρπ y]; ring
    rw [hpt, integral_const_mul, gaussian_second_moment (by norm_num : (0 : ℝ) < (1 / 2) / 2)]
    have hprod : Real.sqrt ((1 / 2) / (2 * Real.pi)) * Real.sqrt (Real.pi / ((1 / 2) / 2)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (1 / 2) / (2 * Real.pi) * (Real.pi / ((1 / 2) / 2)) = 1 by
          field_simp [Real.pi_pos.ne'],
        Real.sqrt_one]
    have heq : Real.sqrt ((1 / 2) / (2 * Real.pi)) *
        (1 / (2 * ((1 / 2) / 2)) * Real.sqrt (Real.pi / ((1 / 2) / 2))) =
        2 * (Real.sqrt ((1 / 2) / (2 * Real.pi)) * Real.sqrt (Real.pi / ((1 / 2) / 2))) := by ring
    rw [heq, hprod, mul_one]
  have h_int_y2 : ∀ (V : ℝ → ℝ) (κ : ℝ), 0 < κ → StrongConvexOn Set.univ κ V →
      Integrable (fun y : ℝ ↦ y ^ 2 * logConcaveDensity V y) volume := fun V κ hκ hV ↦ by
    have h1 := integrable_norm_pow_mul_logConcaveDensity hκ hV 2
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  have h_diff_int : ∀ (V : ℝ → ℝ) (κ L : ℝ), StrongLogConcaveSmoothPotential V κ L →
      Integrable (fun y : ℝ ↦
        (C_r - (1 / 4) * y ^ 2) * logConcaveDensity V y) volume := fun V κ L hV ↦ by
    have hpt : (fun y : ℝ ↦ (C_r - (1 / 4) * y ^ 2) * logConcaveDensity V y) =
        fun y : ℝ ↦ C_r * logConcaveDensity V y - (1 / 4) * (y ^ 2 * logConcaveDensity V y) := by
      ext y; ring
    rw [hpt]
    exact ((hV.2.2.2.1.integrable_logConcaveDensity hV.1).const_mul C_r).sub
      ((h_int_y2 V κ hV.1 hV.2.2.2.1).const_mul (1 / 4))
  have h_eq1 : ∫ y : ℝ, logConcaveDensity (quadraticInitialPotential 1) y *
      Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
        logConcaveDensity (quadraticInitialPotential 2) y) ∂volume = C_r - 1 / 4 := by
    have hpt : (fun y : ℝ ↦ logConcaveDensity (quadraticInitialPotential 1) y *
        Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
          logConcaveDensity (quadraticInitialPotential 2) y)) =
        fun y : ℝ ↦ C_r * logConcaveDensity (quadraticInitialPotential 1) y -
          (1 / 4) * (y ^ 2 * logConcaveDensity (quadraticInitialPotential 1) y) := by
      ext y; rw [hlog_pt y]; ring
    rw [hpt, integral_sub ((hV0.2.2.2.1.integrable_logConcaveDensity hV0.1).const_mul C_r)
        ((h_int_y2 _ _ hV0.1 hV0.2.2.2.1).const_mul (1 / 4)),
      integral_const_mul, hV0.2.2.2.1.integral_logConcaveDensity hV0.1, mul_one,
      integral_const_mul, h_y2_0]
    ring
  have h_eq2 : ∫ y : ℝ, logConcaveDensity (quadraticInitialPotential 2) y *
      Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
        logConcaveDensity (quadraticInitialPotential 2) y) ∂volume = C_r - 1 / 2 := by
    have hpt : (fun y : ℝ ↦ logConcaveDensity (quadraticInitialPotential 2) y *
        Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
          logConcaveDensity (quadraticInitialPotential 2) y)) =
        fun y : ℝ ↦ C_r * logConcaveDensity (quadraticInitialPotential 2) y -
          (1 / 4) * (y ^ 2 * logConcaveDensity (quadraticInitialPotential 2) y) := by
      ext y; rw [hlog_pt y]; ring
    rw [hpt, integral_sub ((hVπ.2.2.2.1.integrable_logConcaveDensity hVπ.1).const_mul C_r)
        ((h_int_y2 _ _ hVπ.1 hVπ.2.2.2.1).const_mul (1 / 4)),
      integral_const_mul, hVπ.2.2.2.1.integral_logConcaveDensity hVπ.1, mul_one,
      integral_const_mul, h_y2_π]
    ring
  have h_tot_pt : (fun y : ℝ ↦
      (logConcaveDensity (quadraticInitialPotential 1) y -
        logConcaveDensity (quadraticInitialPotential 2) y) *
        Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
          logConcaveDensity (quadraticInitialPotential 2) y)) =
      fun y : ℝ ↦
        logConcaveDensity (quadraticInitialPotential 1) y *
          Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
            logConcaveDensity (quadraticInitialPotential 2) y) -
        logConcaveDensity (quadraticInitialPotential 2) y *
          Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
            logConcaveDensity (quadraticInitialPotential 2) y) := by
    ext y; ring
  have h_i1 : Integrable (fun y : ℝ ↦ logConcaveDensity (quadraticInitialPotential 1) y *
      Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
        logConcaveDensity (quadraticInitialPotential 2) y)) volume := by
    refine (h_diff_int _ _ _ hV0).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [hlog_pt y]; ring
  have h_i2 : Integrable (fun y : ℝ ↦ logConcaveDensity (quadraticInitialPotential 2) y *
      Real.log (logConcaveDensity (quadraticInitialPotential 1) y /
        logConcaveDensity (quadraticInitialPotential 2) y)) volume := by
    refine (h_diff_int _ _ _ hVπ).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [hlog_pt y]; ring
  rw [h_tot_pt, integral_sub h_i1 h_i2, h_eq1, h_eq2]
  norm_num

end GaussianWFRFlowWitness

end Papers.arxiv_2609_18118

end

end
