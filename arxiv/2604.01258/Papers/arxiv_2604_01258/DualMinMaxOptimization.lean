module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakhdar Remaki, "RBF Kernel Parameter
   Formula for Data Classification Methods", arXiv:2604.01258 (v1),
   https://arxiv.org/abs/2604.01258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01258.FeatureGeometry
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dual Min-Max (DMM) Optimization and Closed-Form RBF Parameter Formulas

Formalizes the multi-objective scalarization, calculus optimization, saddle-point / minimax
characterization, closed-form RBF parameter formulas $(\overline{\gamma}, \overline{\sigma})$,
and RMS inter-class distance relaxation from Section 3.2 of Lakhdar Remaki, *RBF Kernel Parameter
Formula for Data Classification Methods* (`arXiv:2604.01258v1`, `RBF-arxive-v2.tex`).

## Main declarations

* `dmmObjective`: weighted scalarized objective
  $G(\lambda, D_{\max}, d_{\min}, \gamma) = \lambda \gamma D_{\max}^2 +
  (1 - \lambda)(\gamma d_{\min}^2)^{-1}$.
* `hasDerivAt_dmmObjective` and `hasDerivAt_deriv_dmmObjective`: first and second derivatives
  of $\gamma \mapsto G(\lambda, D_{\max}, d_{\min}, \gamma)$ on $(0, \infty)$, showing
  $G''(\gamma) = 2(1-\lambda) / (d_{\min}^2 \gamma^3) > 0$.
* `dmmGammaOfWeight`, `dmmObjective_ge_optimal`, and `dmmObjective_eq_optimal_iff`: unique
  global minimizer
  $\overline{\gamma}(\lambda) = \sqrt{(1-\lambda) / (\lambda D_{\max}^2 d_{\min}^2)}$
  on $(0, \infty)$.
* `dmmParetoValue`, `dmmObjective_at_optimal`, `hasDerivAt_dmmParetoValue`,
  `dmmParetoValue_le_half`, and `dmm_saddlePoint`: exact evaluation
  $G(\overline{\gamma}(\lambda)) = 2\sqrt{\lambda(1-\lambda)}\,(D_{\max}/d_{\min})$, derivative
  with respect to $\lambda$, unique global maximization at $\lambda = 1/2$, and minimax saddle-point
  optimality.
* `dmmGamma`, `dmmSigma`, `dmmGammaOfWeight_half`, and `dmmGamma_eq_inv_two_sq_dmmSigma`:
  closed-form DMM formulas $\overline{\gamma} = (D_{\max} d_{\min})^{-1}$ and
  $\overline{\sigma} = \sqrt{\frac{1}{2} D_{\max} d_{\min}}$.
* `rmsInterClassDist`, `dmmGammaAvg`, `dmmSigmaAvg`, `minSetDist_le_rmsInterClassDist`,
  `dmmGammaAvg_le_dmmGamma`, and `dmmSigma_le_dmmSigmaAvg`: RMS inter-class distance
  $d_{\mathrm{av}}$ relaxation and comparison bounds.
* `twoClassWitness` and `twoClassWitness_dmm_parameters`: concrete non-degenerate instantiation
  in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `RBF-arxive-v2.tex`, Section 3.2 (Equations (12)–(29)).
-/

public section

namespace Papers.arxiv_2604_01258

section MonotonicityReduction

/-- Strict monotonicity of $\gamma \mapsto 2 - 2\exp(-\gamma D_{\max}^2)$ for $D_{\max} > 0$,
justifying the reduction of $\min_{\gamma > 0} \overline{D}_{\max}(\gamma)^2$ to
$\min_{\gamma > 0} \gamma D_{\max}^2$ (Equations (12), (14), (16)). -/
theorem maxFeatureDiam_sq_strictMono {Dmax γ₁ γ₂ : ℝ} (hD : 0 < Dmax) (hγ : γ₁ < γ₂) :
    2 - 2 * Real.exp (-γ₁ * Dmax ^ 2) < 2 - 2 * Real.exp (-γ₂ * Dmax ^ 2) := by
  have hDsq : 0 < Dmax ^ 2 := sq_pos_of_pos hD
  have hexp : Real.exp (-γ₂ * Dmax ^ 2) < Real.exp (-γ₁ * Dmax ^ 2) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- Strict antitone relation between $\gamma \mapsto 2 - 2\exp(-\gamma d_{\min}^2)$ and
$G_2(\gamma) = (\gamma d_{\min}^2)^{-1}$ on $(0, \infty)$ for $d_{\min} > 0$, justifying the
reduction of $\max_{\gamma > 0} \overline{d}_{\min}(\gamma)^2$ to
$\min_{\gamma > 0} (\gamma d_{\min}^2)^{-1}$ (Equations (13), (15), (17)). -/
theorem minFeatureDist_sq_and_inv_strictAnti {dmin γ₁ γ₂ : ℝ} (hd : 0 < dmin)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) :
    2 - 2 * Real.exp (-γ₁ * dmin ^ 2) < 2 - 2 * Real.exp (-γ₂ * dmin ^ 2) ∧
      1 / (γ₂ * dmin ^ 2) < 1 / (γ₁ * dmin ^ 2) := by
  have hdsq : 0 < dmin ^ 2 := sq_pos_of_pos hd
  have hγ₂ : 0 < γ₂ := lt_trans hγ₁ hγ
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (-γ₂ * dmin ^ 2) < Real.exp (-γ₁ * dmin ^ 2) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  · exact one_div_lt_one_div_of_lt (mul_pos hγ₁ hdsq) (mul_lt_mul_of_pos_right hγ hdsq)

end MonotonicityReduction

section ScalarizedOptimization

/-- Weighted dual min-max (DMM) scalarized objective (Equation (18)):
$$G(\lambda, D_{\max}, d_{\min}, \gamma) =
\lambda \gamma D_{\max}^2 + (1 - \lambda)\frac{1}{\gamma d_{\min}^2}.$$ -/
@[expose] noncomputable def dmmObjective (lam Dmax dmin gamma : ℝ) : ℝ :=
  lam * gamma * Dmax ^ 2 + (1 - lam) * (1 / (gamma * dmin ^ 2))

theorem dmmObjective_def (lam Dmax dmin gamma : ℝ) :
    dmmObjective lam Dmax dmin gamma =
      lam * gamma * Dmax ^ 2 + (1 - lam) * (1 / (gamma * dmin ^ 2)) := rfl

/-- First derivative of $\gamma \mapsto G(\lambda, D_{\max}, d_{\min}, \gamma)$ at $\gamma > 0$
(Equation (19)):
$$G'(\gamma) = \lambda D_{\max}^2 - (1 - \lambda)\frac{1}{\gamma^2 d_{\min}^2}.$$ -/
theorem hasDerivAt_dmmObjective (lam Dmax : ℝ) {dmin gamma : ℝ} (hd : dmin ≠ 0) (hγ : gamma ≠ 0) :
    HasDerivAt (dmmObjective lam Dmax dmin)
      (lam * Dmax ^ 2 - (1 - lam) * (1 / (gamma ^ 2 * dmin ^ 2))) gamma := by
  have h1 : HasDerivAt (fun g => lam * g * Dmax ^ 2) (lam * Dmax ^ 2) gamma := by
    have := ((hasDerivAt_id gamma).const_mul lam).mul_const (Dmax ^ 2)
    simpa [mul_assoc] using this
  have h2 : HasDerivAt (fun g => (1 - lam) * (1 / (g * dmin ^ 2)))
      (-(1 - lam) * (1 / (gamma ^ 2 * dmin ^ 2))) gamma := by
    have hinv : HasDerivAt (fun g => g⁻¹) (-(gamma ^ 2)⁻¹) gamma := hasDerivAt_inv hγ
    have hscaled : HasDerivAt (fun g => (1 - lam) / dmin ^ 2 * g⁻¹)
        ((1 - lam) / dmin ^ 2 * -(gamma ^ 2)⁻¹) gamma :=
      hinv.const_mul ((1 - lam) / dmin ^ 2)
    convert hscaled using 1
    · ext g
      field_simp [hd]
    · field_simp [hd, hγ]
  convert h1.add h2 using 1
  · ext g
    simp [dmmObjective_def]
  · ring

/-- Second derivative of $\gamma \mapsto G(\lambda, D_{\max}, d_{\min}, \gamma)$ at $\gamma > 0$
(Equation (21)):
$$G''(\gamma) = \frac{2(1 - \lambda)}{d_{\min}^2 \gamma^3}.$$ -/
theorem hasDerivAt_deriv_dmmObjective (lam Dmax : ℝ) {dmin gamma : ℝ}
    (hd : dmin ≠ 0) (hγ : gamma ≠ 0) :
    HasDerivAt (fun g => lam * Dmax ^ 2 - (1 - lam) * (1 / (g ^ 2 * dmin ^ 2)))
      (2 * (1 - lam) / (dmin ^ 2 * gamma ^ 3)) gamma := by
  have hpow : HasDerivAt (fun g => g ^ 2) (2 * gamma) gamma := by
    simpa using (hasDerivAt_pow 2 gamma)
  have hsq_ne : gamma ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hinv : HasDerivAt (fun g => (g ^ 2)⁻¹) (-(2 * gamma) / (gamma ^ 2) ^ 2) gamma :=
    hpow.inv hsq_ne
  have hterm : HasDerivAt (fun g => (1 - lam) / dmin ^ 2 * (g ^ 2)⁻¹)
      ((1 - lam) / dmin ^ 2 * (-(2 * gamma) / (gamma ^ 2) ^ 2)) gamma :=
    hinv.const_mul ((1 - lam) / dmin ^ 2)
  have hconst : HasDerivAt (fun _ : ℝ => lam * Dmax ^ 2) 0 gamma := hasDerivAt_const gamma _
  have hdiff : HasDerivAt (fun g => lam * Dmax ^ 2 - (1 - lam) / dmin ^ 2 * (g ^ 2)⁻¹)
      (0 - (1 - lam) / dmin ^ 2 * (-(2 * gamma) / (gamma ^ 2) ^ 2)) gamma :=
    hconst.sub hterm
  convert hdiff using 1
  · ext g
    field_simp [hd]
  · field_simp [hd, hγ]
    ring

/-- Positivity of the second derivative $G''(\gamma) > 0$ on $(0, \infty)$ for $\lambda < 1$
and $d_{\min} \ne 0$ (Equation (21)). -/
theorem secondDeriv_dmmObjective_pos {lam dmin gamma : ℝ}
    (hlam : lam < 1) (hd : dmin ≠ 0) (hγ : 0 < gamma) :
    0 < 2 * (1 - lam) / (dmin ^ 2 * gamma ^ 3) := by
  refine div_pos ?_ ?_
  · linarith
  · exact mul_pos (sq_pos_of_ne_zero hd) (pow_pos hγ 3)

/-- Stationary parameter $\overline{\gamma}(\lambda) = \sqrt{\frac{1 - \lambda}{\lambda D_{\max}^2
d_{\min}^2}}$ solving $G'(\gamma) = 0$ (Equation (20)). -/
@[expose] noncomputable def dmmGammaOfWeight (lam Dmax dmin : ℝ) : ℝ :=
  Real.sqrt ((1 - lam) / (lam * Dmax ^ 2 * dmin ^ 2))

theorem dmmGammaOfWeight_def (lam Dmax dmin : ℝ) :
    dmmGammaOfWeight lam Dmax dmin =
      Real.sqrt ((1 - lam) / (lam * Dmax ^ 2 * dmin ^ 2)) := rfl

theorem dmmGammaOfWeight_pos {lam Dmax dmin : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hD : 0 < Dmax) (hd : 0 < dmin) :
    0 < dmmGammaOfWeight lam Dmax dmin := by
  rw [dmmGammaOfWeight_def, Real.sqrt_pos]
  refine div_pos (by linarith) ?_
  exact mul_pos (mul_pos hlam0 (sq_pos_of_pos hD)) (sq_pos_of_pos hd)

theorem dmmGammaOfWeight_sq (lam Dmax dmin : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    dmmGammaOfWeight lam Dmax dmin ^ 2 = (1 - lam) / (lam * Dmax ^ 2 * dmin ^ 2) := by
  rw [dmmGammaOfWeight_def, Real.sq_sqrt]
  refine div_nonneg (by linarith) ?_
  exact mul_nonneg (mul_nonneg hlam0 (sq_nonneg Dmax)) (sq_nonneg dmin)

/-- First-order optimality condition $G'(\overline{\gamma}(\lambda)) = 0$ (Equations (19)–(20)). -/
theorem hasDerivAt_dmmObjective_eq_zero {lam Dmax dmin : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hD : 0 < Dmax) (hd : 0 < dmin) :
    lam * Dmax ^ 2 - (1 - lam) * (1 / (dmmGammaOfWeight lam Dmax dmin ^ 2 * dmin ^ 2)) = 0 := by
  rw [dmmGammaOfWeight_sq lam Dmax dmin hlam0.le hlam1.le]
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  have hD_ne : Dmax ≠ 0 := hD.ne'
  have hd_ne : dmin ≠ 0 := hd.ne'
  have h1lam_ne : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.ne'
  field_simp [hlam_ne, hD_ne, hd_ne, h1lam_ne]
  ring

/-- Pareto optimal value $G(\overline{\gamma}(\lambda)) = 2\sqrt{\lambda(1-\lambda)}\,
\frac{D_{\max}}{d_{\min}}$ (Equation (22)). -/
@[expose] noncomputable def dmmParetoValue (lam Dmax dmin : ℝ) : ℝ :=
  2 * Real.sqrt (lam * (1 - lam)) * (Dmax / dmin)

theorem dmmParetoValue_def (lam Dmax dmin : ℝ) :
    dmmParetoValue lam Dmax dmin = 2 * Real.sqrt (lam * (1 - lam)) * (Dmax / dmin) := rfl

/-- Exact evaluation of $G(\lambda, D_{\max}, d_{\min}, \overline{\gamma}(\lambda))$
(Equation (22)). -/
theorem dmmObjective_at_optimal {lam Dmax dmin : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hD : 0 < Dmax) (hd : 0 < dmin) :
    dmmObjective lam Dmax dmin (dmmGammaOfWeight lam Dmax dmin) =
      dmmParetoValue lam Dmax dmin := by
  have hγ_pos : 0 < dmmGammaOfWeight lam Dmax dmin :=
    dmmGammaOfWeight_pos hlam0 hlam1 hD hd
  have hγ_sq : dmmGammaOfWeight lam Dmax dmin ^ 2 = (1 - lam) / (lam * Dmax ^ 2 * dmin ^ 2) :=
    dmmGammaOfWeight_sq lam Dmax dmin hlam0.le hlam1.le
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  have hD_ne : Dmax ≠ 0 := hD.ne'
  have hd_ne : dmin ≠ 0 := hd.ne'
  have hγ_ne : dmmGammaOfWeight lam Dmax dmin ≠ 0 := hγ_pos.ne'
  have h_prod : lam * dmmGammaOfWeight lam Dmax dmin * Dmax ^ 2 =
      Real.sqrt (lam * (1 - lam)) * (Dmax / dmin) := by
    have h_lhs_nonneg : 0 ≤ lam * dmmGammaOfWeight lam Dmax dmin * Dmax ^ 2 :=
      mul_nonneg (mul_nonneg hlam0.le hγ_pos.le) (sq_nonneg Dmax)
    have h_rhs_nonneg : 0 ≤ Real.sqrt (lam * (1 - lam)) * (Dmax / dmin) :=
      mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hD.le hd.le)
    have h_sq_eq : (lam * dmmGammaOfWeight lam Dmax dmin * Dmax ^ 2) ^ 2 =
        (Real.sqrt (lam * (1 - lam)) * (Dmax / dmin)) ^ 2 := by
      calc
        (lam * dmmGammaOfWeight lam Dmax dmin * Dmax ^ 2) ^ 2 =
            lam ^ 2 * dmmGammaOfWeight lam Dmax dmin ^ 2 * Dmax ^ 4 := by ring
        _ = lam ^ 2 * ((1 - lam) / (lam * Dmax ^ 2 * dmin ^ 2)) * Dmax ^ 4 := by rw [hγ_sq]
        _ = (lam * (1 - lam)) * (Dmax / dmin) ^ 2 := by
            field_simp [hlam_ne, hD_ne, hd_ne]
        _ = (Real.sqrt (lam * (1 - lam)) * (Dmax / dmin)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hlam0.le (by linarith))]
    nlinarith
  have h_second : (1 - lam) * (1 / (dmmGammaOfWeight lam Dmax dmin * dmin ^ 2)) =
      lam * dmmGammaOfWeight lam Dmax dmin * Dmax ^ 2 := by
    have h_zero := hasDerivAt_dmmObjective_eq_zero hlam0 hlam1 hD hd
    have h_mul : (lam * Dmax ^ 2 -
        (1 - lam) * (1 / (dmmGammaOfWeight lam Dmax dmin ^ 2 * dmin ^ 2))) *
        dmmGammaOfWeight lam Dmax dmin = 0 := by rw [h_zero, zero_mul]
    have h_alg : (1 - lam) * (1 / (dmmGammaOfWeight lam Dmax dmin * dmin ^ 2)) -
        lam * dmmGammaOfWeight lam Dmax dmin * Dmax ^ 2 = 0 := by
      have : (lam * Dmax ^ 2 -
          (1 - lam) * (1 / (dmmGammaOfWeight lam Dmax dmin ^ 2 * dmin ^ 2))) *
          dmmGammaOfWeight lam Dmax dmin =
          lam * dmmGammaOfWeight lam Dmax dmin * Dmax ^ 2 -
          (1 - lam) * (1 / (dmmGammaOfWeight lam Dmax dmin * dmin ^ 2)) := by
        field_simp [hγ_ne, hd_ne]
      linarith
    linarith
  rw [dmmObjective_def, h_second, h_prod, dmmParetoValue_def]
  ring

/-- Global optimality of $\overline{\gamma}(\lambda)$ on $(0, \infty)$: for every $\gamma > 0$,
$G(\lambda, D_{\max}, d_{\min}, \overline{\gamma}(\lambda)) \le
G(\lambda, D_{\max}, d_{\min}, \gamma)$, with equality if and only if
$\gamma = \overline{\gamma}(\lambda)$. -/
theorem dmmObjective_ge_optimal {lam Dmax dmin gamma : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hD : 0 < Dmax) (hd : 0 < dmin) (hγ : 0 < gamma) :
    dmmObjective lam Dmax dmin (dmmGammaOfWeight lam Dmax dmin) ≤
      dmmObjective lam Dmax dmin gamma := by
  rw [dmmObjective_at_optimal hlam0 hlam1 hD hd, dmmObjective_def, dmmParetoValue_def]
  have hd_ne : dmin ≠ 0 := hd.ne'
  have hγ_ne : gamma ≠ 0 := hγ.ne'
  set a := Real.sqrt (lam * gamma) * Dmax
  set b := Real.sqrt ((1 - lam) / gamma) / dmin
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hD.le
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) hd.le
  have ha_sq : a ^ 2 = lam * gamma * Dmax ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hlam0.le hγ.le)]
  have hb_sq : b ^ 2 = (1 - lam) * (1 / (gamma * dmin ^ 2)) := by
    rw [div_pow, Real.sq_sqrt (div_nonneg (by linarith) hγ.le)]
    field_simp [hd_ne, hγ_ne]
  have hab : a * b = Real.sqrt (lam * (1 - lam)) * (Dmax / dmin) := by
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
    have hrhs_nonneg : 0 ≤ Real.sqrt (lam * (1 - lam)) * (Dmax / dmin) :=
      mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hD.le hd.le)
    have hsq : (a * b) ^ 2 = (Real.sqrt (lam * (1 - lam)) * (Dmax / dmin)) ^ 2 := by
      calc
        (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
        _ = (lam * gamma * Dmax ^ 2) * ((1 - lam) * (1 / (gamma * dmin ^ 2))) := by
            rw [ha_sq, hb_sq]
        _ = (lam * (1 - lam)) * (Dmax / dmin) ^ 2 := by
            field_simp [hd_ne, hγ_ne]
        _ = (Real.sqrt (lam * (1 - lam)) * (Dmax / dmin)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hlam0.le (by linarith))]
    nlinarith
  have h_amgm : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  linarith

/-- Strict global optimality characterization: equality holds in `dmmObjective_ge_optimal`
if and only if $\gamma = \overline{\gamma}(\lambda)$. -/
theorem dmmObjective_eq_optimal_iff {lam Dmax dmin gamma : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hD : 0 < Dmax) (hd : 0 < dmin) (hγ : 0 < gamma) :
    dmmObjective lam Dmax dmin gamma =
      dmmObjective lam Dmax dmin (dmmGammaOfWeight lam Dmax dmin) ↔
        gamma = dmmGammaOfWeight lam Dmax dmin := by
  constructor
  · intro heq
    rw [dmmObjective_at_optimal hlam0 hlam1 hD hd, dmmObjective_def, dmmParetoValue_def] at heq
    have hd_ne : dmin ≠ 0 := hd.ne'
    have hγ_ne : gamma ≠ 0 := hγ.ne'
    have hlam_ne : lam ≠ 0 := hlam0.ne'
    have hD_ne : Dmax ≠ 0 := hD.ne'
    set a := Real.sqrt (lam * gamma) * Dmax
    set b := Real.sqrt ((1 - lam) / gamma) / dmin
    have ha_sq : a ^ 2 = lam * gamma * Dmax ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hlam0.le hγ.le)]
    have hb_sq : b ^ 2 = (1 - lam) * (1 / (gamma * dmin ^ 2)) := by
      rw [div_pow, Real.sq_sqrt (div_nonneg (by linarith) hγ.le)]
      field_simp [hd_ne, hγ_ne]
    have hab : a * b = Real.sqrt (lam * (1 - lam)) * (Dmax / dmin) := by
      have hab_nonneg : 0 ≤ a * b :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hD.le) (div_nonneg (Real.sqrt_nonneg _) hd.le)
      have hrhs_nonneg : 0 ≤ Real.sqrt (lam * (1 - lam)) * (Dmax / dmin) :=
        mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hD.le hd.le)
      have hsq : (a * b) ^ 2 = (Real.sqrt (lam * (1 - lam)) * (Dmax / dmin)) ^ 2 := by
        calc
          (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
          _ = (lam * gamma * Dmax ^ 2) * ((1 - lam) * (1 / (gamma * dmin ^ 2))) := by
              rw [ha_sq, hb_sq]
          _ = (lam * (1 - lam)) * (Dmax / dmin) ^ 2 := by
              field_simp [hd_ne, hγ_ne]
          _ = (Real.sqrt (lam * (1 - lam)) * (Dmax / dmin)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg hlam0.le (by linarith))]
      nlinarith
    have h_sq_zero : (a - b) ^ 2 = 0 := by linarith
    have hab_eq : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp h_sq_zero)
    have h_ab_sq : a ^ 2 = b ^ 2 := congrArg (· ^ 2) hab_eq
    rw [ha_sq, hb_sq] at h_ab_sq
    have hγ_sq_eq : gamma ^ 2 = dmmGammaOfWeight lam Dmax dmin ^ 2 := by
      rw [dmmGammaOfWeight_sq lam Dmax dmin hlam0.le hlam1.le]
      have h1 : lam * gamma ^ 2 * Dmax ^ 2 * dmin ^ 2 = 1 - lam := by
        have h2 : (lam * gamma * Dmax ^ 2) * (gamma * dmin ^ 2) =
            ((1 - lam) * (1 / (gamma * dmin ^ 2))) * (gamma * dmin ^ 2) :=
          congrArg (· * (gamma * dmin ^ 2)) h_ab_sq
        have h3 : ((1 - lam) * (1 / (gamma * dmin ^ 2))) * (gamma * dmin ^ 2) = 1 - lam := by
          field_simp [hγ_ne, hd_ne]
        linarith [show (lam * gamma * Dmax ^ 2) * (gamma * dmin ^ 2) =
          lam * gamma ^ 2 * Dmax ^ 2 * dmin ^ 2 by ring]
      field_simp [hlam_ne, hD_ne, hd_ne]
      linarith
    have hγopt_pos := dmmGammaOfWeight_pos hlam0 hlam1 hD hd
    nlinarith
  · rintro rfl
    rfl

end ScalarizedOptimization

section WeightOptimizationAndFormulas

/-- Derivative of the Pareto value function $\lambda \mapsto G(\overline{\gamma}(\lambda)) =
2\sqrt{\lambda(1-\lambda)}\,(D_{\max}/d_{\min})$ for $\lambda \in (0, 1)$ (Equation (23)):
$$\frac{d}{d\lambda} G(\overline{\gamma}(\lambda)) =
\frac{-2\lambda + 1}{\sqrt{\lambda(1 - \lambda)}}\frac{D_{\max}}{d_{\min}}.$$ -/
theorem hasDerivAt_dmmParetoValue (Dmax dmin : ℝ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    HasDerivAt (fun t => dmmParetoValue t Dmax dmin)
      (((-2 * lam + 1) / Real.sqrt (lam * (1 - lam))) * (Dmax / dmin)) lam := by
  have hprod_pos : 0 < lam * (1 - lam) := mul_pos hlam0 (by linarith)
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) lam :=
    (hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam)
  have hpoly : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - lam) + lam * (0 - 1)) lam :=
    (hasDerivAt_id lam).mul hsub
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t * (1 - t)))
      ((1 * (1 - lam) + lam * (0 - 1)) / (2 * Real.sqrt (lam * (1 - lam)))) lam :=
    HasDerivAt.sqrt hpoly hprod_pos.ne'
  have hfull : HasDerivAt (fun t => 2 * Real.sqrt (t * (1 - t)) * (Dmax / dmin))
      (2 * ((1 * (1 - lam) + lam * (0 - 1)) / (2 * Real.sqrt (lam * (1 - lam)))) *
        (Dmax / dmin)) lam :=
    (hsqrt.const_mul 2).mul_const (Dmax / dmin)
  convert hfull using 1
  · ext t
    simp [dmmParetoValue_def]
  · have hsqrt_ne : Real.sqrt (lam * (1 - lam)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
    field_simp [hsqrt_ne]
    ring

/-- On $(0, 1)$, the derivative of $G(\overline{\gamma}(\lambda))$ vanishes if and only if
$\lambda = 1/2$ (Equations (23)–(25)). -/
theorem hasDerivAt_dmmParetoValue_eq_zero_iff {Dmax dmin lam : ℝ}
    (hD : 0 < Dmax) (hd : 0 < dmin) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (((-2 * lam + 1) / Real.sqrt (lam * (1 - lam))) * (Dmax / dmin)) = 0 ↔ lam = 1 / 2 := by
  have hprod_pos : 0 < lam * (1 - lam) := mul_pos hlam0 (by linarith)
  have hsqrt_ne : Real.sqrt (lam * (1 - lam)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
  have hDd_ne : Dmax / dmin ≠ 0 := (div_pos hD hd).ne'
  rw [mul_eq_zero, div_eq_zero_iff]
  simp only [hsqrt_ne, hDd_ne, or_false]
  constructor <;> intro h <;> linarith

/-- Global maximization of $\lambda \mapsto G(\overline{\gamma}(\lambda))$ on $(0, 1)$ at
$\lambda = 1/2$ (clarifying the sign in Section 3.2, lines 320–341):
for every $\lambda \in (0, 1)$, $G(\overline{\gamma}(\lambda)) \le D_{\max} / d_{\min} =
G(\overline{\gamma}(1/2))$, with strict inequality whenever $\lambda \ne 1/2$. -/
theorem dmmParetoValue_le_half {Dmax dmin lam : ℝ}
    (hD : 0 < Dmax) (hd : 0 < dmin) :
    dmmParetoValue lam Dmax dmin ≤ dmmParetoValue (1 / 2) Dmax dmin := by
  rw [dmmParetoValue_def, dmmParetoValue_def]
  have hDd : 0 < Dmax / dmin := div_pos hD hd
  have hsqrt_le : Real.sqrt (lam * (1 - lam)) ≤ Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) := by
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg (lam - 1 / 2)]
  nlinarith

theorem dmmParetoValue_lt_half {Dmax dmin lam : ℝ}
    (hD : 0 < Dmax) (hd : 0 < dmin) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hne : lam ≠ 1 / 2) :
    dmmParetoValue lam Dmax dmin < dmmParetoValue (1 / 2) Dmax dmin := by
  rw [dmmParetoValue_def, dmmParetoValue_def]
  have hDd : 0 < Dmax / dmin := div_pos hD hd
  have hsq_pos : 0 < (lam - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hprod_lt : lam * (1 - lam) < (1 / 2 : ℝ) * (1 - 1 / 2) := by linarith
  have hsqrt_lt : Real.sqrt (lam * (1 - lam)) < Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) :=
    Real.sqrt_lt_sqrt (mul_nonneg hlam0.le (by linarith)) hprod_lt
  nlinarith

theorem dmmParetoValue_half {Dmax dmin : ℝ} :
    dmmParetoValue (1 / 2) Dmax dmin = Dmax / dmin := by
  rw [dmmParetoValue_def]
  have hquarter : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [hquarter, Real.sqrt_sq (by norm_num)]
  ring

/-- Closed-form DMM RBF parameter $\overline{\gamma} = \frac{1}{D_{\max} d_{\min}}$
(Equation (26)). -/
@[expose] noncomputable def dmmGamma (Dmax dmin : ℝ) : ℝ :=
  1 / (Dmax * dmin)

theorem dmmGamma_def (Dmax dmin : ℝ) :
    dmmGamma Dmax dmin = 1 / (Dmax * dmin) := rfl

theorem dmmGamma_pos {Dmax dmin : ℝ} (hD : 0 < Dmax) (hd : 0 < dmin) :
    0 < dmmGamma Dmax dmin :=
  one_div_pos.mpr (mul_pos hD hd)

/-- Closed-form DMM Gaussian bandwidth parameter
$\overline{\sigma} = \sqrt{\frac{1}{2} D_{\max} d_{\min}}$ (Equation (27)). -/
@[expose] noncomputable def dmmSigma (Dmax dmin : ℝ) : ℝ :=
  Real.sqrt ((1 / 2) * Dmax * dmin)

theorem dmmSigma_def (Dmax dmin : ℝ) :
    dmmSigma Dmax dmin = Real.sqrt ((1 / 2) * Dmax * dmin) := rfl

theorem dmmSigma_pos {Dmax dmin : ℝ} (hD : 0 < Dmax) (hd : 0 < dmin) :
    0 < dmmSigma Dmax dmin := by
  rw [dmmSigma_def, Real.sqrt_pos]
  positivity

/-- Substitution $\lambda = 1/2$ in $\overline{\gamma}(\lambda)$ yields
$\overline{\gamma} = (D_{\max} d_{\min})^{-1}$ (Equation (26)). -/
theorem dmmGammaOfWeight_half {Dmax dmin : ℝ} (hD : 0 < Dmax) (hd : 0 < dmin) :
    dmmGammaOfWeight (1 / 2) Dmax dmin = dmmGamma Dmax dmin := by
  rw [dmmGammaOfWeight_def, dmmGamma_def]
  have h_eq : (1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * Dmax ^ 2 * dmin ^ 2) =
      (1 / (Dmax * dmin)) ^ 2 := by
    have hD_ne : Dmax ≠ 0 := hD.ne'
    have hd_ne : dmin ≠ 0 := hd.ne'
    field_simp [hD_ne, hd_ne]
    ring
  rw [h_eq, Real.sqrt_sq (one_div_nonneg.mpr (mul_nonneg hD.le hd.le))]

/-- Saddle-point / minimax optimality of $(\lambda^*, \gamma^*) = (1/2, \overline{\gamma})$:
for every $\lambda \in \mathbb{R}$ and every $\gamma > 0$,
$$G(\lambda, D_{\max}, d_{\min}, \overline{\gamma}) =
G(1/2, D_{\max}, d_{\min}, \overline{\gamma}) \le
G(1/2, D_{\max}, d_{\min}, \gamma).$$ -/
theorem dmm_saddlePoint {Dmax dmin : ℝ} (lam : ℝ) {gamma : ℝ}
    (hD : 0 < Dmax) (hd : 0 < dmin) (hγ : 0 < gamma) :
    dmmObjective lam Dmax dmin (dmmGamma Dmax dmin) ≤
      dmmObjective (1 / 2) Dmax dmin (dmmGamma Dmax dmin) ∧
      dmmObjective (1 / 2) Dmax dmin (dmmGamma Dmax dmin) ≤
        dmmObjective (1 / 2) Dmax dmin gamma := by
  have hD_ne : Dmax ≠ 0 := hD.ne'
  have hd_ne : dmin ≠ 0 := hd.ne'
  have h_val : dmmObjective (1 / 2) Dmax dmin (dmmGamma Dmax dmin) = Dmax / dmin := by
    rw [← dmmGammaOfWeight_half hD hd, dmmObjective_at_optimal (by norm_num) (by norm_num) hD hd,
      dmmParetoValue_half]
  refine ⟨?_, ?_⟩
  · rw [h_val, dmmObjective_def, dmmGamma_def]
    have h_alg : lam * (1 / (Dmax * dmin)) * Dmax ^ 2 +
        (1 - lam) * (1 / (1 / (Dmax * dmin) * dmin ^ 2)) = Dmax / dmin := by
      field_simp [hD_ne, hd_ne]
      ring
    linarith
  · rw [← dmmGammaOfWeight_half hD hd]
    exact dmmObjective_ge_optimal (by norm_num) (by norm_num) hD hd hγ

/-- Equal-tradeoff balance at $\overline{\gamma} = (D_{\max} d_{\min})^{-1}$:
$G_1(\overline{\gamma}) = \overline{\gamma} D_{\max}^2 = \frac{D_{\max}}{d_{\min}} =
(\overline{\gamma} d_{\min}^2)^{-1} = G_2(\overline{\gamma})$. -/
theorem dmm_balanced_objectives {Dmax dmin : ℝ} (hD : Dmax ≠ 0) (hd : dmin ≠ 0) :
    dmmGamma Dmax dmin * Dmax ^ 2 = Dmax / dmin ∧
      1 / (dmmGamma Dmax dmin * dmin ^ 2) = Dmax / dmin := by
  rw [dmmGamma_def]
  refine ⟨?_, ?_⟩ <;> field_simp [hD, hd]

/-- Exact Gaussian-to-RBF parameter conversion $\overline{\gamma} = (2\overline{\sigma}^2)^{-1}$
and kernel identity
`gaussianKernel (dmmSigma Dmax dmin) x y = rbfKernel (dmmGamma Dmax dmin) x y`. -/
theorem dmmGamma_eq_inv_two_sq_dmmSigma {Dmax dmin : ℝ} (hD : 0 < Dmax) (hd : 0 < dmin) :
    dmmGamma Dmax dmin = 1 / (2 * dmmSigma Dmax dmin ^ 2) := by
  rw [dmmGamma_def, dmmSigma_def, Real.sq_sqrt (by positivity)]
  have hD_ne : Dmax ≠ 0 := hD.ne'
  have hd_ne : dmin ≠ 0 := hd.ne'
  field_simp [hD_ne, hd_ne]

theorem gaussianKernel_dmmSigma_eq_rbfKernel_dmmGamma {X : Type*} [PseudoMetricSpace X]
    {Dmax dmin : ℝ} (hD : 0 < Dmax) (hd : 0 < dmin) (x y : X) :
    gaussianKernel (dmmSigma Dmax dmin) x y = rbfKernel (dmmGamma Dmax dmin) x y := by
  rw [gaussianKernel_eq_rbfKernel (dmmSigma_pos hD hd).ne',
    ← dmmGamma_eq_inv_two_sq_dmmSigma hD hd]

end WeightOptimizationAndFormulas

section AverageDistanceRelaxation

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] [Nontrivial ι]

/-- Root-mean-square (RMS) inter-class distance
$d_{\mathrm{av}} = \sqrt{\frac{1}{T} \sum_{l \ne k} d_{l,k}^2}$ across all $T = |\mathrm{offDiag}|$
distinct ordered class pairs (Section 3.2, page 7). -/
@[expose] noncomputable def rmsInterClassDist (S : ι → Set X) : ℝ :=
  Real.sqrt ((1 / ((distinctClassPairs ι).card : ℝ)) *
    ∑ p ∈ distinctClassPairs ι, setDist (S p.1) (S p.2) ^ 2)

omit [Nontrivial ι] in
theorem rmsInterClassDist_def (S : ι → Set X) :
    rmsInterClassDist S =
      Real.sqrt ((1 / ((distinctClassPairs ι).card : ℝ)) *
        ∑ p ∈ distinctClassPairs ι, setDist (S p.1) (S p.2) ^ 2) := rfl

/-- Comparison $d_{\min} \le d_{\mathrm{av}}$ between the minimum inter-class distance and the
RMS inter-class distance. -/
theorem minSetDist_le_rmsInterClassDist (S : ι → Set X) :
    minSetDist S ≤ rmsInterClassDist S := by
  have hcard_pos : (0 : ℝ) < (distinctClassPairs ι).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr distinctClassPairs_nonempty)
  have hdmin_nonneg : 0 ≤ minSetDist S := minSetDist_nonneg S
  have hterm_le : ∀ p ∈ distinctClassPairs ι,
      minSetDist S ^ 2 ≤ setDist (S p.1) (S p.2) ^ 2 := by
    intro p hp
    exact pow_le_pow_left₀ hdmin_nonneg (minSetDist_le S hp) 2
  have hsum_le : ((distinctClassPairs ι).card : ℝ) * minSetDist S ^ 2 ≤
      ∑ p ∈ distinctClassPairs ι, setDist (S p.1) (S p.2) ^ 2 := by
    calc
      ((distinctClassPairs ι).card : ℝ) * minSetDist S ^ 2 =
          ∑ _p ∈ distinctClassPairs ι, minSetDist S ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ distinctClassPairs ι, setDist (S p.1) (S p.2) ^ 2 :=
        Finset.sum_le_sum hterm_le
  have havg_le : minSetDist S ^ 2 ≤
      (1 / ((distinctClassPairs ι).card : ℝ)) *
        ∑ p ∈ distinctClassPairs ι, setDist (S p.1) (S p.2) ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hcard_pos]
    linarith
  rw [← Real.sqrt_sq hdmin_nonneg, rmsInterClassDist_def]
  exact Real.sqrt_le_sqrt havg_le

/-- Relaxed DMM parameter $\overline{\gamma}_{\mathrm{av}} = (D_{\max} d_{\mathrm{av}})^{-1}$
(Equation (28)). -/
@[expose] noncomputable def dmmGammaAvg (S : ι → Set X) : ℝ :=
  dmmGamma (maxSetDiam S) (rmsInterClassDist S)

/-- Relaxed DMM Gaussian bandwidth parameter
$\overline{\sigma}_{\mathrm{av}} = \sqrt{\frac{1}{2} D_{\max} d_{\mathrm{av}}}$
(Equation (29)). -/
@[expose] noncomputable def dmmSigmaAvg (S : ι → Set X) : ℝ :=
  dmmSigma (maxSetDiam S) (rmsInterClassDist S)

/-- Monotonicity bounds $\overline{\gamma}_{\mathrm{av}} \le \overline{\gamma}$ and
$\overline{\sigma} \le \overline{\sigma}_{\mathrm{av}}$ when $D_{\max} > 0$ and $d_{\min} > 0$. -/
theorem dmmGammaAvg_le_dmmGamma {S : ι → Set X}
    (hD : 0 < maxSetDiam S) (hd : 0 < minSetDist S) :
    dmmGammaAvg S ≤ dmmGamma (maxSetDiam S) (minSetDist S) := by
  rw [dmmGammaAvg, dmmGamma_def, dmmGamma_def]
  have hd_le := minSetDist_le_rmsInterClassDist S
  exact one_div_le_one_div_of_le (mul_pos hD hd) (mul_le_mul_of_nonneg_left hd_le hD.le)

theorem dmmSigma_le_dmmSigmaAvg {S : ι → Set X} (hD : 0 < maxSetDiam S) :
    dmmSigma (maxSetDiam S) (minSetDist S) ≤ dmmSigmaAvg S := by
  rw [dmmSigmaAvg, dmmSigma_def, dmmSigma_def]
  have hd_le := minSetDist_le_rmsInterClassDist S
  exact Real.sqrt_le_sqrt (by nlinarith [minSetDist_nonneg S])

end AverageDistanceRelaxation

section IntendedDomainWitness

/-- Concrete two-class point cloud in $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`):
$C_0 = \{(0, 0), (1, 0)\}$ and $C_1 = \{(3, 0), (4, 0)\}$. -/
@[expose] noncomputable def twoClassWitness : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2))
  | 0 => {!₂[0, 0], !₂[1, 0]}
  | 1 => {!₂[3, 0], !₂[4, 0]}

theorem twoClassWitness_nonempty (k : Fin 2) : (twoClassWitness k).Nonempty := by
  fin_cases k <;> simp [twoClassWitness]

theorem twoClassWitness_maxSetDiam :
    maxSetDiam (fun k => (twoClassWitness k : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := by
  have hd0 : Metric.diam (twoClassWitness 0 : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [twoClassWitness, Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair]
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two]
  have hd1 : Metric.diam (twoClassWitness 1 : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [twoClassWitness, Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair]
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, Real.dist_eq]
    norm_num
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ => ?_
    fin_cases k
    · exact hd0.le
    · exact hd1.le
  · calc
      (1 : ℝ) = Metric.diam (twoClassWitness 0 : Set (EuclideanSpace ℝ (Fin 2))) := hd0.symm
      _ ≤ maxSetDiam (fun k => (twoClassWitness k : Set (EuclideanSpace ℝ (Fin 2)))) :=
        Finset.le_sup' (f := fun k =>
          Metric.diam (twoClassWitness k : Set (EuclideanSpace ℝ (Fin 2)))) (Finset.mem_univ 0)

theorem twoClassWitness_minSetDist :
    minSetDist (fun k => (twoClassWitness k : Set (EuclideanSpace ℝ (Fin 2)))) = 2 := by
  have h01 : setDist (twoClassWitness 0 : Set (EuclideanSpace ℝ (Fin 2)))
      (twoClassWitness 1 : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [finset_setDist_eq_inf' _ _ (twoClassWitness_nonempty 0) (twoClassWitness_nonempty 1)]
    refine le_antisymm ?_ ?_
    · have hmem : (!₂[1, 0], !₂[3, 0]) ∈ twoClassWitness 0 ×ˢ twoClassWitness 1 := by
        simp [twoClassWitness]
      calc
        (twoClassWitness 0 ×ˢ twoClassWitness 1).inf' _ (fun p => dist p.1 p.2) ≤
            dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[3, 0] :=
          Finset.inf'_le (f := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
            dist p.1 p.2) hmem
        _ = 2 := by
          rw [EuclideanSpace.dist_eq]
          simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero, dist_nonneg, Real.sqrt_sq]
          norm_num [Real.dist_eq]
    · refine Finset.le_inf' _ _ fun p hp => ?_
      rcases Finset.mem_product.mp hp with ⟨hp0, hp1⟩
      simp only [twoClassWitness, Finset.mem_insert, Finset.mem_singleton] at hp0 hp1
      rcases hp0 with h0 | h0 <;> rcases hp1 with h1 | h1 <;> rw [h0, h1] <;>
        rw [EuclideanSpace.dist_eq] <;>
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, dist_nonneg, Real.sqrt_sq] <;>
        norm_num [Real.dist_eq]
  have h10 : setDist (twoClassWitness 1 : Set (EuclideanSpace ℝ (Fin 2)))
      (twoClassWitness 0 : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
    refine le_antisymm ?_ ?_
    · calc
        setDist (twoClassWitness 1 : Set (EuclideanSpace ℝ (Fin 2)))
            (twoClassWitness 0 : Set (EuclideanSpace ℝ (Fin 2))) ≤
            dist (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] :=
          setDist_le_dist_of_mem (by simp [twoClassWitness]) (by simp [twoClassWitness])
        _ = 2 := by
          rw [EuclideanSpace.dist_eq]
          simp [Fin.sum_univ_two, Real.dist_eq]
          norm_num
    · refine le_setDist (twoClassWitness_nonempty 1) (twoClassWitness_nonempty 0)
        fun x hx y hy => ?_
      rw [dist_comm]
      exact h01 ▸ setDist_le_dist_of_mem hy hx
  refine le_antisymm ?_ ?_
  · have hp01 : ((0 : Fin 2), (1 : Fin 2)) ∈ distinctClassPairs (Fin 2) := by
      simp
    calc
      minSetDist (fun k => (twoClassWitness k : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          setDist (twoClassWitness 0 : Set (EuclideanSpace ℝ (Fin 2)))
            (twoClassWitness 1 : Set (EuclideanSpace ℝ (Fin 2))) :=
        minSetDist_le _ hp01
      _ = 2 := h01
  · refine Finset.le_inf' _ _ fun p hp => ?_
    rcases p with ⟨l, k⟩
    fin_cases l <;> fin_cases k
    · simp at hp
    · exact h01.ge
    · exact h10.ge
    · simp at hp

/-- Joint non-vacuity check on `twoClassWitness`: $D_{\max} = 1 > 0$, $d_{\min} = 2 > 0$,
$\overline{\gamma} = 1/2$, and $\overline{\sigma} = 1$. -/
theorem twoClassWitness_dmm_parameters :
    let S := fun k => (twoClassWitness k : Set (EuclideanSpace ℝ (Fin 2)))
    0 < maxSetDiam S ∧ 0 < minSetDist S ∧
      dmmGamma (maxSetDiam S) (minSetDist S) = 1 / 2 ∧
      dmmSigma (maxSetDiam S) (minSetDist S) = 1 := by
  dsimp only
  rw [twoClassWitness_maxSetDiam, twoClassWitness_minSetDist, dmmGamma_def, dmmSigma_def]
  norm_num

/-- Counterexample to Section 3.2 (lines 320–321): at $\lambda = 1/10 \in (0, 1)$ on
`twoClassWitness`, $G(\overline{\gamma}(1/10)) = 3/10 < 1/2 = G(\overline{\gamma}(1/2))$,
demonstrating that $\lambda = 1/2$ is the global maximum rather than the minimum of
$\lambda \mapsto G(\overline{\gamma}(\lambda))$ on $(0, 1)$. -/
theorem twoClassWitness_paretoValue_not_minimized_at_half :
    let S := fun k => (twoClassWitness k : Set (EuclideanSpace ℝ (Fin 2)))
    dmmParetoValue (1 / 10) (maxSetDiam S) (minSetDist S) = 3 / 10 ∧
      dmmParetoValue (1 / 2) (maxSetDiam S) (minSetDist S) = 1 / 2 ∧
      dmmParetoValue (1 / 10) (maxSetDiam S) (minSetDist S) <
        dmmParetoValue (1 / 2) (maxSetDiam S) (minSetDist S) := by
  dsimp only
  rw [twoClassWitness_maxSetDiam, twoClassWitness_minSetDist, dmmParetoValue_def,
    dmmParetoValue_def]
  have hsq : Real.sqrt ((1 / 10 : ℝ) * (1 - 1 / 10)) = 3 / 10 := by
    rw [show (1 / 10 : ℝ) * (1 - 1 / 10) = (3 / 10 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq, hsq2]
  norm_num

/-- Diagonal inter-class distance vanishing: for any nonempty set $A$, $\mathrm{setDist}(A, A) = 0$,
showing why Equation (11) must restrict to distinct classes $l \ne k$. -/
theorem setDist_self_eq_zero {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : A.Nonempty) :
    setDist A A = 0 := by
  refine le_antisymm ?_ (setDist_nonneg A A)
  obtain ⟨x, hx⟩ := hA
  calc
    setDist A A ≤ dist x x := setDist_le_dist_of_mem hx hx
    _ = 0 := dist_self x

end IntendedDomainWitness

end Papers.arxiv_2604_01258
