module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.FluctuationFormulas.GreenKuboAndGirsanov
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Basic

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Green–Kubo Time-Step Bias, Control Variates, and Girsanov Reweighting (§5.1.2–§5.3)

This module formalizes Sections 5.1.2–5.3 (`\label{sec:dt_bias_GK}`, `\label{sec:control_gk}`,
`\label{sec:Girsanov}`, lines 1338–1484) of `arXiv:2605.10507` (`noneq_review.tex`) under standard
Lean axioms:

1. **Time-step bias for Green–Kubo formulas (`\label{sec:dt_bias_GK}`, L1338–1356)**:
   modified observables `discreteGKTildeCalR` and `discreteGKTildeR` (L1353), Poisson telescoping
   identity `discreteGK_poisson_telescoping`, weak-order-$a$ Riemann-like expansion
   `discrete_greenKubo_expansion_order_a` (`\label{eq:time_step_green_kubo}`, L1349–1350), and
   weak-order-2 trapezoidal quadrature correspondence `discreteGKTildeCalR_order_two_eq` and
   `discrete_greenKubo_trapezoidal_order_two` (L1355).
2. **Control variates for Green–Kubo (`\label{sec:control_gk}`, L1358–1463)**:
   dual Poisson inner-product identities `greenKubo_dual_poisson_eq` and
   `greenKubo_dual_resolvent_eq` (`\label{eq:poisson_eqs_cv}`, L1363–1370), Monte Carlo inner
   product `mcInnerEst` with unbiasedness and $O(1/J)$ variance (L1396–1399), three-term bilinear
   control-variate identity `greenKubo_controlVariate_identity` (L1407–1418), improved estimator
   `gkCvEstimator` (`\label{eq:green_kubo_estimator_cv}`, L1433–1436, normalizing summation index
   `N` to `K`), truncation bias and asymptotic variance `gkCvEstimator_truncation_bias_le` and
   `gkCvEstimator_var_limit`, exact-Poisson zero-variance optimality
   `gkCvEstimator_exact_zero_variance` (L1444–1446), and one-sided specializations
   `gkCvEstimator_zero_left` and `gkCvEstimator_zero_right` (L1449–1451).
3. **Importance sampling in path space via Girsanov (`\label{sec:Girsanov}`, L1466–1484)**:
   biased generator `girsanovBiasedGenerator` and diffusion equivalence
   `girsanovBiasedGenerator_eq_multivariateDiffusionGenerator` (L1471–1473), Girsanov Radon–Nikodym
   weight `girsanovWeight` and estimator `girsanovGkEstimator` (L1477, normalizing summation index
   `N` to `K`), connection to `ProbabilityTheory.multiStochasticExp` and
   `ProbabilityTheory.map_multiGirsanovDrift_eq_multiWienerMeasure`
   (`multiStochasticExp_neg_mul_ae_eq_girsanovWeight`,
   `girsanovWeight_single_traj_unbiased_multiWiener`, `girsanovGkEstimator_unbiased`, L1479),
   second moment `girsanovSecondMoment`, and variance identity `girsanovGkEstimator_var_eq`
   (L1481).

## Main declarations

* `Papers.«arxiv-2605.10507».discreteGKTildeCalR`, `Papers.«arxiv-2605.10507».discreteGKTildeR`,
  `Papers.«arxiv-2605.10507».discreteGK_poisson_telescoping`,
  `Papers.«arxiv-2605.10507».discrete_greenKubo_expansion_order_a`,
  `Papers.«arxiv-2605.10507».discreteGKTildeCalR_order_two_eq`,
  `Papers.«arxiv-2605.10507».discrete_greenKubo_trapezoidal_order_two`.
* `Papers.«arxiv-2605.10507».greenKubo_dual_poisson_eq`,
  `Papers.«arxiv-2605.10507».greenKubo_dual_resolvent_eq`,
  `Papers.«arxiv-2605.10507».mcInnerEst`, `Papers.«arxiv-2605.10507».mcInnerEst_unbiased`,
  `Papers.«arxiv-2605.10507».mcInnerEst_variance`,
  `Papers.«arxiv-2605.10507».greenKubo_controlVariate_identity`,
  `Papers.«arxiv-2605.10507».gkCvEstimator`,
  `Papers.«arxiv-2605.10507».gkCvEstimator_truncation_bias_le`,
  `Papers.«arxiv-2605.10507».gkCvEstimator_var_limit`,
  `Papers.«arxiv-2605.10507».gkCvEstimator_exact_zero_variance`,
  `Papers.«arxiv-2605.10507».gkCvEstimator_zero_left`,
  `Papers.«arxiv-2605.10507».gkCvEstimator_zero_right`.
* `Papers.«arxiv-2605.10507».girsanovBiasedGenerator`,
  `Papers.«arxiv-2605.10507».girsanovBiasedGenerator_eq_multivariateDiffusionGenerator`,
  `Papers.«arxiv-2605.10507».girsanovWeight`, `Papers.«arxiv-2605.10507».girsanovGkEstimator`,
  `Papers.«arxiv-2605.10507».multiStochasticExp_neg_mul_ae_eq_girsanovWeight`,
  `Papers.«arxiv-2605.10507».girsanovWeight_single_traj_unbiased_multiWiener`,
  `Papers.«arxiv-2605.10507».girsanovGkEstimator_unbiased`,
  `Papers.«arxiv-2605.10507».girsanovSecondMoment`,
  `Papers.«arxiv-2605.10507».girsanovGkEstimator_var_eq`.

## Source correspondence

* `noneq_review.tex` §5.1.2 (`\label{sec:dt_bias_GK}`, L1338–1356): `discreteGKTildeCalR`,
  `discreteGKTildeR`, `discreteGK_poisson_telescoping`, `discrete_greenKubo_expansion_order_a`,
  `discreteGKTildeCalR_order_two_eq`, `discrete_greenKubo_trapezoidal_order_two`.
* `noneq_review.tex` §5.2 (`\label{sec:control_gk}`, L1358–1463): `greenKubo_dual_poisson_eq`,
  `greenKubo_dual_resolvent_eq`, `mcInnerEst`, `mcInnerEst_unbiased`, `mcInnerEst_variance`,
  `greenKubo_controlVariate_identity`, `gkCvEstimator`, `gkCvEstimator_truncation_bias_le`,
  `gkCvEstimator_var_limit`, `gkCvEstimator_exact_zero_variance`, `gkCvEstimator_zero_left`,
  `gkCvEstimator_zero_right`.
* `noneq_review.tex` §5.3 (`\label{sec:Girsanov}`, L1466–1484): `girsanovBiasedGenerator`,
  `girsanovBiasedGenerator_eq_multivariateDiffusionGenerator`, `girsanovWeight`,
  `girsanovGkEstimator`, `multiStochasticExp_neg_mul_ae_eq_girsanovWeight`,
  `girsanovWeight_single_traj_unbiased_multiWiener`, `girsanovGkEstimator_unbiased`,
  `girsanovSecondMoment`, `girsanovGkEstimator_var_eq`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

/-! ### 1. Time-Step Bias for Green–Kubo Formulas -/

section DiscreteGreenKuboBias

/-- Modified observable
$\widetilde{\mathcal{R}}_{\Delta t} = R + \sum_{j=2}^a \Delta t^{j-1} L_j (\mathcal{L}_0^{-1} R)$
entering the weak-order-$a$ discrete Green–Kubo expansion. -/
noncomputable def discreteGKTildeCalR {E : Type*} (a : ℕ) (dt : ℝ)
    (L : ℕ → (E → ℝ) → E → ℝ) (R L0InvR : E → ℝ) (x : E) : ℝ :=
  R x + ∑ j ∈ Finset.Icc 2 a, dt ^ (j - 1) * L j L0InvR x

lemma discreteGKTildeCalR_def {E : Type*} (a : ℕ) (dt : ℝ)
    (L : ℕ → (E → ℝ) → E → ℝ) (R L0InvR : E → ℝ) :
    discreteGKTildeCalR a dt L R L0InvR =
      fun x ↦ R x + ∑ j ∈ Finset.Icc 2 a, dt ^ (j - 1) * L j L0InvR x := by
  ext x; rw [discreteGKTildeCalR]

@[simp, grind =]
lemma discreteGKTildeCalR_apply {E : Type*} (a : ℕ) (dt : ℝ)
    (L : ℕ → (E → ℝ) → E → ℝ) (R L0InvR : E → ℝ) (x : E) :
    discreteGKTildeCalR a dt L R L0InvR x =
      R x + ∑ j ∈ Finset.Icc 2 a, dt ^ (j - 1) * L j L0InvR x := by
  rw [discreteGKTildeCalR]

/-- Centered modified observable
$\widetilde{R}_{\Delta t} = \widetilde{\mathcal{R}}_{\Delta t} -
\pi_{\Delta t}(\widetilde{\mathcal{R}}_{\Delta t})$
for a numerical scheme with invariant probability measure $\pi_{\Delta t}$. -/
noncomputable def discreteGKTildeR {E : Type*} [MeasurableSpace E] (π_dt : Measure E)
    (a : ℕ) (dt : ℝ) (L : ℕ → (E → ℝ) → E → ℝ) (R L0InvR : E → ℝ) (x : E) : ℝ :=
  centeringProj π_dt (discreteGKTildeCalR a dt L R L0InvR) x

lemma discreteGKTildeR_def {E : Type*} [MeasurableSpace E] (π_dt : Measure E)
    (a : ℕ) (dt : ℝ) (L : ℕ → (E → ℝ) → E → ℝ) (R L0InvR : E → ℝ) :
    discreteGKTildeR π_dt a dt L R L0InvR =
      centeringProj π_dt (discreteGKTildeCalR a dt L R L0InvR) := by
  ext x; rw [discreteGKTildeR]

@[simp, grind =]
lemma discreteGKTildeR_apply {E : Type*} [MeasurableSpace E] (π_dt : Measure E)
    (a : ℕ) (dt : ℝ) (L : ℕ → (E → ℝ) → E → ℝ) (R L0InvR : E → ℝ) (x : E) :
    discreteGKTildeR π_dt a dt L R L0InvR x =
      discreteGKTildeCalR a dt L R L0InvR x -
        ∫ y, discreteGKTildeCalR a dt L R L0InvR y ∂π_dt := by
  rw [discreteGKTildeR, centeringProj_apply]

/-- Algebraic Poisson telescoping identity for a weak-order-$a$ Markov transition operator:
if $-\mathcal{L}_0 \mathcal{R} = R$ (so $\mathcal{L}_0^{-1} R = -\mathcal{R}$) and
$P_{\Delta t} \mathcal{R} = \mathcal{R} + \Delta t \mathcal{L}_0 \mathcal{R} +
\sum_{j=2}^a \Delta t^j L_j \mathcal{R} + \Delta t^{a+1} \rho_{\Delta t}$
with $P_{\Delta t}$-invariant probability measure $\pi_{\Delta t}$, then
$\Delta t\,\widetilde{R}_{\Delta t} =
(\mathrm{Id} - P_{\Delta t})(\mathcal{R} - \pi_{\Delta t}(\mathcal{R})) +
\Delta t^{a+1}(\rho_{\Delta t} - \pi_{\Delta t}(\rho_{\Delta t}))$. -/
theorem discreteGK_poisson_telescoping {E : Type*} [MeasurableSpace E]
    (π_dt : Measure E)
    (P_dt : (E → ℝ) → E → ℝ) (L : ℕ → (E → ℝ) → E → ℝ)
    (a : ℕ) (dt : ℝ) (R ℛ ρ : E → ℝ)
    (hL_neg : ∀ j ∈ Finset.Icc 2 a, ∀ x, L j (fun y ↦ -ℛ y) x = -L j ℛ x)
    (hexp : ∀ x, P_dt ℛ x =
      ℛ x - dt * R x + ∑ j ∈ Finset.Icc 2 a, dt ^ j * L j ℛ x + dt ^ (a + 1) * ρ x)
    (hP_const : ∀ x, P_dt (fun y ↦ ℛ y - ∫ z, ℛ z ∂π_dt) x = P_dt ℛ x - ∫ z, ℛ z ∂π_dt)
    (hinv : ∫ x, P_dt ℛ x ∂π_dt = ∫ x, ℛ x ∂π_dt)
    (hℛ_int : Integrable ℛ π_dt) (hPℛ_int : Integrable (P_dt ℛ) π_dt)
    (hρ_int : Integrable ρ π_dt) :
    (∀ x, dt * discreteGKTildeCalR a dt L R (-ℛ) x =
      (ℛ x - P_dt ℛ x) + dt ^ (a + 1) * ρ x) ∧
      (∀ x, dt * discreteGKTildeR π_dt a dt L R (-ℛ) x =
        (centeringProj π_dt ℛ x - P_dt (centeringProj π_dt ℛ) x) +
          dt ^ (a + 1) * centeringProj π_dt ρ x) := by
  have hpt : ∀ x, dt * discreteGKTildeCalR a dt L R (-ℛ) x =
      (ℛ x - P_dt ℛ x) + dt ^ (a + 1) * ρ x := by
    intro x
    have hsum : dt * ∑ j ∈ Finset.Icc 2 a, dt ^ (j - 1) * L j (-ℛ) x =
        -∑ j ∈ Finset.Icc 2 a, dt ^ j * L j ℛ x := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hpow : dt * dt ^ (j - 1) = dt ^ j := by
        have : j = (j - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ']
      rw [← mul_assoc, hpow, show (-ℛ : E → ℝ) = fun y ↦ -ℛ y from rfl, hL_neg j hj x]
      ring
    rw [discreteGKTildeCalR_apply, mul_add, hsum, hexp x]
    ring
  refine ⟨hpt, fun x ↦ ?_⟩
  have hint_eq : dt * ∫ y, discreteGKTildeCalR a dt L R (-ℛ) y ∂π_dt =
      dt ^ (a + 1) * ∫ y, ρ y ∂π_dt := by
    have h1 : ∫ y, dt * discreteGKTildeCalR a dt L R (-ℛ) y ∂π_dt =
        ∫ y, ((ℛ y - P_dt ℛ y) + dt ^ (a + 1) * ρ y) ∂π_dt :=
      integral_congr_ae (.of_forall hpt)
    rw [integral_const_mul,
      integral_add (f := fun y ↦ ℛ y - P_dt ℛ y) (g := fun y ↦ dt ^ (a + 1) * ρ y)
        (hℛ_int.sub hPℛ_int) (hρ_int.const_mul _),
      integral_sub hℛ_int hPℛ_int, hinv, sub_self, zero_add, integral_const_mul] at h1
    exact h1
  have hcent_fn : centeringProj π_dt ℛ = fun y ↦ ℛ y - ∫ z, ℛ z ∂π_dt := by
    ext y; rw [centeringProj_apply]
  have hP_cent : P_dt (centeringProj π_dt ℛ) x = P_dt ℛ x - ∫ z, ℛ z ∂π_dt := by
    rw [hcent_fn, hP_const x]
  rw [discreteGKTildeR_apply, mul_sub, hpt x, hint_eq, hP_cent, centeringProj_apply,
    centeringProj_apply]
  ring

private lemma discreteGK_geom_ratio_le {γ dt₀ dt : ℝ} (hγ : 0 < γ) (hdt : 0 < dt)
    (hdt_le : dt ≤ dt₀) :
    dt / (1 - Real.exp (-γ * dt)) ≤ (1 + γ * dt₀) / γ := by
  have hexp_lt : Real.exp (-γ * dt) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden_pos : 0 < 1 - Real.exp (-γ * dt) := sub_pos.mpr hexp_lt
  have hge : 1 + γ * dt ≤ Real.exp (γ * dt) := by linarith [Real.add_one_le_exp (γ * dt)]
  have h3 : (1 + γ * dt) * Real.exp (-γ * dt) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hge (Real.exp_pos (-γ * dt)).le
    have h2 : Real.exp (γ * dt) * Real.exp (-γ * dt) = 1 := by
      rw [← Real.exp_add]; simp
    linarith
  have hlow : (γ * dt) / (1 + γ * dt) ≤ 1 - Real.exp (-γ * dt) := by
    have hpos : 0 < 1 + γ * dt := by nlinarith
    rw [div_le_iff₀ hpos]
    nlinarith [Real.exp_pos (-γ * dt)]
  rw [div_le_iff₀ hden_pos]
  have hpos1 : 0 < 1 + γ * dt := by nlinarith
  have hpos0 : 0 < 1 + γ * dt₀ := by nlinarith
  calc dt = ((1 + γ * dt) / γ) * ((γ * dt) / (1 + γ * dt)) := by
        field_simp [hγ.ne', hpos1.ne']
    _ ≤ ((1 + γ * dt₀) / γ) * (1 - Real.exp (-γ * dt)) := by
        refine mul_le_mul ?_ hlow (div_nonneg (mul_nonneg hγ.le hdt.le) hpos1.le)
          (div_nonneg hpos0.le hγ.le)
        exact div_le_div_of_nonneg_right (by nlinarith) hγ.le

/-- Weak-order-$a$ time-step bias expansion for the discrete Green–Kubo series:
under an order-$a$ invariant-measure bias, order-$a$ transition-operator expansion of
$P_{\Delta t}\mathcal{R}$, and uniform geometric decay $\|P_{\Delta t}^n g\|_{L^2(\pi_{\Delta t})}
\le C_0 e^{-\kappa n \Delta t} \|g\|_{L^2(\pi_{\Delta t})}$ on $\pi_{\Delta t}$-centered
functions, the discrete series $\Delta t \sum_{n=0}^{\infty} \int S(x)\,
(P_{\Delta t}^n \widetilde{R}_{\Delta t})(x)\,\mathrm{d}\pi_{\Delta t}(x)$ converges and
approximates $\alpha = \int \mathcal{R} S\,\mathrm{d}\pi$ to order $O(\Delta t^a)$. -/
theorem discrete_greenKubo_expansion_order_a {E : Type*} [MeasurableSpace E]
    (π : Measure E)
    (a : ℕ) {dt₀ C₀ C₁ C₂ C₃ M_S κ : ℝ}
    (hdt₀ : 0 < dt₀) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hMS : 0 ≤ M_S)
    (R S ℛ : E → ℝ) (L : ℕ → (E → ℝ) → E → ℝ)
    (π_dt : ℝ → Measure E)
    (hπ_dt : ∀ dt, 0 < dt → dt ≤ dt₀ → IsProbabilityMeasure (π_dt dt))
    (P_dt : ℝ → ℕ → (E → ℝ) → E → ℝ) (ρ : ℝ → E → ℝ)
    (hP_zero : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ g x, P_dt dt 0 g x = g x)
    (hP_succ : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ n g x,
      P_dt dt (n + 1) g x = P_dt dt n (P_dt dt 1 g) x)
    (hP_sub : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ n f g x,
      P_dt dt n (fun y ↦ f y - g y) x = P_dt dt n f x - P_dt dt n g x)
    (hP_add : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ n f g x,
      P_dt dt n (fun y ↦ f y + g y) x = P_dt dt n f x + P_dt dt n g x)
    (hP_smul : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ n (c : ℝ) g x,
      P_dt dt n (fun y ↦ c * g y) x = c * P_dt dt n g x)
    (hP_const : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ x,
      P_dt dt 1 (fun y ↦ ℛ y - ∫ z, ℛ z ∂(π_dt dt)) x =
        P_dt dt 1 ℛ x - ∫ z, ℛ z ∂(π_dt dt))
    (hL_neg : ∀ j ∈ Finset.Icc 2 a, ∀ x, L j (fun y ↦ -ℛ y) x = -L j ℛ x)
    (hexp : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ x,
      P_dt dt 1 ℛ x =
        ℛ x - dt * R x + ∑ j ∈ Finset.Icc 2 a, dt ^ j * L j ℛ x + dt ^ (a + 1) * ρ dt x)
    (hinv : ∀ dt, 0 < dt → dt ≤ dt₀ → ∫ x, P_dt dt 1 ℛ x ∂(π_dt dt) = ∫ x, ℛ x ∂(π_dt dt))
    (hbias_RS : ∀ dt, 0 < dt → dt ≤ dt₀ →
      |(∫ x, ℛ x * S x ∂(π_dt dt)) - ∫ x, ℛ x * S x ∂π| ≤ C₁ * dt ^ a)
    (hbias_mean : ∀ dt, 0 < dt → dt ≤ dt₀ →
      |∫ x, ℛ x ∂(π_dt dt)| * |∫ x, S x ∂(π_dt dt)| ≤ C₂ * dt ^ a)
    (hS_lp : ∀ dt, 0 < dt → dt ≤ dt₀ →
      MemLp S 2 (π_dt dt) ∧ Real.sqrt (∫ x, (S x) ^ 2 ∂(π_dt dt)) ≤ M_S)
    (hℛ_lp : ∀ dt, 0 < dt → dt ≤ dt₀ →
      MemLp ℛ 2 (π_dt dt) ∧ Integrable (P_dt dt 1 ℛ) (π_dt dt))
    (hρ_lp : ∀ dt, 0 < dt → dt ≤ dt₀ →
      MemLp (ρ dt) 2 (π_dt dt) ∧
        Real.sqrt (∫ x, (centeringProj (π_dt dt) (ρ dt) x) ^ 2 ∂(π_dt dt)) ≤ C₃)
    (hP_lp : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ n,
      MemLp (P_dt dt n (centeringProj (π_dt dt) ℛ)) 2 (π_dt dt) ∧
      MemLp (P_dt dt n (centeringProj (π_dt dt) (ρ dt))) 2 (π_dt dt) ∧
      MemLp (P_dt dt n (discreteGKTildeR (π_dt dt) a dt L R (-ℛ))) 2 (π_dt dt))
    (hdecay_ℛ : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ n : ℕ,
      Real.sqrt (∫ x, (P_dt dt n (centeringProj (π_dt dt) ℛ) x) ^ 2 ∂(π_dt dt)) ≤
        C₀ * Real.exp (-κ * (n : ℝ) * dt) *
          Real.sqrt (∫ x, (centeringProj (π_dt dt) ℛ x) ^ 2 ∂(π_dt dt)))
    (hdecay_ρ : ∀ dt, 0 < dt → dt ≤ dt₀ → ∀ n : ℕ,
      Real.sqrt (∫ x, (P_dt dt n (centeringProj (π_dt dt) (ρ dt)) x) ^ 2 ∂(π_dt dt)) ≤
        C₀ * Real.exp (-κ * (n : ℝ) * dt) *
          Real.sqrt (∫ x, (centeringProj (π_dt dt) (ρ dt) x) ^ 2 ∂(π_dt dt))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ dt : ℝ, 0 < dt → dt ≤ dt₀ →
      Summable (fun n : ℕ ↦
        dt * ∫ x, S x * P_dt dt n (discreteGKTildeR (π_dt dt) a dt L R (-ℛ)) x ∂(π_dt dt)) ∧
      |(∑' n : ℕ,
          dt * ∫ x, S x * P_dt dt n (discreteGKTildeR (π_dt dt) a dt L R (-ℛ)) x ∂(π_dt dt)) -
          ∫ x, ℛ x * S x ∂π| ≤ K * dt ^ a := by
  let K : ℝ := C₁ + C₂ + M_S * C₀ * C₃ * ((1 + κ * dt₀) / κ)
  refine ⟨K, by positivity, fun dt hdt hdt_le ↦ ?_⟩
  let μ := π_dt dt
  have : IsProbabilityMeasure μ := hπ_dt dt hdt hdt_le
  let gℛ : E → ℝ := centeringProj μ ℛ
  let gρ : E → ℝ := centeringProj μ (ρ dt)
  let tR : E → ℝ := discreteGKTildeR μ a dt L R (-ℛ)
  have htel := (discreteGK_poisson_telescoping μ (P_dt dt 1) L a dt R ℛ (ρ dt) hL_neg
    (hexp dt hdt hdt_le) (hP_const dt hdt hdt_le) (hinv dt hdt hdt_le)
    ((hℛ_lp dt hdt hdt_le).1.integrable one_le_two) (hℛ_lp dt hdt hdt_le).2
    ((hρ_lp dt hdt hdt_le).1.integrable one_le_two)).2
  have hCS {f : E → ℝ} (hf : MemLp f 2 μ) :
      |∫ x, S x * f x ∂μ| ≤ M_S * Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
    have hS2 := (hS_lp dt hdt hdt_le).1
    have hcs := abs_real_inner_le_norm (hS2.toLp S) (hf.toLp f)
    have hinner : ⟪hS2.toLp S, hf.toLp f⟫_ℝ = ∫ x, S x * f x ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hS2.coeFn_toLp, hf.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm {u : E → ℝ} (hu : MemLp u 2 μ) : ‖hu.toLp u‖ = Real.sqrt (∫ x, (u x) ^ 2 ∂μ) := by
      have hsq : ‖hu.toLp u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hu.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hinner, hnorm hS2, hnorm hf] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hS_lp dt hdt hdt_le).2 (Real.sqrt_nonneg _))
  have hterm_split (n : ℕ) :
      dt * ∫ x, S x * P_dt dt n tR x ∂μ =
        ((∫ x, S x * P_dt dt n gℛ x ∂μ) - ∫ x, S x * P_dt dt (n + 1) gℛ x ∂μ) +
          dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ := by
    have hpt (x : E) : dt * P_dt dt n tR x =
        (P_dt dt n gℛ x - P_dt dt (n + 1) gℛ x) + dt ^ (a + 1) * P_dt dt n gρ x := by
      rw [← hP_smul dt hdt hdt_le n dt tR x,
        show (fun y ↦ dt * tR y) = fun y ↦ (gℛ y - P_dt dt 1 gℛ y) + dt ^ (a + 1) * gρ y from
          funext htel,
        hP_add dt hdt hdt_le, hP_sub dt hdt hdt_le, hP_smul dt hdt hdt_le,
        hP_succ dt hdt hdt_le]
    have hS2 := (hS_lp dt hdt hdt_le).1
    have hi1 : Integrable (fun x ↦ S x * P_dt dt n gℛ x) μ :=
      hS2.integrable_mul (hP_lp dt hdt hdt_le n).1
    have hi2 : Integrable (fun x ↦ S x * P_dt dt (n + 1) gℛ x) μ :=
      hS2.integrable_mul (hP_lp dt hdt hdt_le (n + 1)).1
    have hi3 : Integrable (fun x ↦ S x * P_dt dt n gρ x) μ :=
      hS2.integrable_mul (hP_lp dt hdt hdt_le n).2.1
    rw [← integral_const_mul]
    have hfun : (fun x ↦ dt * (S x * P_dt dt n tR x)) =
        fun x ↦ (S x * P_dt dt n gℛ x - S x * P_dt dt (n + 1) gℛ x) +
          dt ^ (a + 1) * (S x * P_dt dt n gρ x) := by
      ext x
      calc dt * (S x * P_dt dt n tR x) = S x * (dt * P_dt dt n tR x) := by ring
        _ = S x * ((P_dt dt n gℛ x - P_dt dt (n + 1) gℛ x) + dt ^ (a + 1) * P_dt dt n gρ x) := by
            rw [hpt x]
        _ = _ := by ring
    rw [hfun,
      integral_add (f := fun x ↦ S x * P_dt dt n gℛ x - S x * P_dt dt (n + 1) gℛ x)
        (g := fun x ↦ dt ^ (a + 1) * (S x * P_dt dt n gρ x))
        (hi1.sub hi2) (hi3.const_mul _),
      integral_sub hi1 hi2, integral_const_mul]
  let q : ℝ := Real.exp (-κ * dt)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_lt_one hq_nn hq_lt1
  have hq_pow (n : ℕ) : q ^ n = Real.exp (-κ * (n : ℝ) * dt) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hρ_bd (n : ℕ) : |∫ x, S x * P_dt dt n gρ x ∂μ| ≤ M_S * C₀ * C₃ * q ^ n := by
    calc |∫ x, S x * P_dt dt n gρ x ∂μ|
        ≤ M_S * Real.sqrt (∫ x, (P_dt dt n gρ x) ^ 2 ∂μ) := hCS (hP_lp dt hdt hdt_le n).2.1
      _ ≤ M_S * (C₀ * Real.exp (-κ * (n : ℝ) * dt) * Real.sqrt (∫ x, (gρ x) ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left (hdecay_ρ dt hdt hdt_le n) hMS
      _ ≤ M_S * (C₀ * Real.exp (-κ * (n : ℝ) * dt) * C₃) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hρ_lp dt hdt hdt_le).2
              (mul_nonneg hC₀ (Real.exp_pos _).le)) hMS
      _ = M_S * C₀ * C₃ * q ^ n := by rw [hq_pow n]; ring
  have hρ_summable : Summable (fun n : ℕ ↦ dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ dt ^ (a + 1) * (M_S * C₀ * C₃) * q ^ n)
      (hgeom.mul_left _) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hdt _)]
    calc dt ^ (a + 1) * |∫ x, S x * P_dt dt n gρ x ∂μ|
        ≤ dt ^ (a + 1) * (M_S * C₀ * C₃ * q ^ n) :=
          mul_le_mul_of_nonneg_left (hρ_bd n) (pow_nonneg hdt.le _)
      _ = dt ^ (a + 1) * (M_S * C₀ * C₃) * q ^ n := by ring
  have hℛ_zero : Tendsto (fun n : ℕ ↦ ∫ x, S x * P_dt dt n gℛ x ∂μ) atTop (𝓝 0) := by
    let B : ℝ := M_S * C₀ * Real.sqrt (∫ x, (gℛ x) ^ 2 ∂μ)
    have h0 : Tendsto (fun n : ℕ ↦ B * q ^ n) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).const_mul B
    refine squeeze_zero_norm (fun n ↦ ?_) h0
    rw [Real.norm_eq_abs]
    calc |∫ x, S x * P_dt dt n gℛ x ∂μ|
        ≤ M_S * Real.sqrt (∫ x, (P_dt dt n gℛ x) ^ 2 ∂μ) := hCS (hP_lp dt hdt hdt_le n).1
      _ ≤ M_S * (C₀ * Real.exp (-κ * (n : ℝ) * dt) * Real.sqrt (∫ x, (gℛ x) ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left (hdecay_ℛ dt hdt hdt_le n) hMS
      _ = B * q ^ n := by dsimp only [B]; rw [hq_pow n]; ring
  have htel_hasSum : HasSum (fun n : ℕ ↦
      (∫ x, S x * P_dt dt n gℛ x ∂μ) - ∫ x, S x * P_dt dt (n + 1) gℛ x ∂μ)
      (∫ x, S x * gℛ x ∂μ) := by
    have hpart (N : ℕ) : ∑ n ∈ Finset.range N,
        ((∫ x, S x * P_dt dt n gℛ x ∂μ) - ∫ x, S x * P_dt dt (n + 1) gℛ x ∂μ) =
        (∫ x, S x * gℛ x ∂μ) - ∫ x, S x * P_dt dt N gℛ x ∂μ := by
      induction N with
      | zero => simp [hP_zero dt hdt hdt_le]
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have hnorm_sum : Summable (fun n : ℕ ↦
        ‖(∫ x, S x * P_dt dt n gℛ x ∂μ) - ∫ x, S x * P_dt dt (n + 1) gℛ x ∂μ‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((hgeom.mul_left (2 * (M_S * C₀ * Real.sqrt (∫ x, (gℛ x) ^ 2 ∂μ)))))
      have hb_n (k : ℕ) : |∫ x, S x * P_dt dt k gℛ x ∂μ| ≤
          M_S * C₀ * Real.sqrt (∫ x, (gℛ x) ^ 2 ∂μ) * q ^ k := by
        calc |∫ x, S x * P_dt dt k gℛ x ∂μ|
            ≤ M_S * Real.sqrt (∫ x, (P_dt dt k gℛ x) ^ 2 ∂μ) := hCS (hP_lp dt hdt hdt_le k).1
          _ ≤ M_S * (C₀ * Real.exp (-κ * (k : ℝ) * dt) * Real.sqrt (∫ x, (gℛ x) ^ 2 ∂μ)) :=
              mul_le_mul_of_nonneg_left (hdecay_ℛ dt hdt hdt_le k) hMS
          _ = M_S * C₀ * Real.sqrt (∫ x, (gℛ x) ^ 2 ∂μ) * q ^ k := by rw [hq_pow k]; ring
      let A_R : ℝ := M_S * C₀ * Real.sqrt (∫ x, (gℛ x) ^ 2 ∂μ)
      have hAR_nn : 0 ≤ A_R := mul_nonneg (mul_nonneg hMS hC₀) (Real.sqrt_nonneg _)
      have hq1 : q ^ (n + 1) ≤ q ^ n := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq_nn n) hq_lt1.le
      rw [Real.norm_eq_abs]
      calc |(∫ x, S x * P_dt dt n gℛ x ∂μ) - ∫ x, S x * P_dt dt (n + 1) gℛ x ∂μ|
          ≤ |∫ x, S x * P_dt dt n gℛ x ∂μ| + |∫ x, S x * P_dt dt (n + 1) gℛ x ∂μ| := abs_sub _ _
        _ ≤ A_R * q ^ n + A_R * q ^ (n + 1) := add_le_add (hb_n n) (hb_n (n + 1))
        _ ≤ A_R * q ^ n + A_R * q ^ n :=
            add_le_add_right (mul_le_mul_of_nonneg_left hq1 hAR_nn) _
        _ = (2 * A_R) * q ^ n := by ring
    exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum).mpr
      (by simp_rw [hpart]; simpa only [sub_zero] using
        (tendsto_const_nhds (x := ∫ x, S x * gℛ x ∂μ)).sub hℛ_zero)
  have hsum_full : HasSum (fun n : ℕ ↦ dt * ∫ x, S x * P_dt dt n tR x ∂μ)
      ((∫ x, S x * gℛ x ∂μ) + ∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ) := by
    simp_rw [hterm_split]
    exact htel_hasSum.add hρ_summable.hasSum
  refine ⟨hsum_full.summable, ?_⟩
  rw [hsum_full.tsum_eq]
  have hgℛ_eq : ∫ x, S x * gℛ x ∂μ = (∫ x, ℛ x * S x ∂μ) - (∫ x, ℛ x ∂μ) * (∫ x, S x ∂μ) := by
    have h1 : (fun x ↦ S x * gℛ x) = fun x ↦ ℛ x * S x - S x * (∫ z, ℛ z ∂μ) := by
      ext x; dsimp only [gℛ, centeringProj_apply]; ring
    have hi1 : Integrable (fun x ↦ ℛ x * S x) μ :=
      (hℛ_lp dt hdt hdt_le).1.integrable_mul (hS_lp dt hdt hdt_le).1
    have hi2 : Integrable (fun x ↦ S x * ∫ z, ℛ z ∂μ) μ :=
      ((hS_lp dt hdt hdt_le).1.integrable one_le_two).mul_const _
    rw [h1, integral_sub hi1 hi2, integral_mul_const]
    ring
  have hrem_tsum_le :
      |∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ| ≤
        M_S * C₀ * C₃ * ((1 + κ * dt₀) / κ) * dt ^ a := by
    have h1 : |∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ| ≤
        ∑' n : ℕ, |dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hρ_summable.norm
    have h2 : ∑' n : ℕ, |dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ| ≤
        ∑' n : ℕ, dt ^ (a + 1) * (M_S * C₀ * C₃) * q ^ n := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hρ_summable.abs (hgeom.mul_left _)
      rw [abs_mul, abs_of_pos (pow_pos hdt _)]
      calc dt ^ (a + 1) * |∫ x, S x * P_dt dt n gρ x ∂μ|
          ≤ dt ^ (a + 1) * (M_S * C₀ * C₃ * q ^ n) :=
            mul_le_mul_of_nonneg_left (hρ_bd n) (pow_nonneg hdt.le _)
        _ = dt ^ (a + 1) * (M_S * C₀ * C₃) * q ^ n := by ring
    have h3 : ∑' n : ℕ, dt ^ (a + 1) * (M_S * C₀ * C₃) * q ^ n =
        dt ^ a * (M_S * C₀ * C₃) * (dt / (1 - q)) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1, pow_succ]
      ring
    calc |∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ|
        ≤ dt ^ a * (M_S * C₀ * C₃) * (dt / (1 - q)) := h1.trans (h2.trans_eq h3)
      _ ≤ dt ^ a * (M_S * C₀ * C₃) * ((1 + κ * dt₀) / κ) :=
          mul_le_mul_of_nonneg_left (discreteGK_geom_ratio_le hκ hdt hdt_le) (by positivity)
      _ = M_S * C₀ * C₃ * ((1 + κ * dt₀) / κ) * dt ^ a := by ring
  have hdecomp : ((∫ x, S x * gℛ x ∂μ) +
        ∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ) - ∫ x, ℛ x * S x ∂π =
      ((∫ x, ℛ x * S x ∂μ) - ∫ x, ℛ x * S x ∂π) - (∫ x, ℛ x ∂μ) * (∫ x, S x ∂μ) +
        ∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ := by
    rw [hgℛ_eq]; ring
  rw [hdecomp]
  calc |((∫ x, ℛ x * S x ∂μ) - ∫ x, ℛ x * S x ∂π) - (∫ x, ℛ x ∂μ) * (∫ x, S x ∂μ) +
          ∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ|
      ≤ |((∫ x, ℛ x * S x ∂μ) - ∫ x, ℛ x * S x ∂π) - (∫ x, ℛ x ∂μ) * (∫ x, S x ∂μ)| +
          |∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ| := abs_add_le _ _
    _ ≤ (|(∫ x, ℛ x * S x ∂μ) - ∫ x, ℛ x * S x ∂π| + |(∫ x, ℛ x ∂μ) * (∫ x, S x ∂μ)|) +
          |∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ| :=
        add_le_add_left (abs_sub _ _) _
    _ = |(∫ x, ℛ x * S x ∂μ) - ∫ x, ℛ x * S x ∂π| +
          |∫ x, ℛ x ∂μ| * |∫ x, S x ∂μ| +
          |∑' n : ℕ, dt ^ (a + 1) * ∫ x, S x * P_dt dt n gρ x ∂μ| := by rw [abs_mul]
    _ ≤ C₁ * dt ^ a + C₂ * dt ^ a + M_S * C₀ * C₃ * ((1 + κ * dt₀) / κ) * dt ^ a :=
        add_le_add (add_le_add (hbias_RS dt hdt hdt_le) (hbias_mean dt hdt hdt_le)) hrem_tsum_le
    _ = K * dt ^ a := by dsimp only [K]; ring

/-- Specialization of `discreteGKTildeCalR` to a weak-order-2 scheme with $L_2 = \frac{1}{2}
\mathcal{L}_0^2$: $\widetilde{\mathcal{R}}_{\Delta t} = R + \frac{\Delta t}{2} \mathcal{L}_0 R$. -/
theorem discreteGKTildeCalR_order_two_eq {E : Type*} (dt : ℝ)
    (L₀ : (E → ℝ) → E → ℝ) (L : ℕ → (E → ℝ) → E → ℝ) (R L0InvR : E → ℝ)
    (hL2 : ∀ x, L 2 L0InvR x = (1 / 2 : ℝ) * L₀ (L₀ L0InvR) x)
    (hinv : L₀ L0InvR = R) (x : E) :
    discreteGKTildeCalR 2 dt L R L0InvR x = R x + (dt / 2) * L₀ R x := by
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  rw [discreteGKTildeCalR_apply, hIcc, Finset.sum_singleton, hL2 x, hinv]
  norm_num; ring

/-- Weak-order-2 trapezoidal quadrature identity: when
$\widetilde{\mathcal{R}}_{\Delta t} = R + \frac{\Delta t}{2} \mathcal{L}_0 R$ and
$\Delta t\,\mathcal{L}_0 R = (P_{\Delta t} - \mathrm{Id}) R + \Delta t^2 r_{\Delta t}$
with geometrically decaying correlations $\le C_{\mathrm{rem}} e^{-\kappa n \Delta t}$,
the modified discrete Green–Kubo series equals the trapezoidal quadrature
$\Delta t\bigl(\frac{1}{2} c_0 + \sum_{n=1}^{\infty} c_n\bigr)$ up to $O(\Delta t^2)$,
where $c_n = \int S (P_{\Delta t}^n R)\,\mathrm{d}\pi_{\Delta t}$. -/
theorem discrete_greenKubo_trapezoidal_order_two {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (P : ℕ → (E → ℝ) → E → ℝ)
    (L₀ : (E → ℝ) → E → ℝ) (R S rem : E → ℝ) {dt₀ dt C_rem κ : ℝ}
    (hκ : 0 < κ) (hdt : 0 < dt) (hdt_le : dt ≤ dt₀)
    (hP_zero : ∀ g x, P 0 g x = g x)
    (hP_succ : ∀ n g x, P (n + 1) g x = P n (P 1 g) x)
    (hP_add : ∀ n f g x, P n (fun y ↦ f y + g y) x = P n f x + P n g x)
    (hP_smul : ∀ n (c : ℝ) g x, P n (fun y ↦ c * g y) x = c * P n g x)
    (hL0R : ∀ x, dt * L₀ R x = (P 1 R x - R x) + dt ^ 2 * rem x)
    (hS_lp : MemLp S 2 μ)
    (hPR_lp : ∀ n, MemLp (P n R) 2 μ)
    (hPrem_lp : ∀ n, MemLp (P n rem) 2 μ)
    (hR_summable : Summable (fun n : ℕ ↦ ∫ x, S x * P n R x ∂μ))
    (hrem_bd : ∀ n : ℕ, |∫ x, S x * P n rem x ∂μ| ≤ C_rem * Real.exp (-κ * (n : ℝ) * dt)) :
    let tCalR : E → ℝ := fun x ↦ R x + (dt / 2) * L₀ R x
    Summable (fun n : ℕ ↦ dt * ∫ x, S x * P n tCalR x ∂μ) ∧
      |(∑' n : ℕ, dt * ∫ x, S x * P n tCalR x ∂μ) -
          dt * ((1 / 2 : ℝ) * (∫ x, S x * R x ∂μ) +
            ∑' n : ℕ, ∫ x, S x * P (n + 1) R x ∂μ)| ≤
        (1 / 2 : ℝ) * C_rem * ((1 + κ * dt₀) / κ) * dt ^ 2 := by
  intro tCalR
  let q : ℝ := Real.exp (-κ * dt)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_lt_one hq_nn hq_lt1
  have hq_pow (n : ℕ) : q ^ n = Real.exp (-κ * (n : ℝ) * dt) := by
    dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hC_nn : 0 ≤ C_rem := by
    have h0 := hrem_bd 0
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hrem_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * dt ^ 3 * ∫ x, S x * P n rem x ∂μ) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ((1 / 2 : ℝ) * dt ^ 3 * C_rem) * q ^ n)
      (hgeom.mul_left _) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) * dt ^ 3 * |∫ x, S x * P n rem x ∂μ|
        ≤ (1 / 2 : ℝ) * dt ^ 3 * (C_rem * Real.exp (-κ * (n : ℝ) * dt)) :=
          mul_le_mul_of_nonneg_left (hrem_bd n) (by positivity)
      _ = ((1 / 2 : ℝ) * dt ^ 3 * C_rem) * q ^ n := by rw [hq_pow n]; ring
  have hterm (n : ℕ) :
      dt * ∫ x, S x * P n tCalR x ∂μ =
        dt * ((1 / 2 : ℝ) * (∫ x, S x * P n R x ∂μ) +
          (1 / 2 : ℝ) * (∫ x, S x * P (n + 1) R x ∂μ)) +
        (1 / 2 : ℝ) * dt ^ 3 * ∫ x, S x * P n rem x ∂μ := by
    have hpt (x : E) : dt * P n tCalR x =
        dt * ((1 / 2 : ℝ) * P n R x + (1 / 2 : ℝ) * P (n + 1) R x) +
          (1 / 2 : ℝ) * dt ^ 3 * P n rem x := by
      have ht_eq : (fun y ↦ dt * tCalR y) =
          fun y ↦ ((1 / 2 : ℝ) * dt * R y + (1 / 2 : ℝ) * dt * P 1 R y) +
            ((1 / 2 : ℝ) * dt ^ 3) * rem y := by
        ext y; dsimp only [tCalR]
        have h1 : (dt / 2) * (dt * L₀ R y) =
            (dt / 2) * ((P 1 R y - R y) + dt ^ 2 * rem y) := by rw [hL0R y]
        linarith
      rw [← hP_smul n dt tCalR x, ht_eq, hP_add, hP_add, hP_smul, hP_smul, hP_smul, hP_succ]
      ring
    have hiR : Integrable (fun x ↦ S x * P n R x) μ := hS_lp.integrable_mul (hPR_lp n)
    have hiR1 : Integrable (fun x ↦ S x * P (n + 1) R x) μ :=
      hS_lp.integrable_mul (hPR_lp (n + 1))
    have hirem : Integrable (fun x ↦ S x * P n rem x) μ := hS_lp.integrable_mul (hPrem_lp n)
    rw [← integral_const_mul]
    have hfun : (fun x ↦ dt * (S x * P n tCalR x)) =
        fun x ↦ ((dt * (1 / 2 : ℝ)) * (S x * P n R x) +
          (dt * (1 / 2 : ℝ)) * (S x * P (n + 1) R x)) +
          ((1 / 2 : ℝ) * dt ^ 3) * (S x * P n rem x) := by
      ext x
      calc dt * (S x * P n tCalR x) = S x * (dt * P n tCalR x) := by ring
        _ = S x * (dt * ((1 / 2 : ℝ) * P n R x + (1 / 2 : ℝ) * P (n + 1) R x) +
              (1 / 2 : ℝ) * dt ^ 3 * P n rem x) := by rw [hpt x]
        _ = _ := by ring
    rw [hfun,
      integral_add (f := fun x ↦ (dt * (1 / 2 : ℝ)) * (S x * P n R x) +
          (dt * (1 / 2 : ℝ)) * (S x * P (n + 1) R x))
        (g := fun x ↦ ((1 / 2 : ℝ) * dt ^ 3) * (S x * P n rem x))
        ((hiR.const_mul _).add (hiR1.const_mul _)) (hirem.const_mul _),
      integral_add (f := fun x ↦ (dt * (1 / 2 : ℝ)) * (S x * P n R x))
        (g := fun x ↦ (dt * (1 / 2 : ℝ)) * (S x * P (n + 1) R x))
        (hiR.const_mul _) (hiR1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hR_shift : Summable (fun n : ℕ ↦ ∫ x, S x * P (n + 1) R x ∂μ) :=
    (summable_nat_add_iff 1).mpr hR_summable
  have htrap_sum : Summable (fun n : ℕ ↦
      dt * ((1 / 2 : ℝ) * (∫ x, S x * P n R x ∂μ) +
        (1 / 2 : ℝ) * (∫ x, S x * P (n + 1) R x ∂μ))) :=
    ((hR_summable.mul_left _).add (hR_shift.mul_left _)).mul_left dt
  have hfull_sum : Summable (fun n : ℕ ↦ dt * ∫ x, S x * P n tCalR x ∂μ) := by
    simp_rw [hterm]; exact htrap_sum.add hrem_sum
  refine ⟨hfull_sum, ?_⟩
  have htsum_eq : ∑' n : ℕ, dt * ∫ x, S x * P n tCalR x ∂μ =
      dt * ((1 / 2 : ℝ) * (∫ x, S x * R x ∂μ) +
        ∑' n : ℕ, ∫ x, S x * P (n + 1) R x ∂μ) +
      ∑' n : ℕ, (1 / 2 : ℝ) * dt ^ 3 * ∫ x, S x * P n rem x ∂μ := by
    simp_rw [hterm]
    rw [htrap_sum.tsum_add hrem_sum]
    congr 1
    rw [tsum_mul_left, (hR_summable.mul_left _).tsum_add (hR_shift.mul_left _),
      tsum_mul_left, tsum_mul_left, hR_summable.tsum_eq_zero_add,
      show (fun x ↦ S x * P 0 R x) = fun x ↦ S x * R x from by ext x; rw [hP_zero]]
    ring
  rw [htsum_eq, add_sub_cancel_left]
  calc |∑' n : ℕ, (1 / 2 : ℝ) * dt ^ 3 * ∫ x, S x * P n rem x ∂μ|
      ≤ ∑' n : ℕ, |(1 / 2 : ℝ) * dt ^ 3 * ∫ x, S x * P n rem x ∂μ| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hrem_sum.norm
    _ ≤ ∑' n : ℕ, ((1 / 2 : ℝ) * dt ^ 3 * C_rem) * q ^ n := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hrem_sum.abs (hgeom.mul_left _)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (1 / 2 : ℝ) * dt ^ 3 * |∫ x, S x * P n rem x ∂μ|
            ≤ (1 / 2 : ℝ) * dt ^ 3 * (C_rem * Real.exp (-κ * (n : ℝ) * dt)) :=
              mul_le_mul_of_nonneg_left (hrem_bd n) (by positivity)
          _ = ((1 / 2 : ℝ) * dt ^ 3 * C_rem) * q ^ n := by rw [hq_pow n]; ring
    _ = ((1 / 2 : ℝ) * C_rem * dt ^ 2) * (dt / (1 - q)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]; ring
    _ ≤ ((1 / 2 : ℝ) * C_rem * dt ^ 2) * ((1 + κ * dt₀) / κ) :=
        mul_le_mul_of_nonneg_left (discreteGK_geom_ratio_le hκ hdt hdt_le) (by positivity)
    _ = (1 / 2 : ℝ) * C_rem * ((1 + κ * dt₀) / κ) * dt ^ 2 := by ring

end DiscreteGreenKuboBias

/-! ### 2. Control Variates for Green–Kubo -/

section ControlVariates

/-- Dual Poisson inner-product identity:
if $-\mathcal{L}_0 \mathcal{R} = R$ and $-\mathcal{L}_0^\star \mathcal{S}^\star = S$ with
$\langle \mathcal{L}_0 \mathcal{R}, \mathcal{S}^\star \rangle_{L^2(\pi)} =
\langle \mathcal{R}, \mathcal{L}_0^\star \mathcal{S}^\star \rangle_{L^2(\pi)}$, then
$\langle \mathcal{R}, S \rangle_{L^2(\pi)} = \langle R, \mathcal{S}^\star \rangle_{L^2(\pi)}$. -/
theorem greenKubo_dual_poisson_eq {E : Type*} [MeasurableSpace E] (π : Measure E)
    {L₀ L₀Star : (E → ℝ) → E → ℝ} {R S ℛ 𝒮star : E → ℝ}
    (hpoisson_R : ∀ x, -L₀ ℛ x = R x)
    (hpoisson_S : ∀ x, -L₀Star 𝒮star x = S x)
    (hadj : ∫ x, L₀ ℛ x * 𝒮star x ∂π = ∫ x, ℛ x * L₀Star 𝒮star x ∂π) :
    ∫ x, ℛ x * S x ∂π = ∫ x, R x * 𝒮star x ∂π := by
  have h1 : (fun x ↦ ℛ x * S x) = fun x ↦ -(ℛ x * L₀Star 𝒮star x) := by
    ext x; rw [← hpoisson_S x]; ring
  have h2 : (fun x ↦ R x * 𝒮star x) = fun x ↦ -(L₀ ℛ x * 𝒮star x) := by
    ext x; rw [← hpoisson_R x]; ring
  rw [h1, h2, integral_neg, integral_neg, hadj]

/-- Semigroup-resolvent form of the dual Green–Kubo identity on $L^2_0(\pi)$:
if $\langle T_0(t) r, s \rangle = \langle r, T_0^\star(t) s \rangle$ for all $t > 0$, then
$\langle -(\mathcal{L}_0)^{-1} r, s \rangle = \langle r, -(\mathcal{L}_0^\star)^{-1} s \rangle$. -/
theorem greenKubo_dual_resolvent_eq {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsFiniteMeasure π]
    (T₀ T₀Star : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C C' : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    (hbStar : T₀Star.HasGrowthBound (-κ) C')
    (r s : zeroMeanL2 π)
    (hadj : ∀ t : ℝ, 0 < t →
      ⟪(s : Lp ℝ 2 π), ((T₀.realOperator t r : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ =
        ⟪(r : Lp ℝ 2 π), ((T₀Star.realOperator t s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) :
    ⟪((-generatorInverse T₀ hκ hb r : zeroMeanL2 π) : Lp ℝ 2 π), (s : Lp ℝ 2 π)⟫_ℝ =
      ⟪(r : Lp ℝ 2 π),
        ((-generatorInverse T₀Star hκ hbStar s : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by
  have h1 := (greenKubo_semigroup_eq_resolvent π T₀ hκ hb (s : Lp ℝ 2 π) r).2.2.1
  have h2 := (greenKubo_semigroup_eq_resolvent π T₀Star hκ hbStar (r : Lp ℝ 2 π) s).2.2.1
  have hinv1 : (-generatorInverse T₀ hκ hb r : zeroMeanL2 π) =
      T₀.resolvent hb 0 (neg_lt_zero.mpr hκ) r := by
    rw [generatorInverse_apply_eq_neg_integral, neg_neg, T₀.resolvent_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  have hinv2 : (-generatorInverse T₀Star hκ hbStar s : zeroMeanL2 π) =
      T₀Star.resolvent hbStar 0 (neg_lt_zero.mpr hκ) s := by
    rw [generatorInverse_apply_eq_neg_integral, neg_neg, T₀Star.resolvent_apply]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [real_inner_comm, hinv1, ← h1, hinv2, ← h2]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hadj t ht

/-- Empirical Monte Carlo estimator $\frac{1}{J} \sum_{j=1}^J f(X^j) g(X^j)$ for the static inner
product $\langle f, g \rangle_{L^2(\pi)}$. -/
noncomputable def mcInnerEst {E : Type*} (J : ℕ) (f g : E → ℝ) (X : Fin J → E) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j : Fin J, f (X j) * g (X j)

lemma mcInnerEst_def {E : Type*} (J : ℕ) (f g : E → ℝ) :
    mcInnerEst J f g = fun X ↦ (J : ℝ)⁻¹ * ∑ j : Fin J, f (X j) * g (X j) := by
  ext X; rw [mcInnerEst]

@[simp, grind =]
lemma mcInnerEst_apply {E : Type*} (J : ℕ) (f g : E → ℝ) (X : Fin J → E) :
    mcInnerEst J f g X = (J : ℝ)⁻¹ * ∑ j : Fin J, f (X j) * g (X j) := by
  rw [mcInnerEst]

/-- Unbiasedness of the static Monte Carlo inner-product estimator `mcInnerEst` across $J > 0$
identically distributed samples from $\pi$. -/
theorem mcInnerEst_unbiased {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    {π : Measure E} {P : Measure Ω} {J : ℕ} (hJ : 0 < J)
    {f g : E → ℝ} (hf : MemLp f 2 π) (hg : MemLp g 2 π)
    {X : Fin J → Ω → E} (hlaw : ∀ j : Fin J, HasLaw (X j) π P) :
    Integrable (fun ω ↦ mcInnerEst J f g (fun j ↦ X j ω)) P ∧
      ∫ ω, mcInnerEst J f g (fun j ↦ X j ω) ∂P = ∫ x, f x * g x ∂π := by
  have hfg_int : Integrable (fun x ↦ f x * g x) π := hf.integrable_mul hg
  have hj_int (j : Fin J) : Integrable (fun ω ↦ f (X j ω) * g (X j ω)) P :=
    ((hlaw j).memLp_comp hf).integrable_mul ((hlaw j).memLp_comp hg)
  have hj_eq (j : Fin J) : ∫ ω, f (X j ω) * g (X j ω) ∂P = ∫ x, f x * g x ∂π :=
    (hlaw j).integral_comp (f := fun x ↦ f x * g x) hfg_int.aestronglyMeasurable
  have hest_int : Integrable (fun ω ↦ mcInnerEst J f g (fun j ↦ X j ω)) P := by
    simp_rw [mcInnerEst_apply]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ hj_int j).const_mul (J : ℝ)⁻¹
  refine ⟨hest_int, ?_⟩
  simp_rw [mcInnerEst_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hj_int j]
  simp_rw [hj_eq]
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hJ_ne]

/-- Exact $O(1/J)$ variance formula for `mcInnerEst` over $J > 0$ pairwise independent samples
from $\pi$. -/
theorem mcInnerEst_variance {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    {π : Measure E} {P : Measure Ω} [IsProbabilityMeasure P] {J : ℕ} (hJ : 0 < J)
    {f g : E → ℝ} (hfg_lp : MemLp (fun x ↦ f x * g x) 2 π)
    {X : Fin J → Ω → E} (hlaw : ∀ j : Fin J, HasLaw (X j) π P)
    (hind : Set.Pairwise (Set.univ : Set (Fin J)) fun i j ↦
      (fun ω ↦ f (X i ω) * g (X i ω)) ⟂ᵢ[P] (fun ω ↦ f (X j ω) * g (X j ω))) :
    variance (fun ω ↦ mcInnerEst J f g (fun j ↦ X j ω)) P =
      (J : ℝ)⁻¹ * variance (fun x ↦ f x * g x) π := by
  let Z (j : Fin J) (ω : Ω) : ℝ := f (X j ω) * g (X j ω)
  have hZ_lp (j : Fin J) : MemLp (Z j) 2 P := (hlaw j).memLp_comp hfg_lp
  have hZ_var (j : Fin J) : variance (Z j) P = variance (fun x ↦ f x * g x) π := by
    have : IsProbabilityMeasure π := by
      rw [← (hlaw j).map_eq]
      exact (Measure.isProbabilityMeasure_map_iff (hlaw j).aemeasurable).mpr inferInstance
    rw [variance_eq_sub (hZ_lp j), variance_eq_sub hfg_lp]
    have h2 : ∫ ω, (Z j ω) ^ 2 ∂P = ∫ x, (f x * g x) ^ 2 ∂π :=
      (hlaw j).integral_comp (f := fun x ↦ (f x * g x) ^ 2) (hfg_lp.aestronglyMeasurable.pow 2)
    have h1 : ∫ ω, Z j ω ∂P = ∫ x, f x * g x ∂π :=
      (hlaw j).integral_comp (f := fun x ↦ f x * g x) hfg_lp.aestronglyMeasurable
    dsimp only [Pi.pow_apply] at h2 ⊢
    rw [h2, h1]
  have hest_fn : (fun ω ↦ mcInnerEst J f g (fun j ↦ X j ω)) = (J : ℝ)⁻¹ • ∑ j : Fin J, Z j := by
    ext ω; simp [mcInnerEst_apply, Z, Finset.sum_apply, smul_eq_mul]
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  rw [hest_fn, variance_smul,
    IndepFun.variance_sum (fun j _ ↦ hZ_lp j)
      (fun i _ j _ hij ↦ hind (Set.mem_univ i) (Set.mem_univ j) hij)]
  simp_rw [hZ_var]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hJ_ne]

/-- Exact three-term bilinear control-variate decomposition of the Green–Kubo transport
coefficient: for approximate solutions $\mathfrak{R}$ and $\mathfrak{S}^\star$ to the primal and
adjoint Poisson equations $-\mathcal{L}_0 \mathcal{R} = R$ and
$-\mathcal{L}_0^\star \mathcal{S}^\star = S$,
$$\langle \mathcal{R}, S \rangle_{L^2(\pi)} =
\langle \mathfrak{R}, S \rangle_{L^2(\pi)} +
\langle R + \mathcal{L}_0 \mathfrak{R}, \mathfrak{S}^\star \rangle_{L^2(\pi)} +
\langle -\mathcal{L}_0^{-1}(R + \mathcal{L}_0 \mathfrak{R}),
S + \mathcal{L}_0^\star \mathfrak{S}^\star \rangle_{L^2(\pi)}.$$ -/
theorem greenKubo_controlVariate_identity {E : Type*} [MeasurableSpace E] (π : Measure E)
    {L₀ L₀Star L₀Inv : (E → ℝ) → E → ℝ}
    {R S ℛ frakR frakSstar : E → ℝ}
    (hℛ_S : Integrable (fun x ↦ ℛ x * S x) π)
    (hfrakR_S : Integrable (fun x ↦ frakR x * S x) π)
    (hdiff_Lstar : Integrable (fun x ↦ (ℛ x - frakR x) * L₀Star frakSstar x) π)
    (hpoisson_R : ∀ x, -L₀ ℛ x = R x)
    (hL₀_sub : ∀ x, L₀ (fun y ↦ ℛ y - frakR y) x = L₀ ℛ x - L₀ frakR x)
    (hadj : ∫ x, L₀ (fun y ↦ ℛ y - frakR y) x * frakSstar x ∂π =
      ∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π)
    (hinv_res : ∀ x, -L₀Inv (fun y ↦ R y + L₀ frakR y) x = ℛ x - frakR x) :
    ∫ x, ℛ x * S x ∂π =
      (∫ x, frakR x * S x ∂π) +
        (∫ x, (R x + L₀ frakR x) * frakSstar x ∂π) +
        ∫ x, (-L₀Inv (fun y ↦ R y + L₀ frakR y) x) * (S x + L₀Star frakSstar x) ∂π := by
  have hres_eq (x : E) : R x + L₀ frakR x = -L₀ (fun y ↦ ℛ y - frakR y) x := by
    rw [hL₀_sub x]; linarith [hpoisson_R x]
  have hmid : ∫ x, (R x + L₀ frakR x) * frakSstar x ∂π =
      -∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π := by
    have hfun : (fun x ↦ (R x + L₀ frakR x) * frakSstar x) =
        fun x ↦ -(L₀ (fun y ↦ ℛ y - frakR y) x * frakSstar x) := by
      ext x; rw [hres_eq x]; ring
    rw [hfun, integral_neg, hadj]
  have hdiff_S : Integrable (fun x ↦ (ℛ x - frakR x) * S x) π :=
    (hℛ_S.sub hfrakR_S).congr (.of_forall fun x ↦ by rw [Pi.sub_apply]; ring)
  have hthird : ∫ x, (-L₀Inv (fun y ↦ R y + L₀ frakR y) x) * (S x + L₀Star frakSstar x) ∂π =
      (∫ x, ℛ x * S x ∂π - ∫ x, frakR x * S x ∂π) +
        ∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π := by
    have hfun : (fun x ↦ (-L₀Inv (fun y ↦ R y + L₀ frakR y) x) * (S x + L₀Star frakSstar x)) =
        fun x ↦ (ℛ x - frakR x) * S x + (ℛ x - frakR x) * L₀Star frakSstar x := by
      ext x; rw [hinv_res x]; ring
    have hsub_eq : ∫ x, (ℛ x - frakR x) * S x ∂π =
        ∫ x, ℛ x * S x ∂π - ∫ x, frakR x * S x ∂π := by
      rw [← integral_sub hℛ_S hfrakR_S]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    rw [hfun, integral_add hdiff_S hdiff_Lstar, hsub_eq]
  rw [hmid, hthird]
  ring

/-- Control-variate Green–Kubo estimator $\widehat{\alpha}_{K,T}^{\mathrm{cv}}$ combining the two
static $L^2(\pi)$ inner products with the $K$-trajectory correlation estimator of the primal and
dual Poisson residuals $R + \mathcal{L}_0 \mathfrak{R}$ and
$S + \mathcal{L}_0^\star \mathfrak{S}^\star$. -/
noncomputable def gkCvEstimator {E : Type*} [MeasurableSpace E] (π : Measure E)
    (K : ℕ) (T : ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ) (R S frakR frakSstar : E → ℝ)
    (x : Fin K → ℝ → E) : ℝ :=
  (∫ y, frakR y * S y ∂π) +
    (∫ y, (R y + L₀ frakR y) * frakSstar y ∂π) +
    gkEstimator K T (fun y ↦ R y + L₀ frakR y) (fun y ↦ S y + L₀Star frakSstar y) x

lemma gkCvEstimator_def {E : Type*} [MeasurableSpace E] (π : Measure E)
    (K : ℕ) (T : ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ) (R S frakR frakSstar : E → ℝ) :
    gkCvEstimator π K T L₀ L₀Star R S frakR frakSstar = fun x ↦
      (∫ y, frakR y * S y ∂π) +
        (∫ y, (R y + L₀ frakR y) * frakSstar y ∂π) +
        gkEstimator K T (fun y ↦ R y + L₀ frakR y) (fun y ↦ S y + L₀Star frakSstar y) x := by
  ext x; rw [gkCvEstimator]

@[simp, grind =]
lemma gkCvEstimator_apply {E : Type*} [MeasurableSpace E] (π : Measure E)
    (K : ℕ) (T : ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ) (R S frakR frakSstar : E → ℝ)
    (x : Fin K → ℝ → E) :
    gkCvEstimator π K T L₀ L₀Star R S frakR frakSstar x =
      (∫ y, frakR y * S y ∂π) +
        (∫ y, (R y + L₀ frakR y) * frakSstar y ∂π) +
        gkEstimator K T (fun y ↦ R y + L₀ frakR y) (fun y ↦ S y + L₀Star frakSstar y) x := by
  rw [gkCvEstimator]

/-- Exponential truncation bias bound for the control-variate estimator `gkCvEstimator`,
proportional to the residual norms $\|R + \mathcal{L}_0 \mathfrak{R}\|_{L^2(\pi)}$ and
$\|S + \mathcal{L}_0^\star \mathfrak{S}^\star\|_{L^2(\pi)}$. -/
theorem gkCvEstimator_truncation_bias_le {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (π : Measure E) [IsFiniteMeasure π] (P : Measure Ω) [IsProbabilityMeasure P]
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    (r_res s_res : zeroMeanL2 π) {K : ℕ} (hK : 0 < K) {T : ℝ} (hT : 0 ≤ T)
    (L₀ L₀Star L₀Inv : (E → ℝ) → E → ℝ)
    (R S ℛ frakR frakSstar : E → ℝ) (X : Fin K → ℝ → Ω → E)
    (hℛ_S : Integrable (fun x ↦ ℛ x * S x) π)
    (hfrakR_S : Integrable (fun x ↦ frakR x * S x) π)
    (hdiff_Lstar : Integrable (fun x ↦ (ℛ x - frakR x) * L₀Star frakSstar x) π)
    (hpoisson_R : ∀ x, -L₀ ℛ x = R x)
    (hL₀_sub : ∀ x, L₀ (fun y ↦ ℛ y - frakR y) x = L₀ ℛ x - L₀ frakR x)
    (hadj : ∫ x, L₀ (fun y ↦ ℛ y - frakR y) x * frakSstar x ∂π =
      ∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π)
    (hinv_res : ∀ x, -L₀Inv (fun y ↦ R y + L₀ frakR y) x = ℛ x - frakR x)
    (hres_inner :
      ⟪(s_res : Lp ℝ 2 π),
        ((-generatorInverse T₀ hκ hb r_res : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ =
        ∫ x, (-L₀Inv (fun y ↦ R y + L₀ frakR y) x) * (S x + L₀Star frakSstar x) ∂π)
    (hint : ∀ k : Fin K,
      Integrable (fun p : ℝ × Ω ↦
        (R (X k p.1 p.2) + L₀ frakR (X k p.1 p.2)) *
          (S (X k 0 p.2) + L₀Star frakSstar (X k 0 p.2)))
        ((volume.restrict (Set.Ioc 0 T)).prod P))
    (hcorr : ∀ k : Fin K, ∀ t ∈ Set.Ioc 0 T,
      ∫ ω, (R (X k t ω) + L₀ frakR (X k t ω)) *
          (S (X k 0 ω) + L₀Star frakSstar (X k 0 ω)) ∂P =
        ⟪(s_res : Lp ℝ 2 π), ((T₀.realOperator t r_res : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) :
    |(∫ ω, gkCvEstimator π K T L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω) ∂P) -
        ∫ x, ℛ x * S x ∂π| ≤
      (C / κ) * ‖(r_res : Lp ℝ 2 π)‖ * ‖(s_res : Lp ℝ 2 π)‖ * Real.exp (-κ * T) := by
  let R_res : E → ℝ := fun y ↦ R y + L₀ frakR y
  let S_res : E → ℝ := fun y ↦ S y + L₀Star frakSstar y
  let c_det : ℝ := (∫ y, frakR y * S y ∂π) + ∫ y, R_res y * frakSstar y ∂π
  have hgk_int := (gkEstimator_expectation_eq π P T₀ r_res s_res hK hT R_res S_res X hint hcorr).1
  have hexp_cv : ∫ ω, gkCvEstimator π K T L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω) ∂P =
      c_det + ∫ ω, gkEstimator K T R_res S_res (fun k t ↦ X k t ω) ∂P := by
    simp_rw [gkCvEstimator_apply]
    change ∫ ω, (c_det + gkEstimator K T R_res S_res (fun k t ↦ X k t ω)) ∂P = _
    rw [integral_add (integrable_const c_det) hgk_int, integral_const, probReal_univ, one_smul]
  have hcv_id := greenKubo_controlVariate_identity π hℛ_S hfrakR_S hdiff_Lstar hpoisson_R hL₀_sub
    hadj hinv_res
  rw [hexp_cv, hcv_id, ← hres_inner]
  have hcancel : (c_det + ∫ ω, gkEstimator K T R_res S_res (fun k t ↦ X k t ω) ∂P) -
      (c_det + ⟪(s_res : Lp ℝ 2 π),
        ((-generatorInverse T₀ hκ hb r_res : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ) =
      (∫ ω, gkEstimator K T R_res S_res (fun k t ↦ X k t ω) ∂P) -
        ⟪(s_res : Lp ℝ 2 π),
          ((-generatorInverse T₀ hκ hb r_res : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ := by ring
  dsimp only [c_det, R_res, S_res] at hcancel ⊢
  rw [hcancel]
  exact gkEstimator_truncation_bias_le π P T₀ hκ hb r_res s_res hK hT R_res S_res X hint hcorr

/-- Asymptotic variance scaling of the control-variate estimator `gkCvEstimator`:
$$\lim_{T \to +\infty} \frac{1}{T}\,\mathrm{Var}(\widehat{\alpha}_{K,T}^{\mathrm{cv}}) =
\frac{2}{K}\,\|S + \mathcal{L}_0^\star \mathfrak{S}^\star\|_{L^2(\pi)}^2
\langle r_{\mathrm{res}}, -\mathcal{L}_0^{-1} r_{\mathrm{res}} \rangle_{L^2(\pi)}.$$ -/
theorem gkCvEstimator_var_limit {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {K : ℕ} (hK : 0 < K)
    {ℱ : Fin K → Filtration ℝ≥0 mΩ} {W : Fin K → Fin m → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k j, IsFilteredPreBrownianReal (ℱ k) (W k j) P}
    (hW_cont : ∀ k j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k j t ω))
    (hW_orth : ∀ k, IsCrossOrthogonalBrownian (ℱ k) (W k) P (hW k))
    {X : Fin K → ℝ≥0 → Ω → Fin d → ℝ} {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]
    (hlaw : ∀ k t, HasLaw (X k t) π P)
    (hX0_meas : ∀ k, Measurable[ℱ k 0] (X k 0))
    {b : (Fin d → ℝ) → Fin d → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {L₀Star : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ}
    {R S ℛ_res frakR frakSstar : (Fin d → ℝ) → ℝ}
    (hSres_meas : Measurable (fun x ↦ S x + L₀Star frakSstar x))
    (hRres_lp : MemLp (fun x ↦ R x +
      multivariateDiffusionGenerator b (nemdDiffusionCov σ) frakR x) 2 π)
    (hSres_lp4 : MemLp (fun x ↦ S x + L₀Star frakSstar x) 4 π)
    (hℛres_lp4 : MemLp ℛ_res 4 π)
    (hΓres_lp : MemLp (gkCarreDuChamp σ ℛ_res) 2 π)
    (hpoisson_res : ∀ x,
      -multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ_res x =
        R x + multivariateDiffusionGenerator b (nemdDiffusionCov σ) frakR x)
    (hℛres_ito : ∀ k : Fin K,
      IsMultiItoProcess (ℱ k) (W k) P (hW k) (fun s ω ↦ ℛ_res (X k s ω))
        (fun ω ↦ ℛ_res (X k 0 ω))
        (fun s ω ↦ multivariateDiffusionGenerator b (nemdDiffusionCov σ) ℛ_res (X k s ω))
        (fun j s ω ↦ ((σ (X k s ω))ᵀ.mulVec (nemdGrad ℛ_res (X k s ω))) j))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (zeroMeanL2 π))
    {κ C : ℝ} (hκ : 0 < κ) (hb : T₀.HasGrowthBound (-κ) C)
    (r_res : zeroMeanL2 π)
    (hr_ae : ((r_res : Lp ℝ 2 π) : (Fin d → ℝ) → ℝ) =ᵐ[π]
      fun x ↦ R x + multivariateDiffusionGenerator b (nemdDiffusionCov σ) frakR x)
    (hℛ_ae : (((-generatorInverse T₀ hκ hb r_res : zeroMeanL2 π) : Lp ℝ 2 π) :
      (Fin d → ℝ) → ℝ) =ᵐ[π] ℛ_res)
    (s2_lp : Lp ℝ 2 π) (γ_c : zeroMeanL2 π)
    (hcorr_Γ : ∀ k : Fin K, ∀ t : ℝ, 0 ≤ t →
      ∫ ω, (S (X k 0 ω) + L₀Star frakSstar (X k 0 ω)) ^ 2 *
          centeringProj π (gkCarreDuChamp σ ℛ_res) (X k t.toNNReal ω) ∂P =
        ⟪s2_lp, ((T₀.realOperator t γ_c : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)
    (hind : ∀ T : ℝ, 0 < T → Set.Pairwise (Set.univ : Set (Fin K)) fun i j ↦
      (fun ω ↦ ∫ t in (0 : ℝ)..T,
        (R (X i t.toNNReal ω) +
          multivariateDiffusionGenerator b (nemdDiffusionCov σ) frakR (X i t.toNNReal ω)) *
          (S (X i 0 ω) + L₀Star frakSstar (X i 0 ω))) ⟂ᵢ[P]
      (fun ω ↦ ∫ t in (0 : ℝ)..T,
        (R (X j t.toNNReal ω) +
          multivariateDiffusionGenerator b (nemdDiffusionCov σ) frakR (X j t.toNNReal ω)) *
          (S (X j 0 ω) + L₀Star frakSstar (X j 0 ω)))) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * variance (fun ω ↦
          gkCvEstimator π K T (multivariateDiffusionGenerator b (nemdDiffusionCov σ)) L₀Star
            R S frakR frakSstar (fun k t ↦ X k t.toNNReal ω)) P)
      atTop (𝓝 ((2 / (K : ℝ)) * (∫ x, (S x + L₀Star frakSstar x) ^ 2 ∂π) *
        ⟪(r_res : Lp ℝ 2 π),
          ((-generatorInverse T₀ hκ hb r_res : zeroMeanL2 π) : Lp ℝ 2 π)⟫_ℝ)) := by
  let L₀ := multivariateDiffusionGenerator b (nemdDiffusionCov σ)
  let R_res : (Fin d → ℝ) → ℝ := fun x ↦ R x + L₀ frakR x
  let S_res : (Fin d → ℝ) → ℝ := fun x ↦ S x + L₀Star frakSstar x
  let c_det : ℝ := (∫ y, frakR y * S y ∂π) + ∫ y, R_res y * frakSstar y ∂π
  have hbase := gk_estimator_var_limit hK hW_cont hW_orth hlaw hX0_meas hSres_meas hRres_lp
    hSres_lp4 hℛres_lp4 hΓres_lp hpoisson_res hℛres_ito T₀ hκ hb r_res hr_ae hℛ_ae s2_lp γ_c
    hcorr_Γ hind
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hfn : (fun ω ↦ gkCvEstimator π K T L₀ L₀Star R S frakR frakSstar
        (fun k t ↦ X k t.toNNReal ω)) =
      fun ω ↦ gkEstimator K T R_res S_res (fun k t ↦ X k t.toNNReal ω) + c_det := by
    ext ω; simp only [gkCvEstimator_apply, c_det, R_res, S_res, L₀]; ring
  have hmeas_gk : AEStronglyMeasurable
      (fun ω ↦ gkEstimator K T R_res S_res (fun k t ↦ X k t.toNNReal ω)) P :=
    (gkEstimator_memLp_two hW_cont hlaw hX0_meas hSres_meas hSres_lp4 hℛres_lp4 hΓres_lp
      hpoisson_res hℛres_ito hT).aestronglyMeasurable
  rw [hfn, variance_add_const hmeas_gk]

/-- Exact-Poisson zero-variance optimality of `gkCvEstimator`:
if either $\mathfrak{R} = \mathcal{R}$ (so $R + \mathcal{L}_0 \mathfrak{R} = 0$) or
$\mathfrak{S}^\star$ solves $-\mathcal{L}_0^\star \mathfrak{S}^\star = S$ (so
$S + \mathcal{L}_0^\star \mathfrak{S}^\star = 0$), then `gkCvEstimator` is pathwise constant equal
to $\alpha = \int \mathcal{R} S\,\mathrm{d}\pi$ and has zero variance for every $K$ and $T$. -/
theorem gkCvEstimator_exact_zero_variance {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    (π : Measure E) (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ℕ) (T : ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ)
    {R S ℛ frakR frakSstar : E → ℝ} (X : Fin K → ℝ → Ω → E)
    (hℛ_S : Integrable (fun x ↦ ℛ x * S x) π)
    (hfrakR_S : Integrable (fun x ↦ frakR x * S x) π)
    (hpoisson_R : ∀ x, -L₀ ℛ x = R x)
    (hL₀_sub : ∀ x, L₀ (fun y ↦ ℛ y - frakR y) x = L₀ ℛ x - L₀ frakR x)
    (hadj : ∫ x, L₀ (fun y ↦ ℛ y - frakR y) x * frakSstar x ∂π =
      ∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π)
    (hexact : frakR = ℛ ∨ (∀ x, S x + L₀Star frakSstar x = 0)) :
    (∀ ω, gkCvEstimator π K T L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω) =
      ∫ x, ℛ x * S x ∂π) ∧
    variance (fun ω ↦ gkCvEstimator π K T L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω)) P =
      0 := by
  have hval : ∀ ω, gkCvEstimator π K T L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω) =
      ∫ x, ℛ x * S x ∂π := by
    intro ω
    rw [gkCvEstimator_apply]
    rcases hexact with hR_eq | hS0
    · subst hR_eq
      have hR0 (y : E) : R y + L₀ frakR y = 0 := by linarith [hpoisson_R y]
      simp [gkEstimator_apply, hR0]
    · have hgk0 : gkEstimator K T (fun y ↦ R y + L₀ frakR y)
          (fun y ↦ S y + L₀Star frakSstar y) (fun k t ↦ X k t ω) = 0 := by
        simp [gkEstimator_apply, hS0]
      have hres_eq (x : E) : R x + L₀ frakR x = -L₀ (fun y ↦ ℛ y - frakR y) x := by
        rw [hL₀_sub x]; linarith [hpoisson_R x]
      have hmid : ∫ x, (R x + L₀ frakR x) * frakSstar x ∂π =
          -∫ x, (ℛ x - frakR x) * L₀Star frakSstar x ∂π := by
        have hfun : (fun x ↦ (R x + L₀ frakR x) * frakSstar x) =
            fun x ↦ -(L₀ (fun y ↦ ℛ y - frakR y) x * frakSstar x) := by
          ext x; rw [hres_eq x]; ring
        rw [hfun, integral_neg, hadj]
      have hL_eq_S : (fun x ↦ (ℛ x - frakR x) * L₀Star frakSstar x) =
          fun x ↦ -((ℛ x - frakR x) * S x) := by
        ext x; have hx : L₀Star frakSstar x = -S x := by linarith [hS0 x]
        rw [hx]; ring
      have hsub_eq : ∫ x, (ℛ x - frakR x) * S x ∂π =
          ∫ x, ℛ x * S x ∂π - ∫ x, frakR x * S x ∂π := by
        rw [← integral_sub hℛ_S hfrakR_S]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
      rw [hgk0, add_zero, hmid, hL_eq_S, integral_neg, neg_neg, hsub_eq]
      ring
  refine ⟨hval, ?_⟩
  let c : ℝ := ∫ x, ℛ x * S x ∂π
  have hconst_fn : (fun ω ↦ gkCvEstimator π K T L₀ L₀Star R S frakR frakSstar (fun k t ↦ X k t ω)) =
      fun ω ↦ (0 : Ω → ℝ) ω + c := by
    ext ω; rw [hval ω, Pi.zero_apply, zero_add]
  rw [hconst_fn, variance_add_const aestronglyMeasurable_zero c]
  exact variance_zero P

/-- One-sided dual control-variate specialization ($\mathfrak{R} = 0$):
evaluates $\mathfrak{S}^\star$ only at static and initial configurations while leaving the running
observable $R$ unchanged. -/
theorem gkCvEstimator_zero_left {E : Type*} [MeasurableSpace E] (π : Measure E)
    (K : ℕ) (T : ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ)
    (hL₀_zero : L₀ 0 = 0) (R S frakSstar : E → ℝ) (x : Fin K → ℝ → E) :
    gkCvEstimator π K T L₀ L₀Star R S 0 frakSstar x =
      (∫ y, R y * frakSstar y ∂π) +
        gkEstimator K T R (fun y ↦ S y + L₀Star frakSstar y) x := by
  have h0 (y : E) : R y + L₀ 0 y = R y := by rw [hL₀_zero, Pi.zero_apply, add_zero]
  simp only [gkCvEstimator_apply, Pi.zero_apply, zero_mul, integral_zero, zero_add, h0]

/-- One-sided primal control-variate specialization ($\mathfrak{S}^\star = 0$):
replaces $R$ by the primal residual $R + \mathcal{L}_0 \mathfrak{R}$ while keeping the initial
observable $S$ unchanged. -/
theorem gkCvEstimator_zero_right {E : Type*} [MeasurableSpace E] (π : Measure E)
    (K : ℕ) (T : ℝ) (L₀ L₀Star : (E → ℝ) → E → ℝ)
    (hL₀Star_zero : L₀Star 0 = 0) (R S frakR : E → ℝ) (x : Fin K → ℝ → E) :
    gkCvEstimator π K T L₀ L₀Star R S frakR 0 x =
      (∫ y, frakR y * S y ∂π) +
        gkEstimator K T (fun y ↦ R y + L₀ frakR y) S x := by
  have h0 (y : E) : S y + L₀Star 0 y = S y := by rw [hL₀Star_zero, Pi.zero_apply, add_zero]
  simp only [gkCvEstimator_apply, Pi.zero_apply, mul_zero, integral_zero, add_zero, h0]

end ControlVariates

/-! ### 3. Importance Sampling in Path Space via Girsanov -/

section GirsanovPathSpace

/-- Infinitesimal generator $\overline{\mathcal{L}}_\alpha \varphi(x) = \mathcal{L}_0 \varphi(x) +
\alpha \sum_{i=1}^d (\sigma(x) u(x))_i \partial_i \varphi(x)$ of the drift-perturbed diffusion
$\mathrm{d}x_t^\alpha = b(x_t^\alpha)\,\mathrm{d}t + \alpha \sigma(x_t^\alpha) u(x_t^\alpha)\,
\mathrm{d}t + \sigma(x_t^\alpha)\,\mathrm{d}W_t$. -/
noncomputable def girsanovBiasedGenerator {d m : ℕ}
    (L₀ : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (u : (Fin d → ℝ) → Fin m → ℝ) (α : ℝ)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  L₀ φ x + α * ∑ i : Fin d, (σ x).mulVec (u x) i * coordPartial i φ x

lemma girsanovBiasedGenerator_def {d m : ℕ}
    (L₀ : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (u : (Fin d → ℝ) → Fin m → ℝ) (α : ℝ) (φ : (Fin d → ℝ) → ℝ) :
    girsanovBiasedGenerator L₀ σ u α φ =
      fun x ↦ L₀ φ x + α * ∑ i : Fin d, (σ x).mulVec (u x) i * coordPartial i φ x := by
  ext x; rw [girsanovBiasedGenerator]

@[simp, grind =]
lemma girsanovBiasedGenerator_apply {d m : ℕ}
    (L₀ : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (u : (Fin d → ℝ) → Fin m → ℝ) (α : ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    girsanovBiasedGenerator L₀ σ u α φ x =
      L₀ φ x + α * ∑ i : Fin d, (σ x).mulVec (u x) i * coordPartial i φ x := by
  rw [girsanovBiasedGenerator]

/-- Equivalence between `girsanovBiasedGenerator` and
`ProbabilityTheory.multivariateDiffusionGenerator` with drifted vector field
$b(x) + \alpha \sigma(x) u(x)$ and unchanged diffusion covariance $\sigma(x)\sigma(x)^\top$. -/
theorem girsanovBiasedGenerator_eq_multivariateDiffusionGenerator {d m : ℕ}
    (b : (Fin d → ℝ) → Fin d → ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (u : (Fin d → ℝ) → Fin m → ℝ) (α : ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    multivariateDiffusionGenerator (fun y ↦ b y + α • (σ y).mulVec (u y))
        (nemdDiffusionCov σ) φ x =
      girsanovBiasedGenerator (multivariateDiffusionGenerator b (nemdDiffusionCov σ))
        σ u α φ x := by
  rw [multivariateDiffusionGenerator_apply, girsanovBiasedGenerator_apply,
    multivariateDiffusionGenerator_apply]
  have hsum : (∑ i : Fin d, (b x + α • (σ x).mulVec (u x)) i * coordPartial i φ x) =
      (∑ i : Fin d, b x i * coordPartial i φ x) +
        α * ∑ i : Fin d, (σ x).mulVec (u x) i * coordPartial i φ x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum]
  ring

/-- Single-trajectory Girsanov Radon–Nikodym weight
$$\exp\!\left(-\alpha \int_0^T u(x_t^\alpha) \cdot \mathrm{d}W_t -
\frac{\alpha^2}{2} \int_0^T |u(x_t^\alpha)|^2\,\mathrm{d}t\right).$$ -/
noncomputable def girsanovWeight {d m : ℕ} (α T : ℝ) (u : (Fin d → ℝ) → Fin m → ℝ)
    (itoInt : Fin m → ℝ) (x : ℝ → Fin d → ℝ) : ℝ :=
  Real.exp (-α * (∑ j : Fin m, itoInt j) -
    (α ^ 2 / 2) * ∫ s in (0 : ℝ)..T, nemdSqNorm (u (x s)))

lemma girsanovWeight_def {d m : ℕ} (α T : ℝ) (u : (Fin d → ℝ) → Fin m → ℝ) :
    girsanovWeight (d := d) α T u = fun itoInt x ↦
      Real.exp (-α * (∑ j : Fin m, itoInt j) -
        (α ^ 2 / 2) * ∫ s in (0 : ℝ)..T, nemdSqNorm (u (x s))) := by
  ext itoInt x; rw [girsanovWeight]

@[simp, grind =]
lemma girsanovWeight_apply {d m : ℕ} (α T : ℝ) (u : (Fin d → ℝ) → Fin m → ℝ)
    (itoInt : Fin m → ℝ) (x : ℝ → Fin d → ℝ) :
    girsanovWeight α T u itoInt x =
      Real.exp (-α * (∑ j : Fin m, itoInt j) -
        (α ^ 2 / 2) * ∫ s in (0 : ℝ)..T, nemdSqNorm (u (x s))) := by
  rw [girsanovWeight]

/-- Path-space Girsanov-reweighted Green–Kubo estimator
$$\widehat{\alpha}_{K,T}^\alpha = \frac{1}{K} \sum_{k=1}^K
\exp\!\left(-\alpha \int_0^T u(x_t^{\alpha,k}) \cdot \mathrm{d}W_t^k -
\frac{\alpha^2}{2} \int_0^T |u(x_t^{\alpha,k})|^2\,\mathrm{d}t\right)
\int_0^T R(x_t^{\alpha,k}) S(x_0^{\alpha,k})\,\mathrm{d}t.$$ -/
noncomputable def girsanovGkEstimator {d m : ℕ} (K : ℕ) (α T : ℝ)
    (R S : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → Fin m → ℝ)
    (itoInt : Fin K → Fin m → ℝ) (x : Fin K → ℝ → Fin d → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K,
    girsanovWeight α T u (itoInt k) (x k) * ∫ t in (0 : ℝ)..T, R (x k t) * S (x k 0)

lemma girsanovGkEstimator_def {d m : ℕ} (K : ℕ) (α T : ℝ)
    (R S : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → Fin m → ℝ) :
    girsanovGkEstimator K α T R S u = fun itoInt x ↦
      (K : ℝ)⁻¹ * ∑ k : Fin K,
        girsanovWeight α T u (itoInt k) (x k) * ∫ t in (0 : ℝ)..T, R (x k t) * S (x k 0) := by
  ext itoInt x; rw [girsanovGkEstimator]

@[simp, grind =]
lemma girsanovGkEstimator_apply {d m : ℕ} (K : ℕ) (α T : ℝ)
    (R S : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → Fin m → ℝ)
    (itoInt : Fin K → Fin m → ℝ) (x : Fin K → ℝ → Fin d → ℝ) :
    girsanovGkEstimator K α T R S u itoInt x =
      (K : ℝ)⁻¹ * ∑ k : Fin K,
        girsanovWeight α T u (itoInt k) (x k) * ∫ t in (0 : ℝ)..T, R (x k t) * S (x k 0) := by
  rw [girsanovGkEstimator]

/-- Almost-sure identification of `ProbabilityTheory.multiStochasticExp` on `MultiWienerSpace` with
`girsanovWeight` for a predictable control process $u(X_s)$. -/
theorem multiStochasticExp_neg_mul_ae_eq_girsanovWeight {d m : ℕ}
    {α T : ℝ} (hT : 0 ≤ T)
    {u : (Fin d → ℝ) → Fin m → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin m) → Fin d → ℝ}
    (hu_bi : ∀ j : Fin m, BrownianIntegrable (multiWienerFiltration (Fin m))
      (multiWienerMeasure (Fin m)) (fun s ω ↦ u (X s ω) j)) :
    multiStochasticExp (fun j s ω ↦ -α * u (X s ω) j) T.toNNReal =ᵐ[multiWienerMeasure (Fin m)]
      fun ω ↦ girsanovWeight α T u
        (fun j ↦ (isFilteredPreBrownianReal_multiWienerCoord j).itoIntegral
          (fun s ω' ↦ u (X s ω') j) T.toNNReal ω)
        (fun s ↦ X s.toNNReal ω) := by
  let P := multiWienerMeasure (Fin m)
  let hW (j : Fin m) := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin m) j
  have hc (j : Fin m) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord j t ω) :=
    .of_forall (continuous_multiWienerCoord j)
  have hall_eq : ∀ᵐ ω ∂P, ∀ j : Fin m,
      (hW j).localItoIntegral (fun s ω' ↦ -α * u (X s ω') j) T.toNNReal ω =
        -α * (hW j).itoIntegral (fun s ω' ↦ u (X s ω') j) T.toNNReal ω := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have h1 := ((hW j).localItoIntegral_const_mul_indist (hc j) (-α)
      (hu_bi j).locallyBrownianIntegrable).ae_eq_eval T.toNNReal
    have h2 := ((hW j).localItoIntegral_eq_itoIntegral_indist (hc j) (hu_bi j)).ae_eq_eval
      T.toNNReal
    filter_upwards [h1, h2] with ω hω1 hω2
    exact hω1.trans (congrArg (-α * ·) hω2)
  have hall_int : ∀ᵐ ω ∂P, ∀ j : Fin m,
      IntegrableOn (fun s : ℝ≥0 ↦ (u (X s ω) j) ^ 2) (Set.Ioc 0 T.toNNReal) nnvolume := by
    refine ae_all_iff.mpr fun j ↦ ?_
    have hprod : Integrable (Function.uncurry fun s ω ↦ (u (X s ω) j) ^ 2)
        ((timeMeasure T.toNNReal).prod P) :=
      ((hu_bi j).memLp_timeMeasure T.toNNReal).integrable_sq
    filter_upwards [hprod.prod_left_ae] with ω hω
    rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
    exact hω
  filter_upwards [hall_eq, hall_int] with ω hω hi
  rw [multiStochasticExp_apply, girsanovWeight_apply]
  have hprod : (∏ j : Fin m, (hW j).stochasticExp (fun s ω' ↦ -α * u (X s ω') j) T.toNNReal ω) =
      ∏ j : Fin m, Real.exp (-α * (hW j).itoIntegral (fun s ω' ↦ u (X s ω') j) T.toNNReal ω -
        (α ^ 2 / 2) * ∫ s in Set.Ioc 0 T.toNNReal, (u (X s ω) j) ^ 2 ∂nnvolume) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [(hW j).stochasticExp_apply, hω j, itoQuadVar_apply]
    congr 1
    have hsq : (fun s : ℝ≥0 ↦ (-α * u (X s ω) j) ^ 2) =
        fun s ↦ α ^ 2 * (u (X s ω) j) ^ 2 := by ext s; ring
    rw [hsq, integral_const_mul]
    ring
  have hqv_sum : (∑ j : Fin m, ∫ s in Set.Ioc 0 T.toNNReal, (u (X s ω) j) ^ 2 ∂nnvolume) =
      ∫ s in (0 : ℝ)..T, nemdSqNorm (u (X s.toNNReal ω)) := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hi j,
      integral_Ioc_nnvolume_eq_intervalIntegral hT]
    rfl
  rw [hprod, ← Real.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hqv_sum]

/-- Path-space Girsanov consistency on `MultiWienerSpace`:
if $X^0 = \Phi_{\mathrm{SDE}}(W)$ is the equilibrium trajectory map on canonical Wiener space and
$X^\alpha = \Phi_{\mathrm{SDE}}(\widetilde{W})$ is driven by the Girsanov-drifted process
$\widetilde{W}_t = W_t + \alpha \int_0^{t \wedge T} u(X^\alpha_s)\,\mathrm{d}s$
(`multiGirsanovDrift` with drift $-\alpha u(X^\alpha)$), then reweighting the $\alpha$-perturbed
trajectory integral by `girsanovWeight` recovers the exact unperturbed equilibrium expectation. -/
theorem girsanovWeight_single_traj_unbiased_multiWiener {d m : ℕ}
    {α T M_u : ℝ} (hT : 0 ≤ T)
    {R S : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → Fin m → ℝ}
    (Φ_SDE : MultiWienerSpace (Fin m) → ℝ → Fin d → ℝ)
    {X_α : ℝ≥0 → MultiWienerSpace (Fin m) → Fin d → ℝ}
    (hu_bi : ∀ j : Fin m, BrownianIntegrable (multiWienerFiltration (Fin m))
      (multiWienerMeasure (Fin m)) (fun s ω ↦ u (X_α s ω) j))
    (hbdd : ∀ j : Fin m, ∀ s ∈ Set.Ioc 0 T.toNNReal, ∀ ω,
      |-α * u (X_α s ω) j| ≤ M_u)
    (hXα_sol : ∀ t ω, 0 ≤ t → t ≤ T →
      X_α t.toNNReal ω = Φ_SDE (multiWienerOfContinuous
        (multiGirsanovDrift (fun j s ω' ↦ -α * u (X_α s ω') j) T.toNNReal)
        (fun j ↦ continuous_multiGirsanovDrift_of_bdd_on_Ioc
          (fun i ↦ ((hu_bi i).const_mul (-α)).isStronglyPredictable) hbdd j) ω) t)
    (hF_meas : AEStronglyMeasurable
      (fun ω : MultiWienerSpace (Fin m) ↦ ∫ t in (0 : ℝ)..T, R (Φ_SDE ω t) * S (Φ_SDE ω 0))
      (multiWienerMeasure (Fin m))) :
    ∫ ω, girsanovWeight α T u
        (fun j ↦ (isFilteredPreBrownianReal_multiWienerCoord j).itoIntegral
          (fun s ω' ↦ u (X_α s ω') j) T.toNNReal ω)
        (fun s ↦ X_α s.toNNReal ω) *
        (∫ t in (0 : ℝ)..T, R (X_α t.toNNReal ω) * S (X_α 0 ω))
      ∂(multiWienerMeasure (Fin m)) =
      ∫ ω, (∫ t in (0 : ℝ)..T, R (Φ_SDE ω t) * S (Φ_SDE ω 0)) ∂(multiWienerMeasure (Fin m)) := by
  let P₀ := multiWienerMeasure (Fin m)
  let H : Fin m → ℝ≥0 → MultiWienerSpace (Fin m) → ℝ := fun j s ω ↦ -α * u (X_α s ω) j
  have hH_loc : ∀ j : Fin m, LocallyBrownianIntegrable (multiWienerFiltration (Fin m)) P₀ (H j) :=
    fun j ↦ ((hu_bi j).const_mul (-α)).locallyBrownianIntegrable
  let hcont : ∀ j ω, Continuous (fun t ↦ multiGirsanovDrift H T.toNNReal j t ω) :=
    fun j ↦ continuous_multiGirsanovDrift_of_bdd_on_Ioc
      (fun i ↦ (hH_loc i).isStronglyPredictable) hbdd j
  let Ψ : MultiWienerSpace (Fin m) → MultiWienerSpace (Fin m) :=
    multiWienerOfContinuous (multiGirsanovDrift H T.toNNReal) hcont
  have hW_meas : ∀ j t, Measurable (multiGirsanovDrift H T.toNNReal j t) := fun j t ↦
    ((stronglyAdapted_multiGirsanovDrift (fun i ↦ (hH_loc i).isStronglyPredictable)
      T.toNNReal j t).mono ((multiWienerFiltration (Fin m)).le t)).measurable
  have hΨ_meas : Measurable Ψ := measurable_multiWienerOfContinuous hcont hW_meas
  have hmap : (multiGirsanovMeasure H T.toNNReal).map Ψ = P₀ :=
    map_multiGirsanovDrift_eq_multiWienerMeasure hH_loc hbdd hcont
  let F_path (ω : MultiWienerSpace (Fin m)) : ℝ :=
    ∫ t in (0 : ℝ)..T, R (Φ_SDE ω t) * S (Φ_SDE ω 0)
  have htraj_eq (ω : MultiWienerSpace (Fin m)) :
      (∫ t in (0 : ℝ)..T, R (X_α t.toNNReal ω) * S (X_α 0 ω)) = F_path (Ψ ω) := by
    dsimp only [F_path]
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have h0 := hXα_sol 0 ω le_rfl hT
    rw [Real.toNNReal_zero] at h0
    rw [hXα_sol t ω ht.1.le ht.2, h0]
  have hw_ae := multiStochasticExp_neg_mul_ae_eq_girsanovWeight (α := α) hT hu_bi
  have hset := setIntegral_multiGirsanovMeasure_eq (fun j ↦ (hH_loc j).isStronglyPredictable)
    T.toNNReal MeasurableSet.univ (fun ω ↦ F_path (Ψ ω))
  simp only [Measure.restrict_univ, smul_eq_mul] at hset
  have hmap_int : ∫ ω, F_path ω ∂P₀ = ∫ ω, F_path (Ψ ω) ∂(multiGirsanovMeasure H T.toNNReal) := by
    conv_lhs => rw [← hmap]
    exact integral_map hΨ_meas.aemeasurable (hmap ▸ hF_meas)
  rw [hmap_int, hset]
  refine integral_congr_ae ?_
  filter_upwards [hw_ae] with ω hω
  rw [← htraj_eq ω, ← hω]

/-- Unbiasedness of the $K$-trajectory Girsanov Green–Kubo estimator `girsanovGkEstimator` on
the $K$-fold product Wiener space `Fin K → MultiWienerSpace (Fin m)` with product Wiener measure
`P := Measure.pi (fun _ : Fin K ↦ multiWienerMeasure (Fin m))`:
$\mathbb{E}[\widehat{\alpha}_{K,T}^\alpha] = \mathbb{E}[\widehat{\alpha}_{K,T}]$, derived
directly from `girsanovWeight_single_traj_unbiased_multiWiener` and `measurePreserving_eval`. -/
theorem girsanovGkEstimator_unbiased {d m : ℕ} (K : ℕ)
    {α T M_u : ℝ} (hT : 0 ≤ T)
    {R S : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → Fin m → ℝ}
    (Φ_SDE : MultiWienerSpace (Fin m) → ℝ → Fin d → ℝ)
    {X_α : ℝ≥0 → MultiWienerSpace (Fin m) → Fin d → ℝ}
    (hu_bi : ∀ j : Fin m, BrownianIntegrable (multiWienerFiltration (Fin m))
      (multiWienerMeasure (Fin m)) (fun s ω ↦ u (X_α s ω) j))
    (hbdd : ∀ j : Fin m, ∀ s ∈ Set.Ioc 0 T.toNNReal, ∀ ω,
      |-α * u (X_α s ω) j| ≤ M_u)
    (hXα_sol : ∀ t ω, 0 ≤ t → t ≤ T →
      X_α t.toNNReal ω = Φ_SDE (multiWienerOfContinuous
        (multiGirsanovDrift (fun j s ω' ↦ -α * u (X_α s ω') j) T.toNNReal)
        (fun j ↦ continuous_multiGirsanovDrift_of_bdd_on_Ioc
          (fun i ↦ ((hu_bi i).const_mul (-α)).isStronglyPredictable) hbdd j) ω) t)
    (hint_α : Integrable (fun ω : MultiWienerSpace (Fin m) ↦
      girsanovWeight α T u
        (fun j ↦ (isFilteredPreBrownianReal_multiWienerCoord j).itoIntegral
          (fun s ω' ↦ u (X_α s ω') j) T.toNNReal ω)
        (fun s ↦ X_α s.toNNReal ω) *
        ∫ t in (0 : ℝ)..T, R (X_α t.toNNReal ω) * S (X_α 0 ω))
      (multiWienerMeasure (Fin m)))
    (hint_0 : Integrable (fun ω : MultiWienerSpace (Fin m) ↦
      ∫ t in (0 : ℝ)..T, R (Φ_SDE ω t) * S (Φ_SDE ω 0))
      (multiWienerMeasure (Fin m))) :
    let P := Measure.pi (fun _ : Fin K ↦ multiWienerMeasure (Fin m))
    let itoInt : Fin K → Fin m → (Fin K → MultiWienerSpace (Fin m)) → ℝ := fun k j ω ↦
      (isFilteredPreBrownianReal_multiWienerCoord j).itoIntegral
        (fun s ω' ↦ u (X_α s ω') j) T.toNNReal (ω k)
    ∫ ω, girsanovGkEstimator K α T R S u (fun k j ↦ itoInt k j ω)
        (fun k t ↦ X_α t.toNNReal (ω k)) ∂P =
      ∫ ω₀, gkEstimator K T R S (fun k t ↦ Φ_SDE (ω₀ k) t) ∂P := by
  intro P itoInt
  let P₀ := multiWienerMeasure (Fin m)
  let f_α : MultiWienerSpace (Fin m) → ℝ := fun ω' ↦
    girsanovWeight α T u
      (fun j ↦ (isFilteredPreBrownianReal_multiWienerCoord j).itoIntegral
        (fun s ω'' ↦ u (X_α s ω'') j) T.toNNReal ω')
      (fun s ↦ X_α s.toNNReal ω') *
      ∫ t in (0 : ℝ)..T, R (X_α t.toNNReal ω') * S (X_α 0 ω')
  let f_0 : MultiWienerSpace (Fin m) → ℝ := fun ω' ↦
    ∫ t in (0 : ℝ)..T, R (Φ_SDE ω' t) * S (Φ_SDE ω' 0)
  have hsingle : ∫ ω', f_α ω' ∂P₀ = ∫ ω', f_0 ω' ∂P₀ :=
    girsanovWeight_single_traj_unbiased_multiWiener hT Φ_SDE hu_bi hbdd hXα_sol
      hint_0.aestronglyMeasurable
  have hmp (k : Fin K) : MeasurePreserving (Function.eval k) P P₀ :=
    measurePreserving_eval (fun _ : Fin K ↦ P₀) k
  have hint_α_k (k : Fin K) : Integrable (fun ω ↦
      girsanovWeight α T u (fun j ↦ itoInt k j ω) (fun t ↦ X_α t.toNNReal (ω k)) *
        ∫ t in (0 : ℝ)..T, R (X_α t.toNNReal (ω k)) * S (X_α (0 : ℝ).toNNReal (ω k))) P := by
    have hcomp := (hmp k).integrable_comp_of_integrable hint_α
    simpa only [Function.comp_def, Function.eval, f_α, Real.toNNReal_zero] using hcomp
  have hint_0_k (k : Fin K) : Integrable (fun ω₀ : Fin K → MultiWienerSpace (Fin m) ↦
      ∫ t in (0 : ℝ)..T, R (Φ_SDE (ω₀ k) t) * S (Φ_SDE (ω₀ k) 0)) P :=
    (hmp k).integrable_comp_of_integrable hint_0
  have heq_α (k : Fin K) :
      (∫ ω, girsanovWeight α T u (fun j ↦ itoInt k j ω) (fun t ↦ X_α t.toNNReal (ω k)) *
          (∫ t in (0 : ℝ)..T,
            R (X_α t.toNNReal (ω k)) * S (X_α (0 : ℝ).toNNReal (ω k))) ∂P) =
        ∫ ω', f_α ω' ∂P₀ := by
    have hmap : Measure.map (Function.eval k) P = P₀ := (hmp k).map_eq
    have heval : ∫ ω, f_α (ω k) ∂P = ∫ ω', f_α ω' ∂P₀ := by
      conv_rhs => rw [← hmap]
      exact (integral_map (hmp k).measurable.aemeasurable
        (hmap ▸ hint_α.aestronglyMeasurable)).symm
    simpa only [f_α, Real.toNNReal_zero] using heval
  have heq_0 (k : Fin K) :
      (∫ ω₀ : Fin K → MultiWienerSpace (Fin m),
          (∫ t in (0 : ℝ)..T, R (Φ_SDE (ω₀ k) t) * S (Φ_SDE (ω₀ k) 0)) ∂P) =
        ∫ ω', f_0 ω' ∂P₀ := by
    have hmap : Measure.map (Function.eval k) P = P₀ := (hmp k).map_eq
    have heval : ∫ ω₀, f_0 (ω₀ k) ∂P = ∫ ω', f_0 ω' ∂P₀ := by
      conv_rhs => rw [← hmap]
      exact (integral_map (hmp k).measurable.aemeasurable
        (hmap ▸ hint_0.aestronglyMeasurable)).symm
    exact heval
  simp_rw [girsanovGkEstimator_apply, gkEstimator_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_α_k k,
    integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_0_k k]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [heq_α k, heq_0 k, hsingle]

/-- Raw second moment $F_T(\alpha) = \mathbb{E}[(\widehat{\alpha}_{K,T}^\alpha)^2]$ of the
Girsanov-reweighted Green–Kubo estimator as a function of the drift amplitude $\alpha$. -/
noncomputable def girsanovSecondMoment {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (K : ℕ) (T : ℝ)
    (R S : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → Fin m → ℝ)
    (itoInt : ℝ → Fin K → Fin m → Ω → ℝ)
    (X_α : ℝ → Fin K → ℝ → Ω → Fin d → ℝ) (α : ℝ) : ℝ :=
  ∫ ω, (girsanovGkEstimator K α T R S u
    (fun k j ↦ itoInt α k j ω) (fun k t ↦ X_α α k t ω)) ^ 2 ∂P

lemma girsanovSecondMoment_def {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (K : ℕ) (T : ℝ)
    (R S : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → Fin m → ℝ)
    (itoInt : ℝ → Fin K → Fin m → Ω → ℝ)
    (X_α : ℝ → Fin K → ℝ → Ω → Fin d → ℝ) :
    girsanovSecondMoment P K T R S u itoInt X_α = fun α ↦
      ∫ ω, (girsanovGkEstimator K α T R S u
        (fun k j ↦ itoInt α k j ω) (fun k t ↦ X_α α k t ω)) ^ 2 ∂P := by
  ext α; rw [girsanovSecondMoment]

@[simp, grind =]
lemma girsanovSecondMoment_apply {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (K : ℕ) (T : ℝ)
    (R S : (Fin d → ℝ) → ℝ) (u : (Fin d → ℝ) → Fin m → ℝ)
    (itoInt : ℝ → Fin K → Fin m → Ω → ℝ)
    (X_α : ℝ → Fin K → ℝ → Ω → Fin d → ℝ) (α : ℝ) :
    girsanovSecondMoment P K T R S u itoInt X_α α =
      ∫ ω, (girsanovGkEstimator K α T R S u
        (fun k j ↦ itoInt α k j ω) (fun k t ↦ X_α α k t ω)) ^ 2 ∂P := by
  rw [girsanovSecondMoment]

/-- Variance identity for the Girsanov-reweighted Green–Kubo estimator on the $K$-fold product
Wiener space `Fin K → MultiWienerSpace (Fin m)`:
$$\mathrm{Var}(\widehat{\alpha}_{K,T}^\alpha) = F_T(\alpha) -
\mathbb{E}[\widehat{\alpha}_{K,T}]^2.$$ -/
theorem girsanovGkEstimator_var_eq {d m : ℕ} (K : ℕ)
    {T M_u : ℝ} (hT : 0 ≤ T)
    {R S : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → Fin m → ℝ}
    (Φ_SDE : MultiWienerSpace (Fin m) → ℝ → Fin d → ℝ)
    {X_α : ℝ → ℝ≥0 → MultiWienerSpace (Fin m) → Fin d → ℝ} (α : ℝ)
    (hu_bi : ∀ j : Fin m, BrownianIntegrable (multiWienerFiltration (Fin m))
      (multiWienerMeasure (Fin m)) (fun s ω ↦ u (X_α α s ω) j))
    (hbdd : ∀ j : Fin m, ∀ s ∈ Set.Ioc 0 T.toNNReal, ∀ ω,
      |-α * u (X_α α s ω) j| ≤ M_u)
    (hXα_sol : ∀ t ω, 0 ≤ t → t ≤ T →
      X_α α t.toNNReal ω = Φ_SDE (multiWienerOfContinuous
        (multiGirsanovDrift (fun j s ω' ↦ -α * u (X_α α s ω') j) T.toNNReal)
        (fun j ↦ continuous_multiGirsanovDrift_of_bdd_on_Ioc
          (fun i ↦ ((hu_bi i).const_mul (-α)).isStronglyPredictable) hbdd j) ω) t)
    (hint_α : Integrable (fun ω : MultiWienerSpace (Fin m) ↦
      girsanovWeight α T u
        (fun j ↦ (isFilteredPreBrownianReal_multiWienerCoord j).itoIntegral
          (fun s ω' ↦ u (X_α α s ω') j) T.toNNReal ω)
        (fun s ↦ X_α α s.toNNReal ω) *
        ∫ t in (0 : ℝ)..T, R (X_α α t.toNNReal ω) * S (X_α α 0 ω))
      (multiWienerMeasure (Fin m)))
    (hint_0 : Integrable (fun ω : MultiWienerSpace (Fin m) ↦
      ∫ t in (0 : ℝ)..T, R (Φ_SDE ω t) * S (Φ_SDE ω 0))
      (multiWienerMeasure (Fin m)))
    (hlp : MemLp (fun ω : Fin K → MultiWienerSpace (Fin m) ↦
      girsanovGkEstimator K α T R S u
        (fun k j ↦ (isFilteredPreBrownianReal_multiWienerCoord j).itoIntegral
          (fun s ω' ↦ u (X_α α s ω') j) T.toNNReal (ω k))
        (fun k t ↦ X_α α t.toNNReal (ω k)))
      2 (Measure.pi (fun _ : Fin K ↦ multiWienerMeasure (Fin m)))) :
    let P := Measure.pi (fun _ : Fin K ↦ multiWienerMeasure (Fin m))
    let itoInt : ℝ → Fin K → Fin m → (Fin K → MultiWienerSpace (Fin m)) → ℝ :=
      fun α' k j ω ↦ (isFilteredPreBrownianReal_multiWienerCoord j).itoIntegral
        (fun s ω' ↦ u (X_α α' s ω') j) T.toNNReal (ω k)
    let X_traj : ℝ → Fin K → ℝ → (Fin K → MultiWienerSpace (Fin m)) → Fin d → ℝ :=
      fun α' k t ω ↦ X_α α' t.toNNReal (ω k)
    variance (fun ω ↦ girsanovGkEstimator K α T R S u
        (fun k j ↦ itoInt α k j ω) (fun k t ↦ X_traj α k t ω)) P =
      girsanovSecondMoment P K T R S u itoInt X_traj α -
        (∫ ω₀, gkEstimator K T R S (fun k t ↦ Φ_SDE (ω₀ k) t) ∂P) ^ 2 := by
  intro P itoInt X_traj
  have hunb := girsanovGkEstimator_unbiased K hT Φ_SDE hu_bi hbdd hXα_sol hint_α hint_0
  rw [variance_eq_sub hlp, hunb, girsanovSecondMoment_apply]
  rfl

end GirsanovPathSpace

end Papers.arxiv_2605_10507
