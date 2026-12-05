module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_00007.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar TCL LQG Benchmark: Closed-Form Solution, Energy Optimality, and Notes

Formalizes the 1D Thermostatically Controlled Load (TCL) benchmark (`SI:lqg:tcl`): closed-form
Riccati shooting parameter $\rho$, variance and mean dynamics with two-point BVP uniqueness,
exogenous independent-agent (IA) baseline, strict mean-field energy optimality
$\mathcal{E}^{(\mathrm{MF})}(1) < \mathcal{E}^{(\mathrm{IA})}(1)$, performance metrics, and
concrete counterexamples and resolved formulations for the scalar TCL boundary regimes.

## Main declarations

* `Papers.arxiv_2605_00007.tclSt`, `Papers.arxiv_2605_00007.tclSigma`,
  `Papers.arxiv_2605_00007.tclRhoFormula`: Riccati gain, variance trajectory, and sharp
  regime characterization `tclRhoFormula_mem_Ioo_and_sigma1_iff` /
  `tclRhoFormula_gt_inv_r0_of_gt`.
* `Papers.arxiv_2605_00007.tclMeanMF`, `Papers.arxiv_2605_00007.tclLinCoeffMF`,
  `Papers.arxiv_2605_00007.tclMeanMF_bvp_unique`,
  `Papers.arxiv_2605_00007.tclMeanMF_bvp_unique_Ioo`: MF mean and costate trajectories and
  uniqueness for the two-point boundary-value problem.
* `Papers.arxiv_2605_00007.tclControlMean`, `Papers.arxiv_2605_00007.tclControlVar`,
  `Papers.arxiv_2605_00007.tclPower`, `Papers.arxiv_2605_00007.tclEnergy`: TCL control mean,
  control variance, instantaneous power, and cumulative energy metrics.
* `Papers.arxiv_2605_00007.tclJTrue`, `Papers.arxiv_2605_00007.tclJPaper`,
  `Papers.arxiv_2605_00007.tclMeanIA`, `Papers.arxiv_2605_00007.tclEnergyMF_lt_tclEnergyIA_iff`,
  `Papers.arxiv_2605_00007.tcl_early_time_energy_counterexample`,
  `Papers.arxiv_2605_00007.tcl_energy_terminal_equality_counterexample`,
  `Papers.arxiv_2605_00007.tcl_bridge_nonvacuous_witness`: IA baseline, resolved integral
  factor, strict MF terminal energy optimality, early-time/terminal counterexamples, and positive
  non-vacuity witness.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 579-638 and 1163-1253 (`\label{eq:rho}`,
  `\label{SI:lqg:tcl}`, `\label{SI:eq:St-scalar}` through `\label{SI:eq:s0-ia}`) in
  `arXiv:2605.00007` (v1).

## Formalization notes

* **Discrepancy 1** (`mf_arXiv02_23_26.tex`, lines 586-596, 1188-1194): the shooting parameter
  satisfies $\rho \in (-1, 1)$ iff $(\sigma^{(\mathrm{tar})})^2 < \tanh(\Delta)/\Delta$,
  diverges when $(\sigma^{(\mathrm{tar})})^2 = (e^{2\Delta} - 1)/(2\Delta)$, and exceeds
  $e^{2\Delta}$ above that threshold (`erratum1_counterexample_rho_not_mem_Ioo`,
  `erratum1_counterexample_denom_zero`).
* **Discrepancy 2** (`SI:eq:st-ia`, `mf_arXiv02_23_26.tex`, line 1226): the printed formula for
  $J(t)$ uses $2\Delta$ rather than $\Delta$, whereas $\dot J = g^{-1}$ holds with exponent
  $\Delta$ (`erratum2_jPaper_ne_true_at_one`, `erratum2_jPaper_not_hasDerivAt`,
  `erratum2_sPaper_violates_ia_ode`, `hasDerivAt_tclJTrue`).
* **Early-time and $q=0$ energy ordering** (`mf_arXiv02_23_26.tex`, lines 632-634, 1251-1252):
  even under shooting consistency ($\rho = 0$, $\sigma^{(\mathrm{tar})} = \sqrt{\Sigma_1(0)} > 0$),
  the MF cumulative energy is not strictly below IA throughout $[0, 1]$
  (`tcl_early_time_energy_counterexample`), and at $q = 0$ both attain equal terminal energy
  (`tcl_energy_terminal_equality_counterexample`).
-/

public section

namespace Papers.arxiv_2605_00007

open MeasureTheory

section ScalarTCL

/-- Spectral decay rate $\Delta = \sqrt{\kappa^2 + q}$. -/
noncomputable def tclDelta (κ q : ℝ) : ℝ := Real.sqrt (κ ^ 2 + q)

/-- Terminal exponential factor $r_0 = e^{-2\Delta}$. -/
noncomputable def tclR0 (κ q : ℝ) : ℝ := Real.exp (-2 * tclDelta κ q)

/-- Normalized target variance $A = 2\Delta (\sigma^{(\mathrm{tar})})^2 / (1 - r_0)$. -/
noncomputable def tclShootingA (κ q σTar : ℝ) : ℝ :=
  2 * tclDelta κ q * σTar ^ 2 / (1 - tclR0 κ q)

/-- Riccati shooting parameter $\rho = (A - 1)/(A r_0 - 1)$ (`eq:rho`, `SI:eq:rho-scalar`). -/
noncomputable def tclRhoFormula (A r0 : ℝ) : ℝ := (A - 1) / (A * r0 - 1)

/-- Closed-form scalar Riccati gain $S_t$ (`SI:eq:St-scalar`). -/
noncomputable def tclSt (κ q ρ t : ℝ) : ℝ :=
  -κ + tclDelta κ q * (1 + ρ * Real.exp (-2 * tclDelta κ q * (1 - t))) /
    (1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)))

/-- Terminal variance $\Sigma_1(\rho)$ (`SI:eq:Sigma1`). -/
noncomputable def tclSigma1 (κ q ρ : ℝ) : ℝ :=
  ((1 - ρ) / (1 - ρ * tclR0 κ q)) * ((1 - tclR0 κ q) / (2 * tclDelta κ q))

/-- Closed-form scalar variance trajectory $\Sigma_t$. -/
noncomputable def tclSigma (κ q ρ t : ℝ) : ℝ :=
  ((1 - Real.exp (-2 * tclDelta κ q * t)) / (2 * tclDelta κ q)) *
    ((1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t))) / (1 - ρ * tclR0 κ q))

/-- MF mean trajectory $m_t^{(\mathrm{MF})} = m^{(\mathrm{tar})}\sinh(\kappa t)/\sinh(\kappa)$
(`SI:eq:mt-mf`). -/
noncomputable def tclMeanMF (κ mTar t : ℝ) : ℝ := mTar * Real.sinh (κ * t) / Real.sinh κ

/-- MF linear costate (`SI:eq:st-mf`). -/
noncomputable def tclLinCoeffMF (κ q ρ mTar t : ℝ) : ℝ :=
  -(κ * mTar * Real.cosh (κ * t) / Real.sinh κ) - (κ + tclSt κ q ρ t) * tclMeanMF κ mTar t

/-- Homogeneous integrating factor $g(t)$ solving $\dot g = (\kappa + S_t) g$, $g(0) = 1$. -/
noncomputable def tclG (κ q ρ t : ℝ) : ℝ :=
  Real.exp (tclDelta κ q * t) * (1 - ρ * tclR0 κ q) /
    (1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)))

/-- Resolved IA integral factor $J(t) = \int_0^t g(u)^{-1}\,\mathrm{d}u$ (with $\Delta$ in place
of the printed $2\Delta$ factor in `SI:eq:st-ia`). -/
noncomputable def tclJTrue (κ q ρ t : ℝ) : ℝ :=
  (1 - Real.exp (-tclDelta κ q * t) - ρ * tclR0 κ q * (Real.exp (tclDelta κ q * t) - 1)) /
    (tclDelta κ q * (1 - ρ * tclR0 κ q))

/-- Unmodified IA integral factor printed in `SI:eq:st-ia` with $2\Delta$. -/
noncomputable def tclJPaper (κ q ρ t : ℝ) : ℝ :=
  (1 - Real.exp (-2 * tclDelta κ q * t) - ρ * tclR0 κ q * (Real.exp (2 * tclDelta κ q * t) - 1)) /
    (2 * tclDelta κ q * (1 - ρ * tclR0 κ q))

/-- IA shooting normalization $\tilde A(\rho) = g(1)^{-1}\int_0^1 g(u)^2\,\mathrm{d}u$
(`SI:eq:s0-ia`). -/
noncomputable def tclATilde (κ q ρ : ℝ) : ℝ :=
  (tclG κ q ρ 1)⁻¹ * ∫ u in (0 : ℝ)..1, (tclG κ q ρ u) ^ 2

/-- IA exogenous offset integral $\tilde B(\rho) = g(1)^{-1}\int_0^1 g(u)^2 J(u)\,\mathrm{d}u$
(`SI:eq:s0-ia`). -/
noncomputable def tclBTilde (κ q ρ : ℝ) : ℝ :=
  (tclG κ q ρ 1)⁻¹ * ∫ u in (0 : ℝ)..1, (tclG κ q ρ u) ^ 2 * tclJTrue κ q ρ u

/-- IA initial costate $s_0^{(\mathrm{IA})}$ matching $m_1^{(\mathrm{IA})} = m^{(\mathrm{tar})}$
(`SI:eq:s0-ia`). -/
noncomputable def tclS0IA (κ q ρ mTar mBar : ℝ) : ℝ :=
  -(mTar + q * mBar * tclBTilde κ q ρ) / tclATilde κ q ρ

/-- IA linear costate $s_t^{(\mathrm{IA})} = g(t)(s_0^{(\mathrm{IA})} + q \bar m J(t))$
(`SI:eq:st-ia`). -/
noncomputable def tclLinCoeffIA (κ q ρ s0 mBar t : ℝ) : ℝ :=
  tclG κ q ρ t * (s0 + q * mBar * tclJTrue κ q ρ t)

/-- IA mean trajectory solving $\dot m_t = -(\kappa + S_t) m_t - s_t^{(\mathrm{IA})}$,
$m_0 = 0$. -/
noncomputable def tclMeanIA (κ q ρ s0 mBar t : ℝ) : ℝ :=
  -(tclG κ q ρ t)⁻¹ * ∫ u in (0 : ℝ)..t, tclG κ q ρ u * tclLinCoeffIA κ q ρ s0 mBar u

/-- Instantaneous control power $\mathcal{P}(t) = S_t^2 \sigma_t^2 + (S_t m_t + s_t)^2$. -/
noncomputable def tclPower (S σSq m s : ℝ → ℝ) (t : ℝ) : ℝ :=
  (S t) ^ 2 * σSq t + (S t * m t + s t) ^ 2

/-- Control mean $\mu_u(t) = -(S_t m_t + s_t)$ (`mf_arXiv02_23_26.tex`, line 1241). -/
noncomputable def tclControlMean (S m s : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(S t * m t + s t)

/-- Control variance $\sigma_u^2(t) = S_t^2 \sigma_t^2$ (`mf_arXiv02_23_26.tex`, line 1242). -/
noncomputable def tclControlVar (S σSq : ℝ → ℝ) (t : ℝ) : ℝ :=
  (S t) ^ 2 * σSq t

/-- Cumulative control energy $\mathcal{E}(t) = \int_0^t \mathcal{P}(u)\,\mathrm{d}u$. -/
noncomputable def tclEnergy (S σSq m s : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, tclPower S σSq m s u

theorem tclDelta_def (κ q : ℝ) : tclDelta κ q = Real.sqrt (κ ^ 2 + q) := by rfl
theorem tclR0_def (κ q : ℝ) : tclR0 κ q = Real.exp (-2 * tclDelta κ q) := by rfl
theorem tclShootingA_def (κ q σTar : ℝ) :
    tclShootingA κ q σTar = 2 * tclDelta κ q * σTar ^ 2 / (1 - tclR0 κ q) := by rfl
theorem tclRhoFormula_def (A r0 : ℝ) : tclRhoFormula A r0 = (A - 1) / (A * r0 - 1) := by rfl
theorem tclSt_def (κ q ρ t : ℝ) : tclSt κ q ρ t = -κ + tclDelta κ q *
    (1 + ρ * Real.exp (-2 * tclDelta κ q * (1 - t))) /
    (1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t))) := by rfl
theorem tclSigma1_def (κ q ρ : ℝ) : tclSigma1 κ q ρ =
    ((1 - ρ) / (1 - ρ * tclR0 κ q)) * ((1 - tclR0 κ q) / (2 * tclDelta κ q)) := by rfl
theorem tclSigma_def (κ q ρ t : ℝ) : tclSigma κ q ρ t =
    ((1 - Real.exp (-2 * tclDelta κ q * t)) / (2 * tclDelta κ q)) *
      ((1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t))) / (1 - ρ * tclR0 κ q)) := by rfl
theorem tclMeanMF_def (κ mTar t : ℝ) :
    tclMeanMF κ mTar t = mTar * Real.sinh (κ * t) / Real.sinh κ := by rfl
theorem tclLinCoeffMF_def (κ q ρ mTar t : ℝ) : tclLinCoeffMF κ q ρ mTar t =
    -(κ * mTar * Real.cosh (κ * t) / Real.sinh κ) -
      (κ + tclSt κ q ρ t) * tclMeanMF κ mTar t := by rfl
theorem tclG_def (κ q ρ t : ℝ) : tclG κ q ρ t = Real.exp (tclDelta κ q * t) *
    (1 - ρ * tclR0 κ q) / (1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t))) := by rfl
theorem tclJTrue_def (κ q ρ t : ℝ) : tclJTrue κ q ρ t =
    (1 - Real.exp (-tclDelta κ q * t) - ρ * tclR0 κ q * (Real.exp (tclDelta κ q * t) - 1)) /
      (tclDelta κ q * (1 - ρ * tclR0 κ q)) := by rfl
theorem tclJPaper_def (κ q ρ t : ℝ) : tclJPaper κ q ρ t =
    (1 - Real.exp (-2 * tclDelta κ q * t) -
        ρ * tclR0 κ q * (Real.exp (2 * tclDelta κ q * t) - 1)) /
      (2 * tclDelta κ q * (1 - ρ * tclR0 κ q)) := by rfl
theorem tclATilde_def (κ q ρ : ℝ) :
    tclATilde κ q ρ = (tclG κ q ρ 1)⁻¹ * ∫ u in (0 : ℝ)..1, (tclG κ q ρ u) ^ 2 := by rfl
theorem tclBTilde_def (κ q ρ : ℝ) : tclBTilde κ q ρ =
    (tclG κ q ρ 1)⁻¹ * ∫ u in (0 : ℝ)..1, (tclG κ q ρ u) ^ 2 * tclJTrue κ q ρ u := by rfl
theorem tclS0IA_def (κ q ρ mTar mBar : ℝ) :
    tclS0IA κ q ρ mTar mBar = -(mTar + q * mBar * tclBTilde κ q ρ) / tclATilde κ q ρ := by rfl
theorem tclLinCoeffIA_def (κ q ρ s0 mBar t : ℝ) : tclLinCoeffIA κ q ρ s0 mBar t =
    tclG κ q ρ t * (s0 + q * mBar * tclJTrue κ q ρ t) := by rfl
theorem tclMeanIA_def (κ q ρ s0 mBar t : ℝ) : tclMeanIA κ q ρ s0 mBar t =
    -(tclG κ q ρ t)⁻¹ * ∫ u in (0 : ℝ)..t, tclG κ q ρ u * tclLinCoeffIA κ q ρ s0 mBar u := by rfl
@[simp]
theorem tclPower_apply (S σSq m s : ℝ → ℝ) (t : ℝ) :
    tclPower S σSq m s t = (S t) ^ 2 * σSq t + (S t * m t + s t) ^ 2 := by rfl
@[simp]
theorem tclControlMean_apply (S m s : ℝ → ℝ) (t : ℝ) :
    tclControlMean S m s t = -(S t * m t + s t) := by rfl
@[simp]
theorem tclControlVar_apply (S σSq : ℝ → ℝ) (t : ℝ) :
    tclControlVar S σSq t = (S t) ^ 2 * σSq t := by rfl
theorem tclPower_eq_controlVar_add_controlMean_sq (S σSq m s : ℝ → ℝ) (t : ℝ) :
    tclPower S σSq m s t = tclControlVar S σSq t + (tclControlMean S m s t) ^ 2 := by
  simp only [tclPower_apply, tclControlVar_apply, tclControlMean_apply, neg_sq]
theorem tclEnergy_def (S σSq m s : ℝ → ℝ) (t : ℝ) :
    tclEnergy S σSq m s t = ∫ u in (0 : ℝ)..t, tclPower S σSq m s u := by rfl

theorem tclDelta_pos {κ q : ℝ} (hpos : 0 < κ ^ 2 + q) : 0 < tclDelta κ q :=
  Real.sqrt_pos.mpr hpos

theorem tclDelta_sq {κ q : ℝ} (hnn : 0 ≤ κ ^ 2 + q) : tclDelta κ q ^ 2 = κ ^ 2 + q :=
  Real.sq_sqrt hnn

theorem tclR0_pos (κ q : ℝ) : 0 < tclR0 κ q := Real.exp_pos _

theorem tclR0_lt_one {κ q : ℝ} (hΔ : 0 < tclDelta κ q) : tclR0 κ q < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

private theorem hasDerivAt_exp_back (δ ρ t : ℝ) :
    HasDerivAt (fun s ↦ ρ * Real.exp (-2 * δ * (1 - s)))
      (2 * δ * (ρ * Real.exp (-2 * δ * (1 - t)))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * δ * (1 - s)) (2 * δ) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (-2 * δ)).congr_deriv (by ring)
  exact (hlin.exp.const_mul ρ).congr_deriv (by ring)

/-- **Step 1 (`SI:eq:St-scalar`)**: `tclSt κ q ρ` solves the scalar Riccati ODE
$\dot S_t = S_t^2 + 2\kappa S_t - q$. -/
theorem hasDerivAt_tclSt {κ q ρ t : ℝ} (hnn : 0 ≤ κ ^ 2 + q)
    (hden : 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    HasDerivAt (tclSt κ q ρ) ((tclSt κ q ρ t) ^ 2 + 2 * κ * tclSt κ q ρ t - q) t := by
  have hu := hasDerivAt_exp_back (tclDelta κ q) ρ t
  have hnum := (hasDerivAt_const t (1 : ℝ)).fun_add hu
  have hden' := (hasDerivAt_const t (1 : ℝ)).fun_sub hu
  have hq := (hasDerivAt_const t (-κ)).fun_add
    ((hnum.fun_div hden' hden).const_mul (tclDelta κ q))
  refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp [tclSt]; ring
  · dsimp [tclSt]
    set e := Real.exp (-2 * tclDelta κ q * (1 - t))
    field_simp [hden]
    linear_combination -(1 - ρ * e) ^ 2 * tclDelta_sq hnn

/-- Shooting-parameter relation $\rho = (S_1 + \kappa - \Delta)/(S_1 + \kappa + \Delta)$ and its
converse for $S_1$. -/
theorem tclSt_one_eq_rho {κ q ρ : ℝ} (hΔ : tclDelta κ q ≠ 0) (hρ : 1 - ρ ≠ 0) :
    ρ = (tclSt κ q ρ 1 + κ - tclDelta κ q) / (tclSt κ q ρ 1 + κ + tclDelta κ q) := by
  simp only [tclSt, sub_self, mul_zero, Real.exp_zero, mul_one]
  have h1 : (-κ + tclDelta κ q * (1 + ρ) / (1 - ρ)) + κ + tclDelta κ q =
      2 * tclDelta κ q / (1 - ρ) := by field_simp [hρ]; ring
  have h2 : (-κ + tclDelta κ q * (1 + ρ) / (1 - ρ)) + κ - tclDelta κ q =
      2 * tclDelta κ q * ρ / (1 - ρ) := by field_simp [hρ]; ring
  rw [h1, h2]; field_simp [hΔ, hρ]

theorem tclSt_one_of_rho {κ q S1 : ℝ} (hden : S1 + κ + tclDelta κ q ≠ 0) (hΔ : tclDelta κ q ≠ 0) :
    tclSt κ q ((S1 + κ - tclDelta κ q) / (S1 + κ + tclDelta κ q)) 1 = S1 := by
  simp only [tclSt, sub_self, mul_zero, Real.exp_zero, mul_one]
  have h1m : 1 - (S1 + κ - tclDelta κ q) / (S1 + κ + tclDelta κ q) ≠ 0 := by
    rw [sub_ne_zero]; intro h; rw [eq_div_iff hden] at h; exact hΔ (by linarith)
  field_simp [hden, h1m, hΔ]; ring

@[simp]
theorem tclSigma_zero (κ q ρ : ℝ) : tclSigma κ q ρ 0 = 0 := by simp [tclSigma]

@[simp]
theorem tclSigma_one (κ q ρ : ℝ) : tclSigma κ q ρ 1 = tclSigma1 κ q ρ := by
  simp only [tclSigma, tclSigma1, tclR0, mul_one, sub_self, mul_zero, Real.exp_zero]; ring

/-- **Step 2 (`SI:eq:Sigma1`)**: `tclSigma` solves $\dot\Sigma_t = -2(\kappa + S_t)\Sigma_t + 1$. -/
theorem hasDerivAt_tclSigma {κ q ρ t : ℝ} (hΔ : tclDelta κ q ≠ 0) (h0 : 1 - ρ * tclR0 κ q ≠ 0)
    (hden : 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    HasDerivAt (tclSigma κ q ρ) (-2 * (κ + tclSt κ q ρ t) * tclSigma κ q ρ t + 1) t := by
  let δ := tclDelta κ q
  have hδ : δ ≠ 0 := hΔ
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * δ * s) (-2 * δ * 1) t :=
    (hasDerivAt_id' t).const_mul (-2 * δ)
  have hf : HasDerivAt (fun s ↦ (1 - Real.exp (-2 * δ * s)) / (2 * δ))
      (Real.exp (-2 * δ * t)) t := by
    have he := hlin.exp
    exact (((hasDerivAt_const t (1 : ℝ)).fun_sub he).div_const (2 * δ)).congr_deriv
      (by field_simp [hδ]; ring)
  have hg : HasDerivAt (fun s ↦ (1 - ρ * Real.exp (-2 * δ * (1 - s))) / (1 - ρ * tclR0 κ q))
      ((-2 * δ * (ρ * Real.exp (-2 * δ * (1 - t)))) / (1 - ρ * tclR0 κ q)) t :=
    (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_exp_back δ ρ t)).div_const _).congr_deriv
      (by ring)
  refine (hf.fun_mul hg).congr_deriv ?_
  have hexp : Real.exp (-2 * tclDelta κ q * t) * Real.exp (-2 * tclDelta κ q * (1 - t)) =
      tclR0 κ q := by rw [← Real.exp_add, tclR0_def]; ring_nf
  dsimp [tclSt, tclSigma, δ]
  set e1 := Real.exp (-2 * tclDelta κ q * t)
  set e2 := Real.exp (-2 * tclDelta κ q * (1 - t))
  have hlhs : e1 * ((1 - ρ * e2) / (1 - ρ * tclR0 κ q)) +
      (1 - e1) / (2 * tclDelta κ q) * (-2 * tclDelta κ q * (ρ * e2) / (1 - ρ * tclR0 κ q)) =
      (e1 - ρ * e2) / (1 - ρ * tclR0 κ q) := by field_simp [hΔ, h0]; ring
  have hrhs : -2 * (κ + (-κ + tclDelta κ q * (1 + ρ * e2) / (1 - ρ * e2))) *
      ((1 - e1) / (2 * tclDelta κ q) * ((1 - ρ * e2) / (1 - ρ * tclR0 κ q))) + 1 =
      (e1 - ρ * e2 + ρ * (e1 * e2 - tclR0 κ q)) / (1 - ρ * tclR0 κ q) := by
    field_simp [hΔ, h0, hden]; ring
  rw [hlhs, hrhs, hexp, sub_self, mul_zero, add_zero]

@[simp]
theorem tclG_zero {κ q ρ : ℝ} (h0 : 1 - ρ * tclR0 κ q ≠ 0) : tclG κ q ρ 0 = 1 := by
  rw [tclG_def, mul_zero, Real.exp_zero, one_mul, sub_zero, mul_one, ← tclR0_def, div_self h0]

/-- Homogeneous integrating factor ODE $\dot g = (\kappa + S_t) g$. -/
theorem hasDerivAt_tclG {κ q ρ t : ℝ}
    (hden : 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    HasDerivAt (tclG κ q ρ) ((κ + tclSt κ q ρ t) * tclG κ q ρ t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ tclDelta κ q * s) (tclDelta κ q * 1) t :=
    (hasDerivAt_id' t).const_mul (tclDelta κ q)
  have hnum := (hlin.exp).mul_const (1 - ρ * tclR0 κ q)
  have hd := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_exp_back (tclDelta κ q) ρ t)
  refine (hnum.fun_div hd hden).congr_deriv ?_
  dsimp [tclG, tclSt] at hden ⊢
  set e1 := Real.exp (tclDelta κ q * t)
  set e2 := Real.exp (-2 * tclDelta κ q * (1 - t))
  field_simp [hden]; ring

private theorem continuousOn_tclG_Icc {κ q ρ : ℝ}
    (hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    ContinuousOn (tclG κ q ρ) (Set.Icc 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht ↦ hns t ht)

theorem tclG_pos_on_Icc {κ q ρ : ℝ}
    (hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < tclG κ q ρ t := by
  let d : ℝ → ℝ := fun u ↦ 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - u))
  have hd_cont : Continuous d := by fun_prop
  have hd0 : d 0 ≠ 0 := hns 0 ⟨le_rfl, zero_le_one⟩
  intro t ht
  have hsgn : 0 < d 0 * d t := by
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · have hdt : d t < 0 := by
        by_contra hge
        obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc ht.1 hd_cont.continuousOn
          ⟨hneg.le, not_lt.mp hge⟩
        exact hns c ⟨hc.1, hc.2.trans ht.2⟩ hcz
      exact mul_pos_of_neg_of_neg hneg hdt
    · have hdt : 0 < d t := by
        by_contra hle
        obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' ht.1 hd_cont.continuousOn
          ⟨not_lt.mp hle, hpos.le⟩
        exact hns c ⟨hc.1, hc.2.trans ht.2⟩ hcz
      exact mul_pos hpos hdt
  rw [tclG_def, show 1 - ρ * tclR0 κ q = d 0 by simp [d, tclR0], mul_div_assoc]
  exact mul_pos (Real.exp_pos _) (div_pos_iff.mpr (by
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · exact Or.inr ⟨hneg, neg_of_mul_pos_right hsgn hneg.le⟩
    · exact Or.inl ⟨hpos, pos_of_mul_pos_right hsgn hpos.le⟩))

/-- Integrating-factor uniqueness: any solution $\Sigma_t$ to $\dot\Sigma_t = -2(\kappa+S_t)
\Sigma_t + 1$, $\Sigma_0 = 0$ equals `tclSigma` on $[0, 1]$ and `tclSigma1` at $t = 1$. -/
theorem tclSigma_ode_unique {κ q ρ : ℝ} {Sig : ℝ → ℝ} (hΔ : tclDelta κ q ≠ 0)
    (hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0)
    (hSig0 : Sig 0 = 0)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Sig (-2 * (κ + tclSt κ q ρ t) * Sig t + 1) t) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Sig t = tclSigma κ q ρ t) ∧ Sig 1 = tclSigma1 κ q ρ := by
  have h0 : 1 - ρ * tclR0 κ q ≠ 0 := by simpa [tclR0_def] using hns 0 ⟨le_rfl, zero_le_one⟩
  let h : ℝ → ℝ := fun t ↦ (tclG κ q ρ t) ^ 2 * (Sig t - tclSigma κ q ρ t)
  have hI : ∀ t ∈ Set.Icc (0 : ℝ) 1, Sig t = tclSigma κ q ρ t := fun t ht ↦ by
    have hderiv : ∀ u ∈ Set.uIcc 0 t, HasDerivAt h 0 u := fun u hu ↦ by
      rw [Set.uIcc_of_le ht.1] at hu
      have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans ht.2⟩
      have hgu := hasDerivAt_tclG (κ := κ) (q := q) (ρ := ρ) (hns u hu1)
      have hsu := hasDerivAt_tclSigma hΔ h0 (hns u hu1)
      refine ((hgu.fun_pow 2).fun_mul ((hode u hu1).fun_sub hsu)).congr_deriv (by ring)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at heq
    have hht : h t = 0 := by
      have hh0 : h 0 = 0 := by simp [h, hSig0]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hht).resolve_left
      (pow_ne_zero 2 (tclG_pos_on_Icc hns t ht).ne'))
  exact ⟨hI, by rw [hI 1 ⟨zero_le_one, le_rfl⟩, tclSigma_one]⟩

private theorem tanh_eq_one_sub_exp_div (δ : ℝ) :
    Real.tanh δ = (1 - Real.exp (-2 * δ)) / (1 + Real.exp (-2 * δ)) := by
  rw [Real.tanh_eq]
  have h1 : Real.exp δ ≠ 0 := (Real.exp_pos δ).ne'
  have h2 : Real.exp (-δ) = Real.exp (-2 * δ) * Real.exp δ := by rw [← Real.exp_add]; ring_nf
  rw [h2]; field_simp

private theorem sigma1_rho_alg {A r0 δ : ℝ} (h1r0 : 1 - r0 ≠ 0) (hAr0 : A * r0 - 1 ≠ 0) :
    ((1 - (A - 1) / (A * r0 - 1)) / (1 - ((A - 1) / (A * r0 - 1)) * r0)) *
      ((1 - r0) / (2 * δ)) = A * (1 - r0) / (2 * δ) := by
  have hnum : 1 - (A - 1) / (A * r0 - 1) = A * (r0 - 1) / (A * r0 - 1) := by
    field_simp [hAr0]; ring
  have hd : 1 - ((A - 1) / (A * r0 - 1)) * r0 = (r0 - 1) / (A * r0 - 1) := by
    field_simp [hAr0]; ring
  have hr01 : r0 - 1 ≠ 0 := fun h ↦ h1r0 (by linarith)
  rw [hnum, hd, div_div_div_cancel_right₀ hAr0, mul_div_cancel_right₀ A hr01, mul_div_assoc']

/-- **Sharp characterization of $\rho \in (-1, 1)$**: for $0 < \Delta$ and
$0 < \sigma^{(\mathrm{tar})}$, $\rho = (A - 1)/(A r_0 - 1) \in (-1, 1)$ solving
$\Sigma_1(\rho) = (\sigma^{(\mathrm{tar})})^2$ **iff**
$(\sigma^{(\mathrm{tar})})^2 < \tanh(\Delta)/\Delta$, and is then unique in $(-1, 1)$. -/
theorem tclRhoFormula_mem_Ioo_and_sigma1_iff {κ q σTar : ℝ}
    (hΔ : 0 < tclDelta κ q) (hσ : 0 < σTar) :
    let A := tclShootingA κ q σTar
    let r0 := tclR0 κ q
    let ρ := tclRhoFormula A r0
    ((ρ ∈ Set.Ioo (-1) 1 ∧ tclSigma1 κ q ρ = σTar ^ 2) ↔
      σTar ^ 2 < Real.tanh (tclDelta κ q) / tclDelta κ q) ∧
    (∀ ρ' ∈ Set.Ioo (-1) 1, tclSigma1 κ q ρ' = σTar ^ 2 → ρ' = ρ) := by
  intro A r0 ρ
  have hr0_pos : 0 < r0 := tclR0_pos κ q
  have hr0_lt : r0 < 1 := tclR0_lt_one hΔ
  have h1r0 : 0 < 1 - r0 := sub_pos.mpr hr0_lt
  have h1r0' : 1 - tclR0 κ q ≠ 0 := h1r0.ne'
  have hA_pos : 0 < A := by dsimp [A, tclShootingA]; positivity
  have hA_lt_iff : σTar ^ 2 < Real.tanh (tclDelta κ q) / tclDelta κ q ↔ A < 2 / (1 + r0) := by
    rw [tanh_eq_one_sub_exp_div]; dsimp [A, tclShootingA, r0]; rw [← tclR0_def]
    rw [lt_div_iff₀ hΔ, lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + tclR0 κ q),
      div_lt_div_iff₀ h1r0 (by positivity : (0 : ℝ) < 1 + tclR0 κ q)]
    constructor <;> intro h <;> linarith
  have huniq : ∀ ρ' ∈ Set.Ioo (-1) 1, tclSigma1 κ q ρ' = σTar ^ 2 → ρ' = ρ := by
    intro ρ' hρ' hs
    have hden' : 0 < 1 - ρ' * r0 := by nlinarith [hρ'.1, hρ'.2, hr0_pos, hr0_lt]
    have hden'' : 1 - ρ' * tclR0 κ q ≠ 0 := hden'.ne'
    have hrel : (1 - ρ') / (1 - ρ' * r0) = A := by
      dsimp [A, tclShootingA, r0] at hden' ⊢
      rw [← hs, tclSigma1_def]; field_simp [hΔ.ne', h1r0', hden'']
    have heq : ρ' * (A * r0 - 1) = A - 1 := by
      rw [div_eq_iff hden'.ne'] at hrel; linarith
    have hAr0 : A * r0 - 1 ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at heq; nlinarith [hr0_lt]
    dsimp [ρ]; rw [tclRhoFormula_def, ← heq, mul_div_cancel_right₀ _ hAr0]
  refine ⟨⟨?_, ?_⟩, huniq⟩
  · rintro ⟨hmem, hs⟩
    have hden : 1 - ρ * r0 ≠ 0 := by nlinarith [hmem.1, hmem.2, hr0_pos, hr0_lt]
    have hden' : 1 - ρ * tclR0 κ q ≠ 0 := hden
    have hrel : (1 - ρ) / (1 - ρ * r0) = A := by
      dsimp [A, tclShootingA, r0] at hden ⊢
      rw [← hs, tclSigma1_def]; field_simp [hΔ.ne', h1r0', hden']
    have hAr0_pos : 0 < 1 - A * r0 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with hz | hneg
      · have hρ0 : ρ = 0 := by
          dsimp [ρ, tclRhoFormula]; rw [show A * r0 = 1 by linarith, sub_self, div_zero]
        rw [hρ0, sub_zero, zero_mul, sub_zero, div_one] at hrel; nlinarith [hr0_lt]
      · have hdenA' : 1 - A * r0 ≠ 0 := hneg.ne
        have h1m : 1 - ρ = A * (1 - r0) / (1 - A * r0) := by
          dsimp [ρ, tclRhoFormula]; field_simp [show A * r0 - 1 ≠ 0 by linarith, hdenA']; ring
        have : 1 - ρ < 0 := h1m ▸ div_neg_of_pos_of_neg (mul_pos hA_pos h1r0) hneg
        linarith [hmem.2]
    have h1p : 0 < 1 + ρ := by linarith [hmem.1]
    have h1p_eq : 1 + ρ = (2 - A * (1 + r0)) / (1 - A * r0) := by
      dsimp [ρ, tclRhoFormula]
      field_simp [show A * r0 - 1 ≠ 0 by linarith, hAr0_pos.ne']; ring
    rw [h1p_eq, lt_div_iff₀ hAr0_pos, zero_mul] at h1p
    exact hA_lt_iff.mpr (by rw [lt_div_iff₀ (by positivity)]; linarith)
  · intro hlt
    have hA1r0 : A * (1 + r0) < 2 := (lt_div_iff₀ (by positivity)).mp (hA_lt_iff.mp hlt)
    have h1Ar0 : 0 < 1 - A * r0 := by nlinarith [hr0_lt, hA_pos]
    have hdenA : A * r0 - 1 ≠ 0 := by linarith
    have hmem : ρ ∈ Set.Ioo (-1) 1 := by
      have h1p : 0 < 1 + ρ := by
        rw [show 1 + ρ = (2 - A * (1 + r0)) / (1 - A * r0) by
          dsimp [ρ, tclRhoFormula]; field_simp [hdenA, h1Ar0.ne']; ring]
        exact div_pos (by linarith) h1Ar0
      have h1m : 0 < 1 - ρ := by
        rw [show 1 - ρ = A * (1 - r0) / (1 - A * r0) by
          dsimp [ρ, tclRhoFormula]; field_simp [hdenA, h1Ar0.ne']; ring]
        exact div_pos (mul_pos hA_pos h1r0) h1Ar0
      exact ⟨by linarith, by linarith⟩
    refine ⟨hmem, ?_⟩
    rw [tclSigma1_def, show tclR0 κ q = r0 by rfl, show ρ = (A - 1) / (A * r0 - 1) from rfl,
      sigma1_rho_alg h1r0.ne' hdenA]
    dsimp [A, tclShootingA, r0]
    field_simp [hΔ.ne', h1r0']

/-- Super-pole regime $(\sigma^{(\mathrm{tar})})^2 > (e^{2\Delta} - 1)/(2\Delta)$: $\rho >
r_0^{-1}$, nonsingular on $[0, 1]$, and $\Sigma_1(\rho) = (\sigma^{(\mathrm{tar})})^2$. -/
theorem tclRhoFormula_gt_inv_r0_of_gt {κ q σTar : ℝ} (hΔ : 0 < tclDelta κ q)
    (hgt : (Real.exp (2 * tclDelta κ q) - 1) / (2 * tclDelta κ q) < σTar ^ 2) :
    let A := tclShootingA κ q σTar
    let r0 := tclR0 κ q
    let ρ := tclRhoFormula A r0
    r0⁻¹ < ρ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) < 0) ∧
      tclSigma1 κ q ρ = σTar ^ 2 := by
  intro A r0 ρ
  have hr0_pos : 0 < r0 := tclR0_pos κ q
  have hr0_lt : r0 < 1 := tclR0_lt_one hΔ
  have h1r0 : 0 < 1 - r0 := sub_pos.mpr hr0_lt
  have hexp_inv : Real.exp (2 * tclDelta κ q) = r0⁻¹ := by
    dsimp [r0]; rw [tclR0_def, ← Real.exp_neg]; ring_nf
  have hAr0 : 1 < A * r0 := by
    dsimp [A, tclShootingA]
    rw [hexp_inv, div_lt_iff₀ (by positivity)] at hgt
    rw [div_mul_eq_mul_div, one_lt_div h1r0]
    have h1 : (r0⁻¹ - 1) * r0 = 1 - r0 := by field_simp [hr0_pos.ne']
    nlinarith [mul_pos hr0_pos (by positivity : 0 < 2 * tclDelta κ q)]
  have hdenA : 0 < A * r0 - 1 := sub_pos.mpr hAr0
  have hρ_gt : r0⁻¹ < ρ := by
    dsimp [ρ, tclRhoFormula]; rw [lt_div_iff₀ hdenA]
    have h1 : r0⁻¹ * (A * r0 - 1) = A - r0⁻¹ := by field_simp [hr0_pos.ne']
    have h2 : (1 : ℝ) < r0⁻¹ := (one_lt_inv₀ hr0_pos).mpr hr0_lt
    linarith
  have hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) < 0 := by
    intro t ht
    have hle : r0 ≤ Real.exp (-2 * tclDelta κ q * (1 - t)) := by
      dsimp [r0]; rw [tclR0_def, Real.exp_le_exp]; nlinarith [ht.1, ht.2, hΔ]
    have hρ_pos : 0 < ρ := lt_trans (inv_pos.mpr hr0_pos) hρ_gt
    have : 1 < ρ * r0 := (inv_lt_iff_one_lt_mul₀ hr0_pos).mp hρ_gt
    nlinarith
  refine ⟨hρ_gt, hns, ?_⟩
  rw [tclSigma1_def, show tclR0 κ q = r0 by rfl, show ρ = (A - 1) / (A * r0 - 1) from rfl,
    sigma1_rho_alg h1r0.ne' hdenA.ne']
  dsimp [A, tclShootingA, r0]
  have h1r0' : 1 - tclR0 κ q ≠ 0 := h1r0.ne'
  field_simp [hΔ.ne', h1r0']

/-- **Formalized counterexample (shooting parameter)**: at
$\kappa = 1, q = 0, \sigma^{(\mathrm{tar})} = 1$, $\rho < -1$; at
$(\sigma^{(\mathrm{tar})})^2 = (e^2 - 1)/2$, the denominator $A r_0 - 1$ vanishes. -/
theorem erratum1_counterexample_rho_not_mem_Ioo :
    tclRhoFormula (tclShootingA 1 0 1) (tclR0 1 0) < -1 ∧
      tclRhoFormula (tclShootingA 1 0 1) (tclR0 1 0) ∉ Set.Ioo (-1) 1 := by
  have hΔ : tclDelta 1 0 = 1 := by simp [tclDelta]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have h := Real.exp_one_gt_two
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := mul_lt_mul'' h h (by positivity) (by positivity)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hr0_lt : tclR0 1 0 < 1 / 4 := by
    rw [tclR0_def, hΔ, show -2 * (1 : ℝ) = -2 by ring, Real.exp_neg,
      inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
    linarith
  have hr0_pos : 0 < tclR0 1 0 := tclR0_pos 1 0
  have h1r0 : 0 < 1 - tclR0 1 0 := by linarith
  have hA : tclShootingA 1 0 1 = 2 / (1 - tclR0 1 0) := by simp [tclShootingA, hΔ]
  have hden_neg : 2 / (1 - tclR0 1 0) * tclR0 1 0 - 1 < 0 := by
    rw [div_mul_eq_mul_div, sub_lt_zero, div_lt_one h1r0]; linarith
  have hlt : tclRhoFormula (tclShootingA 1 0 1) (tclR0 1 0) < -1 := by
    rw [tclRhoFormula_def, hA, div_lt_iff_of_neg hden_neg]
    rw [show 2 / (1 - tclR0 1 0) - 1 = (1 + tclR0 1 0) / (1 - tclR0 1 0) by
      field_simp [h1r0.ne']; ring,
      show (-1 : ℝ) * (2 / (1 - tclR0 1 0) * tclR0 1 0 - 1) =
        (1 - 3 * tclR0 1 0) / (1 - tclR0 1 0) by field_simp [h1r0.ne']; ring,
      div_lt_div_iff_of_pos_right h1r0]
    linarith
  exact ⟨hlt, fun hmem ↦ by linarith [hmem.1]⟩

theorem erratum1_counterexample_denom_zero :
    let σTar := Real.sqrt ((Real.exp 2 - 1) / 2)
    0 < σTar ∧ tclShootingA 1 0 σTar * tclR0 1 0 - 1 = 0 := by
  intro σTar
  have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
  have hpos : 0 < (Real.exp 2 - 1) / 2 := by linarith
  have hΔ : tclDelta 1 0 = 1 := by simp [tclDelta]
  have hr0 : tclR0 1 0 = Real.exp (-2) := by simp [tclR0, hΔ]
  have h1r0 : 1 - Real.exp (-2) ≠ 0 := by
    rw [← hr0]; exact (sub_pos.mpr (tclR0_lt_one (by rw [hΔ]; exact one_pos))).ne'
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
  rw [tclShootingA_def, hΔ, Real.sq_sqrt hpos.le, hr0]
  have h2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
  rw [show 2 * 1 * ((Real.exp 2 - 1) / 2) / (1 - Real.exp (-2)) * Real.exp (-2) - 1 =
    ((Real.exp 2 * Real.exp (-2) - Real.exp (-2)) - (1 - Real.exp (-2))) / (1 - Real.exp (-2))
    by field_simp [h1r0], h2]
  simp

@[simp]
theorem tclMeanMF_zero (κ mTar : ℝ) : tclMeanMF κ mTar 0 = 0 := by simp [tclMeanMF]

@[simp]
theorem tclMeanMF_one {κ : ℝ} (hκ : κ ≠ 0) (mTar : ℝ) : tclMeanMF κ mTar 1 = mTar := by
  simp [tclMeanMF, Real.sinh_ne_zero.mpr hκ]

theorem hasDerivAt_tclMeanMF (κ mTar t : ℝ) :
    HasDerivAt (tclMeanMF κ mTar) (κ * mTar * Real.cosh (κ * t) / Real.sinh κ) t :=
  ((((Real.hasDerivAt_sinh (κ * t)).comp t (((hasDerivAt_id t).const_mul κ).congr_deriv
    (by ring))).const_mul mTar).div_const (Real.sinh κ)).congr_deriv (by ring)

theorem hasDerivAt_tclMeanMF_deriv (κ mTar t : ℝ) :
    HasDerivAt (fun u ↦ κ * mTar * Real.cosh (κ * u) / Real.sinh κ)
      (κ ^ 2 * tclMeanMF κ mTar t) t :=
  ((((Real.hasDerivAt_cosh (κ * t)).comp t (((hasDerivAt_id t).const_mul κ).congr_deriv
    (by ring))).const_mul (κ * mTar)).div_const (Real.sinh κ)).congr_deriv
      (by dsimp [tclMeanMF]; ring)

theorem tclMeanMF_ode (κ q ρ mTar t : ℝ) :
    HasDerivAt (tclMeanMF κ mTar)
      (-(κ + tclSt κ q ρ t) * tclMeanMF κ mTar t - tclLinCoeffMF κ q ρ mTar t) t :=
  (hasDerivAt_tclMeanMF κ mTar t).congr_deriv (by dsimp [tclLinCoeffMF]; ring)

theorem hasDerivAt_tclLinCoeffMF {κ q ρ mTar t : ℝ} (hnn : 0 ≤ κ ^ 2 + q)
    (hden : 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    HasDerivAt (tclLinCoeffMF κ q ρ mTar)
      (q * tclMeanMF κ mTar t + (κ + tclSt κ q ρ t) * tclLinCoeffMF κ q ρ mTar t) t := by
  have hd1 := (hasDerivAt_tclMeanMF_deriv κ mTar t).neg
  have hd2 := ((hasDerivAt_const t κ).fun_add (hasDerivAt_tclSt hnn hden)).fun_mul
    (hasDerivAt_tclMeanMF κ mTar t)
  refine (hd1.fun_sub hd2).congr_deriv ?_; dsimp [tclLinCoeffMF]; ring

/-- Two-point BVP uniqueness for $\ddot m_t = \kappa^2 m_t$ on $[0, 1]$ with $m_0 = 0$ and
$m_1 = m^{(\mathrm{tar})}$ (`SI:eq:mt-mf`). -/
theorem tclMeanMF_bvp_unique {κ mTar : ℝ} (hκ : κ ≠ 0) {m m' : ℝ → ℝ}
    (hm_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt m (m' t) t)
    (hm'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt m' (κ ^ 2 * m t) t)
    (hm0 : m 0 = 0) (hm1 : m 1 = mTar) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, m t = tclMeanMF κ mTar t := by
  let δ : ℝ → ℝ := fun t ↦ m t - tclMeanMF κ mTar t
  let δ' : ℝ → ℝ := fun t ↦ m' t - κ * mTar * Real.cosh (κ * t) / Real.sinh κ
  have hδ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt δ (δ' t) t := fun t ht ↦
    (hm_deriv t ht).fun_sub (hasDerivAt_tclMeanMF κ mTar t)
  have hδ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt δ' (κ ^ 2 * δ t) t := fun t ht ↦
    ((hm'_deriv t ht).fun_sub (hasDerivAt_tclMeanMF_deriv κ mTar t)).congr_deriv (by
      dsimp [δ]; ring)
  have hδ0 : δ 0 = 0 := by simp [δ, hm0]
  have hδ1 : δ 1 = 0 := by simp [δ, hm1, tclMeanMF_one hκ]
  let F : ℝ → ℝ := fun t ↦ δ t * (δ' t + κ * δ t)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((δ' t + κ * δ t) ^ 2) t :=
    fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ((hδ_deriv t ht).fun_mul
        ((hδ'_deriv t ht).fun_add ((hδ_deriv t ht).const_mul κ))).congr_deriv (by ring)
  have hδ_cont : ContinuousOn δ (Set.Icc 0 1) := fun t ht ↦
    (hδ_deriv t ht).continuousAt.continuousWithinAt
  have hδ'_cont : ContinuousOn δ' (Set.Icc 0 1) := fun t ht ↦
    (hδ'_deriv t ht).continuousAt.continuousWithinAt
  have hint_cont : ContinuousOn (fun t ↦ (δ' t + κ * δ t) ^ 2) (Set.Icc 0 1) :=
    (hδ'_cont.add (hδ_cont.const_mul κ)).pow 2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hint_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [show F 1 = 0 by simp [F, hδ1], show F 0 = 0 by simp [F, hδ0], sub_self] at hFTC
  have hsq0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (δ' t + κ * δ t) ^ 2 = 0 := fun t ht ↦ by
    by_contra hne
    have hpos := intervalIntegral.integral_pos zero_lt_one hint_cont
      (fun _ _ ↦ sq_nonneg _) ⟨t, ht, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)⟩
    linarith
  have hode0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, δ' t + κ * δ t = 0 := fun t ht ↦
    sq_eq_zero_iff.mp (hsq0 t ht)
  intro t ht
  have hexp_deriv : ∀ u ∈ Set.uIcc 0 t,
      HasDerivAt (fun s ↦ Real.exp (κ * s) * δ s) 0 u := fun u hu ↦ by
    rw [Set.uIcc_of_le ht.1] at hu
    have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans ht.2⟩
    have he := (((hasDerivAt_id' u).const_mul κ).congr_deriv (by ring)).exp
    refine (he.fun_mul (hδ_deriv u hu1)).congr_deriv ?_
    have h0 := hode0 u hu1
    have h0' : m' u - κ * mTar * Real.cosh (κ * u) / Real.sinh κ +
        κ * (m u - tclMeanMF κ mTar u) = 0 := h0
    dsimp [δ]
    linear_combination Real.exp (κ * u) * h0'
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hexp_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_zero, mul_zero, Real.exp_zero, one_mul, hδ0, sub_zero] at hI
  exact sub_eq_zero.mp ((mul_eq_zero.mp hI.symm).resolve_left (Real.exp_pos _).ne')

/-- Two-point BVP uniqueness for $\ddot m_t = \kappa^2 m_t$ with interior derivatives on $(0, 1)$
and continuity up to the endpoints $[0, 1]$. -/
theorem tclMeanMF_bvp_unique_Ioo {κ mTar : ℝ} (hκ : κ ≠ 0) {m m' : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Set.Icc 0 1))
    (hm_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m (m' t) t)
    (hm'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt m' (κ ^ 2 * m t) t)
    (hm0 : m 0 = 0) (hm1 : m 1 = mTar) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, m t = tclMeanMF κ mTar t := by
  let g : ℝ → ℝ := fun t ↦ m t - tclMeanMF κ mTar t
  let g' : ℝ → ℝ := fun t ↦ m' t - deriv (tclMeanMF κ mTar) t
  have hmMF_deriv : ∀ t, HasDerivAt (tclMeanMF κ mTar)
      (κ * mTar * Real.cosh (κ * t) / Real.sinh κ) t := hasDerivAt_tclMeanMF κ mTar
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hd := (hm_deriv t ht).fun_sub (hmMF_deriv t)
    rw [← (hmMF_deriv t).deriv] at hd
    exact hd
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (κ ^ 2 * g t) t := fun t ht ↦ by
    have h1 := (hm'_deriv t ht).fun_sub (hasDerivAt_tclMeanMF_deriv κ mTar t)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      dsimp [g']; rw [(hmMF_deriv u).deriv])).congr_deriv ?_
    dsimp [g]; ring
  let u : ℝ → ℝ := fun t ↦ Real.exp (-κ * t) * (g' t + κ * g t)
  let v : ℝ → ℝ := fun t ↦ Real.exp (κ * t) * (g' t - κ * g t)
  have hu_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u 0 t := fun t ht ↦ by
    have he := ((hasDerivAt_id t).const_mul (-κ)).exp
    refine (he.fun_mul ((hg'_deriv t ht).fun_add ((hg_deriv t ht).const_mul κ))).congr_deriv ?_
    ring
  have hv_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v 0 t := fun t ht ↦ by
    have he := ((hasDerivAt_id t).const_mul κ).exp
    refine (he.fun_mul ((hg'_deriv t ht).fun_sub ((hg_deriv t ht).const_mul κ))).congr_deriv ?_
    ring
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hu_deriv t ht).deriv)
  obtain ⟨B, hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hv_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hv_deriv t ht).deriv)
  have hg_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      g t = (A * Real.exp (κ * t) - B * Real.exp (-κ * t)) / (2 * κ) := fun t ht ↦ by
    have hAt : Real.exp (-κ * t) * (g' t + κ * g t) = A := hA t ht
    have hBt : Real.exp (κ * t) * (g' t - κ * g t) = B := hB t ht
    have h1 : g' t + κ * g t = A * Real.exp (κ * t) := by
      have hp : Real.exp (-κ * t) * Real.exp (κ * t) = 1 := by rw [← Real.exp_add]; simp
      calc g' t + κ * g t = (Real.exp (-κ * t) * Real.exp (κ * t)) * (g' t + κ * g t) := by
            rw [hp, one_mul]
        _ = Real.exp (κ * t) * (Real.exp (-κ * t) * (g' t + κ * g t)) := by ring
        _ = A * Real.exp (κ * t) := by rw [hAt]; ring
    have h2 : g' t - κ * g t = B * Real.exp (-κ * t) := by
      have hp : Real.exp (κ * t) * Real.exp (-κ * t) = 1 := by rw [← Real.exp_add]; simp
      calc g' t - κ * g t = (Real.exp (κ * t) * Real.exp (-κ * t)) * (g' t - κ * g t) := by
            rw [hp, one_mul]
        _ = Real.exp (-κ * t) * (Real.exp (κ * t) * (g' t - κ * g t)) := by ring
        _ = B * Real.exp (-κ * t) := by rw [hBt]; ring
    have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
    calc g t = ((g' t + κ * g t) - (g' t - κ * g t)) / (2 * κ) := by
          field_simp [h2κ]; ring
      _ = (A * Real.exp (κ * t) - B * Real.exp (-κ * t)) / (2 * κ) := by rw [h1, h2]
  have hmMF_cont : Continuous (tclMeanMF κ mTar) := by unfold tclMeanMF; fun_prop
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := hm_cont.sub hmMF_cont.continuousOn
  let rhs : ℝ → ℝ := fun t ↦ (A * Real.exp (κ * t) - B * Real.exp (-κ * t)) / (2 * κ)
  have hrhs_cont : Continuous rhs := by dsimp [rhs]; fun_prop
  have hclosure : (Set.Icc (0 : ℝ) 1) ⊆ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
  have hg_Icc : Set.EqOn g rhs (Set.Icc (0 : ℝ) 1) :=
    Set.EqOn.of_subset_closure hg_Ioo hg_cont hrhs_cont.continuousOn
      Set.Ioo_subset_Icc_self hclosure
  have hg0 : g 0 = 0 := by simp [g, hm0]
  have hg1 : g 1 = 0 := by simp [g, hm1, tclMeanMF_one hκ]
  have hrhs0 : rhs 0 = 0 := (hg_Icc ⟨le_rfl, zero_le_one⟩).symm.trans hg0
  have hrhs1 : rhs 1 = 0 := (hg_Icc ⟨zero_le_one, le_rfl⟩).symm.trans hg1
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
  have hAB : A = B := by
    have h0' : (A - B) / (2 * κ) = 0 := by simpa [rhs] using hrhs0
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0').resolve_right h2κ)
  have hA0 : A = 0 := by
    have h1' : A * (Real.exp κ - Real.exp (-κ)) / (2 * κ) = 0 := by
      have hr : rhs 1 = A * (Real.exp κ - Real.exp (-κ)) / (2 * κ) := by
        dsimp [rhs]; rw [hAB]; ring_nf
      rwa [hr] at hrhs1
    have hmul : A * (Real.exp κ - Real.exp (-κ)) = 0 := (div_eq_zero_iff.mp h1').resolve_right h2κ
    have hexp_ne : Real.exp κ - Real.exp (-κ) ≠ 0 := by
      intro hsub
      have hkeq : κ = -κ := Real.exp_injective (sub_eq_zero.mp hsub)
      exact hκ (by linarith)
    exact (mul_eq_zero.mp hmul).resolve_right hexp_ne
  have hB0 : B = 0 := hAB.symm.trans hA0
  intro t ht
  have ht_eq := hg_Icc ht
  have hrhs_zero : rhs t = 0 := by simp [rhs, hA0, hB0]
  exact sub_eq_zero.mp (ht_eq.trans hrhs_zero)

/-- First-order coupled mean-block BVP uniqueness (`SI:eq:riccati-s`--`SI:eq:mean-ode` with
`m 0 = 0`, `m 1 = mTar`): any solution `(m, s)` on `[0, 1]` coincides with
`(tclMeanMF, tclLinCoeffMF)`. -/
theorem tclMeanMF_meanBlock_unique {κ q ρ mTar : ℝ} (hκ : κ ≠ 0) (hnn : 0 ≤ κ ^ 2 + q)
    (hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0)
    {m s : ℝ → ℝ}
    (hm_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt m (-(κ + tclSt κ q ρ t) * m t - s t) t)
    (hs_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt s (q * m t + (κ + tclSt κ q ρ t) * s t) t)
    (hm0 : m 0 = 0) (hm1 : m 1 = mTar) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, m t = tclMeanMF κ mTar t ∧ s t = tclLinCoeffMF κ q ρ mTar t := by
  let m' : ℝ → ℝ := fun t ↦ -(κ + tclSt κ q ρ t) * m t - s t
  have hm'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt m' (κ ^ 2 * m t) t := fun t ht ↦ by
    have hS := hasDerivAt_tclSt (ρ := ρ) hnn (hns t ht)
    refine (((((hasDerivAt_const t κ).fun_add hS).neg).fun_mul (hm_ode t ht)).fun_sub
      (hs_ode t ht)).congr_deriv ?_
    dsimp [m']; ring
  have hm_eq := tclMeanMF_bvp_unique hκ hm_ode hm'_deriv hm0 hm1
  intro t ht
  refine ⟨hm_eq t ht, ?_⟩
  have hdw₁ : HasDerivWithinAt m (-(κ + tclSt κ q ρ t) * m t - s t) (Set.Icc 0 1) t :=
    (hm_ode t ht).hasDerivWithinAt
  have hdw₂ : HasDerivWithinAt m (κ * mTar * Real.cosh (κ * t) / Real.sinh κ) (Set.Icc 0 1) t :=
    (hasDerivAt_tclMeanMF κ mTar t).hasDerivWithinAt.congr
      (fun u hu ↦ hm_eq u hu) (hm_eq t ht)
  have hud := uniqueDiffOn_Icc zero_lt_one t ht
  have hdeq : -(κ + tclSt κ q ρ t) * m t - s t = κ * mTar * Real.cosh (κ * t) / Real.sinh κ := by
    rw [← hdw₁.derivWithin hud, hdw₂.derivWithin hud]
  rw [hm_eq t ht] at hdeq
  rw [tclLinCoeffMF_def]; linarith

/-- **Formalized counterexample (IA integrating factor)**: `tclJPaper` disagrees with
`tclJTrue` at $(1,0,0,1)$, fails to satisfy $\dot J = 1/g(t)$ for $t \neq 0$, and violates the IA
costate ODE for $q=1, \bar m=1$. -/
theorem erratum2_jPaper_ne_true_at_one :
    tclJPaper 1 0 0 1 = (1 - Real.exp (-2)) / 2 ∧
      tclJTrue 1 0 0 1 = 1 - Real.exp (-1) ∧
      tclJPaper 1 0 0 1 ≠ tclJTrue 1 0 0 1 := by
  have hΔ : tclDelta 1 0 = 1 := by simp [tclDelta]
  have hp : tclJPaper 1 0 0 1 = (1 - Real.exp (-2)) / 2 := by simp [tclJPaper, hΔ]
  have ht : tclJTrue 1 0 0 1 = 1 - Real.exp (-1) := by simp [tclJTrue, hΔ]
  refine ⟨hp, ht, fun heq ↦ ?_⟩
  rw [hp, ht, show Real.exp (-2) = Real.exp (-1) ^ 2 by rw [sq, ← Real.exp_add]; norm_num] at heq
  have h1 : Real.exp (-1) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

theorem erratum2_jPaper_not_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    ¬ HasDerivAt (tclJPaper 1 0 0) (1 / tclG 1 0 0 t) t := by
  intro h
  have hΔ : tclDelta 1 0 = 1 := by simp [tclDelta]
  have htrue : HasDerivAt (tclJPaper 1 0 0) (Real.exp (-2 * t)) t := by
    rw [show tclJPaper 1 0 0 = fun u ↦ (1 - Real.exp (-2 * u)) / 2 by
      funext u; simp [tclJPaper, hΔ]]
    have he := ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
    exact (((hasDerivAt_const t (1 : ℝ)).fun_sub he).div_const 2).congr_deriv (by ring)
  have heq := h.unique htrue
  rw [show 1 / tclG 1 0 0 t = Real.exp (-t) by simp [tclG, hΔ, Real.exp_neg]] at heq
  exact ht (by linarith [Real.exp_injective heq])

theorem erratum2_sPaper_violates_ia_ode (s0 : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ¬ HasDerivAt (fun u ↦ tclG 1 1 0 u * (s0 + 1 * 1 * tclJPaper 1 1 0 u))
      (1 * 1 + (1 + tclSt 1 1 0 t) * (tclG 1 1 0 t * (s0 + 1 * 1 * tclJPaper 1 1 0 t))) t := by
  intro h
  let δ := tclDelta 1 1
  have hδ_pos : 0 < δ := tclDelta_pos (by norm_num)
  have hG : HasDerivAt (tclG 1 1 0) ((1 + tclSt 1 1 0 t) * tclG 1 1 0 t) t :=
    hasDerivAt_tclG (by simp)
  have hJ : HasDerivAt (tclJPaper 1 1 0) (Real.exp (-2 * δ * t)) t := by
    rw [show tclJPaper 1 1 0 = fun u ↦ (1 - Real.exp (-2 * δ * u)) / (2 * δ) by
      funext u; simp [tclJPaper, δ]]
    have he := ((hasDerivAt_id' t).const_mul (-2 * δ)).exp
    exact (((hasDerivAt_const t (1 : ℝ)).fun_sub he).div_const (2 * δ)).congr_deriv
      (by field_simp [hδ_pos.ne']; ring)
  have hS0 : HasDerivAt (fun u ↦ s0 + 1 * 1 * tclJPaper 1 1 0 u) (Real.exp (-2 * δ * t)) t := by
    refine ((hasDerivAt_const t s0).fun_add (hJ.const_mul (1 * 1))).congr_deriv ?_
    ring
  have heq := h.unique (hG.fun_mul hS0)
  have h1 : tclG 1 1 0 t * Real.exp (-2 * δ * t) = 1 := by
    linarith
  rw [show tclG 1 1 0 t = Real.exp (δ * t) by simp [tclG, δ], ← Real.exp_add] at h1
  have h0 : δ * t + -2 * δ * t = 0 := Real.exp_injective (by simpa using h1)
  exact ht (mul_left_cancel₀ hδ_pos.ne' (by linarith))

@[simp]
theorem tclJTrue_zero (κ q ρ : ℝ) : tclJTrue κ q ρ 0 = 0 := by simp [tclJTrue]

/-- **Resolved IA integrating-factor derivative**: `tclJTrue` satisfies $\dot J(t) = 1 / g(t)$. -/
theorem hasDerivAt_tclJTrue {κ q ρ t : ℝ} (hΔ : tclDelta κ q ≠ 0)
    (h0 : 1 - ρ * tclR0 κ q ≠ 0) :
    HasDerivAt (tclJTrue κ q ρ) (1 / tclG κ q ρ t) t := by
  have h1 := ((hasDerivAt_id' t).const_mul (-tclDelta κ q)).exp
  have h2 := ((hasDerivAt_id' t).const_mul (tclDelta κ q)).exp
  have hd := (((hasDerivAt_const t (1 : ℝ)).fun_sub h1).fun_sub
    ((h2.sub_const (1 : ℝ)).const_mul (ρ * tclR0 κ q))).div_const
      (tclDelta κ q * (1 - ρ * tclR0 κ q))
  refine hd.congr_deriv ?_
  have hexp1 : Real.exp (tclDelta κ q * t) * Real.exp (-tclDelta κ q * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp2 : tclR0 κ q * (Real.exp (tclDelta κ q * t) * Real.exp (tclDelta κ q * t)) =
      Real.exp (-2 * tclDelta κ q * (1 - t)) := by
    rw [tclR0_def, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hnum_eq : 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) =
      Real.exp (tclDelta κ q * t) *
        (Real.exp (-tclDelta κ q * t) - ρ * tclR0 κ q * Real.exp (tclDelta κ q * t)) := by
    linear_combination -hexp1 + ρ * hexp2
  have hepos : Real.exp (tclDelta κ q * t) ≠ 0 := (Real.exp_pos _).ne'
  rw [tclG_def, one_div_div, hnum_eq]
  field_simp [hΔ, h0, hepos]; ring

theorem hasDerivAt_tclLinCoeffIA {κ q ρ s0 mBar t : ℝ} (hΔ : tclDelta κ q ≠ 0)
    (h0 : 1 - ρ * tclR0 κ q ≠ 0)
    (hden : 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    HasDerivAt (tclLinCoeffIA κ q ρ s0 mBar)
      (q * mBar + (κ + tclSt κ q ρ t) * tclLinCoeffIA κ q ρ s0 mBar t) t := by
  have hg := hasDerivAt_tclG (κ := κ) (q := q) (ρ := ρ) hden
  have hj := hasDerivAt_tclJTrue (κ := κ) (q := q) (ρ := ρ) (t := t) hΔ h0
  have hp := hg.fun_mul ((hasDerivAt_const t s0).fun_add ((hj.const_mul mBar).const_mul q))
  refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · dsimp [tclLinCoeffIA]; ring
  · have hgne : tclG κ q ρ t ≠ 0 :=
      div_ne_zero (mul_ne_zero (Real.exp_pos _).ne' h0) hden
    dsimp [tclLinCoeffIA]; field_simp [hgne]; ring

theorem tclATilde_pos {κ q ρ : ℝ}
    (hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    0 < tclATilde κ q ρ := by
  have hg_pos := tclG_pos_on_Icc hns
  have hint : 0 < ∫ u in (0 : ℝ)..1, (tclG κ q ρ u) ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one ((continuousOn_tclG_Icc hns).pow 2)
      (fun u _ ↦ sq_nonneg _)
      ⟨0, ⟨le_rfl, zero_le_one⟩, sq_pos_of_pos (hg_pos 0 ⟨le_rfl, zero_le_one⟩)⟩
  rw [tclATilde_def]; exact mul_pos (inv_pos.mpr (hg_pos 1 ⟨zero_le_one, le_rfl⟩)) hint

@[simp]
theorem tclMeanIA_zero (κ q ρ s0 mBar : ℝ) : tclMeanIA κ q ρ s0 mBar 0 = 0 := by simp [tclMeanIA]

theorem tclMeanIA_one {κ q ρ mTar mBar : ℝ}
    (hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    tclMeanIA κ q ρ (tclS0IA κ q ρ mTar mBar) mBar 1 = mTar := by
  have hcont_g := continuousOn_tclG_Icc hns
  have hcont_j : Continuous (tclJTrue κ q ρ) := by unfold tclJTrue; fun_prop
  have hi1 : IntervalIntegrable (fun u ↦ tclG κ q ρ u ^ 2) volume 0 1 :=
    (hcont_g.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun u ↦ tclG κ q ρ u ^ 2 * tclJTrue κ q ρ u) volume 0 1 :=
    ((hcont_g.pow 2).mul hcont_j.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hpt : (fun u ↦ tclG κ q ρ u * tclLinCoeffIA κ q ρ (tclS0IA κ q ρ mTar mBar) mBar u) =
      fun u ↦ tclS0IA κ q ρ mTar mBar * (tclG κ q ρ u ^ 2) +
        q * mBar * (tclG κ q ρ u ^ 2 * tclJTrue κ q ρ u) := by
    funext u; dsimp [tclLinCoeffIA]; ring
  have hsplit : ∫ u in (0 : ℝ)..1, tclG κ q ρ u * tclLinCoeffIA κ q ρ
      (tclS0IA κ q ρ mTar mBar) mBar u =
      tclS0IA κ q ρ mTar mBar * (∫ u in (0 : ℝ)..1, tclG κ q ρ u ^ 2) +
        q * mBar * (∫ u in (0 : ℝ)..1, tclG κ q ρ u ^ 2 * tclJTrue κ q ρ u) := by
    rw [hpt, intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [tclMeanIA_def, hsplit]
  have hrewrite : -(tclG κ q ρ 1)⁻¹ * (tclS0IA κ q ρ mTar mBar *
      (∫ u in (0 : ℝ)..1, tclG κ q ρ u ^ 2) + q * mBar *
        (∫ u in (0 : ℝ)..1, tclG κ q ρ u ^ 2 * tclJTrue κ q ρ u)) =
      -(tclS0IA κ q ρ mTar mBar * tclATilde κ q ρ + q * mBar * tclBTilde κ q ρ) := by
    rw [tclATilde_def, tclBTilde_def]; ring
  rw [hrewrite, tclS0IA_def]
  field_simp [(tclATilde_pos hns).ne']; ring

theorem hasDerivAt_tclMeanIA {κ q ρ s0 mBar t : ℝ}
    (hns : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - u)) ≠ 0)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (tclMeanIA κ q ρ s0 mBar)
      (-(κ + tclSt κ q ρ t) * tclMeanIA κ q ρ s0 mBar t - tclLinCoeffIA κ q ρ s0 mBar t) t := by
  let f : ℝ → ℝ := fun u ↦ tclG κ q ρ u * tclLinCoeffIA κ q ρ s0 mBar u
  have hf_meas : StronglyMeasurable f :=
    (by dsimp [f, tclLinCoeffIA, tclG, tclJTrue]; fun_prop : Measurable f).stronglyMeasurable
  have hj_c : Continuous (tclJTrue κ q ρ) := by unfold tclJTrue; fun_prop
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuousOn_tclG_Icc hns).mul ((continuousOn_tclG_Icc hns).mul
      (continuous_const.add (continuous_const.mul hj_c)).continuousOn)
  have hf_int : IntervalIntegrable f volume 0 t :=
    (hf_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hf_ca : ContinuousAt f t := by
    have hg_ca : ContinuousAt (tclG κ q ρ) t := by
      rw [show tclG κ q ρ = fun u ↦ Real.exp (tclDelta κ q * u) * (1 - ρ * tclR0 κ q) /
        (1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - u))) from funext (tclG_def κ q ρ)]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (hns t ht)
    exact hg_ca.mul (hg_ca.mul (continuousAt_const.add (continuousAt_const.mul hj_c.continuousAt)))
  have hI := intervalIntegral.integral_hasDerivAt_right hf_int hf_meas.stronglyMeasurableAtFilter
    hf_ca
  have hgne : tclG κ q ρ t ≠ 0 := (tclG_pos_on_Icc hns t ht).ne'
  refine ((((hasDerivAt_tclG (hns t ht)).inv hgne).neg).fun_mul hI).congr_deriv ?_
  dsimp [tclMeanIA, f]; field_simp [hgne]; ring

/-- **Bridge variational identity**: for any $C^1$ bridge $m$ with $m(0) = 0$ and
$m(1) = m^{(\mathrm{tar})}$, $\int_0^1 (\dot m_t + \kappa m_t)^2\,\mathrm{d}t$ decomposes
orthogonally around $m^{(\mathrm{MF})}$. -/
theorem tcl_bridge_energy_decomposition {κ mTar : ℝ} (hκ : κ ≠ 0) {m m' : ℝ → ℝ}
    (hm_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt m (m' t) t)
    (hm'_cont : ContinuousOn m' (Set.Icc 0 1)) (hm0 : m 0 = 0) (hm1 : m 1 = mTar) :
    ∫ t in (0 : ℝ)..1, (m' t + κ * m t) ^ 2 =
      (∫ t in (0 : ℝ)..1, ((m' t - deriv (tclMeanMF κ mTar) t) ^ 2 +
        κ ^ 2 * (m t - tclMeanMF κ mTar t) ^ 2)) +
      (∫ t in (0 : ℝ)..1, (deriv (tclMeanMF κ mTar) t + κ * tclMeanMF κ mTar t) ^ 2) := by
  let mMF := tclMeanMF κ mTar
  let mMF' : ℝ → ℝ := fun t ↦ κ * mTar * Real.cosh (κ * t) / Real.sinh κ
  have hmMF'_eq : ∀ t, deriv (tclMeanMF κ mTar) t = mMF' t :=
    fun t ↦ (hasDerivAt_tclMeanMF κ mTar t).deriv
  simp_rw [hmMF'_eq]
  have hm_cont : ContinuousOn m (Set.Icc 0 1) := fun t ht ↦
    (hm_deriv t ht).continuousAt.continuousWithinAt
  have hmMF_cont : Continuous mMF := by unfold mMF tclMeanMF; fun_prop
  have hmMF'_cont : Continuous mMF' := by dsimp [mMF']; fun_prop
  let F : ℝ → ℝ := fun t ↦ (κ * (m t - mMF t) + 2 * (mMF' t + κ * mMF t)) * (m t - mMF t)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
      ((m' t + κ * m t) ^ 2 - ((m' t - mMF' t) ^ 2 + κ ^ 2 * (m t - mMF t) ^ 2) -
        (mMF' t + κ * mMF t) ^ 2) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hδ := (hm_deriv t ht).fun_sub (hasDerivAt_tclMeanMF κ mTar t)
    exact (((hδ.const_mul κ).fun_add (((hasDerivAt_tclMeanMF_deriv κ mTar t).fun_add
      ((hasDerivAt_tclMeanMF κ mTar t).const_mul κ)).const_mul 2)).fun_mul hδ).congr_deriv (by
        ring)
  have hi1 : IntervalIntegrable (fun t ↦ (m' t + κ * m t) ^ 2) volume 0 1 :=
    ((hm'_cont.add (hm_cont.const_mul κ)).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable
      (fun t ↦ (m' t - mMF' t) ^ 2 + κ ^ 2 * (m t - mMF t) ^ 2) volume 0 1 :=
    (((hm'_cont.sub hmMF'_cont.continuousOn).pow 2).add
      (((hm_cont.sub hmMF_cont.continuousOn).pow 2).const_mul (κ ^ 2))).intervalIntegrable_of_Icc
        zero_le_one
  have hi3 : IntervalIntegrable (fun t ↦ (mMF' t + κ * mMF t) ^ 2) volume 0 1 :=
    ((hmMF'_cont.add (hmMF_cont.const_mul κ)).pow 2).continuousOn.intervalIntegrable_of_Icc
      zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv ((hi1.sub hi2).sub hi3)
  rw [show F 1 = 0 by simp [F, mMF, hm1, tclMeanMF_one hκ mTar],
    show F 0 = 0 by simp [F, mMF, hm0, tclMeanMF_zero], sub_self,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2] at hFTC
  linarith

private theorem tclEnergy_eq_sigma_add_bridge {κ : ℝ} {S σSq m s m' : ℝ → ℝ}
    (hS : ContinuousOn S (Set.Icc 0 1)) (hσ : ContinuousOn σSq (Set.Icc 0 1))
    (hm : ContinuousOn m (Set.Icc 0 1)) (hm' : ContinuousOn m' (Set.Icc 0 1))
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, m' t = -(κ + S t) * m t - s t) :
    tclEnergy S σSq m s 1 =
      (∫ t in (0 : ℝ)..1, (S t) ^ 2 * σSq t) + (∫ t in (0 : ℝ)..1, (m' t + κ * m t) ^ 2) := by
  have hi1 : IntervalIntegrable (fun t ↦ (S t) ^ 2 * σSq t) volume 0 1 :=
    ((hS.pow 2).mul hσ).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t ↦ (m' t + κ * m t) ^ 2) volume 0 1 :=
    ((hm'.add (hm.const_mul κ)).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hcongr : Set.EqOn (tclPower S σSq m s)
      (fun t ↦ (S t) ^ 2 * σSq t + (m' t + κ * m t) ^ 2) (Set.uIcc 0 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only; rw [tclPower_apply, hode t ht]; ring
  rw [tclEnergy_def, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi1 hi2]

/-- **Strict MF energy optimality**: $\mathcal{E}^{(\mathrm{MF})}(1) \le
\mathcal{E}^{(\mathrm{IA})}(1)$ unconditionally, with strict inequality iff $q > 0$ and
$(m^{(\mathrm{tar})} \neq 0 \lor \bar m \neq 0)$. -/
theorem tclEnergyMF_lt_tclEnergyIA_iff {κ q ρ mTar mBar : ℝ}
    (hκ : 0 < κ) (hq : 0 ≤ q)
    (hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    let S := tclSt κ q ρ
    let σSq := tclSigma κ q ρ
    let mMF := tclMeanMF κ mTar
    let sMF := tclLinCoeffMF κ q ρ mTar
    let s0 := tclS0IA κ q ρ mTar mBar
    let sIA := tclLinCoeffIA κ q ρ s0 mBar
    let mIA := tclMeanIA κ q ρ s0 mBar
    tclEnergy S σSq mMF sMF 1 ≤ tclEnergy S σSq mIA sIA 1 ∧
      (tclEnergy S σSq mMF sMF 1 < tclEnergy S σSq mIA sIA 1 ↔
        0 < q ∧ (mTar ≠ 0 ∨ mBar ≠ 0)) := by
  intro S σSq mMF sMF s0 sIA mIA
  have hΔ_pos : 0 < tclDelta κ q := tclDelta_pos (by positivity)
  have h0 : 1 - ρ * tclR0 κ q ≠ 0 := by simpa [tclR0_def] using hns 0 ⟨le_rfl, zero_le_one⟩
  have hS_cont : ContinuousOn S (Set.Icc 0 1) := continuousOn_const.add
    (ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht ↦ hns t ht))
  have hσ_cont : ContinuousOn σSq (Set.Icc 0 1) := by
    rw [show σSq = fun t ↦ ((1 - Real.exp (-2 * tclDelta κ q * t)) / (2 * tclDelta κ q)) *
      ((1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t))) / (1 - ρ * tclR0 κ q)) from
        funext (tclSigma_def κ q ρ)]
    fun_prop
  have hmMF_cont : ContinuousOn mMF (Set.Icc 0 1) := by
    rw [show mMF = fun t ↦ mTar * Real.sinh (κ * t) / Real.sinh κ from
      funext (tclMeanMF_def κ mTar)]; fun_prop
  have hg_cont := continuousOn_tclG_Icc hns
  have hmIA_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt mIA (-(κ + S t) * mIA t - sIA t) t :=
    fun t ht ↦ hasDerivAt_tclMeanIA hns ht
  have hmIA_cont : ContinuousOn mIA (Set.Icc 0 1) := fun t ht ↦
    (hmIA_deriv t ht).continuousAt.continuousWithinAt
  have hmMF'_cont : ContinuousOn (fun t ↦ deriv mMF t) (Set.Icc 0 1) := by
    rw [show (fun t ↦ deriv mMF t) = fun t ↦ κ * mTar * Real.cosh (κ * t) / Real.sinh κ from
      funext fun t ↦ (hasDerivAt_tclMeanMF κ mTar t).deriv]; fun_prop
  have hj_cont : Continuous (tclJTrue κ q ρ) := by unfold tclJTrue; fun_prop
  have hsIA_cont : ContinuousOn sIA (Set.Icc 0 1) :=
    hg_cont.mul (continuousOn_const.add (continuousOn_const.mul hj_cont.continuousOn))
  have hmIA'_cont : ContinuousOn (fun t ↦ -(κ + S t) * mIA t - sIA t) (Set.Icc 0 1) :=
    ((continuousOn_const.add hS_cont).neg.mul hmIA_cont).sub hsIA_cont
  have hEMF := tclEnergy_eq_sigma_add_bridge hS_cont hσ_cont hmMF_cont hmMF'_cont
    (fun t _ ↦ (tclMeanMF_ode κ q ρ mTar t).deriv)
  have hEIA := tclEnergy_eq_sigma_add_bridge hS_cont hσ_cont hmIA_cont hmIA'_cont (fun t _ ↦ rfl)
  have hdecomp := tcl_bridge_energy_decomposition hκ.ne' hmIA_deriv hmIA'_cont
    (tclMeanIA_zero κ q ρ s0 mBar) (tclMeanIA_one hns)
  let diffInt : ℝ := ∫ t in (0 : ℝ)..1,
    ((-(κ + S t) * mIA t - sIA t - deriv mMF t) ^ 2 + κ ^ 2 * (mIA t - mMF t) ^ 2)
  have hdiff_eq : tclEnergy S σSq mIA sIA 1 - tclEnergy S σSq mMF sMF 1 = diffInt := by
    rw [hEIA, hEMF, hdecomp]; ring
  have hdiff_nonneg : 0 ≤ diffInt :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  refine ⟨by linarith, ⟨fun hlt ↦ ?_, fun ⟨hq_pos, hnz⟩ ↦ ?_⟩⟩
  · by_contra hneg
    have hzero : q = 0 ∨ (mTar = 0 ∧ mBar = 0) := by
      rcases eq_or_lt_of_le hq with hq0 | hqpos
      · exact Or.inl hq0.symm
      · exact Or.inr ⟨by by_contra hm; exact hneg ⟨hqpos, Or.inl hm⟩,
          by by_contra hb; exact hneg ⟨hqpos, Or.inr hb⟩⟩
    have hms_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, mIA t = mMF t ∧ sIA t = sMF t := by
      rcases hzero with rfl | ⟨rfl, rfl⟩
      · have hs_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt (fun u ↦ (sIA u - sMF u) / tclG κ 0 ρ u) 0 t := fun t ht ↦ by
          have hg := hasDerivAt_tclG (κ := κ) (q := 0) (ρ := ρ) (hns t ht)
          have hia := hasDerivAt_tclLinCoeffIA (s0 := s0) (mBar := mBar) hΔ_pos.ne' h0 (hns t ht)
          have hmf := hasDerivAt_tclLinCoeffMF (mTar := mTar) (by positivity) (hns t ht)
          have hgne := (tclG_pos_on_Icc hns t ht).ne'
          refine ((hia.fun_sub hmf).fun_div hg hgne).congr_deriv ?_
          dsimp only [sIA, sMF, s0, mMF, S]
          field_simp [hgne]; ring
        let c := sIA 0 - sMF 0
        have hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, sIA t - sMF t = c * tclG κ 0 ρ t := fun t ht ↦ by
          have hI : ∀ u ∈ Set.uIcc 0 t,
              HasDerivAt (fun y ↦ (sIA y - sMF y) / tclG κ 0 ρ y) 0 u := fun u hu ↦
            hs_ode u (by rw [Set.uIcc_of_le ht.1] at hu; exact ⟨hu.1, hu.2.trans ht.2⟩)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hI intervalIntegrable_const
          rw [intervalIntegral.integral_zero, tclG_zero h0, div_one] at hftc
          exact (div_eq_iff (tclG_pos_on_Icc hns t ht).ne').mp (by linarith)
        have hm_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt (fun u ↦ tclG κ 0 ρ u * (mIA u - mMF u)) (-c * (tclG κ 0 ρ t) ^ 2) t :=
          fun t ht ↦ by
            have hg := hasDerivAt_tclG (κ := κ) (q := 0) (ρ := ρ) (hns t ht)
            refine (hg.fun_mul ((hmIA_deriv t ht).fun_sub (tclMeanMF_ode κ 0 ρ mTar t))).congr_deriv
              ?_
            have hst := hs_diff t ht
            dsimp only [S, mIA, mMF, sIA, sMF, s0] at hst ⊢
            linear_combination -tclG κ 0 ρ t * hst
        have hc0 : c = 0 := by
          have hint : IntervalIntegrable (fun u ↦ -c * (tclG κ 0 ρ u) ^ 2) volume 0 1 :=
            ((hg_cont.pow 2).const_mul (-c)).intervalIntegrable_of_Icc zero_le_one
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hm_ode t (by rwa [Set.uIcc_of_le zero_le_one] at ht)) hint
          dsimp only [mIA, s0, mMF] at hftc
          rw [tclMeanIA_one hns, tclMeanMF_one hκ.ne', sub_self, mul_zero,
            tclMeanIA_zero, tclMeanMF_zero, sub_self, mul_zero, sub_self,
            intervalIntegral.integral_const_mul] at hftc
          have hpos := intervalIntegral.integral_pos zero_lt_one (hg_cont.pow 2)
            (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩,
              sq_pos_of_pos (tclG_pos_on_Icc hns 0 ⟨le_rfl, zero_le_one⟩)⟩
          have hpos' : 0 < ∫ u in (0 : ℝ)..1, (tclG κ 0 ρ u) ^ 2 := by
            simpa only [Pi.pow_apply] using hpos
          exact neg_eq_zero.mp ((mul_eq_zero.mp hftc).resolve_right hpos'.ne')
        intro t ht
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu ↦ by
            rw [Set.uIcc_of_le ht.1] at hu
            simpa [hc0] using hm_ode u ⟨hu.1, hu.2.trans ht.2⟩) intervalIntegrable_const
        dsimp only [mIA, mMF] at hftc
        rw [intervalIntegral.integral_zero, tclMeanIA_zero, tclMeanMF_zero, sub_self, mul_zero,
          sub_zero] at hftc
        have hmt : mIA t = mMF t := sub_eq_zero.mp ((mul_eq_zero.mp hftc.symm).resolve_left
          (tclG_pos_on_Icc hns t ht).ne')
        exact ⟨hmt, sub_eq_zero.mp (by rw [hs_diff t ht, hc0, zero_mul])⟩
      · have hs0z : s0 = 0 := by simp [s0, tclS0IA]
        have hsIAz : ∀ u, sIA u = 0 := fun u ↦ by simp [sIA, tclLinCoeffIA, hs0z]
        have hmMFz : ∀ u, mMF u = 0 := fun u ↦ by simp [mMF, tclMeanMF]
        have hsMFz : ∀ u, sMF u = 0 := fun u ↦ by simp [sMF, tclLinCoeffMF, tclMeanMF]
        intro t _; refine ⟨?_, by rw [hsIAz t, hsMFz t]⟩
        dsimp only [mIA]; rw [tclMeanIA_def, hmMFz t]
        have hzint : (fun u ↦ tclG κ q ρ u * tclLinCoeffIA κ q ρ s0 0 u) = fun _ ↦ 0 :=
          funext fun u ↦ by rw [show tclLinCoeffIA κ q ρ s0 0 u = sIA u from rfl, hsIAz u, mul_zero]
        rw [hzint, intervalIntegral.integral_zero, mul_zero]
    have hcongr : Set.EqOn
        (fun t ↦ (-(κ + S t) * mIA t - sIA t - deriv mMF t) ^ 2 + κ ^ 2 * (mIA t - mMF t) ^ 2)
        (fun _ ↦ 0) (Set.uIcc 0 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rcases hms_eq t ht with ⟨hm_t, hs_t⟩
      have hd_eq : -(κ + S t) * mIA t - sIA t = deriv mMF t := by
        rw [hm_t, hs_t, (hasDerivAt_tclMeanMF κ mTar t).deriv]; dsimp [sMF, tclLinCoeffMF]; ring
      dsimp only
      rw [hm_t, sub_self, zero_pow two_ne_zero, mul_zero, add_zero, sq_eq_zero_iff]
      rw [hm_t] at hd_eq; linear_combination hd_eq
    have hdiff0 : diffInt = 0 := by
      dsimp [diffInt]; rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    linarith
  · rw [← sub_pos, hdiff_eq]; by_contra hle; push Not at hle
    have hdiff0 : diffInt = 0 := le_antisymm hle hdiff_nonneg
    have hpt0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (-(κ + S t) * mIA t - sIA t - deriv mMF t) ^ 2 + κ ^ 2 * (mIA t - mMF t) ^ 2 = 0 := by
      intro t ht; by_contra hne
      have hcont_diff : ContinuousOn (fun u ↦ (-(κ + S u) * mIA u - sIA u - deriv mMF u) ^ 2 +
          κ ^ 2 * (mIA u - mMF u) ^ 2) (Set.Icc 0 1) :=
        ((hmIA'_cont.sub hmMF'_cont).pow 2).add
          (((hmIA_cont.sub hmMF_cont).pow 2).const_mul (κ ^ 2))
      have hint_pos := intervalIntegral.integral_pos zero_lt_one hcont_diff
        (fun _ _ ↦ by positivity) ⟨t, ht, lt_of_le_of_ne (by positivity) (Ne.symm hne)⟩
      linarith
    have hm_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, mIA t = mMF t := fun t ht ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
        have h := hpt0 t ht; nlinarith [sq_nonneg (-(κ + S t) * mIA t - sIA t - deriv mMF t)]
        )).resolve_left (pow_ne_zero 2 hκ.ne')))
    have hs_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, sIA t = sMF t := fun t ht ↦ by
      have hsq : (-(κ + S t) * mIA t - sIA t - deriv mMF t) ^ 2 = 0 := by
        have h := hpt0 t ht; nlinarith [sq_nonneg (κ * (mIA t - mMF t))]
      have h1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [(hasDerivAt_tclMeanMF κ mTar t).deriv, hm_eq t ht] at h1
      dsimp [sMF, tclLinCoeffMF]; linarith
    have hmMF_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1, mMF t = mBar := fun t ht ↦ by
      have hev : sIA =ᶠ[nhds t] sMF := Filter.eventually_of_mem
        (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦ hs_eq u ⟨hu.1.le, hu.2.le⟩
      have hia := (hasDerivAt_tclLinCoeffIA (s0 := s0) (mBar := mBar) hΔ_pos.ne' h0
        (hns t ⟨ht.1.le, ht.2.le⟩)).congr_of_eventuallyEq hev.symm
      have h := hia.unique (hasDerivAt_tclLinCoeffMF (mTar := mTar) (by positivity)
        (hns t ⟨ht.1.le, ht.2.le⟩))
      have hss : tclLinCoeffIA κ q ρ s0 mBar t = tclLinCoeffMF κ q ρ mTar t :=
        hs_eq t ⟨ht.1.le, ht.2.le⟩
      rw [hss] at h
      exact ((mul_left_cancel₀ hq_pos.ne') (by linarith)).symm
    have h13 := hmMF_const (1 / 3) (by norm_num)
    have h12 := hmMF_const (1 / 2) (by norm_num)
    have hmTar0 : mTar = 0 := by
      have hdiff :
          mTar * ((Real.sinh (κ * (1 / 2)) - Real.sinh (κ * (1 / 3))) / Real.sinh κ) = 0 := by
        dsimp [mMF, tclMeanMF] at h12 h13
        have hsplit : mTar * ((Real.sinh (κ * (1 / 2)) - Real.sinh (κ * (1 / 3))) / Real.sinh κ) =
            mTar * Real.sinh (κ * (1 / 2)) / Real.sinh κ -
              mTar * Real.sinh (κ * (1 / 3)) / Real.sinh κ := by ring
        rw [hsplit, h12, h13, sub_self]
      have hne : (Real.sinh (κ * (1 / 2)) - Real.sinh (κ * (1 / 3))) / Real.sinh κ ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr (Real.sinh_strictMono (by linarith)).ne')
          (Real.sinh_ne_zero.mpr hκ.ne')
      exact (mul_eq_zero.mp hdiff).resolve_right hne
    have hmBar0 : mBar = 0 := by have h := h12; simp [mMF, tclMeanMF, hmTar0] at h; exact h.symm
    rcases hnz with h | h <;> exact h (by assumption)

theorem tclEnergyMF_eq_tclEnergyIA_iff {κ q ρ mTar mBar : ℝ}
    (hκ : 0 < κ) (hq : 0 ≤ q)
    (hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0) :
    tclEnergy (tclSt κ q ρ) (tclSigma κ q ρ) (tclMeanMF κ mTar) (tclLinCoeffMF κ q ρ mTar) 1 =
      tclEnergy (tclSt κ q ρ) (tclSigma κ q ρ)
        (tclMeanIA κ q ρ (tclS0IA κ q ρ mTar mBar) mBar)
        (tclLinCoeffIA κ q ρ (tclS0IA κ q ρ mTar mBar) mBar) 1 ↔
      q = 0 ∨ (mTar = 0 ∧ mBar = 0) := by
  have h := tclEnergyMF_lt_tclEnergyIA_iff (ρ := ρ) (mTar := mTar) (mBar := mBar) hκ hq hns
  constructor
  · intro heq; by_contra hneg
    have hpos : 0 < q ∧ (mTar ≠ 0 ∨ mBar ≠ 0) :=
      ⟨lt_of_le_of_ne hq fun h0 ↦ hneg (Or.inl h0.symm),
        by by_contra h1; push Not at h1; exact hneg (Or.inr h1)⟩
    exact (h.2.mpr hpos).ne heq
  · intro hz; refine le_antisymm h.1 (le_of_not_gt fun hlt ↦ ?_)
    have hpos := h.2.mp hlt
    rcases hz with rfl | ⟨rfl, rfl⟩
    · exact hpos.1.false
    · exact hpos.2.elim (fun h1 ↦ h1 rfl) (fun h2 ↦ h2 rfl)

private lemma tcl_zero_rho_shooting_witness {κ q : ℝ} (hκ : 0 < κ) (hq : 0 ≤ q) :
    ∃ σTar > 0, (0 : ℝ) = tclRhoFormula (tclShootingA κ q σTar) (tclR0 κ q) ∧
      tclSigma1 κ q 0 = σTar ^ 2 := by
  have hΔ : 0 < tclDelta κ q := tclDelta_pos (by positivity)
  have hr0_lt : tclR0 κ q < 1 := tclR0_lt_one hΔ
  have h1r0 : 0 < 1 - tclR0 κ q := sub_pos.mpr hr0_lt
  have hsig1_eq : tclSigma1 κ q 0 = (1 - tclR0 κ q) / (2 * tclDelta κ q) := by
    rw [tclSigma1_def]; simp
  have hsig1_pos : 0 < tclSigma1 κ q 0 := by
    rw [hsig1_eq]; exact div_pos h1r0 (by positivity)
  refine ⟨Real.sqrt (tclSigma1 κ q 0), Real.sqrt_pos.mpr hsig1_pos, ?_,
    (Real.sq_sqrt hsig1_pos.le).symm⟩
  have hA : tclShootingA κ q (Real.sqrt (tclSigma1 κ q 0)) = 1 := by
    rw [tclShootingA_def, Real.sq_sqrt hsig1_pos.le, hsig1_eq]
    field_simp [hΔ.ne', h1r0.ne']
  rw [tclRhoFormula_def, hA, sub_self, zero_div]

/-- **Early-time energy-ordering counterexample** (`mf_arXiv02_23_26.tex`, lines 632-634):
for $\kappa = 1, q = 3, \rho = 0, m^{(\mathrm{tar})} = 1, \bar m = 0$ (which matches a
shooting-consistent $\sigma^{(\mathrm{tar})} > 0$ via `tcl_zero_rho_shooting_witness`), both
schemes start at $\mathcal{E}(0) = 0$, IA has strictly smaller initial control power
$\mathcal{P}^{(\mathrm{IA})}(0) = 4/\sinh^2(2) < 1/\sinh^2(1) = \mathcal{P}^{(\mathrm{MF})}(0)$,
and there exists $\varepsilon \in (0, 1]$ such that
$\mathcal{E}^{(\mathrm{IA})}(t) < \mathcal{E}^{(\mathrm{MF})}(t)$ on all of $(0, \varepsilon)$,
showing that MF cumulative energy does not stay strictly below IA on all of $[0, 1]$. -/
theorem tcl_early_time_energy_counterexample :
    let S := tclSt 1 3 0
    let σSq := tclSigma 1 3 0
    let mMF := tclMeanMF 1 1
    let sMF := tclLinCoeffMF 1 3 0 1
    let s0 := tclS0IA 1 3 0 1 0
    let sIA := tclLinCoeffIA 1 3 0 s0 0
    let mIA := tclMeanIA 1 3 0 s0 0
    (∃ σTar > 0, (0 : ℝ) = tclRhoFormula (tclShootingA 1 3 σTar) (tclR0 1 3) ∧
      tclSigma1 1 3 0 = σTar ^ 2) ∧
    (tclEnergy S σSq mMF sMF 0 = 0 ∧ tclEnergy S σSq mIA sIA 0 = 0) ∧
      tclPower S σSq mIA sIA 0 < tclPower S σSq mMF sMF 0 ∧
      ∃ ε > 0, ε ≤ 1 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) ε, tclEnergy S σSq mIA sIA t < tclEnergy S σSq mMF sMF t := by
  intro S σSq mMF sMF s0 sIA mIA
  have hshoot : ∃ σTar > 0, (0 : ℝ) = tclRhoFormula (tclShootingA 1 3 σTar) (tclR0 1 3) ∧
      tclSigma1 1 3 0 = σTar ^ 2 :=
    tcl_zero_rho_shooting_witness one_pos (by norm_num)
  have hΔ : tclDelta 1 3 = 2 := by
    rw [tclDelta_def, show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hE0 : tclEnergy S σSq mMF sMF 0 = 0 ∧ tclEnergy S σSq mIA sIA 0 = 0 := by
    simp [tclEnergy]
  have hsMF0 : sMF 0 = -1 / Real.sinh 1 := by
    simp [sMF, tclLinCoeffMF, tclMeanMF, neg_div]
  have hG_eq : ∀ u : ℝ, tclG 1 3 0 u = Real.exp (2 * u) := fun u ↦ by
    simp [tclG, hΔ]
  have hint_G2 : ∫ u in (0 : ℝ)..1, (tclG 1 3 0 u) ^ 2 = (Real.exp 4 - 1) / 4 := by
    have hcongr : Set.EqOn (fun u ↦ (tclG 1 3 0 u) ^ 2) (fun u ↦ Real.exp (4 * u))
        (Set.uIcc 0 1) := fun u _ ↦ by
      dsimp only; rw [hG_eq u, ← Real.exp_nat_mul]; ring_nf
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ Real.exp (4 * x) / 4) (Real.exp (4 * u)) u := fun u _ ↦ by
      have he := ((Real.hasDerivAt_exp (4 * u)).comp u
        ((hasDerivAt_id u).const_mul (4 : ℝ))).div_const 4
      exact he.congr_deriv (by ring)
    have hcont : Continuous (fun u : ℝ ↦ Real.exp (4 * u)) := by fun_prop
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp only [mul_one, mul_zero, Real.exp_zero]; ring
  have hATilde : tclATilde 1 3 0 = Real.sinh 2 / 2 := by
    rw [tclATilde_def, hint_G2, hG_eq 1, mul_one, ← Real.exp_neg, Real.sinh_eq]
    have hexp : Real.exp (-2) * ((Real.exp 4 - 1) / 4) = (Real.exp 2 - Real.exp (-2)) / 4 := by
      have h1 : Real.exp (-2) * Real.exp 4 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      linarith
    rw [hexp]; ring
  have hsIA0 : sIA 0 = -2 / Real.sinh 2 := by
    rw [show sIA 0 = tclLinCoeffIA 1 3 0 s0 0 0 from rfl, tclLinCoeffIA_def, hG_eq 0, mul_zero,
      Real.exp_zero, one_mul, tclJTrue_zero, mul_zero, add_zero]
    simp only [s0, tclS0IA_def, hATilde]
    ring
  have hsinh2_pos : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by positivity)
  have hsinh1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr (by positivity)
  have hcosh1_gt : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hP0 : tclPower S σSq mIA sIA 0 < tclPower S σSq mMF sMF 0 := by
    have hmMF0 : mMF 0 = 0 := tclMeanMF_zero 1 1
    have hmIA0 : mIA 0 = 0 := tclMeanIA_zero 1 3 0 s0 0
    rw [tclPower_apply, tclPower_apply, hmMF0, hmIA0, mul_zero, zero_add, zero_add,
      add_lt_add_iff_left, hsMF0, hsIA0, neg_div, neg_sq, neg_div, neg_sq]
    have hsinh2_eq : Real.sinh 2 = 2 * Real.sinh 1 * Real.cosh 1 := by
      simpa using Real.sinh_two_mul (x := (1 : ℝ))
    have hlt_inv : (2 / Real.sinh 2) ^ 2 < (1 / Real.sinh 1) ^ 2 := by
      rw [hsinh2_eq, show (2 : ℝ) / (2 * Real.sinh 1 * Real.cosh 1) =
        1 / (Real.sinh 1 * Real.cosh 1) by field_simp [hsinh1_pos.ne', (Real.cosh_pos 1).ne']]
      rw [one_div, one_div, sq_lt_sq₀ (inv_nonneg.mpr (by positivity))
        (inv_nonneg.mpr hsinh1_pos.le)]
      exact inv_strictAnti₀ hsinh1_pos (lt_mul_of_one_lt_right hsinh1_pos hcosh1_gt)
    simpa [div_pow, one_pow] using hlt_inv
  have hS_cont : Continuous S := by
    have hS_eq : S = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
      simp [S, tclSt, hΔ]; norm_num
    rw [hS_eq]; fun_prop
  have hσ_cont : Continuous σSq := by
    have hσ_eq : σSq = fun t ↦ ((1 - Real.exp (-2 * tclDelta 1 3 * t)) / (2 * tclDelta 1 3)) *
        ((1 - (0 : ℝ) * Real.exp (-2 * tclDelta 1 3 * (1 - t))) / (1 - (0 : ℝ) * tclR0 1 3)) :=
      funext (tclSigma_def 1 3 0)
    rw [hσ_eq]; fun_prop
  have hmMF_cont : Continuous mMF := by unfold mMF tclMeanMF; fun_prop
  have hsMF_cont : Continuous sMF := by
    rw [show sMF = fun t ↦ -(1 * 1 * Real.cosh (1 * t) / Real.sinh 1) - (1 + S t) * mMF t from
      funext (tclLinCoeffMF_def 1 3 0 1)]
    exact (by fun_prop : Continuous fun t ↦ -(1 * 1 * Real.cosh (1 * t) / Real.sinh 1)).sub
      ((continuous_const.add hS_cont).mul hmMF_cont)
  have hj_cont : Continuous (tclJTrue 1 3 0) := by unfold tclJTrue; fun_prop
  have hg_cont : Continuous (tclG 1 3 0) := by
    rw [show tclG 1 3 0 = fun u ↦ Real.exp (2 * u) from funext hG_eq]; fun_prop
  have hsIA_cont : Continuous sIA := by
    rw [show sIA = fun t ↦ tclG 1 3 0 t * (s0 + 3 * 0 * tclJTrue 1 3 0 t) from
      funext (tclLinCoeffIA_def 1 3 0 s0 0)]
    exact hg_cont.mul (continuous_const.add (continuous_const.mul hj_cont))
  have hmIA_cont : Continuous mIA := by
    rw [show mIA = fun t ↦ -(tclG 1 3 0 t)⁻¹ *
      ∫ u in (0 : ℝ)..t, tclG 1 3 0 u * sIA u from funext (tclMeanIA_def 1 3 0 s0 0)]
    have hinv : Continuous (fun t ↦ -(tclG 1 3 0 t)⁻¹) := by
      have heq : (fun t ↦ -(tclG 1 3 0 t)⁻¹) = fun t ↦ -Real.exp (-2 * t) :=
        funext fun t ↦ by rw [hG_eq t, ← Real.exp_neg]; ring_nf
      rw [heq]; fun_prop
    exact hinv.mul (intervalIntegral.continuous_primitive
      (fun a b ↦ (hg_cont.mul hsIA_cont).intervalIntegrable a b) 0)
  let diffP : ℝ → ℝ := fun t ↦ tclPower S σSq mMF sMF t - tclPower S σSq mIA sIA t
  have hdiffP_cont : Continuous diffP := by
    have h1 : Continuous (tclPower S σSq mMF sMF) :=
      ((hS_cont.pow 2).mul hσ_cont).add (((hS_cont.mul hmMF_cont).add hsMF_cont).pow 2)
    have h2 : Continuous (tclPower S σSq mIA sIA) :=
      ((hS_cont.pow 2).mul hσ_cont).add (((hS_cont.mul hmIA_cont).add hsIA_cont).pow 2)
    exact h1.sub h2
  have hdiffP0 : 0 < diffP 0 := sub_pos.mpr hP0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hdiffP_cont.continuousAt (diffP 0) hdiffP0
  let ε := min δ 1
  have hε_pos : 0 < ε := lt_min hδ_pos zero_lt_one
  refine ⟨hshoot, hE0, hP0, ε, hε_pos, min_le_right _ _, fun t ht ↦ ?_⟩
  have hpos_on : ∀ u ∈ Set.Ioo (0 : ℝ) t, 0 < diffP u := fun u hu ↦ by
    have hdu : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact lt_of_lt_of_le (hu.2.trans ht.2) (min_le_left _ _)
    have hval := hδ hdu
    rw [Real.dist_eq, abs_lt] at hval
    linarith [hval.1]
  have hint_pos : 0 < ∫ u in (0 : ℝ)..t, diffP u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hdiffP_cont.intervalIntegrable 0 t) hpos_on ht.1
  have hiMF : IntervalIntegrable (tclPower S σSq mMF sMF) volume 0 t :=
    (((hS_cont.pow 2).mul hσ_cont).add
      (((hS_cont.mul hmMF_cont).add hsMF_cont).pow 2)).intervalIntegrable 0 t
  have hiIA : IntervalIntegrable (tclPower S σSq mIA sIA) volume 0 t :=
    (((hS_cont.pow 2).mul hσ_cont).add
      (((hS_cont.mul hmIA_cont).add hsIA_cont).pow 2)).intervalIntegrable 0 t
  rw [tclEnergy_def, tclEnergy_def, ← sub_pos, ← intervalIntegral.integral_sub hiMF hiIA]
  exact hint_pos

/-- **Terminal energy equality at $q = 0$ counterexample** (`mf_arXiv02_23_26.tex`,
lines 1251-1252): when $q = 0$ (even with shooting-consistent $\sigma^{(\mathrm{tar})} > 0$
giving $\rho = 0$ and $m^{(\mathrm{tar})} \neq 0$), MF and IA achieve identical terminal
cumulative energy $\mathcal{E}^{(\mathrm{MF})}(1) = \mathcal{E}^{(\mathrm{IA})}(1)$. -/
theorem tcl_energy_terminal_equality_counterexample :
    let S := tclSt 1 0 0
    let σSq := tclSigma 1 0 0
    let mMF := tclMeanMF 1 1
    let sMF := tclLinCoeffMF 1 0 0 1
    let s0 := tclS0IA 1 0 0 1 0
    let sIA := tclLinCoeffIA 1 0 0 s0 0
    let mIA := tclMeanIA 1 0 0 s0 0
    (∃ σTar > 0, (0 : ℝ) = tclRhoFormula (tclShootingA 1 0 σTar) (tclR0 1 0) ∧
      tclSigma1 1 0 0 = σTar ^ 2) ∧
    tclEnergy S σSq mMF sMF 1 = tclEnergy S σSq mIA sIA 1 := by
  refine ⟨tcl_zero_rho_shooting_witness one_pos le_rfl, ?_⟩
  exact (tclEnergyMF_eq_tclEnergyIA_iff (κ := 1) (q := 0) (ρ := 0) (mTar := 1) (mBar := 0)
    one_pos le_rfl (fun _ _ ↦ by norm_num)).mpr (Or.inl rfl)

/-- **Positive non-vacuity witness** for the Scalar TCL bridge and strict terminal MF energy
optimality: at $\kappa = 1, q = 3, m^{(\mathrm{tar})} = 1, \bar m = 0$, and
$\sigma^{(\mathrm{tar})} = \sqrt{(1 - e^{-4})/4} > 0$, we have $A = 1$,
$\rho = 0 \in (-1, 1)$, $\Sigma_1(\rho) = (\sigma^{(\mathrm{tar})})^2$, and
$\mathcal{E}^{(\mathrm{MF})}(1) < \mathcal{E}^{(\mathrm{IA})}(1)$. -/
theorem tcl_bridge_nonvacuous_witness :
    let κ : ℝ := 1
    let q : ℝ := 3
    let mTar : ℝ := 1
    let mBar : ℝ := 0
    let σTar : ℝ := Real.sqrt ((1 - Real.exp (-4)) / 4)
    let A := tclShootingA κ q σTar
    let r0 := tclR0 κ q
    let ρ := tclRhoFormula A r0
    let S := tclSt κ q ρ
    let σSq := tclSigma κ q ρ
    let mMF := tclMeanMF κ mTar
    let sMF := tclLinCoeffMF κ q ρ mTar
    let s0 := tclS0IA κ q ρ mTar mBar
    let sIA := tclLinCoeffIA κ q ρ s0 mBar
    let mIA := tclMeanIA κ q ρ s0 mBar
    0 < σTar ∧ ρ ∈ Set.Ioo (-1 : ℝ) 1 ∧ tclSigma1 κ q ρ = σTar ^ 2 ∧
      tclEnergy S σSq mMF sMF 1 < tclEnergy S σSq mIA sIA 1 := by
  intro κ q mTar mBar σTar A r0 ρ S σSq mMF sMF s0 sIA mIA
  have hΔ : tclDelta κ q = 2 := by
    rw [tclDelta_def, show κ ^ 2 + q = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hr0_val : tclR0 κ q = Real.exp (-4) := by
    rw [tclR0_def, hΔ]; norm_num
  have hexp_lt : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hvar_pos : 0 < (1 - Real.exp (-4)) / 4 := by linarith
  have hσ_pos : 0 < σTar := Real.sqrt_pos.mpr hvar_pos
  have hσ_sq : σTar ^ 2 = (1 - Real.exp (-4)) / 4 := Real.sq_sqrt hvar_pos.le
  have h1r0 : 1 - Real.exp (-4) ≠ 0 := by linarith
  have hA1 : A = 1 := by
    dsimp [A, tclShootingA]
    rw [hΔ, hr0_val, hσ_sq]
    field_simp [h1r0]; ring
  have hρ0 : ρ = 0 := by
    dsimp [ρ, tclRhoFormula]; rw [hA1, sub_self, zero_div]
  have hmem : ρ ∈ Set.Ioo (-1 : ℝ) 1 := by rw [hρ0]; constructor <;> norm_num
  have hSig1 : tclSigma1 κ q ρ = σTar ^ 2 := by
    rw [hρ0, tclSigma1_def, sub_zero, zero_mul, sub_zero, div_one, one_mul, hΔ, hr0_val, hσ_sq]
    ring
  have hns : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - ρ * Real.exp (-2 * tclDelta κ q * (1 - t)) ≠ 0 :=
    fun _ _ ↦ by rw [hρ0]; norm_num
  have hlt : tclEnergy S σSq mMF sMF 1 < tclEnergy S σSq mIA sIA 1 :=
    (tclEnergyMF_lt_tclEnergyIA_iff (κ := κ) (q := q) (ρ := ρ) (mTar := mTar)
      (mBar := mBar) (by norm_num) (by norm_num) hns).2.mpr
      ⟨by norm_num, Or.inl (by norm_num)⟩
  exact ⟨hσ_pos, hmem, hSig1, hlt⟩

end ScalarTCL

end Papers.arxiv_2605_00007
