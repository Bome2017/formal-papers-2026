module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Properties of the Focal-Loss (`arXiv:2603.02533`, Section 2)

Formalization of Section 2 (and Appendix A) of Jaimin Shah, Martina Cardone, and Alex Dytso,
*Functional Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

This module establishes the analytical foundations for the focal-loss
$\mathsf{L}_\gamma(p) = (1 - p)^\gamma \log(1/p)$ ($\gamma \ge 0$, $p \in (0, 1]$), its first
three derivatives with respect to $p$, strict monotonicity and strict convexity, the inverse
$(\mathsf{L}_\gamma')^{-1}$ on its exact range $(-\infty, \mathrm{focalDerivUpper}(\gamma))$
(including closed forms at $\gamma = 0$ and $\gamma = 1$ via `Real.lambertW`), and the unimodal
auxiliary function $\phi_\gamma(p) = -p \mathsf{L}_\gamma'(p)$ together with $\kappa(p)$, the
Lambert-$W$ threshold $\mathrm{w} = -\frac{1}{2} W_0(-2 e^{-2})$, the unique peak $p_\gamma^+$,
upper bounds, and the two-point comparison $\phi_\gamma(u) \ge \phi_\gamma((1 - u)/2)$ on
$(0, 1/3]$.

## Main declarations

* **Log-loss and focal-loss**: `logLoss`, `logLoss_def`, `logLoss_one`, `logLoss_pos`,
  `logLoss_nonneg`, `focalLoss`, `focalLoss_def`, `focalLoss_zero`, `focalLoss_one`,
  `focalLoss_nonneg`, `focalLoss_pos`, `focalLoss_convexOn_gamma`.
* **Derivatives, monotonicity, convexity**: `focalLossDeriv`, `focalLossDeriv_def`,
  `focalLossSecondDeriv`, `focalLossSecondDeriv_def`, `focalLossThirdDeriv`,
  `focalLossThirdDeriv_def`, `focalLoss_strictAntiOn_gamma`, `hasDerivAt_focalLoss`,
  `focalLossDeriv_neg`, `continuousOn_focalLoss`, `focalLoss_strictAntiOn`,
  `hasDerivAt_focalLossDeriv`, `focalLossSecondDeriv_pos`, `hasDerivAt_focalLossSecondDeriv`,
  `focalLossDeriv_strictMonoOn`, `focalLoss_strictConvexOn`, `focalLoss_strictConvexOn_Ioo`.
* **Inverse of $\mathsf{L}_\gamma'$**: `focalDerivUpper`, `focalDerivUpper_def`,
  `focalDerivUpper_zero`, `focalDerivUpper_of_pos`, `focalLossDerivInv`, `focalLossDerivInv_def`,
  `mapsTo_focalLossDeriv`, `surjOn_focalLossDeriv`, `focalLossDerivInv_mem_Ioo`,
  `focalLossDerivInv_pos`, `focalLossDerivInv_lt_one`, `focalLossDerivInv_nonneg`,
  `focalLossDeriv_focalLossDerivInv`, `focalLossDerivInv_focalLossDeriv`,
  `focalLossDerivInv_strictMonoOn`, `continuousOn_focalLossDerivInv`,
  `hasDerivAt_focalLossDerivInv`, `hasDerivAt_focalLossDerivInv_deriv`,
  `tendsto_focalLossDerivInv_atBot`, `tendsto_focalLossDerivInv_nhdsLT`,
  `focalLossDerivInv_one_eq`, `focalLossDerivInv_zero_eq`.
* **Auxiliary functions $\phi_\gamma$, $\kappa$, $\mathrm{w}$, $p_\gamma^+$**: `phiFocal`,
  `phiFocal_def`, `phiFocal_eq`, `phiFocal_zero_eq`, `phiFocal_pos`, `phiFocalExt`,
  `phiFocalExt_def`, `phiFocalExt_of_mem_Ioo`, `phiFocalExt_zero`, `phiFocalExt_one_of_pos`,
  `tendsto_phiFocal_nhdsGT_zero`, `tendsto_phiFocal_nhdsLT_one`, `continuousOn_phiFocalExt`,
  `kappaFocal`, `kappaFocal_def`, `wConst`, `wConst_def`, `kappaFocal_strictAntiOn`,
  `tendsto_kappaFocal_nhdsLT_one`, `surjOn_kappaFocal`, `wConst_mem_Ioo`,
  `wConst_mem_Ioo_fifth_fourth`, `kappaFocal_wConst`, `kappaFocal_nonpos_of_ge_wConst`,
  `kappaFocal_pos_of_lt_wConst`, `hasDerivAt_phiFocal`, `phiFocalPeak`, `phiFocalPeak_def`,
  `phiFocalPeak_mem_Ioo`, `kappaFocal_phiFocalPeak`, `phiFocalExt_strictMonoOn_Icc`,
  `phiFocal_strictMonoOn_Ioc`, `phiFocalExt_strictAntiOn_Icc`, `phiFocal_strictAntiOn_Ico`,
  `phiFocal_strictMono_of_lt_kappa`, `phiFocal_strictAnti_of_gt_kappa`,
  `phiFocal_lt_phiFocalPeak_of_ne`, `isMaxOn_phiFocal_phiFocalPeak`,
  `one_lt_phiFocal_phiFocalPeak`, `phiFocalPeak_lt_wConst`, `phiFocalPeak_le_wConst`,
  `phiFocalPeak_le_inv_sq`, `phiFocal_le_rpow_mul_one_add`, `phiFocal_le_one_add`,
  `phiFocal_half_lt_one`, `phiFocal_le_phiFocal_one_sub_div_two`, `phiFocal_one_sub_div_two_lt`.

## Source correspondence

* `AISTATS_arXiv_v2.tex` (Section 2, ll. 253–275 & 343–433;
  Appendix A, ll. 1091–1259): Eq. (1) & Eq. (3) (`def:FocalLoss`), Proposition 1
  (`prop:AnalyticalPropFocalLoss`, Eqs. (7)–(8)), Section 4.1 Taylor remainder helper (Eq. (93)),
  Proposition 2 (`prop:AnalyticalPropFocalLossInverse`, Eq. (13)), and Proposition 3
  (`prop:properties_of_phi_gamma`, Eqs. (14)–(16), Properties 1–5).

## Formalization Notes

Two boundary-case discrepancies at $\gamma = 0$ in
`AISTATS_arXiv_v2.tex` (`arXiv:2603.02533v1`) are resolved in the
formal statements above (documented with counterexamples in `README.md#formalization-notes`):

1. **Proposition 2 (`prop:AnalyticalPropFocalLossInverse`, Eq. (13)) at $\gamma = 0$**: for
   $\gamma = 0$, $\mathsf{L}_0'(p) = -1/p$ maps $(0, 1)$ bijectively onto $(-\infty, -1)$ rather
   than $(-\infty, 0)$, and $\lim_{t \to 0^-} (-1/t) = +\infty \ne 1$. Using
   $\mathrm{focalDerivUpper}(\gamma) = -1$ if $\gamma = 0$ else $0$ restores exact surjectivity
   and limit behavior for all $\gamma \ge 0$.
2. **Proposition 3 (`prop:properties_of_phi_gamma`, Properties 1, 2, 4) at $\gamma = 0$**: for
   $\gamma = 0$, $\phi_0(p) = 1$ identically on $(0, 1)$, so $\lim_{p \to 1^-} \phi_0(p) = 1 \ne 0$,
   $\phi_0$ is constant rather than strictly monotone on $\gamma > \kappa(p)$ or
   $\gamma < \kappa(p)$, and $\arg\max_{p \in (0, 1)} \phi_0(p)$ is non-unique. Properties 1 (at
   $1^-$), 2, and 4 therefore require $\gamma > 0$, while Properties 1 (at $0^+$), 3, and 5 hold
   for all $\gamma \ge 0$.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_02533

/-! ### Private calculus helpers -/

private lemma log_one_div (x : ℝ) : Real.log (1 / x) = -Real.log x := by
  rw [one_div, Real.log_inv]

private lemma hasDerivAt_one_sub (p : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) p := by
  simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)

private lemma hasDerivAt_one_sub_rpow {p : ℝ} (hp : p < 1) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ r) (-r * (1 - p) ^ (r - 1)) p := by
  refine ((hasDerivAt_one_sub p).rpow_const (p := r) (Or.inl (sub_pos.mpr hp).ne')).congr_deriv ?_
  ring

private lemma hasDerivAt_log_one_div {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 / t)) (-p⁻¹) p := by
  refine (Real.hasDerivAt_log hp.ne').fun_neg.congr_of_eventuallyEq ?_
  filter_upwards with t
  exact log_one_div t

private lemma rpow_sub_one_mul_self {x r : ℝ} (hx : 0 < x) : x ^ (r - 1) * x = x ^ r := by
  calc x ^ (r - 1) * x = x ^ (r - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (r - 1 + 1) := (Real.rpow_add hx (r - 1) 1).symm
    _ = x ^ r := by ring_nf

/-! ### Log-loss and Focal-loss -/

/-- The log-loss $\mathsf{L}(p) = \log(1 / p)$ for a prediction score $p$. -/
def logLoss (p : ℝ) : ℝ := Real.log (1 / p)

/-- Definitional unfolding of `logLoss`. -/
theorem logLoss_def (p : ℝ) : logLoss p = Real.log (1 / p) := rfl

/-- The log-loss vanishes at $p = 1$: $\mathsf{L}(1) = 0$. -/
@[simp, grind =]
theorem logLoss_one : logLoss 1 = 0 := by simp [logLoss]

/-- Positivity of the log-loss on $(0, 1)$: if $0 < p < 1$, then $0 < \mathsf{L}(p)$. -/
theorem logLoss_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < logLoss p :=
  Real.log_pos (one_lt_one_div hp0 hp1)

/-- Nonnegativity of the log-loss on $(0, 1]$: if $0 < p \le 1$, then $0 \le \mathsf{L}(p)$. -/
theorem logLoss_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 ≤ logLoss p :=
  Real.log_nonneg (one_le_one_div hp0 hp1)

/-- The focal-loss $\mathsf{L}_\gamma(p) = (1 - p)^\gamma \log(1 / p)$. -/
def focalLoss (γ p : ℝ) : ℝ := (1 - p) ^ γ * Real.log (1 / p)

/-- Definitional unfolding of `focalLoss`. -/
theorem focalLoss_def (γ p : ℝ) : focalLoss γ p = (1 - p) ^ γ * Real.log (1 / p) := rfl

/-- At $\gamma = 0$, the focal-loss reduces to the log-loss: $\mathsf{L}_0(p) = \mathsf{L}(p)$. -/
@[simp, grind =]
theorem focalLoss_zero (p : ℝ) : focalLoss 0 p = logLoss p := by simp [focalLoss, logLoss]

/-- At $p = 1$, the focal-loss vanishes: $\mathsf{L}_\gamma(1) = 0$. -/
@[simp, grind =]
theorem focalLoss_one (γ : ℝ) : focalLoss γ 1 = 0 := by simp [focalLoss]

/-- Nonnegativity of the focal-loss for $p \in (0, 1]$: $0 \le \mathsf{L}_\gamma(p)$. -/
theorem focalLoss_nonneg {γ p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 ≤ focalLoss γ p :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp1) γ) (logLoss_nonneg hp0 hp1)

/-- Strict positivity of the focal-loss on $(0, 1)$: $0 < \mathsf{L}_\gamma(p)$. -/
theorem focalLoss_pos {γ p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < focalLoss γ p :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp1) γ) (logLoss_pos hp0 hp1)

/-- Convexity of $\gamma \mapsto \mathsf{L}_\gamma(p)$ on $[0, \infty)$ for any $p \in (0, 1]$. -/
theorem focalLoss_convexOn_gamma {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ConvexOn ℝ (Ici 0) (fun γ ↦ focalLoss γ p) := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simpa [focalLoss] using convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
  · have hsub : 0 < 1 - p := sub_pos.mpr hp1'
    have hexp : ConvexOn ℝ (Ici 0) (fun γ : ℝ ↦ Real.exp (γ * Real.log (1 - p))) :=
      (convexOn_exp.comp_linearMap (LinearMap.mulRight ℝ (Real.log (1 - p)))).subset
        (subset_univ _) (convex_Ici 0)
    have hcongr : ConvexOn ℝ (Ici 0) (fun γ : ℝ ↦ (1 - p) ^ γ) :=
      hexp.congr fun γ _ ↦ by rw [Real.rpow_def_of_pos hsub, mul_comm]
    refine (hcongr.smul (logLoss_nonneg hp0 hp1)).congr fun γ _ ↦ ?_
    simp [focalLoss_def, logLoss_def, mul_comm]

/-! ### Derivatives, Monotonicity, and Strict Convexity of Focal-Loss -/

/-- First derivative of $\mathsf{L}_\gamma(p)$ with respect to $p$:
$\mathsf{L}_\gamma'(p) = -(1 - p)^{\gamma - 1}\bigl(\gamma \log(1 / p) + \frac{1 - p}{p}\bigr)$. -/
def focalLossDeriv (γ p : ℝ) : ℝ :=
  -(1 - p) ^ (γ - 1) * (γ * Real.log (1 / p) + (1 - p) / p)

/-- Definitional unfolding of `focalLossDeriv`. -/
theorem focalLossDeriv_def (γ p : ℝ) :
    focalLossDeriv γ p = -(1 - p) ^ (γ - 1) * (γ * Real.log (1 / p) + (1 - p) / p) := rfl

/-- Second derivative of $\mathsf{L}_\gamma(p)$ with respect to $p$:
$\mathsf{L}_\gamma''(p) = \frac{(1 - p)^{\gamma - 2}}{p^2}\bigl(\gamma(1 - \gamma)p^2 \log p +
2\gamma p(1 - p) + (1 - p)^2\bigr)$. -/
def focalLossSecondDeriv (γ p : ℝ) : ℝ :=
  (1 - p) ^ (γ - 2) / p ^ 2 *
    (γ * (1 - γ) * p ^ 2 * Real.log p + 2 * γ * p * (1 - p) + (1 - p) ^ 2)

/-- Definitional unfolding of `focalLossSecondDeriv`. -/
theorem focalLossSecondDeriv_def (γ p : ℝ) :
    focalLossSecondDeriv γ p =
      (1 - p) ^ (γ - 2) / p ^ 2 *
        (γ * (1 - γ) * p ^ 2 * Real.log p + 2 * γ * p * (1 - p) + (1 - p) ^ 2) := rfl

/-- Third derivative of $\mathsf{L}_\gamma(p)$ with respect to $p$:
$\mathsf{L}_\gamma'''(p) = \frac{(1 - p)^{\gamma - 3}}{p^3}\bigl(\gamma(\gamma - 1)(\gamma - 2)
p^3 \log p + 3\gamma(1 - \gamma)p^2(1 - p) - 3\gamma p(1 - p)^2 - 2(1 - p)^3\bigr)$. -/
def focalLossThirdDeriv (γ p : ℝ) : ℝ :=
  (1 - p) ^ (γ - 3) / p ^ 3 *
    (γ * (γ - 1) * (γ - 2) * p ^ 3 * Real.log p +
      3 * γ * (1 - γ) * p ^ 2 * (1 - p) -
      3 * γ * p * (1 - p) ^ 2 -
      2 * (1 - p) ^ 3)

/-- Definitional unfolding of `focalLossThirdDeriv`. -/
theorem focalLossThirdDeriv_def (γ p : ℝ) :
    focalLossThirdDeriv γ p =
      (1 - p) ^ (γ - 3) / p ^ 3 *
        (γ * (γ - 1) * (γ - 2) * p ^ 3 * Real.log p +
          3 * γ * (1 - γ) * p ^ 2 * (1 - p) -
          3 * γ * p * (1 - p) ^ 2 -
          2 * (1 - p) ^ 3) := rfl

/-- For fixed $p \in (0, 1)$, $\gamma \mapsto \mathsf{L}_\gamma(p)$ is strictly decreasing
on $[0, \infty)$. -/
theorem focalLoss_strictAntiOn_gamma {p : ℝ} (hp : p ∈ Ioo 0 1) :
    StrictAntiOn (fun γ ↦ focalLoss γ p) (Ici 0) := by
  intro γ₁ _ γ₂ _ hγ
  simp only [focalLoss_def]
  exact mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hp.2) (by linarith [hp.1]) hγ)
    (logLoss_pos hp.1 hp.2)

/-- Differentiability of $p \mapsto \mathsf{L}_\gamma(p)$ on $(0, 1)$ with derivative
`focalLossDeriv γ p`. -/
theorem hasDerivAt_focalLoss (γ : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (focalLoss γ) (focalLossDeriv γ p) p := by
  rw [show focalLoss γ = fun t ↦ (1 - t) ^ γ * Real.log (1 / t) from funext (focalLoss_def γ)]
  refine ((hasDerivAt_one_sub_rpow hp.2 γ).fun_mul (hasDerivAt_log_one_div hp.1)).congr_deriv ?_
  have hrpow : (1 - p) ^ γ = (1 - p) ^ (γ - 1) * (1 - p) :=
    (rpow_sub_one_mul_self (sub_pos.mpr hp.2)).symm
  rw [focalLossDeriv_def, hrpow]; field_simp [hp.1.ne']; ring

/-- Strict negativity of $\mathsf{L}_\gamma'(p)$ on $(0, 1)$ for all $\gamma \ge 0$. -/
theorem focalLossDeriv_neg {γ p : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1) :
    focalLossDeriv γ p < 0 := by
  rw [focalLossDeriv_def]
  have hsub : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog : 0 ≤ Real.log (1 / p) := Real.log_nonneg (one_le_one_div hp.1 hp.2.le)
  have hsum : 0 < γ * Real.log (1 / p) + (1 - p) / p := by
    linarith [mul_nonneg hγ hlog, div_pos hsub hp.1]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.rpow_pos_of_pos hsub (γ - 1))) hsum

/-- Continuity of $p \mapsto \mathsf{L}_\gamma(p)$ on $(0, 1]$ for all $\gamma \ge 0$. -/
theorem continuousOn_focalLoss {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (focalLoss γ) (Ioc 0 1) := by
  have h1 : ContinuousOn (fun p : ℝ ↦ (1 - p) ^ γ) (Ioc 0 1) :=
    ((continuous_const.fun_sub continuous_id).rpow_const fun _ ↦ Or.inr hγ).continuousOn
  have h2 : ContinuousOn (fun p : ℝ ↦ Real.log (1 / p)) (Ioc 0 1) :=
    Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id fun _ hp ↦ hp.1.ne')
      fun _ hp ↦ (one_div_pos.mpr hp.1).ne'
  exact (h1.fun_mul h2).congr fun _ _ ↦ (focalLoss_def γ _).symm

/-- Strict antitonicity of $p \mapsto \mathsf{L}_\gamma(p)$ on $(0, 1]$ for all $\gamma \ge 0$. -/
theorem focalLoss_strictAntiOn {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictAntiOn (focalLoss γ) (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (continuousOn_focalLoss hγ) fun p hp ↦ ?_
  rw [interior_Ioc] at hp; rw [(hasDerivAt_focalLoss γ hp).deriv]; exact focalLossDeriv_neg hγ hp

/-- Differentiability of $p \mapsto \mathsf{L}_\gamma'(p)$ on $(0, 1)$ with derivative
`focalLossSecondDeriv γ p`. -/
theorem hasDerivAt_focalLossDeriv (γ : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (focalLossDeriv γ) (focalLossSecondDeriv γ p) p := by
  rw [show focalLossDeriv γ =
    fun t ↦ -(1 - t) ^ (γ - 1) * (γ * Real.log (1 / t) + (1 - t) / t) from
    funext (focalLossDeriv_def γ)]
  have hA : HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ (γ - 1)) ((γ - 1) * (1 - p) ^ (γ - 2)) p := by
    refine (hasDerivAt_one_sub_rpow hp.2 (γ - 1)).fun_neg.congr_deriv ?_
    rw [show γ - 1 - 1 = γ - 2 by ring]; ring
  have hB1 := (hasDerivAt_log_one_div hp.1).const_mul γ
  have hB2 := (hasDerivAt_one_sub p).fun_div (hasDerivAt_id p) hp.1.ne'
  refine (hA.fun_mul (hB1.fun_add hB2)).congr_deriv ?_
  simp only [id_eq]; rw [focalLossSecondDeriv_def]
  have hrpow1 : (1 - p) ^ (γ - 1) = (1 - p) ^ (γ - 2) * (1 - p) := by
    rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add (sub_pos.mpr hp.2), Real.rpow_one]
  rw [hrpow1, log_one_div]; field_simp [hp.1.ne']; ring

/-- Strict positivity of $\mathsf{L}_\gamma''(p)$ on $(0, 1)$ for all $\gamma \ge 0$. -/
theorem focalLossSecondDeriv_pos {γ p : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1) :
    0 < focalLossSecondDeriv γ p := by
  rw [focalLossSecondDeriv_def]
  have hsub : 0 < 1 - p := sub_pos.mpr hp.2
  refine mul_pos (div_pos (Real.rpow_pos_of_pos hsub (γ - 2)) (sq_pos_of_pos hp.1)) ?_
  by_cases hγ1 : 1 < γ
  · have h1 : 0 < γ * (1 - γ) * p ^ 2 * Real.log p :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (sq_pos_of_pos hp.1))
        (Real.log_neg hp.1 hp.2)
    have h2 : 0 ≤ 2 * γ * p * (1 - p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ) hp.1.le) hsub.le
    linarith [sq_pos_of_pos hsub]
  · push Not at hγ1
    have hlog_ge : 1 - 1 / p ≤ Real.log p := by
      have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp.1)
      rw [log_one_div] at h; linarith
    have hc : 0 ≤ γ * (1 - γ) * p ^ 2 :=
      mul_nonneg (mul_nonneg hγ (sub_nonneg.mpr hγ1)) (sq_nonneg p)
    have hid : γ * (1 - γ) * p ^ 2 * (1 - 1 / p) + 2 * γ * p * (1 - p) + (1 - p) ^ 2 =
        (1 - p) * (γ ^ 2 * p + γ * p + (1 - p)) := by field_simp [hp.1.ne']; ring
    have hpos : 0 < (1 - p) * (γ ^ 2 * p + γ * p + (1 - p)) :=
      mul_pos hsub (by linarith [mul_nonneg (sq_nonneg γ) hp.1.le, mul_nonneg hγ hp.1.le])
    linarith [mul_le_mul_of_nonneg_left hlog_ge hc]

/-- Differentiability of $p \mapsto \mathsf{L}_\gamma''(p)$ on $(0, 1)$ with derivative
`focalLossThirdDeriv γ p`. -/
theorem hasDerivAt_focalLossSecondDeriv (γ : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (focalLossSecondDeriv γ) (focalLossThirdDeriv γ p) p := by
  rw [show focalLossSecondDeriv γ = fun t ↦ (1 - t) ^ (γ - 2) / t ^ 2 *
    (γ * (1 - γ) * t ^ 2 * Real.log t + 2 * γ * t * (1 - t) + (1 - t) ^ 2) from
    funext (focalLossSecondDeriv_def γ)]
  have hp0 : p ≠ 0 := hp.1.ne'
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p) p := by
    simpa [pow_one] using (hasDerivAt_id p).fun_pow 2
  have hpre := (hasDerivAt_one_sub_rpow hp.2 (γ - 2)).fun_div hsq (pow_ne_zero 2 hp0)
  have hbr1 := (hsq.const_mul (γ * (1 - γ))).fun_mul (Real.hasDerivAt_log hp0)
  have hbr2 := ((hasDerivAt_id p).const_mul (2 * γ)).fun_mul (hasDerivAt_one_sub p)
  have hbr3 := (hasDerivAt_one_sub p).fun_pow 2
  refine (hpre.fun_mul ((hbr1.fun_add hbr2).fun_add hbr3)).congr_deriv ?_
  simp only [id_eq]; rw [focalLossThirdDeriv_def, show γ - 2 - 1 = γ - 3 by ring]
  have hrpow2 : (1 - p) ^ (γ - 2) = (1 - p) ^ (γ - 3) * (1 - p) := by
    rw [show γ - 2 = (γ - 3) + 1 by ring, Real.rpow_add (sub_pos.mpr hp.2), Real.rpow_one]
  rw [hrpow2]; field_simp [hp0]; ring

/-- Strict monotonicity of $p \mapsto \mathsf{L}_\gamma'(p)$ on $(0, 1)$ for all $\gamma \ge 0$. -/
theorem focalLossDeriv_strictMonoOn {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictMonoOn (focalLossDeriv γ) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun p hp ↦ (hasDerivAt_focalLossDeriv γ hp).continuousAt.continuousWithinAt) fun p hp ↦ ?_
  rw [interior_Ioo] at hp; rw [(hasDerivAt_focalLossDeriv γ hp).deriv]
  exact focalLossSecondDeriv_pos hγ hp

/-- Strict convexity of $p \mapsto \mathsf{L}_\gamma(p)$ on $(0, 1]$ for all $\gamma \ge 0$. -/
theorem focalLoss_strictConvexOn {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictConvexOn ℝ (Ioc 0 1) (focalLoss γ) := by
  have hmono : StrictMonoOn (deriv (focalLoss γ)) (interior (Ioc 0 1)) := by
    rw [interior_Ioc]
    exact (focalLossDeriv_strictMonoOn hγ).congr fun p hp ↦ (hasDerivAt_focalLoss γ hp).deriv.symm
  exact hmono.strictConvexOn_of_deriv (convex_Ioc 0 1) (continuousOn_focalLoss hγ)

/-- Strict convexity of $p \mapsto \mathsf{L}_\gamma(p)$ on $(0, 1)$ for all $\gamma \ge 0$. -/
theorem focalLoss_strictConvexOn_Ioo {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictConvexOn ℝ (Ioo 0 1) (focalLoss γ) :=
  (focalLoss_strictConvexOn hγ).subset Ioo_subset_Ioc_self (convex_Ioo 0 1)

/-! ### Inverse of the Focal-Loss Derivative -/

/-- Exact supremum of $\mathsf{L}_\gamma'(p)$ on $(0, 1)$: $-1$ if $\gamma = 0$ else $0$. -/
def focalDerivUpper (γ : ℝ) : ℝ := if γ = 0 then -1 else 0

/-- Definitional unfolding of `focalDerivUpper`. -/
theorem focalDerivUpper_def (γ : ℝ) : focalDerivUpper γ = if γ = 0 then -1 else 0 := rfl

/-- At $\gamma = 0$, the upper endpoint of the range of $\mathsf{L}_0'$ is $-1$. -/
@[simp, grind =]
theorem focalDerivUpper_zero : focalDerivUpper 0 = -1 := by simp [focalDerivUpper]

/-- For $\gamma > 0$, the upper endpoint of the range of $\mathsf{L}_\gamma'$ is $0$. -/
theorem focalDerivUpper_of_pos {γ : ℝ} (hγ : 0 < γ) : focalDerivUpper γ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hγ.ne'

/-- Inverse of $p \mapsto \mathsf{L}_\gamma'(p)$ on $(0, 1)$, defined via `Function.invFunOn`. -/
def focalLossDerivInv (γ t : ℝ) : ℝ := Function.invFunOn (focalLossDeriv γ) (Ioo 0 1) t

/-- Definitional unfolding of `focalLossDerivInv`. -/
theorem focalLossDerivInv_def (γ t : ℝ) :
    focalLossDerivInv γ t = Function.invFunOn (focalLossDeriv γ) (Ioo 0 1) t := rfl

private lemma focalLossDeriv_zero_eq {p : ℝ} (hp : p < 1) : focalLossDeriv 0 p = -1 / p := by
  rw [focalLossDeriv_def, zero_sub, Real.rpow_neg_one]; field_simp [(sub_pos.mpr hp).ne']; ring

/-- For $\gamma \ge 0$, $\mathsf{L}_\gamma'$ maps $(0, 1)$ into
$(-\infty, \mathrm{focalDerivUpper}(\gamma))$. -/
theorem mapsTo_focalLossDeriv {γ : ℝ} (hγ : 0 ≤ γ) :
    MapsTo (focalLossDeriv γ) (Ioo 0 1) (Iio (focalDerivUpper γ)) := by
  intro p hp
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [mem_Iio, focalDerivUpper_zero, focalLossDeriv_zero_eq hp.2]
    linarith [one_lt_one_div hp.1 hp.2, show -1 / p = -(1 / p) by ring]
  · rw [mem_Iio, focalDerivUpper_of_pos hγ_pos]; exact focalLossDeriv_neg hγ hp

private lemma tendsto_one_sub_div_nhdsGT_zero :
    Tendsto (fun p : ℝ ↦ (1 - p) / p) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro B
  have hδ : 0 < (max B 0 + 2)⁻¹ := inv_pos.mpr (by linarith [le_max_right B 0])
  filter_upwards [Ioo_mem_nhdsGT hδ] with p hp
  have hinv : max B 0 + 2 < p⁻¹ := (lt_inv_comm₀ hp.1 (by linarith [le_max_right B 0])).mp hp.2
  rw [show (1 - p) / p = p⁻¹ - 1 by field_simp [hp.1.ne']]; linarith [le_max_left B 0]

private lemma tendsto_focalLossDeriv_nhdsGT_zero {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (focalLossDeriv γ) (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun p : ℝ ↦ -(1 - p) ^ (γ - 1)) (𝓝[>] 0) (𝓝 (-1)) := by
    have hc : ContinuousAt (fun p : ℝ ↦ -(1 - p) ^ (γ - 1)) 0 :=
      (((continuous_const.fun_sub continuous_id).continuousAt).rpow_const
        (Or.inl (by norm_num))).fun_neg
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : Tendsto (fun p : ℝ ↦ γ * Real.log (1 / p) + (1 - p) / p) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_one_sub_div_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    linarith [mul_nonneg hγ (Real.log_nonneg (one_le_one_div hp.1 hp.2.le))]
  exact (Tendsto.neg_mul_atTop (by norm_num : (-1 : ℝ) < 0) h1 h2).congr
    fun p ↦ (focalLossDeriv_def γ p).symm

private lemma tendsto_focalLossDeriv_nhdsLT_one {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (focalLossDeriv γ) (𝓝[<] 1) (𝓝 (focalDerivUpper γ)) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [focalDerivUpper_zero]
    have hc : ContinuousAt (fun p : ℝ ↦ (-1 : ℝ) / p) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    refine (by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)) :
      Tendsto (fun p : ℝ ↦ -1 / p) (𝓝[<] 1) (𝓝 (-1))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp; exact (focalLossDeriv_zero_eq hp).symm
  · rw [focalDerivUpper_of_pos hγ_pos]
    have hbase : Tendsto (fun p : ℝ ↦ (1 - p) ^ γ / p) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun p : ℝ ↦ (1 - p) ^ γ / p) 1 :=
        ((continuous_const.fun_sub continuous_id).continuousAt.rpow_const
          (Or.inr hγ_pos.le)).div continuousAt_id one_ne_zero
      simpa [Real.zero_rpow hγ_pos.ne'] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    have hsq : Tendsto (fun p : ℝ ↦ (1 - p) ^ (γ - 1) * Real.log (1 / p)) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hp.2.le) _) (logLoss_nonneg hp.1 hp.2.le)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
        have hsub : 0 < 1 - p := sub_pos.mpr hp.2
        have hlog : Real.log (1 / p) ≤ (1 - p) / p := by
          have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp.1)
          have hid : 1 / p - 1 = (1 - p) / p := by field_simp [hp.1.ne']
          linarith
        calc (1 - p) ^ (γ - 1) * Real.log (1 / p)
            ≤ (1 - p) ^ (γ - 1) * ((1 - p) / p) :=
              mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hsub.le _)
          _ = ((1 - p) ^ (γ - 1) * (1 - p)) / p := by ring
          _ = (1 - p) ^ γ / p := by rw [rpow_sub_one_mul_self hsub]
    refine (by simpa using ((hsq.const_mul γ).add hbase).neg : Tendsto (fun p : ℝ ↦
      -(γ * ((1 - p) ^ (γ - 1) * Real.log (1 / p)) + (1 - p) ^ γ / p)) (𝓝[<] 1) (𝓝 0)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    have hrpow : (1 - p) ^ γ = (1 - p) ^ (γ - 1) * (1 - p) :=
      (rpow_sub_one_mul_self (sub_pos.mpr hp.2)).symm
    rw [focalLossDeriv_def, hrpow]; ring

/-- Surjectivity of $\mathsf{L}_\gamma'$ from $(0, 1)$ onto
$(-\infty, \mathrm{focalDerivUpper}(\gamma))$ for $\gamma \ge 0$. -/
theorem surjOn_focalLossDeriv {γ : ℝ} (hγ : 0 ≤ γ) :
    SurjOn (focalLossDeriv γ) (Ioo 0 1) (Iio (focalDerivUpper γ)) := by
  intro t ht; rw [mem_Iio] at ht
  obtain ⟨a, ha_gt, ha_lt⟩ := (((tendsto_focalLossDeriv_nhdsGT_zero hγ).eventually
    (eventually_lt_atBot t)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨b, hb_gt, hb_mem⟩ := (((tendsto_focalLossDeriv_nhdsLT_one hγ).eventually
    (Ioi_mem_nhds ht)).and (Ioo_mem_nhdsLT ha_lt.2)).exists
  have hcont : ContinuousOn (focalLossDeriv γ) (Icc a b) := fun p hp ↦
    (hasDerivAt_focalLossDeriv γ ⟨ha_lt.1.trans_le hp.1, hp.2.trans_lt hb_mem.2⟩).continuousAt
      |>.continuousWithinAt
  obtain ⟨p, hp_cc, hp_eq⟩ := intermediate_value_Icc hb_mem.1.le hcont ⟨ha_gt.le, hb_gt.le⟩
  exact ⟨p, ⟨ha_lt.1.trans_le hp_cc.1, hp_cc.2.trans_lt hb_mem.2⟩, hp_eq⟩

/-- Interior membership $(\mathsf{L}_\gamma')^{-1}(t) \in (0, 1)$ for
$t < \mathrm{focalDerivUpper}(\gamma)$. -/
theorem focalLossDerivInv_mem_Ioo {γ t : ℝ} (hγ : 0 ≤ γ) (ht : t < focalDerivUpper γ) :
    focalLossDerivInv γ t ∈ Ioo 0 1 := Function.invFunOn_mem (surjOn_focalLossDeriv hγ ht)

/-- Positivity $0 < (\mathsf{L}_\gamma')^{-1}(t)$ for $t < \mathrm{focalDerivUpper}(\gamma)$. -/
theorem focalLossDerivInv_pos {γ t : ℝ} (hγ : 0 ≤ γ) (ht : t < focalDerivUpper γ) :
    0 < focalLossDerivInv γ t := (focalLossDerivInv_mem_Ioo hγ ht).1

/-- Upper bound $(\mathsf{L}_\gamma')^{-1}(t) < 1$ for $t < \mathrm{focalDerivUpper}(\gamma)$. -/
theorem focalLossDerivInv_lt_one {γ t : ℝ} (hγ : 0 ≤ γ) (ht : t < focalDerivUpper γ) :
    focalLossDerivInv γ t < 1 := (focalLossDerivInv_mem_Ioo hγ ht).2

/-- Nonnegativity $0 \le (\mathsf{L}_\gamma')^{-1}(t)$ for
$t < \mathrm{focalDerivUpper}(\gamma)$. -/
theorem focalLossDerivInv_nonneg {γ t : ℝ} (hγ : 0 ≤ γ) (ht : t < focalDerivUpper γ) :
    0 ≤ focalLossDerivInv γ t := (focalLossDerivInv_pos hγ ht).le

/-- Right-inverse identity $\mathsf{L}_\gamma'((\mathsf{L}_\gamma')^{-1}(t)) = t$. -/
theorem focalLossDeriv_focalLossDerivInv {γ t : ℝ} (hγ : 0 ≤ γ) (ht : t < focalDerivUpper γ) :
    focalLossDeriv γ (focalLossDerivInv γ t) = t :=
  Function.invFunOn_eq (surjOn_focalLossDeriv hγ ht)

/-- Left-inverse identity $(\mathsf{L}_\gamma')^{-1}(\mathsf{L}_\gamma'(p)) = p$ on $(0, 1)$. -/
theorem focalLossDerivInv_focalLossDeriv {γ p : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1) :
    focalLossDerivInv γ (focalLossDeriv γ p) = p := by
  have ht : focalLossDeriv γ p < focalDerivUpper γ := mapsTo_focalLossDeriv hγ hp
  exact (focalLossDeriv_strictMonoOn hγ).injOn (focalLossDerivInv_mem_Ioo hγ ht) hp
    (focalLossDeriv_focalLossDerivInv hγ ht)

/-- Strict monotonicity of $(\mathsf{L}_\gamma')^{-1}$ on
$(-\infty, \mathrm{focalDerivUpper}(\gamma))$. -/
theorem focalLossDerivInv_strictMonoOn {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictMonoOn (focalLossDerivInv γ) (Iio (focalDerivUpper γ)) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂; by_contra hle; push Not at hle
  have hmono := (focalLossDeriv_strictMonoOn hγ).monotoneOn
    (focalLossDerivInv_mem_Ioo hγ ht₂) (focalLossDerivInv_mem_Ioo hγ ht₁) hle
  rw [focalLossDeriv_focalLossDerivInv hγ ht₂, focalLossDeriv_focalLossDerivInv hγ ht₁] at hmono
  linarith

private def focalDerivOrderIso {γ : ℝ} (hγ : 0 ≤ γ) :
    Ioo (0 : ℝ) 1 ≃o Iio (focalDerivUpper γ) where
  toFun p := ⟨focalLossDeriv γ p.1, mapsTo_focalLossDeriv hγ p.2⟩
  invFun t := ⟨focalLossDerivInv γ t.1, focalLossDerivInv_mem_Ioo hγ t.2⟩
  left_inv p := Subtype.ext (focalLossDerivInv_focalLossDeriv hγ p.2)
  right_inv t := Subtype.ext (focalLossDeriv_focalLossDerivInv hγ t.2)
  map_rel_iff' {p q} := (focalLossDeriv_strictMonoOn hγ).le_iff_le p.2 q.2

/-- Continuity of $(\mathsf{L}_\gamma')^{-1}$ on $(-\infty, \mathrm{focalDerivUpper}(\gamma))$. -/
theorem continuousOn_focalLossDerivInv {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (focalLossDerivInv γ) (Iio (focalDerivUpper γ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (focalDerivOrderIso hγ).toHomeomorph.symm.continuous

/-- Differentiability of $(\mathsf{L}_\gamma')^{-1}$ at $t < \mathrm{focalDerivUpper}(\gamma)$:
$\frac{\mathrm{d}}{\mathrm{d}t}(\mathsf{L}_\gamma')^{-1}(t) =
\frac{1}{\mathsf{L}_\gamma''((\mathsf{L}_\gamma')^{-1}(t))}$. -/
theorem hasDerivAt_focalLossDerivInv {γ t : ℝ} (hγ : 0 ≤ γ) (ht : t < focalDerivUpper γ) :
    HasDerivAt (focalLossDerivInv γ)
      (1 / focalLossSecondDeriv γ (focalLossDerivInv γ t)) t := by
  have hp : focalLossDerivInv γ t ∈ Ioo 0 1 := focalLossDerivInv_mem_Ioo hγ ht
  have hg : ContinuousAt (focalLossDerivInv γ) t :=
    (continuousOn_focalLossDerivInv hγ).continuousAt (Iio_mem_nhds ht)
  have hfg : ∀ᶠ s in 𝓝 t, focalLossDeriv γ (focalLossDerivInv γ s) = s :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ focalLossDeriv_focalLossDerivInv hγ hs
  simpa only [one_div] using (hasDerivAt_focalLossDeriv γ hp).of_local_left_inverse hg
    (focalLossSecondDeriv_pos hγ hp).ne' hfg

/-- Second derivative of $(\mathsf{L}_\gamma')^{-1}$ at $t < \mathrm{focalDerivUpper}(\gamma)$,
given by $-\mathsf{L}_\gamma'''(u) / (\mathsf{L}_\gamma''(u))^3$ at
$u = (\mathsf{L}_\gamma')^{-1}(t)$. -/
theorem hasDerivAt_focalLossDerivInv_deriv {γ t : ℝ} (hγ : 0 ≤ γ) (ht : t < focalDerivUpper γ) :
    HasDerivAt (fun s ↦ 1 / focalLossSecondDeriv γ (focalLossDerivInv γ s))
      (-focalLossThirdDeriv γ (focalLossDerivInv γ t) /
        focalLossSecondDeriv γ (focalLossDerivInv γ t) ^ 3) t := by
  have hp : focalLossDerivInv γ t ∈ Ioo 0 1 := focalLossDerivInv_mem_Ioo hγ ht
  have hf2 : focalLossSecondDeriv γ (focalLossDerivInv γ t) ≠ 0 :=
    (focalLossSecondDeriv_pos hγ hp).ne'
  have hcomp : HasDerivAt (fun s ↦ focalLossSecondDeriv γ (focalLossDerivInv γ s))
      (focalLossThirdDeriv γ (focalLossDerivInv γ t) *
        (1 / focalLossSecondDeriv γ (focalLossDerivInv γ t))) t :=
    (hasDerivAt_focalLossSecondDeriv γ hp).comp t (hasDerivAt_focalLossDerivInv hγ ht)
  convert hcomp.fun_inv hf2 using 1
  · ext s; rw [one_div]
  · field_simp [hf2]

/-- Limit of $(\mathsf{L}_\gamma')^{-1}(t)$ as $t \to -\infty$:
$\lim_{t \to -\infty} (\mathsf{L}_\gamma')^{-1}(t) = 0$. -/
theorem tendsto_focalLossDerivInv_atBot {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (focalLossDerivInv γ) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_atBot]
  set p₀ : ℝ := min (1 / 2) (ε / 2)
  have hp₀_mem : p₀ ∈ Ioo 0 1 :=
    ⟨lt_min (by norm_num) (half_pos hε), (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨focalLossDeriv γ p₀, fun t ht ↦ ?_⟩
  have ht_upper : t < focalDerivUpper γ := ht.trans_lt (mapsTo_focalLossDeriv hγ hp₀_mem)
  have hle : focalLossDerivInv γ t ≤ p₀ := by
    by_contra hgt; push Not at hgt
    have hlt := focalLossDeriv_strictMonoOn hγ hp₀_mem (focalLossDerivInv_mem_Ioo hγ ht_upper) hgt
    rw [focalLossDeriv_focalLossDerivInv hγ ht_upper] at hlt; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (focalLossDerivInv_pos hγ ht_upper)]
  exact hle.trans_lt ((min_le_right (1 / 2) (ε / 2)).trans_lt (half_lt_self hε))

/-- Left-hand limit of $(\mathsf{L}_\gamma')^{-1}(t)$ at the upper endpoint
$\mathrm{focalDerivUpper}(\gamma)$: $\lim_{t \to \mathrm{focalDerivUpper}(\gamma)^-}
(\mathsf{L}_\gamma')^{-1}(t) = 1$. -/
theorem tendsto_focalLossDerivInv_nhdsLT {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (focalLossDerivInv γ) (𝓝[<] (focalDerivUpper γ)) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set p₁ : ℝ := max (1 / 2) (1 - ε / 2)
  have hp₁_mem : p₁ ∈ Ioo 0 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hfp₁ : focalLossDeriv γ p₁ < focalDerivUpper γ := mapsTo_focalLossDeriv hγ hp₁_mem
  refine ⟨focalDerivUpper γ - focalLossDeriv γ p₁, sub_pos.mpr hfp₁, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht)] at hdist
  have hgt : p₁ < focalLossDerivInv γ t := by
    by_contra hle; push Not at hle
    have hmono := (focalLossDeriv_strictMonoOn hγ).monotoneOn
      (focalLossDerivInv_mem_Ioo hγ ht) hp₁_mem hle
    rw [focalLossDeriv_focalLossDerivInv hγ ht] at hmono; linarith
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (focalLossDerivInv_lt_one hγ ht))]
  have : 1 - ε / 2 ≤ p₁ := le_max_right _ _; linarith

/-- Closed-form inverse at $\gamma = 1$: for $t < 0$,
$(\mathsf{L}_1')^{-1}(t) = \bigl(W_0(e^{1 - t})\bigr)^{-1}$. -/
theorem focalLossDerivInv_one_eq {t : ℝ} (ht : t < 0) :
    focalLossDerivInv 1 t = (Real.lambertW (Real.exp (1 - t)))⁻¹ := by
  set x : ℝ := Real.exp (1 - t); set w : ℝ := Real.lambertW x; set p : ℝ := w⁻¹
  have hexp_gt : Real.exp 1 < x := Real.exp_lt_exp.mpr (by linarith)
  have hw_gt_one : 1 < w := by
    have hge : -Real.exp (-1) ≤ Real.exp 1 :=
      le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) (Real.exp_pos 1).le
    rw [← Real.lambertW_exp_one]
    exact Real.lambertW_strictMonoOn hge (hge.trans hexp_gt.le) hexp_gt
  have hw_pos : 0 < w := zero_lt_one.trans hw_gt_one
  have hp_mem : p ∈ Ioo 0 1 := ⟨inv_pos.mpr hw_pos, inv_lt_one_of_one_lt₀ hw_gt_one⟩
  have hderiv : focalLossDeriv 1 p = t := by
    rw [focalLossDeriv_def, sub_self, Real.rpow_zero]
    have hW_log : w + Real.log w = 1 - t := by
      simpa [w, x, Real.log_exp] using Real.lambertW_add_log_eq_log (Real.exp_pos (1 - t))
    have hdiv : (1 - p) / p = w - 1 := by simp only [p]; field_simp [hw_pos.ne']
    rw [show Real.log (1 / p) = Real.log w by simp [p], hdiv]; linarith
  rw [← hderiv]; exact focalLossDerivInv_focalLossDeriv zero_le_one hp_mem

/-- Closed-form inverse at $\gamma = 0$: for $t < -1$, $(\mathsf{L}_0')^{-1}(t) = -1 / t$. -/
theorem focalLossDerivInv_zero_eq {t : ℝ} (ht : t < -1) :
    focalLossDerivInv 0 t = -1 / t := by
  set p : ℝ := -1 / t
  have ht_neg : t < 0 := by linarith
  have hp_lt_one : p < 1 := by rw [div_lt_one_of_neg ht_neg]; linarith
  have hp_mem : p ∈ Ioo 0 1 := ⟨div_pos_of_neg_of_neg (by norm_num) ht_neg, hp_lt_one⟩
  have hderiv : focalLossDeriv 0 p = t := by
    rw [focalLossDeriv_zero_eq hp_lt_one]; simp only [p]; field_simp [ht_neg.ne]
  rw [← hderiv]; exact focalLossDerivInv_focalLossDeriv le_rfl hp_mem

/-! ### Auxiliary Functions $\phi_\gamma$, $\kappa$, $\mathrm{w}$, and $p_\gamma^+$ -/

/-- The auxiliary function $\phi_\gamma(p) = -p \mathsf{L}_\gamma'(p)$. -/
def phiFocal (γ p : ℝ) : ℝ := -p * focalLossDeriv γ p

/-- Definitional unfolding of `phiFocal`. -/
theorem phiFocal_def (γ p : ℝ) : phiFocal γ p = -p * focalLossDeriv γ p := rfl

/-- Expanded formula for $\phi_\gamma(p)$ when $p \ne 0$:
$\phi_\gamma(p) = (1 - p)^{\gamma - 1}(\gamma p \log(1 / p) + (1 - p))$. -/
theorem phiFocal_eq {γ p : ℝ} (hp : p ≠ 0) :
    phiFocal γ p = (1 - p) ^ (γ - 1) * (γ * p * Real.log (1 / p) + (1 - p)) := by
  rw [phiFocal_def, focalLossDeriv_def]; field_simp [hp]

/-- At $\gamma = 0$, $\phi_0(p) = 1$ for every $p \notin \{0, 1\}$. -/
theorem phiFocal_zero_eq {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) : phiFocal 0 p = 1 := by
  rw [phiFocal_eq hp0, zero_sub, Real.rpow_neg_one, zero_mul, zero_mul, zero_add]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hp1.symm)

/-- Strict positivity of $\phi_\gamma(p)$ on $(0, 1)$ for all $\gamma \ge 0$. -/
theorem phiFocal_pos {γ p : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1) : 0 < phiFocal γ p :=
  mul_pos_of_neg_of_neg (neg_lt_zero.mpr hp.1) (focalLossDeriv_neg hγ hp)

/-- Continuous extension of $\phi_\gamma$ to $[0, 1]$: equals $1$ at $p \le 0$, equals $1$ (if
$\gamma = 0$) or $0$ (if $\gamma \ne 0$) at $p \ge 1$, and equals $\phi_\gamma(p)$ on $(0, 1)$. -/
def phiFocalExt (γ p : ℝ) : ℝ :=
  if p ≤ 0 then 1 else if 1 ≤ p then (if γ = 0 then 1 else 0) else phiFocal γ p

/-- Definitional unfolding of `phiFocalExt`. -/
theorem phiFocalExt_def (γ p : ℝ) :
    phiFocalExt γ p =
      if p ≤ 0 then 1 else if 1 ≤ p then (if γ = 0 then 1 else 0) else phiFocal γ p := rfl

/-- On $(0, 1)$, `phiFocalExt γ` coincides with `phiFocal γ`. -/
theorem phiFocalExt_of_mem_Ioo {γ p : ℝ} (hp : p ∈ Ioo 0 1) :
    phiFocalExt γ p = phiFocal γ p := by
  rw [phiFocalExt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp.1),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp.2)]

/-- Value of `phiFocalExt γ` at $p = 0$: $\phi_\gamma(0^+) = 1$. -/
@[simp, grind =]
theorem phiFocalExt_zero (γ : ℝ) : phiFocalExt γ 0 = 1 := by simp [phiFocalExt]

/-- Value of `phiFocalExt γ` at $p = 1$ for $\gamma > 0$: $\phi_\gamma(1) = 0$. -/
theorem phiFocalExt_one_of_pos {γ : ℝ} (hγ : 0 < γ) : phiFocalExt γ 1 = 0 := by
  simp [phiFocalExt, hγ.ne']

/-- Right-hand limit of $\phi_\gamma(p)$ as $p \to 0^+$: $\lim_{p \to 0^+} \phi_\gamma(p) = 1$. -/
theorem tendsto_phiFocal_nhdsGT_zero (γ : ℝ) :
    Tendsto (phiFocal γ) (𝓝[>] 0) (𝓝 1) := by
  have h1c : Continuous (fun p : ℝ ↦ (1 : ℝ) - p) :=
    (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).fun_sub continuous_id
  have hmul_log : Tendsto (fun p : ℝ ↦ p * Real.log (1 / p)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun p : ℝ ↦ -(p * Real.log p)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.fun_neg.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact hc.congr fun p ↦ by rw [log_one_div, mul_neg]
  have h1 : Tendsto (fun p : ℝ ↦ (1 - p) ^ (γ - 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((h1c.continuousAt (x := 0)).rpow_const (Or.inl (by norm_num))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : Tendsto (fun p : ℝ ↦ γ * (p * Real.log (1 / p)) + (1 - p)) (𝓝[>] 0) (𝓝 1) := by
    have hsub : Tendsto (fun p : ℝ ↦ (1 : ℝ) - p) (𝓝[>] 0) (𝓝 1) := by
      simpa using (h1c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using (hmul_log.const_mul γ).add hsub
  refine (by simpa using h1.mul h2 : Tendsto (fun p : ℝ ↦
    (1 - p) ^ (γ - 1) * (γ * (p * Real.log (1 / p)) + (1 - p))) (𝓝[>] 0) (𝓝 1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp; rw [phiFocal_eq (mem_Ioi.mp hp).ne']; ring

/-- Left-hand limit of $\phi_\gamma(p)$ as $p \to 1^-$ for $\gamma > 0$:
$\lim_{p \to 1^-} \phi_\gamma(p) = 0$. -/
theorem tendsto_phiFocal_nhdsLT_one {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (phiFocal γ) (𝓝[<] 1) (𝓝 0) := by
  have hid : Tendsto (fun p : ℝ ↦ -p) (𝓝[<] 1) (𝓝 (-1)) :=
    (continuous_neg.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hderiv : Tendsto (focalLossDeriv γ) (𝓝[<] 1) (𝓝 0) := by
    simpa [focalDerivUpper_of_pos hγ] using tendsto_focalLossDeriv_nhdsLT_one hγ.le
  simpa [phiFocal_def] using (hid.mul hderiv).congr fun p ↦ (phiFocal_def γ p).symm

/-- Continuity of the extended function `phiFocalExt γ` on $[0, 1]$ for all $\gamma \ge 0$. -/
theorem continuousOn_phiFocalExt {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (phiFocalExt γ) (Icc 0 1) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · refine (continuousOn_const (c := (1 : ℝ))).congr fun p hp ↦ ?_
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · exact phiFocalExt_zero 0
    · rcases eq_or_lt_of_le hp.2 with rfl | hp1
      · simp [phiFocalExt]
      · rw [phiFocalExt_of_mem_Ioo ⟨hp0, hp1⟩, phiFocal_zero_eq hp0.ne' hp1.ne]
  · intro p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · have hset : Icc (0 : ℝ) 1 = insert 0 (Ioc 0 1) := by ext q; simp [le_iff_eq_or_lt, eq_comm]
      rw [ContinuousWithinAt, hset, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds _ 0, ?_⟩
      rw [phiFocalExt_zero, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
      refine (tendsto_phiFocal_nhdsGT_zero γ).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq; exact (phiFocalExt_of_mem_Ioo hq).symm
    · rcases eq_or_lt_of_le hp.2 with rfl | hp1
      · have hset : Icc (0 : ℝ) 1 = insert 1 (Ico 0 1) := by ext q; simp [le_iff_eq_or_lt]
        rw [ContinuousWithinAt, hset, nhdsWithin_insert, tendsto_sup]
        refine ⟨tendsto_pure_nhds _ 1, ?_⟩
        rw [phiFocalExt_one_of_pos hγ_pos, nhdsWithin_Ico_eq_nhdsLT zero_lt_one]
        refine (tendsto_phiFocal_nhdsLT_one hγ_pos).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
        exact (phiFocalExt_of_mem_Ioo hq).symm
      · have hcont_phi : ContinuousAt (phiFocal γ) p := by
          have h1 : ContinuousAt (fun q : ℝ ↦ (1 - q) ^ (γ - 1)) p :=
            ((continuous_const.fun_sub continuous_id).continuousAt).rpow_const
              (Or.inl (sub_pos.mpr hp1).ne')
          have h2 : ContinuousAt (fun q : ℝ ↦ γ * q * Real.log (1 / q) + (1 - q)) p := by
            refine (((continuous_const.fun_mul continuous_id).continuousAt).fun_mul ?_).fun_add
              (continuous_const.fun_sub continuous_id).continuousAt
            exact (Real.continuousAt_log (one_div_pos.mpr hp0).ne').comp
              (continuousAt_const.div continuousAt_id hp0.ne')
          refine (h1.fun_mul h2).congr ?_
          filter_upwards [Ioo_mem_nhds hp0 hp1] with q hq; exact (phiFocal_eq hq.1.ne').symm
        exact (hcont_phi.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hp0 hp1)
          fun _ hq ↦ phiFocalExt_of_mem_Ioo hq)).continuousWithinAt

/-- The threshold function $\kappa(p) = \frac{1}{p} - \frac{2(1 - p)}{p \log(1 / p)}$
on $(0, 1)$. -/
def kappaFocal (p : ℝ) : ℝ := 1 / p - 2 * (1 - p) / (p * Real.log (1 / p))

/-- Definitional unfolding of `kappaFocal`. -/
theorem kappaFocal_def (p : ℝ) :
    kappaFocal p = 1 / p - 2 * (1 - p) / (p * Real.log (1 / p)) := rfl

/-- The Lambert-$W$ constant $\mathrm{w} = -\frac{1}{2} W_0(-2 e^{-2}) \approx 0.2032$. -/
def wConst : ℝ := -(1 / 2) * Real.lambertW (-2 * Real.exp (-2))

/-- Definitional unfolding of `wConst`. -/
theorem wConst_def : wConst = -(1 / 2) * Real.lambertW (-2 * Real.exp (-2)) := rfl

private def kappaNumAux (p : ℝ) : ℝ := 2 * p - 1 - (Real.log (1 / p) - 1) ^ 2

private lemma hasDerivAt_kappaNumAux {p : ℝ} (hp : 0 < p) :
    HasDerivAt kappaNumAux (2 * (p - Real.log p - 1) / p) p := by
  rw [show kappaNumAux = fun t ↦ 2 * t - 1 - (Real.log (1 / t) - 1) ^ 2 from funext fun _ ↦ rfl]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 p := by
    simpa using ((hasDerivAt_id p).const_mul (2 : ℝ)).fun_sub (hasDerivAt_const p (1 : ℝ))
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 / t) - 1) (-p⁻¹) p := by
    simpa using (hasDerivAt_log_one_div hp).fun_sub (hasDerivAt_const p (1 : ℝ))
  refine (h1.fun_sub (hlog.fun_pow 2)).congr_deriv ?_
  rw [log_one_div]; field_simp [hp.ne']; ring

private lemma kappaNumAux_neg {p : ℝ} (hp : p ∈ Ioo 0 1) : kappaNumAux p < 0 := by
  have hcont : ContinuousOn kappaNumAux (Ioc 0 1) := by
    refine ((continuous_const.fun_mul continuous_id).fun_sub
      continuous_const).continuousOn.fun_sub ?_
    refine (ContinuousOn.fun_sub ?_ continuousOn_const).fun_pow 2
    exact Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
      fun _ hq ↦ hq.1.ne') fun _ hq ↦ (one_div_pos.mpr hq.1).ne'
  have hmono : StrictMonoOn kappaNumAux (Ioc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) hcont fun q hq ↦ ?_
    rw [interior_Ioc] at hq; rw [(hasDerivAt_kappaNumAux hq.1).deriv]
    exact div_pos (by linarith [Real.log_lt_sub_one_of_pos hq.1 hq.2.ne]) hq.1
  have h1 : kappaNumAux 1 = 0 := by norm_num [kappaNumAux]
  rw [← h1]; exact hmono ⟨hp.1, hp.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hp.2

private lemma hasDerivAt_kappaFocal {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt kappaFocal (kappaNumAux p / (p * Real.log (1 / p)) ^ 2) p := by
  rw [show kappaFocal = fun t ↦ 1 / t - 2 * (1 - t) / (t * Real.log (1 / t)) from
    funext kappaFocal_def]
  have hp0 : p ≠ 0 := hp.1.ne'
  have hlog_pos : 0 < Real.log (1 / p) := logLoss_pos hp.1 hp.2
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / p ^ 2) p := by
    simpa [one_div, neg_div] using hasDerivAt_inv hp0
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) p := by
    simpa using (hasDerivAt_one_sub p).const_mul (2 : ℝ)
  have hden := (hasDerivAt_id p).fun_mul (hasDerivAt_log_one_div hp.1)
  refine (h1.fun_sub (hnum.fun_div hden (mul_ne_zero hp0 hlog_pos.ne'))).congr_deriv ?_
  simp only [id_eq]; rw [kappaNumAux]; field_simp [hp0, hlog_pos.ne']; ring

/-- Strict antitonicity of $p \mapsto \kappa(p)$ on $(0, 1)$. -/
theorem kappaFocal_strictAntiOn : StrictAntiOn kappaFocal (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun p hp ↦ (hasDerivAt_kappaFocal hp).continuousAt.continuousWithinAt) fun p hp ↦ ?_
  rw [interior_Ioo] at hp; rw [(hasDerivAt_kappaFocal hp).deriv]
  exact div_neg_of_neg_of_pos (kappaNumAux_neg hp)
    (sq_pos_of_pos (mul_pos hp.1 (logLoss_pos hp.1 hp.2)))

private lemma tendsto_kappaFocal_nhdsGT_zero : Tendsto kappaFocal (𝓝[>] 0) atTop := by
  have h1c : Continuous (fun p : ℝ ↦ (1 : ℝ) - p) :=
    (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).fun_sub continuous_id
  have hinv : Tendsto (fun p : ℝ ↦ 1 / p) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hnum : Tendsto (fun p : ℝ ↦ 2 * (1 - p)) (𝓝[>] 0) (𝓝 2) := by
    simpa using ((h1c.const_mul (2 : ℝ)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hfac : Tendsto (fun p : ℝ ↦ 1 - 2 * (1 - p) / Real.log (1 / p)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hnum.div_atTop (Real.tendsto_log_atTop.comp hinv))
  refine (hfac.pos_mul_atTop zero_lt_one hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [kappaFocal_def]; field_simp [(mem_Ioi.mp hp).ne']

private lemma log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -t - t ^ 2 ≤ Real.log (1 - t) ∧ Real.log (1 - t) ≤ -t - t ^ 2 / 2 := by
  have h1c : ContinuousOn (fun s : ℝ ↦ (1 : ℝ) - s) (Icc 0 (1 / 2)) :=
    ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).fun_sub continuous_id).continuousOn
  have hidc : ContinuousOn (fun s : ℝ ↦ s) (Icc 0 (1 / 2)) := continuousOn_id
  have hsqc : ContinuousOn (fun s : ℝ ↦ s ^ 2) (Icc 0 (1 / 2)) :=
    ((continuous_id : Continuous fun s : ℝ ↦ s).fun_pow 2).continuousOn
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.log (1 - s)) (Icc 0 (1 / 2)) :=
    Real.continuousOn_log.comp h1c fun _ hs ↦ mem_compl_singleton_iff.mpr (by linarith [hs.2])
  have hpow2 : (2 : ℕ) - 1 = 1 := rfl
  constructor
  · have hd : ∀ s ∈ interior (Icc (0 : ℝ) (1 / 2)),
        HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) + x + x ^ 2)
          ((-1) * (1 - s)⁻¹ + 1 + 2 * s ^ (2 - 1) * 1) s := fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (((hasDerivAt_one_sub s).log (by linarith [hs.2])).fun_add (hasDerivAt_id s)).fun_add
        ((hasDerivAt_id s).fun_pow 2)
    have hu₂_mono : MonotoneOn (fun s : ℝ ↦ Real.log (1 - s) + s + s ^ 2) (Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        ((hcont.fun_add hidc).fun_add hsqc)
        (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [(hd s hs).deriv, hpow2, pow_one]; rw [interior_Icc] at hs
      have hs_sub : 0 < 1 - s := by linarith [hs.2]
      rw [show (-1 : ℝ) * (1 - s)⁻¹ + 1 + 2 * s * 1 = s * (1 - 2 * s) / (1 - s) by
        field_simp [hs_sub.ne']; ring]
      exact div_nonneg (mul_nonneg hs.1.le (by linarith [hs.2])) hs_sub.le
    have h0 := hu₂_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    simp only [sub_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at h0; linarith
  · have hd : ∀ s ∈ interior (Icc (0 : ℝ) (1 / 2)),
        HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) + x + x ^ 2 / 2)
          ((-1) * (1 - s)⁻¹ + 1 + (2 * s ^ (2 - 1) * 1) / 2) s := fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (((hasDerivAt_one_sub s).log (by linarith [hs.2])).fun_add (hasDerivAt_id s)).fun_add
        (((hasDerivAt_id s).fun_pow 2).div_const 2)
    have hu₁_anti : AntitoneOn (fun s : ℝ ↦ Real.log (1 - s) + s + s ^ 2 / 2)
        (Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        ((hcont.fun_add hidc).fun_add (hsqc.div_const 2))
        (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [(hd s hs).deriv, hpow2, pow_one]; rw [interior_Icc] at hs
      have hs_sub : 0 < 1 - s := by linarith [hs.2]
      rw [show (-1 : ℝ) * (1 - s)⁻¹ + 1 + 2 * s * 1 / 2 = -(s ^ 2 / (1 - s)) by
        field_simp [hs_sub.ne']; ring]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg s) hs_sub.le)
    have h0 := hu₁_anti ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    simp only [sub_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero] at h0; linarith

private lemma kappaFocal_bounds_near_one {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    -(1 + p) / (2 * p) ≤ kappaFocal p ∧ kappaFocal p ≤ -(1 / (2 - p)) := by
  set t : ℝ := 1 - p
  have ht0 : 0 < t := sub_pos.mpr hp2
  have hp0 : 0 < p := by linarith
  obtain ⟨hlog_lb, hlog_ub⟩ := log_one_sub_bounds ht0.le (by linarith)
  have hlog_eq : Real.log (1 / p) = -Real.log (1 - t) := by
    have : 1 - t = p := by simp [t]
    rw [this, log_one_div]
  have hlog_pos : 0 < Real.log (1 / p) := logLoss_pos hp0 hp2
  have hkappa : kappaFocal p = -((2 * t - Real.log (1 / p)) / (p * Real.log (1 / p))) := by
    rw [kappaFocal_def]; dsimp only [t]; field_simp [hp0.ne', hlog_pos.ne']; ring
  constructor
  · have hdiv : (2 * t - Real.log (1 / p)) / (p * Real.log (1 / p)) ≤
        (t * (1 - t / 2)) / (p * t) :=
      div_le_div₀ (by nlinarith) (by rw [hlog_eq]; linarith) (mul_pos hp0 ht0)
        (by rw [hlog_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hp0.le)
    have hsimp : (t * (1 - t / 2)) / (p * t) = (1 + p) / (2 * p) := by
      dsimp only [t]; field_simp [hp0.ne', ht0.ne']; ring
    linarith [show -(1 + p) / (2 * p) = -((1 + p) / (2 * p)) by ring]
  · have hdiv : (t * (1 - t)) / (p * t * (1 + t)) ≤
        (2 * t - Real.log (1 / p)) / (p * Real.log (1 / p)) :=
      div_le_div₀ (by nlinarith) (by rw [hlog_eq]; linarith) (mul_pos hp0 hlog_pos)
        (by rw [hlog_eq]; nlinarith)
    have hsimp : (t * (1 - t)) / (p * t * (1 + t)) = 1 / (2 - p) := by
      rw [show 1 - t = p by simp [t], show 1 + t = 2 - p by simp [t]; ring]
      field_simp [hp0.ne', ht0.ne', show (2 : ℝ) - p ≠ 0 by linarith]
    linarith

/-- Left-hand limit of $\kappa(p)$ as $p \to 1^-$: $\lim_{p \to 1^-} \kappa(p) = -1$. -/
theorem tendsto_kappaFocal_nhdsLT_one : Tendsto kappaFocal (𝓝[<] 1) (𝓝 (-1)) := by
  have hlow : Tendsto (fun p : ℝ ↦ -(1 + p) / (2 * p)) (𝓝[<] 1) (𝓝 (-1)) := by
    have hc : ContinuousAt (fun p : ℝ ↦ -(1 + p) / (2 * p)) 1 :=
      ((continuous_const.fun_add continuous_id).fun_neg.continuousAt).div
        (continuous_const.fun_mul continuous_id).continuousAt (by norm_num)
    simpa [show (-(1 + (1 : ℝ)) / (2 * 1) : ℝ) = -1 by norm_num] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hhigh : Tendsto (fun p : ℝ ↦ -(1 / (2 - p))) (𝓝[<] 1) (𝓝 (-1)) := by
    have hc : ContinuousAt (fun p : ℝ ↦ -(1 / (2 - p))) 1 :=
      (continuousAt_const.div
        ((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).fun_sub continuous_id).continuousAt
        (by norm_num)).fun_neg
    simpa [show -((2 - (1 : ℝ))⁻¹) = -1 by norm_num] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with p hp
    exact (kappaFocal_bounds_near_one hp.1 hp.2).1
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with p hp
    exact (kappaFocal_bounds_near_one hp.1 hp.2).2

/-- Surjectivity of $\kappa$ from $(0, 1)$ onto $(-1, \infty)$. -/
theorem surjOn_kappaFocal : SurjOn kappaFocal (Ioo 0 1) (Ioi (-1)) := by
  intro γ hγ; rw [mem_Ioi] at hγ
  obtain ⟨a, ha_gt, ha_mem⟩ := ((tendsto_kappaFocal_nhdsGT_zero.eventually
    (eventually_gt_atTop γ)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨b, hb_lt, hb_mem⟩ := ((tendsto_kappaFocal_nhdsLT_one.eventually
    (Iio_mem_nhds hγ)).and (Ioo_mem_nhdsLT ha_mem.2)).exists
  have hcont : ContinuousOn kappaFocal (Icc a b) := fun p hp ↦
    (hasDerivAt_kappaFocal ⟨ha_mem.1.trans_le hp.1, hp.2.trans_lt hb_mem.2⟩).continuousAt
      |>.continuousWithinAt
  obtain ⟨p, hp_cc, hp_eq⟩ := intermediate_value_Icc' hb_mem.1.le hcont ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨p, ⟨ha_mem.1.trans_le hp_cc.1, hp_cc.2.trans_lt hb_mem.2⟩, hp_eq⟩

private lemma neg_two_mul_exp_neg_two_ge : -Real.exp (-1) ≤ -2 * Real.exp (-2) := by
  have hmul : 2 * Real.exp (-2) < Real.exp 1 * Real.exp (-2) :=
    mul_lt_mul_of_pos_right Real.exp_one_gt_two (Real.exp_pos (-2))
  rw [← Real.exp_add] at hmul; norm_num at hmul; linarith

/-- Enclosure of the Lambert-$W$ constant $\mathrm{w} \in (1/5, 1/4)$. -/
theorem wConst_mem_Ioo_fifth_fourth : wConst ∈ Ioo (1 / 5) (1 / 4) := by
  set z : ℝ := -2 * Real.exp (-2)
  have hz_ge : -Real.exp (-1) ≤ z := neg_two_mul_exp_neg_two_ge
  have hpos2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
  constructor
  · have hlt : Real.lambertW z < -2 / 5 := by
      by_contra hge; push Not at hge
      have hmul := (Real.le_lambertW_iff hz_ge (by norm_num : (-1 : ℝ) ≤ -2 / 5)).mp hge
      have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he8 : Real.exp 8 < 3125 := by
        rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 := by gcongr
          _ < 3125 := by norm_num
      have hexp85 : Real.exp (8 / 5) < 5 := by
        by_contra h5; push Not at h5
        have hpow : (5 : ℝ) ^ 5 ≤ (Real.exp (8 / 5)) ^ 5 := by gcongr
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
      have hexp_mul : Real.exp (8 / 5) * Real.exp (-2) = Real.exp (-2 / 5) := by
        rw [← Real.exp_add]; norm_num
      have hcmp : (-2 / 5 : ℝ) * Real.exp (-2 / 5) > z := by
        calc (-2 / 5 : ℝ) * Real.exp (-2 / 5)
            = (-2 / 5 : ℝ) * (Real.exp (8 / 5) * Real.exp (-2)) := by rw [hexp_mul]
          _ > (-2 / 5 : ℝ) * (5 * Real.exp (-2)) := by nlinarith
          _ = z := by simp [z]; ring
      linarith
    rw [wConst_def]; linarith
  · have hgt : -1 / 2 < Real.lambertW z := by
      by_contra hle; push Not at hle
      have hmul := (Real.lambertW_le_iff hz_ge (by norm_num : (-1 : ℝ) ≤ -1 / 2)).mp hle
      have he_gt : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he3 : 16 < Real.exp 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        calc (16 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := by gcongr
      have hexp32 : 4 < Real.exp (3 / 2) := by
        by_contra h4; push Not at h4
        have hpow : (Real.exp (3 / 2)) ^ 2 ≤ (4 : ℝ) ^ 2 := by gcongr
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
      have hexp_mul : Real.exp (3 / 2) * Real.exp (-2) = Real.exp (-1 / 2) := by
        rw [← Real.exp_add]; norm_num
      have hcmp : z > (-1 / 2 : ℝ) * Real.exp (-1 / 2) := by
        calc (-1 / 2 : ℝ) * Real.exp (-1 / 2)
            = (-1 / 2 : ℝ) * (Real.exp (3 / 2) * Real.exp (-2)) := by rw [hexp_mul]
          _ < (-1 / 2 : ℝ) * (4 * Real.exp (-2)) := by nlinarith
          _ = z := by simp [z]; ring
      linarith
    rw [wConst_def]; linarith

/-- Membership of the Lambert-$W$ constant $\mathrm{w} \in (0, 1/2)$. -/
theorem wConst_mem_Ioo : wConst ∈ Ioo 0 (1 / 2) :=
  ⟨(by norm_num : (0 : ℝ) < 1 / 5).trans wConst_mem_Ioo_fifth_fourth.1,
   wConst_mem_Ioo_fifth_fourth.2.trans (by norm_num)⟩

/-- Root characterization of $\mathrm{w}$: $\kappa(\mathrm{w}) = 0$. -/
theorem kappaFocal_wConst : kappaFocal wConst = 0 := by
  have hw_pos : 0 < wConst := wConst_mem_Ioo.1
  have hw_lt : wConst < 1 := wConst_mem_Ioo.2.trans (by norm_num)
  have hW_eq : Real.lambertW (-2 * Real.exp (-2)) = -2 * wConst := by rw [wConst_def]; ring
  have hmul_exp := Real.lambertW_mul_exp neg_two_mul_exp_neg_two_ge
  rw [hW_eq] at hmul_exp
  have hexp_eq : Real.exp (2 * (1 - wConst)) = 1 / wConst := by
    rw [show 2 * (1 - wConst) = 2 + (-2 * wConst) by ring, Real.exp_add]
    have h2 := congrArg (· * (-Real.exp 2 / 2)) hmul_exp
    have hcancel : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    have hsimp1 : (-2 * wConst) * Real.exp (-2 * wConst) * (-Real.exp 2 / 2) =
        wConst * (Real.exp 2 * Real.exp (-2 * wConst)) := by ring
    have hsimp2 : (-2 * Real.exp (-2)) * (-Real.exp 2 / 2) = 1 := by
      calc (-2 * Real.exp (-2)) * (-Real.exp 2 / 2) = Real.exp (-2) * Real.exp 2 := by ring
        _ = 1 := hcancel
    rw [hsimp1, hsimp2] at h2; field_simp [hw_pos.ne']; rw [← neg_mul]; linear_combination h2
  rw [kappaFocal_def, show Real.log (1 / wConst) = 2 * (1 - wConst) by rw [← hexp_eq, Real.log_exp]]
  field_simp [hw_pos.ne', (sub_pos.mpr hw_lt).ne']; ring

/-- Nonpositivity of $\kappa(p)$ on $[\mathrm{w}, 1)$: $\kappa(p) \le 0$. -/
theorem kappaFocal_nonpos_of_ge_wConst {p : ℝ} (hp1 : wConst ≤ p) (hp2 : p < 1) :
    kappaFocal p ≤ 0 := by
  rw [← kappaFocal_wConst]
  exact kappaFocal_strictAntiOn.antitoneOn
    ⟨wConst_mem_Ioo.1, wConst_mem_Ioo.2.trans (by norm_num)⟩
    ⟨wConst_mem_Ioo.1.trans_le hp1, hp2⟩ hp1

/-- Strict positivity of $\kappa(p)$ on $(0, \mathrm{w})$: $0 < \kappa(p)$. -/
theorem kappaFocal_pos_of_lt_wConst {p : ℝ} (hp0 : 0 < p) (hp1 : p < wConst) :
    0 < kappaFocal p := by
  rw [← kappaFocal_wConst]
  exact kappaFocal_strictAntiOn ⟨hp0, hp1.trans (wConst_mem_Ioo.2.trans (by norm_num))⟩
    ⟨wConst_mem_Ioo.1, wConst_mem_Ioo.2.trans (by norm_num)⟩ hp1

/-- Derivative of $\phi_\gamma(p)$ on $(0, 1)$:
$\phi_\gamma'(p) = \gamma (1 - p)^{\gamma - 2} p \log(1 / p)(\kappa(p) - \gamma)$. -/
theorem hasDerivAt_phiFocal (γ : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (phiFocal γ)
      (γ * (1 - p) ^ (γ - 2) * p * Real.log (1 / p) * (kappaFocal p - γ)) p := by
  rw [show phiFocal γ = fun t ↦ (-t) * focalLossDeriv γ t from funext (phiFocal_def γ)]
  refine ((hasDerivAt_id p).fun_neg.fun_mul (hasDerivAt_focalLossDeriv γ hp)).congr_deriv ?_
  simp only [id_eq]
  have hrpow : (1 - p) ^ (γ - 1) = (1 - p) ^ (γ - 2) * (1 - p) := by
    rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add (sub_pos.mpr hp.2), Real.rpow_one]
  have hlog0 : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
  rw [focalLossDeriv_def, focalLossSecondDeriv_def, kappaFocal_def, hrpow, log_one_div]
  field_simp [hp.1.ne', hlog0]; ring

/-- The unique maximizer $p_\gamma^+ \in (0, 1)$ of $\phi_\gamma$ ($\gamma > 0$), defined
as $\kappa^{-1}(\gamma)$. -/
def phiFocalPeak (γ : ℝ) : ℝ := Function.invFunOn kappaFocal (Ioo 0 1) γ

/-- Definitional unfolding of `phiFocalPeak`. -/
theorem phiFocalPeak_def (γ : ℝ) :
    phiFocalPeak γ = Function.invFunOn kappaFocal (Ioo 0 1) γ := rfl

/-- For $\gamma > 0$, $p_\gamma^+ \in (0, 1)$. -/
theorem phiFocalPeak_mem_Ioo {γ : ℝ} (hγ : 0 < γ) : phiFocalPeak γ ∈ Ioo 0 1 :=
  Function.invFunOn_mem (surjOn_kappaFocal (by linarith : (-1 : ℝ) < γ))

/-- Critical-point equation for $p_\gamma^+$ ($\gamma > 0$): $\kappa(p_\gamma^+) = \gamma$. -/
theorem kappaFocal_phiFocalPeak {γ : ℝ} (hγ : 0 < γ) :
    kappaFocal (phiFocalPeak γ) = γ :=
  Function.invFunOn_eq (surjOn_kappaFocal (by linarith : (-1 : ℝ) < γ))

/-- Strict monotonicity of `phiFocalExt γ` on $[0, p_\gamma^+]$ for $\gamma > 0$. -/
theorem phiFocalExt_strictMonoOn_Icc {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (phiFocalExt γ) (Icc 0 (phiFocalPeak γ)) := by
  have hp_mem : phiFocalPeak γ ∈ Ioo 0 1 := phiFocalPeak_mem_Ioo hγ
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (phiFocalPeak γ))
    ((continuousOn_phiFocalExt hγ.le).mono (Icc_subset_Icc_right hp_mem.2.le)) fun p hp ↦ ?_
  rw [interior_Icc] at hp
  have hp_oo : p ∈ Ioo 0 1 := ⟨hp.1, hp.2.trans hp_mem.2⟩
  have heq : phiFocalExt γ =ᶠ[𝓝 p] phiFocal γ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hp_oo.1 hp_oo.2) fun _ hq ↦ phiFocalExt_of_mem_Ioo hq
  rw [heq.deriv_eq, (hasDerivAt_phiFocal γ hp_oo).deriv]
  have hκ : γ < kappaFocal p := by
    rw [← kappaFocal_phiFocalPeak hγ]; exact kappaFocal_strictAntiOn hp_oo hp_mem hp.2
  exact mul_pos (mul_pos (mul_pos (mul_pos hγ (Real.rpow_pos_of_pos (sub_pos.mpr hp_oo.2) (γ - 2)))
    hp_oo.1) (logLoss_pos hp_oo.1 hp_oo.2)) (sub_pos.mpr hκ)

/-- Strict monotonicity of $\phi_\gamma$ on $(0, p_\gamma^+]$ for $\gamma > 0$. -/
theorem phiFocal_strictMonoOn_Ioc {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (phiFocal γ) (Ioc 0 (phiFocalPeak γ)) :=
  ((phiFocalExt_strictMonoOn_Icc hγ).mono Ioc_subset_Icc_self).congr
    fun _ hp ↦ phiFocalExt_of_mem_Ioo ⟨hp.1, hp.2.trans_lt (phiFocalPeak_mem_Ioo hγ).2⟩

/-- Strict antitonicity of `phiFocalExt γ` on $[p_\gamma^+, 1]$ for $\gamma > 0$. -/
theorem phiFocalExt_strictAntiOn_Icc {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (phiFocalExt γ) (Icc (phiFocalPeak γ) 1) := by
  have hp_mem : phiFocalPeak γ ∈ Ioo 0 1 := phiFocalPeak_mem_Ioo hγ
  refine strictAntiOn_of_deriv_neg (convex_Icc (phiFocalPeak γ) 1)
    ((continuousOn_phiFocalExt hγ.le).mono (Icc_subset_Icc_left hp_mem.1.le)) fun p hp ↦ ?_
  rw [interior_Icc] at hp
  have hp_oo : p ∈ Ioo 0 1 := ⟨hp_mem.1.trans hp.1, hp.2⟩
  have heq : phiFocalExt γ =ᶠ[𝓝 p] phiFocal γ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hp_oo.1 hp_oo.2) fun _ hq ↦ phiFocalExt_of_mem_Ioo hq
  rw [heq.deriv_eq, (hasDerivAt_phiFocal γ hp_oo).deriv]
  have hκ : kappaFocal p < γ := by
    rw [← kappaFocal_phiFocalPeak hγ]; exact kappaFocal_strictAntiOn hp_mem hp_oo hp.1
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos hγ
    (Real.rpow_pos_of_pos (sub_pos.mpr hp_oo.2) (γ - 2))) hp_oo.1)
    (logLoss_pos hp_oo.1 hp_oo.2)) (sub_neg.mpr hκ)

/-- Strict antitonicity of $\phi_\gamma$ on $[p_\gamma^+, 1)$ for $\gamma > 0$. -/
theorem phiFocal_strictAntiOn_Ico {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (phiFocal γ) (Ico (phiFocalPeak γ) 1) :=
  ((phiFocalExt_strictAntiOn_Icc hγ).mono Ico_subset_Icc_self).congr
    fun _ hp ↦ phiFocalExt_of_mem_Ioo ⟨(phiFocalPeak_mem_Ioo hγ).1.trans_le hp.1, hp.2⟩

/-- For $\gamma > 0$, $\phi_\gamma$ is strictly increasing on
$\{p \in (0, 1) \mid \gamma < \kappa(p)\}$. -/
theorem phiFocal_strictMono_of_lt_kappa {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (phiFocal γ) {p ∈ Ioo 0 1 | γ < kappaFocal p} := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  have hp₂_lt : p₂ < phiFocalPeak γ := by
    by_contra hge; push Not at hge
    have hanti := kappaFocal_strictAntiOn.antitoneOn (phiFocalPeak_mem_Ioo hγ) hp₂.1 hge
    rw [kappaFocal_phiFocalPeak hγ] at hanti; linarith [hp₂.2]
  exact phiFocal_strictMonoOn_Ioc hγ ⟨hp₁.1.1, (hp₁₂.trans hp₂_lt).le⟩ ⟨hp₂.1.1, hp₂_lt.le⟩ hp₁₂

/-- For $\gamma > 0$, $\phi_\gamma$ is strictly decreasing on
$\{p \in (0, 1) \mid \kappa(p) < \gamma\}$. -/
theorem phiFocal_strictAnti_of_gt_kappa {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (phiFocal γ) {p ∈ Ioo 0 1 | kappaFocal p < γ} := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  have hp₁_gt : phiFocalPeak γ < p₁ := by
    by_contra hle; push Not at hle
    have hanti := kappaFocal_strictAntiOn.antitoneOn hp₁.1 (phiFocalPeak_mem_Ioo hγ) hle
    rw [kappaFocal_phiFocalPeak hγ] at hanti; linarith [hp₁.2]
  exact phiFocal_strictAntiOn_Ico hγ ⟨hp₁_gt.le, hp₁.1.2⟩ ⟨(hp₁_gt.trans hp₁₂).le, hp₂.1.2⟩ hp₁₂

/-- Strict uniqueness of the global maximizer $p_\gamma^+$ on $(0, 1)$ for $\gamma > 0$:
for all $p \in (0, 1)$ with $p \ne p_\gamma^+$, $\phi_\gamma(p) < \phi_\gamma(p_\gamma^+)$. -/
theorem phiFocal_lt_phiFocalPeak_of_ne {γ p : ℝ} (hγ : 0 < γ) (hp : p ∈ Ioo 0 1)
    (hne : p ≠ phiFocalPeak γ) : phiFocal γ p < phiFocal γ (phiFocalPeak γ) := by
  have hp_mem : phiFocalPeak γ ∈ Ioo 0 1 := phiFocalPeak_mem_Ioo hγ
  rcases lt_trichotomy p (phiFocalPeak γ) with hlt | rfl | hgt
  · exact phiFocal_strictMonoOn_Ioc hγ ⟨hp.1, hlt.le⟩ ⟨hp_mem.1, le_rfl⟩ hlt
  · exact absurd rfl hne
  · exact phiFocal_strictAntiOn_Ico hγ ⟨le_rfl, hp_mem.2⟩ ⟨hgt.le, hp.2⟩ hgt

/-- Global maximality of $p_\gamma^+$ on $(0, 1)$ for $\gamma > 0$:
`IsMaxOn (phiFocal γ) (Ioo 0 1) (phiFocalPeak γ)`. -/
theorem isMaxOn_phiFocal_phiFocalPeak {γ : ℝ} (hγ : 0 < γ) :
    IsMaxOn (phiFocal γ) (Ioo 0 1) (phiFocalPeak γ) := fun p hp ↦ by
  rcases eq_or_ne p (phiFocalPeak γ) with rfl | hne
  · exact le_rfl
  · exact (phiFocal_lt_phiFocalPeak_of_ne hγ hp hne).le

/-- Strict lower bound on the peak value for $\gamma > 0$: $1 < \phi_\gamma(p_\gamma^+)$. -/
theorem one_lt_phiFocal_phiFocalPeak {γ : ℝ} (hγ : 0 < γ) :
    1 < phiFocal γ (phiFocalPeak γ) := by
  have hp_mem : phiFocalPeak γ ∈ Ioo 0 1 := phiFocalPeak_mem_Ioo hγ
  have hlt := phiFocalExt_strictMonoOn_Icc hγ ⟨le_rfl, hp_mem.1.le⟩ ⟨hp_mem.1.le, le_rfl⟩ hp_mem.1
  rwa [phiFocalExt_zero, phiFocalExt_of_mem_Ioo hp_mem] at hlt

/-- Strict comparison between $p_\gamma^+$ and $\mathrm{w}$ for $\gamma > 0$:
$p_\gamma^+ < \mathrm{w}$. -/
theorem phiFocalPeak_lt_wConst {γ : ℝ} (hγ : 0 < γ) : phiFocalPeak γ < wConst := by
  have hw_oo : wConst ∈ Ioo 0 1 := ⟨wConst_mem_Ioo.1, wConst_mem_Ioo.2.trans (by norm_num)⟩
  by_contra hle; push Not at hle
  have hanti := kappaFocal_strictAntiOn.antitoneOn hw_oo (phiFocalPeak_mem_Ioo hγ) hle
  rw [kappaFocal_wConst, kappaFocal_phiFocalPeak hγ] at hanti; linarith

/-- Upper bound $p_\gamma^+ \le \mathrm{w}$ for $\gamma > 0$. -/
theorem phiFocalPeak_le_wConst {γ : ℝ} (hγ : 0 < γ) : phiFocalPeak γ ≤ wConst :=
  (phiFocalPeak_lt_wConst hγ).le

private lemma id_mul_exp_half_le_exp_sub_one {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (x / 2) ≤ Real.exp x - 1 := by
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp u - Real.exp (-u) - 2 * u) (Ici 0) :=
    ((Real.continuous_exp.fun_sub (Real.continuous_exp.comp continuous_neg)).fun_sub
      (continuous_const.fun_mul continuous_id)).continuousOn
  have hd : ∀ u ∈ interior (Ici (0 : ℝ)),
      HasDerivAt (fun t : ℝ ↦ Real.exp t - Real.exp (-t) - 2 * t)
        (Real.exp u + Real.exp (-u) - 2) u := fun u _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      convert (hasDerivAt_neg u).exp using 1; ring
    refine (((Real.hasDerivAt_exp u).fun_sub h2).fun_sub
      (by simpa using (hasDerivAt_id u).const_mul (2 : ℝ))).congr_deriv ?_; ring
  have hmono : MonotoneOn (fun u : ℝ ↦ Real.exp u - Real.exp (-u) - 2 * u) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hd u hu).deriv]
    have he1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← Real.exp_add]; ring_nf
    have he2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
      rw [← Real.exp_add]; ring_nf
    have he3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
    have hsq : Real.exp u + Real.exp (-u) - 2 = (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := by
      rw [← he1, ← he2]; linear_combination 2 * he3
    rw [hsq]; exact sq_nonneg _
  have hx2 : 0 ≤ x / 2 := div_nonneg hx (by norm_num)
  have h0' := hmono self_mem_Ici hx2 hx2
  simp only [neg_zero, sub_self, mul_zero] at h0'
  have hle : x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by linarith
  have he1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by rw [← Real.exp_add]; simp
  calc x * Real.exp (x / 2)
      ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) * Real.exp (x / 2) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos (x / 2)).le
    _ = Real.exp x - 1 := by rw [sub_mul, he1, he2]

/-- Closed-form upper bound on the peak location for $\gamma > 0$:
$p_\gamma^+ \le \frac{1}{(1 + \sqrt{1 + \gamma})^2}$. -/
theorem phiFocalPeak_le_inv_sq {γ : ℝ} (hγ : 0 < γ) :
    phiFocalPeak γ ≤ 1 / (1 + Real.sqrt (1 + γ)) ^ 2 := by
  set p : ℝ := phiFocalPeak γ
  have hp_mem : p ∈ Ioo 0 1 := phiFocalPeak_mem_Ioo hγ
  set x : ℝ := Real.log (1 / p)
  have hx_pos : 0 < x := logLoss_pos hp_mem.1 hp_mem.2
  have hexp_x : Real.exp x = 1 / p := Real.exp_log (one_div_pos.mpr hp_mem.1)
  have hγ_eq : γ = Real.exp x - 2 * (Real.exp x - 1) / x := by
    rw [← kappaFocal_phiFocalPeak hγ]
    change 1 / p - 2 * (1 - p) / (p * x) = Real.exp x - 2 * (Real.exp x - 1) / x
    rw [hexp_x]; field_simp [hp_mem.1.ne', hx_pos.ne']
  have hexp_bound : 2 * Real.exp (x / 2) ≤ 2 * (Real.exp x - 1) / x := by
    rw [le_div_iff₀ hx_pos]; linarith [id_mul_exp_half_le_exp_sub_one hx_pos.le]
  set y : ℝ := Real.exp (x / 2)
  have hy_gt_one : 1 < y := Real.one_lt_exp_iff.mpr (half_pos hx_pos)
  have hy_sq : y ^ 2 = Real.exp x := by dsimp only [y]; rw [sq, ← Real.exp_add]; ring_nf
  have hsqrt : Real.sqrt (1 + γ) ≤ y - 1 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ y - 1)]
    exact Real.sqrt_le_sqrt (by linarith [show (y - 1) ^ 2 = y ^ 2 - 2 * y + 1 by ring])
  have hsq_lb : (1 + Real.sqrt (1 + γ)) ^ 2 ≤ Real.exp x := by rw [← hy_sq]; gcongr; linarith
  rw [hexp_x, le_div_iff₀ hp_mem.1] at hsq_lb
  rw [le_div_iff₀ (by positivity : 0 < (1 + Real.sqrt (1 + γ)) ^ 2)]; linarith

/-- Exponential-envelope upper bound on $\phi_\gamma(p)$ on $(0, 1)$ for $\gamma \ge 0$:
$\phi_\gamma(p) \le (1 - p)^\gamma (1 + \gamma)$. -/
theorem phiFocal_le_rpow_mul_one_add {γ p : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1) :
    phiFocal γ p ≤ (1 - p) ^ γ * (1 + γ) := by
  have hsub : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog : Real.log (1 / p) ≤ (1 - p) / p := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp.1)
    have hid : 1 / p - 1 = (1 - p) / p := by field_simp [hp.1.ne']
    linarith
  rw [phiFocal_eq hp.1.ne']
  have hinner : γ * p * Real.log (1 / p) + (1 - p) ≤ (1 - p) * (1 + γ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hγ hp.1.le)
    have hid : γ * p * ((1 - p) / p) + (1 - p) = (1 - p) * (1 + γ) := by
      field_simp [hp.1.ne']; ring
    linarith
  calc (1 - p) ^ (γ - 1) * (γ * p * Real.log (1 / p) + (1 - p))
      ≤ (1 - p) ^ (γ - 1) * ((1 - p) * (1 + γ)) :=
        mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hsub.le _)
    _ = (1 - p) ^ γ * (1 + γ) := by rw [← mul_assoc, rpow_sub_one_mul_self hsub]

/-- Uniform upper bound $\phi_\gamma(p) \le 1 + \gamma$ on $(0, 1)$ for all $\gamma \ge 0$. -/
theorem phiFocal_le_one_add {γ p : ℝ} (hγ : 0 ≤ γ) (hp : p ∈ Ioo 0 1) :
    phiFocal γ p ≤ 1 + γ := by
  have hrpow : (1 - p) ^ γ ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr hp.2.le) (by linarith [hp.1]) hγ
  calc phiFocal γ p ≤ (1 - p) ^ γ * (1 + γ) := phiFocal_le_rpow_mul_one_add hγ hp
    _ ≤ 1 * (1 + γ) := mul_le_mul_of_nonneg_right hrpow (by linarith)
    _ = 1 + γ := one_mul _

/-- Strict upper bound $\phi_\gamma(1 / 2) < 1$ for all $\gamma > 0$. -/
theorem phiFocal_half_lt_one {γ : ℝ} (hγ : 0 < γ) : phiFocal γ (1 / 2) < 1 := by
  rw [phiFocal_eq (by norm_num)]
  have hexp_gt : 1 + γ * Real.log 2 < Real.exp (γ * Real.log 2) := by
    linarith [Real.add_one_lt_exp (mul_ne_zero hγ.ne' (Real.log_pos one_lt_two).ne')]
  have hrpow_eq : (1 - (1 / 2 : ℝ)) ^ (γ - 1) = 2 / Real.exp (γ * Real.log 2) := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.inv_rpow two_pos.le,
      Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos,
      show Real.log 2 * γ = γ * Real.log 2 from mul_comm _ _]
    field_simp [(Real.exp_pos _).ne']
  rw [hrpow_eq, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
    show 2 / Real.exp (γ * Real.log 2) * (γ * (1 / 2) * Real.log 2 + (1 - 1 / 2)) =
      (1 + γ * Real.log 2) / Real.exp (γ * Real.log 2) by
      field_simp [(Real.exp_pos _).ne']; ring, div_lt_one (Real.exp_pos _)]
  exact hexp_gt

private def gAux (u : ℝ) : ℝ :=
  2 * u * (1 - u) * Real.log 2 - (1 - u ^ 2) * Real.log (1 + u) +
    2 * (1 - u) * Real.log (1 - u) - (1 + u) * (u * Real.log u)

private def gDerivAux (u : ℝ) : ℝ :=
  (2 - 4 * u) * Real.log 2 + 2 * u * Real.log (1 + u) -
    2 * Real.log (1 - u) - (1 + 2 * u) * Real.log u - 4

private def gSecondDerivAux (u : ℝ) : ℝ :=
  (1 - 5 * u ^ 2 - 2 * u * (1 - u ^ 2) * Real.log ((1 + u) / (4 * u))) / (u * (u ^ 2 - 1))

private lemma hasDerivAt_gAux {u : ℝ} (hu : u ∈ Ioo 0 (1 / 3)) :
    HasDerivAt gAux (gDerivAux u) u := by
  rw [show gAux = fun t ↦ 2 * t * (1 - t) * Real.log 2 - (1 - t ^ 2) * Real.log (1 + t) +
    2 * (1 - t) * Real.log (1 - t) - (1 + t) * (t * Real.log t) from funext fun _ ↦ rfl]
  have hu0 : u ≠ 0 := hu.1.ne'; have hu1p : 1 + u ≠ 0 := by linarith [hu.1]
  have hu1m : 1 - u ≠ 0 := by linarith [hu.2]
  have hd1 := (((hasDerivAt_id u).const_mul (2 : ℝ)).fun_mul (hasDerivAt_one_sub u)).mul_const
    (Real.log 2)
  have hd2 := ((hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).fun_pow 2)).fun_mul
    (((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)).log hu1p)
  have hd3 := ((hasDerivAt_one_sub u).const_mul (2 : ℝ)).fun_mul ((hasDerivAt_one_sub u).log hu1m)
  have hd4a : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
  have hd4 := hd4a.fun_mul ((hasDerivAt_id u).fun_mul (Real.hasDerivAt_log hu0))
  refine (((hd1.fun_sub hd2).fun_add hd3).fun_sub hd4).congr_deriv ?_
  simp only [id_eq]; rw [gDerivAux, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp [hu0, hu1p, hu1m]; ring

private lemma hasDerivAt_gDerivAux {u : ℝ} (hu : u ∈ Ioo 0 (1 / 3)) :
    HasDerivAt gDerivAux (gSecondDerivAux u) u := by
  rw [show gDerivAux = fun t ↦ (2 - 4 * t) * Real.log 2 + 2 * t * Real.log (1 + t) -
    2 * Real.log (1 - t) - (1 + 2 * t) * Real.log t - 4 from funext fun _ ↦ rfl]
  have hu0 : u ≠ 0 := hu.1.ne'; have hu1p : 0 < 1 + u := by linarith [hu.1]
  have hu1m : 0 < 1 - u := by linarith [hu.2]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (2 - 4 * t) * Real.log 2) ((-4) * Real.log 2) u := by
    simpa using ((hasDerivAt_const u (2 : ℝ)).fun_sub
      ((hasDerivAt_id u).const_mul 4)).mul_const (Real.log 2)
  have hd2a : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hd2 := hd2a.fun_mul
    (((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)).log hu1p.ne')
  have hd3 := ((hasDerivAt_one_sub u).log hu1m.ne').const_mul (2 : ℝ)
  have hd4a : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).const_mul 2)
  have hd4 := hd4a.fun_mul (Real.hasDerivAt_log hu0)
  refine ((((hd1.fun_add hd2).fun_sub hd3).fun_sub hd4).fun_sub
    (hasDerivAt_const u (4 : ℝ))).congr_deriv ?_
  simp only [id_eq]
  rw [gSecondDerivAux, Real.log_div hu1p.ne' (by positivity), Real.log_mul (by norm_num) hu0,
    show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num,
    show u * (u ^ 2 - 1) = -u * (1 - u) * (1 + u) by ring]
  field_simp [hu0, hu1p.ne', hu1m.ne']; ring

private lemma gSecondDerivAux_neg {u : ℝ} (hu : u ∈ Ioo 0 (1 / 3)) :
    gSecondDerivAux u < 0 := by
  rw [gSecondDerivAux]
  refine div_neg_of_pos_of_neg ?_ (mul_neg_of_pos_of_neg hu.1 (by nlinarith [hu.1, hu.2]))
  have hlog : Real.log ((1 + u) / (4 * u)) ≤ (1 + u) / (4 * u) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith [hu.1]) (by linarith [hu.1]))
  have hfac_pos : 0 < 2 * u * (1 - u ^ 2) :=
    mul_pos (by linarith [hu.1]) (by nlinarith [hu.1, hu.2])
  have hbound : 2 * u * (1 - u ^ 2) * Real.log ((1 + u) / (4 * u)) ≤
      (1 - 3 * u - u ^ 2 + 3 * u ^ 3) / 2 := by
    calc 2 * u * (1 - u ^ 2) * Real.log ((1 + u) / (4 * u))
        ≤ 2 * u * (1 - u ^ 2) * ((1 + u) / (4 * u) - 1) :=
          mul_le_mul_of_nonneg_left hlog hfac_pos.le
      _ = (1 - 3 * u - u ^ 2 + 3 * u ^ 3) / 2 := by field_simp [hu.1.ne']; ring
  have hpos_poly : 0 < (1 - 9 * u ^ 2) + 3 * u * (1 - u ^ 2) :=
    add_pos (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
  linarith [show 1 - 5 * u ^ 2 - (1 - 3 * u - u ^ 2 + 3 * u ^ 3) / 2 =
    ((1 - 9 * u ^ 2) + 3 * u * (1 - u ^ 2)) / 2 by ring]

private lemma gAux_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 3) : 0 ≤ gAux u := by
  have hg_cont : ContinuousOn gAux (Icc 0 (1 / 3)) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ 2 * t * (1 - t) * Real.log 2) (Icc 0 (1 / 3)) :=
      (((continuous_const.fun_mul continuous_id).fun_mul
        (continuous_const.fun_sub continuous_id)).fun_mul continuous_const).continuousOn
    have h2 : ContinuousOn (fun t : ℝ ↦ (1 - t ^ 2) * Real.log (1 + t)) (Icc 0 (1 / 3)) :=
      (continuous_const.fun_sub (continuous_id.fun_pow 2)).continuousOn.fun_mul
        (Real.continuousOn_log.comp (continuous_const.fun_add continuous_id).continuousOn
          fun t ht ↦ mem_compl_singleton_iff.mpr (by linarith [ht.1]))
    have h3 : ContinuousOn (fun t : ℝ ↦ 2 * (1 - t) * Real.log (1 - t)) (Icc 0 (1 / 3)) :=
      (continuous_const.fun_mul (continuous_const.fun_sub continuous_id)).continuousOn.fun_mul
        (Real.continuousOn_log.comp (continuous_const.fun_sub continuous_id).continuousOn
          fun t ht ↦ mem_compl_singleton_iff.mpr (by linarith [ht.2]))
    have h4 : ContinuousOn (fun t : ℝ ↦ (1 + t) * (t * Real.log t)) (Icc 0 (1 / 3)) :=
      ((continuous_const.fun_add continuous_id).fun_mul Real.continuous_mul_log).continuousOn
    exact ((h1.fun_sub h2).fun_add h3).fun_sub h4
  have hg'_anti : StrictAntiOn gDerivAux (Ioo 0 (1 / 3)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / 3))
      (fun t ht ↦ (hasDerivAt_gDerivAux ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioo] at ht; rw [(hasDerivAt_gDerivAux ht).deriv]; exact gSecondDerivAux_neg ht
  have hg_conc : StrictConcaveOn ℝ (Icc 0 (1 / 3)) gAux := by
    have hderiv_anti : StrictAntiOn (deriv gAux) (interior (Icc 0 (1 / 3))) := by
      rw [interior_Icc]; exact hg'_anti.congr fun t ht ↦ (hasDerivAt_gAux ht).deriv.symm
    exact hderiv_anti.strictConcaveOn_of_deriv (convex_Icc 0 (1 / 3)) hg_cont
  have hg_third : gAux (1 / 3) = 0 := by
    rw [gAux, show Real.log (1 + 1 / 3) = 2 * Real.log 2 - Real.log 3 by
        rw [show (1 : ℝ) + 1 / 3 = 2 ^ 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
          Real.log_pow]; norm_num,
      show Real.log (1 - 1 / 3) = Real.log 2 - Real.log 3 by
        rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)],
      log_one_div]; ring
  rcases eq_or_lt_of_le hu1 with rfl | hu1'
  · rw [hg_third]
  · have hcomb := hg_conc.concaveOn.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      (by linarith : 0 ≤ 1 - 3 * u) (by linarith : 0 ≤ 3 * u) (by ring : (1 - 3 * u) + 3 * u = 1)
    simp only [smul_eq_mul] at hcomb
    rw [show (1 - 3 * u) * (0 : ℝ) + (3 * u) * (1 / 3) = u by ring,
      show gAux 0 = 0 by simp [gAux], hg_third] at hcomb; linarith

private lemma fAux_pos {γ u : ℝ} (hγ : 0 < γ) (hu0 : 0 < u) (hu1 : u < 1 / 3) :
    0 < ((2 * (1 - u)) / (1 + u)) ^ γ * (1 + γ * ((u / (1 - u)) * Real.log (1 / u))) -
      (1 + γ * (((1 - u) / (1 + u)) * Real.log (2 / (1 - u)))) := by
  set a : ℝ := 2 * (1 - u) / (1 + u)
  set T : ℝ := (u / (1 - u)) * Real.log (1 / u)
  set S : ℝ := ((1 - u) / (1 + u)) * Real.log (2 / (1 - u))
  have ha_gt_one : 1 < a := by rw [one_lt_div (by linarith)]; linarith
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt_one
  have hloga : 0 < Real.log a := Real.log_pos ha_gt_one
  have hT_pos : 0 < T :=
    mul_pos (div_pos hu0 (by linarith)) (logLoss_pos hu0 (hu1.trans (by norm_num)))
  set f : ℝ → ℝ := fun g ↦ a ^ g * (1 + g * T) - (1 + g * S)
  set f' : ℝ → ℝ := fun g ↦ a ^ g * Real.log a * (1 + g * T) + a ^ g * T - S
  set f'' : ℝ → ℝ := fun g ↦ a ^ g * Real.log a * (Real.log a * (1 + g * T) + 2 * T)
  have hpow_deriv : ∀ g : ℝ, HasDerivAt (fun t : ℝ ↦ a ^ t) (a ^ g * Real.log a) g := by
    intro g
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log a) (Real.log a) g := by
      simpa using (hasDerivAt_id g).mul_const (Real.log a)
    refine (hd.exp.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t; rw [Real.rpow_def_of_pos ha_pos, mul_comm]
    · rw [Real.rpow_def_of_pos ha_pos, mul_comm (Real.log a) g]
  have hf_deriv : ∀ g : ℝ, HasDerivAt f (f' g) g := by
    intro g
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * T) T g := by
      simpa using (hasDerivAt_const g (1 : ℝ)).fun_add ((hasDerivAt_id g).mul_const T)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + t * S) S g := by
      simpa using (hasDerivAt_const g (1 : ℝ)).fun_add ((hasDerivAt_id g).mul_const S)
    refine (((hpow_deriv g).fun_mul h1).fun_sub h2).congr_deriv ?_; dsimp only [f']
  have hf'_deriv : ∀ g : ℝ, HasDerivAt f' (f'' g) g := by
    intro g
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * T) T g := by
      simpa using (hasDerivAt_const g (1 : ℝ)).fun_add ((hasDerivAt_id g).mul_const T)
    have hterm1 := ((hpow_deriv g).mul_const (Real.log a)).fun_mul h1
    refine ((hterm1.fun_add ((hpow_deriv g).mul_const T)).fun_sub
      (hasDerivAt_const g S)).congr_deriv ?_; dsimp only [f'']; ring
  have hf'_mono : StrictMonoOn f' (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun g _ ↦ (hf'_deriv g).continuousAt.continuousWithinAt) fun g hg ↦ ?_
    rw [(hf'_deriv g).deriv]; dsimp only [f'']
    have hg_nonneg : 0 ≤ g := interior_subset hg
    have hpos1 : 0 < 1 + g * T := by linarith [mul_nonneg hg_nonneg hT_pos.le]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ha_pos g) hloga) (by positivity)
  have hf'0_nonneg : 0 ≤ f' 0 := by
    have h1mu : 0 < 1 - u := by linarith
    have h1pu : 0 < 1 + u := by linarith
    have hlog_a : Real.log a = Real.log 2 + Real.log (1 - u) - Real.log (1 + u) := by
      dsimp only [a]
      rw [Real.log_div (by positivity) h1pu.ne', Real.log_mul (by norm_num) h1mu.ne']
    have hid : (1 - u ^ 2) * f' 0 = gAux u := by
      dsimp only [f', T, S]; simp only [Real.rpow_zero, one_mul]
      rw [hlog_a, log_one_div, Real.log_div (by norm_num) h1mu.ne', gAux]
      field_simp [hu0.ne', h1mu.ne', h1pu.ne']; ring
    exact nonneg_of_mul_nonneg_right
      (by linarith [hid, gAux_nonneg hu0 hu1.le]) (by nlinarith : 0 < 1 - u ^ 2)
  have hf_mono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun g _ ↦ (hf_deriv g).continuousAt.continuousWithinAt) fun g hg ↦ ?_
    rw [interior_Ici] at hg; rw [(hf_deriv g).deriv]
    exact hf'0_nonneg.trans_lt (hf'_mono self_mem_Ici (mem_Ioi.mp hg).le (mem_Ioi.mp hg))
  have hgt := hf_mono self_mem_Ici hγ.le hγ; rwa [show f 0 = 0 by simp [f]] at hgt

/-- Strict two-point inequality for $\phi_\gamma$ when $\gamma > 0$ and $0 < u < 1/3$:
$\phi_\gamma((1 - u)/2) < \phi_\gamma(u)$. -/
theorem phiFocal_one_sub_div_two_lt {γ u : ℝ} (hγ : 0 < γ) (hu0 : 0 < u) (hu1 : u < 1 / 3) :
    phiFocal γ ((1 - u) / 2) < phiFocal γ u := by
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have hphi_u : phiFocal γ u = (1 - u) ^ γ * (1 + γ * ((u / (1 - u)) * Real.log (1 / u))) := by
    rw [phiFocal_eq hu0.ne', Real.rpow_sub h1mu, Real.rpow_one]; field_simp [h1mu.ne']; ring
  have hphi_mid : phiFocal γ ((1 - u) / 2) =
      ((1 + u) / 2) ^ γ * (1 + γ * (((1 - u) / (1 + u)) * Real.log (2 / (1 - u)))) := by
    have hmid_pos : 0 < (1 + u) / 2 := by positivity
    rw [phiFocal_eq (by linarith), show 1 - (1 - u) / 2 = (1 + u) / 2 by ring,
      show 1 / ((1 - u) / 2) = 2 / (1 - u) by field_simp, Real.rpow_sub hmid_pos, Real.rpow_one,
      div_mul_eq_mul_div, mul_div_assoc]
    congr 1; field_simp [h1pu.ne']; ring
  have hpow_fac : (1 - u) ^ γ = ((1 + u) / 2) ^ γ * (2 * (1 - u) / (1 + u)) ^ γ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp [h1pu.ne']
  have hdiff : phiFocal γ u - phiFocal γ ((1 - u) / 2) = ((1 + u) / 2) ^ γ *
      (((2 * (1 - u) / (1 + u)) ^ γ * (1 + γ * ((u / (1 - u)) * Real.log (1 / u))) -
        (1 + γ * (((1 - u) / (1 + u)) * Real.log (2 / (1 - u)))))) := by
    rw [hphi_u, hphi_mid, hpow_fac]; ring
  linarith [show 0 < phiFocal γ u - phiFocal γ ((1 - u) / 2) by
    rw [hdiff]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) γ) (fAux_pos hγ hu0 hu1)]

/-- Two-point inequality for $\phi_\gamma$ on $u \in (0, 1/3]$ for all $\gamma \ge 0$:
$\phi_\gamma((1 - u)/2) \le \phi_\gamma(u)$. -/
theorem phiFocal_le_phiFocal_one_sub_div_two {γ u : ℝ} (hγ : 0 ≤ γ) (hu0 : 0 < u)
    (hu1 : u ≤ 1 / 3) : phiFocal γ ((1 - u) / 2) ≤ phiFocal γ u := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [phiFocal_zero_eq (by linarith) (by linarith), phiFocal_zero_eq hu0.ne' (by linarith)]
  · rcases eq_or_lt_of_le hu1 with rfl | hu1'
    · norm_num
    · exact (phiFocal_one_sub_div_two_lt hγ_pos hu0 hu1').le

end Papers.arxiv_2603_02533
