module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagat S. Mishra, Edmund J. Copeland, Anne
   M. Green, "Eigenvalue formulation of Stochastic Inflation and application to large
   perturbation generating inflationary features", arXiv:2606.00176 (v3),
   https://arxiv.org/abs/2606.00176. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00176.SpectralFormalism

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant-Drift Exact Spectrum and Closed-Form First-Passage Moments

Section 4.3 and Appendix D.1–D.2 of `arXiv:2606.00176v3` (`SI_EigenTech_arXiv3.tex`):
drift-dominated nonexistence (`cdDriftDomPsi`), oscillatory modes &
spectrum (`cdPsi`, `cdXi`, `cdZ`, `cdLambda`), orthonormality (`cdAn`), `cdExactPDF`, and
`cdMeanNClosed`.
-/

namespace Papers.arxiv_2606_00176

open MeasureTheory Set Filter

public section

private lemma hasDerivAt_const_mul (c x : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
  simpa using (hasDerivAt_id x).const_mul c

private lemma hasDerivAt_exp_hyp (A a Y p q f : ℝ) : HasDerivAt
    (fun t ↦ A * Real.exp (a * t) * (p * Real.cosh (Y * t) + q * Real.sinh (Y * t)))
    (A * Real.exp (a * f) * ((a * p + q * Y) * Real.cosh (Y * f) +
      (a * q + p * Y) * Real.sinh (Y * f))) f :=
  ((((hasDerivAt_const_mul a f).exp.mul (((Real.hasDerivAt_cosh (Y * f)).comp f
    (hasDerivAt_const_mul Y f)).const_mul p |>.add (((Real.hasDerivAt_sinh (Y * f)).comp f
    (hasDerivAt_const_mul Y f)).const_mul q))).const_mul A).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp [Function.comp_def]; ring)).congr_deriv
    (by dsimp [Function.comp_def]; ring)

private lemma hasDerivAt_exp_trig (A a Z p q f : ℝ) : HasDerivAt
    (fun t ↦ A * Real.exp (a * t) * (p * Real.cos (Z * t) + q * Real.sin (Z * t)))
    (A * Real.exp (a * f) * ((a * p + q * Z) * Real.cos (Z * f) +
      (a * q - p * Z) * Real.sin (Z * f))) f :=
  ((((hasDerivAt_const_mul a f).exp.mul (((Real.hasDerivAt_cos (Z * f)).comp f
    (hasDerivAt_const_mul Z f)).const_mul p |>.add (((Real.hasDerivAt_sin (Z * f)).comp f
    (hasDerivAt_const_mul Z f)).const_mul q))).const_mul A).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp [Function.comp_def]; ring)).congr_deriv
    (by dsimp [Function.comp_def]; ring)

private lemma half_mul_add_eq_zero_iff {alpha z s c : ℝ} (ha : alpha ≠ 0) (hc : c ≠ 0) :
    (alpha / 2) * s + z * c = 0 ↔ s / c = -(2 / alpha) * z := by
  rw [div_eq_iff hc]; exact ⟨fun h ↦ by field_simp [ha] at h ⊢; linarith,
    fun h ↦ by rw [h]; field_simp [ha]; ring⟩

/-! ### 1. Drift-Dominated ($Z^2 < 0$) and Critical ($Z^2 = 0$) Nonexistence -/
section DriftDominated

/-- Drift-dominated eigenfunction ansatz (`eq:FPE_eigen_CD_driftdom_Abs_sol`). -/
noncomputable def cdDriftDomPsi (A Y alpha f : ℝ) : ℝ :=
  2 * A * Real.exp (alpha / 2 * f) * Real.sinh (Y * f)
/-- Definitional equality for `cdDriftDomPsi`. -/
lemma cdDriftDomPsi_def (A Y alpha : ℝ) : cdDriftDomPsi A Y alpha =
    fun f ↦ 2 * A * Real.exp (alpha / 2 * f) * Real.sinh (Y * f) := by ext f; rw [cdDriftDomPsi]
/-- Pointwise evaluation of `cdDriftDomPsi`. -/
@[simp] lemma cdDriftDomPsi_apply (A Y alpha f : ℝ) : cdDriftDomPsi A Y alpha f =
    2 * A * Real.exp (alpha / 2 * f) * Real.sinh (Y * f) := by rw [cdDriftDomPsi]
/-- Absorbing boundary condition `cdDriftDomPsi A Y alpha 0 = 0` (Appendix D.1). -/
lemma cdDriftDomPsi_zero (A Y alpha : ℝ) : cdDriftDomPsi A Y alpha 0 = 0 := by simp

/-- Derivative identity for `cdDriftDomPsi` (`eq:FPE_eigen_CD_driftdom_Abs_sol_der`). -/
theorem hasDerivAt_cdDriftDomPsi (A Y alpha f : ℝ) : HasDerivAt (cdDriftDomPsi A Y alpha)
    (2 * A * Real.exp (alpha / 2 * f) * (Y * Real.cosh (Y * f) +
      (alpha / 2) * Real.sinh (Y * f))) f :=
  ((hasDerivAt_exp_hyp (2 * A) (alpha / 2) Y 0 1 f).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by ring)
/-- Explicit derivative formula for `cdDriftDomPsi` (`eq:FPE_eigen_CD_driftdom_Abs_sol_der`). -/
theorem deriv_cdDriftDomPsi (A Y alpha f : ℝ) : deriv (cdDriftDomPsi A Y alpha) f = 2 * A *
    Real.exp (alpha / 2 * f) * (Y * Real.cosh (Y * f) + (alpha / 2) * Real.sinh (Y * f)) :=
  (hasDerivAt_cdDriftDomPsi A Y alpha f).deriv
/-- `cdDriftDomPsi` solves the constant-drift ODE with $\beta = \alpha^2/4 - Y^2$
(Appendix D.1). -/
theorem cdDriftDomPsi_ode (A Y alpha f : ℝ) :
    deriv (deriv (cdDriftDomPsi A Y alpha)) f - alpha * deriv (cdDriftDomPsi A Y alpha) f +
      (alpha ^ 2 / 4 - Y ^ 2) * cdDriftDomPsi A Y alpha f = 0 := by
  have hdd : HasDerivAt (deriv (cdDriftDomPsi A Y alpha)) (2 * A * Real.exp (alpha / 2 * f) *
      (alpha * Y * Real.cosh (Y * f) + (alpha ^ 2 / 4 + Y ^ 2) * Real.sinh (Y * f))) f :=
    ((hasDerivAt_exp_hyp (2 * A) (alpha / 2) Y Y (alpha / 2) f).congr_of_eventuallyEq
      (Eventually.of_forall (deriv_cdDriftDomPsi A Y alpha))).congr_deriv (by ring)
  rw [hdd.deriv, deriv_cdDriftDomPsi, cdDriftDomPsi_apply]; ring

/-- Equivalence between $\beta < \alpha^2 / 4$ and $\Lambda < D_\phi^2 / (2\Sigma_0)$
(`eq:CD_Zn_driftdom`, where the source writes $D_\Phi$ for $D_\phi$). -/
theorem dimlessBeta_lt_alpha_sq_div_four_iff {lam Dphi0 deltaPhi Sigma0 : ℝ}
    (hdelta : deltaPhi ≠ 0) (hS : 0 < Sigma0) :
    dimlessBeta lam deltaPhi Sigma0 < (dimlessAlpha Dphi0 deltaPhi Sigma0) ^ 2 / 4 ↔
      lam < Dphi0 ^ 2 / (2 * Sigma0) := by
  simp only [dimlessBeta_apply, dimlessAlpha_apply,
    show 2 * lam * deltaPhi ^ 2 / Sigma0 = (2 * deltaPhi ^ 2 / Sigma0) * lam by ring,
    show (-2 * Dphi0 * deltaPhi / Sigma0) ^ 2 / 4 =
      (2 * deltaPhi ^ 2 / Sigma0) * (Dphi0 ^ 2 / (2 * Sigma0)) by field_simp [hS.ne']; ring]
  exact mul_lt_mul_iff_right₀ (by positivity)

/-- Mixed BC equivalence for `cdDriftDomPsi` (`eq:FPE_CD_driftdom_Yn_quant`). -/
theorem cdDriftDomPsi_mixedBC_iff_tanh {A : ℝ} (hA : A ≠ 0) (Y : ℝ) {alpha : ℝ}
    (halpha : alpha ≠ 0) : mixedBC 0 1 (cdDriftDomPsi A Y alpha) ↔
      Real.tanh Y = -(2 / alpha) * Y := by
  rw [mixedBC_iff, cdDriftDomPsi_zero, eq_self, true_and, deriv_cdDriftDomPsi, mul_one, mul_one,
    mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero two_ne_zero hA) (Real.exp_ne_zero _)),
    Real.tanh_eq_sinh_div_cosh, add_comm]
  exact half_mul_add_eq_zero_iff halpha (Real.cosh_pos Y).ne'

/-- Nonexistence of nonzero roots to $\tanh Y = -(2/\alpha) Y$ for $\alpha > 0$ (Appendix D.1). -/
theorem tanh_ne_neg_two_div_alpha_mul {alpha Y : ℝ} (halpha : 0 < alpha) (hY : Y ≠ 0) :
    Real.tanh Y ≠ -(2 / alpha) * Y := fun h ↦ by
  have hneg : -(2 / alpha) * Y ^ 2 < 0 := by
    rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos (div_pos two_pos halpha) (sq_pos_of_ne_zero hY))
  have hpos : 0 < Y * Real.tanh Y := by
    rw [Real.tanh_eq_sinh_div_cosh, mul_div_assoc']; refine div_pos ?_ (Real.cosh_pos Y)
    rcases lt_or_gt_of_ne hY with hYn | hYp
    · have hp := Real.sinh_pos_iff.mpr (neg_pos.mpr hYn)
      rw [Real.sinh_neg] at hp; exact mul_pos_of_neg_of_neg hYn (by linarith)
    · exact mul_pos hYp (Real.sinh_pos_iff.mpr hYp)
  linarith [show Y * Real.tanh Y = -(2 / alpha) * Y ^ 2 by rw [h]; ring]

/-- Nonexistence of nontrivial $C^2$ eigenfunctions on $[0, 1]$ with mixed BCs for $\alpha \ge 0$
and $\beta \le \alpha^2 / 4$ (`SI_EigenTech_arXiv3.tex`, Section 4.3 and Appendix D.1). -/
theorem cd_no_nontrivial_eigenfunction_of_le_crit {alpha beta : ℝ} (halpha : 0 ≤ alpha)
    (hbeta : beta ≤ alpha ^ 2 / 4) {psi : ℝ → ℝ} (hpsi : ContDiff ℝ 2 psi)
    (hode : ∀ f ∈ Icc (0 : ℝ) 1, deriv (deriv psi) f - alpha * deriv psi f + beta * psi f = 0)
    (hbc : mixedBC 0 1 psi) : ∀ f ∈ Icc (0 : ℝ) 1, psi f = 0 := by
  let e : ℝ → ℝ := fun f ↦ Real.exp (-(alpha / 2) * f); let u : ℝ → ℝ := fun f ↦ e f * psi f
  have hu_cd : ContDiff ℝ 2 u := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hpsi
  have hdu_c : Continuous (deriv u) := hu_cd.continuous_deriv one_le_two
  have he : ∀ f, HasDerivAt e (-(alpha / 2) * e f) f := fun f ↦
    ((hasDerivAt_const_mul (-(alpha / 2)) f).exp).congr_deriv (by ring)
  have hu : ∀ f, HasDerivAt u (e f * (deriv psi f - (alpha / 2) * psi f)) f := fun f ↦
    ((he f).mul (hpsi.differentiable two_ne_zero f).hasDerivAt).congr_deriv (by ring)
  have hdu : ∀ f, HasDerivAt (deriv u) (e f * (deriv (deriv psi) f - alpha * deriv psi f +
      (alpha ^ 2 / 4) * psi f)) f := fun f ↦
    (((he f).mul (((contDiff_succ_iff_deriv.mp hpsi).2.2.differentiable
      one_ne_zero f).hasDerivAt.sub ((hpsi.differentiable two_ne_zero f).hasDerivAt.const_mul
      (alpha / 2)))).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (hu t).deriv)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hprod : ∀ f ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ u t * deriv u t)
      (deriv u f ^ 2 + (alpha ^ 2 / 4 - beta) * u f ^ 2) f := fun f hf ↦ by
    rw [uIcc_of_le zero_le_one] at hf; refine ((hu f).mul (hdu f)).congr_deriv ?_
    rw [← (hu f).deriv, show deriv (deriv psi) f - alpha * deriv psi f + (alpha ^ 2 / 4) *
      psi f = (alpha ^ 2 / 4 - beta) * psi f by linarith [hode f hf]]; dsimp only [u]; ring
  have hi1 : IntervalIntegrable (fun f ↦ deriv u f ^ 2) volume 0 1 :=
    (hdu_c.pow 2).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun f ↦ (alpha ^ 2 / 4 - beta) * u f ^ 2) volume 0 1 :=
    (continuous_const.mul (hu_cd.continuous.pow 2)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi3)
  rw [mixedBC_iff] at hbc; have hu0 : u 0 = 0 := by simp [u, hbc.1]
  have hbd : u 1 * deriv u 1 - u 0 * deriv u 0 = -((alpha / 2) * u 1 ^ 2) := by
    rw [hu0, (hu 1).deriv]; dsimp only [u]; rw [hbc.2]; ring
  rw [intervalIntegral.integral_add hi1 hi3, intervalIntegral.integral_const_mul, hbd] at hftc
  have hzero_int : (∫ f in (0 : ℝ)..1, deriv u f ^ 2) = 0 := by
    linarith [show 0 ≤ ∫ f in (0 : ℝ)..1, deriv u f ^ 2 from
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _,
      mul_nonneg (sub_nonneg.mpr hbeta) (show 0 ≤ ∫ f in (0 : ℝ)..1, u f ^ 2 from
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _),
      mul_nonneg (by linarith : 0 ≤ alpha / 2) (sq_nonneg (u 1))]
  have hdu_zero : ∀ f ∈ Icc (0 : ℝ) 1, deriv u f = 0 := fun f hf ↦ by_contra fun hne ↦ by
    linarith [show 0 < ∫ t in (0 : ℝ)..1, deriv u t ^ 2 by
      simpa using intervalIntegral.integral_pos zero_lt_one (hdu_c.pow 2).continuousOn
        (fun _ _ ↦ sq_nonneg _) ⟨f, hf, sq_pos_of_ne_zero hne⟩]
  intro f hf
  have hftc_f := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hu t).congr_deriv (hu t).deriv.symm) (hdu_c.intervalIntegrable 0 f)
  rw [show (∫ t in (0 : ℝ)..f, deriv u t) = ∫ _ in (0 : ℝ)..f, (0 : ℝ) from
    intervalIntegral.integral_congr fun t ht ↦ hdu_zero t (by
      rw [uIcc_of_le hf.1] at ht; exact ⟨ht.1, ht.2.trans hf.2⟩),
    intervalIntegral.integral_zero, hu0, sub_zero] at hftc_f
  exact (mul_eq_zero.mp hftc_f.symm).resolve_left (Real.exp_ne_zero _)

end DriftDominated

/-! ### 2. Oscillatory Eigenfunctions and Transcendental Spectrum -/
section OscillatorySpectrum

/-- Oscillatory constant-drift eigenfunction (`eq:FPE_eigen_CD_Abs_sol`). -/
noncomputable def cdPsi (A alpha Z f : ℝ) : ℝ := A * Real.exp (alpha / 2 * f) * Real.sin (Z * f)
/-- Definitional equality for `cdPsi`. -/
lemma cdPsi_def (A alpha Z : ℝ) : cdPsi A alpha Z =
    fun f ↦ A * Real.exp (alpha / 2 * f) * Real.sin (Z * f) := by ext f; rw [cdPsi]
/-- Pointwise evaluation of `cdPsi`. -/
@[simp] lemma cdPsi_apply (A alpha Z f : ℝ) :
    cdPsi A alpha Z f = A * Real.exp (alpha / 2 * f) * Real.sin (Z * f) := by rw [cdPsi]
/-- Absorbing boundary value `cdPsi A alpha Z 0 = 0`. -/
lemma cdPsi_zero (A alpha Z : ℝ) : cdPsi A alpha Z 0 = 0 := by simp
/-- Smoothness of `cdPsi A alpha Z`. -/
theorem contDiff_cdPsi (n : WithTop ℕ∞) (A alpha Z : ℝ) : ContDiff ℝ n (cdPsi A alpha Z) := by
  rw [cdPsi_def]; fun_prop
/-- First derivative of `cdPsi A alpha Z`. -/
theorem hasDerivAt_cdPsi (A alpha Z f : ℝ) : HasDerivAt (cdPsi A alpha Z)
    (A * Real.exp (alpha / 2 * f) * (Z * Real.cos (Z * f) + (alpha / 2) * Real.sin (Z * f))) f :=
  ((hasDerivAt_exp_trig A (alpha / 2) Z 0 1 f).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by ring)
/-- Explicit derivative value of `cdPsi A alpha Z`. -/
theorem deriv_cdPsi (A alpha Z f : ℝ) : deriv (cdPsi A alpha Z) f =
    A * Real.exp (alpha / 2 * f) * (Z * Real.cos (Z * f) + (alpha / 2) * Real.sin (Z * f)) :=
  (hasDerivAt_cdPsi A alpha Z f).deriv
/-- Derivative of `cdPsi A alpha Z` at $f = 0$ equals $A Z$. -/
lemma deriv_cdPsi_zero (A alpha Z : ℝ) : deriv (cdPsi A alpha Z) 0 = A * Z := by
  rw [deriv_cdPsi]; simp
/-- `cdPsi` solves the constant-drift eigenvalue ODE (`eq:FPE_eigen_CD_f`, `eq:CD_Zn_def`). -/
theorem cdPsi_ode (A alpha Z f : ℝ) :
    deriv (deriv (cdPsi A alpha Z)) f - alpha * deriv (cdPsi A alpha Z) f +
      (Z ^ 2 + alpha ^ 2 / 4) * cdPsi A alpha Z f = 0 := by
  have hdd : HasDerivAt (deriv (cdPsi A alpha Z)) (A * Real.exp (alpha / 2 * f) *
      (alpha * Z * Real.cos (Z * f) + (alpha ^ 2 / 4 - Z ^ 2) * Real.sin (Z * f))) f :=
    ((hasDerivAt_exp_trig A (alpha / 2) Z Z (alpha / 2) f).congr_of_eventuallyEq
      (Eventually.of_forall (deriv_cdPsi A alpha Z))).congr_deriv (by ring)
  rw [hdd.deriv, deriv_cdPsi, cdPsi_apply]; ring
/-- Mixed BCs on `cdPsi A alpha Z` reduce to $(\alpha / 2)\sin Z + Z\cos Z = 0$. -/
theorem cdPsi_mixedBC_iff {A : ℝ} (hA : A ≠ 0) (alpha Z : ℝ) :
    mixedBC 0 1 (cdPsi A alpha Z) ↔ (alpha / 2) * Real.sin Z + Z * Real.cos Z = 0 := by
  rw [mixedBC_iff, cdPsi_zero, eq_self, true_and, deriv_cdPsi, mul_one, mul_one,
    mul_eq_zero, or_iff_right (mul_ne_zero hA (Real.exp_ne_zero _))]; ring_nf
/-- Transcendental tangent quantization condition for `cdPsi` (`eq:FPE_CD_Zn_quant`). -/
theorem cdPsi_mixedBC_iff_tan {A : ℝ} (hA : A ≠ 0) {alpha Z : ℝ} (halpha : alpha ≠ 0)
    (hcos : Real.cos Z ≠ 0) : mixedBC 0 1 (cdPsi A alpha Z) ↔ Real.tan Z = -(2 / alpha) * Z := by
  rw [cdPsi_mixedBC_iff hA, Real.tan_eq_sin_div_cos]; exact half_mul_add_eq_zero_iff halpha hcos

private lemma exists_cdXi {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) : ∃ xi ∈ Ioo (0 : ℝ)
    (Real.pi / 2), Real.tan xi = (2 / alpha) * ((n + 1 : ℝ) * Real.pi - xi) := by
  let g : ℝ → ℝ := fun xi ↦ Real.sin xi - (2 / alpha) * ((n + 1 : ℝ) * Real.pi - xi) * Real.cos xi
  have hg0 : g 0 < 0 := by
    simp only [g, Real.sin_zero, Real.cos_zero, sub_zero, mul_one, zero_sub]
    exact neg_lt_zero.mpr (mul_pos (div_pos two_pos halpha) (mul_pos (by positivity) Real.pi_pos))
  obtain ⟨xi, hxi, hz⟩ := intermediate_value_Ioo Real.pi_div_two_pos.le
    (Real.continuous_sin.sub ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      Real.continuous_cos)).continuousOn ⟨hg0, by simp [Real.sin_pi_div_two, Real.cos_pi_div_two]⟩
  have hc := (Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) hxi.1, hxi.2⟩).ne'
  exact ⟨xi, hxi, by rw [Real.tan_eq_sin_div_cos, div_eq_iff hc]; dsimp [g] at hz; linarith⟩

/-- Phase shift $\xi_n \in (0, \pi / 2)$ solving $\tan \xi_n = (2/\alpha)((n+1)\pi - \xi_n)$
for $\alpha > 0$ (`eq:CD_diff_dom_tan_cond_gen`), with junk value $0$ when $\alpha \le 0$. -/
noncomputable def cdXi (alpha : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < alpha then Classical.choose (exists_cdXi h n) else 0
/-- Junk value `cdXi alpha n = 0` when $\alpha \le 0$. -/
lemma cdXi_of_nonpos {alpha : ℝ} (halpha : alpha ≤ 0) (n : ℕ) : cdXi alpha n = 0 := by
  rw [cdXi]; split_ifs with h <;> first | exact absurd h (not_lt.mpr halpha) | rfl
/-- Open-interval containment $\xi_n \in (0, \pi / 2)$ (`eq:CD_diff_dom_Zn_sol_new`). -/
theorem cdXi_mem_Ioo {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    cdXi alpha n ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  rw [cdXi]; split_ifs; exact (Classical.choose_spec (exists_cdXi halpha n)).1
/-- Transcendental root equation (`eq:CD_diff_dom_tan_cond_gen`). -/
theorem cdXi_tan_eq {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    Real.tan (cdXi alpha n) = (2 / alpha) * ((n + 1 : ℝ) * Real.pi - cdXi alpha n) := by
  rw [cdXi]; split_ifs; exact (Classical.choose_spec (exists_cdXi halpha n)).2
private lemma cos_cdXi_ne_zero {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    Real.cos (cdXi alpha n) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos)
    (cdXi_mem_Ioo halpha n).1, (cdXi_mem_Ioo halpha n).2⟩).ne'
/-- Uniqueness of the transcendental root $\xi_n$ in $[0, \pi / 2]$ for $\alpha > 0$. -/
theorem cdXi_unique {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) {xi : ℝ}
    (hxi : xi ∈ Icc (0 : ℝ) (Real.pi / 2))
    (htan : Real.tan xi = (2 / alpha) * ((n + 1 : ℝ) * Real.pi - xi)) : xi = cdXi alpha n := by
  have hne0 : xi ≠ 0 := fun h0 ↦ by
    subst h0; rw [Real.tan_zero, sub_zero] at htan
    linarith [show 0 < (2 / alpha) * (((n : ℝ) + 1) * Real.pi) by positivity]
  have hnepi : xi ≠ Real.pi / 2 := fun hp ↦ by
    subst hp; rw [Real.tan_pi_div_two] at htan
    have hpos : 0 < (n + 1 : ℝ) * Real.pi - Real.pi / 2 := by
      nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith [mul_pos (div_pos two_pos halpha) hpos]
  have hmono : StrictMonoOn (fun x ↦ Real.tan x - (2 / alpha) * ((n + 1 : ℝ) * Real.pi - x))
      (Ioo 0 (Real.pi / 2)) := fun a ha b hb h ↦ by
    linarith [Real.strictMonoOn_tan ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) ha.1, ha.2⟩
      ⟨lt_trans (neg_lt_zero.mpr Real.pi_div_two_pos) hb.1, hb.2⟩ h, mul_lt_mul_of_pos_left
      (sub_lt_sub_left h ((n + 1 : ℝ) * Real.pi)) (div_pos two_pos halpha)]
  exact hmono.injOn ⟨lt_of_le_of_ne hxi.1 hne0.symm, lt_of_le_of_ne hxi.2 hnepi⟩
    (cdXi_mem_Ioo halpha n) (by rw [htan, cdXi_tan_eq halpha n, sub_self, sub_self])

/-- Oscillatory wavenumber $\mathcal{Z}_n = (n + 1)\pi - \xi_n$ (`eq:CD_diff_dom_Zn_sol_new`). -/
noncomputable def cdZ (alpha : ℝ) (n : ℕ) : ℝ := (n + 1 : ℝ) * Real.pi - cdXi alpha n
/-- Definitional equality for `cdZ`. -/
lemma cdZ_def (alpha : ℝ) : cdZ alpha = fun n : ℕ ↦ (n + 1 : ℝ) * Real.pi - cdXi alpha n := by
  ext n; rw [cdZ]
/-- Pointwise evaluation of `cdZ`. -/
@[simp] lemma cdZ_apply (alpha : ℝ) (n : ℕ) :
    cdZ alpha n = (n + 1 : ℝ) * Real.pi - cdXi alpha n := by rw [cdZ]
/-- Sharp interval bounds $n\pi + \pi/2 < \mathcal{Z}_n < (n+1)\pi$ for $\alpha > 0$. -/
theorem cdZ_bounds {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    (n : ℝ) * Real.pi + Real.pi / 2 < cdZ alpha n ∧ cdZ alpha n < (n + 1 : ℝ) * Real.pi := by
  have hxi := cdXi_mem_Ioo halpha n; rw [cdZ_apply]; constructor <;> linarith [hxi.1, hxi.2]
/-- Strict positivity $\mathcal{Z}_n > 0$ for $\alpha > 0$. -/
theorem cdZ_pos {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) : 0 < cdZ alpha n := by
  linarith [(cdZ_bounds halpha n).1, Real.pi_div_two_pos,
    mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le]
/-- Strict monotonicity of $n \mapsto \mathcal{Z}_n$ for $\alpha > 0$. -/
theorem cdZ_strictMono {alpha : ℝ} (halpha : 0 < alpha) : StrictMono (cdZ alpha) :=
  fun n m hnm ↦ by
    have hle : (n + 1 : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hnm) Real.pi_pos.le
    linarith [(cdZ_bounds halpha n).2, (cdZ_bounds halpha m).1, Real.pi_div_two_pos]

private lemma cos_cdZ_eq (alpha : ℝ) (n : ℕ) :
    Real.cos (cdZ alpha n) = -((-1) ^ n * Real.cos (cdXi alpha n)) := by
  rw [cdZ_apply, show (n + 1 : ℝ) * Real.pi - cdXi alpha n =
    ((n + 1 : ℕ) : ℝ) * Real.pi - cdXi alpha n by push_cast; ring,
    Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; simp [pow_succ]
/-- Boundary identity $(\alpha/2)\sin \mathcal{Z}_n + \mathcal{Z}_n \cos \mathcal{Z}_n = 0$. -/
theorem cdZ_sin_cos_eq {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    (alpha / 2) * Real.sin (cdZ alpha n) + cdZ alpha n * Real.cos (cdZ alpha n) = 0 := by
  have hsin : Real.sin (cdZ alpha n) = (-1) ^ n * Real.sin (cdXi alpha n) := by
    rw [cdZ_apply, show (n + 1 : ℝ) * Real.pi - cdXi alpha n =
      ((n + 1 : ℕ) : ℝ) * Real.pi - cdXi alpha n by push_cast; ring,
      Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; simp [pow_succ]
  have htan := cdXi_tan_eq halpha n
  rw [Real.tan_eq_sin_div_cos, ← cdZ_apply, div_eq_iff (cos_cdXi_ne_zero halpha n)] at htan
  rw [hsin, cos_cdZ_eq]; linear_combination (-1 : ℝ) ^ n * (by
    rw [htan]; field_simp [halpha.ne'] :
    (alpha / 2) * Real.sin (cdXi alpha n) = cdZ alpha n * Real.cos (cdXi alpha n))
/-- Non-vanishing of $\cos \mathcal{Z}_n$ for $\alpha > 0$. -/
theorem cdZ_cos_ne_zero {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    Real.cos (cdZ alpha n) ≠ 0 := by
  rw [cos_cdZ_eq]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero n (by norm_num)) (cos_cdXi_ne_zero halpha n))
/-- Quantization condition $\tan \mathcal{Z}_n = -(2/\alpha)\mathcal{Z}_n$
(`eq:FPE_CD_Zn_quant`). -/
theorem cdZ_tan_eq {alpha : ℝ} (halpha : 0 < alpha) (n : ℕ) :
    Real.tan (cdZ alpha n) = -(2 / alpha) * cdZ alpha n := by
  rw [Real.tan_eq_sin_div_cos]; exact (half_mul_add_eq_zero_iff halpha.ne'
    (cdZ_cos_ne_zero halpha n)).mp (cdZ_sin_cos_eq halpha n)
/-- Oscillatory mode `cdPsi A alpha (cdZ alpha n)` satisfies `mixedBC 0 1` when $\alpha > 0$. -/
theorem cdPsi_mixedBC {alpha : ℝ} (halpha : 0 < alpha) (A : ℝ) (n : ℕ) :
    mixedBC 0 1 (cdPsi A alpha (cdZ alpha n)) := by
  by_cases hA : A = 0
  · subst hA; rw [mixedBC_iff, cdPsi_zero, deriv_cdPsi]; simp
  · exact (cdPsi_mixedBC_iff hA alpha (cdZ alpha n)).mpr (cdZ_sin_cos_eq halpha n)

/-- Quantized constant-drift eigenvalue (`eq:CD_diff_dom_Lambda_n_gen`). -/
noncomputable def cdLambda (eps alpha : ℝ) (n : ℕ) : ℝ :=
  (cdZ alpha n ^ 2 + (alpha / 2) ^ 2) / (2 * eps)
/-- Definitional equality for `cdLambda`. -/
lemma cdLambda_def (eps alpha : ℝ) : cdLambda eps alpha =
    fun n : ℕ ↦ (cdZ alpha n ^ 2 + (alpha / 2) ^ 2) / (2 * eps) := by ext n; rw [cdLambda]
/-- Pointwise evaluation of `cdLambda`. -/
@[simp] lemma cdLambda_apply (eps alpha : ℝ) (n : ℕ) :
    cdLambda eps alpha n = (cdZ alpha n ^ 2 + (alpha / 2) ^ 2) / (2 * eps) := by rw [cdLambda]
/-- Lower bound $\Lambda_n > \alpha^2 / (8\varepsilon)$ (Section 4.3). -/
theorem cdLambda_gt {eps alpha : ℝ} (heps : 0 < eps) (halpha : 0 < alpha) (n : ℕ) :
    alpha ^ 2 / (8 * eps) < cdLambda eps alpha n := by
  rw [cdLambda_apply, show alpha ^ 2 / (8 * eps) = (alpha / 2) ^ 2 / (2 * eps) by ring]
  exact div_lt_div_of_pos_right
    (lt_add_of_pos_left _ (sq_pos_of_pos (cdZ_pos halpha n))) (by positivity)
/-- Strict positivity $\Lambda_n > 0$ for $\varepsilon > 0$ and $\alpha > 0$. -/
theorem cdLambda_pos {eps alpha : ℝ} (heps : 0 < eps) (halpha : 0 < alpha) (n : ℕ) :
    0 < cdLambda eps alpha n := lt_of_le_of_lt (by positivity) (cdLambda_gt heps halpha n)
/-- Discriminant identity $2\varepsilon\Lambda_n - \alpha^2/4 = \mathcal{Z}_n^2$ (Section 4.3). -/
theorem two_mul_eps_cdLambda_sub {eps : ℝ} (heps : eps ≠ 0) (alpha : ℝ) (n : ℕ) :
    2 * eps * cdLambda eps alpha n - alpha ^ 2 / 4 = cdZ alpha n ^ 2 := by
  rw [cdLambda_apply]; field_simp [heps]; ring
/-- Strict monotonicity of $n \mapsto \Lambda_n$ for $\varepsilon > 0$ and $\alpha > 0$. -/
theorem cdLambda_strictMono {eps alpha : ℝ} (heps : 0 < eps) (halpha : 0 < alpha) :
    StrictMono (cdLambda eps alpha) := fun n m hnm ↦ by
  rw [cdLambda_apply, cdLambda_apply]; refine div_lt_div_of_pos_right ?_ (by positivity)
  have := cdZ_strictMono halpha hnm; nlinarith [cdZ_pos halpha n, cdZ_pos halpha m]

end OscillatorySpectrum

/-! ### 3. Normalization, Orthonormality, Exact PDF, $N_{\mathrm{cl}}$, and $\langle N \rangle$ -/
section NormalizationAndPDF

/-- Exact eigenfunction normalization amplitude (`An1`, `eq:CD_NW_An_2`). -/
noncomputable def cdAn (w0 deltaPhi alpha Z : ℝ) : ℝ := Real.sqrt (2 / (w0 * deltaPhi) *
  ((alpha ^ 2 + 4 * Z ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)))
/-- Definitional equality for `cdAn`. -/
lemma cdAn_def (w0 deltaPhi alpha : ℝ) : cdAn w0 deltaPhi alpha = fun Z ↦ Real.sqrt (2 /
    (w0 * deltaPhi) * ((alpha ^ 2 + 4 * Z ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2))) := by
  ext Z; rw [cdAn]
/-- Pointwise evaluation of `cdAn`. -/
@[simp] lemma cdAn_apply (w0 deltaPhi alpha Z : ℝ) : cdAn w0 deltaPhi alpha Z = Real.sqrt (2 /
    (w0 * deltaPhi) * ((alpha ^ 2 + 4 * Z ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2))) := by
  rw [cdAn]
/-- Squared amplitude $A_n^2$ for $w_0, \Delta\phi > 0$, $\alpha \ge 0$, $Z \neq 0$. -/
theorem cdAn_sq {w0 deltaPhi alpha Z : ℝ} (hw0 : 0 < w0) (hdelta : 0 < deltaPhi)
    (halpha : 0 ≤ alpha) (hZ : Z ≠ 0) : cdAn w0 deltaPhi alpha Z ^ 2 =
      2 / (w0 * deltaPhi) * ((alpha ^ 2 + 4 * Z ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2)) := by
  rw [cdAn_apply]; have : 0 < alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := by positivity
  exact Real.sq_sqrt (by positivity)
/-- Positivity of `cdAn` for $w_0, \Delta\phi > 0$, $\alpha \ge 0$, and $Z \neq 0$. -/
theorem cdAn_pos {w0 deltaPhi alpha Z : ℝ} (hw0 : 0 < w0) (hdelta : 0 < deltaPhi)
    (halpha : 0 ≤ alpha) (hZ : Z ≠ 0) : 0 < cdAn w0 deltaPhi alpha Z := by
  rw [cdAn_apply]; have : 0 < alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 := by positivity
  exact Real.sqrt_pos.mpr (by positivity)

/-- Integral $\int_0^1 \sin^2(Z f)\,\mathrm{d}f = \frac{1}{2}(1 - \sin(2Z)/(2Z))$
(Appendix D.2). -/
theorem integral_sin_sq {Z : ℝ} (hZ : Z ≠ 0) :
    ∫ f in (0 : ℝ)..1, Real.sin (Z * f) ^ 2 = (1 / 2 : ℝ) * (1 - Real.sin (2 * Z) / (2 * Z)) := by
  have hd : ∀ f ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ t / 2 - Real.sin (2 * Z * t) / (4 * Z))
      (Real.sin (Z * f) ^ 2) f := fun f _ ↦
    (((hasDerivAt_id f).div_const 2).sub (((Real.hasDerivAt_sin (2 * Z * f)).comp f
      (hasDerivAt_const_mul (2 * Z) f)).div_const (4 * Z))).congr_deriv
      (by rw [Real.sin_sq_eq_half_sub, mul_assoc]; field_simp [hZ]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (show IntervalIntegrable _ volume 0 1 from
    ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, zero_div, sub_zero, Real.sin_zero]; field_simp [hZ]; ring

/-- Trigonometric reduction of $1 - \sin(2 Z)/(2 Z)$ under $\tan Z = -(2/\alpha) Z$. -/
theorem one_sub_sin_two_mul_div_eq {alpha Z : ℝ} (halpha : 0 < alpha) (hZ : Z ≠ 0)
    (htan : Real.tan Z = -(2 / alpha) * Z) : 1 - Real.sin (2 * Z) / (2 * Z) =
      (alpha ^ 2 + 2 * alpha + 4 * Z ^ 2) / (alpha ^ 2 + 4 * Z ^ 2) := by
  have hcos : Real.cos Z ≠ 0 := fun hc ↦ by
    rw [Real.tan_eq_sin_div_cos, hc, div_zero] at htan
    exact mul_ne_zero (neg_ne_zero.mpr (div_pos two_pos halpha).ne') hZ htan.symm
  have hsin2 : Real.sin (2 * Z) = 2 * Real.tan Z / (1 + Real.tan Z ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      Real.cos_sq_add_sin_sq, Real.sin_two_mul]; field_simp [hcos]
  have hd1 : alpha ^ 2 + 4 * Z ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + (-(2 / alpha) * Z) ^ 2 ≠ 0 := by positivity
  rw [hsin2, htan]; field_simp [halpha.ne', hZ, hd1, hd2]; ring

private lemma cdWeight_eq_slWeightGeneral (w0 alpha : ℝ) : (fun f ↦ w0 * Real.exp (-alpha * f)) =
    slWeightGeneral w0 (fun _ ↦ -(alpha / 2)) (fun _ ↦ (1 : ℝ)) 0 := by
  ext f; rw [slWeightGeneral_const w0 continuous_const one_ne_zero 0 f, slWeight_apply,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; congr 2; ring
private lemma adjointFPEOp_cdPsi (A alpha Z f : ℝ) :
    adjointFPEOp (fun _ ↦ -(alpha / 2)) (fun _ ↦ (1 : ℝ)) (cdPsi A alpha Z) f =
      -((Z ^ 2 + alpha ^ 2 / 4) / 2) * cdPsi A alpha Z f := by
  rw [adjointFPEOp_apply]; linarith [cdPsi_ode A alpha Z f]
private lemma slInnerProduct_adjointFPEOp_cdPsi (w0 A : ℝ) {eps : ℝ} (heps : eps ≠ 0)
    (alpha : ℝ) (n : ℕ) (F : ℝ → ℝ) :
    slInnerProduct (slWeightGeneral w0 (fun _ ↦ -(alpha / 2)) (fun _ ↦ 1) 0) F
        (adjointFPEOp (fun _ ↦ -(alpha / 2)) (fun _ ↦ 1) (cdPsi A alpha (cdZ alpha n))) 0 1 =
      -(eps * cdLambda eps alpha n) * slInnerProduct (fun f ↦ w0 * Real.exp (-alpha * f)) F
        (cdPsi A alpha (cdZ alpha n)) 0 1 := by
  rw [slInnerProduct_apply, slInnerProduct_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun f _ ↦ by
    rw [adjointFPEOp_cdPsi, ← cdWeight_eq_slWeightGeneral, cdLambda_apply]
    field_simp [heps]; ring
private lemma two_mul_eps_cdLambda_ne_zero {eps alpha : ℝ} (heps : eps ≠ 0) (halpha : 0 < alpha)
    (n : ℕ) : 2 * eps * cdLambda eps alpha n ≠ 0 := by
  rw [cdLambda_apply, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero heps)]; positivity

/-- Weighted Sturm–Liouville orthonormality (`eq:Psi_n_othonormal_f`). -/
theorem cdPsi_orthonormal {w0 deltaPhi alpha : ℝ} (hw0 : 0 < w0) (hdelta : 0 < deltaPhi)
    (halpha : 0 < alpha) : ∀ n m : ℕ, slInnerProduct (fun f ↦ w0 * Real.exp (-alpha * f))
      (cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha n)) alpha (cdZ alpha n))
      (cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha m)) alpha (cdZ alpha m)) 0 1 =
      (if n = m then (1 : ℝ) else 0) / deltaPhi := by
  intro n m; by_cases hnm : n = m
  · subst hnm; let Z := cdZ alpha n; let An := cdAn w0 deltaPhi alpha Z
    have hZ_ne : Z ≠ 0 := (cdZ_pos halpha n).ne'
    have hint : (fun f : ℝ ↦ cdPsi An alpha Z f * cdPsi An alpha Z f *
          (w0 * Real.exp (-alpha * f))) = fun f ↦ (w0 * An ^ 2) * Real.sin (Z * f) ^ 2 := by
      ext f; rw [cdPsi_apply]; linear_combination (w0 * An ^ 2 * Real.sin (Z * f) ^ 2) * (by
        rw [← Real.exp_add, ← Real.exp_add,
          show alpha / 2 * f + alpha / 2 * f + -alpha * f = 0 by ring, Real.exp_zero] :
        Real.exp (alpha / 2 * f) * Real.exp (alpha / 2 * f) * Real.exp (-alpha * f) = 1)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, slInnerProduct_apply, hint,
      intervalIntegral.integral_const_mul, integral_sin_sq hZ_ne,
      one_sub_sin_two_mul_div_eq halpha hZ_ne (cdZ_tan_eq halpha n)]
    dsimp only [An]; rw [cdAn_sq hw0 hdelta halpha.le hZ_ne]
    field_simp [hw0.ne', hdelta.ne', (by positivity : alpha ^ 2 + 4 * Z ^ 2 ≠ 0),
      (by positivity : alpha ^ 2 + 2 * alpha + 4 * Z ^ 2 ≠ 0)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm, zero_div, cdWeight_eq_slWeightGeneral]
    exact slInnerProduct_orthogonal_of_eigen w0 continuous_const continuous_const
      (fun _ ↦ one_pos) zero_le_one (contDiff_cdPsi 2 _ _ _) (contDiff_cdPsi 2 _ _ _)
      (cdPsi_mixedBC halpha _ n) (cdPsi_mixedBC halpha _ m)
      ((cdLambda_strictMono one_pos halpha).injective.ne hnm)
      (fun f _ ↦ by rw [adjointFPEOp_cdPsi, cdLambda_apply]; ring_nf)
      (fun f _ ↦ by rw [adjointFPEOp_cdPsi, cdLambda_apply]; ring_nf)

/-- Exact constant-drift first-passage PDF (`eq:PDF_N_f_CD_Gen`). -/
noncomputable def cdExactPDF (eps alpha N f : ℝ) : ℝ := (1 / eps) * Real.exp (alpha / 2 * f) *
  ∑' n : ℕ, (((alpha ^ 2 + 4 * cdZ alpha n ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * cdZ alpha n ^ 2)) *
    cdZ alpha n * Real.sin (cdZ alpha n * f)) * Real.exp (-cdLambda eps alpha n * N)
/-- Definitional equality for `cdExactPDF`. -/
lemma cdExactPDF_def (eps alpha : ℝ) : cdExactPDF eps alpha = fun N f ↦ (1 / eps) *
    Real.exp (alpha / 2 * f) * ∑' n : ℕ, (((alpha ^ 2 + 4 * cdZ alpha n ^ 2) /
      (alpha ^ 2 + 2 * alpha + 4 * cdZ alpha n ^ 2)) * cdZ alpha n * Real.sin (cdZ alpha n * f)) *
      Real.exp (-cdLambda eps alpha n * N) := by ext N f; rw [cdExactPDF]
/-- Pointwise evaluation of `cdExactPDF`. -/
@[simp] lemma cdExactPDF_apply (eps alpha N f : ℝ) : cdExactPDF eps alpha N f = (1 / eps) *
    Real.exp (alpha / 2 * f) * ∑' n : ℕ, (((alpha ^ 2 + 4 * cdZ alpha n ^ 2) /
      (alpha ^ 2 + 2 * alpha + 4 * cdZ alpha n ^ 2)) * cdZ alpha n * Real.sin (cdZ alpha n * f)) *
      Real.exp (-cdLambda eps alpha n * N) := by rw [cdExactPDF]

private lemma deriv_weight_mul_cdPsi_zero (w0 A alpha Z : ℝ) :
    deriv (fun u ↦ (w0 * Real.exp (-alpha * u)) * cdPsi A alpha Z u) 0 = w0 * (A * Z) := by
  rw [show (fun u ↦ (w0 * Real.exp (-alpha * u)) * cdPsi A alpha Z u) =
      fun u ↦ w0 * cdPsi A (-alpha) Z u by
    ext u; rw [cdPsi_apply, cdPsi_apply]; linear_combination (w0 * A * Real.sin (Z * u)) *
      (by rw [← Real.exp_add]; congr 1; ring :
        Real.exp (-alpha * u) * Real.exp (alpha / 2 * u) = Real.exp (-alpha / 2 * u)),
    deriv_const_mul_field, deriv_cdPsi_zero]

/-- Term-by-term identification of `spectralCoeffDimless` with `cdExactPDF`
(`eq:PDF_N_f_CD_Gen`). -/
theorem cdExactPDF_term_eq_spectralPDF_term {w0 deltaPhi eps alpha : ℝ} (hw0 : 0 < w0)
    (hdelta : 0 < deltaPhi) (heps : eps ≠ 0) (halpha : 0 < alpha) (n : ℕ) (N f : ℝ) :
    spectralCoeffDimless (deltaPhi ^ 2 / (2 * eps)) deltaPhi
        (fun u ↦ w0 * Real.exp (-alpha * u))
        (cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha n)) alpha (cdZ alpha n)) *
      cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha n)) alpha (cdZ alpha n) f *
        Real.exp (-cdLambda eps alpha n * N) = (1 / eps) * Real.exp (alpha / 2 * f) *
      ((((alpha ^ 2 + 4 * cdZ alpha n ^ 2) / (alpha ^ 2 + 2 * alpha + 4 * cdZ alpha n ^ 2)) *
        cdZ alpha n * Real.sin (cdZ alpha n * f)) * Real.exp (-cdLambda eps alpha n * N)) := by
  let Z := cdZ alpha n; let A := cdAn w0 deltaPhi alpha Z
  rw [spectralCoeffDimless_apply, deriv_weight_mul_cdPsi_zero, cdPsi_apply,
    show (deltaPhi ^ 2 / (2 * eps) / deltaPhi) * (w0 * (A * Z)) *
        (A * Real.exp (alpha / 2 * f) * Real.sin (Z * f)) * Real.exp (-cdLambda eps alpha n * N) =
      A ^ 2 * ((deltaPhi ^ 2 / (2 * eps) / deltaPhi) * w0 * Z * Real.exp (alpha / 2 * f) *
        Real.sin (Z * f) * Real.exp (-cdLambda eps alpha n * N)) by ring,
    cdAn_sq hw0 hdelta halpha.le (cdZ_pos halpha n).ne']
  field_simp [hw0.ne', hdelta.ne', heps]
  dsimp only [Z]

/-- Exact equality between dimensionless `spectralPDF` and `cdExactPDF` (`eq:PDF_N_f_CD_Gen`). -/
theorem cdExactPDF_eq_spectralPDF {w0 deltaPhi eps alpha : ℝ} (hw0 : 0 < w0)
    (hdelta : 0 < deltaPhi) (heps : eps ≠ 0) (halpha : 0 < alpha) (N f : ℝ) :
    spectralPDF (fun n ↦ spectralCoeffDimless (deltaPhi ^ 2 / (2 * eps)) deltaPhi
        (fun u ↦ w0 * Real.exp (-alpha * u))
        (cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha n)) alpha (cdZ alpha n)))
      (fun n ↦ cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha n)) alpha (cdZ alpha n))
      (cdLambda eps alpha) N f = cdExactPDF eps alpha N f := by
  rw [spectralPDF_apply, cdExactPDF_apply, ← tsum_mul_left]
  exact tsum_congr fun n ↦ cdExactPDF_term_eq_spectralPDF_term hw0 hdelta heps halpha n N f

/-- Normalization sum term equivalence for $\mathcal{B}$ (`eq:To_B_f1`). -/
theorem cdToB_summand_eq (w0 deltaPhi : ℝ) {eps : ℝ} (heps : eps ≠ 0) (alpha : ℝ) (m : ℕ)
    (f : ℝ) : (deriv (fun u ↦ (w0 * Real.exp (-alpha * u)) *
        cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha m)) alpha (cdZ alpha m) u) 0 /
        cdLambda eps alpha m) * cdPsi (cdAn w0 deltaPhi alpha (cdZ alpha m)) alpha (cdZ alpha m) f =
      8 * eps * w0 * Real.exp (alpha / 2 * f) * (cdZ alpha m *
        cdAn w0 deltaPhi alpha (cdZ alpha m) ^ 2 * Real.sin (cdZ alpha m * f) /
        (alpha ^ 2 + 4 * cdZ alpha m ^ 2)) := by
  rw [deriv_weight_mul_cdPsi_zero, cdPsi_apply, cdLambda_apply,
    show alpha ^ 2 + 4 * cdZ alpha m ^ 2 = 4 * (cdZ alpha m ^ 2 + (alpha / 2) ^ 2) by ring]
  by_cases hsum : cdZ alpha m ^ 2 + (alpha / 2) ^ 2 = 0
  · simp only [sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (sq_nonneg _)).mp hsum).1, mul_zero, zero_mul, zero_div]
  · field_simp [heps, hsum]; ring

/-- Classical e-folds $N_{\mathrm{cl}}(f) = (2\varepsilon / \alpha) f$ (`eq:N_cl_CD`). -/
noncomputable def cdClassicalEfolds (eps alpha f : ℝ) : ℝ := (2 * eps / alpha) * f
/-- Definitional equality for `cdClassicalEfolds`. -/
lemma cdClassicalEfolds_def (eps alpha : ℝ) :
    cdClassicalEfolds eps alpha = fun f ↦ (2 * eps / alpha) * f := by
  ext f; rw [cdClassicalEfolds]
/-- Pointwise evaluation of `cdClassicalEfolds`. -/
@[simp] lemma cdClassicalEfolds_apply (eps alpha f : ℝ) :
    cdClassicalEfolds eps alpha f = (2 * eps / alpha) * f := by rw [cdClassicalEfolds]
/-- Agreement of `cdClassicalEfolds` with `classicalEfolds` (`eq:N_cl_CD`). -/
theorem cdClassicalEfolds_eq_classicalEfolds (deltaPhi Sigma0 alpha phiA f : ℝ) :
    cdClassicalEfolds (dimlessEpsilon deltaPhi Sigma0) alpha f = classicalEfolds
      (fun _ ↦ -(Sigma0 * alpha / (2 * deltaPhi))) (phiA + f * deltaPhi) phiA := by
  rw [cdClassicalEfolds_apply, dimlessEpsilon_apply, classicalEfolds_const]
  by_cases hd : deltaPhi = 0; · simp [hd]
  by_cases hS : Sigma0 = 0; · simp [hS]
  by_cases ha : alpha = 0; · simp [ha]
  field_simp [hd, hS, ha]; ring

private lemma hasDerivAt_neg_mul_one_sub (alpha f : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -alpha * (1 - t)) alpha f :=
  (((hasDerivAt_const f (1 : ℝ)).sub (hasDerivAt_id f)).const_mul (-alpha)).congr_deriv (by ring)

/-- Exact mean e-folds solving $(2\varepsilon)^{-1}(M'' - \alpha M') = -1$ with mixed BCs. -/
noncomputable def cdMeanNClosed (eps alpha f : ℝ) : ℝ :=
  (2 * eps / alpha) * (f - (Real.exp (-alpha * (1 - f)) - Real.exp (-alpha)) / alpha)
/-- Definitional equality for `cdMeanNClosed`. -/
lemma cdMeanNClosed_def (eps alpha : ℝ) : cdMeanNClosed eps alpha = fun f ↦ (2 * eps / alpha) *
    (f - (Real.exp (-alpha * (1 - f)) - Real.exp (-alpha)) / alpha) := by
  ext f; rw [cdMeanNClosed]
/-- Pointwise evaluation of `cdMeanNClosed`. -/
@[simp] lemma cdMeanNClosed_apply (eps alpha f : ℝ) : cdMeanNClosed eps alpha f =
    (2 * eps / alpha) * (f - (Real.exp (-alpha * (1 - f)) - Real.exp (-alpha)) / alpha) := by
  rw [cdMeanNClosed]
/-- Boundary value `cdMeanNClosed eps alpha 0 = 0`. -/
lemma cdMeanNClosed_zero (eps alpha : ℝ) : cdMeanNClosed eps alpha 0 = 0 := by simp
/-- Smoothness of `cdMeanNClosed eps alpha`. -/
theorem contDiff_cdMeanNClosed (n : WithTop ℕ∞) (eps alpha : ℝ) :
    ContDiff ℝ n (cdMeanNClosed eps alpha) := by
  rw [cdMeanNClosed_def]; exact contDiff_const.mul (contDiff_id.sub (((Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))).sub contDiff_const).div_const alpha))
/-- First derivative of `cdMeanNClosed eps alpha` for $\alpha \neq 0$. -/
theorem hasDerivAt_cdMeanNClosed (eps : ℝ) {alpha : ℝ} (halpha : alpha ≠ 0) (f : ℝ) :
    HasDerivAt (cdMeanNClosed eps alpha)
      ((2 * eps / alpha) * (1 - Real.exp (-alpha * (1 - f)))) f :=
  (((((hasDerivAt_id f).sub (((hasDerivAt_neg_mul_one_sub alpha f).exp.sub_const
    (Real.exp (-alpha))).div_const alpha)).const_mul (2 * eps / alpha)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (cdMeanNClosed_apply eps alpha t).symm)).congr_deriv
    (by field_simp [halpha]))
/-- ODE satisfied by `cdMeanNClosed`: $\frac{1}{2\varepsilon}(M'' - \alpha M') = -1$. -/
theorem cdMeanNClosed_ode {eps alpha : ℝ} (heps : eps ≠ 0) (halpha : alpha ≠ 0) (f : ℝ) :
    (1 / (2 * eps)) * (deriv (deriv (cdMeanNClosed eps alpha)) f -
      alpha * deriv (cdMeanNClosed eps alpha) f) = -1 := by
  have hdd : HasDerivAt (deriv (cdMeanNClosed eps alpha))
      (-2 * eps * Real.exp (-alpha * (1 - f))) f :=
    ((((hasDerivAt_const f (1 : ℝ)).sub (hasDerivAt_neg_mul_one_sub alpha f).exp).const_mul
      (2 * eps / alpha)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (hasDerivAt_cdMeanNClosed eps halpha t).deriv)).congr_deriv (by field_simp [halpha]; ring)
  rw [hdd.deriv, (hasDerivAt_cdMeanNClosed eps halpha f).deriv]; field_simp [heps, halpha]; ring
/-- `cdMeanNClosed` satisfies the mixed Dirichlet–Neumann boundary conditions on $[0, 1]$. -/
theorem cdMeanNClosed_mixedBC (eps alpha : ℝ) : mixedBC 0 1 (cdMeanNClosed eps alpha) := by
  rw [mixedBC_iff]; refine ⟨cdMeanNClosed_zero eps alpha, ?_⟩
  by_cases ha : alpha = 0
  · subst ha; rw [show cdMeanNClosed eps 0 = fun _ ↦ 0 by ext f; simp, deriv_const']
  · rw [(hasDerivAt_cdMeanNClosed eps ha 1).deriv]; simp

/-- Weighted Sturm–Liouville inner product of $1$ against `cdPsi A alpha (cdZ alpha n)`. -/
theorem cdOne_slInnerProduct_psi (w0 A : ℝ) {eps alpha : ℝ} (heps : eps ≠ 0)
    (halpha : 0 < alpha) (n : ℕ) : slInnerProduct (fun f ↦ w0 * Real.exp (-alpha * f))
      (fun _ ↦ 1) (cdPsi A alpha (cdZ alpha n)) 0 1 =
      w0 * deriv (cdPsi A alpha (cdZ alpha n)) 0 / (2 * eps * cdLambda eps alpha n) := by
  have hw := slInnerProduct_adjointFPEOp_sub w0
    (continuous_const : Continuous fun _ : ℝ ↦ -(alpha / 2)) continuous_const
    (fun _ ↦ one_pos) 0 1 (contDiff_const : ContDiff ℝ 2 (fun _ ↦ (1 : ℝ)))
    (contDiff_cdPsi 2 A alpha (cdZ alpha n))
  rw [slInnerProduct_adjointFPEOp_cdPsi w0 A heps alpha n _,
    show slInnerProduct (slWeightGeneral w0 (fun _ ↦ -(alpha / 2)) (fun _ ↦ 1) 0)
      (adjointFPEOp (fun _ ↦ -(alpha / 2)) (fun _ ↦ 1) (fun _ ↦ 1))
      (cdPsi A alpha (cdZ alpha n)) 0 1 = 0 by
        rw [slInnerProduct_apply]; simp [adjointFPEOp_apply],
    sub_zero, ← cdWeight_eq_slWeightGeneral,
    ((mixedBC_iff 0 1 _).mp (cdPsi_mixedBC halpha A n)).2] at hw
  simp only [mul_zero, Real.exp_zero, mul_one, zero_mul, sub_zero, zero_sub,
    deriv_const', sub_self] at hw
  exact (eq_div_iff (two_mul_eps_cdLambda_ne_zero heps halpha n)).mpr
    (by linear_combination -2 * hw)

/-- Weighted inner product of `cdMeanNClosed` against `cdPsi A alpha (cdZ alpha n)`. -/
theorem cdMeanNClosed_slInnerProduct_psi (w0 A : ℝ) {eps alpha : ℝ} (heps : eps ≠ 0)
    (halpha : 0 < alpha) (n : ℕ) : slInnerProduct (fun f ↦ w0 * Real.exp (-alpha * f))
      (cdMeanNClosed eps alpha) (cdPsi A alpha (cdZ alpha n)) 0 1 =
      w0 * deriv (cdPsi A alpha (cdZ alpha n)) 0 / (2 * eps * cdLambda eps alpha n ^ 2) := by
  have hsa := slInnerProduct_adjointFPEOp_selfAdjoint w0
    (continuous_const : Continuous fun _ : ℝ ↦ -(alpha / 2)) continuous_const
    (fun _ ↦ one_pos) 0 1 (contDiff_cdMeanNClosed 2 eps alpha)
    (contDiff_cdPsi 2 A alpha (cdZ alpha n)) (cdMeanNClosed_mixedBC eps alpha)
    (cdPsi_mixedBC halpha A n)
  have hRHS : slInnerProduct (slWeightGeneral w0 (fun _ ↦ -(alpha / 2)) (fun _ ↦ 1) 0)
      (adjointFPEOp (fun _ ↦ -(alpha / 2)) (fun _ ↦ 1) (cdMeanNClosed eps alpha))
      (cdPsi A alpha (cdZ alpha n)) 0 1 = -eps * slInnerProduct
        (fun f ↦ w0 * Real.exp (-alpha * f)) (fun _ ↦ 1) (cdPsi A alpha (cdZ alpha n)) 0 1 := by
    rw [slInnerProduct_apply, slInnerProduct_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun f _ ↦ by
      have hode := cdMeanNClosed_ode heps halpha.ne' f
      rw [adjointFPEOp_apply, ← cdWeight_eq_slWeightGeneral]; field_simp [heps] at hode
      linear_combination (cdPsi A alpha (cdZ alpha n) f * (w0 * Real.exp (-alpha * f))) * hode / 2
  rw [slInnerProduct_adjointFPEOp_cdPsi w0 A heps alpha n _, hRHS,
    cdOne_slInnerProduct_psi w0 A heps halpha n] at hsa
  have hlam : cdLambda eps alpha n ≠ 0 :=
    fun hl ↦ two_mul_eps_cdLambda_ne_zero heps halpha n (by rw [hl, mul_zero])
  have heq := congrArg (· / -(eps * cdLambda eps alpha n)) hsa
  rw [mul_div_cancel_left₀ _ (neg_ne_zero.mpr (mul_ne_zero heps hlam))] at heq
  rw [heq]; field_simp [heps, hlam]

/-- Normalized Fourier coefficient of `cdMeanNClosed` equals $c_n / \Lambda_n^2$ (`eq:N_avg_f`). -/
theorem cdMeanN_coeff (w0 A : ℝ) {deltaPhi eps alpha : ℝ} (hdelta : deltaPhi ≠ 0)
    (heps : eps ≠ 0) (halpha : 0 < alpha) (n : ℕ) :
    deltaPhi * slInnerProduct (fun f ↦ w0 * Real.exp (-alpha * f))
        (cdMeanNClosed eps alpha) (cdPsi A alpha (cdZ alpha n)) 0 1 =
      spectralCoeffDimless (deltaPhi ^ 2 / (2 * eps)) deltaPhi
          (fun f ↦ w0 * Real.exp (-alpha * f)) (cdPsi A alpha (cdZ alpha n)) /
        cdLambda eps alpha n ^ 2 := by
  rw [cdMeanNClosed_slInnerProduct_psi w0 A heps halpha n, spectralCoeffDimless_apply,
    deriv_weight_mul_cdPsi_zero, deriv_cdPsi_zero]; field_simp [hdelta, heps]

/-- Non-vacuity witness for positive constant-drift parameters, roots, and spectrum. -/
theorem nonvacuity_constant_drift_spectrum : ∃ w0 deltaPhi eps alpha : ℝ,
    0 < w0 ∧ 0 < deltaPhi ∧ 0 < eps ∧ 0 < alpha ∧
    (∀ n : ℕ, cdXi alpha n ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧
      Real.tan (cdZ alpha n) = -(2 / alpha) * cdZ alpha n ∧
      alpha ^ 2 / (8 * eps) < cdLambda eps alpha n) ∧
    (∀ f : ℝ, (1 / (2 * eps)) * (deriv (deriv (cdMeanNClosed eps alpha)) f -
      alpha * deriv (cdMeanNClosed eps alpha) f) = -1) ∧
    mixedBC 0 1 (cdMeanNClosed eps alpha) :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos,
    fun n ↦ ⟨cdXi_mem_Ioo one_pos n, cdZ_tan_eq one_pos n, cdLambda_gt one_pos one_pos n⟩,
    fun f ↦ cdMeanNClosed_ode one_ne_zero one_ne_zero f, cdMeanNClosed_mixedBC 1 1⟩

end NormalizationAndPDF
end
end Papers.arxiv_2606_00176
