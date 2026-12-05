module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Y. Chitov, "Unwithered Majorana
   fermions in the bulk of a quantum chain", arXiv:2607.29615 (v1),
   https://arxiv.org/abs/2607.29615v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29615.GeneralBogoliubovLimits
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Disorder-Line Formulas, Thermodynamic Limits, and General Appendix A Integrals

This module formalizes the continuum thermodynamic limits, Lee–Yang field-reversal symmetries,
and Appendix A integral theorems of Gennady Y. Chitov, *"Unwithered Majorana fermions in the bulk
of a quantum chain"* (`arXiv:2607.29615v1`), proved under standard Lean axioms:
1. **Disorder-line & polarized scaling formulas**: McCoy's $m_x^2 = 2\gamma/(1+\gamma)$ identity on
   the disorder line, closed-form disorder-line and isotropic $m_z$ and $\mathcal{O}_{sc}^2$
   integrals (`\eqref{mzUni}`, `\eqref{OscUni}`, `\eqref{OzPlateau}`), and polarized
   $\mathcal{O}_z^2$ vanishing (`\eqref{OzAn}`).
2. **Thermodynamic Riemann-sum & Cauchy contour limits (`\eqref{GnF}`, `\eqref{Gn}`,
   `\eqref{mzUni}`, `\eqref{OscUni}`)**: convergence of the Bogoliubov ground-state Majorana
   bilinear, induced transverse magnetization, and superconductivity order parameter to their
   exact Fourier and Cauchy contour integrals for every gapped $(\gamma, h)$.
3. **Lee–Yang duality & general-$(\gamma, h)$ integral properties (`\eqref{InvTr}`, `\eqref{GzXY}`,
   `\eqref{GzInv}`, `\eqref{D+D-}`)**: exact root swap $\lambda_\pm(\gamma, -h) = -\lambda_\mp$,
   general symbol ratio and unit-circle inversion identities, general field-reversal Fourier duality
   $G_r = (-1)^{r-1} \tilde G_{-r}$, oddness $m_z(\gamma, -h) = -m_z(\gamma, h)$, continuity of
   $m_z(\gamma, h)$ and $\mathcal{O}_{sc}^2(\gamma, h)$ across $h = \pm 1$ for $\gamma \ne 0$, and
   non-vanishing $\mathcal{O}_{sc}^2(\gamma, h) \ne 0$ at criticality.

## Source correspondence

- `Bulk-Majorana-DL.tex` (`arXiv:2607.29615v1`): `\label{mx}`, `\label{D+D-}`.
-/

public section

namespace Papers.arxiv_2607_29615

open scoped InnerProductSpace
open QuantumInformation

section DisorderLineFormulas

/-- **Spontaneous Longitudinal Magnetization on the Disorder Line** (`\eqref{mx}`):
for $\gamma \in [0, 1]$ and $h = \sqrt{1 - \gamma^2}$,
$$m_x^2 = \frac{2}{1 + \gamma}\bigl[\gamma^2 (1 - h^2)\bigr]^{1/4}
  = \frac{2\gamma}{1 + \gamma}.$$ -/
theorem disorderLine_mcCoyMagnetizationSq {γ h : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hh : h = Real.sqrt (1 - γ ^ 2)) :
    (2 / (1 + γ)) * (γ ^ 2 * (1 - h ^ 2)) ^ ((1 : ℝ) / 4) = 2 * γ / (1 + γ) := by
  have h1γ : 0 ≤ 1 - γ ^ 2 := by nlinarith
  have hh_sq : h ^ 2 = 1 - γ ^ 2 := by rw [hh, Real.sq_sqrt h1γ]
  have hinner : γ ^ 2 * (1 - h ^ 2) = γ ^ (4 : ℕ) := by rw [hh_sq]; ring
  rw [hinner, ← Real.rpow_natCast γ 4, ← Real.rpow_mul hγ0]; norm_num; ring

private lemma disorderLine_denom_sqrt {γ h : ℝ} (hdl : γ ^ 2 + h ^ 2 = 1) (hh0 : 0 ≤ h)
    (hh1 : h < 1) (k : ℝ) :
    Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) = 1 + h * Real.cos k := by
  have hpos : 0 ≤ 1 + h * Real.cos k := by have := Real.neg_one_le_cos k; nlinarith
  have hsq : (h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2 = (1 + h * Real.cos k) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq k
    rw [show γ ^ 2 = 1 - h ^ 2 by linarith, show Real.sin k ^ 2 = 1 - Real.cos k ^ 2 by linarith]
    ring
  rw [hsq, Real.sqrt_sq hpos]

private lemma integral_inv_one_add_mul_cos {γ h : ℝ} (hdl : γ ^ 2 + h ^ 2 = 1)
    (hγ : 0 ≤ γ) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    (1 / (2 * Real.pi)) * ∫ k in (-Real.pi)..Real.pi, 1 / (1 + h * Real.cos k) = 1 / γ := by
  have hγ_pos : 0 < γ := by
    by_contra hle; push Not at hle; have hγ0 : γ = 0 := le_antisymm hle hγ; nlinarith
  have h1γ : 0 < 1 + γ := by linarith
  have h1γ_ne : 1 + γ ≠ 0 := h1γ.ne'
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = h / (1 + γ) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα_def ▸ div_nonneg hh0 h1γ.le
  have hα1 : α < 1 := hα_def ▸ (div_lt_one h1γ).mpr (by linarith)
  have hα_abs : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have h1α_pos : 0 < 1 - α ^ 2 := by nlinarith
  have h1α_ne : (1 - (α : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1α_pos.ne'
  have hα_sq : 1 + α ^ 2 = 2 / (1 + γ) := by rw [hα_def]; field_simp [h1γ_ne]; nlinarith
  have hα_sub : 1 - α ^ 2 = 2 * γ / (1 + γ) := by rw [hα_def]; field_simp [h1γ_ne]; nlinarith
  have hα_h : 2 * α / (1 + α ^ 2) = h := by rw [hα_sq, hα_def]; field_simp [h1γ_ne]
  have hα_γ : (1 - α ^ 2) / (1 + α ^ 2) = γ := by rw [hα_sub, hα_sq]; field_simp [h1γ_ne]
  have hpoint : ∀ k : ℝ,
      γ / (1 + h * Real.cos k) =
        (((2 : ℂ) / (1 - (α : ℂ) ^ 2)) *
            (Complex.exp (Complex.I * (k : ℂ) * ((1 : ℤ) : ℂ)) *
              disorderLineGeneratingSymbol (α : ℂ) (Complex.exp (Complex.I * (k : ℂ))) -
            (α : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((1 : ℤ) : ℂ))) - 1).re := by
    intro k
    have hdenom_ne : 1 + h * Real.cos k ≠ 0 := by have := Real.neg_one_le_cos k; nlinarith
    have hpoisson_pos : 0 < 1 + 2 * α * Real.cos k + α ^ 2 := by
      have := Real.neg_one_le_cos k; nlinarith [sq_nonneg (1 - α)]
    have hlhs : γ / (1 + h * Real.cos k) =
        (1 - α ^ 2) / (1 + 2 * α * Real.cos k + α ^ 2) := by
      rw [← hα_γ, ← hα_h]
      have hd1 : 1 + α ^ 2 ≠ 0 := by positivity
      have hd2 : 1 + 2 * α * Real.cos k + α ^ 2 ≠ 0 := hpoisson_pos.ne'
      field_simp [hd1, hd2]; ring
    rw [hlhs, disorderLineGeneratingSymbol_def]
    obtain ⟨z, hz_def⟩ : ∃ z : ℂ, z = Complex.exp (Complex.I * (k : ℂ)) := ⟨_, rfl⟩
    have hz_norm : ‖z‖ = 1 := hz_def ▸ Complex.norm_exp_I_mul_ofReal k
    have hz_ne : z ≠ 0 := hz_def ▸ Complex.exp_ne_zero _
    have hzc_ne : z + (α : ℂ) ≠ 0 := fun heq ↦ by
      have hnorm : ‖z‖ = ‖-(α : ℂ)‖ := by rw [eq_neg_of_add_eq_zero_left heq]
      rw [hz_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hnorm; linarith
    have h1_eq : Complex.exp (Complex.I * (k : ℂ) * ((1 : ℤ) : ℂ)) = z := by rw [hz_def]; simp
    rw [h1_eq, ← hz_def]
    have hrat : (2 : ℂ) / (1 - (α : ℂ) ^ 2) * (z * ((1 + z * (α : ℂ)) / (z + (α : ℂ))) -
        (α : ℂ) * z) - 1 =
        ((z - (α : ℂ)) * (z⁻¹ + (α : ℂ))) / ((Complex.normSq (z + (α : ℂ)) : ℝ) : ℂ) := by
      have hconj : starRingEnd ℂ (z + (α : ℂ)) = z⁻¹ + (α : ℂ) := by
        rw [hz_def, map_add, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_I,
          Complex.conj_ofReal, ← Complex.exp_neg]; congr 2; ring
      have hconj_ne : z⁻¹ + (α : ℂ) ≠ 0 := by rw [← hconj]; exact star_ne_zero.mpr hzc_ne
      rw [Complex.normSq_eq_conj_mul_self, hconj,
        show (z - (α : ℂ)) * (z⁻¹ + (α : ℂ)) / ((z⁻¹ + (α : ℂ)) * (z + (α : ℂ))) =
          (z - (α : ℂ)) / (z + (α : ℂ)) by
            rw [mul_comm (z - (α : ℂ)), mul_div_mul_left _ _ hconj_ne]]
      field_simp [h1α_ne, hzc_ne]; ring
    rw [hrat, Complex.div_ofReal_re]
    have hz_re : z.re = Real.cos k := by
      rw [hz_def, show Complex.I * (k : ℂ) = (k : ℂ) * Complex.I by ring, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re]
    have hz_im : z.im = Real.sin k := by
      rw [hz_def, show Complex.I * (k : ℂ) = (k : ℂ) * Complex.I by ring, Complex.exp_mul_I]
      simp [Complex.sin_ofReal_re]
    have hzinv_re : (z⁻¹).re = Real.cos k := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq, hz_norm, one_pow, div_one, hz_re]
    have hzinv_im : (z⁻¹).im = -Real.sin k := by
      rw [Complex.inv_im, Complex.normSq_eq_norm_sq, hz_norm, one_pow, div_one, hz_im]
    have hsc := Real.sin_sq_add_cos_sq k
    congr 1
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, hz_re, hz_im, hzinv_re, hzinv_im]; nlinarith
    · rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, hz_re, hz_im]
      nlinarith
  have hcont_sym : Continuous fun k : ℝ ↦
      disorderLineGeneratingSymbol (α : ℂ) (Complex.exp (Complex.I * (k : ℂ))) := by
    rw [funext fun k ↦ disorderLineGeneratingSymbol_def (α : ℂ) _]
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun k heq ↦ ?_
    have hnorm : ‖Complex.exp (Complex.I * (k : ℂ))‖ = ‖-(α : ℂ)‖ := by
      rw [eq_neg_of_add_eq_zero_left heq]
    rw [Complex.norm_exp_I_mul_ofReal, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hnorm
    linarith
  have hint_c : IntervalIntegrable (fun k : ℝ ↦
      ((2 : ℂ) / (1 - (α : ℂ) ^ 2)) *
        (Complex.exp (Complex.I * (k : ℂ) * ((1 : ℤ) : ℂ)) *
          disorderLineGeneratingSymbol (α : ℂ) (Complex.exp (Complex.I * (k : ℂ))) -
        (α : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((1 : ℤ) : ℂ))) - 1)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint_c
  simp only [Complex.reCLM_apply] at hcomm
  have hf1 := fourierIntegral_disorderLineGeneratingSymbol hα_abs 1
  simp only [one_ne_zero, ↓reduceIte, zero_lt_one, Int.toNat_one, Nat.sub_self, pow_zero,
    one_mul, mul_one] at hf1
  have hint_gen : ∫ k in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (k : ℂ) * ((1 : ℤ) : ℂ)) *
        disorderLineGeneratingSymbol (α : ℂ) (Complex.exp (Complex.I * (k : ℂ))) =
      (2 * Real.pi : ℂ) * (1 - (α : ℂ) ^ 2) := by
    have h1 := congr_arg (fun w : ℂ ↦ (2 * Real.pi : ℂ) * w) hf1
    have hpi_ne_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcancel : (2 * Real.pi : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 := by
      push_cast; field_simp [hpi_ne_c]
    rwa [← mul_assoc, hcancel, one_mul] at h1
  have hint_total : ∫ k in (-Real.pi)..Real.pi, γ / (1 + h * Real.cos k) = 2 * Real.pi := by
    simp_rw [hpoint]
    rw [hcomm, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hint_gen,
      show ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * ((1 : ℤ) : ℂ)) = 0 by
        simpa using integral_cexp_int_mul 1,
      mul_zero, sub_zero, Complex.real_smul,
      show (2 : ℂ) / (1 - (α : ℂ) ^ 2) * ((2 * Real.pi : ℂ) * (1 - (α : ℂ) ^ 2)) =
        (4 * Real.pi : ℂ) by field_simp [h1α_ne]; ring]
    push_cast; simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; ring
  rw [show (fun k : ℝ ↦ γ / (1 + h * Real.cos k)) =
    (fun k : ℝ ↦ γ * (1 / (1 + h * Real.cos k))) from funext fun k ↦ div_eq_mul_one_div _ _,
    intervalIntegral.integral_const_mul] at hint_total
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero; have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  field_simp [hpi_ne, hγ_ne] at hint_total ⊢; linarith

private lemma integral_cos_comb_inv_one_add_mul_cos {γ h c₀ c₁ c₂ : ℝ} (hdl : γ ^ 2 + h ^ 2 = 1)
    (hγ : 0 ≤ γ) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    (1 / (2 * Real.pi)) *
        ∫ k in (-Real.pi)..Real.pi,
          (c₀ + c₁ * Real.cos k + c₂ * (1 / (1 + h * Real.cos k))) =
      c₀ + c₂ / γ := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ c₀) MeasureTheory.volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun k : ℝ ↦ c₁ * Real.cos k)
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun k : ℝ ↦ c₁ * Real.cos k).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun k : ℝ ↦ c₂ * (1 / (1 + h * Real.cos k)))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (Continuous.mul continuous_const (Continuous.div₀ continuous_const
      (by fun_prop) (fun k ↦ by have := Real.neg_one_le_cos k; nlinarith))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul,
    show ∫ k in (-Real.pi)..Real.pi, Real.cos k = 0 by simp, mul_zero, add_zero, mul_add,
    show (1 / (2 * Real.pi)) * ((Real.pi - -Real.pi) * c₀) = c₀ by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi_ne]; ring,
    ← mul_assoc, mul_comm (1 / (2 * Real.pi)) c₂, mul_assoc,
    integral_inv_one_add_mul_cos hdl hγ hh0 hh1]; ring

/-- **Induced Transverse Magnetization on the Disorder Line** (`\eqref{mzUni}`):
for $\gamma^2 + h^2 = 1$ with $0 \le \gamma$ and $0 \le h < 1$,
$$m_z = \frac{1}{2\pi}\int_{-\pi}^{\pi}
  \frac{h + \cos k}{\sqrt{(h + \cos k)^2 + \gamma^2 \sin^2 k}}\,dk = \frac{h}{1 + \gamma}.$$ -/
theorem disorderLine_inducedMagnetization_integral {γ h : ℝ} (hdl : γ ^ 2 + h ^ 2 = 1)
    (hγ : 0 ≤ γ) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    (1 / (2 * Real.pi)) *
        ∫ k in (-Real.pi)..Real.pi,
          (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) =
      h / (1 + γ) := by
  have hγ_pos : 0 < γ := by
    by_contra hle; push Not at hle; have hγ0 : γ = 0 := le_antisymm hle hγ; nlinarith
  simp_rw [disorderLine_denom_sqrt hdl hh0 hh1]
  by_cases hh_zero : h = 0
  · subst hh_zero
    rw [show (fun k : ℝ ↦ (0 + Real.cos k) / (1 + 0 * Real.cos k)) = Real.cos from
      funext fun k ↦ by simp, zero_div]
    simp
  · have hsplit : ∀ k : ℝ,
        (h + Real.cos k) / (1 + h * Real.cos k) =
          (1 / h) + 0 * Real.cos k + (-γ ^ 2 / h) * (1 / (1 + h * Real.cos k)) := fun k ↦ by
      have hd : 1 + h * Real.cos k ≠ 0 := by have := Real.neg_one_le_cos k; nlinarith
      field_simp [hh_zero, hd]; nlinarith
    simp_rw [hsplit, integral_cos_comb_inv_one_add_mul_cos hdl hγ hh0 hh1]
    have h1γ_ne : 1 + γ ≠ 0 := by linarith
    field_simp [hγ_pos.ne', hh_zero, h1γ_ne]; nlinarith

/-- **Superconductivity Parameter on the Disorder Line** (`\eqref{OscUni}`):
for $\gamma^2 + h^2 = 1$ with $0 \le \gamma$ and $0 \le h < 1$,
$$\mathcal{O}_{sc}^2 = \frac{\gamma}{\pi}\int_0^\pi
  \frac{\sin^2 k}{\sqrt{(h + \cos k)^2 + \gamma^2 \sin^2 k}}\,dk = \frac{\gamma}{1 + \gamma}.$$ -/
theorem disorderLine_superconductivityOrderSq_integral {γ h : ℝ} (hdl : γ ^ 2 + h ^ 2 = 1)
    (hγ : 0 ≤ γ) (hh0 : 0 ≤ h) (hh1 : h < 1) :
    (γ / Real.pi) *
        ∫ k in (0 : ℝ)..Real.pi,
          Real.sin k ^ 2 / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) =
      γ / (1 + γ) := by
  have hγ_pos : 0 < γ := by
    by_contra hle; push Not at hle; have hγ0 : γ = 0 := le_antisymm hle hγ; nlinarith
  simp_rw [disorderLine_denom_sqrt hdl hh0 hh1]
  have hcont_f : Continuous fun k : ℝ ↦ Real.sin k ^ 2 / (1 + h * Real.cos k) :=
    Continuous.div₀ (by fun_prop) (by fun_prop)
      (fun k ↦ by have := Real.neg_one_le_cos k; nlinarith)
  have heven : ∫ k in (-Real.pi)..Real.pi, Real.sin k ^ 2 / (1 + h * Real.cos k) =
      2 * ∫ k in (0 : ℝ)..Real.pi, Real.sin k ^ 2 / (1 + h * Real.cos k) := by
    have hsymm := intervalIntegral.integral_comp_neg
      (fun k : ℝ ↦ Real.sin k ^ 2 / (1 + h * Real.cos k)) (a := -Real.pi) (b := 0)
    simp only [Real.sin_neg, neg_sq, Real.cos_neg, neg_neg, neg_zero] at hsymm
    have h1 : IntervalIntegrable _ MeasureTheory.volume (-Real.pi) 0 :=
      hcont_f.intervalIntegrable _ _
    have h2 : IntervalIntegrable _ MeasureTheory.volume 0 Real.pi :=
      hcont_f.intervalIntegrable _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2; linarith
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hh_zero : h = 0
  · subst hh_zero; have hγ1 : γ = 1 := by nlinarith
    subst hγ1; simp only [zero_mul, add_zero, div_one] at heven ⊢
    have hsin_sq : ∀ k : ℝ, Real.sin k ^ 2 = (1 - Real.cos (((2 : ℤ) : ℝ) * k)) / 2 := fun k ↦ by
      have hsc := Real.sin_sq_add_cos_sq k
      have hcos2 : Real.cos (2 * k) = 2 * Real.cos k ^ 2 - 1 := by
        simpa [two_mul] using Real.cos_two_mul k
      push_cast; linarith
    have hcos : ∫ k in (-Real.pi)..Real.pi, Real.cos (((2 : ℤ) : ℝ) * k) = 0 := by
      rw [integral_cos_int_mul_symm 2]; simp
    have hfull : ∫ k in (-Real.pi)..Real.pi, Real.sin k ^ 2 = Real.pi := by
      simp_rw [hsin_sq]; rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, smul_eq_mul, hcos]; ring
    have hhalf : ∫ k in (0 : ℝ)..Real.pi, Real.sin k ^ 2 = Real.pi / 2 := by linarith
    rw [hhalf]; field_simp [hpi_ne]; ring
  · have hsplit : ∀ k : ℝ, Real.sin k ^ 2 / (1 + h * Real.cos k) =
        (1 / h ^ 2) + (-1 / h) * Real.cos k +
          (-γ ^ 2 / h ^ 2) * (1 / (1 + h * Real.cos k)) := fun k ↦ by
      have hd : 1 + h * Real.cos k ≠ 0 := by have := Real.neg_one_le_cos k; nlinarith
      have hsc := Real.sin_sq_add_cos_sq k; field_simp [hh_zero, hd]; nlinarith
    have hint_symm : (1 / (2 * Real.pi)) *
        ∫ k in (-Real.pi)..Real.pi, Real.sin k ^ 2 / (1 + h * Real.cos k) = 1 / (1 + γ) := by
      simp_rw [hsplit, integral_cos_comb_inv_one_add_mul_cos hdl hγ hh0 hh1]
      have h1γ_ne : 1 + γ ≠ 0 := by linarith
      field_simp [hγ_pos.ne', hh_zero, h1γ_ne]; nlinarith
    rw [heven] at hint_symm
    have hmul : (γ / Real.pi) * ∫ k in (0 : ℝ)..Real.pi, Real.sin k ^ 2 / (1 + h * Real.cos k) =
        γ * ((1 / (2 * Real.pi)) *
          (2 * ∫ k in (0 : ℝ)..Real.pi, Real.sin k ^ 2 / (1 + h * Real.cos k))) := by
      field_simp [hpi_ne]
    rw [hmul, hint_symm]; ring

/-- **Isotropic Plateau of Induced Magnetization ($h > 1$, $\gamma = 0$)** (`\eqref{OzPlateau}`):
$$m_z = \frac{1}{2\pi}\int_{-\pi}^{\pi} \frac{h + \cos k}{\sqrt{(h + \cos k)^2}}\,dk = 1.$$ -/
theorem isotropic_inducedMagnetization_integral_pos {h : ℝ} (hh : 1 < h) :
    (1 / (2 * Real.pi)) *
        ∫ k in (-Real.pi)..Real.pi, (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2) = 1 := by
  have hint : ∀ k : ℝ, (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2) = 1 := fun k ↦ by
    have hpos : 0 < h + Real.cos k := by linarith [Real.neg_one_le_cos k]
    rw [Real.sqrt_sq hpos.le, div_self hpos.ne']
  simp_rw [hint]; rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi_ne]; ring

/-- **Isotropic Plateau of Induced Magnetization ($h < -1$, $\gamma = 0$)** (`\eqref{OzPlateau}`):
$$m_z = \frac{1}{2\pi}\int_{-\pi}^{\pi} \frac{h + \cos k}{\sqrt{(h + \cos k)^2}}\,dk = -1.$$ -/
theorem isotropic_inducedMagnetization_integral_neg {h : ℝ} (hh : h < -1) :
    (1 / (2 * Real.pi)) *
        ∫ k in (-Real.pi)..Real.pi, (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2) = -1 := by
  have hint : ∀ k : ℝ, (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2) = -1 := fun k ↦ by
    have hneg : h + Real.cos k < 0 := by linarith [Real.cos_le_one k]
    rw [← neg_sq, Real.sqrt_sq (by linarith), div_neg, div_self (by linarith)]
  simp_rw [hint]; rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi_ne]; ring

/-- **Polarized-Phase $z$-String Order Critical Scaling** (`\eqref{OzAn}`): for $\gamma \ne 0$,
$$\mathcal{O}_z^2(h) = \Bigl[\frac{h^2 - 1}{h^2 + \gamma^2 - 1}\Bigr]^{1/4} \longrightarrow 0
  \qquad (h \to 1^+).$$ -/
theorem zStringOrderSq_polarized_tendsto_zero {γ : ℝ} (hγ : γ ≠ 0) :
    Filter.Tendsto (fun h : ℝ ↦ ((h ^ 2 - 1) / (h ^ 2 + γ ^ 2 - 1)) ^ ((1 : ℝ) / 4))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hnum : Filter.Tendsto (fun h : ℝ ↦ h ^ 2 - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    convert ((by fun_prop : Continuous fun h : ℝ ↦ h ^ 2 - 1).tendsto 1).mono_left
      nhdsWithin_le_nhds using 2; norm_num
  have hden : Filter.Tendsto (fun h : ℝ ↦ h ^ 2 + γ ^ 2 - 1)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (γ ^ 2)) := by
    convert ((by fun_prop : Continuous fun h : ℝ ↦ h ^ 2 + γ ^ 2 - 1).tendsto 1).mono_left
      nhdsWithin_le_nhds using 2; ring
  have hdiv := hnum.div hden (pow_ne_zero 2 hγ)
  rw [zero_div] at hdiv; exact hdiv.rpow_const_nhds_zero (by norm_num)

end DisorderLineFormulas

section PrivateHelpers

private lemma intervalIntegral_add_pi_of_periodic {f : ℝ → ℂ}
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∫ k in (-Real.pi)..Real.pi, f (k + Real.pi) = ∫ k in (-Real.pi)..Real.pi, f k := by
  rw [intervalIntegral.integral_comp_add_right f Real.pi,
    show -Real.pi + Real.pi = 0 by ring, show Real.pi + Real.pi = 2 * Real.pi by ring]
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
    hf.intervalIntegral_add_eq 0 (-Real.pi)

private lemma ae_ne_zero_pi : ∀ᵐ k ∂MeasureTheory.volume, k ≠ (0 : ℝ) ∧ k ≠ Real.pi := by
  have h0 : ∀ᵐ k ∂MeasureTheory.volume, k ≠ (0 : ℝ) :=
    MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
  have hpi : ∀ᵐ k ∂MeasureTheory.volume, k ≠ Real.pi :=
    MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
  exact h0.and hpi

private lemma sin_ne_zero_of_mem_Ioc {k : ℝ} (hk : k ∈ Set.Ioc (-Real.pi) Real.pi)
    (hk0 : k ≠ 0) (hkpi : k ≠ Real.pi) : Real.sin k ≠ 0 := by
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have hs : 0 < Real.sin (-k) := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (neg_lt.mpr hk.1)
    rw [Real.sin_neg] at hs
    exact ne_of_lt (neg_pos.mp hs)
  · exact (hk0 rfl).elim
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos (lt_of_le_of_ne hk.2 hkpi)).ne'

private lemma inducedIntegrand_norm_le (γ h k : ℝ) :
    ‖(h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases h0 : Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

private lemma superconductivityIntegrand_norm_le {γ : ℝ} (hγ : γ ≠ 0) (h k : ℝ) :
    ‖Real.sin k ^ 2 / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)‖ ≤
      1 / |γ| := by
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (sq_nonneg _)]
  by_cases hs : Real.sin k = 0
  · simp [hs]
  · have hden_ge : |γ| * |Real.sin k| ≤
        Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) := by
      calc |γ| * |Real.sin k| = |γ * Real.sin k| := (abs_mul _ _).symm
        _ = Real.sqrt ((γ * Real.sin k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (h + Real.cos k)])
    have hden_pos : 0 < |γ| * |Real.sin k| := mul_pos (abs_pos.mpr hγ) (abs_pos.mpr hs)
    have hsin_le : Real.sin k ^ 2 ≤ |Real.sin k| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one k)
    calc Real.sin k ^ 2 / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)
        ≤ |Real.sin k| / (|γ| * |Real.sin k|) :=
          div_le_div₀ (abs_nonneg _) hsin_le hden_pos hden_ge
      _ = 1 / |γ| := by
          have hs_abs : |Real.sin k| ≠ 0 := abs_ne_zero.mpr hs
          field_simp [hs_abs]

private lemma intervalIntegrable_inducedIntegrand (γ h a b : ℝ) :
    IntervalIntegrable (fun k : ℝ ↦
      (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2))
      MeasureTheory.volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    ((by fun_prop : Measurable fun k : ℝ ↦ (h + Real.cos k) /
      Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k ↦ inducedIntegrand_norm_le γ h k)

private lemma intervalIntegrable_superconductivityIntegrand {γ : ℝ} (hγ : γ ≠ 0) (h a b : ℝ) :
    IntervalIntegrable (fun k : ℝ ↦
      Real.sin k ^ 2 / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2))
      MeasureTheory.volume a b :=
  (intervalIntegrable_const (c := 1 / |γ|)).mono_fun'
    ((by fun_prop : Measurable fun k : ℝ ↦ Real.sin k ^ 2 /
      Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k ↦ superconductivityIntegrand_norm_le hγ h k)

end PrivateHelpers

section ThermodynamicLimits

/-- Continuum induced transverse magnetization integral (`\eqref{mzUni}`):
$$m_z(\gamma, h) = \frac{1}{2\pi} \int_{-\pi}^{\pi}
  \frac{h + \cos k}{\sqrt{(h + \cos k)^2 + \gamma^2 \sin^2 k}}\,dk.$$ -/
noncomputable def inducedMagnetizationIntegral (γ h : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ k in (-Real.pi)..Real.pi,
      (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)

/-- Definitional expansion of `inducedMagnetizationIntegral`. -/
lemma inducedMagnetizationIntegral_def (γ h : ℝ) :
    inducedMagnetizationIntegral γ h =
      (1 / (2 * Real.pi)) *
        ∫ k in (-Real.pi)..Real.pi,
          (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) := by
  dsimp only [inducedMagnetizationIntegral]

/-- Continuum superconductivity order parameter integral (`\eqref{OscUni}`):
$$\mathcal{O}_{sc}^2(\gamma, h) = \frac{\gamma}{\pi} \int_0^\pi
  \frac{\sin^2 k}{\sqrt{(h + \cos k)^2 + \gamma^2 \sin^2 k}}\,dk.$$ -/
noncomputable def superconductivityOrderSqIntegral (γ h : ℝ) : ℝ :=
  (γ / Real.pi) *
    ∫ k in (0 : ℝ)..Real.pi,
      Real.sin k ^ 2 / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)

/-- Definitional expansion of `superconductivityOrderSqIntegral`. -/
lemma superconductivityOrderSqIntegral_def (γ h : ℝ) :
    superconductivityOrderSqIntegral γ h =
      (γ / Real.pi) *
        ∫ k in (0 : ℝ)..Real.pi,
          Real.sin k ^ 2 / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) := by
  dsimp only [superconductivityOrderSqIntegral]

/-- Unit-circle extension of `xyMajoranaGreenSymbol` for Cauchy contour integrals (`\eqref{Gn}`):
$$G_{\gamma, h}(z) = \frac{h + \frac{1+\gamma}{2} z^{-1} + \frac{1-\gamma}{2} z}
  {\sqrt{\mathrm{normSq}\bigl(h + \frac{1+\gamma}{2} z + \frac{1-\gamma}{2} z^{-1}\bigr)}}.$$ -/
noncomputable def xyMajoranaGreenSymbolCircle (γ h : ℝ) (z : ℂ) : ℂ :=
  ((h : ℂ) + ((1 + (γ : ℂ)) / 2) * z⁻¹ + ((1 - (γ : ℂ)) / 2) * z) /
    (Real.sqrt (Complex.normSq
      ((h : ℂ) + ((1 + (γ : ℂ)) / 2) * z + ((1 - (γ : ℂ)) / 2) * z⁻¹)) : ℂ)

/-- Definitional expansion of `xyMajoranaGreenSymbolCircle`. -/
lemma xyMajoranaGreenSymbolCircle_def (γ h : ℝ) (z : ℂ) :
    xyMajoranaGreenSymbolCircle γ h z =
      ((h : ℂ) + ((1 + (γ : ℂ)) / 2) * z⁻¹ + ((1 - (γ : ℂ)) / 2) * z) /
        (Real.sqrt (Complex.normSq
          ((h : ℂ) + ((1 + (γ : ℂ)) / 2) * z + ((1 - (γ : ℂ)) / 2) * z⁻¹)) : ℂ) := by
  dsimp only [xyMajoranaGreenSymbolCircle]

/-- Restriction of `xyMajoranaGreenSymbolCircle` to the unit circle $z = e^{ik}$ recovers
`xyMajoranaGreenSymbol γ h k`. -/
theorem xyMajoranaGreenSymbolCircle_exp (γ h k : ℝ) :
    xyMajoranaGreenSymbolCircle γ h (Complex.exp (Complex.I * (k : ℂ))) =
      xyMajoranaGreenSymbol γ h k := by
  rw [xyMajoranaGreenSymbolCircle_def, xyMajoranaGreenSymbol_def,
    xyDispersionSymbol_eq_exp γ h (-k), xyDispersionSymbol_eq_exp γ h k]
  have hz_inv : (Complex.exp (Complex.I * (k : ℂ)))⁻¹ = Complex.exp (-Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hk_neg : Complex.exp (Complex.I * ((-k : ℝ) : ℂ)) = Complex.exp (-Complex.I * (k : ℂ)) := by
    congr 1; push_cast; ring
  have hk_pos : Complex.exp (-Complex.I * ((-k : ℝ) : ℂ)) = Complex.exp (Complex.I * (k : ℂ)) := by
    congr 1; push_cast; ring
  rw [hz_inv, hk_neg, hk_pos]

/-- **Cauchy Contour Representation of the General $XY$ Green's Function (`\eqref{Gn}`)**:
$$\oint_{|z|=1} \frac{dz}{2\pi i}\, z^{r-1} G_{\gamma, h}(z) =
\frac{1}{2\pi} \int_{-\pi}^{\pi} e^{ikr}\, G_{\gamma, h}(e^{ik})\,dk.$$ -/
theorem xyMajoranaGreenSymbol_circleIntegral_eq (γ h : ℝ) (r : ℤ) :
    ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C((0 : ℂ), (1 : ℝ)), z ^ (r - 1) * xyMajoranaGreenSymbolCircle γ h z) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ k in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * xyMajoranaGreenSymbol γ h k := by
  rw [circleIntegral_div_two_pi_I_eq_fourierIntegral]
  simp_rw [xyMajoranaGreenSymbolCircle_exp]

/-- **Exact Gapped-Region Characterization**: the $XY$ dispersion $D_{\gamma, h}(k)$ is nonzero for
all $k \in \mathbb{R}$ if and only if $(\gamma, h)$ lies in the polarized phase ($|h| > 1$) or the
gapped ferromagnetic phases ($|h| < 1$ and $\gamma \ne 0$). -/
theorem forall_xyDispersionSymbol_ne_zero_iff (γ h : ℝ) :
    (∀ k : ℝ, xyDispersionSymbol γ h k ≠ 0) ↔ 1 < |h| ∨ (|h| < 1 ∧ γ ≠ 0) := by
  have hiff := not_congr (exists_xyDispersionSymbol_eq_zero_iff γ h)
  push Not at hiff
  rw [hiff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases lt_trichotomy |h| 1 with hlt | heq | hgt
    · exact Or.inr ⟨hlt, fun hγ ↦ by linarith [h3 hγ]⟩
    · rcases (abs_eq zero_le_one).mp heq with rfl | rfl <;> contradiction
    · exact Or.inl hgt
  · rintro (hgt | ⟨hlt, hγ⟩)
    · exact ⟨fun h1 ↦ by subst h1; norm_num at hgt, fun h2 ↦ by subst h2; norm_num at hgt,
        fun _ ↦ hgt⟩
    · exact ⟨fun h1 ↦ by subst h1; norm_num at hlt, fun h2 ↦ by subst h2; norm_num at hlt,
        fun h0 ↦ (hγ h0).elim⟩

/-- Continuity of $k \mapsto G_{\gamma, h}(e^{ik})$ on $\mathbb{R}$ for every gapped $(\gamma, h)$.
-/
theorem continuous_xyMajoranaGreenSymbol {γ h : ℝ}
    (hgap : ∀ k : ℝ, xyDispersionSymbol γ h k ≠ 0) :
    Continuous (xyMajoranaGreenSymbol γ h) := by
  have hcont_D : Continuous (xyDispersionSymbol γ h) := by
    rw [show xyDispersionSymbol γ h = fun k : ℝ ↦
      ((h + Real.cos k : ℝ) : ℂ) + Complex.I * ((γ * Real.sin k : ℝ) : ℂ) from
      funext fun k ↦ xyDispersionSymbol_def γ h k]
    fun_prop
  rw [show xyMajoranaGreenSymbol γ h = fun k : ℝ ↦
    xyDispersionSymbol γ h (-k) /
      (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ) from
    funext fun k ↦ xyMajoranaGreenSymbol_def γ h k]
  refine Continuous.div₀ (hcont_D.comp continuous_neg)
    (Complex.continuous_ofReal.comp ((Complex.continuous_normSq.comp hcont_D).sqrt)) fun k ↦ ?_
  exact Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Complex.normSq_pos.mpr (hgap k))).ne'

/-- $2\pi$-periodicity of $k \mapsto G_{\gamma, h}(e^{ik})$ for all $(\gamma, h)$. -/
theorem periodic_xyMajoranaGreenSymbol (γ h : ℝ) :
    Function.Periodic (xyMajoranaGreenSymbol γ h) (2 * Real.pi) := fun k ↦ by
  rw [xyMajoranaGreenSymbol_def, xyMajoranaGreenSymbol_def, xyDispersionSymbol_def,
    xyDispersionSymbol_def, xyDispersionSymbol_def, xyDispersionSymbol_def]
  have h1 : -(k + 2 * Real.pi) = -k - 2 * Real.pi := by ring
  rw [h1, Real.cos_sub_two_pi, Real.sin_sub_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **Thermodynamic Limit of the General Bogoliubov Majorana Bilinear (`\eqref{GnF}`,
`\eqref{Gn}`)**: for any gapped $(\gamma, h)$ and family of Bogoliubov ground states $\Omega_N$
realizing `\eqref{Gk}`,
$$\lim_{N \to \infty} \langle \Omega_N | i b_i a_j | \Omega_N \rangle =
\oint_{|z|=1} \frac{dz}{2\pi i}\, z^{(j-i)-1} G_{\gamma, h}(z).$$ -/
theorem tendsto_xyBogoliubov_majoranaBilinear {γ h : ℝ}
    (hgap : ∀ k : ℝ, xyDispersionSymbol γ h k ≠ 0)
    (Ω : ∀ N : ℕ, 1 ≤ N → QubitSpace N)
    (hΩ : ∀ N (hN : 1 ≤ N) (m q : ℤ),
      ⟪Ω N hN, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) (Ω N hN)⟫_ℂ =
        if (m + q) % (N : ℤ) = 0 then xyMajoranaGreenSymbol γ h (waveNumber N m) else 0)
    (i j : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ if hN : max (i + 1) (j + 1) ≤ N then
        ⟪Ω N (by omega), (Complex.I •
          (majoranaBOp (⟨i, by omega⟩ : Fin N) ∘ₗ
            majoranaAOp (⟨j, by omega⟩ : Fin N))) (Ω N (by omega))⟫_ℂ
        else 0)
      Filter.atTop
      (nhds (((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C((0 : ℂ), (1 : ℝ)),
          z ^ ((j : ℤ) - (i : ℤ) - 1) * xyMajoranaGreenSymbolCircle γ h z))) := by
  let f : ℝ → ℂ := fun k ↦
    Complex.exp (Complex.I * (k : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ)) *
      xyMajoranaGreenSymbol γ h k
  have hf_cont : Continuous f :=
    Continuous.mul (by fun_prop) (continuous_xyMajoranaGreenSymbol hgap)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun k ↦ by
    dsimp only [f]
    have hexp : Complex.exp (Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) *
        (((j : ℤ) - (i : ℤ) : ℤ) : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ)) := by
      have harg : Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) =
          Complex.I * (k : ℂ) * (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) +
            (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, periodic_xyMajoranaGreenSymbol γ h k]
  have hlim := tendsto_periodic_riemannSum hf_cont hf_per
  rw [← xyMajoranaGreenSymbol_circleIntegral_eq γ h ((j : ℤ) - (i : ℤ))] at hlim
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨max (i + 1) (j + 1), fun N hN ↦ ?_⟩)
  simp only [hN, ↓reduceDIte]
  rw [inner_I_smul_majoranaBOp_comp_majoranaAOp_of_bogoliubov (by omega) (hΩ N (by omega))]
  dsimp only [f]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2; push_cast; ring

/-- **Thermodynamic Limit of Induced Transverse Magnetization (`\eqref{mzUni}`)**: for any gapped
$(\gamma, h)$ and Bogoliubov ground-state family $\Omega_N$,
$$\lim_{N \to \infty} \frac{1}{N} \langle \Omega_N | \sum_{l=0}^{N-1} \sigma_l^z | \Omega_N \rangle
= m_z(\gamma, h).$$ -/
theorem tendsto_xyBogoliubov_inducedMagnetization {γ h : ℝ}
    (hgap : ∀ k : ℝ, xyDispersionSymbol γ h k ≠ 0)
    (Ω : ∀ N : ℕ, 1 ≤ N → QubitSpace N)
    (hΩ : ∀ N (hN : 1 ≤ N) (m q : ℤ),
      ⟪Ω N hN, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) (Ω N hN)⟫_ℂ =
        if (m + q) % (N : ℤ) = 0 then xyMajoranaGreenSymbol γ h (waveNumber N m) else 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ if hN : 1 ≤ N then
        ⟪Ω N hN, (∑ l : Fin N, pauliZOp l) (Ω N hN)⟫_ℂ / (N : ℂ)
        else 0)
      Filter.atTop (nhds ((inducedMagnetizationIntegral γ h : ℝ) : ℂ)) := by
  let gR : ℝ → ℝ := fun k ↦
    (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)
  let f : ℝ → ℂ := fun k ↦ (gR k : ℂ)
  have hgR_cont : Continuous gR := by
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun k ↦ ?_
    have hns : 0 < (h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2 := by
      rw [← normSq_xyDispersionSymbol]; exact Complex.normSq_pos.mpr (hgap k)
    exact (Real.sqrt_pos.mpr hns).ne'
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp hgR_cont
  have hf_per : Function.Periodic f (2 * Real.pi) := fun k ↦ by
    dsimp only [f, gR]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hlim := tendsto_periodic_riemannSum hf_cont hf_per
  have hrhs : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi, f k =
      ((inducedMagnetizationIntegral γ h : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (hgR_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) Real.pi)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [show (fun k : ℝ ↦ (gR k : ℂ)) = f from rfl] at hcomm
    rw [hcomm, inducedMagnetizationIntegral_def]
    push_cast; rfl
  rw [hrhs] at hlim
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  simp only [hN, ↓reduceDIte]
  rw [inner_sum_pauliZOp_div_of_xyBogoliubov hN γ h (hΩ N hN)]
  simp_rw [f, gR, normSq_xyDispersionSymbol]

/-- **Thermodynamic Limit of the Superconductivity Order Parameter (`\eqref{OscUni}`)**: for any
gapped $(\gamma, h)$, Bogoliubov ground-state family $\Omega_N$, and fixed site $l \in \mathbb{N}$,
$$\lim_{N \to \infty} \langle \Omega_N | (c_l^\dagger c_{l+1}^\dagger + \mathrm{h.c.}) |
\Omega_N \rangle = \mathcal{O}_{sc}^2(\gamma, h).$$ -/
theorem tendsto_xyBogoliubov_superconductivityOrderSq {γ h : ℝ}
    (hgap : ∀ k : ℝ, xyDispersionSymbol γ h k ≠ 0)
    (Ω : ∀ N : ℕ, 1 ≤ N → QubitSpace N)
    (hΩ : ∀ N (hN : 1 ≤ N) (m q : ℤ),
      ⟪Ω N hN, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N q)) (Ω N hN)⟫_ℂ =
        if (m + q) % (N : ℤ) = 0 then xyMajoranaGreenSymbol γ h (waveNumber N m) else 0)
    (l : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ if hN : l + 1 < N then
        ⟪Ω N (by omega),
          diracSuperconductivityOp (⟨l, by omega⟩ : Fin N) (⟨l + 1, hN⟩ : Fin N)
            (Ω N (by omega))⟫_ℂ
        else 0)
      Filter.atTop (nhds ((superconductivityOrderSqIntegral γ h : ℝ) : ℂ)) := by
  let gR : ℝ → ℝ := fun k ↦
    Real.sin k ^ 2 / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)
  let f : ℝ → ℂ := fun k ↦ (gR k : ℂ)
  have hgR_cont : Continuous gR := by
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun k ↦ ?_
    have hns : 0 < (h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2 := by
      rw [← normSq_xyDispersionSymbol]; exact Complex.normSq_pos.mpr (hgap k)
    exact (Real.sqrt_pos.mpr hns).ne'
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp hgR_cont
  have hf_per : Function.Periodic f (2 * Real.pi) := fun k ↦ by
    dsimp only [f, gR]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hlim := (tendsto_periodic_riemannSum hf_cont hf_per).const_mul (γ : ℂ)
  have heven : ∫ k in (-Real.pi)..Real.pi, gR k = 2 * ∫ k in (0 : ℝ)..Real.pi, gR k := by
    have hsymm := intervalIntegral.integral_comp_neg gR (a := -Real.pi) (b := 0)
    have hg_neg : ∀ k, gR (-k) = gR k := fun k ↦ by
      dsimp only [gR]; rw [Real.sin_neg, neg_sq, Real.cos_neg]
    simp_rw [hg_neg, neg_neg, neg_zero] at hsymm
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hgR_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) 0)
      (hgR_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
    linarith
  have hrhs : (γ : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi, f k) =
      ((superconductivityOrderSqIntegral γ h : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (hgR_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) Real.pi)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [show (fun k : ℝ ↦ (gR k : ℂ)) = f from rfl] at hcomm
    rw [hcomm, heven, superconductivityOrderSqIntegral_def]
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    calc (γ : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
          (2 * ((∫ k in (0 : ℝ)..Real.pi, gR k : ℝ) : ℂ)))
        = ((γ : ℂ) / (Real.pi : ℂ)) * ((∫ k in (0 : ℝ)..Real.pi, gR k : ℝ) : ℂ) := by
          field_simp [hpi_c]
      _ = _ := rfl
  rw [hrhs] at hlim
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨l + 2, fun N hN ↦ ?_⟩)
  have hlt : l + 1 < N := by omega
  simp only [hlt, ↓reduceDIte]
  rw [inner_diracSuperconductivityOp_of_xyBogoliubov (by omega) γ h (hΩ N (by omega))
    ⟨l, by omega⟩ hlt]
  simp_rw [f, gR, normSq_xyDispersionSymbol]
  rw [← mul_assoc]
  congr 1; push_cast; ring

end ThermodynamicLimits

section GeneralLeeYangAndIntegrals

/-- Field-reversal swap of the first Lee–Yang root (`\eqref{InvTr}`):
$\lambda_+(\gamma, -h) = -\lambda_-(\gamma, h)$. -/
theorem leeYangRootPlus_neg_field (γ h : ℝ) :
    leeYangRootPlus γ (-h) = -leeYangRootMinus γ h := by
  simp only [leeYangRootPlus_apply, leeYangRootMinus_apply, neg_sq]; ring

/-- Field-reversal swap of the second Lee–Yang root (`\eqref{InvTr}`):
$\lambda_-(\gamma, -h) = -\lambda_+(\gamma, h)$. -/
theorem leeYangRootMinus_neg_field (γ h : ℝ) :
    leeYangRootMinus γ (-h) = -leeYangRootPlus γ h := by
  simp only [leeYangRootPlus_apply, leeYangRootMinus_apply, neg_sq]; ring

/-- **Complex Lee–Yang Factorization of the General $XY$ Green's Symbol (`\eqref{GzXY}`)**:
for every $(\gamma, h, k)$ with $\gamma \ne -1$ and $D_{\gamma, h}(k) \ne 0$, and any complex root
$\Delta^2 = h^2 + \gamma^2 - 1$,
$$G_{\gamma, h}(e^{ik})^2 =
  \frac{(1 + e^{ik}\lambda_+)(1 + e^{ik}\lambda_-)}
    {(e^{ik} + \lambda_+)(e^{ik} + \lambda_-)}, \qquad
  \lambda_\pm = \frac{h \pm \Delta}{1 + \gamma}.$$ -/
theorem xyMajoranaGreenSymbol_sq_eq_leeYangSymbolRatio_complex {γ h k : ℝ}
    (hγ : (1 : ℂ) + (γ : ℂ) ≠ 0) (hgap : xyDispersionSymbol γ h k ≠ 0)
    (Δ : ℂ) (hΔ : Δ ^ 2 = (h : ℂ) ^ 2 + (γ : ℂ) ^ 2 - 1) :
    (xyMajoranaGreenSymbol γ h k) ^ 2 =
      leeYangSymbolRatio (((h : ℂ) + Δ) / (1 + (γ : ℂ)))
        (((h : ℂ) - Δ) / (1 + (γ : ℂ))) (Complex.exp (Complex.I * (k : ℂ))) := by
  rw [leeYangSymbolRatio_unitCircle γ h k hγ Δ hΔ, xyMajoranaGreenSymbol_def, div_pow]
  have hnsq_nonneg : 0 ≤ Complex.normSq (xyDispersionSymbol γ h k) :=
    Complex.normSq_nonneg _
  have hden_sq :
      ((Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℝ) : ℂ) ^ 2 =
        (Complex.normSq (xyDispersionSymbol γ h k) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hnsq_nonneg
  have hconj : starRingEnd ℂ (xyDispersionSymbol γ h k) = xyDispersionSymbol γ h (-k) := by
    rw [xyDispersionSymbol_def, xyDispersionSymbol_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hnormSq_fac :
      (Complex.normSq (xyDispersionSymbol γ h k) : ℂ) =
        xyDispersionSymbol γ h k * xyDispersionSymbol γ h (-k) := by
    rw [Complex.normSq_eq_conj_mul_self, hconj, mul_comm]
  have hneg_ne : xyDispersionSymbol γ h (-k) ≠ 0 := by
    rw [← hconj]; exact star_ne_zero.mpr hgap
  rw [hden_sq, hnormSq_fac, sq (xyDispersionSymbol γ h (-k)),
    mul_div_mul_right _ _ hneg_ne]

/-- **Real Lee–Yang Factorization of the General $XY$ Green's Symbol (`\eqref{GzXY}`)**:
when $h^2 + \gamma^2 \ge 1$, $\gamma \ne -1$, and $D_{\gamma, h}(k) \ne 0$,
$G_{\gamma, h}(e^{ik})^2$ equals `leeYangSymbolRatio` at the real roots
`leeYangRootPlus γ h`, `leeYangRootMinus γ h`. -/
theorem xyMajoranaGreenSymbol_sq_eq_leeYangSymbolRatio {γ h k : ℝ}
    (hdisc : 1 ≤ h ^ 2 + γ ^ 2) (hγ : 1 + γ ≠ 0) (hgap : xyDispersionSymbol γ h k ≠ 0) :
    (xyMajoranaGreenSymbol γ h k) ^ 2 =
      leeYangSymbolRatio (leeYangRootPlus γ h : ℂ) (leeYangRootMinus γ h : ℂ)
        (Complex.exp (Complex.I * (k : ℂ))) := by
  have hΔ : (Real.sqrt (h ^ 2 + γ ^ 2 - 1) : ℂ) ^ 2 = (h : ℂ) ^ 2 + (γ : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.sq_sqrt (by linarith)
  have hγc : (1 : ℂ) + (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  convert xyMajoranaGreenSymbol_sq_eq_leeYangSymbolRatio_complex hγc hgap
    (Real.sqrt (h ^ 2 + γ ^ 2 - 1) : ℂ) hΔ using 2 <;>
    simp [leeYangRootPlus_apply, leeYangRootMinus_apply]

/-- **Unit-Circle Inversion Symmetry (`\eqref{GzInv}`)**:
for every $(\gamma, h, k)$ with $D_{\gamma, h}(k) \ne 0$,
$$G_{\gamma, h}(e^{ik})\, G_{\gamma, h}(e^{-ik}) = 1.$$ -/
theorem xyMajoranaGreenSymbol_mul_neg {γ h k : ℝ} (hgap : xyDispersionSymbol γ h k ≠ 0) :
    xyMajoranaGreenSymbol γ h k * xyMajoranaGreenSymbol γ h (-k) = 1 := by
  rw [xyMajoranaGreenSymbol_def, xyMajoranaGreenSymbol_def, neg_neg]
  have hnsq_neg :
      Complex.normSq (xyDispersionSymbol γ h (-k)) =
        Complex.normSq (xyDispersionSymbol γ h k) := by
    simp only [normSq_xyDispersionSymbol, Real.cos_neg, Real.sin_neg]; ring
  have hconj : starRingEnd ℂ (xyDispersionSymbol γ h k) = xyDispersionSymbol γ h (-k) := by
    rw [xyDispersionSymbol_def, xyDispersionSymbol_def, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hprod :
      xyDispersionSymbol γ h (-k) * xyDispersionSymbol γ h k =
        (Complex.normSq (xyDispersionSymbol γ h k) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, hconj]
  have hnsq_pos : 0 < Complex.normSq (xyDispersionSymbol γ h k) := Complex.normSq_pos.mpr hgap
  have hden_sq :
      (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ) *
        (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ) =
        (Complex.normSq (xyDispersionSymbol γ h k) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hnsq_pos.le
  rw [hnsq_neg, div_mul_div_comm, hprod, hden_sq,
    div_self (Complex.ofReal_ne_zero.mpr hnsq_pos.ne')]

/-- **Field-Reversal Shift Duality (`\eqref{D+D-}`)**: for all $(\gamma, h)$ and $r \in \mathbb{Z}$,
$$\frac{1}{2\pi}\int_{-\pi}^{\pi} e^{ikr}\, G_{\gamma, h}(e^{ik})\,dk =
(-1)^{r-1} \frac{1}{2\pi}\int_{-\pi}^{\pi} e^{ikr}\, G_{\gamma, -h}(e^{ik})\,dk.$$ -/
theorem xyMajoranaGreenSymbol_neg_field_fourier_shift (γ h : ℝ) (r : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * xyMajoranaGreenSymbol γ h k =
      ((-1 : ℂ) ^ (r - 1)) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * xyMajoranaGreenSymbol γ (-h) k) := by
  let f : ℝ → ℂ := fun k ↦
    Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * xyMajoranaGreenSymbol γ (-h) k
  have hf_per : Function.Periodic f (2 * Real.pi) := fun k ↦ by
    dsimp only [f]
    have hexp : Complex.exp (Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) * (r : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) := by
      have harg : Complex.I * ((k + 2 * Real.pi : ℝ) : ℂ) * (r : ℂ) =
          Complex.I * (k : ℂ) * (r : ℂ) + (r : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, periodic_xyMajoranaGreenSymbol γ (-h) k]
  have hshift := (intervalIntegral_add_pi_of_periodic hf_per).symm
  have hpoint : ∀ k : ℝ, f (k + Real.pi) =
      ((-1 : ℂ) ^ (r - 1))⁻¹ *
        (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * xyMajoranaGreenSymbol γ h k) := by
    intro k
    dsimp only [f]
    have hexp_shift : Complex.exp (Complex.I * ((k + Real.pi : ℝ) : ℂ) * (r : ℂ)) =
        ((-1 : ℂ) ^ r) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) := by
      have harg : Complex.I * ((k + Real.pi : ℝ) : ℂ) * (r : ℂ) =
          Complex.I * (k : ℂ) * (r : ℂ) + (r : ℂ) * (Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hsym_shift : xyMajoranaGreenSymbol γ (-h) (k + Real.pi) =
        -xyMajoranaGreenSymbol γ h k := by
      rw [xyMajoranaGreenSymbol_def, xyMajoranaGreenSymbol_def]
      have hD_neg : xyDispersionSymbol γ (-h) (-(k + Real.pi)) =
          -xyDispersionSymbol γ h (-k) := by
        rw [xyDispersionSymbol_def, xyDispersionSymbol_def, show -(k + Real.pi) = -k - Real.pi by
          ring, Real.cos_sub_pi, Real.sin_sub_pi]
        push_cast; ring
      have hD_pos : xyDispersionSymbol γ (-h) (k + Real.pi) =
          -xyDispersionSymbol γ h k := by
        rw [xyDispersionSymbol_def, xyDispersionSymbol_def, Real.cos_add_pi, Real.sin_add_pi]
        push_cast; ring
      rw [hD_neg, hD_pos, Complex.normSq_neg, neg_div]
    have hsign : ((-1 : ℂ) ^ r) * (-1 : ℂ) = ((-1 : ℂ) ^ (r - 1))⁻¹ := by
      rw [← zpow_neg, neg_sub, show (1 - r : ℤ) = r + 1 + (-2 : ℤ) * r by ring]
      have hsq : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
      calc ((-1 : ℂ) ^ r) * (-1 : ℂ)
          = (-1 : ℂ) ^ r * (-1 : ℂ) ^ (1 : ℤ) := by simp
        _ = (-1 : ℂ) ^ (r + 1) := (zpow_add₀ (by norm_num) r 1).symm
        _ = (-1 : ℂ) ^ (r + 1) * (((-1 : ℂ) ^ (2 : ℤ)) ^ (-r)) := by simp [hsq]
        _ = (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ ((2 : ℤ) * (-r)) := by rw [← zpow_mul]
        _ = (-1 : ℂ) ^ (r + 1 + (-2 : ℤ) * r) := by
            rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [hexp_shift, hsym_shift]
    calc (((-1 : ℂ) ^ r) * Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) *
          (-xyMajoranaGreenSymbol γ h k)
        = (((-1 : ℂ) ^ r) * (-1 : ℂ)) *
            (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * xyMajoranaGreenSymbol γ h k) := by ring
      _ = _ := by rw [hsign]
  rw [hshift]
  simp_rw [hpoint, intervalIntegral.integral_const_mul]
  have hne : ((-1 : ℂ) ^ (r - 1)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [mul_left_comm ((1 / (2 * Real.pi) : ℝ) : ℂ), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **General Field-Reversal Fourier Coefficient Duality (`\eqref{D+D-}`)**:
for all $(\gamma, h)$ and $r \in \mathbb{Z}$, $G_r(\gamma, h) = (-1)^{r-1} \tilde G_{-r}(\gamma, h)$
where $\tilde G_{-r}$ is the $(-r)$-th Fourier coefficient of $G_{\gamma, -h}(e^{-ik})$. -/
theorem xyMajoranaGreenSymbol_neg_field_integral_duality (γ h : ℝ) (r : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * xyMajoranaGreenSymbol γ h k =
      ((-1 : ℂ) ^ (r - 1)) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * ((-r : ℤ) : ℂ)) *
          xyMajoranaGreenSymbol γ (-h) (-k)) := by
  have hneg : ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * ((-r : ℤ) : ℂ)) * xyMajoranaGreenSymbol γ (-h) (-k) =
      ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * xyMajoranaGreenSymbol γ (-h) k := by
    nth_rw 2 [← neg_neg Real.pi]
    rw [← intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    rw [neg_neg]; congr 1; congr 1; push_cast; ring
  rw [hneg]
  exact xyMajoranaGreenSymbol_neg_field_fourier_shift γ h r

/-- **Oddness of Induced Transverse Magnetization under Field Reversal**:
for all $(\gamma, h) \in \mathbb{R}^2$, $m_z(\gamma, -h) = -m_z(\gamma, h)$. -/
theorem inducedMagnetizationIntegral_neg_field (γ h : ℝ) :
    inducedMagnetizationIntegral γ (-h) = -inducedMagnetizationIntegral γ h := by
  let g : ℝ → ℝ := fun k ↦
    (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun k ↦ by
    dsimp only [g]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift : ∫ k in (-Real.pi)..Real.pi, g (k + Real.pi) =
      ∫ k in (-Real.pi)..Real.pi, g k := by
    rw [intervalIntegral.integral_comp_add_right g Real.pi,
      show -Real.pi + Real.pi = 0 by ring, show Real.pi + Real.pi = 2 * Real.pi by ring]
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
      hg_per.intervalIntegral_add_eq 0 (-Real.pi)
  have hneg_pt : ∀ k : ℝ,
      (-h + Real.cos k) / Real.sqrt ((-h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) =
        -g (k + Real.pi) := fun k ↦ by
    dsimp only [g]
    rw [Real.cos_add_pi, Real.sin_add_pi, show (-h + Real.cos k) = -(h + -Real.cos k) by ring,
      neg_sq, neg_sq, neg_div]
  rw [inducedMagnetizationIntegral_def, inducedMagnetizationIntegral_def]
  simp_rw [hneg_pt]
  rw [intervalIntegral.integral_neg, hshift, mul_neg]

/-- **Continuity of Induced Magnetization Across Critical Lines $h = \pm 1$**:
for every $\gamma \ne 0$, $h \mapsto m_z(\gamma, h)$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_inducedMagnetizationIntegral_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) :
    Continuous (inducedMagnetizationIntegral γ) := by
  rw [show inducedMagnetizationIntegral γ = fun h : ℝ ↦ (1 / (2 * Real.pi)) *
      ∫ k in (-Real.pi)..Real.pi,
        (h + Real.cos k) / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) from
    funext fun h ↦ inducedMagnetizationIntegral_def γ h]
  refine Continuous.mul continuous_const ?_
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
    (intervalIntegrable_const) ?_
  · intro h
    exact ((by fun_prop : Measurable fun k : ℝ ↦
      (h + Real.cos k) /
        Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)).aestronglyMeasurable)
  · intro h; exact Filter.Eventually.of_forall fun k _ ↦ inducedIntegrand_norm_le γ h k
  · have hae : ∀ᵐ k ∂MeasureTheory.volume, k ≠ (0 : ℝ) ∧ k ≠ Real.pi := ae_ne_zero_pi
    filter_upwards [hae] with k ⟨hk0, hkpi⟩ hk_mem
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hk_mem
    have hsin : Real.sin k ≠ 0 := sin_ne_zero_of_mem_Ioc hk_mem hk0 hkpi
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun h ↦ ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- **Continuity of the Superconductivity Order Parameter Across Critical Lines $h = \pm 1$**:
for every $\gamma \ne 0$, $h \mapsto \mathcal{O}_{sc}^2(\gamma, h)$ is continuous on all of
$\mathbb{R}$. -/
theorem continuous_superconductivityOrderSqIntegral_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) :
    Continuous (superconductivityOrderSqIntegral γ) := by
  rw [show superconductivityOrderSqIntegral γ = fun h : ℝ ↦ (γ / Real.pi) *
      ∫ k in (0 : ℝ)..Real.pi,
        Real.sin k ^ 2 / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) from
    funext fun h ↦ superconductivityOrderSqIntegral_def γ h]
  refine Continuous.mul continuous_const ?_
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ 1 / |γ|) ?_ ?_
    (intervalIntegrable_const) ?_
  · intro h
    exact ((by fun_prop : Measurable fun k : ℝ ↦
      Real.sin k ^ 2 /
        Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2)).aestronglyMeasurable)
  · intro h; exact Filter.Eventually.of_forall fun k _ ↦ superconductivityIntegrand_norm_le hγ h k
  · have hae : ∀ᵐ k ∂MeasureTheory.volume, k ≠ (0 : ℝ) ∧ k ≠ Real.pi := ae_ne_zero_pi
    filter_upwards [hae] with k ⟨hk0, hkpi⟩ hk_mem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hk_mem
    have hk_mem' : k ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨lt_trans (neg_lt_zero.mpr Real.pi_pos) hk_mem.1, hk_mem.2⟩
    have hsin : Real.sin k ≠ 0 := sin_ne_zero_of_mem_Ioc hk_mem' hk0 hkpi
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun h ↦ ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- **Strict Positivity of the Superconductivity Parameter on the Critical Line ($h = \pm 1$ and
general $h \in \mathbb{R}$)**: for every $\gamma > 0$ and every $h \in \mathbb{R}$,
$\mathcal{O}_{sc}^2(\gamma, h) > 0$. -/
theorem superconductivityOrderSqIntegral_pos {γ : ℝ} (hγ : 0 < γ) (h : ℝ) :
    0 < superconductivityOrderSqIntegral γ h := by
  rw [superconductivityOrderSqIntegral_def]
  refine mul_pos (div_pos hγ Real.pi_pos) ?_
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_superconductivityIntegrand hγ.ne' h 0 Real.pi) (fun k hk ↦ ?_) Real.pi_pos
  have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
  exact div_pos (pow_pos hsin_pos 2) (Real.sqrt_pos.mpr (by positivity))

/-- **Non-Vanishing of the Superconductivity Parameter for All $\gamma \ne 0$**: for every
$\gamma \ne 0$ and $h \in \mathbb{R}$ (in particular across the critical lines $h = \pm 1$),
$\mathcal{O}_{sc}^2(\gamma, h) \ne 0$. -/
theorem superconductivityOrderSqIntegral_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (h : ℝ) :
    superconductivityOrderSqIntegral γ h ≠ 0 := by
  rw [superconductivityOrderSqIntegral_def]
  have hint_pos : 0 < ∫ k in (0 : ℝ)..Real.pi,
      Real.sin k ^ 2 / Real.sqrt ((h + Real.cos k) ^ 2 + γ ^ 2 * Real.sin k ^ 2) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_superconductivityIntegrand hγ h 0 Real.pi) (fun k hk ↦ ?_) Real.pi_pos
    have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
    exact div_pos (pow_pos hsin_pos 2) (Real.sqrt_pos.mpr (by positivity))
  exact mul_ne_zero (div_ne_zero hγ Real.pi_ne_zero) hint_pos.ne'

end GeneralLeeYangAndIntegrals

end Papers.arxiv_2607_29615
