module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "Filon Methods
   for Highly Oscillatory Controlled Quantum Systems", arXiv:2607.13580 (v2),
   https://arxiv.org/abs/2607.13580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13580.MatrixFilon

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability Analysis, Global Error Bounds, and Computational Cost of Filon Methods

Formalization of Sections 3.6, 3.7, and 3.8 (`\label{sec:stability}`, `\label{sec:global-error}`,
`\label{sec:computational-cost}`, Table 1 / `\ref{tab:matvec-counts}`) of Spencer Lee and Daniel
Appelö, *Filon Methods for Highly Oscillatory Controlled Quantum Systems* (`arXiv:2607.13580v2`):

1. **Dahlquist stability polynomials and conjugate mirror symmetry**:
   `Papers.arxiv_2607_13580.filonStabilityP`, `Papers.arxiv_2607_13580.filonStabilityQ`,
   `Papers.arxiv_2607_13580.filon_dahlquist_step_eq`, and
   `Papers.arxiv_2607_13580.filonStabilityQ_eq_star_P`.
2. **A-stability of the second-order ($s = 0$) Filon method**:
   closed-form weight evaluation `Papers.arxiv_2607_13580.filonUnitWeightLeft_zero_zero_eq`,
   norm-squared difference identity `Papers.arxiv_2607_13580.filonStability_s0_norm_sq_sub`,
   A-stability `Papers.arxiv_2607_13580.filonStability_s0_aStable`, imaginary-axis unitarity
   `Papers.arxiv_2607_13580.filonStability_s0_unitary_of_re_eq_zero`, and right-half-plane
   pole localization `Papers.arxiv_2607_13580.filonStability_s0_pole_re_nonneg`.
3. **A-stability of the fourth-order ($s = 1$) Filon method via Routh–Hurwitz**:
   closed-form coefficients `Papers.arxiv_2607_13580.filonStability_s1_w2_eq`,
   `Papers.arxiv_2607_13580.filonStability_s1_w1_eq`, real/imaginary decompositions
   `Papers.arxiv_2607_13580.filonStabilityS1R1`, `Papers.arxiv_2607_13580.filonStabilityS1I1`,
   `Papers.arxiv_2607_13580.filonStabilityS1R2`, `Papers.arxiv_2607_13580.filonStabilityS1I2`,
   nonnegativity of the Routh–Hurwitz determinants
   `Papers.arxiv_2607_13580.filonStability_s1_G1_nonneg` and
   `Papers.arxiv_2607_13580.filonStability_s1_G2_nonneg`, and A-stability
   `Papers.arxiv_2607_13580.filonStability_s1_aStable`.
4. **Global error accumulation and computational operation counts**:
   `Papers.arxiv_2607_13580.filon_global_error_bound`,
   `Papers.arxiv_2607_13580.filon_global_error_order`,
   `Papers.arxiv_2607_13580.controlledFilon_global_error_order`, and the Table 1 operation count
   formulas (`Papers.arxiv_2607_13580.filonGemvCount`,
   `Papers.arxiv_2607_13580.filonDiagMatVecCount`,
   `Papers.arxiv_2607_13580.filonApplyAxpyCount`,
   `Papers.arxiv_2607_13580.filonAssemblyAxpyCount`,
   `Papers.arxiv_2607_13580.controlledFilonAssemblyAxpyCount`,
   `Papers.arxiv_2607_13580.hermiteApplyAxpyCount`).

## Main declarations

* `Papers.arxiv_2607_13580.filonStabilityP`, `Papers.arxiv_2607_13580.filonStabilityQ`,
  `Papers.arxiv_2607_13580.filon_dahlquist_step_eq`,
  `Papers.arxiv_2607_13580.filonStabilityQ_eq_star_P`.
* `Papers.arxiv_2607_13580.filonStability_s0_norm_sq_sub`,
  `Papers.arxiv_2607_13580.filonStability_s0_aStable`,
  `Papers.arxiv_2607_13580.filonStability_s0_unitary_of_re_eq_zero`,
  `Papers.arxiv_2607_13580.filonStability_s0_pole_re_nonneg`.
* `Papers.arxiv_2607_13580.filonStabilityS1G1`, `Papers.arxiv_2607_13580.filonStabilityS1G2`,
  `Papers.arxiv_2607_13580.filonStability_s1_G1_nonneg`,
  `Papers.arxiv_2607_13580.filonStability_s1_G2_eq_sq`,
  `Papers.arxiv_2607_13580.filonStability_s1_G2_nonneg`,
  `Papers.arxiv_2607_13580.filonStability_s1_aStable`.
* `Papers.arxiv_2607_13580.filon_global_error_bound`,
  `Papers.arxiv_2607_13580.filon_global_error_order`,
  `Papers.arxiv_2607_13580.controlledFilon_global_error_order`.
* `Papers.arxiv_2607_13580.filonGemvCount`, `Papers.arxiv_2607_13580.filonDiagMatVecCount`,
  `Papers.arxiv_2607_13580.filonApplyAxpyCount`,
  `Papers.arxiv_2607_13580.filonAssemblyAxpyCount`,
  `Papers.arxiv_2607_13580.controlledFilonAssemblyAxpyCount`,
  `Papers.arxiv_2607_13580.hermiteApplyAxpyCount`.

## Source correspondence

* `main.tex` (`arXiv:2607.13580v2`):
  - Section 3.6 (`\label{sec:stability}`, lines 512–634): `filonStabilityP`,
    `filonStabilityQ`, `filon_dahlquist_step_eq`, `filonStabilityQ_eq_star_P`,
    `filonStability_s0_norm_sq_sub`, `filonStability_s0_aStable`,
    `filonStability_s0_pole_re_nonneg`, `filonStabilityS1G1`, `filonStabilityS1G2`,
    `filonStability_s1_G1_nonneg`, `filonStability_s1_G2_eq_sq`, `filonStability_s1_aStable`.
  - Section 3.7 (`\label{sec:global-error}`, `\eqref{eq:filon-global-error}`, lines 635–642):
    `filon_global_error_bound`, `filon_global_error_order`, `controlledFilon_global_error_order`.
  - Section 3.8 (`\label{sec:computational-cost}`, Table 1 / `\ref{tab:matvec-counts}`,
    lines 643–670): `filonGemvCount`, `filonDiagMatVecCount`, `filonApplyAxpyCount`,
    `filonAssemblyAxpyCount`, `controlledFilonAssemblyAxpyCount`, `hermiteApplyAxpyCount`,
    `filon_saved_axpy_eq`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2607_13580

/-! ### 1. Dahlquist Stability Polynomials and Mirror Symmetry -/

/-- Explicit stability polynomial $P_s(z, \varphi) = 1 + z \sum_{j=0}^s \gamma_j^s(\varphi)
(z - \mathrm{i}\varphi)^j$ for the order-`s` Filon method applied to the Dahlquist test equation
$\dot{y} = \lambda y$ with $z = \lambda\Delta t$ and $\varphi = \omega\Delta t$. -/
noncomputable def filonStabilityP (s : ℕ) (z : ℂ) (φ : ℝ) : ℂ :=
  1 + z * ∑ j ∈ Finset.range (s + 1),
    Quadrature.filonUnitWeightLeft s j φ * (z - Complex.I * (φ : ℂ)) ^ j

theorem filonStabilityP_def (s : ℕ) (z : ℂ) (φ : ℝ) :
    filonStabilityP s z φ =
      1 + z * ∑ j ∈ Finset.range (s + 1),
        Quadrature.filonUnitWeightLeft s j φ * (z - Complex.I * (φ : ℂ)) ^ j :=
  rfl

/-- Implicit stability polynomial $Q_s(z, \varphi) = 1 - z \sum_{j=0}^s (-1)^j
\overline{\gamma_j^s(\varphi)} (z - \mathrm{i}\varphi)^j$ for the order-`s` Filon method applied
to the Dahlquist test equation. -/
noncomputable def filonStabilityQ (s : ℕ) (z : ℂ) (φ : ℝ) : ℂ :=
  1 - z * ∑ j ∈ Finset.range (s + 1),
    (-1 : ℂ) ^ j * star (Quadrature.filonUnitWeightLeft s j φ) *
      (z - Complex.I * (φ : ℂ)) ^ j

theorem filonStabilityQ_def (s : ℕ) (z : ℂ) (φ : ℝ) :
    filonStabilityQ s z φ =
      1 - z * ∑ j ∈ Finset.range (s + 1),
        (-1 : ℂ) ^ j * star (Quadrature.filonUnitWeightLeft s j φ) *
          (z - Complex.I * (φ : ℂ)) ^ j :=
  rfl

/-- Mirror symmetry $Q_s(z, \varphi) = \overline{P_s(-\bar z, \varphi)}$ (`line 594`). -/
theorem filonStabilityQ_eq_star_P (s : ℕ) (z : ℂ) (φ : ℝ) :
    filonStabilityQ s z φ = star (filonStabilityP s (-star z) φ) := by
  rw [filonStabilityQ_def, filonStabilityP_def]
  simp only [Complex.star_def, map_add, map_one, map_mul, map_neg, map_sum, map_pow,
    map_sub, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  have hterm : ∀ j ∈ Finset.range (s + 1),
      (-1 : ℂ) ^ j * starRingEnd ℂ (Quadrature.filonUnitWeightLeft s j φ) *
        (z - Complex.I * (φ : ℂ)) ^ j =
      starRingEnd ℂ (Quadrature.filonUnitWeightLeft s j φ) *
        (-z - -Complex.I * (φ : ℂ)) ^ j := fun j _ ↦ by
    have hneg : -z - -Complex.I * (φ : ℂ) = (-1 : ℂ) * (z - Complex.I * (φ : ℂ)) := by ring
    rw [hneg, mul_pow]
    ring
  have hsum := Finset.sum_congr rfl hterm
  rw [hsum]
  ring

private lemma filonRescaledWeightLeft_eq_unit {t₀ Δt : ℝ} (hΔt : 0 < Δt) (s j : ℕ) (ω : ℝ) :
    Quadrature.filonRescaledWeightLeft t₀ (t₀ + Δt) s j ω =
      (Δt : ℂ) ^ (j + 1) * Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ)) *
        Quadrature.filonUnitWeightLeft s j (ω * Δt) := by
  have ht : t₀ < t₀ + Δt := lt_add_of_pos_right t₀ hΔt
  rw [Quadrature.filonRescaledWeightLeft_eq_integral ht s j ω, Quadrature.filonUnitWeightLeft_def]
  have hcomp := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun t : ℝ ↦
      Complex.ofReal ((Quadrature.hermiteCardinalLeft t₀ (t₀ + Δt) s j).eval t) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
    hΔt.ne' t₀
  have hlo : Δt * 0 + t₀ = t₀ := by ring
  have hhi : Δt * 1 + t₀ = t₀ + Δt := by ring
  rw [hlo, hhi] at hcomp
  have hsub :
      (∫ t in t₀..(t₀ + Δt),
        Complex.ofReal ((Quadrature.hermiteCardinalLeft t₀ (t₀ + Δt) s j).eval t) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      (Δt : ℂ) * ∫ σ in (0 : ℝ)..1,
        Complex.ofReal ((Quadrature.hermiteCardinalLeft t₀ (t₀ + Δt) s j).eval (t₀ + Δt * σ)) *
          Complex.exp (Complex.I * (ω : ℂ) * ((t₀ + Δt * σ : ℝ) : ℂ)) := by
    have hcomp' :
        (Δt : ℂ) * (Δt⁻¹ • ∫ t in t₀..(t₀ + Δt),
          Complex.ofReal ((Quadrature.hermiteCardinalLeft t₀ (t₀ + Δt) s j).eval t) *
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
        (Δt : ℂ) * ∫ σ in (0 : ℝ)..1,
          Complex.ofReal ((Quadrature.hermiteCardinalLeft t₀ (t₀ + Δt) s j).eval (Δt * σ + t₀)) *
            Complex.exp (Complex.I * (ω : ℂ) * ((Δt * σ + t₀ : ℝ) : ℂ)) := by
      rw [hcomp]
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΔt.ne'), one_mul] at hcomp'
    simpa [add_comm, mul_comm] using hcomp'
  have hcard : ∀ σ : ℝ,
      (Quadrature.hermiteCardinalLeft t₀ (t₀ + Δt) s j).eval (t₀ + Δt * σ) =
        Δt ^ j * (Quadrature.hermiteCardinalLeft 0 1 s j).eval σ := by
    intro σ
    have hh_ne : Δt / 2 ≠ 0 := by linarith
    have h1 := Quadrature.hermiteCardinalLeft_affine_symm (t₀ + Δt / 2) hh_ne s j (2 * σ - 1)
    have h2 := Quadrature.hermiteCardinalLeft_affine_symm ((1 : ℝ) / 2) one_half_pos.ne' s j
      (2 * σ - 1)
    have ha1 : t₀ + Δt / 2 - Δt / 2 = t₀ := by ring
    have hb1 : t₀ + Δt / 2 + Δt / 2 = t₀ + Δt := by ring
    have ht1 : t₀ + Δt / 2 + Δt / 2 * (2 * σ - 1) = t₀ + Δt * σ := by ring
    have ha2 : (1 : ℝ) / 2 - 1 / 2 = 0 := by ring
    have hb2 : (1 : ℝ) / 2 + 1 / 2 = 1 := by ring
    have ht2 : (1 : ℝ) / 2 + 1 / 2 * (2 * σ - 1) = σ := by ring
    rw [ha1, hb1, ht1] at h1
    rw [ha2, hb2, ht2] at h2
    rw [h1, h2, ← mul_assoc, ← mul_pow]
    congr 2
    ring
  rw [hsub]
  have hint :
      (∫ σ in (0 : ℝ)..1,
        Complex.ofReal ((Quadrature.hermiteCardinalLeft t₀ (t₀ + Δt) s j).eval (t₀ + Δt * σ)) *
          Complex.exp (Complex.I * (ω : ℂ) * ((t₀ + Δt * σ : ℝ) : ℂ))) =
      ((Δt : ℂ) ^ j * Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ))) *
        ∫ σ in (0 : ℝ)..1,
          Complex.ofReal ((Quadrature.hermiteCardinalLeft 0 1 s j).eval σ) *
            Complex.exp (Complex.I * ((ω * Δt : ℝ) : ℂ) * (σ : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [hcard σ]
    push_cast
    rw [show Complex.I * (ω : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) * (σ : ℂ)) =
        Complex.I * (ω : ℂ) * (t₀ : ℂ) + Complex.I * ((ω : ℂ) * (Δt : ℂ)) * (σ : ℂ) by ring,
      Complex.exp_add]
    ring
  rw [hint, pow_succ]
  ring

private lemma filonRescaledWeightRight_eq_unit {t₀ Δt : ℝ} (hΔt : 0 < Δt) (s j : ℕ) (ω : ℝ) :
    Quadrature.filonRescaledWeightRight t₀ (t₀ + Δt) s j ω =
      (Δt : ℂ) ^ (j + 1) * Complex.exp (Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ)) *
        Quadrature.filonUnitWeightRight s j (ω * Δt) := by
  have ht : t₀ < t₀ + Δt := lt_add_of_pos_right t₀ hΔt
  rw [Quadrature.filonRescaledWeightRight_eq_integral ht s j ω, Quadrature.filonUnitWeightRight_def]
  have hcomp := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun t : ℝ ↦
      Complex.ofReal ((Quadrature.hermiteCardinalRight t₀ (t₀ + Δt) s j).eval t) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
    hΔt.ne' t₀
  have hlo : Δt * 0 + t₀ = t₀ := by ring
  have hhi : Δt * 1 + t₀ = t₀ + Δt := by ring
  rw [hlo, hhi] at hcomp
  have hsub :
      (∫ t in t₀..(t₀ + Δt),
        Complex.ofReal ((Quadrature.hermiteCardinalRight t₀ (t₀ + Δt) s j).eval t) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      (Δt : ℂ) * ∫ σ in (0 : ℝ)..1,
        Complex.ofReal ((Quadrature.hermiteCardinalRight t₀ (t₀ + Δt) s j).eval (t₀ + Δt * σ)) *
          Complex.exp (Complex.I * (ω : ℂ) * ((t₀ + Δt * σ : ℝ) : ℂ)) := by
    have hcomp' :
        (Δt : ℂ) * (Δt⁻¹ • ∫ t in t₀..(t₀ + Δt),
          Complex.ofReal ((Quadrature.hermiteCardinalRight t₀ (t₀ + Δt) s j).eval t) *
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
        (Δt : ℂ) * ∫ σ in (0 : ℝ)..1,
          Complex.ofReal ((Quadrature.hermiteCardinalRight t₀ (t₀ + Δt) s j).eval (Δt * σ + t₀)) *
            Complex.exp (Complex.I * (ω : ℂ) * ((Δt * σ + t₀ : ℝ) : ℂ)) := by
      rw [hcomp]
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΔt.ne'), one_mul] at hcomp'
    simpa [add_comm, mul_comm] using hcomp'
  have hcard : ∀ σ : ℝ,
      (Quadrature.hermiteCardinalRight t₀ (t₀ + Δt) s j).eval (t₀ + Δt * σ) =
        Δt ^ j * (Quadrature.hermiteCardinalRight 0 1 s j).eval σ := by
    intro σ
    have hh_ne : Δt / 2 ≠ 0 := by linarith
    have h1 := Quadrature.hermiteCardinalRight_affine_symm (t₀ + Δt / 2) hh_ne s j (2 * σ - 1)
    have h2 := Quadrature.hermiteCardinalRight_affine_symm ((1 : ℝ) / 2) one_half_pos.ne' s j
      (2 * σ - 1)
    have ha1 : t₀ + Δt / 2 - Δt / 2 = t₀ := by ring
    have hb1 : t₀ + Δt / 2 + Δt / 2 = t₀ + Δt := by ring
    have ht1 : t₀ + Δt / 2 + Δt / 2 * (2 * σ - 1) = t₀ + Δt * σ := by ring
    have ha2 : (1 : ℝ) / 2 - 1 / 2 = 0 := by ring
    have hb2 : (1 : ℝ) / 2 + 1 / 2 = 1 := by ring
    have ht2 : (1 : ℝ) / 2 + 1 / 2 * (2 * σ - 1) = σ := by ring
    rw [ha1, hb1, ht1] at h1
    rw [ha2, hb2, ht2] at h2
    rw [h1, h2, ← mul_assoc, ← mul_pow]
    congr 2
    ring
  rw [hsub]
  have hint :
      (∫ σ in (0 : ℝ)..1,
        Complex.ofReal ((Quadrature.hermiteCardinalRight t₀ (t₀ + Δt) s j).eval (t₀ + Δt * σ)) *
          Complex.exp (Complex.I * (ω : ℂ) * ((t₀ + Δt * σ : ℝ) : ℂ))) =
      ((Δt : ℂ) ^ j * Complex.exp (Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ))) *
        ∫ σ in (0 : ℝ)..1,
          Complex.ofReal ((Quadrature.hermiteCardinalRight 0 1 s j).eval σ) *
            Complex.exp (Complex.I * ((ω * Δt : ℝ) : ℂ) * ((σ - 1 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    rw [hcard σ]
    push_cast
    rw [show Complex.I * (ω : ℂ) * ((t₀ : ℂ) + (Δt : ℂ) * (σ : ℂ)) =
        Complex.I * (ω : ℂ) * ((t₀ : ℂ) + (Δt : ℂ)) +
          Complex.I * ((ω : ℂ) * (Δt : ℂ)) * ((σ : ℂ) - 1) by ring,
      Complex.exp_add]
    ring
  rw [hint, pow_succ]
  ring

/-- Dahlquist step equation (`lines 514–565`): on `[t₀, t₀ + Δt]` (`Δt > 0`), substituting
$f^{(j)}(t_0) = \kappa^j y_0 e^{-\mathrm{i}\omega t_0}$ and
$f^{(j)}(t_0 + \Delta t) = \kappa^j y_1 e^{-\mathrm{i}\omega(t_0 + \Delta t)}$ with
$\kappa = \lambda - \mathrm{i}\omega$, $z = \lambda\Delta t$, and $\varphi = \omega\Delta t$
gives $y_1 = y_0 + \lambda \mathcal{Q}_\omega^s[f] \iff
Q_s(z, \varphi) y_1 = P_s(z, \varphi) y_0$. -/
theorem filon_dahlquist_step_eq {t₀ Δt : ℝ} (hΔt : 0 < Δt) (s : ℕ) (lam : ℂ) (ω : ℝ)
    (y₀ y₁ : ℂ) :
    let κ : ℂ := lam - Complex.I * (ω : ℂ)
    let f₀ : ℂ := y₀ * Complex.exp (-Complex.I * (ω : ℂ) * (t₀ : ℂ))
    let f₁ : ℂ := y₁ * Complex.exp (-Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ))
    (y₁ = y₀ + lam * ∑ j ∈ Finset.range (s + 1),
      (Quadrature.filonRescaledWeightLeft t₀ (t₀ + Δt) s j ω * (κ ^ j * f₀) +
        Quadrature.filonRescaledWeightRight t₀ (t₀ + Δt) s j ω * (κ ^ j * f₁))) ↔
    filonStabilityQ s (lam * (Δt : ℂ)) (ω * Δt) * y₁ =
      filonStabilityP s (lam * (Δt : ℂ)) (ω * Δt) * y₀ := by
  intro κ f₀ f₁
  have hexp₀ : Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ)) *
      Complex.exp (-Complex.I * (ω : ℂ) * (t₀ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : Complex.I * (ω : ℂ) * (t₀ : ℂ) + -Complex.I * (ω : ℂ) * (t₀ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hexp₁ : Complex.exp (Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ) +
        -Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hk_hat : κ * (Δt : ℂ) = lam * (Δt : ℂ) - Complex.I * ((ω * Δt : ℝ) : ℂ) := by
    dsimp only [κ]; push_cast; ring
  have hsum_eq :
      (lam * ∑ j ∈ Finset.range (s + 1),
        (Quadrature.filonRescaledWeightLeft t₀ (t₀ + Δt) s j ω * (κ ^ j * f₀) +
          Quadrature.filonRescaledWeightRight t₀ (t₀ + Δt) s j ω * (κ ^ j * f₁))) =
      ((lam * (Δt : ℂ)) * ∑ j ∈ Finset.range (s + 1),
        Quadrature.filonUnitWeightLeft s j (ω * Δt) *
          (lam * (Δt : ℂ) - Complex.I * ((ω * Δt : ℝ) : ℂ)) ^ j) * y₀ +
      ((lam * (Δt : ℂ)) * ∑ j ∈ Finset.range (s + 1),
        (-1 : ℂ) ^ j * star (Quadrature.filonUnitWeightLeft s j (ω * Δt)) *
          (lam * (Δt : ℂ) - Complex.I * ((ω * Δt : ℝ) : ℂ)) ^ j) * y₁ := by
    have hterm : ∀ j ∈ Finset.range (s + 1),
        lam * (Quadrature.filonRescaledWeightLeft t₀ (t₀ + Δt) s j ω * (κ ^ j * f₀) +
          Quadrature.filonRescaledWeightRight t₀ (t₀ + Δt) s j ω * (κ ^ j * f₁)) =
        (lam * (Δt : ℂ)) * (Quadrature.filonUnitWeightLeft s j (ω * Δt) *
          (lam * (Δt : ℂ) - Complex.I * ((ω * Δt : ℝ) : ℂ)) ^ j) * y₀ +
        (lam * (Δt : ℂ)) * ((-1 : ℂ) ^ j * star (Quadrature.filonUnitWeightLeft s j (ω * Δt)) *
          (lam * (Δt : ℂ) - Complex.I * ((ω * Δt : ℝ) : ℂ)) ^ j) * y₁ := fun j _ ↦ by
      rw [filonRescaledWeightLeft_eq_unit hΔt s j ω, filonRescaledWeightRight_eq_unit hΔt s j ω,
        Quadrature.filonUnitWeightRight_eq_conj_filonUnitWeightLeft s j (ω * Δt)]
      dsimp only [f₀, f₁]
      have hL : (Δt : ℂ) ^ (j + 1) * Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ)) *
          Quadrature.filonUnitWeightLeft s j (ω * Δt) *
          (κ ^ j * (y₀ * Complex.exp (-Complex.I * (ω : ℂ) * (t₀ : ℂ)))) =
          (Δt : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ)) *
            Complex.exp (-Complex.I * (ω : ℂ) * (t₀ : ℂ))) *
            Quadrature.filonUnitWeightLeft s j (ω * Δt) * (κ * (Δt : ℂ)) ^ j * y₀ := by
        rw [pow_succ', mul_pow]; ring
      have hR : (Δt : ℂ) ^ (j + 1) * Complex.exp (Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ j * star (Quadrature.filonUnitWeightLeft s j (ω * Δt))) *
          (κ ^ j * (y₁ * Complex.exp (-Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ)))) =
          (Δt : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (ω : ℂ) * ((t₀ + Δt : ℝ) : ℂ))) *
            ((-1 : ℂ) ^ j * star (Quadrature.filonUnitWeightLeft s j (ω * Δt))) *
            (κ * (Δt : ℂ)) ^ j * y₁ := by
        rw [pow_succ', mul_pow]; ring
      rw [mul_add, hL, hR, hexp₀, hexp₁, hk_hat]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum_eq, filonStabilityP_def, filonStabilityQ_def]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-! ### 2. Second-Order ($s = 0$) A-Stability -/

private lemma hasDerivAt_cexp_I_phi_mul (φ σ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ) * (t : ℂ)))
      (Complex.I * (φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ))) σ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (φ : ℂ) * (t : ℂ))
      (Complex.I * (φ : ℂ)) σ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt (x := σ)).hasDerivAt).const_mul (Complex.I * (φ : ℂ))
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

/-- Closed-form evaluation of
$\gamma_0^0(\varphi) = \int_0^1 (1 - \sigma) e^{\mathrm{i}\varphi\sigma}\,\mathrm{d}\sigma
= -\frac{e^{\mathrm{i}\varphi} - 1 - \mathrm{i}\varphi}{\varphi^2}$ for $\varphi \ne 0$
(`line 572`). -/
theorem filonUnitWeightLeft_zero_zero_eq {φ : ℝ} (hφ : φ ≠ 0) :
    Quadrature.filonUnitWeightLeft 0 0 φ =
      -(Complex.exp (Complex.I * (φ : ℂ)) - 1 - Complex.I * (φ : ℂ)) / ((φ : ℂ) ^ 2) := by
  rw [Quadrature.filonUnitWeightLeft_def, Quadrature.hermiteCardinalLeft_zero_zero]
  set α : ℂ := Complex.I * (φ : ℂ)
  have hα : α ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hφ)
  have hα_sq : α ^ 2 = -((φ : ℂ) ^ 2) := by
    dsimp only [α]
    calc (Complex.I * (φ : ℂ)) ^ 2 = Complex.I ^ 2 * (φ : ℂ) ^ 2 := by ring
      _ = -((φ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  let F : ℝ → ℂ := fun σ ↦
    (((1 - (σ : ℂ)) * α + 1) / α ^ 2) * Complex.exp (α * (σ : ℂ))
  have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Complex.ofReal ((1 - (Polynomial.X : Polynomial ℝ)).eval σ) *
        Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ))) σ := fun σ _ ↦ by
    have hσ : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 σ := by
      simpa using (hasDerivAt_id σ).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ ↦ ((1 - (t : ℂ)) * α + 1) / α ^ 2) (-α / α ^ 2) σ := by
      simpa using (((hσ.const_sub (1 : ℂ)).mul_const α).add_const 1).div_const (α ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
        (α * Complex.exp (α * (σ : ℂ))) σ := hasDerivAt_cexp_I_phi_mul φ σ
    convert h1.mul h2 using 1
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Complex.ofReal_sub,
      Complex.ofReal_one]
    dsimp only [α]
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hφ]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by
      have hc : Continuous (fun σ : ℝ ↦
          Complex.ofReal ((1 - (Polynomial.X : Polynomial ℝ)).eval σ) *
            Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ))) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
        fun_prop
      exact hc.intervalIntegrable 0 1)
  rw [hint]
  dsimp only [F]
  rw [hα_sq]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_self, zero_mul, zero_add, mul_one,
    sub_zero, one_mul, mul_zero, Complex.exp_zero]
  field_simp [Complex.ofReal_ne_zero.mpr hφ]
  ring

/-- Closed form of $P_0(z, \varphi)$ for $\varphi \ne 0$:
$P_0(z, \varphi) = 1 - z (e^{\mathrm{i}\varphi} - 1 - \mathrm{i}\varphi) / \varphi^2$
(`line 575`). -/
theorem filonStabilityP_zero_eq {φ : ℝ} (hφ : φ ≠ 0) (z : ℂ) :
    filonStabilityP 0 z φ =
      1 - z * (Complex.exp (Complex.I * (φ : ℂ)) - 1 - Complex.I * (φ : ℂ)) / ((φ : ℂ) ^ 2) := by
  rw [filonStabilityP_def, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    filonUnitWeightLeft_zero_zero_eq hφ]
  ring

/-- Closed form of $Q_0(z, \varphi)$ for $\varphi \ne 0$:
$Q_0(z, \varphi) = 1 + z (e^{-\mathrm{i}\varphi} - 1 + \mathrm{i}\varphi) / \varphi^2$
(`line 575`). -/
theorem filonStabilityQ_zero_eq {φ : ℝ} (hφ : φ ≠ 0) (z : ℂ) :
    filonStabilityQ 0 z φ =
      1 + z * (Complex.exp (-Complex.I * (φ : ℂ)) - 1 + Complex.I * (φ : ℂ)) / ((φ : ℂ) ^ 2) := by
  rw [filonStabilityQ_eq_star_P, filonStabilityP_zero_eq hφ]
  simp only [Complex.star_def, map_sub, map_one, map_div₀, map_mul, map_neg, map_pow,
    ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- Norm-squared difference identity for $s = 0$ (`line 583`): for all $\varphi \in \mathbb{R}$
and $z \in \mathbb{C}$,
$\|\varphi^2 P_0(z, \varphi)\|^2 - \|\varphi^2 Q_0(z, \varphi)\|^2 =
4 \varphi^2 (1 - \cos\varphi) \Re(z)$. -/
theorem filonStability_s0_norm_sq_sub {φ : ℝ} (hφ : φ ≠ 0) (z : ℂ) :
    ‖((φ : ℂ) ^ 2) * filonStabilityP 0 z φ‖ ^ 2 -
      ‖((φ : ℂ) ^ 2) * filonStabilityQ 0 z φ‖ ^ 2 =
      4 * φ ^ 2 * (1 - Real.cos φ) * z.re := by
  have hφc : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
  set β : ℂ := Complex.exp (Complex.I * (φ : ℂ)) - 1 - Complex.I * (φ : ℂ)
  have hβ_star : star β = Complex.exp (-Complex.I * (φ : ℂ)) - 1 + Complex.I * (φ : ℂ) := by
    dsimp only [β]
    simp only [Complex.star_def, map_sub, map_one, map_mul, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have hP : ((φ : ℂ) ^ 2) * filonStabilityP 0 z φ = ((φ : ℂ) ^ 2) - z * β := by
    rw [filonStabilityP_zero_eq hφ]; dsimp only [β]; field_simp [hφc]
  have hQ : ((φ : ℂ) ^ 2) * filonStabilityQ 0 z φ = ((φ : ℂ) ^ 2) + z * star β := by
    rw [filonStabilityQ_zero_eq hφ, hβ_star]; field_simp [hφc]
  have hβ_re : β.re = Real.cos φ - 1 := by
    dsimp only [β]
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
    ring
  rw [hP, hQ, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have hφ2_re : ((φ : ℂ) ^ 2).re = φ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hφ2_im : ((φ : ℂ) ^ 2).im = 0 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  simp only [Complex.star_def, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hφ2_re, hφ2_im]
  rw [hβ_re]
  ring

/-- **A-stability of the second-order ($s = 0$) Filon method** (`lines 585–589`):
for every $\varphi \ne 0$ and every $z \in \mathbb{C}$ with $\Re(z) \le 0$,
$\|P_0(z, \varphi)\| \le \|Q_0(z, \varphi)\|$. -/
theorem filonStability_s0_aStable {φ : ℝ} (hφ : φ ≠ 0) {z : ℂ} (hz : z.re ≤ 0) :
    ‖filonStabilityP 0 z φ‖ ≤ ‖filonStabilityQ 0 z φ‖ := by
  have hφ2_pos : 0 < φ ^ 2 := sq_pos_of_ne_zero hφ
  have hcos : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
  have hdiff := filonStability_s0_norm_sq_sub hφ z
  have hnonpos : ‖((φ : ℂ) ^ 2) * filonStabilityP 0 z φ‖ ^ 2 ≤
      ‖((φ : ℂ) ^ 2) * filonStabilityQ 0 z φ‖ ^ 2 := by
    have hrhs : 4 * φ ^ 2 * (1 - Real.cos φ) * z.re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hz
    linarith
  have hle_scaled : ‖((φ : ℂ) ^ 2) * filonStabilityP 0 z φ‖ ≤
      ‖((φ : ℂ) ^ 2) * filonStabilityQ 0 z φ‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnonpos
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hle_scaled
  exact le_of_mul_le_mul_left hle_scaled hφ2_pos

/-- Imaginary-axis unitarity for $s = 0$ (`line 589`): when $\Re(z) = 0$,
$\|P_0(z, \varphi)\| = \|Q_0(z, \varphi)\|$. -/
theorem filonStability_s0_unitary_of_re_eq_zero {φ : ℝ} (hφ : φ ≠ 0) {z : ℂ} (hz : z.re = 0) :
    ‖filonStabilityP 0 z φ‖ = ‖filonStabilityQ 0 z φ‖ := by
  apply le_antisymm (filonStability_s0_aStable hφ hz.le)
  have hφ2_pos : 0 < φ ^ 2 := sq_pos_of_ne_zero hφ
  have hdiff := filonStability_s0_norm_sq_sub hφ z
  rw [hz, mul_zero] at hdiff
  have hge_scaled : ‖((φ : ℂ) ^ 2) * filonStabilityQ 0 z φ‖ ≤
      ‖((φ : ℂ) ^ 2) * filonStabilityP 0 z φ‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hge_scaled
  exact le_of_mul_le_mul_left hge_scaled hφ2_pos

/-- Pole location for $s = 0$ (`line 591`): the unique pole $z_{\mathrm{pole}} =
-\varphi^2 / \overline{\beta(\varphi)}$ of $P_0/Q_0$ satisfies
$\Re(z_{\mathrm{pole}}) = \frac{\varphi^2}{\|\beta(\varphi)\|^2}(1 - \cos\varphi) \ge 0$. -/
theorem filonStability_s0_pole_re_nonneg (φ : ℝ) :
    let β : ℂ := Complex.exp (Complex.I * (φ : ℂ)) - 1 - Complex.I * (φ : ℂ)
    0 ≤ (-((φ : ℂ) ^ 2) / star β).re ∧
      (-((φ : ℂ) ^ 2) / star β).re =
        φ ^ 2 / Complex.normSq β * (1 - Real.cos φ) := by
  intro β
  have hβ_re : β.re = Real.cos φ - 1 := by
    dsimp only [β]
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
    ring
  have hre : (-((φ : ℂ) ^ 2) / star β).re = φ ^ 2 / Complex.normSq β * (1 - Real.cos φ) := by
    rw [Complex.star_def, Complex.div_re, Complex.normSq_conj, Complex.conj_re]
    have hφ2_re : ((φ : ℂ) ^ 2).re = φ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hφ2_im : ((φ : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    simp only [Complex.neg_re, Complex.neg_im, hφ2_re, hφ2_im]
    rw [hβ_re]
    ring
  refine ⟨?_, hre⟩
  rw [hre]
  have h1 : 0 ≤ φ ^ 2 / Complex.normSq β := div_nonneg (sq_nonneg φ) (Complex.normSq_nonneg β)
  have h2 : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
  exact mul_nonneg h1 h2

/-! ### 3. Fourth-Order ($s = 1$) A-Stability via Routh–Hurwitz -/

private lemma integral_poly_deg3_cexp {φ : ℝ} (hφ : φ ≠ 0) (c₀ c₁ c₂ c₃ : ℂ) :
    (∫ σ in (0 : ℝ)..1,
      (c₀ + c₁ * (σ : ℂ) + c₂ * (σ : ℂ) ^ 2 + c₃ * (σ : ℂ) ^ 3) *
        Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ))) =
      let α : ℂ := Complex.I * (φ : ℂ)
      (((c₀ + c₁ + c₂ + c₃) * α ^ 3 - (c₁ + 2 * c₂ + 3 * c₃) * α ^ 2 +
          (2 * c₂ + 6 * c₃) * α - 6 * c₃) * Complex.exp α -
        (c₀ * α ^ 3 - c₁ * α ^ 2 + 2 * c₂ * α - 6 * c₃)) / α ^ 4 := by
  set α : ℂ := Complex.I * (φ : ℂ)
  let P : ℝ → ℂ := fun σ ↦
    ((c₀ + c₁ * (σ : ℂ) + c₂ * (σ : ℂ) ^ 2 + c₃ * (σ : ℂ) ^ 3) * α ^ 3 -
      (c₁ + 2 * c₂ * (σ : ℂ) + 3 * c₃ * (σ : ℂ) ^ 2) * α ^ 2 +
      (2 * c₂ + 6 * c₃ * (σ : ℂ)) * α - 6 * c₃) / α ^ 4 * Complex.exp (α * (σ : ℂ))
  have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt P
        ((c₀ + c₁ * (σ : ℂ) + c₂ * (σ : ℂ) ^ 2 + c₃ * (σ : ℂ) ^ 3) *
          Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ))) σ := fun σ _ ↦ by
    have hσ : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 σ := by
      simpa using (hasDerivAt_id σ).ofReal_comp
    have hσ2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (σ : ℂ)) σ := by
      convert (hσ.mul hσ) using 1
      · ext t; simp [sq]
      · ring
    have hσ3 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 3) (3 * (σ : ℂ) ^ 2) σ := by
      convert (hσ2.mul hσ) using 1
      · ext t; dsimp [Pi.mul_apply]; ring
      · ring
    have hp0 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * (t : ℂ) + c₂ * (t : ℂ) ^ 2 + c₃ * (t : ℂ) ^ 3)
        (0 + c₁ * 1 + c₂ * (2 * (σ : ℂ)) + c₃ * (3 * (σ : ℂ) ^ 2)) σ :=
      (((hasDerivAt_const σ c₀).add (hσ.const_mul c₁)).add
        (hσ2.const_mul c₂)).add (hσ3.const_mul c₃)
    have hp1 : HasDerivAt (fun t : ℝ ↦ c₁ + 2 * c₂ * (t : ℂ) + 3 * c₃ * (t : ℂ) ^ 2)
        (0 + 2 * c₂ * 1 + 3 * c₃ * (2 * (σ : ℂ))) σ :=
      ((hasDerivAt_const σ c₁).add (hσ.const_mul (2 * c₂))).add
        (hσ2.const_mul (3 * c₃))
    have hp2 : HasDerivAt (fun t : ℝ ↦ 2 * c₂ + 6 * c₃ * (t : ℂ)) (0 + 6 * c₃ * 1) σ :=
      (hasDerivAt_const σ (2 * c₂)).add (hσ.const_mul (6 * c₃))
    have hpoly : HasDerivAt
        (fun t : ℝ ↦
          ((c₀ + c₁ * (t : ℂ) + c₂ * (t : ℂ) ^ 2 + c₃ * (t : ℂ) ^ 3) * α ^ 3 -
            (c₁ + 2 * c₂ * (t : ℂ) + 3 * c₃ * (t : ℂ) ^ 2) * α ^ 2 +
            (2 * c₂ + 6 * c₃ * (t : ℂ)) * α - 6 * c₃) / α ^ 4)
        (((0 + c₁ * 1 + c₂ * (2 * (σ : ℂ)) + c₃ * (3 * (σ : ℂ) ^ 2)) * α ^ 3 -
            (0 + 2 * c₂ * 1 + 3 * c₃ * (2 * (σ : ℂ))) * α ^ 2 +
            (0 + 6 * c₃ * 1) * α) / α ^ 4) σ :=
      ((((hp0.mul_const (α ^ 3)).sub (hp1.mul_const (α ^ 2))).add
        (hp2.mul_const α)).sub_const (6 * c₃)).div_const (α ^ 4)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
        (α * Complex.exp (α * (σ : ℂ))) σ := hasDerivAt_cexp_I_phi_mul φ σ
    convert hpoly.mul hexp using 1
    dsimp only [α]
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hφ]
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by
      have hc : Continuous (fun σ : ℝ ↦
          (c₀ + c₁ * (σ : ℂ) + c₂ * (σ : ℂ) ^ 2 + c₃ * (σ : ℂ) ^ 3) *
            Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ))) := by fun_prop
      exact hc.intervalIntegrable 0 1)
  rw [hint]
  dsimp only [P]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, one_pow, mul_zero, zero_pow,
    Ne.eq_def, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero, Complex.exp_zero]
  ring

/-- Real part $R_1(\varphi) = 4\varphi^2 + 12 + (2\varphi^2 - 12)\cos\varphi - 12\varphi\sin\varphi$
for $s = 1$ Filon stability (`line 605`). -/
noncomputable def filonStabilityS1R1 (φ : ℝ) : ℝ :=
  4 * φ ^ 2 + 12 + (2 * φ ^ 2 - 12) * Real.cos φ - 12 * φ * Real.sin φ

/-- Imaginary part $I_1(\varphi) = 2\varphi^3 + 12\varphi\cos\varphi + (2\varphi^2 - 12)\sin\varphi$
for $s = 1$ Filon stability (`line 607`). -/
noncomputable def filonStabilityS1I1 (φ : ℝ) : ℝ :=
  2 * φ ^ 3 + 12 * φ * Real.cos φ + (2 * φ ^ 2 - 12) * Real.sin φ

/-- Real part $R_2(\varphi) = 6 - \varphi^2 - 6\cos\varphi - 2\varphi\sin\varphi$
for $s = 1$ Filon stability (`line 606`). -/
noncomputable def filonStabilityS1R2 (φ : ℝ) : ℝ :=
  6 - φ ^ 2 - 6 * Real.cos φ - 2 * φ * Real.sin φ

/-- Imaginary part $I_2(\varphi) = 4\varphi + 2\varphi\cos\varphi - 6\sin\varphi$
for $s = 1$ Filon stability (`line 608`). -/
noncomputable def filonStabilityS1I2 (φ : ℝ) : ℝ :=
  4 * φ + 2 * φ * Real.cos φ - 6 * Real.sin φ

/-- First Routh–Hurwitz quantity
$G_1(\varphi) = R_1(\varphi) R_2(\varphi) + I_1(\varphi) I_2(\varphi)$ (`line 613`). -/
noncomputable def filonStabilityS1G1 (φ : ℝ) : ℝ :=
  filonStabilityS1R1 φ * filonStabilityS1R2 φ + filonStabilityS1I1 φ * filonStabilityS1I2 φ

/-- Second Routh–Hurwitz quantity
$G_2(\varphi) = R_1(\varphi) G_1(\varphi) - \varphi^4 I_2(\varphi)^2$ (`line 613`). -/
noncomputable def filonStabilityS1G2 (φ : ℝ) : ℝ :=
  filonStabilityS1R1 φ * filonStabilityS1G1 φ - φ ^ 4 * (filonStabilityS1I2 φ) ^ 2

/-- Closed form of $w_2(\varphi) = \gamma_1^1(\varphi)$ for $\varphi \ne 0$ (`line 600`):
$w_2(\varphi) = (R_2(\varphi) + \mathrm{i} I_2(\varphi)) / \varphi^4$. -/
theorem filonStability_s1_w2_eq {φ : ℝ} (hφ : φ ≠ 0) :
    Quadrature.filonUnitWeightLeft 1 1 φ =
      ((filonStabilityS1R2 φ : ℂ) + Complex.I * (filonStabilityS1I2 φ : ℂ)) / ((φ : ℂ) ^ 4) := by
  rw [Quadrature.filonUnitWeightLeft_def, Quadrature.hermiteCardinalLeft_one_one]
  have hcongr :
      (∫ σ in (0 : ℝ)..1,
        Complex.ofReal ((Polynomial.X * (1 - (Polynomial.X : Polynomial ℝ)) ^ 2).eval σ) *
          Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ))) =
      ∫ σ in (0 : ℝ)..1,
        ((0 : ℂ) + 1 * (σ : ℂ) + (-2 : ℂ) * (σ : ℂ) ^ 2 + 1 * (σ : ℂ) ^ 3) *
          Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ)) := by
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one]
    push_cast
    ring
  rw [hcongr, integral_poly_deg3_cexp hφ 0 1 (-2) 1]
  have hα4 : (Complex.I * (φ : ℂ)) ^ 4 = (φ : ℂ) ^ 4 := by
    calc (Complex.I * (φ : ℂ)) ^ 4 = (Complex.I ^ 2) ^ 2 * (φ : ℂ) ^ 4 := by ring
      _ = (φ : ℂ) ^ 4 := by rw [Complex.I_sq]; ring
  dsimp only []
  rw [hα4]
  congr 1
  rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  dsimp only [filonStabilityS1R2, filonStabilityS1I2]
  calc
    (((0 + 1 + -2 + 1) * ((φ : ℂ) * Complex.I) ^ 3 -
        (1 + 2 * -2 + 3 * 1) * ((φ : ℂ) * Complex.I) ^ 2 +
        (2 * -2 + 6 * 1) * ((φ : ℂ) * Complex.I) - 6 * 1) *
      (Complex.cos ↑φ + Complex.sin ↑φ * Complex.I) -
      (0 * ((φ : ℂ) * Complex.I) ^ 3 - 1 * ((φ : ℂ) * Complex.I) ^ 2 +
        2 * -2 * ((φ : ℂ) * Complex.I) - 6 * 1))
      = (-6 + 2 * (φ : ℂ) * Complex.I) * (Complex.cos ↑φ + Complex.sin ↑φ * Complex.I) +
          ((φ : ℂ) ^ 2 * Complex.I ^ 2 + 4 * (φ : ℂ) * Complex.I + 6) := by ring
    _ = (-6 + 2 * (φ : ℂ) * Complex.I) * (Complex.cos ↑φ + Complex.sin ↑φ * Complex.I) +
          (-((φ : ℂ) ^ 2) + 4 * (φ : ℂ) * Complex.I + 6) := by rw [Complex.I_sq]; ring
    _ = ((6 - φ ^ 2 - 6 * Real.cos φ - 2 * φ * Real.sin φ : ℝ) : ℂ) +
          Complex.I * ((4 * φ + 2 * φ * Real.cos φ - 6 * Real.sin φ : ℝ) : ℂ) := by
        push_cast
        linear_combination (2 * (φ : ℂ) * Complex.sin ↑φ) * Complex.I_sq

/-- Closed form of $w_1(\varphi) = \gamma_0^1(\varphi) - \mathrm{i}\varphi \gamma_1^1(\varphi)$
for $\varphi \ne 0$ (`line 601`):
$w_1(\varphi) = (R_1(\varphi) + \mathrm{i} I_1(\varphi)) / \varphi^4$. -/
theorem filonStability_s1_w1_eq {φ : ℝ} (hφ : φ ≠ 0) :
    Quadrature.filonUnitWeightLeft 1 0 φ -
        Complex.I * (φ : ℂ) * Quadrature.filonUnitWeightLeft 1 1 φ =
      ((filonStabilityS1R1 φ : ℂ) + Complex.I * (filonStabilityS1I1 φ : ℂ)) / ((φ : ℂ) ^ 4) := by
  have hγ0 :
      Quadrature.filonUnitWeightLeft 1 0 φ =
        let α : ℂ := Complex.I * (φ : ℂ)
        (((6 * α - 12) * Complex.exp α - (α ^ 3 - 6 * α - 12)) / α ^ 4) := by
    rw [Quadrature.filonUnitWeightLeft_def, Quadrature.hermiteCardinalLeft_one_zero]
    have hcongr :
        (∫ σ in (0 : ℝ)..1,
          Complex.ofReal
            (((1 - (Polynomial.X : Polynomial ℝ)) ^ 2 * (1 + 2 * Polynomial.X)).eval σ) *
            Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ))) =
        ∫ σ in (0 : ℝ)..1,
          ((1 : ℂ) + 0 * (σ : ℂ) + (-3 : ℂ) * (σ : ℂ) ^ 2 + 2 * (σ : ℂ) ^ 3) *
            Complex.exp (Complex.I * (φ : ℂ) * (σ : ℂ)) := by
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
      push_cast
      ring
    rw [hcongr, integral_poly_deg3_cexp hφ 1 0 (-3) 2]
    dsimp only []
    ring
  rw [hγ0, filonStability_s1_w2_eq hφ]
  have hα4 : (Complex.I * (φ : ℂ)) ^ 4 = (φ : ℂ) ^ 4 := by
    calc (Complex.I * (φ : ℂ)) ^ 4 = (Complex.I ^ 2) ^ 2 * (φ : ℂ) ^ 4 := by ring
      _ = (φ : ℂ) ^ 4 := by rw [Complex.I_sq]; ring
  have hφc : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
  dsimp only []
  rw [hα4]
  field_simp [hφc]
  rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  dsimp only [filonStabilityS1R1, filonStabilityS1I1, filonStabilityS1R2, filonStabilityS1I2]
  push_cast
  ring_nf
  rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
  ring

/-- Quadratic expansion $P_1(z, \varphi) = 1 + w_1(\varphi) z + w_2(\varphi) z^2$ for
$\varphi \ne 0$ (`line 594`). -/
theorem filonStabilityP_one_eq {φ : ℝ} (hφ : φ ≠ 0) (z : ℂ) :
    filonStabilityP 1 z φ =
      1 + ((filonStabilityS1R1 φ : ℂ) + Complex.I * (filonStabilityS1I1 φ : ℂ)) /
            ((φ : ℂ) ^ 4) * z +
        ((filonStabilityS1R2 φ : ℂ) + Complex.I * (filonStabilityS1I2 φ : ℂ)) /
            ((φ : ℂ) ^ 4) * z ^ 2 := by
  rw [filonStabilityP_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_one]
  have h1 :
      1 + z * (Quadrature.filonUnitWeightLeft 1 0 φ +
        Quadrature.filonUnitWeightLeft 1 1 φ * (z - Complex.I * (φ : ℂ))) =
      1 + (Quadrature.filonUnitWeightLeft 1 0 φ -
        Complex.I * (φ : ℂ) * Quadrature.filonUnitWeightLeft 1 1 φ) * z +
        Quadrature.filonUnitWeightLeft 1 1 φ * z ^ 2 := by ring
  rw [h1, filonStability_s1_w1_eq hφ, filonStability_s1_w2_eq hφ]

private lemma linear_trig_nonneg_of_disc {a b c φ : ℝ} (ha : 0 ≤ a)
    (hdisc : b ^ 2 + c ^ 2 ≤ a ^ 2) :
    0 ≤ a + b * Real.cos φ + c * Real.sin φ := by
  have hcs : (b * Real.cos φ + c * Real.sin φ) ^ 2 ≤ a ^ 2 := by
    have h1 : (b * Real.cos φ + c * Real.sin φ) ^ 2 ≤
        (b ^ 2 + c ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
      nlinarith [sq_nonneg (b * Real.sin φ - c * Real.cos φ)]
    rw [Real.cos_sq_add_sin_sq, mul_one] at h1
    exact h1.trans hdisc
  have habs : |b * Real.cos φ + c * Real.sin φ| ≤ a := by
    have hsq := sq_le_sq.mp hcs
    rwa [abs_of_nonneg ha] at hsq
  linarith [(abs_le.mp habs).1]

/-- Strict positivity of $R_1(\varphi)$ for $\varphi \ne 0$:
$(4\varphi^2 + 12)^2 - (2\varphi^2 - 12)^2 - (-12\varphi)^2 = 12\varphi^4 > 0$. -/
theorem filonStability_s1_R1_pos {φ : ℝ} (hφ : φ ≠ 0) :
    0 < filonStabilityS1R1 φ := by
  dsimp only [filonStabilityS1R1]
  have ha : 0 < 4 * φ ^ 2 + 12 := by positivity
  have hdisc : (2 * φ ^ 2 - 12) ^ 2 + (-12 * φ) ^ 2 < (4 * φ ^ 2 + 12) ^ 2 := by
    have h4 : 0 < φ ^ 4 := by positivity
    nlinarith
  have hcs : ((2 * φ ^ 2 - 12) * Real.cos φ + (-12 * φ) * Real.sin φ) ^ 2 <
      (4 * φ ^ 2 + 12) ^ 2 := by
    have h1 : ((2 * φ ^ 2 - 12) * Real.cos φ + (-12 * φ) * Real.sin φ) ^ 2 ≤
        ((2 * φ ^ 2 - 12) ^ 2 + (-12 * φ) ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
      nlinarith [sq_nonneg ((2 * φ ^ 2 - 12) * Real.sin φ - (-12 * φ) * Real.cos φ)]
    rw [Real.cos_sq_add_sin_sq, mul_one] at h1
    exact lt_of_le_of_lt h1 hdisc
  have habs : |(2 * φ ^ 2 - 12) * Real.cos φ + (-12 * φ) * Real.sin φ| < 4 * φ ^ 2 + 12 := by
    have hsq := sq_lt_sq.mp hcs
    rwa [abs_of_pos ha] at hsq
  linarith [(abs_lt.mp habs).1]

/-- First Routh–Hurwitz trigonometric identity (`lines 616–623`):
$G_1(\varphi) = (4\varphi^4 + 24\varphi^2 + 144) + (2\varphi^4 + 48\varphi^2 - 144)\cos\varphi -
144\varphi\sin\varphi \ge 0$. -/
theorem filonStability_s1_G1_nonneg (φ : ℝ) :
    0 ≤ filonStabilityS1G1 φ := by
  have hG1 : filonStabilityS1G1 φ =
      (4 * φ ^ 4 + 24 * φ ^ 2 + 144) +
        (2 * φ ^ 4 + 48 * φ ^ 2 - 144) * Real.cos φ +
        (-144 * φ) * Real.sin φ := by
    dsimp only [filonStabilityS1G1, filonStabilityS1R1, filonStabilityS1I1,
      filonStabilityS1R2, filonStabilityS1I2]
    have hcs := Real.cos_sq_add_sin_sq φ
    linear_combination (12 * φ ^ 2 + 72) * hcs
  rw [hG1]
  refine linear_trig_nonneg_of_disc (by positivity) ?_
  have h8 : 0 ≤ 12 * φ ^ 8 := by positivity
  nlinarith

/-- Second Routh–Hurwitz sum-of-squares factorization (`line 627`):
$G_2(\varphi) = 108 \bigl((\varphi^2 + 4) + (\varphi^2 - 4)\cos\varphi - 4\varphi\sin\varphi\bigr)^2
\ge 0$. -/
theorem filonStability_s1_G2_eq_sq (φ : ℝ) :
    filonStabilityS1G2 φ =
      108 * ((φ ^ 2 + 4) + (φ ^ 2 - 4) * Real.cos φ - 4 * φ * Real.sin φ) ^ 2 := by
  dsimp only [filonStabilityS1G2, filonStabilityS1G1, filonStabilityS1R1, filonStabilityS1I1,
    filonStabilityS1R2, filonStabilityS1I2]
  have hcs := Real.cos_sq_add_sin_sq φ
  linear_combination
    ((12 * φ ^ 4 + 432 * φ ^ 2 + 864) +
      (24 * φ ^ 4 - 864) * Real.cos φ +
      (-144 * φ ^ 3 - 864 * φ) * Real.sin φ) * hcs

theorem filonStability_s1_G2_nonneg (φ : ℝ) :
    0 ≤ filonStabilityS1G2 φ := by
  rw [filonStability_s1_G2_eq_sq]
  positivity

/-- **A-stability of the fourth-order ($s = 1$) Filon method** (`lines 594–633`):
for every $\varphi \ne 0$ and every $z \in \mathbb{C}$ with $\Re(z) \le 0$,
$\|P_1(z, \varphi)\| \le \|Q_1(z, \varphi)\|$. -/
theorem filonStability_s1_aStable {φ : ℝ} (hφ : φ ≠ 0) {z : ℂ} (hz : z.re ≤ 0) :
    ‖filonStabilityP 1 z φ‖ ≤ ‖filonStabilityQ 1 z φ‖ := by
  have hφc : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
  set R1 := filonStabilityS1R1 φ
  set I1 := filonStabilityS1I1 φ
  set R2 := filonStabilityS1R2 φ
  set I2 := filonStabilityS1I2 φ
  set G1 := filonStabilityS1G1 φ
  set G2 := filonStabilityS1G2 φ
  have hP_sc : ∀ w : ℂ, ((φ : ℂ) ^ 4) * filonStabilityP 1 w φ =
      ((φ : ℂ) ^ 4) + ((R1 : ℂ) + Complex.I * (I1 : ℂ)) * w +
        ((R2 : ℂ) + Complex.I * (I2 : ℂ)) * w ^ 2 := fun w ↦ by
    rw [filonStabilityP_one_eq hφ w]; dsimp only [R1, I1, R2, I2]; field_simp [hφc]
  have hQ_eq : ((φ : ℂ) ^ 4) * filonStabilityQ 1 z φ =
      star (((φ : ℂ) ^ 4) * filonStabilityP 1 (-star z) φ) := by
    rw [filonStabilityQ_eq_star_P, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
  have hQ_sc : ((φ : ℂ) ^ 4) * filonStabilityQ 1 z φ =
      ((φ : ℂ) ^ 4) - ((R1 : ℂ) - Complex.I * (I1 : ℂ)) * z +
        ((R2 : ℂ) - Complex.I * (I2 : ℂ)) * z ^ 2 := by
    rw [hQ_eq, hP_sc (-star z)]
    simp only [Complex.star_def, map_add, map_mul, map_pow, map_neg,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hdiff :
      ‖((φ : ℂ) ^ 4) * filonStabilityQ 1 z φ‖ ^ 2 -
        ‖((φ : ℂ) ^ 4) * filonStabilityP 1 z φ‖ ^ 2 =
      -4 * z.re * (R1 * φ ^ 4 + G1 * (z.re ^ 2 + z.im ^ 2) - 2 * φ ^ 4 * I2 * z.im) := by
    rw [hP_sc z, hQ_sc, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    dsimp only [G1, filonStabilityS1G1]
    have hφ4_re : ((φ : ℂ) ^ 4).re = φ ^ 4 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hφ4_im : ((φ : ℂ) ^ 4).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, hφ4_re, hφ4_im]
    ring
  have hR1_pos : 0 < R1 := filonStability_s1_R1_pos hφ
  have hquad_nonneg :
      0 ≤ R1 * φ ^ 4 + G1 * (z.re ^ 2 + z.im ^ 2) - 2 * φ ^ 4 * I2 * z.im := by
    have hmul : R1 * (R1 * φ ^ 4 + G1 * (z.re ^ 2 + z.im ^ 2) - 2 * φ ^ 4 * I2 * z.im) =
        (R1 * φ ^ 2 - φ ^ 2 * I2 * z.im) ^ 2 + G2 * z.im ^ 2 + R1 * G1 * z.re ^ 2 := by
      dsimp only [G2, filonStabilityS1G2]
      ring
    have hG1 : 0 ≤ G1 := filonStability_s1_G1_nonneg φ
    have hG2 : 0 ≤ G2 := filonStability_s1_G2_nonneg φ
    have hrhs : 0 ≤ (R1 * φ ^ 2 - φ ^ 2 * I2 * z.im) ^ 2 + G2 * z.im ^ 2 + R1 * G1 * z.re ^ 2 :=
      by positivity
    rw [← hmul] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hR1_pos
  have hnonneg :
      0 ≤ ‖((φ : ℂ) ^ 4) * filonStabilityQ 1 z φ‖ ^ 2 -
        ‖((φ : ℂ) ^ 4) * filonStabilityP 1 z φ‖ ^ 2 := by
    rw [hdiff]
    exact mul_nonneg (by linarith) hquad_nonneg
  have hle_scaled : ‖((φ : ℂ) ^ 4) * filonStabilityP 1 z φ‖ ≤
      ‖((φ : ℂ) ^ 4) * filonStabilityQ 1 z φ‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hle_scaled
  have habs8 : 0 < |φ| ^ 4 := pow_pos (abs_pos.mpr hφ) 4
  exact le_of_mul_le_mul_left hle_scaled habs8

/-! ### 4. Global Error Accumulation (`\label{sec:global-error}`) -/

/-- Global error accumulation for a stable one-step method (`\Cref{sec:global-error}`,
`\eqref{eq:filon-global-error}`): if each step $\boldsymbol{\psi}_{n+1} = M_n \boldsymbol{\psi}_n$
satisfies $\|M_n \boldsymbol{v}\|_\infty \le (1 + L \Delta t)\|\boldsymbol{v}\|_\infty$ ($L \ge 0$,
$\Delta t \ge 0$) and has one-step local truncation error
$\|\boldsymbol{\psi}(t_{n+1}) - M_n \boldsymbol{\psi}(t_n)\|_\infty \le \tau$, then
$\|\boldsymbol{\psi}_n - \boldsymbol{\psi}(t_n)\|_\infty \le e^{L n \Delta t} n \tau$. -/
theorem filon_global_error_bound {N : ℕ} {L Δt τ : ℝ} (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hτ : 0 ≤ τ)
    (M : ℕ → (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (hstab : ∀ (n : ℕ) (v : Fin N → ℂ), ‖M n v‖ ≤ (1 + L * Δt) * ‖v‖)
    (ψ_exact ψ_num : ℕ → Fin N → ℂ)
    (hinit : ψ_num 0 = ψ_exact 0)
    (hstep : ∀ n : ℕ, ψ_num (n + 1) = M n (ψ_num n))
    (hlte : ∀ n : ℕ, ‖ψ_exact (n + 1) - M n (ψ_exact n)‖ ≤ τ) :
    ∀ n : ℕ, ‖ψ_num n - ψ_exact n‖ ≤ Real.exp (L * (n : ℝ) * Δt) * (n : ℝ) * τ := by
  have h1L : 1 ≤ 1 + L * Δt := by linarith [mul_nonneg hL hΔt]
  have h1L_le_exp : 1 + L * Δt ≤ Real.exp (L * Δt) := by
    have h := Real.add_one_le_exp (L * Δt)
    linarith
  have hrec : ∀ n : ℕ, ‖ψ_num n - ψ_exact n‖ ≤ (1 + L * Δt) ^ n * (n : ℝ) * τ := by
    intro n
    induction n with
    | zero => simp [hinit]
    | succ n ih =>
      have hsplit : ψ_num (n + 1) - ψ_exact (n + 1) =
          M n (ψ_num n - ψ_exact n) - (ψ_exact (n + 1) - M n (ψ_exact n)) := by
        rw [hstep n, map_sub]
        abel
      calc ‖ψ_num (n + 1) - ψ_exact (n + 1)‖
          ≤ ‖M n (ψ_num n - ψ_exact n)‖ + ‖ψ_exact (n + 1) - M n (ψ_exact n)‖ := by
              rw [hsplit]; exact norm_sub_le _ _
        _ ≤ (1 + L * Δt) * ‖ψ_num n - ψ_exact n‖ + τ :=
              add_le_add (hstab n _) (hlte n)
        _ ≤ (1 + L * Δt) * ((1 + L * Δt) ^ n * (n : ℝ) * τ) + τ := by
              gcongr
        _ ≤ (1 + L * Δt) ^ (n + 1) * (n : ℝ) * τ + (1 + L * Δt) ^ (n + 1) * 1 * τ := by
              have hpow : 1 ≤ (1 + L * Δt) ^ (n + 1) := one_le_pow₀ h1L
              have hτ_le : τ ≤ (1 + L * Δt) ^ (n + 1) * 1 * τ := by nlinarith
              have hmul_eq :
                  (1 + L * Δt) * ((1 + L * Δt) ^ n * (n : ℝ) * τ) =
                    (1 + L * Δt) ^ (n + 1) * (n : ℝ) * τ := by
                rw [pow_succ']; ring
              linarith
        _ = (1 + L * Δt) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * τ := by
              push_cast; ring
  intro n
  calc ‖ψ_num n - ψ_exact n‖
      ≤ (1 + L * Δt) ^ n * (n : ℝ) * τ := hrec n
    _ ≤ (Real.exp (L * Δt)) ^ n * (n : ℝ) * τ := by
          gcongr
    _ = Real.exp (L * (n : ℝ) * Δt) * (n : ℝ) * τ := by
          rw [← Real.exp_nat_mul, show (n : ℝ) * (L * Δt) = L * (n : ℝ) * Δt by ring]

/-- Global $\mathcal{O}(\Delta t^s \min(\Delta t^{s+2}, \omega_{\min}^{-s-2}))$ error bound
(`lines 636–640`) for the Filon method on `[0, T]` with $n \Delta t \le T$ ($\Delta t > 0$):
combining stability with `Papers.arxiv_2607_13580.filon_timestep_local_error` yields
$\|\boldsymbol{\psi}_n - \boldsymbol{\psi}(t_n)\|_\infty \le
T e^{L T} N C_s G_{\max}^{2s+2} \Delta t^s \min(\Delta t^{s+2}, \omega_{\min}^{-s-2})$. -/
theorem filon_global_error_order {N : ℕ} {L T Δt Gmax : ℝ} (hL : 0 ≤ L) (hΔt : 0 < Δt)
    (hG : 0 ≤ Gmax) (s : ℕ) (ω : Fin N → ℝ)
    (M : ℕ → (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (hstab : ∀ (n : ℕ) (v : Fin N → ℂ), ‖M n v‖ ≤ (1 + L * Δt) * ‖v‖)
    (ψ_exact ψ_num : ℕ → Fin N → ℂ)
    (hinit : ψ_num 0 = ψ_exact 0)
    (hstep : ∀ n : ℕ, ψ_num (n + 1) = M n (ψ_num n))
    (hlte : ∀ n : ℕ,
      ‖ψ_exact (n + 1) - M n (ψ_exact n)‖ ≤
        (N : ℝ) * filonConstant s * Gmax * Δt ^ (s + 1) *
          filonScaleMin Δt s (filonFreqMin ω))
    {n : ℕ} (hnT : (n : ℝ) * Δt ≤ T) :
    ‖ψ_num n - ψ_exact n‖ ≤
      T * Real.exp (L * T) * (N : ℝ) * filonConstant s * Gmax * Δt ^ s *
        filonScaleMin Δt s (filonFreqMin ω) := by
  have hT0 : 0 ≤ T := le_trans (by positivity) hnT
  have hC0 : 0 ≤ filonConstant s := filonConstant_nonneg s
  have hsc0 : 0 ≤ filonScaleMin Δt s (filonFreqMin ω) := filonScaleMin_nonneg hΔt.le s _
  have hτ0 : 0 ≤ (N : ℝ) * filonConstant s * Gmax * Δt ^ (s + 1) *
      filonScaleMin Δt s (filonFreqMin ω) := by positivity
  have hbound := filon_global_error_bound hL hΔt.le hτ0 M hstab ψ_exact ψ_num hinit hstep hlte n
  have hexp_le : Real.exp (L * (n : ℝ) * Δt) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖ψ_num n - ψ_exact n‖
      ≤ Real.exp (L * (n : ℝ) * Δt) * (n : ℝ) *
          ((N : ℝ) * filonConstant s * Gmax * Δt ^ (s + 1) *
            filonScaleMin Δt s (filonFreqMin ω)) := hbound
    _ = ((n : ℝ) * Δt) * Real.exp (L * (n : ℝ) * Δt) * (N : ℝ) * filonConstant s * Gmax *
          Δt ^ s * filonScaleMin Δt s (filonFreqMin ω) := by
          rw [pow_succ]; ring
    _ ≤ T * Real.exp (L * T) * (N : ℝ) * filonConstant s * Gmax * Δt ^ s *
          filonScaleMin Δt s (filonFreqMin ω) := by
          gcongr

/-- Global $\mathcal{O}(\Delta t^s \min(\Delta t^{s+2}, \tilde{\omega}_{\min}^{-s-2}))$ error bound
(`line 640`) for the Controlled Filon method with $n \Delta t \le T$ ($\Delta t > 0$). -/
theorem controlledFilon_global_error_order {N : ℕ} {L T Δt Gmax ω_mod_min : ℝ} (hL : 0 ≤ L)
    (hΔt : 0 < Δt) (hG : 0 ≤ Gmax) (s : ℕ)
    (M : ℕ → (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (hstab : ∀ (n : ℕ) (v : Fin N → ℂ), ‖M n v‖ ≤ (1 + L * Δt) * ‖v‖)
    (ψ_exact ψ_num : ℕ → Fin N → ℂ)
    (hinit : ψ_num 0 = ψ_exact 0)
    (hstep : ∀ n : ℕ, ψ_num (n + 1) = M n (ψ_num n))
    (hlte : ∀ n : ℕ,
      ‖ψ_exact (n + 1) - M n (ψ_exact n)‖ ≤
        filonConstant s * Gmax * Δt ^ (s + 1) * filonScaleMin Δt s ω_mod_min)
    {n : ℕ} (hnT : (n : ℝ) * Δt ≤ T) :
    ‖ψ_num n - ψ_exact n‖ ≤
      T * Real.exp (L * T) * filonConstant s * Gmax * Δt ^ s *
        filonScaleMin Δt s ω_mod_min := by
  have hT0 : 0 ≤ T := le_trans (by positivity) hnT
  have hC0 : 0 ≤ filonConstant s := filonConstant_nonneg s
  have hsc0 : 0 ≤ filonScaleMin Δt s ω_mod_min := filonScaleMin_nonneg hΔt.le s _
  have hτ0 : 0 ≤ filonConstant s * Gmax * Δt ^ (s + 1) * filonScaleMin Δt s ω_mod_min := by
    positivity
  have hbound := filon_global_error_bound hL hΔt.le hτ0 M hstab ψ_exact ψ_num hinit hstep hlte n
  have hexp_le : Real.exp (L * (n : ℝ) * Δt) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖ψ_num n - ψ_exact n‖
      ≤ Real.exp (L * (n : ℝ) * Δt) * (n : ℝ) *
          (filonConstant s * Gmax * Δt ^ (s + 1) * filonScaleMin Δt s ω_mod_min) := hbound
    _ = ((n : ℝ) * Δt) * Real.exp (L * (n : ℝ) * Δt) * filonConstant s * Gmax *
          Δt ^ s * filonScaleMin Δt s ω_mod_min := by
          rw [pow_succ]; ring
    _ ≤ T * Real.exp (L * T) * filonConstant s * Gmax * Δt ^ s *
          filonScaleMin Δt s ω_mod_min := by
          gcongr

/-! ### 5. Computational Cost Operation Counts (`Table \ref{tab:matvec-counts}`) -/

/-- GEMV count $(s + 1) N_{\mathrm{H}}$ per application of $S_{\mathrm{E}/\mathrm{I}}^s$
across Hermite, Filon, and Controlled Filon (`Table \ref{tab:matvec-counts}`, line 656). -/
def filonGemvCount (s nH : ℕ) : ℕ :=
  (s + 1) * nH

/-- Diagonal matrix-vector product count $\binom{s+1}{2} + (s + 1) N_{\mathrm{H}}$ per application
of $S_{\mathrm{E}/\mathrm{I}}^s$ in Filon and Controlled Filon (`line 657`). -/
def filonDiagMatVecCount (s nH : ℕ) : ℕ :=
  (s + 1).choose 2 + (s + 1) * nH

/-- AXPY count $1 + \binom{s+1}{2} N_{\mathrm{H}}$ per application of $S_{\mathrm{E}/\mathrm{I}}^s$
in Filon and Controlled Filon (`line 658`). -/
def filonApplyAxpyCount (s nH : ℕ) : ℕ :=
  1 + (s + 1).choose 2 * nH

/-- AXPY count $1 + s N_{\mathrm{H}} + \binom{s+1}{2} N_{\mathrm{H}}$ per application of
$S_{\mathrm{E}/\mathrm{I}}^s$ in Hermite (`line 658`). -/
def hermiteApplyAxpyCount (s nH : ℕ) : ℕ :=
  1 + s * nH + (s + 1).choose 2 * nH

/-- AXPY count $\binom{s+2}{2} N_{\mathrm{H}}$ for assembling $G_{\mathrm{E}/\mathrm{I},k,m}^s$
once per timestep per side in the Filon method (`line 664`). -/
def filonAssemblyAxpyCount (s nH : ℕ) : ℕ :=
  (s + 2).choose 2 * nH

/-- AXPY count $\binom{s+2}{2} N_{\mathrm{F}}$ for assembling $G_{\mathrm{E}/\mathrm{I},k,m}^s$
once per timestep per side in the Controlled Filon method, where
$N_{\mathrm{F}} = \sum_k N_{\mathrm{F},k}$ (`line 664`). -/
def controlledFilonAssemblyAxpyCount (s nF : ℕ) : ℕ :=
  (s + 2).choose 2 * nF

/-- Per-application AXPY savings of Filon/Controlled Filon over Hermite (`line 658`):
`hermiteApplyAxpyCount s nH = filonApplyAxpyCount s nH + s * nH`. -/
theorem filon_saved_axpy_eq (s nH : ℕ) :
    hermiteApplyAxpyCount s nH = filonApplyAxpyCount s nH + s * nH := by
  dsimp only [hermiteApplyAxpyCount, filonApplyAxpyCount]
  omega

end Papers.arxiv_2607_13580
