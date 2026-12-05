module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Waves within a network of slowly time-modulated
   interfaces: time-dependent effective properties, reciprocity and high-order dispersion",
   arXiv:2603.27641 (v1), https://arxiv.org/abs/2603.27641. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27641.CellProblems
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Energy Balance (Proposition 2) and Plane Wave Expansion Spectral Theory (Appendix B)

Formalizes the dimensional second-order bulk energy balance (Section 4.c.2, Proposition 2, with
repaired sign on the stiffness-modulation integral) and the Plane Wave Expansion (PWE) generalized
eigenvalue problem for time-periodic leading-order effective media (Section 3.c.1, Appendix B).

## Main declarations
- `limitParamB2_nonneg`, `bulkEnergy_nonneg`: nonnegativity of $\mathcal{B}_2(T)$, $\mathcal{E}(T)$.
- `DominatedL2TimeDeriv`, `DominatedL2TimeDeriv.hasDerivAt_integral_sq`, `energy_balance_repaired`,
  `energy_conserved_of_unmodulated`: Leibniz differentiation, repaired Proposition 2, conservation.
- `timeFourierCoeff`, `periodicInner`, `timeFourierCoeff_conj_neg`, `periodicInner_fourier_ortho`,
  `timeFourierCoeff_eq_symm_interval`: Fourier coefficients, inner product, and orthonormality.
- `modeIdx`, `blochField`, `pweMatrixP`, `pweMatrixQ`, `pwe_projection`,
  `pwe_eigenvalue_eq_of_wave_eq`: PWE matrices $\mathbf{P}(\omega)$, $\mathbf{Q}$ and projection.
- `pweMatrixP_isHermitian`, `pweMatrixQ_isHermitian`, `pweMatrixQ_quadForm`, `pweMatrixP_quadForm`,
  `pweMatrixQ_posDef`, `pweMatrixP_posSemidef`, `pwe_generalized_eigenbasis`,
  `pwe_generalized_eigenvalue_real_nonneg`: Remark 5 spectral theory.

## Source correspondence and errata
`main-unformat.tex` (`arXiv:2603.27641v1`): Section 3.c.1,
Section 4.c.2 (Proposition 2 `\label{propNRJ2}`–`\label{Balance-NRJ2}`), Appendix B
(`\label{AppPWE}`). In `\label{Balance-NRJ2}`, a minus sign is written before
$\frac{1}{2}\int_{\mathbb{R}} (E_0'(T) + h^2 \rho \mathcal{B}_1'(T))(\partial_X U)^2\,dX$, whereas
differentiating `\label{NRJ2}` with `\label{eq:dim_order2}` yields a plus sign
(`energy_balance_repaired`). In `\label{eq:CoefsGEV}`, indices $(n, p)$ are transposed relative to
`\label{eq:PSeq}`; `pweMatrixP` and `pweMatrixQ` match `\label{eq:PSeq}` and `\label{EigenGene}`.
See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2603_27641

open scoped Topology Matrix ComplexOrder
open Filter MeasureTheory Set

public section

/-! ### Part 1: Section 4.c.2 and Proposition 2 (Bulk Energy Balance) -/

/-- $\mathcal{B}_2(t) = \langle P_1^2 \rangle \ge 0$ for piecewise-continuous $P_1(\cdot, t)$. -/
theorem limitParamB2_nonneg {N : ℕ} {P : InterfacePartition N} {P₁ : ℝ → ℝ → ℝ} {t : ℝ}
    (hP₁ : PiecewiseCont P (fun y ↦ P₁ y t)) : 0 ≤ limitParamB2 P₁ t := by
  rw [limitParamB2_def,
    show (fun y ↦ (P₁ y t) ^ 2) = fun y ↦ P₁ y t * P₁ y t from funext fun _ ↦ sq _]
  exact cellMean_nonneg (hP₁.mul hP₁) (fun y ↦ mul_self_nonneg (P₁ y t))

/-- Nonnegativity of $\mathcal{E}(T)$ (`\label{NRJ2}`) when $\rho \ge 0$,
$E_0(T) + h^2 \rho \mathcal{B}_1(T) \ge 0$, and $\mathcal{B}_2(T) \ge 0$. -/
theorem bulkEnergy_nonneg {ρ h : ℝ} {E₀ B₁ B₂ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {T : ℝ}
    (hρ : 0 ≤ ρ) (hE : 0 ≤ E₀ T + h ^ 2 * ρ * B₁ T) (hB₂ : 0 ≤ B₂ T) :
    0 ≤ bulkEnergy ρ h E₀ B₁ B₂ U T := by
  rw [bulkEnergy_def]
  have h1 := integral_nonneg (μ := volume) fun X ↦ mul_nonneg hρ (sq_nonneg (partialT U X T))
  have h2 := integral_nonneg (μ := volume) fun X ↦ mul_nonneg hE (sq_nonneg (partialX U X T))
  have h3 := integral_nonneg (μ := volume) fun X ↦
    mul_nonneg (mul_nonneg hρ hB₂) (sq_nonneg (partialXT U X T))
  linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) h1,
    mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) h2,
    mul_nonneg (div_nonneg (sq_nonneg h) (by norm_num : (0 : ℝ) ≤ 2)) h3]

/-- Dominated regularity for differentiating $\tau \mapsto \int_{\mathbb{R}} g(X, \tau)^2\,dX$. -/
def DominatedL2TimeDeriv (g : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ s ∈ 𝓝 T, ∃ bound : ℝ → ℝ, Integrable bound ∧
    (∀ τ ∈ s, AEStronglyMeasurable (fun X ↦ g X τ) volume) ∧
    Integrable (fun X ↦ (g X T) ^ 2) ∧ AEStronglyMeasurable (fun X ↦ partialT g X T) volume ∧
    (∀ X, ∀ τ ∈ s, DifferentiableAt ℝ (fun t ↦ g X t) τ) ∧
    (∀ X, ∀ τ ∈ s, |g X τ * partialT g X τ| ≤ bound X)

theorem dominatedL2TimeDeriv_iff (g : ℝ → ℝ → ℝ) (T : ℝ) :
    DominatedL2TimeDeriv g T ↔ ∃ s ∈ 𝓝 T, ∃ bound : ℝ → ℝ, Integrable bound ∧
      (∀ τ ∈ s, AEStronglyMeasurable (fun X ↦ g X τ) volume) ∧
      Integrable (fun X ↦ (g X T) ^ 2) ∧ AEStronglyMeasurable (fun X ↦ partialT g X T) volume ∧
      (∀ X, ∀ τ ∈ s, DifferentiableAt ℝ (fun t ↦ g X t) τ) ∧
      (∀ X, ∀ τ ∈ s, |g X τ * partialT g X τ| ≤ bound X) := by rfl

/-- Differentiation under the integral for $\tau \mapsto \int_{\mathbb{R}} g(X, \tau)^2\,dX$. -/
theorem DominatedL2TimeDeriv.hasDerivAt_integral_sq {g : ℝ → ℝ → ℝ} {T : ℝ}
    (hg : DominatedL2TimeDeriv g T) :
    Integrable (fun X ↦ g X T * partialT g X T) ∧
      HasDerivAt (fun τ ↦ ∫ X, (g X τ) ^ 2) (2 * ∫ X, g X T * partialT g X T) T := by
  rcases (dominatedL2TimeDeriv_iff g T).mp hg with ⟨s, hs, b, hb_int, hm, hsq, hdm, hd, hdom⟩
  have hb : ∀ᵐ X ∂volume, ∀ τ ∈ s, ‖2 * (g X τ * partialT g X τ)‖ ≤ 2 * b X :=
    Eventually.of_forall fun X τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hdom X τ hτ) (by norm_num)
  have hdf : ∀ᵐ X ∂volume, ∀ τ ∈ s,
      HasDerivAt (fun t ↦ (g X t) ^ 2) (2 * (g X τ * partialT g X τ)) τ :=
    Eventually.of_forall fun X τ hτ ↦ by
      have hmul := (hd X τ hτ).hasDerivAt.fun_mul (hd X τ hτ).hasDerivAt
      rwa [show (fun t ↦ g X t * g X t) = fun t ↦ (g X t) ^ 2 from funext fun _ ↦ (sq _).symm,
        show deriv (fun t ↦ g X t) τ * g X τ + g X τ * deriv (fun t ↦ g X t) τ =
          2 * (g X τ * partialT g X τ) by rw [partialT_apply]; ring] at hmul
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (by filter_upwards [hs] with τ hτ; exact (hm τ hτ).pow 2) hsq
    (((hm T (mem_of_mem_nhds hs)).mul hdm).const_mul 2) hb (hb_int.const_mul 2) hdf
  exact ⟨(hres.1.const_mul (2 : ℝ)⁻¹).congr (Eventually.of_forall fun _ ↦ by ring),
    by simpa only [MeasureTheory.integral_const_mul] using hres.2⟩

private theorem integrable_mul_of_dominated {g₁ g₂ : ℝ → ℝ → ℝ} {T : ℝ}
    (h₁ : DominatedL2TimeDeriv g₁ T) (h₂ : DominatedL2TimeDeriv g₂ T) :
    Integrable (fun X ↦ g₁ X T * g₂ X T) := by
  rcases (dominatedL2TimeDeriv_iff g₁ T).mp h₁ with ⟨_, hs₁, _, _, hm₁, hsq₁, _, _, _⟩
  rcases (dominatedL2TimeDeriv_iff g₂ T).mp h₂ with ⟨_, hs₂, _, _, hm₂, hsq₂, _, _, _⟩
  refine ((hsq₁.add hsq₂).div_const 2).mono'
    ((hm₁ T (mem_of_mem_nhds hs₁)).mul (hm₂ T (mem_of_mem_nhds hs₂)))
    (Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
  constructor <;> nlinarith [sq_nonneg (g₁ X T - g₂ X T), sq_nonneg (g₁ X T + g₂ X T)]

/-- **Proposition 2 (repaired sign)** (`\label{propNRJ2}`, `\label{Balance-NRJ2}`):
for a solution $U$ of the dimensional second-order PDE (`\label{eq:dim_order2}`),
$\frac{d}{dT}\mathcal{E}(T) = \mathcal{P}(T)
  + \frac{1}{2} \int_{\mathbb{R}} (E_0'(T) + h^2 \rho \mathcal{B}_1'(T)) (\partial_X U)^2\,dX
  - \frac{h^2}{2} \int_{\mathbb{R}} \rho \mathcal{B}_2'(T) (\partial_{XT}^2 U)^2\,dX$. -/
theorem energy_balance_repaired {ρ h : ℝ} {E₀ B₁ B₂ : ℝ → ℝ} {F U : ℝ → ℝ → ℝ} {T : ℝ}
    (hE₀ : DifferentiableAt ℝ E₀ T) (hB₁ : DifferentiableAt ℝ B₁ T) (hB₂ : DifferentiableAt ℝ B₂ T)
    (hreg_T : DominatedL2TimeDeriv (partialT U) T) (hreg_X : DominatedL2TimeDeriv (partialX U) T)
    (hreg_XT : DominatedL2TimeDeriv (partialXT U) T)
    (hd_X : ∀ X, HasDerivAt (fun ξ ↦ partialX U ξ T) (partialXX U X T) X)
    (hd_T : ∀ X, HasDerivAt (fun ξ ↦ partialT U ξ T) (partialXT U X T) X)
    (hd_XT : ∀ X, HasDerivAt (fun ξ ↦ partialXT U ξ T) (partialXXT U X T) X)
    (hd_XTT : ∀ X, HasDerivAt (fun ξ ↦ partialT (partialXT U) ξ T) (partialXXTT U X T) X)
    (hint_XX : Integrable (fun X ↦ partialXX U X T * partialT U X T))
    (hint_XXT : Integrable (fun X ↦ partialXXT U X T * partialT U X T))
    (hint_XXTT : Integrable (fun X ↦ partialXXTT U X T * partialT U X T))
    (hint_XTT : Integrable (fun X ↦ partialT (partialXT U) X T * partialT U X T))
    (hpde : ∀ X, ρ * partialTT U X T - (E₀ T + h ^ 2 * ρ * B₁ T) * partialXX U X T -
      h ^ 2 * ρ * (deriv B₂ T * partialXXT U X T + B₂ T * partialXXTT U X T) = F X T) :
    HasDerivAt (bulkEnergy ρ h E₀ B₁ B₂ U)
      (externalPower F U T +
        (1 / 2) * (∫ X, (deriv E₀ T + h ^ 2 * ρ * deriv B₁ T) * (partialX U X T) ^ 2) -
        (h ^ 2 / 2) * (∫ X, ρ * deriv B₂ T * (partialXT U X T) ^ 2)) T := by
  rcases hreg_T.hasDerivAt_integral_sq with ⟨hint_T_TT, hd_intT⟩
  rcases hreg_X.hasDerivAt_integral_sq with ⟨hint_X_XT, hd_intX⟩
  rcases hreg_XT.hasDerivAt_integral_sq with ⟨hint_XT_XTT, hd_intXT⟩
  rcases (dominatedL2TimeDeriv_iff _ T).mp hreg_XT with ⟨_, _, _, _, _, hsq_XT, _, _, _⟩
  have hint_TT_T : Integrable (fun X ↦ partialTT U X T * partialT U X T) :=
    hint_T_TT.congr (Eventually.of_forall fun _ ↦ by dsimp only; rw [partialTT_apply, mul_comm])
  have hibp1 : (∫ X, partialX U X T * partialXT U X T) = -∫ X, partialXX U X T * partialT U X T :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun X _ ↦ hd_X X) (fun X _ ↦ hd_T X)
      (hint_X_XT.congr (Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.mul_apply]; rw [partialXT_apply])) hint_XX
      (integrable_mul_of_dominated hreg_X hreg_T)
  have hibp2 : (∫ X, (partialXT U X T) ^ 2) = -∫ X, partialXXT U X T * partialT U X T := by
    simpa only [sq] using integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun X _ ↦ hd_XT X) (fun X _ ↦ hd_T X) (hsq_XT.congr (Eventually.of_forall fun _ ↦ sq _))
      hint_XXT (integrable_mul_of_dominated hreg_XT hreg_T)
  have hibp3 : (∫ X, partialT (partialXT U) X T * partialXT U X T) =
      -∫ X, partialXXTT U X T * partialT U X T :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun X _ ↦ hd_XTT X) (fun X _ ↦ hd_T X)
      (hint_XT_XTT.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)) hint_XXTT hint_XTT
  have hd_total : HasDerivAt (bulkEnergy ρ h E₀ B₁ B₂ U) _ T :=
    ((((hd_intT.const_mul ρ).const_mul (1 / 2)).fun_add
      (((hE₀.hasDerivAt.fun_add (hB₁.hasDerivAt.const_mul (h ^ 2 * ρ))).fun_mul hd_intX).const_mul
        (1 / 2))).fun_add
      (((hB₂.hasDerivAt.const_mul ρ).fun_mul hd_intXT).const_mul (h ^ 2 / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by rw [bulkEnergy_def]; simp only [integral_const_mul])
  set t1 : ℝ → ℝ := fun X ↦ ρ * (partialTT U X T * partialT U X T)
  set t2 : ℝ → ℝ := fun X ↦ (E₀ T + h ^ 2 * ρ * B₁ T) * (partialXX U X T * partialT U X T)
  set t3 : ℝ → ℝ := fun X ↦ h ^ 2 * ρ * deriv B₂ T * (partialXXT U X T * partialT U X T)
  set t4 : ℝ → ℝ := fun X ↦ h ^ 2 * ρ * B₂ T * (partialXXTT U X T * partialT U X T)
  have hpow : externalPower F U T = (∫ X, t1 X) - (∫ X, t2 X) - (∫ X, t3 X) - ∫ X, t4 X := by
    have hi1 : Integrable t1 := hint_TT_T.const_mul ρ
    have hi2 : Integrable t2 := hint_XX.const_mul (E₀ T + h ^ 2 * ρ * B₁ T)
    have hi3 : Integrable t3 := hint_XXT.const_mul (h ^ 2 * ρ * deriv B₂ T)
    have hi4 : Integrable t4 := hint_XXTT.const_mul (h ^ 2 * ρ * B₂ T)
    have hi12 : Integrable (fun X ↦ t1 X - t2 X) := hi1.sub hi2
    have hi123 : Integrable (fun X ↦ (t1 X - t2 X) - t3 X) := hi12.sub hi3
    rw [externalPower_def, show (fun X ↦ F X T * partialT U X T) =
        fun X ↦ ((t1 X - t2 X) - t3 X) - t4 X from
      funext fun X ↦ by dsimp only [t1, t2, t3, t4]; rw [← hpde X]; ring,
      integral_sub hi123 hi4, integral_sub hi12 hi3, integral_sub hi1 hi2]
  refine hd_total.congr_deriv ?_
  have h1 : (∫ X, partialT U X T * partialT (partialT U) X T) =
      ∫ X, partialTT U X T * partialT U X T :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [partialTT_apply, mul_comm])
  have h2 : (∫ X, partialX U X T * partialT (partialX U) X T) =
      ∫ X, partialX U X T * partialXT U X T :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [partialXT_apply])
  have h3 : (∫ X, partialXT U X T * partialT (partialXT U) X T) =
      ∫ X, partialT (partialXT U) X T * partialXT U X T :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [h1, h2, h3, hibp1, hibp3, hpow]
  simp only [t1, t2, t3, t4, integral_const_mul]; rw [hibp2]; ring

/-- **Energy conservation in the unmodulated force-free regime** (Section 4.c.2, second remark). -/
theorem energy_conserved_of_unmodulated {ρ h : ℝ} {E₀ B₁ B₂ : ℝ → ℝ} {F U : ℝ → ℝ → ℝ} {T : ℝ}
    (hE₀ : DifferentiableAt ℝ E₀ T) (hB₁ : DifferentiableAt ℝ B₁ T) (hB₂ : DifferentiableAt ℝ B₂ T)
    (hreg_T : DominatedL2TimeDeriv (partialT U) T) (hreg_X : DominatedL2TimeDeriv (partialX U) T)
    (hreg_XT : DominatedL2TimeDeriv (partialXT U) T)
    (hd_X : ∀ X, HasDerivAt (fun ξ ↦ partialX U ξ T) (partialXX U X T) X)
    (hd_T : ∀ X, HasDerivAt (fun ξ ↦ partialT U ξ T) (partialXT U X T) X)
    (hd_XT : ∀ X, HasDerivAt (fun ξ ↦ partialXT U ξ T) (partialXXT U X T) X)
    (hd_XTT : ∀ X, HasDerivAt (fun ξ ↦ partialT (partialXT U) ξ T) (partialXXTT U X T) X)
    (hint_XX : Integrable (fun X ↦ partialXX U X T * partialT U X T))
    (hint_XXT : Integrable (fun X ↦ partialXXT U X T * partialT U X T))
    (hint_XXTT : Integrable (fun X ↦ partialXXTT U X T * partialT U X T))
    (hint_XTT : Integrable (fun X ↦ partialT (partialXT U) X T * partialT U X T))
    (hpde : ∀ X, ρ * partialTT U X T - (E₀ T + h ^ 2 * ρ * B₁ T) * partialXX U X T -
      h ^ 2 * ρ * (deriv B₂ T * partialXXT U X T + B₂ T * partialXXTT U X T) = F X T)
    (hF0 : ∀ X, F X T = 0)
    (hE₀' : deriv E₀ T = 0) (hB₁' : deriv B₁ T = 0) (hB₂' : deriv B₂ T = 0) :
    HasDerivAt (bulkEnergy ρ h E₀ B₁ B₂ U) 0 T := by
  have hP0 : externalPower F U T = 0 := by rw [externalPower_def]; simp [hF0]
  simpa only [hP0, hE₀', hB₁', hB₂', mul_zero, add_zero, zero_mul, integral_zero, sub_zero] using
    energy_balance_repaired hE₀ hB₁ hB₂ hreg_T hreg_X hreg_XT hd_X hd_T hd_XT hd_XTT
      hint_XX hint_XXT hint_XXTT hint_XTT hpde

/-! ### Part 2: Appendix B (Plane Wave Expansion and Remark 5 Spectral Theory) -/

/-- Fourier mode $\hat{f}_n = \frac{1}{\tau}\int_0^\tau f(T) e^{-i\frac{2\pi}{\tau} n T}\,dT$. -/
noncomputable def timeFourierCoeff (τ : ℝ) (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  (τ : ℂ)⁻¹ * (∫ T in (0 : ℝ)..τ, (f T : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi / τ * n) * T))

theorem timeFourierCoeff_def (τ : ℝ) (f : ℝ → ℝ) (n : ℤ) :
    timeFourierCoeff τ f n = (τ : ℂ)⁻¹ *
      (∫ T in (0 : ℝ)..τ, (f T : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi / τ * n) * T)) := by
  rfl

/-- $\langle f, g \rangle = \frac{1}{\tau}\int_{-\tau/2}^{\tau/2} f(T)\overline{g(T)}\,dT$. -/
noncomputable def periodicInner (τ : ℝ) (f g : ℝ → ℂ) : ℂ :=
  (τ : ℂ)⁻¹ * (∫ T in (-τ / 2)..(τ / 2), f T * starRingEnd ℂ (g T))

theorem periodicInner_def (τ : ℝ) (f g : ℝ → ℂ) :
    periodicInner τ f g = (τ : ℂ)⁻¹ * (∫ T in (-τ / 2)..(τ / 2), f T * starRingEnd ℂ (g T)) := by
  rfl

private theorem intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    starRingEnd ℂ (∫ x in a..b, f x) = ∫ x in a..b, starRingEnd ℂ (f x) := by
  simp only [intervalIntegral, map_sub, integral_conj]

private theorem conj_mul_self_eq_normSq (z : ℂ) :
    starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  apply Complex.ext <;> simp [Complex.normSq_apply, mul_comm]

private theorem inv_integral_ofReal_mul_normSq (τ : ℝ) (f : ℝ → ℝ) (g : ℝ → ℂ) :
    (τ : ℂ)⁻¹ * (∫ T in (0 : ℝ)..τ, (f T : ℂ) * Complex.normSq (g T)) =
      ((τ⁻¹ * (∫ T in (0 : ℝ)..τ, f T * Complex.normSq (g T)) : ℝ) : ℂ) := by
  push_cast; rw [← intervalIntegral.integral_ofReal]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by simp

private theorem exp_fourier_periodic {τ : ℝ} (hτ : τ ≠ 0) (k : ℤ) :
    Function.Periodic (fun T : ℝ ↦ Complex.exp (Complex.I * (2 * Real.pi / τ * k) * T)) τ := by
  intro T; dsimp only; have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  rw [show Complex.I * (2 * Real.pi / τ * (k : ℂ)) * ((T + τ : ℝ) : ℂ) =
      Complex.I * (2 * Real.pi / τ * (k : ℂ)) * (T : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; field_simp [hτc], Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Conjugate symmetry $\overline{\hat{f}_n} = \hat{f}_{-n}$ for any real-valued function $f$. -/
theorem timeFourierCoeff_conj_neg (τ : ℝ) (f : ℝ → ℝ) (n : ℤ) :
    starRingEnd ℂ (timeFourierCoeff τ f n) = timeFourierCoeff τ f (-n) := by
  rw [timeFourierCoeff_def, timeFourierCoeff_def, map_mul, map_inv₀, Complex.conj_ofReal,
    intervalIntegral_conj]
  congr 1; refine intervalIntegral.integral_congr fun _ _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  simp only [map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
    map_intCast, Int.cast_neg]; ring

/-- Orthonormality of $\{e^{i \frac{2\pi}{\tau} k T}\}_{k \in \mathbb{Z}}$ under `periodicInner`. -/
theorem periodicInner_fourier_ortho {τ : ℝ} (hτ : 0 < τ) (k p : ℤ) :
    periodicInner τ (fun T ↦ Complex.exp (Complex.I * (2 * Real.pi / τ * k) * T))
        (fun T ↦ Complex.exp (Complex.I * (2 * Real.pi / τ * p) * T)) =
      if k = p then 1 else 0 := by
  rw [periodicInner_def]; have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)
  set c : ℂ := Complex.I * (2 * Real.pi / τ * ((k - p : ℤ) : ℂ))
  simp_rw [show ∀ T : ℝ, Complex.exp (Complex.I * (2 * Real.pi / τ * (k : ℂ)) * T) *
        starRingEnd ℂ (Complex.exp (Complex.I * (2 * Real.pi / τ * (p : ℂ)) * T)) =
      Complex.exp (c * T) from fun _ ↦ by
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [c, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_intCast,
      Int.cast_sub]; ring]
  by_cases hkp : k = p
  · subst hkp; have hc0 : c = 0 := by simp [c]
    simp only [hc0, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, ↓reduceIte]
    rw [Complex.real_smul, show (τ / 2 - -τ / 2 : ℝ) = τ by ring, mul_one, inv_mul_cancel₀ hτc]
  · simp only [hkp, ↓reduceIte]
    have hc_ne : c ≠ 0 := by
      have hsub : ((k - p : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hkp
      simp only [c, ne_eq, mul_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, false_or, not_or]
      exact ⟨Complex.I_ne_zero, ⟨⟨Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hτc⟩, hsub⟩⟩
    rw [integral_exp_mul_complex hc_ne, show c * ((τ / 2 : ℝ) : ℂ) =
        c * ((-τ / 2 : ℝ) : ℂ) + ((k - p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [c]; push_cast; field_simp [hτc]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div, mul_zero]

/-- For $\tau$-periodic $f$, `timeFourierCoeff` integrates equivalently over $[-\tau/2,\tau/2]$. -/
theorem timeFourierCoeff_eq_symm_interval {τ : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f τ) (n : ℤ) :
    timeFourierCoeff τ f n = (τ : ℂ)⁻¹ *
      (∫ T in (-τ / 2)..(τ / 2),
        (f T : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi / τ * n) * T)) := by
  rw [timeFourierCoeff_def]; by_cases hτ : τ = 0
  · subst hτ; simp
  · congr 1
    have hper : Function.Periodic
        (fun T : ℝ ↦ (f T : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi / τ * n) * T)) τ :=
      fun T ↦ by
        dsimp only; have hexp := exp_fourier_periodic hτ (-n) T; dsimp only at hexp
        have harg : ∀ s : ℝ, Complex.I * (2 * Real.pi / τ * ((-n : ℤ) : ℂ)) * (s : ℂ) =
            -Complex.I * (2 * Real.pi / τ * (n : ℂ)) * (s : ℂ) := fun _ ↦ by push_cast; ring
        rw [harg (T + τ), harg T] at hexp; rw [hf T, hexp]
    have hint := hper.intervalIntegral_add_eq 0 (-τ / 2)
    rwa [zero_add, show -τ / 2 + τ = τ / 2 by ring] at hint

/-- Symmetric integer Fourier mode index $i - N_f \in \{-N_f, \dots, N_f\}$. -/
def modeIdx (Nf : ℕ) (i : Fin (2 * Nf + 1)) : ℤ := (i.1 : ℤ) - (Nf : ℤ)

theorem modeIdx_def (Nf : ℕ) (i : Fin (2 * Nf + 1)) : modeIdx Nf i = (i.1 : ℤ) - (Nf : ℤ) := by rfl

/-- The symmetric Fourier mode index map `modeIdx Nf` is injective. -/
theorem modeIdx_injective (Nf : ℕ) : Function.Injective (modeIdx Nf) := fun _ _ hij ↦ by
  rw [modeIdx_def, modeIdx_def] at hij; exact Fin.ext (by omega)

/-- Truncated Bloch field $\hat{U}(T) = \sum_n U_n e^{i(\frac{2\pi}{\tau} n + \omega) T}$. -/
noncomputable def blochField (Nf : ℕ) (τ ω : ℝ) (U : Fin (2 * Nf + 1) → ℂ) (T : ℝ) : ℂ :=
  ∑ n : Fin (2 * Nf + 1),
    U n * Complex.exp (Complex.I * ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) * T)

theorem blochField_def (Nf : ℕ) (τ ω : ℝ) (U : Fin (2 * Nf + 1) → ℂ) (T : ℝ) :
    blochField Nf τ ω U T = ∑ n : Fin (2 * Nf + 1),
      U n * Complex.exp (Complex.I * ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) * T) := by
  rfl

/-- PWE inertia matrix $\mathbf{P}(\omega)$ (`\label{eq:PSeq}`, `\label{EigenGene}`). -/
noncomputable def pweMatrixP (Nf : ℕ) (τ ω : ℝ) (ρ₀ : ℝ → ℝ) :
    Matrix (Fin (2 * Nf + 1)) (Fin (2 * Nf + 1)) ℂ :=
  Matrix.of fun p n ↦ ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) *
    ((2 * Real.pi / τ * (modeIdx Nf p : ℝ) + ω : ℝ) : ℂ) *
    timeFourierCoeff τ ρ₀ (modeIdx Nf p - modeIdx Nf n)

@[simp] theorem pweMatrixP_apply (Nf : ℕ) (τ ω : ℝ) (ρ₀ : ℝ → ℝ) (p n : Fin (2 * Nf + 1)) :
    pweMatrixP Nf τ ω ρ₀ p n = ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) *
      ((2 * Real.pi / τ * (modeIdx Nf p : ℝ) + ω : ℝ) : ℂ) *
      timeFourierCoeff τ ρ₀ (modeIdx Nf p - modeIdx Nf n) := by rfl

/-- PWE stiffness Toeplitz matrix $\mathbf{Q}$ (`\label{eq:PSeq}`, `\label{EigenGene}`). -/
noncomputable def pweMatrixQ (Nf : ℕ) (τ : ℝ) (E₀ : ℝ → ℝ) :
    Matrix (Fin (2 * Nf + 1)) (Fin (2 * Nf + 1)) ℂ :=
  Matrix.of fun p n ↦ timeFourierCoeff τ E₀ (modeIdx Nf p - modeIdx Nf n)

@[simp] theorem pweMatrixQ_apply (Nf : ℕ) (τ : ℝ) (E₀ : ℝ → ℝ) (p n : Fin (2 * Nf + 1)) :
    pweMatrixQ Nf τ E₀ p n = timeFourierCoeff τ E₀ (modeIdx Nf p - modeIdx Nf n) := by rfl

private theorem hasDerivAt_exp_I_mul_real (c T : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (s : ℂ)))
      (Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (T : ℂ))) T := by
  simpa only [mul_comm] using (show HasDerivAt (fun s : ℝ ↦ Complex.I * (c : ℂ) * (s : ℂ))
      (Complex.I * (c : ℂ)) T by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := T)).const_mul (Complex.I * (c : ℂ))).cexp

private theorem exp_bloch_mul_neg {Nf : ℕ} (τ ω : ℝ) (n p : Fin (2 * Nf + 1)) (T : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) * T) *
        Complex.exp (Complex.I * (-(2 * Real.pi / τ * (modeIdx Nf p : ℝ) + ω) : ℝ) * T) =
      Complex.exp
        (-Complex.I * (2 * Real.pi / τ * ((modeIdx Nf p - modeIdx Nf n : ℤ) : ℂ)) * T) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem periodic_bloch_proj {Nf : ℕ} {τ ω : ℝ} {q : ℝ → ℝ}
    (hq_per : Function.Periodic q τ) (hq_cont : Continuous q)
    (a : Fin (2 * Nf + 1) → ℂ) (p : Fin (2 * Nf + 1)) :
    (τ : ℂ)⁻¹ * (∫ T in (-τ / 2)..(τ / 2),
      (q T : ℂ) * (∑ n : Fin (2 * Nf + 1), a n *
        Complex.exp (Complex.I * ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) * T)) *
        Complex.exp (Complex.I * (-(2 * Real.pi / τ * (modeIdx Nf p : ℝ) + ω) : ℝ) * T)) =
      ∑ n : Fin (2 * Nf + 1), a n * timeFourierCoeff τ q (modeIdx Nf p - modeIdx Nf n) := by
  have hqc : Continuous (fun s : ℝ ↦ (q s : ℂ)) := Complex.continuous_ofReal.comp hq_cont
  simp_rw [show ∀ T : ℝ, (q T : ℂ) * (∑ n, a n *
        Complex.exp (Complex.I * ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) * T)) *
        Complex.exp (Complex.I * (-(2 * Real.pi / τ * (modeIdx Nf p : ℝ) + ω) : ℝ) * T) =
      ∑ n, a n * ((q T : ℂ) *
        Complex.exp (-Complex.I * (2 * Real.pi / τ * ((modeIdx Nf p - modeIdx Nf n : ℤ) : ℂ)) * T))
    from fun T ↦ by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [← exp_bloch_mul_neg τ ω n p T]; ring]
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable
    _ _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [intervalIntegral.integral_const_mul, timeFourierCoeff_eq_symm_interval hq_per]; ring

/-- **PWE Fourier projection identity** (Appendix B, eqs. `\label{eq:Wave1DFt}`, `\label{eq:PSeq}`):
projecting $\partial_T(\rho_0 \partial_T \hat{U}) + k^2 E_0 \hat{U}$ (modulated by $e^{-i\omega T}$)
onto mode $p$ gives $-(\mathbf{P}(\omega)\mathbf{U})_p + k^2 (\mathbf{Q}\mathbf{U})_p$. -/
theorem pwe_projection {Nf : ℕ} {τ ω k : ℝ} {ρ₀ E₀ : ℝ → ℝ}
    (hτ : 0 < τ) (hρ₀_per : Function.Periodic ρ₀ τ) (hρ₀_diff : Differentiable ℝ ρ₀)
    (hρ₀_c1 : Continuous (deriv ρ₀)) (hE₀_per : Function.Periodic E₀ τ) (hE₀_cont : Continuous E₀)
    (U : Fin (2 * Nf + 1) → ℂ) (p : Fin (2 * Nf + 1)) :
    periodicInner τ
        (fun T ↦ (deriv (fun s ↦ (ρ₀ s : ℂ) * deriv (blochField Nf τ ω U) s) T +
            (k ^ 2 : ℂ) * (E₀ T : ℂ) * blochField Nf τ ω U T) *
            Complex.exp (-Complex.I * (ω : ℂ) * T))
        (fun T ↦ Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf p) * T)) =
      -(pweMatrixP Nf τ ω ρ₀ *ᵥ U) p + (k ^ 2 : ℂ) * (pweMatrixQ Nf τ E₀ *ᵥ U) p := by
  set Ω : Fin (2 * Nf + 1) → ℝ := fun n ↦ 2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω
  set eΩ : Fin (2 * Nf + 1) → ℝ → ℂ := fun n s ↦ Complex.exp (Complex.I * (Ω n : ℂ) * s)
  set u' : ℝ → ℂ := fun s ↦ ∑ n : Fin (2 * Nf + 1), U n * (Complex.I * (Ω n : ℂ)) * eΩ n s
  set f : ℝ → ℂ := fun s ↦ (ρ₀ s : ℂ) * u' s
  set g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (-(Ω p) : ℝ) * s)
  have hderiv_U : deriv (blochField Nf τ ω U) = u' := funext fun s ↦ by
    rw [show blochField Nf τ ω U = fun t ↦ ∑ n, U n * eΩ n t from funext (blochField_def Nf τ ω U)]
    exact (HasDerivAt.fun_sum fun n _ ↦ by
      convert (hasDerivAt_exp_I_mul_real (Ω n) s).const_mul (U n) using 1; ring).deriv
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (((deriv ρ₀ s : ℝ) : ℂ) * u' s + (ρ₀ s : ℂ) *
      ∑ n, U n * (Complex.I * (Ω n : ℂ)) * (Complex.I * (Ω n : ℂ)) * eΩ n s) s := fun s ↦ by
    have hρd : HasDerivAt (fun t : ℝ ↦ (ρ₀ t : ℂ)) ((deriv ρ₀ s : ℝ) : ℂ) s := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt (x := ρ₀ s)).comp_hasDerivAt s (hρ₀_diff s).hasDerivAt
    exact hρd.mul (HasDerivAt.fun_sum fun n _ ↦ by
      convert (hasDerivAt_exp_I_mul_real (Ω n) s).const_mul (U n * (Complex.I * (Ω n : ℂ)))
        using 1; ring)
  have hρc : Continuous fun s : ℝ ↦ (ρ₀ s : ℂ) := Complex.continuous_ofReal.comp hρ₀_diff.continuous
  have hρ'c : Continuous fun s : ℝ ↦ ((deriv ρ₀ s : ℝ) : ℂ) := Complex.continuous_ofReal.comp hρ₀_c1
  have hEc : Continuous fun s : ℝ ↦ (E₀ s : ℂ) := Complex.continuous_ofReal.comp hE₀_cont
  have hf'_cont : Continuous (deriv f) := by
    rw [show deriv f = fun s ↦ ((deriv ρ₀ s : ℝ) : ℂ) * u' s + (ρ₀ s : ℂ) *
        ∑ n, U n * (Complex.I * (Ω n : ℂ)) * (Complex.I * (Ω n : ℂ)) * eΩ n s
      from funext fun s ↦ (hf_deriv s).deriv]; fun_prop
  have hfg_bdry : f (τ / 2) * g (τ / 2) = f (-τ / 2) * g (-τ / 2) := by
    have hρb : ρ₀ (τ / 2) = ρ₀ (-τ / 2) := by
      have h := hρ₀_per (-τ / 2); rwa [show -τ / 2 + τ = τ / 2 by ring] at h
    simp only [f, g, u', hρb, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp := exp_fourier_periodic (ne_of_gt hτ) (modeIdx Nf n - modeIdx Nf p) (-τ / 2)
    dsimp only at hexp; rw [show -τ / 2 + τ = τ / 2 by ring] at hexp
    have harg : ∀ s : ℝ, eΩ n s * g s =
        Complex.exp (Complex.I * (2 * Real.pi / τ * ((modeIdx Nf n - modeIdx Nf p : ℤ) : ℂ)) * s) :=
      fun _ ↦ by simp only [eΩ, g]; rw [exp_bloch_mul_neg]; congr 1; push_cast; ring
    have heq : eΩ n (τ / 2) * g (τ / 2) = eΩ n (-τ / 2) * g (-τ / 2) := by
      rw [harg (τ / 2), harg (-τ / 2), hexp]
    change (ρ₀ (-τ / 2) : ℂ) * (U n * (Complex.I * (Ω n : ℂ)) * eΩ n (τ / 2)) * g (τ / 2) =
      (ρ₀ (-τ / 2) : ℂ) * (U n * (Complex.I * (Ω n : ℂ)) * eΩ n (-τ / 2)) * g (-τ / 2)
    linear_combination (ρ₀ (-τ / 2) : ℂ) * (U n * (Complex.I * (Ω n : ℂ))) * heq
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -τ / 2) (b := τ / 2)
    (fun s _ ↦ (hf_deriv s).deriv ▸ hf_deriv s) (fun s _ ↦ hasDerivAt_exp_I_mul_real (-(Ω p)) s)
    (hf'_cont.intervalIntegrable _ _) ((by fun_prop : Continuous fun s ↦ _).intervalIntegrable _ _)
  rw [hfg_bdry, sub_self, zero_sub] at hibp
  have hP_int : (τ : ℂ)⁻¹ * (∫ T in (-τ / 2)..(τ / 2), deriv f T * g T) =
      -(pweMatrixP Nf τ ω ρ₀ *ᵥ U) p := by
    rw [show (∫ T in (-τ / 2)..(τ / 2), deriv f T * g T) =
        -∫ T in (-τ / 2)..(τ / 2), f T * (Complex.I * (-(Ω p) : ℝ) * g T) by rw [hibp, neg_neg],
      mul_neg]; congr 1
    have hI : -(Complex.I * Complex.I) = (1 : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [intervalIntegral.integral_congr (g := fun T ↦ (ρ₀ T : ℂ) *
        (∑ n, ((Ω n : ℂ) * (Ω p : ℂ) * U n) * eΩ n T) * g T) fun T _ ↦ by
      simp only [f, u', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc _ = -(Complex.I * Complex.I) * ((ρ₀ T : ℂ) * (((Ω n : ℂ) * (Ω p : ℂ) * U n) * eΩ n T) *
              g T) := by push_cast; ring
        _ = _ := by rw [hI, one_mul],
      periodic_bloch_proj (Nf := Nf) (ω := ω) hρ₀_per hρ₀_diff.continuous
        (fun n ↦ (Ω n : ℂ) * (Ω p : ℂ) * U n) p]
    simp only [Matrix.mulVec, dotProduct, pweMatrixP_apply, Ω]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQ_int : (τ : ℂ)⁻¹ *
      (∫ T in (-τ / 2)..(τ / 2), (k ^ 2 : ℂ) * (E₀ T : ℂ) * blochField Nf τ ω U T * g T) =
      (k ^ 2 : ℂ) * (pweMatrixQ Nf τ E₀ *ᵥ U) p := by
    rw [show (∫ T in (-τ / 2)..(τ / 2), (k ^ 2 : ℂ) * (E₀ T : ℂ) * blochField Nf τ ω U T * g T) =
        (k ^ 2 : ℂ) * ∫ T in (-τ / 2)..(τ / 2), (E₀ T : ℂ) * (∑ n, U n * eΩ n T) * g T by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun T _ ↦ by rw [blochField_def]; simp only [eΩ]; ring,
      ← mul_assoc, mul_comm ((τ : ℂ)⁻¹), mul_assoc,
      periodic_bloch_proj (Nf := Nf) (ω := ω) hE₀_per hE₀_cont U p]
    simp only [Matrix.mulVec, dotProduct, pweMatrixQ_apply]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hphase : ∀ T : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * T) *
      starRingEnd ℂ (Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf p) * T)) = g T :=
    fun _ ↦ by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp only [g, Ω, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
        map_intCast]; congr 1; push_cast; ring
  have hbloch_c : Continuous (blochField Nf τ ω U) := by
    rw [show blochField Nf τ ω U = fun s ↦ ∑ n, U n * eΩ n s from funext (blochField_def Nf τ ω U)]
    fun_prop
  rw [periodicInner_def]
  simp_rw [show ∀ T : ℝ, (deriv (fun s ↦ (ρ₀ s : ℂ) * deriv (blochField Nf τ ω U) s) T +
        (k ^ 2 : ℂ) * (E₀ T : ℂ) * blochField Nf τ ω U T) *
      Complex.exp (-Complex.I * (ω : ℂ) * T) *
      starRingEnd ℂ (Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf p) * T)) =
    deriv f T * g T + (k ^ 2 : ℂ) * (E₀ T : ℂ) * blochField Nf τ ω U T * g T from
    fun T ↦ by rw [mul_assoc, hphase T, hderiv_U]; ring]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_add, hP_int, hQ_int]

/-- **Generalized eigenvalue problem from `\label{eq:Wave1DFt}`** (`\label{EigenGene}`). -/
theorem pwe_eigenvalue_eq_of_wave_eq {Nf : ℕ} {τ ω k : ℝ} {ρ₀ E₀ : ℝ → ℝ}
    (hτ : 0 < τ) (hρ₀_per : Function.Periodic ρ₀ τ) (hρ₀_diff : Differentiable ℝ ρ₀)
    (hρ₀_c1 : Continuous (deriv ρ₀)) (hE₀_per : Function.Periodic E₀ τ) (hE₀_cont : Continuous E₀)
    {U : Fin (2 * Nf + 1) → ℂ}
    (hwave : ∀ T ∈ Set.Icc (-τ / 2) (τ / 2),
      deriv (fun s ↦ (ρ₀ s : ℂ) * deriv (blochField Nf τ ω U) s) T =
        -(k ^ 2 : ℂ) * (E₀ T : ℂ) * blochField Nf τ ω U T) :
    pweMatrixP Nf τ ω ρ₀ *ᵥ U = (k ^ 2 : ℂ) • (pweMatrixQ Nf τ E₀ *ᵥ U) := by
  ext p
  have hproj := pwe_projection (ω := ω) (k := k) hτ hρ₀_per hρ₀_diff hρ₀_c1 hE₀_per hE₀_cont U p
  rw [periodicInner_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) fun T hT ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hT; dsimp only; rw [hwave T hT]; ring,
    intervalIntegral.integral_zero, mul_zero] at hproj
  simp only [Pi.smul_apply, smul_eq_mul]; exact neg_add_eq_zero.mp hproj.symm

/-- **Remark 5** (`\label{AppPWE}`): $\mathbf{Q}$ is Hermitian for any real-valued $E_0$. -/
theorem pweMatrixQ_isHermitian (Nf : ℕ) (τ : ℝ) (E₀ : ℝ → ℝ) :
    (pweMatrixQ Nf τ E₀).IsHermitian := by
  ext p n; simp only [Matrix.conjTranspose_apply, pweMatrixQ_apply, RCLike.star_def,
    timeFourierCoeff_conj_neg, neg_sub]

/-- **Remark 5** (`\label{AppPWE}`): $\mathbf{P}(\omega)$ is Hermitian for real $\rho_0, \omega$. -/
theorem pweMatrixP_isHermitian (Nf : ℕ) (τ ω : ℝ) (ρ₀ : ℝ → ℝ) :
    (pweMatrixP Nf τ ω ρ₀).IsHermitian := by
  ext p n; simp only [Matrix.conjTranspose_apply, pweMatrixP_apply, RCLike.star_def, map_mul,
    Complex.conj_ofReal, timeFourierCoeff_conj_neg, neg_sub]; ring

/-- Quadratic form identity for the PWE stiffness matrix $\mathbf{Q}$. -/
theorem pweMatrixQ_quadForm {Nf : ℕ} {τ : ℝ} {E₀ : ℝ → ℝ}
    (hE₀ : IntervalIntegrable E₀ volume 0 τ) (v : Fin (2 * Nf + 1) → ℂ) :
    star v ⬝ᵥ (pweMatrixQ Nf τ E₀ *ᵥ v) = (τ : ℂ)⁻¹ *
      (∫ T in (0 : ℝ)..τ, (E₀ T : ℂ) * Complex.normSq
        (∑ n : Fin (2 * Nf + 1),
          v n * Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf n) * T))) := by
  have hE₀c : IntervalIntegrable (fun T ↦ (E₀ T : ℂ)) volume 0 τ :=
    ⟨Complex.ofRealCLM.integrable_comp hE₀.1, Complex.ofRealCLM.integrable_comp hE₀.2⟩
  set ediff : Fin (2 * Nf + 1) → Fin (2 * Nf + 1) → ℝ → ℂ := fun p n T ↦
    Complex.exp (-Complex.I * (2 * Real.pi / τ * ((modeIdx Nf p - modeIdx Nf n : ℤ) : ℂ)) * T)
  have hterm : ∀ p n, IntervalIntegrable (fun T ↦ star (v p) * v n * ((E₀ T : ℂ) * ediff p n T))
      volume 0 τ := fun _ _ ↦ (hE₀c.mul_continuousOn (by fun_prop)).const_mul _
  have hinner : ∀ p, IntervalIntegrable
      (fun T ↦ ∑ n : Fin (2 * Nf + 1), star (v p) * v n * ((E₀ T : ℂ) * ediff p n T))
      volume 0 τ := fun p ↦ (IntervalIntegrable.sum Finset.univ fun n _ ↦ hterm p n).congr
        fun _ _ ↦ by simp only [Finset.sum_apply]
  simp_rw [show ∀ T : ℝ, (E₀ T : ℂ) * Complex.normSq
        (∑ n, v n * Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf n) * T)) =
      ∑ p, ∑ n, star (v p) * v n * ((E₀ T : ℂ) * ediff p n T) from fun T ↦ by
    rw [← conj_mul_self_eq_normSq, map_sum, Finset.sum_mul]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj]
    have hexp : Complex.exp (starRingEnd ℂ (Complex.I * (2 * Real.pi / τ * modeIdx Nf p) * T)) *
        Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf n) * T) = ediff p n T := by
      rw [← Complex.exp_add]; simp only [ediff]; congr 1
      simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_intCast,
        Int.cast_sub]; ring
    calc _ = star (v p) * v n * ((E₀ T : ℂ) *
            (Complex.exp (starRingEnd ℂ (Complex.I * (2 * Real.pi / τ * modeIdx Nf p) * T)) *
              Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf n) * T))) := by
            simp only [RCLike.star_def]; ring
      _ = _ := by rw [hexp]]
  rw [intervalIntegral.integral_finsetSum fun p _ ↦ hinner p, Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, pweMatrixQ_apply, timeFourierCoeff_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun n _ ↦ hterm p n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [intervalIntegral.integral_const_mul]; simp only [ediff]; ring

/-- Quadratic form identity for the PWE inertia matrix $\mathbf{P}(\omega)$. -/
theorem pweMatrixP_quadForm {Nf : ℕ} {τ ω : ℝ} {ρ₀ : ℝ → ℝ}
    (hρ₀ : IntervalIntegrable ρ₀ volume 0 τ) (v : Fin (2 * Nf + 1) → ℂ) :
    star v ⬝ᵥ (pweMatrixP Nf τ ω ρ₀ *ᵥ v) = (τ : ℂ)⁻¹ *
      (∫ T in (0 : ℝ)..τ, (ρ₀ T : ℂ) * Complex.normSq
        (∑ n : Fin (2 * Nf + 1), ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) * v n *
          Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf n) * T))) := by
  let w : Fin (2 * Nf + 1) → ℂ :=
    fun n ↦ ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) * v n
  rw [show star v ⬝ᵥ (pweMatrixP Nf τ ω ρ₀ *ᵥ v) = star w ⬝ᵥ (pweMatrixQ Nf τ ρ₀ *ᵥ w) by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, pweMatrixP_apply, pweMatrixQ_apply, w,
      Finset.mul_sum, star_mul', RCLike.star_def, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    pweMatrixQ_quadForm hρ₀ w]

private theorem pweMatrixQ_const_one {Nf : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    pweMatrixQ Nf τ (fun _ ↦ 1) = 1 := by
  ext p n; rw [pweMatrixQ_apply, Matrix.one_apply, timeFourierCoeff_eq_symm_interval (fun _ ↦ rfl)]
  have hortho := periodicInner_fourier_ortho hτ (modeIdx Nf n) (modeIdx Nf p)
  rw [periodicInner_def] at hortho
  rw [intervalIntegral.integral_congr (g := fun T ↦
      Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf n) * T) *
        starRingEnd ℂ (Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf p) * T))) fun _ _ ↦ by
    dsimp only; rw [Complex.ofReal_one, one_mul, ← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_intCast,
      Int.cast_sub]; ring, hortho]
  simp only [show modeIdx Nf n = modeIdx Nf p ↔ p = n from
    ⟨fun h ↦ (modeIdx_injective Nf h).symm, fun h ↦ by rw [h]⟩]

/-- **Positive definiteness of $\mathbf{Q}$** (Appendix B, Remark 5). -/
theorem pweMatrixQ_posDef {Nf : ℕ} {τ : ℝ} {E₀ : ℝ → ℝ}
    (hτ : 0 < τ) (hE₀_cont : ContinuousOn E₀ (Set.Icc 0 τ))
    (hE₀_pos : ∀ T ∈ Set.Icc 0 τ, 0 < E₀ T) :
    (pweMatrixQ Nf τ E₀).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨pweMatrixQ_isHermitian Nf τ E₀, fun v hv ↦ ?_⟩
  set g : ℝ → ℂ := fun T ↦
    ∑ n : Fin (2 * Nf + 1), v n * Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf n) * T)
  have hg_cont : Continuous (fun T ↦ Complex.normSq (g T)) :=
    Complex.continuous_normSq.comp (by fun_prop)
  rw [pweMatrixQ_quadForm (Set.uIcc_of_le hτ.le ▸ hE₀_cont).intervalIntegrable v,
    inv_integral_ofReal_mul_normSq τ E₀ g, Complex.zero_lt_real]
  rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hτ.le) hE₀_cont with ⟨T₀, hT₀, hmin⟩
  have hparseval : τ⁻¹ * (∫ T in (0 : ℝ)..τ, Complex.normSq (g T)) =
      ∑ n : Fin (2 * Nf + 1), Complex.normSq (v n) := by
    have h1 := pweMatrixQ_quadForm (Nf := Nf) (τ := τ) (E₀ := fun _ ↦ 1) intervalIntegrable_const v
    rw [pweMatrixQ_const_one hτ, Matrix.one_mulVec, inv_integral_ofReal_mul_normSq τ _ g] at h1
    have hlhs : star v ⬝ᵥ v = ((∑ n, Complex.normSq (v n) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_mul_self_eq_normSq,
        Complex.ofReal_sum]
    simpa only [one_mul] using Complex.ofReal_injective (hlhs.symm.trans h1).symm
  have hsum_pos : 0 < ∑ n : Fin (2 * Nf + 1), Complex.normSq (v n) := by
    rcases (by by_contra h; push Not at h; exact hv (funext h) : ∃ n, v n ≠ 0) with ⟨n₀, hn₀⟩
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hn₀)
      (Finset.single_le_sum (fun n _ ↦ Complex.normSq_nonneg (v n)) (Finset.mem_univ n₀))
  have hmono : E₀ T₀ * (∫ T in (0 : ℝ)..τ, Complex.normSq (g T)) ≤
      ∫ T in (0 : ℝ)..τ, E₀ T * Complex.normSq (g T) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hτ.le
      ((hg_cont.const_mul (E₀ T₀)).intervalIntegrable 0 τ)
      ((Set.uIcc_of_le hτ.le ▸ (hE₀_cont.mul hg_cont.continuousOn)).intervalIntegrable)
      fun T hT ↦ mul_le_mul_of_nonneg_right (hmin hT) (Complex.normSq_nonneg _)
  have hle : E₀ T₀ * (τ⁻¹ * (∫ T in (0 : ℝ)..τ, Complex.normSq (g T))) ≤
      τ⁻¹ * (∫ T in (0 : ℝ)..τ, E₀ T * Complex.normSq (g T)) := by
    linarith [mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hτ.le)]
  rw [hparseval] at hle; exact lt_of_lt_of_le (mul_pos (hE₀_pos T₀ hT₀) hsum_pos) hle

/-- **Positive semidefiniteness of $\mathbf{P}(\omega)$** (Appendix B, Remark 5). -/
theorem pweMatrixP_posSemidef {Nf : ℕ} {τ ω : ℝ} {ρ₀ : ℝ → ℝ}
    (hτ : 0 < τ) (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 τ))
    (hρ₀_nn : ∀ T ∈ Set.Icc 0 τ, 0 ≤ ρ₀ T) :
    (pweMatrixP Nf τ ω ρ₀).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨pweMatrixP_isHermitian Nf τ ω ρ₀, fun v ↦ ?_⟩
  set g : ℝ → ℂ := fun T ↦ ∑ n : Fin (2 * Nf + 1),
    ((2 * Real.pi / τ * (modeIdx Nf n : ℝ) + ω : ℝ) : ℂ) * v n *
      Complex.exp (Complex.I * (2 * Real.pi / τ * modeIdx Nf n) * T)
  rw [pweMatrixP_quadForm (Set.uIcc_of_le hτ.le ▸ hρ₀_cont).intervalIntegrable v,
    inv_integral_ofReal_mul_normSq τ ρ₀ g, Complex.zero_le_real]
  exact mul_nonneg (inv_nonneg.mpr hτ.le) (intervalIntegral.integral_nonneg hτ.le fun T hT ↦
    mul_nonneg (hρ₀_nn T hT) (Complex.normSq_nonneg _))

private theorem isHermitian_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hA.eigenvectorUnitary.1ᴴ * hA.eigenvectorUnitary.1 = 1 ∧
      hA.eigenvectorUnitary.1ᴴ * A * hA.eigenvectorUnitary.1 =
        Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) := by
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.1
  have hU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  refine ⟨hU, ?_⟩
  conv_lhs => rw [show A = U * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * Uᴴ by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, Matrix.mul_one]

/-- **Remark 5** (`\label{AppPWE}`): existence of an invertible $\mathbf{Q}$-orthonormal
generalized eigenvector matrix $V$ and real nonnegative eigenvalues $\lambda_j \ge 0$ solving
$\mathbf{P}(\omega) V = \mathbf{Q} V \mathrm{diag}(\lambda)$. -/
theorem pwe_generalized_eigenbasis {Nf : ℕ} {τ ω : ℝ} {ρ₀ E₀ : ℝ → ℝ}
    (hτ : 0 < τ) (hE₀_cont : ContinuousOn E₀ (Set.Icc 0 τ)) (hE₀_pos : ∀ T ∈ Set.Icc 0 τ, 0 < E₀ T)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 τ)) (hρ₀_nn : ∀ T ∈ Set.Icc 0 τ, 0 ≤ ρ₀ T) :
    ∃ (V : Matrix (Fin (2 * Nf + 1)) (Fin (2 * Nf + 1)) ℂ) (lam : Fin (2 * Nf + 1) → ℝ),
      IsUnit V ∧ (∀ j, 0 ≤ lam j) ∧ Vᴴ * pweMatrixQ Nf τ E₀ * V = 1 ∧
      pweMatrixP Nf τ ω ρ₀ * V = pweMatrixQ Nf τ E₀ * V * Matrix.diagonal (fun j ↦ (lam j : ℂ)) ∧
      (∀ j, pweMatrixP Nf τ ω ρ₀ *ᵥ (fun i ↦ V i j) =
        (lam j : ℂ) • (pweMatrixQ Nf τ E₀ *ᵥ (fun i ↦ V i j))) := by
  have hQ_pd := pweMatrixQ_posDef (Nf := Nf) hτ hE₀_cont hE₀_pos
  have hP_psd := pweMatrixP_posSemidef (Nf := Nf) (ω := ω) hτ hρ₀_cont hρ₀_nn
  set Q := pweMatrixQ Nf τ E₀; set P := pweMatrixP Nf τ ω ρ₀; have hQ := hQ_pd.isHermitian
  rcases isHermitian_unitary_diag hQ with ⟨_, hUQU⟩
  set Dinv : Matrix (Fin (2 * Nf + 1)) (Fin (2 * Nf + 1)) ℂ :=
    Matrix.diagonal fun i ↦ ((Real.sqrt (hQ.eigenvalues i))⁻¹ : ℂ)
  have hDinv_H : Dinvᴴ = Dinv := by ext i j; by_cases h : i = j <;> simp [Dinv, h, eq_comm]
  set S := hQ.eigenvectorUnitary.1 * Dinv
  have hSQS : Sᴴ * Q * S = 1 := by
    calc Sᴴ * Q * S = Dinv * (hQ.eigenvectorUnitary.1ᴴ * Q * hQ.eigenvectorUnitary.1) * Dinv := by
            simp only [S, Matrix.conjTranspose_mul, hDinv_H, Matrix.mul_assoc]
      _ = Matrix.diagonal fun _ ↦ (1 : ℂ) := by
          rw [hUQU]; simp only [Dinv, Matrix.diagonal_mul_diagonal]; congr 1; funext i
          have hpos : 0 < hQ.eigenvalues i := hQ_pd.eigenvalues_pos i
          have hsq : Real.sqrt (hQ.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
          have hmul : (Real.sqrt (hQ.eigenvalues i))⁻¹ *
              (Real.sqrt (hQ.eigenvalues i) * Real.sqrt (hQ.eigenvalues i)) *
              (Real.sqrt (hQ.eigenvalues i))⁻¹ = 1 := by field_simp [hsq]
          rw [Real.mul_self_sqrt hpos.le] at hmul
          simpa only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_one] using congrArg Complex.ofReal hmul
      _ = 1 := Matrix.diagonal_one
  set H := Sᴴ * P * S; have hH_psd : H.PosSemidef := hP_psd.conjTranspose_mul_mul_same S
  have hH := hH_psd.isHermitian; rcases isHermitian_unitary_diag hH with ⟨hUH_mul, hUHU⟩
  set V := S * hH.eigenvectorUnitary.1; set lam := hH.eigenvalues
  have hVQ : Vᴴ * Q * V = 1 := by
    calc Vᴴ * Q * V = hH.eigenvectorUnitary.1ᴴ * (Sᴴ * Q * S) * hH.eigenvectorUnitary.1 := by
          simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hSQS, Matrix.mul_one, hUH_mul]
  have hVP : Vᴴ * P * V = Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by
    calc Vᴴ * P * V = hH.eigenvectorUnitary.1ᴴ * H * hH.eigenvectorUnitary.1 := by
          simp only [V, H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (lam j : ℂ)) := hUHU
  have hV_unit : IsUnit V := V.isUnit_iff_isUnit_det.mpr <|
    isUnit_iff_exists_inv'.mpr ⟨(Vᴴ * Q).det, by rw [← Matrix.det_mul, hVQ, Matrix.det_one]⟩
  have hVH_unit : IsUnit Vᴴ := Vᴴ.isUnit_iff_isUnit_det.mpr <|
    isUnit_iff_exists_inv.mpr ⟨(Q * V).det, by
      rw [← Matrix.det_mul, ← Matrix.mul_assoc, hVQ, Matrix.det_one]⟩
  have hPV : P * V = Q * V * Matrix.diagonal (fun j ↦ (lam j : ℂ)) :=
    hVH_unit.mul_left_cancel <| by
      calc Vᴴ * (P * V) = Vᴴ * P * V := (Matrix.mul_assoc _ _ _).symm
        _ = (Vᴴ * Q * V) * Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by rw [hVP, hVQ, Matrix.one_mul]
        _ = Vᴴ * (Q * V * Matrix.diagonal (fun j ↦ (lam j : ℂ))) := by simp only [Matrix.mul_assoc]
  refine ⟨V, lam, hV_unit, fun j ↦ hH_psd.eigenvalues_nonneg j, hVQ, hPV, fun j ↦ ?_⟩
  ext i; have hij := congr_fun (congr_fun hPV i) j; rw [Matrix.mul_diagonal] at hij
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    mul_comm (lam j : ℂ)] using hij

/-- **Reality and nonnegativity of every PWE generalized eigenvalue** (Appendix B, Remark 5). -/
theorem pwe_generalized_eigenvalue_real_nonneg {Nf : ℕ} {τ ω : ℝ} {ρ₀ E₀ : ℝ → ℝ}
    (hτ : 0 < τ) (hE₀_cont : ContinuousOn E₀ (Set.Icc 0 τ)) (hE₀_pos : ∀ T ∈ Set.Icc 0 τ, 0 < E₀ T)
    (hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 τ)) (hρ₀_nn : ∀ T ∈ Set.Icc 0 τ, 0 ≤ ρ₀ T)
    {μ : ℂ} {v : Fin (2 * Nf + 1) → ℂ} (hv : v ≠ 0)
    (heig : pweMatrixP Nf τ ω ρ₀ *ᵥ v = μ • (pweMatrixQ Nf τ E₀ *ᵥ v)) :
    μ.im = 0 ∧ 0 ≤ μ.re := by
  have hQ_pd := pweMatrixQ_posDef (Nf := Nf) hτ hE₀_cont hE₀_pos
  have hP_psd := pweMatrixP_posSemidef (Nf := Nf) (ω := ω) hτ hρ₀_cont hρ₀_nn
  have hray : star v ⬝ᵥ (pweMatrixP Nf τ ω ρ₀ *ᵥ v) =
      μ * (star v ⬝ᵥ (pweMatrixQ Nf τ E₀ *ᵥ v)) := by rw [heig, dotProduct_smul, smul_eq_mul]
  have hP_nn := Complex.nonneg_iff.mp (hP_psd.dotProduct_mulVec_nonneg v)
  have hQ_pos := Complex.pos_iff.mp (hQ_pd.dotProduct_mulVec_pos hv)
  have him : μ.im * (star v ⬝ᵥ (pweMatrixQ Nf τ E₀ *ᵥ v)).re = 0 := by
    have h := congrArg Complex.im hray
    simp only [Complex.mul_im, hP_nn.2.symm, hQ_pos.2.symm, mul_zero, zero_add] at h; exact h.symm
  have hre : μ.re * (star v ⬝ᵥ (pweMatrixQ Nf τ E₀ *ᵥ v)).re =
      (star v ⬝ᵥ (pweMatrixP Nf τ ω ρ₀ *ᵥ v)).re := by
    have h := congrArg Complex.re hray
    simp only [Complex.mul_re, hQ_pos.2.symm, mul_zero, sub_zero] at h; exact h.symm
  refine ⟨(mul_eq_zero.mp him).resolve_right (ne_of_gt hQ_pos.1), ?_⟩
  by_contra hneg; push Not at hneg
  linarith [mul_neg_of_neg_of_pos hneg hQ_pos.1, hP_nn.1]

end

end Papers.arxiv_2603_27641
