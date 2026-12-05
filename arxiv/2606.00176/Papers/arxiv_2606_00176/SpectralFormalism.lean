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

public import Papers.arxiv_2606_00176.ClassicalAndFokkerPlanck

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# General Spectral Formalism and Dimensionless Reduction

This module formalizes Section 3, Appendix A.2, and Section 4.1 of
*Eigenvalue formulation of Stochastic Inflation and application to large perturbation generating
inflationary features* (`arXiv:2606.00176v3`):

1. **Eigenvalue problem and spectral decomposition** (Section 3): mode PDE satisfaction for the
   adjoint Fokker–Planck operator `adjointFPEOp`, equivalence between the operator eigenvalue
   equation and the second-order ODE (`eq:FPE_Phi_n`), weighted orthonormality `slOrthonormal`,
   and the general spectral expansion `spectralPDF` (`eq:PDF_gen_form_Phi`) together with the
   shifted $\delta\mathcal{N}$ distribution (`eq:PDF_gen_form_delta_N_1`).
2. **Fourier's trick, moments, and normalization** (Section 3 and Appendix A.2): integration by
   parts for regularized derivative-of-delta initial conditions (`eq:ini_cond_PDF_function`,
   `eq:ini_cond_PDF_delta_der`, `eq:c_n_Fourier_trick`), term-by-term factorial moments
   $\langle \mathcal{N}^m \rangle$ (`eq:m_Moment_N`, `eq:1st_Moment_N`), total probability
   integral (`eq:c_n_sum_identity`), and the boundary limit formula for $\mathcal{B}$ (`eq:To_B`).
3. **Dimensionless field coordinate $f$** (Section 4.1): affine transformation
   $f = (\Phi - \phi_A)/\Delta\phi_{\mathrm{well}}$, dimensionless parameters $\alpha(f)$,
   $\beta_n = 2\varepsilon\Lambda_n$,
   $\varepsilon = \Delta\phi_{\mathrm{well}}^2/\Sigma_{\phi\phi}$, non-negativity of $\alpha(f)$
   across sign choices, constant-$\eta_H$ drift form, ODE and mixed boundary condition
   equivalences, weight and orthonormality rescaling (`eq:w_f_final`, `eq:Psi_n_othonormal_f`),
   and chain-rule formulas for $P(\mathcal{N}; f)$, $\mathcal{B}$, and $\langle \mathcal{N} \rangle$
   (`eq:PDF_N_f`–`eq:N_avg_f`).

## Main declarations

* `Papers.«arxiv-2606.00176».spectralMode`, `Papers.«arxiv-2606.00176».spectralPDF`,
  `Papers.«arxiv-2606.00176».slOrthonormal`, `Papers.«arxiv-2606.00176».spectralCoeff`.
* `Papers.«arxiv-2606.00176».spectralMode_satisfies_adjointFPE`,
  `Papers.«arxiv-2606.00176».adjointFPEOp_const_eigen_iff_ode`,
  `Papers.«arxiv-2606.00176».fourierTrickApprox_eq_ibp`,
  `Papers.«arxiv-2606.00176».fourierTrick_tendsto_coeff`,
  `Papers.«arxiv-2606.00176».nthMomentN_spectralPDF`,
  `Papers.«arxiv-2606.00176».firstMomentN_spectralPDF`,
  `Papers.«arxiv-2606.00176».totalIntegral_spectralPDF`,
  `Papers.«arxiv-2606.00176».normFactor_eq_inv_of_boundary_limit`.
* `Papers.«arxiv-2606.00176».dimlessField`, `Papers.«arxiv-2606.00176».dimField`,
  `Papers.«arxiv-2606.00176».dimlessEpsilon`, `Papers.«arxiv-2606.00176».dimlessAlpha`,
  `Papers.«arxiv-2606.00176».dimlessBeta`, `Papers.«arxiv-2606.00176».slWeightDimless`,
  `Papers.«arxiv-2606.00176».spectralCoeffDimless`,
  `Papers.«arxiv-2606.00176».eigenODE_dimless_iff`,
  `Papers.«arxiv-2606.00176».mixedBC_dimless_iff`,
  `Papers.«arxiv-2606.00176».slOrthonormal_dimless_iff`,
  `Papers.«arxiv-2606.00176».spectralPDF_dimless_eq`.
-/

namespace Papers.arxiv_2606_00176

open MeasureTheory Set Filter

public section

/-! ### 1. Eigenvalue Problem, Spectral Series, Fourier's Trick, and Moments (Sec 3, App A.2) -/

section SpectralExpansion

/-- Single spectral mode $u(N, \Phi) = c\,\Psi(\Phi)\,e^{-\Lambda N}$ in `eq:PDF_gen_form_Phi`
(`SI_EigenTech_arXiv3.tex`). -/
noncomputable def spectralMode (c : ℝ) (Psi : ℝ → ℝ) (lam N Phi : ℝ) : ℝ :=
  c * Psi Phi * Real.exp (-lam * N)

/-- Definitional equality for `spectralMode`. -/
lemma spectralMode_def (c : ℝ) (Psi : ℝ → ℝ) (lam : ℝ) :
    spectralMode c Psi lam = fun N Phi ↦ c * Psi Phi * Real.exp (-lam * N) := by
  ext N Phi; rw [spectralMode]

/-- Pointwise evaluation of `spectralMode`. -/
@[simp] lemma spectralMode_apply (c : ℝ) (Psi : ℝ → ℝ) (lam N Phi : ℝ) :
    spectralMode c Psi lam N Phi = c * Psi Phi * Real.exp (-lam * N) := by
  rw [spectralMode]

/-- Time derivative of a spectral mode with respect to $N$. -/
theorem hasDerivAt_spectralMode (c : ℝ) (Psi : ℝ → ℝ) (lam N Phi : ℝ) :
    HasDerivAt (fun t ↦ spectralMode c Psi lam t Phi)
      (-lam * spectralMode c Psi lam N Phi) N := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) N := by
    simpa using (hasDerivAt_id N).const_mul (-lam)
  have h2 := (h1.exp).const_mul (c * Psi Phi)
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [spectralMode_apply]
  · rw [spectralMode_apply]
    ring

/-- Each eigenmode generated by an eigenfunction $\hat{\mathcal{L}}_{\mathrm{FP}}^\dagger \Psi =
-\Lambda \Psi$ satisfies the adjoint Fokker–Planck PDE $\partial_{\mathcal{N}} u =
\hat{\mathcal{L}}_{\mathrm{FP}}^\dagger u$ (`eq:Adj_FPE_Phi` and `eq:FPE_eigen_gen_Phi`,
`SI_EigenTech_arXiv3.tex`). -/
theorem spectralMode_satisfies_adjointFPE (c : ℝ) {Dphi Sigma Psi : ℝ → ℝ} {lam N Phi : ℝ}
    (heig : adjointFPEOp Dphi Sigma Psi Phi = -lam * Psi Phi) :
    deriv (fun t ↦ spectralMode c Psi lam t Phi) N =
      adjointFPEOp Dphi Sigma (spectralMode c Psi lam N) Phi := by
  have hL : deriv (fun t ↦ spectralMode c Psi lam t Phi) N =
      -lam * spectralMode c Psi lam N Phi :=
    (hasDerivAt_spectralMode c Psi lam N Phi).deriv
  have hfun : spectralMode c Psi lam N = fun x ↦ (c * Real.exp (-lam * N)) * Psi x := by
    ext x
    rw [spectralMode_apply]
    ring
  have hd1 : deriv (spectralMode c Psi lam N) =
      fun x ↦ (c * Real.exp (-lam * N)) * deriv Psi x := by
    rw [hfun]
    ext x
    exact deriv_const_mul_field (c * Real.exp (-lam * N))
  have hd2 : deriv (deriv (spectralMode c Psi lam N)) Phi =
      (c * Real.exp (-lam * N)) * deriv (deriv Psi) Phi := by
    rw [hd1]
    exact deriv_const_mul_field (c * Real.exp (-lam * N))
  have hR : adjointFPEOp Dphi Sigma (spectralMode c Psi lam N) Phi =
      (c * Real.exp (-lam * N)) * adjointFPEOp Dphi Sigma Psi Phi := by
    rw [adjointFPEOp_apply, adjointFPEOp_apply, hd2, hd1]
    ring
  rw [hL, hR, heig, spectralMode_apply]
  ring

/-- Equivalence between the operator eigenvalue equation
$\hat{\mathcal{L}}_{\mathrm{FP}}^\dagger \Psi = -\Lambda \Psi$ (`eq:FPE_eigen_gen_Phi`) and the
second-order ODE $\Psi'' + \frac{2 D_\phi}{\Sigma_{\phi\phi}} \Psi' +
\frac{2\Lambda}{\Sigma_{\phi\phi}}\Psi = 0$ (`eq:FPE_Phi_n`,
`SI_EigenTech_arXiv3.tex`). -/
theorem adjointFPEOp_const_eigen_iff_ode (Dphi : ℝ → ℝ) {Sigma0 : ℝ} (hS : Sigma0 ≠ 0)
    (Psi : ℝ → ℝ) (lam Phi : ℝ) :
    adjointFPEOp Dphi (fun _ ↦ Sigma0) Psi Phi = -lam * Psi Phi ↔
      deriv (deriv Psi) Phi + (2 * Dphi Phi / Sigma0) * deriv Psi Phi +
        (2 * lam / Sigma0) * Psi Phi = 0 := by
  rw [adjointFPEOp_apply]
  constructor <;> intro h
  · have hmul := congrArg (fun x ↦ (2 / Sigma0) * (x + lam * Psi Phi)) h
    have hr : (2 / Sigma0) * (-lam * Psi Phi + lam * Psi Phi) = 0 := by ring
    rw [hr] at hmul
    calc deriv (deriv Psi) Phi + (2 * Dphi Phi / Sigma0) * deriv Psi Phi +
          (2 * lam / Sigma0) * Psi Phi
        = (2 / Sigma0) * (Dphi Phi * deriv Psi Phi +
            (1 / 2) * Sigma0 * deriv (deriv Psi) Phi + lam * Psi Phi) := by
          field_simp [hS]
          ring
      _ = 0 := hmul
  · have hmul := congrArg (fun x ↦ (Sigma0 / 2) * x - lam * Psi Phi) h
    have hr : (Sigma0 / 2) * (0 : ℝ) - lam * Psi Phi = -lam * Psi Phi := by ring
    rw [hr] at hmul
    calc Dphi Phi * deriv Psi Phi + (1 / 2) * Sigma0 * deriv (deriv Psi) Phi
        = (Sigma0 / 2) * (deriv (deriv Psi) Phi + (2 * Dphi Phi / Sigma0) * deriv Psi Phi +
            (2 * lam / Sigma0) * Psi Phi) - lam * Psi Phi := by
          field_simp [hS]
          ring
      _ = -lam * Psi Phi := hmul

/-- Orthonormality condition $\langle \Psi_n, \Psi_m \rangle_w = \delta_{nm}$ on $[\phi_A, \phi_R]$
(`eq:Psi_n_othonormal_correct`, `SI_EigenTech_arXiv3.tex`). -/
def slOrthonormal (w : ℝ → ℝ) (phiA phiR : ℝ) (Psi : ℕ → ℝ → ℝ) : Prop :=
  ∀ n m : ℕ, slInnerProduct w (Psi n) (Psi m) phiA phiR = if n = m then 1 else 0

/-- Definitional equality for `slOrthonormal`. -/
lemma slOrthonormal_def (w : ℝ → ℝ) (phiA phiR : ℝ) (Psi : ℕ → ℝ → ℝ) :
    slOrthonormal w phiA phiR Psi =
      ∀ n m : ℕ, slInnerProduct w (Psi n) (Psi m) phiA phiR = if n = m then 1 else 0 := by
  rw [slOrthonormal]

/-- Equivalence characterization of `slOrthonormal`. -/
@[simp] lemma slOrthonormal_iff (w : ℝ → ℝ) (phiA phiR : ℝ) (Psi : ℕ → ℝ → ℝ) :
    slOrthonormal w phiA phiR Psi ↔
      ∀ n m : ℕ, slInnerProduct w (Psi n) (Psi m) phiA phiR = if n = m then 1 else 0 := by
  rw [slOrthonormal_def]

/-- General spectral expansion $P(\mathcal{N}; \Phi) = \sum_{n=0}^\infty c_n \Psi_n(\Phi)
e^{-\Lambda_n \mathcal{N}}$ from `eq:PDF_gen_form_Phi` (`SI_EigenTech_arXiv3.tex`). -/
noncomputable def spectralPDF (c : ℕ → ℝ) (Psi : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (N Phi : ℝ) : ℝ :=
  ∑' n : ℕ, c n * Psi n Phi * Real.exp (-lam n * N)

/-- Definitional equality for `spectralPDF`. -/
lemma spectralPDF_def (c : ℕ → ℝ) (Psi : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) :
    spectralPDF c Psi lam = fun N Phi ↦ ∑' n : ℕ, c n * Psi n Phi * Real.exp (-lam n * N) := by
  ext N Phi; rw [spectralPDF]

/-- Pointwise evaluation of `spectralPDF`. -/
@[simp] lemma spectralPDF_apply (c : ℕ → ℝ) (Psi : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (N Phi : ℝ) :
    spectralPDF c Psi lam N Phi = ∑' n : ℕ, c n * Psi n Phi * Real.exp (-lam n * N) := by
  rw [spectralPDF]

/-- Shifted $\delta\mathcal{N}$ spectral series (`eq:PDF_gen_form_delta_N_1`,
`SI_EigenTech_arXiv3.tex`): $P(\delta\mathcal{N}; \Phi) = \sum_n c_n
e^{-\Lambda_n \langle \mathcal{N} \rangle} \Psi_n(\Phi) e^{-\Lambda_n \delta\mathcal{N}}$. -/
theorem deltaNPDF_spectralPDF (c : ℕ → ℝ) (Psi : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (meanN deltaN Phi : ℝ) :
    deltaNPDF (fun N ↦ spectralPDF c Psi lam N Phi) meanN deltaN =
      ∑' n : ℕ, c n * Real.exp (-lam n * meanN) * Psi n Phi * Real.exp (-lam n * deltaN) := by
  rw [deltaNPDF_apply, spectralPDF_apply]
  refine tsum_congr fun n ↦ ?_
  have hexp : Real.exp (-lam n * (deltaN + meanN)) =
      Real.exp (-lam n * meanN) * Real.exp (-lam n * deltaN) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Spectral coefficient formula $c_n = \mathcal{B}\,\frac{\mathrm{d}}{\mathrm{d}\Phi}
[w(\Phi)\Psi_n(\Phi)]\big|_{\Phi = \phi_A}$ from `eq:c_n_final` / `eq:c_n_Fourier_trick`
(`SI_EigenTech_arXiv3.tex`). -/
noncomputable def spectralCoeff (B : ℝ) (w Psi : ℝ → ℝ) (phiA : ℝ) : ℝ :=
  B * deriv (fun Phi ↦ w Phi * Psi Phi) phiA

/-- Definitional equality for `spectralCoeff`. -/
lemma spectralCoeff_def (B : ℝ) (w Psi : ℝ → ℝ) (phiA : ℝ) :
    spectralCoeff B w Psi phiA = B * deriv (fun Phi ↦ w Phi * Psi Phi) phiA := by
  rw [spectralCoeff]

/-- Pointwise evaluation of `spectralCoeff`. -/
@[simp] lemma spectralCoeff_apply (B : ℝ) (w Psi : ℝ → ℝ) (phiA : ℝ) :
    spectralCoeff B w Psi phiA = B * deriv (fun Phi ↦ w Phi * Psi Phi) phiA := by
  rw [spectralCoeff]

/-- Integration by parts for Fourier's trick on regularized derivative-of-delta initial
conditions $P_0^{(\varepsilon)}(\Phi) = -\mathcal{B}\,\rho'(\Phi)$ vanishing at $\phi_A, \phi_R$
(`eq:ini_cond_PDF_function`, `eq:c_n_Fourier_trick`,
`SI_EigenTech_arXiv3.tex`). -/
theorem fourierTrickApprox_eq_ibp (B : ℝ) {w Psi rho : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hPsi : ContDiff ℝ 1 Psi) (hrho : ContDiff ℝ 1 rho) {phiA phiR : ℝ}
    (h0 : rho phiA = 0) (h1 : rho phiR = 0) :
    slInnerProduct w Psi (fun Phi ↦ -B * deriv rho Phi) phiA phiR =
      B * ∫ Phi in phiA..phiR, deriv (fun x ↦ w x * Psi x) Phi * rho Phi := by
  let g : ℝ → ℝ := fun x ↦ w x * Psi x
  have hg : ContDiff ℝ 1 g := hw.mul hPsi
  have hg_diff : ∀ x ∈ uIcc phiA phiR, HasDerivAt g (deriv g x) x := fun x _ ↦
    (hg.differentiable one_ne_zero x).hasDerivAt
  have hrho_diff : ∀ x ∈ uIcc phiA phiR, HasDerivAt rho (deriv rho x) x := fun x _ ↦
    (hrho.differentiable one_ne_zero x).hasDerivAt
  have hg'_int : IntervalIntegrable (deriv g) volume phiA phiR :=
    (hg.continuous_deriv le_rfl).intervalIntegrable phiA phiR
  have hrho'_int : IntervalIntegrable (deriv rho) volume phiA phiR :=
    (hrho.continuous_deriv le_rfl).intervalIntegrable phiA phiR
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_diff hrho_diff hg'_int hrho'_int
  rw [h0, h1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hleft : slInnerProduct w Psi (fun Phi ↦ -B * deriv rho Phi) phiA phiR =
      -B * ∫ Phi in phiA..phiR, g Phi * deriv rho Phi := by
    rw [slInnerProduct_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [g]
    ring
  rw [hleft, hibp]
  ring

/-- Passing to the Dirac-delta limit along a regularized boundary-vanishing family $\rho_i$ yields
`spectralCoeff B w Psi phiA` (`eq:c_n_final`, `SI_EigenTech_arXiv3.tex`). -/
theorem fourierTrick_tendsto_coeff {ι : Type*} {l : Filter ι} (B : ℝ) {w Psi : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hPsi : ContDiff ℝ 1 Psi) {rho : ι → ℝ → ℝ}
    (hrho : ∀ i, ContDiff ℝ 1 (rho i)) {phiA phiR : ℝ} (h0 : ∀ i, rho i phiA = 0)
    (h1 : ∀ i, rho i phiR = 0)
    (hlim : Tendsto (fun i ↦ ∫ Phi in phiA..phiR, deriv (fun x ↦ w x * Psi x) Phi * rho i Phi)
      l (nhds (deriv (fun x ↦ w x * Psi x) phiA))) :
    Tendsto (fun i ↦ slInnerProduct w Psi (fun Phi ↦ -B * deriv (rho i) Phi) phiA phiR)
      l (nhds (spectralCoeff B w Psi phiA)) := by
  have heq : (fun i ↦ slInnerProduct w Psi (fun Phi ↦ -B * deriv (rho i) Phi) phiA phiR) =
      fun i ↦ B * ∫ Phi in phiA..phiR, deriv (fun x ↦ w x * Psi x) Phi * rho i Phi := by
    ext i
    exact fourierTrickApprox_eq_ibp B hw hPsi (hrho i) (h0 i) (h1 i)
  rw [heq, spectralCoeff_apply]
  exact hlim.const_mul B

/-- Single-mode improper exponential integral $\int_0^\infty N^m e^{-\Lambda N}\,\mathrm{d}N =
\frac{m!}{\Lambda^{m+1}}$ for $\Lambda > 0$ (`SI_EigenTech_arXiv3.tex`, Section 3). -/
theorem integral_pow_mul_exp_neg_mul_Ioi (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ N in Ioi (0 : ℝ), N ^ m * Real.exp (-lam * N) = (m.factorial : ℝ) / lam ^ (m + 1) := by
  have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hGamma := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hlam
  have hint_eq : (∫ N in Ioi (0 : ℝ), N ^ m * Real.exp (-lam * N)) =
      ∫ N in Ioi (0 : ℝ), N ^ (((m : ℝ) + 1) - 1) * Real.exp (-(lam * N)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hm : ((m : ℝ) + 1) - 1 = (m : ℝ) := by ring
    rw [hm, Real.rpow_natCast, neg_mul]
  rw [hint_eq, hGamma, Real.Gamma_nat_eq_factorial, one_div]
  have hpow : (lam⁻¹) ^ ((m : ℝ) + 1) = (lam ^ (m + 1))⁻¹ := by
    have hm1 : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hm1, Real.rpow_natCast, inv_pow]
  rw [hpow, div_eq_mul_inv]
  ring

/-- Integrability of $N^m e^{-\Lambda N}$ on $(0, \infty)$ for $\Lambda > 0$. -/
theorem integrableOn_pow_mul_exp_neg_mul_Ioi (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun N : ℝ ↦ N ^ m * Real.exp (-lam * N)) (Ioi 0) volume := by
  have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hG := Real.GammaIntegral_convergent ha
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ ((m : ℝ) + 1 - 1)) (0 : ℝ) hlam).mpr
    (by simpa [mul_zero] using hG)
  have hscale := hcomp.smul ((1 / lam) ^ m)
  refine hscale.congr' ?_ ?_
  · exact ((continuous_id.pow m).mul
      (Real.continuous_exp.comp (continuous_const_mul (-lam)))).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_
    have hm : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [hm, Real.rpow_natCast]
    have hmul : (lam * t) ^ m = lam ^ m * t ^ m := by ring
    rw [mul_comm (Real.exp (-(lam * t))), ← mul_assoc, hmul, one_div, inv_pow]
    have hlam_ne : lam ^ m ≠ 0 := pow_ne_zero m hlam.ne'
    congr 1
    field_simp [hlam_ne]

/-- First-passage $m$-th moment of a single exponentially decaying mode (`eq:m_Moment_N`). -/
theorem nthMomentN_spectralMode (m : ℕ) (c p : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    nthMomentN m (fun N ↦ c * p * Real.exp (-lam * N)) =
      ((m.factorial : ℝ) * c / lam ^ (m + 1)) * p := by
  rw [nthMomentN_apply]
  have hrew : (fun N : ℝ ↦ N ^ m * (c * p * Real.exp (-lam * N))) =
      fun N ↦ (c * p) * (N ^ m * Real.exp (-lam * N)) := by
    ext N; ring
  rw [hrew, integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi m hlam]
  ring

/-- Term-by-term $m$-th moment formula $\langle \mathcal{N}^m \rangle = \sum_{n=0}^\infty
\frac{m!\, c_n}{\Lambda_n^{m+1}} \Psi_n(\Phi)$ (`eq:m_Moment_N`,
`SI_EigenTech_arXiv3.tex`). -/
theorem nthMomentN_spectralPDF (m : ℕ) (c : ℕ → ℝ) (Psi : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (Phi : ℝ)
    (hlam : ∀ n, 0 < lam n)
    (hsumm : Summable (fun n ↦ |c n * Psi n Phi| / lam n ^ (m + 1))) :
    nthMomentN m (fun N ↦ spectralPDF c Psi lam N Phi) =
      ∑' n : ℕ, ((m.factorial : ℝ) * c n / lam n ^ (m + 1)) * Psi n Phi := by
  rw [nthMomentN_apply]
  have hf : ∀ n : ℕ,
      AEStronglyMeasurable (fun N : ℝ ↦ N ^ m * (c n * Psi n Phi * Real.exp (-lam n * N)))
        (volume.restrict (Ioi 0)) := fun n ↦ by
    have hcont : Continuous (fun N : ℝ ↦ N ^ m * (c n * Psi n Phi * Real.exp (-lam n * N))) :=
      (continuous_id.pow m).mul
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const_mul (-lam n))))
    exact hcont.aestronglyMeasurable
  have hint_n : ∀ n : ℕ,
      Integrable (fun N : ℝ ↦ N ^ m * (c n * Psi n Phi * Real.exp (-lam n * N)))
        (volume.restrict (Ioi 0)) := fun n ↦ by
    have hbase := (integrableOn_pow_mul_exp_neg_mul_Ioi m (hlam n)).integrable.smul
      (c n * Psi n Phi)
    refine hbase.congr (Eventually.of_forall fun N ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm_int : ∀ n : ℕ,
      ∫⁻ N in Ioi (0 : ℝ),
        ‖N ^ m * (c n * Psi n Phi * Real.exp (-lam n * N))‖ₑ =
      ENNReal.ofReal ((|c n * Psi n Phi| * (m.factorial : ℝ)) / lam n ^ (m + 1)) := fun n ↦ by
    rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hint_n n)]
    congr 1
    have hcongr : (∫ N in Ioi (0 : ℝ), ‖N ^ m * (c n * Psi n Phi * Real.exp (-lam n * N))‖) =
        |c n * Psi n Phi| * ∫ N in Ioi (0 : ℝ), N ^ m * Real.exp (-lam n * N) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun N hN ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hN.le m),
        abs_of_pos (Real.exp_pos _)]
      ring
    rw [hcongr, integral_pow_mul_exp_neg_mul_Ioi m (hlam n)]
    ring
  have hf' : (∑' n : ℕ, ∫⁻ N in Ioi (0 : ℝ),
      ‖N ^ m * (c n * Psi n Phi * Real.exp (-lam n * N))‖ₑ) ≠ ⊤ := by
    have hsumm_nn : Summable (fun n ↦
        ((|c n * Psi n Phi| * (m.factorial : ℝ)) / lam n ^ (m + 1)).toNNReal) := by
      refine Summable.toNNReal ?_
      have heq : (fun n ↦ (|c n * Psi n Phi| * (m.factorial : ℝ)) / lam n ^ (m + 1)) =
          fun n ↦ (m.factorial : ℝ) * (|c n * Psi n Phi| / lam n ^ (m + 1)) := by
        ext n; ring
      rw [heq]
      exact hsumm.mul_left _
    have hne := ENNReal.tsum_coe_ne_top_iff_summable.mpr hsumm_nn
    have hf_eq : (fun n : ℕ ↦ ∫⁻ N in Ioi (0 : ℝ),
          ‖N ^ m * (c n * Psi n Phi * Real.exp (-lam n * N))‖ₑ) =
        fun n : ℕ ↦
          (((|c n * Psi n Phi| * (m.factorial : ℝ)) / lam n ^ (m + 1)).toNNReal : ENNReal) :=
      funext fun n ↦ by rw [hnorm_int n, ENNReal.ofReal]
    rw [hf_eq]
    exact hne
  have hLHS : (∫ N in Ioi (0 : ℝ), N ^ m * spectralPDF c Psi lam N Phi) =
      ∫ N in Ioi (0 : ℝ), ∑' n : ℕ, N ^ m * (c n * Psi n Phi * Real.exp (-lam n * N)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun N _ ↦ ?_
    rw [spectralPDF_apply, tsum_mul_left]
  rw [hLHS, MeasureTheory.integral_tsum hf hf']
  refine tsum_congr fun n ↦ ?_
  have hmode : (∫ N in Ioi (0 : ℝ), N ^ m * (c n * Psi n Phi * Real.exp (-lam n * N))) =
      nthMomentN m (fun N ↦ c n * Psi n Phi * Real.exp (-lam n * N)) := by
    rw [nthMomentN_apply]
  rw [hmode, nthMomentN_spectralMode m (c n) (Psi n Phi) (hlam n)]

/-- First-moment specialization $\langle \mathcal{N} \rangle = \sum_{n=0}^\infty
\frac{c_n}{\Lambda_n^2}\Psi_n(\Phi)$ (`eq:1st_Moment_N`, `SI_EigenTech_arXiv3.tex`). -/
theorem firstMomentN_spectralPDF (c : ℕ → ℝ) (Psi : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (Phi : ℝ)
    (hlam : ∀ n, 0 < lam n)
    (hsumm : Summable (fun n ↦ |c n * Psi n Phi| / lam n ^ 2)) :
    firstMomentN (fun N ↦ spectralPDF c Psi lam N Phi) =
      ∑' n : ℕ, (c n / lam n ^ 2) * Psi n Phi := by
  rw [firstMomentN_eq_nthMomentN_one, nthMomentN_spectralPDF 1 c Psi lam Phi hlam hsumm]
  simp

/-- Total first-passage probability integral $\int_0^\infty P(\mathcal{N}; \Phi)\,\mathrm{d}
\mathcal{N} = \sum_{n=0}^\infty \frac{c_n}{\Lambda_n}\Psi_n(\Phi)$ (`eq:c_n_sum_identity`,
`SI_EigenTech_arXiv3.tex`). -/
theorem totalIntegral_spectralPDF (c : ℕ → ℝ) (Psi : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (Phi : ℝ)
    (hlam : ∀ n, 0 < lam n)
    (hsumm : Summable (fun n ↦ |c n * Psi n Phi| / lam n)) :
    ∫ N in Ioi (0 : ℝ), spectralPDF c Psi lam N Phi =
      ∑' n : ℕ, (c n / lam n) * Psi n Phi := by
  have h0 := nthMomentN_spectralPDF 0 c Psi lam Phi hlam (by simpa using hsumm)
  rw [nthMomentN_apply] at h0
  simpa using h0

/-- Normalization constant $\mathcal{B}$ determined by the unit-probability boundary limit
$\lim_{\Phi \to \phi_A^+} \int_0^\infty P(\mathcal{N}; \Phi)\,\mathrm{d}\mathcal{N} = 1$
(`eq:To_B` and `eq:to_B_gen`, `SI_EigenTech_arXiv3.tex`). -/
theorem normFactor_eq_inv_of_boundary_limit {B L : ℝ} (w : ℝ → ℝ) (Psi : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (phiA : ℝ)
    (hnorm : Tendsto (fun Phi ↦ ∑' m : ℕ, (spectralCoeff B w (Psi m) phiA / lam m) * Psi m Phi)
      (nhdsWithin phiA (Ioi phiA)) (nhds 1))
    (hsum : Tendsto (fun Phi ↦ ∑' m : ℕ, (deriv (fun x ↦ w x * Psi m x) phiA / lam m) * Psi m Phi)
      (nhdsWithin phiA (Ioi phiA)) (nhds L)) :
    B = L⁻¹ := by
  have heq : (fun Phi ↦ ∑' m : ℕ, (spectralCoeff B w (Psi m) phiA / lam m) * Psi m Phi) =
      fun Phi ↦ B * ∑' m : ℕ, (deriv (fun x ↦ w x * Psi m x) phiA / lam m) * Psi m Phi := by
    ext Phi
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [spectralCoeff_apply]
    ring
  rw [heq] at hnorm
  have hBL : B * L = 1 := (tendsto_nhds_unique hnorm (hsum.const_mul B)).symm
  exact eq_inv_of_mul_eq_one_left hBL

end SpectralExpansion

/-! ### 2. Dimensionless Field Variable $f$ Reformulation (Section 4.1) -/

section DimensionlessVariables

/-- Dimensionless field coordinate $f(\Phi) = (\Phi - \phi_A)/\Delta\phi_{\mathrm{well}}$
(`eq:def_f`, `SI_EigenTech_arXiv3.tex`). -/
noncomputable def dimlessField (phiA deltaPhi Phi : ℝ) : ℝ :=
  (Phi - phiA) / deltaPhi

/-- Definitional equality for `dimlessField`. -/
lemma dimlessField_def (phiA deltaPhi : ℝ) :
    dimlessField phiA deltaPhi = fun Phi ↦ (Phi - phiA) / deltaPhi := by
  ext Phi; rw [dimlessField]

/-- Pointwise evaluation of `dimlessField`. -/
@[simp] lemma dimlessField_apply (phiA deltaPhi Phi : ℝ) :
    dimlessField phiA deltaPhi Phi = (Phi - phiA) / deltaPhi := by
  rw [dimlessField]

/-- Physical field $\Phi(f) = \phi_A + f\,\Delta\phi_{\mathrm{well}}$ inverse to `dimlessField`. -/
noncomputable def dimField (phiA deltaPhi f : ℝ) : ℝ :=
  phiA + f * deltaPhi

/-- Definitional equality for `dimField`. -/
lemma dimField_def (phiA deltaPhi : ℝ) :
    dimField phiA deltaPhi = fun f ↦ phiA + f * deltaPhi := by
  ext f; rw [dimField]

/-- Pointwise evaluation of `dimField`. -/
@[simp] lemma dimField_apply (phiA deltaPhi f : ℝ) :
    dimField phiA deltaPhi f = phiA + f * deltaPhi := by
  rw [dimField]

/-- Round-trip identity `dimlessField (dimField f) = f` when $\Delta\phi_{\mathrm{well}} \ne 0$. -/
lemma dimlessField_dimField (phiA : ℝ) {deltaPhi : ℝ} (hdelta : deltaPhi ≠ 0) (f : ℝ) :
    dimlessField phiA deltaPhi (dimField phiA deltaPhi f) = f := by
  simp [dimlessField_apply, dimField_apply]
  field_simp [hdelta]

/-- Round-trip identity `dimField (dimlessField Phi) = Phi` when
$\Delta\phi_{\mathrm{well}} \ne 0$. -/
lemma dimField_dimlessField (phiA : ℝ) {deltaPhi : ℝ} (hdelta : deltaPhi ≠ 0) (Phi : ℝ) :
    dimField phiA deltaPhi (dimlessField phiA deltaPhi Phi) = Phi := by
  simp [dimField_apply, dimlessField_apply]
  field_simp [hdelta]
  ring

/-- Dimensionless diffusion width
$\varepsilon = \Delta\phi_{\mathrm{well}}^2 / \Sigma_{\phi\phi}$
(`eq:def_varepsilon`, `SI_EigenTech_arXiv3.tex`). -/
noncomputable def dimlessEpsilon (deltaPhi Sigma0 : ℝ) : ℝ :=
  deltaPhi ^ 2 / Sigma0

/-- Definitional equality for `dimlessEpsilon`. -/
lemma dimlessEpsilon_def (deltaPhi Sigma0 : ℝ) :
    dimlessEpsilon deltaPhi Sigma0 = deltaPhi ^ 2 / Sigma0 := by
  rw [dimlessEpsilon]

/-- Pointwise evaluation of `dimlessEpsilon`. -/
@[simp] lemma dimlessEpsilon_apply (deltaPhi Sigma0 : ℝ) :
    dimlessEpsilon deltaPhi Sigma0 = deltaPhi ^ 2 / Sigma0 := by
  rw [dimlessEpsilon]

/-- Dimensionless drift parameter $\alpha(f) = -2 D_\phi(f)\Delta\phi_{\mathrm{well}} /
\Sigma_{\phi\phi}$ (`eq:def_alpha_f`, `SI_EigenTech_arXiv3.tex`). -/
noncomputable def dimlessAlpha (DphiVal deltaPhi Sigma0 : ℝ) : ℝ :=
  -2 * DphiVal * deltaPhi / Sigma0

/-- Definitional equality for `dimlessAlpha`. -/
lemma dimlessAlpha_def (DphiVal deltaPhi Sigma0 : ℝ) :
    dimlessAlpha DphiVal deltaPhi Sigma0 = -2 * DphiVal * deltaPhi / Sigma0 := by
  rw [dimlessAlpha]

/-- Pointwise evaluation of `dimlessAlpha`. -/
@[simp] lemma dimlessAlpha_apply (DphiVal deltaPhi Sigma0 : ℝ) :
    dimlessAlpha DphiVal deltaPhi Sigma0 = -2 * DphiVal * deltaPhi / Sigma0 := by
  rw [dimlessAlpha]

/-- Dimensionless eigenvalue
$\beta_n = 2 \Lambda_n \Delta\phi_{\mathrm{well}}^2 / \Sigma_{\phi\phi}$
(`eq:def_betan_f`, `SI_EigenTech_arXiv3.tex`). -/
noncomputable def dimlessBeta (lam deltaPhi Sigma0 : ℝ) : ℝ :=
  2 * lam * deltaPhi ^ 2 / Sigma0

/-- Definitional equality for `dimlessBeta`. -/
lemma dimlessBeta_def (lam deltaPhi Sigma0 : ℝ) :
    dimlessBeta lam deltaPhi Sigma0 = 2 * lam * deltaPhi ^ 2 / Sigma0 := by
  rw [dimlessBeta]

/-- Pointwise evaluation of `dimlessBeta`. -/
@[simp] lemma dimlessBeta_apply (lam deltaPhi Sigma0 : ℝ) :
    dimlessBeta lam deltaPhi Sigma0 = 2 * lam * deltaPhi ^ 2 / Sigma0 := by
  rw [dimlessBeta]

/-- Identity $\beta_n = 2 \varepsilon \Lambda_n$ (`SI_EigenTech_arXiv3.tex`, Section 4.1). -/
theorem dimlessBeta_eq_two_mul_eps (lam deltaPhi Sigma0 : ℝ) :
    dimlessBeta lam deltaPhi Sigma0 = 2 * dimlessEpsilon deltaPhi Sigma0 * lam := by
  simp only [dimlessBeta_apply, dimlessEpsilon_apply]
  ring

/-- Non-negativity of $\alpha(f)$ when $D_\phi \le 0$, $\Delta\phi_{\mathrm{well}} \ge 0$, and
$\Sigma_{\phi\phi} > 0$ (`SI_EigenTech_arXiv3.tex`, Section 4.1). -/
theorem dimlessAlpha_nonneg_of_neg_drift {DphiVal deltaPhi Sigma0 : ℝ}
    (hD : DphiVal ≤ 0) (hdelta : 0 ≤ deltaPhi) (hS : 0 < Sigma0) :
    0 ≤ dimlessAlpha DphiVal deltaPhi Sigma0 := by
  rw [dimlessAlpha_apply]
  have hnum : 0 ≤ -2 * DphiVal * deltaPhi := by nlinarith
  exact div_nonneg hnum hS.le

/-- Non-negativity of $\alpha(f)$ when $D_\phi \ge 0$, $\Delta\phi_{\mathrm{well}} \le 0$, and
$\Sigma_{\phi\phi} > 0$ (`SI_EigenTech_arXiv3.tex`, Section 4.1 footnote). -/
theorem dimlessAlpha_nonneg_of_pos_drift {DphiVal deltaPhi Sigma0 : ℝ}
    (hD : 0 ≤ DphiVal) (hdelta : deltaPhi ≤ 0) (hS : 0 < Sigma0) :
    0 ≤ dimlessAlpha DphiVal deltaPhi Sigma0 := by
  rw [dimlessAlpha_apply]
  have hnum : 0 ≤ -2 * DphiVal * deltaPhi := by nlinarith
  exact div_nonneg hnum hS.le

/-- Constant-$\eta_H$ phase-space drift in terms of $f$:
$D_\phi(f) = \pi_{\mathrm{cl}, i} - \eta_H (f - f_i)\Delta\phi_{\mathrm{well}}$ (`eq:Drift_main`,
`SI_EigenTech_arXiv3.tex`). -/
theorem driftConstEta_dimless (phiA deltaPhi piCli etaH fi f : ℝ) :
    classicalTrajectoryPi (dimField phiA deltaPhi fi) piCli etaH (dimField phiA deltaPhi f) =
      piCli - etaH * (f - fi) * deltaPhi := by
  rw [classicalTrajectoryPi_apply, dimField_apply, dimField_apply]
  ring

/-- Initial drift magnitude squared relation $D_\phi(f_i)^2 = 2 \epsilon_{H,i} m_p^2$
(`eq:Drift_initial`, `SI_EigenTech_arXiv3.tex`). -/
theorem driftInitial_sq_eq {Dphi_i epsHi mp : ℝ} (h : Dphi_i ^ 2 = 2 * epsHi * mp ^ 2)
    (heps : 0 ≤ epsHi) :
    Dphi_i = Real.sqrt (2 * epsHi) * mp ∨ Dphi_i = -(Real.sqrt (2 * epsHi) * mp) := by
  have hsq : Dphi_i ^ 2 = (Real.sqrt (2 * epsHi) * mp) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), h]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- `HasDerivAt` for the dimensionless coordinate `dimlessField`. -/
lemma hasDerivAt_dimlessField (phiA deltaPhi Phi : ℝ) :
    HasDerivAt (dimlessField phiA deltaPhi) deltaPhi⁻¹ Phi := by
  have hsub : HasDerivAt (fun x : ℝ ↦ x - phiA) 1 Phi := (hasDerivAt_id Phi).sub_const phiA
  refine (hsub.div_const deltaPhi).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    |>.congr_deriv (by ring)
  simp [dimlessField_apply]

/-- Derivative of a rescaled function $\Psi(\Phi) = \psi((\Phi - \phi_A)/\Delta\phi)$ equals
$\Delta\phi^{-1} \psi'(f)$. -/
lemma deriv_comp_dimlessField {psi : ℝ → ℝ} (hpsi : Differentiable ℝ psi)
    (phiA deltaPhi Phi : ℝ) :
    deriv (fun x ↦ psi (dimlessField phiA deltaPhi x)) Phi =
      deltaPhi⁻¹ * deriv psi (dimlessField phiA deltaPhi Phi) := by
  have hcomp := (hpsi (dimlessField phiA deltaPhi Phi)).hasDerivAt.comp Phi
    (hasDerivAt_dimlessField phiA deltaPhi Phi)
  change HasDerivAt (fun x ↦ psi (dimlessField phiA deltaPhi x)) _ Phi at hcomp
  rw [hcomp.deriv, mul_comm]

/-- Equivalence between the physical-coordinate eigenvalue problem (`eq:FPE_Phi_n`) and the
dimensionless-coordinate ODE $\psi''(f) - \alpha(f)\psi'(f) + \beta\psi(f) = 0$
(`eq:FPE_Psi_n_f`, `eq:FPE_Psi_n_f_alpha_beta`, `SI_EigenTech_arXiv3.tex`). -/
theorem eigenODE_dimless_iff (Dphif : ℝ → ℝ) {Sigma0 deltaPhi : ℝ} (hS : Sigma0 ≠ 0)
    (hdelta : deltaPhi ≠ 0) (phiA : ℝ) {psi : ℝ → ℝ} (hpsi : ContDiff ℝ 2 psi) (lam f : ℝ) :
    adjointFPEOp (fun Phi ↦ Dphif (dimlessField phiA deltaPhi Phi)) (fun _ ↦ Sigma0)
        (fun Phi ↦ psi (dimlessField phiA deltaPhi Phi)) (dimField phiA deltaPhi f) =
      -lam * psi (dimlessField phiA deltaPhi (dimField phiA deltaPhi f)) ↔
    deriv (deriv psi) f - dimlessAlpha (Dphif f) deltaPhi Sigma0 * deriv psi f +
      dimlessBeta lam deltaPhi Sigma0 * psi f = 0 := by
  have hd1_psi : Differentiable ℝ psi := hpsi.differentiable two_ne_zero
  have hd1_dpsi : Differentiable ℝ (deriv psi) :=
    ((contDiff_succ_iff_deriv.mp hpsi).2.2).differentiable one_ne_zero
  have hd1 : deriv (fun x ↦ psi (dimlessField phiA deltaPhi x)) =
      fun x ↦ deltaPhi⁻¹ * deriv psi (dimlessField phiA deltaPhi x) := by
    ext x
    exact deriv_comp_dimlessField hd1_psi phiA deltaPhi x
  have hd2 : deriv (deriv (fun y ↦ psi (dimlessField phiA deltaPhi y)))
        (dimField phiA deltaPhi f) =
      (deltaPhi ^ 2)⁻¹ * deriv (deriv psi) f := by
    rw [hd1, deriv_const_mul_field, deriv_comp_dimlessField hd1_dpsi phiA deltaPhi,
      dimlessField_dimField phiA hdelta f]
    ring
  rw [adjointFPEOp_const_eigen_iff_ode _ hS, hd2, hd1]
  dsimp only
  rw [dimlessField_dimField phiA hdelta f, dimlessAlpha_apply, dimlessBeta_apply]
  constructor <;> intro h
  · have hmul := congrArg (deltaPhi ^ 2 * ·) h
    rw [mul_zero] at hmul
    calc deriv (deriv psi) f - (-2 * Dphif f * deltaPhi / Sigma0) * deriv psi f +
          2 * lam * deltaPhi ^ 2 / Sigma0 * psi f
        = deltaPhi ^ 2 * ((deltaPhi ^ 2)⁻¹ * deriv (deriv psi) f +
            2 * Dphif f / Sigma0 * (deltaPhi⁻¹ * deriv psi f) + 2 * lam / Sigma0 * psi f) := by
          field_simp [hdelta, hS]
          ring
      _ = 0 := hmul
  · have hmul := congrArg ((deltaPhi ^ 2)⁻¹ * ·) h
    rw [mul_zero] at hmul
    calc (deltaPhi ^ 2)⁻¹ * deriv (deriv psi) f +
          2 * Dphif f / Sigma0 * (deltaPhi⁻¹ * deriv psi f) + 2 * lam / Sigma0 * psi f
        = (deltaPhi ^ 2)⁻¹ * (deriv (deriv psi) f -
            (-2 * Dphif f * deltaPhi / Sigma0) * deriv psi f +
            2 * lam * deltaPhi ^ 2 / Sigma0 * psi f) := by
          field_simp [hdelta, hS]
          ring
      _ = 0 := hmul

/-- Equivalence of mixed absorbing–reflecting boundary conditions in $\Phi \in [\phi_A, \phi_R]$
and $f \in [0, 1]$ (`eq:eigen_BCs_f_Abs`, `eq:eigen_BCs_f_Ref`,
`SI_EigenTech_arXiv3.tex`). -/
theorem mixedBC_dimless_iff (phiA : ℝ) {deltaPhi : ℝ} (hdelta : deltaPhi ≠ 0)
    {psi : ℝ → ℝ} (hpsi : DifferentiableAt ℝ psi 1) :
    mixedBC phiA (phiA + deltaPhi) (fun Phi ↦ psi (dimlessField phiA deltaPhi Phi)) ↔
      mixedBC 0 1 psi := by
  have hAt1 : dimlessField phiA deltaPhi (phiA + deltaPhi) = 1 := by
    simp [dimlessField_apply, div_self hdelta]
  have hcomp : HasDerivAt (fun Phi ↦ psi (dimlessField phiA deltaPhi Phi))
      (deriv psi 1 * deltaPhi⁻¹) (phiA + deltaPhi) := by
    have h : HasDerivAt psi (deriv psi 1) (dimlessField phiA deltaPhi (phiA + deltaPhi)) := by
      rw [hAt1]
      exact hpsi.hasDerivAt
    exact h.comp (phiA + deltaPhi) (hasDerivAt_dimlessField phiA deltaPhi (phiA + deltaPhi))
  rw [mixedBC_iff, mixedBC_iff, hcomp.deriv]
  have hAt0 : dimlessField phiA deltaPhi phiA = 0 := by simp [dimlessField_apply]
  rw [hAt0, mul_eq_zero]
  simp [inv_eq_zero, hdelta]

/-- Dimensionless Sturm–Liouville weight function
$w(f) = w_0 \exp(-\int_0^f \alpha(u)\,\mathrm{d}u)$ (`eq:w_f_final`,
`SI_EigenTech_arXiv3.tex`). -/
noncomputable def slWeightDimless (w0 : ℝ) (alpha : ℝ → ℝ) (f : ℝ) : ℝ :=
  w0 * Real.exp (-∫ u in (0 : ℝ)..f, alpha u)

/-- Definitional equality for `slWeightDimless`. -/
lemma slWeightDimless_def (w0 : ℝ) (alpha : ℝ → ℝ) :
    slWeightDimless w0 alpha = fun f ↦ w0 * Real.exp (-∫ u in (0 : ℝ)..f, alpha u) := by
  ext f; rw [slWeightDimless]

/-- Pointwise evaluation of `slWeightDimless`. -/
@[simp] lemma slWeightDimless_apply (w0 : ℝ) (alpha : ℝ → ℝ) (f : ℝ) :
    slWeightDimless w0 alpha f = w0 * Real.exp (-∫ u in (0 : ℝ)..f, alpha u) := by
  rw [slWeightDimless]

/-- Agreement of the dimensionless weight `slWeightDimless` and physical weight `slWeight`
(`eq:w_f_final`, `SI_EigenTech_arXiv3.tex`). -/
theorem slWeightDimless_eq_slWeight (w0 : ℝ) (Dphi : ℝ → ℝ) {Sigma0 deltaPhi : ℝ}
    (hS : Sigma0 ≠ 0) (hdelta : deltaPhi ≠ 0) (phiA f : ℝ) :
    slWeightDimless w0 (fun u ↦ dimlessAlpha (Dphi (dimField phiA deltaPhi u)) deltaPhi Sigma0) f =
      slWeight w0 Dphi Sigma0 phiA (dimField phiA deltaPhi f) := by
  have hint_eq : (∫ u in phiA..dimField phiA deltaPhi f, Dphi u) =
      deltaPhi * ∫ u in (0 : ℝ)..f, Dphi (dimField phiA deltaPhi u) := by
    have hc := intervalIntegral.integral_comp_mul_add (f := Dphi) (a := (0 : ℝ)) (b := f)
      hdelta phiA
    rw [mul_zero, zero_add, smul_eq_mul, mul_comm deltaPhi f, add_comm (f * deltaPhi) phiA] at hc
    have hmul := congrArg (deltaPhi * ·) hc
    rw [mul_inv_cancel_left₀ hdelta] at hmul
    rw [dimField_apply, ← hmul]
    refine congrArg (deltaPhi * ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
    rw [dimField_apply]
    ring_nf
  have halpha_int : (∫ u in (0 : ℝ)..f,
        dimlessAlpha (Dphi (dimField phiA deltaPhi u)) deltaPhi Sigma0) =
      (-2 * deltaPhi / Sigma0) * ∫ u in (0 : ℝ)..f, Dphi (dimField phiA deltaPhi u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [dimlessAlpha_apply]
    ring
  rw [slWeightDimless_apply, slWeight_apply, hint_eq, halpha_int]
  congr 2
  field_simp [hS, hdelta]

/-- Constant-drift specialization $w(f) = w_0 e^{-\alpha f}$ (`eq:w_f_CD`,
`SI_EigenTech_arXiv3.tex`). -/
theorem slWeightDimless_const (w0 alpha0 f : ℝ) :
    slWeightDimless w0 (fun _ ↦ alpha0) f = w0 * Real.exp (-alpha0 * f) := by
  rw [slWeightDimless_apply, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  congr 2
  ring

/-- Rescaling of the Sturm–Liouville inner product under $f = (\Phi - \phi_A)/\Delta\phi$. -/
theorem slInnerProduct_dimless_change (wPhi psi1 psi2 : ℝ → ℝ) (phiA : ℝ) {deltaPhi : ℝ}
    (hdelta : deltaPhi ≠ 0) :
    slInnerProduct wPhi (fun Phi ↦ psi1 (dimlessField phiA deltaPhi Phi))
        (fun Phi ↦ psi2 (dimlessField phiA deltaPhi Phi)) phiA (phiA + deltaPhi) =
      deltaPhi * slInnerProduct (fun f ↦ wPhi (dimField phiA deltaPhi f)) psi1 psi2 0 1 := by
  let F : ℝ → ℝ := fun Phi ↦ psi1 (dimlessField phiA deltaPhi Phi) *
    psi2 (dimlessField phiA deltaPhi Phi) * wPhi Phi
  have hc := intervalIntegral.integral_comp_mul_add (f := F) (a := (0 : ℝ)) (b := (1 : ℝ))
    hdelta phiA
  rw [mul_zero, zero_add, mul_one, add_comm deltaPhi phiA, smul_eq_mul] at hc
  have hmul := congrArg (deltaPhi * ·) hc
  rw [mul_inv_cancel_left₀ hdelta] at hmul
  rw [slInnerProduct_apply, slInnerProduct_apply]
  change (∫ Phi in phiA..phiA + deltaPhi, F Phi) = _
  rw [← hmul]
  refine congrArg (deltaPhi * ·) (intervalIntegral.integral_congr fun f _ ↦ ?_)
  have harg : deltaPhi * f + phiA = dimField phiA deltaPhi f := by
    rw [dimField_apply]
    ring
  dsimp only [F]
  rw [harg, dimlessField_dimField phiA hdelta f]

/-- Dimensionless orthonormality equivalence $\int_0^1 w(f)\psi_n(f)\psi_m(f)\,\mathrm{d}f =
\frac{\delta_{nm}}{\Delta\phi_{\mathrm{well}}}$ (`eq:Psi_n_othonormal_f`,
`SI_EigenTech_arXiv3.tex`). -/
theorem slOrthonormal_dimless_iff (wPhi : ℝ → ℝ) (psi : ℕ → ℝ → ℝ) (phiA : ℝ) {deltaPhi : ℝ}
    (hdelta : deltaPhi ≠ 0) :
    slOrthonormal wPhi phiA (phiA + deltaPhi)
        (fun n Phi ↦ psi n (dimlessField phiA deltaPhi Phi)) ↔
      ∀ n m : ℕ, slInnerProduct (fun f ↦ wPhi (dimField phiA deltaPhi f)) (psi n) (psi m) 0 1 =
        (if n = m then (1 : ℝ) else 0) / deltaPhi := by
  rw [slOrthonormal_iff]
  constructor <;> intro h n m
  · have hm := h n m
    rw [slInnerProduct_dimless_change wPhi (psi n) (psi m) phiA hdelta] at hm
    exact (eq_div_iff_mul_eq hdelta).mpr (by rw [mul_comm, hm])
  · rw [slInnerProduct_dimless_change wPhi (psi n) (psi m) phiA hdelta, h n m]
    field_simp [hdelta]

/-- Dimensionless spectral coefficient prefactor
$\frac{\mathcal{B}}{\Delta\phi_{\mathrm{well}}}\,\frac{\mathrm{d}}{\mathrm{d}f}[w(f)\psi(f)]
\big|_{f=0}$ appearing in `eq:PDF_N_f` (`SI_EigenTech_arXiv3.tex`). -/
noncomputable def spectralCoeffDimless (B deltaPhi : ℝ) (wf psif : ℝ → ℝ) : ℝ :=
  (B / deltaPhi) * deriv (fun f ↦ wf f * psif f) 0

/-- Definitional equality for `spectralCoeffDimless`. -/
lemma spectralCoeffDimless_def (B deltaPhi : ℝ) (wf psif : ℝ → ℝ) :
    spectralCoeffDimless B deltaPhi wf psif =
      (B / deltaPhi) * deriv (fun f ↦ wf f * psif f) 0 := by
  rw [spectralCoeffDimless]

/-- Pointwise evaluation of `spectralCoeffDimless`. -/
@[simp] lemma spectralCoeffDimless_apply (B deltaPhi : ℝ) (wf psif : ℝ → ℝ) :
    spectralCoeffDimless B deltaPhi wf psif =
      (B / deltaPhi) * deriv (fun f ↦ wf f * psif f) 0 := by
  rw [spectralCoeffDimless]

/-- Chain-rule equality linking physical `spectralCoeff` at $\phi_A$ to `spectralCoeffDimless` at
$f = 0$ (`SI_EigenTech_arXiv3.tex`, Section 4.1). -/
theorem spectralCoeff_dimless_eq (B : ℝ) (w psif : ℝ → ℝ) (phiA : ℝ) {deltaPhi : ℝ}
    (hdelta : deltaPhi ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun f ↦ w (dimField phiA deltaPhi f) * psif f) 0) :
    spectralCoeff B w (fun Phi ↦ psif (dimlessField phiA deltaPhi Phi)) phiA =
      spectralCoeffDimless B deltaPhi (fun f ↦ w (dimField phiA deltaPhi f)) psif := by
  have hfun : (fun Phi ↦ w Phi * psif (dimlessField phiA deltaPhi Phi)) =
      fun Phi ↦ (fun f ↦ w (dimField phiA deltaPhi f) * psif f)
        (dimlessField phiA deltaPhi Phi) := by
    ext Phi
    dsimp only
    rw [dimField_dimlessField phiA hdelta Phi]
  have h0 : dimlessField phiA deltaPhi phiA = 0 := by simp [dimlessField_apply]
  have hcomp : HasDerivAt
      (fun Phi ↦ (fun f ↦ w (dimField phiA deltaPhi f) * psif f)
        (dimlessField phiA deltaPhi Phi))
      (deriv (fun f ↦ w (dimField phiA deltaPhi f) * psif f) 0 * deltaPhi⁻¹) phiA := by
    have h : HasDerivAt (fun f ↦ w (dimField phiA deltaPhi f) * psif f)
        (deriv (fun f ↦ w (dimField phiA deltaPhi f) * psif f) 0)
        (dimlessField phiA deltaPhi phiA) := by
      simpa [h0] using hdiff.hasDerivAt
    exact h.comp phiA (hasDerivAt_dimlessField phiA deltaPhi phiA)
  rw [spectralCoeff_apply, hfun, hcomp.deriv, spectralCoeffDimless_apply]
  ring

/-- Dimensionless PDF representation `eq:PDF_N_f` (`SI_EigenTech_arXiv3.tex`). -/
theorem spectralPDF_dimless_eq (B : ℝ) (w : ℝ → ℝ) (psif : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (phiA : ℝ) {deltaPhi : ℝ} (hdelta : deltaPhi ≠ 0)
    (hdiff : ∀ n, DifferentiableAt ℝ (fun f ↦ w (dimField phiA deltaPhi f) * psif n f) 0)
    (N f : ℝ) :
    spectralPDF
        (fun n ↦ spectralCoeff B w (fun Phi ↦ psif n (dimlessField phiA deltaPhi Phi)) phiA)
        (fun n Phi ↦ psif n (dimlessField phiA deltaPhi Phi)) lam N (dimField phiA deltaPhi f) =
      (B / deltaPhi) * ∑' n : ℕ,
        deriv (fun u ↦ w (dimField phiA deltaPhi u) * psif n u) 0 * psif n f *
          Real.exp (-lam n * N) := by
  rw [spectralPDF_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [spectralCoeff_dimless_eq B w (psif n) phiA hdelta (hdiff n), spectralCoeffDimless_apply,
    dimlessField_dimField phiA hdelta f]
  ring

/-- Dimensionless normalization formula `eq:To_B_f` (`SI_EigenTech_arXiv3.tex`):
if the physical boundary sum in `eq:To_B` converges to $1$ as $\Phi \to \phi_A^+$, and the
dimensionless derivative sum converges to $L \ne 0$ as $f \to 0^+$ (when $\Delta\phi > 0$), then
$\mathcal{B} = \Delta\phi_{\mathrm{well}} \cdot L^{-1}$. -/
theorem normFactor_dimless_eq_of_boundary_limit {B L : ℝ} (w : ℝ → ℝ) (psif : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (phiA : ℝ) {deltaPhi : ℝ} (hdelta : 0 < deltaPhi)
    (hdiff : ∀ m, DifferentiableAt ℝ (fun u ↦ w (dimField phiA deltaPhi u) * psif m u) 0)
    (hnorm : Tendsto
      (fun Phi ↦ ∑' m : ℕ,
        (spectralCoeff B w (fun x ↦ psif m (dimlessField phiA deltaPhi x)) phiA / lam m) *
          psif m (dimlessField phiA deltaPhi Phi))
      (nhdsWithin phiA (Ioi phiA)) (nhds 1))
    (hsum : Tendsto
      (fun f ↦ ∑' m : ℕ,
        (deriv (fun u ↦ w (dimField phiA deltaPhi u) * psif m u) 0 / lam m) * psif m f)
      (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) (nhds L)) :
    B = deltaPhi * L⁻¹ := by
  have hcomp : Tendsto (dimlessField phiA deltaPhi)
      (nhdsWithin phiA (Ioi phiA)) (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) := by
    have hcont : ContinuousAt (dimlessField phiA deltaPhi) phiA := by
      rw [dimlessField_def]
      exact (continuousAt_id.sub continuousAt_const).div_const deltaPhi
    have hmap : Tendsto (dimlessField phiA deltaPhi) (nhds phiA) (nhds 0) := by
      simpa [dimlessField_apply] using hcont.tendsto
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hmap.mono_left nhdsWithin_le_nhds) ?_
    refine eventually_nhdsWithin_of_forall fun Phi hPhi ↦ ?_
    rw [mem_Ioi] at hPhi ⊢
    rw [dimlessField_apply]
    exact div_pos (sub_pos.mpr hPhi) hdelta
  have hphys : Tendsto
      (fun Phi ↦ ∑' m : ℕ,
        (deriv (fun x ↦ w x * psif m (dimlessField phiA deltaPhi x)) phiA / lam m) *
          psif m (dimlessField phiA deltaPhi Phi))
      (nhdsWithin phiA (Ioi phiA)) (nhds (L / deltaPhi)) := by
    have hres := (hsum.comp hcomp).div_const deltaPhi
    refine hres.congr fun Phi ↦ ?_
    dsimp only [Function.comp_def]
    rw [div_eq_mul_inv, mul_comm, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hc := spectralCoeff_dimless_eq 1 w (psif m) phiA hdelta.ne' (hdiff m)
    simp only [spectralCoeff_apply, spectralCoeffDimless_apply, one_mul, one_div] at hc
    rw [hc]
    ring
  have hB := normFactor_eq_inv_of_boundary_limit w
    (fun m Phi ↦ psif m (dimlessField phiA deltaPhi Phi)) lam phiA hnorm hphys
  rw [hB, inv_div]
  ring

/-- Dimensionless $\delta\mathcal{N}$ PDF representation `eq:PDF_delta_N_f`
(`SI_EigenTech_arXiv3.tex`). -/
theorem deltaNPDF_dimless_eq (B : ℝ) (w : ℝ → ℝ) (psif : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (phiA : ℝ) {deltaPhi : ℝ} (hdelta : deltaPhi ≠ 0)
    (hdiff : ∀ n, DifferentiableAt ℝ (fun u ↦ w (dimField phiA deltaPhi u) * psif n u) 0)
    (meanN deltaN f : ℝ) :
    deltaNPDF
        (fun N ↦ spectralPDF
          (fun n ↦ spectralCoeff B w (fun Phi ↦ psif n (dimlessField phiA deltaPhi Phi)) phiA)
          (fun n Phi ↦ psif n (dimlessField phiA deltaPhi Phi)) lam N (dimField phiA deltaPhi f))
        meanN deltaN =
      (B / deltaPhi) * ∑' n : ℕ,
        deriv (fun u ↦ w (dimField phiA deltaPhi u) * psif n u) 0 *
          Real.exp (-lam n * meanN) * psif n f * Real.exp (-lam n * deltaN) := by
  rw [deltaNPDF_spectralPDF, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [spectralCoeff_dimless_eq B w (psif n) phiA hdelta (hdiff n), spectralCoeffDimless_apply,
    dimlessField_dimField phiA hdelta f]
  ring

/-- Dimensionless first-moment representation `eq:N_avg_f` (`SI_EigenTech_arXiv3.tex`). -/
theorem firstMomentN_dimless_eq (B : ℝ) (w : ℝ → ℝ) (psif : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (phiA : ℝ) {deltaPhi : ℝ} (hdelta : deltaPhi ≠ 0)
    (hdiff : ∀ m, DifferentiableAt ℝ (fun u ↦ w (dimField phiA deltaPhi u) * psif m u) 0)
    (hlam : ∀ m, 0 < lam m) (f : ℝ)
    (hsumm : Summable (fun m ↦
      |(B / deltaPhi) * deriv (fun u ↦ w (dimField phiA deltaPhi u) * psif m u) 0 *
        psif m f| / lam m ^ 2)) :
    firstMomentN
        (fun N ↦ spectralPDF
          (fun m ↦ spectralCoeff B w (fun Phi ↦ psif m (dimlessField phiA deltaPhi Phi)) phiA)
          (fun m Phi ↦ psif m (dimlessField phiA deltaPhi Phi)) lam N (dimField phiA deltaPhi f)) =
      (B / deltaPhi) * ∑' m : ℕ,
        (deriv (fun u ↦ w (dimField phiA deltaPhi u) * psif m u) 0 / lam m ^ 2) * psif m f := by
  have heq : (fun m : ℕ ↦
      |spectralCoeff B w (fun Phi ↦ psif m (dimlessField phiA deltaPhi Phi)) phiA *
        psif m (dimlessField phiA deltaPhi (dimField phiA deltaPhi f))| / lam m ^ 2) =
      fun m : ℕ ↦
        |(B / deltaPhi) * deriv (fun u ↦ w (dimField phiA deltaPhi u) * psif m u) 0 *
          psif m f| / lam m ^ 2 := by
    ext m
    rw [spectralCoeff_dimless_eq B w (psif m) phiA hdelta (hdiff m), spectralCoeffDimless_apply,
      dimlessField_dimField phiA hdelta f]
  have hsumm' : Summable (fun m ↦
      |spectralCoeff B w (fun Phi ↦ psif m (dimlessField phiA deltaPhi Phi)) phiA *
        psif m (dimlessField phiA deltaPhi (dimField phiA deltaPhi f))| / lam m ^ 2) := by
    rw [heq]
    exact hsumm
  have hfm := firstMomentN_spectralPDF
    (fun m ↦ spectralCoeff B w (fun Phi ↦ psif m (dimlessField phiA deltaPhi Phi)) phiA)
    (fun m Phi ↦ psif m (dimlessField phiA deltaPhi Phi)) lam (dimField phiA deltaPhi f) hlam
    hsumm'
  rw [hfm, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [spectralCoeff_dimless_eq B w (psif m) phiA hdelta (hdiff m), spectralCoeffDimless_apply,
    dimlessField_dimField phiA hdelta f]
  ring

end DimensionlessVariables

end

end Papers.arxiv_2606_00176
