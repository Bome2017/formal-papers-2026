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

public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.Diffusion.ScaleSpeed
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Inflationary Dynamics, Adjoint Fokker–Planck Operator, and Sturm–Liouville Weight

This module formalizes Sections 2.1, 2.2, and 3 together with Appendix A.1 of
*Eigenvalue formulation of Stochastic Inflation and application to large perturbation generating
inflationary features* (`arXiv:2606.00176v3`):

1. **Classical constant-$\eta_H$ kinematics** (Section 2.1): Hubble slow-roll parameters
   $\epsilon_H, \eta_H$, exponential evolution $\epsilon_H(N)$, quasi-de Sitter Hubble function
   $H(N)$, field and momentum trajectories $\phi_{\mathrm{cl}}(N), \pi_{\mathrm{cl}}(N)$, and
   the linear phase-space trajectory $\pi_{\mathrm{cl}}(\phi)$.
2. **2D and 1D adjoint Fokker–Planck operators** (Section 2.2): specialization of
   `ProbabilityTheory.multivariateDiffusionGenerator` to $(\Phi, \Pi)$ and its exact 1D reduction
   `adjointFPEOp` (alias of `ProbabilityTheory.diffusionGenerator`) along the classical phase-space
   trajectory, equivalence of the constant-$\eta_H$ noise coefficient forms $\Sigma_{\phi\phi}$
   and $1/(2\beta)$, classical e-folds $N_{\mathrm{cl}}$, moments $\langle \mathcal{N}^m \rangle$,
   and $\delta\mathcal{N}$ shift.
3. **Sturm–Liouville weight, self-adjointness, orthogonality, and Hubble field evolution**
   (Section 3 and Appendix A.1): bridge `slWeightGeneral` and `slWeight` directly to
   `ProbabilityTheory.speedDensity`, logarithmic derivative $(2 D_\phi - \Sigma')/\Sigma$, exact
   Wronskian integration by parts via
   `ProbabilityTheory.integral_speedDensity_diffusionGenerator_eq`,
   self-adjointness and eigenfunction orthogonality under mixed Dirichlet–Neumann boundary
   conditions, strict positivity of eigenvalues, and the $H(\Phi)$ / $H(f)$ field evolution law
   (including the factor-of-2 correction from $2 m_p^2$ to $4 m_p^2$).

## Main declarations

* `Papers.«arxiv-2606.00176».hubbleSlowRollEps`, `Papers.«arxiv-2606.00176».hubbleSlowRollEta`,
  `Papers.«arxiv-2606.00176».epsHConstEta`, `Papers.«arxiv-2606.00176».hubbleQdSConstEta`,
  `Papers.«arxiv-2606.00176».phiClConstEta`, `Papers.«arxiv-2606.00176».piClConstEta`,
  `Papers.«arxiv-2606.00176».classicalTrajectoryPi`.
* `Papers.«arxiv-2606.00176».adjointFPE2DOp`, `Papers.«arxiv-2606.00176».adjointFPEOp`,
  `Papers.«arxiv-2606.00176».sigmaPhiPhiCR`, `Papers.«arxiv-2606.00176».betaDiffCoeff`,
  `Papers.«arxiv-2606.00176».mixedBC`, `Papers.«arxiv-2606.00176».classicalEfolds`,
  `Papers.«arxiv-2606.00176».nthMomentN`, `Papers.«arxiv-2606.00176».firstMomentN`,
  `Papers.«arxiv-2606.00176».deltaNPDF`.
* `Papers.«arxiv-2606.00176».slWeightGeneral`, `Papers.«arxiv-2606.00176».slWeight`,
  `Papers.«arxiv-2606.00176».slInnerProduct`,
  `Papers.«arxiv-2606.00176».slInnerProduct_adjointFPEOp_selfAdjoint`,
  `Papers.«arxiv-2606.00176».slInnerProduct_orthogonal_of_eigen`,
  `Papers.«arxiv-2606.00176».eigenvalue_pos_of_mixedBC`,
  `Papers.«arxiv-2606.00176».hubbleFieldSol`.

## Source correspondence

From `SI_EigenTech_arXiv3.tex`:
* `eq:epsilon_H`, `eq:eta_H` (Sec. 2.1): `hubbleSlowRollEps`, `hubbleSlowRollEta`,
  `hubbleSlowRollEps_eq_neg_deriv_log_H`.
* `eq:epsilon_H_USR_N` (Sec. 2.1): `epsHConstEta`, `hasDerivAt_epsHConstEta`,
  `eq_epsHConstEta_of_ode`.
* `eq:Hubble_qdS_eta` (Sec. 2.1): `hubbleQdSConstEta`, `hubbleQdSConstEta_eq_epsH_form`,
  `eq_hubbleQdSConstEta_of_ode`.
* `eq:pi_phi_cl`, `eq:CR_phi_pi` (Sec. 2.1): `phiClConstEta`, `piClConstEta`,
  `classicalTrajectoryPi`, `piClConstEta_eq_classicalTrajectoryPi`.
* `eq:Adj_FPE_Phi_Pi`, `eq:FPE_drift_Phi_Pi`, `eq:Adj_FPE_Phi`,
  `eq:AdjFP_operator` (Sec. 2.2): `twoFieldDrift`, `twoFieldCovariance`, `adjointFPE2DOp`,
  `adjointFPEOp`, `adjointFPE2DOp_of_fieldOnly`.
* `eq:Sig_phiphi_CR` (Sec. 2.2), `eq:coeff_diff` (App. A.1): `sigmaPhiPhiCR`, `betaDiffCoeff`,
  `sigmaPhiPhiCR_eq_div_two_mul_beta`, `sigmaPhiPhiCR_slowRoll`.
* `eq:eigen_BCs_gen_Phi`, `eq:eigen_BCs_gen_Phi_der` (Sec. 3): `mixedBC`.
* `eq:Inner_product`, `eq:w_phi_final`, `eq:Psi_n_othonormal_correct` (Sec. 3),
  `eq:diff_for_w`, `eq:FP_op_self_adj` (App. A.1): `slInnerProduct`,
  `slWeightGeneral`, `slWeight`, `deriv_div_slWeightGeneral`,
  `slInnerProduct_adjointFPEOp_sub`, `slInnerProduct_adjointFPEOp_selfAdjoint`,
  `slInnerProduct_orthogonal_of_eigen`, `eigenvalue_pos_of_mixedBC`.
* `eq:N_avg` (Sec. 2.2), `eq:m_Moment_N`, `eq:N_cl_def`,
  `eq:PDF_gen_form_delta_N_1` (Sec. 3): `firstMomentN`, `nthMomentN`, `classicalEfolds`,
  `deltaNPDF`.
* `eq:H_Dphi`, `eq:H_Dphi_f`, `eq:H_Dphi_f_CD` (App. A.1): `hubbleFieldSol`,
  `hubbleFieldSol_eq_alpha_repaired`, `hubbleFieldSol_const_drift_repaired`,
  `hubbleFieldSol_const_drift_factor_two_counterexample`.
-/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Real

namespace Papers.arxiv_2606_00176

/-! ### 1. Classical Constant-$\eta_H$ Kinematics (Section 2.1) -/

section ClassicalDynamics

/-- First Hubble slow-roll parameter $\epsilon_H = (\mathrm{d}\phi_{\mathrm{cl}}/\mathrm{d}N)^2
/ (2 m_p^2)$ from `eq:epsilon_H` (`SI_EigenTech_arXiv3.tex`). -/
noncomputable def hubbleSlowRollEps (mp : ℝ) (phiCl : ℝ → ℝ) (N : ℝ) : ℝ :=
  (deriv phiCl N) ^ 2 / (2 * mp ^ 2)

/-- Definitional equality for `hubbleSlowRollEps`. -/
lemma hubbleSlowRollEps_def (mp : ℝ) (phiCl : ℝ → ℝ) :
    hubbleSlowRollEps mp phiCl = fun N ↦ (deriv phiCl N) ^ 2 / (2 * mp ^ 2) := by
  ext N; rw [hubbleSlowRollEps]

/-- Pointwise evaluation of `hubbleSlowRollEps`. -/
@[simp] lemma hubbleSlowRollEps_apply (mp : ℝ) (phiCl : ℝ → ℝ) (N : ℝ) :
    hubbleSlowRollEps mp phiCl N = (deriv phiCl N) ^ 2 / (2 * mp ^ 2) := by
  rw [hubbleSlowRollEps]

/-- Second Hubble slow-roll parameter $\eta_H = \epsilon_H - \frac{1}{2\epsilon_H}
\frac{\mathrm{d}\epsilon_H}{\mathrm{d}N}$ from `eq:eta_H` (`SI_EigenTech_arXiv3.tex`). -/
noncomputable def hubbleSlowRollEta (epsH : ℝ → ℝ) (N : ℝ) : ℝ :=
  epsH N - deriv epsH N / (2 * epsH N)

/-- Definitional equality for `hubbleSlowRollEta`. -/
lemma hubbleSlowRollEta_def (epsH : ℝ → ℝ) :
    hubbleSlowRollEta epsH = fun N ↦ epsH N - deriv epsH N / (2 * epsH N) := by
  ext N; rw [hubbleSlowRollEta]

/-- Pointwise evaluation of `hubbleSlowRollEta`. -/
@[simp] lemma hubbleSlowRollEta_apply (epsH : ℝ → ℝ) (N : ℝ) :
    hubbleSlowRollEta epsH N = epsH N - deriv epsH N / (2 * epsH N) := by
  rw [hubbleSlowRollEta]

/-- Logarithmic-derivative characterization of $\epsilon_H = -\mathrm{d}\ln H / \mathrm{d}N$
(`eq:epsilon_H`, `SI_EigenTech_arXiv3.tex`). -/
theorem hubbleSlowRollEps_eq_neg_deriv_log_H {H epsH : ℝ → ℝ} {N : ℝ} (hH : H N ≠ 0)
    (hd : HasDerivAt H (-epsH N * H N) N) :
    -deriv (fun t ↦ Real.log (H t)) N = epsH N := by
  have hlog : HasDerivAt (fun t ↦ Real.log (H t)) ((-epsH N * H N) / H N) N :=
    hd.log hH
  rw [hlog.deriv]
  field_simp [hH]

/-- Constant-$\eta_H$ quasi-de Sitter solution $\epsilon_H(N) = \epsilon_{H,i} e^{-2\eta_H N}$
from `eq:epsilon_H_USR_N` (`SI_EigenTech_arXiv3.tex`). -/
noncomputable def epsHConstEta (epsHi etaH N : ℝ) : ℝ :=
  epsHi * Real.exp (-2 * etaH * N)

/-- Definitional equality for `epsHConstEta`. -/
lemma epsHConstEta_def (epsHi etaH : ℝ) :
    epsHConstEta epsHi etaH = fun N ↦ epsHi * Real.exp (-2 * etaH * N) := by
  ext N; rw [epsHConstEta]

/-- Pointwise evaluation of `epsHConstEta`. -/
@[simp] lemma epsHConstEta_apply (epsHi etaH N : ℝ) :
    epsHConstEta epsHi etaH N = epsHi * Real.exp (-2 * etaH * N) := by
  rw [epsHConstEta]

/-- `epsHConstEta` at `N = 0` equals `epsHi`. -/
lemma epsHConstEta_zero (epsHi etaH : ℝ) :
    epsHConstEta epsHi etaH 0 = epsHi := by
  simp [epsHConstEta_apply]

/-- Derivative identity $\frac{\mathrm{d}\epsilon_H}{\mathrm{d}N} = -2\eta_H \epsilon_H(N)$
for `epsHConstEta`. -/
theorem hasDerivAt_epsHConstEta (epsHi etaH N : ℝ) :
    HasDerivAt (epsHConstEta epsHi etaH) (-2 * etaH * epsHConstEta epsHi etaH N) N := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -2 * etaH * t) (-2 * etaH) N := by
    simpa using (hasDerivAt_id N).const_mul (-2 * etaH)
  have hexp := (hlin.exp).const_mul epsHi
  refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    rw [epsHConstEta_apply])).congr_deriv ?_
  rw [epsHConstEta_apply]
  ring

/-- Constant-$\eta_H$ ODE identity $-\frac{1}{2\epsilon_H}\frac{\mathrm{d}\epsilon_H}{\mathrm{d}N}
= \eta_H$ when $\epsilon_{H,i} \ne 0$. -/
theorem epsHConstEta_ode {epsHi : ℝ} (heps : epsHi ≠ 0) (etaH N : ℝ) :
    -(deriv (epsHConstEta epsHi etaH) N) / (2 * epsHConstEta epsHi etaH N) = etaH := by
  rw [(hasDerivAt_epsHConstEta epsHi etaH N).deriv]
  have hne : epsHConstEta epsHi etaH N ≠ 0 := by
    rw [epsHConstEta_apply]
    exact mul_ne_zero heps (Real.exp_ne_zero _)
  field_simp [hne]

/-- Uniqueness for the constant-$\eta_H$ equation $\epsilon_H'(N) = -2\eta_H \epsilon_H(N)$ with
$\epsilon_H(0) = \epsilon_{H,i}$. -/
theorem eq_epsHConstEta_of_ode {epsH : ℝ → ℝ} {epsHi etaH : ℝ} (h0 : epsH 0 = epsHi)
    (hdiff : Differentiable ℝ epsH) (hode : ∀ N, deriv epsH N = -2 * etaH * epsH N) (N : ℝ) :
    epsH N = epsHConstEta epsHi etaH N := by
  let g : ℝ → ℝ := fun t ↦ epsH t * Real.exp (2 * etaH * t)
  have hg_deriv : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have h1 : HasDerivAt epsH (-2 * etaH * epsH t) t := by
      rw [← hode t]
      exact (hdiff t).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * etaH * s))
        (2 * etaH * Real.exp (2 * etaH * t)) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ 2 * etaH * s) (2 * etaH) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * etaH)
      simpa [mul_comm] using hl.exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hconst : g N = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) N 0
  have h0g : g 0 = epsHi := by simp [g, h0]
  have hgn : g N = epsH N * Real.exp (2 * etaH * N) := rfl
  rw [hgn, h0g] at hconst
  calc epsH N
      = (epsH N * Real.exp (2 * etaH * N)) * Real.exp (-2 * etaH * N) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
    _ = epsHi * Real.exp (-2 * etaH * N) := by rw [hconst]
    _ = epsHConstEta epsHi etaH N := by rw [epsHConstEta_apply]

/-- Quasi-de Sitter Hubble parameter $H(N)$ during a constant-$\eta_H$ epoch (`eq:Hubble_qdS_eta`,
`SI_EigenTech_arXiv3.tex`). -/
noncomputable def hubbleQdSConstEta (Hi epsHi etaH N : ℝ) : ℝ :=
  Hi * Real.exp (-((epsHi / (2 * etaH)) * (1 - Real.exp (-2 * etaH * N))))

/-- Definitional equality for `hubbleQdSConstEta`. -/
lemma hubbleQdSConstEta_def (Hi epsHi etaH : ℝ) :
    hubbleQdSConstEta Hi epsHi etaH =
      fun N ↦ Hi * Real.exp (-((epsHi / (2 * etaH)) * (1 - Real.exp (-2 * etaH * N)))) := by
  ext N; rw [hubbleQdSConstEta]

/-- Pointwise evaluation of `hubbleQdSConstEta`. -/
@[simp] lemma hubbleQdSConstEta_apply (Hi epsHi etaH N : ℝ) :
    hubbleQdSConstEta Hi epsHi etaH N =
      Hi * Real.exp (-((epsHi / (2 * etaH)) * (1 - Real.exp (-2 * etaH * N)))) := by
  rw [hubbleQdSConstEta]

/-- Equivalence between the two displayed forms of `eq:Hubble_qdS_eta`
(`SI_EigenTech_arXiv3.tex`). -/
theorem hubbleQdSConstEta_eq_epsH_form (Hi epsHi etaH N : ℝ) :
    hubbleQdSConstEta Hi epsHi etaH N =
      Hi * Real.exp (-((epsHi - epsHConstEta epsHi etaH N) / (2 * etaH))) := by
  simp only [hubbleQdSConstEta_apply, epsHConstEta_apply]
  congr 2
  ring

/-- `hubbleQdSConstEta` at `N = 0` equals `Hi`. -/
lemma hubbleQdSConstEta_zero (Hi epsHi etaH : ℝ) :
    hubbleQdSConstEta Hi epsHi etaH 0 = Hi := by
  simp [hubbleQdSConstEta_apply]

/-- Derivative identity $\frac{\mathrm{d}H}{\mathrm{d}N} = -\epsilon_H(N) H(N)$ for
`hubbleQdSConstEta` when $\eta_H \ne 0$. -/
theorem hasDerivAt_hubbleQdSConstEta (Hi epsHi : ℝ) {etaH : ℝ} (heta : etaH ≠ 0) (N : ℝ) :
    HasDerivAt (hubbleQdSConstEta Hi epsHi etaH)
      (-epsHConstEta epsHi etaH N * hubbleQdSConstEta Hi epsHi etaH N) N := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * etaH * t) (-2 * etaH) N := by
    simpa using (hasDerivAt_id N).const_mul (-2 * etaH)
  have h2 := ((hasDerivAt_const N (1 : ℝ)).sub h1.exp).const_mul (-(epsHi / (2 * etaH)))
  have h3 := (h2.exp).const_mul Hi
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [hubbleQdSConstEta_apply, Pi.sub_apply]
    congr 2
    ring
  · simp only [epsHConstEta_apply, hubbleQdSConstEta_apply, Pi.sub_apply]
    have hexp : -(epsHi / (2 * etaH)) * (1 - Real.exp (-2 * etaH * N)) =
        -(epsHi * (1 - Real.exp (-2 * etaH * N)) / (2 * etaH)) := by ring
    rw [hexp]
    field_simp [heta]
    ring

/-- Uniqueness of the quasi-de Sitter Hubble parameter `H` satisfying $H'(N) = -\epsilon_H(N) H(N)$
with $H(0) = H_i$ and $\eta_H \ne 0$. -/
theorem eq_hubbleQdSConstEta_of_ode {H : ℝ → ℝ} {Hi epsHi etaH : ℝ} (heta : etaH ≠ 0)
    (h0 : H 0 = Hi) (hdiff : Differentiable ℝ H)
    (hode : ∀ N, deriv H N = -epsHConstEta epsHi etaH N * H N) (N : ℝ) :
    H N = hubbleQdSConstEta Hi epsHi etaH N := by
  let E : ℝ → ℝ := fun t ↦ Real.exp ((epsHi / (2 * etaH)) * (1 - Real.exp (-2 * etaH * t)))
  have hE : ∀ t, HasDerivAt E (epsHConstEta epsHi etaH t * E t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * etaH * s) (-2 * etaH) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * etaH)
    have h2 := ((hasDerivAt_const t (1 : ℝ)).sub h1.exp).const_mul (epsHi / (2 * etaH))
    refine (h2.exp).congr_deriv ?_
    dsimp [E]
    rw [epsHConstEta_apply]
    field_simp [heta]
    ring
  let q : ℝ → ℝ := fun t ↦ H t * E t
  have hq : ∀ t, HasDerivAt q 0 t := fun t ↦ by
    have hH : HasDerivAt H (-epsHConstEta epsHi etaH t * H t) t := by
      rw [← hode t]
      exact (hdiff t).hasDerivAt
    refine (hH.mul (hE t)).congr_deriv ?_
    ring
  have hconst : q N = q 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hq t).differentiableAt) (fun t ↦ (hq t).deriv) N 0
  have hq0 : q 0 = Hi := by simp [q, E, h0]
  rw [hq0] at hconst
  calc H N
      = (H N * E N) * Real.exp (-((epsHi / (2 * etaH)) * (1 - Real.exp (-2 * etaH * N)))) := by
          dsimp [E]
          rw [mul_assoc, ← Real.exp_add]
          simp
    _ = hubbleQdSConstEta Hi epsHi etaH N := by
          rw [show H N * E N = q N from rfl, hconst, hubbleQdSConstEta_apply]

/-- Classical field evolution $\phi_{\mathrm{cl}}(N) = \phi_{\mathrm{cl},i} +
\frac{\pi_{\mathrm{cl},i}}{\eta_H}(1 - e^{-\eta_H N})$ (`eq:pi_phi_cl`,
`SI_EigenTech_arXiv3.tex`). -/
noncomputable def phiClConstEta (phiClI piClI etaH N : ℝ) : ℝ :=
  phiClI + (piClI / etaH) * (1 - Real.exp (-etaH * N))

/-- Definitional equality for `phiClConstEta`. -/
lemma phiClConstEta_def (phiClI piClI etaH : ℝ) :
    phiClConstEta phiClI piClI etaH =
      fun N ↦ phiClI + (piClI / etaH) * (1 - Real.exp (-etaH * N)) := by
  ext N; rw [phiClConstEta]

/-- Pointwise evaluation of `phiClConstEta`. -/
@[simp] lemma phiClConstEta_apply (phiClI piClI etaH N : ℝ) :
    phiClConstEta phiClI piClI etaH N =
      phiClI + (piClI / etaH) * (1 - Real.exp (-etaH * N)) := by
  rw [phiClConstEta]

/-- Classical field momentum $\pi_{\mathrm{cl}}(N) = \pi_{\mathrm{cl},i} e^{-\eta_H N}$
(`eq:pi_phi_cl`, `SI_EigenTech_arXiv3.tex`). -/
noncomputable def piClConstEta (piClI etaH N : ℝ) : ℝ :=
  piClI * Real.exp (-etaH * N)

/-- Definitional equality for `piClConstEta`. -/
lemma piClConstEta_def (piClI etaH : ℝ) :
    piClConstEta piClI etaH = fun N ↦ piClI * Real.exp (-etaH * N) := by
  ext N; rw [piClConstEta]

/-- Pointwise evaluation of `piClConstEta`. -/
@[simp] lemma piClConstEta_apply (piClI etaH N : ℝ) :
    piClConstEta piClI etaH N = piClI * Real.exp (-etaH * N) := by
  rw [piClConstEta]

/-- `phiClConstEta` at `N = 0` equals `phiClI`. -/
lemma phiClConstEta_zero (phiClI piClI etaH : ℝ) :
    phiClConstEta phiClI piClI etaH 0 = phiClI := by
  simp [phiClConstEta_apply]

/-- `piClConstEta` at `N = 0` equals `piClI`. -/
lemma piClConstEta_zero (piClI etaH : ℝ) :
    piClConstEta piClI etaH 0 = piClI := by
  simp [piClConstEta_apply]

/-- Derivative relation $\frac{\mathrm{d}\phi_{\mathrm{cl}}}{\mathrm{d}N} = \pi_{\mathrm{cl}}(N)$
(`eq:pi_phi_cl`, `SI_EigenTech_arXiv3.tex`). -/
theorem hasDerivAt_phiClConstEta (phiClI piClI : ℝ) {etaH : ℝ} (heta : etaH ≠ 0) (N : ℝ) :
    HasDerivAt (phiClConstEta phiClI piClI etaH) (piClConstEta piClI etaH N) N := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -etaH * t) (-etaH) N := by
    simpa using (hasDerivAt_id N).const_mul (-etaH)
  have h2 := ((hasDerivAt_const N (1 : ℝ)).sub h1.exp).const_mul (piClI / etaH)
  have h3 := (hasDerivAt_const N phiClI).add h2
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [phiClConstEta_apply]
  · simp only [piClConstEta_apply]
    field_simp [heta]
    ring

/-- Derivative relation $\frac{\mathrm{d}\pi_{\mathrm{cl}}}{\mathrm{d}N} =
-\eta_H \pi_{\mathrm{cl}}(N)$ for `piClConstEta`. -/
theorem hasDerivAt_piClConstEta (piClI etaH N : ℝ) :
    HasDerivAt (piClConstEta piClI etaH) (-etaH * piClConstEta piClI etaH N) N := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -etaH * t) (-etaH) N := by
    simpa using (hasDerivAt_id N).const_mul (-etaH)
  refine ((h1.exp).const_mul piClI).congr_deriv ?_
  rw [piClConstEta_apply]
  ring

/-- Classical phase-space trajectory $\pi_{\mathrm{cl}}(\phi) = \pi_{\mathrm{cl},i} -
\eta_H(\phi - \phi_{\mathrm{cl},i})$ (`eq:CR_phi_pi`, `SI_EigenTech_arXiv3.tex`). -/
noncomputable def classicalTrajectoryPi (phiClI piClI etaH phi : ℝ) : ℝ :=
  piClI - etaH * (phi - phiClI)

/-- Definitional equality for `classicalTrajectoryPi`. -/
lemma classicalTrajectoryPi_def (phiClI piClI etaH : ℝ) :
    classicalTrajectoryPi phiClI piClI etaH = fun phi ↦ piClI - etaH * (phi - phiClI) := by
  ext phi; rw [classicalTrajectoryPi]

/-- Pointwise evaluation of `classicalTrajectoryPi`. -/
@[simp] lemma classicalTrajectoryPi_apply (phiClI piClI etaH phi : ℝ) :
    classicalTrajectoryPi phiClI piClI etaH phi = piClI - etaH * (phi - phiClI) := by
  rw [classicalTrajectoryPi]

/-- Phase-space trajectory identity relating `piClConstEta` and `phiClConstEta` (`eq:CR_phi_pi`,
`SI_EigenTech_arXiv3.tex`). -/
theorem piClConstEta_eq_classicalTrajectoryPi (phiClI piClI : ℝ) {etaH : ℝ} (heta : etaH ≠ 0)
    (N : ℝ) :
    piClConstEta piClI etaH N =
      classicalTrajectoryPi phiClI piClI etaH (phiClConstEta phiClI piClI etaH N) := by
  simp only [piClConstEta_apply, classicalTrajectoryPi_apply, phiClConstEta_apply]
  field_simp [heta]
  ring

end ClassicalDynamics

/-! ### 2. Adjoint Fokker–Planck Operators, Noise Matrix, and Moments (Section 2.2) -/

section AdjointFokkerPlanck

/-- Classical 2D phase-space drift field $(D_\phi(\Phi), D_\pi(\Phi))$ from
`eq:FPE_drift_Phi_Pi` (`SI_EigenTech_arXiv3.tex`). -/
noncomputable def twoFieldDrift (Dphi Dpi : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Dphi (x 0), Dpi (x 0)]

/-- Definitional equality for `twoFieldDrift`. -/
lemma twoFieldDrift_def (Dphi Dpi : ℝ → ℝ) :
    twoFieldDrift Dphi Dpi = fun x ↦ ![Dphi (x 0), Dpi (x 0)] := by
  ext x i; rw [twoFieldDrift]

/-- Pointwise evaluation of `twoFieldDrift`. -/
@[simp] lemma twoFieldDrift_apply (Dphi Dpi : ℝ → ℝ) (x : Fin 2 → ℝ) :
    twoFieldDrift Dphi Dpi x = ![Dphi (x 0), Dpi (x 0)] := by
  rw [twoFieldDrift]

/-- Symmetric 2D noise covariance matrix $\begin{pmatrix}\Sigma_{\phi\phi} & \Sigma_{\phi\pi} \\
\Sigma_{\phi\pi} & \Sigma_{\pi\pi}\end{pmatrix}$ from `eq:Adj_FPE_Phi_Pi`
(`SI_EigenTech_arXiv3.tex`). -/
noncomputable def twoFieldCovariance (Spp Sppi Spp2 : ℝ) (_ : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Spp, Sppi], ![Sppi, Spp2]]

/-- Definitional equality for `twoFieldCovariance`. -/
lemma twoFieldCovariance_def (Spp Sppi Spp2 : ℝ) :
    twoFieldCovariance Spp Sppi Spp2 = fun _ ↦ Matrix.of ![![Spp, Sppi], ![Sppi, Spp2]] := by
  ext x i j; rw [twoFieldCovariance]

/-- Pointwise evaluation of `twoFieldCovariance`. -/
@[simp] lemma twoFieldCovariance_apply (Spp Sppi Spp2 : ℝ) (x : Fin 2 → ℝ) :
    twoFieldCovariance Spp Sppi Spp2 x = Matrix.of ![![Spp, Sppi], ![Sppi, Spp2]] := by
  rw [twoFieldCovariance]

/-- 2D adjoint Fokker–Planck operator on $(\Phi, \Pi)$ built from
`ProbabilityTheory.multivariateDiffusionGenerator` (`eq:Adj_FPE_Phi_Pi`,
`SI_EigenTech_arXiv3.tex`). -/
noncomputable def adjointFPE2DOp (Dphi Dpi : ℝ → ℝ) (Spp Sppi Spp2 : ℝ)
    (P : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  multivariateDiffusionGenerator (twoFieldDrift Dphi Dpi) (twoFieldCovariance Spp Sppi Spp2) P x

/-- Definitional equality for `adjointFPE2DOp`. -/
lemma adjointFPE2DOp_def (Dphi Dpi : ℝ → ℝ) (Spp Sppi Spp2 : ℝ) (P : (Fin 2 → ℝ) → ℝ) :
    adjointFPE2DOp Dphi Dpi Spp Sppi Spp2 P =
      multivariateDiffusionGenerator (twoFieldDrift Dphi Dpi)
        (twoFieldCovariance Spp Sppi Spp2) P := by
  ext x; rw [adjointFPE2DOp]

/-- Pointwise evaluation of `adjointFPE2DOp`. -/
@[simp] lemma adjointFPE2DOp_apply (Dphi Dpi : ℝ → ℝ) (Spp Sppi Spp2 : ℝ)
    (P : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    adjointFPE2DOp Dphi Dpi Spp Sppi Spp2 P x =
      multivariateDiffusionGenerator (twoFieldDrift Dphi Dpi)
        (twoFieldCovariance Spp Sppi Spp2) P x := by
  rw [adjointFPE2DOp]

/-- 1D adjoint Fokker–Planck operator $\hat{\mathcal{L}}_{\mathrm{FP}}^\dagger =
D_\phi \partial_\Phi + \frac{1}{2}\Sigma_{\phi\phi} \partial_\Phi^2$ specialized from
`ProbabilityTheory.diffusionGenerator` (`eq:AdjFP_operator`,
`SI_EigenTech_arXiv3.tex`). -/
noncomputable def adjointFPEOp (Dphi Sigma : ℝ → ℝ) (g : ℝ → ℝ) (Phi : ℝ) : ℝ :=
  diffusionGenerator Dphi Sigma g Phi

/-- Definitional equality for `adjointFPEOp`. -/
lemma adjointFPEOp_def (Dphi Sigma : ℝ → ℝ) (g : ℝ → ℝ) :
    adjointFPEOp Dphi Sigma g = diffusionGenerator Dphi Sigma g := by
  ext Phi; rw [adjointFPEOp]

/-- Pointwise evaluation of `adjointFPEOp`. -/
@[simp] lemma adjointFPEOp_apply (Dphi Sigma : ℝ → ℝ) (g : ℝ → ℝ) (Phi : ℝ) :
    adjointFPEOp Dphi Sigma g Phi = Dphi Phi * deriv g Phi + (1 / 2 : ℝ) * Sigma Phi *
      deriv (deriv g) Phi := by
  rw [adjointFPEOp, diffusionGenerator_apply]

private lemma coordPartial_fieldOnly_zero (g : ℝ → ℝ) (x : Fin 2 → ℝ) :
    coordPartial (0 : Fin 2) (fun y : Fin 2 → ℝ ↦ g (y 0)) x = deriv g (x 0) := by
  rw [coordPartial_eq_deriv_update]
  simp only [Function.update_self]

private lemma coordPartial_fieldOnly_one (g : ℝ → ℝ) (x : Fin 2 → ℝ) :
    coordPartial (1 : Fin 2) (fun y : Fin 2 → ℝ ↦ g (y 0)) x = 0 := by
  rw [coordPartial_eq_deriv_update]
  have hconst : (fun t : ℝ ↦ g (Function.update x 1 t 0)) = fun _ ↦ g (x 0) := by
    ext t
    simp
  rw [hconst, deriv_const']

/-- Reduction of the 2D adjoint Fokker–Planck operator to the 1D trajectory operator
`adjointFPEOp` (`eq:Adj_FPE_Phi`, `SI_EigenTech_arXiv3.tex`) when $P(\Phi,\Pi) = g(\Phi)$
depends only on $\Phi$. -/
theorem adjointFPE2DOp_of_fieldOnly (Dphi Dpi : ℝ → ℝ) (Spp Sppi Spp2 : ℝ) (g : ℝ → ℝ)
    (x : Fin 2 → ℝ) :
    adjointFPE2DOp Dphi Dpi Spp Sppi Spp2 (fun y : Fin 2 → ℝ ↦ g (y 0)) x =
      adjointFPEOp Dphi (fun _ ↦ Spp) g (x 0) := by
  have hcp0 : ∀ y, coordPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0)) y = deriv g (y 0) :=
    coordPartial_fieldOnly_zero g
  have hcp1 : ∀ y, coordPartial (1 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0)) y = 0 :=
    coordPartial_fieldOnly_one g
  have h00 : coordPartial (0 : Fin 2)
      (coordPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0))) x = deriv (deriv g) (x 0) := by
    have hfun : coordPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0)) =
        fun y ↦ deriv g (y 0) := funext hcp0
    rw [hfun]
    exact coordPartial_fieldOnly_zero (deriv g) x
  have h01 : coordPartial (0 : Fin 2)
      (coordPartial (1 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0))) x = 0 := by
    have hfun : coordPartial (1 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0)) =
        fun _ ↦ (0 : ℝ) := funext hcp1
    rw [hfun, coordPartial_eq_deriv_update, deriv_const']
  have h10 : coordPartial (1 : Fin 2)
      (coordPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0))) x = 0 := by
    have hfun : coordPartial (0 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0)) =
        fun y ↦ deriv g (y 0) := funext hcp0
    rw [hfun]
    exact coordPartial_fieldOnly_one (deriv g) x
  have h11 : coordPartial (1 : Fin 2)
      (coordPartial (1 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0))) x = 0 := by
    have hfun : coordPartial (1 : Fin 2) (fun z : Fin 2 → ℝ ↦ g (z 0)) =
        fun _ ↦ (0 : ℝ) := funext hcp1
    rw [hfun, coordPartial_eq_deriv_update, deriv_const']
  rw [adjointFPE2DOp_apply, multivariateDiffusionGenerator_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, twoFieldDrift_apply, twoFieldCovariance_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val_fin_one, hcp0, hcp1, h00, h01, h10, h11,
    adjointFPEOp_apply]
  ring

/-- Constant-$\eta_H$ diffusion noise coefficient $\Sigma_{\phi\phi}$ from `eq:Sig_phiphi_CR`
(`SI_EigenTech_arXiv3.tex`). -/
noncomputable def sigmaPhiPhiCR (H sigma nu : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * (nu - 3 / 2 : ℝ)) * (Real.Gamma nu / Real.Gamma (3 / 2 : ℝ)) ^ 2 *
    (H / (2 * π)) ^ 2 * sigma ^ (2 * (-nu + 3 / 2 : ℝ))

/-- Definitional equality for `sigmaPhiPhiCR`. -/
lemma sigmaPhiPhiCR_def (H sigma nu : ℝ) :
    sigmaPhiPhiCR H sigma nu =
      (2 : ℝ) ^ (2 * (nu - 3 / 2 : ℝ)) * (Real.Gamma nu / Real.Gamma (3 / 2 : ℝ)) ^ 2 *
        (H / (2 * π)) ^ 2 * sigma ^ (2 * (-nu + 3 / 2 : ℝ)) := by
  rw [sigmaPhiPhiCR]

/-- Pointwise evaluation of `sigmaPhiPhiCR`. -/
@[simp] lemma sigmaPhiPhiCR_apply (H sigma nu : ℝ) :
    sigmaPhiPhiCR H sigma nu =
      (2 : ℝ) ^ (2 * (nu - 3 / 2 : ℝ)) * (Real.Gamma nu / Real.Gamma (3 / 2 : ℝ)) ^ 2 *
        (H / (2 * π)) ^ 2 * sigma ^ (2 * (-nu + 3 / 2 : ℝ)) := by
  rw [sigmaPhiPhiCR]

/-- Auxiliary coefficient $\beta$ from `eq:coeff_diff` (`SI_EigenTech_arXiv3.tex`). -/
noncomputable def betaDiffCoeff (sigma nu : ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 * (nu - 1 : ℝ)) * (Real.Gamma nu / Real.Gamma (3 / 2 : ℝ)) ^ 2 *
    sigma ^ (2 * (-nu + 3 / 2 : ℝ)))⁻¹

/-- Definitional equality for `betaDiffCoeff`. -/
lemma betaDiffCoeff_def (sigma nu : ℝ) :
    betaDiffCoeff sigma nu =
      ((2 : ℝ) ^ (2 * (nu - 1 : ℝ)) * (Real.Gamma nu / Real.Gamma (3 / 2 : ℝ)) ^ 2 *
        sigma ^ (2 * (-nu + 3 / 2 : ℝ)))⁻¹ := by
  rw [betaDiffCoeff]

/-- Pointwise evaluation of `betaDiffCoeff`. -/
@[simp] lemma betaDiffCoeff_apply (sigma nu : ℝ) :
    betaDiffCoeff sigma nu =
      ((2 : ℝ) ^ (2 * (nu - 1 : ℝ)) * (Real.Gamma nu / Real.Gamma (3 / 2 : ℝ)) ^ 2 *
        sigma ^ (2 * (-nu + 3 / 2 : ℝ)))⁻¹ := by
  rw [betaDiffCoeff]

/-- Equivalence between `eq:Sig_phiphi_CR` and `eq:coeff_diff` (`SI_EigenTech_arXiv3.tex`). -/
theorem sigmaPhiPhiCR_eq_div_two_mul_beta (H : ℝ) {sigma nu : ℝ} (hsigma : 0 < sigma)
    (hnu : 0 < nu) :
    sigmaPhiPhiCR H sigma nu = (1 / (2 * betaDiffCoeff sigma nu)) * (H / (2 * π)) ^ 2 := by
  have hpow : (2 : ℝ) ^ (2 * (nu - 1 : ℝ)) = 2 * (2 : ℝ) ^ (2 * (nu - 3 / 2 : ℝ)) := by
    have hsplit : 2 * (nu - 1 : ℝ) = 1 + 2 * (nu - 3 / 2 : ℝ) := by ring
    rw [hsplit, Real.rpow_add two_pos, Real.rpow_one]
  have hGamma_nu : Real.Gamma nu ≠ 0 := (Real.Gamma_pos_of_pos hnu).ne'
  have hGamma_32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsig_ne : sigma ^ (2 * (-nu + 3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hsigma _).ne'
  have hpow_ne : (2 : ℝ) ^ (2 * (nu - 3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  simp only [sigmaPhiPhiCR_apply, betaDiffCoeff_apply, hpow, one_div]
  field_simp [hpow_ne, hGamma_nu, hGamma_32, hsig_ne]

/-- Slow-roll limit $\nu = 3/2$ gives the standard Starobinsky variance $\Sigma_{\phi\phi} =
(H / (2\pi))^2$. -/
theorem sigmaPhiPhiCR_slowRoll (H sigma : ℝ) :
    sigmaPhiPhiCR H sigma (3 / 2 : ℝ) = (H / (2 * π)) ^ 2 := by
  have hGamma_32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  simp only [sigmaPhiPhiCR_apply]
  norm_num [hGamma_32]

/-- Mixed absorbing–reflecting boundary conditions $g(\phi_A) = 0$ and $g'(\phi_R) = 0$ from
`eq:eigen_BCs_gen_Phi` and `eq:eigen_BCs_gen_Phi_der` (`SI_EigenTech_arXiv3.tex`). -/
def mixedBC (phiA phiR : ℝ) (g : ℝ → ℝ) : Prop :=
  g phiA = 0 ∧ deriv g phiR = 0

/-- Definitional equality for `mixedBC`. -/
lemma mixedBC_def (phiA phiR : ℝ) (g : ℝ → ℝ) :
    mixedBC phiA phiR g = (g phiA = 0 ∧ deriv g phiR = 0) := by
  rw [mixedBC]

/-- Equivalence characterization of `mixedBC`. -/
@[simp] lemma mixedBC_iff (phiA phiR : ℝ) (g : ℝ → ℝ) :
    mixedBC phiA phiR g ↔ g phiA = 0 ∧ deriv g phiR = 0 := by
  rw [mixedBC_def]

/-- Classical number of e-folds $N_{\mathrm{cl}}(\phi) = \int_\phi^{\phi_A} D_\phi^{-1}(u)\,
\mathrm{d}u$ (`eq:N_cl_def`, `SI_EigenTech_arXiv3.tex`). -/
noncomputable def classicalEfolds (Dphi : ℝ → ℝ) (phi phiA : ℝ) : ℝ :=
  ∫ u in phi..phiA, (Dphi u)⁻¹

/-- Definitional equality for `classicalEfolds`. -/
lemma classicalEfolds_def (Dphi : ℝ → ℝ) (phi phiA : ℝ) :
    classicalEfolds Dphi phi phiA = ∫ u in phi..phiA, (Dphi u)⁻¹ := by
  rw [classicalEfolds]

/-- Pointwise evaluation of `classicalEfolds`. -/
@[simp] lemma classicalEfolds_apply (Dphi : ℝ → ℝ) (phi phiA : ℝ) :
    classicalEfolds Dphi phi phiA = ∫ u in phi..phiA, (Dphi u)⁻¹ := by
  rw [classicalEfolds]

/-- Classical e-folds for a constant drift $D_\phi(\Phi) \equiv D_{\phi,0}$. -/
theorem classicalEfolds_const (Dphi0 phi phiA : ℝ) :
    classicalEfolds (fun _ ↦ Dphi0) phi phiA = -((phi - phiA) / Dphi0) := by
  rw [classicalEfolds_apply, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- $m$-th moment $\langle \mathcal{N}^m \rangle = \int_0^\infty \mathcal{N}^m P(\mathcal{N})\,
\mathrm{d}\mathcal{N}$ (`eq:m_Moment_N`, `SI_EigenTech_arXiv3.tex`). -/
noncomputable def nthMomentN (m : ℕ) (P : ℝ → ℝ) : ℝ :=
  ∫ N in Ioi (0 : ℝ), N ^ m * P N

/-- Definitional equality for `nthMomentN`. -/
lemma nthMomentN_def (m : ℕ) (P : ℝ → ℝ) :
    nthMomentN m P = ∫ N in Ioi (0 : ℝ), N ^ m * P N := by
  rw [nthMomentN]

/-- Pointwise evaluation of `nthMomentN`. -/
@[simp] lemma nthMomentN_apply (m : ℕ) (P : ℝ → ℝ) :
    nthMomentN m P = ∫ N in Ioi (0 : ℝ), N ^ m * P N := by
  rw [nthMomentN]

/-- First moment $\langle \mathcal{N} \rangle = \int_0^\infty \mathcal{N} P(\mathcal{N})\,
\mathrm{d}\mathcal{N}$ (`eq:N_avg`, `SI_EigenTech_arXiv3.tex`). -/
noncomputable def firstMomentN (P : ℝ → ℝ) : ℝ :=
  ∫ N in Ioi (0 : ℝ), N * P N

/-- Definitional equality for `firstMomentN`. -/
lemma firstMomentN_def (P : ℝ → ℝ) :
    firstMomentN P = ∫ N in Ioi (0 : ℝ), N * P N := by
  rw [firstMomentN]

/-- Pointwise evaluation of `firstMomentN`. -/
@[simp] lemma firstMomentN_apply (P : ℝ → ℝ) :
    firstMomentN P = ∫ N in Ioi (0 : ℝ), N * P N := by
  rw [firstMomentN]

/-- `firstMomentN` coincides with `nthMomentN 1`. -/
theorem firstMomentN_eq_nthMomentN_one (P : ℝ → ℝ) :
    firstMomentN P = nthMomentN 1 P := by
  simp [firstMomentN_apply, nthMomentN_apply]

/-- Shifted curvature-perturbation PDF $P_{\delta\mathcal{N}}(\delta\mathcal{N}) =
P(\delta\mathcal{N} + \langle \mathcal{N} \rangle)$ (`eq:PDF_gen_form_delta_N_1`,
`SI_EigenTech_arXiv3.tex`). -/
noncomputable def deltaNPDF (P : ℝ → ℝ) (meanN deltaN : ℝ) : ℝ :=
  P (deltaN + meanN)

/-- Definitional equality for `deltaNPDF`. -/
lemma deltaNPDF_def (P : ℝ → ℝ) (meanN : ℝ) :
    deltaNPDF P meanN = fun deltaN ↦ P (deltaN + meanN) := by
  ext deltaN; rw [deltaNPDF]

/-- Pointwise evaluation of `deltaNPDF`. -/
@[simp] lemma deltaNPDF_apply (P : ℝ → ℝ) (meanN deltaN : ℝ) :
    deltaNPDF P meanN deltaN = P (deltaN + meanN) := by
  rw [deltaNPDF]

end AdjointFokkerPlanck

/-! ### 3. Sturm–Liouville Weight, Self-Adjointness, and $H(\Phi)$ (Section 3 & Appendix A.1) -/

section SturmLiouville

/-- General Sturm–Liouville weight function $w(\Phi) = w_0 \frac{\Sigma(\phi_A)}{2} m(\Phi) =
w_0 \frac{\Sigma(\phi_A)}{\Sigma(\Phi)} \exp\bigl(\int_{\phi_A}^\Phi \frac{2 D_\phi(u)}
{\Sigma(u)}\,\mathrm{d}u\bigr)$ solving `eq:diff_for_w` (`SI_EigenTech_arXiv3.tex`)
for possibly non-constant positive diffusion $\Sigma(\Phi)$, built directly on
`ProbabilityTheory.speedDensity`. -/
noncomputable def slWeightGeneral (w0 : ℝ) (Dphi Sigma : ℝ → ℝ) (phiA Phi : ℝ) : ℝ :=
  w0 * (Sigma phiA / 2) * speedDensity Dphi Sigma phiA Phi

/-- Definitional equality for `slWeightGeneral`. -/
lemma slWeightGeneral_def (w0 : ℝ) (Dphi Sigma : ℝ → ℝ) (phiA : ℝ) :
    slWeightGeneral w0 Dphi Sigma phiA =
      fun Phi ↦ w0 * (Sigma phiA / 2) * speedDensity Dphi Sigma phiA Phi := by
  ext Phi; rw [slWeightGeneral]

/-- Pointwise evaluation of `slWeightGeneral`. -/
@[simp] lemma slWeightGeneral_apply (w0 : ℝ) (Dphi Sigma : ℝ → ℝ) (phiA Phi : ℝ) :
    slWeightGeneral w0 Dphi Sigma phiA Phi =
      w0 * (Sigma phiA / 2) * speedDensity Dphi Sigma phiA Phi := by
  rw [slWeightGeneral]

/-- Sturm–Liouville weight $w(\Phi) = w_0 \exp\bigl(\frac{2}{\Sigma_{\phi\phi}}
\int_{\phi_A}^\Phi D_\phi(u)\,\mathrm{d}u\bigr)$ for constant $\Sigma_{\phi\phi}$ from
`eq:w_phi_final` (`SI_EigenTech_arXiv3.tex`). -/
noncomputable def slWeight (w0 : ℝ) (Dphi : ℝ → ℝ) (Sigma0 phiA Phi : ℝ) : ℝ :=
  w0 * Real.exp ((2 / Sigma0) * ∫ u in phiA..Phi, Dphi u)

/-- Definitional equality for `slWeight`. -/
lemma slWeight_def (w0 : ℝ) (Dphi : ℝ → ℝ) (Sigma0 phiA : ℝ) :
    slWeight w0 Dphi Sigma0 phiA =
      fun Phi ↦ w0 * Real.exp ((2 / Sigma0) * ∫ u in phiA..Phi, Dphi u) := by
  ext Phi; rw [slWeight]

/-- Pointwise evaluation of `slWeight`. -/
@[simp] lemma slWeight_apply (w0 : ℝ) (Dphi : ℝ → ℝ) (Sigma0 phiA Phi : ℝ) :
    slWeight w0 Dphi Sigma0 phiA Phi =
      w0 * Real.exp ((2 / Sigma0) * ∫ u in phiA..Phi, Dphi u) := by
  rw [slWeight]

/-- When diffusion $\Sigma \equiv \Sigma_0 \ne 0$ is constant, `slWeightGeneral` equals
`slWeight` (`eq:w_phi_final`, `SI_EigenTech_arXiv3.tex`). -/
theorem slWeightGeneral_const (w0 : ℝ) {Dphi : ℝ → ℝ} (hD : Continuous Dphi) {Sigma0 : ℝ}
    (hS : Sigma0 ≠ 0) (phiA Phi : ℝ) :
    slWeightGeneral w0 Dphi (fun _ ↦ Sigma0) phiA Phi = slWeight w0 Dphi Sigma0 phiA Phi := by
  have hint : IntervalIntegrable Dphi volume phiA Phi := hD.intervalIntegrable phiA Phi
  have hsd : speedDensity Dphi (fun _ ↦ Sigma0) phiA Phi =
      (2 / Sigma0) * Real.exp ((2 / Sigma0) * ∫ u in phiA..Phi, Dphi u) := by
    rw [speedDensity_apply, scaleDeriv_apply, div_eq_mul_inv, mul_inv, Real.exp_neg, inv_inv]
    have hmul : (∫ u in phiA..Phi, 2 * Dphi u / Sigma0) =
        (2 / Sigma0) * ∫ u in phiA..Phi, Dphi u := by
      have heq : (fun u ↦ 2 * Dphi u / Sigma0) = fun u ↦ (2 / Sigma0) * Dphi u := by
        ext u; ring
      rw [heq, intervalIntegral.integral_const_mul]
    rw [hmul]
    ring
  rw [slWeightGeneral_apply, hsd, slWeight_apply]
  field_simp [hS]

/-- Value of `slWeightGeneral` at the basepoint $\phi_A$. -/
theorem slWeightGeneral_self (w0 : ℝ) (Dphi : ℝ → ℝ) {Sigma : ℝ → ℝ} {phiA : ℝ}
    (hS : Sigma phiA ≠ 0) :
    slWeightGeneral w0 Dphi Sigma phiA phiA = w0 := by
  rw [slWeightGeneral_apply, speedDensity_self]
  field_simp [hS]

/-- Value of `slWeight` at the basepoint $\phi_A$. -/
lemma slWeight_self (w0 : ℝ) (Dphi : ℝ → ℝ) (Sigma0 phiA : ℝ) :
    slWeight w0 Dphi Sigma0 phiA phiA = w0 := by
  simp [slWeight_apply]

/-- Strict positivity of `slWeightGeneral`. -/
theorem slWeightGeneral_pos {w0 : ℝ} (hw : 0 < w0) (Dphi : ℝ → ℝ) {Sigma : ℝ → ℝ}
    (hS_pos : ∀ x, 0 < Sigma x) (phiA Phi : ℝ) :
    0 < slWeightGeneral w0 Dphi Sigma phiA Phi := by
  rw [slWeightGeneral_apply]
  exact mul_pos (mul_pos hw (half_pos (hS_pos phiA))) (speedDensity_pos Dphi phiA (hS_pos Phi))

/-- Strict positivity of `slWeight`. -/
theorem slWeight_pos {w0 : ℝ} (hw : 0 < w0) (Dphi : ℝ → ℝ) (Sigma0 phiA Phi : ℝ) :
    0 < slWeight w0 Dphi Sigma0 phiA Phi := by
  rw [slWeight_apply]
  exact mul_pos hw (Real.exp_pos _)

/-- Differentiability and derivative formula for `slWeightGeneral` (`eq:diff_for_w`,
`SI_EigenTech_arXiv3.tex`). -/
theorem hasDerivAt_slWeightGeneral (w0 : ℝ) {Dphi Sigma : ℝ → ℝ} (hD : Continuous Dphi)
    (hS1 : ContDiff ℝ 1 Sigma) (hS_pos : ∀ x, 0 < Sigma x) (phiA Phi : ℝ) :
    HasDerivAt (slWeightGeneral w0 Dphi Sigma phiA)
      (((2 * Dphi Phi - deriv Sigma Phi) / Sigma Phi) *
        slWeightGeneral w0 Dphi Sigma phiA Phi) Phi := by
  let c : ℝ := w0 * (Sigma phiA / 2)
  have hsd_eq : slWeightGeneral w0 Dphi Sigma phiA =
      fun x ↦ c * (2 / (Sigma x * scaleDeriv Dphi Sigma phiA x)) := by
    ext x
    rw [slWeightGeneral_apply, speedDensity_apply]
  rw [hsd_eq]
  have hS_cont : Continuous Sigma := hS1.continuous
  have hS_deriv : HasDerivAt Sigma (deriv Sigma Phi) Phi :=
    (hS1.differentiable one_ne_zero Phi).hasDerivAt
  have hsc_deriv := hasDerivAt_scaleDeriv hD hS_cont hS_pos phiA Phi
  have hprod : HasDerivAt (fun x ↦ Sigma x * scaleDeriv Dphi Sigma phiA x)
      (deriv Sigma Phi * scaleDeriv Dphi Sigma phiA Phi +
        Sigma Phi * (-(2 * Dphi Phi / Sigma Phi) * scaleDeriv Dphi Sigma phiA Phi)) Phi :=
    hS_deriv.mul hsc_deriv
  have hden_ne : Sigma Phi * scaleDeriv Dphi Sigma phiA Phi ≠ 0 :=
    mul_ne_zero (hS_pos Phi).ne' (scaleDeriv_ne_zero Dphi Sigma phiA Phi)
  have hinv := (hprod.inv hden_ne).const_mul (c * 2)
  refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp only [Pi.inv_apply]
    ring
  · have hS_ne : Sigma Phi ≠ 0 := (hS_pos Phi).ne'
    have hsc_ne : scaleDeriv Dphi Sigma phiA Phi ≠ 0 := scaleDeriv_ne_zero Dphi Sigma phiA Phi
    field_simp [hS_ne, hsc_ne]
    ring

/-- Logarithmic-derivative ODE $\frac{w'(\Phi)}{w(\Phi)} = \frac{2 D_\phi(\Phi) - \Sigma'(\Phi)}
{\Sigma(\Phi)}$ (`eq:diff_for_w`, `SI_EigenTech_arXiv3.tex`). -/
theorem deriv_div_slWeightGeneral {w0 : ℝ} (hw : w0 ≠ 0) {Dphi Sigma : ℝ → ℝ}
    (hD : Continuous Dphi) (hS1 : ContDiff ℝ 1 Sigma) (hS_pos : ∀ x, 0 < Sigma x)
    (phiA Phi : ℝ) :
    deriv (slWeightGeneral w0 Dphi Sigma phiA) Phi / slWeightGeneral w0 Dphi Sigma phiA Phi =
      (2 * Dphi Phi - deriv Sigma Phi) / Sigma Phi := by
  rw [(hasDerivAt_slWeightGeneral w0 hD hS1 hS_pos phiA Phi).deriv]
  have hw_ne : slWeightGeneral w0 Dphi Sigma phiA Phi ≠ 0 := by
    rw [slWeightGeneral_apply]
    exact mul_ne_zero (mul_ne_zero hw (div_ne_zero (hS_pos phiA).ne' two_ne_zero))
      (speedDensity_ne_zero Dphi phiA (hS_pos Phi))
  field_simp [hw_ne]

/-- Constant-diffusion specialization $\frac{w'(\Phi)}{w(\Phi)} = \frac{2 D_\phi(\Phi)}
{\Sigma_{\phi\phi}}$ (`eq:diff_for_w_Sigma_constant`, `SI_EigenTech_arXiv3.tex`). -/
theorem deriv_div_slWeight_const {w0 : ℝ} (hw : w0 ≠ 0) {Dphi : ℝ → ℝ} (hD : Continuous Dphi)
    {Sigma0 : ℝ} (hS : 0 < Sigma0) (phiA Phi : ℝ) :
    deriv (slWeight w0 Dphi Sigma0 phiA) Phi / slWeight w0 Dphi Sigma0 phiA Phi =
      2 * Dphi Phi / Sigma0 := by
  have heq : slWeight w0 Dphi Sigma0 phiA = slWeightGeneral w0 Dphi (fun _ ↦ Sigma0) phiA :=
    funext fun x ↦ (slWeightGeneral_const w0 hD hS.ne' phiA x).symm
  rw [heq, deriv_div_slWeightGeneral hw hD contDiff_const (fun _ ↦ hS) phiA Phi,
    deriv_const', sub_zero]

/-- Weighted inner product $\langle F, G \rangle_w = \int_{\phi_A}^{\phi_R} F(\Phi) G(\Phi)
w(\Phi)\,\mathrm{d}\Phi$ from `eq:Inner_product` (`SI_EigenTech_arXiv3.tex`). -/
noncomputable def slInnerProduct (w f g : ℝ → ℝ) (phiA phiR : ℝ) : ℝ :=
  ∫ Phi in phiA..phiR, f Phi * g Phi * w Phi

/-- Definitional equality for `slInnerProduct`. -/
lemma slInnerProduct_def (w f g : ℝ → ℝ) (phiA phiR : ℝ) :
    slInnerProduct w f g phiA phiR = ∫ Phi in phiA..phiR, f Phi * g Phi * w Phi := by
  rw [slInnerProduct]

/-- Pointwise evaluation of `slInnerProduct`. -/
@[simp] lemma slInnerProduct_apply (w f g : ℝ → ℝ) (phiA phiR : ℝ) :
    slInnerProduct w f g phiA phiR = ∫ Phi in phiA..phiR, f Phi * g Phi * w Phi := by
  rw [slInnerProduct]

/-- Symmetry of `slInnerProduct`. -/
theorem slInnerProduct_comm (w f g : ℝ → ℝ) (phiA phiR : ℝ) :
    slInnerProduct w f g phiA phiR = slInnerProduct w g f phiA phiR := by
  simp only [slInnerProduct_apply]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Wronskian integration-by-parts identity from Appendix A.1 (`SI_EigenTech_arXiv3.tex`)
derived directly from `ProbabilityTheory.integral_speedDensity_diffusionGenerator_eq`. -/
theorem slInnerProduct_adjointFPEOp_sub (w0 : ℝ) {Dphi Sigma : ℝ → ℝ} (hD : Continuous Dphi)
    (hS : Continuous Sigma) (hS_pos : ∀ x, 0 < Sigma x) (phiA phiR : ℝ) {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) :
    slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) F (adjointFPEOp Dphi Sigma G)
        phiA phiR -
      slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) (adjointFPEOp Dphi Sigma F) G
        phiA phiR =
      (1 / 2 : ℝ) * (Sigma phiR * slWeightGeneral w0 Dphi Sigma phiA phiR *
          (F phiR * deriv G phiR - deriv F phiR * G phiR) -
        Sigma phiA * slWeightGeneral w0 Dphi Sigma phiA phiA *
          (F phiA * deriv G phiA - deriv F phiA * G phiA)) := by
  let c : ℝ := w0 * (Sigma phiA / 2)
  have h1 := integral_speedDensity_diffusionGenerator_eq hD hS hS_pos phiA hG hF phiA phiR
  have h2 := integral_speedDensity_diffusionGenerator_eq hD hS hS_pos phiA hF hG phiA phiR
  have hL1 : slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) F
      (adjointFPEOp Dphi Sigma G) phiA phiR =
      c * ∫ x in phiA..phiR,
        F x * diffusionGenerator Dphi Sigma G x * speedDensity Dphi Sigma phiA x := by
    rw [slInnerProduct_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [slWeightGeneral_apply, adjointFPEOp_def]
    ring
  have hL2 : slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA)
      (adjointFPEOp Dphi Sigma F) G phiA phiR =
      c * ∫ x in phiA..phiR,
        G x * diffusionGenerator Dphi Sigma F x * speedDensity Dphi Sigma phiA x := by
    rw [slInnerProduct_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [slWeightGeneral_apply, adjointFPEOp_def]
    ring
  have hsymm : (∫ x in phiA..phiR, deriv F x * deriv G x / scaleDeriv Dphi Sigma phiA x) =
      (∫ x in phiA..phiR, deriv G x * deriv F x / scaleDeriv Dphi Sigma phiA x) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have hbd : ∀ x, c * (1 / scaleDeriv Dphi Sigma phiA x) =
      (1 / 2 : ℝ) * (Sigma x * slWeightGeneral w0 Dphi Sigma phiA x) := fun x ↦ by
    have hSx : Sigma x ≠ 0 := (hS_pos x).ne'
    rw [slWeightGeneral_apply, speedDensity_apply]
    dsimp [c]
    field_simp [hSx]
  rw [hL1, hL2, h1, h2, hsymm]
  have hr := hbd phiR
  have hl := hbd phiA
  linear_combination
    (F phiR * deriv G phiR - deriv F phiR * G phiR) * hr -
    (F phiA * deriv G phiA - deriv F phiA * G phiA) * hl

/-- Self-adjointness of `adjointFPEOp` with respect to `slWeightGeneral` under mixed
Dirichlet–Neumann boundary conditions (`eq:FP_op_self_adj`,
`SI_EigenTech_arXiv3.tex`). -/
theorem slInnerProduct_adjointFPEOp_selfAdjoint (w0 : ℝ) {Dphi Sigma : ℝ → ℝ}
    (hD : Continuous Dphi) (hS : Continuous Sigma) (hS_pos : ∀ x, 0 < Sigma x)
    (phiA phiR : ℝ) {F G : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hF_bc : mixedBC phiA phiR F) (hG_bc : mixedBC phiA phiR G) :
    slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) F (adjointFPEOp Dphi Sigma G)
        phiA phiR =
      slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) (adjointFPEOp Dphi Sigma F) G
        phiA phiR := by
  have hsub := slInnerProduct_adjointFPEOp_sub w0 hD hS hS_pos phiA phiR hF hG
  rw [mixedBC_iff] at hF_bc hG_bc
  rw [hF_bc.1, hG_bc.1, hF_bc.2, hG_bc.2] at hsub
  simp only [mul_zero, zero_mul, sub_self, mul_zero] at hsub
  linarith

/-- Self-adjointness of `adjointFPEOp` for constant diffusion $\Sigma_0 > 0$ and `slWeight`. -/
theorem slInnerProduct_adjointFPEOp_selfAdjoint_const (w0 : ℝ) {Dphi : ℝ → ℝ}
    (hD : Continuous Dphi) {Sigma0 : ℝ} (hS : 0 < Sigma0) (phiA phiR : ℝ) {F G : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hF_bc : mixedBC phiA phiR F)
    (hG_bc : mixedBC phiA phiR G) :
    slInnerProduct (slWeight w0 Dphi Sigma0 phiA) F (adjointFPEOp Dphi (fun _ ↦ Sigma0) G)
        phiA phiR =
      slInnerProduct (slWeight w0 Dphi Sigma0 phiA) (adjointFPEOp Dphi (fun _ ↦ Sigma0) F) G
        phiA phiR := by
  have heq : slWeight w0 Dphi Sigma0 phiA = slWeightGeneral w0 Dphi (fun _ ↦ Sigma0) phiA :=
    funext fun x ↦ (slWeightGeneral_const w0 hD hS.ne' phiA x).symm
  rw [heq]
  exact slInnerProduct_adjointFPEOp_selfAdjoint w0 hD continuous_const (fun _ ↦ hS) phiA phiR
    hF hG hF_bc hG_bc

/-- Orthogonality of eigenfunctions corresponding to distinct eigenvalues
(`eq:Psi_n_othonormal_correct`, `SI_EigenTech_arXiv3.tex`). -/
theorem slInnerProduct_orthogonal_of_eigen (w0 : ℝ) {Dphi Sigma : ℝ → ℝ} (hD : Continuous Dphi)
    (hS : Continuous Sigma) (hS_pos : ∀ x, 0 < Sigma x) {phiA phiR : ℝ} (hphi : phiA ≤ phiR)
    {F G : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hF_bc : mixedBC phiA phiR F)
    (hG_bc : mixedBC phiA phiR G) {lam1 lam2 : ℝ} (hne : lam1 ≠ lam2)
    (hFeig : ∀ x ∈ Icc phiA phiR, adjointFPEOp Dphi Sigma F x = -lam1 * F x)
    (hGeig : ∀ x ∈ Icc phiA phiR, adjointFPEOp Dphi Sigma G x = -lam2 * G x) :
    slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) F G phiA phiR = 0 := by
  have hsa := slInnerProduct_adjointFPEOp_selfAdjoint w0 hD hS hS_pos phiA phiR hF hG hF_bc hG_bc
  have h1 : slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) F
      (adjointFPEOp Dphi Sigma G) phiA phiR =
      -lam2 * slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) F G phiA phiR := by
    rw [slInnerProduct_apply, slInnerProduct_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hphi] at hx
    rw [hGeig x hx]
    ring
  have h2 : slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA)
      (adjointFPEOp Dphi Sigma F) G phiA phiR =
      -lam1 * slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) F G phiA phiR := by
    rw [slInnerProduct_apply, slInnerProduct_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hphi] at hx
    rw [hFeig x hx]
    ring
  rw [h1, h2] at hsa
  have hdiff : (lam1 - lam2) * slInnerProduct (slWeightGeneral w0 Dphi Sigma phiA) F G phiA phiR =
      0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Any nontrivial $C^2$ eigenfunction satisfying mixed Dirichlet–Neumann boundary conditions on
$[\phi_A, \phi_R]$ ($\phi_A < \phi_R$) has strictly positive eigenvalue $\Lambda > 0$. -/
theorem eigenvalue_pos_of_mixedBC {Dphi Sigma : ℝ → ℝ}
    (hD : Continuous Dphi) (hS : Continuous Sigma) (hS_pos : ∀ x, 0 < Sigma x)
    {phiA phiR : ℝ} (hphi : phiA < phiR) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_bc : mixedBC phiA phiR F) (hF_nontriv : ∃ x ∈ Icc phiA phiR, F x ≠ 0) {lam : ℝ}
    (hFeig : ∀ x ∈ Icc phiA phiR, adjointFPEOp Dphi Sigma F x = -lam * F x) :
    0 < lam := by
  have hibp := integral_speedDensity_diffusionGenerator_eq hD hS hS_pos phiA hF hF phiA phiR
  rw [mixedBC_iff] at hF_bc
  rw [hF_bc.1, hF_bc.2] at hibp
  simp only [mul_zero, zero_mul, zero_div, sub_self] at hibp
  have hleft : (∫ x in phiA..phiR,
      F x * diffusionGenerator Dphi Sigma F x * speedDensity Dphi Sigma phiA x) =
      -lam * ∫ x in phiA..phiR, F x ^ 2 * speedDensity Dphi Sigma phiA x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hphi.le] at hx
    have he := hFeig x hx
    rw [adjointFPEOp_def] at he
    rw [he]
    ring
  rw [hleft, zero_sub] at hibp
  have hnorm_pos : 0 < ∫ x in phiA..phiR, F x ^ 2 * speedDensity Dphi Sigma phiA x := by
    have hcont : Continuous (fun x ↦ F x ^ 2 * speedDensity Dphi Sigma phiA x) :=
      (hF.continuous.pow 2).mul (continuous_speedDensity hD hS hS_pos phiA)
    obtain ⟨x0, hx0, hFx0⟩ := hF_nontriv
    have hpos_x0 : 0 < F x0 ^ 2 * speedDensity Dphi Sigma phiA x0 :=
      mul_pos (sq_pos_of_ne_zero hFx0) (speedDensity_pos Dphi phiA (hS_pos x0))
    exact intervalIntegral.integral_pos hphi hcont.continuousOn
      (fun x _ ↦ mul_nonneg (sq_nonneg _) (speedDensity_pos Dphi phiA (hS_pos x)).le)
      ⟨x0, hx0, hpos_x0⟩
  have hrhs_nonneg :
      0 ≤ ∫ x in phiA..phiR, deriv F x * deriv F x / scaleDeriv Dphi Sigma phiA x := by
    refine intervalIntegral.integral_nonneg hphi.le fun x _ ↦ ?_
    exact div_nonneg (mul_self_nonneg _) (scaleDeriv_pos Dphi Sigma phiA x).le
  have hlam_nonneg : 0 ≤ lam := by nlinarith
  rcases eq_or_lt_of_le hlam_nonneg with rfl | hpos
  · rw [neg_zero, zero_mul] at hibp
    have hcont_d : Continuous (fun x ↦ deriv F x * deriv F x / scaleDeriv Dphi Sigma phiA x) :=
      ((hF.continuous_deriv one_le_two).mul (hF.continuous_deriv one_le_two)).div
        (continuous_scaleDeriv hD hS hS_pos phiA) (scaleDeriv_ne_zero Dphi Sigma phiA)
    have hderiv_zero : ∀ x ∈ Icc phiA phiR, deriv F x = 0 := fun x hx ↦ by
      by_contra hdx
      have hpos_int : 0 < ∫ t in phiA..phiR,
          deriv F t * deriv F t / scaleDeriv Dphi Sigma phiA t :=
        intervalIntegral.integral_pos hphi hcont_d.continuousOn
          (fun t _ ↦ div_nonneg (mul_self_nonneg _) (scaleDeriv_pos Dphi Sigma phiA t).le)
          ⟨x, hx, div_pos (mul_self_pos.mpr hdx) (scaleDeriv_pos Dphi Sigma phiA x)⟩
      linarith
    obtain ⟨x0, hx0, hFx0⟩ := hF_nontriv
    have hsub : F x0 - F phiA = ∫ x in phiA..x0, deriv F x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((hF.differentiable two_ne_zero) x).hasDerivAt)
        ((hF.continuous_deriv one_le_two).intervalIntegrable phiA x0)).symm
    have hint0 : (∫ x in phiA..x0, deriv F x) = 0 := by
      calc (∫ x in phiA..x0, deriv F x)
          = ∫ x in phiA..x0, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun x hx ↦ hderiv_zero x ?_
              rw [uIcc_of_le hx0.1] at hx
              exact ⟨hx.1, hx.2.trans hx0.2⟩
        _ = 0 := intervalIntegral.integral_zero
    rw [hint0, sub_eq_zero] at hsub
    exact False.elim (hFx0 (by rw [hsub, hF_bc.1]))
  · exact hpos

/-- Quasi-de Sitter Hubble parameter in field space $H(\Phi) = H(\phi_A) \exp\bigl(
-\frac{1}{2 m_p^2}\int_{\phi_A}^{\Phi} D_\phi(u)\,\mathrm{d}u\bigr)$ (`eq:H_Dphi`,
`SI_EigenTech_arXiv3.tex`). -/
noncomputable def hubbleFieldSol (H0 mp : ℝ) (Dphi : ℝ → ℝ) (phiA Phi : ℝ) : ℝ :=
  H0 * Real.exp (-(1 / (2 * mp ^ 2)) * ∫ u in phiA..Phi, Dphi u)

/-- Definitional equality for `hubbleFieldSol`. -/
lemma hubbleFieldSol_def (H0 mp : ℝ) (Dphi : ℝ → ℝ) (phiA : ℝ) :
    hubbleFieldSol H0 mp Dphi phiA =
      fun Phi ↦ H0 * Real.exp (-(1 / (2 * mp ^ 2)) * ∫ u in phiA..Phi, Dphi u) := by
  ext Phi; rw [hubbleFieldSol]

/-- Pointwise evaluation of `hubbleFieldSol`. -/
@[simp] lemma hubbleFieldSol_apply (H0 mp : ℝ) (Dphi : ℝ → ℝ) (phiA Phi : ℝ) :
    hubbleFieldSol H0 mp Dphi phiA Phi =
      H0 * Real.exp (-(1 / (2 * mp ^ 2)) * ∫ u in phiA..Phi, Dphi u) := by
  rw [hubbleFieldSol]

/-- `hubbleFieldSol` at $\Phi = \phi_A$ equals $H_0$. -/
lemma hubbleFieldSol_self (H0 mp : ℝ) (Dphi : ℝ → ℝ) (phiA : ℝ) :
    hubbleFieldSol H0 mp Dphi phiA phiA = H0 := by
  simp [hubbleFieldSol]

/-- Differential consistency of `hubbleFieldSol`: for continuous $D_\phi$ and $m_p \ne 0$,
$\frac{1}{H(\Phi)}\frac{\mathrm{d}H}{\mathrm{d}\Phi} = -\frac{D_\phi(\Phi)}{2 m_p^2}$. -/
theorem hasDerivAt_hubbleFieldSol (H0 : ℝ) {mp : ℝ} (hmp : mp ≠ 0) {Dphi : ℝ → ℝ}
    (hD : Continuous Dphi) (phiA Phi : ℝ) :
    HasDerivAt (hubbleFieldSol H0 mp Dphi phiA)
      (-(Dphi Phi / (2 * mp ^ 2)) * hubbleFieldSol H0 mp Dphi phiA Phi) Phi := by
  have hint := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable phiA Phi)
    (hD.stronglyMeasurableAtFilter _ _) hD.continuousAt
  have hmul := hint.const_mul (-(1 / (2 * mp ^ 2)))
  have hcomp := (hmul.exp).const_mul H0
  rw [← hubbleFieldSol_def] at hcomp
  refine hcomp.congr_deriv ?_
  rw [hubbleFieldSol_apply]
  field_simp [hmp]

/-- Repaired dimensionless-variable expression for `eq:H_Dphi_f`
(`SI_EigenTech_arXiv3.tex`): substituting
$D_\phi(\phi_A + u \Delta\phi) = -\frac{\Sigma_0}{2\Delta\phi}\alpha(u)$ yields
$H(\phi_A + f \Delta\phi) = H_0 \exp\bigl(\frac{\Sigma_0}{4 m_p^2}\int_0^f \alpha(u)\,
\mathrm{d}u\bigr)$ (with $4 m_p^2$ rather than $2 m_p^2$). -/
theorem hubbleFieldSol_eq_alpha_repaired (H0 mp Sigma0 phiA deltaPhi f : ℝ)
    (hS : Sigma0 ≠ 0) (hdelta : deltaPhi ≠ 0) {Dphi alpha : ℝ → ℝ}
    (halpha : ∀ u, alpha u = -2 * Dphi (phiA + u * deltaPhi) * deltaPhi / Sigma0) :
    hubbleFieldSol H0 mp Dphi phiA (phiA + f * deltaPhi) =
      H0 * Real.exp ((Sigma0 / (4 * mp ^ 2)) * ∫ u in (0 : ℝ)..f, alpha u) := by
  rw [hubbleFieldSol_apply]
  have hint_eq : (∫ u in phiA..phiA + f * deltaPhi, Dphi u) =
      deltaPhi * ∫ u in (0 : ℝ)..f, Dphi (phiA + u * deltaPhi) := by
    have hchange := intervalIntegral.integral_comp_mul_add (f := Dphi) (a := (0 : ℝ)) (b := f)
      hdelta phiA
    rw [mul_zero, zero_add, smul_eq_mul, add_comm (deltaPhi * f) phiA,
      mul_comm deltaPhi f] at hchange
    have hmul := congrArg (deltaPhi * ·) hchange
    rw [mul_inv_cancel_left₀ hdelta] at hmul
    rw [← hmul]
    refine congrArg (deltaPhi * ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
    ring_nf
  have halpha_int : (∫ u in (0 : ℝ)..f, alpha u) =
      (-2 * deltaPhi / Sigma0) * ∫ u in (0 : ℝ)..f, Dphi (phiA + u * deltaPhi) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [halpha u]
    ring
  rw [hint_eq, halpha_int]
  congr 2
  field_simp [hS, hdelta]
  ring

/-- Repaired constant-drift expression for `eq:H_Dphi_f_CD` (`SI_EigenTech_arXiv3.tex`):
for constant $D_{\phi,0}$ and $\alpha_0 = -2 D_{\phi,0}\Delta\phi/\Sigma_0$,
$H(\phi_A + f \Delta\phi) = H_0 \exp\bigl(\frac{\Sigma_0}{4 m_p^2}\alpha_0 f\bigr)$. -/
theorem hubbleFieldSol_const_drift_repaired (H0 mp Sigma0 Dphi0 phiA deltaPhi alpha0 f : ℝ)
    (halpha : alpha0 = -2 * Dphi0 * deltaPhi / Sigma0) (hS : Sigma0 ≠ 0) :
    hubbleFieldSol H0 mp (fun _ ↦ Dphi0) phiA (phiA + f * deltaPhi) =
      H0 * Real.exp ((Sigma0 / (4 * mp ^ 2)) * alpha0 * f) := by
  rw [hubbleFieldSol_apply, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    halpha]
  congr 2
  field_simp [hS]
  ring

/-- Counterexample refuting the factor of $2$ in `eq:H_Dphi_f` / `eq:H_Dphi_f_CD`
(`SI_EigenTech_arXiv3.tex`): whenever $H_0, m_p, \Sigma_0 > 0$ and
$\alpha_0, f \ne 0$, `hubbleFieldSol` differs strictly from
$H_0 \exp\bigl(\frac{\Sigma_0}{2 m_p^2}\alpha_0 f\bigr)$. -/
theorem hubbleFieldSol_const_drift_factor_two_counterexample (phiA : ℝ)
    {H0 mp Sigma0 deltaPhi alpha0 f : ℝ} (hH0 : 0 < H0) (hmp : 0 < mp) (hS : 0 < Sigma0)
    (hdelta : deltaPhi ≠ 0) (halpha : alpha0 ≠ 0) (hf : f ≠ 0) :
    hubbleFieldSol H0 mp (fun _ ↦ -(Sigma0 * alpha0 / (2 * deltaPhi))) phiA
        (phiA + f * deltaPhi) ≠
      H0 * Real.exp ((Sigma0 / (2 * mp ^ 2)) * alpha0 * f) := by
  have hrep := hubbleFieldSol_const_drift_repaired H0 mp Sigma0
    (-(Sigma0 * alpha0 / (2 * deltaPhi))) phiA deltaPhi alpha0 f
    (by field_simp [hdelta]) hS.ne'
  rw [hrep]
  intro heq
  have hexp := Real.exp_injective (mul_left_cancel₀ hH0.ne' heq)
  have hdiff2 : 2 * (Sigma0 / (4 * mp ^ 2) * alpha0 * f) =
      Sigma0 / (4 * mp ^ 2) * alpha0 * f := by
    calc 2 * (Sigma0 / (4 * mp ^ 2) * alpha0 * f)
        = Sigma0 / (2 * mp ^ 2) * alpha0 * f := by ring
      _ = Sigma0 / (4 * mp ^ 2) * alpha0 * f := hexp.symm
  have hzero : Sigma0 / (4 * mp ^ 2) * alpha0 * f = 0 := by linarith
  have hne : Sigma0 / (4 * mp ^ 2) * alpha0 * f ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hS.ne' (by positivity)) halpha) hf
  exact hne hzero

/-- Non-vacuity witness on non-degenerate physical parameters showing that the constant-$\eta_H$
kinematic solutions, positive noise coefficient $\Sigma_{\phi\phi}$, Sturm–Liouville weight, and
self-adjoint adjoint Fokker–Planck inner product are simultaneously realized. -/
theorem nonvacuity_classical_and_sturm_liouville :
    ∃ (mp Hi epsHi etaH H sigma nu Sigma0 w0 phiA phiR : ℝ),
      0 < mp ∧ 0 < Hi ∧ 0 < epsHi ∧ etaH ≠ 0 ∧ 0 < H ∧ 0 < sigma ∧ 0 < nu ∧
      0 < Sigma0 ∧ 0 < w0 ∧ phiA < phiR ∧
      Sigma0 = sigmaPhiPhiCR H sigma nu ∧
      ∀ N : ℝ, piClConstEta epsHi etaH N =
        classicalTrajectoryPi 0 epsHi etaH (phiClConstEta 0 epsHi etaH N) := by
  refine ⟨1, 1, 1, 2, 1, 1 / 10, 3 / 2, (1 / (2 * π)) ^ 2, 1, 0, 1, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by positivity, by norm_num, by norm_num, ?_, ?_⟩
  · exact (sigmaPhiPhiCR_slowRoll 1 (1 / 10)).symm
  · intro N
    exact piClConstEta_eq_classicalTrajectoryPi 0 1 (by norm_num) N

end SturmLiouville

end Papers.arxiv_2606_00176

