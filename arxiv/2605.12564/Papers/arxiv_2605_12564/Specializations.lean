module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Neuman, Miloslav Capek, Lukas
   Jelinek, "Multiport Antenna Q-factor", arXiv:2605.12564 (v1),
   https://arxiv.org/abs/2605.12564v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12564/README.md.
-/

public import Papers.arxiv_2605_12564.TarcAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm

/-!
# Specializations, Eigenvector Coincidence with $Q_{\mathrm{ZM}}$, and Port Matrix Derivatives

This module formalizes the single-port specialization of the multiport TARC Q-factor to the
classical impedance Q-factor $Q_Z$, the exact equality $Q_{\Gamma^{\mathrm{t}}} = Q_{\mathrm{ZM}}$
with the Luomaniemi et al. multiport Q-factor when the feeding vector is a simultaneous
eigenvector of the port admittance matrices and matched via parallel single-element shunt
capacitors or inductors, the two-port symmetric dipole eigenspace decomposition and coincidence
corollaries for in-phase and out-of-phase excitations, the five-port broadside feeding vectors
and non-coincidence check, and the Appendix A analytical derivative of the port admittance matrix.

## Main declarations

* `Papers.arxiv_2605_12564.aaltoQFactor`: Luomaniemi et al. multiport Q-factor $Q_{\mathrm{ZM}}$.
* `Papers.arxiv_2605_12564.hasDerivAt_singlePort_admittance`: scalar reciprocal derivative
  $Y'(\omega_0) = -Z'(\omega_0) / R_0^2$ at a matched frequency.
* `Papers.arxiv_2605_12564.tarcQFactor_singlePort_eq_impedanceQ`: exact reduction of
  $Q_{\Gamma^{\mathrm{t}}}$ to $Q_Z$ for a lossless matched single-port antenna.
* `Papers.arxiv_2605_12564.singleElementShuntSusceptance`: shunt capacitor ($\omega C$ for
  $b_0 \le 0$) or shunt inductor ($-1 / (\omega L)$ for $b_0 > 0$) canceling susceptance $b_0$
  at $\omega_0$.
* `Papers.arxiv_2605_12564.hasDerivAt_singleElementShuntSusceptance`: universal derivative
  $B_{\mathrm{L}}'(\omega_0) = \lvert b_0\rvert / \omega_0$ of a single-element lossless shunt
  tuner.
* `Papers.arxiv_2605_12564.matched_eigenvector_uniform_impedance`: reflectionless matching on a
  port-matrix eigenvector forces $R_{0,p} = 1 / g$ on every excited port.
* `Papers.arxiv_2605_12564.tarcQFactor_eq_aaltoQFactor_of_eigenvector`: full equality
  $Q_{\Gamma^{\mathrm{t}}} = Q_{\mathrm{ZM}}$ on matched simultaneous eigenvectors of
  $\mathbf{g}_0, \mathbf{b}_0, \mathbf{g}_0', \mathbf{b}_0'$ tuned by single-element capacitors
  or inductors.
* `Papers.arxiv_2605_12564.symmetricTwoPort_inPhase_tarcQFactor_eq_aaltoQFactor` and
  `Papers.arxiv_2605_12564.symmetricTwoPort_outOfPhase_tarcQFactor_eq_aaltoQFactor`:
  coincidence $Q_{\Gamma^{\mathrm{t}}} = Q_{\mathrm{ZM}}$ for in-phase and out-of-phase
  feedings of symmetric two-port arrays.
* `Papers.arxiv_2605_12564.triangleFeeding5Port`,
  `Papers.arxiv_2605_12564.binomialFeeding5Port`, and
  `Papers.arxiv_2605_12564.dolphChebyshevFeeding5Port`: five-port broadside feeding vectors
  (Section VI).
* `Papers.arxiv_2605_12564.exists_nonEigenvector_tarcQFactor_ne_aaltoQFactor`: concrete matched
  coupled port system where a non-eigenvector feeding produces
  $Q_{\Gamma^{\mathrm{t}}} \ne Q_{\mathrm{ZM}}$ (Section VI).
* `Papers.arxiv_2605_12564.hasDerivAt_portAdmittance_of_admittanceDeriv`,
  `Papers.arxiv_2605_12564.hasDerivAt_admittance_inv_impedance`, and
  `Papers.arxiv_2605_12564.hasDerivAt_portAdmittance`: Appendix A analytical frequency
  derivative of the port admittance matrix $\mathbf{y}_0(\omega)$.

## Source correspondence

* Section IV (`sec:TARCApproximation`, single-port consistency check) of
  `main.tex` (`arXiv:2605.12564v1`).
* Section V (`sec:ExampleDipole2Port`, `eq:QAalto`, eigenvector coincidence and two-dipole
  in-phase/out-of-phase feeding) of `main.tex`
  (`arXiv:2605.12564v1`).
* Section VI (`sec:ExampleDipole4Port`, general non-equality $Q_{\Gamma^{\mathrm{t}}} \ne
  Q_{\mathrm{ZM}}$ for non-eigenvector excitations) of `main.tex`
  (`arXiv:2605.12564v1`).
* Appendix A (`sec:MatrixDerivatives`, `eq:YmatDerivative1`) of
  `main.tex` (`arXiv:2605.12564v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12564

open scoped Matrix ComplexConjugate Topology
open Filter

/-- Luomaniemi et al. multiport Q-factor $Q_{\mathrm{ZM}}$ evaluated from port admittance
matrices $\mathbf{g}_0, \mathbf{b}_0$ and their frequency derivatives. -/
noncomputable def aaltoQFactor {P : ℕ} (ω₀ : ℝ)
    (g₀ b₀ g₀' b₀' : Matrix (Fin P) (Fin P) ℂ) (v : EuclideanSpace ℂ (Fin P)) : ℝ :=
  ω₀ *
    ‖hermQuadForm g₀' v +
      Complex.I * (hermQuadForm b₀' v + ((1 / ω₀ : ℝ) : ℂ) * (‖hermQuadForm b₀ v‖ : ℂ))‖ /
    (2 * (hermQuadForm g₀ v).re)

theorem aaltoQFactor_def {P : ℕ} (ω₀ : ℝ)
    (g₀ b₀ g₀' b₀' : Matrix (Fin P) (Fin P) ℂ) (v : EuclideanSpace ℂ (Fin P)) :
    aaltoQFactor ω₀ g₀ b₀ g₀' b₀' v =
      ω₀ *
        ‖hermQuadForm g₀' v +
          Complex.I * (hermQuadForm b₀' v + ((1 / ω₀ : ℝ) : ℂ) * (‖hermQuadForm b₀ v‖ : ℂ))‖ /
        (2 * (hermQuadForm g₀ v).re) := rfl

/-! ### Single-Port Reduction -/

/-- Scalar reciprocal derivative identity $Y'(\omega_0) = -Z'(\omega_0) / R_0^2$ for a single-port
admittance $Y(\omega) = Z(\omega)^{-1}$ matched to real impedance $Z(\omega_0) = R_0 > 0$. -/
theorem hasDerivAt_singlePort_admittance {Z : ℝ → ℂ} {Z' : ℂ} {ω₀ R₀ : ℝ}
    (hR₀ : 0 < R₀) (hZ₀ : Z ω₀ = R₀) (hZ : HasDerivAt Z Z' ω₀) :
    HasDerivAt (fun ω => (Z ω)⁻¹) (-Z' / (R₀ : ℂ) ^ 2) ω₀ := by
  have hne : Z ω₀ ≠ 0 := by
    rw [hZ₀]
    exact_mod_cast hR₀.ne'
  have hinv := HasDerivAt.inv (c := Z) hZ hne
  convert hinv using 1
  rw [hZ₀]

/-- For a lossless matched single-port antenna ($P = 1$, $Y(\omega) = Z(\omega)^{-1}$,
$Z(\omega_0) = R_0 > 0$, $B_{\mathrm{L}} = 0$, $v \ne 0$), the multiport TARC Q-factor reduces
identically to the single-port impedance Q-factor:
$$Q_{\Gamma^{\mathrm{t}}} = Q_Z = \frac{\omega_0 \Vert Z'(\omega_0)\Vert}{2 R_0}.$$ -/
theorem tarcQFactor_singlePort_eq_impedanceQ {ω₀ R₀ : ℝ} (hR₀ : 0 < R₀)
    {Z' : ℂ} (v : EuclideanSpace ℂ (Fin 1)) (hv : v ≠ 0) :
    let R_vec : Fin 1 → ℝ := fun _ => R₀
    let y : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => ((R₀ : ℂ))⁻¹
    let y' : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => -Z' / ((R₀ : ℂ)) ^ 2
    tarcQFactor ω₀ R_vec y y' v = impedanceQ ω₀ Z' R₀ := by
  intro R_vec y y'
  have hR₀_ne : R₀ ≠ 0 := hR₀.ne'
  have hsqrt_pos : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr hR₀
  have hsqrt_ne : Real.sqrt R₀ ≠ 0 := hsqrt_pos.ne'
  have hv0 : WithLp.ofLp v 0 ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    exact h0
  have hnum : ‖applyPortMatrix (diagSqrtMatrix R_vec * y') v‖ =
      (Real.sqrt R₀ * (‖Z'‖ / R₀ ^ 2)) * ‖WithLp.ofLp v 0‖ := by
    rw [applyPortMatrix_def, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.sqrt_sq (norm_nonneg _), Matrix.mulVec, dotProduct, diagSqrtMatrix_def,
      Matrix.diagonal_apply, Matrix.mul_apply, y', R_vec]
    simp only [Matrix.of_apply, ↓reduceIte, norm_mul, norm_div, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos, abs_of_pos hR₀]
  have hden : ‖applyPortMatrix (incidentWaveMatrix R_vec y) v‖ =
      (Real.sqrt R₀)⁻¹ * ‖WithLp.ofLp v 0‖ := by
    rw [applyPortMatrix_def, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.sqrt_sq (norm_nonneg _), incidentWaveMatrix_def, diagInvSqrtMatrix_def,
      diagSqrtMatrix_def, Matrix.mulVec, dotProduct, y, R_vec]
    simp only [Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, smul_eq_mul]
    have hcoeff : ((1 / 2 : ℂ)) * (((Real.sqrt R₀)⁻¹ : ℂ) +
        (Real.sqrt R₀ : ℂ) * ((R₀ : ℂ))⁻¹) = ((Real.sqrt R₀)⁻¹ : ℂ) := by
      have hsq : ((Real.sqrt R₀ : ℂ)) ^ 2 = (R₀ : ℂ) := by
        exact_mod_cast Real.sq_sqrt hR₀.le
      rw [← hsq]
      have hneC : (Real.sqrt R₀ : ℂ) ≠ 0 := by exact_mod_cast hsqrt_ne
      field_simp [hneC]
      ring
    rw [hcoeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos]
  rw [tarcQFactor_def, impedanceQ_def, hnum, hden]
  have hsq : Real.sqrt R₀ ^ 2 = R₀ := Real.sq_sqrt hR₀.le
  have hv0_norm : ‖WithLp.ofLp v 0‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  field_simp [hR₀_ne, hsqrt_ne, hv0_norm]
  rw [hsq]
  ring

/-! ### Shunt Capacitor/Inductor Tuning and Eigenvector Coincidence with $Q_{\mathrm{ZM}}$ -/

/-- Parallel shunt tuning susceptance $B_{\mathrm{L}}(\omega)$ of a lossless capacitor
($B_{\mathrm{L}}(\omega) = (-b_0 / \omega_0)\omega$ when $b_0 \le 0$) or lossless inductor
($B_{\mathrm{L}}(\omega) = -(b_0 \omega_0) / \omega$ when $b_0 > 0$) chosen to cancel port
susceptance $b_0$ at center frequency $\omega_0$. -/
noncomputable def singleElementShuntSusceptance (ω₀ b₀ ω : ℝ) : ℝ :=
  if b₀ ≤ 0 then (-b₀ / ω₀) * ω else -(b₀ * ω₀) * ω⁻¹

theorem singleElementShuntSusceptance_def (ω₀ b₀ ω : ℝ) :
    singleElementShuntSusceptance ω₀ b₀ ω =
      if b₀ ≤ 0 then (-b₀ / ω₀) * ω else -(b₀ * ω₀) * ω⁻¹ := rfl

/-- At $\omega_0 > 0$, `singleElementShuntSusceptance ω₀ b₀ ω₀ = -b₀`, canceling $b_0$. -/
@[simp]
theorem singleElementShuntSusceptance_at_center {ω₀ : ℝ} (hω₀ : 0 < ω₀) (b₀ : ℝ) :
    singleElementShuntSusceptance ω₀ b₀ ω₀ = -b₀ := by
  have hne : ω₀ ≠ 0 := hω₀.ne'
  rw [singleElementShuntSusceptance_def]
  split_ifs <;> field_simp [hne]

/-- Both capacitive ($b_0 \le 0$) and inductive ($b_0 > 0$) single-element lossless shunt tuners
have frequency derivative $\lvert b_0\rvert / \omega_0$ at $\omega_0 > 0$. -/
theorem hasDerivAt_singleElementShuntSusceptance {ω₀ : ℝ} (hω₀ : 0 < ω₀) (b₀ : ℝ) :
    HasDerivAt (singleElementShuntSusceptance ω₀ b₀) (|b₀| / ω₀) ω₀ := by
  have hne : ω₀ ≠ 0 := hω₀.ne'
  by_cases hb : b₀ ≤ 0
  · have heq : singleElementShuntSusceptance ω₀ b₀ = fun ω => (-b₀ / ω₀) * ω := by
      ext ω
      simp [singleElementShuntSusceptance_def, hb]
    rw [heq]
    have h1 : HasDerivAt (fun ω => (-b₀ / ω₀) * ω) ((-b₀ / ω₀) * 1) ω₀ :=
      (hasDerivAt_id ω₀).const_mul (-b₀ / ω₀)
    convert h1 using 1
    rw [abs_of_nonpos hb]
    ring
  · push Not at hb
    have hnot : ¬ b₀ ≤ 0 := not_le.mpr hb
    have heq : singleElementShuntSusceptance ω₀ b₀ = fun ω => -(b₀ * ω₀) * ω⁻¹ := by
      ext ω
      simp [singleElementShuntSusceptance_def, hnot]
    rw [heq]
    have h1 : HasDerivAt (fun ω => -(b₀ * ω₀) * ω⁻¹) (-(b₀ * ω₀) * (-(ω₀ ^ 2)⁻¹)) ω₀ :=
      (hasDerivAt_inv hne).const_mul (-(b₀ * ω₀))
    convert h1 using 1
    rw [abs_of_pos hb]
    field_simp [hne]

/-- Reflectionless matching ($\mathbf{k}_{\mathrm{r}} \mathbf{v} = \mathbf{0}$) on an eigenvector
$\mathbf{y} \mathbf{v} = \lambda \mathbf{v}$ forces the characteristic line impedance on every
excited port ($v_p \ne 0$) to satisfy $R_{0,p}^{-1} = \lambda$. -/
theorem matched_eigenvector_uniform_impedance {P : ℕ} {R₀ : Fin P → ℝ}
    (hR₀ : ∀ p, 0 < R₀ p) {y : Matrix (Fin P) (Fin P) ℂ}
    {v : EuclideanSpace ℂ (Fin P)} {lam : ℂ}
    (hmatched : applyPortMatrix (reflectedWaveMatrix R₀ y) v = 0)
    (heig : y *ᵥ WithLp.ofLp v = lam • WithLp.ofLp v) :
    ∀ p, WithLp.ofLp v p ≠ 0 → ((R₀ p : ℂ))⁻¹ = lam := by
  intro p hvp
  have h0 := congrFun (congrArg WithLp.ofLp hmatched) p
  rw [applyPortMatrix_def, WithLp.ofLp_toLp, reflectedWaveMatrix_def,
    Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h0
  change (((1 / 2 : ℂ)) • (diagInvSqrtMatrix R₀ *ᵥ WithLp.ofLp v -
    diagSqrtMatrix R₀ *ᵥ (y *ᵥ WithLp.ofLp v))) p = 0 at h0
  rw [heig, Matrix.mulVec_smul, diagInvSqrtMatrix_def, diagSqrtMatrix_def] at h0
  simp only [Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_diagonal, smul_eq_mul] at h0
  have hsub : ((Real.sqrt (R₀ p))⁻¹ : ℂ) * WithLp.ofLp v p -
      lam * ((Real.sqrt (R₀ p) : ℂ) * WithLp.ofLp v p) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hfactor : (((Real.sqrt (R₀ p))⁻¹ : ℂ) - lam * (Real.sqrt (R₀ p) : ℂ)) *
      WithLp.ofLp v p = 0 := by
    linear_combination hsub
  have hcoeff := (mul_eq_zero.mp hfactor).resolve_right hvp
  have hsqrt_ne : (Real.sqrt (R₀ p) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hR₀ p)).ne'
  have hsq : ((Real.sqrt (R₀ p) : ℂ)) ^ 2 = (R₀ p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hR₀ p).le
  rw [sub_eq_zero] at hcoeff
  rw [← hsq]
  field_simp [hsqrt_ne] at hcoeff ⊢
  rw [← hcoeff]

/-- Exact equality $Q_{\Gamma^{\mathrm{t}}} = Q_{\mathrm{ZM}}$ (Section V, `eq:QAalto`):
for any lossless multiport antenna with arbitrary positive port line impedances $R_{0,p} > 0$,
when $\mathbf{v} \ne \mathbf{0}$ is a simultaneous eigenvector of $\mathbf{g}_0$, $\mathbf{b}_0$,
$\mathbf{g}_0'$, and $\mathbf{b}_0'$ (with real eigenvalues $g > 0$, $b$, $g'$, $b'$), tuned at
$\omega_0 > 0$ by parallel single-element capacitors or inductors
$B_{\mathrm{L},p}(\omega)$ (`singleElementShuntSusceptance ω₀ b`) so that the total admittance
$\mathbf{y}(\omega_0) = \mathbf{g}_0 + \mathrm{i}(\mathbf{b}_0 + \mathbf{b}_{\mathrm{L}}(\omega_0))$
is reflectionlessly matched ($\mathbf{k}_{\mathrm{r}}(\omega_0)\mathbf{v} = \mathbf{0}$), the
multiport TARC Q-factor coincides identically with the Luomaniemi et al. Q-factor
$Q_{\mathrm{ZM}}$. -/
theorem tarcQFactor_eq_aaltoQFactor_of_eigenvector {P : ℕ} {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    {R₀ : Fin P → ℝ} (hR₀ : ∀ p, 0 < R₀ p)
    {g₀ b₀ g₀' b₀' : Matrix (Fin P) (Fin P) ℂ}
    {g b g' b' : ℝ} (hg : 0 < g)
    (v : EuclideanSpace ℂ (Fin P)) (hv : v ≠ 0)
    (heig_g₀ : g₀ *ᵥ WithLp.ofLp v = (g : ℂ) • WithLp.ofLp v)
    (heig_b₀ : b₀ *ᵥ WithLp.ofLp v = (b : ℂ) • WithLp.ofLp v)
    (heig_g₀' : g₀' *ᵥ WithLp.ofLp v = (g' : ℂ) • WithLp.ofLp v)
    (heig_b₀' : b₀' *ᵥ WithLp.ofLp v = (b' : ℂ) • WithLp.ofLp v)
    (hmatched : applyPortMatrix
      (reflectedWaveMatrix R₀
        (g₀ + Complex.I • b₀ +
          Complex.I • Matrix.diagonal fun _ =>
            (singleElementShuntSusceptance ω₀ b ω₀ : ℂ))) v = 0) :
    let bL₀ : Matrix (Fin P) (Fin P) ℂ :=
      Matrix.diagonal fun _ => (singleElementShuntSusceptance ω₀ b ω₀ : ℂ)
    let bL' : Matrix (Fin P) (Fin P) ℂ :=
      Matrix.diagonal fun _ => ((|b| / ω₀ : ℝ) : ℂ)
    let y := g₀ + Complex.I • b₀ + Complex.I • bL₀
    let y' := g₀' + Complex.I • b₀' + Complex.I • bL'
    tarcQFactor ω₀ R₀ y y' v = aaltoQFactor ω₀ g₀ b₀ g₀' b₀' v := by
  intro bL₀ bL' y y'
  have hg_ne : g ≠ 0 := hg.ne'
  have hsqrt_g_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hsqrt_g_ne : Real.sqrt g ≠ 0 := hsqrt_g_pos.ne'
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_norm_ne : ‖v‖ ≠ 0 := hv_norm_pos.ne'
  have hy_eig : y *ᵥ WithLp.ofLp v = (g : ℂ) • WithLp.ofLp v := by
    dsimp only [y, bL₀]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      heig_g₀, heig_b₀]
    ext i
    simp [singleElementShuntSusceptance_at_center hω₀]
  have hR_on_supp : ∀ p, WithLp.ofLp v p ≠ 0 → R₀ p = g⁻¹ := by
    intro p hvp
    have hinv := matched_eigenvector_uniform_impedance hR₀ hmatched hy_eig p hvp
    have hre : (R₀ p)⁻¹ = g := by
      have h1 := congrArg Complex.re hinv
      simpa using h1
    rw [← hre, inv_inv]
  have hsqrt_on_supp : ∀ p, WithLp.ofLp v p ≠ 0 → Real.sqrt (R₀ p) = (Real.sqrt g)⁻¹ := by
    intro p hvp
    rw [hR_on_supp p hvp, Real.sqrt_inv]
  let lam' : ℂ := (g' : ℂ) + Complex.I * ((b' : ℂ) + ((|b| / ω₀ : ℝ) : ℂ))
  have hy'_eig : y' *ᵥ WithLp.ofLp v = lam' • WithLp.ofLp v := by
    dsimp only [y', bL', lam']
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      heig_g₀', heig_b₀']
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
    ring
  have hnum_tarc : ‖applyPortMatrix (diagSqrtMatrix R₀ * y') v‖ =
      (Real.sqrt g)⁻¹ * ‖lam'‖ * ‖v‖ := by
    have hvec : (diagSqrtMatrix R₀ * y') *ᵥ WithLp.ofLp v =
        (((Real.sqrt g)⁻¹ : ℂ) * lam') • WithLp.ofLp v := by
      rw [← Matrix.mulVec_mulVec]
      change diagSqrtMatrix R₀ *ᵥ (y' *ᵥ WithLp.ofLp v) = _
      rw [hy'_eig, Matrix.mulVec_smul, diagSqrtMatrix_def]
      ext p
      simp only [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
      by_cases hvp : WithLp.ofLp v p = 0
      · simp [hvp]
      · rw [hsqrt_on_supp p hvp, Complex.ofReal_inv]
        ring
    rw [applyPortMatrix_def, hvec, WithLp.toLp_smul, norm_smul, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_g_pos]
  have hden_tarc : ‖applyPortMatrix (incidentWaveMatrix R₀ y) v‖ =
      Real.sqrt g * ‖v‖ := by
    have hvec : (incidentWaveMatrix R₀ y) *ᵥ WithLp.ofLp v =
        (Real.sqrt g : ℂ) • WithLp.ofLp v := by
      rw [incidentWaveMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      change ((1 / 2 : ℂ)) • (diagInvSqrtMatrix R₀ *ᵥ WithLp.ofLp v +
        diagSqrtMatrix R₀ *ᵥ (y *ᵥ WithLp.ofLp v)) = _
      rw [hy_eig, Matrix.mulVec_smul, diagInvSqrtMatrix_def, diagSqrtMatrix_def]
      ext p
      simp only [Pi.smul_apply, Pi.add_apply, Matrix.mulVec_diagonal, smul_eq_mul]
      by_cases hvp : WithLp.ofLp v p = 0
      · simp [hvp]
      · rw [hsqrt_on_supp p hvp, Complex.ofReal_inv, inv_inv]
        have hsq : ((Real.sqrt g : ℂ)) ^ 2 = (g : ℂ) := by
          exact_mod_cast Real.sq_sqrt hg.le
        rw [← hsq]
        have hneC : (Real.sqrt g : ℂ) ≠ 0 := by exact_mod_cast hsqrt_g_ne
        field_simp [hneC]
        ring
    rw [applyPortMatrix_def, hvec, WithLp.toLp_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_g_pos]
  have hv_sq : (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have hqg₀ : (hermQuadForm g₀ v).re = g * ‖v‖ ^ 2 := by
    rw [hermQuadForm_def, heig_g₀, dotProduct_smul, hv_sq, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hqb₀ : ‖hermQuadForm b₀ v‖ = |b| * ‖v‖ ^ 2 := by
    rw [hermQuadForm_def, heig_b₀, dotProduct_smul, hv_sq, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖v‖)]
  have hqg₀' : hermQuadForm g₀' v = (g' : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hermQuadForm_def, heig_g₀', dotProduct_smul, hv_sq, smul_eq_mul]
  have hqb₀' : hermQuadForm b₀' v = (b' : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hermQuadForm_def, heig_b₀', dotProduct_smul, hv_sq, smul_eq_mul]
  have hnum_aalto :
      ‖hermQuadForm g₀' v +
          Complex.I * (hermQuadForm b₀' v + ((1 / ω₀ : ℝ) : ℂ) * (‖hermQuadForm b₀ v‖ : ℂ))‖ =
        ‖lam'‖ * ‖v‖ ^ 2 := by
    rw [hqg₀', hqb₀', hqb₀]
    have hfactor : (g' : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((b' : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) +
          ((1 / ω₀ : ℝ) : ℂ) * ((|b| * ‖v‖ ^ 2 : ℝ) : ℂ)) =
        lam' * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [lam']
      push_cast
      ring
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)]
  rw [tarcQFactor_def, aaltoQFactor_def, hnum_tarc, hden_tarc, hqg₀, hnum_aalto]
  have hsq : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg.le
  field_simp [hg_ne, hsqrt_g_ne, hv_norm_ne]
  rw [hsq]
  ring

/-! ### Symmetric Two-Port Dipole Array Eigenvectors and Non-Eigenvector Separation -/

/-- Canonical in-phase excitation vector $\mathbf{v}_{\mathrm{I}} = [1, 1]^{\mathrm{T}}$ of a
two-port dipole array. -/
noncomputable def inPhasePortVector : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

theorem inPhasePortVector_def :
    inPhasePortVector = WithLp.toLp 2 ![1, 1] := rfl

/-- Canonical out-of-phase excitation vector $\mathbf{v}_{\mathrm{O}} = [1, -1]^{\mathrm{T}}$ of a
two-port dipole array. -/
noncomputable def outOfPhasePortVector : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

theorem outOfPhasePortVector_def :
    outOfPhasePortVector = WithLp.toLp 2 ![1, -1] := rfl

/-- For any two-port matrix $M \in \mathbb{C}^{2 \times 2}$ with identical ports ($M_{00} = M_{11}$)
and reciprocal coupling ($M_{01} = M_{10}$), the in-phase feeding vector
$\mathbf{v}_{\mathrm{I}} = [1, 1]^{\mathrm{T}}$ is an eigenvector with eigenvalue
$M_{00} + M_{01}$. -/
theorem symmetricTwoPort_inPhase_eigenvector {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdiag : M 0 0 = M 1 1) (hoff : M 0 1 = M 1 0) :
    M *ᵥ WithLp.ofLp inPhasePortVector =
      (M 0 0 + M 0 1) • WithLp.ofLp inPhasePortVector := by
  ext i
  fin_cases i
  · simp [inPhasePortVector_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [inPhasePortVector_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hdiag, ← hoff,
      add_comm]

/-- For any two-port matrix $M \in \mathbb{C}^{2 \times 2}$ with identical ports ($M_{00} = M_{11}$)
and reciprocal coupling ($M_{01} = M_{10}$), the out-of-phase feeding vector
$\mathbf{v}_{\mathrm{O}} = [1, -1]^{\mathrm{T}}$ is an eigenvector with eigenvalue
$M_{00} - M_{01}$. -/
theorem symmetricTwoPort_outOfPhase_eigenvector {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdiag : M 0 0 = M 1 1) (hoff : M 0 1 = M 1 0) :
    M *ᵥ WithLp.ofLp outOfPhasePortVector =
      (M 0 0 - M 0 1) • WithLp.ofLp outOfPhasePortVector := by
  ext i
  fin_cases i
  · simp [outOfPhasePortVector_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [outOfPhasePortVector_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hdiag, ← hoff]
    ring

/-- For any symmetric reciprocal two-port antenna ($M_{00} = M_{11}$ and $M_{01} = M_{10}$ for
$\mathbf{g}_0, \mathbf{b}_0, \mathbf{g}_0', \mathbf{b}_0'$) fed in phase by
$\mathbf{v}_{\mathrm{I}} = [1, 1]^{\mathrm{T}}$ and tuned with single-element shunt capacitors or
inductors, $Q_{\Gamma^{\mathrm{t}}} = Q_{\mathrm{ZM}}$ (Section V, `sec:ExampleDipole2Port`). -/
theorem symmetricTwoPort_inPhase_tarcQFactor_eq_aaltoQFactor {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    {R₀ : Fin 2 → ℝ} (hR₀ : ∀ p, 0 < R₀ p)
    {g₀ b₀ g₀' b₀' : Matrix (Fin 2) (Fin 2) ℂ}
    {g b g' b' : ℝ} (hg : 0 < g)
    (hg₀_diag : g₀ 0 0 = g₀ 1 1) (hg₀_off : g₀ 0 1 = g₀ 1 0)
    (hg₀_ev : g₀ 0 0 + g₀ 0 1 = g)
    (hb₀_diag : b₀ 0 0 = b₀ 1 1) (hb₀_off : b₀ 0 1 = b₀ 1 0)
    (hb₀_ev : b₀ 0 0 + b₀ 0 1 = b)
    (hg₀'_diag : g₀' 0 0 = g₀' 1 1) (hg₀'_off : g₀' 0 1 = g₀' 1 0)
    (hg₀'_ev : g₀' 0 0 + g₀' 0 1 = g')
    (hb₀'_diag : b₀' 0 0 = b₀' 1 1) (hb₀'_off : b₀' 0 1 = b₀' 1 0)
    (hb₀'_ev : b₀' 0 0 + b₀' 0 1 = b')
    (hmatched : applyPortMatrix
      (reflectedWaveMatrix R₀
        (g₀ + Complex.I • b₀ +
          Complex.I • Matrix.diagonal fun _ =>
            (singleElementShuntSusceptance ω₀ b ω₀ : ℂ))) inPhasePortVector = 0) :
    let bL₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun _ => (singleElementShuntSusceptance ω₀ b ω₀ : ℂ)
    let bL' : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun _ => ((|b| / ω₀ : ℝ) : ℂ)
    let y := g₀ + Complex.I • b₀ + Complex.I • bL₀
    let y' := g₀' + Complex.I • b₀' + Complex.I • bL'
    tarcQFactor ω₀ R₀ y y' inPhasePortVector =
      aaltoQFactor ω₀ g₀ b₀ g₀' b₀' inPhasePortVector := by
  have hv : inPhasePortVector ≠ 0 := by
    intro h0
    have hcomp := congrFun (congrArg WithLp.ofLp h0) 0
    simp [inPhasePortVector_def] at hcomp
  exact tarcQFactor_eq_aaltoQFactor_of_eigenvector hω₀ hR₀ hg inPhasePortVector hv
    (hg₀_ev ▸ symmetricTwoPort_inPhase_eigenvector hg₀_diag hg₀_off)
    (hb₀_ev ▸ symmetricTwoPort_inPhase_eigenvector hb₀_diag hb₀_off)
    (hg₀'_ev ▸ symmetricTwoPort_inPhase_eigenvector hg₀'_diag hg₀'_off)
    (hb₀'_ev ▸ symmetricTwoPort_inPhase_eigenvector hb₀'_diag hb₀'_off)
    hmatched

/-- For any symmetric reciprocal two-port antenna ($M_{00} = M_{11}$ and $M_{01} = M_{10}$ for
$\mathbf{g}_0, \mathbf{b}_0, \mathbf{g}_0', \mathbf{b}_0'$) fed out of phase by
$\mathbf{v}_{\mathrm{O}} = [1, -1]^{\mathrm{T}}$ and tuned with single-element shunt capacitors
or inductors, $Q_{\Gamma^{\mathrm{t}}} = Q_{\mathrm{ZM}}$ (Section V, `sec:ExampleDipole2Port`). -/
theorem symmetricTwoPort_outOfPhase_tarcQFactor_eq_aaltoQFactor {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    {R₀ : Fin 2 → ℝ} (hR₀ : ∀ p, 0 < R₀ p)
    {g₀ b₀ g₀' b₀' : Matrix (Fin 2) (Fin 2) ℂ}
    {g b g' b' : ℝ} (hg : 0 < g)
    (hg₀_diag : g₀ 0 0 = g₀ 1 1) (hg₀_off : g₀ 0 1 = g₀ 1 0)
    (hg₀_ev : g₀ 0 0 - g₀ 0 1 = g)
    (hb₀_diag : b₀ 0 0 = b₀ 1 1) (hb₀_off : b₀ 0 1 = b₀ 1 0)
    (hb₀_ev : b₀ 0 0 - b₀ 0 1 = b)
    (hg₀'_diag : g₀' 0 0 = g₀' 1 1) (hg₀'_off : g₀' 0 1 = g₀' 1 0)
    (hg₀'_ev : g₀' 0 0 - g₀' 0 1 = g')
    (hb₀'_diag : b₀' 0 0 = b₀' 1 1) (hb₀'_off : b₀' 0 1 = b₀' 1 0)
    (hb₀'_ev : b₀' 0 0 - b₀' 0 1 = b')
    (hmatched : applyPortMatrix
      (reflectedWaveMatrix R₀
        (g₀ + Complex.I • b₀ +
          Complex.I • Matrix.diagonal fun _ =>
            (singleElementShuntSusceptance ω₀ b ω₀ : ℂ))) outOfPhasePortVector = 0) :
    let bL₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun _ => (singleElementShuntSusceptance ω₀ b ω₀ : ℂ)
    let bL' : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun _ => ((|b| / ω₀ : ℝ) : ℂ)
    let y := g₀ + Complex.I • b₀ + Complex.I • bL₀
    let y' := g₀' + Complex.I • b₀' + Complex.I • bL'
    tarcQFactor ω₀ R₀ y y' outOfPhasePortVector =
      aaltoQFactor ω₀ g₀ b₀ g₀' b₀' outOfPhasePortVector := by
  have hv : outOfPhasePortVector ≠ 0 := by
    intro h0
    have hcomp := congrFun (congrArg WithLp.ofLp h0) 0
    simp [outOfPhasePortVector_def] at hcomp
  exact tarcQFactor_eq_aaltoQFactor_of_eigenvector hω₀ hR₀ hg outOfPhasePortVector hv
    (hg₀_ev ▸ symmetricTwoPort_outOfPhase_eigenvector hg₀_diag hg₀_off)
    (hb₀_ev ▸ symmetricTwoPort_outOfPhase_eigenvector hb₀_diag hb₀_off)
    (hg₀'_ev ▸ symmetricTwoPort_outOfPhase_eigenvector hg₀'_diag hg₀'_off)
    (hb₀'_ev ▸ symmetricTwoPort_outOfPhase_eigenvector hb₀'_diag hb₀'_off)
    hmatched

/-- Triangle broadside feeding vector $\mathbf{v} = [1, 2, 3, 2, 1]^{\mathrm{T}}$ for the
five-dipole array (Section VI, `sec:ExampleDipole4Port`). -/
noncomputable def triangleFeeding5Port : EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 ![1, 2, 3, 2, 1]

theorem triangleFeeding5Port_def :
    triangleFeeding5Port = WithLp.toLp 2 ![1, 2, 3, 2, 1] := rfl

/-- Binomial broadside feeding vector $\mathbf{v} = [1, 4, 6, 4, 1]^{\mathrm{T}}$ for the
five-dipole array (Section VI, `sec:ExampleDipole4Port`). -/
noncomputable def binomialFeeding5Port : EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 ![1, 4, 6, 4, 1]

theorem binomialFeeding5Port_def :
    binomialFeeding5Port = WithLp.toLp 2 ![1, 4, 6, 4, 1] := rfl

/-- Dolph–Chebyshev ($-20\,\mathrm{dB}$ sidelobe) broadside feeding vector
$\mathbf{v} = [1, 1.61, 1.94, 1.61, 1]^{\mathrm{T}}$ for the five-dipole array
(Section VI, `sec:ExampleDipole4Port`). -/
noncomputable def dolphChebyshevFeeding5Port : EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 ![(1 : ℂ), ((1.61 : ℝ) : ℂ), ((1.94 : ℝ) : ℂ), ((1.61 : ℝ) : ℂ), (1 : ℂ)]

theorem dolphChebyshevFeeding5Port_def :
    dolphChebyshevFeeding5Port =
      WithLp.toLp 2 ![(1 : ℂ), ((1.61 : ℝ) : ℂ), ((1.94 : ℝ) : ℂ), ((1.61 : ℝ) : ℂ), (1 : ℂ)] :=
  rfl

/-- Concrete matched lossless multiport antenna system illustrating Section VI
(`sec:ExampleDipole4Port`): when the feeding vector $\mathbf{v}$ is not an eigenvector of the port
matrices, the multiport TARC Q-factor $Q_{\Gamma^{\mathrm{t}}}$ and the Luomaniemi et al. Q-factor
$Q_{\mathrm{ZM}}$ are generally unequal ($Q_{\Gamma^{\mathrm{t}}} \ne Q_{\mathrm{ZM}}$). -/
theorem exists_nonEigenvector_tarcQFactor_ne_aaltoQFactor :
    ∃ (ω₀ : ℝ) (R₀ : Fin 2 → ℝ) (g₀ b₀ g₀' b₀' : Matrix (Fin 2) (Fin 2) ℂ)
      (v : EuclideanSpace ℂ (Fin 2)),
      0 < ω₀ ∧ (∀ p, 0 < R₀ p) ∧ v ≠ 0 ∧
      g₀.IsHermitian ∧ b₀ = 0 ∧ g₀' = 0 ∧ b₀'.IsHermitian ∧
      0 < (hermQuadForm g₀ v).re ∧
      applyPortMatrix (reflectedWaveMatrix R₀ (g₀ + Complex.I • b₀)) v = 0 ∧
      tarcQFactor ω₀ R₀ (g₀ + Complex.I • b₀) (g₀' + Complex.I • b₀') v ≠
        aaltoQFactor ω₀ g₀ b₀ g₀' b₀' v := by
  let R₀ : Fin 2 → ℝ := ![1, 4]
  let g₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 1 / 4]
  let b₀ : Matrix (Fin 2) (Fin 2) ℂ := 0
  let g₀' : Matrix (Fin 2) (Fin 2) ℂ := 0
  let b₀' : Matrix (Fin 2) (Fin 2) ℂ := 1
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨1, R₀, g₀, b₀, g₀', b₀', v, by norm_num, ?_, ?_, ?_, rfl, rfl,
    Matrix.isHermitian_one, ?_, ?_, ?_⟩
  · intro p
    fin_cases p <;> simp [R₀]
  · intro h
    have h0 : WithLp.ofLp v 0 = 0 := by rw [h]; rfl
    simp [v] at h0
  · rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g₀]
  · simp [hermQuadForm_def, g₀, v, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    norm_num
  · ext i
    fin_cases i
    · simp [applyPortMatrix_def, reflectedWaveMatrix_def, diagInvSqrtMatrix_def,
        diagSqrtMatrix_def, R₀, g₀, b₀, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [applyPortMatrix_def, reflectedWaveMatrix_def, diagInvSqrtMatrix_def,
        diagSqrtMatrix_def, R₀, g₀, b₀, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h4]
      norm_num
  · have htarc : tarcQFactor 1 R₀ (g₀ + Complex.I • b₀) (g₀' + Complex.I • b₀') v = 1 := by
      rw [tarcQFactor_def]
      have hnum : ‖applyPortMatrix (diagSqrtMatrix R₀ * (g₀' + Complex.I • b₀')) v‖ =
          Real.sqrt 5 := by
        rw [applyPortMatrix_def, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, diagSqrtMatrix_def, R₀, g₀', b₀', v, Matrix.mulVec,
          dotProduct, h4]
        norm_num
      have hden : ‖applyPortMatrix (incidentWaveMatrix R₀ (g₀ + Complex.I • b₀)) v‖ =
          Real.sqrt 5 / 2 := by
        rw [applyPortMatrix_def, EuclideanSpace.norm_eq]
        have hsum : ∑ x : Fin 2,
            ‖((incidentWaveMatrix R₀ (g₀ + Complex.I • b₀)) *ᵥ WithLp.ofLp v) x‖ ^ 2 =
            5 / 4 := by
          simp [Fin.sum_univ_two, incidentWaveMatrix_def, diagInvSqrtMatrix_def,
            diagSqrtMatrix_def, R₀, g₀, b₀, v, Matrix.mulVec, dotProduct, h4]
          norm_num
        rw [hsum, Real.sqrt_div (by norm_num), h4]
      rw [hnum, hden]
      have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs5]
    have haalto : aaltoQFactor 1 g₀ b₀ g₀' b₀' v = 4 / 5 := by
      rw [aaltoQFactor_def]
      have hqg₀ : (hermQuadForm g₀ v).re = 5 / 4 := by
        simp [hermQuadForm_def, g₀, v, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
        norm_num
      have hqb₀ : hermQuadForm b₀ v = 0 := by
        simp [hermQuadForm_def, b₀]
      have hqg₀' : hermQuadForm g₀' v = 0 := by
        simp [hermQuadForm_def, g₀']
      have hqb₀' : hermQuadForm b₀' v = 2 := by
        simp [hermQuadForm_def, b₀', v, dotProduct]
        norm_num
      simp only [hqg₀, hqb₀, hqg₀', hqb₀']
      have hnorm : ‖Complex.I * ((2 : ℂ) + ((1 / 1 : ℝ) : ℂ) * ((‖(0 : ℂ)‖ : ℝ) : ℂ))‖ = 2 := by
        simp only [norm_zero, Complex.ofReal_zero, mul_zero, add_zero]
        rw [norm_mul, Complex.norm_I, one_mul]
        norm_num
      rw [zero_add, hnorm]
      norm_num
    rw [htarc, haalto]
    norm_num

/-! ### Analytical Derivative of the Port Admittance Matrix (Appendix A) -/

/-- Frequency derivative of the reduced port admittance matrix
$\mathbf{y}_0(\omega) = \mathbf{P}^{\mathrm{H}}\mathbf{D}^{\mathrm{H}}
\mathbf{Y}_0(\omega)\mathbf{D}\mathbf{P}$ in terms of $\partial\mathbf{Y}_0/\partial\omega$
(Appendix A, `eq:YmatDerivative1`):
$$\frac{\mathrm{d}\mathbf{y}_0}{\mathrm{d}\omega}(\omega_0) =
\mathbf{P}^{\mathrm{H}}\mathbf{D}^{\mathrm{H}}
\frac{\mathrm{d}\mathbf{Y}_0}{\mathrm{d}\omega}(\omega_0)\mathbf{D}\mathbf{P}.$$ -/
theorem hasDerivAt_portAdmittance_of_admittanceDeriv {N P : ℕ}
    {Y₀ : ℝ → Matrix (Fin N) (Fin N) ℂ} {Y₀' : Matrix (Fin N) (Fin N) ℂ} {ω₀ : ℝ}
    (hY₀ : HasMatrixDerivAt Y₀ Y₀' ω₀)
    (D : Matrix (Fin N) (Fin N) ℂ) (Pmat : Matrix (Fin N) (Fin P) ℂ) :
    HasMatrixDerivAt (fun ω => Pmatᴴ * Dᴴ * Y₀ ω * D * Pmat)
      (Pmatᴴ * Dᴴ * Y₀' * D * Pmat) ω₀ :=
  hasMatrixDerivAt_mul_const Pmat
    (hasMatrixDerivAt_mul_const D (hasMatrixDerivAt_const_mul (Pmatᴴ * Dᴴ) hY₀))

/-- Frequency derivative of the inverse MoM impedance matrix $\mathbf{Y}_0(\omega)$ satisfying
$\mathbf{Z}_0(\omega)\mathbf{Y}_0(\omega) = \mathbf{I}$ near $\omega_0$ and
$\mathbf{Y}_0(\omega_0)\mathbf{Z}_0(\omega_0) = \mathbf{I}$ (Appendix A, `sec:MatrixDerivatives`):
$$\frac{\mathrm{d}\mathbf{Y}_0}{\mathrm{d}\omega}(\omega_0) =
-\mathbf{Y}_0(\omega_0)\frac{\mathrm{d}\mathbf{Z}_0}{\mathrm{d}\omega}(\omega_0)
\mathbf{Y}_0(\omega_0).$$ -/
theorem hasDerivAt_admittance_inv_impedance {N : ℕ}
    {Z₀ Y₀ : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {Z₀' Y₀' : Matrix (Fin N) (Fin N) ℂ} {ω₀ : ℝ}
    (hZ₀ : HasMatrixDerivAt Z₀ Z₀' ω₀)
    (hY₀ : HasMatrixDerivAt Y₀ Y₀' ω₀)
    (hZY : ∀ᶠ ω in 𝓝 ω₀, Z₀ ω * Y₀ ω = 1)
    (hYZ₀ : Y₀ ω₀ * Z₀ ω₀ = 1) :
    Y₀' = -(Y₀ ω₀ * Z₀' * Y₀ ω₀) := by
  have hprod : HasMatrixDerivAt (fun ω => Z₀ ω * Y₀ ω) (Z₀' * Y₀ ω₀ + Z₀ ω₀ * Y₀') ω₀ :=
    hasMatrixDerivAt_mul hZ₀ hY₀
  have hconst1 : HasMatrixDerivAt (fun ω => Z₀ ω * Y₀ ω) 0 ω₀ := by
    intro i j
    have hij : (fun ω => (Z₀ ω * Y₀ ω) i j) =ᶠ[𝓝 ω₀]
        fun _ => (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
      filter_upwards [hZY] with ω hω
      exact congrFun (congrFun hω i) j
    exact (hasDerivAt_const ω₀ ((1 : Matrix (Fin N) (Fin N) ℂ) i j)).congr_of_eventuallyEq hij
  have hzero : Z₀' * Y₀ ω₀ + Z₀ ω₀ * Y₀' = 0 := hasMatrixDerivAt_unique hprod hconst1
  have hmul : Y₀ ω₀ * (Z₀' * Y₀ ω₀ + Z₀ ω₀ * Y₀') = Y₀ ω₀ * 0 :=
    congrArg (Y₀ ω₀ * ·) hzero
  rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc (Y₀ ω₀) (Z₀ ω₀) Y₀',
    hYZ₀, Matrix.one_mul, add_eq_zero_iff_neg_eq] at hmul
  simpa [Matrix.mul_assoc] using hmul.symm

/-- Analytical frequency derivative of the port admittance matrix
$\mathbf{y}_0(\omega) = \mathbf{P}^{\mathrm{H}}\mathbf{D}^{\mathrm{H}}
\mathbf{Y}_0(\omega)\mathbf{D}\mathbf{P}$ where $\mathbf{Z}_0(\omega)\mathbf{Y}_0(\omega)
= \mathbf{I}$ near $\omega_0$:
$$\frac{\mathrm{d}\mathbf{y}_0}{\mathrm{d}\omega}(\omega_0) =
-\mathbf{P}^{\mathrm{H}}\mathbf{D}^{\mathrm{H}}\mathbf{Y}_0(\omega_0)
\frac{\mathrm{d}\mathbf{Z}_0}{\mathrm{d}\omega}(\omega_0)\mathbf{Y}_0(\omega_0)
\mathbf{D}\mathbf{P}.$$ -/
theorem hasDerivAt_portAdmittance {N P : ℕ}
    {Z₀ Y₀ : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {Z₀' Y₀' : Matrix (Fin N) (Fin N) ℂ} {ω₀ : ℝ}
    (hZ₀ : HasMatrixDerivAt Z₀ Z₀' ω₀)
    (hY₀ : HasMatrixDerivAt Y₀ Y₀' ω₀)
    (hZY : ∀ᶠ ω in 𝓝 ω₀, Z₀ ω * Y₀ ω = 1)
    (hYZ₀ : Y₀ ω₀ * Z₀ ω₀ = 1)
    (D : Matrix (Fin N) (Fin N) ℂ) (Pmat : Matrix (Fin N) (Fin P) ℂ) :
    HasMatrixDerivAt (fun ω => Pmatᴴ * Dᴴ * Y₀ ω * D * Pmat)
      (-(Pmatᴴ * Dᴴ * (Y₀ ω₀ * Z₀' * Y₀ ω₀) * D * Pmat)) ω₀ := by
  have hY₀' := hasDerivAt_admittance_inv_impedance hZ₀ hY₀ hZY hYZ₀
  have h1 := hasDerivAt_portAdmittance_of_admittanceDeriv hY₀ D Pmat
  convert h1 using 1
  rw [hY₀']
  simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

end Papers.arxiv_2605_12564
