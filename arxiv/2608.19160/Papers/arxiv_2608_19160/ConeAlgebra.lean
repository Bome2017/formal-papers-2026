module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19160.EllipticRatio

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reduced Logarithmic Dynamics, Clock-Free Hierarchy, and Quadratic Cone Algebra

This module develops the exact algebraic reductions of the Jacobi-orbit proof of second-level
log-concavity of the Riemann theta kernel:

- Reduced logarithmic dynamics $G(L) = \log \Phi(L/4)$, $P = G'$, $P_j = G^{(j+1)}$, the closed
  autonomous $(a, R, \kappa)$ differential system, and the wedge sign theorems $P < 0$ and
  $P_1 < 0$.
- The clock variable $u = 1/L$, first-level quantity $H = u P - P_1$, clock defect
  $\delta = H / (-P_1)$, normalized invariants $(C, \alpha, \beta, \gamma)$, the exact quartic
  reduction $\mathcal{F}(\delta; L)$, and the clock-free rational representation of
  $(C, \alpha, \beta, \gamma)$ in terms of $(a, R, \kappa)$.
- The quadratic cone shear $\mathcal{F} = \delta \widetilde{\beta} - \alpha^2$, the normalized
  differential hierarchy for $(\delta, \alpha, \beta, C)$, and the exact cone-contact normal
  derivative formula $\mathcal{F}' / \omega = \delta (\gamma - \Gamma_C(\delta, q))$.
- The post-barrier fixed-$\delta$ partial derivative $\partial_L \mathcal{F} / \omega =
  -\mathsf{A}\delta^3 + \mathsf{B}\delta - \mathsf{D}$ and the cubic discriminant criterion.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology

/-! ### 1. Reduced Logarithmic Dynamics and the Closed $(a, R, \kappa)$ System -/

private lemma hasDerivAt_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (L : ℝ) :
    HasDerivAt f (deriv f L) L :=
  ((hf.differentiable (by simp)) L).hasDerivAt

private lemma hasDerivAt_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f (Set.Ioi 0))
    {L : ℝ} (hL : 0 < L) : HasDerivAt f (deriv f L) L :=
  ((hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hL)).hasDerivAt

private lemma one_sub_orbitA_sq_pos' (L : ℝ) : 0 < 1 - orbitA L ^ 2 := by
  have h := abs_lt.mp (orbitA_abs_lt_one L); nlinarith

private lemma orbitU_eq_R_mul (L : ℝ) : orbitU L = ellipticRatioR L * (1 - orbitA L ^ 2) := by
  rw [ellipticRatioR_def, div_mul_cancel₀ _ (one_sub_orbitA_sq_pos' L).ne']

private lemma ellipticRatioR_ge_rStar_all (L : ℝ) : rStar ≤ ellipticRatioR L := by
  rcases le_total 0 L with hL | hL
  · exact ellipticRatioR_ge_rStar hL
  · rw [← ellipticRatioR_neg]; exact ellipticRatioR_ge_rStar (neg_nonneg.mpr hL)

private lemma ellipticRatioR_gt_four_point_seven (L : ℝ) : (47 / 10 : ℝ) < ellipticRatioR L :=
  lt_of_lt_of_le rStar_gt_four_point_seven (ellipticRatioR_ge_rStar_all L)

private lemma ellipticRatioR_sub_three_halves_pos (L : ℝ) : 0 < ellipticRatioR L - 3 / 2 := by
  linarith [ellipticRatioR_gt_four_point_seven L]

private lemma two_mul_R_sub_three_pos (L : ℝ) : 0 < 2 * ellipticRatioR L - 3 := by
  linarith [ellipticRatioR_gt_four_point_seven L]

/-- Factored form of the Riemann theta kernel along the Jacobi orbit:
$$\Phi(L/4) = \frac{A(L)^{1/4}}{8 \pi^{1/4}} (1 - a(L)^2) \left(R(L) - \frac{3}{2}\right).$$ -/
theorem riemannThetaKernel_eq_factor (L : ℝ) :
    riemannThetaKernel (L / 4) =
      (orbitA_big L) ^ ((1 : ℝ) / 4) / (8 * Real.pi ^ ((1 : ℝ) / 4)) *
        (1 - orbitA L ^ 2) * (ellipticRatioR L - 3 / 2) := by
  rw [riemannThetaKernel_eq_AU, orbitU_eq_R_mul]; ring

/-- Logarithmic theta kernel $G(L) = \log \Phi(L/4)$. -/
noncomputable def logKernelG (L : ℝ) : ℝ := Real.log (riemannThetaKernel (L / 4))

/-- Definitional expansion of `logKernelG`. -/
theorem logKernelG_def (L : ℝ) : logKernelG L = Real.log (riemannThetaKernel (L / 4)) := by rfl

/-- First logarithmic derivative $P(L) = G'(L)$. -/
noncomputable def phaseP (L : ℝ) : ℝ := deriv logKernelG L

/-- Definitional expansion of `phaseP`. -/
theorem phaseP_def (L : ℝ) : phaseP L = deriv logKernelG L := by rfl

/-- Higher logarithmic derivatives $P_j(L) = G^{(j+1)}(L)$, with $P_0 = P$ and $P_1 = G''$. -/
noncomputable def phasePj (j : ℕ) (L : ℝ) : ℝ := iteratedDeriv (j + 1) logKernelG L

/-- Definitional expansion of `phasePj`. -/
theorem phasePj_def (j : ℕ) (L : ℝ) : phasePj j L = iteratedDeriv (j + 1) logKernelG L := by rfl

/-- At $j = 0$, `phasePj 0` coincides with `phaseP`. -/
@[simp]
theorem phasePj_zero (L : ℝ) : phasePj 0 L = phaseP L := by
  rw [phasePj_def, phaseP_def, zero_add, iteratedDeriv_one]

/-- `logKernelG` is smooth on $\mathbb{R}$. -/
theorem contDiff_logKernelG : ContDiff ℝ ⊤ logKernelG := by
  rw [show logKernelG = fun L ↦ Real.log (riemannThetaKernel (L / 4)) from funext logKernelG_def]
  exact (contDiff_riemannThetaKernel.comp (contDiff_id.div_const 4)).log fun L ↦
    riemannThetaKernel_ne_zero (L / 4)

/-- `phaseP` is smooth on $\mathbb{R}$. -/
theorem contDiff_phaseP : ContDiff ℝ ⊤ phaseP := by
  rw [show phaseP = deriv logKernelG from funext phaseP_def]
  exact contDiff_logKernelG.deriv'

/-- Each higher derivative `phasePj j` is smooth on $\mathbb{R}$. -/
theorem contDiff_phasePj (j : ℕ) : ContDiff ℝ ⊤ (phasePj j) := by
  induction j with
  | zero => rw [show phasePj 0 = phaseP from funext phasePj_zero]; exact contDiff_phaseP
  | succ j ih =>
    have hfun : phasePj (j + 1) = deriv (phasePj j) := funext fun L ↦ by
      rw [phasePj_def, iteratedDeriv_succ, show iteratedDeriv (j + 1) logKernelG = phasePj j from
        (funext (phasePj_def j)).symm]
    rw [hfun]; exact ih.deriv'

/-- Derivative recurrence $(P_j)'(L) = P_{j+1}(L)$. -/
theorem deriv_phasePj (j : ℕ) (L : ℝ) : deriv (phasePj j) L = phasePj (j + 1) L := by
  rw [phasePj_def (j + 1), iteratedDeriv_succ,
    show iteratedDeriv (j + 1) logKernelG = phasePj j from (funext (phasePj_def j)).symm]

/-- First equation of the autonomous $(a, R, \kappa)$ system:
$a'(L) = \frac{1}{2}(1 - a(L)^2)(R(L) - 1)$. -/
theorem deriv_orbitA_aRk (L : ℝ) :
    deriv orbitA L = (1 / 2) * (1 - orbitA L ^ 2) * (ellipticRatioR L - 1) := by
  rw [deriv_orbitA, orbitU_eq_R_mul]; ring

/-- Second equation of the autonomous $(a, R, \kappa)$ system:
$R'(L) = R(L) \kappa(L)$. -/
theorem deriv_ellipticRatioR_aRk (L : ℝ) :
    deriv ellipticRatioR L = ellipticRatioR L * orbitKappa L := by
  rw [orbitKappa_def, mul_div_cancel₀ _ (ellipticRatioR_pos L).ne']

private lemma orbitKappa_eq_add_two_chi (L : ℝ) :
    orbitKappa L = orbitA L * (ellipticRatioR L + 1) + 2 * orbitChi L := by
  have hdU := hasDerivAt_of_contDiff contDiff_orbitU L
  have hdDen := (hasDerivAt_const L (1 : ℝ)).fun_sub
    ((hasDerivAt_of_contDiff contDiff_orbitA L).fun_pow 2)
  have hderiv := (hdU.fun_div hdDen (one_sub_orbitA_sq_pos' L).ne').deriv
  rw [show (fun t ↦ orbitU t / (1 - orbitA t ^ 2)) = ellipticRatioR from
    (funext ellipticRatioR_def).symm] at hderiv
  rw [orbitKappa_def, hderiv, ellipticRatioR_def, deriv_orbitU, deriv_orbitA_aRk, orbitU_eq_R_mul]
  field_simp [(ellipticRatioR_pos L).ne', (one_sub_orbitA_sq_pos' L).ne']; ring

/-- Third equation of the autonomous $(a, R, \kappa)$ system:
$$\kappa'(L) = a(L)(R(L) + 1)\kappa(L) +
  \frac{1}{2}\bigl((1 - a(L)^2)R(L)^2 - 2(2 - a(L)^2)R(L) - (1 + a(L)^2)\bigr).$$ -/
theorem deriv_orbitKappa_aRk (L : ℝ) :
    deriv orbitKappa L =
      orbitA L * (ellipticRatioR L + 1) * orbitKappa L +
        (1 / 2) * ((1 - orbitA L ^ 2) * ellipticRatioR L ^ 2 -
          2 * (2 - orbitA L ^ 2) * ellipticRatioR L - (1 + orbitA L ^ 2)) := by
  have hderiv := (((hasDerivAt_of_contDiff contDiff_orbitA L).fun_mul
    ((hasDerivAt_of_contDiff contDiff_ellipticRatioR L).fun_add
      (hasDerivAt_const L (1 : ℝ)))).fun_add
    ((hasDerivAt_of_contDiff contDiff_orbitChi L).const_mul 2)).deriv
  rw [show (fun t ↦ orbitA t * (ellipticRatioR t + 1) + 2 * orbitChi t) = orbitKappa from
    (funext orbitKappa_eq_add_two_chi).symm] at hderiv
  have h2chi : 2 * orbitChi L = orbitKappa L - orbitA L * (ellipticRatioR L + 1) := by
    linarith [orbitKappa_eq_add_two_chi L]
  rw [hderiv, deriv_orbitA_aRk, deriv_ellipticRatioR_aRk, deriv_orbitChi, orbitU_eq_R_mul]
  linear_combination orbitA L * h2chi

/-- Expression for $P(L) = G'(L)$ in the autonomous coordinates $(a, R, \kappa)$:
$$P(L) = a(L)\left(\frac{5}{4} - R(L)\right) + \frac{R(L)\kappa(L)}{R(L) - 3/2}.$$ -/
theorem phaseP_eq_aRk (L : ℝ) :
    phaseP L =
      orbitA L * (5 / 4 - ellipticRatioR L) +
        ellipticRatioR L * orbitKappa L / (ellipticRatioR L - 3 / 2) := by
  have hlog : ∀ t : ℝ, logKernelG t =
      (1 / 4 : ℝ) * Real.log (orbitA_big t) - Real.log (8 * Real.pi ^ ((1 : ℝ) / 4)) +
        Real.log (1 - orbitA t ^ 2) + Real.log (ellipticRatioR t - 3 / 2) := fun t ↦ by
    have hA4 : 0 < (orbitA_big t) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (orbitA_big_pos t) _
    have hpi : 0 < 8 * Real.pi ^ ((1 : ℝ) / 4) := by positivity [Real.pi_pos]
    have h1a : 0 < 1 - orbitA t ^ 2 := one_sub_orbitA_sq_pos' t
    have hR3 : 0 < ellipticRatioR t - 3 / 2 := ellipticRatioR_sub_three_halves_pos t
    rw [logKernelG_def, riemannThetaKernel_eq_factor,
      Real.log_mul (mul_pos (div_pos hA4 hpi) h1a).ne' hR3.ne',
      Real.log_mul (div_pos hA4 hpi).ne' h1a.ne',
      Real.log_div hA4.ne' hpi.ne', Real.log_rpow (orbitA_big_pos t)]
  have hdA_big := ((hasDerivAt_of_contDiff contDiff_orbitA_big L).log
    (orbitA_big_pos L).ne').congr_deriv (orbitA_def L).symm
  have hd1a := ((hasDerivAt_const L (1 : ℝ)).fun_sub
    ((hasDerivAt_of_contDiff contDiff_orbitA L).fun_pow 2)).log (one_sub_orbitA_sq_pos' L).ne'
  have hdR3 := ((hasDerivAt_of_contDiff contDiff_ellipticRatioR L).fun_sub
    (hasDerivAt_const L (3 / 2 : ℝ))).log (ellipticRatioR_sub_three_halves_pos L).ne'
  have hdG := (((hdA_big.const_mul (1 / 4)).fun_sub
    (hasDerivAt_const L (Real.log (8 * Real.pi ^ ((1 : ℝ) / 4))))).fun_add hd1a).fun_add hdR3
  rw [phaseP_def, show logKernelG = _ from funext hlog, hdG.deriv, deriv_orbitA_aRk,
    deriv_ellipticRatioR_aRk]
  field_simp [(one_sub_orbitA_sq_pos' L).ne', (ellipticRatioR_sub_three_halves_pos L).ne']; ring

/-- Strict negativity of $P(L)$ along the positive Jacobi orbit: $P(L) < 0$ for all $L > 0$. -/
theorem phaseP_neg {L : ℝ} (hL : 0 < L) : phaseP L < 0 := by
  obtain ⟨hκ0, hκa, _, hRstar⟩ := invariant_wedge hL
  have ha : 0 < orbitA L := hκ0.trans hκa
  have hR : (47 / 10 : ℝ) < ellipticRatioR L := lt_of_lt_of_le rStar_gt_four_point_seven hRstar
  have hR3 : 0 < ellipticRatioR L - 3 / 2 := by linarith
  rw [phaseP_eq_aRk]
  have hfrac : ellipticRatioR L * orbitKappa L / (ellipticRatioR L - 3 / 2) <
      ellipticRatioR L * orbitA L / (ellipticRatioR L - 3 / 2) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hκa (by linarith)) hR3
  have hbound : orbitA L * (5 / 4 - ellipticRatioR L) +
      ellipticRatioR L * orbitA L / (ellipticRatioR L - 3 / 2) < 0 := by
    rw [show orbitA L * (5 / 4 - ellipticRatioR L) +
        ellipticRatioR L * orbitA L / (ellipticRatioR L - 3 / 2) =
      orbitA L * ((5 / 4 - ellipticRatioR L) * (ellipticRatioR L - 3 / 2) + ellipticRatioR L) /
        (ellipticRatioR L - 3 / 2) by
      rw [eq_div_iff hR3.ne', add_mul, div_mul_cancel₀ _ hR3.ne']; ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (by nlinarith)) hR3
  linarith

/-- Polynomial numerator $Q(a, R, \kappa)$ in the formula $P_1 = -Q / (8 (2R - 3)^2)$. -/
def phaseQ (a R κ : ℝ) : ℝ :=
  28 * R ^ 3 * a ^ 2 + 4 * R ^ 3 - 100 * R ^ 2 * a ^ 2 - 80 * R ^ 2 * a * κ + 84 * R ^ 2 +
    117 * R * a ^ 2 + 120 * R * a * κ + 48 * R * κ ^ 2 - 165 * R - 45 * a ^ 2 + 45

/-- Definitional expansion of `phaseQ`. -/
theorem phaseQ_def (a R κ : ℝ) :
    phaseQ a R κ =
      28 * R ^ 3 * a ^ 2 + 4 * R ^ 3 - 100 * R ^ 2 * a ^ 2 - 80 * R ^ 2 * a * κ + 84 * R ^ 2 +
        117 * R * a ^ 2 + 120 * R * a * κ + 48 * R * κ ^ 2 - 165 * R - 45 * a ^ 2 + 45 := by rfl

/-- Exact formula for $P_1(L) = G''(L)$:
$$P_1(L) = -\frac{Q(a(L), R(L), \kappa(L))}{8 (2 R(L) - 3)^2}.$$ -/
theorem phaseP1_eq_neg_Q_div (L : ℝ) :
    phasePj 1 L =
      -phaseQ (orbitA L) (ellipticRatioR L) (orbitKappa L) /
        (8 * (2 * ellipticRatioR L - 3) ^ 2) := by
  have hdA := hasDerivAt_of_contDiff contDiff_orbitA L
  have hdR := hasDerivAt_of_contDiff contDiff_ellipticRatioR L
  have hdK := hasDerivAt_of_contDiff contDiff_orbitKappa L
  have hdP := (hdA.fun_mul ((hasDerivAt_const L (5 / 4 : ℝ)).fun_sub hdR)).fun_add
    ((hdR.fun_mul hdK).fun_div (hdR.fun_sub (hasDerivAt_const L (3 / 2 : ℝ)))
      (ellipticRatioR_sub_three_halves_pos L).ne')
  rw [← deriv_phasePj 0, show phasePj 0 = phaseP from funext phasePj_zero,
    show phaseP = fun t ↦ orbitA t * (5 / 4 - ellipticRatioR t) +
      ellipticRatioR t * orbitKappa t / (ellipticRatioR t - 3 / 2) from funext phaseP_eq_aRk,
    hdP.deriv, deriv_orbitA_aRk, deriv_ellipticRatioR_aRk, deriv_orbitKappa_aRk, phaseQ_def]
  field_simp [(ellipticRatioR_sub_three_halves_pos L).ne', (two_mul_R_sub_three_pos L).ne']; ring

/-- Positivity of $Q(a, R, \kappa)$ throughout the invariant wedge
$0 < \kappa < a < 1$ and $R > 47/10$. -/
theorem phaseQ_pos_of_wedge {a R κ : ℝ} (hκ0 : 0 < κ) (hκa : κ < a) (ha1 : a < 1)
    (hR : 47 / 10 < R) : 0 < phaseQ a R κ := by
  have ha0 : 0 < a := hκ0.trans hκa
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have hC0 : 0 < 4 * R ^ 3 + 84 * R ^ 2 - 165 * R + 45 := by nlinarith
  have hC01 : 0 < 8 * R * ((2 * R - 3) ^ 2 + 6) := by positivity
  have hdiff : 0 < (a - κ) * (8 * R * (10 * R * a - 21 * a - 6 * κ)) := by
    have h1 : 0 < a - κ := sub_pos.mpr hκa
    have h2 : 0 < 10 * R * a - 21 * a - 6 * κ := by nlinarith
    positivity
  have hdecomp : phaseQ a R κ =
      (1 - a ^ 2) * (4 * R ^ 3 + 84 * R ^ 2 - 165 * R + 45) +
        a ^ 2 * (8 * R * ((2 * R - 3) ^ 2 + 6)) +
        (a - κ) * (8 * R * (10 * R * a - 21 * a - 6 * κ)) := by
    rw [phaseQ_def]; ring
  rw [hdecomp]
  have t1 : 0 < (1 - a ^ 2) * (4 * R ^ 3 + 84 * R ^ 2 - 165 * R + 45) := mul_pos h1a hC0
  have t2 : 0 < a ^ 2 * (8 * R * ((2 * R - 3) ^ 2 + 6)) := mul_pos (sq_pos_of_pos ha0) hC01
  linarith

/-- Strict negativity of $P_1(L) = G''(L)$ along the positive Jacobi orbit: $P_1(L) < 0$ for all
$L > 0$. -/
theorem phaseP1_neg {L : ℝ} (hL : 0 < L) : phasePj 1 L < 0 := by
  obtain ⟨hκ0, hκa, ha1, hRstar⟩ := invariant_wedge hL
  have hQ := phaseQ_pos_of_wedge hκ0 hκa ha1 (lt_of_lt_of_le rStar_gt_four_point_seven hRstar)
  rw [phaseP1_eq_neg_Q_div]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hQ)
    (mul_pos (by norm_num) (sq_pos_of_pos (two_mul_R_sub_three_pos L)))

/-! ### 2. Clock Defect, Normalized Hierarchy, and Quartic Reduction -/

/-- The explicit clock variable $u(L) = 1 / L$. -/
noncomputable def clockU (L : ℝ) : ℝ := 1 / L

/-- Definitional expansion of `clockU`. -/
theorem clockU_def (L : ℝ) : clockU L = 1 / L := by rfl

/-- First-level concavity quantity in phase-space variables: $H(L) = u(L) P(L) - P_1(L)$. -/
noncomputable def firstLevelH (L : ℝ) : ℝ := clockU L * phaseP L - phasePj 1 L

/-- Definitional expansion of `firstLevelH`. -/
theorem firstLevelH_def (L : ℝ) : firstLevelH L = clockU L * phaseP L - phasePj 1 L := by rfl

/-- Smoothness of `firstLevelH` on $(0, \infty)$. -/
theorem contDiffOn_firstLevelH : ContDiffOn ℝ ⊤ firstLevelH (Set.Ioi 0) := by
  rw [show firstLevelH = fun t ↦ (1 / t) * phaseP t - phasePj 1 t from
    funext fun t ↦ by rw [firstLevelH_def, clockU_def]]
  exact ((contDiffOn_const.div contDiffOn_id fun t ht ↦ (Set.mem_Ioi.mp ht).ne').mul
    contDiff_phaseP.contDiffOn).sub (contDiff_phasePj 1).contDiffOn

private lemma logNegDerivA0_eq_neg_four_phaseP (L : ℝ) :
    logNegDerivA0 (L / 4) = -4 * phaseP L := by
  have hd_log : HasDerivAt (fun x ↦ Real.log (riemannThetaKernel x))
      (-logNegDerivA0 (L / 4)) (L / 4) := by
    have h := (hasDerivAt_of_contDiff contDiff_riemannThetaKernel (L / 4)).log
      (riemannThetaKernel_ne_zero (L / 4))
    have heq : deriv (fun x ↦ Real.log (riemannThetaKernel x)) (L / 4) =
        -logNegDerivA0 (L / 4) := by rw [logNegDerivA0_def]; ring
    exact h.congr_deriv (by rw [← h.deriv, heq])
  have hlin : HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4) L := by
    simpa using (hasDerivAt_id L).div_const 4
  have hcomp : HasDerivAt logKernelG (-logNegDerivA0 (L / 4) * (1 / 4)) L := by
    rw [show logKernelG = (fun x ↦ Real.log (riemannThetaKernel x)) ∘ (fun t ↦ t / 4) from
      funext logKernelG_def]
    exact hd_log.comp L hlin
  have hP := hcomp.deriv; rw [← phaseP_def] at hP; linarith

/-- Relation between $B_0(L/4)$ and $H(L)$ for $L > 0$: $B_0(L/4) = 4 L H(L)$. -/
theorem firstLevelB0_eq_four_mul_L_mul_H {L : ℝ} (hL : 0 < L) :
    firstLevelB0 (L / 4) = 4 * L * firstLevelH L := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4) L := by
    simpa using (hasDerivAt_id L).div_const 4
  have hcomp1 := (hasDerivAt_of_contDiff contDiff_logNegDerivA0 (L / 4)).comp L hlin
  have hcomp2 : HasDerivAt (fun t ↦ logNegDerivA0 (t / 4)) (-4 * phasePj 1 L) L := by
    rw [show (fun t ↦ logNegDerivA0 (t / 4)) = fun t ↦ -4 * phaseP t from
      funext logNegDerivA0_eq_neg_four_phaseP]
    have hP1 : deriv phaseP L = phasePj 1 L := by
      rw [← deriv_phasePj 0]; congr 1; exact (funext phasePj_zero).symm
    exact ((hasDerivAt_of_contDiff contDiff_phaseP L).const_mul (-4)).congr_deriv (by rw [hP1])
  have hdA0 : deriv logNegDerivA0 (L / 4) = -16 * phasePj 1 L := by
    linarith [hcomp1.unique hcomp2]
  rw [firstLevelB0_def, hdA0, logNegDerivA0_eq_neg_four_phaseP, firstLevelH_def, clockU_def]
  field_simp [hL.ne']; ring

/-- Clock defect $\delta(L) = H(L) / (-P_1(L))$. -/
noncomputable def clockDefectDelta (L : ℝ) : ℝ := firstLevelH L / (-phasePj 1 L)

/-- Definitional expansion of `clockDefectDelta`. -/
theorem clockDefectDelta_def (L : ℝ) :
    clockDefectDelta L = firstLevelH L / (-phasePj 1 L) := by rfl

/-- Alternative form $\delta(L) = 1 - u(L) P(L) / P_1(L)$ for $L > 0$. -/
theorem clockDefectDelta_eq_one_sub {L : ℝ} (hL : 0 < L) :
    clockDefectDelta L = 1 - clockU L * phaseP L / phasePj 1 L := by
  rw [clockDefectDelta_def, firstLevelH_def]; field_simp [(phaseP1_neg hL).ne]; ring

/-- For $L > 0$ with $H(L) > 0$, the clock defect lies in $(0, 1)$. -/
theorem clockDefectDelta_mem_Ioo {L : ℝ} (hL : 0 < L) (hH : 0 < firstLevelH L) :
    clockDefectDelta L ∈ Set.Ioo 0 1 := by
  have hP := phaseP_neg hL
  have hP1 := phaseP1_neg hL
  refine ⟨by rw [clockDefectDelta_def]; exact div_pos hH (neg_pos.mpr hP1), ?_⟩
  rw [clockDefectDelta_eq_one_sub hL]
  have hu : 0 < clockU L := by rw [clockU_def]; positivity
  have hfrac : 0 < clockU L * phaseP L / phasePj 1 L :=
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hu hP) hP1
  linarith

/-- Normalized invariant $C(L) = -P(L)^2 / P_1(L)$. -/
noncomputable def normC (L : ℝ) : ℝ := -(phaseP L) ^ 2 / phasePj 1 L

/-- Definitional expansion of `normC`. -/
theorem normC_def (L : ℝ) : normC L = -(phaseP L) ^ 2 / phasePj 1 L := by rfl

/-- Normalized invariant $\alpha(L) = P(L) P_2(L) / P_1(L)^2$. -/
noncomputable def normAlpha (L : ℝ) : ℝ := phaseP L * phasePj 2 L / (phasePj 1 L) ^ 2

/-- Definitional expansion of `normAlpha`. -/
theorem normAlpha_def (L : ℝ) : normAlpha L = phaseP L * phasePj 2 L / (phasePj 1 L) ^ 2 := by rfl

/-- Normalized invariant $\beta(L) = P(L)^2 P_3(L) / P_1(L)^3$. -/
noncomputable def normBeta (L : ℝ) : ℝ := (phaseP L) ^ 2 * phasePj 3 L / (phasePj 1 L) ^ 3

/-- Definitional expansion of `normBeta`. -/
theorem normBeta_def (L : ℝ) : normBeta L = (phaseP L) ^ 2 * phasePj 3 L / (phasePj 1 L) ^ 3 := by
  rfl

/-- Normalized invariant $\gamma(L) = P(L)^3 P_4(L) / P_1(L)^4$. -/
noncomputable def normGamma (L : ℝ) : ℝ := (phaseP L) ^ 3 * phasePj 4 L / (phasePj 1 L) ^ 4

/-- Definitional expansion of `normGamma`. -/
theorem normGamma_def (L : ℝ) : normGamma L = (phaseP L) ^ 3 * phasePj 4 L / (phasePj 1 L) ^ 4 := by
  rfl

/-- Strict positivity of $C(L)$ for $L > 0$. -/
theorem normC_pos {L : ℝ} (hL : 0 < L) : 0 < normC L := by
  rw [normC_def]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (sq_pos_of_neg (phaseP_neg hL))) (phaseP1_neg hL)

/-- Normalized quartic functional
$$\mathcal{F}(\delta; L) = 6 \delta^2 (1 - \delta)^2 - 2 C(L) \delta^3 +
  \beta(L) \delta - \alpha(L)^2.$$ -/
noncomputable def quarticF (δ L : ℝ) : ℝ :=
  6 * δ ^ 2 * (1 - δ) ^ 2 - 2 * normC L * δ ^ 3 + normBeta L * δ - normAlpha L ^ 2

/-- Definitional expansion of `quarticF`. -/
theorem quarticF_def (δ L : ℝ) :
    quarticF δ L =
      6 * δ ^ 2 * (1 - δ) ^ 2 - 2 * normC L * δ ^ 3 + normBeta L * δ - normAlpha L ^ 2 := by rfl

private lemma hasDerivAt_clockU {L : ℝ} (hL : 0 < L) :
    HasDerivAt clockU (-clockU L ^ 2) L := by
  rw [show clockU = fun t ↦ (1 : ℝ) / t from funext clockU_def]
  refine ((hasDerivAt_const L (1 : ℝ)).fun_div (hasDerivAt_id L) hL.ne').congr_deriv ?_
  dsimp only [id]; field_simp [hL.ne']; ring

private lemma hasDerivAt_phasePj (j : ℕ) (L : ℝ) :
    HasDerivAt (phasePj j) (phasePj (j + 1) L) L := by
  rw [← deriv_phasePj j L]; exact hasDerivAt_of_contDiff (contDiff_phasePj j) L

private lemma hasDerivAt_phaseP (L : ℝ) : HasDerivAt phaseP (phasePj 1 L) L := by
  rw [show phaseP = phasePj 0 from (funext phasePj_zero).symm]; exact hasDerivAt_phasePj 0 L

private lemma hasDerivAt_firstLevelH {L : ℝ} (hL : 0 < L) :
    HasDerivAt firstLevelH (-clockU L * firstLevelH L - phasePj 2 L) L := by
  rw [show firstLevelH = fun t ↦ clockU t * phaseP t - phasePj 1 t from funext firstLevelH_def]
  refine (((hasDerivAt_clockU hL).fun_mul (hasDerivAt_phaseP L)).fun_sub
    (hasDerivAt_phasePj 1 L)).congr_deriv ?_
  dsimp only; ring

/-- First derivative of $H(L)$ for $L > 0$: $H'(L) = -u(L) H(L) - P_2(L)$. -/
theorem deriv_firstLevelH {L : ℝ} (hL : 0 < L) :
    deriv firstLevelH L = -clockU L * firstLevelH L - phasePj 2 L :=
  (hasDerivAt_firstLevelH hL).deriv

/-- Second derivative of $H(L)$ for $L > 0$:
$H''(L) = 2 u(L)^2 H(L) + u(L) P_2(L) - P_3(L)$. -/
theorem deriv2_firstLevelH {L : ℝ} (hL : 0 < L) :
    deriv (deriv firstLevelH) L =
      2 * clockU L ^ 2 * firstLevelH L + clockU L * phasePj 2 L - phasePj 3 L := by
  have heq : deriv firstLevelH =ᶠ[𝓝 L] fun t ↦ -clockU t * firstLevelH t - phasePj 2 t := by
    filter_upwards [isOpen_Ioi.mem_nhds hL] with t ht; exact deriv_firstLevelH ht
  have hd := ((hasDerivAt_clockU hL).fun_neg.fun_mul (hasDerivAt_firstLevelH hL)).fun_sub
    (hasDerivAt_phasePj 2 L)
  rw [heq.deriv_eq, hd.deriv]; ring

/-- Exact algebraic reduction expressing $\mathcal{G}(L/4)$ in terms of the quartic
$\mathcal{F}(\delta(L); L)$ for $L > 0$ and $H(L) > 0$. -/
theorem proofIG_eq_neg_quarticF {L : ℝ} (hL : 0 < L) (hH : 0 < firstLevelH L) :
    proofIG (L / 4) =
      -(L ^ 2 * (phasePj 1 L) ^ 4 / (firstLevelH L ^ 2 * phaseP L ^ 2)) *
        quarticF (clockDefectDelta L) L := by
  have hP := phaseP_neg hL
  have hP1 := phaseP1_neg hL
  have hB_pos : 0 < firstLevelB0 (L / 4) := by
    rw [firstLevelB0_eq_four_mul_L_mul_H hL]; positivity
  have hH_cont : ContinuousAt firstLevelH L :=
    contDiffOn_firstLevelH.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hL)
  have hnhds : ∀ᶠ t in 𝓝 L, 0 < t ∧ 0 < firstLevelH t :=
    (isOpen_Ioi.eventually_mem hL).and (hH_cont.eventually (isOpen_Ioi.mem_nhds hH))
  let g : ℝ → ℝ := fun x ↦ Real.log (firstLevelB0 x)
  have hg_cd : ContDiffAt ℝ ⊤ g (L / 4) :=
    (Real.contDiffAt_log.mpr hB_pos.ne').comp (L / 4) contDiff_firstLevelB0.contDiffAt
  have hg_eq : (fun t ↦ g (t / 4)) =ᶠ[𝓝 L]
      fun t ↦ Real.log 4 + Real.log t + Real.log (firstLevelH t) := by
    filter_upwards [hnhds] with t ⟨ht, hHt⟩
    dsimp [g]
    rw [firstLevelB0_eq_four_mul_L_mul_H ht,
      Real.log_mul (by positivity) hHt.ne', Real.log_mul (by norm_num) ht.ne']
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) t := fun t ↦ by
    simpa using (hasDerivAt_id t).div_const 4
  have hg1_eq : (fun t ↦ (1 / 4 : ℝ) * deriv g (t / 4)) =ᶠ[𝓝 L]
      fun t ↦ 1 / t + deriv firstLevelH t / firstLevelH t := by
    have hnhds_g : ∀ᶠ t in 𝓝 L, DifferentiableAt ℝ g (t / 4) :=
      (continuous_id.div_const 4).continuousAt.eventually
        ((hg_cd.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt (by simp))
    filter_upwards [hg_eq.eventuallyEq_nhds, hnhds, hnhds_g] with t ht_eq ⟨ht, hHt⟩ hg_diff
    have hd1 : HasDerivAt (fun s ↦ g (s / 4)) ((1 / 4 : ℝ) * deriv g (t / 4)) t := by
      have h := hg_diff.hasDerivAt.comp t (hlin t); exact h.congr_deriv (mul_comm _ _)
    have hd2 := ((hasDerivAt_const t (Real.log 4)).fun_add (Real.hasDerivAt_log ht.ne')).fun_add
      ((hasDerivAt_of_contDiffOn contDiffOn_firstLevelH ht).log hHt.ne')
    have heq := (hd1.congr_of_eventuallyEq ht_eq.symm).unique hd2
    rw [heq]; field_simp [ht.ne', hHt.ne']; ring
  have hg1_val : deriv g (L / 4) = 4 * (1 / L + deriv firstLevelH L / firstLevelH L) := by
    linarith [hg1_eq.eq_of_nhds]
  have hg2_val : deriv (deriv g) (L / 4) =
      16 * (-1 / L ^ 2 + (deriv (deriv firstLevelH) L * firstLevelH L -
        deriv firstLevelH L ^ 2) / firstLevelH L ^ 2) := by
    have hdg_diff : DifferentiableAt ℝ (deriv g) (L / 4) := by
      obtain ⟨s, hs, hcd⟩ := hg_cd.contDiffOn (m := ⊤) (by simp) (by simp)
      obtain ⟨u, hu_sub, hu_open, hxu⟩ := mem_nhds_iff.mp hs
      have h1 : ContDiffOn ℝ ⊤ (deriv g) u := (hcd.mono hu_sub).deriv_of_isOpen hu_open (by simp)
      exact (h1.differentiableOn (by simp)).differentiableAt (hu_open.mem_nhds hxu)
    have hd1 := (HasDerivAt.comp L hdg_diff.hasDerivAt (hlin L)).const_mul (1 / 4)
    have hH1_cd : ContDiffOn ℝ ⊤ (deriv firstLevelH) (Set.Ioi 0) :=
      contDiffOn_firstLevelH.deriv_of_isOpen isOpen_Ioi (by simp)
    have hd2 := ((hasDerivAt_const L (1 : ℝ)).fun_div (hasDerivAt_id L) hL.ne').fun_add
      ((hasDerivAt_of_contDiffOn hH1_cd hL).fun_div
        (hasDerivAt_of_contDiffOn contDiffOn_firstLevelH hL) hH.ne')
    have heq := (hd1.congr_of_eventuallyEq hg1_eq.symm).unique hd2
    dsimp only [id] at heq; field_simp [hL.ne', hH.ne'] at heq ⊢; linarith
  rw [proofIG_def, firstLevelB0_eq_four_mul_L_mul_H hL]
  change 2 * (L / 4) * (4 * L * firstLevelH L) - (L / 4) ^ 2 * deriv (deriv g) (L / 4) +
      (L / 4) * deriv g (L / 4) - 6 = _
  rw [hg1_val, hg2_val, deriv_firstLevelH hL, deriv2_firstLevelH hL, quarticF_def,
    clockDefectDelta_def, normC_def, normAlpha_def, normBeta_def, clockU_def]
  have hH_rel : firstLevelH L = 1 / L * phaseP L - phasePj 1 L := by
    rw [firstLevelH_def, clockU_def]
  field_simp [hL.ne', hH.ne', hP.ne, hP1.ne]
  rw [hH_rel]; field_simp [hL.ne']; ring

/-- Exact equivalence between second-level log-concavity at $t = (L/4)^2$ and negativity of
$\mathcal{F}(\delta(L); L)$ for $L > 0$ with $H(L) > 0$. -/
theorem deriv_deriv_log_laguerreF_neg_iff_quarticF_neg {L : ℝ} (hL : 0 < L)
    (hH : 0 < firstLevelH L) :
    deriv (deriv (fun t ↦ Real.log (laguerreF t))) ((L / 4) ^ 2) < 0 ↔
      quarticF (clockDefectDelta L) L < 0 := by
  have hB : 0 < firstLevelB0 (L / 4) := by
    rw [firstLevelB0_eq_four_mul_L_mul_H hL]; positivity
  rw [deriv_deriv_log_laguerreF_eq_proofIG (by positivity : (0 : ℝ) < L / 4) hB,
    proofIG_eq_neg_quarticF hL hH]
  have hfac : 0 < (L ^ 2 * (phasePj 1 L) ^ 4 / (firstLevelH L ^ 2 * phaseP L ^ 2)) /
      (4 * (L / 4) ^ 4) := by
    have hP2 : 0 < phaseP L ^ 2 := sq_pos_of_neg (phaseP_neg hL)
    have hP14 : 0 < (phasePj 1 L) ^ 4 := by
      rw [show (phasePj 1 L) ^ 4 = ((phasePj 1 L) ^ 2) ^ 2 by ring]
      exact sq_pos_of_pos (sq_pos_of_neg (phaseP1_neg hL))
    positivity
  rw [show -(-(L ^ 2 * (phasePj 1 L) ^ 4 / (firstLevelH L ^ 2 * phaseP L ^ 2)) *
        quarticF (clockDefectDelta L) L) / (4 * (L / 4) ^ 4) =
      ((L ^ 2 * (phasePj 1 L) ^ 4 / (firstLevelH L ^ 2 * phaseP L ^ 2)) /
        (4 * (L / 4) ^ 4)) * quarticF (clockDefectDelta L) L by ring]
  constructor <;> intro h <;> nlinarith

/-! ### 3. Clock-Free Hierarchy via Symbolic Autonomous Differentiation -/

private noncomputable def jacobiPolyA' : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X 0 ^ 2) * (MvPolynomial.X 1 - 1)

private noncomputable def jacobiPolyR' : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 1 * MvPolynomial.X 2

private noncomputable def jacobiPolyK' : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) * MvPolynomial.X 2 +
    MvPolynomial.C (1 / 2 : ℝ) *
      ((1 - MvPolynomial.X 0 ^ 2) * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C 2 * (MvPolynomial.C 2 - MvPolynomial.X 0 ^ 2) * MvPolynomial.X 1 -
        (1 + MvPolynomial.X 0 ^ 2))

private noncomputable def jacobiPolyDeriv (p : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  jacobiPolyA' * MvPolynomial.pderiv 0 p + jacobiPolyR' * MvPolynomial.pderiv 1 p +
    jacobiPolyK' * MvPolynomial.pderiv 2 p

private noncomputable def phasePjPoly : ℕ → MvPolynomial (Fin 3) ℝ
  | 0 =>
    (MvPolynomial.C (5 / 4 : ℝ) - MvPolynomial.X 1) * MvPolynomial.X 0 *
      (MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C 3) +
      MvPolynomial.C 2 * MvPolynomial.X 1 * MvPolynomial.X 2
  | j + 1 =>
    (MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C 3) * jacobiPolyDeriv (phasePjPoly j) -
      MvPolynomial.C (2 * ((j + 1 : ℕ) : ℝ)) * jacobiPolyR' * phasePjPoly j

private noncomputable def orbitVec (L : ℝ) : Fin 3 → ℝ :=
  ![orbitA L, ellipticRatioR L, orbitKappa L]

private lemma hasDerivAt_orbitVec (i : Fin 3) (L : ℝ) :
    HasDerivAt (fun t ↦ orbitVec t i)
      (MvPolynomial.eval (orbitVec L) (![jacobiPolyA', jacobiPolyR', jacobiPolyK'] i)) L := by
  fin_cases i
  · exact (hasDerivAt_of_contDiff contDiff_orbitA L).congr_deriv
      (by rw [deriv_orbitA_aRk]; simp [jacobiPolyA', orbitVec])
  · exact (hasDerivAt_of_contDiff contDiff_ellipticRatioR L).congr_deriv
      (by rw [deriv_ellipticRatioR_aRk]; simp [jacobiPolyR', orbitVec])
  · exact (hasDerivAt_of_contDiff contDiff_orbitKappa L).congr_deriv
      (by rw [deriv_orbitKappa_aRk]; simp [jacobiPolyK', orbitVec])

private lemma hasDerivAt_eval_orbitVec (p : MvPolynomial (Fin 3) ℝ) (L : ℝ) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (orbitVec t) p)
      (MvPolynomial.eval (orbitVec L) (jacobiPolyDeriv p)) L := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show jacobiPolyDeriv (MvPolynomial.C c) = 0 by simp [jacobiPolyDeriv], map_zero]
    simpa using hasDerivAt_const L c
  | add p q ihp ihq =>
    rw [show (fun t ↦ MvPolynomial.eval (orbitVec t) (p + q)) =
      fun t ↦ MvPolynomial.eval (orbitVec t) p + MvPolynomial.eval (orbitVec t) q from
        funext fun t ↦ map_add _ p q]
    exact (ihp.fun_add ihq).congr_deriv (by simp only [jacobiPolyDeriv, map_add, map_mul]; ring)
  | mul_X p i ihp =>
    rw [show (fun t ↦ MvPolynomial.eval (orbitVec t) (p * MvPolynomial.X i)) =
      fun t ↦ MvPolynomial.eval (orbitVec t) p * orbitVec t i from funext fun t ↦ by simp]
    refine (ihp.fun_mul (hasDerivAt_orbitVec i L)).congr_deriv ?_
    fin_cases i <;> simp [jacobiPolyDeriv, MvPolynomial.pderiv_X, orbitVec] <;> ring

/-- Explicit rational representation of $P_j = \mathcal{D}^j P$ as a function of the autonomous
Jacobi state $(a, R, \kappa)$ alone. -/
noncomputable def phasePjRat (j : ℕ) (a R κ : ℝ) : ℝ :=
  MvPolynomial.eval ![a, R, κ] (phasePjPoly j) / (2 * R - 3) ^ (j + 1)

/-- Explicit formula for `phasePjRat 0` in $(a, R, \kappa)$ coordinates whenever $2R - 3 \ne 0$. -/
theorem phasePjRat_zero {a R κ : ℝ} (hR : 2 * R - 3 ≠ 0) :
    phasePjRat 0 a R κ = a * (5 / 4 - R) + R * κ / (R - 3 / 2) := by
  rw [phasePjRat]
  simp only [phasePjPoly, map_add, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show R - 3 / 2 = (2 * R - 3) / 2 by ring, zero_add, pow_one, div_div_eq_mul_div,
    div_eq_iff hR, add_mul, div_mul_cancel₀ _ hR]
  ring

/-- Along the Jacobi orbit, every derivative $P_j(L)$ agrees with the autonomous rational function
`phasePjRat j (orbitA L) (ellipticRatioR L) (orbitKappa L)`. -/
theorem phasePj_eq_rat (j : ℕ) (L : ℝ) :
    phasePj j L = phasePjRat j (orbitA L) (ellipticRatioR L) (orbitKappa L) := by
  induction j generalizing L with
  | zero =>
    rw [phasePj_zero, phaseP_eq_aRk, phasePjRat_zero (two_mul_R_sub_three_pos L).ne']
  | succ j ih =>
    rw [← deriv_phasePj j L, show phasePj j =
        fun t ↦ MvPolynomial.eval (orbitVec t) (phasePjPoly j) /
          (2 * ellipticRatioR t - 3) ^ (j + 1) from funext ih]
    have hdNum := hasDerivAt_eval_orbitVec (phasePjPoly j) L
    have hdR : HasDerivAt ellipticRatioR (ellipticRatioR L * orbitKappa L) L := by
      rw [← deriv_ellipticRatioR_aRk]; exact hasDerivAt_of_contDiff contDiff_ellipticRatioR L
    have hdDen := ((hdR.const_mul 2).fun_sub (hasDerivAt_const L (3 : ℝ))).fun_pow (j + 1)
    have h23 : 2 * ellipticRatioR L - 3 ≠ 0 := (two_mul_R_sub_three_pos L).ne'
    rw [(hdNum.fun_div hdDen (pow_ne_zero (j + 1) h23)).deriv, phasePjRat]
    change _ = MvPolynomial.eval (orbitVec L) (phasePjPoly (j + 1)) /
      (2 * ellipticRatioR L - 3) ^ (j + 2)
    simp only [phasePjPoly, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      jacobiPolyR', orbitVec, Matrix.cons_val_one, Matrix.cons_val, Nat.add_sub_cancel]
    rw [pow_succ _ (j + 1), pow_succ _ j]; field_simp [h23]; ring

/-- Autonomous rational function for $C$ in terms of $(a, R, \kappa)$. -/
noncomputable def normCRat (a R κ : ℝ) : ℝ := -(phasePjRat 0 a R κ) ^ 2 / phasePjRat 1 a R κ

/-- Definitional expansion of `normCRat`. -/
theorem normCRat_def (a R κ : ℝ) :
    normCRat a R κ = -(phasePjRat 0 a R κ) ^ 2 / phasePjRat 1 a R κ := by rfl

/-- Autonomous rational function for $\alpha$ in terms of $(a, R, \kappa)$. -/
noncomputable def normAlphaRat (a R κ : ℝ) : ℝ :=
  phasePjRat 0 a R κ * phasePjRat 2 a R κ / (phasePjRat 1 a R κ) ^ 2

/-- Definitional expansion of `normAlphaRat`. -/
theorem normAlphaRat_def (a R κ : ℝ) :
    normAlphaRat a R κ = phasePjRat 0 a R κ * phasePjRat 2 a R κ / (phasePjRat 1 a R κ) ^ 2 := by
  rfl

/-- Autonomous rational function for $\beta$ in terms of $(a, R, \kappa)$. -/
noncomputable def normBetaRat (a R κ : ℝ) : ℝ :=
  (phasePjRat 0 a R κ) ^ 2 * phasePjRat 3 a R κ / (phasePjRat 1 a R κ) ^ 3

/-- Definitional expansion of `normBetaRat`. -/
theorem normBetaRat_def (a R κ : ℝ) :
    normBetaRat a R κ =
      (phasePjRat 0 a R κ) ^ 2 * phasePjRat 3 a R κ / (phasePjRat 1 a R κ) ^ 3 := by rfl

/-- Autonomous rational function for $\gamma$ in terms of $(a, R, \kappa)$. -/
noncomputable def normGammaRat (a R κ : ℝ) : ℝ :=
  (phasePjRat 0 a R κ) ^ 3 * phasePjRat 4 a R κ / (phasePjRat 1 a R κ) ^ 4

/-- Definitional expansion of `normGammaRat`. -/
theorem normGammaRat_def (a R κ : ℝ) :
    normGammaRat a R κ =
      (phasePjRat 0 a R κ) ^ 3 * phasePjRat 4 a R κ / (phasePjRat 1 a R κ) ^ 4 := by rfl

/-- Clock-free representation of $C(L)$ as a rational function of $(a(L), R(L), \kappa(L))$. -/
theorem normC_eq_rat (L : ℝ) : normC L = normCRat (orbitA L) (ellipticRatioR L) (orbitKappa L) := by
  rw [normC_def, normCRat_def, ← phasePj_zero, phasePj_eq_rat 0, phasePj_eq_rat 1]

/-- Clock-free representation of $\alpha(L)$ as a rational function of $(a(L), R(L), \kappa(L))$. -/
theorem normAlpha_eq_rat (L : ℝ) :
    normAlpha L = normAlphaRat (orbitA L) (ellipticRatioR L) (orbitKappa L) := by
  rw [normAlpha_def, normAlphaRat_def, ← phasePj_zero, phasePj_eq_rat 0, phasePj_eq_rat 1,
    phasePj_eq_rat 2]

/-- Clock-free representation of $\beta(L)$ as a rational function of $(a(L), R(L), \kappa(L))$. -/
theorem normBeta_eq_rat (L : ℝ) :
    normBeta L = normBetaRat (orbitA L) (ellipticRatioR L) (orbitKappa L) := by
  rw [normBeta_def, normBetaRat_def, ← phasePj_zero, phasePj_eq_rat 0, phasePj_eq_rat 1,
    phasePj_eq_rat 3]

/-- Clock-free representation of $\gamma(L)$ as a rational function of $(a(L), R(L), \kappa(L))$. -/
theorem normGamma_eq_rat (L : ℝ) :
    normGamma L = normGammaRat (orbitA L) (ellipticRatioR L) (orbitKappa L) := by
  rw [normGamma_def, normGammaRat_def, ← phasePj_zero, phasePj_eq_rat 0, phasePj_eq_rat 1,
    phasePj_eq_rat 4]

/-- **Clock-free hierarchy**: the normalized invariants $C, \alpha, \beta, \gamma$ are functions of
the autonomous Jacobi state $(a(L), R(L), \kappa(L))$ alone. -/
theorem clock_free_hierarchy (L : ℝ) :
    normC L = normCRat (orbitA L) (ellipticRatioR L) (orbitKappa L) ∧
      normAlpha L = normAlphaRat (orbitA L) (ellipticRatioR L) (orbitKappa L) ∧
      normBeta L = normBetaRat (orbitA L) (ellipticRatioR L) (orbitKappa L) ∧
      normGamma L = normGammaRat (orbitA L) (ellipticRatioR L) (orbitKappa L) :=
  ⟨normC_eq_rat L, normAlpha_eq_rat L, normBeta_eq_rat L, normGamma_eq_rat L⟩

/-! ### 4. Quadratic Cone, Normalized Hierarchy, and Inward Normal Derivative -/

/-- Triangular cone shear coordinate
$\widetilde{\beta}(\delta; L) = \beta(L) + 6\delta - (12 + 2C(L))\delta^2 + 6\delta^3$. -/
noncomputable def coneTildeBeta (δ L : ℝ) : ℝ :=
  normBeta L + 6 * δ - (12 + 2 * normC L) * δ ^ 2 + 6 * δ ^ 3

/-- Definitional expansion of `coneTildeBeta`. -/
theorem coneTildeBeta_def (δ L : ℝ) :
    coneTildeBeta δ L = normBeta L + 6 * δ - (12 + 2 * normC L) * δ ^ 2 + 6 * δ ^ 3 := by rfl

/-- Quadratic cone barrier identity $\mathcal{F}(\delta; L) = \delta \widetilde{\beta}(\delta; L)
- \alpha(L)^2$. -/
theorem cone_shear_identity (δ L : ℝ) :
    quarticF δ L = δ * coneTildeBeta δ L - normAlpha L ^ 2 := by
  rw [quarticF_def, coneTildeBeta_def]; ring

/-- Positive speed factor $\omega(L) = -P(L) / C(L)$. -/
noncomputable def normOmega (L : ℝ) : ℝ := -phaseP L / normC L

/-- Definitional expansion of `normOmega`. -/
theorem normOmega_def (L : ℝ) : normOmega L = -phaseP L / normC L := by rfl

/-- Alternative form $\omega(L) = P_1(L) / P(L)$ for $L > 0$. -/
theorem normOmega_eq {L : ℝ} (hL : 0 < L) : normOmega L = phasePj 1 L / phaseP L := by
  rw [normOmega_def, normC_def]; field_simp [(phaseP_neg hL).ne, (phaseP1_neg hL).ne]

/-- Strict positivity of $\omega(L)$ for $L > 0$. -/
theorem normOmega_pos {L : ℝ} (hL : 0 < L) : 0 < normOmega L := by
  rw [normOmega_def]; exact div_pos (neg_pos.mpr (phaseP_neg hL)) (normC_pos hL)

/-- Smoothness of `clockDefectDelta` on $(0, \infty)$. -/
theorem contDiffOn_clockDefectDelta : ContDiffOn ℝ ⊤ clockDefectDelta (Set.Ioi 0) := by
  rw [show clockDefectDelta = fun t ↦ firstLevelH t / (-phasePj 1 t) from
    funext clockDefectDelta_def]
  exact contDiffOn_firstLevelH.div (contDiff_phasePj 1).contDiffOn.neg fun t ht ↦
    neg_ne_zero.mpr (phaseP1_neg ht).ne

/-- Smoothness of `normC` on $(0, \infty)$. -/
theorem contDiffOn_normC : ContDiffOn ℝ ⊤ normC (Set.Ioi 0) := by
  rw [show normC = fun t ↦ -(phaseP t) ^ 2 / phasePj 1 t from funext normC_def]
  exact (contDiff_phaseP.pow 2).neg.contDiffOn.div (contDiff_phasePj 1).contDiffOn
    fun t ht ↦ (phaseP1_neg ht).ne

/-- Smoothness of `normAlpha` on $(0, \infty)$. -/
theorem contDiffOn_normAlpha : ContDiffOn ℝ ⊤ normAlpha (Set.Ioi 0) := by
  rw [show normAlpha = fun t ↦ phaseP t * phasePj 2 t / (phasePj 1 t) ^ 2 from
    funext normAlpha_def]
  exact (contDiff_phaseP.mul (contDiff_phasePj 2)).contDiffOn.div
    ((contDiff_phasePj 1).pow 2).contDiffOn fun t ht ↦ pow_ne_zero 2 (phaseP1_neg ht).ne

/-- Smoothness of `normBeta` on $(0, \infty)$. -/
theorem contDiffOn_normBeta : ContDiffOn ℝ ⊤ normBeta (Set.Ioi 0) := by
  rw [show normBeta = fun t ↦ (phaseP t) ^ 2 * phasePj 3 t / (phasePj 1 t) ^ 3 from
    funext normBeta_def]
  exact ((contDiff_phaseP.pow 2).mul (contDiff_phasePj 3)).contDiffOn.div
    ((contDiff_phasePj 1).pow 3).contDiffOn fun t ht ↦ pow_ne_zero 3 (phaseP1_neg ht).ne

/-- Smoothness of `normGamma` on $(0, \infty)$. -/
theorem contDiffOn_normGamma : ContDiffOn ℝ ⊤ normGamma (Set.Ioi 0) := by
  rw [show normGamma = fun t ↦ (phaseP t) ^ 3 * phasePj 4 t / (phasePj 1 t) ^ 4 from
    funext normGamma_def]
  exact ((contDiff_phaseP.pow 3).mul (contDiff_phasePj 4)).contDiffOn.div
    ((contDiff_phasePj 1).pow 4).contDiffOn fun t ht ↦ pow_ne_zero 4 (phaseP1_neg ht).ne

/-- First equation of the normalized hierarchy for $L > 0$:
$\delta'(L) = \omega(L)(1 - \delta(L))(\alpha(L) - \delta(L))$. -/
theorem deriv_clockDefectDelta {L : ℝ} (hL : 0 < L) :
    deriv clockDefectDelta L =
      normOmega L * (1 - clockDefectDelta L) * (normAlpha L - clockDefectDelta L) := by
  have hP := phaseP_neg hL
  have hP1 := phaseP1_neg hL
  have hderiv := ((hasDerivAt_firstLevelH hL).fun_div (hasDerivAt_phasePj 1 L).fun_neg
    (neg_ne_zero.mpr hP1.ne)).deriv
  rw [show (fun t ↦ firstLevelH t / -phasePj 1 t) = clockDefectDelta from
    (funext clockDefectDelta_def).symm] at hderiv
  rw [hderiv, normOmega_eq hL, clockDefectDelta_def, normAlpha_def, firstLevelH_def]
  field_simp [hP.ne, hP1.ne]; ring

/-- Second equation of the normalized hierarchy for $L > 0$:
$\alpha'(L) = \omega(L)(\alpha(L) + \beta(L) - 2 \alpha(L)^2)$. -/
theorem deriv_normAlpha {L : ℝ} (hL : 0 < L) :
    deriv normAlpha L = normOmega L * (normAlpha L + normBeta L - 2 * normAlpha L ^ 2) := by
  have hP := phaseP_neg hL
  have hP1 := phaseP1_neg hL
  have hd := ((hasDerivAt_phaseP L).fun_mul (hasDerivAt_phasePj 2 L)).fun_div
    ((hasDerivAt_phasePj 1 L).fun_pow 2) (pow_ne_zero 2 hP1.ne)
  rw [show normAlpha = fun t ↦ phaseP t * phasePj 2 t / (phasePj 1 t) ^ 2 from
      funext normAlpha_def, hd.deriv, normOmega_eq hL, normBeta_def]
  field_simp [hP.ne, hP1.ne]; ring

/-- Third equation of the normalized hierarchy for $L > 0$:
$\beta'(L) = \omega(L)(\gamma(L) + 2 \beta(L) - 3 \alpha(L)\beta(L))$. -/
theorem deriv_normBeta {L : ℝ} (hL : 0 < L) :
    deriv normBeta L =
      normOmega L * (normGamma L + 2 * normBeta L - 3 * normAlpha L * normBeta L) := by
  have hP := phaseP_neg hL
  have hP1 := phaseP1_neg hL
  have hd := (((hasDerivAt_phaseP L).fun_pow 2).fun_mul (hasDerivAt_phasePj 3 L)).fun_div
    ((hasDerivAt_phasePj 1 L).fun_pow 3) (pow_ne_zero 3 hP1.ne)
  rw [show normBeta = fun t ↦ (phaseP t) ^ 2 * phasePj 3 t / (phasePj 1 t) ^ 3 from
      funext normBeta_def, hd.deriv, normOmega_eq hL, normAlpha_def, normGamma_def]
  field_simp [hP.ne, hP1.ne]; ring

/-- Fourth equation of the normalized hierarchy for $L > 0$:
$C'(L) = \omega(L) C(L)(2 - \alpha(L))$. -/
theorem deriv_normC {L : ℝ} (hL : 0 < L) :
    deriv normC L = normOmega L * normC L * (2 - normAlpha L) := by
  have hP := phaseP_neg hL
  have hP1 := phaseP1_neg hL
  have hd := ((hasDerivAt_phaseP L).fun_pow 2).fun_neg.fun_div (hasDerivAt_phasePj 1 L) hP1.ne
  rw [show normC = fun t ↦ -(phaseP t) ^ 2 / phasePj 1 t from funext normC_def, hd.deriv,
    normOmega_eq hL, normAlpha_def]
  field_simp [hP.ne, hP1.ne]; ring

/-- Cone-contact threshold polynomial $\Gamma_C(\delta, q)$. -/
def coneGammaC (C δ q : ℝ) : ℝ :=
  δ * (4 * C * δ ^ 2 + 8 * C * δ * q - 4 * C * δ - 18 * δ ^ 3 - 18 * δ ^ 2 * q + 54 * δ ^ 2 -
    δ * q ^ 2 + 36 * δ * q - 54 * δ + q ^ 3 + q ^ 2 - 18 * q + 18)

/-- Definitional expansion of `coneGammaC`. -/
theorem coneGammaC_def (C δ q : ℝ) :
    coneGammaC C δ q =
      δ * (4 * C * δ ^ 2 + 8 * C * δ * q - 4 * C * δ - 18 * δ ^ 3 - 18 * δ ^ 2 * q + 54 * δ ^ 2 -
        δ * q ^ 2 + 36 * δ * q - 54 * δ + q ^ 3 + q ^ 2 - 18 * q + 18) := by rfl

/-- Exact inward-normal orbital derivative at a cone contact $\mathcal{F}(\delta(L); L) = 0$:
$$\frac{1}{\omega(L)} \frac{\mathrm{d}}{\mathrm{d}L} \mathcal{F}(\delta(L); L) =
  \delta(L)\bigl(\gamma(L) - \Gamma_{C(L)}(\delta(L), \alpha(L) / \delta(L))\bigr).$$ -/
theorem cone_contact_normal_deriv {L : ℝ} (hL : 0 < L) (hH : 0 < firstLevelH L)
    (hF : quarticF (clockDefectDelta L) L = 0) :
    deriv (fun x ↦ quarticF (clockDefectDelta x) x) L / normOmega L =
      clockDefectDelta L *
        (normGamma L - coneGammaC (normC L) (clockDefectDelta L)
          (normAlpha L / clockDefectDelta L)) := by
  have hδ_pos : 0 < clockDefectDelta L := (clockDefectDelta_mem_Ioo hL hH).1
  have hω_pos : 0 < normOmega L := normOmega_pos hL
  have hdδ := hasDerivAt_of_contDiffOn contDiffOn_clockDefectDelta hL
  have hdC := hasDerivAt_of_contDiffOn contDiffOn_normC hL
  have hdα := hasDerivAt_of_contDiffOn contDiffOn_normAlpha hL
  have hdβ := hasDerivAt_of_contDiffOn contDiffOn_normBeta hL
  have h1 := ((hdδ.fun_pow 2).const_mul 6).fun_mul
    (((hasDerivAt_const L (1 : ℝ)).fun_sub hdδ).fun_pow 2)
  have h2 := (hdC.const_mul 2).fun_mul (hdδ.fun_pow 3)
  have hdF := ((h1.fun_sub h2).fun_add (hdβ.fun_mul hdδ)).fun_sub (hdα.fun_pow 2)
  have hα_eq : normAlpha L = normAlpha L / clockDefectDelta L * clockDefectDelta L :=
    (div_mul_cancel₀ (normAlpha L) hδ_pos.ne').symm
  have hβ_eq : normBeta L = (normAlpha L / clockDefectDelta L) ^ 2 * clockDefectDelta L -
      6 * clockDefectDelta L * (1 - clockDefectDelta L) ^ 2 +
      2 * normC L * clockDefectDelta L ^ 2 := by
    rw [quarticF_def] at hF
    set δ := clockDefectDelta L
    set q := normAlpha L / δ
    have hmul : δ * (normBeta L - (q ^ 2 * δ - 6 * δ * (1 - δ) ^ 2 + 2 * normC L * δ ^ 2)) = 0 := by
      have hα' : normAlpha L = q * δ := hα_eq
      rw [hα'] at hF; linear_combination hF
    linarith [(mul_eq_zero.mp hmul).resolve_left hδ_pos.ne']
  rw [show (fun x ↦ quarticF (clockDefectDelta x) x) =
      fun x ↦ 6 * clockDefectDelta x ^ 2 * (1 - clockDefectDelta x) ^ 2 -
        2 * normC x * clockDefectDelta x ^ 3 + normBeta x * clockDefectDelta x -
        normAlpha x ^ 2 from funext fun x ↦ quarticF_def (clockDefectDelta x) x,
    hdF.deriv, deriv_clockDefectDelta hL, deriv_normC hL, deriv_normAlpha hL, deriv_normBeta hL,
    coneGammaC_def]
  set δ := clockDefectDelta L
  set q := normAlpha L / δ
  change _ / normOmega L = δ * (normGamma L - _)
  rw [hβ_eq, show normAlpha L = q * δ from hα_eq]
  field_simp [hω_pos.ne']; ring

/-! ### 5. Post-Barrier Fixed-$\delta$ Partial Derivative and Cubic Discriminant Criterion -/

/-- Cubic leading coefficient $\mathsf{A}(L) = 2 C(L)(2 - \alpha(L))$ in
$\partial_L \mathcal{F} / \omega$. -/
noncomputable def postBarrierA (L : ℝ) : ℝ := 2 * normC L * (2 - normAlpha L)

/-- Definitional expansion of `postBarrierA`. -/
theorem postBarrierA_def (L : ℝ) : postBarrierA L = 2 * normC L * (2 - normAlpha L) := by rfl

/-- Linear coefficient $\mathsf{B}(L) = \gamma(L) + 2 \beta(L) - 3 \alpha(L) \beta(L)$ in
$\partial_L \mathcal{F} / \omega$. -/
noncomputable def postBarrierB (L : ℝ) : ℝ :=
  normGamma L + 2 * normBeta L - 3 * normAlpha L * normBeta L

/-- Definitional expansion of `postBarrierB`. -/
theorem postBarrierB_def (L : ℝ) :
    postBarrierB L = normGamma L + 2 * normBeta L - 3 * normAlpha L * normBeta L := by rfl

/-- Constant term $\mathsf{D}(L) = 2 \alpha(L)(\alpha(L) + \beta(L) - 2 \alpha(L)^2)$ in
$\partial_L \mathcal{F} / \omega$. -/
noncomputable def postBarrierD (L : ℝ) : ℝ :=
  2 * normAlpha L * (normAlpha L + normBeta L - 2 * normAlpha L ^ 2)

/-- Definitional expansion of `postBarrierD`. -/
theorem postBarrierD_def (L : ℝ) :
    postBarrierD L = 2 * normAlpha L * (normAlpha L + normBeta L - 2 * normAlpha L ^ 2) := by rfl

/-- Fixed-$\delta$ partial derivative identity for $L > 0$:
$$\frac{1}{\omega(L)} \frac{\partial \mathcal{F}(\delta; L)}{\partial L} =
  -\mathsf{A}(L) \delta^3 + \mathsf{B}(L) \delta - \mathsf{D}(L).$$ -/
theorem partialL_quarticF_eq {L : ℝ} (hL : 0 < L) (δ : ℝ) :
    deriv (fun x ↦ quarticF δ x) L / normOmega L =
      -(postBarrierA L) * δ ^ 3 + postBarrierB L * δ - postBarrierD L := by
  have hω_pos : 0 < normOmega L := normOmega_pos hL
  have hdC := hasDerivAt_of_contDiffOn contDiffOn_normC hL
  have hdα := hasDerivAt_of_contDiffOn contDiffOn_normAlpha hL
  have hdβ := hasDerivAt_of_contDiffOn contDiffOn_normBeta hL
  have hdF := (((hasDerivAt_const L (6 * δ ^ 2 * (1 - δ) ^ 2)).fun_sub
    ((hdC.const_mul 2).mul_const (δ ^ 3))).fun_add (hdβ.mul_const δ)).fun_sub (hdα.fun_pow 2)
  rw [show (fun x ↦ quarticF δ x) = fun x ↦ 6 * δ ^ 2 * (1 - δ) ^ 2 - 2 * normC x * δ ^ 3 +
      normBeta x * δ - normAlpha x ^ 2 from funext fun x ↦ quarticF_def δ x,
    hdF.deriv, deriv_normC hL, deriv_normAlpha hL, deriv_normBeta hL, postBarrierA_def,
    postBarrierB_def, postBarrierD_def]
  field_simp [hω_pos.ne']; ring

/-- Sharp upper bound for the depressed cubic $-\mathsf{A}\delta^3 + \mathsf{B}\delta$ on
$\delta \ge 0$ when $\mathsf{A}, \mathsf{B} > 0$:
$$-\mathsf{A}\delta^3 + \mathsf{B}\delta \le \frac{2 \mathsf{B}\sqrt{\mathsf{B}}}
  {3\sqrt{3\mathsf{A}}}.$$ -/
theorem cubic_max_le {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hδ : 0 ≤ δ) :
    -A * δ ^ 3 + B * δ ≤ 2 * B * Real.sqrt B / (3 * Real.sqrt (3 * A)) := by
  set m := Real.sqrt (B / (3 * A))
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (div_pos hB (by positivity))
  have hm_sq : m ^ 2 = B / (3 * A) := Real.sq_sqrt (div_nonneg hB.le (by positivity))
  have hB_eq : B = 3 * A * m ^ 2 := by rw [hm_sq]; field_simp [hA.ne']
  have hrhs : 2 * B * Real.sqrt B / (3 * Real.sqrt (3 * A)) = 2 * A * m ^ 3 := by
    have hm_div : m = Real.sqrt B / Real.sqrt (3 * A) := Real.sqrt_div hB.le (3 * A)
    rw [show m ^ 3 = m ^ 2 * m by ring, hm_sq, hm_div]
    field_simp [hA.ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 * A by positivity)).ne']
  rw [hrhs]
  have hdiff : 2 * A * m ^ 3 - (-A * δ ^ 3 + B * δ) = A * (δ - m) ^ 2 * (δ + 2 * m) := by
    rw [hB_eq]; ring
  have hnn : 0 ≤ A * (δ - m) ^ 2 * (δ + 2 * m) := by positivity
  linarith

/-- Cubic discriminant criterion for post-barrier monotonicity: if $\mathsf{A}, \mathsf{B},
\mathsf{D} > 0$ and $27 \mathsf{A} \mathsf{D}^2 - 4 \mathsf{B}^3 > 0$, then
$\partial_L \mathcal{F}(\delta; L) < 0$ for all $\delta \ge 0$. -/
theorem partialL_quarticF_neg_of_disc_pos {L : ℝ} (hL : 0 < L)
    (hA : 0 < postBarrierA L) (hB : 0 < postBarrierB L) (hD : 0 < postBarrierD L)
    (hPsi : 0 < 27 * postBarrierA L * postBarrierD L ^ 2 - 4 * postBarrierB L ^ 3)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    deriv (fun x ↦ quarticF δ x) L < 0 := by
  have hω := normOmega_pos hL
  have hcub := cubic_max_le hA hB hδ
  have hden : 0 < 3 * Real.sqrt (3 * postBarrierA L) := by positivity
  have hlt_D : 2 * postBarrierB L * Real.sqrt (postBarrierB L) /
      (3 * Real.sqrt (3 * postBarrierA L)) < postBarrierD L := by
    rw [div_lt_iff₀ hden]
    have hsq : (2 * postBarrierB L * Real.sqrt (postBarrierB L)) ^ 2 <
        (postBarrierD L * (3 * Real.sqrt (3 * postBarrierA L))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hB.le, mul_pow, mul_pow,
        Real.sq_sqrt (show 0 ≤ 3 * postBarrierA L by positivity)]
      linarith
    have h1 : 0 ≤ 2 * postBarrierB L * Real.sqrt (postBarrierB L) := by positivity
    have h2 : 0 ≤ postBarrierD L * (3 * Real.sqrt (3 * postBarrierA L)) := by positivity
    nlinarith
  have hdiv_neg : deriv (fun x ↦ quarticF δ x) L / normOmega L < 0 := by
    rw [partialL_quarticF_eq hL δ]; linarith
  exact (div_lt_iff₀ hω).mp hdiv_neg |> fun h ↦ by linarith

end Papers.arxiv_2608_19160
