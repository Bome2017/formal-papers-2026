module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Smee, Fred Roosta, "Primal-Dual
   Inexact Newton-MR for Nonconvex Optimization with Equality Constraints", arXiv:2609.09683,
   https://arxiv.org/abs/2609.09683v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09683.Basic
public import Papers.arxiv_2609_09683.IndirectSteps
public import Papers.arxiv_2609_09683.ProjectedCR
public import Papers.arxiv_2609_09683.RangeFinder

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Indirect Primal-Dual Inexact Newton-MR: Global Complexity Analysis

Formalization of the convergence analysis (`thm:indirect case convergence`, Lemmas 10–13) for
Algorithm 4 (`alg:indirect primal-dual algorithm`) from Section 4 (`sec:indirect normal approach`)
of Oscar Smee and Fred Roosta, *Primal-Dual Inexact Newton-MR for Nonconvex Optimization with
Equality Constraints* (`arXiv:2609.09683v1`), building on `IndirectSteps.lean`,
`RangeFinder.lean`, and `ProjectedCR.lean`:

1. **Merit parameter boundedness, indirect tangent/merit descent, and line search
   (`Lemmas 10–13`)**: uniform upper bound $\pi_k \le \tilde{\pi}$ (`lemma:indirect case merit
   parameter boundedness`), tangent descent (`lemma:indirect case descent of tangent component`),
   merit directional upper bound (`lemma:indirect primal update descent on merit function`), and
   Armijo backtracking step-size lower bound $\alpha_k \ge \tilde{\alpha} > 0$
   (`lemma:indirect line search termination`).
2. **$O(\max\{\varepsilon_c^{-1}, \varepsilon_p^{-2}\})$ global complexity (`thm:indirect case
   convergence`)**: termination bound `indirectIterBound` with exact constants
   $\Gamma'_c, \Gamma'_p$, instantiations with the constructive Krylov Range-Finder
   (`krylovNullBasis`) and LSMR multipliers (`inexactLSMRMultiplier`), and a full `indirectIter`
   nonconvex `Fin 3 → Fin 2` trajectory witness.

## Main declarations

- **Analysis (`Lemmas 10–13`)**: `indirectPiTilde`, `indirectPiTilde_def`,
  `pi_init_le_indirectPiTilde`, `indirectPiTilde_pos`, `indirectMeritParam_le`,
  `indirectTangentStep_spec`, `indirect_meritDirUpper_le`, `indirectAlphaTilde`,
  `indirectAlphaTilde_def`, `indirectAlphaTilde_pos`, `indirectAlphaTilde_le_one`,
  `indirect_armijo_terminates_and_ge`.
- **Complexity (`thm:indirect case convergence`) and witness**: `indirectGammaC`,
  `indirectGammaC_def`, `indirectGammaP`, `indirectGammaP_def`, `indirectKappaL`,
  `indirectKappaL_def`, `indirectKappaL_pos`, `indirectGammaC_pos`, `indirectGammaP_pos`,
  `indirectIterBound`, `indirectIterBound_def`, `indirectIter_convergence`,
  `indirectIter_convergence_krylov`, `indirectIter_convergence_krylov_lsmr`,
  `exists_indirect_nonconvex_witness_fin3`.

## Source correspondence

- Section 4.2 (Theorem 2): `indirectGammaC`,
  `indirectGammaP`, `indirectIterBound`, `indirectIter_convergence`,
  `indirectIter_convergence_krylov_lsmr`.
- Section 4.2 (Lemmas 10–13):
  `indirectMeritParam_le`, `indirectTangentStep_spec`, `indirect_meritDirUpper_le`,
  `indirect_armijo_terminates_and_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_09683

/-! ### 1. Lemmas 10–13 and Theorem 2 (`thm:indirect case convergence`) -/

section IndirectAnalysis

variable {d c_dim : ℕ}

/-- Uniform penalty upper bound $\tilde{\pi} = \max\left\{\frac{\kappa_g \nu_u}
{(1 - \rho)\gamma_{\mathrm{norm}}}, \pi_{-1}\right\}$, where $\nu_u = 1/\sigma_J$ and
$\gamma_{\mathrm{norm}} = 1 - \tau_{\mathrm{norm}}$. -/
noncomputable def indirectPiTilde (P : IndirectParams) (sigma_J kappa_g : ℝ) : ℝ :=
  max (kappa_g * (1 / sigma_J) / ((1 - P.rho) * (1 - P.tau_norm))) P.pi_init

/-- Definitional unfolding of `indirectPiTilde`. -/
theorem indirectPiTilde_def (P : IndirectParams) (sigma_J kappa_g : ℝ) :
    indirectPiTilde P sigma_J kappa_g =
      max (kappa_g * (1 / sigma_J) / ((1 - P.rho) * (1 - P.tau_norm))) P.pi_init := rfl

/-- `P.pi_init ≤ indirectPiTilde P sigma_J kappa_g`. -/
theorem pi_init_le_indirectPiTilde (P : IndirectParams) (sigma_J kappa_g : ℝ) :
    P.pi_init ≤ indirectPiTilde P sigma_J kappa_g := le_max_right _ _

/-- Positivity of `indirectPiTilde` for admissible parameters. -/
theorem indirectPiTilde_pos {P : IndirectParams} (hP : P.IsAdmissible) (sigma_J kappa_g : ℝ) :
    0 < indirectPiTilde P sigma_J kappa_g :=
  hP.pi_init_pos.trans_le (pi_init_le_indirectPiTilde P sigma_J kappa_g)

/-- Single-step boundedness of `indirectMeritParam` below `indirectPiTilde`. -/
theorem indirectMeritParam_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J kappa_g : ℝ}
    (hreg : IsJacobianRegularOn c X sigma_J kappa_J) (P : IndirectParams) (hP : P.IsAdmissible)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hg : ‖∇ f x‖ ≤ kappa_g)
    {pi_prev : ℝ} (hpi : pi_prev ≤ indirectPiTilde P sigma_J kappa_g) :
    indirectMeritParam f c P x pi_prev ≤ indirectPiTilde P sigma_J kappa_g := by
  rw [indirectMeritParam_def]; dsimp only; rw [updateMeritParam_apply]
  refine max_le ?_ hpi
  by_cases hcx : c x = 0
  · rw [indirectMeritTrial_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcx h]
    exact hP.pi_init_pos.le.trans (pi_init_le_indirectPiTilde P sigma_J kappa_g)
  · rw [indirectMeritTrial_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcx]
    have hv_upp : ‖inexactNormalCR (jacobian c x) (c x) P.tau_norm‖ ≤ (1 / sigma_J) * ‖c x‖ :=
      (inexactNormalCR_spec hreg hx hP.tau_norm_pos.le hP.tau_norm_lt_one).2.2.2.2
    have hcs : ⟪∇ f x, inexactNormalCR (jacobian c x) (c x) P.tau_norm⟫_ℝ ≤
        ‖∇ f x‖ * ‖inexactNormalCR (jacobian c x) (c x) P.tau_norm‖ := real_inner_le_norm _ _
    have hprod : ⟪∇ f x, inexactNormalCR (jacobian c x) (c x) P.tau_norm⟫_ℝ ≤
        kappa_g * (1 / sigma_J) * ‖c x‖ := by
      calc ⟪∇ f x, inexactNormalCR (jacobian c x) (c x) P.tau_norm⟫_ℝ
          ≤ ‖∇ f x‖ * ‖inexactNormalCR (jacobian c x) (c x) P.tau_norm‖ := hcs
        _ ≤ kappa_g * ((1 / sigma_J) * ‖c x‖) :=
            mul_le_mul hg hv_upp (norm_nonneg _) ((norm_nonneg _).trans hg)
        _ = kappa_g * (1 / sigma_J) * ‖c x‖ := by ring
    have h1r : 0 < 1 - P.rho := sub_pos.mpr hP.rho_lt_one
    have h1t : 0 < 1 - P.tau_norm := sub_pos.mpr hP.tau_norm_lt_one
    have hden : 0 < (1 - P.rho) * (1 - P.tau_norm) * ‖c x‖ :=
      mul_pos (mul_pos h1r h1t) (norm_pos_iff.mpr hcx)
    have hle1 : ⟪∇ f x, inexactNormalCR (jacobian c x) (c x) P.tau_norm⟫_ℝ /
          ((1 - P.rho) * (1 - P.tau_norm) * ‖c x‖) ≤
        kappa_g * (1 / sigma_J) / ((1 - P.rho) * (1 - P.tau_norm)) := by
      rw [div_le_iff₀ hden]
      calc ⟪∇ f x, inexactNormalCR (jacobian c x) (c x) P.tau_norm⟫_ℝ
          ≤ kappa_g * (1 / sigma_J) * ‖c x‖ := hprod
        _ = (kappa_g * (1 / sigma_J) / ((1 - P.rho) * (1 - P.tau_norm))) *
              ((1 - P.rho) * (1 - P.tau_norm) * ‖c x‖) := by
            field_simp [h1r.ne', h1t.ne']
    exact hle1.trans (le_max_left _ _)

/-- Descent, step-length, and null-space bounds for `indirectTangentStep`: when
$\|\hat{P} \nabla f(x)\|_2 > \varepsilon_p$, under $C^2$ regularity at `x`, admissible parameters
`P`, a null-gradient projector `hRF`, and
`‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L`, `indirectTangentStep` satisfies the
descent, step-length, and null-space bounds. -/
theorem indirectTangentStep_spec {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    (P : IndirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} {Z : Matrix (Fin d) (Fin k_dim) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x)
    {pi_k kappa_L : ℝ} (hkappa_L : 0 < kappa_L)
    (hH_norm : ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L)
    (hRF : IsNullGradientProjector (jacobian c x) (∇ f x) pi_k P.eps_p P.tau_null Z)
    (hpg : P.eps_p < ‖(Z * Zᵀ).toEuclideanLin (∇ f x)‖) :
    let w := indirectTangentStep f c P dualUpdate Z x pi_k
    let gamma_tan := min 1 P.sigma
    let omega_tan :=
      min (P.sigma / kappa_L ^ 2) (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2))
    ⟪∇ f x, w⟫_ℝ ≤ -gamma_tan * ‖w‖ ^ 2 ∧
      omega_tan * ‖(Z * Zᵀ).toEuclideanLin (∇ f x)‖ ≤ ‖w‖ ∧
      ‖(jacobian c x).toEuclideanLin w‖ ≤ -(P.tau_null / pi_k) * ⟪∇ f x, w⟫_ℝ := by
  have hgrad_null :
      ‖(jacobian c x).toEuclideanLin ((Z * Zᵀ).toEuclideanLin (∇ f x))‖ ≤
        (P.tau_null / pi_k) * ⟪∇ f x, (Z * Zᵀ).toEuclideanLin (∇ f x)⟫_ℝ :=
    hRF.2.resolve_right (not_le.mpr hpg)
  have hw_eq : indirectTangentStep f c P dualUpdate Z x pi_k =
      (projectedCRIndirect (lagrangianHessian f c x (dualUpdate x))
        (jacobian c x) Z (∇ f x) pi_k P.sigma P.tau_tan P.tau_null).1 := by
    rw [indirectTangentStep_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpg)]
  obtain ⟨-, -, h1, h2, h3⟩ := projectedCRIndirect_spec
    (lagrangianHessian_isHermitian (dualUpdate x) hf hc) (jacobian c x) hRF.1.orth (∇ f x)
    hP.sigma_pos hP.tau_tan_pos hkappa_L hH_norm hgrad_null
  simpa only [← hw_eq] using And.intro h1 (And.intro h2 h3)

/-- Merit directional upper bound for the indirect primal update: for both branches
$\|\hat{P}_k \nabla f_k\|_2 > \varepsilon_p$ and $\|\hat{P}_k \nabla f_k\|_2 \le \varepsilon_p$,
the merit directional upper bound satisfies
$$\bar{D}(x_k, p_k; \pi_k) \le -(1 - \tau_{\mathrm{null}})\gamma_{\tan}\|w_k\|_2^2 -
\gamma_{\mathrm{norm}}\rho\pi_k\|c_k\|_2.$$ -/
theorem indirect_meritDirUpper_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J : ℝ}
    (hreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (P : IndirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} {Z : Matrix (Fin d) (Fin k_dim) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hf : ContDiffAt ℝ 2 f x)
    (hc : ContDiffAt ℝ 2 c x) {pi_prev kappa_L : ℝ} (hpi_prev : 0 < pi_prev)
    (hkappa_L : 0 < kappa_L) (hH_norm : ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L)
    (hRF : IsNullGradientProjector (jacobian c x) (∇ f x) (indirectMeritParam f c P x pi_prev)
      P.eps_p P.tau_null Z) :
    let pi_k := indirectMeritParam f c P x pi_prev
    let p_k := indirectSearchDir f c P dualUpdate Z x pi_k
    let w_k := indirectTangentStep f c P dualUpdate Z x pi_k
    let gamma_tan := min 1 P.sigma
    let gamma_norm := 1 - P.tau_norm
    meritDirUpper f c x p_k pi_k ≤
      -(1 - P.tau_null) * gamma_tan * ‖w_k‖ ^ 2 - gamma_norm * P.rho * pi_k * ‖c x‖ := by
  intro pi_k p_k w_k gamma_tan gamma_norm
  set v_k := inexactNormalCR (jacobian c x) (c x) P.tau_norm
  have hpi_k_pos : 0 < pi_k := hpi_prev.trans_le (le_updateMeritParam_left _ _)
  have hv_res := (inexactNormalCR_spec hreg hx hP.tau_norm_pos.le hP.tau_norm_lt_one).2.2.1
  have hv_bound : ⟪∇ f x, v_k⟫_ℝ ≤ pi_k * gamma_norm * (1 - P.rho) * ‖c x‖ := by
    by_cases hcx : c x = 0
    · simp [v_k, hcx, inexactNormalCR_zero]
    · have htrial := inner_le_one_sub_mul_norm_of_ge_indirectMeritTrial hP.rho_lt_one
        hP.tau_norm_lt_one hcx (le_rfl : indirectMeritParam f c P x pi_prev ≤ pi_k)
      exact htrial.trans_eq (by dsimp only [gamma_norm]; ring)
  have hnorm_merit : ‖c x + (jacobian c x).toEuclideanLin p_k‖ - ‖c x‖ ≤
      -gamma_norm * ‖c x‖ + ‖(jacobian c x).toEuclideanLin w_k‖ := by
    have htri : ‖c x + (jacobian c x).toEuclideanLin (v_k + w_k)‖ ≤
        ‖(jacobian c x).toEuclideanLin v_k + c x‖ + ‖(jacobian c x).toEuclideanLin w_k‖ := by
      have heq : c x + (jacobian c x).toEuclideanLin (v_k + w_k) =
          ((jacobian c x).toEuclideanLin v_k + c x) + (jacobian c x).toEuclideanLin w_k := by
        rw [map_add]; abel
      rw [heq]; exact norm_add_le _ _
    have hlin : ‖(jacobian c x).toEuclideanLin v_k + c x‖ - ‖c x‖ ≤ -gamma_norm * ‖c x‖ := by
      linarith
    have h1 : ‖c x + (jacobian c x).toEuclideanLin p_k‖ - ‖c x‖ ≤
        ‖(jacobian c x).toEuclideanLin v_k + c x‖ + ‖(jacobian c x).toEuclideanLin w_k‖ -
          ‖c x‖ :=
      sub_le_sub_right htri _
    linarith
  rw [meritDirUpper_apply]
  have hpi_mul : pi_k * (‖c x + (jacobian c x).toEuclideanLin p_k‖ - ‖c x‖) ≤
      -gamma_norm * pi_k * ‖c x‖ + pi_k * ‖(jacobian c x).toEuclideanLin w_k‖ := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_merit hpi_k_pos.le
    linarith
  have hw_term : ⟪∇ f x, w_k⟫_ℝ + pi_k * ‖(jacobian c x).toEuclideanLin w_k‖ ≤
      -(1 - P.tau_null) * gamma_tan * ‖w_k‖ ^ 2 := by
    by_cases hPg : ‖(Z * Zᵀ).toEuclideanLin (∇ f x)‖ ≤ P.eps_p
    · have hw0 : w_k = 0 := by
        dsimp only [w_k]; rw [indirectTangentStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd hPg h]
      simp [hw0]
    · obtain ⟨hw_desc, -, hw_null⟩ := indirectTangentStep_spec P hP dualUpdate hf hc hkappa_L
        hH_norm hRF (not_le.mp hPg)
      have hnull_mul : pi_k * ‖(jacobian c x).toEuclideanLin w_k‖ ≤
          -P.tau_null * ⟪∇ f x, w_k⟫_ℝ := by
        have h1 := mul_le_mul_of_nonneg_left hw_null hpi_k_pos.le
        have h2 : pi_k * (-(P.tau_null / pi_k) * ⟪∇ f x, w_k⟫_ℝ) =
            -P.tau_null * ⟪∇ f x, w_k⟫_ℝ := by
          field_simp [hpi_k_pos.ne']
        exact h1.trans_eq h2
      have h1tau_nn : 0 ≤ 1 - P.tau_null := (sub_pos.mpr hP.tau_null_lt_one).le
      have h2 := mul_le_mul_of_nonneg_left hw_desc h1tau_nn
      linarith
  have hp_split : ⟪∇ f x, p_k⟫_ℝ = ⟪∇ f x, v_k⟫_ℝ + ⟪∇ f x, w_k⟫_ℝ := by
    change ⟪∇ f x, v_k + w_k⟫_ℝ = _; rw [inner_add_right]
  linarith

/-- Backtracking step-size lower bound $\tilde{\alpha}$ for the indirect Armijo line search,
defaulting to $1$ when $\tilde{\pi} L_c + L_f = 0$. -/
noncomputable def indirectAlphaTilde (P : IndirectParams)
    (sigma_J L_f L_c kappa_g kappa_c : ℝ) : ℝ :=
  let gamma_tan := min 1 P.sigma
  let gamma_norm := 1 - P.tau_norm
  let nu_u := 1 / sigma_J
  let pi_tilde := indirectPiTilde P sigma_J kappa_g
  if pi_tilde * L_c + L_f = 0 then 1
  else min 1 (P.theta * (1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
      (P.pi_init * gamma_norm * P.rho) /
    ((pi_tilde * L_c + L_f) * max 1 (kappa_c * nu_u ^ 2)))

/-- Definitional unfolding of `indirectAlphaTilde`. -/
theorem indirectAlphaTilde_def (P : IndirectParams) (sigma_J L_f L_c kappa_g kappa_c : ℝ) :
    indirectAlphaTilde P sigma_J L_f L_c kappa_g kappa_c =
      let gamma_tan := min 1 P.sigma
      let gamma_norm := 1 - P.tau_norm
      let nu_u := 1 / sigma_J
      let pi_tilde := indirectPiTilde P sigma_J kappa_g
      if pi_tilde * L_c + L_f = 0 then 1
      else min 1 (P.theta * (1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
          (P.pi_init * gamma_norm * P.rho) /
        ((pi_tilde * L_c + L_f) * max 1 (kappa_c * nu_u ^ 2))) := rfl

/-- Positivity of `indirectAlphaTilde` for admissible parameters and `0 ≤ L_f`, `0 ≤ L_c`. -/
theorem indirectAlphaTilde_pos {P : IndirectParams} (hP : P.IsAdmissible)
    {sigma_J L_f L_c kappa_g kappa_c : ℝ} (hLf : 0 ≤ L_f) (hLc : 0 ≤ L_c) :
    0 < indirectAlphaTilde P sigma_J L_f L_c kappa_g kappa_c := by
  rw [indirectAlphaTilde_def]; dsimp only
  split_ifs with hsum0
  · exact one_pos
  · have hpi_nn : 0 ≤ indirectPiTilde P sigma_J kappa_g :=
      (indirectPiTilde_pos hP sigma_J kappa_g).le
    have hL : 0 < indirectPiTilde P sigma_J kappa_g * L_c + L_f :=
      lt_of_le_of_ne (add_nonneg (mul_nonneg hpi_nn hLc) hLf) (Ne.symm hsum0)
    have h1 : 0 < min ((1 - P.tau_null) * min 1 P.sigma)
        (P.pi_init * (1 - P.tau_norm) * P.rho) :=
      lt_min (mul_pos (sub_pos.mpr hP.tau_null_lt_one) (lt_min one_pos hP.sigma_pos))
        (mul_pos (mul_pos hP.pi_init_pos (sub_pos.mpr hP.tau_norm_lt_one)) hP.rho_pos)
    have h2 : 0 < (indirectPiTilde P sigma_J kappa_g * L_c + L_f) *
        max 1 (kappa_c * (1 / sigma_J) ^ 2) :=
      mul_pos hL (lt_of_lt_of_le one_pos (le_max_left _ _))
    exact lt_min one_pos
      (div_pos (mul_pos (mul_pos hP.theta_pos (sub_pos.mpr hP.eta_lt_one)) h1) h2)

/-- `indirectAlphaTilde ≤ 1`. -/
theorem indirectAlphaTilde_le_one (P : IndirectParams) (sigma_J L_f L_c kappa_g kappa_c : ℝ) :
    indirectAlphaTilde P sigma_J L_f L_c kappa_g kappa_c ≤ 1 := by
  rw [indirectAlphaTilde_def]; dsimp only
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma indirect_armijo_quad
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : IndirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} {Z : Matrix (Fin d) (Fin k_dim) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {pi_k : ℝ}
    (hpi_pos : 0 < pi_k) (hpi_hi : pi_k ≤ indirectPiTilde P sigma_J kappa_g)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x + t • indirectSearchDir f c P dualUpdate Z x pi_k ∈ X) :
    ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      let p_k := indirectSearchDir f c P dualUpdate Z x pi_k
      let w_k := indirectTangentStep f c P dualUpdate Z x pi_k
      l2Merit f c pi_k (x + α • p_k) ≤
        l2Merit f c pi_k x + α * meritDirUpper f c x p_k pi_k +
          (indirectPiTilde P sigma_J kappa_g * L_c + L_f) *
            max 1 (kappa_c * (1 / sigma_J) ^ 2) * (‖w_k‖ ^ 2 + ‖c x‖) * α ^ 2 := by
  intro α hα p_k w_k
  have hx : x ∈ X := by simpa using hseg 0 (left_mem_Icc.mpr zero_le_one)
  set v := inexactNormalCR (jacobian c x) (c x) P.tau_norm
  have hp_sq_le : ‖p_k‖ ^ 2 ≤ 2 * (‖w_k‖ ^ 2 + ‖v‖ ^ 2) := by
    change ‖v + w_k‖ ^ 2 ≤ 2 * (‖w_k‖ ^ 2 + ‖v‖ ^ 2)
    have hsq : ‖v + w_k‖ ^ 2 ≤ (‖v‖ + ‖w_k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w_k) 2
    nlinarith [sq_nonneg (‖v‖ - ‖w_k‖)]
  have hv_sq_le : ‖v‖ ^ 2 ≤ (kappa_c * (1 / sigma_J) ^ 2) * ‖c x‖ := by
    have hv_upp : ‖v‖ ≤ (1 / sigma_J) * ‖c x‖ :=
      (inexactNormalCR_spec hJreg hx hP.tau_norm_pos.le hP.tau_norm_lt_one).2.2.2.2
    have hcx_le : ‖c x‖ ≤ kappa_c := hBreg.con_le x hx
    calc ‖v‖ ^ 2 ≤ ((1 / sigma_J) * ‖c x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_upp 2
      _ = (‖c x‖ * (1 / sigma_J) ^ 2) * ‖c x‖ := by ring
      _ ≤ (kappa_c * (1 / sigma_J) ^ 2) * ‖c x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcx_le (sq_nonneg _))
            (norm_nonneg _)
  have hp_sq_bound : ‖p_k‖ ^ 2 ≤
      2 * max 1 (kappa_c * (1 / sigma_J) ^ 2) * (‖w_k‖ ^ 2 + ‖c x‖) := by
    have h1 : ‖w_k‖ ^ 2 ≤ max 1 (kappa_c * (1 / sigma_J) ^ 2) * ‖w_k‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
    have h2 : ‖v‖ ^ 2 ≤ max 1 (kappa_c * (1 / sigma_J) ^ 2) * ‖c x‖ :=
      hv_sq_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    linarith
  have hm := l2Merit_add_smul_le hpi_pos.le hα.1.le hα.2
    (fun t ht ↦ hseg t ⟨ht.1, ht.2.trans hα.2⟩)
    (fun z hz ↦ (hBreg.contDiffOn_obj.contDiffAt (hBreg.isOpen.mem_nhds hz)).differentiableAt
      (by norm_num))
    (fun z hz ↦ (hBreg.contDiffOn_con.contDiffAt (hBreg.isOpen.mem_nhds hz)).differentiableAt
      (by norm_num))
    hBreg.lip_grad hBreg.lip_jacobian
  have hpi_tilde_nn : 0 ≤ indirectPiTilde P sigma_J kappa_g :=
    (indirectPiTilde_pos hP sigma_J kappa_g).le
  have hLc_nn := hBreg.L_c_nonneg
  have hLf_nn := hBreg.L_f_nonneg
  have hL_le : pi_k * L_c + L_f ≤ indirectPiTilde P sigma_J kappa_g * L_c + L_f := by gcongr
  have hrem_le : α ^ 2 * (pi_k * L_c + L_f) / 2 * ‖p_k‖ ^ 2 ≤
      (indirectPiTilde P sigma_J kappa_g * L_c + L_f) *
        max 1 (kappa_c * (1 / sigma_J) ^ 2) * (‖w_k‖ ^ 2 + ‖c x‖) * α ^ 2 := by
    have h1 : α ^ 2 * (pi_k * L_c + L_f) / 2 * ‖p_k‖ ^ 2 ≤
        α ^ 2 * (indirectPiTilde P sigma_J kappa_g * L_c + L_f) / 2 *
          (2 * max 1 (kappa_c * (1 / sigma_J) ^ 2) * (‖w_k‖ ^ 2 + ‖c x‖)) :=
      mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (sq_nonneg α))
        zero_le_two) hp_sq_bound (sq_nonneg _) (by positivity)
    exact h1.trans_eq (by ring)
  linarith

/-- Indirect Armijo line-search termination and step-size lower bound: at any non-terminated
iterate `x ∈ X` whose unit step segment lies in `X`, Armijo backtracking terminates and returns
$\alpha_k \ge \tilde{\alpha}$. -/
theorem indirect_armijo_terminates_and_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : IndirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} {Z : Matrix (Fin d) (Fin k_dim) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {pi_prev kappa_L : ℝ}
    (hpi_lo : P.pi_init ≤ pi_prev) (hpi_hi : pi_prev ≤ indirectPiTilde P sigma_J kappa_g)
    (hRF : IsNullGradientProjector (jacobian c x) (∇ f x) (indirectMeritParam f c P x pi_prev)
      P.eps_p P.tau_null Z)
    (hnot : ¬ IsIndirectTerminated f c P.eps_c P.eps_p (Z * Zᵀ) x)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x + t • indirectSearchDir f c P dualUpdate Z x (indirectMeritParam f c P x pi_prev) ∈ X)
    (hkappa_L : 0 < kappa_L) (hH_norm : ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L) :
    let pi_k := indirectMeritParam f c P x pi_prev
    let p_k := indirectSearchDir f c P dualUpdate Z x pi_k
    let alpha_k := indirectStepSize f c P dualUpdate Z x pi_k
    let alpha_tilde := indirectAlphaTilde P sigma_J L_f L_c kappa_g kappa_c
    IsArmijoMeritStep f c x p_k pi_k P.eta alpha_k ∧
      alpha_tilde ≤ alpha_k ∧ alpha_k ≤ 1 := by
  intro pi_k p_k alpha_k alpha_tilde
  have hx : x ∈ X := by simpa using hseg 0 (left_mem_Icc.mpr zero_le_one)
  have hf_cd : ContDiffAt ℝ 2 f x := hBreg.contDiffOn_obj.contDiffAt (hBreg.isOpen.mem_nhds hx)
  have hc_cd : ContDiffAt ℝ 2 c x := hBreg.contDiffOn_con.contDiffAt (hBreg.isOpen.mem_nhds hx)
  have hpi_k_lo : P.pi_init ≤ pi_k := hpi_lo.trans (le_updateMeritParam_left _ _)
  have hpi_k_hi : pi_k ≤ indirectPiTilde P sigma_J kappa_g :=
    indirectMeritParam_le hJreg P hP hx (hBreg.grad_le x hx) hpi_hi
  have hpi_k_pos : 0 < pi_k := hP.pi_init_pos.trans_le hpi_k_lo
  set w := indirectTangentStep f c P dualUpdate Z x pi_k
  set gamma_tan := min 1 P.sigma
  set gamma_norm := 1 - P.tau_norm
  have hD_le := indirect_meritDirUpper_le hJreg P hP dualUpdate hx hf_cd hc_cd
    (hP.pi_init_pos.trans_le hpi_lo) hkappa_L hH_norm hRF
  dsimp only at hD_le
  have hS_pos : 0 < ‖w‖ ^ 2 + ‖c x‖ := by
    rw [isIndirectTerminated_iff, not_and_or, not_le, not_le] at hnot
    rcases hnot with hcx_gt | hpg_gt
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hP.eps_c_pos.trans hcx_gt)
    · obtain ⟨-, hw_len, -⟩ :=
        indirectTangentStep_spec P hP dualUpdate hf_cd hc_cd hkappa_L hH_norm hRF hpg_gt
      have homega_pos : 0 < min (P.sigma / kappa_L ^ 2)
          (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2)) :=
        lt_min (div_pos hP.sigma_pos (sq_pos_of_pos hkappa_L))
          (div_pos hP.tau_tan_pos (Real.sqrt_pos.mpr (by positivity)))
      exact add_pos_of_pos_of_nonneg
        (sq_pos_of_pos ((mul_pos homega_pos (hP.eps_p_pos.trans hpg_gt)).trans_le hw_len))
        (norm_nonneg _)
  have hcoeff_pos : 0 < min ((1 - P.tau_null) * gamma_tan) (P.pi_init * gamma_norm * P.rho) :=
    lt_min (mul_pos (sub_pos.mpr hP.tau_null_lt_one) (lt_min one_pos hP.sigma_pos))
      (mul_pos (mul_pos hP.pi_init_pos (sub_pos.mpr hP.tau_norm_lt_one)) hP.rho_pos)
  have hD_neg : min ((1 - P.tau_null) * gamma_tan) (P.pi_init * gamma_norm * P.rho) *
      (‖w‖ ^ 2 + ‖c x‖) ≤ -meritDirUpper f c x p_k pi_k := by
    have h1 : min ((1 - P.tau_null) * gamma_tan) (P.pi_init * gamma_norm * P.rho) * ‖w‖ ^ 2 ≤
        (1 - P.tau_null) * gamma_tan * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min ((1 - P.tau_null) * gamma_tan) (P.pi_init * gamma_norm * P.rho) * ‖c x‖ ≤
        gamma_norm * P.rho * pi_k * ‖c x‖ := by
      refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) (norm_nonneg _)
      have heq : gamma_norm * P.rho * pi_k = pi_k * gamma_norm * P.rho := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_k_lo
        (sub_pos.mpr hP.tau_norm_lt_one).le) hP.rho_pos.le
    linarith
  have hD_lt_zero : meritDirUpper f c x p_k pi_k < 0 := by
    linarith [mul_pos hcoeff_pos hS_pos]
  have hquad := indirect_armijo_quad hJreg hBreg P hP dualUpdate hpi_k_pos hpi_k_hi hseg
  by_cases hsum0 : indirectPiTilde P sigma_J kappa_g * L_c + L_f = 0
  · have hunit : l2Merit f c pi_k (x + (1 : ℝ) • p_k) ≤
        l2Merit f c pi_k (x + (0 : ℝ) • p_k) + P.eta * meritDirUpper f c x p_k pi_k := by
      have hq1 := hquad 1 ⟨zero_lt_one, le_rfl⟩
      dsimp only at hq1
      rw [hsum0, zero_mul, zero_mul, zero_mul, add_zero, one_mul] at hq1
      have hD_eta : meritDirUpper f c x p_k pi_k ≤ P.eta * meritDirUpper f c x p_k pi_k := by
        nlinarith [hP.eta_lt_one, hD_lt_zero]
      simpa only [zero_smul, add_zero] using hq1.trans (add_le_add_right hD_eta _)
    have hexp0 : indirectBacktrackExp f c P dualUpdate Z x pi_k = 0 := by
      rw [indirectBacktrackExp_def]; dsimp only
      exact Optimization.backtrackArmijoExp_eq_zero
        (φ := fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) hunit
    have hα1 : alpha_k = 1 := by
      dsimp only [alpha_k]; rw [indirectStepSize_apply, hexp0, pow_zero]
    have hbar1 : alpha_tilde = 1 := by simp [alpha_tilde, indirectAlphaTilde_def, hsum0]
    refine ⟨?_, ?_, hα1.le⟩
    · rw [isArmijoMeritStep_iff, hα1, one_mul]
      simpa only [zero_smul, add_zero, one_smul] using hunit
    · rw [hbar1, hα1]
  · have hL : 0 < indirectPiTilde P sigma_J kappa_g * L_c + L_f :=
      lt_of_le_of_ne (add_nonneg (mul_nonneg (indirectPiTilde_pos hP sigma_J kappa_g).le
        hBreg.L_c_nonneg) hBreg.L_f_nonneg) (Ne.symm hsum0)
    let M : ℝ :=
      (indirectPiTilde P sigma_J kappa_g * L_c + L_f) * max 1 (kappa_c * (1 / sigma_J) ^ 2)
    have hM_pos : 0 < M := mul_pos hL (lt_of_lt_of_le one_pos (le_max_left _ _))
    let α_t : ℝ := min 1 ((1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
      (P.pi_init * gamma_norm * P.rho) / M)
    have hα_t_pos : 0 < α_t :=
      lt_min one_pos (div_pos (mul_pos (sub_pos.mpr hP.eta_lt_one) hcoeff_pos) hM_pos)
    have harm : ∀ α ∈ Set.Ioc (0 : ℝ) α_t,
        (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) α ≤
          (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) 0 +
            P.eta * α * meritDirUpper f c x p_k pi_k := by
      intro α hα; simp only [zero_smul, add_zero]
      have hq := hquad α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩; dsimp only at hq
      have hα_le : α * M ≤
          (1 - P.eta) * min ((1 - P.tau_null) * gamma_tan) (P.pi_init * gamma_norm * P.rho) :=
        (le_div_iff₀ hM_pos).mp (hα.2.trans (min_le_right _ _))
      have hstep1 : M * (‖w‖ ^ 2 + ‖c x‖) * α ^ 2 ≤
          α * (1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
            (P.pi_init * gamma_norm * P.rho) * (‖w‖ ^ 2 + ‖c x‖) := by
        have hmul := mul_le_mul_of_nonneg_right hα_le
          (mul_nonneg (add_nonneg (sq_nonneg ‖w‖) (norm_nonneg (c x))) hα.1.le)
        linarith
      have hstep2 : α * (1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
            (P.pi_init * gamma_norm * P.rho) * (‖w‖ ^ 2 + ‖c x‖) ≤
          α * (1 - P.eta) * (-meritDirUpper f c x p_k pi_k) := by
        have heq1 : α * (1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
              (P.pi_init * gamma_norm * P.rho) * (‖w‖ ^ 2 + ‖c x‖) =
            (α * (1 - P.eta)) *
              (min ((1 - P.tau_null) * gamma_tan) (P.pi_init * gamma_norm * P.rho) *
                (‖w‖ ^ 2 + ‖c x‖)) := by ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_left hD_neg
          (mul_nonneg hα.1.le (sub_pos.mpr hP.eta_lt_one).le)
      linarith
    have hbt := Optimization.min_one_mul_le_pow_backtrackArmijoExp hP.theta_pos hP.theta_lt_one
      hα_t_pos harm
    have hspec := Optimization.backtrackArmijoExp_spec
      (φ := fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) hbt.1
    have hpow_le : alpha_k ≤ 1 := pow_le_one₀ hP.theta_pos.le hP.theta_lt_one.le
    have htilde_le : alpha_tilde ≤ alpha_k := by
      dsimp only [alpha_k]; rw [indirectStepSize_def, indirectBacktrackExp_def]; dsimp only
      cases hell : Optimization.backtrackArmijoExp
          (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) P.theta P.eta
          (meritDirUpper f c x p_k pi_k) with
      | zero => rw [pow_zero]; exact indirectAlphaTilde_le_one P sigma_J L_f L_c kappa_g kappa_c
      | succ j =>
        have hmin_fail :=
          Optimization.backtrackArmijoExp_min (by rw [hell]; exact Nat.lt_succ_self j)
        have hgt : α_t < P.theta ^ j := by
          by_contra hle; push Not at hle
          have hfail_j := harm (P.theta ^ j) ⟨pow_pos hP.theta_pos j, hle⟩
          simp only [zero_smul, add_zero] at hfail_j hmin_fail
          exact not_lt_of_ge hfail_j hmin_fail
        have hlt_one : α_t < 1 := hgt.trans_le (pow_le_one₀ hP.theta_pos.le hP.theta_lt_one.le)
        have hαt_eq : α_t = (1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
            (P.pi_init * gamma_norm * P.rho) / M := by
          have hlt_rhs : (1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
              (P.pi_init * gamma_norm * P.rho) / M < 1 := by
            by_contra h1; push Not at h1
            have : α_t = 1 := min_eq_left h1
            linarith
          exact min_eq_right hlt_rhs.le
        rw [hαt_eq] at hgt
        have hmul : P.theta * ((1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
            (P.pi_init * gamma_norm * P.rho) / M) ≤ P.theta ^ (j + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_left hgt.le hP.theta_pos.le
        dsimp only [alpha_tilde]; rw [indirectAlphaTilde_def]; dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum0]
        refine (min_le_right _ _).trans ?_
        have heq : P.theta * (1 - P.eta) *
              min ((1 - P.tau_null) * min 1 P.sigma) (P.pi_init * (1 - P.tau_norm) * P.rho) /
                ((indirectPiTilde P sigma_J kappa_g * L_c + L_f) *
                  max 1 (kappa_c * (1 / sigma_J) ^ 2)) =
            P.theta * ((1 - P.eta) * min ((1 - P.tau_null) * gamma_tan)
              (P.pi_init * gamma_norm * P.rho) / M) := by
          dsimp only [M, gamma_tan, gamma_norm]; ring
        exact heq.le.trans hmul
    simp only [zero_smul, add_zero] at hspec
    exact ⟨by rwa [isArmijoMeritStep_iff, mul_comm alpha_k P.eta], htilde_le, hpow_le⟩

/-- Feasibility decrease constant $\Gamma'_c = \eta \tilde{\alpha} \gamma_{\mathrm{norm}} \rho$
for indirect convergence. -/
noncomputable def indirectGammaC (P : IndirectParams) (sigma_J L_f L_c kappa_g kappa_c : ℝ) : ℝ :=
  P.eta * indirectAlphaTilde P sigma_J L_f L_c kappa_g kappa_c * (1 - P.tau_norm) * P.rho

/-- Definitional unfolding of `indirectGammaC`. -/
theorem indirectGammaC_def (P : IndirectParams) (sigma_J L_f L_c kappa_g kappa_c : ℝ) :
    indirectGammaC P sigma_J L_f L_c kappa_g kappa_c =
      P.eta * indirectAlphaTilde P sigma_J L_f L_c kappa_g kappa_c * (1 - P.tau_norm) * P.rho :=
  rfl

/-- Stationarity decrease constant
$\Gamma'_p = \eta \tilde{\alpha} (1 - \tau_{\mathrm{null}}) \gamma_{\tan} \omega_{\tan}^2 /
\tilde{\pi}$ for indirect convergence. -/
noncomputable def indirectGammaP (P : IndirectParams)
    (sigma_J L_f L_c kappa_g kappa_c kappa_L : ℝ) : ℝ :=
  let gamma_tan := min 1 P.sigma
  let omega_tan :=
    min (P.sigma / kappa_L ^ 2) (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2))
  P.eta * indirectAlphaTilde P sigma_J L_f L_c kappa_g kappa_c *
    (1 - P.tau_null) * gamma_tan * omega_tan ^ 2 / indirectPiTilde P sigma_J kappa_g

/-- Definitional unfolding of `indirectGammaP`. -/
theorem indirectGammaP_def (P : IndirectParams) (sigma_J L_f L_c kappa_g kappa_c kappa_L : ℝ) :
    indirectGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L =
      let gamma_tan := min 1 P.sigma
      let omega_tan :=
        min (P.sigma / kappa_L ^ 2) (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2))
      P.eta * indirectAlphaTilde P sigma_J L_f L_c kappa_g kappa_c *
        (1 - P.tau_null) * gamma_tan * omega_tan ^ 2 / indirectPiTilde P sigma_J kappa_g := rfl

/-- Safe positive Lagrangian Hessian bound $\max\{1, L_f + \sqrt{c} (\kappa_g/\sigma_J) L_c\}$
for the LSMR dual multiplier update. -/
noncomputable def indirectKappaL (c_dim : ℕ) (sigma_J L_f L_c kappa_g : ℝ) : ℝ :=
  max 1 (L_f + Real.sqrt c_dim * (kappa_g / sigma_J) * L_c)

/-- Definitional unfolding of `indirectKappaL`. -/
theorem indirectKappaL_def (c_dim : ℕ) (sigma_J L_f L_c kappa_g : ℝ) :
    indirectKappaL c_dim sigma_J L_f L_c kappa_g =
      max 1 (L_f + Real.sqrt c_dim * (kappa_g / sigma_J) * L_c) := rfl

/-- Strict positivity of `indirectKappaL`. -/
theorem indirectKappaL_pos (c_dim : ℕ) (sigma_J L_f L_c kappa_g : ℝ) :
    0 < indirectKappaL c_dim sigma_J L_f L_c kappa_g :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- Positivity of `indirectGammaC` for admissible parameters and `0 ≤ L_f`, `0 ≤ L_c`. -/
theorem indirectGammaC_pos {P : IndirectParams} (hP : P.IsAdmissible)
    {sigma_J L_f L_c kappa_g kappa_c : ℝ} (hLf : 0 ≤ L_f) (hLc : 0 ≤ L_c) :
    0 < indirectGammaC P sigma_J L_f L_c kappa_g kappa_c :=
  mul_pos (mul_pos (mul_pos hP.eta_pos (indirectAlphaTilde_pos hP hLf hLc))
    (sub_pos.mpr hP.tau_norm_lt_one)) hP.rho_pos

/-- Positivity of `indirectGammaP` for admissible parameters, `0 ≤ L_f`, `0 ≤ L_c`, and
`0 < kappa_L`. -/
theorem indirectGammaP_pos {P : IndirectParams} (hP : P.IsAdmissible)
    {sigma_J L_f L_c kappa_g kappa_c kappa_L : ℝ} (hLf : 0 ≤ L_f) (hLc : 0 ≤ L_c)
    (hkappa_L : 0 < kappa_L) :
    0 < indirectGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L := by
  rw [indirectGammaP_def]
  have h1 : 0 < min 1 P.sigma := lt_min one_pos hP.sigma_pos
  have h2 : 0 < min (P.sigma / kappa_L ^ 2)
      (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2)) :=
    lt_min (div_pos hP.sigma_pos (sq_pos_of_pos hkappa_L))
      (div_pos hP.tau_tan_pos (Real.sqrt_pos.mpr (by positivity)))
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hP.eta_pos (indirectAlphaTilde_pos hP hLf hLc))
    (sub_pos.mpr hP.tau_null_lt_one)) h1) (sq_pos_of_pos h2))
    (indirectPiTilde_pos hP sigma_J kappa_g)

/-- Global outer iteration complexity bound $K$ for indirect primal-dual convergence. -/
noncomputable def indirectIterBound (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (sigma_J L_f L_c f_low kappa_g kappa_c kappa_L : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) : ℕ :=
  let Gamma_c := indirectGammaC P sigma_J L_f L_c kappa_g kappa_c
  let Gamma_p := indirectGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L
  Nat.ceil (((f x0 - f_low) / P.pi_init + ‖c x0‖) /
    (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2))) + 1

/-- Definitional unfolding of `indirectIterBound`. -/
theorem indirectIterBound_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (sigma_J L_f L_c f_low kappa_g kappa_c kappa_L : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) :
    indirectIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0 =
      let Gamma_c := indirectGammaC P sigma_J L_f L_c kappa_g kappa_c
      let Gamma_p := indirectGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L
      Nat.ceil (((f x0 - f_low) / P.pi_init + ‖c x0‖) /
        (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2))) + 1 := rfl

private lemma indirectIter_step_dec
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c kappa_L : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : IndirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} {Z : Matrix (Fin d) (Fin k_dim) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {pi_prev : ℝ}
    (hpi_lo : P.pi_init ≤ pi_prev) (hpi_hi : pi_prev ≤ indirectPiTilde P sigma_J kappa_g)
    (hRF : IsNullGradientProjector (jacobian c x) (∇ f x) (indirectMeritParam f c P x pi_prev)
      P.eps_p P.tau_null Z)
    (hnot : ¬ IsIndirectTerminated f c P.eps_c P.eps_p (Z * Zᵀ) x)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x + t • indirectSearchDir f c P dualUpdate Z x (indirectMeritParam f c P x pi_prev) ∈ X)
    (hkappa_L : 0 < kappa_L) (hH_norm : ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L) :
    let pi_k := indirectMeritParam f c P x pi_prev
    let x' := x + indirectStepSize f c P dualUpdate Z x pi_k •
      indirectSearchDir f c P dualUpdate Z x pi_k
    let Gamma_c := indirectGammaC P sigma_J L_f L_c kappa_g kappa_c
    let Gamma_p := indirectGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L
    (l2Merit f c pi_k x' - l2Merit f c pi_k x) / pi_k ≤
      -(min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) := by
  intro pi_k x' Gamma_c Gamma_p
  have hx : x ∈ X := by simpa using hseg 0 (left_mem_Icc.mpr zero_le_one)
  have hf_cd : ContDiffAt ℝ 2 f x := hBreg.contDiffOn_obj.contDiffAt (hBreg.isOpen.mem_nhds hx)
  have hc_cd : ContDiffAt ℝ 2 c x := hBreg.contDiffOn_con.contDiffAt (hBreg.isOpen.mem_nhds hx)
  have hpi_k_lo : P.pi_init ≤ pi_k := hpi_lo.trans (le_updateMeritParam_left _ _)
  have hpi_k_pos : 0 < pi_k := hP.pi_init_pos.trans_le hpi_k_lo
  set pi_tilde := indirectPiTilde P sigma_J kappa_g
  have hpi_tilde_pos : 0 < pi_tilde := indirectPiTilde_pos hP sigma_J kappa_g
  have hpi_k_hi : pi_k ≤ pi_tilde := indirectMeritParam_le hJreg P hP hx (hBreg.grad_le x hx) hpi_hi
  obtain ⟨harm, halpha_ge, -⟩ := indirect_armijo_terminates_and_ge hJreg hBreg P hP dualUpdate
    hpi_lo hpi_hi hRF hnot hseg hkappa_L hH_norm
  have hD_le := indirect_meritDirUpper_le hJreg P hP dualUpdate hx hf_cd hc_cd
    (hP.pi_init_pos.trans_le hpi_lo) hkappa_L hH_norm hRF
  dsimp only at hD_le
  set w_k := indirectTangentStep f c P dualUpdate Z x pi_k
  set alpha_k := indirectStepSize f c P dualUpdate Z x pi_k
  set alpha_tilde := indirectAlphaTilde P sigma_J L_f L_c kappa_g kappa_c
  have halpha_tilde_pos : 0 < alpha_tilde :=
    indirectAlphaTilde_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg
  have halpha_pos : 0 < alpha_k := halpha_tilde_pos.trans_le halpha_ge
  have hGc : 0 < Gamma_c := indirectGammaC_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg
  have hGp : 0 < Gamma_p := indirectGammaP_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg hkappa_L
  have heps_min : 0 < min P.eps_c (P.eps_p ^ 2) :=
    lt_min hP.eps_c_pos (sq_pos_of_pos hP.eps_p_pos)
  have hl2_diff : l2Merit f c pi_k x' - l2Merit f c pi_k x ≤
      P.eta * alpha_k * (-(1 - P.tau_null) * min 1 P.sigma * ‖w_k‖ ^ 2 -
        (1 - P.tau_norm) * P.rho * pi_k * ‖c x‖) := by
    have h1' := (isArmijoMeritStep_iff _ _ _ _ _ _ _).mp harm
    rw [mul_comm alpha_k P.eta] at h1'
    have h2 := mul_le_mul_of_nonneg_left hD_le (mul_nonneg hP.eta_pos.le halpha_pos.le)
    linarith
  have hdiv_le : (l2Merit f c pi_k x' - l2Merit f c pi_k x) / pi_k ≤
      -(P.eta * alpha_tilde * (((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * ‖w_k‖ ^ 2 +
        (1 - P.tau_norm) * P.rho * ‖c x‖)) := by
    have h1 := div_le_div_of_nonneg_right hl2_diff hpi_k_pos.le
    have h2 : P.eta * alpha_k * (-(1 - P.tau_null) * min 1 P.sigma * ‖w_k‖ ^ 2 -
          (1 - P.tau_norm) * P.rho * pi_k * ‖c x‖) / pi_k =
        -(P.eta * alpha_k * (((1 - P.tau_null) * min 1 P.sigma / pi_k) * ‖w_k‖ ^ 2 +
          (1 - P.tau_norm) * P.rho * ‖c x‖)) := by
      field_simp [hpi_k_pos.ne']; ring
    rw [h2] at h1
    refine h1.trans (neg_le_neg ?_)
    have hcoeff1_nn : 0 ≤ (1 - P.tau_null) * min 1 P.sigma :=
      mul_nonneg (sub_pos.mpr hP.tau_null_lt_one).le (lt_min one_pos hP.sigma_pos).le
    have hterm1 : ((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * ‖w_k‖ ^ 2 ≤
        ((1 - P.tau_null) * min 1 P.sigma / pi_k) * ‖w_k‖ ^ 2 := by gcongr
    have hinner_nn : 0 ≤ ((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * ‖w_k‖ ^ 2 +
        (1 - P.tau_norm) * P.rho * ‖c x‖ :=
      add_nonneg (mul_nonneg (div_nonneg hcoeff1_nn hpi_tilde_pos.le) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (sub_pos.mpr hP.tau_norm_lt_one).le hP.rho_pos.le) (norm_nonneg _))
    calc P.eta * alpha_tilde *
          (((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * ‖w_k‖ ^ 2 +
            (1 - P.tau_norm) * P.rho * ‖c x‖)
        ≤ P.eta * alpha_k *
            (((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * ‖w_k‖ ^ 2 +
              (1 - P.tau_norm) * P.rho * ‖c x‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left halpha_ge hP.eta_pos.le) hinner_nn
      _ ≤ P.eta * alpha_k *
            (((1 - P.tau_null) * min 1 P.sigma / pi_k) * ‖w_k‖ ^ 2 +
              (1 - P.tau_norm) * P.rho * ‖c x‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 le_rfl)
            (mul_nonneg hP.eta_pos.le halpha_pos.le)
  refine hdiv_le.trans (neg_le_neg ?_)
  rw [isIndirectTerminated_iff, not_and_or, not_le, not_le] at hnot
  rcases hnot with hcx_gt | hpg_gt
  · have hGc_le : Gamma_c * P.eps_c ≤ P.eta * alpha_tilde *
        (((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * ‖w_k‖ ^ 2 +
          (1 - P.tau_norm) * P.rho * ‖c x‖) := by
      have h1 : Gamma_c * P.eps_c = P.eta * alpha_tilde * ((1 - P.tau_norm) * P.rho * P.eps_c) := by
        dsimp only [Gamma_c, indirectGammaC, alpha_tilde]; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP.eta_pos.le halpha_tilde_pos.le)
      have h2 : (1 - P.tau_norm) * P.rho * P.eps_c ≤ (1 - P.tau_norm) * P.rho * ‖c x‖ :=
        mul_le_mul_of_nonneg_left hcx_gt.le
          (mul_nonneg (sub_pos.mpr hP.tau_norm_lt_one).le hP.rho_pos.le)
      have h3 : 0 ≤ ((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * ‖w_k‖ ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg (sub_pos.mpr hP.tau_null_lt_one).le
          (lt_min one_pos hP.sigma_pos).le) hpi_tilde_pos.le) (sq_nonneg _)
      linarith
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) heps_min.le hGc.le).trans hGc_le
  · obtain ⟨-, hw_len, -⟩ :=
      indirectTangentStep_spec P hP dualUpdate hf_cd hc_cd hkappa_L hH_norm hRF hpg_gt
    let omega_tan :=
      min (P.sigma / kappa_L ^ 2) (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2))
    have homega_pos : 0 < omega_tan :=
      lt_min (div_pos hP.sigma_pos (sq_pos_of_pos hkappa_L))
        (div_pos hP.tau_tan_pos (Real.sqrt_pos.mpr (by positivity)))
    have hw_sq : omega_tan ^ 2 * P.eps_p ^ 2 ≤ ‖w_k‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg homega_pos.le hP.eps_p_pos.le)
        ((mul_le_mul_of_nonneg_left hpg_gt.le homega_pos.le).trans hw_len) 2
    have hGp_le : Gamma_p * P.eps_p ^ 2 ≤ P.eta * alpha_tilde *
        (((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * ‖w_k‖ ^ 2 +
          (1 - P.tau_norm) * P.rho * ‖c x‖) := by
      have h1 : Gamma_p * P.eps_p ^ 2 = P.eta * alpha_tilde *
          (((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * (omega_tan ^ 2 * P.eps_p ^ 2)) := by
        dsimp only [Gamma_p, indirectGammaP, alpha_tilde, pi_tilde, omega_tan]; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP.eta_pos.le halpha_tilde_pos.le)
      have h2 : ((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * (omega_tan ^ 2 * P.eps_p ^ 2) ≤
          ((1 - P.tau_null) * min 1 P.sigma / pi_tilde) * ‖w_k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hw_sq (div_nonneg (mul_nonneg
          (sub_pos.mpr hP.tau_null_lt_one).le (lt_min one_pos hP.sigma_pos).le) hpi_tilde_pos.le)
      have h3 : 0 ≤ (1 - P.tau_norm) * P.rho * ‖c x‖ :=
        mul_nonneg (mul_nonneg (sub_pos.mpr hP.tau_norm_lt_one).le hP.rho_pos.le) (norm_nonneg _)
      linarith
    exact (mul_le_mul (min_le_right _ _) (min_le_right _ _) heps_min.le hGp.le).trans hGp_le

/-- Global $O(\max\{\varepsilon_c^{-1}, \varepsilon_p^{-2}\})$ convergence of `indirectIter`:
under Jacobian regularity (`IsJacobianRegularOn`), basic regularity (`IsBasicRegularity`),
admissible parameters, a null-gradient range-finder `rangeFinder`, and bounded Lagrangian
Hessians along active pre-termination iterates starting from $x_0 \in X$, `indirectIter` reaches
an iterate satisfying both `IsIndirectTerminated` and `IsDirectTerminated` (hence an
$(\varepsilon_c, \varepsilon_p)$-KKT stationary point) in at most `K = indirectIterBound`
iterations. -/
theorem indirectIter_convergence
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c kappa_L : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : IndirectParams) (hP : P.IsAdmissible)
    (rangeFinder : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) (hx0 : x0 ∈ X) (hkappa_L : 0 < kappa_L)
    (hRF : ∀ x ∈ X, ∀ pi > 0,
      IsNullGradientProjector (jacobian c x) (∇ f x) pi P.eps_p P.tau_null (rangeFinder x pi).2)
    (hdual_hess : ∀ x ∈ X, ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L)
    (hseg : ∀ k < indirectIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0,
      (∀ j ≤ k,
        let stj := indirectIter f c P rangeFinder dualUpdate x0 j
        let pij := indirectMeritParam f c P stj.1 stj.2
        ¬ IsIndirectTerminated f c P.eps_c P.eps_p
          ((rangeFinder stj.1 pij).2 * (rangeFinder stj.1 pij).2ᵀ) stj.1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let stk := indirectIter f c P rangeFinder dualUpdate x0 k
        let pik := indirectMeritParam f c P stk.1 stk.2
        stk.1 + t • indirectSearchDir f c P dualUpdate (rangeFinder stk.1 pik).2 stk.1 pik ∈ X) :
    ∃ k < indirectIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0,
      let stk := indirectIter f c P rangeFinder dualUpdate x0 k
      let pik := indirectMeritParam f c P stk.1 stk.2
      let Zk := (rangeFinder stk.1 pik).2
      IsIndirectTerminated f c P.eps_c P.eps_p (Zk * Zkᵀ) stk.1 ∧
        IsDirectTerminated f c P.eps_c P.eps_p stk.1 ∧
        ∃ lam : EuclideanSpace ℝ (Fin c_dim),
          IsEpsKKTStationary c f P.eps_c P.eps_p stk.1 lam := by
  let K := indirectIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0
  let Gamma_c := indirectGammaC P sigma_J L_f L_c kappa_g kappa_c
  let Gamma_p := indirectGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L
  have hdelta_pos : 0 < min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2) :=
    mul_pos (lt_min (indirectGammaC_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg)
      (indirectGammaP_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg hkappa_L))
      (lt_min hP.eps_c_pos (sq_pos_of_pos hP.eps_p_pos))
  let xSeq (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
    (indirectIter f c P rangeFinder dualUpdate x0 k).1
  let piPrevSeq (k : ℕ) : ℝ := (indirectIter f c P rangeFinder dualUpdate x0 k).2
  let piCurSeq (k : ℕ) : ℝ := indirectMeritParam f c P (xSeq k) (piPrevSeq k)
  let ZSeq (k : ℕ) := rangeFinder (xSeq k) (piCurSeq k)
  by_contra hfail
  have hnot_all : ∀ j < K,
      ¬ IsIndirectTerminated f c P.eps_c P.eps_p ((ZSeq j).2 * (ZSeq j).2ᵀ) (xSeq j) := by
    classical
    intro j hj hterm
    let termPred : ℕ → Prop := fun i ↦
      IsIndirectTerminated f c P.eps_c P.eps_p ((ZSeq i).2 * (ZSeq i).2ᵀ) (xSeq i)
    have hex_m : ∃ i : ℕ, termPred i := ⟨j, hterm⟩
    let m0 := Nat.find hex_m
    have hm0_lt : m0 < K := (Nat.find_min' hex_m hterm).trans_lt hj
    have hm0_term : termPred m0 := Nat.find_spec hex_m
    have hm0_mem : xSeq m0 ∈ X := by
      rcases Nat.eq_zero_or_pos m0 with hm0_zero | hm0_pos
      · rw [hm0_zero]; exact hx0
      · set m0' := m0 - 1
        have hm0_succ : m0 = m0' + 1 := (Nat.succ_pred_eq_of_pos hm0_pos).symm
        have hnot_prev : ∀ i ≤ m0', ¬ termPred i := fun i hi ↦
          Nat.find_min hex_m (Nat.lt_of_le_of_lt hi (by omega))
        have hnot' := hnot_prev m0' le_rfl
        let α' := indirectStepSize f c P dualUpdate (ZSeq m0').2 (xSeq m0') (piCurSeq m0')
        have hmem_succ := hseg m0' (by change m0' < K; omega) hnot_prev α'
          ⟨pow_nonneg hP.theta_pos.le _, pow_le_one₀ hP.theta_pos.le hP.theta_lt_one.le⟩
        have hx_succ : xSeq (m0' + 1) = xSeq m0' + α' •
            indirectSearchDir f c P dualUpdate (ZSeq m0').2 (xSeq m0') (piCurSeq m0') := by
          dsimp only [xSeq]
          rw [indirectIter_succ,
            indirectStateStep_of_not_terminated f c P rangeFinder dualUpdate hnot']
        rw [hm0_succ, hx_succ]; exact hmem_succ
    have hpi0_pos : 0 < piCurSeq m0 :=
      (hP.pi_init_pos.trans_le (indirectIter_pi_mono f c P rangeFinder dualUpdate x0 m0).1).trans_le
        (le_updateMeritParam_left _ _)
    have happrox0 := (hRF (xSeq m0) hm0_mem (piCurSeq m0) hpi0_pos).1
    have hdir0 := isDirectTerminated_of_isIndirectTerminated happrox0 hm0_term
    exact hfail ⟨m0, hm0_lt, hm0_term, hdir0,
      (isDirectTerminated_iff_exists_isEpsKKTStationary f c _).mp hdir0⟩
  have hseg_all : ∀ k < K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      xSeq k + t • indirectSearchDir f c P dualUpdate (ZSeq k).2 (xSeq k) (piCurSeq k) ∈ X :=
    fun k hk ↦ hseg k hk fun j hj ↦ hnot_all j (hj.trans_lt hk)
  let pi_tilde := indirectPiTilde P sigma_J kappa_g
  have hpi_bounds : ∀ k ≤ K, P.pi_init ≤ piPrevSeq k ∧ piPrevSeq k ≤ pi_tilde := by
    intro k hk
    induction k with
    | zero => exact ⟨le_rfl, pi_init_le_indirectPiTilde P sigma_J kappa_g⟩
    | succ k ih =>
      obtain ⟨ih_lo, ih_hi⟩ := ih (Nat.le_of_succ_le hk)
      have hxk : xSeq k ∈ X := by
        simpa using hseg_all k hk 0 (left_mem_Icc.mpr zero_le_one)
      dsimp only [piPrevSeq]
      rw [indirectIter_succ,
        indirectStateStep_of_not_terminated f c P rangeFinder dualUpdate (hnot_all k hk)]
      exact ⟨ih_lo.trans (le_updateMeritParam_left _ _),
        indirectMeritParam_le hJreg P hP hxk (hBreg.grad_le _ hxk) ih_hi⟩
  have hx_mem : ∀ k ≤ K, xSeq k ∈ X := by
    intro k hk
    rcases lt_or_eq_of_le hk with hk_lt | rfl
    · simpa using hseg_all k hk_lt 0 (left_mem_Icc.mpr zero_le_one)
    · have hK_pos : 0 < K := Nat.succ_pos _
      let m := K - 1
      have hm_lt : m < K := Nat.sub_lt hK_pos Nat.one_pos
      have hm_succ : m + 1 = K := Nat.sub_add_cancel hK_pos
      dsimp only [xSeq]
      rw [← hm_succ, indirectIter_succ,
        indirectStateStep_of_not_terminated f c P rangeFinder dualUpdate (hnot_all m hm_lt)]
      exact hseg_all m hm_lt _
        ⟨pow_nonneg hP.theta_pos.le _, pow_le_one₀ hP.theta_pos.le hP.theta_lt_one.le⟩
  let piSeq (k : ℕ) : ℝ := (indirectIter f c P rangeFinder dualUpdate x0 (k + 1)).2
  have hpiSeq_bounds : ∀ k < K, P.pi_init ≤ piSeq k ∧ piSeq k ≤ pi_tilde := fun k hk ↦
    hpi_bounds (k + 1) hk
  have hstep_dec : ∀ k < K,
      (l2Merit f c (piSeq k) (xSeq (k + 1)) - l2Merit f c (piSeq k) (xSeq k)) / piSeq k ≤
        -(min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) := by
    intro k hk
    have hnotk := hnot_all k hk
    have hxk := hx_mem k hk.le
    obtain ⟨hpk_lo, hpk_hi⟩ := hpi_bounds k hk.le
    have hstep_eq : indirectIter f c P rangeFinder dualUpdate x0 (k + 1) =
        let pi_k := piCurSeq k
        let Z := (ZSeq k).2
        (xSeq k + indirectStepSize f c P dualUpdate Z (xSeq k) pi_k •
          indirectSearchDir f c P dualUpdate Z (xSeq k) pi_k, pi_k) := by
      rw [indirectIter_succ,
        indirectStateStep_of_not_terminated f c P rangeFinder dualUpdate hnotk]
    have hpi_eq : piSeq k = piCurSeq k := congrArg Prod.snd hstep_eq
    have hx_eq : xSeq (k + 1) = xSeq k + indirectStepSize f c P dualUpdate (ZSeq k).2 (xSeq k)
        (piCurSeq k) • indirectSearchDir f c P dualUpdate (ZSeq k).2 (xSeq k) (piCurSeq k) :=
      congrArg Prod.fst hstep_eq
    have hpi_k_pos : 0 < piCurSeq k :=
      hP.pi_init_pos.trans_le (hpi_eq ▸ (hpiSeq_bounds k hk).1)
    have hRF_k := hRF (xSeq k) hxk (piCurSeq k) hpi_k_pos
    have hdec := indirectIter_step_dec hJreg hBreg P hP dualUpdate hpk_lo hpk_hi hRF_k hnotk
      (hseg_all k hk) hkappa_L (hdual_hess _ hxk)
    dsimp only at hdec
    rwa [hpi_eq, hx_eq]
  have hsum_ub : (∑ k ∈ Finset.range K,
      (l2Merit f c (piSeq k) (xSeq (k + 1)) - l2Merit f c (piSeq k) (xSeq k)) / piSeq k) ≤
      -(K : ℝ) * (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) := by
    calc (∑ k ∈ Finset.range K,
          (l2Merit f c (piSeq k) (xSeq (k + 1)) - l2Merit f c (piSeq k) (xSeq k)) / piSeq k)
        ≤ ∑ _k ∈ Finset.range K, -(min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) :=
          Finset.sum_le_sum fun k hk ↦ hstep_dec k (Finset.mem_range.mp hk)
      _ = -(K : ℝ) * (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul, neg_mul]
  let xSeq' (k : ℕ) : EuclideanSpace ℝ (Fin d) := if k ≤ K then xSeq k else xSeq K
  let piSeq' (k : ℕ) : ℝ := if k < K then piSeq k else pi_tilde
  have htel := sum_merit_diff_div_ge_telescope f c xSeq' piSeq' P.pi_init f_low hP.pi_init_pos
    (fun k ↦ by
      dsimp only [piSeq']; by_cases hk : k < K <;> simp only [hk, ↓reduceIte]
      · exact (hpiSeq_bounds k hk).1
      · exact pi_init_le_indirectPiTilde P sigma_J kappa_g)
    (fun k ↦ by
      dsimp only [piSeq']
      by_cases hk1 : k < K <;> by_cases hk2 : k + 1 < K <;> simp only [hk1, hk2, ↓reduceIte]
      · exact (indirectIter_pi_mono f c P rangeFinder dualUpdate x0 (k + 1)).2
      · exact (hpiSeq_bounds k hk1).2
      · exact absurd (Nat.lt_of_succ_lt hk2) hk1
      · exact le_rfl)
    (fun k ↦ by
      dsimp only [xSeq']; split_ifs with hk
      · exact hBreg.obj_ge _ (hx_mem k hk)
      · exact hBreg.obj_ge _ (hx_mem K le_rfl)) K
  have hsum_eq : ∑ k ∈ Finset.range K,
        (l2Merit f c (piSeq' k) (xSeq' (k + 1)) - l2Merit f c (piSeq' k) (xSeq' k)) / piSeq' k =
      ∑ k ∈ Finset.range K,
        (l2Merit f c (piSeq k) (xSeq (k + 1)) - l2Merit f c (piSeq k) (xSeq k)) / piSeq k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < K := Finset.mem_range.mp hk
    simp only [piSeq', xSeq', hk_lt, hk_lt.le, Nat.succ_le_of_lt hk_lt, ↓reduceIte]
  rw [hsum_eq] at htel
  have hx0_eq : xSeq' 0 = x0 := by simp [xSeq', xSeq]
  rw [hx0_eq] at htel
  have hcomb : -(K : ℝ) * (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) ≥
      (f_low - f x0) / P.pi_init - ‖c x0‖ := htel.trans hsum_ub
  have hle_M : (K : ℝ) ≤ ((f x0 - f_low) / P.pi_init + ‖c x0‖) /
      (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) := by
    have heq : (f_low - f x0) / P.pi_init - ‖c x0‖ = -((f x0 - f_low) / P.pi_init + ‖c x0‖) := by
      ring
    rw [heq, neg_mul] at hcomb
    rw [le_div_iff₀ hdelta_pos]
    linarith
  have hlt_K : ((f x0 - f_low) / P.pi_init + ‖c x0‖) /
      (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) < (K : ℝ) := by
    dsimp only [K, indirectIterBound]
    rw [Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  exact hlt_K.not_ge hle_M

/-- Global convergence of `indirectIter` specialized to the constructive Krylov Range-Finder
(`krylovNullBasis`). -/
theorem indirectIter_convergence_krylov
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c kappa_L : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : IndirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) (hx0 : x0 ∈ X) (hkappa_L : 0 < kappa_L)
    (hdual_hess : ∀ x ∈ X, ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L)
    (hseg : ∀ k < indirectIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0,
      (∀ j ≤ k,
        let rf : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ :=
          fun x pi ↦ krylovNullBasis (jacobian c x) (∇ f x) pi P.eps_p P.tau_null
        let stj := indirectIter f c P rf dualUpdate x0 j
        let pij := indirectMeritParam f c P stj.1 stj.2
        ¬ IsIndirectTerminated f c P.eps_c P.eps_p
          ((rf stj.1 pij).2 * (rf stj.1 pij).2ᵀ) stj.1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let rf : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ :=
          fun x pi ↦ krylovNullBasis (jacobian c x) (∇ f x) pi P.eps_p P.tau_null
        let stk := indirectIter f c P rf dualUpdate x0 k
        let pik := indirectMeritParam f c P stk.1 stk.2
        stk.1 + t • indirectSearchDir f c P dualUpdate (rf stk.1 pik).2 stk.1 pik ∈ X) :
    ∃ k < indirectIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0,
      let rf : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ :=
        fun x pi ↦ krylovNullBasis (jacobian c x) (∇ f x) pi P.eps_p P.tau_null
      let stk := indirectIter f c P rf dualUpdate x0 k
      let pik := indirectMeritParam f c P stk.1 stk.2
      let Zk := (rf stk.1 pik).2
      IsIndirectTerminated f c P.eps_c P.eps_p (Zk * Zkᵀ) stk.1 ∧
        IsDirectTerminated f c P.eps_c P.eps_p stk.1 ∧
        ∃ lam : EuclideanSpace ℝ (Fin c_dim),
          IsEpsKKTStationary c f P.eps_c P.eps_p stk.1 lam :=
  indirectIter_convergence hJreg hBreg P hP
    (fun x pi ↦ krylovNullBasis (jacobian c x) (∇ f x) pi P.eps_p P.tau_null) dualUpdate
    x0 hx0 hkappa_L
    (fun x _ _ hpi ↦ krylovNullBasis_spec (jacobian c x) (∇ f x) hpi hP.tau_null_pos)
    hdual_hess hseg

/-- Global convergence of `indirectIter` specialized to the constructive Krylov Range-Finder
(`krylovNullBasis`) and `t_dual`-step CR/LSMR dual multipliers (`inexactLSMRMultiplier`). -/
theorem indirectIter_convergence_krylov_lsmr
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : IndirectParams) (hP : P.IsAdmissible) (t_dual : ℕ)
    (x0 : EuclideanSpace ℝ (Fin d)) (hx0 : x0 ∈ X)
    (hseg : ∀ k < indirectIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c
        (indirectKappaL c_dim sigma_J L_f L_c kappa_g) x0,
      (∀ j ≤ k,
        let rf : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ :=
          fun x pi ↦ krylovNullBasis (jacobian c x) (∇ f x) pi P.eps_p P.tau_null
        let du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim) :=
          fun x ↦ inexactLSMRMultiplier (jacobian c x) (∇ f x) t_dual
        let stj := indirectIter f c P rf du x0 j
        let pij := indirectMeritParam f c P stj.1 stj.2
        ¬ IsIndirectTerminated f c P.eps_c P.eps_p
          ((rf stj.1 pij).2 * (rf stj.1 pij).2ᵀ) stj.1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let rf : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ :=
          fun x pi ↦ krylovNullBasis (jacobian c x) (∇ f x) pi P.eps_p P.tau_null
        let du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim) :=
          fun x ↦ inexactLSMRMultiplier (jacobian c x) (∇ f x) t_dual
        let stk := indirectIter f c P rf du x0 k
        let pik := indirectMeritParam f c P stk.1 stk.2
        stk.1 + t • indirectSearchDir f c P du (rf stk.1 pik).2 stk.1 pik ∈ X) :
    ∃ k < indirectIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c
        (indirectKappaL c_dim sigma_J L_f L_c kappa_g) x0,
      let rf : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ :=
        fun x pi ↦ krylovNullBasis (jacobian c x) (∇ f x) pi P.eps_p P.tau_null
      let du : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim) :=
        fun x ↦ inexactLSMRMultiplier (jacobian c x) (∇ f x) t_dual
      let stk := indirectIter f c P rf du x0 k
      let pik := indirectMeritParam f c P stk.1 stk.2
      let Zk := (rf stk.1 pik).2
      IsIndirectTerminated f c P.eps_c P.eps_p (Zk * Zkᵀ) stk.1 ∧
        IsDirectTerminated f c P.eps_c P.eps_p stk.1 ∧
        ∃ lam : EuclideanSpace ℝ (Fin c_dim),
          IsEpsKKTStationary c f P.eps_c P.eps_p stk.1 lam :=
  indirectIter_convergence_krylov hJreg hBreg P hP
    (fun x ↦ inexactLSMRMultiplier (jacobian c x) (∇ f x) t_dual) x0 hx0
    (indirectKappaL_pos c_dim sigma_J L_f L_c kappa_g)
    (fun x hx ↦ by
      have hlam : ‖inexactLSMRMultiplier (jacobian c x) (∇ f x) t_dual‖ ≤ kappa_g / sigma_J :=
        (norm_inexactLSMRMultiplier_le hJreg hx (∇ f x) t_dual).trans
          (div_le_div_of_nonneg_right (hBreg.grad_le x hx) hJreg.sigma_pos.le)
      have h1 := norm_lagrangianHessian_le hBreg hx hlam
      simp only [Fintype.card_fin] at h1
      exact h1.trans (le_max_right _ _))
    hseg

end IndirectAnalysis

/-! ### 2. Non-Vacuity Witness on a Nonconvex Nonlinear Problem in $\mathbb{R}^3$ -/

section Witness

/-- **Full `indirectIter` nonconvex `Fin 3 → Fin 2` trajectory witness**: on the indefinite
quadratic objective `fin3Obj` and nonlinear constraint map `fin3Con` on `fin3Ball`, starting from
the infeasible point $x_0 = (1/4, 0, 0) \in X$, admissible parameters `P`, the constructive Krylov
Range-Finder `krylovNullBasis`, and `1`-step CR/LSMR multipliers satisfy every hypothesis of
`indirectIter_convergence`: `x_0` is non-terminated, `krylovNullBasis` yields a valid
`IsNullGradientProjector`,
the normal residual and LSMR multiplier bounds hold, all `k` iterates and step segments remain
inside `fin3Ball`, step $0$ reaches $(0, 0, 0)$ where `IsIndirectTerminated`, `IsDirectTerminated`,
and `IsEpsKKTStationary` hold, and both `indirectGammaC, indirectGammaP > 0`. -/
theorem exists_indirect_nonconvex_witness_fin3 :
    ∃ (P : IndirectParams) (x0 : EuclideanSpace ℝ (Fin 3)),
      let rf : EuclideanSpace ℝ (Fin 3) → ℝ → Σ k_dim : ℕ, Matrix (Fin 3) (Fin k_dim) ℝ :=
        fun x pi ↦ krylovNullBasis (jacobian fin3Con x) (∇ fin3Obj x) pi P.eps_p P.tau_null
      let du : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
        fun x ↦ inexactLSMRMultiplier (jacobian fin3Con x) (∇ fin3Obj x) 1
      let pi0 := indirectMeritParam fin3Obj fin3Con P x0 P.pi_init
      let Z0 := (rf x0 pi0).2
      P.IsAdmissible ∧ x0 ∈ fin3Ball ∧
      ¬ IsIndirectTerminated fin3Obj fin3Con P.eps_c P.eps_p (Z0 * Z0ᵀ) x0 ∧
      IsNullGradientProjector (jacobian fin3Con x0) (∇ fin3Obj x0) pi0 P.eps_p P.tau_null Z0 ∧
      ‖du x0‖ ≤ 1 ∧
      meritDirUpper fin3Obj fin3Con x0 (indirectSearchDir fin3Obj fin3Con P du Z0 x0 pi0) pi0 < 0 ∧
      (∀ k : ℕ, (indirectIter fin3Obj fin3Con P rf du x0 k).1 ∈ fin3Ball) ∧
      (∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let stk := indirectIter fin3Obj fin3Con P rf du x0 k
        let pik := indirectMeritParam fin3Obj fin3Con P stk.1 stk.2
        stk.1 + t • indirectSearchDir fin3Obj fin3Con P du (rf stk.1 pik).2 stk.1 pik ∈
          fin3Ball) ∧
      (indirectIter fin3Obj fin3Con P rf du x0 1).1 = 0 ∧
      let st1 := indirectIter fin3Obj fin3Con P rf du x0 1
      let pi1 := indirectMeritParam fin3Obj fin3Con P st1.1 st1.2
      let Z1 := (rf st1.1 pi1).2
      IsIndirectTerminated fin3Obj fin3Con P.eps_c P.eps_p (Z1 * Z1ᵀ) st1.1 ∧
      IsDirectTerminated fin3Obj fin3Con P.eps_c P.eps_p st1.1 ∧
      (∃ lam : EuclideanSpace ℝ (Fin 2),
        IsEpsKKTStationary fin3Con fin3Obj P.eps_c P.eps_p st1.1 lam) ∧
      0 < indirectGammaC P 1 1 (1 / 4) 1 2 ∧
      0 < indirectGammaP P 1 1 (1 / 4) 1 2 (indirectKappaL 2 1 1 (1 / 4) 1) := by
  let P : IndirectParams :=
    { eps_c := 1 / 8, eps_p := 1 / 8, tau_tan := 1 / 2, tau_norm := 1 / 2, tau_null := 1 / 2,
      sigma := 1 / 2, pi_init := 1, rho := 1 / 2, eta := 1 / 4, theta := 1 / 2 }
  have hP : P.IsAdmissible := by rw [IndirectParams.isAdmissible_iff]; dsimp only [P]; norm_num
  let rf : EuclideanSpace ℝ (Fin 3) → ℝ → Σ k_dim : ℕ, Matrix (Fin 3) (Fin k_dim) ℝ :=
    fun x pi ↦ krylovNullBasis (jacobian fin3Con x) (∇ fin3Obj x) pi P.eps_p P.tau_null
  let du : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ inexactLSMRMultiplier (jacobian fin3Con x) (∇ fin3Obj x) 1
  let x0 : EuclideanSpace ℝ (Fin 3) := (1 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hnx0 : ‖x0‖ = 1 / 4 := by norm_num [x0, norm_smul, PiLp.norm_single]
  have hx0 : x0 ∈ fin3Ball := by rw [fin3Ball_mem_iff, hnx0]; norm_num
  have hc_x0 : fin3Con x0 = (1 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [fin3Con_apply, x0, EuclideanSpace.single]
  have hnorm_c_x0 : ‖fin3Con x0‖ = 1 / 4 := by rw [hc_x0, norm_smul, PiLp.norm_single]; norm_num
  have hJ0 : jacobian fin3Con x0 = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]] := by
    rw [fin3Con_jacobian x0]; simp [x0, EuclideanSpace.single]
  have hgrad_x0 : ∇ fin3Obj x0 = x0 := by
    rw [fin3Obj_grad x0]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [x0, EuclideanSpace.single]
  have hJ0x0 : (jacobian fin3Con x0).toEuclideanLin x0 = fin3Con x0 := by
    rw [hJ0, hc_x0]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [x0, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hJ0Tx0 : (jacobian fin3Con x0)ᵀ.toEuclideanLin (fin3Con x0) = x0 := by
    rw [hJ0, hc_x0]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [x0, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hH0x0 : ((jacobian fin3Con x0)ᵀ * jacobian fin3Con x0).toEuclideanLin x0 = x0 := by
    have hcomp : ((jacobian fin3Con x0)ᵀ * jacobian fin3Con x0).toEuclideanLin x0 =
        (jacobian fin3Con x0)ᵀ.toEuclideanLin ((jacobian fin3Con x0).toEuclideanLin x0) := by
      apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
    rw [hcomp, hJ0x0, hJ0Tx0]
  have hv0 : inexactNormalCR (jacobian fin3Con x0) (fin3Con x0) P.tau_norm = -x0 := by
    let H0 := (jacobian fin3Con x0)ᵀ * jacobian fin3Con x0
    let g0 := (jacobian fin3Con x0)ᵀ.toEuclideanLin (fin3Con x0)
    have hnot0_term : ¬ IsInexactNormalTerm (jacobian fin3Con x0) (fin3Con x0) P.tau_norm 0 := by
      simp only [isInexactNormalTerm_iff, Matrix.crState_zero, map_zero, zero_add, hnorm_c_x0]
      norm_num [P]
    have hzeta0 : Matrix.crZeta H0 g0 0 = 1 := by
      rw [Matrix.crZeta_def, Matrix.crState_zero]; dsimp only [g0, H0]
      rw [hJ0Tx0, map_neg, hH0x0, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_self_eq_norm_sq, norm_neg, hnx0]
      norm_num
    have hd1_eq : (Matrix.crState H0 g0 1).d = -x0 := by
      rw [Matrix.crState_succ_d, Matrix.crState_zero, zero_add, hzeta0, one_smul]
      exact congrArg Neg.neg hJ0Tx0
    have h1_term : IsInexactNormalTerm (jacobian fin3Con x0) (fin3Con x0) P.tau_norm 1 := by
      rw [isInexactNormalTerm_iff]
      change ‖(jacobian fin3Con x0).toEuclideanLin (Matrix.crState H0 g0 1).d + fin3Con x0‖ ≤ _
      rw [hd1_eq, map_neg, hJ0x0, neg_add_cancel, norm_zero]
      exact mul_nonneg hP.tau_norm_pos.le (norm_nonneg _)
    have hex_term : ∃ t : ℕ, IsInexactNormalTerm (jacobian fin3Con x0) (fin3Con x0) P.tau_norm t :=
      ⟨1, h1_term⟩
    have hsteps : inexactNormalCRSteps (jacobian fin3Con x0) (fin3Con x0) P.tau_norm = 1 := by
      classical
      rw [inexactNormalCRSteps_def]; simp only [hex_term, ↓reduceDIte]
      have hle : Nat.find hex_term ≤ 1 := Nat.find_min' hex_term h1_term
      have hne0 : Nat.find hex_term ≠ 0 := fun h0 ↦ hnot0_term (h0 ▸ Nat.find_spec hex_term)
      omega
    rw [inexactNormalCR_def, hsteps]; exact hd1_eq
  have hinn : ⟪∇ fin3Obj x0, -x0⟫_ℝ = -(1 / 16 : ℝ) := by
    rw [hgrad_x0, inner_neg_right, real_inner_self_eq_norm_sq, hnx0]; norm_num
  have hpi0 : indirectMeritParam fin3Obj fin3Con P x0 P.pi_init = 1 := by
    have hcx_ne : fin3Con x0 ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hnorm_c_x0; norm_num at hnorm_c_x0
    rw [indirectMeritParam_apply, updateMeritParam_apply, indirectMeritTrial_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hcx_ne, hv0, hinn, hnorm_c_x0]
    dsimp only [P]; norm_num
  have hpi0_pos : 0 < indirectMeritParam fin3Obj fin3Con P x0 P.pi_init := by
    rw [hpi0]; exact one_pos
  let pi0 := indirectMeritParam fin3Obj fin3Con P x0 P.pi_init
  let Z0 := (rf x0 pi0).2
  have hRF0 : IsNullGradientProjector (jacobian fin3Con x0) (∇ fin3Obj x0) pi0 P.eps_p P.tau_null
      Z0 :=
    krylovNullBasis_spec (jacobian fin3Con x0) (∇ fin3Obj x0) hpi0_pos hP.tau_null_pos
  have hnot0 : ¬ IsIndirectTerminated fin3Obj fin3Con P.eps_c P.eps_p (Z0 * Z0ᵀ) x0 := by
    rw [isIndirectTerminated_iff, not_and_or, not_le]; left; rw [hnorm_c_x0]; norm_num [P]
  have hlsmr0 : ‖du x0‖ ≤ 1 := by
    have h1 := norm_inexactLSMRMultiplier_le fin3_isJacobianRegularOn hx0 (∇ fin3Obj x0) 1
    have h2 := fin3_isBasicRegularity.grad_le x0 hx0
    linarith
  have hPg0 : (Z0 * Z0ᵀ).toEuclideanLin (∇ fin3Obj x0) = 0 := by
    let H0 := (jacobian fin3Con x0)ᵀ * jacobian fin3Con x0
    have hpi0' : pi0 = 1 := hpi0
    have hH0x0' : H0.toEuclideanLin x0 = x0 := hH0x0
    have hnot_k0 : ¬ IsKrylovNullTerm (jacobian fin3Con x0) (∇ fin3Obj x0) pi0 P.eps_p P.tau_null
        0 := by
      simp only [isKrylovNullTerm_iff, Module.End.krylovSubspace_zero,
        Submodule.bot_orthogonal_eq_top, Submodule.starProjection_top,
        ContinuousLinearMap.id_apply, hgrad_x0, hJ0x0, hnorm_c_x0,
        real_inner_self_eq_norm_sq, hnx0, hpi0']
      push Not; constructor <;> norm_num [P]
    have hx0_K1 : ∇ fin3Obj x0 ∈
        Module.End.krylovSubspace H0.toEuclideanLin (H0.toEuclideanLin (∇ fin3Obj x0)) 1 := by
      rw [hgrad_x0, hH0x0']
      exact Module.End.mem_krylovSubspace_self (le_refl 1)
    have hk1_term : IsKrylovNullTerm (jacobian fin3Con x0) (∇ fin3Obj x0) pi0 P.eps_p P.tau_null
        1 := by
      rw [isKrylovNullTerm_iff]; dsimp only
      have hproj0 : ((Module.End.krylovSubspace H0.toEuclideanLin
          (H0.toEuclideanLin (∇ fin3Obj x0)) 1)ᗮ).starProjection (∇ fin3Obj x0) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).mpr
          (by rw [Submodule.orthogonal_orthogonal]; exact hx0_K1)
      rw [hproj0, norm_zero]
      exact Or.inr hP.eps_p_pos.le
    have hex_k : ∃ t : ℕ, IsKrylovNullTerm (jacobian fin3Con x0) (∇ fin3Obj x0) pi0 P.eps_p
        P.tau_null t := ⟨1, hk1_term⟩
    have hksteps : krylovNullSteps (jacobian fin3Con x0) (∇ fin3Obj x0) pi0 P.eps_p P.tau_null =
        1 := by
      classical
      rw [krylovNullSteps_def]; simp only [hex_k, ↓reduceDIte]
      have hle : Nat.find hex_k ≤ 1 := Nat.find_min' hex_k hk1_term
      have hne0 : Nat.find hex_k ≠ 0 := fun h0 ↦ hnot_k0 (h0 ▸ Nat.find_spec hex_k)
      omega
    have hZ0_proj : (Z0 * Z0ᵀ).toEuclideanLin (∇ fin3Obj x0) =
        ((Module.End.krylovSubspace H0.toEuclideanLin
          (H0.toEuclideanLin (∇ fin3Obj x0)) 1)ᗮ).starProjection (∇ fin3Obj x0) := by
      let tStar := krylovNullSteps (jacobian fin3Con x0) (∇ fin3Obj x0) pi0 P.eps_p P.tau_null
      let WStar :=
        (Module.End.krylovSubspace H0.toEuclideanLin (H0.toEuclideanLin (∇ fin3Obj x0)) tStar)ᗮ
      have h1 : (Z0 * Z0ᵀ).toEuclideanLin (∇ fin3Obj x0) =
          WStar.starProjection (∇ fin3Obj x0) :=
        orthBasisMatrix_mul_transpose_toEuclideanLin WStar (∇ fin3Obj x0)
      exact h1.trans (congrArg (fun t ↦
        ((Module.End.krylovSubspace H0.toEuclideanLin
          (H0.toEuclideanLin (∇ fin3Obj x0)) t)ᗮ).starProjection (∇ fin3Obj x0)) hksteps)
    rw [hZ0_proj]
    exact (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (by rw [Submodule.orthogonal_orthogonal]; exact hx0_K1)
  have hw0 : indirectTangentStep fin3Obj fin3Con P du Z0 x0 pi0 = 0 := by
    rw [indirectTangentStep_apply, hPg0, norm_zero]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hP.eps_p_pos.le h
  have hp0 : indirectSearchDir fin3Obj fin3Con P du Z0 x0 pi0 = -x0 := by
    rw [indirectSearchDir_apply, hv0, hw0, add_zero]
  have hD0 : meritDirUpper fin3Obj fin3Con x0 (-x0) 1 = -(5 / 16 : ℝ) := by
    have hres : fin3Con x0 + (jacobian fin3Con x0).toEuclideanLin (-x0) = 0 := by
      rw [map_neg, hJ0x0, add_neg_cancel]
    rw [meritDirUpper_apply, hres, norm_zero, hnorm_c_x0, hinn]; norm_num
  have hpi0' : pi0 = 1 := hpi0
  have hD0_neg : meritDirUpper fin3Obj fin3Con x0
      (indirectSearchDir fin3Obj fin3Con P du Z0 x0 pi0) pi0 < 0 := by
    rw [hp0, hpi0', hD0]; norm_num
  have hbt0 : indirectBacktrackExp fin3Obj fin3Con P du Z0 x0 pi0 = 0 := by
    rw [indirectBacktrackExp_apply]; dsimp only; rw [hp0, hpi0', hD0]
    refine Optimization.backtrackArmijoExp_eq_zero ?_
    have hf_x0 : fin3Obj x0 = 1 / 32 := by
      simp [fin3Obj_apply, x0, EuclideanSpace.single]; norm_num
    simp only [zero_smul, add_zero, one_smul, add_neg_cancel, l2Merit_apply,
      fin3Obj_zero, fin3Con_zero, norm_zero, mul_zero]
    rw [hf_x0, hnorm_c_x0]; norm_num [P]
  have hx1 : (indirectIter fin3Obj fin3Con P rf du x0 1).1 = 0 := by
    rw [indirectIter_succ, indirectIter_zero,
      indirectStateStep_of_not_terminated fin3Obj fin3Con P rf du (st := (x0, P.pi_init)) hnot0]
    dsimp only; rw [hp0, indirectStepSize_apply, hbt0, pow_zero, one_smul, add_neg_cancel]
  have hgrad0 : ∇ fin3Obj 0 = 0 := by
    rw [fin3Obj_grad 0]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
  have hterm_at_0 : ∀ (pi_r : ℝ), IsIndirectTerminated fin3Obj fin3Con P.eps_c P.eps_p
      ((rf 0 pi_r).2 * (rf 0 pi_r).2ᵀ) 0 := fun pi_r ↦ by
    rw [isIndirectTerminated_iff, fin3Con_zero, hgrad0, map_zero, norm_zero, norm_zero]
    exact ⟨hP.eps_c_pos.le, hP.eps_p_pos.le⟩
  have htraj : ∀ k : ℕ,
      (indirectIter fin3Obj fin3Con P rf du x0 k).1 = if k = 0 then x0 else 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simpa using hx1
      · have hxk : (indirectIter fin3Obj fin3Con P rf du x0 k).1 = 0 := by simpa [hk] using ih
        have hxk_term :
            let st := indirectIter fin3Obj fin3Con P rf du x0 k
            let pik := indirectMeritParam fin3Obj fin3Con P st.1 st.2
            IsIndirectTerminated fin3Obj fin3Con P.eps_c P.eps_p
              ((rf st.1 pik).2 * (rf st.1 pik).2ᵀ) st.1 := by
          dsimp only; rw [hxk]; exact hterm_at_0 _
        rw [indirectIter_succ, indirectStateStep_of_terminated fin3Obj fin3Con P rf du hxk_term]
        simpa using hxk
  have hx_mem : ∀ k : ℕ, (indirectIter fin3Obj fin3Con P rf du x0 k).1 ∈ fin3Ball := fun k ↦ by
    rw [htraj k]; split_ifs; exacts [hx0, by simp [fin3Ball_mem_iff]]
  have hp_zero : ∀ pi_r : ℝ,
      indirectSearchDir fin3Obj fin3Con P du (rf 0 pi_r).2 0 pi_r = 0 := fun pi_r ↦ by
    rw [indirectSearchDir_apply, fin3Con_zero, inexactNormalCR_zero, zero_add,
      indirectTangentStep_apply, hgrad0, map_zero, norm_zero]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hP.eps_p_pos.le h
  have hseg_all : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let stk := indirectIter fin3Obj fin3Con P rf du x0 k
      let pik := indirectMeritParam fin3Obj fin3Con P stk.1 stk.2
      stk.1 + t • indirectSearchDir fin3Obj fin3Con P du (rf stk.1 pik).2 stk.1 pik ∈ fin3Ball := by
    intro k t ht
    let stk := indirectIter fin3Obj fin3Con P rf du x0 k
    have hstk1 : stk.1 = if k = 0 then x0 else 0 := htraj k
    rcases eq_or_ne k 0 with rfl | hk
    · dsimp only [stk]; rw [indirectIter_zero]; dsimp only; rw [hp0, fin3Ball_mem_iff]
      have heq : x0 + t • (-x0) = (1 - t) • x0 := by rw [smul_neg, sub_smul, one_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, hnx0]
      have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      nlinarith
    · have hxk0 : stk.1 = 0 := by simpa [hk] using hstk1
      dsimp only; rw [hxk0, hp_zero, smul_zero, add_zero, fin3Ball_mem_iff, norm_zero]
      exact one_pos
  have hterm1 :
      let st1 := indirectIter fin3Obj fin3Con P rf du x0 1
      let pi1 := indirectMeritParam fin3Obj fin3Con P st1.1 st1.2
      let Z1 := (rf st1.1 pi1).2
      IsIndirectTerminated fin3Obj fin3Con P.eps_c P.eps_p (Z1 * Z1ᵀ) st1.1 := by
    dsimp only; rw [hx1]; exact hterm_at_0 _
  have hdir1 : IsDirectTerminated fin3Obj fin3Con P.eps_c P.eps_p
      (indirectIter fin3Obj fin3Con P rf du x0 1).1 := by
    rw [hx1, isDirectTerminated_iff, fin3Con_zero, hgrad0, map_zero, norm_zero, norm_zero]
    exact ⟨hP.eps_c_pos.le, hP.eps_p_pos.le⟩
  exact ⟨P, x0, hP, hx0, hnot0, hRF0, hlsmr0, hD0_neg, hx_mem, hseg_all, hx1, hterm1, hdir1,
    (isDirectTerminated_iff_exists_isEpsKKTStationary _ _ _).mp hdir1,
    indirectGammaC_pos hP zero_le_one (by norm_num),
    indirectGammaP_pos hP zero_le_one (by norm_num) (indirectKappaL_pos 2 1 1 (1 / 4) 1)⟩

end Witness

end Papers.arxiv_2609_09683
