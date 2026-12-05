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
public import Papers.arxiv_2609_09683.DirectSteps
public import Papers.arxiv_2609_09683.ProjectedCR

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Direct Primal-Dual Inexact Newton-MR: Global Complexity Analysis

Formalization of the convergence analysis (`thm:direct case convergence`, Lemmas 5–8) from
Section 3 (`sec:direct algorithm statement`, `sec:direct convergence analysis`) of Oscar Smee and
Fred Roosta, *Primal-Dual Inexact Newton-MR for Nonconvex Optimization with Equality Constraints*
(`arXiv:2609.09683v1`), building on `DirectSteps.lean`:

1. **Tangent descent, merit descent, parameter boundedness, and Armijo termination**:
   `directTangentStep_spec` (`lemma:direct case descent of tangent component`),
   `direct_meritDirUpper_le` (`lemma:direct primal update descent on merit function`), uniform
   penalty upper bound $\pi_k \le \bar{\pi}$ (`lemma:direct merit parameter boundedness`), and
   backtracking step-size lower bound $\alpha_k \ge \bar{\alpha} > 0$
   (`lemma:direct line search termination`).
2. **$O(\max\{\varepsilon_c^{-1}, \varepsilon_p^{-2}\})$ global complexity
   (`thm:direct case convergence`)**: global complexity theorem `directIter_convergence` with
   exact constants $\Gamma_c, \Gamma_p$, instantiations for zero and least-squares dual updates,
   and a full `directIter` nonconvex `Fin 3 → Fin 2` trajectory witness.

## Main declarations

- **Descent, boundedness, and line search (Lemmas 5–8)**: `directTangentStep_spec`,
  `direct_meritDirUpper_le`, `directPiBar`, `pi_init_le_directPiBar`, `directPiBar_pos`,
  `directMeritParam_le`, `directAlphaBar`, `directAlphaBar_pos`, `directAlphaBar_le_one`,
  `direct_armijo_terminates_and_ge`.
- **Complexity theorem (`thm:direct case convergence`) and witness**: `directKappaL`,
  `directGammaC`, `directGammaP`, `directIterBound`, `directIter_convergence`,
  `directIter_convergence_zero_dual`, `directIter_convergence_leastSquares_dual`,
  `exists_direct_nonconvex_witness_fin3`.

## Source correspondence

- Section 3.2 (Theorem 1, Lemmas 5–8; `\label{thm:direct case convergence}`):
  `directTangentStep_spec`, `direct_meritDirUpper_le`, `directMeritParam_le`,
  `direct_armijo_terminates_and_ge`, `directIter_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_09683

/-! ### 1. Lemmas 5–8 and Theorem 1 (`thm:direct case convergence`) -/

section DirectAnalysis

variable {d c_dim : ℕ}

/-- Descent and step-length lower bounds for `directTangentStep`: under $C^2$ regularity at `x`,
admissible parameters `P`, and `‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L`
(`0 < kappa_L`), `directTangentStep` returns $w \in \ker(J(x))$ satisfying
$\langle \nabla f(x), w \rangle \le -\gamma_{\tan}\|w\|_2^2$ and
$\|w\|_2 \ge \omega_{\tan}\|P_{\ker(J(x))} \nabla f(x)\|_2$. -/
theorem directTangentStep_spec {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    (P : DirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x)
    {kappa_L : ℝ} (hkappa_L : 0 < kappa_L)
    (hH_norm : ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L) :
    let w := directTangentStep f c P dualUpdate x
    let gamma_tan := min 1 P.sigma
    let omega_tan :=
      min (P.sigma / kappa_L ^ 2) (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2))
    w ∈ LinearMap.ker (jacobian c x).toEuclideanLin ∧
      ⟪∇ f x, w⟫_ℝ ≤ -gamma_tan * ‖w‖ ^ 2 ∧
      omega_tan * ‖(Optimization.kerProjector (jacobian c x)).toEuclideanLin (∇ f x)‖ ≤ ‖w‖ :=
  projectedCRDirect_ker_spec (jacobian c x) (lagrangianHessian_isHermitian (dualUpdate x) hf hc)
    (kerBasis_orth (jacobian c x)) (kerBasis_mul_transpose (jacobian c x)) (∇ f x)
    hP.sigma_pos hP.tau_tan_pos hkappa_L hH_norm

/-- Merit directional upper bound for the direct primal update: when $x \in X$ and
`IsJacobianRegularOn`, $\bar{D}(x, p; \pi_k) \le -\gamma_{\tan}\|w\|_2^2 - \rho \pi_k \|c(x)\|_2$
for $p = v + w$, $v = \mathrm{directNormalStep}\,c\,x$, $w = \mathrm{directTangentStep}$. -/
theorem direct_meritDirUpper_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J : ℝ}
    (hreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (P : DirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hf : ContDiffAt ℝ 2 f x)
    (hc : ContDiffAt ℝ 2 c x) {pi_prev kappa_L : ℝ} (hpi_prev : 0 ≤ pi_prev)
    (hkappa_L : 0 < kappa_L) (hH_norm : ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L) :
    let v := directNormalStep c x
    let w := directTangentStep f c P dualUpdate x
    let pi_k := directMeritParam f c P x pi_prev
    let gamma_tan := min 1 P.sigma
    meritDirUpper f c x (v + w) pi_k ≤ -gamma_tan * ‖w‖ ^ 2 - P.rho * pi_k * ‖c x‖ := by
  intro v w pi_k gamma_tan
  obtain ⟨hw_ker, hw_desc, -⟩ := directTangentStep_spec P hP dualUpdate hf hc hkappa_L hH_norm
  obtain ⟨hv_res, -, -⟩ := norm_directNormalStep_bounds hreg hx
  have hpi_nn : 0 ≤ pi_k := hpi_prev.trans (le_updateMeritParam_left _ _)
  have hJw : (jacobian c x).toEuclideanLin w = 0 := LinearMap.mem_ker.mp hw_ker
  have hlin_zero : c x + (jacobian c x).toEuclideanLin (v + w) = 0 := by
    rw [map_add, hJw, add_zero, add_comm, hv_res]
  rw [meritDirUpper_apply, hlin_zero, norm_zero, zero_sub, inner_add_right]
  have hv_bound : ⟪∇ f x, v⟫_ℝ + pi_k * (-‖c x‖) ≤ -P.rho * pi_k * ‖c x‖ := by
    by_cases hcx : c x = 0
    · have hv0 : v = 0 := directNormalStep_of_con_eq_zero hcx
      simp [hcx, hv0]
    · have htrial := inner_le_one_sub_mul_norm_of_ge_directMeritTrial hP.rho_lt_one hcx
        (le_rfl : directMeritParam f c P x pi_prev ≤ pi_k)
      linarith
  linarith

/-- Uniform merit-parameter upper bound $\bar{\pi} = \max\{\frac{\kappa_g}{(1-\rho)\sigma_J},
\pi_{-1}\}$. -/
noncomputable def directPiBar (P : DirectParams) (sigma_J kappa_g : ℝ) : ℝ :=
  max (kappa_g / ((1 - P.rho) * sigma_J)) P.pi_init

/-- Definitional unfolding of `directPiBar`. -/
theorem directPiBar_def (P : DirectParams) (sigma_J kappa_g : ℝ) :
    directPiBar P sigma_J kappa_g = max (kappa_g / ((1 - P.rho) * sigma_J)) P.pi_init := rfl

/-- `P.pi_init ≤ directPiBar P sigma_J kappa_g`. -/
theorem pi_init_le_directPiBar (P : DirectParams) (sigma_J kappa_g : ℝ) :
    P.pi_init ≤ directPiBar P sigma_J kappa_g := le_max_right _ _

/-- Positivity of `directPiBar` for admissible parameters. -/
theorem directPiBar_pos {P : DirectParams} (hP : P.IsAdmissible) (sigma_J kappa_g : ℝ) :
    0 < directPiBar P sigma_J kappa_g :=
  hP.pi_init_pos.trans_le (pi_init_le_directPiBar P sigma_J kappa_g)

/-- Single-step boundedness of `directMeritParam` below `directPiBar`. -/
theorem directMeritParam_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J kappa_g : ℝ}
    (hreg : IsJacobianRegularOn c X sigma_J kappa_J) (P : DirectParams) (hP : P.IsAdmissible)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hg : ‖∇ f x‖ ≤ kappa_g)
    {pi_prev : ℝ} (hpi : pi_prev ≤ directPiBar P sigma_J kappa_g) :
    directMeritParam f c P x pi_prev ≤ directPiBar P sigma_J kappa_g := by
  rw [directMeritParam_def, updateMeritParam_apply]
  refine max_le ?_ hpi
  by_cases hcx : c x = 0
  · rw [directMeritTrial_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcx h]
    exact hP.pi_init_pos.le.trans (pi_init_le_directPiBar P sigma_J kappa_g)
  · rw [directMeritTrial_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcx]
    have hv_upp : ‖directNormalStep c x‖ ≤ ‖c x‖ / sigma_J :=
      (norm_directNormalStep_bounds hreg hx).2.2
    have hcs : ⟪∇ f x, directNormalStep c x⟫_ℝ ≤ ‖∇ f x‖ * ‖directNormalStep c x‖ :=
      real_inner_le_norm _ _
    have hprod : ⟪∇ f x, directNormalStep c x⟫_ℝ ≤ (kappa_g / sigma_J) * ‖c x‖ := by
      calc ⟪∇ f x, directNormalStep c x⟫_ℝ
          ≤ ‖∇ f x‖ * ‖directNormalStep c x‖ := hcs
        _ ≤ kappa_g * (‖c x‖ / sigma_J) :=
            mul_le_mul hg hv_upp (norm_nonneg _) ((norm_nonneg _).trans hg)
        _ = (kappa_g / sigma_J) * ‖c x‖ := by ring
    have hden : 0 < (1 - P.rho) * ‖c x‖ :=
      mul_pos (sub_pos.mpr hP.rho_lt_one) (norm_pos_iff.mpr hcx)
    have hle1 : ⟪∇ f x, directNormalStep c x⟫_ℝ / ((1 - P.rho) * ‖c x‖) ≤
        kappa_g / ((1 - P.rho) * sigma_J) := by
      rw [div_le_iff₀ hden]
      calc ⟪∇ f x, directNormalStep c x⟫_ℝ
          ≤ (kappa_g / sigma_J) * ‖c x‖ := hprod
        _ = (kappa_g / ((1 - P.rho) * sigma_J)) * ((1 - P.rho) * ‖c x‖) := by
            field_simp [(sub_pos.mpr hP.rho_lt_one).ne', hreg.sigma_pos.ne']
    exact hle1.trans (le_max_left _ _)

/-- Backtracking step-size lower bound $\bar{\alpha}$ for the direct Armijo line search,
defaulting to $1$ when $\bar{\pi} L_c + L_f = 0$. -/
noncomputable def directAlphaBar (P : DirectParams) (sigma_J L_f L_c kappa_g kappa_c : ℝ) : ℝ :=
  let gamma_tan := min 1 P.sigma
  let pi_bar := directPiBar P sigma_J kappa_g
  if pi_bar * L_c + L_f = 0 then 1
  else min 1 (P.theta * (2 * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho)) /
    ((pi_bar * L_c + L_f) * max 1 (kappa_c / sigma_J ^ 2)))

/-- Definitional unfolding of `directAlphaBar`. -/
theorem directAlphaBar_def (P : DirectParams) (sigma_J L_f L_c kappa_g kappa_c : ℝ) :
    directAlphaBar P sigma_J L_f L_c kappa_g kappa_c =
      let gamma_tan := min 1 P.sigma
      let pi_bar := directPiBar P sigma_J kappa_g
      if pi_bar * L_c + L_f = 0 then 1
      else min 1 (P.theta * (2 * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho)) /
        ((pi_bar * L_c + L_f) * max 1 (kappa_c / sigma_J ^ 2))) := rfl

/-- Positivity of `directAlphaBar` for admissible parameters and `0 ≤ L_f`, `0 ≤ L_c`. -/
theorem directAlphaBar_pos {P : DirectParams} (hP : P.IsAdmissible)
    {sigma_J L_f L_c kappa_g kappa_c : ℝ} (hLf : 0 ≤ L_f) (hLc : 0 ≤ L_c) :
    0 < directAlphaBar P sigma_J L_f L_c kappa_g kappa_c := by
  rw [directAlphaBar_def]; dsimp only
  split_ifs with hsum0
  · exact one_pos
  · have hpi_nn : 0 ≤ directPiBar P sigma_J kappa_g := (directPiBar_pos hP sigma_J kappa_g).le
    have hL : 0 < directPiBar P sigma_J kappa_g * L_c + L_f :=
      lt_of_le_of_ne (add_nonneg (mul_nonneg hpi_nn hLc) hLf) (Ne.symm hsum0)
    have h1 : 0 < min (min 1 P.sigma) (P.pi_init * P.rho) :=
      lt_min (lt_min one_pos hP.sigma_pos) (mul_pos hP.pi_init_pos hP.rho_pos)
    have h2 : 0 < 2 * (1 - P.eta) * min (min 1 P.sigma) (P.pi_init * P.rho) :=
      mul_pos (mul_pos two_pos (sub_pos.mpr hP.eta_lt_one)) h1
    have h3 : 0 < (directPiBar P sigma_J kappa_g * L_c + L_f) * max 1 (kappa_c / sigma_J ^ 2) :=
      mul_pos hL (lt_of_lt_of_le one_pos (le_max_left _ _))
    exact lt_min one_pos (div_pos (mul_pos hP.theta_pos h2) h3)

/-- `directAlphaBar ≤ 1`. -/
theorem directAlphaBar_le_one (P : DirectParams) (sigma_J L_f L_c kappa_g kappa_c : ℝ) :
    directAlphaBar P sigma_J L_f L_c kappa_g kappa_c ≤ 1 := by
  rw [directAlphaBar_def]; dsimp only
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma direct_armijo_quad
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : DirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {x : EuclideanSpace ℝ (Fin d)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • directSearchDir f c P dualUpdate x ∈ X)
    {pi_k kappa_L : ℝ} (hpi_pos : 0 < pi_k)
    (hpi_hi : pi_k ≤ directPiBar P sigma_J kappa_g) (hkappa_L : 0 < kappa_L)
    (hH_norm : ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L) :
    ∀ α ∈ Set.Ioc (0 : ℝ) 1,
      let p_k := directSearchDir f c P dualUpdate x
      let w := directTangentStep f c P dualUpdate x
      l2Merit f c pi_k (x + α • p_k) ≤
        l2Merit f c pi_k x + α * meritDirUpper f c x p_k pi_k +
          ((directPiBar P sigma_J kappa_g * L_c + L_f) * max 1 (kappa_c / sigma_J ^ 2) / 2) *
            (‖w‖ ^ 2 + ‖c x‖) * α ^ 2 := by
  intro α hα p_k w
  have hx : x ∈ X := by simpa using hseg 0 (left_mem_Icc.mpr zero_le_one)
  have hf_cd : ContDiffAt ℝ 2 f x := hBreg.contDiffOn_obj.contDiffAt (hBreg.isOpen.mem_nhds hx)
  have hc_cd : ContDiffAt ℝ 2 c x := hBreg.contDiffOn_con.contDiffAt (hBreg.isOpen.mem_nhds hx)
  obtain ⟨hw_ker, -, -⟩ := directTangentStep_spec P hP dualUpdate hf_cd hc_cd hkappa_L hH_norm
  have horth : ⟪w, directNormalStep c x⟫_ℝ = 0 :=
    inner_directNormalStep_eq_zero_of_mem_ker c x hw_ker
  have hp_sq : ‖p_k‖ ^ 2 = ‖w‖ ^ 2 + ‖directNormalStep c x‖ ^ 2 := by
    change ‖directNormalStep c x + w‖ ^ 2 = ‖w‖ ^ 2 + ‖directNormalStep c x‖ ^ 2
    rw [add_comm, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth,
      sq, sq]
  have hv_upp : ‖directNormalStep c x‖ ≤ ‖c x‖ / sigma_J :=
    (norm_directNormalStep_bounds hJreg hx).2.2
  have hv_sq_le : ‖directNormalStep c x‖ ^ 2 ≤ (kappa_c / sigma_J ^ 2) * ‖c x‖ := by
    calc ‖directNormalStep c x‖ ^ 2 ≤ (‖c x‖ / sigma_J) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hv_upp 2
      _ = (‖c x‖ / sigma_J ^ 2) * ‖c x‖ := by ring
      _ ≤ (kappa_c / sigma_J ^ 2) * ‖c x‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hBreg.con_le x hx) (sq_nonneg _))
            (norm_nonneg _)
  have hp_sq_le : ‖p_k‖ ^ 2 ≤ max 1 (kappa_c / sigma_J ^ 2) * (‖w‖ ^ 2 + ‖c x‖) := by
    have h1 : ‖w‖ ^ 2 ≤ max 1 (kappa_c / sigma_J ^ 2) * ‖w‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
    have h2 : ‖directNormalStep c x‖ ^ 2 ≤ max 1 (kappa_c / sigma_J ^ 2) * ‖c x‖ :=
      hv_sq_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    linarith
  have hm := l2Merit_add_smul_le hpi_pos.le hα.1.le hα.2
    (fun t ht ↦ hseg t ⟨ht.1, ht.2.trans hα.2⟩)
    (fun z hz ↦ (hBreg.contDiffOn_obj.contDiffAt (hBreg.isOpen.mem_nhds hz)).differentiableAt
      (by norm_num))
    (fun z hz ↦ (hBreg.contDiffOn_con.contDiffAt (hBreg.isOpen.mem_nhds hz)).differentiableAt
      (by norm_num))
    hBreg.lip_grad hBreg.lip_jacobian
  have hpi_bar_nn : 0 ≤ directPiBar P sigma_J kappa_g := (directPiBar_pos hP sigma_J kappa_g).le
  have hLc_nn := hBreg.L_c_nonneg
  have hLf_nn := hBreg.L_f_nonneg
  have hL_le : pi_k * L_c + L_f ≤ directPiBar P sigma_J kappa_g * L_c + L_f := by gcongr
  have h1 : α ^ 2 * (pi_k * L_c + L_f) / 2 * ‖p_k‖ ^ 2 ≤
      α ^ 2 * (directPiBar P sigma_J kappa_g * L_c + L_f) / 2 *
        (max 1 (kappa_c / sigma_J ^ 2) * (‖w‖ ^ 2 + ‖c x‖)) :=
    mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (sq_nonneg α))
      zero_le_two) hp_sq_le (sq_nonneg _) (by positivity)
  linarith [h1.trans_eq (by ring :
    α ^ 2 * (directPiBar P sigma_J kappa_g * L_c + L_f) / 2 *
        (max 1 (kappa_c / sigma_J ^ 2) * (‖w‖ ^ 2 + ‖c x‖)) =
      ((directPiBar P sigma_J kappa_g * L_c + L_f) * max 1 (kappa_c / sigma_J ^ 2) / 2) *
        (‖w‖ ^ 2 + ‖c x‖) * α ^ 2)]

/-- Direct Armijo line-search termination and step-size lower bound: at any non-terminated
iterate `x ∈ X` whose unit step segment lies in `X`, Armijo backtracking terminates and returns
$\alpha_k \ge \bar{\alpha}$. -/
theorem direct_armijo_terminates_and_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : DirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {x : EuclideanSpace ℝ (Fin d)} (hnot : ¬ IsDirectTerminated f c P.eps_c P.eps_p x)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • directSearchDir f c P dualUpdate x ∈ X)
    {pi_prev kappa_L : ℝ} (hpi_lo : P.pi_init ≤ pi_prev)
    (hpi_hi : pi_prev ≤ directPiBar P sigma_J kappa_g)
    (hkappa_L : 0 < kappa_L) (hH_norm : ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L) :
    let pi_k := directMeritParam f c P x pi_prev
    let p_k := directSearchDir f c P dualUpdate x
    let alpha_k := directStepSize f c P dualUpdate x pi_k
    let alpha_bar := directAlphaBar P sigma_J L_f L_c kappa_g kappa_c
    IsArmijoMeritStep f c x p_k pi_k P.eta alpha_k ∧ alpha_bar ≤ alpha_k ∧ alpha_k ≤ 1 := by
  intro pi_k p_k alpha_k alpha_bar
  have hx : x ∈ X := by simpa using hseg 0 (left_mem_Icc.mpr zero_le_one)
  have hf_cd : ContDiffAt ℝ 2 f x := hBreg.contDiffOn_obj.contDiffAt (hBreg.isOpen.mem_nhds hx)
  have hc_cd : ContDiffAt ℝ 2 c x := hBreg.contDiffOn_con.contDiffAt (hBreg.isOpen.mem_nhds hx)
  have hpi_k_lo : P.pi_init ≤ pi_k := hpi_lo.trans (le_updateMeritParam_left _ _)
  have hpi_k_hi : pi_k ≤ directPiBar P sigma_J kappa_g :=
    directMeritParam_le hJreg P hP hx (hBreg.grad_le x hx) hpi_hi
  have hpi_k_pos : 0 < pi_k := hP.pi_init_pos.trans_le hpi_k_lo
  set w := directTangentStep f c P dualUpdate x
  set gamma_tan := min 1 P.sigma
  have hD_le : meritDirUpper f c x p_k pi_k ≤ -gamma_tan * ‖w‖ ^ 2 - P.rho * pi_k * ‖c x‖ := by
    have h := direct_meritDirUpper_le hJreg P hP dualUpdate hx hf_cd hc_cd
      (hP.pi_init_pos.le.trans hpi_lo) hkappa_L hH_norm
    dsimp only at h; rwa [← directSearchDir_apply] at h
  obtain ⟨-, -, hw_len⟩ := directTangentStep_spec P hP dualUpdate hf_cd hc_cd hkappa_L hH_norm
  have hS_pos : 0 < ‖w‖ ^ 2 + ‖c x‖ := by
    rw [isDirectTerminated_iff, not_and_or, not_le, not_le] at hnot
    rcases hnot with hcx_gt | hpg_gt
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hP.eps_c_pos.trans hcx_gt)
    · have homega_pos : 0 < min (P.sigma / kappa_L ^ 2)
          (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2)) :=
        lt_min (div_pos hP.sigma_pos (sq_pos_of_pos hkappa_L))
          (div_pos hP.tau_tan_pos (Real.sqrt_pos.mpr (by positivity)))
      exact add_pos_of_pos_of_nonneg
        (sq_pos_of_pos ((mul_pos homega_pos (hP.eps_p_pos.trans hpg_gt)).trans_le hw_len))
        (norm_nonneg _)
  have hcoeff : 0 < min gamma_tan (P.pi_init * P.rho) :=
    lt_min (lt_min one_pos hP.sigma_pos) (mul_pos hP.pi_init_pos hP.rho_pos)
  have hD_neg : min gamma_tan (P.pi_init * P.rho) * (‖w‖ ^ 2 + ‖c x‖) ≤
      -meritDirUpper f c x p_k pi_k := by
    have h1 : min gamma_tan (P.pi_init * P.rho) * ‖w‖ ^ 2 ≤ gamma_tan * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min gamma_tan (P.pi_init * P.rho) * ‖c x‖ ≤ P.rho * pi_k * ‖c x‖ := by
      refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) (norm_nonneg _)
      linarith [mul_le_mul_of_nonneg_right hpi_k_lo hP.rho_pos.le]
    linarith
  have hD_lt_zero : meritDirUpper f c x p_k pi_k < 0 := by linarith [mul_pos hcoeff hS_pos]
  have hquad := direct_armijo_quad hJreg hBreg P hP dualUpdate hseg hpi_k_pos hpi_k_hi hkappa_L
    hH_norm
  by_cases hsum0 : directPiBar P sigma_J kappa_g * L_c + L_f = 0
  · have hunit : l2Merit f c pi_k (x + (1 : ℝ) • p_k) ≤
        l2Merit f c pi_k (x + (0 : ℝ) • p_k) + P.eta * meritDirUpper f c x p_k pi_k := by
      have hq1 := hquad 1 ⟨zero_lt_one, le_rfl⟩
      dsimp only at hq1
      rw [hsum0, zero_mul, zero_div, zero_mul, zero_mul, add_zero, one_mul] at hq1
      have hD_eta : meritDirUpper f c x p_k pi_k ≤ P.eta * meritDirUpper f c x p_k pi_k := by
        nlinarith [hP.eta_lt_one, hD_lt_zero]
      simpa only [zero_smul, add_zero] using hq1.trans (add_le_add_right hD_eta _)
    have hexp0 : directBacktrackExp f c P dualUpdate x pi_k = 0 := by
      rw [directBacktrackExp_def]; dsimp only
      exact Optimization.backtrackArmijoExp_eq_zero
        (φ := fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) hunit
    have hα1 : alpha_k = 1 := by
      dsimp only [alpha_k]; rw [directStepSize_apply, hexp0, pow_zero]
    have hbar1 : alpha_bar = 1 := by simp [alpha_bar, directAlphaBar_def, hsum0]
    refine ⟨?_, ?_, hα1.le⟩
    · rw [isArmijoMeritStep_iff, hα1, one_mul]
      simpa only [zero_smul, add_zero, one_smul] using hunit
    · rw [hbar1, hα1]
  · have hL : 0 < directPiBar P sigma_J kappa_g * L_c + L_f :=
      lt_of_le_of_ne (add_nonneg (mul_nonneg (directPiBar_pos hP sigma_J kappa_g).le
        hBreg.L_c_nonneg) hBreg.L_f_nonneg) (Ne.symm hsum0)
    let M : ℝ := (directPiBar P sigma_J kappa_g * L_c + L_f) * max 1 (kappa_c / sigma_J ^ 2)
    have hM_pos : 0 < M := mul_pos hL (lt_of_lt_of_le one_pos (le_max_left _ _))
    let α_t : ℝ := min 1 (2 * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho) / M)
    have hα_t_pos : 0 < α_t :=
      lt_min one_pos (div_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hP.eta_lt_one)) hcoeff) hM_pos)
    have harm : ∀ α ∈ Set.Ioc (0 : ℝ) α_t,
        (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) α ≤
          (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) 0 +
            P.eta * α * meritDirUpper f c x p_k pi_k := by
      intro α hα; simp only [zero_smul, add_zero]
      have hq := hquad α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩; dsimp only at hq
      have hα_le : α * M ≤ 2 * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho) :=
        (le_div_iff₀ hM_pos).mp (hα.2.trans (min_le_right _ _))
      have hstep1 : (M / 2) * (‖w‖ ^ 2 + ‖c x‖) * α ^ 2 ≤
          α * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho) * (‖w‖ ^ 2 + ‖c x‖) := by
        have hmul := mul_le_mul_of_nonneg_right hα_le
          (mul_nonneg (add_nonneg (sq_nonneg ‖w‖) (norm_nonneg (c x))) hα.1.le)
        have hL1 : α * M * ((‖w‖ ^ 2 + ‖c x‖) * α) =
            2 * ((M / 2) * (‖w‖ ^ 2 + ‖c x‖) * α ^ 2) := by ring
        have hR1 : 2 * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho) *
              ((‖w‖ ^ 2 + ‖c x‖) * α) =
            2 * (α * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho) * (‖w‖ ^ 2 + ‖c x‖)) := by
          ring
        linarith [hmul, hL1, hR1]
      have hstep2 := mul_le_mul_of_nonneg_left hD_neg
        (mul_nonneg hα.1.le (sub_pos.mpr hP.eta_lt_one).le)
      have hR2 : α * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho) * (‖w‖ ^ 2 + ‖c x‖) =
          α * (1 - P.eta) * (min gamma_tan (P.pi_init * P.rho) * (‖w‖ ^ 2 + ‖c x‖)) := by ring
      linarith [hstep1, hstep2, hR2]
    have hbt := Optimization.min_one_mul_le_pow_backtrackArmijoExp hP.theta_pos hP.theta_lt_one
      hα_t_pos harm
    have hspec := Optimization.backtrackArmijoExp_spec
      (φ := fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) hbt.1
    have hpow_le : alpha_k ≤ 1 := pow_le_one₀ hP.theta_pos.le hP.theta_lt_one.le
    have hbar_le : alpha_bar ≤ alpha_k := by
      dsimp only [alpha_k]; rw [directStepSize_def, directBacktrackExp_def]; dsimp only
      cases hell : Optimization.backtrackArmijoExp
          (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k)) P.theta P.eta
          (meritDirUpper f c x p_k pi_k) with
      | zero => rw [pow_zero]; exact directAlphaBar_le_one P sigma_J L_f L_c kappa_g kappa_c
      | succ j =>
        have hmin_fail :=
          Optimization.backtrackArmijoExp_min (by rw [hell]; exact Nat.lt_succ_self j)
        have hgt : α_t < P.theta ^ j := by
          by_contra hle; push Not at hle
          have hfail_j := harm (P.theta ^ j) ⟨pow_pos hP.theta_pos j, hle⟩
          simp only [zero_smul, add_zero] at hfail_j hmin_fail
          exact not_lt_of_ge hfail_j hmin_fail
        have hlt_one : α_t < 1 := hgt.trans_le (pow_le_one₀ hP.theta_pos.le hP.theta_lt_one.le)
        have hαt_eq : α_t = 2 * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho) / M := by
          dsimp only [α_t]
          by_cases h1 : (1 : ℝ) ≤ 2 * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho) / M
          · dsimp only [α_t] at hlt_one; rw [min_eq_left h1] at hlt_one
            exact absurd hlt_one (lt_irrefl 1)
          · exact min_eq_right (not_le.mp h1).le
        rw [hαt_eq] at hgt
        have hmul : P.theta * (2 * (1 - P.eta) * min gamma_tan (P.pi_init * P.rho) / M) ≤
            P.theta ^ (j + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_left hgt.le hP.theta_pos.le
        dsimp only [alpha_bar]; rw [directAlphaBar_def]; dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum0]
        refine (min_le_right _ _).trans ?_
        simpa [M, mul_div_assoc] using hmul
    simp only [zero_smul, add_zero] at hspec
    exact ⟨by rwa [isArmijoMeritStep_iff, mul_comm alpha_k P.eta], hbar_le, hpow_le⟩

/-- Feasibility decrease constant $\Gamma_c = \eta \bar{\alpha} \rho$ for direct convergence. -/
noncomputable def directGammaC (P : DirectParams) (sigma_J L_f L_c kappa_g kappa_c : ℝ) : ℝ :=
  P.eta * directAlphaBar P sigma_J L_f L_c kappa_g kappa_c * P.rho

/-- Definitional unfolding of `directGammaC`. -/
theorem directGammaC_def (P : DirectParams) (sigma_J L_f L_c kappa_g kappa_c : ℝ) :
    directGammaC P sigma_J L_f L_c kappa_g kappa_c =
      P.eta * directAlphaBar P sigma_J L_f L_c kappa_g kappa_c * P.rho := rfl

/-- Stationarity decrease constant
$\Gamma_p = \eta \bar{\alpha} \gamma_{\tan} \omega_{\tan}^2 / \bar{\pi}$ for direct
convergence. -/
noncomputable def directGammaP (P : DirectParams)
    (sigma_J L_f L_c kappa_g kappa_c kappa_L : ℝ) : ℝ :=
  let gamma_tan := min 1 P.sigma
  let omega_tan :=
    min (P.sigma / kappa_L ^ 2) (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2))
  P.eta * directAlphaBar P sigma_J L_f L_c kappa_g kappa_c * gamma_tan * omega_tan ^ 2 /
    directPiBar P sigma_J kappa_g

/-- Definitional unfolding of `directGammaP`. -/
theorem directGammaP_def (P : DirectParams) (sigma_J L_f L_c kappa_g kappa_c kappa_L : ℝ) :
    directGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L =
      let gamma_tan := min 1 P.sigma
      let omega_tan :=
        min (P.sigma / kappa_L ^ 2) (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2))
      P.eta * directAlphaBar P sigma_J L_f L_c kappa_g kappa_c * gamma_tan * omega_tan ^ 2 /
        directPiBar P sigma_J kappa_g := rfl

/-- Safe positive Lagrangian Hessian bound $\max\{1, L_f + \sqrt{c} (\kappa_g/\sigma_J) L_c\}$
for the least-squares dual update. -/
noncomputable def directKappaL (c_dim : ℕ) (sigma_J L_f L_c kappa_g : ℝ) : ℝ :=
  max 1 (L_f + Real.sqrt c_dim * (kappa_g / sigma_J) * L_c)

/-- Definitional unfolding of `directKappaL`. -/
theorem directKappaL_def (c_dim : ℕ) (sigma_J L_f L_c kappa_g : ℝ) :
    directKappaL c_dim sigma_J L_f L_c kappa_g =
      max 1 (L_f + Real.sqrt c_dim * (kappa_g / sigma_J) * L_c) := rfl

/-- Strict positivity of `directKappaL`. -/
theorem directKappaL_pos (c_dim : ℕ) (sigma_J L_f L_c kappa_g : ℝ) :
    0 < directKappaL c_dim sigma_J L_f L_c kappa_g :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- Positivity of `directGammaC` for admissible parameters and `0 ≤ L_f`, `0 ≤ L_c`. -/
theorem directGammaC_pos {P : DirectParams} (hP : P.IsAdmissible)
    {sigma_J L_f L_c kappa_g kappa_c : ℝ} (hLf : 0 ≤ L_f) (hLc : 0 ≤ L_c) :
    0 < directGammaC P sigma_J L_f L_c kappa_g kappa_c :=
  mul_pos (mul_pos hP.eta_pos (directAlphaBar_pos hP hLf hLc)) hP.rho_pos

/-- Positivity of `directGammaP` for admissible parameters, `0 ≤ L_f`, `0 ≤ L_c`, and
`0 < kappa_L`. -/
theorem directGammaP_pos {P : DirectParams} (hP : P.IsAdmissible)
    {sigma_J L_f L_c kappa_g kappa_c kappa_L : ℝ} (hLf : 0 ≤ L_f) (hLc : 0 ≤ L_c)
    (hkappa_L : 0 < kappa_L) :
    0 < directGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L := by
  rw [directGammaP_def]
  have h1 : 0 < min 1 P.sigma := lt_min one_pos hP.sigma_pos
  have h2 : 0 < min (P.sigma / kappa_L ^ 2)
      (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2)) :=
    lt_min (div_pos hP.sigma_pos (sq_pos_of_pos hkappa_L))
      (div_pos hP.tau_tan_pos (Real.sqrt_pos.mpr (by positivity)))
  exact div_pos (mul_pos (mul_pos (mul_pos hP.eta_pos (directAlphaBar_pos hP hLf hLc)) h1)
    (sq_pos_of_pos h2)) (directPiBar_pos hP sigma_J kappa_g)

/-- Global outer iteration complexity bound $K$ for direct primal-dual convergence. -/
noncomputable def directIterBound (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (sigma_J L_f L_c f_low kappa_g kappa_c kappa_L : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) : ℕ :=
  let Gamma_c := directGammaC P sigma_J L_f L_c kappa_g kappa_c
  let Gamma_p := directGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L
  Nat.ceil (((f x0 - f_low) / P.pi_init + ‖c x0‖) /
    (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2))) + 1

/-- Definitional unfolding of `directIterBound`. -/
theorem directIterBound_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : DirectParams)
    (sigma_J L_f L_c f_low kappa_g kappa_c kappa_L : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) :
    directIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0 =
      let Gamma_c := directGammaC P sigma_J L_f L_c kappa_g kappa_c
      let Gamma_p := directGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L
      Nat.ceil (((f x0 - f_low) / P.pi_init + ‖c x0‖) /
        (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2))) + 1 := rfl

private lemma directIter_step_dec
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c kappa_L : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : DirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {x : EuclideanSpace ℝ (Fin d)} (hnot : ¬ IsDirectTerminated f c P.eps_c P.eps_p x)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • directSearchDir f c P dualUpdate x ∈ X)
    {pi_prev : ℝ} (hpi_lo : P.pi_init ≤ pi_prev)
    (hpi_hi : pi_prev ≤ directPiBar P sigma_J kappa_g) (hkappa_L : 0 < kappa_L)
    (hH_norm : ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L) :
    let pi_k := directMeritParam f c P x pi_prev
    let x' := x + directStepSize f c P dualUpdate x pi_k • directSearchDir f c P dualUpdate x
    let Gamma_c := directGammaC P sigma_J L_f L_c kappa_g kappa_c
    let Gamma_p := directGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L
    (l2Merit f c pi_k x' - l2Merit f c pi_k x) / pi_k ≤
      -(min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) := by
  intro pi_k x' Gamma_c Gamma_p
  have hx : x ∈ X := by simpa using hseg 0 (left_mem_Icc.mpr zero_le_one)
  have hf_cd : ContDiffAt ℝ 2 f x := hBreg.contDiffOn_obj.contDiffAt (hBreg.isOpen.mem_nhds hx)
  have hc_cd : ContDiffAt ℝ 2 c x := hBreg.contDiffOn_con.contDiffAt (hBreg.isOpen.mem_nhds hx)
  have hpi_k_lo : P.pi_init ≤ pi_k := hpi_lo.trans (le_updateMeritParam_left _ _)
  have hpi_k_pos : 0 < pi_k := hP.pi_init_pos.trans_le hpi_k_lo
  set pi_bar := directPiBar P sigma_J kappa_g
  have hpi_k_hi : pi_k ≤ pi_bar := directMeritParam_le hJreg P hP hx (hBreg.grad_le x hx) hpi_hi
  have hpi_bar_pos : 0 < pi_bar := directPiBar_pos hP sigma_J kappa_g
  obtain ⟨harm, halpha_ge, -⟩ := direct_armijo_terminates_and_ge hJreg hBreg P hP dualUpdate hnot
    hseg hpi_lo hpi_hi hkappa_L hH_norm
  have hD_le := direct_meritDirUpper_le hJreg P hP dualUpdate hx hf_cd hc_cd
    (hP.pi_init_pos.le.trans hpi_lo) hkappa_L hH_norm
  dsimp only at hD_le
  set w_k := directTangentStep f c P dualUpdate x
  set alpha_k := directStepSize f c P dualUpdate x pi_k
  set alpha_bar := directAlphaBar P sigma_J L_f L_c kappa_g kappa_c
  have halpha_bar_pos : 0 < alpha_bar := directAlphaBar_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg
  have halpha_pos : 0 < alpha_k := halpha_bar_pos.trans_le halpha_ge
  have hGc : 0 < Gamma_c := directGammaC_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg
  have hGp : 0 < Gamma_p := directGammaP_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg hkappa_L
  have heps_min : 0 < min P.eps_c (P.eps_p ^ 2) :=
    lt_min hP.eps_c_pos (sq_pos_of_pos hP.eps_p_pos)
  have hl2_diff : l2Merit f c pi_k x' - l2Merit f c pi_k x ≤
      P.eta * alpha_k * (-(min 1 P.sigma) * ‖w_k‖ ^ 2 - P.rho * pi_k * ‖c x‖) := by
    have h1' := (isArmijoMeritStep_iff _ _ _ _ _ _ _).mp harm
    rw [directSearchDir_apply, mul_comm alpha_k P.eta] at h1'
    have hD_le' : meritDirUpper f c x (directNormalStep c x + w_k) pi_k ≤
        -(min 1 P.sigma) * ‖w_k‖ ^ 2 - P.rho * pi_k * ‖c x‖ := hD_le
    have h2 := mul_le_mul_of_nonneg_left hD_le' (mul_nonneg hP.eta_pos.le halpha_pos.le)
    change l2Merit f c pi_k (x + alpha_k • (directNormalStep c x + w_k)) - l2Merit f c pi_k x ≤ _
    linarith
  have hdiv_le : (l2Merit f c pi_k x' - l2Merit f c pi_k x) / pi_k ≤
      -(P.eta * alpha_bar * ((min 1 P.sigma / pi_bar) * ‖w_k‖ ^ 2 + P.rho * ‖c x‖)) := by
    have h1 := div_le_div_of_nonneg_right hl2_diff hpi_k_pos.le
    have h2 : P.eta * alpha_k * (-(min 1 P.sigma) * ‖w_k‖ ^ 2 - P.rho * pi_k * ‖c x‖) / pi_k =
        -(P.eta * alpha_k * ((min 1 P.sigma / pi_k) * ‖w_k‖ ^ 2 + P.rho * ‖c x‖)) := by
      field_simp [hpi_k_pos.ne']; ring
    rw [h2] at h1
    refine h1.trans (neg_le_neg ?_)
    have hterm1 : (min 1 P.sigma / pi_bar) * ‖w_k‖ ^ 2 ≤
        (min 1 P.sigma / pi_k) * ‖w_k‖ ^ 2 := by gcongr; exact (lt_min one_pos hP.sigma_pos).le
    have hinner_nn : 0 ≤ (min 1 P.sigma / pi_bar) * ‖w_k‖ ^ 2 + P.rho * ‖c x‖ :=
      add_nonneg (mul_nonneg (div_nonneg (lt_min one_pos hP.sigma_pos).le hpi_bar_pos.le)
        (sq_nonneg _)) (mul_nonneg hP.rho_pos.le (norm_nonneg _))
    calc P.eta * alpha_bar * ((min 1 P.sigma / pi_bar) * ‖w_k‖ ^ 2 + P.rho * ‖c x‖)
        ≤ P.eta * alpha_k * ((min 1 P.sigma / pi_bar) * ‖w_k‖ ^ 2 + P.rho * ‖c x‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left halpha_ge hP.eta_pos.le) hinner_nn
      _ ≤ P.eta * alpha_k * ((min 1 P.sigma / pi_k) * ‖w_k‖ ^ 2 + P.rho * ‖c x‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 le_rfl)
            (mul_nonneg hP.eta_pos.le halpha_pos.le)
  refine hdiv_le.trans (neg_le_neg ?_)
  rw [isDirectTerminated_iff, not_and_or, not_le, not_le] at hnot
  rcases hnot with hcx_gt | hpg_gt
  · have hGc_le : Gamma_c * P.eps_c ≤
        P.eta * alpha_bar * ((min 1 P.sigma / pi_bar) * ‖w_k‖ ^ 2 + P.rho * ‖c x‖) := by
      rw [show Gamma_c * P.eps_c = P.eta * alpha_bar * (P.rho * P.eps_c) by
        dsimp only [Gamma_c, directGammaC, alpha_bar]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP.eta_pos.le halpha_bar_pos.le)
      linarith [mul_le_mul_of_nonneg_left hcx_gt.le hP.rho_pos.le,
        mul_nonneg (div_nonneg (lt_min one_pos hP.sigma_pos).le hpi_bar_pos.le) (sq_nonneg ‖w_k‖)]
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) heps_min.le hGc.le).trans hGc_le
  · obtain ⟨-, -, hw_len⟩ := directTangentStep_spec P hP dualUpdate hf_cd hc_cd hkappa_L hH_norm
    let omega_tan :=
      min (P.sigma / kappa_L ^ 2) (P.tau_tan / Real.sqrt (P.tau_tan ^ 2 + kappa_L ^ 2))
    have homega_pos : 0 < omega_tan :=
      lt_min (div_pos hP.sigma_pos (sq_pos_of_pos hkappa_L))
        (div_pos hP.tau_tan_pos (Real.sqrt_pos.mpr (by positivity)))
    have hw_sq : omega_tan ^ 2 * P.eps_p ^ 2 ≤ ‖w_k‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg homega_pos.le hP.eps_p_pos.le)
        ((mul_le_mul_of_nonneg_left hpg_gt.le homega_pos.le).trans hw_len) 2
    have hGp_le : Gamma_p * P.eps_p ^ 2 ≤
        P.eta * alpha_bar * ((min 1 P.sigma / pi_bar) * ‖w_k‖ ^ 2 + P.rho * ‖c x‖) := by
      rw [show Gamma_p * P.eps_p ^ 2 =
          P.eta * alpha_bar * ((min 1 P.sigma / pi_bar) * (omega_tan ^ 2 * P.eps_p ^ 2)) by
        dsimp only [Gamma_p, directGammaP, alpha_bar, pi_bar, omega_tan]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP.eta_pos.le halpha_bar_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hw_sq
        (div_nonneg (lt_min one_pos hP.sigma_pos).le hpi_bar_pos.le)
      linarith [mul_nonneg hP.rho_pos.le (norm_nonneg (c x))]
    exact (mul_le_mul (min_le_right _ _) (min_le_right _ _) heps_min.le hGp.le).trans hGp_le

/-- Global $O(\max\{\varepsilon_c^{-1}, \varepsilon_p^{-2}\})$ convergence of `directIter`:
under Jacobian regularity (`IsJacobianRegularOn`), basic regularity (`IsBasicRegularity`),
admissible parameters, and uniform boundedness of the Lagrangian Hessian along active
pre-termination iterates, `directIter` reaches a point satisfying `IsDirectTerminated` (and hence
an $(\varepsilon_c, \varepsilon_p)$-KKT stationary point) in at most `K = directIterBound`
iterations. -/
theorem directIter_convergence
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c kappa_L : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : DirectParams) (hP : P.IsAdmissible)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) (hkappa_L : 0 < kappa_L)
    (hdual_hess : ∀ x ∈ X, ‖lagrangianHessian f c x (dualUpdate x)‖ ≤ kappa_L)
    (hseg : ∀ k < directIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0,
      (∀ j ≤ k, ¬ IsDirectTerminated f c P.eps_c P.eps_p
        (directIter f c P dualUpdate x0 j).1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (directIter f c P dualUpdate x0 k).1 +
          t • directSearchDir f c P dualUpdate (directIter f c P dualUpdate x0 k).1 ∈ X) :
    ∃ k < directIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0,
      IsDirectTerminated f c P.eps_c P.eps_p (directIter f c P dualUpdate x0 k).1 ∧
        ∃ lam : EuclideanSpace ℝ (Fin c_dim),
          IsEpsKKTStationary c f P.eps_c P.eps_p (directIter f c P dualUpdate x0 k).1 lam := by
  let K := directIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c kappa_L x0
  let Gamma_c := directGammaC P sigma_J L_f L_c kappa_g kappa_c
  let Gamma_p := directGammaP P sigma_J L_f L_c kappa_g kappa_c kappa_L
  have hdelta_pos : 0 < min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2) :=
    mul_pos (lt_min (directGammaC_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg)
      (directGammaP_pos hP hBreg.L_f_nonneg hBreg.L_c_nonneg hkappa_L))
      (lt_min hP.eps_c_pos (sq_pos_of_pos hP.eps_p_pos))
  by_contra hfail
  have hnot_all : ∀ j < K, ¬ IsDirectTerminated f c P.eps_c P.eps_p
      (directIter f c P dualUpdate x0 j).1 := fun j hj hterm ↦
    hfail ⟨j, hj, hterm,
      (isDirectTerminated_iff_exists_isEpsKKTStationary f c _).mp hterm⟩
  have hseg_all : ∀ k < K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (directIter f c P dualUpdate x0 k).1 +
        t • directSearchDir f c P dualUpdate (directIter f c P dualUpdate x0 k).1 ∈ X :=
    fun k hk ↦ hseg k hk fun j hj ↦ hnot_all j (hj.trans_lt hk)
  let pi_bar := directPiBar P sigma_J kappa_g
  have hpi_bounds : ∀ k ≤ K, P.pi_init ≤ (directIter f c P dualUpdate x0 k).2 ∧
      (directIter f c P dualUpdate x0 k).2 ≤ pi_bar := by
    intro k hk
    induction k with
    | zero => exact ⟨le_rfl, pi_init_le_directPiBar P sigma_J kappa_g⟩
    | succ k ih =>
      obtain ⟨ih_lo, ih_hi⟩ := ih (Nat.le_of_succ_le hk)
      have hxk : (directIter f c P dualUpdate x0 k).1 ∈ X := by
        simpa using hseg_all k hk 0 (left_mem_Icc.mpr zero_le_one)
      rw [directIter_succ, directStateStep_of_not_terminated _ _ _ _ (hnot_all k hk)]
      exact ⟨ih_lo.trans (le_updateMeritParam_left _ _),
        directMeritParam_le hJreg P hP hxk (hBreg.grad_le _ hxk) ih_hi⟩
  have hx_mem : ∀ k ≤ K, (directIter f c P dualUpdate x0 k).1 ∈ X := by
    intro k hk
    rcases lt_or_eq_of_le hk with hk_lt | rfl
    · simpa using hseg_all k hk_lt 0 (left_mem_Icc.mpr zero_le_one)
    · have hK_pos : 0 < K := by dsimp only [K, directIterBound]; exact Nat.succ_pos _
      have hm_lt : K - 1 < K := Nat.sub_lt hK_pos Nat.one_pos
      have hm_succ : K - 1 + 1 = K := Nat.sub_add_cancel hK_pos
      rw [← hm_succ, directIter_succ,
        directStateStep_of_not_terminated _ _ _ _ (hnot_all (K - 1) hm_lt)]
      exact hseg_all (K - 1) hm_lt _
        ⟨pow_nonneg hP.theta_pos.le _, pow_le_one₀ hP.theta_pos.le hP.theta_lt_one.le⟩
  let piSeq (k : ℕ) : ℝ := (directIter f c P dualUpdate x0 (k + 1)).2
  let xSeq (k : ℕ) : EuclideanSpace ℝ (Fin d) := (directIter f c P dualUpdate x0 k).1
  have hpiSeq_bounds : ∀ k < K, P.pi_init ≤ piSeq k ∧ piSeq k ≤ pi_bar := fun k hk ↦
    hpi_bounds (k + 1) hk
  have hstep_dec : ∀ k < K,
      (l2Merit f c (piSeq k) (xSeq (k + 1)) - l2Merit f c (piSeq k) (xSeq k)) / piSeq k ≤
        -(min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) := by
    intro k hk
    have hnotk := hnot_all k hk
    obtain ⟨hpk_lo, hpk_hi⟩ := hpi_bounds k hk.le
    have hdec := directIter_step_dec hJreg hBreg P hP dualUpdate hnotk (hseg_all k hk) hpk_lo hpk_hi
      hkappa_L (hdual_hess _ (hx_mem k hk.le))
    dsimp only at hdec
    have hstep_eq : directIter f c P dualUpdate x0 (k + 1) =
        let pi_k := directMeritParam f c P (xSeq k) (directIter f c P dualUpdate x0 k).2
        (xSeq k + directStepSize f c P dualUpdate (xSeq k) pi_k •
          directSearchDir f c P dualUpdate (xSeq k), pi_k) := by
      rw [directIter_succ, directStateStep_of_not_terminated _ _ _ _ hnotk]
    have hpi_eq : piSeq k = directMeritParam f c P (xSeq k) (directIter f c P dualUpdate x0 k).2 :=
      congrArg Prod.snd hstep_eq
    have hx_eq : xSeq (k + 1) = xSeq k + directStepSize f c P dualUpdate (xSeq k) (piSeq k) •
        directSearchDir f c P dualUpdate (xSeq k) := by
      simpa only [← hpi_eq] using congrArg Prod.fst hstep_eq
    change (l2Merit f c (piSeq k) (xSeq (k + 1)) - l2Merit f c (piSeq k) (xSeq k)) / piSeq k ≤
      -(min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2))
    rw [hx_eq, hpi_eq]
    exact hdec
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
  let piSeq' (k : ℕ) : ℝ := if k < K then piSeq k else pi_bar
  have htel := sum_merit_diff_div_ge_telescope f c xSeq' piSeq' P.pi_init f_low hP.pi_init_pos
    (fun k ↦ by
      dsimp only [piSeq']; by_cases hk : k < K <;> simp only [hk, ↓reduceIte]
      · exact (hpiSeq_bounds k hk).1
      · exact pi_init_le_directPiBar P sigma_J kappa_g)
    (fun k ↦ by
      dsimp only [piSeq']
      by_cases hk1 : k < K <;> by_cases hk2 : k + 1 < K <;> simp only [hk1, hk2, ↓reduceIte]
      · exact (directIter_pi_mono f c P dualUpdate x0 (k + 1)).2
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
        (l2Merit f c (piSeq k) (xSeq (k + 1)) - l2Merit f c (piSeq k) (xSeq k)) / piSeq k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkt : k < K := Finset.mem_range.mp hk
      simp only [xSeq', piSeq', hkt, ↓reduceIte, hkt.le, Nat.succ_le_of_lt hkt]
  have hx0' : xSeq' 0 = x0 := by simp [xSeq', xSeq]
  rw [hx0', hsum_eq] at htel
  have hcomb : -((f x0 - f_low) / P.pi_init) - ‖c x0‖ ≤
      -(K : ℝ) * (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) := by
    have hfl : -((f x0 - f_low) / P.pi_init) = (f_low - f x0) / P.pi_init := by ring
    exact hfl ▸ htel.trans hsum_ub
  have hle_M : (K : ℝ) ≤ ((f x0 - f_low) / P.pi_init + ‖c x0‖) /
      (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) := by
    rw [neg_mul] at hcomb; rw [le_div_iff₀ hdelta_pos]; linarith
  have hlt_K : ((f x0 - f_low) / P.pi_init + ‖c x0‖) /
      (min Gamma_c Gamma_p * min P.eps_c (P.eps_p ^ 2)) < (K : ℝ) := by
    dsimp only [K, directIterBound]; rw [Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  exact hlt_K.not_ge hle_M

/-- Global convergence of `directIter` specialized to the zero dual update $\lambda_{k+1} = 0$. -/
theorem directIter_convergence_zero_dual
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : DirectParams) (hP : P.IsAdmissible) (x0 : EuclideanSpace ℝ (Fin d))
    (hseg : ∀ k < directIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c (max 1 L_f) x0,
      (∀ j ≤ k, ¬ IsDirectTerminated f c P.eps_c P.eps_p
        (directIter f c P (fun _ ↦ 0) x0 j).1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (directIter f c P (fun _ ↦ 0) x0 k).1 +
          t • directSearchDir f c P (fun _ ↦ 0) (directIter f c P (fun _ ↦ 0) x0 k).1 ∈ X) :
    ∃ k < directIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c (max 1 L_f) x0,
      IsDirectTerminated f c P.eps_c P.eps_p (directIter f c P (fun _ ↦ 0) x0 k).1 ∧
        ∃ lam : EuclideanSpace ℝ (Fin c_dim),
          IsEpsKKTStationary c f P.eps_c P.eps_p (directIter f c P (fun _ ↦ 0) x0 k).1 lam :=
  directIter_convergence hJreg hBreg P hP (fun _ ↦ 0) x0 (lt_of_lt_of_le one_pos (le_max_left _ _))
    (fun x hx ↦ by
      have h1 : ‖lagrangianHessian f c x 0‖ ≤ L_f := by
        simpa using norm_lagrangianHessian_le hBreg hx
          (by simp : ‖(0 : EuclideanSpace ℝ (Fin c_dim))‖ ≤ 0)
      exact h1.trans (le_max_right _ _)) hseg

/-- Global convergence of `directIter` specialized to the least-squares multiplier update
$\lambda_{k+1} = -(J_k^\top)^+ \nabla f_k$. -/
theorem directIter_convergence_leastSquares_dual
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {sigma_J kappa_J L_f L_c f_low kappa_g kappa_c : ℝ}
    (hJreg : IsJacobianRegularOn c X sigma_J kappa_J)
    (hBreg : IsBasicRegularity f c X L_f L_c f_low kappa_g kappa_c)
    (P : DirectParams) (hP : P.IsAdmissible) (x0 : EuclideanSpace ℝ (Fin d))
    (hseg : ∀ k < directIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c
        (directKappaL c_dim sigma_J L_f L_c kappa_g) x0,
      (∀ j ≤ k, ¬ IsDirectTerminated f c P.eps_c P.eps_p
        (directIter f c P (leastSquaresMultiplier f c) x0 j).1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (directIter f c P (leastSquaresMultiplier f c) x0 k).1 +
          t • directSearchDir f c P (leastSquaresMultiplier f c)
            (directIter f c P (leastSquaresMultiplier f c) x0 k).1 ∈ X) :
    ∃ k < directIterBound f c P sigma_J L_f L_c f_low kappa_g kappa_c
        (directKappaL c_dim sigma_J L_f L_c kappa_g) x0,
      IsDirectTerminated f c P.eps_c P.eps_p
        (directIter f c P (leastSquaresMultiplier f c) x0 k).1 ∧
        ∃ lam : EuclideanSpace ℝ (Fin c_dim),
          IsEpsKKTStationary c f P.eps_c P.eps_p
            (directIter f c P (leastSquaresMultiplier f c) x0 k).1 lam :=
  directIter_convergence hJreg hBreg P hP (leastSquaresMultiplier f c) x0
    (directKappaL_pos c_dim sigma_J L_f L_c kappa_g)
    (fun x hx ↦ by
      have h1 := norm_lagrangianHessian_le hBreg hx
        (norm_leastSquaresMultiplier_le hJreg hx (hBreg.grad_le x hx))
      simp only [Fintype.card_fin] at h1
      exact h1.trans (le_max_right _ _)) hseg

end DirectAnalysis

/-! ### 5. Non-Vacuity Witness on a Nonconvex Nonlinear Problem in $\mathbb{R}^3$ -/

section Witness

/-- **Full `directIter` nonconvex `Fin 3 → Fin 2` trajectory witness**: on the indefinite
quadratic objective `fin3Obj` and nonlinear constraint map `fin3Con` on `fin3Ball`, starting from
the infeasible point $x_0 = (1/4, 0, 0) \in X$, admissible parameters `P` and the least-squares
multiplier update satisfy every hypothesis of `directIter_convergence`: `x_0` is non-terminated,
all `k` iterates and step segments remain inside `fin3Ball`, step $0$ executes non-trivially to
$(0, 0, 0)$ where
`IsDirectTerminated` and `IsEpsKKTStationary` hold, and both `directGammaC, directGammaP > 0`. -/
theorem exists_direct_nonconvex_witness_fin3 :
    ∃ (P : DirectParams) (x0 : EuclideanSpace ℝ (Fin 3)),
      P.IsAdmissible ∧ x0 ∈ fin3Ball ∧ ¬ IsDirectTerminated fin3Obj fin3Con P.eps_c P.eps_p x0 ∧
      (∀ k : ℕ,
        (directIter fin3Obj fin3Con P (leastSquaresMultiplier fin3Obj fin3Con) x0 k).1 ∈
          fin3Ball) ∧
      (∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let xk :=
          (directIter fin3Obj fin3Con P (leastSquaresMultiplier fin3Obj fin3Con) x0 k).1
        xk + t • directSearchDir fin3Obj fin3Con P
          (leastSquaresMultiplier fin3Obj fin3Con) xk ∈ fin3Ball) ∧
      (directIter fin3Obj fin3Con P (leastSquaresMultiplier fin3Obj fin3Con) x0 1).1 = 0 ∧
      IsDirectTerminated fin3Obj fin3Con P.eps_c P.eps_p
        (directIter fin3Obj fin3Con P (leastSquaresMultiplier fin3Obj fin3Con) x0 1).1 ∧
      (∃ lam : EuclideanSpace ℝ (Fin 2),
        IsEpsKKTStationary fin3Con fin3Obj P.eps_c P.eps_p
          (directIter fin3Obj fin3Con P (leastSquaresMultiplier fin3Obj fin3Con) x0 1).1 lam) ∧
      0 < directGammaC P 1 1 (1 / 4) 1 2 ∧
      0 < directGammaP P 1 1 (1 / 4) 1 2 (directKappaL 2 1 1 (1 / 4) 1) := by
  let P : DirectParams :=
    { eps_c := 1 / 8, eps_p := 1 / 8, tau_tan := 1 / 2, sigma := 1 / 2,
      pi_init := 1, rho := 1 / 2, eta := 1 / 4, theta := 1 / 2 }
  have hP : P.IsAdmissible := by rw [DirectParams.isAdmissible_iff]; dsimp only [P]; norm_num
  let du := leastSquaresMultiplier fin3Obj fin3Con
  let x0 : EuclideanSpace ℝ (Fin 3) := (1 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hnx0 : ‖x0‖ = 1 / 4 := by norm_num [x0, norm_smul, PiLp.norm_single]
  have hx0 : x0 ∈ fin3Ball := by rw [fin3Ball_mem_iff, hnx0]; norm_num
  have hc_x0 : fin3Con x0 = (1 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [fin3Con_apply, x0, EuclideanSpace.single]
  have hnorm_c_x0 : ‖fin3Con x0‖ = 1 / 4 := by rw [hc_x0, norm_smul, PiLp.norm_single]; norm_num
  have hnot0 : ¬ IsDirectTerminated fin3Obj fin3Con P.eps_c P.eps_p x0 := by
    rw [isDirectTerminated_iff, not_and_or, not_le]; left; rw [hnorm_c_x0]; norm_num [P]
  have hJ0 : jacobian fin3Con x0 = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]] := by
    rw [fin3Con_jacobian x0]; simp [x0, EuclideanSpace.single]
  have hJ0_mul : jacobian fin3Con x0 * (jacobian fin3Con x0)ᵀ = 1 := by
    rw [hJ0]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hJ0_inj : Function.Injective (jacobian fin3Con x0)ᵀ.mulVec :=
    fin3_isJacobianRegularOn.injective_transpose_mulVec hx0
  have hJ0_pinv : (jacobian fin3Con x0).pinv = (jacobian fin3Con x0)ᵀ := by
    rw [(jacobian_pinv_eq_transpose_mul_inv_gram hJ0_inj).1, hJ0_mul, inv_one, Matrix.mul_one]
  have hJ0T_c : (jacobian fin3Con x0)ᵀ.toEuclideanLin (fin3Con x0) = x0 := by
    rw [hJ0, hc_x0]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [x0, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hv0 : directNormalStep fin3Con x0 = -x0 := by
    rw [directNormalStep_apply, hJ0_pinv, hJ0T_c]
  have hgrad_x0 : ∇ fin3Obj x0 = x0 := by
    rw [fin3Obj_grad x0]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [x0, EuclideanSpace.single]
  have hw0 : directTangentStep fin3Obj fin3Con P du x0 = 0 := by
    rw [directTangentStep_apply]
    refine projectedCRDirect_of_gbar_eq_zero _ _ _ _ _ ?_
    have hkill : (Optimization.kerProjector (jacobian fin3Con x0)).toEuclideanLin x0 = 0 := by
      have hcomp : (Optimization.kerProjector (jacobian fin3Con x0)).toEuclideanLin
            ((jacobian fin3Con x0)ᵀ.toEuclideanLin (fin3Con x0)) =
          (Optimization.kerProjector (jacobian fin3Con x0) * (jacobian fin3Con x0)ᵀ).toEuclideanLin
            (fin3Con x0) := by apply WithLp.ofLp_injective 2; simp
      conv_lhs => rhs; rw [← hJ0T_c]
      rw [hcomp, Optimization.kerProjector_mul_transpose, map_zero, LinearMap.zero_apply]
    rw [← norm_eq_zero, norm_transpose_toEuclideanLin_eq_norm_proj (kerBasis_orth _),
      kerBasis_mul_transpose, hgrad_x0, hkill, norm_zero]
  have hp0 : directSearchDir fin3Obj fin3Con P du x0 = -x0 := by
    rw [directSearchDir_apply, hv0, hw0, add_zero]
  have hinn : ⟪∇ fin3Obj x0, -x0⟫_ℝ = -(1 / 16 : ℝ) := by
    rw [hgrad_x0, inner_neg_right, real_inner_self_eq_norm_sq, hnx0]; norm_num
  have hpi0 : directMeritParam fin3Obj fin3Con P x0 P.pi_init = 1 := by
    have hcx_ne : fin3Con x0 ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hnorm_c_x0; norm_num at hnorm_c_x0
    rw [directMeritParam_apply, updateMeritParam_apply, directMeritTrial_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hcx_ne, hv0, hinn, hnorm_c_x0]
    dsimp only [P]; norm_num
  have hD0 : meritDirUpper fin3Obj fin3Con x0 (-x0) 1 = -(5 / 16 : ℝ) := by
    have hres := jacobian_directNormalStep_add_con_eq_zero hJ0_inj
    rw [hv0, add_comm] at hres
    rw [meritDirUpper_apply, hres, norm_zero, hnorm_c_x0, hinn]; norm_num
  have hbt0 : directBacktrackExp fin3Obj fin3Con P du x0 1 = 0 := by
    rw [directBacktrackExp_apply]; dsimp only; rw [hp0, hD0]
    refine Optimization.backtrackArmijoExp_eq_zero ?_
    have hf_x0 : fin3Obj x0 = 1 / 32 := by
      simp [fin3Obj_apply, x0, EuclideanSpace.single]; norm_num
    simp only [zero_smul, add_zero, one_smul, add_neg_cancel, l2Merit_apply,
      fin3Obj_zero, fin3Con_zero, norm_zero, mul_zero]
    rw [hf_x0, hnorm_c_x0]; norm_num [P]
  have hx1 : (directIter fin3Obj fin3Con P du x0 1).1 = 0 := by
    rw [directIter_succ, directIter_zero,
      directStateStep_of_not_terminated fin3Obj fin3Con P du (st := (x0, P.pi_init)) hnot0]
    dsimp only; rw [hpi0, hp0, directStepSize_apply, hbt0, pow_zero, one_smul, add_neg_cancel]
  have hgrad0 : ∇ fin3Obj 0 = 0 := by
    rw [fin3Obj_grad 0]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
  have hterm1 : IsDirectTerminated fin3Obj fin3Con P.eps_c P.eps_p 0 := by
    rw [isDirectTerminated_iff, fin3Con_zero, hgrad0, map_zero, norm_zero, norm_zero]
    constructor <;> norm_num [P]
  have htraj : ∀ k : ℕ, (directIter fin3Obj fin3Con P du x0 k).1 = if k = 0 then x0 else 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simpa using hx1
      · have hxk : (directIter fin3Obj fin3Con P du x0 k).1 = 0 := by simpa [hk] using ih
        have hxk_term : IsDirectTerminated fin3Obj fin3Con P.eps_c P.eps_p
            (directIter fin3Obj fin3Con P du x0 k).1 := hxk ▸ hterm1
        rw [directIter_succ, directStateStep_of_terminated fin3Obj fin3Con P du hxk_term]
        simpa using hxk
  have hx_mem : ∀ k : ℕ, (directIter fin3Obj fin3Con P du x0 k).1 ∈ fin3Ball := fun k ↦ by
    rw [htraj k]; split_ifs; exacts [hx0, by simp [fin3Ball_mem_iff]]
  have hp_zero : directSearchDir fin3Obj fin3Con P du 0 = 0 := by
    rw [directSearchDir_apply, directNormalStep_of_con_eq_zero fin3Con_zero, zero_add,
      directTangentStep_apply]
    exact projectedCRDirect_of_gbar_eq_zero _ _ _ _ _ (by simp [hgrad0])
  have hseg_all : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let xk := (directIter fin3Obj fin3Con P du x0 k).1
      xk + t • directSearchDir fin3Obj fin3Con P du xk ∈ fin3Ball := fun k t ht ↦ by
    dsimp only; rw [htraj k]; split_ifs
    · rw [hp0, fin3Ball_mem_iff, show x0 + t • (-x0) = (1 - t) • x0 by
        rw [smul_neg, sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs, hnx0]
      have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      nlinarith
    · rw [hp_zero, smul_zero, add_zero, fin3Ball_mem_iff, norm_zero]; exact one_pos
  have hterm1' : IsDirectTerminated fin3Obj fin3Con P.eps_c P.eps_p
      (directIter fin3Obj fin3Con P du x0 1).1 := by rwa [hx1]
  refine ⟨P, x0, hP, hx0, hnot0, hx_mem, hseg_all, hx1, hterm1',
    (isDirectTerminated_iff_exists_isEpsKKTStationary _ _ _).mp hterm1',
    directGammaC_pos hP zero_le_one (by norm_num),
    directGammaP_pos hP zero_le_one (by norm_num) (directKappaL_pos 2 1 1 (1 / 4) 1)⟩

end Witness

end Papers.arxiv_2609_09683

