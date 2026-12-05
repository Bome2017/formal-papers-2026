module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2607_14272.Equivalence

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gaussian Witness, Unifying Potentials, and LyaGuide Variants (`arXiv:2607.14272v1`)

Formalization of a concrete contracting Gaussian joint witness for guided flow matching and
Lyapunov stability, the four unifying guidance potentials (classifier, reward, energy-based model,
and inverse-problem guidance), and the asymptotic and component-wise Lyapunov guidance variants
(`LyaGuide-AS` and `LyaGuide-CS`) in Section IV-A and Appendix B-C of Jingdong Zhang, Xinze Li,
Yize Jiang, Luan Yang, Minkai Xu, and Junhong Liu, *Lyapunov Guidance: A Unified Framework for
Stabilizing Generative Flows* (`arXiv:2607.14272v1`).

## Main declarations

- **Concrete joint witness for guided flow matching and Lyapunov stability**:
  - `gaussian_joint_lyapunov_guidance_witness`: explicit contracting 1D Gaussian flow satisfying
    positivity, Gaussian normalization `Z_t = \int e^{-J} p_t`, the base continuity equation, the
    weighted divergence PDE, the reweighted continuity equation, global Lyapunov exponential decay,
    and closed-form exponentially converging guided trajectories.
- **Unifying guidance potentials**:
  - `classifier_guidance_potential`: log-likelihood potential `V_y(x) = -\log p(y \mid x)` and
    exact Bayesian posterior recovery `p'_t(x) = p(x, y) / \int p(z, y)\,d\mu(z)`.
  - `reward_guidance_potential`: negated reward potential `V(x) = -R(x)` and equivalence between
    Lyapunov decrease and reward ascent.
  - `ebm_guidance_potential`: Boltzmann energy potential `V(x) = E(x)` and normalized Gibbs target
    recovery under uniform reference density.
  - `inverse_problem_guidance_potential`: Gaussian measurement potential
    `V_y(x) = \frac{1}{2\sigma^2}\|H(x) - y\|^2`, adjoint-Fréchet gradient formula, and posterior
    reweighting.
- **Asymptotic and component-wise variants (`LyaGuide-AS` and `LyaGuide-CS`)**:
  - `IsAsymptoticLyapunovOn`, `isAsymptoticLyapunovOn_def`, `isAsymptoticLyapunovOn_iff`,
    `isAsymptoticLyapunovOn_of_isLocalLyapunovOn`, `asymptotic_stability_of_lyaguide_as`,
    `asymptotic_stability_of_lyaguide_as_autonomous`: strict Lie-derivative decrease (`\delta = 0`)
    and asymptotic convergence on general Hilbert spaces and finite-dimensional autonomous flows.
  - `IsComponentwiseLyapunovOn`, `isComponentwiseLyapunovOn_def`, `isComponentwiseLyapunovOn_iff`,
    `isLocalLyapunovOn_of_componentwise`, `local_exp_stability_of_componentwise`: coordinate-wise
    Lyapunov decrease on `EuclideanSpace ℝ (Fin d)` and resulting local exponential stability at
    rate `d \delta / p`.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`):
  - Section IV-A, Theorem 2 (`\label{main thm}`, lines 307–315):
    `gaussian_joint_lyapunov_guidance_witness`.
  - Section IV-A, Proposition 2 (`\label{prop1}`, lines 344–356) and Appendix B-C
    (`\label{sec unifying results}`, lines 1052–1092):
    `classifier_guidance_potential`, `reward_guidance_potential`, `ebm_guidance_potential`,
    `inverse_problem_guidance_potential`.
  - Section IV-A (*Variants of LyaGuide*: `LyaGuide-ES`, `LyaGuide-AS`, `LyaGuide-CS`, lines
    360–367):
    `IsAsymptoticLyapunovOn`, `asymptotic_stability_of_lyaguide_as`,
    `asymptotic_stability_of_lyaguide_as_autonomous`, `IsComponentwiseLyapunovOn`,
    `isLocalLyapunovOn_of_componentwise`, `local_exp_stability_of_componentwise`.

## Formalization Notes

In Proposition 2 (`\label{prop1}`, line 349, repeated at line 1059), the EBM bullet writes
`V(\vx) = -E(\vx)` for target `p(\vx) \propto e^{-E(\vx)}`, whereas the proof in Appendix B-C
(lines 1087–1091) uses `V(x) = E(x)` so that `p'_t(x) = Z^{-1} p_t(x) e^{-E(x)}` and Lyapunov
descent moves toward low-energy modes; `ebm_guidance_potential` formalizes `V = E` and
`erratum_prop2_ebm_sign` in `Papers.arxiv_2607_14272.Errata` records the sign discrepancy.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace Interval

/-! ### 1. Concrete Joint Witness for Guided Flow Matching and Lyapunov Stability -/

section GaussianWitness

private lemma divField_fin_one_eq_deriv (v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) (hv : DifferentiableAt ℝ v x) :
    divField v x = deriv (fun r : ℝ ↦ (v (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0)
      (x 0) := by
  rw [divField_eq_sum, Fin.sum_univ_one]
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hex : e (x 0) = x := by ext i; fin_cases i; simp [e]
  have he1 : e 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by simp [e]
  have hv' : DifferentiableAt ℝ v (e (x 0)) := by rw [hex]; exact hv
  have hcomp : HasDerivAt (fun r : ℝ ↦ (v (e r)) 0) (p0 ((fderiv ℝ v x) (e 1))) (x 0) := by
    have h1 := p0.hasFDerivAt.comp (x 0) (hv'.hasFDerivAt.comp (x 0) e.hasFDerivAt)
    simpa [Function.comp_def, hex, p0] using h1.hasDerivAt
  have he_app : ∀ r : ℝ, e r = r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := fun _ ↦ rfl
  simp_rw [he_app] at hcomp
  change ⟪EuclideanSpace.single 0 (1 : ℝ), fderiv ℝ v x (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ =
    deriv (fun r : ℝ ↦ (v (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0) (x 0)
  rw [hcomp.deriv, one_smul, PiLp.inner_apply]; simp [p0]

private def gaussP (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (Real.exp t / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * Real.exp (2 * t) * x 0 ^ 2)

private def gaussJ (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * x 0 ^ 2

private def gaussZ (t : ℝ) : ℝ := Real.exp t / Real.sqrt (Real.exp (2 * t) + 1)

private def gaussU (_t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := -x

private def gaussC (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (Real.exp (2 * t) + 1)⁻¹ • x

private lemma gradient_gaussJ (x : EuclideanSpace ℝ (Fin 1)) : ∇ gaussJ x = x := by
  have heq : gaussJ = fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [gaussJ]
  rw [heq, TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x]; simp

private lemma differentiableAt_gaussP_space (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (gaussP t) x := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have heq : gaussP t = fun y : EuclideanSpace ℝ (Fin 1) ↦
      (Real.exp t / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(1 / 2 : ℝ) * Real.exp (2 * t) * (p0 y) ^ 2) := rfl
  rw [heq]
  exact (((p0.differentiableAt.pow 2).const_mul (-(1 / 2 : ℝ) * Real.exp (2 * t))).exp).const_mul _

private lemma hasDerivAt_gaussZ (t : ℝ) :
    HasDerivAt gaussZ ((Real.exp (2 * t) + 1)⁻¹ * gaussZ t) t := by
  have hexp2 := (HasDerivAt.exp ((hasDerivAt_id' t).const_mul 2)).add_const 1
  have hdiv := (Real.hasDerivAt_exp t).div (HasDerivAt.sqrt hexp2 (by positivity))
    (Real.sqrt_ne_zero'.mpr (by positivity))
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (Real.exp (2 * t) + 1) ^ 2 = Real.exp (2 * t) + 1 :=
    Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (Real.exp (2 * t) + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [gaussZ]; field_simp [hne]; rw [hsq]; ring

private lemma deriv_mul_exp_neg_mul_sq (A B C x : ℝ) :
    deriv (fun r : ℝ ↦ A * (Real.exp (-B * r ^ 2) * (C * r))) x =
      A * C * (1 - 2 * B * x ^ 2) * Real.exp (-B * x ^ 2) := by
  have hexp := ((by simpa using hasDerivAt_pow 2 x :
    HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x) x).const_mul (-B)).exp
  have hlin : HasDerivAt (fun r : ℝ ↦ C * r) C x := by
    simpa using (hasDerivAt_id' x).const_mul C
  exact ((hexp.mul hlin).const_mul A).deriv.trans (by ring)

private lemma gauss_base_pde (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    deriv (fun s ↦ gaussP s x) t + divField (fun y ↦ gaussP t y • gaussU t y) x = 0 := by
  have hdt : HasDerivAt (fun s ↦ gaussP s x) ((1 - Real.exp (2 * t) * x 0 ^ 2) * gaussP t x) t := by
    have h1 := (Real.hasDerivAt_exp t).div_const (Real.sqrt (2 * Real.pi))
    have h2 := (((HasDerivAt.exp ((hasDerivAt_id' t).const_mul 2)).const_mul
      (-(1 / 2 : ℝ))).mul_const (x 0 ^ 2)).exp
    exact (h1.mul h2).congr_deriv (by simp only [gaussP]; ring)
  have hpu_d : DifferentiableAt ℝ (fun y ↦ gaussP t y • gaussU t y) x :=
    (differentiableAt_gaussP_space t x).smul differentiableAt_id.neg
  have hdiv : divField (fun y ↦ gaussP t y • gaussU t y) x =
      (-1 + Real.exp (2 * t) * x 0 ^ 2) * gaussP t x := by
    rw [divField_fin_one_eq_deriv (fun y ↦ gaussP t y • gaussU t y) x hpu_d]
    have heq_r : (fun r : ℝ ↦ (gaussP t (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) •
        gaussU t (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0) =
        fun r : ℝ ↦ (Real.exp t / Real.sqrt (2 * Real.pi)) *
          (Real.exp (-((1 / 2 : ℝ) * Real.exp (2 * t)) * r ^ 2) * ((-1 : ℝ) * r)) := by
      ext r; simp [gaussP, gaussU, mul_assoc, neg_mul]
    rw [heq_r, deriv_mul_exp_neg_mul_sq]; simp only [gaussP, neg_mul]; ring
  rw [hdt.deriv, hdiv]; ring

private lemma gauss_reweighted_eq (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    reweightedDensity gaussP gaussJ gaussZ t y =
      (Real.sqrt (Real.exp (2 * t) + 1) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(1 / 2 : ℝ) * (Real.exp (2 * t) + 1) * y 0 ^ 2) := by
  simp only [reweightedDensity_apply, gaussZ, gaussP, gaussJ]
  have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hsq_ne : Real.sqrt (Real.exp (2 * t) + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h1 : (Real.exp t / Real.sqrt (Real.exp (2 * t) + 1))⁻¹ *
      Real.exp (-((1 / 2 : ℝ) * y 0 ^ 2)) *
      ((Real.exp t / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(1 / 2 : ℝ) * Real.exp (2 * t) * y 0 ^ 2)) =
      ((Real.exp t / Real.sqrt (Real.exp (2 * t) + 1))⁻¹ *
        (Real.exp t / Real.sqrt (2 * Real.pi))) *
      (Real.exp (-((1 / 2 : ℝ) * y 0 ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * Real.exp (2 * t) * y 0 ^ 2)) := by ring
  rw [h1, ← Real.exp_add]
  congr 1
  · field_simp [hexp_ne, hsq_ne]
  · congr 1; ring

private lemma gauss_weighted_div (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    divField (fun y ↦ reweightedDensity gaussP gaussJ gaussZ t y • gaussC t y) x =
      reweightedDensity gaussP gaussJ gaussZ t x *
        (⟪∇ gaussJ x, gaussU t x⟫_ℝ + deriv gaussZ t / gaussZ t) := by
  have hp'_d : DifferentiableAt ℝ (reweightedDensity gaussP gaussJ gaussZ t) x := by
    have hJ_d : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (gaussZ t)⁻¹ * Real.exp (-gaussJ y)) x :=
      (((EuclideanSpace.proj (0 : Fin 1)).differentiableAt.pow 2).const_mul
        (1 / 2 : ℝ)).neg.exp.const_mul (gaussZ t)⁻¹
    exact hJ_d.mul (differentiableAt_gaussP_space t x)
  have hp'c_d : DifferentiableAt ℝ
      (fun y ↦ reweightedDensity gaussP gaussJ gaussZ t y • gaussC t y) x :=
    hp'_d.smul (differentiableAt_id.const_smul (Real.exp (2 * t) + 1)⁻¹)
  rw [divField_fin_one_eq_deriv
    (fun y ↦ reweightedDensity gaussP gaussJ gaussZ t y • gaussC t y) x hp'c_d]
  have heq_r : (fun r : ℝ ↦
      (reweightedDensity gaussP gaussJ gaussZ t (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) •
        gaussC t (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0) =
      fun r : ℝ ↦ (Real.sqrt (Real.exp (2 * t) + 1) / Real.sqrt (2 * Real.pi)) *
        (Real.exp (-((1 / 2 : ℝ) * (Real.exp (2 * t) + 1)) * r ^ 2) *
          ((Real.exp (2 * t) + 1)⁻¹ * r)) := by
    ext r
    rw [PiLp.smul_apply, smul_eq_mul, gauss_reweighted_eq]
    simp [gaussC, mul_assoc, neg_mul]
  rw [heq_r, deriv_mul_exp_neg_mul_sq, gauss_reweighted_eq t x, gradient_gaussJ x,
    (hasDerivAt_gaussZ t).deriv]
  have hrhs_ip : ⟪x, gaussU t x⟫_ℝ = -x 0 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [Fin.isValue, gaussU, PiLp.neg_apply, RCLike.inner_apply, conj_trivial]; ring
  rw [hrhs_ip]
  have hZ_ne : gaussZ t ≠ 0 :=
    (div_pos (Real.exp_pos t) (Real.sqrt_pos.mpr (by positivity))).ne'
  have hpos : Real.exp (2 * t) + 1 ≠ 0 := by positivity
  field_simp [hZ_ne, hpos]; ring

private lemma gauss_sqrt_exp_le (t : ℝ) :
    Real.sqrt (2 / (Real.exp (2 * t) + 1)) ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
  have hpos : 0 < Real.exp (2 * t) + 1 := by positivity
  have hle : 2 / (Real.exp (2 * t) + 1) ≤ (Real.exp (-(1 / 2 : ℝ) * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h2t : (2 : ℕ) * (-(1 / 2 : ℝ) * t) = -t := by norm_num; ring
    rw [h2t, div_le_iff₀ hpos]
    have hmul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2exp : 2 * Real.exp t ≤ Real.exp (2 * t) + 1 := by
      have hexp2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add, two_mul]
      nlinarith [sq_nonneg (Real.exp t - 1)]
    calc (2 : ℝ) = (2 * Real.exp t) * Real.exp (-t) := by rw [mul_assoc, hmul, mul_one]
      _ ≤ (Real.exp (2 * t) + 1) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h2exp (Real.exp_pos _).le
      _ = Real.exp (-t) * (Real.exp (2 * t) + 1) := mul_comm _ _
  simpa [Real.sqrt_sq (Real.exp_pos _).le] using Real.sqrt_le_sqrt hle

/-- **Concrete joint witness for guided flow matching and Lyapunov stability**: on
`EuclideanSpace ℝ (Fin 1)`, the time-varying Gaussian density
`p t x = (exp t / √(2π)) * exp (-(1 / 2) * exp (2 * t) * x 0 ^ 2)`, base contraction field
`u t x = -x`, quadratic energy `J x = V x = (1 / 2) * x 0 ^ 2`, partition function
`Z t = ∫ x, exp (-J x) * p t x = exp t / √(exp (2 * t) + 1)`, and guidance control
`c t x = (exp (2 * t) + 1)⁻¹ • x` simultaneously satisfy positivity, exact Gaussian normalization,
the base continuity equation, the weighted divergence PDE, the reweighted continuity equation,
global Lyapunov exponential stability on `[0, ∞)`, and closed-form guided trajectories converging
exponentially to `0`. -/
theorem gaussian_joint_lyapunov_guidance_witness :
    ∃ (p : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (J : EuclideanSpace ℝ (Fin 1) → ℝ)
      (Z : ℝ → ℝ)
      (u c : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      (∀ t x, 0 < p t x ∧ 0 < Z t) ∧
      (∀ t, Z t = ∫ x, Real.exp (-J x) * p t x) ∧
      (∀ t x, deriv (fun s ↦ p s x) t + divField (fun y ↦ p t y • u t y) x = 0) ∧
      (∀ t x, divField (fun y ↦ reweightedDensity p J Z t y • c t y) x =
        reweightedDensity p J Z t x * (⟪∇ J x, u t x⟫_ℝ + deriv Z t / Z t)) ∧
      (∀ t x, deriv (fun s ↦ reweightedDensity p J Z s x) t +
        divField (fun y ↦ reweightedDensity p J Z t y • (u t y + c t y)) x = 0) ∧
      (∀ t ≥ 0, ∀ x, ⟪∇ J x, u t x + c t x⟫_ℝ ≤ -1 * shiftedLyapunov J 0 x) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 1),
        let γ : ℝ → EuclideanSpace ℝ (Fin 1) :=
          fun t ↦ Real.sqrt (2 / (Real.exp (2 * t) + 1)) • x₀
        γ 0 = x₀ ∧
        (∀ t, HasDerivAt γ (u t (γ t) + c t (γ t)) t) ∧
        (∀ t ≥ 0, ‖γ t‖ ≤ ‖x₀‖ * Real.exp (-(1 / 2 : ℝ) * t)) ∧
        Tendsto γ atTop (𝓝 0)) := by
  refine ⟨gaussP, gaussJ, gaussZ, gaussU, gaussC, ?_, ?_, gauss_base_pde, gauss_weighted_div,
    ?_, ?_, ?_⟩
  · intro t _
    exact ⟨mul_pos (div_pos (Real.exp_pos t) (Real.sqrt_pos.mpr (by positivity)))
      (Real.exp_pos _), div_pos (Real.exp_pos t) (Real.sqrt_pos.mpr (by positivity))⟩
  · intro t
    let e₁ : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0
        invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
        left_inv := fun x ↦ by ext i; fin_cases i; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        norm_map' := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_one]
          simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
          rfl }
    have hsub : ∀ x : EuclideanSpace ℝ (Fin 1),
        Real.exp (-gaussJ x) * gaussP t x =
          (Real.exp t / Real.sqrt (2 * Real.pi)) *
            Real.exp (-((Real.exp (2 * t) + 1) / 2) * (e₁ x) ^ 2) := fun x ↦ by
      change Real.exp (-gaussJ x) * gaussP t x =
        (Real.exp t / Real.sqrt (2 * Real.pi)) *
          Real.exp (-((Real.exp (2 * t) + 1) / 2) * (x 0) ^ 2)
      simp only [gaussJ, gaussP]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have heq_f : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-gaussJ x) * gaussP t x) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.exp t / Real.sqrt (2 * Real.pi)) *
          Real.exp (-((Real.exp (2 * t) + 1) / 2) * (e₁ x) ^ 2) :=
      funext hsub
    have hint1 : (∫ x : EuclideanSpace ℝ (Fin 1), (Real.exp t / Real.sqrt (2 * Real.pi)) *
          Real.exp (-((Real.exp (2 * t) + 1) / 2) * (e₁ x) ^ 2)) =
        ∫ r : ℝ, (Real.exp t / Real.sqrt (2 * Real.pi)) *
          Real.exp (-((Real.exp (2 * t) + 1) / 2) * r ^ 2) :=
      e₁.measurePreserving.integral_comp e₁.toHomeomorph.measurableEmbedding
        (fun r : ℝ ↦ (Real.exp t / Real.sqrt (2 * Real.pi)) *
          Real.exp (-((Real.exp (2 * t) + 1) / 2) * r ^ 2))
    rw [heq_f, hint1, integral_const_mul, integral_gaussian]
    have hpos : 0 < Real.exp (2 * t) + 1 := by positivity
    simp only [gaussZ]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity) Real.pi]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
      Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr hpos]
    rw [← Real.sqrt_mul (by positivity), mul_div_cancel₀ _ two_ne_zero]
  · intro t x
    have hZ_pos : 0 < gaussZ t := div_pos (Real.exp_pos t) (Real.sqrt_pos.mpr (by positivity))
    have hp_td : DifferentiableAt ℝ (fun s ↦ gaussP s x) t :=
      ((Real.hasDerivAt_exp t).div_const (Real.sqrt (2 * Real.pi))).differentiableAt.mul
        (((HasDerivAt.exp ((hasDerivAt_id' t).const_mul 2)).differentiableAt.const_mul
          (-(1 / 2 : ℝ))).mul_const (x 0 ^ 2)).exp
    have hJ_xd : DifferentiableAt ℝ gaussJ x :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        ℝ).differentiableAt.pow 2).const_mul (1 / 2 : ℝ)
    have hc_xd : DifferentiableAt ℝ (gaussC t) x :=
      differentiableAt_id.const_smul (Real.exp (2 * t) + 1)⁻¹
    exact (weighted_divergence_iff hZ_pos (hasDerivAt_gaussZ t).differentiableAt hp_td
      hJ_xd (differentiableAt_gaussP_space t x) differentiableAt_id.neg
      hc_xd (gauss_base_pde t x)).mpr (gauss_weighted_div t x)
  · intro t (ht : 0 ≤ t) x
    rw [gradient_gaussJ x, shiftedLyapunov_apply]
    have hJ0 : gaussJ 0 = 0 := by simp [gaussJ]
    rw [hJ0, sub_zero]
    have hsum : gaussU t x + gaussC t x = -(Real.exp (2 * t) / (Real.exp (2 * t) + 1)) • x := by
      ext i
      simp only [gaussU, gaussC, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      have hpos : Real.exp (2 * t) + 1 ≠ 0 := by positivity
      field_simp [hpos]; ring
    rw [hsum, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, gaussJ]
    have hexp1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have hrate : (1 / 2 : ℝ) ≤ Real.exp (2 * t) / (Real.exp (2 * t) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    nlinarith [sq_nonneg (x 0)]
  · intro x₀
    dsimp only
    have hnorm : ∀ t ≥ 0,
        ‖Real.sqrt (2 / (Real.exp (2 * t) + 1)) • x₀‖ ≤
          ‖x₀‖ * Real.exp (-(1 / 2 : ℝ) * t) := fun t _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_left (gauss_sqrt_exp_le t) (norm_nonneg x₀)
    have h0 : Real.sqrt (2 / (Real.exp (2 * 0) + 1)) • x₀ = x₀ := by
      have h1 : Real.sqrt (2 / (Real.exp (2 * 0) + 1)) = 1 := by norm_num
      rw [h1, one_smul]
    refine ⟨h0, fun t ↦ ?_, hnorm,
      tendsto_zero_of_norm_le_mul_exp (by norm_num : (0 : ℝ) < 1 / 2)
        (fun t ht ↦ (hnorm t ht).trans_eq (by rw [sub_zero]))⟩
    have hden := (HasDerivAt.exp ((hasDerivAt_id' t).const_mul 2)).add_const 1
    have hquot := HasDerivAt.div (hasDerivAt_const t (2 : ℝ)) hden (by positivity)
    have hq_pos : 2 / (Real.exp (2 * t) + 1) ≠ 0 :=
      (div_pos (by norm_num) (by positivity)).ne'
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 / (Real.exp (2 * s) + 1)))
        ((-(Real.exp (2 * t) / (Real.exp (2 * t) + 1))) *
          Real.sqrt (2 / (Real.exp (2 * t) + 1))) t := by
      refine (HasDerivAt.sqrt hquot hq_pos).congr_deriv ?_
      have hpos : Real.exp (2 * t) + 1 ≠ 0 := by positivity
      have hsq_ne : Real.sqrt (2 / (Real.exp (2 * t) + 1)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by positivity)
      have hsq_eq : Real.sqrt (2 / (Real.exp (2 * t) + 1)) *
          Real.sqrt (2 / (Real.exp (2 * t) + 1)) = 2 / (Real.exp (2 * t) + 1) :=
        Real.mul_self_sqrt (by positivity)
      change (0 * (Real.exp (2 * t) + 1) - 2 * (Real.exp (2 * t) * (2 * 1))) /
          (Real.exp (2 * t) + 1) ^ 2 / (2 * Real.sqrt (2 / (Real.exp (2 * t) + 1))) =
        -(Real.exp (2 * t) / (Real.exp (2 * t) + 1)) * Real.sqrt (2 / (Real.exp (2 * t) + 1))
      rw [div_div, eq_comm, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hpos)
        (mul_ne_zero two_ne_zero hsq_ne))]
      have hmul_sq : -(Real.exp (2 * t) / (Real.exp (2 * t) + 1)) *
          Real.sqrt (2 / (Real.exp (2 * t) + 1)) *
          ((Real.exp (2 * t) + 1) ^ 2 * (2 * Real.sqrt (2 / (Real.exp (2 * t) + 1)))) =
        -(Real.exp (2 * t) / (Real.exp (2 * t) + 1)) * ((Real.exp (2 * t) + 1) ^ 2 * 2) *
          (Real.sqrt (2 / (Real.exp (2 * t) + 1)) *
            Real.sqrt (2 / (Real.exp (2 * t) + 1))) := by ring
      rw [hmul_sq, hsq_eq]
      field_simp [hpos]; ring
    refine (hsqrt.smul_const x₀).congr_deriv ?_
    ext i; simp only [gaussU, gaussC, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    have hpos : Real.exp (2 * t) + 1 ≠ 0 := by positivity
    field_simp [hpos]; ring

end GaussianWitness

/-! ### 2. Unifying Guidance Paradigms -/

section UnifyingGuidance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Classifier guidance potential**: for conditional likelihood `p_cond x = p(y | x) > 0`,
choosing `V_y x = -Real.log (p_cond x)` yields `reweightedDensity p V_y Z t x = (Z t)⁻¹ * p_cond x
* p t x`, has gradient `∇ V_y x = -(p_cond x)⁻¹ • ∇ p_cond x`, and recovers the normalized Bayesian
posterior `p_joint x / ∫ z, p_joint z ∂μ` when `p_cond z > 0`, `p_joint z = p_cond z * p t z`, and
`Z t = ∫ z, Real.exp (-V_y z) * p t z ∂μ`. -/
theorem classifier_guidance_potential [MeasurableSpace E] (μ : Measure E)
    {p : ℝ → E → ℝ} {p_cond p_joint : E → ℝ} {Z : ℝ → ℝ} {t : ℝ} {x : E}
    (hp_cond : 0 < p_cond x) :
    let V_y : E → ℝ := fun z ↦ -Real.log (p_cond z)
    Real.exp (-V_y x) = p_cond x ∧
      reweightedDensity p V_y Z t x = (Z t)⁻¹ * p_cond x * p t x ∧
      (DifferentiableAt ℝ p_cond x → ∇ V_y x = -(p_cond x)⁻¹ • ∇ p_cond x) ∧
      ((∀ z, 0 < p_cond z) → (∀ z, p_joint z = p_cond z * p t z) →
        Z t = ∫ z, Real.exp (-V_y z) * p t z ∂μ →
        reweightedDensity p V_y Z t x = p_joint x / ∫ z, p_joint z ∂μ) := by
  intro V_y
  have hexp : Real.exp (-V_y x) = p_cond x := by
    simp only [V_y, neg_neg]
    exact Real.exp_log hp_cond
  refine ⟨hexp, by rw [reweightedDensity_apply, hexp], fun hdiff ↦ ?_,
    fun hp_all hjoint hZ ↦ ?_⟩
  · exact ((Real.hasDerivAt_log hp_cond.ne').neg.comp_hasGradientAt hdiff.hasGradientAt).gradient
  · have hint_eq : (fun z ↦ Real.exp (-V_y z) * p t z) = p_joint := by
      ext z
      simp only [V_y, neg_neg, Real.exp_log (hp_all z), hjoint z]
    rw [reweightedDensity_apply, hexp, mul_assoc, ← hjoint x, hZ, hint_eq, inv_mul_eq_div]

/-- **Reward guidance potential**: for a reward function `R : E → ℝ`, choosing `V x = -R x` yields
`reweightedDensity p V Z t x = (Z t)⁻¹ * Real.exp (R x) * p t x`, and Lyapunov decrease along
`u + c` is equivalent to reward ascent:
`⟪∇ V x, u t x + c t x⟫_ℝ ≤ -δ * shiftedLyapunov V xStar x ↔
δ * (R xStar - R x) ≤ ⟪∇ R x, u t x + c t x⟫_ℝ`. -/
theorem reward_guidance_potential {p : ℝ → E → ℝ} {R : E → ℝ} {Z : ℝ → ℝ}
    {u c : ℝ → E → E} {xStar x : E} {δ t : ℝ} :
    let V : E → ℝ := fun z ↦ -R z
    reweightedDensity p V Z t x = (Z t)⁻¹ * Real.exp (R x) * p t x ∧
      ∇ V x = -∇ R x ∧
      (⟪∇ V x, u t x + c t x⟫_ℝ ≤ -δ * shiftedLyapunov V xStar x ↔
        δ * (R xStar - R x) ≤ ⟪∇ R x, u t x + c t x⟫_ℝ) := by
  intro V
  have hgrad : ∇ V x = -∇ R x := TauCeti.gradient_neg
  refine ⟨by simp [V, reweightedDensity_apply], hgrad, ?_⟩
  rw [hgrad, inner_neg_left, shiftedLyapunov_apply]
  simp only [V]
  constructor <;> intro h <;> linarith

/-- **Energy-based model (EBM) guidance potential**: for an energy function `E_energy : E → ℝ`
defining a Boltzmann target `p(x) ∝ exp (-E_energy x)`, choosing `V x = E_energy x` yields
`reweightedDensity p V Z t x = (Z t)⁻¹ * Real.exp (-E_energy x) * p t x`, reduces to the normalized
Boltzmann density `(∫ z, Real.exp (-E_energy z) ∂μ)⁻¹ * Real.exp (-E_energy x)` when `p t` is
uniform (`p t z = p₀ > 0`), and enforces descent toward low-energy modes `xStar`. -/
theorem ebm_guidance_potential [MeasurableSpace E] (μ : Measure E)
    {p : ℝ → E → ℝ} {E_energy : E → ℝ} {Z : ℝ → ℝ}
    {u c : ℝ → E → E} {xStar x : E} {δ t p₀ : ℝ} :
    reweightedDensity p E_energy Z t x = (Z t)⁻¹ * Real.exp (-E_energy x) * p t x ∧
      ((∀ z, p t z = p₀) → 0 < p₀ → Z t = ∫ z, Real.exp (-E_energy z) * p t z ∂μ →
        reweightedDensity p E_energy Z t x =
          (∫ z, Real.exp (-E_energy z) ∂μ)⁻¹ * Real.exp (-E_energy x)) ∧
      (⟪∇ E_energy x, u t x + c t x⟫_ℝ ≤ -δ * shiftedLyapunov E_energy xStar x ↔
        ⟪∇ E_energy x, u t x + c t x⟫_ℝ ≤ -δ * (E_energy x - E_energy xStar)) := by
  refine ⟨rfl, ?_, Iff.rfl⟩
  intro hconst hp₀ hZ
  have hZ_eq : Z t = p₀ * ∫ z, Real.exp (-E_energy z) ∂μ := by
    rw [hZ]
    have heq : (fun z ↦ Real.exp (-E_energy z) * p t z) = fun z ↦ p₀ * Real.exp (-E_energy z) := by
      ext z; rw [hconst z, mul_comm]
    rw [heq, integral_const_mul]
  rw [reweightedDensity_apply, hconst x, hZ_eq, mul_inv]
  field_simp [hp₀.ne']

/-- **Inverse problem guidance potential**: for forward operator `H : E → F`, observation `y : F`,
and noise scale `σ ≠ 0`, choosing `V_y x = (2 * σ ^ 2)⁻¹ * ‖H x - y‖ ^ 2` yields
`reweightedDensity p V_y Z t x = (Z t)⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖H x - y‖ ^ 2) * p t x`,
matches Bayesian posterior reweighting under Gaussian likelihood
`p_like z = C * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖H z - y‖ ^ 2)` (`0 < C`), and has gradient
`∇ V_y x = (σ ^ 2)⁻¹ • (fderiv ℝ H x).adjoint (H x - y)` whenever `H` is differentiable at `x`. -/
theorem inverse_problem_guidance_potential [MeasurableSpace E] (μ : Measure E)
    {p : ℝ → E → ℝ} {H : E → F} {y : F} {Z : ℝ → ℝ} {σ C : ℝ} {t : ℝ} {x : E} (hσ : σ ≠ 0) :
    let V_y : E → ℝ := fun z ↦ (2 * σ ^ 2)⁻¹ * ‖H z - y‖ ^ 2
    reweightedDensity p V_y Z t x =
        (Z t)⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖H x - y‖ ^ 2) * p t x ∧
      (DifferentiableAt ℝ H x →
        ∇ V_y x = (σ ^ 2)⁻¹ • ContinuousLinearMap.adjoint (fderiv ℝ H x) (H x - y)) ∧
      (0 < C → Z t = ∫ z, Real.exp (-V_y z) * p t z ∂μ →
        let p_like : E → ℝ := fun z ↦ C * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖H z - y‖ ^ 2)
        reweightedDensity p V_y Z t x = (p_like x * p t x) / ∫ z, p_like z * p t z ∂μ) := by
  intro V_y
  refine ⟨by simp [V_y, reweightedDensity_apply, neg_mul], fun hH ↦ ?_, ?_⟩
  · have hVy := (HasFDerivAt.norm_sq (hH.hasFDerivAt.sub_const y)).const_mul (2 * σ ^ 2)⁻¹
    have hgrad : HasGradientAt V_y
        ((σ ^ 2)⁻¹ • ContinuousLinearMap.adjoint (fderiv ℝ H x) (H x - y)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hVy.congr_fderiv ?_
      ext v
      rw [smul_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
      field_simp [hσ]
    exact hgrad.gradient
  · intro hC hZ
    dsimp only
    have hp_like_eq : (fun z ↦ (C * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖H z - y‖ ^ 2)) * p t z) =
        fun z ↦ C * (Real.exp (-V_y z) * p t z) := by
      ext z; simp only [V_y, neg_mul]; ring
    have h_int_like :
        ∫ z, (C * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖H z - y‖ ^ 2)) * p t z ∂μ = C * Z t := by
      rw [hp_like_eq, integral_const_mul, ← hZ]
    rw [h_int_like, reweightedDensity_apply]
    simp only [V_y, neg_mul]
    field_simp [hC.ne']

end UnifyingGuidance

/-! ### 3. Variants of LyaGuide (`LyaGuide-ES`, `LyaGuide-AS`, `LyaGuide-CS`) -/

section Variants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Asymptotic Lyapunov strict decrease condition (`LyaGuide-AS`, corresponding to `δ = 0`):
`⟪∇ V x, u t x + c t x⟫_ℝ < 0` on `U \ {xStar}`. -/
@[expose]
def IsAsymptoticLyapunovOn (u c : ℝ → E → E) (V : E → ℝ) (xStar : E) (U : Set E) : Prop :=
  ∀ t x, x ∈ U → x ≠ xStar → ⟪∇ V x, u t x + c t x⟫_ℝ < 0

/-- Definitional characterization of `IsAsymptoticLyapunovOn`. -/
lemma isAsymptoticLyapunovOn_def (u c : ℝ → E → E) (V : E → ℝ) (xStar : E) (U : Set E) :
    IsAsymptoticLyapunovOn u c V xStar U ↔
      ∀ t x, x ∈ U → x ≠ xStar → ⟪∇ V x, u t x + c t x⟫_ℝ < 0 := Iff.rfl

@[simp, grind =]
theorem isAsymptoticLyapunovOn_iff (u c : ℝ → E → E) (V : E → ℝ) (xStar : E) (U : Set E) :
    IsAsymptoticLyapunovOn u c V xStar U ↔
      ∀ t x, x ∈ U → x ≠ xStar → ⟪∇ V x, u t x + c t x⟫_ℝ < 0 := Iff.rfl

/-- Exponential Lyapunov stability implies `IsAsymptoticLyapunovOn` whenever
`shiftedLyapunov V xStar x > 0` on `U \ {xStar}`. -/
theorem isAsymptoticLyapunovOn_of_isLocalLyapunovOn {u c : ℝ → E → E} {V : E → ℝ} {xStar : E}
    {U : Set E} {δ : ℝ} (hδ : 0 < δ) (hlyap : IsLocalLyapunovOn u c V xStar U δ)
    (hpos : ∀ x ∈ U, x ≠ xStar → 0 < shiftedLyapunov V xStar x) :
    IsAsymptoticLyapunovOn u c V xStar U := fun t x hx hne ↦
  (hlyap t x hx).trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) (hpos x hx hne))

/-- **Asymptotic stability for `LyaGuide-AS`**: on any real Hilbert space `E`, if `V` is
differentiable on `Metric.ball xStar ε` (`0 < ε`), `shiftedLyapunov V xStar` is nonnegative and
coercive on `Metric.ball xStar ε` (`∀ r ∈ Ioo 0 ε, ∃ m > 0, ∀ y ∈ Metric.ball xStar ε,
r ≤ ‖y - xStar‖ → m ≤ shiftedLyapunov V xStar y`), the Lie derivative satisfies the annulus bound
`⟪∇ V y, u t y + c t y⟫_ℝ ≤ -η` (`η > 0`) for `t ≥ 0` and `r ≤ ‖y - xStar‖ < ε`, and the initial
point lies inside a sublevel barrier `shiftedLyapunov V xStar (x 0) < m₀`, then any continuous
right-trajectory `x` on `[0, ∞)` stays in `Metric.ball xStar ε` and converges to `xStar`. -/
theorem asymptotic_stability_of_lyaguide_as {u c : ℝ → E → E} {V : E → ℝ} {xStar : E}
    {ε r₀ m₀ : ℝ} {x : ℝ → E} (hε : 0 < ε)
    (hV : DifferentiableOn ℝ V (Metric.ball xStar ε))
    (hW_nn : ∀ y ∈ Metric.ball xStar ε, 0 ≤ shiftedLyapunov V xStar y)
    (h_coercive : ∀ r ∈ Ioo 0 ε, ∃ m > 0, ∀ y ∈ Metric.ball xStar ε,
      r ≤ ‖y - xStar‖ → m ≤ shiftedLyapunov V xStar y)
    (h_annulus : ∀ r ∈ Ioo 0 ε, ∃ η > 0, ∀ t ≥ 0, ∀ y ∈ Metric.ball xStar ε,
      r ≤ ‖y - xStar‖ → ⟪∇ V y, u t y + c t y⟫_ℝ ≤ -η)
    (hr₀ : r₀ ∈ Ioo 0 ε)
    (hm₀_sub : ∀ y ∈ Metric.ball xStar ε, r₀ ≤ ‖y - xStar‖ → m₀ ≤ shiftedLyapunov V xStar y)
    (hx0_ball : x 0 ∈ Metric.ball xStar ε)
    (hx0_sub : shiftedLyapunov V xStar (x 0) < m₀)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (u t (x t) + c t (x t)) (Ici t) t) :
    (∀ t ≥ 0, x t ∈ Metric.ball xStar ε) ∧ Tendsto x atTop (𝓝 xStar) := by
  let W : E → ℝ := shiftedLyapunov V xStar
  have hnonpos : ∀ t ≥ 0, ∀ y ∈ Metric.ball xStar ε, ⟪∇ V y, u t y + c t y⟫_ℝ ≤ 0 := by
    intro t ht y hy
    rcases eq_or_ne y xStar with hy_eq | hne
    · have hmin : IsLocalMin V xStar := by
        refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
          fun z hz ↦ ?_
        have hWz := hW_nn z hz
        simp only [shiftedLyapunov_apply] at hWz; linarith
      have hgrad0 : ∇ V xStar = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
      rw [hy_eq, hgrad0]; simp
    · obtain ⟨η, hη, hle⟩ := h_annulus ‖y - xStar‖
        ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne), by simpa [Metric.mem_ball, dist_eq_norm] using hy⟩
      exact (hle t ht y hy le_rfl).trans (neg_nonpos.mpr hη.le)
  have hball : ∀ t ≥ 0, x t ∈ Metric.ball xStar ε := by
    by_contra hnot
    obtain ⟨tStar, htStar_pos, htStar_out, hbefore⟩ :=
      exists_first_exit_ball hx_cont hx0_ball hnot
    have hne_bot : (𝓝[Ioo 0 tStar] tStar).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT htStar_pos]; infer_instance
    have hlim : Tendsto (fun s ↦ ‖x s - xStar‖)
        (𝓝[Ioo 0 tStar] tStar) (𝓝 ‖x tStar - xStar‖) := by
      have h1 : Tendsto x (𝓝[Ioo 0 tStar] tStar) (𝓝 (x tStar)) :=
        (hx_cont tStar (le_of_lt htStar_pos)).tendsto.mono_left
          (nhdsWithin_mono tStar fun r (hr : r ∈ Ioo 0 tStar) ↦ hr.1.le)
      exact (h1.sub tendsto_const_nhds).norm
    have hle_lim : ‖x tStar - xStar‖ ≤ r₀ :=
      le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ by
        by_contra hlt
        exact (hm₀_sub (x s) (hbefore s ⟨hs.1.le, hs.2⟩) (not_le.mp hlt).le).not_gt
          ((shiftedLyapunov_le_initial_before_exit hV hnonpos hbefore hx_cont hx_deriv
            ⟨hs.1.le, hs.2⟩).trans_lt hx0_sub))
    exact htStar_out (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hle_lim.trans_lt hr₀.2))
  have hanti := antitoneOn_shiftedLyapunov_ball hV hnonpos hball hx_cont hx_deriv
  refine ⟨hball, Metric.tendsto_atTop.mpr fun δ_err hδ_err ↦ ?_⟩
  let r := min (δ_err / 2) (ε / 2)
  obtain ⟨m, hm_pos, hm_coerc⟩ := h_coercive r
    ⟨lt_min (half_pos hδ_err) (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε)⟩
  have hW_cont_at : ContinuousAt W xStar :=
    (hV.differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hε))).continuousAt.sub_const (V xStar)
  obtain ⟨r', hr'_pos, hr'_ball⟩ := Metric.continuousAt_iff.mp hW_cont_at m hm_pos
  let r'' := min r' (ε / 2)
  obtain ⟨η, hη_pos, hη_ann⟩ := h_annulus r''
    ⟨lt_min hr'_pos (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε)⟩
  have hex_T : ∃ T ≥ 0, W (x T) < m := by
    by_contra hno; push Not at hno
    have hr''_le : ∀ t ≥ 0, r'' ≤ ‖x t - xStar‖ := fun t ht ↦ by
      by_contra hlt
      have h1 := hr'_ball
        (by rw [dist_eq_norm]; exact (not_le.mp hlt).trans_le (min_le_left _ _))
      rw [Real.dist_eq] at h1; dsimp only [W] at h1
      rw [shiftedLyapunov_self, sub_zero, abs_of_nonneg (hW_nn (x t) (hball t ht))] at h1
      linarith [hno t ht]
    let T : ℝ := (W (x 0) + 1) / η
    have hT_nn : 0 ≤ T := div_nonneg (add_nonneg (hW_nn (x 0) hx0_ball) zero_le_one) hη_pos.le
    have hle_g := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (V := fun s ↦ W (x s) + η * s)
      (V' := fun s ↦ ⟪∇ V (x s), u s (x s) + c s (x s)⟫_ℝ + η)
      (((hV.sub_const (V xStar)).continuousOn.comp hx_cont (fun s hs ↦ hball s hs)).add
        (continuousOn_const.mul continuousOn_id))
      (fun s (hs : 0 ≤ s) ↦ (hasDerivWithinAt_shiftedLyapunov_ball hV (hball s hs)
        (hx_deriv s hs)).add (by simpa using ((hasDerivAt_id' s).const_mul η).hasDerivWithinAt))
      (fun s (hs : 0 ≤ s) ↦ by
        simp only [zero_mul, neg_zero]
        linarith [hη_ann s hs (x s) (hball s hs) (hr''_le s hs)]) hT_nn
    have hle_g' : W (x T) + η * T ≤ W (x 0) + η * 0 := by
      simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using hle_g
    rw [mul_zero, add_zero] at hle_g'
    have hηT : η * T = W (x 0) + 1 := mul_div_cancel₀ _ hη_pos.ne'
    linarith [hW_nn (x T) (hball T hT_nn)]
  obtain ⟨T, hT_nn, hWT⟩ := hex_T
  refine ⟨T, fun t ht ↦ ?_⟩
  have hnorm_lt : ‖x t - xStar‖ < r := by
    by_contra hge
    exact ((hanti hT_nn (hT_nn.trans ht) ht).trans_lt hWT).not_ge
      (hm_coerc (x t) (hball t (hT_nn.trans ht)) (not_lt.mp hge))
  rw [dist_eq_norm]
  exact hnorm_lt.trans_le ((min_le_left _ _).trans (half_lt_self hδ_err).le)

private lemma exists_pos_min_on_annulus {d : ℕ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ε r : ℝ} (hr : 0 < r) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : ContinuousOn g (Metric.closedBall xStar ε))
    (hg_pos : ∀ y ∈ Metric.closedBall xStar ε, y ≠ xStar → 0 < g y) :
    ∃ m > 0, ∀ y ∈ Metric.ball xStar ε, r ≤ ‖y - xStar‖ → m ≤ g y := by
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall xStar ε ∩ {y | r ≤ ‖y - xStar‖}
  by_cases hA_ne : A.Nonempty
  · have hA_comp : IsCompact A :=
      (isCompact_closedBall xStar ε).inter_right
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
      hA_comp.exists_isMinOn hA_ne (hg_cont.mono inter_subset_left)
    have hy_min_ne : y_min ≠ xStar := fun h ↦ by
      have hr_le : r ≤ ‖y_min - xStar‖ := hy_min_mem.2
      rw [h, sub_self, norm_zero] at hr_le; linarith
    exact ⟨g y_min, hg_pos y_min hy_min_mem.1 hy_min_ne,
      fun y hy hr_le ↦ hy_min ⟨Metric.ball_subset_closedBall hy, hr_le⟩⟩
  · exact ⟨1, zero_lt_one, fun y hy hr_le ↦
      False.elim (hA_ne ⟨y, Metric.ball_subset_closedBall hy, hr_le⟩)⟩

/-- **Finite-dimensional autonomous `LyaGuide-AS` stability**: on `EuclideanSpace ℝ (Fin d)`, if
`V` is `C¹` on an open neighborhood `U` containing `Metric.closedBall xStar ε`, `u₀ + c₀` is
continuous on `Metric.closedBall xStar ε`, `0 < shiftedLyapunov V xStar y` on
`Metric.closedBall xStar ε \ {xStar}`, and `IsAsymptoticLyapunovOn (fun _ ↦ u₀) (fun _ ↦ c₀) V
xStar (Metric.closedBall xStar ε)` holds, then any trajectory starting in the sublevel set
`{y ∈ Metric.ball xStar ε | shiftedLyapunov V xStar y < m₀}` (where `m₀` is an annulus lower bound
on `ε / 2 ≤ ‖y - xStar‖ < ε`) remains in `Metric.ball xStar ε` and converges to `xStar`. -/
theorem asymptotic_stability_of_lyaguide_as_autonomous {d : ℕ}
    {u₀ c₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hε : 0 < ε)
    (hU : IsOpen U) (hU_sub : Metric.closedBall xStar ε ⊆ U)
    (hV : ContDiffOn ℝ 1 V U)
    (huc : ContinuousOn (fun y ↦ u₀ y + c₀ y) (Metric.closedBall xStar ε))
    (hW_pos : ∀ y ∈ Metric.closedBall xStar ε, y ≠ xStar → 0 < shiftedLyapunov V xStar y)
    (hAS : IsAsymptoticLyapunovOn (fun _ ↦ u₀) (fun _ ↦ c₀) V xStar (Metric.closedBall xStar ε))
    (hx0_ball : x 0 ∈ Metric.ball xStar ε)
    (hx0_sub : ∀ m₀ > 0, (∀ y ∈ Metric.ball xStar ε, ε / 2 ≤ ‖y - xStar‖ →
      m₀ ≤ shiftedLyapunov V xStar y) → shiftedLyapunov V xStar (x 0) < m₀)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (u₀ (x t) + c₀ (x t)) (Ici t) t) :
    (∀ t ≥ 0, x t ∈ Metric.ball xStar ε) ∧ Tendsto x atTop (𝓝 xStar) := by
  have hV_diff : DifferentiableOn ℝ V (Metric.ball xStar ε) :=
    (hV.differentiableOn one_ne_zero).mono (Metric.ball_subset_closedBall.trans hU_sub)
  have hW_nn : ∀ y ∈ Metric.ball xStar ε, 0 ≤ shiftedLyapunov V xStar y := fun y hy ↦ by
    rcases eq_or_ne y xStar with rfl | hne
    · simp
    · exact (hW_pos y (Metric.ball_subset_closedBall hy) hne).le
  have h_coercive : ∀ r ∈ Ioo 0 ε, ∃ m > 0, ∀ y ∈ Metric.ball xStar ε,
      r ≤ ‖y - xStar‖ → m ≤ shiftedLyapunov V xStar y := fun r hr ↦
    exists_pos_min_on_annulus hr.1
      (((hV.differentiableOn one_ne_zero).sub_const (V xStar)).continuousOn.mono hU_sub) hW_pos
  have hgrad_cont : ContinuousOn (∇ V) (Metric.closedBall xStar ε) := fun y hy ↦ by
    have hcd : ContDiffAt ℝ 1 V y := hV.contDiffAt (hU.mem_nhds (hU_sub hy))
    have heq : ∇ V = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘
        fderiv ℝ V := by ext z; rfl
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.continuousAt.comp
      (hcd.continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hr₀ : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  obtain ⟨m₀, hm₀_pos, hm₀_sub⟩ := h_coercive (ε / 2) hr₀
  refine asymptotic_stability_of_lyaguide_as (u := fun _ ↦ u₀) (c := fun _ ↦ c₀)
    hε hV_diff hW_nn h_coercive ?_ hr₀ hm₀_sub
    hx0_ball (hx0_sub m₀ hm₀_pos hm₀_sub) hx_cont hx_deriv
  intro r hr
  obtain ⟨η, hη, hle⟩ := exists_pos_min_on_annulus hr.1 (hgrad_cont.inner huc).neg
    (fun y hy hne ↦ neg_pos.mpr (hAS 0 y hy hne))
  refine ⟨η, hη, fun _ _ y hy hr_le ↦ ?_⟩
  have hle' := hle y hy hr_le
  rw [Pi.neg_apply] at hle'
  linarith

/-- Component-wise Lyapunov decrease condition (`LyaGuide-CS`) on `EuclideanSpace ℝ (Fin d)`:
each coordinate product `(∇ V x i) * (u t x i + c t x i)` is bounded above by
`-δ * shiftedLyapunov V xStar x`. -/
@[expose]
def IsComponentwiseLyapunovOn {d : ℕ}
    (u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) : Prop :=
  ∀ t x i, x ∈ U → ∇ V x i * (u t x i + c t x i) ≤ -δ * shiftedLyapunov V xStar x

/-- Definitional characterization of `IsComponentwiseLyapunovOn`. -/
lemma isComponentwiseLyapunovOn_def {d : ℕ}
    (u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    IsComponentwiseLyapunovOn u c V xStar U δ ↔
      ∀ t x i, x ∈ U → ∇ V x i * (u t x i + c t x i) ≤ -δ * shiftedLyapunov V xStar x := Iff.rfl

@[simp, grind =]
theorem isComponentwiseLyapunovOn_iff {d : ℕ}
    (u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    IsComponentwiseLyapunovOn u c V xStar U δ ↔
      ∀ t x i, x ∈ U → ∇ V x i * (u t x i + c t x i) ≤ -δ * (V x - V xStar) := Iff.rfl

/-- **Component-wise to local Lyapunov stability (`LyaGuide-CS`)**: summing the coordinate-wise
bounds over `i : Fin d` yields `IsLocalLyapunovOn u c V xStar U ((d : ℝ) * δ)`. -/
theorem isLocalLyapunovOn_of_componentwise {d : ℕ}
    {u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (hcs : IsComponentwiseLyapunovOn u c V xStar U δ) :
    IsLocalLyapunovOn u c V xStar U ((d : ℝ) * δ) := by
  intro t x hx
  rw [PiLp.inner_apply]
  simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial, mul_comm (u t x _ + c t x _)]
  calc ∑ i : Fin d, ∇ V x i * (u t x i + c t x i)
      ≤ ∑ _i : Fin d, (-δ * shiftedLyapunov V xStar x) :=
        Finset.sum_le_sum fun i _ ↦ hcs t x i hx
    _ = -((d : ℝ) * δ) * shiftedLyapunov V xStar x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exponential stability corollary for `LyaGuide-CS` (`IsComponentwiseLyapunovOn` with `0 < d` and
`0 < δ`), yielding exponential decay at rate `(d : ℝ) * δ / p`. -/
theorem local_exp_stability_of_componentwise {d : ℕ} [NeZero d]
    {u c : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ε c₀ p δ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} (hε : 0 < ε)
    (hV : DifferentiableOn ℝ V (Metric.ball xStar ε)) (hc₀ : 0 < c₀) (hp : 0 < p)
    (hlow : ∀ y ∈ Metric.ball xStar ε, c₀ * ‖y - xStar‖ ^ p ≤ shiftedLyapunov V xStar y)
    (hδ : 0 < δ) (hcs : IsComponentwiseLyapunovOn u c V xStar (Metric.ball xStar ε) δ)
    (hx0_ball : x 0 ∈ Metric.ball xStar ε)
    (hx0_sub : shiftedLyapunov V xStar (x 0) < c₀ * ε ^ p)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (u t (x t) + c t (x t)) (Ici t) t) :
    (∀ t ≥ 0, x t ∈ Metric.ball xStar ε) ∧
      (∀ t ≥ 0, ‖x t - xStar‖ ≤
        (shiftedLyapunov V xStar (x 0) / c₀) ^ (1 / p) *
          Real.exp (-(((d : ℝ) * δ) / p) * t)) ∧
      Tendsto x atTop (𝓝 xStar) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  exact local_exp_stability_of_lyapunov hε hV hc₀ hp hlow (mul_pos hd_pos hδ)
    (isLocalLyapunovOn_of_componentwise hcs) hx0_ball hx0_sub hx_cont hx_deriv

end Variants

end Papers.arxiv_2607_14272

end
