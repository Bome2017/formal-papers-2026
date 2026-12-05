module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2606_16544.SobolevSystem

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2606_16544.Asymptotics

/-!
# Constants of Motion, Pointwise Algebraic Identity, and Distinct-Parameter $L^2$-Mass Formula

This module formalizes under standard Lean axioms the conservation-law generating polynomial,
the distinct-parameter pointwise algebraic identity, and the exact whole-line $L^2$-mass formula
for nonzero $H^1(\mathbb{R})^N$ solutions of the $N$-component cubic nonlinear Schrödinger system

$$-u_j'' - 2\left(\sum_{i=1}^N u_i^2\right) u_j = \mu_j u_j \quad \text{in } \mathbb{R},
  \qquad j = 1, \dots, N.$$

1. **Component Wronskian and generating polynomial of constants of motion
   (`nlsWronskian`, `nlsLocalEnergy`, `nlsGeneratingPoly`, `nlsGeneratingPoly_eq_zero`,
   `nls_polynomial_identity`)**:
   For any weak solution `u : H1RN N` with arbitrary spectral parameters `μ : Fin N → ℝ`, the
   rational generating function
   $$\mathcal{C}(\lambda, x)
     = \sum_{j=1}^N \frac{P_j(x)}{\lambda + \mu_j}
       + \sum_{1 \le j < l \le N} \frac{W_{jl}(x)^2}{(\lambda + \mu_j)(\lambda + \mu_l)}$$
   has zero spatial derivative everywhere on $\mathbb{R}$ and belongs to $L^1(\mathbb{R})$ for
   $\lambda \notin \{-\mu_1, \dots, -\mu_N\}$, forcing $\mathcal{C}(\lambda, x) \equiv 0$ and the
   polynomial identity `nlsGeneratingPoly μ u x = 0` in $\mathbb{R}[X]$.
2. **Distinct-parameter pointwise algebraic identity
   (`nls_distinct_algebraic_identity_of_injective`, `nls_distinct_algebraic_identity`)**:
   Evaluating the generating polynomial identity at $\lambda = -\mu_j$ when the parameters $\mu_j$
   are pairwise distinct yields
   $$(u_j')^2 + (S + \mu_j) u_j^2 + \sum_{l \neq j} \frac{(u_j' u_l - u_j u_l')^2}{\mu_l - \mu_j}
     = 0 \quad \text{on } \mathbb{R}.$$
3. **Distinct-parameter exact $L^2$-mass formula (`integral_sq_h1Rep_eq_two_sqrt_abs_of_injective`,
   `integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct`, `integral_sq_sechProfile`)**:
   For pairwise distinct negative parameters $\mu_\alpha < 0$ and any weak solution `v : H1RN K`,
   the logarithmic-type quotient
   $$Q_\alpha = \frac{v_\alpha'}{v_\alpha}
     + \sum_{\beta \neq \alpha} \frac{W_{\alpha\beta} v_\beta}{(\mu_\beta - \mu_\alpha) v_\alpha}$$
   extends across the isolated simple zeros of a nonzero component $v_\alpha$ to a globally
   differentiable function on $\mathbb{R}$ satisfying $Q_\alpha'(x) = -v_\alpha(x)^2$ everywhere and
   $Q_\alpha(x) \to \pm\sqrt{|\mu_\alpha|}$ as $x \to \mp\infty$, yielding
   $$\int_{\mathbb{R}} v_\alpha(x)^2 \, dx = 2\sqrt{|\mu_\alpha|}.$$

## Main declarations

* `Papers.arxiv_2606_16544.nlsWronskian`, `Papers.arxiv_2606_16544.nlsLocalEnergy`,
  `Papers.arxiv_2606_16544.nlsGeneratingPoly`:
  componentwise Wronskian $W_{jl}$, local energy density $P_j$, and generating polynomial in
  $\mathbb{R}[X]$ of the constants of motion.
* `Papers.arxiv_2606_16544.deriv_nlsWronskian`, `Papers.arxiv_2606_16544.deriv_nlsLocalEnergy`:
  spatial derivative identities for $W_{jl}$ and $P_j$ along any $H^1(\mathbb{R})^N$ NLS solution.
* `Papers.arxiv_2606_16544.nlsGeneratingPoly_eq_zero`,
  `Papers.arxiv_2606_16544.nls_polynomial_identity`:
  vanishing of the generating polynomial of constants of motion and its pointwise evaluation in
  $\lambda \in \mathbb{R}$.
* `Papers.arxiv_2606_16544.nls_distinct_algebraic_identity_of_injective`,
  `Papers.arxiv_2606_16544.nls_distinct_algebraic_identity`:
  pointwise algebraic identity for pairwise distinct (in particular strictly increasing) spectral
  parameters.
* `Papers.arxiv_2606_16544.integral_sq_h1Rep_eq_two_sqrt_abs_of_injective`,
  `Papers.arxiv_2606_16544.integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct`:
  exact $L^2(\mathbb{R})$-mass formula $\int_{\mathbb{R}} v_\alpha^2 = 2\sqrt{|\mu_\alpha|}$ for
  distinct negative spectral parameters.
* `Papers.arxiv_2606_16544.integral_sq_sechProfile`:
  soliton benchmark specialization $\int_{\mathbb{R}} \mathrm{sechProfile}(\eta, x)^2 \, dx = 2\eta$
  for $\eta > 0$.

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  * `\label{lem:polynomial-identity-function}` and `\label{eq:polynomial-identity-function}`:
    `Papers.arxiv_2606_16544.nlsWronskian`, `Papers.arxiv_2606_16544.nlsLocalEnergy`,
    `Papers.arxiv_2606_16544.nlsGeneratingPoly`,
    `Papers.arxiv_2606_16544.nlsGeneratingPoly_eq_zero`,
    `Papers.arxiv_2606_16544.nls_polynomial_identity`.
  * `\label{lem:algebraic-identity-function}` and `\label{eq:algebraic-identity-function}`:
    `Papers.arxiv_2606_16544.nls_distinct_algebraic_identity_of_injective`,
    `Papers.arxiv_2606_16544.nls_distinct_algebraic_identity`.
  * Distinct-parameter $L^2$-mass derivation in `\label{thm L2iden}` / `\label{L2ident}`
    (Equations `\label{eq:reduced-v-equation}`–`\label{eq:int-v-Q}`):
    `Papers.arxiv_2606_16544.integral_sq_h1Rep_eq_two_sqrt_abs_of_injective`,
    `Papers.arxiv_2606_16544.integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct`,
    `Papers.arxiv_2606_16544.integral_sq_sechProfile`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

/-! ### Section 1: Component Wronskian and generating polynomial of constants of motion -/

/-- Componentwise Wronskian $W_{jl}(x) = u_j'(x) u_l(x) - u_j(x) u_l'(x)$ of the canonical Morrey
representatives of an $H^1(\mathbb{R})^N$ tuple `u`. -/
def nlsWronskian {N : ℕ} (u : H1RN N) (j l : Fin N) (x : ℝ) : ℝ :=
  deriv (h1Rep (u j)) x * h1Rep (u l) x - h1Rep (u j) x * deriv (h1Rep (u l)) x

/-- Definitional unfolding of `nlsWronskian`. -/
theorem nlsWronskian_def {N : ℕ} (u : H1RN N) (j l : Fin N) (x : ℝ) :
    nlsWronskian u j l x =
      deriv (h1Rep (u j)) x * h1Rep (u l) x - h1Rep (u j) x * deriv (h1Rep (u l)) x := by
  rfl

@[simp, grind =]
theorem nlsWronskian_apply {N : ℕ} (u : H1RN N) (j l : Fin N) (x : ℝ) :
    nlsWronskian u j l x =
      deriv (h1Rep (u j)) x * h1Rep (u l) x - h1Rep (u j) x * deriv (h1Rep (u l)) x := by
  rfl

/-- Diagonal vanishing $W_{jj}(x) = 0$ of `nlsWronskian`. -/
theorem nlsWronskian_self {N : ℕ} (u : H1RN N) (j : Fin N) (x : ℝ) :
    nlsWronskian u j j x = 0 := by
  rw [nlsWronskian_apply]
  ring

/-- Antisymmetry $W_{lj}(x) = -W_{jl}(x)$ of `nlsWronskian`. -/
theorem nlsWronskian_swap {N : ℕ} (u : H1RN N) (j l : Fin N) (x : ℝ) :
    nlsWronskian u l j x = -nlsWronskian u j l x := by
  rw [nlsWronskian_apply, nlsWronskian_apply]
  ring

/-- Symmetry $W_{lj}(x)^2 = W_{jl}(x)^2$ of the squared componentwise Wronskian. -/
theorem nlsWronskian_sq_swap {N : ℕ} (u : H1RN N) (j l : Fin N) (x : ℝ) :
    (nlsWronskian u l j x) ^ 2 = (nlsWronskian u j l x) ^ 2 := by
  rw [nlsWronskian_swap, neg_sq]

/-- Local energy density $P_j(x) = (u_j'(x))^2 + (S(x) + \mu_j) u_j(x)^2$ of the $j$-th component
of `u : H1RN N`, where $S(x) = \sum_{i=1}^N u_i(x)^2$. -/
def nlsLocalEnergy {N : ℕ} (μ : Fin N → ℝ) (u : H1RN N) (j : Fin N) (x : ℝ) : ℝ :=
  (deriv (h1Rep (u j)) x) ^ 2 +
    (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2

/-- Definitional unfolding of `nlsLocalEnergy`. -/
theorem nlsLocalEnergy_def {N : ℕ} (μ : Fin N → ℝ) (u : H1RN N) (j : Fin N) (x : ℝ) :
    nlsLocalEnergy μ u j x =
      (deriv (h1Rep (u j)) x) ^ 2 +
        (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2 := by
  rfl

@[simp, grind =]
theorem nlsLocalEnergy_apply {N : ℕ} (μ : Fin N → ℝ) (u : H1RN N) (j : Fin N) (x : ℝ) :
    nlsLocalEnergy μ u j x =
      (deriv (h1Rep (u j)) x) ^ 2 +
        (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2 := by
  rfl

/-- Generating polynomial in $\mathbb{R}[X]$ of the constants of motion of the $N$-component cubic
NLS system at $x \in \mathbb{R}$:
$$\sum_{j=1}^N P_j(x) \prod_{i \neq j} (X + \mu_i)
  + \sum_{1 \le j < l \le N} W_{jl}(x)^2 \prod_{i \neq j, l} (X + \mu_i).$$ -/
def nlsGeneratingPoly {N : ℕ} (μ : Fin N → ℝ) (u : H1RN N) (x : ℝ) : Polynomial ℝ :=
  ∑ j : Fin N, Polynomial.C (nlsLocalEnergy μ u j x) *
      (∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (μ i))) +
    ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      Polynomial.C ((nlsWronskian u p.1 p.2 x) ^ 2) *
        (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (Polynomial.X + Polynomial.C (μ i)))

/-- Definitional unfolding of `nlsGeneratingPoly`. -/
theorem nlsGeneratingPoly_def {N : ℕ} (μ : Fin N → ℝ) (u : H1RN N) (x : ℝ) :
    nlsGeneratingPoly μ u x =
      ∑ j : Fin N, Polynomial.C (nlsLocalEnergy μ u j x) *
          (∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (μ i))) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          Polynomial.C ((nlsWronskian u p.1 p.2 x) ^ 2) *
            (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (Polynomial.X + Polynomial.C (μ i))) := by
  rfl

@[simp, grind =]
theorem nlsGeneratingPoly_apply {N : ℕ} (μ : Fin N → ℝ) (u : H1RN N) (x : ℝ) :
    nlsGeneratingPoly μ u x =
      ∑ j : Fin N, Polynomial.C (nlsLocalEnergy μ u j x) *
          (∏ i ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (μ i))) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          Polynomial.C ((nlsWronskian u p.1 p.2 x) ^ 2) *
            (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (Polynomial.X + Polynomial.C (μ i))) := by
  rfl

/-- Evaluation of `nlsGeneratingPoly μ u x` at a spectral test value `lam : ℝ`. -/
theorem eval_nlsGeneratingPoly {N : ℕ} (μ : Fin N → ℝ) (u : H1RN N) (x lam : ℝ) :
    (nlsGeneratingPoly μ u x).eval lam =
      ∑ j : Fin N, nlsLocalEnergy μ u j x * (∏ i ∈ Finset.univ.erase j, (lam + μ i)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (nlsWronskian u p.1 p.2 x) ^ 2 *
            (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (lam + μ i)) := by
  rw [nlsGeneratingPoly_def]
  change Polynomial.eval₂RingHom (RingHom.id ℝ) lam _ = _
  simp only [map_add, map_sum, map_mul, map_prod, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.id_apply]

private lemma hasDerivAt_h1Rep_of_isNLSSolution {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (i : Fin N) (x : ℝ) :
    HasDerivAt (h1Rep (u i)) (deriv (h1Rep (u i)) x) x := by
  have hc2 : ContDiff ℝ 2 (h1Rep (u i)) := (hu.contDiff_h1Rep i).of_le (by simp)
  exact (hc2.differentiable (by norm_num) x).hasDerivAt

private lemma hasDerivAt_deriv_h1Rep_of_isNLSSolution {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (i : Fin N) (x : ℝ) :
    HasDerivAt (deriv (h1Rep (u i)))
      (-(2 * nlsDensity (fun k ↦ h1Rep (u k)) x * h1Rep (u i) x + μ i * h1Rep (u i) x)) x := by
  have hc2 : ContDiff ℝ 2 (h1Rep (u i)) := (hu.contDiff_h1Rep i).of_le (by simp)
  have hd := (hc2.deriv'.differentiable one_ne_zero x).hasDerivAt
  rwa [hu.isClassicalNLSSolution_h1Rep.deriv_deriv_eq i x] at hd

/-- Pointwise `HasDerivAt` formula $W_{jl}'(x) = (\mu_l - \mu_j) u_j(x) u_l(x)$ for any weak
$H^1(\mathbb{R})^N$ NLS solution `u`. -/
theorem hasDerivAt_nlsWronskian {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (j l : Fin N) (x : ℝ) :
    HasDerivAt (nlsWronskian u j l) ((μ l - μ j) * h1Rep (u j) x * h1Rep (u l) x) x := by
  have hj1 := hasDerivAt_h1Rep_of_isNLSSolution hu j x
  have hj2 := hasDerivAt_deriv_h1Rep_of_isNLSSolution hu j x
  have hl1 := hasDerivAt_h1Rep_of_isNLSSolution hu l x
  have hl2 := hasDerivAt_deriv_h1Rep_of_isNLSSolution hu l x
  have hfn : nlsWronskian u j l =
      fun t ↦ deriv (h1Rep (u j)) t * h1Rep (u l) t - h1Rep (u j) t * deriv (h1Rep (u l)) t :=
    funext (nlsWronskian_def u j l)
  rw [hfn]
  exact ((hj2.mul hl1).sub (hj1.mul hl2)).congr_deriv (by ring)

/-- Classical derivative identity $W_{jl}'(x) = (\mu_l - \mu_j) u_j(x) u_l(x)$ for any weak
$H^1(\mathbb{R})^N$ NLS solution `u`. -/
theorem deriv_nlsWronskian {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (j l : Fin N) (x : ℝ) :
    deriv (nlsWronskian u j l) x = (μ l - μ j) * h1Rep (u j) x * h1Rep (u l) x :=
  (hasDerivAt_nlsWronskian hu j l x).deriv

/-- Pointwise `HasDerivAt` formula $P_j'(x) = -2 \sum_{m=1}^N u_j(x) u_m(x) W_{jm}(x)$ for the
local energy density along any weak $H^1(\mathbb{R})^N$ NLS solution `u`. -/
theorem hasDerivAt_nlsLocalEnergy {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (j : Fin N) (x : ℝ) :
    HasDerivAt (nlsLocalEnergy μ u j)
      (-2 * ∑ m : Fin N, h1Rep (u j) x * h1Rep (u m) x * nlsWronskian u j m x) x := by
  have hj1 := hasDerivAt_h1Rep_of_isNLSSolution hu j x
  have hj2 := hasDerivAt_deriv_h1Rep_of_isNLSSolution hu j x
  have hS_eq : nlsDensity (fun i ↦ h1Rep (u i)) = fun t ↦ ∑ m : Fin N, (h1Rep (u m) t) ^ 2 :=
    funext fun t ↦ nlsDensity_apply _ t
  have hS_deriv : HasDerivAt (nlsDensity (fun i ↦ h1Rep (u i)))
      (∑ m : Fin N, 2 * h1Rep (u m) x * deriv (h1Rep (u m)) x) x := by
    rw [hS_eq]
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    refine ((hasDerivAt_h1Rep_of_isNLSSolution hu m x).pow 2).congr_deriv ?_
    push_cast
    ring
  have hj_sq : HasDerivAt (fun t ↦ (h1Rep (u j) t) ^ 2)
      (2 * h1Rep (u j) x * deriv (h1Rep (u j)) x) x := by
    refine (hj1.pow 2).congr_deriv ?_
    push_cast
    ring
  have hdj_sq : HasDerivAt (fun t ↦ (deriv (h1Rep (u j)) t) ^ 2)
      (2 * deriv (h1Rep (u j)) x *
        (-(2 * nlsDensity (fun k ↦ h1Rep (u k)) x * h1Rep (u j) x + μ j * h1Rep (u j) x))) x := by
    refine (hj2.pow 2).congr_deriv ?_
    push_cast
    ring
  have hfn : nlsLocalEnergy μ u j = fun t ↦
      (deriv (h1Rep (u j)) t) ^ 2 +
        (nlsDensity (fun i ↦ h1Rep (u i)) t + μ j) * (h1Rep (u j) t) ^ 2 :=
    funext (nlsLocalEnergy_def μ u j)
  rw [hfn]
  refine (hdj_sq.add ((hS_deriv.add_const (μ j)).mul hj_sq)).congr_deriv ?_
  rw [nlsDensity_apply]
  have hcalc :
      2 * deriv (h1Rep (u j)) x *
          (-(2 * (∑ m : Fin N, (h1Rep (u m) x) ^ 2) * h1Rep (u j) x + μ j * h1Rep (u j) x)) +
        ((∑ m : Fin N, 2 * h1Rep (u m) x * deriv (h1Rep (u m)) x) * (h1Rep (u j) x) ^ 2 +
          ((∑ m : Fin N, (h1Rep (u m) x) ^ 2) + μ j) *
            (2 * h1Rep (u j) x * deriv (h1Rep (u j)) x)) =
      (∑ m : Fin N, 2 * h1Rep (u m) x * deriv (h1Rep (u m)) x) * (h1Rep (u j) x) ^ 2 -
        (∑ m : Fin N, (h1Rep (u m) x) ^ 2) * (2 * h1Rep (u j) x * deriv (h1Rep (u j)) x) := by
    ring
  rw [hcalc, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nlsWronskian_apply]
  ring

/-- Classical derivative identity $P_j'(x) = -2 \sum_{m=1}^N u_j(x) u_m(x) W_{jm}(x)$ for any weak
$H^1(\mathbb{R})^N$ NLS solution `u`. -/
theorem deriv_nlsLocalEnergy {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (j : Fin N) (x : ℝ) :
    deriv (nlsLocalEnergy μ u j) x =
      -2 * ∑ m : Fin N, h1Rep (u j) x * h1Rep (u m) x * nlsWronskian u j m x :=
  (hasDerivAt_nlsLocalEnergy hu j x).deriv

private lemma sum_univ_sum_univ_eq_sum_lt {N : ℕ} (G : Fin N → Fin N → ℝ)
    (hdiag : ∀ i : Fin N, G i i = 0) :
    (∑ j : Fin N, ∑ m : Fin N, G j m) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (G p.1 p.2 + G p.2 p.1) := by
  let U : Finset (Fin N × Fin N) := Finset.univ ×ˢ Finset.univ
  let S_lt : Finset (Fin N × Fin N) := U.filter (fun p ↦ p.1 < p.2)
  let S_gt : Finset (Fin N × Fin N) := U.filter (fun p ↦ p.2 < p.1)
  rw [← Finset.sum_product']
  change ∑ p ∈ U, G p.1 p.2 = ∑ p ∈ S_lt, (G p.1 p.2 + G p.2 p.1)
  rw [← Finset.sum_filter_add_sum_filter_not U (fun p : Fin N × Fin N ↦ p.1 < p.2)]
  have hnot : (∑ p ∈ U.filter (fun p : Fin N × Fin N ↦ ¬p.1 < p.2), G p.1 p.2) =
      ∑ p ∈ S_gt, G p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (U.filter (fun p : Fin N × Fin N ↦ ¬p.1 < p.2)) (fun p : Fin N × Fin N ↦ p.2 < p.1)]
    have hdiag_sum :
        (∑ p ∈ (U.filter (fun p : Fin N × Fin N ↦ ¬p.1 < p.2)).filter
          (fun p : Fin N × Fin N ↦ ¬p.2 < p.1), G p.1 p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter] at hp
      have heq : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1.2)
      rw [heq, hdiag]
    have hgt_eq : (U.filter (fun p : Fin N × Fin N ↦ ¬p.1 < p.2)).filter
        (fun p : Fin N × Fin N ↦ p.2 < p.1) = S_gt := by
      ext p
      simp only [S_gt, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, not_lt_of_gt h.2⟩, h.2⟩⟩
    rw [hdiag_sum, add_zero, hgt_eq]
  have hswap : (∑ p ∈ S_gt, G p.1 p.2) = ∑ p ∈ S_lt, G p.2 p.1 := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_gt, S_lt, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, p.swap_swap⟩
      simp only [S_gt, S_lt, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      exact hp
    · intro p _
      rfl
  rw [hnot, hswap, ← Finset.sum_add_distrib]

private lemma memLp_two_deriv_of_isNLSSolution {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (i : Fin N) :
    MemLp (deriv (h1Rep (u i))) 2 (volume : Measure ℝ) :=
  (Lp.memLp (TauCeti.h1DerivL (u i))).ae_eq (hu.h1DerivL_ae_eq_deriv i)

private lemma memLp_two_nlsWronskian {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (j l : Fin N) :
    MemLp (nlsWronskian u j l) 2 (volume : Measure ℝ) := by
  have hcont_deriv : ∀ i : Fin N, Continuous (deriv (h1Rep (u i))) := fun i ↦ by
    have hc1 : ContDiff ℝ 1 (h1Rep (u i)) := (hu.contDiff_h1Rep i).of_le (by simp)
    exact hc1.continuous_deriv le_rfl
  have hterm : ∀ a b : Fin N,
      MemLp (fun x ↦ deriv (h1Rep (u a)) x * h1Rep (u b) x) 2 (volume : Measure ℝ) := by
    intro a b
    have hmeas : AEStronglyMeasurable
        (fun x ↦ deriv (h1Rep (u a)) x * h1Rep (u b) x) volume :=
      ((hcont_deriv a).mul (continuous_h1Rep (u b))).aestronglyMeasurable
    refine ((memLp_two_deriv_of_isNLSSolution hu a).norm.const_mul ‖h1RepBCF (u b)‖).mono' hmeas
      (Eventually.of_forall fun x ↦ ?_)
    change |deriv (h1Rep (u a)) x * h1Rep (u b) x| ≤ ‖h1RepBCF (u b)‖ * |deriv (h1Rep (u a)) x|
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_h1Rep_le_norm (u b) x) (abs_nonneg _)
  have hfn : nlsWronskian u j l =
      fun x ↦ deriv (h1Rep (u j)) x * h1Rep (u l) x - h1Rep (u j) x * deriv (h1Rep (u l)) x :=
    funext (nlsWronskian_def u j l)
  rw [hfn]
  have h2 : MemLp (fun x ↦ h1Rep (u j) x * deriv (h1Rep (u l)) x) 2 (volume : Measure ℝ) := by
    refine (hterm l j).congr_norm ?_ ?_
    · exact ((continuous_h1Rep (u j)).mul (hcont_deriv l)).aestronglyMeasurable
    · exact Eventually.of_forall fun x ↦ by rw [mul_comm]
  exact (hterm j l).sub h2

private lemma integrable_nlsLocalEnergy {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (j : Fin N) :
    Integrable (nlsLocalEnergy μ u j) volume := by
  have hd_sq : Integrable (fun x ↦ (deriv (h1Rep (u j)) x) ^ 2) volume :=
    (memLp_two_deriv_of_isNLSSolution hu j).integrable_sq
  let M : ℝ := (∑ i : Fin N, ‖h1RepBCF (u i)‖ ^ 2) + |μ j|
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2) volume :=
    (((continuous_nlsDensity_h1Rep u).add continuous_const).mul
      ((continuous_h1Rep (u j)).pow 2)).aestronglyMeasurable
  have hpot : Integrable
      (fun x ↦ (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2) volume := by
    refine ((integrable_sq_h1Rep (u j)).const_mul M).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    change |(nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2| ≤
      M * (h1Rep (u j) x) ^ 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg (h1Rep (u j) x))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [nlsDensity_apply, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact Finset.sum_le_sum fun i _ ↦
      sq_le_sq.mpr ((abs_h1Rep_le_norm (u i) x).trans (le_abs_self _))
  have hfn : nlsLocalEnergy μ u j = fun x ↦
      (deriv (h1Rep (u j)) x) ^ 2 +
        (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2 :=
    funext (nlsLocalEnergy_def μ u j)
  rw [hfn]
  exact hd_sq.add hpot

private lemma eval_nlsGeneratingPoly_eq_zero_of_ne {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (x lam : ℝ) (hlam : ∀ i : Fin N, lam + μ i ≠ 0) :
    (nlsGeneratingPoly μ u x).eval lam = 0 := by
  let pairs : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  let C_fn : ℝ → ℝ := fun t ↦
    (∑ j : Fin N, nlsLocalEnergy μ u j t / (lam + μ j)) +
      ∑ p ∈ pairs, (nlsWronskian u p.1 p.2 t) ^ 2 / ((lam + μ p.1) * (lam + μ p.2))
  have hC_deriv : ∀ t : ℝ, HasDerivAt C_fn 0 t := by
    intro t
    have hd1 : HasDerivAt (fun s ↦ ∑ j : Fin N, nlsLocalEnergy μ u j s / (lam + μ j))
        (∑ j : Fin N,
          (-2 * ∑ m : Fin N, h1Rep (u j) t * h1Rep (u m) t * nlsWronskian u j m t) /
            (lam + μ j)) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_nlsLocalEnergy hu j t).div_const (lam + μ j)
    have hd2 : HasDerivAt
        (fun s ↦ ∑ p ∈ pairs, (nlsWronskian u p.1 p.2 s) ^ 2 / ((lam + μ p.1) * (lam + μ p.2)))
        (∑ p ∈ pairs,
          (2 * nlsWronskian u p.1 p.2 t *
            ((μ p.2 - μ p.1) * h1Rep (u p.1) t * h1Rep (u p.2) t)) /
              ((lam + μ p.1) * (lam + μ p.2))) t := by
      refine HasDerivAt.fun_sum fun p _ ↦ ?_
      have hw : HasDerivAt (fun s ↦ (nlsWronskian u p.1 p.2 s) ^ 2)
          (2 * nlsWronskian u p.1 p.2 t *
            ((μ p.2 - μ p.1) * h1Rep (u p.1) t * h1Rep (u p.2) t)) t := by
        refine ((hasDerivAt_nlsWronskian hu p.1 p.2 t).pow 2).congr_deriv ?_
        push_cast
        ring
      exact hw.div_const ((lam + μ p.1) * (lam + μ p.2))
    refine (hd1.add hd2).congr_deriv ?_
    let G : Fin N → Fin N → ℝ := fun j m ↦
      (-2 * h1Rep (u j) t * h1Rep (u m) t * nlsWronskian u j m t) / (lam + μ j)
    have hsum1 :
        (∑ j : Fin N,
          (-2 * ∑ m : Fin N, h1Rep (u j) t * h1Rep (u m) t * nlsWronskian u j m t) /
            (lam + μ j)) =
        ∑ j : Fin N, ∑ m : Fin N, G j m := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [G]; ring
    rw [hsum1, sum_univ_sum_univ_eq_sum_lt G (fun i ↦ by
        dsimp only [G]; rw [nlsWronskian_self]; ring)]
    change (∑ p ∈ pairs, (G p.1 p.2 + G p.2 p.1)) + _ = 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    dsimp only [G]
    rw [nlsWronskian_swap u p.1 p.2 t]
    have h1 : lam + μ p.1 ≠ 0 := hlam p.1
    have h2 : lam + μ p.2 ≠ 0 := hlam p.2
    field_simp [h1, h2]
    ring
  have hC_const : ∀ t : ℝ, C_fn t = C_fn 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hC_deriv s).differentiableAt)
      (fun s ↦ (hC_deriv s).deriv) t 0
  have hC_int : Integrable C_fn volume :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_nlsLocalEnergy hu j).div_const (lam + μ j)).add
      (integrable_finsetSum pairs fun p _ ↦
        ((memLp_two_nlsWronskian hu p.1 p.2).integrable_sq).div_const
          ((lam + μ p.1) * (lam + μ p.2)))
  have hC0 : C_fn 0 = 0 := by
    by_contra hne
    have hconst_int : Integrable (fun _ : ℝ ↦ C_fn 0) volume :=
      hC_int.congr (Eventually.of_forall hC_const)
    rcases (integrable_const_iff (c := C_fn 0) (μ := (volume : Measure ℝ))).mp hconst_int with
      h0 | hfin
    · exact hne h0
    · exact (measure_lt_top (volume : Measure ℝ) Set.univ).ne (by simp)
  have hCx : C_fn x = 0 := (hC_const x).trans hC0
  let prodAll : ℝ := ∏ i : Fin N, (lam + μ i)
  have hmul : C_fn x * prodAll = (nlsGeneratingPoly μ u x).eval lam := by
    rw [eval_nlsGeneratingPoly]
    dsimp only [C_fn, pairs]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hprod : prodAll = (lam + μ j) * ∏ i ∈ Finset.univ.erase j, (lam + μ i) :=
        (Finset.mul_prod_erase Finset.univ (fun i ↦ lam + μ i) (Finset.mem_univ j)).symm
      rw [hprod]
      have hj : lam + μ j ≠ 0 := hlam j
      field_simp [hj]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter] at hp
      have hp2_mem : p.2 ∈ Finset.univ.erase p.1 :=
        Finset.mem_erase.mpr ⟨hp.2.ne', Finset.mem_univ p.2⟩
      have hprod1 : prodAll = (lam + μ p.1) * ∏ i ∈ Finset.univ.erase p.1, (lam + μ i) :=
        (Finset.mul_prod_erase Finset.univ (fun i ↦ lam + μ i) (Finset.mem_univ p.1)).symm
      have hprod2 : (∏ i ∈ Finset.univ.erase p.1, (lam + μ i)) =
          (lam + μ p.2) * ∏ i ∈ (Finset.univ.erase p.1).erase p.2, (lam + μ i) :=
        (Finset.mul_prod_erase (Finset.univ.erase p.1) (fun i ↦ lam + μ i) hp2_mem).symm
      rw [hprod1, hprod2]
      have h1 : lam + μ p.1 ≠ 0 := hlam p.1
      have h2 : lam + μ p.2 ≠ 0 := hlam p.2
      field_simp [h1, h2]
  rw [← hmul, hCx, zero_mul]

/-- **Generating polynomial identity of constants of motion**: for any spectral parameter tuple
`μ : Fin N → ℝ` and any weak $H^1(\mathbb{R})^N$ NLS solution `u`, the generating polynomial
`nlsGeneratingPoly μ u x` vanishes identically in $\mathbb{R}[X]$ at every point
$x \in \mathbb{R}$. -/
theorem nlsGeneratingPoly_eq_zero {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (x : ℝ) :
    nlsGeneratingPoly μ u x = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  let B : ℝ := (∑ i : Fin N, |μ i|) + 1
  let seq : ℕ → ℝ := fun n ↦ B + (n : ℝ)
  have hinj : Function.Injective seq := fun m n h ↦ by
    dsimp only [seq] at h
    exact Nat.cast_injective (add_left_cancel h)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
  refine eval_nlsGeneratingPoly_eq_zero_of_ne hu x (seq n) fun i ↦ ?_
  have hi_le : -μ i ≤ ∑ k : Fin N, |μ k| :=
    (neg_le_abs (μ i)).trans
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (μ k)) (Finset.mem_univ i))
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  dsimp only [seq, B]
  linarith

/-- **Pointwise real-$\lambda$ polynomial identity of constants of motion**: for any weak
$H^1(\mathbb{R})^N$ NLS solution `u` and all $\lambda, x \in \mathbb{R}$,
$$\sum_{j=1}^N \left[(u_j'(x))^2 + (S(x) + \mu_j) u_j(x)^2\right]
    \prod_{i \neq j} (\lambda + \mu_i)
  + \sum_{1 \le j < l \le N} W_{jl}(x)^2 \prod_{i \neq j, l} (\lambda + \mu_i) = 0.$$ -/
theorem nls_polynomial_identity {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hu : IsNLSSolution μ u) (lam x : ℝ) :
    ∑ j : Fin N,
        ((deriv (h1Rep (u j)) x) ^ 2 +
          (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2) *
          (∏ i ∈ Finset.univ.erase j, (lam + μ i)) +
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (nlsWronskian u p.1 p.2 x) ^ 2 *
          (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (lam + μ i)) = 0 := by
  have heval : (nlsGeneratingPoly μ u x).eval lam = 0 := by
    rw [nlsGeneratingPoly_eq_zero hu x, Polynomial.eval_zero]
  rwa [eval_nlsGeneratingPoly] at heval

/-! ### Section 2: Pointwise distinct-parameter algebraic identity -/

/-- **Pointwise distinct-parameter algebraic identity (injective parameters)**: if `μ : Fin N → ℝ`
is injective and `u : H1RN N` is a weak NLS solution, then for every component $j$ and all
$x \in \mathbb{R}$,
$$(u_j'(x))^2 + (S(x) + \mu_j) u_j(x)^2
  + \sum_{l \neq j} \frac{(u_j'(x) u_l(x) - u_j(x) u_l'(x))^2}{\mu_l - \mu_j} = 0.$$ -/
theorem nls_distinct_algebraic_identity_of_injective {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hμ : Function.Injective μ) (hu : IsNLSSolution μ u) (j : Fin N) (x : ℝ) :
    (deriv (h1Rep (u j)) x) ^ 2 +
      (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2 +
      ∑ l ∈ Finset.univ.erase j,
        (deriv (h1Rep (u j)) x * h1Rep (u l) x - h1Rep (u j) x * deriv (h1Rep (u l)) x) ^ 2 /
          (μ l - μ j) = 0 := by
  have hpoly := nls_polynomial_identity hu (-μ j) x
  let prodJ : ℝ := ∏ i ∈ Finset.univ.erase j, (-μ j + μ i)
  have hfactor_ne : ∀ i ∈ Finset.univ.erase j, -μ j + μ i ≠ 0 := fun i hi ↦ by
    have hne : μ i ≠ μ j := hμ.ne (Finset.ne_of_mem_erase hi)
    intro h0
    exact hne (by linarith)
  have hprodJ_ne : prodJ ≠ 0 := Finset.prod_ne_zero_iff.mpr hfactor_ne
  have hsum1 :
      (∑ r : Fin N,
        ((deriv (h1Rep (u r)) x) ^ 2 +
          (nlsDensity (fun i ↦ h1Rep (u i)) x + μ r) * (h1Rep (u r) x) ^ 2) *
          (∏ i ∈ Finset.univ.erase r, (-μ j + μ i))) =
      ((deriv (h1Rep (u j)) x) ^ 2 +
        (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2) * prodJ := by
    refine Finset.sum_eq_single j (fun r _ hr ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
    have hj_mem : j ∈ Finset.univ.erase r :=
      Finset.mem_erase.mpr ⟨hr.symm, Finset.mem_univ j⟩
    have hp0 : (∏ i ∈ Finset.univ.erase r, (-μ j + μ i)) = 0 :=
      Finset.prod_eq_zero hj_mem (by ring)
    rw [hp0, mul_zero]
  let pairs : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
  have hsum2 :
      (∑ p ∈ pairs,
        (nlsWronskian u p.1 p.2 x) ^ 2 *
          (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (-μ j + μ i))) =
      ∑ l ∈ Finset.univ.erase j,
        (nlsWronskian u j l x) ^ 2 *
          (∏ i ∈ (Finset.univ.erase j).erase l, (-μ j + μ i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not pairs (fun p : Fin N × Fin N ↦ p.1 = j ∨ p.2 = j)]
    have hvanish :
        (∑ p ∈ pairs.filter (fun p : Fin N × Fin N ↦ ¬(p.1 = j ∨ p.2 = j)),
          (nlsWronskian u p.1 p.2 x) ^ 2 *
            (∏ i ∈ (Finset.univ.erase p.1).erase p.2, (-μ j + μ i))) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter, not_or] at hp
      have hj_mem : j ∈ (Finset.univ.erase p.1).erase p.2 :=
        Finset.mem_erase.mpr
          ⟨Ne.symm hp.2.2, Finset.mem_erase.mpr ⟨Ne.symm hp.2.1, Finset.mem_univ j⟩⟩
      rw [Finset.prod_eq_zero hj_mem (by ring), mul_zero]
    rw [hvanish, add_zero]
    symm
    refine Finset.sum_bij
      (fun l _ ↦ if j < l then (j, l) else (l, j)) ?_ ?_ ?_ ?_
    · intro l hl
      have hne : l ≠ j := Finset.ne_of_mem_erase hl
      split_ifs with hjl
      · simp [pairs, hjl]
      · have hlj : l < j := lt_of_le_of_ne (not_lt.mp hjl) hne
        simp [pairs, hlj]
    · intro l₁ hl₁ l₂ hl₂ heq
      have hne₁ : l₁ ≠ j := Finset.ne_of_mem_erase hl₁
      have hne₂ : l₂ ≠ j := Finset.ne_of_mem_erase hl₂
      split_ifs at heq with h₁ h₂ h₂
      · exact (Prod.mk.inj heq).2
      · exfalso
        have hlj₂ : l₂ < j := lt_of_le_of_ne (not_lt.mp h₂) hne₂
        exact hlj₂.ne (Prod.mk.inj heq).1.symm
      · exfalso
        have hlj₁ : l₁ < j := lt_of_le_of_ne (not_lt.mp h₁) hne₁
        exact hlj₁.ne (Prod.mk.inj heq).1
      · exact (Prod.mk.inj heq).1
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      rcases hp.2 with rfl | rfl
      · refine ⟨p.2, Finset.mem_erase.mpr ⟨hp.1.ne', Finset.mem_univ p.2⟩, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hp.1 h]
      · refine ⟨p.1, Finset.mem_erase.mpr ⟨hp.1.ne, Finset.mem_univ p.1⟩, ?_⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hp.1)]
    · intro l _
      split_ifs with hjl
      · rfl
      · dsimp only
        have herase : (Finset.univ.erase l).erase j = (Finset.univ.erase j).erase l := by
          ext k
          simp only [Finset.mem_erase, and_left_comm]
        rw [nlsWronskian_sq_swap u l j x, herase]
  change _ + ∑ p ∈ pairs, _ = 0 at hpoly
  rw [hsum1, hsum2] at hpoly
  have hsum2_div :
      (∑ l ∈ Finset.univ.erase j,
        (nlsWronskian u j l x) ^ 2 *
          (∏ i ∈ (Finset.univ.erase j).erase l, (-μ j + μ i))) =
      (∑ l ∈ Finset.univ.erase j,
        (deriv (h1Rep (u j)) x * h1Rep (u l) x - h1Rep (u j) x * deriv (h1Rep (u l)) x) ^ 2 /
          (μ l - μ j)) * prodJ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hprod_l :
        (-μ j + μ l) * (∏ i ∈ (Finset.univ.erase j).erase l, (-μ j + μ i)) = prodJ :=
      Finset.mul_prod_erase (Finset.univ.erase j) (fun i ↦ -μ j + μ i) hl
    have hlj_ne : μ l - μ j ≠ 0 := by
      have := hfactor_ne l hl
      intro h0
      exact this (by linarith)
    rw [nlsWronskian_apply, ← hprod_l]
    field_simp [hlj_ne]
    ring
  rw [hsum2_div, ← add_mul] at hpoly
  exact (mul_eq_zero.mp hpoly).resolve_right hprodJ_ne

/-- **Pointwise distinct-parameter algebraic identity (strictly ordered parameters)**: for strictly
increasing spectral parameters $\mu_1 < \dots < \mu_N$ (`StrictMono μ`) and any weak NLS solution
`u : H1RN N`, each component $j$ satisfies
$$(u_j'(x))^2 + (S(x) + \mu_j) u_j(x)^2
  + \sum_{l \neq j} \frac{(u_j'(x) u_l(x) - u_j(x) u_l'(x))^2}{\mu_l - \mu_j} = 0$$
for all $x \in \mathbb{R}$. -/
theorem nls_distinct_algebraic_identity {N : ℕ} {μ : Fin N → ℝ} {u : H1RN N}
    (hμ : StrictMono μ) (hu : IsNLSSolution μ u) (j : Fin N) (x : ℝ) :
    (deriv (h1Rep (u j)) x) ^ 2 +
      (nlsDensity (fun i ↦ h1Rep (u i)) x + μ j) * (h1Rep (u j) x) ^ 2 +
      ∑ l ∈ Finset.univ.erase j,
        (deriv (h1Rep (u j)) x * h1Rep (u l) x - h1Rep (u j) x * deriv (h1Rep (u l)) x) ^ 2 /
          (μ l - μ j) = 0 :=
  nls_distinct_algebraic_identity_of_injective hμ.injective hu j x

/-! ### Section 3: Distinct-parameter exact $L^2$-mass formula -/

private lemma continuousAt_of_tendsto_nhdsWithin_ne {f : ℝ → ℝ} {x₀ : ℝ}
    (h : Tendsto f (𝓝[≠] x₀) (𝓝 (f x₀))) :
    ContinuousAt f x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp h) ε hε
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with x hx
  rcases eq_or_ne x x₀ with rfl | hne
  · simp [hε]
  · exact hx hne

/-- Removable-singularity derivative lemma via Rolle's theorem: if `f` and `g` are continuous at
`x₀` and `HasDerivAt f (g y) y` holds on a punctured neighborhood of `x₀`, then
`HasDerivAt f (g x₀) x₀`. -/
private lemma hasDerivAt_of_punctured_nhds {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀)
    (hderiv : ∀ᶠ y in 𝓝[≠] x₀, HasDerivAt f (g y) y) :
    HasDerivAt f (g x₀) x₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp hderiv
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp
    (hg_cont.eventually (Metric.ball_mem_nhds (g x₀) hc))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  filter_upwards [Metric.ball_mem_nhds x₀ hδ_pos] with x hx
  have hx_abs : |x - x₀| < δ := by simpa [Real.dist_eq] using hx
  have hx_lt₁ : |x - x₀| < δ₁ := hx_abs.trans_le (min_le_left δ₁ δ₂)
  have hx_lt₂ : |x - x₀| < δ₂ := hx_abs.trans_le (min_le_right δ₁ δ₂)
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · let s : ℝ := (f x - f x₀) / (x - x₀)
    let h : ℝ → ℝ := fun t ↦ f t - f x₀ - s * (t - x₀)
    have hf_on : ContinuousOn f (Icc x x₀) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · exact hf_cont.continuousWithinAt
      · have ht_ball : t ∈ Metric.ball x₀ δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
          rw [abs_of_neg (sub_neg.mpr hlt)] at hx_lt₁
          linarith [ht.1]
        exact (hδ₁ ⟨ht_ball, ht_lt.ne⟩).continuousAt.continuousWithinAt
    have hh_cont : ContinuousOn h (Icc x x₀) :=
      (hf_on.sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hh_eq : h x = h x₀ := by
      dsimp only [h, s]
      have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hlt.ne
      field_simp [hne]
      ring
    have hh_deriv : ∀ t ∈ Ioo x x₀, HasDerivAt h (g t - s) t := fun t ht ↦ by
      have ht_ball : t ∈ Metric.ball x₀ δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
        rw [abs_of_neg (sub_neg.mpr hlt)] at hx_lt₁
        linarith [ht.1]
      have hdf := hδ₁ ⟨ht_ball, ht.2.ne⟩
      exact ((hdf.sub_const (f x₀)).sub
        (((hasDerivAt_id t).sub_const x₀).const_mul s)).congr_deriv (by ring)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_zero hlt hh_cont hh_eq hh_deriv
    have hslope : f x - f x₀ = g ξ * (x - x₀) := by
      have hs : g ξ = s := sub_eq_zero.mp hξ_eq
      rw [hs]
      dsimp only [s]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne)).symm
    have hξ_ball : ξ ∈ Metric.ball x₀ δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_mem.2)]
      rw [abs_of_neg (sub_neg.mpr hlt)] at hx_lt₂
      linarith [hξ_mem.1]
    have hgξ : |g ξ - g x₀| ≤ c := (by simpa [Real.dist_eq] using hδ₂ hξ_ball : |g ξ - g x₀| < c).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hslope,
      show g ξ * (x - x₀) - (x - x₀) * g x₀ = (g ξ - g x₀) * (x - x₀) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hgξ (abs_nonneg _)
  · simp
  · let s : ℝ := (f x - f x₀) / (x - x₀)
    let h : ℝ → ℝ := fun t ↦ f t - f x₀ - s * (t - x₀)
    have hf_on : ContinuousOn f (Icc x₀ x) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h_eq | ht_gt
      · rw [← h_eq]; exact hf_cont.continuousWithinAt
      · have ht_ball : t ∈ Metric.ball x₀ δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
          rw [abs_of_pos (sub_pos.mpr hgt)] at hx_lt₁
          linarith [ht.2]
        exact (hδ₁ ⟨ht_ball, ht_gt.ne'⟩).continuousAt.continuousWithinAt
    have hh_cont : ContinuousOn h (Icc x₀ x) :=
      (hf_on.sub continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hh_eq : h x₀ = h x := by
      dsimp only [h, s]
      have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [hne]
      ring
    have hh_deriv : ∀ t ∈ Ioo x₀ x, HasDerivAt h (g t - s) t := fun t ht ↦ by
      have ht_ball : t ∈ Metric.ball x₀ δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hx_lt₁
        linarith [ht.2]
      have hdf := hδ₁ ⟨ht_ball, ht.1.ne'⟩
      exact ((hdf.sub_const (f x₀)).sub
        (((hasDerivAt_id t).sub_const x₀).const_mul s)).congr_deriv (by ring)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_zero hgt hh_cont hh_eq hh_deriv
    have hslope : f x - f x₀ = g ξ * (x - x₀) := by
      have hs : g ξ = s := sub_eq_zero.mp hξ_eq
      rw [hs]
      dsimp only [s]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')).symm
    have hξ_ball : ξ ∈ Metric.ball x₀ δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_mem.1)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at hx_lt₂
      linarith [hξ_mem.2]
    have hgξ : |g ξ - g x₀| ≤ c := (by simpa [Real.dist_eq] using hδ₂ hξ_ball : |g ξ - g x₀| < c).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hslope,
      show g ξ * (x - x₀) - (x - x₀) * g x₀ = (g ξ - g x₀) * (x - x₀) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hgξ (abs_nonneg _)

private lemma tendsto_div_of_sub_isLittleO {l : Filter ℝ} {f e : ℝ → ℝ} {c : ℝ}
    (he : ∀ x, e x ≠ 0) (ho : (fun x ↦ f x - c * e x) =o[l] e) :
    Tendsto (fun x ↦ f x / e x) l (𝓝 c) := by
  have ht0 : Tendsto (fun x ↦ (f x - c * e x) / e x) l (𝓝 0) :=
    ho.tendsto_div_nhds_zero
  have ht := ht0.add_const c
  rw [zero_add] at ht
  refine ht.congr fun x ↦ ?_
  have hex := he x
  field_simp [hex]
  ring

private lemma deriv_ne_zero_of_zero_of_isNLSSolution {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hv : IsNLSSolution μ v) {α : Fin K} (hvα : v α ≠ 0) {x₀ : ℝ}
    (hx₀ : h1Rep (v α) x₀ = 0) :
    deriv (h1Rep (v α)) x₀ ≠ 0 := by
  intro hd0
  have hc2 : ContDiff ℝ 2 (h1Rep (v α)) := (hv.contDiff_h1Rep α).of_le (by simp)
  have hq_cont : Continuous (fun x ↦ -(2 * nlsDensity (fun j ↦ h1Rep (v j)) x + μ α)) :=
    ((continuous_const.mul (continuous_nlsDensity_h1Rep v)).add continuous_const).neg
  have hall := eq_zero_of_scalar_second_order_linear_of_cauchy hq_cont
    (hc2.differentiable (by norm_num))
    (hc2.deriv'.differentiable one_ne_zero)
    (fun x ↦ by rw [hv.isClassicalNLSSolution_h1Rep.deriv_deriv_eq α x]; ring)
    hx₀ hd0
  exact hvα (h1Rep_eq_zero_iff.mp (funext hall))

private def massNumerator {K : ℕ} (μ : Fin K → ℝ) (v : H1RN K) (α : Fin K) (x : ℝ) : ℝ :=
  deriv (h1Rep (v α)) x +
    ∑ β ∈ Finset.univ.erase α, nlsWronskian v α β x * h1Rep (v β) x / (μ β - μ α)

private def massNumeratorDeriv {K : ℕ} (μ : Fin K → ℝ) (v : H1RN K) (α : Fin K) (x : ℝ) : ℝ :=
  -(2 * nlsDensity (fun j ↦ h1Rep (v j)) x * h1Rep (v α) x + μ α * h1Rep (v α) x) +
    ∑ β ∈ Finset.univ.erase α,
      (((μ β - μ α) * h1Rep (v α) x * h1Rep (v β) x) * h1Rep (v β) x +
        nlsWronskian v α β x * deriv (h1Rep (v β)) x) / (μ β - μ α)

private lemma hasDerivAt_massNumerator {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hv : IsNLSSolution μ v) (α : Fin K) (x : ℝ) :
    HasDerivAt (massNumerator μ v α) (massNumeratorDeriv μ v α x) x := by
  unfold massNumerator massNumeratorDeriv
  refine (hasDerivAt_deriv_h1Rep_of_isNLSSolution hv α x).add (HasDerivAt.fun_sum fun β _ ↦ ?_)
  exact ((hasDerivAt_nlsWronskian hv α β x).mul
    (hasDerivAt_h1Rep_of_isNLSSolution hv β x)).div_const (μ β - μ α)

private lemma massNumerator_eq_zero_of_h1Rep_eq_zero {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hμ : Function.Injective μ) (hv : IsNLSSolution μ v) {α : Fin K} (hvα : v α ≠ 0)
    {x₀ : ℝ} (hx₀ : h1Rep (v α) x₀ = 0) :
    massNumerator μ v α x₀ = 0 := by
  have hd_ne : deriv (h1Rep (v α)) x₀ ≠ 0 :=
    deriv_ne_zero_of_zero_of_isNLSSolution hv hvα hx₀
  have halg := nls_distinct_algebraic_identity_of_injective hμ hv α x₀
  rw [hx₀] at halg
  have halg_factor :
      (deriv (h1Rep (v α)) x₀) ^ 2 *
        (1 + ∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x₀) ^ 2 / (μ β - μ α)) = 0 := by
    have hsum_eq :
        (∑ β ∈ Finset.univ.erase α,
          (deriv (h1Rep (v α)) x₀ * h1Rep (v β) x₀ - 0 * deriv (h1Rep (v β)) x₀) ^ 2 /
            (μ β - μ α)) =
        (deriv (h1Rep (v α)) x₀) ^ 2 *
          ∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x₀) ^ 2 / (μ β - μ α) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hsum_eq] at halg
    linarith
  have hbracket : 1 + ∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x₀) ^ 2 / (μ β - μ α) = 0 :=
    (mul_eq_zero.mp halg_factor).resolve_left (pow_ne_zero 2 hd_ne)
  unfold massNumerator
  have hp_factor :
      deriv (h1Rep (v α)) x₀ +
        (∑ β ∈ Finset.univ.erase α, nlsWronskian v α β x₀ * h1Rep (v β) x₀ / (μ β - μ α)) =
      deriv (h1Rep (v α)) x₀ *
        (1 + ∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x₀) ^ 2 / (μ β - μ α)) := by
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [nlsWronskian_apply, hx₀]
    ring
  rw [hp_factor, hbracket, mul_zero]

private def massQuotient {K : ℕ} (μ : Fin K → ℝ) (v : H1RN K) (α : Fin K) (x : ℝ) : ℝ :=
  if h1Rep (v α) x = 0 then
    deriv (massNumerator μ v α) x / deriv (h1Rep (v α)) x
  else
    massNumerator μ v α x / h1Rep (v α) x

private lemma hasDerivAt_massQuotient_of_ne_zero {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hμ : Function.Injective μ) (hv : IsNLSSolution μ v) (α : Fin K) {x : ℝ}
    (hx : h1Rep (v α) x ≠ 0) :
    HasDerivAt (massQuotient μ v α) (-(h1Rep (v α) x) ^ 2) x := by
  have hev_ne : ∀ᶠ y in 𝓝 x, h1Rep (v α) y ≠ 0 :=
    (continuous_h1Rep (v α)).continuousAt.eventually_ne hx
  have hev_eq : massQuotient μ v α =ᶠ[𝓝 x] fun y ↦ massNumerator μ v α y / h1Rep (v α) y := by
    filter_upwards [hev_ne] with y hy
    unfold massQuotient
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev_eq
  refine ((hasDerivAt_massNumerator hv α x).div
    (hasDerivAt_h1Rep_of_isNLSSolution hv α x) hx).congr_deriv ?_
  have halg := nls_distinct_algebraic_identity_of_injective hμ hv α x
  unfold massNumeratorDeriv massNumerator
  have hsum_diff :
      (∑ β ∈ Finset.univ.erase α,
        (((μ β - μ α) * h1Rep (v α) x * h1Rep (v β) x) * h1Rep (v β) x +
          nlsWronskian v α β x * deriv (h1Rep (v β)) x) / (μ β - μ α)) * h1Rep (v α) x -
      (∑ β ∈ Finset.univ.erase α,
        nlsWronskian v α β x * h1Rep (v β) x / (μ β - μ α)) * deriv (h1Rep (v α)) x =
      (h1Rep (v α) x) ^ 2 * (∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x) ^ 2) -
        ∑ β ∈ Finset.univ.erase α,
          (deriv (h1Rep (v α)) x * h1Rep (v β) x -
            h1Rep (v α) x * deriv (h1Rep (v β)) x) ^ 2 / (μ β - μ α) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hμβ_ne : μ β - μ α ≠ 0 :=
      sub_ne_zero.mpr (hμ.ne (Finset.ne_of_mem_erase hβ))
    rw [nlsWronskian_apply]
    field_simp [hμβ_ne]
    ring
  have hS_split : nlsDensity (fun j ↦ h1Rep (v j)) x =
      (h1Rep (v α) x) ^ 2 + ∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x) ^ 2 := by
    rw [nlsDensity_apply]
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ (h1Rep (v j) x) ^ 2)
      (Finset.mem_univ α)).symm
  rw [hS_split] at halg
  have hnum :
      massNumeratorDeriv μ v α x * h1Rep (v α) x -
        massNumerator μ v α x * deriv (h1Rep (v α)) x =
      -(h1Rep (v α) x) ^ 4 := by
    unfold massNumeratorDeriv massNumerator
    rw [hS_split]
    calc
      (-(2 * ((h1Rep (v α) x) ^ 2 + ∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x) ^ 2) *
            h1Rep (v α) x + μ α * h1Rep (v α) x) +
          ∑ β ∈ Finset.univ.erase α,
            (((μ β - μ α) * h1Rep (v α) x * h1Rep (v β) x) * h1Rep (v β) x +
              nlsWronskian v α β x * deriv (h1Rep (v β)) x) / (μ β - μ α)) * h1Rep (v α) x -
        (deriv (h1Rep (v α)) x +
          ∑ β ∈ Finset.univ.erase α,
            nlsWronskian v α β x * h1Rep (v β) x / (μ β - μ α)) * deriv (h1Rep (v α)) x
      _ = -(2 * ((h1Rep (v α) x) ^ 2 + ∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x) ^ 2) *
            h1Rep (v α) x + μ α * h1Rep (v α) x) * h1Rep (v α) x -
          (deriv (h1Rep (v α)) x) ^ 2 +
          ((∑ β ∈ Finset.univ.erase α,
            (((μ β - μ α) * h1Rep (v α) x * h1Rep (v β) x) * h1Rep (v β) x +
              nlsWronskian v α β x * deriv (h1Rep (v β)) x) / (μ β - μ α)) * h1Rep (v α) x -
          (∑ β ∈ Finset.univ.erase α,
            nlsWronskian v α β x * h1Rep (v β) x / (μ β - μ α)) * deriv (h1Rep (v α)) x) := by
            ring
      _ = -(2 * ((h1Rep (v α) x) ^ 2 + ∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x) ^ 2) *
            h1Rep (v α) x + μ α * h1Rep (v α) x) * h1Rep (v α) x -
          (deriv (h1Rep (v α)) x) ^ 2 +
          ((h1Rep (v α) x) ^ 2 * (∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x) ^ 2) -
            ∑ β ∈ Finset.univ.erase α,
              (deriv (h1Rep (v α)) x * h1Rep (v β) x -
                h1Rep (v α) x * deriv (h1Rep (v β)) x) ^ 2 / (μ β - μ α)) := by
            rw [hsum_diff]
      _ = -(h1Rep (v α) x) ^ 4 -
          ((deriv (h1Rep (v α)) x) ^ 2 +
            ((h1Rep (v α) x) ^ 2 + (∑ β ∈ Finset.univ.erase α, (h1Rep (v β) x) ^ 2) + μ α) *
              (h1Rep (v α) x) ^ 2 +
            ∑ β ∈ Finset.univ.erase α,
              (deriv (h1Rep (v α)) x * h1Rep (v β) x -
                h1Rep (v α) x * deriv (h1Rep (v β)) x) ^ 2 / (μ β - μ α)) := by
            ring
      _ = -(h1Rep (v α) x) ^ 4 := by
            rw [halg, sub_zero]
  change (massNumeratorDeriv μ v α x * h1Rep (v α) x -
    massNumerator μ v α x * deriv (h1Rep (v α)) x) / (h1Rep (v α) x) ^ 2 = -(h1Rep (v α) x) ^ 2
  rw [hnum]
  field_simp [hx]

private lemma continuousAt_and_eventually_ne_of_eq_zero {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hμ : Function.Injective μ) (hv : IsNLSSolution μ v) {α : Fin K} (hvα : v α ≠ 0)
    {x₀ : ℝ} (hx₀ : h1Rep (v α) x₀ = 0) :
    ContinuousAt (massQuotient μ v α) x₀ ∧ ∀ᶠ y in 𝓝[≠] x₀, h1Rep (v α) y ≠ 0 := by
  have hd_ne : deriv (h1Rep (v α)) x₀ ≠ 0 :=
    deriv_ne_zero_of_zero_of_isNLSSolution hv hvα hx₀
  have hP0 : massNumerator μ v α x₀ = 0 :=
    massNumerator_eq_zero_of_h1Rep_eq_zero hμ hv hvα hx₀
  have hnot_mem : x₀ ∉ ({x₀}ᶜ : Set ℝ) := by simp
  have hslope_v : Tendsto (fun y ↦ h1Rep (v α) y / (y - x₀)) (𝓝[≠] x₀)
      (𝓝 (deriv (h1Rep (v α)) x₀)) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' hnot_mem).mp
      (hasDerivAt_h1Rep_of_isNLSSolution hv α x₀).hasDerivWithinAt
    refine h1.congr fun y ↦ ?_
    rw [slope_def_field, hx₀, sub_zero]
  have hslope_P : Tendsto (fun y ↦ massNumerator μ v α y / (y - x₀)) (𝓝[≠] x₀)
      (𝓝 (deriv (massNumerator μ v α) x₀)) := by
    have hP_deriv := hasDerivAt_massNumerator hv α x₀
    rw [← hP_deriv.deriv] at hP_deriv
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' hnot_mem).mp
      hP_deriv.hasDerivWithinAt
    refine h1.congr fun y ↦ ?_
    rw [slope_def_field, hP0, sub_zero]
  have hev_ne : ∀ᶠ y in 𝓝[≠] x₀, h1Rep (v α) y ≠ 0 := by
    filter_upwards [hslope_v.eventually_ne hd_ne] with y hy hv0
    rw [hv0, zero_div] at hy
    exact hy rfl
  have hdiv_tendsto : Tendsto (massQuotient μ v α) (𝓝[≠] x₀)
      (𝓝 (massQuotient μ v α x₀)) := by
    have hQx₀ :
        massQuotient μ v α x₀ = deriv (massNumerator μ v α) x₀ / deriv (h1Rep (v α)) x₀ := by
      unfold massQuotient
      exact ite_eq_left_iff.mpr fun h ↦ absurd hx₀ h
    rw [hQx₀]
    refine (hslope_P.div hslope_v hd_ne).congr' ?_
    filter_upwards [hev_ne, self_mem_nhdsWithin] with y hy hy_ne
    have hsub_ne : y - x₀ ≠ 0 := sub_ne_zero.mpr hy_ne
    rw [Pi.div_apply, div_div_div_cancel_right₀ hsub_ne]
    unfold massQuotient
    exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy).symm
  exact ⟨continuousAt_of_tendsto_nhdsWithin_ne hdiv_tendsto, hev_ne⟩

private lemma hasDerivAt_massQuotient {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hμ : Function.Injective μ) (hv : IsNLSSolution μ v) {α : Fin K} (hvα : v α ≠ 0) (x : ℝ) :
    HasDerivAt (massQuotient μ v α) (-(h1Rep (v α) x) ^ 2) x := by
  by_cases hx : h1Rep (v α) x = 0
  · obtain ⟨hcont_Q, hev_ne⟩ := continuousAt_and_eventually_ne_of_eq_zero hμ hv hvα hx
    have hcont_g : ContinuousAt (fun y ↦ -(h1Rep (v α) y) ^ 2) x :=
      (((continuous_h1Rep (v α)).pow 2).neg).continuousAt
    refine hasDerivAt_of_punctured_nhds hcont_Q hcont_g ?_
    filter_upwards [hev_ne] with y hy
    exact hasDerivAt_massQuotient_of_ne_zero hμ hv α hy
  · exact hasDerivAt_massQuotient_of_ne_zero hμ hv α hx

private lemma tendsto_sum_zero {ι : Type*} {l : Filter ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have h1 : Tendsto (f a) l (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have h2 : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr fun x ↦ (Finset.sum_insert ha).symm

private lemma tendsto_massQuotient_of_exp_asymptotics {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    {α : Fin K} {l : Filter ℝ} {e : Fin K → ℝ → ℝ} {a d : Fin K → ℝ}
    (he_ne : ∀ γ x, e γ x ≠ 0)
    (he_lim : ∀ β ∈ Finset.univ.erase α, Tendsto (e β) l (𝓝 0))
    (ha_ne : a α ≠ 0)
    (hv_lim : ∀ γ : Fin K, Tendsto (fun x ↦ h1Rep (v γ) x / e γ x) l (𝓝 (a γ)))
    (hdv_lim : ∀ γ : Fin K, Tendsto (fun x ↦ deriv (h1Rep (v γ)) x / e γ x) l (𝓝 (d γ))) :
    Tendsto (massQuotient μ v α) l (𝓝 (d α / a α)) := by
  have hev_ne : ∀ᶠ x in l, h1Rep (v α) x ≠ 0 := by
    filter_upwards [(hv_lim α).eventually_ne ha_ne] with x hx h0
    rw [h0, zero_div] at hx
    exact hx rfl
  have hlog : Tendsto (fun x ↦ deriv (h1Rep (v α)) x / h1Rep (v α) x) l (𝓝 (d α / a α)) := by
    refine ((hdv_lim α).div (hv_lim α) ha_ne).congr fun x ↦ ?_
    rw [Pi.div_apply, div_div_div_cancel_right₀ (he_ne α x)]
  have hsum : Tendsto
      (fun x ↦ ∑ β ∈ Finset.univ.erase α,
        (nlsWronskian v α β x * h1Rep (v β) x / (μ β - μ α)) / h1Rep (v α) x) l (𝓝 0) := by
    refine tendsto_sum_zero (Finset.univ.erase α) fun β hβ ↦ ?_
    have hnum_lim : Tendsto
        (fun x ↦
          (((deriv (h1Rep (v α)) x / e α x) * (h1Rep (v β) x / e β x) -
            (h1Rep (v α) x / e α x) * (deriv (h1Rep (v β)) x / e β x)) *
            (h1Rep (v β) x / e β x) * (e β x) ^ 2 / (μ β - μ α)) /
            (h1Rep (v α) x / e α x)) l (𝓝 0) := by
      have h0 :
          (((d α * a β - a α * d β) * a β * (0 : ℝ) ^ 2 / (μ β - μ α)) / a α) = 0 := by ring
      rw [← h0]
      exact (((((hdv_lim α).mul (hv_lim β)).sub ((hv_lim α).mul (hdv_lim β))).mul
        (hv_lim β)).mul ((he_lim β hβ).pow 2) |>.div_const (μ β - μ α)).div (hv_lim α) ha_ne
    refine hnum_lim.congr fun x ↦ ?_
    rw [nlsWronskian_apply]
    have heα := he_ne α x
    have heβ := he_ne β x
    field_simp [heα, heβ]
  have htot := hlog.add hsum
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hev_ne] with x hx
  unfold massQuotient massNumerator
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx, add_div, Finset.sum_div]

private lemma component_ode_for_asymptotics {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hneg : ∀ γ : Fin K, μ γ < 0) (hv : IsNLSSolution μ v) (γ : Fin K) (x : ℝ) :
    iteratedDeriv 2 (h1Rep (v γ)) x - (Real.sqrt |μ γ|) ^ 2 * h1Rep (v γ) x =
      (-2 * nlsDensity (fun j ↦ h1Rep (v j)) x) * h1Rep (v γ) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    hv.isClassicalNLSSolution_h1Rep.deriv_deriv_eq γ x,
    Real.sq_sqrt (abs_nonneg _), abs_of_neg (hneg γ)]
  ring

private lemma tendsto_massQuotient_atBot {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hneg : ∀ γ : Fin K, μ γ < 0) (hv : IsNLSSolution μ v) {α : Fin K} (hvα : v α ≠ 0) :
    Tendsto (massQuotient μ v α) atBot (𝓝 (Real.sqrt |μ α|)) := by
  let η : Fin K → ℝ := fun γ ↦ Real.sqrt |μ γ|
  have hη_pos : ∀ γ : Fin K, 0 < η γ := fun γ ↦
    Real.sqrt_pos.mpr (abs_pos.mpr (hneg γ).ne)
  let q : ℝ → ℝ := fun x ↦ -2 * nlsDensity (fun j ↦ h1Rep (v j)) x
  have hq_cont : Continuous q := continuous_const.mul (continuous_nlsDensity_h1Rep v)
  have hq_int : Integrable q volume := (integrable_nlsDensity_h1Rep v).const_mul (-2)
  have hasymp : ∀ γ : Fin K, ∃ a : ℝ,
      ((fun x ↦ h1Rep (v γ) x - a * Real.exp (η γ * x)) =o[atBot]
        fun x ↦ Real.exp (η γ * x)) ∧
      ((fun x ↦ deriv (h1Rep (v γ)) x - η γ * a * Real.exp (η γ * x)) =o[atBot]
        fun x ↦ Real.exp (η γ * x)) ∧
      (a = 0 → ∀ x : ℝ, h1Rep (v γ) x = 0) := fun γ ↦
    exists_left_asymptotic_univ_homogeneous (hη_pos γ) hq_cont hq_int
      ((hv.contDiff_h1Rep γ).of_le (by simp))
      (memLp_two_h1Rep (v γ))
      (memLp_two_deriv_of_isNLSSolution hv γ)
      (component_ode_for_asymptotics hneg hv γ)
  choose a_fn ha_fn using hasymp
  have haα_ne : a_fn α ≠ 0 := fun ha0 ↦
    hvα (h1Rep_eq_zero_iff.mp (funext ((ha_fn α).2.2 ha0)))
  have hexp_lim : ∀ β ∈ Finset.univ.erase α,
      Tendsto (fun x ↦ Real.exp (η β * x)) atBot (𝓝 0) := fun β _ ↦
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (hη_pos β))
  have ht := tendsto_massQuotient_of_exp_asymptotics (μ := μ) (v := v) (α := α) (l := atBot)
    (e := fun γ x ↦ Real.exp (η γ * x))
    (a := a_fn) (d := fun γ ↦ η γ * a_fn γ)
    (fun γ x ↦ (Real.exp_pos _).ne')
    hexp_lim haα_ne
    (fun γ ↦ tendsto_div_of_sub_isLittleO (fun x ↦ (Real.exp_pos _).ne') (ha_fn γ).1)
    (fun γ ↦ tendsto_div_of_sub_isLittleO (fun x ↦ (Real.exp_pos _).ne') (ha_fn γ).2.1)
  rwa [mul_div_cancel_right₀ (η α) haα_ne] at ht

private lemma tendsto_massQuotient_atTop {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hneg : ∀ γ : Fin K, μ γ < 0) (hv : IsNLSSolution μ v) {α : Fin K} (hvα : v α ≠ 0) :
    Tendsto (massQuotient μ v α) atTop (𝓝 (-Real.sqrt |μ α|)) := by
  let η : Fin K → ℝ := fun γ ↦ Real.sqrt |μ γ|
  have hη_pos : ∀ γ : Fin K, 0 < η γ := fun γ ↦
    Real.sqrt_pos.mpr (abs_pos.mpr (hneg γ).ne)
  let q : ℝ → ℝ := fun x ↦ -2 * nlsDensity (fun j ↦ h1Rep (v j)) x
  have hq_cont : Continuous q := continuous_const.mul (continuous_nlsDensity_h1Rep v)
  have hq_int : Integrable q volume := (integrable_nlsDensity_h1Rep v).const_mul (-2)
  have hasymp : ∀ γ : Fin K, ∃ a : ℝ,
      ((fun x ↦ h1Rep (v γ) x - a * Real.exp (-η γ * x)) =o[atTop]
        fun x ↦ Real.exp (-η γ * x)) ∧
      ((fun x ↦ deriv (h1Rep (v γ)) x + η γ * a * Real.exp (-η γ * x)) =o[atTop]
        fun x ↦ Real.exp (-η γ * x)) ∧
      (a = 0 → ∀ x : ℝ, h1Rep (v γ) x = 0) := fun γ ↦
    exists_right_asymptotic_univ_homogeneous (hη_pos γ) hq_cont hq_int
      ((hv.contDiff_h1Rep γ).of_le (by simp))
      (memLp_two_h1Rep (v γ))
      (memLp_two_deriv_of_isNLSSolution hv γ)
      (component_ode_for_asymptotics hneg hv γ)
  choose a_fn ha_fn using hasymp
  have haα_ne : a_fn α ≠ 0 := fun ha0 ↦
    hvα (h1Rep_eq_zero_iff.mp (funext ((ha_fn α).2.2 ha0)))
  have hexp_lim : ∀ β ∈ Finset.univ.erase α,
      Tendsto (fun x ↦ Real.exp (-η β * x)) atTop (𝓝 0) := fun β _ ↦ by
    have hneg_bot : Tendsto (fun x : ℝ ↦ -η β * x) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (hη_pos β))).congr
        fun x ↦ (neg_mul (η β) x).symm
    exact Real.tendsto_exp_atBot.comp hneg_bot
  have ht := tendsto_massQuotient_of_exp_asymptotics (μ := μ) (v := v) (α := α) (l := atTop)
    (e := fun γ x ↦ Real.exp (-η γ * x))
    (a := a_fn) (d := fun γ ↦ -η γ * a_fn γ)
    (fun γ x ↦ (Real.exp_pos _).ne')
    hexp_lim haα_ne
    (fun γ ↦ tendsto_div_of_sub_isLittleO (fun x ↦ (Real.exp_pos _).ne') (ha_fn γ).1)
    (fun γ ↦ tendsto_div_of_sub_isLittleO (fun x ↦ (Real.exp_pos _).ne') <| by
      refine (ha_fn γ).2.1.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only
      ring)
  have hdiv : -η α * a_fn α / a_fn α = -η α := by
    field_simp [haα_ne]
  rwa [hdiv] at ht

/-- **Distinct-parameter exact $L^2(\mathbb{R})$-mass formula (injective parameters)**: if
`μ : Fin K → ℝ` is injective with `μ γ < 0` for all `γ`, `v : H1RN K` is a weak NLS solution, and
component `v α` is nonzero, then
$$\int_{\mathbb{R}} v_\alpha(x)^2 \, dx = 2\sqrt{|\mu_\alpha|}.$$ -/
theorem integral_sq_h1Rep_eq_two_sqrt_abs_of_injective {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hμ : Function.Injective μ) (hneg : ∀ γ : Fin K, μ γ < 0)
    (hv : IsNLSSolution μ v) {α : Fin K} (hvα : v α ≠ 0) :
    ∫ x : ℝ, (h1Rep (v α) x) ^ 2 = 2 * Real.sqrt |μ α| := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ -massQuotient μ v α t) ((h1Rep (v α) x) ^ 2) x :=
    fun x ↦ ((hasDerivAt_massQuotient hμ hv hvα x).neg).congr_deriv (neg_neg _)
  have hbot : Tendsto (fun t ↦ -massQuotient μ v α t) atBot (𝓝 (-Real.sqrt |μ α|)) :=
    (tendsto_massQuotient_atBot hneg hv hvα).neg
  have htop : Tendsto (fun t ↦ -massQuotient μ v α t) atTop (𝓝 (Real.sqrt |μ α|)) := by
    simpa only [neg_neg] using (tendsto_massQuotient_atTop hneg hv hvα).neg
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (integrable_sq_h1Rep (v α)) hbot htop]
  ring

/-- **Distinct-parameter exact $L^2(\mathbb{R})$-mass formula**: for strictly increasing negative
spectral parameters $\mu_1 < \dots < \mu_K < 0$ and any weak NLS solution `v : H1RN K` whose
components are all nonzero, every component satisfies
$$\int_{\mathbb{R}} v_\alpha(x)^2 \, dx = 2\sqrt{|\mu_\alpha|}.$$ -/
theorem integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct {K : ℕ} {μ : Fin K → ℝ} {v : H1RN K}
    (hμ : StrictMono μ) (hneg : ∀ α : Fin K, μ α < 0)
    (hv : IsNLSSolution μ v) (hne : ∀ α : Fin K, v α ≠ 0) :
    ∀ α : Fin K, ∫ x : ℝ, (h1Rep (v α) x) ^ 2 = 2 * Real.sqrt |μ α| :=
  fun α ↦ integral_sq_h1Rep_eq_two_sqrt_abs_of_injective hμ.injective hneg hv (hne α)

/-- Soliton benchmark specialization: the hyperbolic secant ground state `sechProfile η` with
$\eta > 0$ satisfies $\int_{\mathbb{R}} \mathrm{sechProfile}(\eta, x)^2 \, dx = 2\eta$. -/
theorem integral_sq_sechProfile {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ, (sechProfile η x) ^ 2 = 2 * η := by
  have hmono : StrictMono (fun _ : Fin 1 ↦ -η ^ 2) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
  have hmass := integral_sq_h1Rep_eq_two_sqrt_abs_of_distinct hmono
    (fun _ ↦ neg_lt_zero.mpr (pow_pos hη 2))
    (isNLSSolution_single_sechH1 hη)
    (fun _ ↦ sechH1_ne_zero hη) 0
  rwa [h1Rep_sechH1, abs_neg, abs_of_nonneg (sq_nonneg η), Real.sqrt_sq hη.le] at hmass

end Papers.arxiv_2606_16544
