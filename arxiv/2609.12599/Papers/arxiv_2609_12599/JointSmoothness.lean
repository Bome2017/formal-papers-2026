module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zebin Chen, Fei Xing, Yang Chen, Hua Liu,
   Andy HF Chow, Yuhua Qian, Yu Zhang, "SIMS: Scale-Invariant Merit-Function-Based Scalarization
   for Multi-Task Learning", arXiv:2609.12599 (v1), https://arxiv.org/abs/2609.12599, DOI:
   https://doi.org/10.1145/3770855.3818042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2609_12599.LseSmoothness
public import Papers.arxiv_2609_12599.MeritAndScaleInvariance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Smoothness of the Saddle Function $h_{\lambda,\tau}$ on $E \times E$

Formalization under standard Lean axioms of the joint Euclidean smoothness analysis of the
saddle function $h_{\lambda,\tau}(\theta, \theta')$ on the Hilbert product space
`WithLp 2 (E × E)` for *SIMS: Scale-Invariant Merit-Function-Based Scalarization for Multi-Task
Learning* (`arXiv:2609.12599v1`, Lemma 5.8).

## Main declarations

* `Papers.arxiv_2609_12599.jointHLambdaTau`, `Papers.arxiv_2609_12599.jointGradHLambdaTau`,
  `Papers.arxiv_2609_12599.jointSmoothnessParamH`: joint saddle objective, joint gradient on
  `WithLp 2 (E × E)`, and sharp joint smoothness constant
  $2 \bar{\ell}^2 / \tau + \bar{\zeta} + 2 \lambda$.
* `Papers.arxiv_2609_12599.hasFDerivAt_jointHLambdaTau`,
  `Papers.arxiv_2609_12599.isZetaSmooth_jointHLambdaTau`,
  `Papers.arxiv_2609_12599.isZetaSmooth_jointHLambdaTau_two_mul`: joint Fréchet differentiability
  and $(2 \bar{\ell}^2 / \tau + \bar{\zeta} + 2 \lambda)$-smoothness (hence
  $2 \ell$-smoothness) of $h_{\lambda,\tau}$ on `WithLp 2 (E × E)`.
* `Papers.arxiv_2609_12599.not_isZetaSmooth_jointHLambdaTau_counterexample`,
  `Papers.arxiv_2609_12599.not_isZetaSmooth_jointHLambdaTau_zero_lam_counterexample`: concrete
  counterexamples showing that the literal joint constant $\ell = \bar{\ell}^2 / \tau + \bar{\zeta}
  + \lambda$ in Lemma 5.8 fails jointly on `WithLp 2 (ℝ × ℝ)` for both the quadratic regularizer
  ($\lambda = 1$, constant positive loss $\mathcal{L}_0 \equiv 1$) and the log-sum-exp coupling
  ($\lambda = 0$, $\mathcal{L}_0(\theta) = e^\theta$, $\mathcal{L}_1(\theta) = e^{-\theta}$),
  whereas all four block-wise bounds in `Papers.arxiv_2609_12599.LseSmoothness` hold with the
  exact constant $\ell$.

## Source correspondence

Anchored to `SIMS.tex`:

* Section 5.4 & Appendix A.5, Lemma 5.8 (lines 1401–1403, 2426–2428):
  `jointHLambdaTau`, `jointGradHLambdaTau`, `jointSmoothnessParamH`,
  `hasFDerivAt_jointHLambdaTau`, `isZetaSmooth_jointHLambdaTau`,
  `isZetaSmooth_jointHLambdaTau_two_mul`, `not_isZetaSmooth_jointHLambdaTau_counterexample`,
  `not_isZetaSmooth_jointHLambdaTau_zero_lam_counterexample`.

## Formalization notes

1. **Section 5.4, Lemma 5.8 (`SIMS.tex:1401-1403, 2426-2428`)**: The
   statement claims that $h_{\lambda,\tau}(\theta, \theta')$ is $\ell$-smooth *jointly* in
   $(\theta, \theta')$ with $\ell = \bar{\ell}^2 / \tau + \bar{\zeta} + \lambda$. Jointly on
   `WithLp 2 (E × E)`, the quadratic regularizer $\frac{\lambda}{2}\|\theta - \theta'\|^2$ has
   Lipschitz gradient constant $2\lambda$ (`not_isZetaSmooth_jointHLambdaTau_counterexample`) and
   the difference $\phi_i(\theta, \theta') = \tilde{\mathcal{L}}_i(\theta') -
   \tilde{\mathcal{L}}_i(\theta)$ is $\sqrt{2}\ell_i$-Lipschitz jointly, contributing
   $2\bar{\ell}^2 / \tau$ (`not_isZetaSmooth_jointHLambdaTau_zero_lam_counterexample`). The sharp
   joint smoothness constant is $2\bar{\ell}^2 / \tau + \bar{\zeta} + 2\lambda \le 2\ell$
   (`isZetaSmooth_jointHLambdaTau`), while each partial gradient is $\ell$-Lipschitz in each block
   separately (`LseSmoothness`).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2609_12599

section JointDefinitions

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

/-- Joint saddle function $h_{\lambda,\tau}(\theta, \theta')$ viewed on the Euclidean product
Hilbert space `WithLp 2 (E × E)`. -/
def jointHLambdaTau (lam τ : ℝ) (Ltilde : ι → E → ℝ) (p : WithLp 2 (E × E)) : ℝ :=
  hLambdaTau lam τ Ltilde p.ofLp.1 p.ofLp.2

/-- Definitional equality for `jointHLambdaTau`. -/
theorem jointHLambdaTau_def (lam τ : ℝ) (Ltilde : ι → E → ℝ) (p : WithLp 2 (E × E)) :
    jointHLambdaTau lam τ Ltilde p = hLambdaTau lam τ Ltilde p.ofLp.1 p.ofLp.2 := rfl

/-- Evaluation of `jointHLambdaTau`. -/
@[simp, grind =] theorem jointHLambdaTau_apply (lam τ : ℝ) (Ltilde : ι → E → ℝ)
    (p : WithLp 2 (E × E)) :
    jointHLambdaTau lam τ Ltilde p = hLambdaTau lam τ Ltilde p.ofLp.1 p.ofLp.2 := rfl

/-- Joint gradient $(\nabla_\theta h_{\lambda,\tau}(\theta, \theta'),
\nabla_{\theta'} h_{\lambda,\tau}(\theta, \theta'))$ on `WithLp 2 (E × E)`. -/
def jointGradHLambdaTau [InnerProductSpace ℝ E] (lam τ : ℝ) (Ltilde : ι → E → ℝ)
    (gL : ι → E → E) (p : WithLp 2 (E × E)) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (gradThetaH lam τ Ltilde gL p.ofLp.1 p.ofLp.2,
    gradThetaPrimeH lam τ Ltilde gL p.ofLp.1 p.ofLp.2)

/-- Definitional equality for `jointGradHLambdaTau`. -/
theorem jointGradHLambdaTau_def [InnerProductSpace ℝ E] (lam τ : ℝ) (Ltilde : ι → E → ℝ)
    (gL : ι → E → E) (p : WithLp 2 (E × E)) :
    jointGradHLambdaTau lam τ Ltilde gL p =
      WithLp.toLp 2 (gradThetaH lam τ Ltilde gL p.ofLp.1 p.ofLp.2,
        gradThetaPrimeH lam τ Ltilde gL p.ofLp.1 p.ofLp.2) := rfl

/-- Evaluation of `jointGradHLambdaTau`. -/
@[simp, grind =] theorem jointGradHLambdaTau_apply [InnerProductSpace ℝ E] (lam τ : ℝ)
    (Ltilde : ι → E → ℝ) (gL : ι → E → E) (p : WithLp 2 (E × E)) :
    jointGradHLambdaTau lam τ Ltilde gL p =
      WithLp.toLp 2 (gradThetaH lam τ Ltilde gL p.ofLp.1 p.ofLp.2,
        gradThetaPrimeH lam τ Ltilde gL p.ofLp.1 p.ofLp.2) := rfl

/-- Sharp joint smoothness constant $2 \bar{\ell}^2 / \tau + \bar{\zeta} + 2 \lambda$ of
$h_{\lambda,\tau}$ on `WithLp 2 (E × E)`. -/
def jointSmoothnessParamH [Nonempty ι] (lam τ : ℝ) (ℓ ζ : ι → ℝ) : ℝ :=
  2 * maxParam ℓ ^ 2 / τ + maxParam ζ + 2 * lam

/-- Definitional equality for `jointSmoothnessParamH`. -/
theorem jointSmoothnessParamH_def [Nonempty ι] (lam τ : ℝ) (ℓ ζ : ι → ℝ) :
    jointSmoothnessParamH lam τ ℓ ζ = 2 * maxParam ℓ ^ 2 / τ + maxParam ζ + 2 * lam := rfl

/-- Upper bound `jointSmoothnessParamH lam τ ℓ ζ ≤ 2 * smoothnessParamH lam τ ℓ ζ` when
`0 ≤ maxParam ζ`. -/
theorem jointSmoothnessParamH_le_two_mul [Nonempty ι] {lam τ : ℝ} {ℓ ζ : ι → ℝ}
    (hζ : ∀ i : ι, 0 ≤ ζ i) :
    jointSmoothnessParamH lam τ ℓ ζ ≤ 2 * smoothnessParamH lam τ ℓ ζ := by
  have hζ0 : 0 ≤ maxParam ζ := maxParam_nonneg hζ
  rw [jointSmoothnessParamH_def, smoothnessParamH_def]
  have hdiv : 2 * (maxParam ℓ ^ 2 / τ) = 2 * maxParam ℓ ^ 2 / τ := by ring
  linarith

end JointDefinitions

section JointSmoothnessProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [InnerProductSpace ℝ E] in
private lemma norm_fst_add_norm_snd_le_sqrt_two_mul (p : WithLp 2 (E × E)) :
    ‖p.ofLp.1‖ + ‖p.ofLp.2‖ ≤ Real.sqrt 2 * ‖p‖ := by
  have hsq : (‖p.ofLp.1‖ + ‖p.ofLp.2‖) ^ 2 ≤ (Real.sqrt 2 * ‖p‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, WithLp.prod_norm_sq_eq_of_L2]
    change (‖p.ofLp.1‖ + ‖p.ofLp.2‖) ^ 2 ≤ 2 * (‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2)
    nlinarith [sq_nonneg (‖p.ofLp.1‖ - ‖p.ofLp.2‖)]
  have h1 : 0 ≤ ‖p.ofLp.1‖ + ‖p.ofLp.2‖ := by positivity
  have h2 : 0 ≤ Real.sqrt 2 * ‖p‖ := by positivity
  nlinarith

omit [InnerProductSpace ℝ E] in
private lemma isEllLipschitz_diff_prod {ℓ : ℝ} {f : E → ℝ} (hℓ : IsEllLipschitz ℓ f) :
    IsEllLipschitz (Real.sqrt 2 * ℓ) (fun p : WithLp 2 (E × E) ↦ f p.ofLp.2 - f p.ofLp.1) := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg 2) hℓ.nonneg, fun p₁ p₂ ↦ ?_⟩
  have htri : |(f p₁.ofLp.2 - f p₁.ofLp.1) - (f p₂.ofLp.2 - f p₂.ofLp.1)| ≤
      |f p₁.ofLp.2 - f p₂.ofLp.2| + |f p₁.ofLp.1 - f p₂.ofLp.1| := by
    rw [show (f p₁.ofLp.2 - f p₁.ofLp.1) - (f p₂.ofLp.2 - f p₂.ofLp.1) =
        (f p₁.ofLp.2 - f p₂.ofLp.2) - (f p₁.ofLp.1 - f p₂.ofLp.1) by ring]
    exact abs_sub _ _
  have h1 := hℓ.abs_sub_le p₁.ofLp.2 p₂.ofLp.2
  have h2 := hℓ.abs_sub_le p₁.ofLp.1 p₂.ofLp.1
  have hprod : ‖p₁.ofLp.1 - p₂.ofLp.1‖ + ‖p₁.ofLp.2 - p₂.ofLp.2‖ ≤ Real.sqrt 2 * ‖p₁ - p₂‖ :=
    norm_fst_add_norm_snd_le_sqrt_two_mul (p₁ - p₂)
  have hmul : ℓ * (‖p₁.ofLp.1 - p₂.ofLp.1‖ + ‖p₁.ofLp.2 - p₂.ofLp.2‖) ≤
      ℓ * (Real.sqrt 2 * ‖p₁ - p₂‖) :=
    mul_le_mul_of_nonneg_left hprod hℓ.nonneg
  change |(f p₁.ofLp.2 - f p₁.ofLp.1) - (f p₂.ofLp.2 - f p₂.ofLp.1)| ≤
    Real.sqrt 2 * ℓ * ‖p₁ - p₂‖
  linarith

private lemma hasFDerivAt_diff_prod {f : E → ℝ} {g₁ g₂ : E} {p : WithLp 2 (E × E)}
    (hd₁ : HasFDerivAt f (innerSL ℝ g₁) p.ofLp.1)
    (hd₂ : HasFDerivAt f (innerSL ℝ g₂) p.ofLp.2) :
    HasFDerivAt (fun q : WithLp 2 (E × E) ↦ f q.ofLp.2 - f q.ofLp.1)
      (innerSL ℝ (WithLp.toLp 2 (-g₁, g₂))) p := by
  have hfst : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ q.ofLp.1)
      ((ContinuousLinearMap.fst ℝ E E).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap) p :=
    ((ContinuousLinearMap.fst ℝ E E).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ q.ofLp.2)
      ((ContinuousLinearMap.snd ℝ E E).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap) p :=
    ((ContinuousLinearMap.snd ℝ E E).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap).hasFDerivAt
  refine ((hd₂.comp p hsnd).sub (hd₁.comp p hfst)).congr_fderiv ?_
  ext v
  change ⟪g₂, v.ofLp.2⟫ - ⟪g₁, v.ofLp.1⟫ =
    ⟪WithLp.toLp 2 (-g₁, g₂), v⟫
  rw [WithLp.prod_inner_apply]
  change ⟪g₂, v.ofLp.2⟫ - ⟪g₁, v.ofLp.1⟫ = ⟪-g₁, v.ofLp.1⟫ + ⟪g₂, v.ofLp.2⟫
  rw [inner_neg_left]
  ring

private lemma isZetaSmooth_diff_prod {ζ : ℝ} {f : E → ℝ} {gf : E → E}
    (hζ : IsZetaSmooth ζ f gf) :
    IsZetaSmooth ζ (fun p : WithLp 2 (E × E) ↦ f p.ofLp.2 - f p.ofLp.1)
      (fun p : WithLp 2 (E × E) ↦ WithLp.toLp 2 (-gf p.ofLp.1, gf p.ofLp.2)) := by
  refine ⟨hζ.nonneg,
    fun p ↦ hasFDerivAt_diff_prod (hζ.hasFDerivAt p.ofLp.1) (hζ.hasFDerivAt p.ofLp.2),
    fun p₁ p₂ ↦ ?_⟩
  have hsq : ‖WithLp.toLp 2 (-gf p₁.ofLp.1, gf p₁.ofLp.2) -
      WithLp.toLp 2 (-gf p₂.ofLp.1, gf p₂.ofLp.2)‖ ^ 2 ≤
      (ζ * ‖p₁ - p₂‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change ‖-gf p₁.ofLp.1 - -gf p₂.ofLp.1‖ ^ 2 + ‖gf p₁.ofLp.2 - gf p₂.ofLp.2‖ ^ 2 ≤
      ζ ^ 2 * (‖p₁.ofLp.1 - p₂.ofLp.1‖ ^ 2 + ‖p₁.ofLp.2 - p₂.ofLp.2‖ ^ 2)
    rw [neg_sub_neg, norm_sub_rev]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hζ.lipschitz p₁.ofLp.1 p₂.ofLp.1) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hζ.lipschitz p₁.ofLp.2 p₂.ofLp.2) 2
    rw [mul_pow] at h1 h2
    linarith
  have h0 : 0 ≤ ζ * ‖p₁ - p₂‖ := mul_nonneg hζ.nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (-gf p₁.ofLp.1, gf p₁.ofLp.2) -
    WithLp.toLp 2 (-gf p₂.ofLp.1, gf p₂.ofLp.2))]

private lemma hasFDerivAt_quad_prod (lam : ℝ) (p : WithLp 2 (E × E)) :
    HasFDerivAt (fun q : WithLp 2 (E × E) ↦ (lam / 2) * ‖q.ofLp.1 - q.ofLp.2‖ ^ 2)
      (innerSL ℝ (WithLp.toLp 2
        (lam • (p.ofLp.1 - p.ofLp.2), lam • (p.ofLp.2 - p.ofLp.1)))) p := by
  set D : WithLp 2 (E × E) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap
  have hD : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ q.ofLp.1 - q.ofLp.2) D p := D.hasFDerivAt
  have hsq : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ ‖q.ofLp.1 - q.ofLp.2‖ ^ 2)
      ((2 • innerSL ℝ (p.ofLp.1 - p.ofLp.2)).comp D) p :=
    HasFDerivAt.comp (g := fun x : E ↦ ‖x‖ ^ 2) p
      (hasStrictFDerivAt_norm_sq (p.ofLp.1 - p.ofLp.2)).hasFDerivAt hD
  refine (hsq.const_mul (lam / 2)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, WithLp.prod_inner_apply, real_inner_smul_left, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  change (lam / 2) * (2 * ⟪p.ofLp.1 - p.ofLp.2, v.ofLp.1 - v.ofLp.2⟫) =
    lam * ⟪p.ofLp.1 - p.ofLp.2, v.ofLp.1⟫ + lam * ⟪p.ofLp.2 - p.ofLp.1, v.ofLp.2⟫
  simp only [inner_sub_left, inner_sub_right]
  ring

private lemma norm_quad_grad_prod_sub_le {lam : ℝ} (hlam : 0 ≤ lam) (p₁ p₂ : WithLp 2 (E × E)) :
    ‖WithLp.toLp 2 (lam • (p₁.ofLp.1 - p₁.ofLp.2), lam • (p₁.ofLp.2 - p₁.ofLp.1)) -
      WithLp.toLp 2 (lam • (p₂.ofLp.1 - p₂.ofLp.2), lam • (p₂.ofLp.2 - p₂.ofLp.1))‖ ≤
        (2 * lam) * ‖p₁ - p₂‖ := by
  have hsq : ‖WithLp.toLp 2 (lam • (p₁.ofLp.1 - p₁.ofLp.2), lam • (p₁.ofLp.2 - p₁.ofLp.1)) -
      WithLp.toLp 2 (lam • (p₂.ofLp.1 - p₂.ofLp.2), lam • (p₂.ofLp.2 - p₂.ofLp.1))‖ ^ 2 ≤
        ((2 * lam) * ‖p₁ - p₂‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change ‖lam • (p₁.ofLp.1 - p₁.ofLp.2) - lam • (p₂.ofLp.1 - p₂.ofLp.2)‖ ^ 2 +
        ‖lam • (p₁.ofLp.2 - p₁.ofLp.1) - lam • (p₂.ofLp.2 - p₂.ofLp.1)‖ ^ 2 ≤
      (2 * lam) ^ 2 * (‖p₁.ofLp.1 - p₂.ofLp.1‖ ^ 2 + ‖p₁.ofLp.2 - p₂.ofLp.2‖ ^ 2)
    have hrew1 : lam • (p₁.ofLp.1 - p₁.ofLp.2) - lam • (p₂.ofLp.1 - p₂.ofLp.2) =
        lam • ((p₁.ofLp.1 - p₂.ofLp.1) - (p₁.ofLp.2 - p₂.ofLp.2)) := by
      simp only [smul_sub]; abel
    have hrew2 : lam • (p₁.ofLp.2 - p₁.ofLp.1) - lam • (p₂.ofLp.2 - p₂.ofLp.1) =
        -(lam • ((p₁.ofLp.1 - p₂.ofLp.1) - (p₁.ofLp.2 - p₂.ofLp.2))) := by
      simp only [smul_sub]; abel
    rw [hrew1, hrew2, norm_neg, norm_smul, Real.norm_of_nonneg hlam, mul_pow]
    have htri := norm_sub_le (p₁.ofLp.1 - p₂.ofLp.1) (p₁.ofLp.2 - p₂.ofLp.2)
    have htri_sq : ‖(p₁.ofLp.1 - p₂.ofLp.1) - (p₁.ofLp.2 - p₂.ofLp.2)‖ ^ 2 ≤
        2 * (‖p₁.ofLp.1 - p₂.ofLp.1‖ ^ 2 + ‖p₁.ofLp.2 - p₂.ofLp.2‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖p₁.ofLp.1 - p₂.ofLp.1‖ - ‖p₁.ofLp.2 - p₂.ofLp.2‖)]
    nlinarith [sq_nonneg lam]
  have h0 : 0 ≤ (2 * lam) * ‖p₁ - p₂‖ := by positivity
  nlinarith [norm_nonneg
    (WithLp.toLp 2 (lam • (p₁.ofLp.1 - p₁.ofLp.2), lam • (p₁.ofLp.2 - p₁.ofLp.1)) -
      WithLp.toLp 2 (lam • (p₂.ofLp.1 - p₂.ofLp.2), lam • (p₂.ofLp.2 - p₂.ofLp.1)))]

omit [Nonempty ι] in
private lemma gMuGrad_diff_prod_eq {τ : ℝ} {Ltilde : ι → E → ℝ} {gL : ι → E → E}
    (p : WithLp 2 (E × E)) :
    gMuGrad τ (fun i (q : WithLp 2 (E × E)) ↦ Ltilde i q.ofLp.2 - Ltilde i q.ofLp.1)
      (fun i (q : WithLp 2 (E × E)) ↦ WithLp.toLp 2 (-gL i q.ofLp.1, gL i q.ofLp.2)) p =
    WithLp.toLp 2 (-∑ i : ι, aggWeight τ Ltilde i p.ofLp.1 p.ofLp.2 • gL i p.ofLp.1,
      ∑ i : ι, aggWeight τ Ltilde i p.ofLp.1 p.ofLp.2 • gL i p.ofLp.2) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [lseWeight_def, aggWeight_def, smul_neg, Prod.fst_sum, Finset.sum_neg_distrib]
  · simp [lseWeight_def, aggWeight_def, Prod.snd_sum]

/-- Joint Fréchet derivative of $h_{\lambda,\tau}$ on the Euclidean product space
`WithLp 2 (E × E)`. -/
theorem hasFDerivAt_jointHLambdaTau {lam τ : ℝ} {Ltilde : ι → E → ℝ} {gL : ι → E → E}
    {p : WithLp 2 (E × E)} (hτ : τ ≠ 0)
    (hd₁ : ∀ i : ι, HasFDerivAt (Ltilde i) (innerSL ℝ (gL i p.ofLp.1)) p.ofLp.1)
    (hd₂ : ∀ i : ι, HasFDerivAt (Ltilde i) (innerSL ℝ (gL i p.ofLp.2)) p.ofLp.2) :
    HasFDerivAt (jointHLambdaTau lam τ Ltilde)
      (innerSL ℝ (jointGradHLambdaTau lam τ Ltilde gL p)) p := by
  have hg := hasFDerivAt_gMu
    (Ltilde := fun i (q : WithLp 2 (E × E)) ↦ Ltilde i q.ofLp.2 - Ltilde i q.ofLp.1)
    (gL := fun i q ↦ WithLp.toLp 2 (-gL i q.ofLp.1, gL i q.ofLp.2)) hτ
    (fun i ↦ hasFDerivAt_diff_prod (hd₁ i) (hd₂ i))
  have hq := hasFDerivAt_quad_prod lam p
  have hadd := hg.add hq
  have hfun : (gMu τ (fun i (r : WithLp 2 (E × E)) ↦ Ltilde i r.ofLp.2 - Ltilde i r.ofLp.1) +
        fun q : WithLp 2 (E × E) ↦ (lam / 2) * ‖q.ofLp.1 - q.ofLp.2‖ ^ 2) =
      jointHLambdaTau lam τ Ltilde := by
    ext q; rfl
  rw [hfun, gMuGrad_diff_prod_eq p] at hadd
  refine hadd.congr_fderiv ?_
  ext v
  simp only [add_apply, innerSL_apply_apply, jointGradHLambdaTau_def,
    gradThetaH_def, gradThetaPrimeH_def, WithLp.prod_inner_apply, inner_add_left]
  ring

/-- Sharp joint smoothness of $h_{\lambda,\tau}$ on `WithLp 2 (E × E)` (repaired Lemma 5.8):
under Assumptions 2 and 3, $h_{\lambda,\tau}$ is jointly
$(2 \bar{\ell}^2 / \tau + \bar{\zeta} + 2 \lambda)$-smooth on `WithLp 2 (E × E)`. -/
theorem isZetaSmooth_jointHLambdaTau {lam τ : ℝ} {ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) :
    IsZetaSmooth (jointSmoothnessParamH lam τ ℓ ζ)
      (jointHLambdaTau lam τ Ltilde) (jointGradHLambdaTau lam τ Ltilde gL) := by
  have hlse := lem_lse_smoothness (E := WithLp 2 (E × E)) (μ := τ)
    (ℓ := fun i ↦ Real.sqrt 2 * ℓ i) (ζ := ζ)
    (Ltilde := fun i (q : WithLp 2 (E × E)) ↦ Ltilde i q.ofLp.2 - Ltilde i q.ofLp.1)
    (gL := fun i q ↦ WithLp.toLp 2 (-gL i q.ofLp.1, gL i q.ofLp.2))
    hτ (fun i ↦ isEllLipschitz_diff_prod (hℓ i)) (fun i ↦ isZetaSmooth_diff_prod (hζ i))
  have hmax_le : maxParam (fun i : ι ↦ Real.sqrt 2 * ℓ i) ≤ Real.sqrt 2 * maxParam ℓ :=
    maxParam_le_iff.2 fun i ↦
      mul_le_mul_of_nonneg_left (le_maxParam ℓ i) (Real.sqrt_nonneg 2)
  have hmax_nonneg : 0 ≤ maxParam (fun i : ι ↦ Real.sqrt 2 * ℓ i) :=
    maxParam_nonneg fun i ↦ mul_nonneg (Real.sqrt_nonneg 2) (hℓ i).nonneg
  have hsq_le : maxParam (fun i : ι ↦ Real.sqrt 2 * ℓ i) ^ 2 ≤ 2 * maxParam ℓ ^ 2 := by
    calc
      maxParam (fun i : ι ↦ Real.sqrt 2 * ℓ i) ^ 2 ≤ (Real.sqrt 2 * maxParam ℓ) ^ 2 :=
        pow_le_pow_left₀ hmax_nonneg hmax_le 2
      _ = 2 * maxParam ℓ ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hζ0 : 0 ≤ maxParam ζ := maxParam_nonneg fun i ↦ (hζ i).nonneg
  refine ⟨by rw [jointSmoothnessParamH_def]; positivity,
    fun p ↦ hasFDerivAt_jointHLambdaTau hτ.ne'
      (fun i ↦ (hζ i).hasFDerivAt p.ofLp.1) (fun i ↦ (hζ i).hasFDerivAt p.ofLp.2),
    fun p₁ p₂ ↦ ?_⟩
  have hsplit : jointGradHLambdaTau lam τ Ltilde gL p₁ -
      jointGradHLambdaTau lam τ Ltilde gL p₂ =
      (gMuGrad τ (fun i (q : WithLp 2 (E × E)) ↦ Ltilde i q.ofLp.2 - Ltilde i q.ofLp.1)
        (fun i q ↦ WithLp.toLp 2 (-gL i q.ofLp.1, gL i q.ofLp.2)) p₁ -
      gMuGrad τ (fun i (q : WithLp 2 (E × E)) ↦ Ltilde i q.ofLp.2 - Ltilde i q.ofLp.1)
        (fun i q ↦ WithLp.toLp 2 (-gL i q.ofLp.1, gL i q.ofLp.2)) p₂) +
      (WithLp.toLp 2 (lam • (p₁.ofLp.1 - p₁.ofLp.2), lam • (p₁.ofLp.2 - p₁.ofLp.1)) -
        WithLp.toLp 2 (lam • (p₂.ofLp.1 - p₂.ofLp.2), lam • (p₂.ofLp.2 - p₂.ofLp.1))) := by
    rw [gMuGrad_diff_prod_eq p₁, gMuGrad_diff_prod_eq p₂]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp only [jointGradHLambdaTau_def, gradThetaH_def, WithLp.ofLp_sub, WithLp.ofLp_add,
        Prod.fst_sub, Prod.fst_add]
      abel
    · simp only [jointGradHLambdaTau_def, gradThetaPrimeH_def, WithLp.ofLp_sub, WithLp.ofLp_add,
        Prod.snd_sub, Prod.snd_add]
      abel
  have htri := hsplit ▸ norm_add_le
    (gMuGrad τ (fun i (q : WithLp 2 (E × E)) ↦ Ltilde i q.ofLp.2 - Ltilde i q.ofLp.1)
      (fun i q ↦ WithLp.toLp 2 (-gL i q.ofLp.1, gL i q.ofLp.2)) p₁ -
      gMuGrad τ (fun i (q : WithLp 2 (E × E)) ↦ Ltilde i q.ofLp.2 - Ltilde i q.ofLp.1)
        (fun i q ↦ WithLp.toLp 2 (-gL i q.ofLp.1, gL i q.ofLp.2)) p₂)
    (WithLp.toLp 2 (lam • (p₁.ofLp.1 - p₁.ofLp.2), lam • (p₁.ofLp.2 - p₁.ofLp.1)) -
      WithLp.toLp 2 (lam • (p₂.ofLp.1 - p₂.ofLp.2), lam • (p₂.ofLp.2 - p₂.ofLp.1)))
  have h1 := hlse.lipschitz p₁ p₂
  have h2 := norm_quad_grad_prod_sub_le hlam p₁ p₂
  have hdiv : maxParam (fun i : ι ↦ Real.sqrt 2 * ℓ i) ^ 2 / τ ≤ 2 * maxParam ℓ ^ 2 / τ :=
    div_le_div_of_nonneg_right hsq_le hτ.le
  rw [jointSmoothnessParamH_def]
  nlinarith [norm_nonneg (p₁ - p₂)]

/-- Simplified $2 \ell$-joint smoothness of $h_{\lambda,\tau}$ on `WithLp 2 (E × E)`. -/
theorem isZetaSmooth_jointHLambdaTau_two_mul {lam τ : ℝ} {ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) :
    IsZetaSmooth (2 * smoothnessParamH lam τ ℓ ζ)
      (jointHLambdaTau lam τ Ltilde) (jointGradHLambdaTau lam τ Ltilde gL) :=
  (isZetaSmooth_jointHLambdaTau hτ hlam hℓ hζ).mono
    (jointSmoothnessParamH_le_two_mul fun i ↦ (hζ i).nonneg)

end JointSmoothnessProof

section Lemma2Counterexamples

/-! ### Counterexamples to the literal joint constant $\ell$ in Lemma 5.8 -/

/-- Counterexample 1 to the literal joint constant $\ell = \bar{\ell}^2 / \tau + \bar{\zeta} +
\lambda$ in Lemma 5.8 (`SIMS.tex:1401-1403`): for $m = 1$, strictly positive
constant task loss $\mathcal{L}_0(\theta) = 1$ with $\psi = \ln$ ($\tilde{\mathcal{L}}_0 \equiv 0$,
$\mu_0 = \ell_0 = \zeta_0 = 0$), $\tau = 1 > 0$, and $\lambda = 1 > \bar{\mu}$, every standing
assumption of the paper holds and $\ell = 1$, yet the quadratic term
$\frac{1}{2}(\theta - \theta')^2$ has joint gradient Lipschitz constant $2 > 1$ on
`WithLp 2 (ℝ × ℝ)`. -/
theorem not_isZetaSmooth_jointHLambdaTau_counterexample :
    let L : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let Ltilde : Fin 1 → ℝ → ℝ := transformedLoss Real.log L
    let gL : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    let zeroP : Fin 1 → ℝ := fun _ ↦ 0
    (∀ i θ, 0 < L i θ) ∧
    (∀ i, IsMuWeaklyConvex (zeroP i) (Ltilde i)) ∧
    (∀ i, IsEllLipschitz (zeroP i) (Ltilde i)) ∧
    (∀ i, IsZetaSmooth (zeroP i) (Ltilde i) (gL i)) ∧
    maxParam zeroP < (1 : ℝ) ∧
    smoothnessParamH 1 1 zeroP zeroP = 1 ∧
    ¬ IsZetaSmooth (smoothnessParamH 1 1 zeroP zeroP)
        (jointHLambdaTau 1 1 Ltilde) (jointGradHLambdaTau 1 1 Ltilde gL) := by
  dsimp only
  have hLtilde : transformedLoss Real.log (fun (_ : Fin 1) (_ : ℝ) ↦ (1 : ℝ)) = fun _ _ ↦ 0 := by
    ext i θ; simp [transformedLoss_apply]
  have hmax : maxParam (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by
    rw [maxParam_def]; exact Finset.sup'_const Finset.univ_nonempty (0 : ℝ)
  have hsm : smoothnessParamH 1 1 (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) = 1 := by
    rw [smoothnessParamH_def, hmax]; norm_num
  refine ⟨fun _ _ ↦ zero_lt_one, ?_, ?_, ?_, by rw [hmax]; norm_num, hsm, ?_⟩
  · intro i; rw [hLtilde]; exact isMuWeaklyConvex_of_convexOn (convexOn_const (0 : ℝ) convex_univ)
  · intro i; rw [hLtilde]; exact ⟨le_rfl, fun _ _ ↦ by simp⟩
  · intro i; rw [hLtilde]
    exact ⟨le_rfl, fun θ ↦ by simpa using hasFDerivAt_const (0 : ℝ) θ, fun _ _ ↦ by simp⟩
  · rw [hsm, hLtilde]
    intro h
    have hlip := h.lipschitz
      (WithLp.toLp 2 ((1 : ℝ), (-1 : ℝ))) (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    rw [mul_pow, one_pow, one_mul, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2] at hsq
    simp only [jointGradHLambdaTau_def, gradThetaH_def, gradThetaPrimeH_def, smul_zero,
      Finset.sum_const_zero, neg_zero, zero_add, one_smul, sub_zero, Real.norm_eq_abs] at hsq
    norm_num at hsq

/-- Counterexample 2 to the literal joint constant $\ell = \bar{\ell}^2 / \tau + \bar{\zeta} +
\lambda$ in Lemma 5.8 (`SIMS.tex:1401-1403`) at $\lambda = 0$: for $m = 2$,
strictly positive losses $\mathcal{L}_0(\theta) = e^\theta$ and
$\mathcal{L}_1(\theta) = e^{-\theta}$ with $\psi = \ln$ ($\tilde{\mathcal{L}}_0(\theta) = \theta$,
$\tilde{\mathcal{L}}_1(\theta) = -\theta$, so $\ell_i = 1$, $\zeta_i = 0$, $\mu_i = 0$),
$\tau = 1$, and $\lambda = 0$, we have $\ell = 1$, yet the log-sum-exp coupling alone violates
$1$-smoothness jointly on `WithLp 2 (ℝ × ℝ)`. -/
theorem not_isZetaSmooth_jointHLambdaTau_zero_lam_counterexample :
    let L : Fin 2 → ℝ → ℝ := ![fun θ ↦ Real.exp θ, fun θ ↦ Real.exp (-θ)]
    let Ltilde : Fin 2 → ℝ → ℝ := transformedLoss Real.log L
    let gL : Fin 2 → ℝ → ℝ := ![fun _ ↦ (1 : ℝ), fun _ ↦ (-1 : ℝ)]
    let ellP : Fin 2 → ℝ := fun _ ↦ 1
    let zeroP : Fin 2 → ℝ := fun _ ↦ 0
    (∀ i θ, 0 < L i θ) ∧
    (∀ i, IsMuWeaklyConvex (zeroP i) (Ltilde i)) ∧
    (∀ i, IsEllLipschitz (ellP i) (Ltilde i)) ∧
    (∀ i, IsZetaSmooth (zeroP i) (Ltilde i) (gL i)) ∧
    smoothnessParamH 0 1 ellP zeroP = 1 ∧
    ¬ IsZetaSmooth (smoothnessParamH 0 1 ellP zeroP)
        (jointHLambdaTau 0 1 Ltilde) (jointGradHLambdaTau 0 1 Ltilde gL) := by
  dsimp only
  have hLtilde0 : ∀ θ : ℝ,
      transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)] 0 θ = θ := fun θ ↦ by
    simp [transformedLoss_apply]
  have hLtilde1 : ∀ θ : ℝ,
      transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)] 1 θ = -θ :=
    fun θ ↦ by simp [transformedLoss_apply]
  have hmax1 : maxParam (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
    rw [maxParam_def]; exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)
  have hmax0 : maxParam (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by
    rw [maxParam_def]; exact Finset.sup'_const Finset.univ_nonempty (0 : ℝ)
  have hsm : smoothnessParamH 0 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) = 1 := by
    rw [smoothnessParamH_def, hmax1, hmax0]; norm_num
  refine ⟨fun i θ ↦ by fin_cases i <;> exact Real.exp_pos _, ?_, ?_, ?_, hsm, ?_⟩
  · intro i; fin_cases i
    · refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp [transformedLoss_apply]
    · refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp [transformedLoss_apply]
  · intro i; fin_cases i
    · exact ⟨zero_le_one, fun θ₁ θ₂ ↦ by simp [transformedLoss_apply, Real.norm_eq_abs]⟩
    · refine ⟨zero_le_one, fun θ₁ θ₂ ↦ ?_⟩
      simp only [transformedLoss_apply, Real.norm_eq_abs, one_mul]
      change |Real.log (Real.exp (-θ₁)) - Real.log (Real.exp (-θ₂))| ≤ |θ₁ - θ₂|
      rw [Real.log_exp, Real.log_exp, show -θ₁ - -θ₂ = -(θ₁ - θ₂) by ring, abs_neg]
  · intro i; fin_cases i
    · refine ⟨le_rfl, fun θ ↦ ?_, fun _ _ ↦ by simp⟩
      change HasFDerivAt
        (transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)] 0)
        (innerSL ℝ (1 : ℝ)) θ
      have hf : transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)] 0 = id :=
        funext hLtilde0
      rw [hf]
      exact (hasDerivAt_id θ).hasFDerivAt.congr_fderiv (by ext; simp)
    · refine ⟨le_rfl, fun θ ↦ ?_, fun _ _ ↦ by simp⟩
      change HasFDerivAt
        (transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)] 1)
        (innerSL ℝ (-1 : ℝ)) θ
      have hf : transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)] 1 =
          fun x : ℝ ↦ -x := funext hLtilde1
      rw [hf]
      exact (hasDerivAt_id θ).neg.hasFDerivAt.congr_fderiv (by ext; simp)
  · rw [hsm]
    intro h
    set p₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 / 4 : ℝ), (-1 / 4 : ℝ))
    set p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))
    have hlip := h.lipschitz p₁ p₀
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    rw [mul_pow, one_pow, one_mul, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2] at hsq
    have hg0 : jointGradHLambdaTau 0 1
        (transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)])
        ![fun _ ↦ (1 : ℝ), fun _ ↦ (-1 : ℝ)] p₀ = 0 := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · simp [p₀, Fin.sum_univ_two]
      · simp [p₀, Fin.sum_univ_two]
    have hgt : gradThetaH 0 1
        (transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)])
        ![fun _ ↦ (1 : ℝ), fun _ ↦ (-1 : ℝ)] (1 / 4 : ℝ) (-1 / 4 : ℝ) =
        (Real.exp (1 / 2) - Real.exp (-1 / 2)) / (Real.exp (1 / 2) + Real.exp (-1 / 2)) := by
      simp only [gradThetaH_def, aggWeight_def, Fin.sum_univ_two, hLtilde0, hLtilde1,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, div_one, mul_one, mul_neg]
      have hnum : (-1 / 4 : ℝ) - 1 / 4 = -1 / 2 := by norm_num
      have hnum2 : -(-1 / 4 : ℝ) - -(1 / 4 : ℝ) = 1 / 2 := by norm_num
      rw [hnum, hnum2]
      ring
    have hgt' : gradThetaPrimeH 0 1
        (transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)])
        ![fun _ ↦ (1 : ℝ), fun _ ↦ (-1 : ℝ)] (1 / 4 : ℝ) (-1 / 4 : ℝ) =
        -((Real.exp (1 / 2) - Real.exp (-1 / 2)) / (Real.exp (1 / 2) + Real.exp (-1 / 2))) := by
      simp only [gradThetaPrimeH_def, aggWeight_def, Fin.sum_univ_two, hLtilde0, hLtilde1,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, div_one, mul_one, mul_neg]
      have hnum : (-1 / 4 : ℝ) - 1 / 4 = -1 / 2 := by norm_num
      have hnum2 : -(-1 / 4 : ℝ) - -(1 / 4 : ℝ) = 1 / 2 := by norm_num
      rw [hnum, hnum2]
      ring
    rw [hg0, sub_zero] at hsq
    change ‖gradThetaH 0 1
        (transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)])
        ![fun _ ↦ (1 : ℝ), fun _ ↦ (-1 : ℝ)] (1 / 4 : ℝ) (-1 / 4 : ℝ)‖ ^ 2 +
      ‖gradThetaPrimeH 0 1
        (transformedLoss Real.log ![fun x ↦ Real.exp x, fun x ↦ Real.exp (-x)])
        ![fun _ ↦ (1 : ℝ), fun _ ↦ (-1 : ℝ)] (1 / 4 : ℝ) (-1 / 4 : ℝ)‖ ^ 2 ≤
      ‖(1 / 4 : ℝ) - 0‖ ^ 2 + ‖(-1 / 4 : ℝ) - 0‖ ^ 2 at hsq
    rw [hgt, hgt', norm_neg] at hsq
    set t : ℝ := (Real.exp (1 / 2) - Real.exp (-1 / 2)) / (Real.exp (1 / 2) + Real.exp (-1 / 2))
    have hden_pos : 0 < Real.exp (1 / 2) + Real.exp (-1 / 2) := by positivity
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have he_half_sq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have he_prod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have ht_gt : (1 / 4 : ℝ) < t := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden_pos]
      have hmul := mul_lt_mul_of_pos_left he1 (by norm_num : (0 : ℝ) < 3)
      have haux : Real.exp (1 / 2) * (Real.exp (1 / 2) + Real.exp (-1 / 2)) <
          4 * (Real.exp (1 / 2) * (Real.exp (1 / 2) - Real.exp (-1 / 2))) := by
        nlinarith [he_half_sq, he_prod]
      have hpos := Real.exp_pos (1 / 2)
      nlinarith
    have ht_sq : (1 / 16 : ℝ) < t ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, sq_abs] at hsq
    norm_num at hsq
    linarith

end Lemma2Counterexamples

end Papers.arxiv_2609_12599

end
