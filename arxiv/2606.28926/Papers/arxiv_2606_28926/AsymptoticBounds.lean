module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28926.Defs
public import Papers.arxiv_2606_28926.IntegralMVT
public import Papers.arxiv_2606_28926.ScoreMoments

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral Cauchy–Schwarz, Differentiation Under the Integral Sign, and Integral-MVT MLE Bounds

Analytic, matrix-perturbation, and integral mean-value bounds for the Appendix proof of Theorem 1
in *A Theoretical Interpretation of In-Context Learning via Probabilistic Modeling* (Zhenyu Liu,
Huaze Tang, Shao-Lun Huang, `arXiv:2606.28926v1`):

1. Integral Cauchy–Schwarz inequalities and `Matrix.minSingularValue` Frobenius-norm bounds for
   matrix inversion and inverse sandwiches (`inv_neg_mul_mul_inv_neg`).
2. Automatic measurability of log-density partial derivatives and differentiation under the
   integral sign for $g(\alpha)$ ($C^3$-smoothness, $\nabla g(\underline{\alpha}_{\mathrm{true}})
   = 0$, $\nabla^2 g(\underline{\alpha}_{\mathrm{true}}) = -J$, $J \succeq 0$, third-derivative
   bounds, KL Taylor expansion, and Hessian Lipschitz continuity).
3. Multivariable integral-MVT MLE inversion, $O(1/n)$ mean-square consistency, trace formula for
   $D_{\mathrm{KL}}$, and automatic integrability of $D_{\mathrm{KL}}$ and $A_n^{-1} M_n A_n^{-1}$.

## Source correspondence

* Appendix, Eqs. `\label{eq:g_gradient_zero}`–`\label{eq:kld_taylor_trace}` (lines 421–467).

## Formalization notes

None. All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_28926

open Filter Matrix MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### Part 1: Elementary Integral Cauchy–Schwarz & Matrix Inverse Perturbation Bounds -/

private lemma abs_integral_le_half_weighted_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h f g : Ω → ℝ} {A B γ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hh : ∀ x, |h x| ≤ f x * g x) (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfA : ∫ x, f x ^ 2 ∂μ ≤ A) (hgB : ∫ x, g x ^ 2 ∂μ ≤ B) :
    |∫ x, h x ∂μ| ≤ (1 / 2 : ℝ) * (γ * A + γ⁻¹ * B) := by
  by_cases hh_int : Integrable h μ
  · have hmono := integral_mono hh_int.norm
      (((hf2.const_mul γ).add (hg2.const_mul γ⁻¹)).const_mul (1 / 2 : ℝ)) fun x ↦ by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        have h1 : Real.sqrt γ * (Real.sqrt γ)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hγ).ne'
        have h2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
        have h3 : (Real.sqrt γ)⁻¹ ^ 2 = γ⁻¹ := by rw [inv_pow, h2]
        have hexp : (Real.sqrt γ * f x - (Real.sqrt γ)⁻¹ * g x) ^ 2 =
            γ * f x ^ 2 - 2 * (f x * g x) + γ⁻¹ * g x ^ 2 := by
          rw [sub_sq, mul_pow, mul_pow, h2, h3]; linear_combination -2 * f x * g x * h1
        linarith [sq_nonneg (Real.sqrt γ * f x - (Real.sqrt γ)⁻¹ * g x), hh x]
    simp_rw [Real.norm_eq_abs, Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (hf2.const_mul γ) (hg2.const_mul γ⁻¹),
      integral_const_mul, integral_const_mul] at hmono
    linarith [abs_integral_le_integral_abs (f := h) (μ := μ),
      mul_le_mul_of_nonneg_left hfA hγ.le, mul_le_mul_of_nonneg_left hgB (inv_nonneg.mpr hγ.le)]
  · rw [integral_undef hh_int, abs_zero]; positivity

private lemma le_zero_of_forall_pos_mul {c M : ℝ} (hM : 0 ≤ M) (h : ∀ γ > 0, c ≤ γ * M) :
    c ≤ 0 := by
  by_contra hlt; push Not at hlt
  have h1 := h (c / (2 * (M + 1))) (div_pos hlt (by linarith))
  have h2 : c / (2 * (M + 1)) * M < c := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (M + 1))]; nlinarith
  linarith

/-- Elementary Cauchy–Schwarz integral inequality: if $|h(x)| \le f(x) g(x)$ pointwise,
$\int f(x)^2\,\mathrm{d}\mu \le A$, and $\int g(x)^2\,\mathrm{d}\mu \le B$ with $A, B \ge 0$, then
$|\int h(x)\,\mathrm{d}\mu| \le \sqrt{A}\sqrt{B}$. -/
theorem abs_integral_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h f g : Ω → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : ∀ x, |h x| ≤ f x * g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfA : ∫ x, f x ^ 2 ∂μ ≤ A) (hgB : ∫ x, g x ^ 2 ∂μ ≤ B) :
    |∫ x, h x ∂μ| ≤ Real.sqrt A * Real.sqrt B := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · rw [Real.sqrt_zero, zero_mul]
    exact le_zero_of_forall_pos_mul (by positivity : 0 ≤ (1 / 2 : ℝ) * B) fun γ hγ ↦ by
      have hb := abs_integral_le_half_weighted_add hA hB (inv_pos.mpr hγ) hh hf2 hg2 hfA hgB
      rw [mul_zero, zero_add, inv_inv] at hb; linarith
  · rcases eq_or_lt_of_le hB with rfl | hB_pos
    · rw [Real.sqrt_zero, mul_zero]
      exact le_zero_of_forall_pos_mul (by positivity : 0 ≤ (1 / 2 : ℝ) * A) fun γ hγ ↦ by
        have hb := abs_integral_le_half_weighted_add hA hB hγ hh hf2 hg2 hfA hgB
        rw [mul_zero, add_zero] at hb; linarith
    · have hb := abs_integral_le_half_weighted_add hA hB
        (div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)) hh hf2 hg2 hfA hgB
      have h1 : Real.sqrt B / Real.sqrt A * A = Real.sqrt A * Real.sqrt B := by
        field_simp [(Real.sqrt_pos.mpr hA_pos).ne']; rw [Real.sq_sqrt hA]
      have h2 : (Real.sqrt B / Real.sqrt A)⁻¹ * B = Real.sqrt A * Real.sqrt B := by
        rw [inv_div]; field_simp [(Real.sqrt_pos.mpr hB_pos).ne']; rw [Real.sq_sqrt hB]
      rw [h1, h2] at hb; linarith

/-- Elementary Cauchy–Schwarz integral inequality for non-negative functions $f, g$. -/
theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfA : ∫ x, f x ^ 2 ∂μ ≤ A) (hgB : ∫ x, g x ^ 2 ∂μ ≤ B) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt A * Real.sqrt B :=
  (le_abs_self _).trans (abs_integral_le_sqrt_mul_sqrt hA hB
    (fun x ↦ by rw [abs_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]) hf2 hg2 hfA hgB)

/-- Submultiplicativity of the Frobenius norm: $\|A B\|_{\mathrm{F}} \le \|A\|_{\mathrm{F}}
\|B\|_{\mathrm{F}}$. -/
theorem frobeniusNorm_mul_le {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B))]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_frobeniusNorm, mul_pow, sq_frobeniusNorm, sq_frobeniusNorm]
  calc ∑ j : Fin K, ∑ k : Fin K, ((A * B) j k) ^ 2
      ≤ ∑ j : Fin K, ∑ k : Fin K, (∑ m, (A j m) ^ 2) * (∑ m, (B m k) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
          change ((fun m ↦ A j m) ⬝ᵥ (fun m ↦ B m k)) ^ 2 ≤ _
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_vecNorm_mul_vecNorm _ _)
            2).trans_eq (by rw [mul_pow, sq_vecNorm, sq_vecNorm])
    _ = (∑ j : Fin K, ∑ m : Fin K, (A j m) ^ 2) * (∑ m : Fin K, ∑ k : Fin K, (B m k) ^ 2) := by
        rw [Finset.sum_mul, Finset.sum_comm (f := fun m k ↦ (B m k) ^ 2)]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm

/-- Matrix inverse perturbation identity: $H_1^{-1} - H_0^{-1} = H_1^{-1} (H_0 - H_1) H_0^{-1}$. -/
theorem inv_sub_inv_eq_inv_mul_sub_mul_inv {K : ℕ} {H₁ H₀ : Matrix (Fin K) (Fin K) ℝ}
    (h₁ : IsUnit H₁.det) (h₀ : IsUnit H₀.det) :
    H₁⁻¹ - H₀⁻¹ = H₁⁻¹ * (H₀ - H₁) * H₀⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv H₀ h₀, Matrix.mul_one, Matrix.nonsing_inv_mul H₁ h₁, Matrix.one_mul]

/-- The nonsingular inverse commutes with matrix negation: $(-A)^{-1} = -A^{-1}$. -/
theorem inv_neg_matrix {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Matrix.inv_eq_right_inv
      (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv A h])
  · have hneg : ¬IsUnit (-A).det := fun hu ↦
      h ((IsUnit.mul_iff.mp (by rwa [Matrix.det_neg] at hu)).2)
    rw [Matrix.nonsing_inv_apply_not_isUnit (-A) hneg,
      Matrix.nonsing_inv_apply_not_isUnit A h, neg_zero]

/-- Negating the outer matrices in an inverse sandwich leaves the product invariant:
$(-A)^{-1} Q (-A)^{-1} = A^{-1} Q A^{-1}$. -/
theorem inv_neg_mul_mul_inv_neg {K : ℕ} (A Q : Matrix (Fin K) (Fin K) ℝ) :
    (-A)⁻¹ * Q * (-A)⁻¹ = A⁻¹ * Q * A⁻¹ := by simp [inv_neg_matrix]

/-- Frobenius-norm Lipschitz bound for matrix inversion:
$\|H_1^{-1} - H_0^{-1}\|_{\mathrm{F}} \le c_2^{-2} \|H_1 - H_0\|_{\mathrm{F}}$. -/
theorem frobeniusNorm_inv_sub_inv_le_of_le_minSingularValue {K : ℕ}
    {H₁ H₀ : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (h₁ : c₂ ≤ Matrix.minSingularValue H₁) (h₀ : c₂ ≤ Matrix.minSingularValue H₀) :
    frobeniusNorm (H₁⁻¹ - H₀⁻¹) ≤ (1 / c₂ ^ 2) * frobeniusNorm (H₁ - H₀) := by
  rw [inv_sub_inv_eq_inv_mul_sub_mul_inv (isUnit_det_of_le_minSingularValue hc₂ h₁)
    (isUnit_det_of_le_minSingularValue hc₂ h₀)]
  exact ((frobeniusNorm_mul_inv_le_of_le_minSingularValue hc₂ h₀ _).trans
    (mul_le_mul_of_nonneg_left (frobeniusNorm_inv_mul_le_of_le_minSingularValue hc₂ h₁ _)
      (inv_nonneg.mpr hc₂.le))).trans_eq (by rw [← neg_sub H₁ H₀, frobeniusNorm_neg]; ring)

/-- Frobenius-norm perturbation bound for inverse-sandwiched matrices
$H_1^{-1} Q_1 H_1^{-1} - H_0^{-1} Q_0 H_0^{-1}$. -/
theorem frobeniusNorm_inv_mul_inv_sub_le_of_le_minSingularValue {K : ℕ}
    {H₁ H₀ Q₁ Q₀ : Matrix (Fin K) (Fin K) ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (h₁ : c₂ ≤ Matrix.minSingularValue H₁) (h₀ : c₂ ≤ Matrix.minSingularValue H₀) :
    frobeniusNorm (H₁⁻¹ * Q₁ * H₁⁻¹ - H₀⁻¹ * Q₀ * H₀⁻¹) ≤
      (1 / c₂ ^ 2) * frobeniusNorm (Q₁ - Q₀) +
        (2 * frobeniusNorm Q₀ / c₂ ^ 3) * frobeniusNorm (H₁ - H₀) := by
  have hInv := frobeniusNorm_inv_sub_inv_le_of_le_minSingularValue hc₂ h₁ h₀
  have hT1 : frobeniusNorm (H₁⁻¹ * (Q₁ - Q₀) * H₁⁻¹) ≤ (1 / c₂ ^ 2) * frobeniusNorm (Q₁ - Q₀) :=
    ((frobeniusNorm_mul_inv_le_of_le_minSingularValue hc₂ h₁ _).trans
      (mul_le_mul_of_nonneg_left (frobeniusNorm_inv_mul_le_of_le_minSingularValue hc₂ h₁ _)
        (inv_nonneg.mpr hc₂.le))).trans_eq (by ring)
  have hT2 : frobeniusNorm ((H₁⁻¹ - H₀⁻¹) * Q₀ * H₁⁻¹) ≤
      (frobeniusNorm Q₀ / c₂ ^ 3) * frobeniusNorm (H₁ - H₀) :=
    ((frobeniusNorm_mul_inv_le_of_le_minSingularValue hc₂ h₁ _).trans
      (mul_le_mul_of_nonneg_left ((frobeniusNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hInv (frobeniusNorm_nonneg Q₀)))
        (inv_nonneg.mpr hc₂.le))).trans_eq (by ring)
  have hT3 : frobeniusNorm (H₀⁻¹ * Q₀ * (H₁⁻¹ - H₀⁻¹)) ≤
      (frobeniusNorm Q₀ / c₂ ^ 3) * frobeniusNorm (H₁ - H₀) :=
    ((frobeniusNorm_mul_le _ _).trans
      (mul_le_mul (frobeniusNorm_inv_mul_le_of_le_minSingularValue hc₂ h₀ Q₀) hInv
        (frobeniusNorm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hc₂.le) (frobeniusNorm_nonneg _)))).trans_eq (by ring)
  rw [show H₁⁻¹ * Q₁ * H₁⁻¹ - H₀⁻¹ * Q₀ * H₀⁻¹ = H₁⁻¹ * (Q₁ - Q₀) * H₁⁻¹ +
      ((H₁⁻¹ - H₀⁻¹) * Q₀ * H₁⁻¹ + H₀⁻¹ * Q₀ * (H₁⁻¹ - H₀⁻¹)) by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
  have h2 : (frobeniusNorm Q₀ / c₂ ^ 3) * frobeniusNorm (H₁ - H₀) +
      (frobeniusNorm Q₀ / c₂ ^ 3) * frobeniusNorm (H₁ - H₀) =
      (2 * frobeniusNorm Q₀ / c₂ ^ 3) * frobeniusNorm (H₁ - H₀) := by ring
  linarith [frobeniusNorm_add_le (H₁⁻¹ * (Q₁ - Q₀) * H₁⁻¹)
    ((H₁⁻¹ - H₀⁻¹) * Q₀ * H₁⁻¹ + H₀⁻¹ * Q₀ * (H₁⁻¹ - H₀⁻¹)),
    frobeniusNorm_add_le ((H₁⁻¹ - H₀⁻¹) * Q₀ * H₁⁻¹) (H₀⁻¹ * Q₀ * (H₁⁻¹ - H₀⁻¹))]

/-- If a positive-semidefinite $K \times K$ matrix $J$ satisfies $J \preceq c_1 I$ with $c_1 \ge 0$,
then $\|J\|_{\mathrm{F}} \le \sqrt{K} c_1$. -/
theorem frobeniusNorm_le_sqrt_card_mul_of_posSemidef_sub {K : ℕ}
    {J : Matrix (Fin K) (Fin K) ℝ} {c₁ : ℝ} (hJ : J.PosSemidef)
    (hJ_ub : (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - J).PosSemidef) (hc₁ : 0 ≤ c₁) :
    frobeniusNorm J ≤ Real.sqrt (K : ℝ) * c₁ := by
  have hSymm : J.IsSymm := by simpa using hJ.isHermitian
  refine (pow_le_pow_iff_left₀ (frobeniusNorm_nonneg J)
    (mul_nonneg (Real.sqrt_nonneg _) hc₁) two_ne_zero).mp ?_
  rw [sq_frobeniusNorm_eq_trace_transpose_mul, hSymm.eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg K)]
  exact (trace_mul_le_card_mul_sq_of_posSemidef_sub hJ hJ_ub hJ hJ_ub hc₁).2


/-! ### Part 2: Measurability & Differentiation Under the Integral Sign for `expectedLogDensity` -/

/-- Every $C^3$ function on an open set $\mathcal{A}$ is Fréchet differentiable at every point
of $\mathcal{A}$. -/
theorem diffAt_of_contDiffOn {K : ℕ} {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜)
    {φ : (Fin K → ℝ) → ℝ} (hφ : ContDiffOn ℝ (3 : ℕ∞ω) φ 𝒜) {β : Fin K → ℝ} (hβ : β ∈ 𝒜) :
    DifferentiableAt ℝ φ β :=
  (hφ.differentiableOn (by decide)).differentiableAt (hOpen.mem_nhds hβ)

/-- Each first partial derivative of a $C^3$ function on an open set $\mathcal{A}$ is Fréchet
differentiable at every point of $\mathcal{A}$. -/
theorem diffAt_partialDeriv_of_contDiffOn {K : ℕ} {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜)
    {φ : (Fin K → ℝ) → ℝ} (hφ : ContDiffOn ℝ (3 : ℕ∞ω) φ 𝒜) (j : Fin K)
    {β : Fin K → ℝ} (hβ : β ∈ 𝒜) : DifferentiableAt ℝ (partialDeriv j φ) β :=
  ((contDiffOn_partialDeriv (n := (2 : ℕ∞ω)) j hOpen hφ).differentiableOn
    (by decide)).differentiableAt (hOpen.mem_nhds hβ)

/-- Each second partial derivative of a $C^3$ function on an open set $\mathcal{A}$ is Fréchet
differentiable at every point of $\mathcal{A}$. -/
theorem diffAt_partialDeriv2_of_contDiffOn {K : ℕ} {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜)
    {φ : (Fin K → ℝ) → ℝ} (hφ : ContDiffOn ℝ (3 : ℕ∞ω) φ 𝒜) (j k : Fin K)
    {β : Fin K → ℝ} (hβ : β ∈ 𝒜) : DifferentiableAt ℝ (partialDeriv k (partialDeriv j φ)) β :=
  ((contDiffOn_partialDeriv (n := (1 : ℕ∞ω)) k hOpen
    (contDiffOn_partialDeriv (n := (2 : ℕ∞ω)) j hOpen hφ)).differentiableOn
      (by decide)).differentiableAt (hOpen.mem_nhds hβ)

private lemma contAt_partialDeriv3_of_contDiffOn {K : ℕ} {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜)
    {φ : (Fin K → ℝ) → ℝ} (hφ : ContDiffOn ℝ (3 : ℕ∞ω) φ 𝒜) (j k l : Fin K)
    {β : Fin K → ℝ} (hβ : β ∈ 𝒜) : ContinuousAt (partialDeriv3 j k l φ) β :=
  (contDiffOn_partialDeriv (n := (0 : ℕ∞ω)) l hOpen (contDiffOn_partialDeriv (n := (1 : ℕ∞ω)) k
    hOpen (contDiffOn_partialDeriv (n := (2 : ℕ∞ω)) j hOpen hφ))).continuousOn.continuousAt
      (hOpen.mem_nhds hβ)

private lemma measurable_partialDeriv_of_differentiableAt {K : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜) {F : (Fin K → ℝ) → 𝒴 → ℝ}
    (hMeas : ∀ β ∈ 𝒜, Measurable (fun y ↦ F β y))
    (hDiff : ∀ β ∈ 𝒜, ∀ y : 𝒴, DifferentiableAt ℝ (fun α' ↦ F α' y) β)
    {α : Fin K → ℝ} (hα : α ∈ 𝒜) (k : Fin K) :
    Measurable (fun y ↦ partialDeriv k (fun α' ↦ F α' y) α) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOpen α hα
  let δ : ℕ → ℝ := fun m ↦ r / (2 * ((m : ℝ) + 1))
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  have hδ_mem : ∀ m : ℕ, Function.update α k (α k + δ m) ∈ 𝒜 := fun m ↦ hball <| by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]; intro i
    by_cases hik : i = k
    · subst hik; simp only [Pi.sub_apply, Function.update_self, add_sub_cancel_left,
        Real.norm_eq_abs, abs_of_pos (hδ_pos m)]
      exact div_lt_self hr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    · simp [Function.update_of_ne hik, hr]
  have hδ_tendsto : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨by
    have h1 := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
    simpa [δ, div_eq_mul_inv] using h1.const_mul r, Eventually.of_forall hδ_pos⟩
  refine measurable_of_tendsto_metrizable
    (f := fun m y ↦ (F (Function.update α k (α k + δ m)) y - F α y) / δ m)
    (fun m ↦ ((hMeas _ (hδ_mem m)).sub (hMeas α hα)).div_const (δ m)) (tendsto_pi_nhds.mpr fun y ↦
      ((hasDerivAt_update_of_differentiableAt k (hDiff α hα y)).tendsto_slope_zero_right.comp
        hδ_tendsto).congr fun m ↦ by simp [Function.update_eq_self, div_eq_inv_mul])

private lemma contDiffOn_succ_of_hasFDerivAt {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {n : ℕ} {f : E' → F'} {L : E' → E' →L[ℝ] F'} {s : Set E'} (hs : IsOpen s)
    (hf : ∀ x ∈ s, HasFDerivAt f (L x) x) (hL : ContDiffOn ℝ (n : ℕ∞ω) L s) :
    ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) f s := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hs.uniqueDiffOn]
  exact ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
    hL.congr fun x hx ↦ by rw [fderivWithin_of_isOpen hs hx, (hf x hx).fderiv]⟩

private lemma hasFDerivAt_integral_of_bound {K : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    {μ : Measure 𝒴} {𝒜 : Set (Fin K → ℝ)} (hOpen : IsOpen 𝒜)
    {F : (Fin K → ℝ) → 𝒴 → ℝ} {α₀ : Fin K → ℝ} (hα₀ : α₀ ∈ 𝒜)
    (hMeas : ∀ α ∈ 𝒜, Measurable (fun y ↦ F α y)) (hInt₀ : Integrable (fun y ↦ F α₀ y) μ)
    (hDiff : ∀ α ∈ 𝒜, ∀ y : 𝒴, DifferentiableAt ℝ (fun β ↦ F β y) α)
    (hIntD : ∀ k : Fin K, Integrable (fun y ↦ partialDeriv k (fun β ↦ F β y) α₀) μ)
    {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball α₀ δ ⊆ 𝒜) {bound : 𝒴 → ℝ}
    (hbound_int : Integrable bound μ)
    (hbound : ∀ y : 𝒴, ∀ α ∈ Metric.ball α₀ δ,
      ∑ k : Fin K, |partialDeriv k (fun β ↦ F β y) α| ≤ bound y) :
    HasFDerivAt (fun α ↦ ∫ y, F α y ∂μ)
      (∑ k : Fin K, (∫ y, partialDeriv k (fun β ↦ F β y) α₀ ∂μ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) α₀ := by
  let proj : Fin K → (Fin K → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  let F' : (Fin K → ℝ) → 𝒴 → (Fin K → ℝ) →L[ℝ] ℝ :=
    fun α y ↦ ∑ k : Fin K, partialDeriv k (fun β ↦ F β y) α • proj k
  have hF'_int : ∫ y, F' α₀ y ∂μ =
      ∑ k : Fin K, (∫ y, partialDeriv k (fun β ↦ F β y) α₀ ∂μ) • proj k :=
    (integral_finsetSum Finset.univ fun k _ ↦ (hIntD k).smul_const _).trans
      (Finset.sum_congr rfl fun k _ ↦ integral_smul_const _ _)
  simpa only [hF'_int] using hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F')
    (ball_mem_nhds α₀ hδ)
    (Filter.Eventually.mono (hOpen.mem_nhds hα₀) fun α hα ↦ (hMeas α hα).aestronglyMeasurable)
    hInt₀ (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (hIntD k).aestronglyMeasurable.smul_const (proj k))
    (ae_of_all _ fun y α hα ↦ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [one_mul]; exact norm_le_pi_norm v k))).trans (hbound y α hα))
    hbound_int (ae_of_all _ fun y α hα ↦ (hDiff α (hball hα) y).hasFDerivAt.congr_fderiv <| by
      ext v; rw [fderiv_apply_eq_grad_dotProduct (hDiff α (hball hα) y) v]
      simp [F', proj, dotProduct, mul_comm])

private lemma vecL1Norm_sub_le_of_mem_ball {K : ℕ} {αTrue α₀ α : Fin K → ℝ} {δ : ℝ}
    (hα : α ∈ Metric.ball α₀ δ) :
    vecL1Norm (α - αTrue) ≤ vecL1Norm (α₀ - αTrue) + (K : ℝ) * δ := by
  have hdist : ‖α - α₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hα
  have hstep : vecL1Norm (α - α₀) ≤ (K : ℝ) * δ := by
    rw [vecL1Norm_def]
    exact (Finset.sum_le_sum fun k _ ↦ (norm_le_pi_norm (α - α₀) k).trans hdist.le).trans_eq
      (by simp)
  rw [show α - αTrue = (α - α₀) + (α₀ - αTrue) by abel]
  linarith [vecL1Norm_add_le (α - α₀) (α₀ - αTrue)]

/-- Composition of a measurable map landing inside an open set `s` with a function continuous on
`s` is measurable. -/
theorem measurable_comp_of_continuousOn_open {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {s : Set (Fin K → ℝ)} (hs : IsOpen s) {f : (Fin K → ℝ) → ℝ} (hf : ContinuousOn f s)
    {g : Ω → Fin K → ℝ} (hg : Measurable g) (hmem : ∀ u, g u ∈ s) :
    Measurable (fun u ↦ f (g u)) :=
  measurable_of_isOpen fun U hU ↦ by
    rw [show (fun u ↦ f (g u)) ⁻¹' U = g ⁻¹' (s ∩ f ⁻¹' U) by ext u; simp [hmem u]]
    exact hg (hf.isOpen_inter_preimage hs hU).measurableSet

namespace ConditionalDensityFamily

variable {K : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]

section Measurability

variable (P : ConditionalDensityFamily K 𝒳 𝒴) (hOpen : IsOpen P.paramDomain) (x : 𝒳)
  (hSmooth : ∀ y : 𝒴, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' x y) P.paramDomain)

include hOpen hSmooth

/-- Automatic measurability of each coordinate of the score function on open $\mathcal{A}$. -/
theorem measurable_score {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) (k : Fin K) :
    Measurable (fun y ↦ P.score α x y k) := by
  simp_rw [score_apply]
  exact measurable_partialDeriv_of_differentiableAt hOpen (fun β hβ ↦ P.measurable_logDensity hβ x)
    (fun β hβ y ↦ diffAt_of_contDiffOn hOpen (hSmooth y) hβ) hα k

/-- Automatic measurability of each entry of the log-density Hessian on open $\mathcal{A}$. -/
theorem measurable_logDensityHessian {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) (j k : Fin K) :
    Measurable (fun y ↦ P.logDensityHessian α x y j k) := by
  simp_rw [logDensityHessian_apply]
  exact measurable_partialDeriv_of_differentiableAt hOpen
    (fun β hβ ↦ by simpa only [score_apply] using P.measurable_score hOpen x hSmooth hβ j)
    (fun β hβ y ↦ diffAt_partialDeriv_of_contDiffOn hOpen (hSmooth y) j hβ) hα k

/-- Automatic measurability of every third partial derivative of the log-density. -/
theorem measurable_partialDeriv3_logDensity {α : Fin K → ℝ} (hα : α ∈ P.paramDomain)
    (j k l : Fin K) :
    Measurable (fun y ↦ partialDeriv3 j k l (fun α' ↦ P.logDensity α' x y) α) := by
  simp_rw [partialDeriv3_def]
  exact measurable_partialDeriv_of_differentiableAt hOpen
    (fun β hβ ↦ by
      simpa only [logDensityHessian_apply] using
        P.measurable_logDensityHessian hOpen x hSmooth hβ j k)
    (fun β hβ y ↦ diffAt_partialDeriv2_of_contDiffOn hOpen (hSmooth y) j k hβ) hα l

end Measurability

section QuerySmooth

variable (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
  (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
  {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
  {xQ : 𝒳} {x : Fin n → 𝒳} {c₃ : ℝ} (hThird : P.HasBoundedThirdPartialDeriv xQ x c₃)
  (hSmoothQ : ∀ y : 𝒴, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' xQ y) P.paramDomain)

include hOpen hConv hαTrue hThird hSmoothQ

private lemma abs_logDensityHessian_le_of_third {α : Fin K → ℝ} (hα : α ∈ P.paramDomain)
    (y : 𝒴) (j k : Fin K) :
    |P.logDensityHessian α xQ y j k| ≤
      |P.logDensityHessian αTrue xQ y j k| + c₃ * vecL1Norm (α - αTrue) := by
  obtain ⟨_, h3Q, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  have hseg : ∀ ξ, MemLineSegment αTrue α ξ → ξ ∈ P.paramDomain :=
    fun ξ hξ ↦ mem_of_memLineSegment hConv hαTrue hα hξ
  have hdiff := abs_hessian_sub_le_of_segment (φ := fun α' ↦ P.logDensity α' xQ y) j k
    (fun ξ hξ ↦ diffAt_partialDeriv2_of_contDiffOn hOpen (hSmoothQ y) j k (hseg ξ hξ))
    (fun ξ hξ l ↦ h3Q ξ (hseg ξ hξ) y j k l)
  simp_rw [hessian_apply, ← logDensityHessian_apply] at hdiff
  linarith [abs_sub_abs_le_abs_sub (P.logDensityHessian α xQ y j k)
    (P.logDensityHessian αTrue xQ y j k)]

private lemma abs_score_le_of_third {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) (y : 𝒴) (j : Fin K) :
    |P.score α xQ y j| ≤ |P.score αTrue xQ y j| +
      ∑ k : Fin K, (|P.logDensityHessian αTrue xQ y j k| + c₃ * vecL1Norm (α - αTrue)) *
        |(α - αTrue) k| := by
  obtain ⟨hc₃, _, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  have hseg : ∀ ξ, MemLineSegment αTrue α ξ → ξ ∈ P.paramDomain :=
    fun ξ hξ ↦ mem_of_memLineSegment hConv hαTrue hα hξ
  obtain ⟨ξ, hξ, hmv⟩ := exists_memLineSegment_sub_eq_grad_dotProduct_of_segment
    (φ := partialDeriv j (fun α' ↦ P.logDensity α' xQ y)) (α₀ := αTrue) (α₁ := α)
    (fun ζ hζ ↦ diffAt_partialDeriv_of_contDiffOn hOpen (hSmoothQ y) j (hseg ζ hζ))
  have hsub : |P.score α xQ y j - P.score αTrue xQ y j| ≤
      ∑ k : Fin K, (|P.logDensityHessian αTrue xQ y j k| + c₃ * vecL1Norm (α - αTrue)) *
        |(α - αTrue) k| := by
    rw [score_apply, score_apply, hmv, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, grad_apply, ← logDensityHessian_apply]
    have hH := P.abs_logDensityHessian_le_of_third hOpen hConv hαTrue hThird hSmoothQ
      (hseg ξ hξ) y j k
    have hL1 := mul_le_mul_of_nonneg_left (vecL1Norm_sub_le_of_memLineSegment hξ) hc₃
    exact mul_le_mul_of_nonneg_right (hH.trans (by linarith)) (abs_nonneg _)
  linarith [abs_sub_abs_le_abs_sub (P.score α xQ y j) (P.score αTrue xQ y j)]

/-- Integrability of the log-density Hessian at every $\alpha \in \mathcal{A}$ under
$P_{Y|X}^{(\underline{\alpha}_{\mathrm{true}})}(\cdot \mid x_{\mathrm{Q}})$. -/
theorem integrable_logDensityHessian_of_mem
    (hHessQ_int : ∀ j k : Fin K,
      Integrable (fun y ↦ P.logDensityHessian αTrue xQ y j k) (P.condMeasure αTrue xQ))
    {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) (j k : Fin K) :
    Integrable (fun y ↦ P.logDensityHessian α xQ y j k) (P.condMeasure αTrue xQ) := by
  have := P.isProbabilityMeasure_condMeasure hαTrue xQ
  exact ((hHessQ_int j k).abs.add (integrable_const (c₃ * vecL1Norm (α - αTrue)))).mono'
    (P.measurable_logDensityHessian hOpen xQ hSmoothQ hα j k).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs, Pi.add_apply] using
      P.abs_logDensityHessian_le_of_third hOpen hConv hαTrue hThird hSmoothQ hα y j k)

/-- Integrability of the score at every $\alpha \in \mathcal{A}$ under
$P_{Y|X}^{(\underline{\alpha}_{\mathrm{true}})}(\cdot \mid x_{\mathrm{Q}})$. -/
theorem integrable_score_of_mem (hReg : P.HasZeroMeanScore)
    (hHessQ_int : ∀ j k : Fin K,
      Integrable (fun y ↦ P.logDensityHessian αTrue xQ y j k) (P.condMeasure αTrue xQ))
    {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) (j : Fin K) :
    Integrable (fun y ↦ P.score α xQ y j) (P.condMeasure αTrue xQ) := by
  have := P.isProbabilityMeasure_condMeasure hαTrue xQ
  exact ((((hasZeroMeanScore_iff P).mp hReg xQ αTrue hαTrue j).1.abs).add
    (integrable_finsetSum Finset.univ fun k _ ↦
      ((hHessQ_int j k).abs.add (integrable_const _)).mul_const _)).mono'
    (P.measurable_score hOpen xQ hSmoothQ hα j).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simpa only [Real.norm_eq_abs, Pi.add_apply] using
        P.abs_score_le_of_third hOpen hConv hαTrue hThird hSmoothQ hα y j)

private lemma hasFDerivAt_integral_score (hReg : P.HasZeroMeanScore)
    (hHessQ_int : ∀ j k : Fin K,
      Integrable (fun y ↦ P.logDensityHessian αTrue xQ y j k) (P.condMeasure αTrue xQ))
    {α₀ : Fin K → ℝ} (hα₀ : α₀ ∈ P.paramDomain) (j : Fin K) :
    HasFDerivAt (fun α ↦ ∫ y, P.score α xQ y j ∂(P.condMeasure αTrue xQ))
      (∑ k : Fin K, (∫ y, P.logDensityHessian α₀ xQ y j k ∂(P.condMeasure αTrue xQ)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k) α₀ := by
  have := P.isProbabilityMeasure_condMeasure hαTrue xQ
  obtain ⟨hc₃, _, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen α₀ hα₀
  simp_rw [score_apply, logDensityHessian_apply]
  exact hasFDerivAt_integral_of_bound hOpen hα₀
    (fun α hα ↦ by simpa only [score_apply] using P.measurable_score hOpen xQ hSmoothQ hα j)
    (by simpa only [score_apply] using
      P.integrable_score_of_mem hOpen hConv hαTrue hThird hSmoothQ hReg hHessQ_int hα₀ j)
    (fun α hα y ↦ diffAt_partialDeriv_of_contDiffOn hOpen (hSmoothQ y) j hα)
    (fun k ↦ by simpa only [logDensityHessian_apply] using
      P.integrable_logDensityHessian_of_mem hOpen hConv hαTrue hThird hSmoothQ hHessQ_int hα₀ j k)
    hδ hball (integrable_finsetSum Finset.univ fun k _ ↦
      (hHessQ_int j k).abs.add (integrable_const (c₃ * (vecL1Norm (α₀ - αTrue) + (K : ℝ) * δ))))
    fun y α hα ↦ Finset.sum_le_sum fun k _ ↦ by
      rw [← logDensityHessian_apply]
      exact (P.abs_logDensityHessian_le_of_third hOpen hConv hαTrue hThird hSmoothQ
        (hball hα) y j k).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (vecL1Norm_sub_le_of_mem_ball (αTrue := αTrue) hα) hc₃) _)

private lemma hasFDerivAt_integral_logDensityHessian
    (hHessQ_int : ∀ j k : Fin K,
      Integrable (fun y ↦ P.logDensityHessian αTrue xQ y j k) (P.condMeasure αTrue xQ))
    {α₀ : Fin K → ℝ} (hα₀ : α₀ ∈ P.paramDomain) (j k : Fin K) :
    HasFDerivAt (fun α ↦ ∫ y, P.logDensityHessian α xQ y j k ∂(P.condMeasure αTrue xQ))
      (∑ l : Fin K, (∫ y, partialDeriv3 j k l (fun β ↦ P.logDensity β xQ y) α₀
        ∂(P.condMeasure αTrue xQ)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l) α₀ := by
  have := P.isProbabilityMeasure_condMeasure hαTrue xQ
  obtain ⟨_, h3Q, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen α₀ hα₀
  simp_rw [logDensityHessian_apply, partialDeriv3_def]
  exact hasFDerivAt_integral_of_bound hOpen hα₀
    (fun α hα ↦ by simpa only [logDensityHessian_apply] using
      P.measurable_logDensityHessian hOpen xQ hSmoothQ hα j k)
    (by simpa only [logDensityHessian_apply] using
      P.integrable_logDensityHessian_of_mem hOpen hConv hαTrue hThird hSmoothQ hHessQ_int hα₀ j k)
    (fun α hα y ↦ diffAt_partialDeriv2_of_contDiffOn hOpen (hSmoothQ y) j k hα)
    (fun l ↦ (integrable_const c₃).mono' (by simpa only [partialDeriv3_def] using
      (P.measurable_partialDeriv3_logDensity hOpen xQ hSmoothQ hα₀ j k l).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        simpa only [Real.norm_eq_abs, partialDeriv3_def] using h3Q α₀ hα₀ y j k l))
    hδ hball (integrable_const ((K : ℝ) * c₃)) fun y α hα ↦
      (Finset.sum_le_sum fun l _ ↦ by
        simpa only [partialDeriv3_def] using h3Q α (hball hα) y j k l).trans_eq (by simp)

omit hConv in
private lemma continuousOn_integral_partialDeriv3 (j k l : Fin K) :
    ContinuousOn (fun α ↦ ∫ y, partialDeriv3 j k l (fun β ↦ P.logDensity β xQ y) α
      ∂(P.condMeasure αTrue xQ)) P.paramDomain := by
  have := P.isProbabilityMeasure_condMeasure hαTrue xQ
  obtain ⟨_, h3Q, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  intro α₀ hα₀
  exact (continuousAt_of_dominated
    (Filter.Eventually.mono (hOpen.mem_nhds hα₀) fun α hα ↦
      (P.measurable_partialDeriv3_logDensity hOpen xQ hSmoothQ hα j k l).aestronglyMeasurable)
    (Filter.Eventually.mono (hOpen.mem_nhds hα₀) fun α hα ↦ ae_of_all _ fun y ↦ by
      simpa only [Real.norm_eq_abs] using h3Q α hα y j k l)
    (integrable_const c₃)
    (ae_of_all _ fun y ↦
      contAt_partialDeriv3_of_contDiffOn hOpen (hSmoothQ y) j k l hα₀)).continuousWithinAt

variable (hReg : P.HasZeroMeanScore)
  (hTrue_int : Integrable (fun y ↦ P.logDensity αTrue xQ y) (P.condMeasure αTrue xQ))
  (hHessQ_int : ∀ j k : Fin K,
    Integrable (fun y ↦ P.logDensityHessian αTrue xQ y j k) (P.condMeasure αTrue xQ))

include hReg hTrue_int hHessQ_int

/-- Integrability of the log-density at every $\alpha \in \mathcal{A}$ under
$P_{Y|X}^{(\underline{\alpha}_{\mathrm{true}})}(\cdot \mid x_{\mathrm{Q}})$. -/
theorem integrable_logDensity_of_mem {α : Fin K → ℝ} (hα : α ∈ P.paramDomain) :
    Integrable (fun y ↦ P.logDensity α xQ y) (P.condMeasure αTrue xQ) := by
  have := P.isProbabilityMeasure_condMeasure hαTrue xQ
  obtain ⟨hc₃, _, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  let v := α - αTrue
  refine ((hTrue_int.abs.add (integrable_finsetSum Finset.univ fun k _ ↦
    (((hasZeroMeanScore_iff P).mp hReg xQ αTrue hαTrue k).1.abs).mul_const |v k|)).add
    ((integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      ((hHessQ_int j k).abs.add (integrable_const (c₃ * vecL1Norm v))).mul_const
        (|v j| * |v k|)).const_mul (1 / 2 : ℝ))).mono'
    (P.measurable_logDensity hα xQ).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hseg : ∀ ξ, MemLineSegment αTrue α ξ → ξ ∈ P.paramDomain :=
    fun ξ hξ ↦ mem_of_memLineSegment hConv hαTrue hα hξ
  obtain ⟨ξ, hξ, hTaylor⟩ := exists_memLineSegment_taylor_second_order_of_segment
    (φ := fun α' ↦ P.logDensity α' xQ y) (α₀ := αTrue) (α₁ := α)
    (fun ζ hζ ↦ diffAt_of_contDiffOn hOpen (hSmoothQ y) (hseg ζ hζ))
    (fun ζ hζ j ↦ diffAt_partialDeriv_of_contDiffOn hOpen (hSmoothQ y) j (hseg ζ hζ))
  have hlin : |grad (fun α' ↦ P.logDensity α' xQ y) αTrue ⬝ᵥ v| ≤
      ∑ k : Fin K, |P.score αTrue xQ y k| * |v k| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul, grad_apply, ← score_apply])
  have hquad : |(1 / 2 : ℝ) * (v ⬝ᵥ (hessian (fun α' ↦ P.logDensity α' xQ y) ξ *ᵥ v))| ≤
      (1 / 2 : ℝ) * ∑ j : Fin K, ∑ k : Fin K,
        (|P.logDensityHessian αTrue xQ y j k| + c₃ * vecL1Norm v) * (|v j| * |v k|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show v ⬝ᵥ (hessian (fun α' ↦ P.logDensity α' xQ y) ξ *ᵥ v) =
        ∑ j : Fin K, ∑ k : Fin K, P.logDensityHessian ξ xQ y j k * (v j * v k) by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [hessian_apply, ← logDensityHessian_apply]; ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    rw [abs_mul, abs_mul]
    have hH := P.abs_logDensityHessian_le_of_third hOpen hConv hαTrue hThird hSmoothQ
      (hseg ξ hξ) y j k
    have hL1 := mul_le_mul_of_nonneg_left (vecL1Norm_sub_le_of_memLineSegment hξ) hc₃
    exact mul_le_mul_of_nonneg_right (hH.trans (by linarith))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [show P.logDensity α xQ y = P.logDensity αTrue xQ y +
      grad (fun α' ↦ P.logDensity α' xQ y) αTrue ⬝ᵥ v +
      (1 / 2 : ℝ) * (v ⬝ᵥ (hessian (fun α' ↦ P.logDensity α' xQ y) ξ *ᵥ v)) by
    dsimp [v]; linarith]
  linarith [abs_add_le (P.logDensity αTrue xQ y + grad (fun α' ↦ P.logDensity α' xQ y) αTrue ⬝ᵥ v)
    ((1 / 2 : ℝ) * (v ⬝ᵥ (hessian (fun α' ↦ P.logDensity α' xQ y) ξ *ᵥ v))),
    abs_add_le (P.logDensity αTrue xQ y) (grad (fun α' ↦ P.logDensity α' xQ y) αTrue ⬝ᵥ v)]

private lemma hasFDerivAt_expectedLogDensity {α₀ : Fin K → ℝ} (hα₀ : α₀ ∈ P.paramDomain) :
    HasFDerivAt (P.expectedLogDensity αTrue xQ)
      (∑ j : Fin K, (∫ y, P.score α₀ xQ y j ∂(P.condMeasure αTrue xQ)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j) α₀ := by
  have := P.isProbabilityMeasure_condMeasure hαTrue xQ
  obtain ⟨hc₃, _, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen α₀ hα₀
  let R : ℝ := vecL1Norm (α₀ - αTrue) + (K : ℝ) * δ
  have hR_nn : 0 ≤ R := add_nonneg (vecL1Norm_nonneg _) (by positivity)
  rw [show P.expectedLogDensity αTrue xQ =
      fun α ↦ ∫ y, P.logDensity α xQ y ∂(P.condMeasure αTrue xQ) from
    funext fun α ↦ P.expectedLogDensity_def αTrue xQ α]
  simpa only [score_apply] using hasFDerivAt_integral_of_bound hOpen hα₀
    (fun α hα ↦ P.measurable_logDensity hα xQ)
    (P.integrable_logDensity_of_mem hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int
      hα₀)
    (fun α hα y ↦ diffAt_of_contDiffOn hOpen (hSmoothQ y) hα)
    (fun j ↦ by simpa only [score_apply] using
      P.integrable_score_of_mem hOpen hConv hαTrue hThird hSmoothQ hReg hHessQ_int hα₀ j)
    hδ hball (integrable_finsetSum Finset.univ fun j _ ↦
      (((hasZeroMeanScore_iff P).mp hReg xQ αTrue hαTrue j).1.abs).add
        (integrable_finsetSum Finset.univ fun k _ ↦
          ((hHessQ_int j k).abs.add (integrable_const (c₃ * R))).mul_const R))
    fun y α hα ↦ Finset.sum_le_sum fun j _ ↦ by
      rw [← score_apply]
      have hL1 := vecL1Norm_sub_le_of_mem_ball (αTrue := αTrue) hα
      refine (P.abs_score_le_of_third hOpen hConv hαTrue hThird hSmoothQ (hball hα) y j).trans
        (add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _)
      have hk : |(α - αTrue) k| ≤ R :=
        (by rw [vecL1Norm_def]
            exact Finset.single_le_sum (fun m _ ↦ abs_nonneg ((α - αTrue) m))
              (Finset.mem_univ k) : |(α - αTrue) k| ≤ vecL1Norm (α - αTrue)).trans hL1
      exact mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hL1 hc₃) _) hk
        (abs_nonneg _) (add_nonneg (abs_nonneg _) (mul_nonneg hc₃ hR_nn))

/-- Automatic $C^3$-smoothness of the query expected log-density $g(\alpha)$ on $\mathcal{A}$. -/
theorem contDiffOn_expectedLogDensity_three :
    ContDiffOn ℝ 3 (P.expectedLogDensity αTrue xQ) P.paramDomain := by
  have h2 : ∀ j k, ContDiffOn ℝ (1 : ℕ∞ω) (fun α ↦
      ∫ y, P.logDensityHessian α xQ y j k ∂(P.condMeasure αTrue xQ)) P.paramDomain := fun j k ↦
    contDiffOn_succ_of_hasFDerivAt (n := 0) hOpen (fun α hα ↦
      P.hasFDerivAt_integral_logDensityHessian hOpen hConv hαTrue hThird hSmoothQ hHessQ_int hα j k)
      (ContDiffOn.sum fun l _ ↦ (contDiffOn_zero.mpr (P.continuousOn_integral_partialDeriv3
        hOpen hαTrue hThird hSmoothQ j k l)).smul contDiffOn_const)
  have h1 : ∀ j, ContDiffOn ℝ (2 : ℕ∞ω) (fun α ↦
      ∫ y, P.score α xQ y j ∂(P.condMeasure αTrue xQ)) P.paramDomain := fun j ↦
    contDiffOn_succ_of_hasFDerivAt (n := 1) hOpen (fun α hα ↦
      P.hasFDerivAt_integral_score hOpen hConv hαTrue hThird hSmoothQ hReg hHessQ_int hα j)
      (ContDiffOn.sum fun k _ ↦ (h2 j k).smul contDiffOn_const)
  exact contDiffOn_succ_of_hasFDerivAt (n := 2) hOpen (fun α hα ↦
    P.hasFDerivAt_expectedLogDensity hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int
      hα) (ContDiffOn.sum fun j _ ↦ (h1 j).smul contDiffOn_const)

private lemma partialDeriv_expectedLogDensity_eq {α : Fin K → ℝ} (hα : α ∈ P.paramDomain)
    (j : Fin K) : partialDeriv j (P.expectedLogDensity αTrue xQ) α =
      ∫ y, P.score α xQ y j ∂(P.condMeasure αTrue xQ) := by
  have hfd := P.hasFDerivAt_expectedLogDensity hOpen hConv hαTrue hThird hSmoothQ hReg
    hTrue_int hHessQ_int hα
  rw [partialDeriv_eq_fderiv_single j hfd.differentiableAt, hfd.fderiv]; simp [Pi.single_apply]

private lemma hessian_expectedLogDensity_eq {α : Fin K → ℝ} (hα : α ∈ P.paramDomain)
    (j k : Fin K) : hessian (P.expectedLogDensity αTrue xQ) α j k =
      ∫ y, P.logDensityHessian α xQ y j k ∂(P.condMeasure αTrue xQ) := by
  rw [hessian_apply, partialDeriv_congr_of_eventuallyEq k
    (Filter.Eventually.mono (hOpen.mem_nhds hα) fun β hβ ↦
      P.partialDeriv_expectedLogDensity_eq hOpen hConv hαTrue hThird hSmoothQ hReg
        hTrue_int hHessQ_int hβ j)]
  have hfd := P.hasFDerivAt_integral_score hOpen hConv hαTrue hThird hSmoothQ hReg hHessQ_int hα j
  rw [partialDeriv_eq_fderiv_single k hfd.differentiableAt, hfd.fderiv]; simp [Pi.single_apply]

/-- Automatic stationarity $\nabla g(\underline{\alpha}_{\mathrm{true}}) = 0$. -/
theorem grad_expectedLogDensity_eq_zero : grad (P.expectedLogDensity αTrue xQ) αTrue = 0 := by
  ext j
  rw [grad_apply, P.partialDeriv_expectedLogDensity_eq hOpen hConv hαTrue hThird hSmoothQ hReg
    hTrue_int hHessQ_int hαTrue j, ((hasZeroMeanScore_iff P).mp hReg xQ αTrue hαTrue j).2,
    Pi.zero_apply]

/-- Automatic Hessian–FIM identity $\nabla^2 g(\underline{\alpha}_{\mathrm{true}}) = -J$. -/
theorem hessian_expectedLogDensity_eq_neg_fim :
    hessian (P.expectedLogDensity αTrue xQ) αTrue = -P.fim αTrue xQ := by
  ext j k
  rw [P.hessian_expectedLogDensity_eq hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int
    hαTrue j k, Matrix.neg_apply, fim_apply, neg_neg]

/-- Uniform bound $|\partial^3_{jkl} g(\alpha)| \le c_3$ for all $\alpha \in \mathcal{A}$. -/
theorem abs_partialDeriv3_expectedLogDensity_le {α : Fin K → ℝ} (hα : α ∈ P.paramDomain)
    (j k l : Fin K) : |partialDeriv3 j k l (P.expectedLogDensity αTrue xQ) α| ≤ c₃ := by
  have := P.isProbabilityMeasure_condMeasure hαTrue xQ
  obtain ⟨_, h3Q, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  rw [show partialDeriv3 j k l (P.expectedLogDensity αTrue xQ) α =
      ∫ y, partialDeriv3 j k l (fun β ↦ P.logDensity β xQ y) α ∂(P.condMeasure αTrue xQ) by
    rw [partialDeriv3_def, partialDeriv_congr_of_eventuallyEq l
      (Filter.Eventually.mono (hOpen.mem_nhds hα) fun β hβ ↦ by
        simpa only [hessian_apply] using P.hessian_expectedLogDensity_eq hOpen hConv hαTrue hThird
          hSmoothQ hReg hTrue_int hHessQ_int hβ j k)]
    have hfd := P.hasFDerivAt_integral_logDensityHessian hOpen hConv hαTrue hThird hSmoothQ
      hHessQ_int hα j k
    rw [partialDeriv_eq_fderiv_single l hfd.differentiableAt, hfd.fderiv]; simp [Pi.single_apply]]
  have hInt3 : Integrable (fun y ↦ partialDeriv3 j k l (fun β ↦ P.logDensity β xQ y) α)
      (P.condMeasure αTrue xQ) := (integrable_const c₃).mono'
    (P.measurable_partialDeriv3_logDensity hOpen xQ hSmoothQ hα j k l).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using h3Q α hα y j k l)
  exact (abs_integral_le_integral_abs.trans
    (integral_mono hInt3.abs (integrable_const c₃) fun y ↦ h3Q α hα y j k l)).trans_eq (by simp)

/-- Automatic positive semidefiniteness of $J(\underline{\alpha}_{\mathrm{true}}; x_{\mathrm{Q}})$
via Gibbs' inequality and the second-derivative test. -/
theorem posSemidef_fim_of_expectedLogDensity : (P.fim αTrue xQ).PosSemidef := by
  have hg3 := P.contDiffOn_expectedLogDensity_three hOpen hConv hαTrue hThird hSmoothQ hReg
    hTrue_int hHessQ_int
  have hpsd := posSemidef_neg_hessian_of_isLocalMax hOpen hαTrue
    (Filter.Eventually.mono (hOpen.mem_nhds hαTrue) fun α hα ↦ by
      have hEst := P.integrable_logDensity_of_mem hOpen hConv hαTrue hThird hSmoothQ hReg
        hTrue_int hHessQ_int hα
      have hgibbs := P.integral_logDensity_sub_nonneg hαTrue hα xQ (hTrue_int.sub hEst)
      rw [integral_sub hTrue_int hEst] at hgibbs
      change P.expectedLogDensity αTrue xQ α ≤ P.expectedLogDensity αTrue xQ αTrue
      rw [expectedLogDensity_def, expectedLogDensity_def]; linarith)
    (fun α hα ↦ diffAt_of_contDiffOn hOpen hg3 hα)
    (fun α hα j ↦ diffAt_partialDeriv_of_contDiffOn hOpen hg3 j hα)
    (fun j k ↦ (diffAt_partialDeriv2_of_contDiffOn hOpen hg3 j k hαTrue).continuousAt)
    (isSymm_hessian_of_contDiffOn hOpen (hg3.of_le (by decide)) hαTrue)
  rwa [P.hessian_expectedLogDensity_eq_neg_fim hOpen hConv hαTrue hThird hSmoothQ hReg
    hTrue_int hHessQ_int, neg_neg] at hpsd

/-- Second-order Taylor expansion of the conditional KL divergence around
$\underline{\alpha}_{\mathrm{true}}$ from standing assumptions. -/
theorem exists_memLineSegment_condKLDiv_eq_neg_half_hessian_expectedLogDensity
    {αEst : Fin K → ℝ} (hαEst : αEst ∈ P.paramDomain) :
    ∃ ξ, MemLineSegment αTrue αEst ξ ∧ P.condKLDiv αTrue αEst xQ = -(1 / 2 : ℝ) *
      ((αEst - αTrue) ⬝ᵥ (hessian (P.expectedLogDensity αTrue xQ) ξ *ᵥ (αEst - αTrue))) := by
  have hg3 := P.contDiffOn_expectedLogDensity_three hOpen hConv hαTrue hThird hSmoothQ hReg
    hTrue_int hHessQ_int
  have hseg : ∀ ξ, MemLineSegment αTrue αEst ξ → ξ ∈ P.paramDomain :=
    fun ξ hξ ↦ mem_of_memLineSegment hConv hαTrue hαEst hξ
  obtain ⟨ξ, hξ, hTaylor⟩ := exists_memLineSegment_taylor_second_order_of_segment
    (φ := P.expectedLogDensity αTrue xQ) (α₀ := αTrue) (α₁ := αEst)
    (fun ζ hζ ↦ diffAt_of_contDiffOn hOpen hg3 (hseg ζ hζ))
    (fun ζ hζ j ↦ diffAt_partialDeriv_of_contDiffOn hOpen hg3 j (hseg ζ hζ))
  rw [P.grad_expectedLogDensity_eq_zero hOpen hConv hαTrue hThird hSmoothQ hReg
    hTrue_int hHessQ_int, zero_dotProduct, sub_zero] at hTaylor
  exact ⟨ξ, hξ, by rw [P.condKLDiv_eq_neg_sub_expectedLogDensity hαTrue hαEst xQ hTrue_int
    (P.integrable_logDensity_of_mem hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int
      hαEst), hTaylor, neg_mul]⟩

/-- Frobenius-norm Lipschitz bound between $-\nabla^2 g(\xi)$ and
$J(\underline{\alpha}_{\mathrm{true}}; x_{\mathrm{Q}})$. -/
theorem frobeniusNorm_neg_hessian_expectedLogDensity_sub_fim_le
    {αEst ξ : Fin K → ℝ} (hαEst : αEst ∈ P.paramDomain) (hξ : MemLineSegment αTrue αEst ξ) :
    frobeniusNorm (-hessian (P.expectedLogDensity αTrue xQ) ξ - P.fim αTrue xQ) ≤
      c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (αEst - αTrue) := by
  obtain ⟨hc₃, _, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  have hg3 := P.contDiffOn_expectedLogDensity_three hOpen hConv hαTrue hThird hSmoothQ hReg
    hTrue_int hHessQ_int
  rw [show -hessian (P.expectedLogDensity αTrue xQ) ξ - P.fim αTrue xQ =
      -(hessian (P.expectedLogDensity αTrue xQ) ξ - hessian (P.expectedLogDensity αTrue xQ) αTrue)
      by rw [P.hessian_expectedLogDensity_eq_neg_fim hOpen hConv hαTrue hThird hSmoothQ hReg
        hTrue_int hHessQ_int]; abel, frobeniusNorm_neg]
  have hseg : ∀ ζ, MemLineSegment αTrue ξ ζ → ζ ∈ P.paramDomain :=
    fun ζ hζ ↦ mem_of_memLineSegment hConv hαTrue (mem_of_memLineSegment hConv hαTrue hαEst hξ) hζ
  exact (frobeniusNorm_hessian_sub_le_of_segment hc₃
    (fun ζ hζ j k ↦ diffAt_partialDeriv2_of_contDiffOn hOpen hg3 j k (hseg ζ hζ))
    (fun ζ hζ j k l ↦ P.abs_partialDeriv3_expectedLogDensity_le hOpen hConv hαTrue hThird
      hSmoothQ hReg hTrue_int hHessQ_int (hseg ζ hζ) j k l)).trans
    (mul_le_mul_of_nonneg_left (vecNorm_sub_le_of_memLineSegment hξ)
      (mul_nonneg hc₃ (Real.rpow_nonneg (Nat.cast_nonneg K) _)))

end QuerySmooth

/-! ### Part 3: Integral-MVT MLE Inversion, $L^2$ Consistency, and Automatic Integrability -/

/-- The integrated average empirical log-density Hessian along $[\alpha_0, \alpha_1]$:
$\bar{H}(\alpha_0, \alpha_1; y^n) = \int_0^1 \nabla^{\mathrm{T}} l(\alpha_0 + t (\alpha_1 -
\alpha_0); y^n)\,\mathrm{d}t$. -/
noncomputable def avgIntegralHessian (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (x : Fin n → 𝒳) (y : Fin n → 𝒴) (α₀ α₁ : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  integralHessian (fun β ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood β x y) α₀ α₁

/-- Definitional expansion of `avgIntegralHessian`. -/
theorem avgIntegralHessian_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (x : Fin n → 𝒳) (y : Fin n → 𝒴) (α₀ α₁ : Fin K → ℝ) :
    P.avgIntegralHessian x y α₀ α₁ =
      integralHessian (fun β ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood β x y) α₀ α₁ := by rfl

/-- Entrywise evaluation of `avgIntegralHessian`. -/
@[simp, grind =] theorem avgIntegralHessian_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (x : Fin n → 𝒳) (y : Fin n → 𝒴) (α₀ α₁ : Fin K → ℝ) (j k : Fin K) :
    P.avgIntegralHessian x y α₀ α₁ j k = ∫ t in (0 : ℝ)..1,
      hessian (fun β ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood β x y) (α₀ + t • (α₁ - α₀)) j k := by
  rw [avgIntegralHessian_def, integralHessian_apply]

section AvgLogLik

variable (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
  (hOpen : IsOpen P.paramDomain) {x : Fin n → 𝒳} {y : Fin n → 𝒴}
  (hSmooth : ∀ i : Fin n, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) (y i)) P.paramDomain)

include hSmooth

private lemma contDiffOn_avgLogLik :
    ContDiffOn ℝ 3 (fun β ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood β x y) P.paramDomain := by
  rw [show (fun β ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood β x y) =
      fun β ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, P.logDensity β (x i) (y i) from
    funext fun β ↦ by rw [jointLogLikelihood_def]]
  exact contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ hSmooth i)

include hOpen

private lemma grad_avgLogLik_eq_avgScore {β : Fin K → ℝ} (hβ : β ∈ P.paramDomain) :
    grad (fun α' ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood α' x y) β = P.avgScore β x y := by
  ext k; rw [grad_apply, avgScore_apply, partialDeriv_const_mul]; congr 1; rw [partialDeriv_def]
  have hsum : HasDerivAt (fun t : ℝ ↦ P.jointLogLikelihood (Function.update β k t) x y)
      (∑ i : Fin n, P.score β (x i) (y i) k) (β k) := by
    simpa only [jointLogLikelihood_def] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      show HasDerivAt (fun t : ℝ ↦ P.logDensity (Function.update β k t) (x i) (y i))
        (P.score β (x i) (y i) k) (β k) by
        rw [score_apply]
        exact hasDerivAt_update_of_differentiableAt k (diffAt_of_contDiffOn hOpen (hSmooth i) hβ)
  exact hsum.deriv

private lemma hessian_avgLogLik_eq_avgHessian {β : Fin K → ℝ} (hβ : β ∈ P.paramDomain) :
    hessian (fun α' ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood α' x y) β = P.avgHessian β x y := by
  ext j k
  rw [hessian_apply, partialDeriv_congr_of_eventuallyEq k
    (Filter.Eventually.mono (hOpen.mem_nhds hβ) fun α' hα' ↦ by
      simpa only [grad_apply] using congrFun (P.grad_avgLogLik_eq_avgScore hOpen hSmooth hα') j),
    ← jacobian_apply, P.jacobian_avgScore_eq_avgHessian β x y fun i j ↦ by
      simp_rw [score_apply]; exact diffAt_partialDeriv_of_contDiffOn hOpen (hSmooth i) j hβ]

private lemma abs_partialDeriv3_avgLogLik_le {xQ : 𝒳} {c₃ : ℝ}
    (hThird : P.HasBoundedThirdPartialDeriv xQ x c₃) {β : Fin K → ℝ} (hβ : β ∈ P.paramDomain)
    (j k l : Fin K) :
    |partialDeriv3 j k l (fun α' ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood α' x y) β| ≤ c₃ := by
  obtain ⟨hc₃, _, h3x⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  rw [show partialDeriv3 j k l (fun α' ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood α' x y) β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, partialDeriv3 j k l (fun α' ↦ P.logDensity α' (x i) (y i)) β by
    rw [partialDeriv3_def, partialDeriv_congr_of_eventuallyEq l
      (Filter.Eventually.mono (hOpen.mem_nhds hβ) fun α' hα' ↦ by
        simpa only [hessian_apply] using
          congrFun (congrFun (P.hessian_avgLogLik_eq_avgHessian hOpen hSmooth hα') j) k),
      show (fun α' ↦ P.avgHessian α' x y j k) =
        fun α' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, P.logDensityHessian α' (x i) (y i) j k from
        funext fun α' ↦ avgHessian_apply P α' x y j k,
      partialDeriv_const_mul]; congr 1; rw [partialDeriv_def]
    exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ by
      simp_rw [logDensityHessian_apply, partialDeriv3_def]
      exact hasDerivAt_update_of_differentiableAt l
        (diffAt_partialDeriv2_of_contDiffOn hOpen (hSmooth i) j k hβ)).deriv,
    abs_mul, abs_inv, Nat.abs_cast]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc₃]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact ((mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hn_pos.le)).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ h3x β hβ (y i) i j k l)
      (inv_nonneg.mpr hn_pos.le))).trans_eq (by simp [inv_mul_cancel_left₀ hn_pos.ne'])

variable (hConv : Convex ℝ P.paramDomain) {αTrue αStar : Fin K → ℝ}
  (hαTrue : αTrue ∈ P.paramDomain) (hMLE : P.IsMLE x y αStar)

include hConv hαTrue hMLE

/-- Exact integral mean-value relation for an interior MLE $\underline{\alpha}^*$:
$\bar{H}(\underline{\alpha}^*, \underline{\alpha}_{\mathrm{true}}; y^n)
(\underline{\alpha}_{\mathrm{true}} - \underline{\alpha}^*) = l(\underline{\alpha}_{\mathrm{true}};
y^n)$. -/
theorem avgIntegralHessian_mulVec_sub_eq_avgScore :
    P.avgIntegralHessian x y αStar αTrue *ᵥ (αTrue - αStar) = P.avgScore αTrue x y := by
  obtain ⟨hStar_mem, _⟩ := (isMLE_iff P x y αStar).mp hMLE
  rw [avgIntegralHessian_def, integralHessian_mulVec_sub_eq_grad_sub hOpen hConv
      ((P.contDiffOn_avgLogLik hSmooth).of_le (by decide)) hStar_mem hαTrue,
    P.grad_avgLogLik_eq_avgScore hOpen hSmooth hαTrue,
    P.grad_avgLogLik_eq_avgScore hOpen hSmooth hStar_mem,
    P.avgScore_eq_zero_of_isMLE hMLE (by rwa [hOpen.interior_eq]) fun i ↦
      diffAt_of_contDiffOn hOpen (hSmooth i) hStar_mem, sub_zero]

/-- Frobenius-norm Lipschitz bound comparing $\bar{H}(\underline{\alpha}^*,
\underline{\alpha}_{\mathrm{true}}; y^n)$ to $\nabla^{\mathrm{T}}
l(\underline{\alpha}_{\mathrm{true}}; y^n)$. -/
theorem frobeniusNorm_avgIntegralHessian_sub_avgHessian_le {xQ : 𝒳} {c₃ : ℝ}
    (hThird : P.HasBoundedThirdPartialDeriv xQ x c₃) :
    frobeniusNorm (P.avgIntegralHessian x y αStar αTrue - P.avgHessian αTrue x y) ≤
      c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (αTrue - αStar) := by
  obtain ⟨hStar_mem, _⟩ := (isMLE_iff P x y αStar).mp hMLE
  obtain ⟨hc₃, _, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  rw [avgIntegralHessian_def, ← P.hessian_avgLogLik_eq_avgHessian hOpen hSmooth hαTrue]
  exact frobeniusNorm_integralHessian_sub_le hOpen hConv (P.contDiffOn_avgLogLik hSmooth)
    hStar_mem hαTrue hc₃ fun ξ hξ j k l ↦
      P.abs_partialDeriv3_avgLogLik_le hOpen hSmooth hThird hξ j k l

variable {c₂ : ℝ} (hH : P.HasHessianSingularValueLowerBound x c₂)

include hH

/-- Strong concavity of the negative integrated empirical Hessian:
$-\bar{H}(\underline{\alpha}^*, \underline{\alpha}_{\mathrm{true}}; y^n) \succeq c_2 I$. -/
theorem posSemidef_neg_avgIntegralHessian_sub :
    (-P.avgIntegralHessian x y αStar αTrue - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef := by
  obtain ⟨hStar_mem, hStar_max⟩ := (isMLE_iff P x y αStar).mp hMLE
  obtain ⟨hc₂, hH_lb⟩ := (hasHessianSingularValueLowerBound_iff P x c₂).mp hH
  have hφ2 : ContDiffOn ℝ 2 (fun β ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood β x y) P.paramDomain :=
    (P.contDiffOn_avgLogLik hSmooth).of_le (by decide)
  rw [avgIntegralHessian_def]
  exact posSemidef_neg_integralHessian_sub hOpen hConv hφ2 hStar_mem hαTrue fun ξ hξ ↦
    posSemidef_sub_of_minSingularValue_of_isLocalMax hOpen hConv hφ2 hStar_mem
      (Filter.Eventually.mono (hOpen.mem_nhds hStar_mem) fun β hβ ↦
        mul_le_mul_of_nonneg_left (hStar_max β hβ) (inv_nonneg.mpr (Nat.cast_nonneg n))) hc₂
      (fun α hα ↦ by rw [P.hessian_avgLogLik_eq_avgHessian hOpen hSmooth hα]; exact hH_lb α hα y)
      (mem_of_memLineSegment hConv hStar_mem hαTrue hξ)

/-- Minimum singular value lower bound:
$\sigma_{\min}(\bar{H}(\underline{\alpha}^*, \underline{\alpha}_{\mathrm{true}}; y^n)) \ge c_2$. -/
theorem le_minSingularValue_avgIntegralHessian :
    c₂ ≤ Matrix.minSingularValue (P.avgIntegralHessian x y αStar αTrue) := by
  obtain ⟨hc₂, hH_lb⟩ := (hasHessianSingularValueLowerBound_iff P x c₂).mp hH
  rcases eq_or_ne K 0 with rfl | hK
  · exfalso; linarith [Matrix.minSingularValue_of_isEmpty (P.avgHessian αTrue x y),
      hH_lb αTrue hαTrue y]
  · have : NeZero K := ⟨hK⟩; rw [← minSingularValue_neg]
    exact le_minSingularValue_of_posSemidef_sub hc₂.le
      (P.posSemidef_neg_avgIntegralHessian_sub hOpen hSmooth hConv hαTrue hMLE hH)

/-- Exact inversion of the integral mean-value relation for an interior MLE
$\underline{\alpha}^*$. -/
theorem sub_eq_inv_avgIntegralHessian_mulVec_avgScore :
    αTrue - αStar = (P.avgIntegralHessian x y αStar αTrue)⁻¹ *ᵥ P.avgScore αTrue x y := by
  obtain ⟨hc₂, _⟩ := (hasHessianSingularValueLowerBound_iff P x c₂).mp hH
  rw [← P.avgIntegralHessian_mulVec_sub_eq_avgScore hOpen hSmooth hConv hαTrue hMLE,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_le_minSingularValue hc₂
      (P.le_minSingularValue_avgIntegralHessian hOpen hSmooth hConv hαTrue hMLE hH)),
    Matrix.one_mulVec]

/-- Euclidean norm bound on the MLE error:
$\|\underline{\alpha}_{\mathrm{true}} - \underline{\alpha}^*\| \le c_2^{-1}
\|l(\underline{\alpha}_{\mathrm{true}}; y^n)\|$. -/
theorem vecNorm_sub_le_inv_mul_vecNorm_avgScore :
    vecNorm (αTrue - αStar) ≤ c₂⁻¹ * vecNorm (P.avgScore αTrue x y) := by
  obtain ⟨hc₂, _⟩ := (hasHessianSingularValueLowerBound_iff P x c₂).mp hH
  rw [P.sub_eq_inv_avgIntegralHessian_mulVec_avgScore hOpen hSmooth hConv hαTrue hMLE hH]
  exact vecNorm_inv_mulVec_le_of_le_minSingularValue hc₂
    (P.le_minSingularValue_avgIntegralHessian hOpen hSmooth hConv hαTrue hMLE hH) _

/-- Exact trace representation of $D_{\mathrm{KL}}$ via the integrated empirical Hessian. -/
theorem condKLDiv_eq_half_inv_n_trace_integralHessian [NeZero n]
    (hReg : P.HasZeroMeanScore) {xQ : 𝒳} {c₃ : ℝ}
    (hThird : P.HasBoundedThirdPartialDeriv xQ x c₃)
    (hSmoothQ : ∀ y_q : 𝒴, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' xQ y_q) P.paramDomain)
    (hTrue_int : Integrable (fun y_q ↦ P.logDensity αTrue xQ y_q) (P.condMeasure αTrue xQ))
    (hHessQ_int : ∀ j k : Fin K,
      Integrable (fun y_q ↦ P.logDensityHessian αTrue xQ y_q j k) (P.condMeasure αTrue xQ)) :
    ∃ ξ, MemLineSegment αTrue αStar ξ ∧ P.condKLDiv αTrue αStar xQ = (1 / (2 * (n : ℝ))) *
      (P.sampleScoreGram αTrue x y * ((P.avgIntegralHessian x y αStar αTrue)⁻¹ *
        (-hessian (P.expectedLogDensity αTrue xQ) ξ) *
        (P.avgIntegralHessian x y αStar αTrue)⁻¹)).trace := by
  obtain ⟨hStar_mem, _⟩ := (isMLE_iff P x y αStar).mp hMLE
  obtain ⟨ξ, hξ, hKL⟩ := P.exists_memLineSegment_condKLDiv_eq_neg_half_hessian_expectedLogDensity
    hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int hStar_mem
  refine ⟨ξ, hξ, ?_⟩
  have hSymm_inv : (P.avgIntegralHessian x y αStar αTrue)⁻¹.IsSymm :=
    (isSymm_integralHessian hOpen hConv ((P.contDiffOn_avgLogLik hSmooth).of_le (by decide))
      hStar_mem hαTrue).inv
  have hSymm_g : (-hessian (P.expectedLogDensity αTrue xQ) ξ).IsSymm :=
    (isSymm_hessian_of_contDiffOn hOpen ((P.contDiffOn_expectedLogDensity_three hOpen hConv
      hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int).of_le (by decide))
      (mem_of_memLineSegment hConv hαTrue hStar_mem hξ)).neg
  have htr0 := trace_mul_vecMulVec_mul_mul_of_isSymm (P.avgScore αTrue x y) hSymm_inv
    (-hessian (P.expectedLogDensity αTrue xQ) ξ)
  rw [hSymm_g.eq] at htr0
  rw [hKL, show -(1 / 2 : ℝ) *
      ((αStar - αTrue) ⬝ᵥ (hessian (P.expectedLogDensity αTrue xQ) ξ *ᵥ (αStar - αTrue))) =
      (1 / 2 : ℝ) * ((αTrue - αStar) ⬝ᵥ
        ((-hessian (P.expectedLogDensity αTrue xQ) ξ) *ᵥ (αTrue - αStar))) by
      rw [← neg_sub αTrue αStar, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
        Matrix.neg_mulVec, dotProduct_neg]; ring,
    P.sub_eq_inv_avgIntegralHessian_mulVec_avgScore hOpen hSmooth hConv hαTrue hMLE hH,
    ← htr0, P.sampleScoreGram_eq_smul_vecMulVec_avgScore αTrue x y,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  let B := (P.avgIntegralHessian x y αStar αTrue)⁻¹
  let V := Matrix.vecMulVec (P.avgScore αTrue x y) (P.avgScore αTrue x y)
  let Q := -hessian (P.expectedLogDensity αTrue xQ) ξ
  rw [show (B * V * B * Q).trace = (V * (B * Q * B)).trace by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm B (V * B * Q)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  dsimp [B, V, Q]; field_simp [hn_ne]

end AvgLogLik

private lemma integrable_sq_vecNorm_avgScore (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) {x : Fin n → 𝒳}
    (hCov : P.HasScoreCovarianceFIM αTrue x) :
    Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (P.avgScore αTrue x y) ^ 2)
      (P.jointCondMeasure αTrue x) := by
  rw [show (fun y : Fin n → 𝒴 ↦ vecNorm (P.avgScore αTrue x y) ^ 2) =
      fun y ↦ ((n : ℝ) ^ 2)⁻¹ * vecNorm (∑ i : Fin n, P.score αTrue (x i) (y i)) ^ 2 from
    funext fun y ↦ by rw [avgScore_eq_inv_smul_sum_score, vecNorm_smul, abs_inv, Nat.abs_cast,
      mul_pow, inv_pow]]
  exact (P.integrable_sq_vecNorm_sum_score hαTrue hCov Finset.univ).const_mul _

/-- Automatic integrability of $\|\underline{\alpha}^*(Y^n) -
\underline{\alpha}_{\mathrm{true}}\|^2$. -/
theorem integrable_sq_vecNorm_sub_of_isMLE (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} {c₂ : ℝ} (hH : P.HasHessianSingularValueLowerBound x c₂)
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hSmooth : ∀ i : Fin n, ∀ y_i : 𝒴,
      ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) y_i) P.paramDomain)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)} (hMeas : Measurable αMLE)
    (hMLE : ∀ y : Fin n → 𝒴, P.IsMLE x y (αMLE y)) :
    Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (αMLE y - αTrue) ^ 2)
      (P.jointCondMeasure αTrue x) :=
  ((P.integrable_sq_vecNorm_avgScore hαTrue hCov).const_mul ((c₂⁻¹) ^ 2)).mono'
    (by simp_rw [sq_vecNorm, Pi.sub_apply]
        exact (Finset.measurable_sum Finset.univ fun k _ ↦
          (((measurable_pi_apply k).comp hMeas).sub measurable_const).pow_const
            2).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), vecNorm_sub_comm]
      exact (pow_le_pow_left₀ (vecNorm_nonneg _)
        (P.vecNorm_sub_le_inv_mul_vecNorm_avgScore hOpen (fun i ↦ hSmooth i (y i)) hConv hαTrue
          (hMLE y) hH) 2).trans_eq (by ring))

/-- $O(1/n)$ mean-square MLE consistency bound:
$\mathbb{E}[\|\underline{\alpha}^*(Y^n) - \underline{\alpha}_{\mathrm{true}}\|^2 \mid X^n = x^n]
\le c_1 K / (c_2^2 n)$. -/
theorem integral_sq_vecNorm_sub_le (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ : ℝ} (hFIM : P.HasBoundedFIM xQ x c₁)
    (hH : P.HasHessianSingularValueLowerBound x c₂) (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hSmooth : ∀ i : Fin n, ∀ y_i : 𝒴,
      ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) y_i) P.paramDomain)
    (αMLE : (Fin n → 𝒴) → (Fin K → ℝ)) (hMLE : ∀ y : Fin n → 𝒴, P.IsMLE x y (αMLE y)) :
    ∫ y : Fin n → 𝒴, vecNorm (αMLE y - αTrue) ^ 2 ∂(P.jointCondMeasure αTrue x) ≤
      c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ)) := by
  obtain ⟨hc₁, _, _⟩ := (hasBoundedFIM_iff P xQ x c₁).mp hFIM
  obtain ⟨hc₂, _⟩ := (hasHessianSingularValueLowerBound_iff P x c₂).mp hH
  by_cases hInt : Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (αMLE y - αTrue) ^ 2)
      (P.jointCondMeasure αTrue x)
  · have hmono := integral_mono hInt
      ((P.integrable_sq_vecNorm_avgScore hαTrue hCov).const_mul ((c₂⁻¹) ^ 2)) fun y ↦ by
        rw [vecNorm_sub_comm]
        exact (pow_le_pow_left₀ (vecNorm_nonneg _)
          (P.vecNorm_sub_le_inv_mul_vecNorm_avgScore hOpen (fun i ↦ hSmooth i (y i)) hConv hαTrue
            (hMLE y) hH) 2).trans_eq (by ring)
    rw [integral_const_mul] at hmono
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact (hmono.trans (mul_le_mul_of_nonneg_left
      (P.integral_sq_vecNorm_avgScore_le hReg hαTrue hFIM hCov) (sq_nonneg _))).trans_eq
      (by field_simp [hn_ne, hc₂.ne'])
  · rw [integral_undef hInt]; positivity

/-- Automatic integrability of the conditional KL divergence
$D_{\mathrm{KL}}(P_{Y|X}^{(\underline{\alpha}_{\mathrm{true}})} \parallel
P_{Y|X}^{(\underline{\alpha}^*(y^n))})$ for any measurable MLE $\underline{\alpha}^*$. -/
theorem integrable_condKLDiv_of_isMLE (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : P.HasBoundedFIM xQ x c₁) (hH : P.HasHessianSingularValueLowerBound x c₂)
    (hThird : P.HasBoundedThirdPartialDeriv xQ x c₃) (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄)
    (hSmoothQ : ∀ y_q : 𝒴, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' xQ y_q) P.paramDomain)
    (hSmooth : ∀ i : Fin n, ∀ y_i : 𝒴,
      ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) y_i) P.paramDomain)
    (hTrue_int : Integrable (fun y_q ↦ P.logDensity αTrue xQ y_q) (P.condMeasure αTrue xQ))
    (hHessQ_int : ∀ j k : Fin K,
      Integrable (fun y_q ↦ P.logDensityHessian αTrue xQ y_q j k) (P.condMeasure αTrue xQ))
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)} (hMeas : Measurable αMLE)
    (hMLE : ∀ y : Fin n → 𝒴, P.IsMLE x y (αMLE y)) :
    Integrable (fun y : Fin n → 𝒴 ↦ P.condKLDiv αTrue (αMLE y) xQ)
      (P.jointCondMeasure αTrue x) := by
  have := P.isProbabilityMeasure_jointCondMeasure hαTrue x
  obtain ⟨hc₁, hFIM_Q, _⟩ := (hasBoundedFIM_iff P xQ x c₁).mp hFIM
  obtain ⟨hc₃, _, _⟩ := (hasBoundedThirdPartialDeriv_iff P xQ x c₃).mp hThird
  have hmem_all : ∀ y, αMLE y ∈ P.paramDomain := fun y ↦ ((isMLE_iff P x y (αMLE y)).mp (hMLE y)).1
  have hKL_meas : Measurable (fun y : Fin n → 𝒴 ↦ P.condKLDiv αTrue (αMLE y) xQ) := by
    rw [show (fun y : Fin n → 𝒴 ↦ P.condKLDiv αTrue (αMLE y) xQ) =
        fun y ↦ -(P.expectedLogDensity αTrue xQ (αMLE y) - P.expectedLogDensity αTrue xQ αTrue) from
      funext fun y ↦ P.condKLDiv_eq_neg_sub_expectedLogDensity hαTrue (hmem_all y) xQ hTrue_int
        (P.integrable_logDensity_of_mem hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int
          hHessQ_int (hmem_all y))]
    exact ((measurable_comp_of_continuousOn_open hOpen (P.contDiffOn_expectedLogDensity_three
      hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int).continuousOn hMeas
      hmem_all).sub measurable_const).neg
  let C₂ : ℝ := (1 / 2 : ℝ) * c₁ * (c₂⁻¹) ^ 2
  let C₃ : ℝ := (1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (1.5 : ℝ)
  refine (((P.integrable_sq_vecNorm_avgScore hαTrue hCov).const_mul C₂).add
    (((integrable_const (1 : ℝ)).add ((P.integrable_pow_four_vecNorm_avgScore hαTrue hCov
      hFourth).const_mul ((c₂⁻¹) ^ 4))).const_mul C₃)).mono'
    hKL_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [Real.norm_of_nonneg (P.condKLDiv_nonneg αTrue (αMLE y) xQ), Pi.add_apply]
  obtain ⟨ξ, hξ, hKL⟩ := P.exists_memLineSegment_condKLDiv_eq_neg_half_hessian_expectedLogDensity
    hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int (hmem_all y)
  let v := αMLE y - αTrue; let D := -hessian (P.expectedLogDensity αTrue xQ) ξ - P.fim αTrue xQ
  have hv_le : vecNorm v ≤ c₂⁻¹ * vecNorm (P.avgScore αTrue x y) := by
    dsimp [v]; rw [vecNorm_sub_comm]
    exact P.vecNorm_sub_le_inv_mul_vecNorm_avgScore hOpen (fun i ↦ hSmooth i (y i)) hConv hαTrue
      (hMLE y) hH
  have hKL' : P.condKLDiv αTrue (αMLE y) xQ =
      (1 / 2 : ℝ) * (v ⬝ᵥ (P.fim αTrue xQ *ᵥ v)) + (1 / 2 : ℝ) * (v ⬝ᵥ (D *ᵥ v)) := by
    rw [hKL, show -(1 / 2 : ℝ) * (v ⬝ᵥ (hessian (P.expectedLogDensity αTrue xQ) ξ *ᵥ v)) =
        (1 / 2 : ℝ) * (v ⬝ᵥ ((-hessian (P.expectedLogDensity αTrue xQ) ξ) *ᵥ v)) by
      rw [Matrix.neg_mulVec, dotProduct_neg]; ring]
    conv_lhs => rw [show -hessian (P.expectedLogDensity αTrue xQ) ξ = P.fim αTrue xQ + D by
      dsimp [D]; abel]
    rw [Matrix.add_mulVec, dotProduct_add, mul_add]
  have hterm1 : (1 / 2 : ℝ) * (v ⬝ᵥ (P.fim αTrue xQ *ᵥ v)) ≤
      C₂ * vecNorm (P.avgScore αTrue x y) ^ 2 := by
    have h1 := dotProduct_mulVec_le_of_posSemidef_sub (hFIM_Q αTrue hαTrue) v
    rw [show v ⬝ᵥ v = vecNorm v ^ 2 by
      rw [sq_vecNorm, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by ring] at h1
    have h2 : vecNorm v ^ 2 ≤ (c₂⁻¹) ^ 2 * vecNorm (P.avgScore αTrue x y) ^ 2 :=
      (pow_le_pow_left₀ (vecNorm_nonneg _) hv_le 2).trans_eq (by ring)
    dsimp [C₂]; nlinarith
  have hterm2 : (1 / 2 : ℝ) * (v ⬝ᵥ (D *ᵥ v)) ≤
      C₃ * (1 + (c₂⁻¹) ^ 4 * vecNorm (P.avgScore αTrue x y) ^ 4) := by
    have hD_le := P.frobeniusNorm_neg_hessian_expectedLogDensity_sub_fim_le hOpen hConv hαTrue
      hThird hSmoothQ hReg hTrue_int hHessQ_int (hmem_all y) hξ
    have hquad_le : v ⬝ᵥ (D *ᵥ v) ≤ frobeniusNorm D * vecNorm v ^ 2 :=
      ((le_abs_self _).trans ((abs_dotProduct_le_vecNorm_mul_vecNorm v (D *ᵥ v)).trans
        (mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_frobeniusNorm_mul_vecNorm D v)
          (vecNorm_nonneg v)))).trans_eq (by ring)
    have h34 : vecNorm v ^ 3 ≤ 1 + (c₂⁻¹) ^ 4 * vecNorm (P.avgScore αTrue x y) ^ 4 := by
      have h0 : 0 ≤ (vecNorm v - 1) ^ 2 * ((vecNorm v + 1 / 2) ^ 2 + 3 / 4) + vecNorm v := by
        have := vecNorm_nonneg v; positivity
      have h4 : vecNorm v ^ 4 ≤ (c₂⁻¹) ^ 4 * vecNorm (P.avgScore αTrue x y) ^ 4 :=
        (pow_le_pow_left₀ (vecNorm_nonneg _) hv_le 4).trans_eq (by ring)
      linarith
    exact ((mul_le_mul_of_nonneg_left (hquad_le.trans
      (mul_le_mul_of_nonneg_right hD_le (sq_nonneg _))) (by positivity)).trans_eq
        (by dsimp [C₃]; ring)).trans (mul_le_mul_of_nonneg_left h34 (by
          dsimp [C₃]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg K) _)))
  rw [hKL']; exact add_le_add hterm1 hterm2

/-- Automatic integrability of every entry of $A_n^{-1} M_n A_n^{-1}$ under the joint conditional
distribution from standing assumptions. -/
theorem integrable_inv_sampleNegHessian_mul_sampleScoreGram_mul_inv
    (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hOpen : IsOpen P.paramDomain) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} {c₂ : ℝ} (hH : P.HasHessianSingularValueLowerBound x c₂)
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hSmooth : ∀ i : Fin n, ∀ y_i : 𝒴,
      ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) y_i) P.paramDomain) (j k : Fin K) :
    Integrable (fun y : Fin n → 𝒴 ↦
      ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
        (P.sampleNegHessian αTrue x y)⁻¹) j k) (P.jointCondMeasure αTrue x) := by
  obtain ⟨hc₂, hH_lb⟩ := (hasHessianSingularValueLowerBound_iff P x c₂).mp hH
  have hm_M : ∀ a b : Fin K, Measurable (fun y : Fin n → 𝒴 ↦ P.sampleScoreGram αTrue x y a b) :=
    fun a b ↦ by
      simp_rw [sampleScoreGram_apply]
      have hs : ∀ m, Measurable (fun y : Fin n → 𝒴 ↦ ∑ i, P.score αTrue (x i) (y i) m) :=
        fun m ↦ Finset.measurable_sum Finset.univ fun i _ ↦
          (P.measurable_score hOpen (x i) (hSmooth i) hαTrue m).comp (measurable_pi_apply i)
      exact measurable_const.mul ((hs a).mul (hs b))
  have hm_A : ∀ a b : Fin K, Measurable (fun y : Fin n → 𝒴 ↦ P.sampleNegHessian αTrue x y a b) :=
    fun a b ↦ by
      simp_rw [sampleNegHessian_apply, avgHessian_apply]
      exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (P.measurable_logDensityHessian hOpen (x i) (hSmooth i) hαTrue a b).comp
          (measurable_pi_apply i))).neg
  have hm_det : Measurable (fun y : Fin n → 𝒴 ↦ (P.sampleNegHessian αTrue x y).det) := by
    simp_rw [Matrix.det_apply]
    exact Finset.measurable_sum Finset.univ fun (σ : Equiv.Perm (Fin K)) _ ↦
      (Finset.measurable_prod Finset.univ fun m _ ↦ hm_A (σ m) m).const_smul _
  have hm_inv : ∀ a b : Fin K,
      Measurable (fun y : Fin n → 𝒴 ↦ (P.sampleNegHessian αTrue x y)⁻¹ a b) := fun a b ↦ by
    rw [show (fun y : Fin n → 𝒴 ↦ (P.sampleNegHessian αTrue x y)⁻¹ a b) =
        fun y ↦ ((P.sampleNegHessian αTrue x y).det)⁻¹ *
          (P.sampleNegHessian αTrue x y).adjugate a b from funext fun y ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']]
    refine (measurable_inv.comp hm_det).mul ?_
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.measurable_sum Finset.univ fun (σ : Equiv.Perm (Fin K)) _ ↦
      (Finset.measurable_prod Finset.univ fun m _ ↦ ?_).const_smul _
    by_cases hmb : σ m = b <;> simp only [Matrix.updateRow_apply, hmb, ↓reduceIte]
    · exact measurable_const
    · exact hm_A (σ m) m
  refine ((P.integrable_sq_vecNorm_sum_score hαTrue hCov Finset.univ).const_mul
      ((c₂⁻¹) ^ 2 * (n : ℝ)⁻¹)).mono'
    (by simp_rw [Matrix.mul_apply]; exact (Finset.measurable_sum Finset.univ fun l _ ↦
      (Finset.measurable_sum Finset.univ fun m _ ↦ (hm_inv j m).mul (hm_M m l)).mul
        (hm_inv l k)).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  let A := P.sampleNegHessian αTrue x y; let M := P.sampleScoreGram αTrue x y
  have hentry : |(A⁻¹ * M * A⁻¹) j k| ≤ frobeniusNorm (A⁻¹ * M * A⁻¹) := by
    rw [← Real.sqrt_sq_eq_abs, frobeniusNorm_def]
    exact Real.sqrt_le_sqrt <| (Finset.single_le_sum (fun b _ ↦ sq_nonneg _)
      (Finset.mem_univ k)).trans (Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hσ : c₂ ≤ Matrix.minSingularValue A := by
    dsimp [A]; rw [minSingularValue_sampleNegHessian]; exact hH_lb αTrue hαTrue y
  have hM : frobeniusNorm M = (n : ℝ)⁻¹ * vecNorm (∑ i : Fin n, P.score αTrue (x i) (y i)) ^ 2 := by
    dsimp [M]; rw [sampleScoreGram_def, frobeniusNorm_smul, frobeniusNorm_vecMulVec,
      abs_inv, Nat.abs_cast, sq]
  exact ((hentry.trans (frobeniusNorm_mul_inv_le_of_le_minSingularValue hc₂ hσ _)).trans
    (mul_le_mul_of_nonneg_left (frobeniusNorm_inv_mul_le_of_le_minSingularValue hc₂ hσ _)
      (inv_nonneg.mpr hc₂.le))).trans_eq (by rw [hM]; ring)

end ConditionalDensityFamily

export ConditionalDensityFamily
  (measurable_score measurable_logDensityHessian measurable_partialDeriv3_logDensity
   integrable_logDensityHessian_of_mem integrable_score_of_mem integrable_logDensity_of_mem
   contDiffOn_expectedLogDensity_three grad_expectedLogDensity_eq_zero
   hessian_expectedLogDensity_eq_neg_fim abs_partialDeriv3_expectedLogDensity_le
   posSemidef_fim_of_expectedLogDensity
   exists_memLineSegment_condKLDiv_eq_neg_half_hessian_expectedLogDensity
   frobeniusNorm_neg_hessian_expectedLogDensity_sub_fim_le avgIntegralHessian
   avgIntegralHessian_def avgIntegralHessian_apply avgIntegralHessian_mulVec_sub_eq_avgScore
   posSemidef_neg_avgIntegralHessian_sub le_minSingularValue_avgIntegralHessian
   sub_eq_inv_avgIntegralHessian_mulVec_avgScore vecNorm_sub_le_inv_mul_vecNorm_avgScore
   frobeniusNorm_avgIntegralHessian_sub_avgHessian_le
   condKLDiv_eq_half_inv_n_trace_integralHessian integrable_sq_vecNorm_sub_of_isMLE
   integral_sq_vecNorm_sub_le integrable_condKLDiv_of_isMLE
   integrable_inv_sampleNegHessian_mul_sampleScoreGram_mul_inv)

end Papers.arxiv_2606_28926

end
