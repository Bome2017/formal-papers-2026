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

public import Papers.arxiv_2606_28926.Calculus
public import Papers.arxiv_2606_28926.MatrixProperties
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.SingularValues

/-!
# Non-Asymptotic Remainder Coefficients and Moment Inequalities

Formalizes the Section IV remainder constants $a_1, a_2, a_3$ and their scale-invariant
counterparts $\tilde{a}_1 = a_1 / c_2^2$, $\tilde{a}_2 = a_2 / c_2^3$,
$\tilde{a}_3 = a_3 / c_2^4$ from *A Theoretical Interpretation of In-Context Learning via
Probabilistic Modeling* (Zhenyu Liu, Huaze Tang, Shao-Lun Huang, arXiv:2606.28926v1), together
with parameter-rescaling invariance theorems, a strict-inequality counterexample for $0 < c_2 < 1$,
and spectral-norm, Rayleigh-quotient, $(2, 2)$ Cauchy–Schwarz, and $(4, 4/3)$ Young integral
moment bounds.

## Main declarations

* `nonAsympCoeffA1`, `nonAsympCoeffA2`, `nonAsympCoeffA3`, `nonAsympScaledA1`, `nonAsympScaledA2`,
  `nonAsympScaledA3`: the Section IV non-asymptotic remainder coefficients $a_1, a_2, a_3$ and
  their scale-invariant counterparts $a_1 / c_2^2, a_2 / c_2^3, a_3 / c_2^4$.
* `nonAsympCoeffA1_rescale`, `nonAsympCoeffA2_rescale`, `nonAsympCoeffA3_rescale`,
  `nonAsympScaledA1_rescale`, `nonAsympScaledA2_rescale`, `nonAsympScaledA3_rescale`,
  `nonAsympCoeff_not_scale_invariant_counterexample`: linear parameter-rescaling behavior under
  $\alpha \mapsto s \alpha$ ($s > 0$) and witness that $a_j < \tilde{a}_j$ for $c_2 = 1 / 2$.
* `vecNorm_mulVec_le_of_posSemidef_sub`, `abs_dotProduct_inv_mul_mul_inv_mulVec_le`,
  `minSingularValue_mul_sq_vecNorm_le_dotProduct_mulVec_of_posSemidef`: spectral-norm and
  Rayleigh-quotient bounds for positive-semidefinite matrices.
* `abs_integral_le_of_le_mul_sq_mul`, `abs_integral_le_of_le_mul_pow_three`: $(2, 2)$
  Cauchy–Schwarz and $(4, 4/3)$ Young integral bounds for fourth-moment-bounded random variables.

## Source correspondence

* Section IV, lines 340–390, Eq. `\label{eq:non_asymp_ub}`.

## Formalization notes

* In Section IV (lines 349–351 and 384–388 of `ICL-ISIT-2026-V2.tex`, `arXiv:2606.28926v1`), the
  displayed formulas for $a_1, a_2, a_3$ omit the additional factors of $c_2^{-2}, c_2^{-3},
  c_2^{-4}$ coming from $\|\underline{\alpha}^* - \underline{\alpha}\| \le c_2^{-1}
  \|l(\underline{\alpha}; Y^n)\|$ when bounding $e_2, e_3, e_0$. Under a linear
  reparameterization $\alpha \mapsto s \alpha$ ($s > 0$), $(c_1, c_2, c_3, c_4) \mapsto
  (s^{-2} c_1, s^{-2} c_2, s^{-3} c_3, s^{-4} c_4)$; `nonAsympScaledA1`, `nonAsympScaledA2`,
  `nonAsympScaledA3` are invariant under this rescaling, whereas `nonAsympCoeffA1`,
  `nonAsympCoeffA2`, `nonAsympCoeffA3` scale as $s^{-4}, s^{-6}, s^{-8}$.
-/

@[expose] public section

namespace Papers.arxiv_2606_28926

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

/-! ### Part 1: Section IV Constants $a_1, a_2, a_3$ and Scale-Invariant Variants -/

/-- The first non-asymptotic remainder coefficient
$$a_1 := \frac{1}{2 c_2^2} c_1^{3/2} c_3 K^2
  \Bigl((K^2 + 2K) c_1^2 + \frac{c_4}{n}\Bigr)^{1/2}$$
from Section IV of the paper. -/
noncomputable def nonAsympCoeffA1 (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  (1 / (2 * c₂ ^ 2)) * c₁ ^ (3 / 2 : ℝ) * c₃ * (K : ℝ) ^ 2 *
    (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) ^ (1 / 2 : ℝ)

/-- Definitional expansion of `nonAsympCoeffA1`. -/
theorem nonAsympCoeffA1_def (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) :
    nonAsympCoeffA1 K n c₁ c₂ c₃ c₄ =
      (1 / (2 * c₂ ^ 2)) * c₁ ^ (3 / 2 : ℝ) * c₃ * (K : ℝ) ^ 2 *
        (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) ^ (1 / 2 : ℝ) := rfl

/-- The second non-asymptotic remainder coefficient
$$a_2 := \frac{1}{6} c_3 K^{3/2}
  \Bigl((K^2 + 2K) c_1^2 + \frac{c_4}{n}\Bigr)^{3/4}$$
from Section IV of the paper. -/
noncomputable def nonAsympCoeffA2 (K n : ℕ) (c₁ c₃ c₄ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) *
    (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) ^ (3 / 4 : ℝ)

/-- Definitional expansion of `nonAsympCoeffA2`. -/
theorem nonAsympCoeffA2_def (K n : ℕ) (c₁ c₃ c₄ : ℝ) :
    nonAsympCoeffA2 K n c₁ c₃ c₄ =
      (1 / 6 : ℝ) * c₃ * (K : ℝ) ^ (3 / 2 : ℝ) *
        (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) ^ (3 / 4 : ℝ) := rfl

/-- The third non-asymptotic remainder coefficient
$$a_3 := \frac{1}{8} \frac{c_1}{c_2^2} c_3^2 K^3
  \Bigl((K^2 + 2K) c_1^2 + \frac{c_4}{n}\Bigr)$$
from Section IV of the paper. -/
noncomputable def nonAsympCoeffA3 (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (c₁ / c₂ ^ 2) * c₃ ^ 2 * (K : ℝ) ^ 3 *
    (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ))

/-- Definitional expansion of `nonAsympCoeffA3`. -/
theorem nonAsympCoeffA3_def (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) :
    nonAsympCoeffA3 K n c₁ c₂ c₃ c₄ =
      (1 / 8 : ℝ) * (c₁ / c₂ ^ 2) * c₃ ^ 2 * (K : ℝ) ^ 3 *
        (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) := rfl

/-- Scale-invariant counterpart $\tilde{a}_1 := a_1 / c_2^2$ of `nonAsympCoeffA1`, incorporating
the $c_2^{-2}$ factor from $\|\underline{\alpha}^* - \underline{\alpha}\|^2 \le c_2^{-2}
\|l(\underline{\alpha}; Y^n)\|^2$ in $|e_2|$. -/
noncomputable def nonAsympScaledA1 (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  nonAsympCoeffA1 K n c₁ c₂ c₃ c₄ / c₂ ^ 2

/-- Definitional expansion of `nonAsympScaledA1`. -/
theorem nonAsympScaledA1_def (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) :
    nonAsympScaledA1 K n c₁ c₂ c₃ c₄ = nonAsympCoeffA1 K n c₁ c₂ c₃ c₄ / c₂ ^ 2 := rfl

/-- Scale-invariant counterpart $\tilde{a}_2 := a_2 / c_2^3$ of `nonAsympCoeffA2`, incorporating
the $c_2^{-3}$ factor from $\|\underline{\alpha}^* - \underline{\alpha}\|^3 \le c_2^{-3}
\|l(\underline{\alpha}; Y^n)\|^3$ in $|e_0|$. -/
noncomputable def nonAsympScaledA2 (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  nonAsympCoeffA2 K n c₁ c₃ c₄ / c₂ ^ 3

/-- Definitional expansion of `nonAsympScaledA2`. -/
theorem nonAsympScaledA2_def (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) :
    nonAsympScaledA2 K n c₁ c₂ c₃ c₄ = nonAsympCoeffA2 K n c₁ c₃ c₄ / c₂ ^ 3 := rfl

/-- Scale-invariant counterpart $\tilde{a}_3 := a_3 / c_2^4$ of `nonAsympCoeffA3`, incorporating
the $c_2^{-4}$ factor from $\|\underline{\alpha}^* - \underline{\alpha}\|^4 \le c_2^{-4}
\|l(\underline{\alpha}; Y^n)\|^4$ in $|e_3|$. -/
noncomputable def nonAsympScaledA3 (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  nonAsympCoeffA3 K n c₁ c₂ c₃ c₄ / c₂ ^ 4

/-- Definitional expansion of `nonAsympScaledA3`. -/
theorem nonAsympScaledA3_def (K n : ℕ) (c₁ c₂ c₃ c₄ : ℝ) :
    nonAsympScaledA3 K n c₁ c₂ c₃ c₄ = nonAsympCoeffA3 K n c₁ c₂ c₃ c₄ / c₂ ^ 4 := rfl

/-- When $c_3 = 0$, `nonAsympCoeffA1` vanishes. -/
@[simp]
theorem nonAsympCoeffA1_zero_c₃ (K n : ℕ) (c₁ c₂ c₄ : ℝ) :
    nonAsympCoeffA1 K n c₁ c₂ 0 c₄ = 0 := by simp [nonAsympCoeffA1]

/-- When $c_3 = 0$, `nonAsympCoeffA2` vanishes. -/
@[simp]
theorem nonAsympCoeffA2_zero_c₃ (K n : ℕ) (c₁ c₄ : ℝ) :
    nonAsympCoeffA2 K n c₁ 0 c₄ = 0 := by simp [nonAsympCoeffA2]

/-- When $c_3 = 0$, `nonAsympCoeffA3` vanishes. -/
@[simp]
theorem nonAsympCoeffA3_zero_c₃ (K n : ℕ) (c₁ c₂ c₄ : ℝ) :
    nonAsympCoeffA3 K n c₁ c₂ 0 c₄ = 0 := by simp [nonAsympCoeffA3]

/-- When $c_3 = 0$, `nonAsympScaledA1` vanishes. -/
@[simp]
theorem nonAsympScaledA1_zero_c₃ (K n : ℕ) (c₁ c₂ c₄ : ℝ) :
    nonAsympScaledA1 K n c₁ c₂ 0 c₄ = 0 := by simp [nonAsympScaledA1]

/-- When $c_3 = 0$, `nonAsympScaledA2` vanishes. -/
@[simp]
theorem nonAsympScaledA2_zero_c₃ (K n : ℕ) (c₁ c₂ c₄ : ℝ) :
    nonAsympScaledA2 K n c₁ c₂ 0 c₄ = 0 := by simp [nonAsympScaledA2]

/-- When $c_3 = 0$, `nonAsympScaledA3` vanishes. -/
@[simp]
theorem nonAsympScaledA3_zero_c₃ (K n : ℕ) (c₁ c₂ c₄ : ℝ) :
    nonAsympScaledA3 K n c₁ c₂ 0 c₄ = 0 := by simp [nonAsympScaledA3]

/-- Nonnegativity of `nonAsympCoeffA1` for $c_1 \ge 0$, $c_3 \ge 0$, $c_4 \ge 0$. -/
theorem nonAsympCoeffA1_nonneg (K n : ℕ) {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) :
    0 ≤ nonAsympCoeffA1 K n c₁ c₂ c₃ c₄ := by
  rw [nonAsympCoeffA1_def]
  positivity

/-- Nonnegativity of `nonAsympCoeffA2` for $c_1 \ge 0$, $c_3 \ge 0$, $c_4 \ge 0$. -/
theorem nonAsympCoeffA2_nonneg (K n : ℕ) (c₁ : ℝ) {c₃ c₄ : ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) :
    0 ≤ nonAsympCoeffA2 K n c₁ c₃ c₄ := by
  rw [nonAsympCoeffA2_def]
  positivity

/-- Nonnegativity of `nonAsympCoeffA3` for $c_1 \ge 0$, $c_3 \ge 0$, $c_4 \ge 0$. -/
theorem nonAsympCoeffA3_nonneg (K n : ℕ) {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₄ : 0 ≤ c₄) :
    0 ≤ nonAsympCoeffA3 K n c₁ c₂ c₃ c₄ := by
  rw [nonAsympCoeffA3_def]
  positivity

/-- Nonnegativity of `nonAsympScaledA1` for $c_1 \ge 0$, $c_2 \ge 0$, $c_3 \ge 0$, $c_4 \ge 0$. -/
theorem nonAsympScaledA1_nonneg (K n : ℕ) {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) :
    0 ≤ nonAsympScaledA1 K n c₁ c₂ c₃ c₄ :=
  div_nonneg (nonAsympCoeffA1_nonneg K n hc₁ hc₃ hc₄) (sq_nonneg c₂)

/-- Nonnegativity of `nonAsympScaledA2` for $c_1 \ge 0$, $c_2 \ge 0$, $c_3 \ge 0$, $c_4 \ge 0$. -/
theorem nonAsympScaledA2_nonneg (K n : ℕ) (c₁ : ℝ) {c₂ c₃ c₄ : ℝ}
    (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) :
    0 ≤ nonAsympScaledA2 K n c₁ c₂ c₃ c₄ :=
  div_nonneg (nonAsympCoeffA2_nonneg K n c₁ hc₃ hc₄) (pow_nonneg hc₂ 3)

/-- Nonnegativity of `nonAsympScaledA3` for $c_1 \ge 0$, $c_2 \ge 0$, $c_3 \ge 0$, $c_4 \ge 0$. -/
theorem nonAsympScaledA3_nonneg (K n : ℕ) {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) :
    0 ≤ nonAsympScaledA3 K n c₁ c₂ c₃ c₄ :=
  div_nonneg (nonAsympCoeffA3_nonneg K n hc₁ hc₄) (pow_nonneg hc₂ 4)

/-- When $1 \le c_2$ and $c_1, c_3, c_4 \ge 0$, $\tilde{a}_1 \le a_1$. -/
theorem nonAsympScaledA1_le_nonAsympCoeffA1_of_one_le (K n : ℕ) {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) :
    nonAsympScaledA1 K n c₁ c₂ c₃ c₄ ≤ nonAsympCoeffA1 K n c₁ c₂ c₃ c₄ :=
  div_le_self (nonAsympCoeffA1_nonneg K n hc₁ hc₃ hc₄) (one_le_pow₀ hc₂)

/-- When $1 \le c_2$ and $c_1, c_3, c_4 \ge 0$, $\tilde{a}_2 \le a_2$. -/
theorem nonAsympScaledA2_le_nonAsympCoeffA2_of_one_le (K n : ℕ) (c₁ : ℝ) {c₂ c₃ c₄ : ℝ}
    (hc₂ : 1 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄) :
    nonAsympScaledA2 K n c₁ c₂ c₃ c₄ ≤ nonAsympCoeffA2 K n c₁ c₃ c₄ :=
  div_le_self (nonAsympCoeffA2_nonneg K n c₁ hc₃ hc₄) (one_le_pow₀ hc₂)

/-- When $1 \le c_2$ and $c_1, c_3, c_4 \ge 0$, $\tilde{a}_3 \le a_3$. -/
theorem nonAsympScaledA3_le_nonAsympCoeffA3_of_one_le (K n : ℕ) {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₄ : 0 ≤ c₄) :
    nonAsympScaledA3 K n c₁ c₂ c₃ c₄ ≤ nonAsympCoeffA3 K n c₁ c₂ c₃ c₄ :=
  div_le_self (nonAsympCoeffA3_nonneg K n hc₁ hc₄) (one_le_pow₀ hc₂)

private lemma rpow_inv_pow_two_three_halves {s : ℝ} (hs : 0 < s) :
    (s⁻¹ ^ 2) ^ (3 / 2 : ℝ) = s⁻¹ ^ 3 := by
  have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  rw [← Real.rpow_natCast (s⁻¹) 2, ← Real.rpow_mul h0]
  have hexp : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

private lemma rpow_inv_pow_four_half {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) :
    (s⁻¹ ^ 4 * M) ^ (1 / 2 : ℝ) = s⁻¹ ^ 2 * M ^ (1 / 2 : ℝ) := by
  have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  rw [Real.mul_rpow (pow_nonneg h0 4) hM, ← Real.rpow_natCast (s⁻¹) 4, ← Real.rpow_mul h0]
  have hexp : ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

private lemma rpow_inv_pow_four_three_quarters {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) :
    (s⁻¹ ^ 4 * M) ^ (3 / 4 : ℝ) = s⁻¹ ^ 3 * M ^ (3 / 4 : ℝ) := by
  have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  rw [Real.mul_rpow (pow_nonneg h0 4) hM, ← Real.rpow_natCast (s⁻¹) 4, ← Real.rpow_mul h0]
  have hexp : ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

/-- Under a parameter rescaling $\alpha \mapsto s \alpha$ ($s > 0$), where the regularity constants
transform as $(c_1, c_2, c_3, c_4) \mapsto (s^{-2} c_1, s^{-2} c_2, s^{-3} c_3, s^{-4} c_4)$, the
unscaled coefficient `nonAsympCoeffA1` scales by $s^{-4}$. -/
theorem nonAsympCoeffA1_rescale (K n : ℕ) {s c₁ c₂ c₃ c₄ : ℝ}
    (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hc₄ : 0 ≤ c₄) :
    nonAsympCoeffA1 K n (s⁻¹ ^ 2 * c₁) (s⁻¹ ^ 2 * c₂) (s⁻¹ ^ 3 * c₃) (s⁻¹ ^ 4 * c₄) =
      s⁻¹ ^ 4 * nonAsympCoeffA1 K n c₁ c₂ c₃ c₄ := by
  have hM : 0 ≤ ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ) := by positivity
  have hinner :
      ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * (s⁻¹ ^ 2 * c₁) ^ 2 + (s⁻¹ ^ 4 * c₄) / (n : ℝ) =
        s⁻¹ ^ 4 * (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) := by ring
  rw [nonAsympCoeffA1_def, nonAsympCoeffA1_def, hinner,
    Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hs.le) 2) hc₁,
    rpow_inv_pow_two_three_halves hs, rpow_inv_pow_four_half hs hM]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- Under a parameter rescaling $\alpha \mapsto s \alpha$ ($s > 0$), where
$(c_1, c_2, c_3, c_4) \mapsto (s^{-2} c_1, s^{-2} c_2, s^{-3} c_3, s^{-4} c_4)$, the unscaled
coefficient `nonAsympCoeffA2` scales by $s^{-6}$. -/
theorem nonAsympCoeffA2_rescale (K n : ℕ) {s c₁ c₃ c₄ : ℝ}
    (hs : 0 < s) (hc₄ : 0 ≤ c₄) :
    nonAsympCoeffA2 K n (s⁻¹ ^ 2 * c₁) (s⁻¹ ^ 3 * c₃) (s⁻¹ ^ 4 * c₄) =
      s⁻¹ ^ 6 * nonAsympCoeffA2 K n c₁ c₃ c₄ := by
  have hM : 0 ≤ ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ) := by positivity
  have hinner :
      ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * (s⁻¹ ^ 2 * c₁) ^ 2 + (s⁻¹ ^ 4 * c₄) / (n : ℝ) =
        s⁻¹ ^ 4 * (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) := by ring
  rw [nonAsympCoeffA2_def, nonAsympCoeffA2_def, hinner,
    rpow_inv_pow_four_three_quarters hs hM]
  ring

/-- Under a parameter rescaling $\alpha \mapsto s \alpha$ ($s > 0$), where
$(c_1, c_2, c_3, c_4) \mapsto (s^{-2} c_1, s^{-2} c_2, s^{-3} c_3, s^{-4} c_4)$, the unscaled
coefficient `nonAsympCoeffA3` scales by $s^{-8}$. -/
theorem nonAsympCoeffA3_rescale (K n : ℕ) {s c₁ c₂ c₃ c₄ : ℝ} (hs : 0 < s) :
    nonAsympCoeffA3 K n (s⁻¹ ^ 2 * c₁) (s⁻¹ ^ 2 * c₂) (s⁻¹ ^ 3 * c₃) (s⁻¹ ^ 4 * c₄) =
      s⁻¹ ^ 8 * nonAsympCoeffA3 K n c₁ c₂ c₃ c₄ := by
  rw [nonAsympCoeffA3_def, nonAsympCoeffA3_def]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- **Scale invariance of `nonAsympScaledA1`**: under $\alpha \mapsto s \alpha$ ($s > 0$),
`nonAsympScaledA1` is invariant. -/
theorem nonAsympScaledA1_rescale (K n : ℕ) {s c₁ c₂ c₃ c₄ : ℝ}
    (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hc₄ : 0 ≤ c₄) :
    nonAsympScaledA1 K n (s⁻¹ ^ 2 * c₁) (s⁻¹ ^ 2 * c₂) (s⁻¹ ^ 3 * c₃) (s⁻¹ ^ 4 * c₄) =
      nonAsympScaledA1 K n c₁ c₂ c₃ c₄ := by
  rw [nonAsympScaledA1_def, nonAsympScaledA1_def, nonAsympCoeffA1_rescale K n hs hc₁ hc₄]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- **Scale invariance of `nonAsympScaledA2`**: under $\alpha \mapsto s \alpha$ ($s > 0$),
`nonAsympScaledA2` is invariant. -/
theorem nonAsympScaledA2_rescale (K n : ℕ) {s c₁ c₂ c₃ c₄ : ℝ}
    (hs : 0 < s) (hc₄ : 0 ≤ c₄) :
    nonAsympScaledA2 K n (s⁻¹ ^ 2 * c₁) (s⁻¹ ^ 2 * c₂) (s⁻¹ ^ 3 * c₃) (s⁻¹ ^ 4 * c₄) =
      nonAsympScaledA2 K n c₁ c₂ c₃ c₄ := by
  rw [nonAsympScaledA2_def, nonAsympScaledA2_def, nonAsympCoeffA2_rescale K n hs hc₄]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- **Scale invariance of `nonAsympScaledA3`**: under $\alpha \mapsto s \alpha$ ($s > 0$),
`nonAsympScaledA3` is invariant. -/
theorem nonAsympScaledA3_rescale (K n : ℕ) {s c₁ c₂ c₃ c₄ : ℝ} (hs : 0 < s) :
    nonAsympScaledA3 K n (s⁻¹ ^ 2 * c₁) (s⁻¹ ^ 2 * c₂) (s⁻¹ ^ 3 * c₃) (s⁻¹ ^ 4 * c₄) =
      nonAsympScaledA3 K n c₁ c₂ c₃ c₄ := by
  rw [nonAsympScaledA3_def, nonAsympScaledA3_def, nonAsympCoeffA3_rescale K n hs]
  have hs_ne : s ≠ 0 := hs.ne'
  field_simp [hs_ne]

/-- Concrete witness ($K = 1, n = 1, c_1 = 1, c_2 = 1 / 2, c_3 = 1, c_4 = 1$) showing that when
$0 < c_2 < 1$, the unscaled coefficients `nonAsympCoeffA1`, `nonAsympCoeffA2`, `nonAsympCoeffA3`
are strictly smaller than the scale-invariant coefficients `nonAsympScaledA1`, `nonAsympScaledA2`,
`nonAsympScaledA3`. -/
theorem nonAsympCoeff_not_scale_invariant_counterexample :
    nonAsympCoeffA1 1 1 1 (1 / 2) 1 1 < nonAsympScaledA1 1 1 1 (1 / 2) 1 1 ∧
      nonAsympCoeffA2 1 1 1 1 1 < nonAsympScaledA2 1 1 1 (1 / 2) 1 1 ∧
      nonAsympCoeffA3 1 1 1 (1 / 2) 1 1 < nonAsympScaledA3 1 1 1 (1 / 2) 1 1 := by
  have h1 : 0 < nonAsympCoeffA1 1 1 1 (1 / 2) 1 1 := by
    rw [nonAsympCoeffA1_def]; positivity
  have h2 : 0 < nonAsympCoeffA2 1 1 1 1 1 := by
    rw [nonAsympCoeffA2_def]; positivity
  have h3 : 0 < nonAsympCoeffA3 1 1 1 (1 / 2) 1 1 := by
    rw [nonAsympCoeffA3_def]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [nonAsympScaledA1_def]; norm_num at h1 ⊢; linarith
  · rw [nonAsympScaledA2_def]; norm_num at h2 ⊢; linarith
  · rw [nonAsympScaledA3_def]; norm_num at h3 ⊢; linarith

/-! ### Part 2: Spectral-Norm, Rayleigh-Quotient, and Integral Moment Bounds -/

/-- Spectral norm upper bound for a positive-semidefinite matrix bounded above by $c_1 I$:
if $0 \preceq J \preceq c_1 I$ with $c_1 \ge 0$, then $\|J z\| \le c_1 \|z\|$ for all
$z \in \mathbb{R}^K$. -/
theorem vecNorm_mulVec_le_of_posSemidef_sub {K : ℕ}
    {J : Matrix (Fin K) (Fin K) ℝ} {c₁ : ℝ}
    (hJ_psd : J.PosSemidef)
    (hJ_ub : (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - J).PosSemidef)
    (hc₁ : 0 ≤ c₁) (z : Fin K → ℝ) :
    vecNorm (J *ᵥ z) ≤ c₁ * vecNorm z := by
  let S := CFC.sqrt J
  have hSS : S * S = J := CFC.sqrt_mul_sqrt_self J hJ_psd.nonneg
  have hS_symm : Sᵀ = S := by
    simpa [S] using (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg J)).isHermitian.eq
  have hdot_S : ∀ u w : Fin K → ℝ, (S *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (S *ᵥ w) := by
    intro u w
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hS_symm]
  have hSJ : S *ᵥ (J *ᵥ z) = J *ᵥ (S *ᵥ z) := by
    rw [← hSS, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hnorm_sq : ∀ v : Fin K → ℝ, vecNorm v ^ 2 = v ⬝ᵥ v := by
    intro v
    rw [sq_vecNorm, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h1 : vecNorm (J *ᵥ z) ^ 2 = (S *ᵥ z) ⬝ᵥ (J *ᵥ (S *ᵥ z)) := by
    calc vecNorm (J *ᵥ z) ^ 2
        = (J *ᵥ z) ⬝ᵥ (J *ᵥ z) := hnorm_sq (J *ᵥ z)
      _ = (S *ᵥ (S *ᵥ z)) ⬝ᵥ (J *ᵥ z) := by rw [← hSS, ← Matrix.mulVec_mulVec]
      _ = (S *ᵥ z) ⬝ᵥ (S *ᵥ (J *ᵥ z)) := hdot_S (S *ᵥ z) (J *ᵥ z)
      _ = (S *ᵥ z) ⬝ᵥ (J *ᵥ (S *ᵥ z)) := by rw [hSJ]
  have h2 : (S *ᵥ z) ⬝ᵥ (S *ᵥ z) = z ⬝ᵥ (J *ᵥ z) := by
    rw [hdot_S z (S *ᵥ z), Matrix.mulVec_mulVec, hSS]
  have h3 := dotProduct_mulVec_le_of_posSemidef_sub hJ_ub (S *ᵥ z)
  have h4 := dotProduct_mulVec_le_of_posSemidef_sub hJ_ub z
  have hsq : vecNorm (J *ᵥ z) ^ 2 ≤ (c₁ * vecNorm z) ^ 2 := by
    calc vecNorm (J *ᵥ z) ^ 2
        = (S *ᵥ z) ⬝ᵥ (J *ᵥ (S *ᵥ z)) := h1
      _ ≤ c₁ * ((S *ᵥ z) ⬝ᵥ (S *ᵥ z)) := h3
      _ = c₁ * (z ⬝ᵥ (J *ᵥ z)) := by rw [h2]
      _ ≤ c₁ * (c₁ * (z ⬝ᵥ z)) := mul_le_mul_of_nonneg_left h4 hc₁
      _ = (c₁ * vecNorm z) ^ 2 := by rw [← hnorm_sq z]; ring
  exact (pow_le_pow_iff_left₀ (vecNorm_nonneg _)
    (mul_nonneg hc₁ (vecNorm_nonneg z)) two_ne_zero).mp hsq

/-- Bilinear form bound for $A^{-1} J A^{-1}$: if $A$ is symmetric with $\sigma_{\min}(A) \ge c_2 >
0$ and $0 \preceq J \preceq c_1 I$ with $c_1 \ge 0$, then for all $v, w \in \mathbb{R}^K$,
$$\bigl|v^{\mathrm{T}} (A^{-1} J A^{-1}) w\bigr| \le \frac{c_1}{c_2^2} \|v\| \|w\|.$$ -/
theorem abs_dotProduct_inv_mul_mul_inv_mulVec_le {K : ℕ}
    {A J : Matrix (Fin K) (Fin K) ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hA_symm : A.IsSymm) (hA_sv : c₂ ≤ Matrix.minSingularValue A)
    (hJ_psd : J.PosSemidef) (hJ_ub : (c₁ • (1 : Matrix (Fin K) (Fin K) ℝ) - J).PosSemidef)
    (v w : Fin K → ℝ) :
    |v ⬝ᵥ ((A⁻¹ * J * A⁻¹) *ᵥ w)| ≤ (c₁ / c₂ ^ 2) * vecNorm v * vecNorm w := by
  have hA_inv_T : (A⁻¹)ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hA_symm.eq]
  have hbilin : v ⬝ᵥ ((A⁻¹ * J * A⁻¹) *ᵥ w) = (A⁻¹ *ᵥ v) ⬝ᵥ (J *ᵥ (A⁻¹ *ᵥ w)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← hA_inv_T, Matrix.vecMul_transpose, hA_inv_T]
  rw [hbilin]
  have hcs := abs_dotProduct_le_vecNorm_mul_vecNorm (A⁻¹ *ᵥ v) (J *ᵥ (A⁻¹ *ᵥ w))
  have hv := vecNorm_inv_mulVec_le_of_le_minSingularValue hc₂ hA_sv v
  have hw := vecNorm_inv_mulVec_le_of_le_minSingularValue hc₂ hA_sv w
  have hJw : vecNorm (J *ᵥ (A⁻¹ *ᵥ w)) ≤ c₁ * (c₂⁻¹ * vecNorm w) :=
    (vecNorm_mulVec_le_of_posSemidef_sub hJ_psd hJ_ub hc₁ (A⁻¹ *ᵥ w)).trans
      (mul_le_mul_of_nonneg_left hw hc₁)
  calc |(A⁻¹ *ᵥ v) ⬝ᵥ (J *ᵥ (A⁻¹ *ᵥ w))|
      ≤ vecNorm (A⁻¹ *ᵥ v) * vecNorm (J *ᵥ (A⁻¹ *ᵥ w)) := hcs
    _ ≤ (c₂⁻¹ * vecNorm v) * (c₁ * (c₂⁻¹ * vecNorm w)) :=
        mul_le_mul hv hJw (vecNorm_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hc₂.le) (vecNorm_nonneg v))
    _ = (c₁ / c₂ ^ 2) * vecNorm v * vecNorm w := by ring

/-- Rayleigh-quotient lower bound for a positive-semidefinite matrix $A$:
$$\sigma_{\min}(A) \|v\|^2 \le v^{\mathrm{T}} A v.$$ -/
theorem minSingularValue_mul_sq_vecNorm_le_dotProduct_mulVec_of_posSemidef {K : ℕ}
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.PosSemidef) (v : Fin K → ℝ) :
    Matrix.minSingularValue A * vecNorm v ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) := by
  rcases eq_or_ne K 0 with rfl | hK
  · have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]
  · have : NeZero K := ⟨hK⟩
    let T := Matrix.toEuclideanLin A
    have hadj : LinearMap.adjoint T = T := by
      have h1 : Matrix.toEuclideanLin Aᴴ = LinearMap.adjoint T :=
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
      rw [← h1, hA.isHermitian.eq]
    have hT_symm : T.IsSymmetric := by
      intro x y
      rw [← LinearMap.adjoint_inner_left, hadj]
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) = K := finrank_euclideanSpace_fin
    let b := hT_symm.eigenvectorBasis hn
    let μ := hT_symm.eigenvalues hn
    have hinner_eq : ∀ x y : EuclideanSpace ℝ (Fin K),
        ⟪T x, y⟫_ℝ = (WithLp.ofLp y) ⬝ᵥ (A *ᵥ WithLp.ofLp x) := by
      intro x y
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [T, mul_comm]
    have hμ_nonneg : ∀ i : Fin K, 0 ≤ μ i := by
      intro i
      have heig : T (b i) = (μ i) • b i := hT_symm.apply_eigenvectorBasis hn i
      have h1 : ⟪T (b i), b i⟫_ℝ = μ i := by
        rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one i, one_pow,
          mul_one]
      rw [← h1, hinner_eq]
      exact hA.dotProduct_mulVec_nonneg (WithLp.ofLp (b i))
    have hgram : ∀ i : Fin K, (LinearMap.adjoint T ∘ₗ T) (b i) = (μ i ^ 2) • b i := by
      intro i
      have heig : T (b i) = (μ i) • b i := hT_symm.apply_eigenvectorBasis hn i
      rw [LinearMap.comp_apply, hadj, heig, map_smul, heig, smul_smul, sq]
    have hμ2_anti : Antitone (fun i : Fin K ↦ μ i ^ 2) :=
      fun i j hij ↦ pow_le_pow_left₀ (hμ_nonneg j) (hT_symm.eigenvalues_antitone hn hij) 2
    let last : Fin K := ⟨K - 1, Nat.sub_one_lt hK⟩
    have hsv_sq : T.singularValues (K - 1) ^ 2 = μ last ^ 2 :=
      T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hμ2_anti hgram last
    have hsv_def : Matrix.minSingularValue A = T.singularValues (K - 1) := by
      rw [Matrix.minSingularValue_def, Fintype.card_fin]
    have hsv_eq : Matrix.minSingularValue A = μ last :=
      (sq_eq_sq₀ (Matrix.minSingularValue_nonneg A) (hμ_nonneg last)).mp (hsv_def ▸ hsv_sq)
    let x : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 v
    have hx_mem : x ∈ b.spanIndices Set.univ := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      simp
    have hle := hT_symm.le_re_inner_apply_self_of_mem_spanIndices hn (s := Set.univ)
      (c := μ last) (fun i _ ↦ hT_symm.eigenvalues_antitone hn (Nat.le_sub_one_of_lt i.isLt))
      hx_mem
    have hre : RCLike.re ⟪T x, x⟫_ℝ = v ⬝ᵥ (A *ᵥ v) := hinner_eq x x
    rw [← hsv_eq, ← vecNorm_eq_norm_toLp v, hre] at hle
    exact hle

/-- **$(2, 2)$ Cauchy–Schwarz integral bound for $\mathbb{E}[Z^2 W]$**: on a probability space
$(Ω, \mu)$, if $\int Z^4 \, d\mu \le A$ and $\int W^2 \, d\mu \le B$ with $A, B \ge 0$, and an
integrable function $h$ satisfies $|h(\omega)| \le C Z(\omega)^2 W(\omega)$ ($C \ge 0$), then
$$\Bigl|\int h(\omega) \, d\mu(\omega)\Bigr| \le C A^{1/2} B^{1/2}.$$ -/
theorem abs_integral_le_of_le_mul_sq_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {Z W h : Ω → ℝ} {A B C : ℝ}
    (hZ4_int : Integrable (fun ω ↦ Z ω ^ 4) μ)
    (hW2_int : Integrable (fun ω ↦ W ω ^ 2) μ)
    (hh_int : Integrable h μ)
    (hZ4_le : ∫ ω, Z ω ^ 4 ∂μ ≤ A)
    (hW2_le : ∫ ω, W ω ^ 2 ∂μ ≤ B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hh_le : ∀ ω, |h ω| ≤ C * (Z ω ^ 2 * W ω)) :
    |∫ ω, h ω ∂μ| ≤ C * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
  have haux : ∀ x y : ℝ, 0 < x → 0 < y → A ≤ x ^ 2 → B ≤ y ^ 2 →
      ∫ ω, |h ω| ∂μ ≤ C * (x * y) := by
    intro x y hx hy hAx hBy
    have hxy_pos : 0 < 2 * x * y := by positivity
    have hpoint : ∀ ω, (2 * x * y) * |h ω| ≤ C * (y ^ 2 * Z ω ^ 4 + x ^ 2 * W ω ^ 2) := by
      intro ω
      have h1 : (2 * x * y) * |h ω| ≤ (2 * x * y) * (C * (Z ω ^ 2 * W ω)) :=
        mul_le_mul_of_nonneg_left (hh_le ω) hxy_pos.le
      have h2 : C * (y ^ 2 * Z ω ^ 4 + x ^ 2 * W ω ^ 2) -
          (2 * x * y) * (C * (Z ω ^ 2 * W ω)) =
          C * (y * Z ω ^ 2 - x * W ω) ^ 2 := by ring
      have h3 : 0 ≤ C * (y * Z ω ^ 2 - x * W ω) ^ 2 := mul_nonneg hC (sq_nonneg _)
      linarith
    have hR_int : Integrable (fun ω ↦ C * (y ^ 2 * Z ω ^ 4 + x ^ 2 * W ω ^ 2)) μ :=
      ((hZ4_int.const_mul (y ^ 2)).add (hW2_int.const_mul (x ^ 2))).const_mul C
    have hint_le := integral_mono (hh_int.norm.const_mul (2 * x * y)) hR_int hpoint
    rw [integral_const_mul, integral_const_mul,
      integral_add (hZ4_int.const_mul (y ^ 2)) (hW2_int.const_mul (x ^ 2)),
      integral_const_mul, integral_const_mul] at hint_le
    have hZ_bound : y ^ 2 * ∫ ω, Z ω ^ 4 ∂μ ≤ y ^ 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_left (hZ4_le.trans hAx) (sq_nonneg y)
    have hW_bound : x ^ 2 * ∫ ω, W ω ^ 2 ∂μ ≤ x ^ 2 * y ^ 2 :=
      mul_le_mul_of_nonneg_left (hW2_le.trans hBy) (sq_nonneg x)
    have hcomb : (2 * x * y) * ∫ ω, |h ω| ∂μ ≤ (2 * x * y) * (C * (x * y)) := by
      calc (2 * x * y) * ∫ ω, |h ω| ∂μ
          ≤ C * (y ^ 2 * (∫ ω, Z ω ^ 4 ∂μ) + x ^ 2 * (∫ ω, W ω ^ 2 ∂μ)) := hint_le
        _ ≤ C * (y ^ 2 * x ^ 2 + x ^ 2 * y ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hZ_bound hW_bound) hC
        _ = (2 * x * y) * (C * (x * y)) := by ring
    exact le_of_mul_le_mul_left hcomb hxy_pos
  have hnorm_le : |∫ ω, h ω ∂μ| ≤ ∫ ω, |h ω| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm h
  have hsqrt_eq : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) = Real.sqrt A * Real.sqrt B := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [hsqrt_eq]
  refine hnorm_le.trans (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  let δ := min 1 (ε / (2 * (C + 1) * (Real.sqrt A + Real.sqrt B + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_div : δ ≤ ε / (2 * (C + 1) * (Real.sqrt A + Real.sqrt B + 1)) := min_le_right _ _
  let x := Real.sqrt A + δ
  let y := Real.sqrt B + δ
  have hx_pos : 0 < x := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg A) hδ_pos
  have hy_pos : 0 < y := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg B) hδ_pos
  have hAx : A ≤ x ^ 2 := by
    rw [← Real.sq_sqrt hA]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg A) (le_add_of_nonneg_right hδ_pos.le) 2
  have hBy : B ≤ y ^ 2 := by
    rw [← Real.sq_sqrt hB]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg B) (le_add_of_nonneg_right hδ_pos.le) 2
  have hle_xy := haux x y hx_pos hy_pos hAx hBy
  have hδ_sq : δ ^ 2 ≤ δ := by
    calc δ ^ 2 = δ * δ := sq δ
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le_one hδ_pos.le
      _ = δ := mul_one δ
  have hxy_expand : C * (x * y) ≤
      C * (Real.sqrt A * Real.sqrt B) + δ * (C * (Real.sqrt A + Real.sqrt B + 1)) := by
    dsimp [x, y]
    nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]
  have hdenom_pos : 0 < 2 * (C + 1) * (Real.sqrt A + Real.sqrt B + 1) := by positivity
  have hδ_mul : δ * (2 * (C + 1) * (Real.sqrt A + Real.sqrt B + 1)) ≤ ε :=
    (le_div_iff₀ hdenom_pos).mp hδ_le_div
  have hstrict : δ * (C * (Real.sqrt A + Real.sqrt B + 1)) < ε := by
    have hlt : C * (Real.sqrt A + Real.sqrt B + 1) <
        2 * (C + 1) * (Real.sqrt A + Real.sqrt B + 1) := by
      nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]
    calc δ * (C * (Real.sqrt A + Real.sqrt B + 1))
        < δ * (2 * (C + 1) * (Real.sqrt A + Real.sqrt B + 1)) :=
          mul_lt_mul_of_pos_left hlt hδ_pos
      _ ≤ ε := hδ_mul
  linarith

/-- **$(4, 4/3)$ Young integral bound for $\mathbb{E}[Z^3]$**: on a probability space $(Ω, \mu)$,
if $Z(\omega) \ge 0$, $\int Z^4 \, d\mu \le A$ ($A \ge 0$), and an integrable function $h$
satisfies $|h(\omega)| \le C Z(\omega)^3$ ($C \ge 0$), then
$$\Bigl|\int h(\omega) \, d\mu(\omega)\Bigr| \le C A^{3/4}.$$ -/
theorem abs_integral_le_of_le_mul_pow_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z h : Ω → ℝ} {A C : ℝ}
    (hZ4_int : Integrable (fun ω ↦ Z ω ^ 4) μ)
    (hh_int : Integrable h μ)
    (hZ4_le : ∫ ω, Z ω ^ 4 ∂μ ≤ A)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hh_le : ∀ ω, |h ω| ≤ C * Z ω ^ 3) :
    |∫ ω, h ω ∂μ| ≤ C * A ^ (3 / 4 : ℝ) := by
  have haux : ∀ x : ℝ, 0 < x → A ≤ x ^ 4 → ∫ ω, |h ω| ∂μ ≤ C * x ^ 3 := by
    intro x hx hAx
    have hx4_pos : 0 < 4 * x := by positivity
    have hpoint : ∀ ω, (4 * x) * |h ω| ≤ C * (3 * Z ω ^ 4 + x ^ 4) := by
      intro ω
      have h1 : (4 * x) * |h ω| ≤ (4 * x) * (C * Z ω ^ 3) :=
        mul_le_mul_of_nonneg_left (hh_le ω) hx4_pos.le
      have h2 : C * (3 * Z ω ^ 4 + x ^ 4) - (4 * x) * (C * Z ω ^ 3) =
          C * ((Z ω - x) ^ 2 * (2 * Z ω ^ 2 + (Z ω + x) ^ 2)) := by ring
      have h3 : 0 ≤ C * ((Z ω - x) ^ 2 * (2 * Z ω ^ 2 + (Z ω + x) ^ 2)) := by positivity
      linarith
    have hR_int : Integrable (fun ω ↦ C * (3 * Z ω ^ 4 + x ^ 4)) μ :=
      ((hZ4_int.const_mul 3).add (integrable_const (x ^ 4))).const_mul C
    have hint_le := integral_mono (hh_int.norm.const_mul (4 * x)) hR_int hpoint
    rw [integral_const_mul, integral_const_mul,
      integral_add (hZ4_int.const_mul 3) (integrable_const (x ^ 4)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hint_le
    have hZ_bound : 3 * ∫ ω, Z ω ^ 4 ∂μ ≤ 3 * x ^ 4 :=
      mul_le_mul_of_nonneg_left (hZ4_le.trans hAx) (by norm_num)
    have hcomb : (4 * x) * ∫ ω, |h ω| ∂μ ≤ (4 * x) * (C * x ^ 3) := by
      calc (4 * x) * ∫ ω, |h ω| ∂μ
          ≤ C * (3 * (∫ ω, Z ω ^ 4 ∂μ) + x ^ 4) := hint_le
        _ ≤ C * (3 * x ^ 4 + x ^ 4) :=
            mul_le_mul_of_nonneg_left (add_le_add_left hZ_bound _) hC
        _ = (4 * x) * (C * x ^ 3) := by ring
    exact le_of_mul_le_mul_left hcomb hx4_pos
  have hnorm_le : |∫ ω, h ω ∂μ| ≤ ∫ ω, |h ω| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm h
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have h0 : (0 : ℝ) ^ (3 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [h0, mul_zero]
    refine hnorm_le.trans (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    rw [ zero_add]
    let x := (ε / (2 * (C + 1))) ^ (1 / 3 : ℝ)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos (by positivity) _
    have hle_x := haux x hx_pos (by positivity)
    have hx3 : x ^ 3 = ε / (2 * (C + 1)) := by
      dsimp [x]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      have hexp : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
      rw [hexp, Real.rpow_one]
    rw [hx3] at hle_x
    have hlt : C * (ε / (2 * (C + 1))) < ε := by
      have hd : 0 < 2 * (C + 1) := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hd]
      nlinarith
    exact hle_x.trans_lt hlt
  · let x := A ^ (1 / 4 : ℝ)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hA_pos _
    have hx4 : x ^ 4 = A := by
      dsimp [x]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hA_pos.le]
      have hexp : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
      rw [hexp, Real.rpow_one]
    have hx3 : x ^ 3 = A ^ (3 / 4 : ℝ) := by
      dsimp [x]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hA_pos.le]
      norm_num
    exact hnorm_le.trans (hx3 ▸ haux x hx_pos hx4.symm.le)


end Papers.arxiv_2606_28926

end
