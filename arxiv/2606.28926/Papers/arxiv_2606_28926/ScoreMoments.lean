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
public import Papers.arxiv_2606_28926.MatrixProperties

/-!
# Demonstration Score Moment Bounds and General EER Coefficient

Formalizes the random demonstration matrices $A_n$ and $M_n$, the general expected excessive risk
(EER) decay coefficient $r(x_{\mathrm{Q}}; x^n)$, Bartlett's second identity (score covariance
equals the Fisher information matrix), and second- and fourth-moment bounds for sums and averages
of independent demonstration score vectors under the product conditional distribution from
Section III, Section IV, and the Appendix of *A Theoretical Interpretation of In-Context Learning
via Probabilistic Modeling* (Zhenyu Liu, Huaze Tang, Shao-Lun Huang, `arXiv:2606.28926v1`).

## Main declarations

* `trace_vecMulVec_mul`, `trace_vecMulVec_mul_of_isSymm`, `mul_vecMulVec_mul_transpose`,
  `mul_vecMulVec_mul_self_of_isSymm`, `trace_mul_vecMulVec_mul_mul_of_isSymm`,
  `dotProduct_mulVec_mulVec_of_isSymm`, `trace_mul_vecMulVec_mul_mul_eq_dotProduct_of_isSymm`,
  `nonsing_inv_mul_self_mul_nonsing_inv`: trace, quadratic-form, and nonsingular-inverse
  identities for rank-one outer products $v v^{\mathrm{T}}$.
* `ConditionalDensityFamily.sampleNegHessian`: the negative average log-density Hessian matrix
  $A_n = -\nabla^{\mathrm{T}} l(\underline{\alpha}_{\mathrm{true}}; Y^n)$.
* `ConditionalDensityFamily.sampleScoreGram`: the normalized demonstration score outer-product
  matrix $M_n = n \cdot l(\underline{\alpha}_{\mathrm{true}}; Y^n)
  l(\underline{\alpha}_{\mathrm{true}}; Y^n)^{\mathrm{T}}$.
* `ConditionalDensityFamily.eerCoeff`: the leading $1/n$ EER decay coefficient
  $r(x_{\mathrm{Q}}; x^n) = \frac{1}{2}\,\mathrm{tr}\{\mathbb{E}[A_n^{-1} M_n A_n^{-1} \mid x^n]
  J(\underline{\alpha}_{\mathrm{true}}; x_{\mathrm{Q}})\}$.
* `ConditionalDensityFamily.HasScoreCovarianceFIM`: Bartlett's second identity equating the
  single-demonstration score covariance matrix to the Fisher information matrix
  $J(\underline{\alpha}_{\mathrm{true}}; x_i)$.
* `ConditionalDensityFamily.integral_sampleScoreGram_apply`,
  `ConditionalDensityFamily.integral_avgScore_mul_avgScore`,
  `ConditionalDensityFamily.integral_dotProduct_mulVec_avgScore`,
  `ConditionalDensityFamily.integral_sq_vecNorm_avgScore_eq`,
  `ConditionalDensityFamily.integral_sq_vecNorm_avgScore_le`: product-measure second-moment
  identities and upper bounds for demonstration scores.
* `ConditionalDensityFamily.integral_pow_four_vecNorm_sum_score_le`,
  `ConditionalDensityFamily.integral_pow_four_vecNorm_avgScore_le`,
  `ConditionalDensityFamily.integral_sq_frobeniusNorm_sampleScoreGram_le`: product-measure
  fourth-moment bounds for sums and averages of independent demonstration scores and the squared
  Frobenius norm of $M_n$.

## Source correspondence

* Section III, Eqs. `\label{eq:def_A_n}`, `\label{eq:def_M_n}`, `\label{eq:coefficient_general}`:
  `sampleNegHessian`, `sampleScoreGram`, `eerCoeff`, `eerCoeff_eq_half_integral_trace`.
* Section III, line 275: `HasScoreCovarianceFIM`, `integral_sampleScoreGram_apply`.
* Appendix, Eq. `\label{eq:MLE_approaches_true}` (line 456) and line 489; Section IV, lines 349–351:
  `integral_dotProduct_mulVec_avgScore`, `integral_sq_vecNorm_avgScore_eq`,
  `integral_sq_vecNorm_avgScore_le`, `integral_pow_four_vecNorm_sum_score_le`,
  `integral_pow_four_vecNorm_avgScore_le`, `integral_sq_frobeniusNorm_sampleScoreGram_le`.

## Formalization notes

None. All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_28926

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal MatrixOrder NNReal

/-! ### Part 1: Outer-Product Trace Identities and Section III Matrices $A_n$, $M_n$, and $r$ -/

/-- The trace of a rank-one outer product multiplied by a matrix $A$ equals the quadratic form
$v^{\mathrm{T}} A^{\mathrm{T}} v$:
$\mathrm{tr}(v v^{\mathrm{T}} A) = v^{\mathrm{T}} A^{\mathrm{T}} v$. -/
theorem trace_vecMulVec_mul {K : ℕ} (v : Fin K → ℝ) (A : Matrix (Fin K) (Fin K) ℝ) :
    (Matrix.vecMulVec v v * A).trace = v ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- When $A$ is symmetric, $\mathrm{tr}(v v^{\mathrm{T}} A) = v^{\mathrm{T}} A v$. -/
theorem trace_vecMulVec_mul_of_isSymm {K : ℕ} (v : Fin K → ℝ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsSymm) : (Matrix.vecMulVec v v * A).trace = v ⬝ᵥ (A *ᵥ v) := by
  rw [trace_vecMulVec_mul, hA.eq]

/-- Congruent transformation of a rank-one outer product:
$B (u w^{\mathrm{T}}) C^{\mathrm{T}} = (B u) (C w)^{\mathrm{T}}$. -/
theorem mul_vecMulVec_mul_transpose {K : ℕ} (B C : Matrix (Fin K) (Fin K) ℝ) (u w : Fin K → ℝ) :
    B * Matrix.vecMulVec u w * Cᵀ = Matrix.vecMulVec (B *ᵥ u) (C *ᵥ w) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Sandwiching a rank-one outer product $v v^{\mathrm{T}}$ by a symmetric matrix $B$ yields
$(B v)(B v)^{\mathrm{T}}$. -/
theorem mul_vecMulVec_mul_self_of_isSymm {K : ℕ} {B : Matrix (Fin K) (Fin K) ℝ}
    (hB : B.IsSymm) (v : Fin K → ℝ) :
    B * Matrix.vecMulVec v v * B = Matrix.vecMulVec (B *ᵥ v) (B *ᵥ v) := by
  simpa only [hB.eq] using mul_vecMulVec_mul_transpose B B v v

/-- For a symmetric matrix $B$, any matrix $Q$, and any vector $v \in \mathbb{R}^K$,
$\mathrm{tr}(B v v^{\mathrm{T}} B Q) = (B v)^{\mathrm{T}} Q^{\mathrm{T}} (B v)$. -/
theorem trace_mul_vecMulVec_mul_mul_of_isSymm {K : ℕ} (v : Fin K → ℝ)
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (Q : Matrix (Fin K) (Fin K) ℝ) :
    (B * Matrix.vecMulVec v v * B * Q).trace = (B *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ (B *ᵥ v)) := by
  rw [mul_vecMulVec_mul_self_of_isSymm hB v, trace_vecMulVec_mul]

/-- When $B$ is symmetric, the quadratic form $(B v)^{\mathrm{T}} Q (B v)$ equals
$v^{\mathrm{T}} (B Q B) v$. -/
theorem dotProduct_mulVec_mulVec_of_isSymm {K : ℕ} (v : Fin K → ℝ)
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (Q : Matrix (Fin K) (Fin K) ℝ) :
    (B *ᵥ v) ⬝ᵥ (Q *ᵥ (B *ᵥ v)) = v ⬝ᵥ ((B * Q * B) *ᵥ v) := by
  calc (B *ᵥ v) ⬝ᵥ (Q *ᵥ (B *ᵥ v))
      = (Matrix.vecMulVec (B *ᵥ v) (B *ᵥ v) * Qᵀ).trace := by
        rw [trace_vecMulVec_mul, Matrix.transpose_transpose]
    _ = (B * Matrix.vecMulVec v v * B * Qᵀ).trace := by
        rw [mul_vecMulVec_mul_self_of_isSymm hB v]
    _ = (Matrix.vecMulVec v v * (B * Qᵀ * B)).trace := by
        rw [Matrix.mul_assoc B, Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = v ⬝ᵥ ((B * Q * B) *ᵥ v) := by
        rw [trace_vecMulVec_mul]
        have hT : (B * Qᵀ * B)ᵀ = B * Q * B := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB.eq,
            Matrix.mul_assoc]
        rw [hT]

/-- When both $B$ and $Q$ are symmetric, $\mathrm{tr}(B v v^{\mathrm{T}} B Q) =
v^{\mathrm{T}} (B Q B) v$. -/
theorem trace_mul_vecMulVec_mul_mul_eq_dotProduct_of_isSymm {K : ℕ} (v : Fin K → ℝ)
    {B Q : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (hQ : Q.IsSymm) :
    (B * Matrix.vecMulVec v v * B * Q).trace = v ⬝ᵥ ((B * Q * B) *ᵥ v) := by
  rw [trace_mul_vecMulVec_mul_mul_of_isSymm v hB Q, hQ.eq,
    dotProduct_mulVec_mulVec_of_isSymm v hB Q]

/-- For every square matrix $A$, the nonsingular inverse satisfies $A^{-1} A A^{-1} = A^{-1}$. -/
theorem nonsing_inv_mul_self_mul_nonsing_inv {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    A⁻¹ * A * A⁻¹ = A⁻¹ := by
  by_cases h : IsUnit A.det
  · rw [Matrix.nonsing_inv_mul A h, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit A h, Matrix.zero_mul, Matrix.zero_mul]

namespace ConditionalDensityFamily

variable {K : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- The negative empirical average log-density Hessian matrix
$$A_n = -\frac{1}{n} \sum_{i=1}^n \frac{\partial^2}{\partial \underline{\alpha}
  \partial \underline{\alpha}^{\mathrm{T}}} \log P_{Y|X}^{(\underline{\alpha})}(Y_i \mid x_i)
  = -\nabla^{\mathrm{T}} l(\underline{\alpha}; Y^n).$$ -/
noncomputable def sampleNegHessian (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) : Matrix (Fin K) (Fin K) ℝ :=
  -P.avgHessian αTrue x y

/-- Definitional expansion of `sampleNegHessian`. -/
theorem sampleNegHessian_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.sampleNegHessian αTrue x y = -P.avgHessian αTrue x y := by rfl

/-- Entrywise evaluation of `sampleNegHessian`. -/
@[simp, grind =] theorem sampleNegHessian_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) (j k : Fin K) :
    P.sampleNegHessian αTrue x y j k = -P.avgHessian αTrue x y j k := by rfl

/-- The empirical average Hessian equals the negation of `sampleNegHessian`:
$\nabla^{\mathrm{T}} l(\underline{\alpha}; y^n) = -A_n$. -/
theorem avgHessian_eq_neg_sampleNegHessian (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.avgHessian αTrue x y = -P.sampleNegHessian αTrue x y := by
  rw [sampleNegHessian_def, neg_neg]

/-- The minimum singular value of `sampleNegHessian` coincides with that of `avgHessian`. -/
@[simp] theorem minSingularValue_sampleNegHessian (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    Matrix.minSingularValue (P.sampleNegHessian αTrue x y) =
      Matrix.minSingularValue (P.avgHessian αTrue x y) := by
  rw [sampleNegHessian_def, minSingularValue_neg]

/-- The normalized demonstration score Gram matrix
$$M_n = \frac{1}{n} \left(\sum_{i=1}^n \frac{\partial}{\partial \underline{\alpha}}
  \log P_{Y|X}^{(\underline{\alpha})}(Y_i \mid x_i)\right)
  \left(\sum_{i=1}^n \frac{\partial}{\partial \underline{\alpha}^{\mathrm{T}}}
  \log P_{Y|X}^{(\underline{\alpha})}(Y_i \mid x_i)\right).$$ -/
noncomputable def sampleScoreGram (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) : Matrix (Fin K) (Fin K) ℝ :=
  (n : ℝ)⁻¹ • Matrix.vecMulVec (∑ i : Fin n, P.score αTrue (x i) (y i))
    (∑ i : Fin n, P.score αTrue (x i) (y i))

/-- Definitional expansion of `sampleScoreGram`. -/
theorem sampleScoreGram_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.sampleScoreGram αTrue x y =
      (n : ℝ)⁻¹ • Matrix.vecMulVec (∑ i : Fin n, P.score αTrue (x i) (y i))
        (∑ i : Fin n, P.score αTrue (x i) (y i)) := by rfl

/-- Entrywise evaluation of `sampleScoreGram`. -/
@[simp, grind =] theorem sampleScoreGram_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) (j k : Fin K) :
    P.sampleScoreGram αTrue x y j k =
      (n : ℝ)⁻¹ * ((∑ i : Fin n, P.score αTrue (x i) (y i) j) *
        (∑ i : Fin n, P.score αTrue (x i) (y i) k)) := by
  rw [sampleScoreGram_def]
  simp [Matrix.vecMulVec_apply]

/-- The matrix `sampleScoreGram` is symmetric. -/
theorem isSymm_sampleScoreGram (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    (P.sampleScoreGram αTrue x y).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, sampleScoreGram_apply]; ring

/-- The matrix `sampleScoreGram` is positive semidefinite. -/
theorem posSemidef_sampleScoreGram (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    (P.sampleScoreGram αTrue x y).PosSemidef := by
  rw [sampleScoreGram_def]
  have hvec : (Matrix.vecMulVec (∑ i : Fin n, P.score αTrue (x i) (y i))
      (∑ i : Fin n, P.score αTrue (x i) (y i))).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (∑ i : Fin n, P.score αTrue (x i) (y i))
  exact hvec.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For $n > 0$,
$M_n = n \cdot l(\underline{\alpha}; y^n) l(\underline{\alpha}; y^n)^{\mathrm{T}}$ in terms of the
empirical average score `avgScore`. -/
theorem sampleScoreGram_eq_smul_vecMulVec_avgScore (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    [NeZero n] (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    P.sampleScoreGram αTrue x y =
      (n : ℝ) • Matrix.vecMulVec (P.avgScore αTrue x y) (P.avgScore αTrue x y) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext j k
  simp only [sampleScoreGram_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, avgScore_apply,
    smul_eq_mul]
  field_simp [hn]

/-- For $n > 0$, the Frobenius norm of $M_n$ equals $n \|l(\underline{\alpha}; y^n)\|^2$. -/
theorem frobeniusNorm_sampleScoreGram (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    frobeniusNorm (P.sampleScoreGram αTrue x y) =
      (n : ℝ) * vecNorm (P.avgScore αTrue x y) ^ 2 := by
  rw [P.sampleScoreGram_eq_smul_vecMulVec_avgScore αTrue x y, frobeniusNorm_smul,
    frobeniusNorm_vecMulVec, Nat.abs_cast, sq]

/-- For $n > 0$, the squared Frobenius norm of $M_n$ equals
$n^2 \|l(\underline{\alpha}; y^n)\|^4$. -/
theorem sq_frobeniusNorm_sampleScoreGram (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    frobeniusNorm (P.sampleScoreGram αTrue x y) ^ 2 =
      (n : ℝ) ^ 2 * vecNorm (P.avgScore αTrue x y) ^ 4 := by
  rw [P.frobeniusNorm_sampleScoreGram αTrue x y]; ring

/-- The leading $1/n$ expected excessive risk (EER) decay coefficient
$$r(x_{\mathrm{Q}}; x^n) = \frac{1}{2}\,\mathrm{tr}\Bigl\{
  \mathbb{E}_{P_{Y^n|X^n}^{(\underline{\alpha}_{\mathrm{true}})}}
  \bigl[A_n^{-1} M_n A_n^{-1} \mid X^n = x^n\bigr]
  J(\underline{\alpha}_{\mathrm{true}}; x_{\mathrm{Q}})\Bigr\}.$$ -/
noncomputable def eerCoeff (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (xQ : 𝒳) (x : Fin n → 𝒳) : ℝ :=
  (1 / 2 : ℝ) *
    (Matrix.of (fun j k ↦ ∫ y : Fin n → 𝒴,
        ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
          (P.sampleNegHessian αTrue x y)⁻¹) j k
        ∂(P.jointCondMeasure αTrue x)) *
      P.fim αTrue xQ).trace

/-- Definitional expansion of `eerCoeff`. -/
theorem eerCoeff_def (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (xQ : 𝒳) (x : Fin n → 𝒳) :
    P.eerCoeff αTrue xQ x =
      (1 / 2 : ℝ) *
        (Matrix.of (fun j k ↦ ∫ y : Fin n → 𝒴,
            ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
              (P.sampleNegHessian αTrue x y)⁻¹) j k
            ∂(P.jointCondMeasure αTrue x)) *
          P.fim αTrue xQ).trace := by rfl

/-- When the entries of $A_n^{-1} M_n A_n^{-1}$ are integrable under the joint conditional
distribution, the EER decay coefficient equals half the expectation of the trace
$\mathrm{tr}(A_n^{-1} M_n A_n^{-1} J(\underline{\alpha}_{\mathrm{true}}; x_{\mathrm{Q}}))$. -/
theorem eerCoeff_eq_half_integral_trace (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (xQ : 𝒳) (x : Fin n → 𝒳)
    (hInt : ∀ j k : Fin K, Integrable (fun y : Fin n → 𝒴 ↦
      ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
        (P.sampleNegHessian αTrue x y)⁻¹) j k)
      (P.jointCondMeasure αTrue x)) :
    P.eerCoeff αTrue xQ x =
      (1 / 2 : ℝ) * ∫ y : Fin n → 𝒴,
        ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
          (P.sampleNegHessian αTrue x y)⁻¹ * P.fim αTrue xQ).trace
        ∂(P.jointCondMeasure αTrue x) := by
  rw [eerCoeff_def]
  congr 1
  simp_rw [Matrix.trace, Matrix.diag_apply]
  have hrow : ∀ j : Fin K,
      (Matrix.of (fun j k ↦ ∫ y : Fin n → 𝒴,
        ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
          (P.sampleNegHessian αTrue x y)⁻¹) j k ∂(P.jointCondMeasure αTrue x)) *
        P.fim αTrue xQ) j j =
      ∫ y : Fin n → 𝒴,
        ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
          (P.sampleNegHessian αTrue x y)⁻¹ * P.fim αTrue xQ) j j
        ∂(P.jointCondMeasure αTrue x) := by
    intro j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.of_apply, ← integral_mul_const]
    rw [← integral_finsetSum Finset.univ (fun k _ ↦ (hInt j k).mul_const (P.fim αTrue xQ k j))]
    rfl
  simp_rw [hrow]
  have hInt_diag : ∀ j : Fin K, Integrable (fun y : Fin n → 𝒴 ↦
      ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
        (P.sampleNegHessian αTrue x y)⁻¹ * P.fim αTrue xQ) j j)
      (P.jointCondMeasure αTrue x) :=
    fun j ↦ integrable_finsetSum Finset.univ fun k _ ↦ (hInt j k).mul_const (P.fim αTrue xQ k j)
  exact (integral_finsetSum Finset.univ fun j _ ↦ hInt_diag j).symm

/-! ### Part 2: Bartlett's Second Identity and Product-Measure Score Moment Bounds -/

/-- Bartlett's second identity: each single-demonstration score coordinate is square-integrable
and the score covariance matrix equals the Fisher information matrix
$J(\underline{\alpha}_{\mathrm{true}}; x_i)$. -/
def HasScoreCovarianceFIM (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) : Prop :=
  (∀ i : Fin n, ∀ k : Fin K,
      Integrable (fun y_i ↦ P.score αTrue (x i) y_i k) (P.condMeasure αTrue (x i))) ∧
    (∀ i : Fin n, ∀ j k : Fin K,
      Integrable (fun y_i ↦ P.score αTrue (x i) y_i j * P.score αTrue (x i) y_i k)
        (P.condMeasure αTrue (x i))) ∧
    ∀ i : Fin n, ∀ j k : Fin K,
      ∫ y_i, P.score αTrue (x i) y_i j * P.score αTrue (x i) y_i k
        ∂(P.condMeasure αTrue (x i)) = P.fim αTrue (x i) j k

/-- Definitional expansion of `HasScoreCovarianceFIM`. -/
theorem hasScoreCovarianceFIM_iff (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) :
    P.HasScoreCovarianceFIM αTrue x ↔
      (∀ i : Fin n, ∀ k : Fin K,
          Integrable (fun y_i ↦ P.score αTrue (x i) y_i k) (P.condMeasure αTrue (x i))) ∧
        (∀ i : Fin n, ∀ j k : Fin K,
          Integrable (fun y_i ↦ P.score αTrue (x i) y_i j * P.score αTrue (x i) y_i k)
            (P.condMeasure αTrue (x i))) ∧
        ∀ i : Fin n, ∀ j k : Fin K,
          ∫ y_i, P.score αTrue (x i) y_i j * P.score αTrue (x i) y_i k
            ∂(P.condMeasure αTrue (x i)) = P.fim αTrue (x i) j k := Iff.rfl

/-- Under Bartlett's second identity, each demonstration Fisher information matrix
$J(\underline{\alpha}_{\mathrm{true}}; x_i)$ is symmetric. -/
theorem isSymm_fim_of_hasScoreCovarianceFIM (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) (i : Fin n) :
    (P.fim αTrue (x i)).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply, ← hCov.2.2 i k j, ← hCov.2.2 i j k]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y_i ↦ mul_comm _ _)

/-- Under Bartlett's second identity, the average demonstration Fisher information matrix
$\bar{J}(\underline{\alpha}_{\mathrm{true}}; x^n)$ is symmetric. -/
theorem isSymm_avgDemFIM_of_hasScoreCovarianceFIM (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) :
    (P.avgDemFIM αTrue x).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, avgDemFIM_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (P.isSymm_fim_of_hasScoreCovarianceFIM hCov i).apply j k

/-- Under Bartlett's second identity, each demonstration Fisher information matrix
$J(\underline{\alpha}_{\mathrm{true}}; x_i)$ is positive semidefinite. -/
theorem posSemidef_fim_of_hasScoreCovarianceFIM (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) (i : Fin n) :
    (P.fim αTrue (x i)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa using P.isSymm_fim_of_hasScoreCovarianceFIM hCov i, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec]
  have hrew : (∑ j : Fin K, v j * ∑ k : Fin K, P.fim αTrue (x i) j k * v k) =
      ∫ y_i, (∑ j : Fin K, v j * P.score αTrue (x i) y_i j) ^ 2
        ∂(P.condMeasure αTrue (x i)) := by
    have h1 : ∀ j : Fin K,
        v j * (∑ k : Fin K, P.fim αTrue (x i) j k * v k) =
        ∫ y_i, (∑ k : Fin K, (v j * v k) *
          (P.score αTrue (x i) y_i j * P.score αTrue (x i) y_i k))
          ∂(P.condMeasure αTrue (x i)) := by
      intro j
      rw [Finset.mul_sum, integral_finsetSum Finset.univ
        (fun k _ ↦ (hCov.2.1 i j k).const_mul (v j * v k))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, hCov.2.2 i j k]; ring
    simp_rw [h1]
    rw [← integral_finsetSum Finset.univ (fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hCov.2.1 i j k).const_mul (v j * v k))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y_i ↦ ?_)
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew]
  exact integral_nonneg fun y_i ↦ sq_nonneg _

/-- Under Bartlett's second identity, the average demonstration Fisher information matrix
$\bar{J}(\underline{\alpha}_{\mathrm{true}}; x^n)$ is positive semidefinite. -/
theorem posSemidef_avgDemFIM_of_hasScoreCovarianceFIM (P : ConditionalDensityFamily K 𝒳 𝒴)
    {n : ℕ} {αTrue : Fin K → ℝ} {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) :
    (P.avgDemFIM αTrue x).PosSemidef := by
  rw [avgDemFIM_def]
  have hsum : (∑ i : Fin n, P.fim αTrue (x i)).PosSemidef :=
    posSemidef_sum Finset.univ fun i _ ↦ P.posSemidef_fim_of_hasScoreCovarianceFIM hCov i
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Single-demonstration squared score norm expectation:
$\mathbb{E}[\|\nabla_{\underline{\alpha}} \log P(Y_i \mid x_i)\|^2] =
\mathrm{tr}(J(\underline{\alpha}_{\mathrm{true}}; x_i))$. -/
theorem integral_sq_vecNorm_score (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) (i : Fin n) :
    ∫ y_i, vecNorm (P.score αTrue (x i) y_i) ^ 2 ∂(P.condMeasure αTrue (x i)) =
      (P.fim αTrue (x i)).trace := by
  simp_rw [sq_vecNorm, sq]
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hCov.2.1 i k k)]
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.sum_congr rfl fun k _ ↦ hCov.2.2 i k k

/-- Single-demonstration squared score norm is integrable under `HasScoreCovarianceFIM`. -/
theorem integrable_sq_vecNorm_score (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) (i : Fin n) :
    Integrable (fun y_i ↦ vecNorm (P.score αTrue (x i) y_i) ^ 2)
      (P.condMeasure αTrue (x i)) := by
  simp_rw [sq_vecNorm, sq]
  exact integrable_finsetSum Finset.univ fun k _ ↦ hCov.2.1 i k k

/-! #### Product-Measure Independence Helpers for Partial Score Sums -/

private lemma integrable_jointCondMeasure_comp_eval (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) (x : Fin n → 𝒳) (i : Fin n) {f : 𝒴 → ℝ}
    (hf : Integrable f (P.condMeasure αTrue (x i))) :
    Integrable (fun y : Fin n → 𝒴 ↦ f (y i)) (P.jointCondMeasure αTrue x) := by
  have : ∀ j : Fin n, IsProbabilityMeasure (P.condMeasure αTrue (x j)) :=
    fun j ↦ P.isProbabilityMeasure_condMeasure hαTrue (x j)
  rw [P.jointCondMeasure_def]
  exact MeasureTheory.integrable_comp_eval (μ := fun j ↦ P.condMeasure αTrue (x j)) (i := i) hf

private lemma integral_jointCondMeasure_comp_eval (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) (x : Fin n → 𝒳) (i : Fin n) {f : 𝒴 → ℝ}
    (hf : AEStronglyMeasurable f (P.condMeasure αTrue (x i))) :
    ∫ y : Fin n → 𝒴, f (y i) ∂(P.jointCondMeasure αTrue x) =
      ∫ y_i : 𝒴, f y_i ∂(P.condMeasure αTrue (x i)) := by
  have : ∀ j : Fin n, IsProbabilityMeasure (P.condMeasure αTrue (x j)) :=
    fun j ↦ P.isProbabilityMeasure_condMeasure hαTrue (x j)
  rw [P.jointCondMeasure_def]
  exact MeasureTheory.integral_comp_eval (μ := fun j ↦ P.condMeasure αTrue (x j)) (i := i) hf

private lemma integral_comp_sum_score_mul_of_notMem (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) (x : Fin n → 𝒳)
    {s : Finset (Fin n)} {a : Fin n} (ha : a ∉ s) (H : (Fin K → ℝ) → ℝ) (ψ : 𝒴 → ℝ)
    (hψ : AEStronglyMeasurable ψ (P.condMeasure αTrue (x a))) :
    ∫ y : Fin n → 𝒴,
        H (∑ i ∈ s, P.score αTrue (x i) (y i)) * ψ (y a) ∂(P.jointCondMeasure αTrue x) =
      (∫ y : Fin n → 𝒴,
          H (∑ i ∈ s, P.score αTrue (x i) (y i)) ∂(P.jointCondMeasure αTrue x)) *
        (∫ y_a : 𝒴, ψ y_a ∂(P.condMeasure αTrue (x a))) := by
  let μ : Fin n → Measure 𝒴 := fun i ↦ P.condMeasure αTrue (x i)
  have : ∀ i : Fin n, IsProbabilityMeasure (μ i) :=
    fun i ↦ P.isProbabilityMeasure_condMeasure hαTrue (x i)
  let p : Fin n → Prop := fun i ↦ i ≠ a
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ 𝒴) p
  let ν₁ := Measure.pi (fun i : Subtype p ↦ μ i)
  let ν₂ := Measure.pi (fun i : {i : Fin n // ¬p i} ↦ μ i)
  have mp : MeasurePreserving e (Measure.pi μ) (ν₁.prod ν₂) :=
    measurePreserving_piEquivPiSubtypeProd μ p
  let Φ₁ : (Subtype p → 𝒴) → ℝ := fun u ↦
    H (∑ i ∈ s.attach, P.score αTrue (x i.1) (u ⟨i.1, ne_of_mem_of_not_mem i.2 ha⟩))
  let ψ₁ : ({i : Fin n // ¬p i} → 𝒴) → ℝ := fun v ↦ ψ (v ⟨a, not_not.mpr rfl⟩)
  have hΦ_eq : ∀ y : Fin n → 𝒴, Φ₁ (e y).1 = H (∑ i ∈ s, P.score αTrue (x i) (y i)) := by
    intro y; dsimp [Φ₁, e]; congr 1
    exact Finset.sum_attach s (fun i ↦ P.score αTrue (x i) (y i))
  have hψ_eq : ∀ y : Fin n → 𝒴, ψ₁ (e y).2 = ψ (y a) := fun _ ↦ rfl
  have h1 : ∫ y : Fin n → 𝒴,
      H (∑ i ∈ s, P.score αTrue (x i) (y i)) * ψ (y a) ∂(Measure.pi μ) =
      (∫ u, Φ₁ u ∂ν₁) * (∫ v, ψ₁ v ∂ν₂) := by
    simp_rw [← hΦ_eq, ← hψ_eq]
    exact (mp.integral_comp' (fun z ↦ Φ₁ z.1 * ψ₁ z.2)).trans (integral_prod_mul Φ₁ ψ₁)
  have h2 : ∫ y : Fin n → 𝒴,
      H (∑ i ∈ s, P.score αTrue (x i) (y i)) ∂(Measure.pi μ) = ∫ u, Φ₁ u ∂ν₁ := by
    simp_rw [← hΦ_eq]
    rw [mp.integral_comp' (fun z ↦ Φ₁ z.1), integral_fun_fst, probReal_univ, one_smul]
  have h3 : ∫ y_a : 𝒴, ψ y_a ∂(μ a) = ∫ v, ψ₁ v ∂ν₂ := by
    rw [← MeasureTheory.integral_comp_eval (μ := μ) (i := a) hψ]
    simp_rw [← hψ_eq]
    rw [mp.integral_comp' (fun z ↦ ψ₁ z.2), integral_fun_snd, probReal_univ, one_smul]
  rw [P.jointCondMeasure_def]
  change ∫ y : Fin n → 𝒴, H (∑ i ∈ s, P.score αTrue (x i) (y i)) * ψ (y a) ∂(Measure.pi μ) =
    (∫ y : Fin n → 𝒴, H (∑ i ∈ s, P.score αTrue (x i) (y i)) ∂(Measure.pi μ)) *
      (∫ y_a : 𝒴, ψ y_a ∂(μ a))
  rw [h1, h2, h3]

private lemma integrable_comp_sum_score_mul_of_notMem (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) (x : Fin n → 𝒳)
    {s : Finset (Fin n)} {a : Fin n} (ha : a ∉ s) (H : (Fin K → ℝ) → ℝ) (ψ : 𝒴 → ℝ)
    (hH : Integrable (fun y : Fin n → 𝒴 ↦ H (∑ i ∈ s, P.score αTrue (x i) (y i)))
      (P.jointCondMeasure αTrue x))
    (hψ : Integrable ψ (P.condMeasure αTrue (x a))) :
    Integrable (fun y : Fin n → 𝒴 ↦ H (∑ i ∈ s, P.score αTrue (x i) (y i)) * ψ (y a))
      (P.jointCondMeasure αTrue x) := by
  let μ : Fin n → Measure 𝒴 := fun i ↦ P.condMeasure αTrue (x i)
  have : ∀ i : Fin n, IsProbabilityMeasure (μ i) :=
    fun i ↦ P.isProbabilityMeasure_condMeasure hαTrue (x i)
  let p : Fin n → Prop := fun i ↦ i ≠ a
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ 𝒴) p
  let ν₁ := Measure.pi (fun i : Subtype p ↦ μ i)
  let ν₂ := Measure.pi (fun i : {i : Fin n // ¬p i} ↦ μ i)
  have mp : MeasurePreserving e (Measure.pi μ) (ν₁.prod ν₂) :=
    measurePreserving_piEquivPiSubtypeProd μ p
  let Φ₁ : (Subtype p → 𝒴) → ℝ := fun u ↦
    H (∑ i ∈ s.attach, P.score αTrue (x i.1) (u ⟨i.1, ne_of_mem_of_not_mem i.2 ha⟩))
  let ψ₁ : ({i : Fin n // ¬p i} → 𝒴) → ℝ := fun v ↦ ψ (v ⟨a, not_not.mpr rfl⟩)
  have hΦ_eq : ∀ y : Fin n → 𝒴, Φ₁ (e y).1 = H (∑ i ∈ s, P.score αTrue (x i) (y i)) := by
    intro y; dsimp [Φ₁, e]; congr 1
    exact Finset.sum_attach s (fun i ↦ P.score αTrue (x i) (y i))
  have hψ_eq : ∀ y : Fin n → 𝒴, ψ₁ (e y).2 = ψ (y a) := fun _ ↦ rfl
  rw [P.jointCondMeasure_def] at hH ⊢
  have hH' : Integrable ((fun z : (Subtype p → 𝒴) × ({i // ¬p i} → 𝒴) ↦ Φ₁ z.1) ∘ e)
      (Measure.pi μ) :=
    hH.congr (Filter.Eventually.of_forall fun y ↦ (hΦ_eq y).symm)
  have hψ' : Integrable ((fun z : (Subtype p → 𝒴) × ({i // ¬p i} → 𝒴) ↦ ψ₁ z.2) ∘ e)
      (Measure.pi μ) :=
    MeasureTheory.integrable_comp_eval (μ := μ) (i := a) hψ
  have hΦ₁ : Integrable Φ₁ ν₁ :=
    ((mp.integrable_comp_emb e.measurableEmbedding).mp hH').of_comp_fst
      (IsProbabilityMeasure.ne_zero ν₂)
  have hψ₁ : Integrable ψ₁ ν₂ :=
    ((mp.integrable_comp_emb e.measurableEmbedding).mp hψ').of_comp_snd
      (IsProbabilityMeasure.ne_zero ν₁)
  have hprod : Integrable ((fun z : (Subtype p → 𝒴) × ({i // ¬p i} → 𝒴) ↦ Φ₁ z.1 * ψ₁ z.2) ∘ e)
      (Measure.pi μ) :=
    (mp.integrable_comp_emb e.measurableEmbedding).mpr (hΦ₁.mul_prod hψ₁)
  refine hprod.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hΦ_eq y, hψ_eq y]

/-! #### First and Second Moments of Partial Sums and Averages of Demonstration Scores -/

/-- Each coordinate of the partial sum of demonstration scores over `s` is integrable under the
joint conditional distribution. -/
theorem integrable_sum_score_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) {x : Fin n → 𝒳}
    (hCov : P.HasScoreCovarianceFIM αTrue x) (s : Finset (Fin n)) (k : Fin K) :
    Integrable (fun y : Fin n → 𝒴 ↦ ∑ i ∈ s, P.score αTrue (x i) (y i) k)
      (P.jointCondMeasure αTrue x) :=
  integrable_finsetSum s fun i _ ↦
    P.integrable_jointCondMeasure_comp_eval hαTrue x i (hCov.1 i k)

/-- Under the zero-mean score condition, the partial sum of demonstration scores over `s` has mean
zero under the joint conditional distribution. -/
theorem integral_sum_score_apply_eq_zero (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} (s : Finset (Fin n)) (k : Fin K) :
    ∫ y : Fin n → 𝒴, (∑ i ∈ s, P.score αTrue (x i) (y i) k)
      ∂(P.jointCondMeasure αTrue x) = 0 := by
  have hReg' := P.hasZeroMeanScore_iff.mp hReg
  rw [integral_finsetSum s
    (fun i _ ↦ P.integrable_jointCondMeasure_comp_eval hαTrue x i (hReg' (x i) αTrue hαTrue k).1)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [P.integral_jointCondMeasure_comp_eval hαTrue x i
      (hReg' (x i) αTrue hαTrue k).1.aestronglyMeasurable,
    (hReg' (x i) αTrue hαTrue k).2]

/-- The product of any two coordinates of the partial sum of demonstration scores over `s` is
integrable under the joint conditional distribution. -/
theorem integrable_sum_score_mul_sum_score (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) {x : Fin n → 𝒳}
    (hCov : P.HasScoreCovarianceFIM αTrue x) (s : Finset (Fin n)) (j k : Fin K) :
    Integrable (fun y : Fin n → 𝒴 ↦
      (∑ i ∈ s, P.score αTrue (x i) (y i) j) * (∑ i ∈ s, P.score αTrue (x i) (y i) k))
      (P.jointCondMeasure αTrue x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hUj : Integrable (fun y : Fin n → 𝒴 ↦ (∑ i ∈ s, P.score αTrue (x i) (y i)) j)
        (P.jointCondMeasure αTrue x) := by
      simpa [Finset.sum_apply] using P.integrable_sum_score_apply hαTrue hCov s j
    have hUk : Integrable (fun y : Fin n → 𝒴 ↦ (∑ i ∈ s, P.score αTrue (x i) (y i)) k)
        (P.jointCondMeasure αTrue x) := by
      simpa [Finset.sum_apply] using P.integrable_sum_score_apply hαTrue hCov s k
    have h1 := P.integrable_comp_sum_score_mul_of_notMem hαTrue x ha
      (fun u ↦ u j) (fun y_a ↦ P.score αTrue (x a) y_a k) hUj (hCov.1 a k)
    have h2 := P.integrable_comp_sum_score_mul_of_notMem hαTrue x ha
      (fun u ↦ u k) (fun y_a ↦ P.score αTrue (x a) y_a j) hUk (hCov.1 a j)
    have h3 := P.integrable_jointCondMeasure_comp_eval hαTrue x a (hCov.2.1 a j k)
    refine ((ih.add h1).add (h2.add h3)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_insert ha]; ring

/-- Under `HasZeroMeanScore` and `HasScoreCovarianceFIM`, the covariance of the partial sum of
demonstration scores over `s` equals the sum of Fisher information matrices over `s`. -/
theorem integral_sum_score_mul_sum_score (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x)
    (s : Finset (Fin n)) (j k : Fin K) :
    ∫ y : Fin n → 𝒴,
        (∑ i ∈ s, P.score αTrue (x i) (y i) j) * (∑ i ∈ s, P.score αTrue (x i) (y i) k)
        ∂(P.jointCondMeasure αTrue x) =
      ∑ i ∈ s, P.fim αTrue (x i) j k := by
  have hReg' := P.hasZeroMeanScore_iff.mp hReg
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hUj : Integrable (fun y : Fin n → 𝒴 ↦ (∑ i ∈ s, P.score αTrue (x i) (y i)) j)
        (P.jointCondMeasure αTrue x) := by
      simpa [Finset.sum_apply] using P.integrable_sum_score_apply hαTrue hCov s j
    have hUk : Integrable (fun y : Fin n → 𝒴 ↦ (∑ i ∈ s, P.score αTrue (x i) (y i)) k)
        (P.jointCondMeasure αTrue x) := by
      simpa [Finset.sum_apply] using P.integrable_sum_score_apply hαTrue hCov s k
    have h1 := P.integrable_comp_sum_score_mul_of_notMem hαTrue x ha
      (fun u ↦ u j) (fun y_a ↦ P.score αTrue (x a) y_a k) hUj (hCov.1 a k)
    have h2 := P.integrable_comp_sum_score_mul_of_notMem hαTrue x ha
      (fun u ↦ u k) (fun y_a ↦ P.score αTrue (x a) y_a j) hUk (hCov.1 a j)
    have h3 := P.integrable_jointCondMeasure_comp_eval hαTrue x a (hCov.2.1 a j k)
    have hInt0 := P.integrable_sum_score_mul_sum_score hαTrue hCov s j k
    have hexp : (fun y : Fin n → 𝒴 ↦
        (∑ i ∈ insert a s, P.score αTrue (x i) (y i) j) *
          (∑ i ∈ insert a s, P.score αTrue (x i) (y i) k)) =
        fun y : Fin n → 𝒴 ↦
          (((∑ i ∈ s, P.score αTrue (x i) (y i) j) * (∑ i ∈ s, P.score αTrue (x i) (y i) k)) +
            ((∑ i ∈ s, P.score αTrue (x i) (y i)) j * P.score αTrue (x a) (y a) k)) +
          (((∑ i ∈ s, P.score αTrue (x i) (y i)) k * P.score αTrue (x a) (y a) j) +
            (P.score αTrue (x a) (y a) j * P.score αTrue (x a) (y a) k)) := by
      ext y; simp only [Finset.sum_apply, Finset.sum_insert ha]; ring
    have hInt01 := integral_add (hInt0.add h1) (h2.add h3)
    simp only [Pi.add_apply] at hInt01
    rw [hexp, hInt01, integral_add hInt0 h1, integral_add h2 h3, ih]
    have hI1 : ∫ y : Fin n → 𝒴,
        (∑ i ∈ s, P.score αTrue (x i) (y i)) j * P.score αTrue (x a) (y a) k
        ∂(P.jointCondMeasure αTrue x) = 0 := by
      rw [P.integral_comp_sum_score_mul_of_notMem hαTrue x ha (fun u ↦ u j)
        (fun y_a ↦ P.score αTrue (x a) y_a k) (hCov.1 a k).aestronglyMeasurable,
        (hReg' (x a) αTrue hαTrue k).2, mul_zero]
    have hI2 : ∫ y : Fin n → 𝒴,
        (∑ i ∈ s, P.score αTrue (x i) (y i)) k * P.score αTrue (x a) (y a) j
        ∂(P.jointCondMeasure αTrue x) = 0 := by
      rw [P.integral_comp_sum_score_mul_of_notMem hαTrue x ha (fun u ↦ u k)
        (fun y_a ↦ P.score αTrue (x a) y_a j) (hCov.1 a j).aestronglyMeasurable,
        (hReg' (x a) αTrue hαTrue j).2, mul_zero]
    have hI3 : ∫ y : Fin n → 𝒴,
        P.score αTrue (x a) (y a) j * P.score αTrue (x a) (y a) k
        ∂(P.jointCondMeasure αTrue x) = P.fim αTrue (x a) j k := by
      rw [P.integral_jointCondMeasure_comp_eval hαTrue x a (hCov.2.1 a j k).aestronglyMeasurable,
        hCov.2.2 a j k]
    rw [hI1, hI2, hI3, Finset.sum_insert ha]; ring

/-- Each entry of `sampleScoreGram` is integrable under the joint conditional distribution. -/
theorem integrable_sampleScoreGram_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) {x : Fin n → 𝒳}
    (hCov : P.HasScoreCovarianceFIM αTrue x) (j k : Fin K) :
    Integrable (fun y : Fin n → 𝒴 ↦ P.sampleScoreGram αTrue x y j k)
      (P.jointCondMeasure αTrue x) := by
  simp_rw [sampleScoreGram_apply]
  exact (P.integrable_sum_score_mul_sum_score hαTrue hCov Finset.univ j k).const_mul (n : ℝ)⁻¹

/-- Conditional expectation of the score Gram matrix $M_n$:
$\mathbb{E}[M_n \mid X^n = x^n] = \bar{J}(\underline{\alpha}_{\mathrm{true}}; x^n)$. -/
theorem integral_sampleScoreGram_apply (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) (j k : Fin K) :
    ∫ y : Fin n → 𝒴, P.sampleScoreGram αTrue x y j k ∂(P.jointCondMeasure αTrue x) =
      P.avgDemFIM αTrue x j k := by
  simp_rw [sampleScoreGram_apply, integral_const_mul,
    P.integral_sum_score_mul_sum_score hReg hαTrue hCov Finset.univ j k, avgDemFIM_apply]

/-- The product of any two coordinates of `avgScore` is integrable under the joint conditional
distribution. -/
theorem integrable_avgScore_mul_avgScore (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) {x : Fin n → 𝒳}
    (hCov : P.HasScoreCovarianceFIM αTrue x) (j k : Fin K) :
    Integrable (fun y : Fin n → 𝒴 ↦ P.avgScore αTrue x y j * P.avgScore αTrue x y k)
      (P.jointCondMeasure αTrue x) := by
  have hrew : (fun y : Fin n → 𝒴 ↦ P.avgScore αTrue x y j * P.avgScore αTrue x y k) =
      fun y : Fin n → 𝒴 ↦ ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
        ((∑ i : Fin n, P.score αTrue (x i) (y i) j) *
          (∑ i : Fin n, P.score αTrue (x i) (y i) k)) := by
    ext y; simp only [avgScore_apply]; ring
  rw [hrew]
  exact (P.integrable_sum_score_mul_sum_score hαTrue hCov Finset.univ j k).const_mul _

/-- Covariance of the empirical average score vector:
$\mathbb{E}[l_j(\underline{\alpha}_{\mathrm{true}}; Y^n)
l_k(\underline{\alpha}_{\mathrm{true}}; Y^n) \mid X^n = x^n] =
\frac{1}{n} \bar{J}_{jk}(\underline{\alpha}_{\mathrm{true}}; x^n)$. -/
theorem integral_avgScore_mul_avgScore (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) (j k : Fin K) :
    ∫ y : Fin n → 𝒴, P.avgScore αTrue x y j * P.avgScore αTrue x y k
        ∂(P.jointCondMeasure αTrue x) =
      (n : ℝ)⁻¹ * P.avgDemFIM αTrue x j k := by
  have hrew : (fun y : Fin n → 𝒴 ↦ P.avgScore αTrue x y j * P.avgScore αTrue x y k) =
      fun y : Fin n → 𝒴 ↦ (n : ℝ)⁻¹ * P.sampleScoreGram αTrue x y j k := by
    ext y; simp only [avgScore_apply, sampleScoreGram_apply]; ring
  rw [hrew, integral_const_mul, P.integral_sampleScoreGram_apply hReg hαTrue hCov j k]

/-- Expectation of a deterministic quadratic form in the empirical average score vector:
$\mathbb{E}[l(\underline{\alpha}_{\mathrm{true}}; Y^n)^{\mathrm{T}} G
l(\underline{\alpha}_{\mathrm{true}}; Y^n) \mid X^n = x^n] =
\frac{1}{n}\,\mathrm{tr}(G \bar{J}(\underline{\alpha}_{\mathrm{true}}; x^n))$. -/
theorem integral_dotProduct_mulVec_avgScore (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x)
    (G : Matrix (Fin K) (Fin K) ℝ) :
    ∫ y : Fin n → 𝒴, (P.avgScore αTrue x y) ⬝ᵥ (G *ᵥ (P.avgScore αTrue x y))
        ∂(P.jointCondMeasure αTrue x) =
      (n : ℝ)⁻¹ * (G * P.avgDemFIM αTrue x).trace := by
  have hexp : (fun y : Fin n → 𝒴 ↦ (P.avgScore αTrue x y) ⬝ᵥ (G *ᵥ (P.avgScore αTrue x y))) =
      fun y : Fin n → 𝒴 ↦ ∑ j : Fin K, ∑ k : Fin K,
        G j k * (P.avgScore αTrue x y j * P.avgScore αTrue x y k) := by
    ext y; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ (fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      (P.integrable_avgScore_mul_avgScore hαTrue hCov j k).const_mul (G j k))]
  have hinner : ∀ j : Fin K,
      ∫ y : Fin n → 𝒴, (∑ k : Fin K, G j k * (P.avgScore αTrue x y j * P.avgScore αTrue x y k))
        ∂(P.jointCondMeasure αTrue x) =
      (n : ℝ)⁻¹ * ∑ k : Fin K, G j k * P.avgDemFIM αTrue x k j := by
    intro j
    rw [integral_finsetSum Finset.univ (fun k _ ↦
      (P.integrable_avgScore_mul_avgScore hαTrue hCov j k).const_mul (G j k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, P.integral_avgScore_mul_avgScore hReg hαTrue hCov j k,
      (P.isSymm_avgDemFIM_of_hasScoreCovarianceFIM hCov).apply j k]
    ring
  simp_rw [hinner, ← Finset.mul_sum]; rfl

/-- The squared Euclidean norm of the partial sum of demonstration scores over `s` is integrable
under the joint conditional distribution. -/
theorem integrable_sq_vecNorm_sum_score (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) {x : Fin n → 𝒳}
    (hCov : P.HasScoreCovarianceFIM αTrue x) (s : Finset (Fin n)) :
    Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (∑ i ∈ s, P.score αTrue (x i) (y i)) ^ 2)
      (P.jointCondMeasure αTrue x) := by
  simp_rw [sq_vecNorm, Finset.sum_apply, sq]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    P.integrable_sum_score_mul_sum_score hαTrue hCov s k k

/-- Expected squared Euclidean norm of the partial sum of demonstration scores over `s`:
$\mathbb{E}[\|\sum_{i \in s} \nabla_{\underline{\alpha}} \log P(Y_i \mid x_i)\|^2] =
\sum_{i \in s} \mathrm{tr}(J(\underline{\alpha}_{\mathrm{true}}; x_i))$. -/
theorem integral_sq_vecNorm_sum_score (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) (s : Finset (Fin n)) :
    ∫ y : Fin n → 𝒴, vecNorm (∑ i ∈ s, P.score αTrue (x i) (y i)) ^ 2
        ∂(P.jointCondMeasure αTrue x) =
      ∑ i ∈ s, (P.fim αTrue (x i)).trace := by
  simp_rw [sq_vecNorm, Finset.sum_apply, sq]
  rw [integral_finsetSum Finset.univ
    (fun k _ ↦ P.integrable_sum_score_mul_sum_score hαTrue hCov s k k)]
  simp_rw [P.integral_sum_score_mul_sum_score hReg hαTrue hCov s]
  rw [Finset.sum_comm]; rfl

/-- Under `HasBoundedFIM`, the expected squared Euclidean norm of the partial sum of demonstration
scores over `s` is bounded above by $|s| K c_1$. -/
theorem integral_sq_vecNorm_sum_score_le (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ : ℝ} (hFIM : P.HasBoundedFIM xQ x c₁)
    (hCov : P.HasScoreCovarianceFIM αTrue x) (s : Finset (Fin n)) :
    ∫ y : Fin n → 𝒴, vecNorm (∑ i ∈ s, P.score αTrue (x i) (y i)) ^ 2
        ∂(P.jointCondMeasure αTrue x) ≤
      (s.card : ℝ) * (K : ℝ) * c₁ := by
  have hFIM' := (P.hasBoundedFIM_iff xQ x c₁).mp hFIM
  rw [P.integral_sq_vecNorm_sum_score hReg hαTrue hCov s]
  calc
    ∑ i ∈ s, (P.fim αTrue (x i)).trace ≤ ∑ _i ∈ s, (K : ℝ) * c₁ :=
      Finset.sum_le_sum fun i _ ↦ trace_le_card_mul_of_posSemidef_sub (hFIM'.2.2 αTrue hαTrue i)
    _ = (s.card : ℝ) * (K : ℝ) * c₁ := by simp [mul_assoc]

/-- Exact expected squared Euclidean norm of the empirical average score vector:
$$\mathbb{E}\bigl[\|l(\underline{\alpha}_{\mathrm{true}}; Y^n)\|^2 \mid X^n = x^n\bigr] =
  \frac{1}{n^2} \sum_{i=1}^n \mathrm{tr}(J(\underline{\alpha}_{\mathrm{true}}; x_i)).$$ -/
theorem integral_sq_vecNorm_avgScore_eq (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {x : Fin n → 𝒳} (hCov : P.HasScoreCovarianceFIM αTrue x) :
    ∫ y : Fin n → 𝒴, vecNorm (P.avgScore αTrue x y) ^ 2 ∂(P.jointCondMeasure αTrue x) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, (P.fim αTrue (x i)).trace := by
  have hrew : (fun y : Fin n → 𝒴 ↦ vecNorm (P.avgScore αTrue x y) ^ 2) =
      fun y ↦ ((n : ℝ) ^ 2)⁻¹ * vecNorm (∑ i : Fin n, P.score αTrue (x i) (y i)) ^ 2 := by
    ext y
    rw [avgScore_eq_inv_smul_sum_score, vecNorm_smul, abs_inv, Nat.abs_cast, mul_pow, inv_pow]
  rw [hrew, integral_const_mul, P.integral_sq_vecNorm_sum_score hReg hαTrue hCov Finset.univ]

/-- Under `HasBoundedFIM`, the expected squared Euclidean norm of the empirical average score
vector satisfies $\mathbb{E}[\|l(\underline{\alpha}_{\mathrm{true}}; Y^n)\|^2 \mid X^n = x^n] \le
c_1 K / n$. -/
theorem integral_sq_vecNorm_avgScore_le (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ : ℝ} (hFIM : P.HasBoundedFIM xQ x c₁)
    (hCov : P.HasScoreCovarianceFIM αTrue x) :
    ∫ y : Fin n → 𝒴, vecNorm (P.avgScore αTrue x y) ^ 2 ∂(P.jointCondMeasure αTrue x) ≤
      c₁ * (K : ℝ) / (n : ℝ) := by
  have hFIM' := (P.hasBoundedFIM_iff xQ x c₁).mp hFIM
  rw [P.integral_sq_vecNorm_avgScore_eq hReg hαTrue hCov]
  have hsum : ∑ i : Fin n, (P.fim αTrue (x i)).trace ≤ (n : ℝ) * ((K : ℝ) * c₁) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      trace_le_card_mul_of_posSemidef_sub (hFIM'.2.2 αTrue hαTrue i)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    calc ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, (P.fim αTrue (x i)).trace
        ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ((K : ℝ) * c₁)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = c₁ * (K : ℝ) / (n : ℝ) := by field_simp [hn_ne]

/-! #### Fourth-Moment Bounds for Independent Demonstration Scores -/

private lemma pow_three_le_one_add_pow_four {t : ℝ} (ht : 0 ≤ t) : t ^ 3 ≤ 1 + t ^ 4 := by
  have h : 0 ≤ 1 + t ^ 4 - t ^ 3 := by
    calc
      0 ≤ (t - 1) ^ 2 * ((t + 1 / 2) ^ 2 + 3 / 4) + t := by positivity
      _ = 1 + t ^ 4 - t ^ 3 := by ring
  linarith

private lemma add_pow_four_le_eight_mul_add_pow_four (u z : ℝ) :
    (u + z) ^ 4 ≤ 8 * (u ^ 4 + z ^ 4) := by
  have h : 0 ≤ 8 * (u ^ 4 + z ^ 4) - (u + z) ^ 4 := by
    calc
      0 ≤ (u - z) ^ 4 + 6 * (u ^ 2 - z ^ 2) ^ 2 := by positivity
      _ = 8 * (u ^ 4 + z ^ 4) - (u + z) ^ 4 := by ring
  linarith

private lemma vecNorm_add_pow_four_le {K : ℕ} (u z : Fin K → ℝ) :
    vecNorm (u + z) ^ 4 ≤ 8 * (vecNorm u ^ 4 + vecNorm z ^ 4) :=
  (pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_add_le u z) 4).trans
    (add_pow_four_le_eight_mul_add_pow_four (vecNorm u) (vecNorm z))

private lemma vecNorm_add_pow_four_expand {K : ℕ} (u z : Fin K → ℝ) :
    vecNorm (u + z) ^ 4 =
      vecNorm u ^ 4 + vecNorm z ^ 4 + 2 * (vecNorm u ^ 2 * vecNorm z ^ 2) +
        4 * (u ⬝ᵥ z) ^ 2 + 4 * (vecNorm u ^ 2 * (u ⬝ᵥ z)) +
        4 * ((u ⬝ᵥ z) * vecNorm z ^ 2) := by
  have hsq : vecNorm (u + z) ^ 2 = vecNorm u ^ 2 + 2 * (u ⬝ᵥ z) + vecNorm z ^ 2 := by
    simp only [sq_vecNorm, Pi.add_apply, dotProduct, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpow4 : vecNorm (u + z) ^ 4 = (vecNorm (u + z) ^ 2) ^ 2 := by ring
  rw [hpow4, hsq]; ring

private lemma integrable_sq_vecNorm_mul_apply_of_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → Fin K → ℝ}
    (hmeas : ∀ k : Fin K, AEStronglyMeasurable (fun ω ↦ V ω k) μ)
    (hInt4 : Integrable (fun ω ↦ vecNorm (V ω) ^ 4) μ) (k : Fin K) :
    Integrable (fun ω ↦ vecNorm (V ω) ^ 2 * V ω k) μ := by
  have hmeas_sq : AEStronglyMeasurable (fun ω ↦ vecNorm (V ω) ^ 2) μ := by
    simp_rw [sq_vecNorm]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hmeas j).pow 2
  refine ((integrable_const (1 : ℝ)).add hInt4).mono' (hmeas_sq.mul (hmeas k))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    vecNorm (V ω) ^ 2 * |V ω k|
      ≤ vecNorm (V ω) ^ 2 * vecNorm (V ω) :=
        mul_le_mul_of_nonneg_left (abs_apply_le_vecNorm (V ω) k) (sq_nonneg _)
    _ = vecNorm (V ω) ^ 3 := by ring
    _ ≤ 1 + vecNorm (V ω) ^ 4 := pow_three_le_one_add_pow_four (vecNorm_nonneg (V ω))

/-- If all fourth-degree coordinate products of the single-demonstration scores are integrable,
then the fourth power of the Euclidean score norm is integrable for each demonstration. -/
theorem integrable_pow_four_vecNorm_score_of_integrable_mul (P : ConditionalDensityFamily K 𝒳 𝒴)
    {n : ℕ} {αTrue : Fin K → ℝ} {x : Fin n → 𝒳}
    (hInt : ∀ i : Fin n, ∀ j k l m : Fin K,
      Integrable (fun y_i ↦ P.score αTrue (x i) y_i j * P.score αTrue (x i) y_i k *
        P.score αTrue (x i) y_i l * P.score αTrue (x i) y_i m)
        (P.condMeasure αTrue (x i)))
    (i : Fin n) :
    Integrable (fun y_i ↦ vecNorm (P.score αTrue (x i) y_i) ^ 4)
      (P.condMeasure αTrue (x i)) := by
  have hexp : (fun y_i ↦ vecNorm (P.score αTrue (x i) y_i) ^ 4) =
      fun y_i ↦ ∑ j : Fin K, ∑ k : Fin K,
        P.score αTrue (x i) y_i j * P.score αTrue (x i) y_i j *
        P.score αTrue (x i) y_i k * P.score αTrue (x i) y_i k := by
    ext y_i
    have h4 : vecNorm (P.score αTrue (x i) y_i) ^ 4 =
        (vecNorm (P.score αTrue (x i) y_i) ^ 2) ^ 2 := by ring
    rw [h4, sq_vecNorm, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hInt i j j k k

/-- The fourth power of the Euclidean norm of the partial sum of demonstration scores over `s` is
integrable under the joint conditional distribution under `HasBoundedScoreFourthMoment`. -/
theorem integrable_pow_four_vecNorm_sum_score (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) {x : Fin n → 𝒳} {c₄ : ℝ}
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄) (s : Finset (Fin n)) :
    Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (∑ i ∈ s, P.score αTrue (x i) (y i)) ^ 4)
      (P.jointCondMeasure αTrue x) := by
  have hFourth' := (P.hasBoundedScoreFourthMoment_iff αTrue x c₄).mp hFourth
  induction s using Finset.induction_on with
  | empty => simp [vecNorm_zero]
  | insert a s ha ih =>
    have hZa := P.integrable_jointCondMeasure_comp_eval hαTrue x a (hFourth' a).1
    have hmeas : AEStronglyMeasurable
        (fun y : Fin n → 𝒴 ↦ vecNorm (∑ i ∈ insert a s, P.score αTrue (x i) (y i)) ^ 4)
        (P.jointCondMeasure αTrue x) := by
      have hsq :=
        (P.integrable_sq_vecNorm_sum_score hαTrue hCov (insert a s)).aestronglyMeasurable
      have h4 : (fun y : Fin n → 𝒴 ↦
          vecNorm (∑ i ∈ insert a s, P.score αTrue (x i) (y i)) ^ 4) =
          fun y ↦ (vecNorm (∑ i ∈ insert a s, P.score αTrue (x i) (y i)) ^ 2) ^ 2 := by
        ext y; ring
      rw [h4]; exact hsq.pow 2
    refine ((hZa.add ih).const_mul 8).mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Finset.sum_insert ha]
    exact vecNorm_add_pow_four_le (P.score αTrue (x a) (y a))
      (∑ i ∈ s, P.score αTrue (x i) (y i))

private lemma pow_four_vecNorm_avgScore (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (αTrue : Fin K → ℝ) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    vecNorm (P.avgScore αTrue x y) ^ 4 =
      ((n : ℝ) ^ 4)⁻¹ * vecNorm (∑ i : Fin n, P.score αTrue (x i) (y i)) ^ 4 := by
  rw [avgScore_eq_inv_smul_sum_score, vecNorm_smul, abs_inv, Nat.abs_cast, mul_pow, inv_pow]

/-- The fourth power of the Euclidean norm of the empirical average score vector is integrable
under the joint conditional distribution under `HasBoundedScoreFourthMoment`. -/
theorem integrable_pow_four_vecNorm_avgScore (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) {x : Fin n → 𝒳} {c₄ : ℝ}
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄) :
    Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (P.avgScore αTrue x y) ^ 4)
      (P.jointCondMeasure αTrue x) := by
  simp_rw [P.pow_four_vecNorm_avgScore αTrue x]
  exact (P.integrable_pow_four_vecNorm_sum_score hαTrue hCov hFourth Finset.univ).const_mul _

/-- Fourth-moment bound for the partial sum of demonstration scores over any finset
$s \subseteq \{1, \dots, n\}$:
$$\mathbb{E}\Bigl[\Bigl\|\sum_{i \in s} \nabla_{\underline{\alpha}}
  \log P_{Y|X}^{(\underline{\alpha}_{\mathrm{true}})}(Y_i \mid x_i)\Bigr\|^4
  \;\Big|\; X^n = x^n\Bigr] \le
  |s|^2 (K^2 + 2K) c_1^2 + |s| c_4.$$ -/
theorem integral_pow_four_vecNorm_sum_score_finset_le (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₄ : ℝ} (hFIM : P.HasBoundedFIM xQ x c₁)
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄) (s : Finset (Fin n)) :
    ∫ y : Fin n → 𝒴, vecNorm (∑ i ∈ s, P.score αTrue (x i) (y i)) ^ 4
        ∂(P.jointCondMeasure αTrue x) ≤
      (s.card : ℝ) ^ 2 * ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + (s.card : ℝ) * c₄ := by
  have hReg' := P.hasZeroMeanScore_iff.mp hReg
  have hFIM' := (P.hasBoundedFIM_iff xQ x c₁).mp hFIM
  have hFourth' := (P.hasBoundedScoreFourthMoment_iff αTrue x c₄).mp hFourth
  have : IsProbabilityMeasure (P.jointCondMeasure αTrue x) :=
    P.isProbabilityMeasure_jointCondMeasure hαTrue x
  induction s using Finset.induction_on with
  | empty => simp [vecNorm_zero]
  | insert a s ha ih =>
    have : IsProbabilityMeasure (P.condMeasure αTrue (x a)) :=
      P.isProbabilityMeasure_condMeasure hαTrue (x a)
    let U : (Fin n → 𝒴) → Fin K → ℝ := fun y ↦ ∑ i ∈ s, P.score αTrue (x i) (y i)
    let Z : 𝒴 → Fin K → ℝ := fun y_a ↦ P.score αTrue (x a) y_a
    have hUk : ∀ k : Fin K, Integrable (fun y : Fin n → 𝒴 ↦ U y k)
        (P.jointCondMeasure αTrue x) := fun k ↦ by
      simpa [U, Finset.sum_apply] using P.integrable_sum_score_apply hαTrue hCov s k
    have hInt_U4 : Integrable (fun y ↦ vecNorm (U y) ^ 4) (P.jointCondMeasure αTrue x) :=
      P.integrable_pow_four_vecNorm_sum_score hαTrue hCov hFourth s
    have hInt_Z4 : Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (Z (y a)) ^ 4)
        (P.jointCondMeasure αTrue x) :=
      P.integrable_jointCondMeasure_comp_eval hαTrue x a (hFourth' a).1
    have hInt_U2Z2 : Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (U y) ^ 2 * vecNorm (Z (y a)) ^ 2)
        (P.jointCondMeasure αTrue x) :=
      P.integrable_comp_sum_score_mul_of_notMem hαTrue x ha
        (fun u ↦ vecNorm u ^ 2) (fun y_a ↦ vecNorm (Z y_a) ^ 2)
        (P.integrable_sq_vecNorm_sum_score hαTrue hCov s) (P.integrable_sq_vecNorm_score hCov a)
    have hInt_UZ_jk : ∀ j k : Fin K,
        Integrable (fun y : Fin n → 𝒴 ↦ (U y j * U y k) * (Z (y a) j * Z (y a) k))
          (P.jointCondMeasure αTrue x) := fun j k ↦ by
      refine P.integrable_comp_sum_score_mul_of_notMem hαTrue x ha
        (fun u ↦ u j * u k) (fun y_a ↦ Z y_a j * Z y_a k) ?_ (hCov.2.1 a j k)
      simpa [Finset.sum_apply] using P.integrable_sum_score_mul_sum_score hαTrue hCov s j k
    have hexp_dot_sq : (fun y : Fin n → 𝒴 ↦ (U y ⬝ᵥ Z (y a)) ^ 2) =
        fun y ↦ ∑ j : Fin K, ∑ k : Fin K, (U y j * U y k) * (Z (y a) j * Z (y a) k) := by
      ext y; simp only [dotProduct, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hInt_dot_sq : Integrable (fun y : Fin n → 𝒴 ↦ (U y ⬝ᵥ Z (y a)) ^ 2)
        (P.jointCondMeasure αTrue x) :=
      hexp_dot_sq ▸ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hInt_UZ_jk j k
    have hInt_U2U_k : ∀ k : Fin K,
        Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (U y) ^ 2 * U y k)
          (P.jointCondMeasure αTrue x) :=
      integrable_sq_vecNorm_mul_apply_of_pow_four (fun k ↦ (hUk k).aestronglyMeasurable) hInt_U4
    have hInt_Z2Z_k : ∀ k : Fin K,
        Integrable (fun y_a : 𝒴 ↦ vecNorm (Z y_a) ^ 2 * Z y_a k)
          (P.condMeasure αTrue (x a)) :=
      integrable_sq_vecNorm_mul_apply_of_pow_four
        (fun k ↦ (hCov.1 a k).aestronglyMeasurable) (hFourth' a).1
    have hexp_U3Z : (fun y : Fin n → 𝒴 ↦ vecNorm (U y) ^ 2 * (U y ⬝ᵥ Z (y a))) =
        fun y ↦ ∑ k : Fin K, (vecNorm (U y) ^ 2 * U y k) * Z (y a) k := by
      ext y; simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hInt_U3Z_k : ∀ k : Fin K,
        Integrable (fun y : Fin n → 𝒴 ↦ (vecNorm (U y) ^ 2 * U y k) * Z (y a) k)
          (P.jointCondMeasure αTrue x) := fun k ↦
      P.integrable_comp_sum_score_mul_of_notMem hαTrue x ha
        (fun u ↦ vecNorm u ^ 2 * u k) (fun y_a ↦ Z y_a k) (hInt_U2U_k k) (hCov.1 a k)
    have hInt_U3Z : Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (U y) ^ 2 * (U y ⬝ᵥ Z (y a)))
        (P.jointCondMeasure αTrue x) :=
      hexp_U3Z ▸ integrable_finsetSum Finset.univ fun k _ ↦ hInt_U3Z_k k
    have hexp_UZ3 : (fun y : Fin n → 𝒴 ↦ (U y ⬝ᵥ Z (y a)) * vecNorm (Z (y a)) ^ 2) =
        fun y ↦ ∑ k : Fin K, U y k * (vecNorm (Z (y a)) ^ 2 * Z (y a) k) := by
      ext y; simp only [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hInt_UZ3_k : ∀ k : Fin K,
        Integrable (fun y : Fin n → 𝒴 ↦ U y k * (vecNorm (Z (y a)) ^ 2 * Z (y a) k))
          (P.jointCondMeasure αTrue x) := fun k ↦
      P.integrable_comp_sum_score_mul_of_notMem hαTrue x ha
        (fun u ↦ u k) (fun y_a ↦ vecNorm (Z y_a) ^ 2 * Z y_a k) (hUk k) (hInt_Z2Z_k k)
    have hInt_UZ3 : Integrable (fun y : Fin n → 𝒴 ↦ (U y ⬝ᵥ Z (y a)) * vecNorm (Z (y a)) ^ 2)
        (P.jointCondMeasure αTrue x) :=
      hexp_UZ3 ▸ integrable_finsetSum Finset.univ fun k _ ↦ hInt_UZ3_k k
    have hE_Z4 : ∫ y : Fin n → 𝒴, vecNorm (Z (y a)) ^ 4 ∂(P.jointCondMeasure αTrue x) ≤ c₄ := by
      rw [P.integral_jointCondMeasure_comp_eval hαTrue x a (hFourth' a).1.aestronglyMeasurable]
      exact (hFourth' a).2
    have hE_U2Z2 : ∫ y : Fin n → 𝒴, 2 * (vecNorm (U y) ^ 2 * vecNorm (Z (y a)) ^ 2)
        ∂(P.jointCondMeasure αTrue x) ≤ 2 * ((s.card : ℝ) * (K : ℝ) ^ 2 * c₁ ^ 2) := by
      rw [integral_const_mul,
        P.integral_comp_sum_score_mul_of_notMem hαTrue x ha
          (fun u ↦ vecNorm u ^ 2) (fun y_a ↦ vecNorm (Z y_a) ^ 2)
          (P.integrable_sq_vecNorm_score hCov a).aestronglyMeasurable,
        P.integral_sq_vecNorm_score hCov a]
      have hc₁ : 0 < c₁ := hFIM'.1
      have hU2_le := P.integral_sq_vecNorm_sum_score_le hReg hαTrue hFIM hCov s
      have hZ2_le : (P.fim αTrue (x a)).trace ≤ (K : ℝ) * c₁ :=
        trace_le_card_mul_of_posSemidef_sub (hFIM'.2.2 αTrue hαTrue a)
      have hZ2_nonneg : 0 ≤ (P.fim αTrue (x a)).trace :=
        (P.posSemidef_fim_of_hasScoreCovarianceFIM hCov a).trace_nonneg
      have hmul := mul_le_mul hU2_le hZ2_le hZ2_nonneg (by positivity)
      linarith
    have hE_dot_sq : ∫ y : Fin n → 𝒴, 4 * (U y ⬝ᵥ Z (y a)) ^ 2
        ∂(P.jointCondMeasure αTrue x) ≤ 4 * ((s.card : ℝ) * (K : ℝ) * c₁ ^ 2) := by
      rw [integral_const_mul, hexp_dot_sq, integral_finsetSum Finset.univ (fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hInt_UZ_jk j k)]
      have hinner : ∀ j : Fin K,
          ∫ y : Fin n → 𝒴, (∑ k : Fin K, (U y j * U y k) * (Z (y a) j * Z (y a) k))
            ∂(P.jointCondMeasure αTrue x) =
          ∑ k : Fin K, (∑ i ∈ s, P.fim αTrue (x i) j k) * P.fim αTrue (x a) k j := by
        intro j
        rw [integral_finsetSum Finset.univ (fun k _ ↦ hInt_UZ_jk j k)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hfac := P.integral_comp_sum_score_mul_of_notMem hαTrue x ha
          (fun u ↦ u j * u k) (fun y_a ↦ Z y_a j * Z y_a k)
          (hCov.2.1 a j k).aestronglyMeasurable
        rw [hfac, hCov.2.2 a j k, (P.isSymm_fim_of_hasScoreCovarianceFIM hCov a).apply j k]
        congr 1
        simpa [U, Finset.sum_apply] using
          P.integral_sum_score_mul_sum_score hReg hαTrue hCov s j k
      simp_rw [hinner]
      have htr : (∑ j : Fin K, ∑ k : Fin K,
          (∑ i ∈ s, P.fim αTrue (x i) j k) * P.fim αTrue (x a) k j) =
          ∑ i ∈ s, (P.fim αTrue (x i) * P.fim αTrue (x a)).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm, Finset.sum_comm]
      rw [htr]
      have htr_le : ∑ i ∈ s, (P.fim αTrue (x i) * P.fim αTrue (x a)).trace ≤
          (s.card : ℝ) * (K : ℝ) * c₁ ^ 2 := by
        calc
          ∑ i ∈ s, (P.fim αTrue (x i) * P.fim αTrue (x a)).trace
            ≤ ∑ _i ∈ s, (K : ℝ) * c₁ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ (trace_mul_le_card_mul_sq_of_posSemidef_sub
                (P.posSemidef_fim_of_hasScoreCovarianceFIM hCov i) (hFIM'.2.2 αTrue hαTrue i)
                (P.posSemidef_fim_of_hasScoreCovarianceFIM hCov a) (hFIM'.2.2 αTrue hαTrue a)
                hFIM'.1.le).2
          _ = (s.card : ℝ) * (K : ℝ) * c₁ ^ 2 := by simp [mul_assoc]
      linarith
    have hE_U3Z : ∫ y : Fin n → 𝒴, 4 * (vecNorm (U y) ^ 2 * (U y ⬝ᵥ Z (y a)))
        ∂(P.jointCondMeasure αTrue x) = 0 := by
      rw [integral_const_mul, hexp_U3Z, integral_finsetSum Finset.univ fun k _ ↦ hInt_U3Z_k k]
      suffices ∑ k : Fin K, ∫ y : Fin n → 𝒴, (vecNorm (U y) ^ 2 * U y k) * Z (y a) k
          ∂(P.jointCondMeasure αTrue x) = 0 by rw [this, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [P.integral_comp_sum_score_mul_of_notMem hαTrue x ha
        (fun u ↦ vecNorm u ^ 2 * u k) (fun y_a ↦ Z y_a k) (hCov.1 a k).aestronglyMeasurable,
        (hReg' (x a) αTrue hαTrue k).2, mul_zero]
    have hE_UZ3 : ∫ y : Fin n → 𝒴, 4 * ((U y ⬝ᵥ Z (y a)) * vecNorm (Z (y a)) ^ 2)
        ∂(P.jointCondMeasure αTrue x) = 0 := by
      rw [integral_const_mul, hexp_UZ3, integral_finsetSum Finset.univ fun k _ ↦ hInt_UZ3_k k]
      suffices ∑ k : Fin K, ∫ y : Fin n → 𝒴, U y k * (vecNorm (Z (y a)) ^ 2 * Z (y a) k)
          ∂(P.jointCondMeasure αTrue x) = 0 by rw [this, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hfac := P.integral_comp_sum_score_mul_of_notMem hαTrue x ha
        (fun u ↦ u k) (fun y_a ↦ vecNorm (Z y_a) ^ 2 * Z y_a k)
        (hInt_Z2Z_k k).aestronglyMeasurable
      have hU0 : ∫ y : Fin n → 𝒴, U y k ∂(P.jointCondMeasure αTrue x) = 0 := by
        simpa [U, Finset.sum_apply] using P.integral_sum_score_apply_eq_zero hReg hαTrue s k
      rw [hfac, hU0, zero_mul]
    have hfun : (fun y : Fin n → 𝒴 ↦
        vecNorm (∑ i ∈ insert a s, P.score αTrue (x i) (y i)) ^ 4) =
        fun y : Fin n → 𝒴 ↦
          ((vecNorm (U y) ^ 4 + vecNorm (Z (y a)) ^ 4) +
            (2 * (vecNorm (U y) ^ 2 * vecNorm (Z (y a)) ^ 2) + 4 * (U y ⬝ᵥ Z (y a)) ^ 2)) +
          (4 * (vecNorm (U y) ^ 2 * (U y ⬝ᵥ Z (y a))) +
            4 * ((U y ⬝ᵥ Z (y a)) * vecNorm (Z (y a)) ^ 2)) := by
      ext y
      rw [Finset.sum_insert ha, add_comm (Z (y a)) (U y),
        vecNorm_add_pow_four_expand (U y) (Z (y a))]
      ring
    have hA1 := integral_add
      ((hInt_U4.add hInt_Z4).add ((hInt_U2Z2.const_mul 2).add (hInt_dot_sq.const_mul 4)))
      ((hInt_U3Z.const_mul 4).add (hInt_UZ3.const_mul 4))
    have hA2 := integral_add (hInt_U4.add hInt_Z4)
      ((hInt_U2Z2.const_mul 2).add (hInt_dot_sq.const_mul 4))
    simp only [Pi.add_apply] at hA1 hA2
    rw [hfun, hA1, hA2, integral_add hInt_U4 hInt_Z4,
      integral_add (hInt_U2Z2.const_mul 2) (hInt_dot_sq.const_mul 4),
      integral_add (hInt_U3Z.const_mul 4) (hInt_UZ3.const_mul 4),
      hE_U3Z, hE_UZ3, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hK_nonneg : 0 ≤ ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 := by positivity
    nlinarith

/-- Fourth-moment bound for the full demonstration score sum:
$$\mathbb{E}\Bigl[\Bigl\|\sum_{i=1}^n \nabla_{\underline{\alpha}}
  \log P_{Y|X}^{(\underline{\alpha}_{\mathrm{true}})}(Y_i \mid x_i)\Bigr\|^4
  \;\Big|\; X^n = x^n\Bigr] \le
  n^2 (K^2 + 2K) c_1^2 + n c_4.$$ -/
theorem integral_pow_four_vecNorm_sum_score_le (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₄ : ℝ} (hFIM : P.HasBoundedFIM xQ x c₁)
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄) :
    ∫ y : Fin n → 𝒴, vecNorm (∑ i : Fin n, P.score αTrue (x i) (y i)) ^ 4
        ∂(P.jointCondMeasure αTrue x) ≤
      (n : ℝ) ^ 2 * ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + (n : ℝ) * c₄ := by
  simpa using P.integral_pow_four_vecNorm_sum_score_finset_le
    hReg hαTrue hFIM hCov hFourth Finset.univ

/-- Fourth-moment bound for the empirical average score vector
$l(\underline{\alpha}_{\mathrm{true}}; Y^n)$:
$$\mathbb{E}\bigl[\|l(\underline{\alpha}_{\mathrm{true}}; Y^n)\|^4 \mid X^n = x^n\bigr] \le
  \frac{1}{n^2}\left((K^2 + 2K) c_1^2 + \frac{c_4}{n}\right).$$ -/
theorem integral_pow_four_vecNorm_avgScore_le (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    [NeZero n] (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₄ : ℝ} (hFIM : P.HasBoundedFIM xQ x c₁)
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄) :
    ∫ y : Fin n → 𝒴, vecNorm (P.avgScore αTrue x y) ^ 4 ∂(P.jointCondMeasure αTrue x) ≤
      ((n : ℝ) ^ 2)⁻¹ * (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp_rw [P.pow_four_vecNorm_avgScore αTrue x, integral_const_mul]
  calc
    ((n : ℝ) ^ 4)⁻¹ * ∫ y : Fin n → 𝒴, vecNorm (∑ i : Fin n, P.score αTrue (x i) (y i)) ^ 4
        ∂(P.jointCondMeasure αTrue x)
      ≤ ((n : ℝ) ^ 4)⁻¹ *
          ((n : ℝ) ^ 2 * ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + (n : ℝ) * c₄) :=
        mul_le_mul_of_nonneg_left
          (P.integral_pow_four_vecNorm_sum_score_le hReg hαTrue hFIM hCov hFourth)
          (by positivity)
    _ = ((n : ℝ) ^ 2)⁻¹ * (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) := by
        field_simp [hn_ne]

/-- Expected squared Frobenius norm bound for the demonstration score Gram matrix $M_n$:
$$\mathbb{E}\bigl[\|M_n\|_{\mathrm{F}}^2 \mid X^n = x^n\bigr] \le
  (K^2 + 2K) c_1^2 + \frac{c_4}{n}.$$ -/
theorem integral_sq_frobeniusNorm_sampleScoreGram_le (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ}
    [NeZero n] (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₄ : ℝ} (hFIM : P.HasBoundedFIM xQ x c₁)
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄) :
    ∫ y : Fin n → 𝒴, frobeniusNorm (P.sampleScoreGram αTrue x y) ^ 2
        ∂(P.jointCondMeasure αTrue x) ≤
      ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp_rw [P.sq_frobeniusNorm_sampleScoreGram αTrue x, integral_const_mul]
  calc
    (n : ℝ) ^ 2 * ∫ y : Fin n → 𝒴, vecNorm (P.avgScore αTrue x y) ^ 4
        ∂(P.jointCondMeasure αTrue x)
      ≤ (n : ℝ) ^ 2 *
          (((n : ℝ) ^ 2)⁻¹ * (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (P.integral_pow_four_vecNorm_avgScore_le hReg hαTrue hFIM hCov hFourth)
          (sq_nonneg _)
    _ = ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ) := by field_simp [hn_ne]

end ConditionalDensityFamily

export ConditionalDensityFamily
  (sampleNegHessian sampleNegHessian_def sampleNegHessian_apply avgHessian_eq_neg_sampleNegHessian
   minSingularValue_sampleNegHessian sampleScoreGram sampleScoreGram_def sampleScoreGram_apply
   isSymm_sampleScoreGram posSemidef_sampleScoreGram sampleScoreGram_eq_smul_vecMulVec_avgScore
   frobeniusNorm_sampleScoreGram sq_frobeniusNorm_sampleScoreGram eerCoeff eerCoeff_def
   eerCoeff_eq_half_integral_trace HasScoreCovarianceFIM hasScoreCovarianceFIM_iff
   isSymm_fim_of_hasScoreCovarianceFIM isSymm_avgDemFIM_of_hasScoreCovarianceFIM
   posSemidef_fim_of_hasScoreCovarianceFIM posSemidef_avgDemFIM_of_hasScoreCovarianceFIM
   integral_sq_vecNorm_score integrable_sq_vecNorm_score integrable_sum_score_apply
   integral_sum_score_apply_eq_zero integrable_sum_score_mul_sum_score
   integral_sum_score_mul_sum_score integrable_sampleScoreGram_apply
   integral_sampleScoreGram_apply integrable_avgScore_mul_avgScore integral_avgScore_mul_avgScore
   integral_dotProduct_mulVec_avgScore integrable_sq_vecNorm_sum_score
   integral_sq_vecNorm_sum_score integral_sq_vecNorm_sum_score_le integral_sq_vecNorm_avgScore_eq
   integral_sq_vecNorm_avgScore_le integrable_pow_four_vecNorm_score_of_integrable_mul
   integrable_pow_four_vecNorm_sum_score integrable_pow_four_vecNorm_avgScore
   integral_pow_four_vecNorm_sum_score_finset_le integral_pow_four_vecNorm_sum_score_le
   integral_pow_four_vecNorm_avgScore_le integral_sq_frobeniusNorm_sampleScoreGram_le)

end Papers.arxiv_2606_28926

end
