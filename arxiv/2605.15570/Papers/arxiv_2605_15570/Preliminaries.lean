module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabenge Hamiss, Mohammed Alshahrani,
   Mujahid N. Syed, "Spectral conjugate gradient projection methods for large-scale monotone
   equations without Lipschitz continuity", arXiv:2605.15570, https://arxiv.org/abs/2605.15570v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Preliminaries and Modified Optimal Perry Scaling Matrix

This module formalizes the preliminary operator, projection, and standing-assumption infrastructure
together with the modified optimal Perry scaling matrix and its spectral analysis in Lean with
standard axioms for Kabenge Hamiss, Mohammed Alshahrani, and Mujahid N. Syed, *Spectral conjugate
gradient projection methods for large-scale monotone equations without Lipschitz continuity*
(`arXiv:2605.15570v1`):

1. **Interval and Euclidean metric projections**: the real interval clamping operator `intervalProj`
   with range, fixed-point, monotonicity, and `1`-Lipschitz bounds, and the metric projection
   `projSet` onto nonempty closed convex subsets of `EuclideanSpace ℝ (Fin n)` with variational
   characterization, distance-minimization optimality, firm non-expansiveness, `1`-Lipschitz
   continuity, and squared-norm Fejér contraction.
2. **Monotone equations and standing assumptions**: Euclidean monotonicity bridges for
   `IsMonotoneOperator`, the constrained solution set `solutionSet` and its closedness and
   convexity, nonemptiness predicate `HasNonemptySolutionSet`, and positive-constant Lipschitz
   continuity predicate `IsLipschitzMapping` (with continuity and `LipschitzWith` bridges).
3. **Modified optimal Perry scaling matrix and eigenvalue analysis**: rank-one outer-product
   matrices `outerProd`, the symmetric quasi-Newton scaling matrix `perryMatrix` and dimensionless
   secant ratios `perryRatioA` and `perryRatioB`, exact quadratic-form and trace/Frobenius-norm
   formulas, multiplicity-`(n - 2)` orthogonal eigenspace at `lam`, explicit nontrivial eigenvalues
   `perryEigPlus` and `perryEigMinus` with sum, product, sum-of-squares, and genuine eigenvector
   existence in both linearly independent and collinear regimes, and unique minimization of the
   squared eigenvalue spread by `optimalPerryParam`.

## Main declarations

- `intervalProj`, `intervalProj_def`, `intervalProj_apply`, `le_intervalProj`, `intervalProj_le`,
  `intervalProj_mem_Icc`, `intervalProj_pos`, `intervalProj_eq_self`, `intervalProj_of_le_left`,
  `intervalProj_of_right_le`, `monotone_intervalProj`, `abs_intervalProj_sub_le`,
  `lipschitzWith_one_intervalProj`, `continuous_intervalProj`: real interval clamping projection.
- `projSet`, `projSet_def`, `projSet_mem`, `projSet_eq_self`, `projSet_idem`, `continuous_projSet`,
  `inner_sub_projSet_le_zero`, `norm_projSet_sub_sq_le_inner`, `lipschitzWith_one_projSet`,
  `norm_projSet_sub_le`, `norm_projSet_sub_sq_le`, `norm_projSet_sub_le_of_mem`,
  `norm_sub_projSet_eq_iInf`, `norm_sub_projSet_le`, `eq_projSet_iff`,
  `eq_projSet_iff_forall_norm_sub_le`: Euclidean metric projection.
- `isMonotoneOperator_euclidean_iff`, `inner_sub_zero_nonneg_of_monotone`, `solutionSet`,
  `solutionSet_def`, `mem_solutionSet_iff`, `solutionSet_eq_inter_zeroSet`,
  `solutionSet_subset_left`, `solutionSet_subset_zeroSet`, `isClosed_solutionSet`,
  `convex_solutionSet`, `HasNonemptySolutionSet`, `hasNonemptySolutionSet_def`,
  `hasNonemptySolutionSet_iff`, `IsLipschitzMapping`, `isLipschitzMapping_def`,
  `isLipschitzMapping_iff`, `IsLipschitzMapping.pos`, `IsLipschitzMapping.norm_sub_le`,
  `IsLipschitzMapping.lipschitzWith`, `isLipschitzMapping_iff_lipschitzWith`,
  `IsLipschitzMapping.continuous`: constrained monotone solution sets and standing assumptions.
- `outerProd`, `outerProd_def`, `outerProd_apply`, `outerProd_mulVec`,
  `dotProduct_outerProd_mulVec`, `trace_outerProd`, `transpose_outerProd`,
  `outerProd_mul_outerProd`, `perryMatrix`, `perryMatrix_def`, `isSymm_perryMatrix`,
  `perryMatrix_mulVec`, `perryRatioA`, `perryRatioA_def`, `perryRatioB`, `perryRatioB_def`,
  `one_le_dim_of_inner_ne_zero`, `perryRatioA_pos`, `one_le_perryRatioB`,
  `dotProduct_perryMatrix_mulVec`, `dotProduct_self_perryMatrix_mulVec_self`,
  `dotProduct_self_perryMatrix_mulVec_self_pos`,
  `exists_span_quadForm_perryMatrix_counterexample`, `trace_perryMatrix`,
  `trace_transpose_mul_perryMatrix`: Perry scaling matrix, quadratic forms, and trace identities.
- `perryMatrix_mulVec_of_inner_eq_zero`, `perryMatrix_mulVec_of_mem_orthogonal`,
  `sub_two_le_finrank_orthogonal_span_pair`, `perryDiscriminant`, `perryDiscriminant_def`,
  `perryDiscriminant_nonneg`, `perryEigPlus`, `perryEigPlus_def`, `perryEigMinus`,
  `perryEigMinus_def`, `perryEigMinus_le_perryEigPlus`, `perryEigPlus_add_perryEigMinus`,
  `perryEigPlus_sub_perryEigMinus`, `perryEigPlus_mul_perryEigMinus`,
  `perryEigPlus_mul_perryEigMinus_one`, `perryEigPlus_sq_add_perryEigMinus_sq`,
  `trace_perryMatrix_eq_eig_sum`, `trace_transpose_mul_perryMatrix_eq_eig_sq_sum`,
  `exists_eigenvector_perryEigPlus_of_linearIndependent`,
  `exists_eigenvector_perryEigMinus_of_linearIndependent`, `perryRatioB_smul_eq_one`,
  `perryEig_pair_smul`, `exists_eigenvector_perryEigPlus`, `exists_eigenvector_perryEigMinus`,
  `optimalPerryParam`, `optimalPerryParam_def`, `optimalPerryParam_eq_div_perryRatioA`,
  `optimalPerryParam_one`, `optimalPerryParam_pos`, `perryEig_sub_sq`,
  `perryEig_sub_sq_optimalPerryParam`, `perryEig_sub_sq_optimalPerryParam_le`,
  `perryEig_sub_sq_eq_optimalPerryParam_iff`, `abs_perryEig_sub_optimalPerryParam_le`,
  `exists_conditionRatio_lt_at_optimalPerryParam`: Perry eigenvalue formulas, eigenvectors, and
  optimal scaling parameter.

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.15570v1`):

- Section 2, lines 113–130 & line 252: `intervalProj`, `projSet`,
  `norm_sub_projSet_le`, `eq_projSet_iff`, `eq_projSet_iff_forall_norm_sub_le`,
  `inner_sub_projSet_le_zero` (Property (a)), `norm_projSet_sub_le` and `lipschitzWith_one_projSet`
  (Property (b)), and `norm_projSet_sub_sq_le` (Property (c)).
- Definition 1 (`\label{def:mono}`, lines 118–123) and Assumptions A1–A3 (`\label{A1}`, lines
  134–146): `isMonotoneOperator_euclidean_iff`, `solutionSet`,
  `isClosed_solutionSet`, `convex_solutionSet`, `HasNonemptySolutionSet`, `IsLipschitzMapping`, and
  `IsLipschitzMapping.continuous`.
- Section 3, Eqs. (3)–(4) (`\label{eq:Qmatrix}`,
  lines 159–174): `outerProd`, `perryMatrix`, `isSymm_perryMatrix`, `perryRatioA`, `perryRatioB`,
  `one_le_perryRatioB`, `dotProduct_perryMatrix_mulVec`, and
  `dotProduct_self_perryMatrix_mulVec_self`.
- Lemma 1 (`\label{lem:trace}`, lines 176–188): `trace_perryMatrix`.
- Lemma 2 (`\label{lem:tracesq}`, lines 190–210): `trace_transpose_mul_perryMatrix`.
- Lemma 3 (`\label{lem:eigenproduct}`, lines 170, 212–225) and Remark 1:
  `perryMatrix_mulVec_of_inner_eq_zero`,
  `sub_two_le_finrank_orthogonal_span_pair`, `perryEigPlus`, `perryEigMinus`,
  `perryEigPlus_add_perryEigMinus`, `perryEigPlus_mul_perryEigMinus`,
  `perryEigPlus_mul_perryEigMinus_one`, `exists_eigenvector_perryEigPlus`, and
  `exists_eigenvector_perryEigMinus`.
- Lemma 4 (`\label{lem:optimalt}`, lines 227–243) and Remark 2: `optimalPerryParam`,
  `optimalPerryParam_eq_div_perryRatioA`, `optimalPerryParam_one`, `perryEig_sub_sq`,
  `perryEig_sub_sq_optimalPerryParam_le`, `perryEig_sub_sq_eq_optimalPerryParam_iff`, and
  `abs_perryEig_sub_optimalPerryParam_le`.

## Formalization Notes

Two minor motivation-level inaccuracies in Section 3 of `arXiv:2605.15570v1` (neither of which
affects Algorithm 1 (`GMOPCGM`), Lemma 5, or any convergence theorem, since `GMOPCGM` replaces the
raw quasi-Newton matrix step with the self-correcting diagonal multiplier `M_k` so that
`⟪G_k, p_k⟫ = -λ_k ‖G_k‖^2` holds unconditionally):

1. **Subspace quadratic-form display (`main.tex`, Section 3, lines 166–169)**: the display claims
   that for any vector `a` in `span {s_{k-1}, y_{k-1}}`,
   `a^T \tilde{Q}_k a = t_k (a^T s_{k-1})^2 / (y_{k-1}^T s_{k-1}) > 0`. In general,
   `dotProduct_perryMatrix_mulVec` shows that
   `w^T \tilde{Q}_k w = λ ‖w‖^2 - (λ / (y^T s)) (w^T s) (w^T y) + (t_k / (y^T s)) (w^T s)^2`.
   This reduces to `t_k (w^T s)^2 / (y^T s)` when `w` is a scalar multiple of `s`
   (`dotProduct_self_perryMatrix_mulVec_self`), whereas on `ℝ^2` with monotone Lipschitz increments
   `s = (1, 0)` and `y = (1, 2)` (`y^T s = 1 > 0`),
   `exists_span_quadForm_perryMatrix_counterexample` exhibits `w₁ = y - s ∈ span {s, y}` with
   `w₁^T \tilde{Q}_k w₁ = 4 ≠ 0` at `λ = 1, t_k = 1`, and `w₂ = y + s ∈ span {s, y}` with
   `w₂^T \tilde{Q}_k w₂ = -3 < 0` at `λ = 1, t_k = 1 / 4`.
2. **Terminology in Lemma 4 (`main.tex`, lines 227–239)**: Lemma 4 states in
   words that `t_k^* = λ / a` minimizes the condition number of `\tilde{Q}_k`, while its proof on
   lines 234–238 explicitly minimizes the squared eigenvalue spread
   `(η_k^+ - η_k^-)^2 = (a t_k - λ)^2 + λ^2 (b^2 - 1)` (following Sabi'u et al., 2023). We prove
   the unique minimization of `(η_k^+ - η_k^-)^2` and `|η_k^+ - η_k^-|` in
   `perryEig_sub_sq_optimalPerryParam_le` and `perryEig_sub_sq_eq_optimalPerryParam_iff`, and verify
   in `exists_conditionRatio_lt_at_optimalPerryParam` that for `λ = 1, a = 1, b = 2` on `ℝ^2` (where
   `\tilde{Q}_k` is symmetric positive definite at both `t = 1` and `t = 2`), the literal spectral
   condition ratio `η_k^+ / η_k^-` equals `5` at `t = 2`, strictly smaller than `7 + 4 √3` at
   `t_k^* = 1`.
-/

@[expose] public section

open Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2605_15570

/-! ### Section 2: Interval Clamping Projection -/

/-- Clamping projection of a real scalar `x` onto the closed interval `[a, b]`, defined by
`max a (min x b)`. -/
def intervalProj (a b x : ℝ) : ℝ :=
  max a (min x b)

/-- Definitional unfolding of `intervalProj`. -/
theorem intervalProj_def (a b x : ℝ) : intervalProj a b x = max a (min x b) :=
  rfl

/-- Simp evaluation rule for `intervalProj`. -/
@[simp, grind =]
theorem intervalProj_apply (a b x : ℝ) : intervalProj a b x = max a (min x b) :=
  rfl

/-- Lower bound `a ≤ intervalProj a b x` for every `a, b, x : ℝ`. -/
theorem le_intervalProj (a b x : ℝ) : a ≤ intervalProj a b x :=
  le_max_left a (min x b)

/-- Upper bound `intervalProj a b x ≤ b` whenever `a ≤ b`. -/
theorem intervalProj_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) : intervalProj a b x ≤ b :=
  max_le hab (min_le_right x b)

/-- Whenever `a ≤ b`, `intervalProj a b x` lies in `Set.Icc a b`. -/
theorem intervalProj_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalProj a b x ∈ Set.Icc a b :=
  ⟨le_intervalProj a b x, intervalProj_le hab x⟩

/-- Strict positivity of `intervalProj a b x` whenever `0 < a`. -/
theorem intervalProj_pos {a : ℝ} (ha : 0 < a) (b x : ℝ) : 0 < intervalProj a b x :=
  lt_of_lt_of_le ha (le_intervalProj a b x)

/-- Points already belonging to `Set.Icc a b` are fixed by `intervalProj a b`. -/
theorem intervalProj_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    intervalProj a b x = x := by
  rw [intervalProj_def, min_eq_left hx.2, max_eq_right hx.1]

/-- Below the left endpoint (`x ≤ a ≤ b`), `intervalProj a b x` evaluates to `a`. -/
theorem intervalProj_of_le_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    intervalProj a b x = a := by
  rw [intervalProj_def, min_eq_left (hx.trans hab), max_eq_left hx]

/-- Above the right endpoint (`a ≤ b ≤ x`), `intervalProj a b x` evaluates to `b`. -/
theorem intervalProj_of_right_le {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    intervalProj a b x = b := by
  rw [intervalProj_def, min_eq_right hx, max_eq_right hab]

/-- Monotonicity of `intervalProj a b` in its third argument. -/
theorem monotone_intervalProj (a b : ℝ) : Monotone (intervalProj a b) :=
  fun _ _ hxy ↦ max_le_max_left a (min_le_min_right b hxy)

/-- Non-expansiveness (`1`-Lipschitz bound) of `intervalProj a b` on `ℝ`. -/
theorem abs_intervalProj_sub_le (a b x y : ℝ) :
    |intervalProj a b x - intervalProj a b y| ≤ |x - y| := by
  have hmin : |min x b - min y b| ≤ |x - y| := by
    rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby <;>
      simp only [min_eq_left, min_eq_right, *] <;> rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  rcases le_total a (min x b) with hax | hxa <;> rcases le_total a (min y b) with hay | hya
  · simpa only [intervalProj_apply, max_eq_right hax, max_eq_right hay] using hmin
  · rw [intervalProj_def a b x, intervalProj_def a b y, max_eq_right hax, max_eq_left hya, abs_le]
    constructor <;>
      linarith [hmin, le_abs_self (min x b - min y b), neg_abs_le (min x b - min y b)]
  · rw [intervalProj_def a b x, intervalProj_def a b y, max_eq_left hxa, max_eq_right hay, abs_le]
    constructor <;>
      linarith [hmin, le_abs_self (min x b - min y b), neg_abs_le (min x b - min y b)]
  · simp [max_eq_left hxa, max_eq_left hya]

/-- `intervalProj a b` is `1`-Lipschitz continuous. -/
theorem lipschitzWith_one_intervalProj (a b : ℝ) : LipschitzWith 1 (intervalProj a b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_intervalProj_sub_le a b x y

/-- Continuity of `intervalProj a b`. -/
theorem continuous_intervalProj (a b : ℝ) : Continuous (intervalProj a b) :=
  (lipschitzWith_one_intervalProj a b).continuous

/-! ### Section 2: Euclidean Metric Projection onto Nonempty Closed Convex Sets -/

/-- Euclidean metric projection of `x : EuclideanSpace ℝ (Fin n)` onto a nonempty closed convex set
`Γ`, defined via `GameTheory.hilbertProjection`. -/
noncomputable def projSet {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection Γ hne hcl.isComplete hconv x

/-- Definitional unfolding of `projSet`. -/
theorem projSet_def {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x : EuclideanSpace ℝ (Fin n)) :
    projSet Γ hne hcl hconv x = GameTheory.hilbertProjection Γ hne hcl.isComplete hconv x :=
  rfl

/-- The projection `projSet Γ hne hcl hconv x` belongs to `Γ`. -/
theorem projSet_mem {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x : EuclideanSpace ℝ (Fin n)) :
    projSet Γ hne hcl hconv x ∈ Γ :=
  GameTheory.hilbertProjection_mem Γ hne hcl.isComplete hconv x

/-- Any point `x ∈ Γ` is fixed by `projSet Γ hne hcl hconv`. -/
@[simp]
theorem projSet_eq_self {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Γ) :
    projSet Γ hne hcl hconv x = x :=
  GameTheory.hilbertProjection_eq_self hne hcl.isComplete hconv hx

/-- Idempotence of `projSet`. -/
@[simp]
theorem projSet_idem {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x : EuclideanSpace ℝ (Fin n)) :
    projSet Γ hne hcl hconv (projSet Γ hne hcl hconv x) = projSet Γ hne hcl hconv x :=
  GameTheory.hilbertProjection_idem Γ hne hcl.isComplete hconv x

/-- Obtuse-angle variational inequality for `projSet`: for all `x` and all `y ∈ Γ`,
`⟪x - projSet Γ hne hcl hconv x, y - projSet Γ hne hcl hconv x⟫_ℝ ≤ 0`. -/
theorem inner_sub_projSet_le_zero {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Γ) :
    ⟪x - projSet Γ hne hcl hconv x, y - projSet Γ hne hcl hconv x⟫_ℝ ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero hne hcl.isComplete hconv x hy

/-- Firm non-expansiveness of `projSet`. -/
theorem norm_projSet_sub_sq_le_inner {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Γ.Nonempty) (hcl : IsClosed Γ) (hconv : Convex ℝ Γ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖projSet Γ hne hcl hconv x - projSet Γ hne hcl hconv y‖ ^ 2 ≤
      ⟪x - y, projSet Γ hne hcl hconv x - projSet Γ hne hcl hconv y⟫_ℝ :=
  GameTheory.norm_hilbertProjection_sub_sq_le_inner hne hcl.isComplete hconv x y

/-- `1`-Lipschitz continuity of `projSet`. -/
theorem lipschitzWith_one_projSet {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) :
    LipschitzWith 1 (projSet Γ hne hcl hconv) :=
  GameTheory.lipschitzWith_one_hilbertProjection Γ hne hcl.isComplete hconv

/-- Continuity of `projSet`. -/
theorem continuous_projSet {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) :
    Continuous (projSet Γ hne hcl hconv) :=
  (lipschitzWith_one_projSet Γ hne hcl hconv).continuous

/-- Non-expansiveness of `projSet` in Euclidean norm:
`‖projSet Γ hne hcl hconv x - projSet Γ hne hcl hconv y‖ ≤ ‖x - y‖`. -/
theorem norm_projSet_sub_le {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖projSet Γ hne hcl hconv x - projSet Γ hne hcl hconv y‖ ≤ ‖x - y‖ := by
  have hlip := (lipschitzWith_one_projSet Γ hne hcl hconv).dist_le_mul x y
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hlip

/-- Squared-distance Fejér contraction of `projSet` toward any point `y ∈ Γ`:
`‖projSet Γ hne hcl hconv x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖x - projSet Γ hne hcl hconv x‖ ^ 2`. -/
theorem norm_projSet_sub_sq_le {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Γ) :
    ‖projSet Γ hne hcl hconv x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖x - projSet Γ hne hcl hconv x‖ ^ 2 :=
  MonotoneEquation.norm_hilbertProjection_sub_sq_le hne hcl.isComplete hconv x hy

/-- Distance non-expansion of `projSet` toward any point `y ∈ Γ`. -/
theorem norm_projSet_sub_le_of_mem {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Γ) :
    ‖projSet Γ hne hcl hconv x - y‖ ≤ ‖x - y‖ :=
  MonotoneEquation.norm_hilbertProjection_sub_le hne hcl.isComplete hconv x hy

/-- `projSet` attains the infimum Euclidean distance from `x` to `Γ`. -/
theorem norm_sub_projSet_eq_iInf {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - projSet Γ hne hcl hconv x‖ = ⨅ y : ↥Γ, ‖x - y.1‖ :=
  GameTheory.norm_sub_hilbertProjection_eq_iInf Γ hne hcl.isComplete hconv x

/-- Distance-minimizing optimality of `projSet`: `‖projSet Γ hne hcl hconv x - x‖ ≤ ‖y - x‖` for
every `y ∈ Γ`. -/
theorem norm_sub_projSet_le {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Γ) :
    ‖projSet Γ hne hcl hconv x - x‖ ≤ ‖y - x‖ := by
  have hsq := norm_projSet_sub_sq_le hne hcl hconv x hy
  rw [norm_sub_rev (projSet Γ hne hcl hconv x) x, norm_sub_rev y x]
  nlinarith [norm_nonneg (x - projSet Γ hne hcl hconv x), norm_nonneg (x - y),
    sq_nonneg ‖projSet Γ hne hcl hconv x - y‖]

/-- Variational characterization of `projSet`: `p = projSet Γ hne hcl hconv x` if and only if
`p ∈ Γ` and `⟪x - p, y - p⟫_ℝ ≤ 0` for all `y ∈ Γ`. -/
theorem eq_projSet_iff {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hne : Γ.Nonempty)
    (hcl : IsClosed Γ) (hconv : Convex ℝ Γ) {x p : EuclideanSpace ℝ (Fin n)} :
    p = projSet Γ hne hcl hconv x ↔ p ∈ Γ ∧ ∀ y ∈ Γ, ⟪x - p, y - p⟫_ℝ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hne hcl.isComplete hconv

/-- Minimum-distance characterization of `projSet`: `p = projSet Γ hne hcl hconv x` if and only if
`p ∈ Γ` and `‖p - x‖ ≤ ‖y - x‖` for all `y ∈ Γ`. -/
theorem eq_projSet_iff_forall_norm_sub_le {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Γ.Nonempty) (hcl : IsClosed Γ) (hconv : Convex ℝ Γ)
    {x p : EuclideanSpace ℝ (Fin n)} :
    p = projSet Γ hne hcl hconv x ↔ p ∈ Γ ∧ ∀ y ∈ Γ, ‖p - x‖ ≤ ‖y - x‖ := by
  refine ⟨?_, fun ⟨hp, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨projSet_mem Γ hne hcl hconv x, fun _ hy ↦ norm_sub_projSet_le hne hcl hconv x hy⟩
  · set q := projSet Γ hne hcl hconv x
    have hqp : ‖q - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 - ‖x - q‖ ^ 2 :=
      norm_projSet_sub_sq_le hne hcl hconv x hp
    have hle : ‖p - x‖ ≤ ‖q - x‖ := hmin q (projSet_mem Γ hne hcl hconv x)
    have hsq_le : ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by
      rw [norm_sub_rev x p, norm_sub_rev x q]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hzero : ‖q - p‖ = 0 := by
      nlinarith [norm_nonneg (q - p), sq_nonneg ‖q - p‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-! ### Section 2: Monotonicity, Constrained Solution Set, and Standing Assumptions -/

/-- Characterization of `IsMonotoneOperator` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isMonotoneOperator_euclidean_iff {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsMonotoneOperator G ↔ ∀ x y : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪G x - G y, x - y⟫_ℝ :=
  isMonotoneOperator_iff

/-- For a monotone operator `G` on `EuclideanSpace ℝ (Fin n)` and any zero `G xStar = 0`,
`0 ≤ ⟪G z, z - xStar⟫_ℝ` for every `z`. -/
theorem inner_sub_zero_nonneg_of_monotone {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hG : IsMonotoneOperator G)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : G xStar = 0) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪G z, z - xStar⟫_ℝ := by
  have hm := isMonotoneOperator_iff.mp hG z xStar
  rwa [hx, sub_zero] at hm

/-- Constrained solution set `{x ∈ Γ | G x = 0}` of a monotone equation system on `Γ`. -/
def solutionSet {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Γ | G x = 0}

/-- Definitional unfolding of `solutionSet`. -/
theorem solutionSet_def {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    solutionSet Γ G = {x ∈ Γ | G x = 0} :=
  rfl

/-- Membership characterization for `solutionSet`. -/
@[simp, grind =]
theorem mem_solutionSet_iff {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ solutionSet Γ G ↔ x ∈ Γ ∧ G x = 0 :=
  Iff.rfl

/-- `solutionSet Γ G` equals the intersection `Γ ∩ MonotoneEquation.zeroSet G`. -/
theorem solutionSet_eq_inter_zeroSet {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    solutionSet Γ G = Γ ∩ MonotoneEquation.zeroSet G := by
  ext x
  simp

/-- Inclusion `solutionSet Γ G ⊆ Γ`. -/
theorem solutionSet_subset_left {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    solutionSet Γ G ⊆ Γ :=
  fun _ hx ↦ hx.1

/-- Inclusion `solutionSet Γ G ⊆ MonotoneEquation.zeroSet G`. -/
theorem solutionSet_subset_zeroSet {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    solutionSet Γ G ⊆ MonotoneEquation.zeroSet G :=
  fun _ hx ↦ MonotoneEquation.mem_zeroSet_iff.mpr hx.2

/-- Closedness of `solutionSet Γ G` when `Γ` is closed and `G` is continuous. -/
theorem isClosed_solutionSet {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hcl : IsClosed Γ)
    (hcont : Continuous G) : IsClosed (solutionSet Γ G) := by
  rw [solutionSet_eq_inter_zeroSet]
  exact hcl.inter (MonotoneEquation.isClosed_zeroSet hcont)

/-- Convexity of `solutionSet Γ G` when `Γ` is convex and `G` is monotone and continuous. -/
theorem convex_solutionSet {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hconv : Convex ℝ Γ)
    (hmono : IsMonotoneOperator G) (hcont : Continuous G) :
    Convex ℝ (solutionSet Γ G) := by
  rw [solutionSet_eq_inter_zeroSet]
  exact hconv.inter (MonotoneEquation.convex_zeroSet hmono hcont)

/-- Standing nonemptiness predicate for the constrained solution set `solutionSet Γ G`. -/
def HasNonemptySolutionSet {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (solutionSet Γ G).Nonempty

/-- Definitional unfolding of `HasNonemptySolutionSet`. -/
theorem hasNonemptySolutionSet_def {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    HasNonemptySolutionSet Γ G = (solutionSet Γ G).Nonempty :=
  rfl

/-- Equivalence characterization for `HasNonemptySolutionSet`. -/
@[simp, grind =]
theorem hasNonemptySolutionSet_iff {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    HasNonemptySolutionSet Γ G ↔ ∃ x ∈ Γ, G x = 0 :=
  Iff.rfl

/-- Positive-constant Lipschitz continuity of `G : EuclideanSpace ℝ (Fin n) →
EuclideanSpace ℝ (Fin n)`: `0 < L` and `‖G x - G y‖ ≤ L * ‖x - y‖` for all `x, y`. -/
def IsLipschitzMapping {n : ℕ} (L : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < L ∧ ∀ x y : EuclideanSpace ℝ (Fin n), ‖G x - G y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `IsLipschitzMapping`. -/
theorem isLipschitzMapping_def {n : ℕ} (L : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsLipschitzMapping L G =
      (0 < L ∧ ∀ x y : EuclideanSpace ℝ (Fin n), ‖G x - G y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Equivalence characterization for `IsLipschitzMapping`. -/
@[simp, grind =]
theorem isLipschitzMapping_iff {n : ℕ} {L : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsLipschitzMapping L G ↔
      0 < L ∧ ∀ x y : EuclideanSpace ℝ (Fin n), ‖G x - G y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Positivity of the Lipschitz constant from `IsLipschitzMapping L G`. -/
theorem IsLipschitzMapping.pos {n : ℕ} {L : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hL : IsLipschitzMapping L G) :
    0 < L :=
  hL.1

/-- Norm-difference inequality from `IsLipschitzMapping L G`. -/
theorem IsLipschitzMapping.norm_sub_le {n : ℕ} {L : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hL : IsLipschitzMapping L G)
    (x y : EuclideanSpace ℝ (Fin n)) : ‖G x - G y‖ ≤ L * ‖x - y‖ :=
  hL.2 x y

/-- Bridge from `IsLipschitzMapping L G` to Mathlib's `LipschitzWith (Real.toNNReal L) G`. -/
theorem IsLipschitzMapping.lipschitzWith {n : ℕ} {L : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hL : IsLipschitzMapping L G) :
    LipschitzWith (Real.toNNReal L) G := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.pos.le]
  exact hL.norm_sub_le x y

/-- Equivalence between `IsLipschitzMapping L G` and `0 < L ∧ LipschitzWith (Real.toNNReal L) G`. -/
theorem isLipschitzMapping_iff_lipschitzWith {n : ℕ} {L : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsLipschitzMapping L G ↔ 0 < L ∧ LipschitzWith (Real.toNNReal L) G := by
  refine ⟨fun hL ↦ ⟨hL.pos, hL.lipschitzWith⟩, fun ⟨hpos, hlip⟩ ↦ ⟨hpos, fun x y ↦ ?_⟩⟩
  have hdist := hlip.dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hpos.le] at hdist

/-- Every mapping satisfying `IsLipschitzMapping L G` is continuous. -/
theorem IsLipschitzMapping.continuous {n : ℕ} {L : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hL : IsLipschitzMapping L G) :
    Continuous G :=
  hL.lipschitzWith.continuous

/-! ### Section 3: Rank-One Outer Products and Modified Optimal Perry Matrix -/

private lemma dotProduct_ofLp_eq_inner {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    dotProduct u.ofLp v.ofLp = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Rank-one outer-product matrix `u vᵀ` on `EuclideanSpace ℝ (Fin n)`. -/
def outerProd {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u.ofLp i * v.ofLp j

/-- Definitional unfolding of `outerProd`. -/
theorem outerProd_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    outerProd u v = Matrix.of fun i j ↦ u.ofLp i * v.ofLp j :=
  rfl

/-- Entrywise evaluation of `outerProd`. -/
@[simp, grind =]
theorem outerProd_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    outerProd u v i j = u.ofLp i * v.ofLp j :=
  rfl

/-- Matrix-vector product `(u vᵀ) w = ⟪v, w⟫_ℝ • u`. -/
theorem outerProd_mulVec {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) :
    outerProd u v *ᵥ w.ofLp = ⟪v, w⟫_ℝ • u.ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outerProd_apply, Pi.smul_apply, smul_eq_mul,
    ← dotProduct_ofLp_eq_inner]
  calc
    ∑ j : Fin n, u.ofLp i * v.ofLp j * w.ofLp j
        = u.ofLp i * ∑ j : Fin n, v.ofLp j * w.ofLp j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin n, v.ofLp j * w.ofLp j) * u.ofLp i := mul_comm _ _

/-- Bilinear form identity `xᵀ ((u vᵀ) w) = ⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ`. -/
theorem dotProduct_outerProd_mulVec {n : ℕ} (x u v w : EuclideanSpace ℝ (Fin n)) :
    dotProduct x.ofLp (outerProd u v *ᵥ w.ofLp) = ⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ := by
  rw [outerProd_mulVec, dotProduct_smul, dotProduct_ofLp_eq_inner, smul_eq_mul, mul_comm]

/-- Trace of a rank-one outer product: `Matrix.trace (outerProd u v) = ⟪u, v⟫_ℝ`. -/
theorem trace_outerProd {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    Matrix.trace (outerProd u v) = ⟪u, v⟫_ℝ := by
  rw [← dotProduct_ofLp_eq_inner]
  rfl

/-- Transpose of a rank-one outer product: `(outerProd u v)ᵀ = outerProd v u`. -/
theorem transpose_outerProd {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    (outerProd u v)ᵀ = outerProd v u := by
  ext i j
  simp [mul_comm]

/-- Product of two rank-one outer products: `(u vᵀ)(w zᵀ) = ⟪v, w⟫_ℝ • (u zᵀ)`. -/
theorem outerProd_mul_outerProd {n : ℕ} (u v w z : EuclideanSpace ℝ (Fin n)) :
    outerProd u v * outerProd w z = ⟪v, w⟫_ℝ • outerProd u z := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.smul_apply, smul_eq_mul,
    ← dotProduct_ofLp_eq_inner, dotProduct]
  calc
    ∑ k : Fin n, u.ofLp i * v.ofLp k * (w.ofLp k * z.ofLp j)
        = (∑ k : Fin n, v.ofLp k * w.ofLp k) * (u.ofLp i * z.ofLp j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = _ := rfl

/-- Modified Perry scaling matrix
`λ I - (λ / 2 / ⟪y, s⟫_ℝ) y sᵀ - (λ / 2 / ⟪y, s⟫_ℝ) s yᵀ + (t / ⟪y, s⟫_ℝ) s sᵀ`. -/
noncomputable def perryMatrix {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    - (lam / 2 / ⟪y, s⟫_ℝ) • outerProd y s
    - (lam / 2 / ⟪y, s⟫_ℝ) • outerProd s y
    + (t / ⟪y, s⟫_ℝ) • outerProd s s

/-- Definitional unfolding of `perryMatrix`. -/
theorem perryMatrix_def {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    perryMatrix lam t s y =
      lam • (1 : Matrix (Fin n) (Fin n) ℝ)
        - (lam / 2 / ⟪y, s⟫_ℝ) • outerProd y s
        - (lam / 2 / ⟪y, s⟫_ℝ) • outerProd s y
        + (t / ⟪y, s⟫_ℝ) • outerProd s s :=
  rfl

/-- Symmetry of `perryMatrix`: `(perryMatrix lam t s y)ᵀ = perryMatrix lam t s y`. -/
theorem isSymm_perryMatrix {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    (perryMatrix lam t s y)ᵀ = perryMatrix lam t s y := by
  rw [perryMatrix_def, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, transpose_outerProd, transpose_outerProd, transpose_outerProd,
    sub_right_comm]

/-- Matrix-vector action of `perryMatrix` on `w : EuclideanSpace ℝ (Fin n)`. -/
theorem perryMatrix_mulVec {n : ℕ} (lam t : ℝ) (s y w : EuclideanSpace ℝ (Fin n)) :
    perryMatrix lam t s y *ᵥ w.ofLp =
      lam • w.ofLp
        - ((lam / 2 / ⟪y, s⟫_ℝ) * ⟪s, w⟫_ℝ) • y.ofLp
        - ((lam / 2 / ⟪y, s⟫_ℝ) * ⟪y, w⟫_ℝ) • s.ofLp
        + ((t / ⟪y, s⟫_ℝ) * ⟪s, w⟫_ℝ) • s.ofLp := by
  rw [perryMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, outerProd_mulVec, outerProd_mulVec, outerProd_mulVec,
    smul_smul, smul_smul, smul_smul]

/-- Secant-step norm ratio `a = ‖s‖ ^ 2 / ⟪s, y⟫_ℝ`. -/
noncomputable def perryRatioA {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖s‖ ^ 2 / ⟪s, y⟫_ℝ

/-- Definitional unfolding of `perryRatioA`. -/
theorem perryRatioA_def {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) :
    perryRatioA s y = ‖s‖ ^ 2 / ⟪s, y⟫_ℝ :=
  rfl

/-- Dimensionless Cauchy–Schwarz secant ratio `b = (‖s‖ * ‖y‖) / ⟪s, y⟫_ℝ`. -/
noncomputable def perryRatioB {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖s‖ * ‖y‖) / ⟪s, y⟫_ℝ

/-- Definitional unfolding of `perryRatioB`. -/
theorem perryRatioB_def {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) :
    perryRatioB s y = (‖s‖ * ‖y‖) / ⟪s, y⟫_ℝ :=
  rfl

private lemma ne_zero_of_inner_ne_zero {n : ℕ} {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : ⟪s, y⟫_ℝ ≠ 0) : s ≠ 0 ∧ y ≠ 0 := by
  refine ⟨fun hs ↦ hsy (by simp [hs]), fun hy ↦ hsy (by simp [hy])⟩

/-- Nonvanishing inner product `⟪s, y⟫_ℝ ≠ 0` on `EuclideanSpace ℝ (Fin n)` forces `1 ≤ n`. -/
theorem one_le_dim_of_inner_ne_zero {n : ℕ} {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : ⟪s, y⟫_ℝ ≠ 0) : 1 ≤ n := by
  by_contra! hn
  have hn0 : n = 0 := Nat.lt_one_iff.mp hn
  subst hn0
  exact (ne_zero_of_inner_ne_zero hsy).1 (Subsingleton.elim s 0)

/-- Strict positivity of `perryRatioA s y` when `0 < ⟪s, y⟫_ℝ`. -/
theorem perryRatioA_pos {n : ℕ} {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    0 < perryRatioA s y := by
  have hs : s ≠ 0 := (ne_zero_of_inner_ne_zero hsy.ne').1
  exact div_pos (pow_pos (norm_pos_iff.mpr hs) 2) hsy

/-- Cauchy–Schwarz lower bound `1 ≤ perryRatioB s y` whenever `0 < ⟪s, y⟫_ℝ`. -/
theorem one_le_perryRatioB {n : ℕ} {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    1 ≤ perryRatioB s y :=
  (one_le_div hsy).mpr (real_inner_le_norm s y)

private lemma one_le_perryRatioB_sq_of_ne_zero {n : ℕ} {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : ⟪s, y⟫_ℝ ≠ 0) : 1 ≤ perryRatioB s y ^ 2 := by
  rw [perryRatioB_def, div_pow, one_le_div (sq_pos_of_ne_zero hsy)]
  have hcs : |⟪s, y⟫_ℝ| ≤ ‖s‖ * ‖y‖ := abs_real_inner_le_norm s y
  have hsq : |⟪s, y⟫_ℝ| ^ 2 ≤ (‖s‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rwa [sq_abs] at hsq

/-! ### Section 3: Quadratic Form and Subspace Counterexamples -/

/-- Exact quadratic form of `perryMatrix` on any vector `w : EuclideanSpace ℝ (Fin n)`:
`wᵀ (perryMatrix lam t s y *ᵥ w) = lam * ‖w‖ ^ 2 - (lam / ⟪y, s⟫_ℝ) * ⟪w, s⟫_ℝ * ⟪w, y⟫_ℝ +
(t / ⟪y, s⟫_ℝ) * ⟪w, s⟫_ℝ ^ 2`. -/
theorem dotProduct_perryMatrix_mulVec {n : ℕ} (lam t : ℝ) (s y w : EuclideanSpace ℝ (Fin n)) :
    dotProduct w.ofLp (perryMatrix lam t s y *ᵥ w.ofLp) =
      lam * ‖w‖ ^ 2 - (lam / ⟪y, s⟫_ℝ) * ⟪w, s⟫_ℝ * ⟪w, y⟫_ℝ +
        (t / ⟪y, s⟫_ℝ) * ⟪w, s⟫_ℝ ^ 2 := by
  rw [perryMatrix_mulVec, dotProduct_add, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_ofLp_eq_inner, dotProduct_ofLp_eq_inner, dotProduct_ofLp_eq_inner,
    real_inner_self_eq_norm_sq, real_inner_comm s w, real_inner_comm y w]
  simp only [smul_eq_mul]
  ring

/-- Along the secant vector `w = s`, the `lam`-terms cancel and the quadratic form reduces to
`t * ‖s‖ ^ 4 / ⟪y, s⟫_ℝ` whenever `⟪y, s⟫_ℝ ≠ 0` (strictly positive when `0 < t` and
`0 < ⟪y, s⟫_ℝ`). -/
theorem dotProduct_self_perryMatrix_mulVec_self {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : ⟪y, s⟫_ℝ ≠ 0) :
    dotProduct s.ofLp (perryMatrix lam t s y *ᵥ s.ofLp) = t * ‖s‖ ^ 4 / ⟪y, s⟫_ℝ := by
  rw [dotProduct_perryMatrix_mulVec, real_inner_self_eq_norm_sq, real_inner_comm y s]
  field_simp [hsy]
  ring

/-- Strict positivity of the secant quadratic form `sᵀ (perryMatrix lam t s y *ᵥ s) > 0` whenever
`0 < t` and `0 < ⟪y, s⟫_ℝ`. -/
theorem dotProduct_self_perryMatrix_mulVec_self_pos {n : ℕ} (lam : ℝ) {t : ℝ} (ht : 0 < t)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪y, s⟫_ℝ) :
    0 < dotProduct s.ofLp (perryMatrix lam t s y *ᵥ s.ofLp) := by
  rw [dotProduct_self_perryMatrix_mulVec_self lam t hsy.ne']
  have hs : s ≠ 0 := (ne_zero_of_inner_ne_zero hsy.ne').2
  exact div_pos (mul_pos ht (pow_pos (norm_pos_iff.mpr hs) 4)) hsy

private def planarRotId (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u.ofLp 0 - c * u.ofLp 1, c * u.ofLp 0 + u.ofLp 1]

private lemma planarRotId_props (c L : ℝ) (hLpos : 0 < L) (hL : 1 + c ^ 2 ≤ L ^ 2) :
    IsMonotoneOperator (planarRotId c) ∧ IsLipschitzMapping L (planarRotId c) ∧
      HasNonemptySolutionSet Set.univ (planarRotId c) := by
  refine ⟨?_, ⟨hLpos, fun u v ↦ ?_⟩, ⟨0, trivial, ?_⟩⟩
  · rw [isMonotoneOperator_iff]
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [planarRotId, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]
  · have hsq : ‖planarRotId c u - planarRotId c v‖ ^ 2 ≤ (L * ‖u - v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [planarRotId, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [hL, sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]
    exact le_of_sq_le_sq hsq (mul_nonneg hLpos.le (norm_nonneg (u - v)))
  · ext i
    fin_cases i <;> simp [planarRotId]

/-- Counterexamples on `EuclideanSpace ℝ (Fin 2)` showing that for increments `s, y` generated by a
monotone Lipschitz operator `G` with `0 < ⟪s, y⟫_ℝ` and `0 < lam`, `0 < t`, a vector
`w ∈ Submodule.span ℝ {s, y}` need neither satisfy
`dotProduct w.ofLp (perryMatrix lam t s y *ᵥ w.ofLp) = t * ⟪w, s⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ` nor yield a
positive quadratic form on `Submodule.span ℝ {s, y}`. -/
theorem exists_span_quadForm_perryMatrix_counterexample :
    ∃ (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (s y w₁ w₂ : EuclideanSpace ℝ (Fin 2)),
      IsMonotoneOperator G ∧ IsLipschitzMapping 3 G ∧ HasNonemptySolutionSet Set.univ G ∧
      y = G s - G 0 ∧ 0 < ⟪y, s⟫_ℝ ∧
      w₁ ∈ Submodule.span ℝ ({s, y} : Set (EuclideanSpace ℝ (Fin 2))) ∧ w₁ ≠ 0 ∧
      dotProduct w₁.ofLp (perryMatrix 1 1 s y *ᵥ w₁.ofLp) = 4 ∧
      1 * ⟪w₁, s⟫_ℝ ^ 2 / ⟪y, s⟫_ℝ = 0 ∧
      w₂ ∈ Submodule.span ℝ ({s, y} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dotProduct w₂.ofLp (perryMatrix 1 (1 / 4) s y *ᵥ w₂.ofLp) = -3 := by
  obtain ⟨hmono, hlip, hsol⟩ := planarRotId_props 2 3 (by norm_num) (by norm_num)
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := planarRotId 2 s - planarRotId 2 0
  let w₁ : EuclideanSpace ℝ (Fin 2) := y - s
  let w₂ : EuclideanSpace ℝ (Fin 2) := y + s
  refine ⟨planarRotId 2, s, y, w₁, w₂, hmono, hlip, hsol, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [y, planarRotId, s]
  · exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · intro hw₁
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hw₁
    simp [w₁, y, planarRotId, s] at h1
  · rw [dotProduct_perryMatrix_mulVec, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      w₁, y, planarRotId, s, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, w₁, y, planarRotId, s, PiLp.sub_apply,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · rw [dotProduct_perryMatrix_mulVec, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      w₂, y, planarRotId, s, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-! ### Section 3: Trace and Frobenius-Norm Identities -/

/-- Trace formula for `perryMatrix`:
`Matrix.trace (perryMatrix lam t s y) = lam * ((n : ℝ) - 1) + perryRatioA s y * t` whenever
`⟪s, y⟫_ℝ ≠ 0`. -/
theorem trace_perryMatrix {n : ℕ} (lam t : ℝ) {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    Matrix.trace (perryMatrix lam t s y) = lam * ((n : ℝ) - 1) + perryRatioA s y * t := by
  rw [perryMatrix_def, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, trace_outerProd, trace_outerProd, trace_outerProd,
    real_inner_self_eq_norm_sq, real_inner_comm s y, perryRatioA_def]
  simp only [smul_eq_mul]
  field_simp [hsy]
  ring

/-- Squared-Frobenius trace formula for `perryMatrix`:
`Matrix.trace ((perryMatrix lam t s y)ᵀ * perryMatrix lam t s y) = lam ^ 2 * ((n : ℝ) - 3 / 2) +
(lam ^ 2 / 2) * perryRatioB s y ^ 2 + perryRatioA s y ^ 2 * t ^ 2` whenever `⟪s, y⟫_ℝ ≠ 0`. -/
theorem trace_transpose_mul_perryMatrix {n : ℕ} (lam t : ℝ) {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    Matrix.trace ((perryMatrix lam t s y)ᵀ * perryMatrix lam t s y) =
      lam ^ 2 * ((n : ℝ) - 3 / 2) + (lam ^ 2 / 2) * perryRatioB s y ^ 2 +
        perryRatioA s y ^ 2 * t ^ 2 := by
  rw [isSymm_perryMatrix]
  let c : ℝ := ⟪s, y⟫_ℝ
  have hc_comm : ⟪y, s⟫_ℝ = c := real_inner_comm s y
  let U : Matrix (Fin n) (Fin n) ℝ := outerProd y s + outerProd s y
  let V : Matrix (Fin n) (Fin n) ℝ := outerProd s s
  let α : ℝ := -(lam / 2 / c)
  let β : ℝ := t / c
  have hQ : perryMatrix lam t s y = lam • (1 : Matrix (Fin n) (Fin n) ℝ) + (α • U + β • V) := by
    rw [perryMatrix_def, hc_comm]
    dsimp only [U, V, α, β]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have htrU : Matrix.trace U = 2 * c := by
    dsimp only [U]
    rw [Matrix.trace_add, trace_outerProd, trace_outerProd, hc_comm]
    ring
  have htrV : Matrix.trace V = ‖s‖ ^ 2 := by
    dsimp only [V]
    rw [trace_outerProd, real_inner_self_eq_norm_sq]
  have htrU2 : Matrix.trace (U * U) = 2 * c ^ 2 + 2 * (‖s‖ ^ 2 * ‖y‖ ^ 2) := by
    dsimp only [U]
    rw [add_mul, mul_add, mul_add, outerProd_mul_outerProd, outerProd_mul_outerProd,
      outerProd_mul_outerProd, outerProd_mul_outerProd, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, trace_outerProd, trace_outerProd, trace_outerProd, trace_outerProd,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hc_comm]
    simp only [smul_eq_mul]
    ring
  have htrUV : Matrix.trace (U * V) = 2 * c * ‖s‖ ^ 2 := by
    dsimp only [U, V]
    rw [add_mul, outerProd_mul_outerProd, outerProd_mul_outerProd, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, trace_outerProd, trace_outerProd,
      real_inner_self_eq_norm_sq, hc_comm]
    simp only [smul_eq_mul]
    ring
  have htrVU : Matrix.trace (V * U) = 2 * c * ‖s‖ ^ 2 := by
    rw [Matrix.trace_mul_comm, htrUV]
  have htrV2 : Matrix.trace (V * V) = ‖s‖ ^ 4 := by
    dsimp only [V]
    rw [outerProd_mul_outerProd, Matrix.trace_smul, trace_outerProd,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    ring
  have hsq : perryMatrix lam t s y * perryMatrix lam t s y =
      (lam ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (2 * lam * α) • U + (2 * lam * β) • V +
        (α ^ 2) • (U * U) + (α * β) • (U * V) + (β * α) • (V * U) + (β ^ 2) • (V * V) := by
    rw [hQ]
    ext i j
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, htrU, htrV, htrU2, htrUV, htrVU, htrV2,
    perryRatioA_def, perryRatioB_def]
  simp only [smul_eq_mul, α, β, c]
  field_simp [hsy]
  ring

/-! ### Section 3: Eigenvalue Structure and Spectral Membership -/

/-- Every vector `w` orthogonal to both `s` and `y` is an eigenvector of `perryMatrix lam t s y`
with eigenvalue `lam`. -/
theorem perryMatrix_mulVec_of_inner_eq_zero {n : ℕ} (lam t : ℝ)
    {s y w : EuclideanSpace ℝ (Fin n)} (hws : ⟪w, s⟫_ℝ = 0) (hwy : ⟪w, y⟫_ℝ = 0) :
    perryMatrix lam t s y *ᵥ w.ofLp = lam • w.ofLp := by
  have hsw : ⟪s, w⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hyw : ⟪y, w⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [perryMatrix_mulVec, hsw, hyw]
  simp

/-- Every `w` in `(Submodule.span ℝ {s, y})ᗮ` satisfies `perryMatrix lam t s y *ᵥ w = lam • w`. -/
theorem perryMatrix_mulVec_of_mem_orthogonal {n : ℕ} (lam t : ℝ)
    {s y w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (Submodule.span ℝ ({s, y} : Set (EuclideanSpace ℝ (Fin n))))ᗮ) :
    perryMatrix lam t s y *ᵥ w.ofLp = lam • w.ofLp := by
  rw [Submodule.mem_orthogonal] at hw
  have hws : ⟪w, s⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hw s (Submodule.subset_span (by simp))
  have hwy : ⟪w, y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hw y (Submodule.subset_span (by simp))
  exact perryMatrix_mulVec_of_inner_eq_zero lam t hws hwy

/-- The orthogonal complement `(Submodule.span ℝ {s, y})ᗮ` in `EuclideanSpace ℝ (Fin n)` has
dimension at least `n - 2`. -/
theorem sub_two_le_finrank_orthogonal_span_pair {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) :
    n - 2 ≤ Module.finrank ℝ ↥(Submodule.span ℝ ({s, y} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
  classical
  set K := Submodule.span ℝ ({s, y} : Set (EuclideanSpace ℝ (Fin n)))
  have hsum : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = n := by
    simpa only [finrank_euclideanSpace_fin] using K.finrank_add_finrank_orthogonal
  have hle : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_le_card ({s, y} : Set (EuclideanSpace ℝ (Fin n)))).trans (by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_insert_le s {y})
  omega

/-- Discriminant `(a * t - lam) ^ 2 + lam ^ 2 * (b ^ 2 - 1)` of the characteristic quadratic of
`perryMatrix` on `Submodule.span ℝ {s, y}`. -/
noncomputable def perryDiscriminant {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (perryRatioA s y * t - lam) ^ 2 + lam ^ 2 * (perryRatioB s y ^ 2 - 1)

/-- Definitional unfolding of `perryDiscriminant`. -/
theorem perryDiscriminant_def {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    perryDiscriminant lam t s y =
      (perryRatioA s y * t - lam) ^ 2 + lam ^ 2 * (perryRatioB s y ^ 2 - 1) :=
  rfl

private lemma perryDiscriminant_nonneg_of_ne_zero {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    0 ≤ perryDiscriminant lam t s y := by
  rw [perryDiscriminant_def]
  have hb : 0 ≤ perryRatioB s y ^ 2 - 1 := sub_nonneg.mpr (one_le_perryRatioB_sq_of_ne_zero hsy)
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hb)

/-- Nonnegativity of `perryDiscriminant` whenever `0 < ⟪s, y⟫_ℝ`. -/
theorem perryDiscriminant_nonneg {n : ℕ} (lam t : ℝ) {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 < ⟪s, y⟫_ℝ) : 0 ≤ perryDiscriminant lam t s y :=
  perryDiscriminant_nonneg_of_ne_zero lam t hsy.ne'

/-- Upper nontrivial eigenvalue `η⁺` of `perryMatrix lam t s y`. -/
noncomputable def perryEigPlus {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((lam + perryRatioA s y * t) + Real.sqrt (perryDiscriminant lam t s y)) / 2

/-- Definitional unfolding of `perryEigPlus`. -/
theorem perryEigPlus_def {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    perryEigPlus lam t s y =
      ((lam + perryRatioA s y * t) + Real.sqrt (perryDiscriminant lam t s y)) / 2 :=
  rfl

/-- Lower nontrivial eigenvalue `η⁻` of `perryMatrix lam t s y`. -/
noncomputable def perryEigMinus {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((lam + perryRatioA s y * t) - Real.sqrt (perryDiscriminant lam t s y)) / 2

/-- Definitional unfolding of `perryEigMinus`. -/
theorem perryEigMinus_def {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    perryEigMinus lam t s y =
      ((lam + perryRatioA s y * t) - Real.sqrt (perryDiscriminant lam t s y)) / 2 :=
  rfl

/-- Ordering `perryEigMinus lam t s y ≤ perryEigPlus lam t s y`. -/
theorem perryEigMinus_le_perryEigPlus {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    perryEigMinus lam t s y ≤ perryEigPlus lam t s y := by
  rw [perryEigMinus_def, perryEigPlus_def]
  linarith [Real.sqrt_nonneg (perryDiscriminant lam t s y)]

/-- Sum of the nontrivial eigenvalues: `perryEigPlus + perryEigMinus = lam + a * t`. -/
theorem perryEigPlus_add_perryEigMinus {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    perryEigPlus lam t s y + perryEigMinus lam t s y = lam + perryRatioA s y * t := by
  rw [perryEigPlus_def, perryEigMinus_def]
  ring

/-- Difference of the nontrivial eigenvalues:
`perryEigPlus - perryEigMinus = √(perryDiscriminant lam t s y)`. -/
theorem perryEigPlus_sub_perryEigMinus {n : ℕ} (lam t : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    perryEigPlus lam t s y - perryEigMinus lam t s y =
      Real.sqrt (perryDiscriminant lam t s y) := by
  rw [perryEigPlus_def, perryEigMinus_def]
  ring

/-- Product of the nontrivial eigenvalues:
`perryEigPlus * perryEigMinus = (lam ^ 2 / 4) * (1 - b ^ 2) + lam * a * t` when `0 < ⟪s, y⟫_ℝ`. -/
theorem perryEigPlus_mul_perryEigMinus {n : ℕ} (lam t : ℝ) {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 < ⟪s, y⟫_ℝ) :
    perryEigPlus lam t s y * perryEigMinus lam t s y =
      (lam ^ 2 / 4) * (1 - perryRatioB s y ^ 2) + lam * perryRatioA s y * t := by
  have hsq : Real.sqrt (perryDiscriminant lam t s y) ^ 2 = perryDiscriminant lam t s y :=
    Real.sq_sqrt (perryDiscriminant_nonneg lam t hsy)
  rw [perryEigPlus_def, perryEigMinus_def]
  calc
    ((lam + perryRatioA s y * t + Real.sqrt (perryDiscriminant lam t s y)) / 2) *
        ((lam + perryRatioA s y * t - Real.sqrt (perryDiscriminant lam t s y)) / 2)
        = ((lam + perryRatioA s y * t) ^ 2 -
            Real.sqrt (perryDiscriminant lam t s y) ^ 2) / 4 := by ring
    _ = ((lam + perryRatioA s y * t) ^ 2 - perryDiscriminant lam t s y) / 4 := by rw [hsq]
    _ = (lam ^ 2 / 4) * (1 - perryRatioB s y ^ 2) + lam * perryRatioA s y * t := by
          rw [perryDiscriminant_def]
          ring

/-- Specialization of `perryEigPlus_mul_perryEigMinus` to `lam = 1`. -/
theorem perryEigPlus_mul_perryEigMinus_one {n : ℕ} (t : ℝ) {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 < ⟪s, y⟫_ℝ) :
    perryEigPlus 1 t s y * perryEigMinus 1 t s y =
      (1 - perryRatioB s y ^ 2) / 4 + perryRatioA s y * t := by
  have h := perryEigPlus_mul_perryEigMinus 1 t hsy
  linarith

/-- Sum of squares of the nontrivial eigenvalues:
`perryEigPlus ^ 2 + perryEigMinus ^ 2 = (lam ^ 2 / 2) * (1 + b ^ 2) + a ^ 2 * t ^ 2`. -/
theorem perryEigPlus_sq_add_perryEigMinus_sq {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    perryEigPlus lam t s y ^ 2 + perryEigMinus lam t s y ^ 2 =
      (lam ^ 2 / 2) * (1 + perryRatioB s y ^ 2) + perryRatioA s y ^ 2 * t ^ 2 := by
  have hsum := perryEigPlus_add_perryEigMinus lam t s y
  have hprod := perryEigPlus_mul_perryEigMinus lam t hsy
  calc
    perryEigPlus lam t s y ^ 2 + perryEigMinus lam t s y ^ 2
        = (perryEigPlus lam t s y + perryEigMinus lam t s y) ^ 2 -
            2 * (perryEigPlus lam t s y * perryEigMinus lam t s y) := by ring
    _ = (lam ^ 2 / 2) * (1 + perryRatioB s y ^ 2) + perryRatioA s y ^ 2 * t ^ 2 := by
          rw [hsum, hprod]
          ring

/-- Compatibility of `Matrix.trace (perryMatrix lam t s y)` with `(n - 2)` copies of `lam` plus
`perryEigPlus` and `perryEigMinus`. -/
theorem trace_perryMatrix_eq_eig_sum {n : ℕ} (lam t : ℝ) {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 < ⟪s, y⟫_ℝ) :
    Matrix.trace (perryMatrix lam t s y) =
      lam * ((n : ℝ) - 2) + perryEigPlus lam t s y + perryEigMinus lam t s y := by
  rw [trace_perryMatrix lam t hsy.ne']
  have hsum := perryEigPlus_add_perryEigMinus lam t s y
  linarith

/-- Compatibility of `Matrix.trace ((perryMatrix lam t s y)ᵀ * perryMatrix lam t s y)` with
`(n - 2)` copies of `lam ^ 2` plus `perryEigPlus ^ 2 + perryEigMinus ^ 2`. -/
theorem trace_transpose_mul_perryMatrix_eq_eig_sq_sum {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    Matrix.trace ((perryMatrix lam t s y)ᵀ * perryMatrix lam t s y) =
      lam ^ 2 * ((n : ℝ) - 2) + perryEigPlus lam t s y ^ 2 + perryEigMinus lam t s y ^ 2 := by
  rw [trace_transpose_mul_perryMatrix lam t hsy.ne']
  have hsq := perryEigPlus_sq_add_perryEigMinus_sq lam t hsy
  linarith

private lemma perryEig_quadratic_eq_zero {n : ℕ} (lam t : ℝ) {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 < ⟪s, y⟫_ℝ) {η : ℝ}
    (hη : η = perryEigPlus lam t s y ∨ η = perryEigMinus lam t s y) :
    η ^ 2 - (lam + perryRatioA s y * t) * η +
      ((lam ^ 2 / 4) * (1 - perryRatioB s y ^ 2) + lam * perryRatioA s y * t) = 0 := by
  rw [← perryEigPlus_add_perryEigMinus lam t s y, ← perryEigPlus_mul_perryEigMinus lam t hsy]
  rcases hη with rfl | rfl <;> ring

private lemma perryMatrix_mulVec_span_comb {n : ℕ} (lam t α β : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    perryMatrix lam t s y *ᵥ (α • s + β • y).ofLp =
      (((lam / 2 + perryRatioA s y * t) * α +
          (t - (lam / 2) * (‖y‖ ^ 2 / ⟪s, y⟫_ℝ)) * β) • s +
        (-(lam / 2 * perryRatioA s y) * α + (lam / 2) * β) • y).ofLp := by
  have hys : ⟪y, s⟫_ℝ = ⟪s, y⟫_ℝ := real_inner_comm s y
  have hlin : (α • s + β • y).ofLp = α • s.ofLp + β • y.ofLp := rfl
  rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    perryMatrix_mulVec, perryMatrix_mulVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hys, perryRatioA_def]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp [hsy]
  ring

private lemma exists_eigenvector_of_quadratic_root_of_linearIndependent {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ ![s, y]) (hsy : 0 < ⟪s, y⟫_ℝ)
    {η : ℝ} (hη : η = perryEigPlus lam t s y ∨ η = perryEigMinus lam t s y) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ perryMatrix lam t s y *ᵥ v = η • v := by
  have hquad := perryEig_quadratic_eq_zero lam t hsy hη
  have hs_ne : s ≠ 0 := (ne_zero_of_inner_ne_zero hsy.ne').1
  by_cases hlam : lam = 0
  · subst hlam
    have hroot : η * (η - perryRatioA s y * t) = 0 := by linarith
    rcases mul_eq_zero.mp hroot with rfl | hη_eq
    · let w : EuclideanSpace ℝ (Fin n) := (-⟪s, y⟫_ℝ) • s + (‖s‖ ^ 2) • y
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hcomb : (-⟪s, y⟫_ℝ) • ![s, y] 0 + (‖s‖ ^ 2) • ![s, y] 1 = 0 := by
          simpa [w] using hw0
        have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![-⟪s, y⟫_ℝ, ‖s‖ ^ 2]
          (by simpa [Fin.sum_univ_two] using hcomb) 1
        exact (pow_pos (norm_pos_iff.mpr hs_ne) 2).ne' (by simpa using hcoeff)
      have hsw : ⟪s, w⟫_ℝ = 0 := by
        simp only [w, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      refine ⟨w.ofLp, fun h0 ↦ hw_ne (WithLp.ofLp_injective 2 h0), ?_⟩
      rw [perryMatrix_mulVec, hsw]
      simp
    · rw [sub_eq_zero.mp hη_eq]
      refine ⟨s.ofLp, fun h0 ↦ hs_ne (WithLp.ofLp_injective 2 h0), ?_⟩
      have hmul := perryMatrix_mulVec_span_comb 0 t 1 0 hsy.ne'
      simpa using hmul
  · let α : ℝ := lam / 2 - η
    let β : ℝ := lam / 2 * perryRatioA s y
    let w : EuclideanSpace ℝ (Fin n) := α • s + β • y
    have hβ_ne : β ≠ 0 := mul_ne_zero (div_ne_zero hlam two_ne_zero) (perryRatioA_pos hsy).ne'
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hcomb : α • ![s, y] 0 + β • ![s, y] 1 = 0 := by simpa [w] using hw0
      have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![α, β]
        (by simpa [Fin.sum_univ_two] using hcomb) 1
      exact hβ_ne (by simpa using hcoeff)
    refine ⟨w.ofLp, fun h0 ↦ hw_ne (WithLp.ofLp_injective 2 h0), ?_⟩
    rw [show w = α • s + β • y from rfl, perryMatrix_mulVec_span_comb lam t α β hsy.ne']
    have hc1 : (lam / 2 + perryRatioA s y * t) * α +
        (t - (lam / 2) * (‖y‖ ^ 2 / ⟪s, y⟫_ℝ)) * β = η * α := by
      have hb_rel : perryRatioA s y * (‖y‖ ^ 2 / ⟪s, y⟫_ℝ) = perryRatioB s y ^ 2 := by
        rw [perryRatioA_def, perryRatioB_def]
        field_simp [hsy.ne']
      dsimp only [α, β]
      linear_combination hquad - (lam ^ 2 / 4) * hb_rel
    have hc2 : -(lam / 2 * perryRatioA s y) * α + (lam / 2) * β = η * β := by
      dsimp only [α, β]
      ring
    rw [hc1, hc2]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- When `s` and `y` are linearly independent with `0 < ⟪s, y⟫_ℝ`, `perryEigPlus lam t s y` is an
eigenvalue of `perryMatrix lam t s y`. -/
theorem exists_eigenvector_perryEigPlus_of_linearIndependent {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ ![s, y]) (hsy : 0 < ⟪s, y⟫_ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ perryMatrix lam t s y *ᵥ v = perryEigPlus lam t s y • v :=
  exists_eigenvector_of_quadratic_root_of_linearIndependent lam t hli hsy (Or.inl rfl)

/-- When `s` and `y` are linearly independent with `0 < ⟪s, y⟫_ℝ`, `perryEigMinus lam t s y` is an
eigenvalue of `perryMatrix lam t s y`. -/
theorem exists_eigenvector_perryEigMinus_of_linearIndependent {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ ![s, y]) (hsy : 0 < ⟪s, y⟫_ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ perryMatrix lam t s y *ᵥ v = perryEigMinus lam t s y • v :=
  exists_eigenvector_of_quadratic_root_of_linearIndependent lam t hli hsy (Or.inr rfl)

/-- In the collinear case `y = c • s` with `0 < c` and `s ≠ 0`, `perryRatioB s (c • s) = 1`. -/
theorem perryRatioB_smul_eq_one {n : ℕ} {c : ℝ} (hc : 0 < c) {s : EuclideanSpace ℝ (Fin n)}
    (hs : s ≠ 0) : perryRatioB s (c • s) = 1 := by
  have hs_norm : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  rw [perryRatioB_def, norm_smul, Real.norm_of_nonneg hc.le, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hc.ne', hs_norm]

/-- In the collinear case `y = c • s` with `0 < c` and `s ≠ 0`, the pair
`{perryEigPlus, perryEigMinus}` equals `{lam, perryRatioA s (c • s) * t}`. -/
theorem perryEig_pair_smul {n : ℕ} (lam t : ℝ) {c : ℝ} (hc : 0 < c)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    ({perryEigPlus lam t s (c • s), perryEigMinus lam t s (c • s)} : Set ℝ) =
      {lam, perryRatioA s (c • s) * t} := by
  have hb : perryRatioB s (c • s) = 1 := perryRatioB_smul_eq_one hc hs
  have hdisc : perryDiscriminant lam t s (c • s) = (perryRatioA s (c • s) * t - lam) ^ 2 := by
    rw [perryDiscriminant_def, hb]
    ring
  have hsqrt : Real.sqrt (perryDiscriminant lam t s (c • s)) =
      |perryRatioA s (c • s) * t - lam| := by
    rw [hdisc, Real.sqrt_sq_eq_abs]
  rw [perryEigPlus_def, perryEigMinus_def, hsqrt]
  rcases le_total lam (perryRatioA s (c • s) * t) with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (rfl | rfl) <;> [right; left; right; left] <;> ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> rintro (rfl | rfl) <;> [left; right; left; right] <;> ring

private lemma exists_eigenvector_collinear {n : ℕ} (hn : 2 ≤ n) (lam t : ℝ) {c : ℝ} (hc : 0 < c)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {η : ℝ}
    (hη : η ∈ ({perryEigPlus lam t s (c • s), perryEigMinus lam t s (c • s)} : Set ℝ)) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ perryMatrix lam t s (c • s) *ᵥ v = η • v := by
  rw [perryEig_pair_smul lam t hc hs, Set.mem_insert_iff, Set.mem_singleton_iff] at hη
  rcases hη with hη_eq | hη_eq
  · rw [hη_eq]
    set K := Submodule.span ℝ ({s} : Set (EuclideanSpace ℝ (Fin n)))
    have hsum : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = n := by
      simpa only [finrank_euclideanSpace_fin] using K.finrank_add_finrank_orthogonal
    have hK_le : Module.finrank ℝ K ≤ 1 := by
      simpa using finrank_span_le_card ({s} : Set (EuclideanSpace ℝ (Fin n)))
    have hpos : 0 < Module.finrank ℝ Kᗮ := by omega
    have hnt : Nontrivial ↥Kᗮ := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨w, hw_ne⟩ := @exists_ne ↥Kᗮ hnt 0
    have hws : ⟪w.1, s⟫_ℝ = 0 := by
      have hw_mem : w.1 ∈ Kᗮ := w.2
      rw [Submodule.mem_orthogonal] at hw_mem
      rw [real_inner_comm]
      exact hw_mem s (Submodule.subset_span rfl)
    have hwcs : ⟪w.1, c • s⟫_ℝ = 0 := by rw [real_inner_smul_right, hws, mul_zero]
    refine ⟨w.1.ofLp, fun h0 ↦ hw_ne (Subtype.ext (WithLp.ofLp_injective 2 h0)), ?_⟩
    exact perryMatrix_mulVec_of_inner_eq_zero lam t hws hwcs
  · rw [hη_eq]
    refine ⟨s.ofLp, fun h0 ↦ hs (WithLp.ofLp_injective 2 h0), ?_⟩
    have hs_norm : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    rw [perryMatrix_mulVec, perryRatioA_def, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ext i
    simp only [PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne', hs_norm]
    ring

private lemma linearIndependent_or_pos_smul {n : ℕ} {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 < ⟪s, y⟫_ℝ) :
    LinearIndependent ℝ ![s, y] ∨ ∃ c : ℝ, 0 < c ∧ y = c • s := by
  by_cases hli : LinearIndependent ℝ ![s, y]
  · exact Or.inl hli
  · right
    have hs : s ≠ 0 := (ne_zero_of_inner_ne_zero hsy.ne').1
    rw [Fintype.linearIndependent_iff] at hli
    push Not at hli
    obtain ⟨g, hg_sum, i, hgi⟩ := hli
    rw [Fin.sum_univ_two] at hg_sum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg_sum
    have hg1 : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero, smul_eq_zero] at hg_sum
      have hg0 : g 0 = 0 := hg_sum.resolve_right hs
      fin_cases i <;> contradiction
    let c : ℝ := -(g 0 / g 1)
    have hy_eq : y = c • s := by
      have hsmul := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ (g 1)⁻¹ • z) hg_sum
      simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hg1, one_smul] at hsmul
      have hc_eq : c = -((g 1)⁻¹ * g 0) := by
        dsimp only [c]
        ring
      rw [hc_eq, neg_smul]
      exact eq_neg_of_add_eq_zero_right hsmul
    have hc_pos : 0 < c := by
      rw [hy_eq, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsy
      exact pos_of_mul_pos_left hsy (sq_nonneg ‖s‖)
    exact ⟨c, hc_pos, hy_eq⟩

/-- For any `2 ≤ n` and `s, y : EuclideanSpace ℝ (Fin n)` with `0 < ⟪s, y⟫_ℝ` (whether linearly
independent or collinear), `perryEigPlus lam t s y` is an eigenvalue of `perryMatrix lam t s y`. -/
theorem exists_eigenvector_perryEigPlus {n : ℕ} (hn : 2 ≤ n) (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ perryMatrix lam t s y *ᵥ v = perryEigPlus lam t s y • v := by
  rcases linearIndependent_or_pos_smul hsy with hli | ⟨c, hc, rfl⟩
  · exact exists_eigenvector_perryEigPlus_of_linearIndependent lam t hli hsy
  · exact exists_eigenvector_collinear hn lam t hc (ne_zero_of_inner_ne_zero hsy.ne').1 (by simp)

/-- For any `2 ≤ n` and `s, y : EuclideanSpace ℝ (Fin n)` with `0 < ⟪s, y⟫_ℝ` (whether linearly
independent or collinear), `perryEigMinus lam t s y` is an eigenvalue of `perryMatrix lam t s y`. -/
theorem exists_eigenvector_perryEigMinus {n : ℕ} (hn : 2 ≤ n) (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ perryMatrix lam t s y *ᵥ v = perryEigMinus lam t s y • v := by
  rcases linearIndependent_or_pos_smul hsy with hli | ⟨c, hc, rfl⟩
  · exact exists_eigenvector_perryEigMinus_of_linearIndependent lam t hli hsy
  · exact exists_eigenvector_collinear hn lam t hc (ne_zero_of_inner_ne_zero hsy.ne').1 (by simp)

/-! ### Section 3: Optimal Perry Parameter and Eigenvalue Spread Minimization -/

/-- Optimal Perry scaling parameter `t* = lam * ⟪s, y⟫_ℝ / ‖s‖ ^ 2`. -/
noncomputable def optimalPerryParam {n : ℕ} (lam : ℝ) (s y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * ⟪s, y⟫_ℝ / ‖s‖ ^ 2

/-- Definitional unfolding of `optimalPerryParam`. -/
theorem optimalPerryParam_def {n : ℕ} (lam : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    optimalPerryParam lam s y = lam * ⟪s, y⟫_ℝ / ‖s‖ ^ 2 :=
  rfl

/-- Ratio identity `optimalPerryParam lam s y = lam / perryRatioA s y`. -/
theorem optimalPerryParam_eq_div_perryRatioA {n : ℕ} (lam : ℝ) (s y : EuclideanSpace ℝ (Fin n)) :
    optimalPerryParam lam s y = lam / perryRatioA s y := by
  rw [optimalPerryParam_def, perryRatioA_def, div_div_eq_mul_div]

/-- Specialization of `optimalPerryParam` to `lam = 1`. -/
theorem optimalPerryParam_one {n : ℕ} (s y : EuclideanSpace ℝ (Fin n)) :
    optimalPerryParam 1 s y = ⟪s, y⟫_ℝ / ‖s‖ ^ 2 := by
  rw [optimalPerryParam_def, one_mul]

/-- Strict positivity of `optimalPerryParam lam s y` when `0 < lam` and `0 < ⟪s, y⟫_ℝ`. -/
theorem optimalPerryParam_pos {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    0 < optimalPerryParam lam s y := by
  rw [optimalPerryParam_eq_div_perryRatioA]
  exact div_pos hlam (perryRatioA_pos hsy)

/-- Squared eigenvalue spread identity:
`(perryEigPlus - perryEigMinus) ^ 2 = (a * t - lam) ^ 2 + lam ^ 2 * (b ^ 2 - 1)` when
`0 < ⟪s, y⟫_ℝ`. -/
theorem perryEig_sub_sq {n : ℕ} (lam t : ℝ) {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 < ⟪s, y⟫_ℝ) :
    (perryEigPlus lam t s y - perryEigMinus lam t s y) ^ 2 =
      (perryRatioA s y * t - lam) ^ 2 + lam ^ 2 * (perryRatioB s y ^ 2 - 1) := by
  rw [perryEigPlus_sub_perryEigMinus, Real.sq_sqrt (perryDiscriminant_nonneg lam t hsy),
    perryDiscriminant_def]

/-- Minimum squared eigenvalue spread attained at `t = optimalPerryParam lam s y`:
`(perryEigPlus - perryEigMinus) ^ 2 = lam ^ 2 * (b ^ 2 - 1)`. -/
theorem perryEig_sub_sq_optimalPerryParam {n : ℕ} (lam : ℝ) {s y : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 < ⟪s, y⟫_ℝ) :
    (perryEigPlus lam (optimalPerryParam lam s y) s y -
        perryEigMinus lam (optimalPerryParam lam s y) s y) ^ 2 =
      lam ^ 2 * (perryRatioB s y ^ 2 - 1) := by
  have ha : perryRatioA s y ≠ 0 := (perryRatioA_pos hsy).ne'
  rw [perryEig_sub_sq lam _ hsy, optimalPerryParam_eq_div_perryRatioA, mul_div_cancel₀ _ ha,
    sub_self]
  ring

/-- `optimalPerryParam lam s y` minimizes `(perryEigPlus - perryEigMinus) ^ 2` over all `t : ℝ`. -/
theorem perryEig_sub_sq_optimalPerryParam_le {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    (perryEigPlus lam (optimalPerryParam lam s y) s y -
        perryEigMinus lam (optimalPerryParam lam s y) s y) ^ 2 ≤
      (perryEigPlus lam t s y - perryEigMinus lam t s y) ^ 2 := by
  rw [perryEig_sub_sq_optimalPerryParam lam hsy, perryEig_sub_sq lam t hsy]
  linarith [sq_nonneg (perryRatioA s y * t - lam)]

/-- `optimalPerryParam lam s y` is the unique global minimizer of
`(perryEigPlus - perryEigMinus) ^ 2` over `t : ℝ` whenever `0 < ⟪s, y⟫_ℝ`. -/
theorem perryEig_sub_sq_eq_optimalPerryParam_iff {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    (perryEigPlus lam t s y - perryEigMinus lam t s y) ^ 2 =
        (perryEigPlus lam (optimalPerryParam lam s y) s y -
          perryEigMinus lam (optimalPerryParam lam s y) s y) ^ 2 ↔
      t = optimalPerryParam lam s y := by
  have ha : perryRatioA s y ≠ 0 := (perryRatioA_pos hsy).ne'
  rw [perryEig_sub_sq lam t hsy, perryEig_sub_sq_optimalPerryParam lam hsy,
    optimalPerryParam_eq_div_perryRatioA]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_div_cancel₀ _ ha]; ring⟩
  have hsq : (perryRatioA s y * t - lam) ^ 2 = 0 := by linarith
  have hmul : perryRatioA s y * t = lam := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact (eq_div_iff ha).mpr (by linarith)

/-- `optimalPerryParam lam s y` minimizes the absolute eigenvalue spread
`|perryEigPlus - perryEigMinus|` over all `t : ℝ` whenever `0 < ⟪s, y⟫_ℝ`. -/
theorem abs_perryEig_sub_optimalPerryParam_le {n : ℕ} (lam t : ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪s, y⟫_ℝ) :
    |perryEigPlus lam (optimalPerryParam lam s y) s y -
        perryEigMinus lam (optimalPerryParam lam s y) s y| ≤
      |perryEigPlus lam t s y - perryEigMinus lam t s y| := by
  have hsq := perryEig_sub_sq_optimalPerryParam_le lam t hsy
  rw [← sq_abs (perryEigPlus lam (optimalPerryParam lam s y) s y - _),
    ← sq_abs (perryEigPlus lam t s y - _)] at hsq
  nlinarith [abs_nonneg (perryEigPlus lam (optimalPerryParam lam s y) s y -
      perryEigMinus lam (optimalPerryParam lam s y) s y),
    abs_nonneg (perryEigPlus lam t s y - perryEigMinus lam t s y)]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` with `lam = 1`, `perryRatioA s y = 1`,
`perryRatioB s y = 2`, and `optimalPerryParam 1 s y = 1` (generated by a monotone Lipschitz
mapping) in the positive-definite regime `0 < perryEigMinus`, showing that the literal spectral
condition ratio `perryEigPlus / perryEigMinus` is `5` at `t = 2`, strictly below
`7 + 4 * √3` at `t = optimalPerryParam 1 s y = 1`. -/
theorem exists_conditionRatio_lt_at_optimalPerryParam :
    ∃ (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (s y : EuclideanSpace ℝ (Fin 2)),
      IsMonotoneOperator G ∧ IsLipschitzMapping 2 G ∧ HasNonemptySolutionSet Set.univ G ∧
      y = G s - G 0 ∧ 0 < ⟪s, y⟫_ℝ ∧
      perryRatioA s y = 1 ∧ perryRatioB s y = 2 ∧ optimalPerryParam 1 s y = 1 ∧
      0 < perryEigMinus 1 1 s y ∧ 0 < perryEigMinus 1 2 s y ∧
      perryEigPlus 1 2 s y / perryEigMinus 1 2 s y = 5 ∧
      perryEigPlus 1 1 s y / perryEigMinus 1 1 s y = 7 + 4 * Real.sqrt 3 ∧
      perryEigPlus 1 2 s y / perryEigMinus 1 2 s y <
        perryEigPlus 1 1 s y / perryEigMinus 1 1 s y := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hmono, hlip, hsol⟩ := planarRotId_props (Real.sqrt 3) 2 (by norm_num) (by linarith)
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := planarRotId (Real.sqrt 3) s - planarRotId (Real.sqrt 3) 0
  have hlt2 : Real.sqrt 3 < 2 := by
    rw [← hsqrt4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsy_eq : ⟪s, y⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [s, y, planarRotId]
  have hs_norm : ‖s‖ = 1 := by
    have hs2 : ‖s‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [s]
    nlinarith [norm_nonneg s]
  have hy_norm : ‖y‖ = 2 := by
    have hy2 : ‖y‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [y, planarRotId, s, PiLp.sub_apply, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [hsq3]
    nlinarith [norm_nonneg y]
  have ha : perryRatioA s y = 1 := by rw [perryRatioA_def, hs_norm, hsy_eq]; norm_num
  have hb : perryRatioB s y = 2 := by rw [perryRatioB_def, hs_norm, hy_norm, hsy_eq]; norm_num
  have htopt : optimalPerryParam 1 s y = 1 := by
    rw [optimalPerryParam_eq_div_perryRatioA, ha]
    norm_num
  have hd1 : perryDiscriminant 1 1 s y = 3 := by rw [perryDiscriminant_def, ha, hb]; norm_num
  have hd2 : perryDiscriminant 1 2 s y = 4 := by rw [perryDiscriminant_def, ha, hb]; norm_num
  have hm1_pos : 0 < perryEigMinus 1 1 s y := by
    rw [perryEigMinus_def, ha, hd1]
    linarith
  have hm2_pos : 0 < perryEigMinus 1 2 s y := by
    rw [perryEigMinus_def, ha, hd2, hsqrt4]
    norm_num
  have hrat2 : perryEigPlus 1 2 s y / perryEigMinus 1 2 s y = 5 := by
    rw [perryEigPlus_def, perryEigMinus_def, ha, hd2, hsqrt4]
    norm_num
  have hrat1 : perryEigPlus 1 1 s y / perryEigMinus 1 1 s y = 7 + 4 * Real.sqrt 3 := by
    rw [perryEigPlus_def, perryEigMinus_def, ha, hd1]
    have hne : (1 + 1 * 1 - Real.sqrt 3) / 2 ≠ 0 := by linarith
    rw [div_eq_iff hne]
    nlinarith [hsq3]
  refine ⟨planarRotId (Real.sqrt 3), s, y, hmono, hlip, hsol, rfl, by linarith, ha, hb, htopt,
    hm1_pos, hm2_pos, hrat2, hrat1, ?_⟩
  rw [hrat2, hrat1]
  linarith [Real.sqrt_nonneg 3]

end Papers.arxiv_2605_15570
