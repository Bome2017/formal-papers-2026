module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Bright-Thonney, Thomas R. Harvey, Andre Lukas, and Jesse Thaler, "Sven: Singular Value
Descent as a Computationally Efficient Natural Gradient Method", arXiv:2604.01279 (v2),
https://arxiv.org/abs/2604.01279. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_01279.SvenUpdate
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import Mathlib.Algebra.Order.Star.Real

/-!
# Under-Parametrized Natural Gradients, Over-Parametrized Singularity, and $\kappa$-Scaling

Formalization of Section 2.2 Footnote 3, Section 2.3 (`\label{sec:under-param}`), and Section 2.4
of Bright-Thonney, Harvey, Lukas, and Thaler, *Sven: Singular Value Descent as a Computationally
Efficient Natural Gradient Method* (`iclr2027_conference.tex`,
`arXiv:2604.01279v2`):

1. **Under-parametrized limit and natural gradient equivalence (Section 2.2)**:
   `naturalMetric`, `naturalMetric_isSymm`, `naturalMetric_posSemidef`,
   `card_le_of_mulVec_injective`, `isUnit_transpose_mul_self_of_mulVec_injective`,
   `posDef_transpose_mul_self_of_mulVec_injective`, `pinv_eq_inv_transpose_mul`,
   `svenTruncPinv_eq_inv_transpose_mul`, `existsUnique_leastSquares_underParam`,
   `isUnit_naturalMetric`, `posDef_naturalMetric`, `inv_naturalMetric_eq`,
   `svenStepVec_eq_naturalGradient`, and `svenStepVec_regLoss_eq_naturalGradient`.
2. **Over-parametrized regime: singularity, metric pseudoinverse, and minimum-norm property
   (Section 2.3)**: `not_mulVec_injective_of_card_lt`,
   `not_isUnit_transpose_mul_self_of_card_lt`,
   `det_transpose_mul_self_eq_zero_of_card_lt`,
   `det_naturalMetric_eq_zero_of_card_lt`, `not_isUnit_naturalMetric_of_card_lt`,
   `pinv_transpose_mul_self`, `pinv_naturalMetric_eq`,
   `pinv_naturalMetric_mulVec_grad`, `svenStepVec_eq_naturalGradient_pinv`,
   `svenStepVec_regLoss_eq_naturalGradient_pinv`, and
   `exact_zero_loss_min_norm_overParam`.
3. **$\kappa$-scaling invariance vs. overdetermined non-collinearity (Section 2.2 Footnote 3)**:
   `effJacobian_critically_determined_inv_mulVec`,
   `effJacobian_critically_determined_pinv_mulVec`, `pinv_smul_left_mulVec`,
   `effJacobian_uniform_magnitude_pinv_mulVec`, `underParam_kappa_step_witness`, and
   `exists_underParam_kappa_step_not_collinear`.

## Main declarations

- `naturalMetric`, `naturalMetric_def`, `naturalMetric_apply`,
  `naturalMetric_isSymm`, `naturalMetric_posSemidef`, `naturalMetric_regResidual_eq`
- `card_le_of_mulVec_injective`, `isUnit_transpose_mul_self_of_mulVec_injective`,
  `posDef_transpose_mul_self_of_mulVec_injective`, `pinv_eq_inv_transpose_mul`,
  `svenTruncPinv_eq_inv_transpose_mul`, `svenTruncPinv_eq_inv_transpose_mul_of_nonpos`
- `leastSquares_underParam_neg_pinv`, `leastSquares_underParam_eq_neg_pinv`,
  `existsUnique_leastSquares_underParam`
- `isUnit_naturalMetric`, `posDef_naturalMetric`, `inv_naturalMetric_eq`,
  `svenStepVec_eq_naturalGradient`, `svenStepVec_eq_naturalGradient_of_nonpos`,
  `svenStepVec_regLoss_eq_naturalGradient`
- `not_mulVec_injective_of_card_lt`, `not_isUnit_transpose_mul_self_of_card_lt`,
  `det_transpose_mul_self_eq_zero_of_card_lt`, `det_naturalMetric_eq_zero_of_card_lt`,
  `not_isUnit_naturalMetric_of_card_lt`
- `pinv_transpose_mul_self`, `pinv_naturalMetric_eq`,
  `pinv_naturalMetric_mulVec_grad`, `svenStepVec_eq_naturalGradient_pinv`,
  `svenStepVec_eq_naturalGradient_pinv_of_nonpos`,
  `svenStepVec_regLoss_eq_naturalGradient_pinv`, `card_le_of_vecMul_injective`,
  `exact_zero_loss_min_norm_overParam`
- `effJacobian_critically_determined_inv_mulVec`,
  `effJacobian_critically_determined_pinv_mulVec`, `pinv_smul_left_mulVec`,
  `effJacobian_uniform_magnitude_pinv_mulVec`, `underParam_kappa_step_witness`,
  `exists_underParam_kappa_step_not_collinear`

## Source correspondence

- `\label{sec:under-param}`, `\label{eq:nat_met}`, and `\label{eqn:MPUnder}` (Section 2.2,
  lines 265–279): `naturalMetric`, `naturalMetric_isSymm`,
  `naturalMetric_posSemidef`, `card_le_of_mulVec_injective`,
  `isUnit_transpose_mul_self_of_mulVec_injective`,
  `posDef_transpose_mul_self_of_mulVec_injective`, `pinv_eq_inv_transpose_mul`,
  `svenTruncPinv_eq_inv_transpose_mul`, `existsUnique_leastSquares_underParam`,
  `isUnit_naturalMetric`, `posDef_naturalMetric`, `inv_naturalMetric_eq`,
  `svenStepVec_eq_naturalGradient`, `svenStepVec_regLoss_eq_naturalGradient`.
- Section 2.3 (lines 282–291): `not_mulVec_injective_of_card_lt`,
  `not_isUnit_transpose_mul_self_of_card_lt`, `det_transpose_mul_self_eq_zero_of_card_lt`,
  `det_naturalMetric_eq_zero_of_card_lt`, `not_isUnit_naturalMetric_of_card_lt`,
  `pinv_transpose_mul_self`, `pinv_naturalMetric_eq`,
  `pinv_naturalMetric_mulVec_grad`, `svenStepVec_eq_naturalGradient_pinv`,
  `svenStepVec_regLoss_eq_naturalGradient_pinv`, `exact_zero_loss_min_norm_overParam`.
- Section 2.2 Footnote 3 & `\label{eqn:kappa_generalization}`:
  `effJacobian_critically_determined_inv_mulVec`,
  `effJacobian_critically_determined_pinv_mulVec`, `pinv_smul_left_mulVec`,
  `effJacobian_uniform_magnitude_pinv_mulVec`, `underParam_kappa_step_witness`,
  `exists_underParam_kappa_step_not_collinear`.

## Statement notes

Statement note on Section 2.2 Footnote 3 (`arXiv:2604.01279v2`): Footnote 3 states that
in the under-parametrized limit the choice of $\kappa$ only changes the overall prefactor of the
update step. That invariance holds in the critically determined square invertible case
($|\aleph| = N$, `effJacobian_critically_determined_inv_mulVec`) and when all residuals share
uniform magnitude (`effJacobian_uniform_magnitude_pinv_mulVec`), where the diagonal
residual-power scaling factors out of the pseudoinverse. In the strictly overdetermined case
with unequal residual magnitudes, the diagonal factor `diag(\kappa |R_a|^{\kappa - 1})` sits on the
left of a tall matrix $M$ and does not commute through $M^+$, yielding non-collinear update steps
for distinct $\kappa$ (`exists_underParam_kappa_step_not_collinear`).
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2604_01279

/-! ### 1. Empirical natural gradient metric and under-parametrized equivalence -/

section UnderParametrized

/-- Empirical natural gradient metric `(1 / Fintype.card α) • (Mᵀ * M)` associated with a
per-sample Jacobian `M : Matrix α (Fin N) ℝ`. -/
noncomputable def naturalMetric {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / (Fintype.card α : ℝ)) • (Mᵀ * M)

/-- Definitional formula for `naturalMetric`. -/
theorem naturalMetric_def {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) :
    naturalMetric M = (1 / (Fintype.card α : ℝ)) • (Mᵀ * M) := rfl

/-- Entrywise evaluation of `naturalMetric`. -/
@[simp, grind =]
theorem naturalMetric_apply {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (i j : Fin N) :
    naturalMetric M i j = (1 / (Fintype.card α : ℝ)) * (Mᵀ * M) i j := rfl

/-- Symmetry of the empirical natural gradient metric `naturalMetric M`. -/
theorem naturalMetric_isSymm {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) :
    (naturalMetric M).IsSymm := by
  rw [Matrix.IsSymm, naturalMetric_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive semidefiniteness of the empirical natural gradient metric `naturalMetric M`. -/
theorem naturalMetric_posSemidef {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) :
    (naturalMetric M).PosSemidef := by
  rw [naturalMetric_def]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M

/-- Target-shift invariance of `naturalMetric` on regression residuals:
`naturalMetric (lossJacobian (regResidual f g) θ₀) = naturalMetric (lossJacobian f θ₀)`. -/
theorem naturalMetric_regResidual_eq {α : Type*} [Fintype α] {N : ℕ}
    (f : (Fin N → ℝ) → α → ℝ) (g : α → ℝ) (θ₀ : Fin N → ℝ) :
    naturalMetric (lossJacobian (regResidual f g) θ₀) = naturalMetric (lossJacobian f θ₀) := by
  rw [lossJacobian_regResidual_eq]

/-- **Under-parametrized sample count bound.** If `M : Matrix α (Fin N) ℝ` has injective `mulVec`,
then the parameter count `N` is at most the sample count `Fintype.card α`. -/
theorem card_le_of_mulVec_injective {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) :
    N ≤ Fintype.card α := by
  have hrank : M.rank = Fintype.card (Fin N) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card M).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hM)
  rw [← Fintype.card_fin N, ← hrank]
  exact M.rank_le_card_height

/-- **Gram invertibility under full column rank.** When `Function.Injective M.mulVec`, the Gram
matrix `Mᵀ * M` is a unit. -/
theorem isUnit_transpose_mul_self_of_mulVec_injective {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) :
    IsUnit (Mᵀ * M) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hM

/-- **Gram positive definiteness under full column rank.** When `Function.Injective M.mulVec`, the
Gram matrix `Mᵀ * M` is positive definite. -/
theorem posDef_transpose_mul_self_of_mulVec_injective {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) :
    (Mᵀ * M).PosDef := by
  have hpsd : (Mᵀ * M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  exact hpsd.posDef_iff_isUnit.mpr (isUnit_transpose_mul_self_of_mulVec_injective hM)

/-- **Left Moore–Penrose pseudoinverse formula in the under-parametrized regime.** When
`Function.Injective M.mulVec`, `M.pinv = (Mᵀ * M)⁻¹ * Mᵀ`. -/
theorem pinv_eq_inv_transpose_mul {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) :
    M.pinv = (Mᵀ * M)⁻¹ * Mᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_mulVec_injective hM

/-- **Truncated SVD pseudoinverse reduction in the under-parametrized regime.** Under full column
rank `Function.Injective M.mulVec` and un-truncated rank/tolerance bounds,
`svenTruncPinv M k rtol = (Mᵀ * M)⁻¹ * Mᵀ`. -/
theorem svenTruncPinv_eq_inv_transpose_mul {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k)
    (hrtol : ∀ s ∈ M.posSingularValueSet,
      rtol * (Matrix.toEuclideanLin M).singularValues 0 ≤ s) :
    svenTruncPinv M k rtol = (Mᵀ * M)⁻¹ * Mᵀ := by
  rw [svenTruncPinv_eq_pinv_of_rank_le hk hrtol, pinv_eq_inv_transpose_mul hM]

/-- **Truncated SVD pseudoinverse reduction for nonpositive `rtol`.** Under full column rank
`Function.Injective M.mulVec`, `M.rank ≤ k`, and `rtol ≤ 0`,
`svenTruncPinv M k rtol = (Mᵀ * M)⁻¹ * Mᵀ`. -/
theorem svenTruncPinv_eq_inv_transpose_mul_of_nonpos {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k) (hrtol : rtol ≤ 0) :
    svenTruncPinv M k rtol = (Mᵀ * M)⁻¹ * Mᵀ := by
  rw [svenTruncPinv_eq_pinv_of_rank_le_of_nonpos hk hrtol, pinv_eq_inv_transpose_mul hM]

/-- Global linearized least-squares optimality of `-(M.pinv *ᵥ r)` for any `M` and `r`. -/
theorem leastSquares_underParam_neg_pinv {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (δθ : Fin N → ℝ) :
    ∑ a, (r a + (M *ᵥ (-(M.pinv *ᵥ r))) a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ) a) ^ 2 := by
  have h := (linearized_leastSquares_of_full_trunc_of_nonpos (M := M) r le_rfl le_rfl).1 δθ
  rwa [svenTruncPinv_eq_pinv_of_rank_le_of_nonpos le_rfl le_rfl] at h

/-- **Identification of any linearized least-squares minimizer under full column rank.** When
`Function.Injective M.mulVec`, every global minimizer `δθ` of `∑ a, (r a + (M *ᵥ δθ) a) ^ 2`
coincides with `-(M.pinv *ᵥ r)`. -/
theorem leastSquares_underParam_eq_neg_pinv {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) (r : α → ℝ)
    {δθ : Fin N → ℝ}
    (hmin : ∀ δθ' : Fin N → ℝ,
      ∑ a, (r a + (M *ᵥ δθ) a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ') a) ^ 2) :
    δθ = -(M.pinv *ᵥ r) := by
  classical
  let b : EuclideanSpace ℝ α := -WithLp.toLp 2 r
  have hnorm_eq : ∀ u : EuclideanSpace ℝ (Fin N),
      ‖M.toEuclideanLin u - b‖ ^ 2 = ∑ a, (r a + (M *ᵥ u.ofLp) a) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.neg_apply, b, Matrix.toLpLin_apply]
    ring
  have hls : M.IsLeastSquaresSol b (WithLp.toLp 2 δθ) := fun y ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hnorm_eq, hnorm_eq, WithLp.toLp_ofLp]
    exact hmin y.ofLp
  have hlin := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls
  have hmul : M *ᵥ δθ = M *ᵥ (-(M.pinv *ᵥ r)) := by
    ext a
    have ha := congr_fun (congrArg WithLp.ofLp hlin) a
    simpa [b, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_neg] using ha
  exact hM hmul

/-- **Uniqueness of the linearized least-squares minimizer in the under-parametrized regime.**
When `Function.Injective M.mulVec`, `∑ a, (r a + (M *ᵥ δθ) a) ^ 2` admits a unique global
minimizer over `δθ : Fin N → ℝ` (with no minimum-norm tie-breaker needed). -/
theorem existsUnique_leastSquares_underParam {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) (r : α → ℝ) :
    ∃! δθ : Fin N → ℝ, ∀ δθ' : Fin N → ℝ,
      ∑ a, (r a + (M *ᵥ δθ) a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ') a) ^ 2 :=
  ⟨-(M.pinv *ᵥ r), leastSquares_underParam_neg_pinv M r,
    fun _ hmin ↦ leastSquares_underParam_eq_neg_pinv hM r hmin⟩

/-- **Positive definiteness of the empirical natural gradient metric.** When `[Nonempty α]` and
`Function.Injective M.mulVec`, `naturalMetric M` is positive definite. -/
theorem posDef_naturalMetric {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) :
    (naturalMetric M).PosDef := by
  rw [naturalMetric_def]
  have hpos : 0 < (1 / (Fintype.card α : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact (posDef_transpose_mul_self_of_mulVec_injective hM).smul hpos

/-- **Invertibility of the empirical natural gradient metric.** When `[Nonempty α]` and
`Function.Injective M.mulVec`, `naturalMetric M` is a unit. -/
theorem isUnit_naturalMetric {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) :
    IsUnit (naturalMetric M) :=
  (posDef_naturalMetric hM).isUnit

private lemma inv_smul_real {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix n n ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hdet : IsUnit A.det
    · let _ := invertibleOfNonzero hc
      rw [Matrix.inv_smul A c hdet, invOf_eq_inv]
    · have h0 : A.det = 0 := by_contra fun h ↦ hdet (Ne.isUnit h)
      have hdet' : ¬ IsUnit (c • A).det := by
        rw [Matrix.det_smul, h0, mul_zero]
        exact not_isUnit_zero
      rw [Matrix.nonsing_inv_apply_not_isUnit (c • A) hdet',
        Matrix.nonsing_inv_apply_not_isUnit A hdet, smul_zero]

/-- **Explicit inverse of the empirical natural gradient metric.**
`(naturalMetric M)⁻¹ = (Fintype.card α : ℝ) • (Mᵀ * M)⁻¹`. -/
theorem inv_naturalMetric_eq {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) :
    (naturalMetric M)⁻¹ = (Fintype.card α : ℝ) • (Mᵀ * M)⁻¹ := by
  rw [naturalMetric_def, inv_smul_real, one_div, inv_inv]

/-- **Equivalence between Sven and natural gradient descent in the under-parametrized limit.**
Under `[Nonempty α]`, full column rank `Function.Injective M.mulVec`, and full-rank SVD truncation,
`svenStepVec M r k rtol η` equals
`-(η / (2 * Fintype.card α)) • ((naturalMetric M)⁻¹ *ᵥ (2 • (Mᵀ *ᵥ r)))`. -/
theorem svenStepVec_eq_naturalGradient {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) (r : α → ℝ)
    {k : ℕ} {rtol : ℝ} (hk : M.rank ≤ k)
    (hrtol : ∀ s ∈ M.posSingularValueSet,
      rtol * (Matrix.toEuclideanLin M).singularValues 0 ≤ s)
    (η : ℝ) :
    svenStepVec M r k rtol η =
      -(η / (2 * (Fintype.card α : ℝ))) • ((naturalMetric M)⁻¹ *ᵥ (2 • (Mᵀ *ᵥ r))) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [svenStepVec_def, svenTruncPinv_eq_inv_transpose_mul hM hk hrtol, inv_naturalMetric_eq,
    ← Nat.cast_smul_eq_nsmul ℝ 2, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    smul_smul, smul_smul, Nat.cast_ofNat]
  congr 1
  field_simp

/-- **Equivalence between Sven and natural gradient descent for nonpositive `rtol`.** Under
`[Nonempty α]`, full column rank `Function.Injective M.mulVec`, `M.rank ≤ k`, and `rtol ≤ 0`,
`svenStepVec M r k rtol η` equals
`-(η / (2 * Fintype.card α)) • ((naturalMetric M)⁻¹ *ᵥ (2 • (Mᵀ *ᵥ r)))`. -/
theorem svenStepVec_eq_naturalGradient_of_nonpos {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.mulVec) (r : α → ℝ)
    {k : ℕ} {rtol : ℝ} (hk : M.rank ≤ k) (hrtol : rtol ≤ 0) (η : ℝ) :
    svenStepVec M r k rtol η =
      -(η / (2 * (Fintype.card α : ℝ))) • ((naturalMetric M)⁻¹ *ᵥ (2 • (Mᵀ *ᵥ r))) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [svenStepVec_def, svenTruncPinv_eq_inv_transpose_mul_of_nonpos hM hk hrtol,
    inv_naturalMetric_eq, ← Nat.cast_smul_eq_nsmul ℝ 2, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, smul_smul, smul_smul, Nat.cast_ofNat]
  congr 1
  field_simp

/-- **Regression-loss gradient form of under-parametrized Sven–natural-gradient equivalence.**
Under `[Nonempty α]`, pointwise differentiability of `f`, full column rank of
`lossJacobian (regResidual f g) θ₀`, and full-rank SVD truncation, the Sven step coincides with
natural gradient descent preconditioned by `(naturalMetric M)⁻¹` on
`fderiv ℝ (regLoss f g) θ₀ (Pi.single i 1)`. -/
theorem svenStepVec_regLoss_eq_naturalGradient {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    {f : (Fin N → ℝ) → α → ℝ} (g : α → ℝ) {θ₀ : Fin N → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (fun θ ↦ f θ a) θ₀)
    (hM : Function.Injective (lossJacobian (regResidual f g) θ₀).mulVec)
    {k : ℕ} {rtol : ℝ} (hk : (lossJacobian (regResidual f g) θ₀).rank ≤ k)
    (hrtol : ∀ s ∈ (lossJacobian (regResidual f g) θ₀).posSingularValueSet,
      rtol * (Matrix.toEuclideanLin (lossJacobian (regResidual f g) θ₀)).singularValues 0 ≤ s)
    (η : ℝ) :
    svenStepVec (lossJacobian (regResidual f g) θ₀) (regResidual f g θ₀) k rtol η =
      -(η / (2 * (Fintype.card α : ℝ))) •
        ((naturalMetric (lossJacobian (regResidual f g) θ₀))⁻¹ *ᵥ
          (fun i ↦ fderiv ℝ (regLoss f g) θ₀ (Pi.single i 1))) := by
  rw [svenStepVec_eq_naturalGradient hM (regResidual f g θ₀) hk hrtol η]
  congr 2
  ext i
  rw [← Nat.cast_smul_eq_nsmul ℝ 2, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat,
    lossJacobian_regResidual_eq, regLoss_fderiv_eq g hf i]

end UnderParametrized

/-! ### 2. Over-parametrized singularity, metric pseudoinverse, and minimum-norm property -/

section OverParametrized

private lemma pinv_smul_real {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A : Matrix m n ℝ) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    have hL : (c • A) * (c⁻¹ • A.pinv) = A * A.pinv := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hR : (c⁻¹ • A.pinv) * (c • A) = A.pinv * A := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hL, Matrix.mul_smul, Matrix.mul_pinv_mul_self]
    · rw [hR, Matrix.mul_smul, Matrix.pinv_mul_self_mul_pinv]
    · rw [hL]; exact Matrix.isHermitian_mul_pinv A
    · rw [hR]; exact Matrix.isHermitian_pinv_mul A

/-- **Failure of column injectivity in the over-parametrized regime.** When `Fintype.card α < N`
(fewer data points than parameters), `M.mulVec` cannot be injective. -/
theorem not_mulVec_injective_of_card_lt {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (hlt : Fintype.card α < N) :
    ¬ Function.Injective M.mulVec :=
  fun hinj ↦ absurd (card_le_of_mulVec_injective hinj) (not_le_of_gt hlt)

/-- **Non-invertibility of `Mᵀ * M` in the over-parametrized regime.** When `Fintype.card α < N`,
`Mᵀ * M` is never a unit. -/
theorem not_isUnit_transpose_mul_self_of_card_lt {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (hlt : Fintype.card α < N) :
    ¬ IsUnit (Mᵀ * M) := by
  intro hu
  have hinj : Function.Injective M.mulVec := by
    rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  exact not_mulVec_injective_of_card_lt M hlt hinj

/-- **Zero determinant of `Mᵀ * M` in the over-parametrized regime.** When `Fintype.card α < N`,
`(Mᵀ * M).det = 0`. -/
theorem det_transpose_mul_self_eq_zero_of_card_lt {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (hlt : Fintype.card α < N) :
    (Mᵀ * M).det = 0 := by
  by_contra h0
  exact not_isUnit_transpose_mul_self_of_card_lt M hlt
    ((Matrix.isUnit_iff_isUnit_det (Mᵀ * M)).mpr (Ne.isUnit h0))

/-- **Zero determinant of the empirical natural gradient metric in the over-parametrized regime.**
When `Fintype.card α < N`, `(naturalMetric M).det = 0`. -/
theorem det_naturalMetric_eq_zero_of_card_lt {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (hlt : Fintype.card α < N) :
    (naturalMetric M).det = 0 := by
  rw [naturalMetric_def, Matrix.det_smul, det_transpose_mul_self_eq_zero_of_card_lt M hlt, mul_zero]

/-- **Singularity of the empirical natural gradient metric in the over-parametrized regime.**
When `Fintype.card α < N`, `naturalMetric M` is never a unit. -/
theorem not_isUnit_naturalMetric_of_card_lt {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (hlt : Fintype.card α < N) :
    ¬ IsUnit (naturalMetric M) := by
  intro hu
  have hdet : IsUnit (naturalMetric M).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [det_naturalMetric_eq_zero_of_card_lt M hlt] at hdet
  exact not_isUnit_zero hdet

/-- **Universal Gram pseudoinverse identity.** For every `M : Matrix α (Fin N) ℝ` (in any
parametrization regime and with no rank assumption), `(Mᵀ * M).pinv = M.pinv * M.pinvᵀ`. -/
theorem pinv_transpose_mul_self {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) :
    (Mᵀ * M).pinv = M.pinv * M.pinvᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_conjTranspose_mul_self M

/-- **Universal natural gradient metric pseudoinverse identity.** For every
`M : Matrix α (Fin N) ℝ`, `(naturalMetric M).pinv = (Fintype.card α : ℝ) • (M.pinv * M.pinvᵀ)`. -/
theorem pinv_naturalMetric_eq {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) :
    (naturalMetric M).pinv = (Fintype.card α : ℝ) • (M.pinv * M.pinvᵀ) := by
  rw [naturalMetric_def, pinv_smul_real, pinv_transpose_mul_self]
  simp

/-- **Universal action of `(naturalMetric M).pinv` on the gradient `2 • (Mᵀ *ᵥ r)`.** For every
`M : Matrix α (Fin N) ℝ` and `r : α → ℝ` (including when `naturalMetric M` is singular),
`(naturalMetric M).pinv *ᵥ (2 • (Mᵀ *ᵥ r)) = (2 * Fintype.card α) • (M.pinv *ᵥ r)`. -/
theorem pinv_naturalMetric_mulVec_grad {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) :
    (naturalMetric M).pinv *ᵥ (2 • (Mᵀ *ᵥ r)) =
      (2 * (Fintype.card α : ℝ)) • (M.pinv *ᵥ r) := by
  have hpinv_prod : M.pinv * M.pinvᵀ * Mᵀ = M.pinv := by
    calc M.pinv * M.pinvᵀ * Mᵀ
        = M.pinv * (M * M.pinv)ᵀ := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M.pinv * (M * M.pinv) := by
          rw [show (M * M.pinv)ᵀ = M * M.pinv from
            (Matrix.isHermitian_mul_pinv M).eq]
      _ = M.pinv * M * M.pinv := (Matrix.mul_assoc _ _ _).symm
      _ = M.pinv := Matrix.pinv_mul_self_mul_pinv M
  rw [pinv_naturalMetric_eq, ← Nat.cast_smul_eq_nsmul ℝ 2, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hpinv_prod, smul_smul, Nat.cast_ofNat, mul_comm]

/-- **Universal Sven–natural-gradient pseudoinverse equivalence.** Under `[Nonempty α]` and
full-rank SVD truncation (in any parametrization regime, including over-parametrized where
`naturalMetric M` is singular), `svenStepVec M r k rtol η` coincides with the natural gradient
step preconditioned by `(naturalMetric M).pinv`. -/
theorem svenStepVec_eq_naturalGradient_pinv {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k)
    (hrtol : ∀ s ∈ M.posSingularValueSet,
      rtol * (Matrix.toEuclideanLin M).singularValues 0 ≤ s)
    (η : ℝ) :
    svenStepVec M r k rtol η =
      -(η / (2 * (Fintype.card α : ℝ))) • ((naturalMetric M).pinv *ᵥ (2 • (Mᵀ *ᵥ r))) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [svenStepVec_def, svenTruncPinv_eq_pinv_of_rank_le hk hrtol,
    pinv_naturalMetric_mulVec_grad, smul_smul]
  congr 1
  field_simp

/-- **Universal Sven–natural-gradient pseudoinverse equivalence for nonpositive `rtol`.** Under
`[Nonempty α]`, `M.rank ≤ k`, and `rtol ≤ 0` (in any parametrization regime),
`svenStepVec M r k rtol η` coincides with the natural gradient step preconditioned by
`(naturalMetric M).pinv`. -/
theorem svenStepVec_eq_naturalGradient_pinv_of_nonpos {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k) (hrtol : rtol ≤ 0) (η : ℝ) :
    svenStepVec M r k rtol η =
      -(η / (2 * (Fintype.card α : ℝ))) • ((naturalMetric M).pinv *ᵥ (2 • (Mᵀ *ᵥ r))) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [svenStepVec_def, svenTruncPinv_eq_pinv_of_rank_le_of_nonpos hk hrtol,
    pinv_naturalMetric_mulVec_grad, smul_smul]
  congr 1
  field_simp

/-- **Regression-loss gradient form of universal Sven–natural-gradient pseudoinverse equivalence.**
Under `[Nonempty α]`, pointwise differentiability of `f`, and full-rank SVD truncation (including
when `naturalMetric M` is singular), the Sven step equals the
`(naturalMetric M).pinv`-preconditioned gradient step on `regLoss f g`. -/
theorem svenStepVec_regLoss_eq_naturalGradient_pinv {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    {f : (Fin N → ℝ) → α → ℝ} (g : α → ℝ) {θ₀ : Fin N → ℝ}
    (hf : ∀ a, DifferentiableAt ℝ (fun θ ↦ f θ a) θ₀)
    {k : ℕ} {rtol : ℝ} (hk : (lossJacobian (regResidual f g) θ₀).rank ≤ k)
    (hrtol : ∀ s ∈ (lossJacobian (regResidual f g) θ₀).posSingularValueSet,
      rtol * (Matrix.toEuclideanLin (lossJacobian (regResidual f g) θ₀)).singularValues 0 ≤ s)
    (η : ℝ) :
    svenStepVec (lossJacobian (regResidual f g) θ₀) (regResidual f g θ₀) k rtol η =
      -(η / (2 * (Fintype.card α : ℝ))) •
        ((naturalMetric (lossJacobian (regResidual f g) θ₀)).pinv *ᵥ
          (fun i ↦ fderiv ℝ (regLoss f g) θ₀ (Pi.single i 1))) := by
  rw [svenStepVec_eq_naturalGradient_pinv _ (regResidual f g θ₀) hk hrtol η]
  congr 2
  ext i
  rw [← Nat.cast_smul_eq_nsmul ℝ 2, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat,
    lossJacobian_regResidual_eq, regLoss_fderiv_eq g hf i]

/-- **Over-parametrized sample count bound.** If `M : Matrix α (Fin N) ℝ` has injective `vecMul`
(full row rank), then `Fintype.card α ≤ N`. -/
theorem card_le_of_vecMul_injective {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.vecMul) :
    Fintype.card α ≤ N := by
  classical
  have hrank : M.rank = Fintype.card α :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card M).mp
      ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mpr hM)
  rw [← Fintype.card_fin N, ← hrank]
  exact M.rank_le_card_width

/-- **Exact zero-residual interpolation and strict minimum-norm optimality in the over-parametrized
regime.** When `Function.Injective M.vecMul`, `δθ = -(M.pinv *ᵥ r)` solves `r + M *ᵥ δθ = 0`
exactly and has strictly smaller Euclidean norm `‖WithLp.toLp 2 δθ‖ < ‖WithLp.toLp 2 δθ'‖` than
every other exact solution `δθ' ≠ δθ`. -/
theorem exact_zero_loss_min_norm_overParam {α : Type*} [Fintype α] {N : ℕ}
    {M : Matrix α (Fin N) ℝ} (hM : Function.Injective M.vecMul) (r : α → ℝ) :
    r + M *ᵥ (-(M.pinv *ᵥ r)) = 0 ∧
      ∀ δθ' : Fin N → ℝ, r + M *ᵥ δθ' = 0 → δθ' ≠ -(M.pinv *ᵥ r) →
        ‖WithLp.toLp 2 (-(M.pinv *ᵥ r))‖ < ‖WithLp.toLp 2 δθ'‖ := by
  classical
  have hMM : M * M.pinv = (1 : Matrix α α ℝ) :=
    Matrix.self_mul_pinv_eq_one_of_vecMul_injective hM
  have hexact : r + M *ᵥ (-(M.pinv *ᵥ r)) = 0 := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, add_neg_cancel]
  refine ⟨hexact, fun δθ' hsol hne ↦ ?_⟩
  have htrunc := linearized_leastSquares_of_full_trunc_of_nonpos (M := M) r le_rfl le_rfl
  rw [svenTruncPinv_eq_pinv_of_rank_le_of_nonpos le_rfl le_rfl] at htrunc
  have hmin' : ∀ δθ'' : Fin N → ℝ,
      ∑ a, (r a + (M *ᵥ δθ') a) ^ 2 ≤ ∑ a, (r a + (M *ᵥ δθ'') a) ^ 2 := fun δθ'' ↦ by
    have hzero : ∑ a, (r a + (M *ᵥ δθ') a) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have ha : r a + (M *ᵥ δθ') a = 0 := congr_fun hsol a
      rw [ha, sq, mul_zero]
    rw [hzero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨hle, heq⟩ := htrunc.2 δθ' hmin'
  exact lt_of_le_of_ne hle fun hnorm ↦ hne (heq hnorm.symm)

end OverParametrized

/-! ### 3. $\kappa$-scaling invariance vs. overdetermined non-collinearity -/

section KappaScaling

/-- **Critically determined $\kappa$-scaling invariance ($N \times N$ invertible Jacobian).** When
`M = lossJacobian R θ₀ : Matrix (Fin N) (Fin N) ℝ` is invertible (`IsUnit M`), all residuals
`R θ₀ a` are nonzero, and `κ ≠ 0`, `effJacobian R κ θ₀` is invertible and
`(effJacobian R κ θ₀)⁻¹ *ᵥ (fun a ↦ |R θ₀ a| ^ κ) = (1 / κ) • (M⁻¹ *ᵥ R θ₀)`. -/
theorem effJacobian_critically_determined_inv_mulVec {N : ℕ}
    {R : (Fin N → ℝ) → Fin N → ℝ} {θ₀ : Fin N → ℝ}
    (hR : ∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀)
    (hM : IsUnit (lossJacobian R θ₀))
    (hne : ∀ a, R θ₀ a ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    IsUnit (effJacobian R κ θ₀) ∧
      (effJacobian R κ θ₀)⁻¹ *ᵥ (fun a ↦ |R θ₀ a| ^ κ) =
        (1 / κ) • ((lossJacobian R θ₀)⁻¹ *ᵥ R θ₀) := by
  let M := lossJacobian R θ₀
  let d : Fin N → ℝ := fun a ↦ κ * |R θ₀ a| ^ (κ - 1) * (if 0 ≤ R θ₀ a then 1 else -1)
  have heff : effJacobian R κ θ₀ = Matrix.diagonal d * M := by
    ext a i
    rw [effJacobian_apply_of_ne_zero κ (hR a) (hne a) i, Matrix.diagonal_mul]
  have hd_ne : ∀ a, d a ≠ 0 := fun a ↦ by
    dsimp [d]
    refine mul_ne_zero (mul_ne_zero hκ (Real.rpow_pos_of_pos (abs_pos.mpr (hne a)) _).ne') ?_
    split_ifs <;> norm_num
  have hd_unit : IsUnit (Matrix.diagonal d) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun a ↦ isUnit_iff_ne_zero.mpr (hd_ne a))
  have heff_unit : IsUnit (effJacobian R κ θ₀) := by
    rw [heff]
    exact hd_unit.mul hM
  have hdetD : IsUnit (Matrix.diagonal d).det := (Matrix.isUnit_iff_isUnit_det _).mp hd_unit
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hinv_eq : (Matrix.diagonal d * M)⁻¹ = M⁻¹ * (Matrix.diagonal d)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Matrix.diagonal d * M) * (M⁻¹ * (Matrix.diagonal d)⁻¹)
        = Matrix.diagonal d * (M * M⁻¹) * (Matrix.diagonal d)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hdetM, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetD]
  have hinv_diag : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun a ↦ (d a)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun a ↦ d a * (d a)⁻¹) = fun _ ↦ 1 := funext fun a ↦ mul_inv_cancel₀ (hd_ne a)
    rw [h1, Matrix.diagonal_one]
  have hdiag_vec :
      Matrix.diagonal (fun a ↦ (d a)⁻¹) *ᵥ (fun a ↦ |R θ₀ a| ^ κ) = (1 / κ) • R θ₀ := by
    ext a
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, d]
    have hx : R θ₀ a ≠ 0 := hne a
    have hrpow : |R θ₀ a| ^ (κ - 1) = |R θ₀ a| ^ κ / |R θ₀ a| :=
      Real.rpow_sub_one (abs_ne_zero.mpr hx) κ
    rw [hrpow]
    by_cases hx0 : 0 ≤ R θ₀ a
    · have habs : |R θ₀ a| = R θ₀ a := abs_of_nonneg hx0
      have hrpos : 0 < (R θ₀ a) ^ κ :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne hx0 hx.symm) κ
      simp only [hx0, ↓reduceIte, habs]
      field_simp [hκ, hx, hrpos.ne']
    · have hxneg : R θ₀ a < 0 := not_le.mp hx0
      have habs : |R θ₀ a| = -R θ₀ a := abs_of_neg hxneg
      have hrpos : 0 < (-R θ₀ a) ^ κ := Real.rpow_pos_of_pos (neg_pos.mpr hxneg) κ
      simp only [hx0, ↓reduceIte, habs]
      field_simp [hκ, hx, hrpos.ne']
  refine ⟨heff_unit, ?_⟩
  rw [heff, hinv_eq, hinv_diag, ← Matrix.mulVec_mulVec, hdiag_vec, Matrix.mulVec_smul]

/-- **Pseudoinverse form of critically determined $\kappa$-scaling invariance.** Under the
hypotheses of `effJacobian_critically_determined_inv_mulVec`,
`(effJacobian R κ θ₀).pinv *ᵥ (fun a ↦ |R θ₀ a| ^ κ)` equals
`(1 / κ) • ((lossJacobian R θ₀).pinv *ᵥ R θ₀)`. -/
theorem effJacobian_critically_determined_pinv_mulVec {N : ℕ}
    {R : (Fin N → ℝ) → Fin N → ℝ} {θ₀ : Fin N → ℝ}
    (hR : ∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀)
    (hM : IsUnit (lossJacobian R θ₀))
    (hne : ∀ a, R θ₀ a ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    (effJacobian R κ θ₀).pinv *ᵥ (fun a ↦ |R θ₀ a| ^ κ) =
      (1 / κ) • ((lossJacobian R θ₀).pinv *ᵥ R θ₀) := by
  obtain ⟨heff_unit, hinv⟩ := effJacobian_critically_determined_inv_mulVec hR hM hne hκ
  rw [Matrix.IsUnit.pinv_eq_inv heff_unit, Matrix.IsUnit.pinv_eq_inv hM, hinv]

/-- **Left scalar scaling of Moore–Penrose pseudoinverse steps.** For any `M : Matrix α (Fin N) ℝ`,
`r : α → ℝ`, and `c : ℝ`, `(c • M).pinv *ᵥ r = c⁻¹ • (M.pinv *ᵥ r)`. -/
theorem pinv_smul_left_mulVec {α : Type*} [Fintype α] {N : ℕ}
    (M : Matrix α (Fin N) ℝ) (r : α → ℝ) (c : ℝ) :
    (c • M).pinv *ᵥ r = c⁻¹ • (M.pinv *ᵥ r) := by
  rw [pinv_smul_real, Matrix.smul_mulVec]

private lemma pinv_orthogonal_diagonal_mul {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    {s : α → ℝ} (hs : ∀ a, s a * s a = 1) (M : Matrix α (Fin N) ℝ) :
    (Matrix.diagonal s * M).pinv = M.pinv * Matrix.diagonal s := by
  let S := Matrix.diagonal s
  have hSS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hs]
  have hST : Sᵀ = S := Matrix.diagonal_transpose s
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hL : (S * M) * (M.pinv * S) = S * (M * M.pinv) * S := by
    simp only [Matrix.mul_assoc]
  have hR : (M.pinv * S) * (S * M) = M.pinv * M := by
    calc (M.pinv * S) * (S * M)
        = M.pinv * (S * S) * M := by simp only [Matrix.mul_assoc]
      _ = M.pinv * M := by rw [hSS, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (S * M) * (M.pinv * S) * (S * M)
        = S * (M * M.pinv * (S * S) * M) := by simp only [Matrix.mul_assoc]
      _ = S * (M * M.pinv * M) := by rw [hSS, Matrix.mul_one]
      _ = S * M := by rw [Matrix.mul_pinv_mul_self]
  · calc (M.pinv * S) * (S * M) * (M.pinv * S)
        = (M.pinv * M * M.pinv) * S := by rw [hR]; simp only [Matrix.mul_assoc]
      _ = M.pinv * S := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hL, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, hST]
    have hMM : (M * M.pinv)ᵀ = M * M.pinv := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_pinv M
    rw [hMM]
    simp only [Matrix.mul_assoc]
  · rw [hR]
    exact Matrix.isHermitian_pinv_mul M

/-- **Uniform-magnitude $\kappa$-scaling invariance across arbitrary dimensions.** When all
residuals share a common positive magnitude `∀ a, |R θ₀ a| = c` (`0 < c`) and `κ ≠ 0`, the effective
Jacobian `effJacobian R κ θ₀` factors as `(κ * c ^ (κ - 1)) • (S * lossJacobian R θ₀)` with a
diagonal sign matrix `S`, so `(effJacobian R κ θ₀).pinv *ᵥ (fun a ↦ |R θ₀ a| ^ κ)` equals
`(1 / κ) • ((lossJacobian R θ₀).pinv *ᵥ R θ₀)` for any `α` and `N`. -/
theorem effJacobian_uniform_magnitude_pinv_mulVec {α : Type*} [Fintype α] {N : ℕ}
    {R : (Fin N → ℝ) → α → ℝ} {θ₀ : Fin N → ℝ}
    (hR : ∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀)
    {c : ℝ} (hc : 0 < c) (hunif : ∀ a, |R θ₀ a| = c)
    {κ : ℝ} (hκ : κ ≠ 0) :
    (effJacobian R κ θ₀).pinv *ᵥ (fun a ↦ |R θ₀ a| ^ κ) =
      (1 / κ) • ((lossJacobian R θ₀).pinv *ᵥ R θ₀) := by
  classical
  let M := lossJacobian R θ₀
  let s : α → ℝ := fun a ↦ if 0 ≤ R θ₀ a then 1 else -1
  let S : Matrix α α ℝ := Matrix.diagonal s
  let scale : ℝ := κ * c ^ (κ - 1)
  have hne : ∀ a, R θ₀ a ≠ 0 := fun a ↦ abs_ne_zero.mp (hunif a ▸ hc.ne')
  have heff : effJacobian R κ θ₀ = scale • (S * M) := by
    ext a i
    rw [effJacobian_apply_of_ne_zero κ (hR a) (hne a) i, hunif a, Matrix.smul_apply,
      Matrix.diagonal_mul, smul_eq_mul]
    dsimp [M, scale, s]
    ring
  have hs_sq : ∀ a, s a * s a = 1 := fun a ↦ by
    dsimp [s]
    split_ifs <;> norm_num
  have hSS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hs_sq]
  have hpow_ne : c ^ (κ - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hres_eq : (fun a ↦ |R θ₀ a| ^ κ) = c ^ (κ - 1) • (S *ᵥ R θ₀) := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, S, Matrix.mulVec_diagonal]
    have hsr : s a * R θ₀ a = c := by
      rw [← hunif a]
      dsimp [s]
      by_cases hx0 : 0 ≤ R θ₀ a
      · simp [hx0, abs_of_nonneg hx0]
      · simp [hx0, abs_of_neg (not_le.mp hx0)]
    rw [hunif a, hsr, ← Real.rpow_add_one hc.ne' (κ - 1), sub_add_cancel]
  rw [heff, hres_eq, pinv_smul_left_mulVec, pinv_orthogonal_diagonal_mul hs_sq,
    Matrix.mulVec_smul, show Matrix.diagonal s = S from rfl, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, hSS, Matrix.mul_one, smul_smul]
  congr 1
  dsimp [scale]
  field_simp [hκ, hpow_ne]

/-- **Concrete strictly overdetermined $3 \times 2$ counterexample to $\kappa$-collinearity.**
For the linear model `f θ = ![θ 0, θ 1, θ 0 + θ 1]`, target `g = ![-1, -2, -1]`, residual
`R = regResidual f g`, and `θ₀ = ![0, 0]`, the system is strictly under-parametrized (`2 < 3`) with
full column rank and strictly positive residuals, yet the `κ = 1` and `κ = 2` pseudoinverse steps
equal `![1 / 3, 4 / 3]` and `![1 / 18, 8 / 9]`, which are not scalar multiples of one another. -/
theorem underParam_kappa_step_witness :
    let f : (Fin 2 → ℝ) → Fin 3 → ℝ := fun θ ↦ ![θ 0, θ 1, θ 0 + θ 1]
    let g : Fin 3 → ℝ := ![-1, -2, -1]
    let θ₀ : Fin 2 → ℝ := ![0, 0]
    let R := regResidual f g
    let v₁ := (effJacobian R 1 θ₀).pinv *ᵥ (fun a ↦ |R θ₀ a| ^ (1 : ℝ))
    let v₂ := (effJacobian R 2 θ₀).pinv *ᵥ (fun a ↦ |R θ₀ a| ^ (2 : ℝ))
    Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧
      (∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀) ∧
      Function.Injective (lossJacobian R θ₀).mulVec ∧
      (∀ a, 0 < R θ₀ a) ∧
      v₁ = ![1 / 3, 4 / 3] ∧
      v₂ = ![1 / 18, 8 / 9] ∧
      ¬ ∃ c : ℝ, v₂ = c • v₁ := by
  intro f g θ₀ R v₁ v₂
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hR0 : HasFDerivAt (fun θ ↦ R θ 0) p₀ θ₀ := by
    have hfn : (fun θ : Fin 2 → ℝ ↦ R θ 0) = fun θ ↦ p₀ θ - (-1 : ℝ) := rfl
    rw [hfn]
    exact p₀.hasFDerivAt.sub_const (-1 : ℝ)
  have hR1 : HasFDerivAt (fun θ ↦ R θ 1) p₁ θ₀ := by
    have hfn : (fun θ : Fin 2 → ℝ ↦ R θ 1) = fun θ ↦ p₁ θ - (-2 : ℝ) := rfl
    rw [hfn]
    exact p₁.hasFDerivAt.sub_const (-2 : ℝ)
  have hR2 : HasFDerivAt (fun θ ↦ R θ 2) (p₀ + p₁) θ₀ := by
    have hfn : (fun θ : Fin 2 → ℝ ↦ R θ 2) = fun θ ↦ (p₀ θ + p₁ θ) - (-1 : ℝ) := rfl
    rw [hfn]
    exact (p₀.hasFDerivAt.fun_add p₁.hasFDerivAt).sub_const (-1 : ℝ)
  have hRdiff : ∀ a : Fin 3, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀ := fun a ↦ by
    fin_cases a
    · exact hR0.differentiableAt
    · exact hR1.differentiableAt
    · exact hR2.differentiableAt
  let M₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  have hjac : lossJacobian R θ₀ = M₁ := by
    ext a i
    fin_cases a <;> fin_cases i <;>
      simp [lossJacobian_apply, M₁, hR0.fderiv, hR1.fderiv, hR2.fderiv, p₀, p₁]
  have hM₁_inj : Function.Injective M₁.mulVec := fun u w huw ↦ by
    have h0 : u 0 = w 0 := by
      simpa [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huw 0
    have h1 : u 1 = w 1 := by
      simpa [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huw 1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hres0 : R θ₀ 0 = 1 := by simp [R, regResidual_apply, f, g, θ₀]
  have hres1 : R θ₀ 1 = 2 := by simp [R, regResidual_apply, f, g, θ₀]
  have hres2 : R θ₀ 2 = 1 := by simp [R, regResidual_apply, f, g, θ₀]
  have hres_pos : ∀ a : Fin 3, 0 < R θ₀ a := fun a ↦ by
    fin_cases a <;> simp [R, regResidual_apply, f, g, θ₀]
  have hres_ne : ∀ a : Fin 3, R θ₀ a ≠ 0 := fun a ↦ (hres_pos a).ne'
  have heff1 : effJacobian R 1 θ₀ = M₁ := by
    ext a i
    rw [effJacobian_apply_of_ne_zero 1 (hRdiff a) (hres_ne a) i, hjac]
    fin_cases a <;> fin_cases i <;> simp [M₁, hres0, hres1, hres2]
  let M₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 4], ![2, 2]]
  have heff2 : effJacobian R 2 θ₀ = M₂ := by
    ext a i
    rw [effJacobian_apply_of_ne_zero 2 (hRdiff a) (hres_ne a) i, hjac]
    fin_cases a <;> fin_cases i <;> simp [M₁, M₂, hres0, hres1, hres2]; norm_num
  have hM₂_inj : Function.Injective M₂.mulVec := fun u w huw ↦ by
    have h0 : 2 * u 0 = 2 * w 0 := by
      simpa [M₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huw 0
    have h1 : 4 * u 1 = 4 * w 1 := by
      simpa [M₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun huw 1
    ext i
    fin_cases i
    · change u 0 = w 0; linarith
    · change u 1 = w 1; linarith
  have hG1inv : (M₁ᵀ * M₁)⁻¹ = Matrix.of ![![(2 : ℝ) / 3, -(1 / 3)], ![-(1 / 3), 2 / 3]] :=
    Matrix.inv_eq_right_inv (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₁, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
  have hG2inv :
      (M₂ᵀ * M₂)⁻¹ = Matrix.of ![![(5 : ℝ) / 36, -(1 / 36)], ![-(1 / 36), 1 / 18]] :=
    Matrix.inv_eq_right_inv (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₂, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
  have hv₁ : v₁ = ![1 / 3, 4 / 3] := by
    dsimp [v₁]
    rw [heff1, pinv_eq_inv_transpose_mul hM₁_inj, hG1inv, ← Matrix.mulVec_mulVec]
    ext i
    fin_cases i <;>
      simp [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
        hres0, hres1, hres2] <;> norm_num
  have hv₂ : v₂ = ![1 / 18, 8 / 9] := by
    dsimp [v₂]
    rw [heff2, pinv_eq_inv_transpose_mul hM₂_inj, hG2inv, ← Matrix.mulVec_mulVec]
    ext i
    fin_cases i <;>
      simp [M₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
        hres0, hres1, hres2] <;> norm_num
  have hnot_collinear : ¬ ∃ c : ℝ, v₂ = c • v₁ := by
    rintro ⟨c, hc⟩
    rw [hv₁, hv₂] at hc
    have hc0 := congr_fun hc 0
    have hc1 := congr_fun hc 1
    simp at hc0 hc1
    linarith
  refine ⟨by simp, hRdiff, ?_, hres_pos, hv₁, hv₂, hnot_collinear⟩
  rwa [hjac]

/-- **Existence of a strictly under-parametrized linear regression problem where distinct $\kappa$
yield non-collinear pseudoinverse steps.** There exist `f : (Fin 2 → ℝ) → Fin 3 → ℝ`,
`g : Fin 3 → ℝ`, and `θ₀ : Fin 2 → ℝ` with `Fintype.card (Fin 2) < Fintype.card (Fin 3)`,
differentiable residuals, full column-rank Jacobian, and strictly positive residuals such that the
`κ = 1` and `κ = 2` effective-residual pseudoinverse steps equal `![1 / 3, 4 / 3]` and
`![1 / 18, 8 / 9]` and are not scalar multiples of one another. -/
theorem exists_underParam_kappa_step_not_collinear :
    ∃ (f : (Fin 2 → ℝ) → Fin 3 → ℝ) (g : Fin 3 → ℝ) (θ₀ : Fin 2 → ℝ),
      let R := regResidual f g
      let v₁ := (effJacobian R 1 θ₀).pinv *ᵥ (fun a ↦ |R θ₀ a| ^ (1 : ℝ))
      let v₂ := (effJacobian R 2 θ₀).pinv *ᵥ (fun a ↦ |R θ₀ a| ^ (2 : ℝ))
      Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧
        (∀ a, DifferentiableAt ℝ (fun θ ↦ R θ a) θ₀) ∧
        Function.Injective (lossJacobian R θ₀).mulVec ∧
        (∀ a, 0 < R θ₀ a) ∧
        v₁ = ![1 / 3, 4 / 3] ∧
        v₂ = ![1 / 18, 8 / 9] ∧
        ¬ ∃ c : ℝ, v₂ = c • v₁ :=
  ⟨_, _, _, underParam_kappa_step_witness⟩

end KappaScaling

end Papers.arxiv_2604_01279
