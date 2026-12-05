module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2601_01902.StencilLearning

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Convex Projections and First-Order Optimization Helpers for Stencil Learning

Box projection, affine orthogonal projection, objective gradient and smoothness bounds
($L = \|A\|_2^2 + \lambda = \|A^\top A\|_2 + \lambda$), and supplementary first-order solvers
(projected gradient and Nesterov accelerated projected gradient) supporting Section 3
(`sec:learning`) of Victory C. Obieke and Ameh Emmanuel Sunday, *An Energy-Stable Approach for
Learning Derivative Operators from Noisy Data for Maxwell's Equations* (`arXiv:2601.01902v7`,
`main_inline_references.tex`). Standard constrained ADMM is formalized in
`Papers.arxiv_2601_01902.ADMM` and structure-preserving SP-ADMM in
`Papers.arxiv_2601_01902.SPADMM`.

## Main declarations

* **Affine orthogonal projection**: `Papers.arxiv_2601_01902.projEq`,
  `Papers.arxiv_2601_01902.mulVec_projEq`,
  `Papers.arxiv_2601_01902.projEq_eq_self_of_mulVec_eq`,
  `Papers.arxiv_2601_01902.projEq_idem`,
  `Papers.arxiv_2601_01902.sub_projEq_dotProduct_eq_zero`,
  `Papers.arxiv_2601_01902.dotProduct_sub_eq_add_projEq`,
  `Papers.arxiv_2601_01902.isMinOn_projEq`,
  `Papers.arxiv_2601_01902.existsUnique_isMinOn_projEq`,
  `Papers.arxiv_2601_01902.dotProduct_projEq_sub_le`,
  `Papers.arxiv_2601_01902.lipschitzWith_projEq`,
  `Papers.arxiv_2601_01902.projEq_constraintMatrix_mem_eqFeasibleSet`,
  `Papers.arxiv_2601_01902.isSkewStencil_projEq_constraintMatrix_zero`, and
  `Papers.arxiv_2601_01902.projEq_constraintMatrix_zero_apply`.
* **Gradient, smoothness constant, PG, and NAG**: `Papers.arxiv_2601_01902.lsGrad`,
  `Papers.arxiv_2601_01902.lsObj_add_eq`, `Papers.arxiv_2601_01902.hasGradientAt_lsObjLp`,
  `Papers.arxiv_2601_01902.matrixEuclideanCLM`,
  `Papers.arxiv_2601_01902.norm_matrixEuclideanCLM_sq_eq_norm_transpose_mul`,
  `Papers.arxiv_2601_01902.lsSmoothConst`,
  `Papers.arxiv_2601_01902.lsSmoothConst_eq_norm_transpose_mul`,
  `Papers.arxiv_2601_01902.lipschitzWith_lsGrad`, `Papers.arxiv_2601_01902.pgStep`,
  `Papers.arxiv_2601_01902.pgStep_eq_self_iff_isMinOn`,
  `Papers.arxiv_2601_01902.lsObj_pgStep_le_sub`,
  `Papers.arxiv_2601_01902.norm_pgStep_sub_sq_le`,
  `Papers.arxiv_2601_01902.norm_pgStep_iterate_sub_sq_le`,
  `Papers.arxiv_2601_01902.nagParamT`, `Papers.arxiv_2601_01902.nagBeta`,
  `Papers.arxiv_2601_01902.nagExtrapolate`, `Papers.arxiv_2601_01902.nagStep`,
  `Papers.arxiv_2601_01902.nagExtrapolate_mem_eqFeasibleSet`, and
  `Papers.arxiv_2601_01902.nagStep_self_eq_self_iff_isMinOn`.
* **Coordinatewise box projection**: `Papers.arxiv_2601_01902.projBox`,
  `Papers.arxiv_2601_01902.projBox_mem_boxSet`,
  `Papers.arxiv_2601_01902.sub_projBox_dotProduct_le_zero`,
  `Papers.arxiv_2601_01902.existsUnique_isMinOn_projBox`,
  `Papers.arxiv_2601_01902.lipschitzWith_projBox`,
  `Papers.arxiv_2601_01902.remark_seq_proj_box_then_eq_not_exact`, and
  `Papers.arxiv_2601_01902.remark_seq_proj_eq_then_box_infeasible`.

## Source correspondence

* Section 3.2 (`sec:learning`, `main_inline_references.tex:394-435`):
  * Box projection `projBox` and variational inequality `sub_projBox_dotProduct_le_zero` used by
    the constrained ADMM auxiliary update; quadratic gradient `lsGrad` and expansion `lsObj_add_eq`.
  * Supplementary affine-subspace projection (`projEq`), smoothness bounds, and first-order
    solvers (`pgStep`, `nagStep`) for the constrained least-squares objective `\eqref{eq:full-qP}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open Filter Set Topology
open scoped BigOperators Matrix NNReal RealInnerProductSpace

/-! ### Private Euclidean and Algebraic Helpers -/

section PrivateHelpers

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h; ext i
    have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ v j * v j := fun j _ ↦ mul_self_nonneg (v j)
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ i))
  · rintro rfl; simp

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma dotProduct_add_self_expand {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotProduct_sub_expand {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma norm_sq_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ ι), WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma lipschitzWith_one_of_dotProduct_le {R : ℕ}
    (f : (StencilIdx R → ℝ) → (StencilIdx R → ℝ))
    (h : ∀ z₁ z₂, (f z₁ - f z₂) ⬝ᵥ (f z₁ - f z₂) ≤ (z₁ - z₂) ⬝ᵥ (z₁ - z₂)) :
    LipschitzWith 1 (fun z : EuclideanSpace ℝ (StencilIdx R) ↦
      WithLp.toLp 2 (f (WithLp.ofLp z))) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hlhs : WithLp.toLp 2 (f (WithLp.ofLp z₁)) - WithLp.toLp 2 (f (WithLp.ofLp z₂)) =
      WithLp.toLp 2 (f (WithLp.ofLp z₁) - f (WithLp.ofLp z₂)) := WithLp.ofLp_injective 2 rfl
  have hrhs : z₁ - z₂ = WithLp.toLp 2 (WithLp.ofLp z₁ - WithLp.ofLp z₂) :=
    WithLp.ofLp_injective 2 rfl
  rw [hlhs, hrhs, norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct]
  exact h (WithLp.ofLp z₁) (WithLp.ofLp z₂)

private lemma stencilIdx_one_cases (ℓ : StencilIdx 1) :
    ℓ = stencilNegNat 1 le_rfl ∨ ℓ = stencilZero ∨ ℓ = stencilOfNat 1 le_rfl := by
  have h1 := stencilIdx_lower_le ℓ; have h2 := stencilIdx_le_upper ℓ
  have hcases : ℓ.1 = -1 ∨ ℓ.1 = 0 ∨ ℓ.1 = 1 := by omega
  rcases hcases with hm | h0 | hp
  · exact Or.inl (Subtype.ext (hm.trans (coe_stencilNegNat 1 le_rfl).symm))
  · exact Or.inr (Or.inl (Subtype.ext (h0.trans (coe_stencilZero 1).symm)))
  · exact Or.inr (Or.inr (Subtype.ext (hp.trans (coe_stencilOfNat 1 le_rfl).symm)))

private lemma dotProduct_stencilIdx_one (u v : StencilIdx 1 → ℝ) : u ⬝ᵥ v =
      u (stencilNegNat 1 le_rfl) * v (stencilNegNat 1 le_rfl) +
        u stencilZero * v stencilZero +
        u (stencilOfNat 1 le_rfl) * v (stencilOfNat 1 le_rfl) := by
  have h0 : stencilEquivFin 1 0 = stencilNegNat 1 le_rfl := by ext; simp
  have h1 : stencilEquivFin 1 1 = stencilZero := by ext; simp
  have h2 : stencilEquivFin 1 2 = stencilOfNat 1 le_rfl := by ext; simp
  rw [dotProduct, ← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three, h0, h1, h2]

private lemma nonneg_of_quad_poly_nonneg {a c M : ℝ} (hM : 0 < M)
    (hquad : ∀ t ∈ Set.Icc (0 : ℝ) M, 0 ≤ t * a + t ^ 2 * c) : 0 ≤ a := by
  by_contra ha_neg; push Not at ha_neg
  let t : ℝ := min M ((-a) / (2 * (|c| + 1)))
  have ht_pos : 0 < t := lt_min hM (div_pos (neg_pos.mpr ha_neg) (by positivity))
  have h1 := hquad t ⟨ht_pos.le, min_le_left _ _⟩
  have h2 : 0 ≤ a + t * c := nonneg_of_mul_nonneg_left (by nlinarith) ht_pos
  have htc : t * |c| ≤ (-a) / 2 := by
    have hle := mul_le_mul_of_nonneg_right (min_le_right M ((-a) / (2 * (|c| + 1)))) (abs_nonneg c)
    have hfrac : (-a) / (2 * (|c| + 1)) * |c| ≤ (-a) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [neg_pos.mpr ha_neg]
    exact hle.trans hfrac
  have hle_abs : t * c ≤ t * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) ht_pos.le; linarith

end PrivateHelpers

/-! ### Affine Orthogonal Projection (Section 3.2 projection helper) -/

section AffineProjection

/-- Explicit orthogonal projection onto the affine subspace `{w | C *ᵥ w = d}`
(Section 3.2 projection helper): `z - Cᵀ *ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ z - d))`. -/
noncomputable def projEq {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    (C : Matrix k (StencilIdx R) ℝ) (d : k → ℝ) (z : StencilIdx R → ℝ) :
    StencilIdx R → ℝ :=
  z - Cᵀ *ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ z - d))

/-- Definitional formula for `projEq`. -/
theorem projEq_def {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    (C : Matrix k (StencilIdx R) ℝ) (d : k → ℝ) (z : StencilIdx R → ℝ) :
    projEq C d z = z - Cᵀ *ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ z - d)) := by rfl

/-- Pointwise evaluation of `projEq`. -/
@[simp, grind =] theorem projEq_apply {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    (C : Matrix k (StencilIdx R) ℝ) (d : k → ℝ) (z : StencilIdx R → ℝ) (ℓ : StencilIdx R) :
    projEq C d z ℓ = z ℓ - (Cᵀ *ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ z - d))) ℓ := by rfl

/-- When `C * Cᵀ` has unit determinant, `projEq C d z` satisfies `C *ᵥ projEq C d z = d`. -/
theorem mulVec_projEq {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} (hC : IsUnit (C * Cᵀ).det)
    (d : k → ℝ) (z : StencilIdx R → ℝ) :
    C *ᵥ projEq C d z = d := by
  rw [projEq_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hC, Matrix.one_mulVec, sub_sub_cancel]

/-- Any point already satisfying `C *ᵥ z = d` is fixed by `projEq C d`. -/
theorem projEq_eq_self_of_mulVec_eq {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} {d : k → ℝ} {z : StencilIdx R → ℝ}
    (hz : C *ᵥ z = d) :
    projEq C d z = z := by
  rw [projEq_def, hz, sub_self, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]

/-- Idempotence of `projEq C d` when `(C * Cᵀ).det` is a unit. -/
theorem projEq_idem {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} (hC : IsUnit (C * Cᵀ).det)
    (d : k → ℝ) (z : StencilIdx R → ℝ) :
    projEq C d (projEq C d z) = projEq C d z :=
  projEq_eq_self_of_mulVec_eq (mulVec_projEq hC d z)

/-- Orthogonality of the projection residual `z - projEq C d z` to `{w | C *ᵥ w = d}`. -/
theorem sub_projEq_dotProduct_eq_zero {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} (hC : IsUnit (C * Cᵀ).det)
    {d : k → ℝ} (z : StencilIdx R → ℝ) {w : StencilIdx R → ℝ} (hw : C *ᵥ w = d) :
    (z - projEq C d z) ⬝ᵥ (w - projEq C d z) = 0 := by
  have hres : z - projEq C d z = Cᵀ *ᵥ ((C * Cᵀ)⁻¹ *ᵥ (C *ᵥ z - d)) := by
    rw [projEq_def, sub_sub_cancel]
  rw [hres, dotProduct_transpose_mulVec]
  have hsub : C *ᵥ (w - projEq C d z) = 0 := by
    rw [Matrix.mulVec_sub, hw, mulVec_projEq hC d z, sub_self]
  rw [hsub, dotProduct_zero]

/-- Pythagorean identity for `projEq C d z` on `{w | C *ᵥ w = d}`. -/
theorem dotProduct_sub_eq_add_projEq {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} (hC : IsUnit (C * Cᵀ).det)
    {d : k → ℝ} (z : StencilIdx R → ℝ) {w : StencilIdx R → ℝ} (hw : C *ᵥ w = d) :
    (w - z) ⬝ᵥ (w - z) =
      (w - projEq C d z) ⬝ᵥ (w - projEq C d z) +
        (projEq C d z - z) ⬝ᵥ (projEq C d z - z) := by
  have hsplit : w - z = (w - projEq C d z) + (projEq C d z - z) := by
    ext ℓ; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have horth : (w - projEq C d z) ⬝ᵥ (projEq C d z - z) = 0 := by
    have h := sub_projEq_dotProduct_eq_zero hC z hw
    have hneg : projEq C d z - z = -(z - projEq C d z) := by ext ℓ; simp
    rw [dotProduct_comm, hneg, neg_dotProduct, h, neg_zero]
  rw [hsplit, dotProduct_add_self_expand, horth]; ring

/-- `projEq C d z` minimizes squared Euclidean distance to `z` over `{w | C *ᵥ w = d}`. -/
theorem isMinOn_projEq {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} (hC : IsUnit (C * Cᵀ).det)
    (d : k → ℝ) (z : StencilIdx R → ℝ) :
    IsMinOn (fun w ↦ (w - z) ⬝ᵥ (w - z)) {w | C *ᵥ w = d} (projEq C d z) := by
  intro w hw
  change (projEq C d z - z) ⬝ᵥ (projEq C d z - z) ≤ (w - z) ⬝ᵥ (w - z)
  rw [dotProduct_sub_eq_add_projEq hC z hw]; linarith [dotProduct_self_nonneg (w - projEq C d z)]

/-- Existence and uniqueness of the Euclidean nearest point in `{w | C *ᵥ w = d}` to `z`. -/
theorem existsUnique_isMinOn_projEq {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} (hC : IsUnit (C * Cᵀ).det)
    (d : k → ℝ) (z : StencilIdx R → ℝ) :
    ∃! wStar ∈ {w | C *ᵥ w = d},
      ∀ w ∈ {w | C *ᵥ w = d}, (wStar - z) ⬝ᵥ (wStar - z) ≤ (w - z) ⬝ᵥ (w - z) := by
  refine ⟨projEq C d z, ⟨mulVec_projEq hC d z, isMinOn_projEq hC d z⟩, ?_⟩
  rintro w ⟨hw, hwmin⟩
  have hle := hwmin (projEq C d z) (mulVec_projEq hC d z)
  rw [dotProduct_sub_eq_add_projEq hC z hw] at hle
  have hnn : 0 ≤ (w - projEq C d z) ⬝ᵥ (w - projEq C d z) := dotProduct_self_nonneg _
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp (by linarith))

/-- Euclidean-norm optimality of `projEq` on `EuclideanSpace ℝ (StencilIdx R)`. -/
theorem norm_projEq_sub_le {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} (hC : IsUnit (C * Cᵀ).det)
    (d : k → ℝ) (z w : EuclideanSpace ℝ (StencilIdx R)) (hw : C *ᵥ WithLp.ofLp w = d) :
    ‖WithLp.toLp 2 (projEq C d (WithLp.ofLp z)) - z‖ ≤ ‖w - z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hlhs : WithLp.toLp 2 (projEq C d (WithLp.ofLp z)) - z =
      WithLp.toLp 2 (projEq C d (WithLp.ofLp z) - WithLp.ofLp z) := WithLp.ofLp_injective 2 rfl
  have hrhs : w - z = WithLp.toLp 2 (WithLp.ofLp w - WithLp.ofLp z) := WithLp.ofLp_injective 2 rfl
  rw [hlhs, hrhs, norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct]
  exact isMinOn_projEq hC d (WithLp.ofLp z) hw

/-- Nonexpansiveness of `projEq C d` in the squared Euclidean norm. -/
theorem dotProduct_projEq_sub_le {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} (hC : IsUnit (C * Cᵀ).det)
    (d : k → ℝ) (z₁ z₂ : StencilIdx R → ℝ) :
    (projEq C d z₁ - projEq C d z₂) ⬝ᵥ (projEq C d z₁ - projEq C d z₂) ≤
      (z₁ - z₂) ⬝ᵥ (z₁ - z₂) := by
  let p₁ := projEq C d z₁; let p₂ := projEq C d z₂
  have h1 := sub_projEq_dotProduct_eq_zero hC z₁ (mulVec_projEq hC d z₂)
  have h2 := sub_projEq_dotProduct_eq_zero hC z₂ (mulVec_projEq hC d z₁)
  have horth : ((z₁ - z₂) - (p₁ - p₂)) ⬝ᵥ (p₁ - p₂) = 0 := by
    have heq : (z₁ - z₂) - (p₁ - p₂) = (z₁ - p₁) - (z₂ - p₂) := by ext ℓ; simp; ring
    have hp : p₁ - p₂ = -(p₂ - p₁) := by ext ℓ; simp
    have h1' : (z₁ - p₁) ⬝ᵥ (p₁ - p₂) = 0 := by rw [hp, dotProduct_neg, h1, neg_zero]
    rw [heq, sub_dotProduct, h1', h2, sub_zero]
  have hsplit : z₁ - z₂ = (p₁ - p₂) + ((z₁ - z₂) - (p₁ - p₂)) := by ext ℓ; simp
  have hcomm : (p₁ - p₂) ⬝ᵥ ((z₁ - z₂) - (p₁ - p₂)) = 0 := by rw [dotProduct_comm, horth]
  have hpyth : (z₁ - z₂) ⬝ᵥ (z₁ - z₂) = (p₁ - p₂) ⬝ᵥ (p₁ - p₂) +
      ((z₁ - z₂) - (p₁ - p₂)) ⬝ᵥ ((z₁ - z₂) - (p₁ - p₂)) := by
    calc (z₁ - z₂) ⬝ᵥ (z₁ - z₂)
        = ((p₁ - p₂) + ((z₁ - z₂) - (p₁ - p₂))) ⬝ᵥ
            ((p₁ - p₂) + ((z₁ - z₂) - (p₁ - p₂))) := by rw [← hsplit]
      _ = (p₁ - p₂) ⬝ᵥ (p₁ - p₂) + 2 * ((p₁ - p₂) ⬝ᵥ ((z₁ - z₂) - (p₁ - p₂))) +
            ((z₁ - z₂) - (p₁ - p₂)) ⬝ᵥ ((z₁ - z₂) - (p₁ - p₂)) := dotProduct_add_self_expand _ _
      _ = (p₁ - p₂) ⬝ᵥ (p₁ - p₂) +
            ((z₁ - z₂) - (p₁ - p₂)) ⬝ᵥ ((z₁ - z₂) - (p₁ - p₂)) := by rw [hcomm]; ring
  linarith [dotProduct_self_nonneg ((z₁ - z₂) - (p₁ - p₂))]

/-- `projEq C d` is `1`-Lipschitz on `EuclideanSpace ℝ (StencilIdx R)`. -/
theorem lipschitzWith_projEq {k : Type*} [Fintype k] [DecidableEq k] {R : ℕ}
    {C : Matrix k (StencilIdx R) ℝ} (hC : IsUnit (C * Cᵀ).det) (d : k → ℝ) :
    LipschitzWith 1
      (fun z : EuclideanSpace ℝ (StencilIdx R) ↦ WithLp.toLp 2 (projEq C d (WithLp.ofLp z))) :=
  lipschitzWith_one_of_dotProduct_le (projEq C d) (dotProduct_projEq_sub_le hC d)

/-- `projEq (constraintMatrix R) d z` always belongs to `eqFeasibleSet R d`. -/
theorem projEq_constraintMatrix_mem_eqFeasibleSet (R : ℕ) (d : Fin (R + 1) → ℝ)
    (z : StencilIdx R → ℝ) :
    projEq (constraintMatrix R) d z ∈ eqFeasibleSet R d :=
  mem_eqFeasibleSet.mpr (mulVec_projEq (isUnit_det_constraintMatrix_mul_transpose R) d z)

/-- For homogeneous constraints `d = 0`, `projEq (constraintMatrix R) 0 z` is skew-symmetric. -/
theorem isSkewStencil_projEq_constraintMatrix_zero (R : ℕ) (z : StencilIdx R → ℝ) :
    IsSkewStencil (projEq (constraintMatrix R) 0 z) :=
  (mem_eqFeasibleSet_zero_iff_isSkewStencil _).mp
    (projEq_constraintMatrix_mem_eqFeasibleSet R 0 z)

/-- Explicit closed-form skew-symmetrization formula for `projEq (constraintMatrix R) 0 z`:
`projEq (constraintMatrix R) 0 z ℓ = (z ℓ - z (stencilNeg ℓ)) / 2`. -/
theorem projEq_constraintMatrix_zero_apply (R : ℕ) (z : StencilIdx R → ℝ) (ℓ : StencilIdx R) :
    projEq (constraintMatrix R) 0 z ℓ = (z ℓ - z (stencilNeg ℓ)) / 2 := by
  let s : StencilIdx R → ℝ := fun j ↦ (z j - z (stencilNeg j)) / 2
  have hs_skew : IsSkewStencil s := (isSkewStencil_iff s).mpr fun j ↦ by
    dsimp only [s]; rw [stencilNeg_stencilNeg]; ring
  have hs_feas : constraintMatrix R *ᵥ s = 0 :=
    mem_eqFeasibleSet.mp ((mem_eqFeasibleSet_zero_iff_isSkewStencil s).mpr hs_skew)
  have huniq := existsUnique_isMinOn_projEq (isUnit_det_constraintMatrix_mul_transpose R) 0 z
  have hs_min : ∀ w ∈ {w | constraintMatrix R *ᵥ w = 0},
      (s - z) ⬝ᵥ (s - z) ≤ (w - z) ⬝ᵥ (w - z) := by
    intro w hw
    have hw_skew : IsSkewStencil w :=
      (mem_eqFeasibleSet_zero_iff_isSkewStencil w).mp (mem_eqFeasibleSet.mpr hw)
    have horth : (z - s) ⬝ᵥ (w - s) = 0 := by
      have hneg : (z - s) ⬝ᵥ (w - s) = -((z - s) ⬝ᵥ (w - s)) := by
        rw [dotProduct]
        refine (Equiv.sum_comp (stencilNegEquiv R)
          (fun j : StencilIdx R ↦ (z - s) j * (w - s) j)).symm.trans ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [stencilNegEquiv_apply, Pi.sub_apply]
        have hz_even : z (stencilNeg j) - s (stencilNeg j) = z j - s j := by
          dsimp only [s]; rw [stencilNeg_stencilNeg]; ring
        have hw_odd : w (stencilNeg j) - s (stencilNeg j) = -(w j - s j) := by
          rw [hw_skew.neg_apply, hs_skew.neg_apply]; ring
        rw [hz_even, hw_odd]; ring
      linarith
    have hsplit : w - z = (w - s) + (s - z) := by ext j; simp
    have hcross : (w - s) ⬝ᵥ (s - z) = 0 := by
      have hneg : s - z = -(z - s) := by ext j; simp
      rw [dotProduct_comm, hneg, neg_dotProduct, horth, neg_zero]
    rw [hsplit, dotProduct_add_self_expand, hcross]; linarith [dotProduct_self_nonneg (w - s)]
  have hs_eq : s = projEq (constraintMatrix R) 0 z := huniq.unique ⟨hs_feas, hs_min⟩
      ⟨mulVec_projEq (isUnit_det_constraintMatrix_mul_transpose R) 0 z,
        isMinOn_projEq (isUnit_det_constraintMatrix_mul_transpose R) 0 z⟩
  exact congrFun hs_eq.symm ℓ

end AffineProjection

/-! ### Gradient, Smoothness Constant `L`, PG, and NAG (Section 3.2) -/

section FirstOrderSolvers

/-- Gradient of `lsObj A b lam`: `∇f(w) = Aᵀ(Aw - b) + λ w`. -/
noncomputable def lsGrad {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (w : StencilIdx R → ℝ) :
    StencilIdx R → ℝ :=
  Aᵀ *ᵥ (A *ᵥ w - b) + lam • w

/-- Definitional formula for `lsGrad`. -/
theorem lsGrad_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (w : StencilIdx R → ℝ) :
    lsGrad A b lam w = Aᵀ *ᵥ (A *ᵥ w - b) + lam • w := by rfl

/-- Pointwise evaluation of `lsGrad`. -/
@[simp, grind =] theorem lsGrad_apply {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (w : StencilIdx R → ℝ)
    (ℓ : StencilIdx R) : lsGrad A b lam w ℓ = (Aᵀ *ᵥ (A *ᵥ w - b)) ℓ + lam * w ℓ := by rfl

/-- Exact second-order Taylor expansion of `lsObj A b lam` around `w`. -/
theorem lsObj_add_eq {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (w v : StencilIdx R → ℝ) :
    lsObj A b lam (w + v) =
      lsObj A b lam w + lsGrad A b lam w ⬝ᵥ v +
        (1 / 2 : ℝ) * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) + (lam / 2 : ℝ) * (v ⬝ᵥ v) := by
  have hres : A *ᵥ (w + v) - b = (A *ᵥ w - b) + A *ᵥ v := by
    rw [Matrix.mulVec_add]; ext i; simp; ring
  have hdot1 : (A *ᵥ w - b) ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ (A *ᵥ w - b)) ⬝ᵥ v :=
    (dotProduct_transpose_mulVec A (A *ᵥ w - b) v).symm
  rw [lsObj_apply, lsObj_apply, hres, dotProduct_add_self_expand, dotProduct_add_self_expand,
    hdot1, lsGrad_def, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- Continuous linear map on Euclidean spaces induced by `v ↦ A *ᵥ v`. -/
noncomputable def matrixEuclideanCLM {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) :
    EuclideanSpace ℝ (StencilIdx R) →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (A *ᵥ WithLp.ofLp v)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Matrix.mulVec_add A _ _)
      map_smul' := fun c _ ↦ WithLp.ofLp_injective 2 (Matrix.mulVec_smul A c _) }

/-- Definitional formula for `matrixEuclideanCLM`. -/
theorem matrixEuclideanCLM_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (v : EuclideanSpace ℝ (StencilIdx R)) :
    matrixEuclideanCLM A v = WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) := by rfl

/-- Pointwise evaluation of `matrixEuclideanCLM`. -/
@[simp, grind =] theorem matrixEuclideanCLM_apply {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (v : EuclideanSpace ℝ (StencilIdx R)) (i : m) :
    matrixEuclideanCLM A v i = (A *ᵥ WithLp.ofLp v) i := by rfl

/-- Spectral norm squared identity `‖A‖_2^2 = ‖Aᵀ A‖_2` (Section 3.2). -/
theorem norm_matrixEuclideanCLM_sq_eq_norm_transpose_mul {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) :
    ‖matrixEuclideanCLM A‖ ^ 2 = ‖matrixEuclideanCLM (Aᵀ * A)‖ := by
  refine le_antisymm ?_ ?_
  · have hbound : ‖matrixEuclideanCLM A‖ ≤ Real.sqrt ‖matrixEuclideanCLM (Aᵀ * A)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      have hquad : ‖matrixEuclideanCLM A x‖ ^ 2 ≤
          ‖matrixEuclideanCLM (Aᵀ * A)‖ * ‖x‖ ^ 2 := by
        have hinner : ‖matrixEuclideanCLM A x‖ ^ 2 = ⟪x, matrixEuclideanCLM (Aᵀ * A) x⟫ := by
          rw [matrixEuclideanCLM_def, norm_sq_toLp_eq_dotProduct,
            ← dotProduct_transpose_mulVec, dotProduct_comm, Matrix.mulVec_mulVec]
          simpa [matrixEuclideanCLM_def] using
            (inner_toLp_eq_dotProduct (WithLp.ofLp x) ((Aᵀ * A) *ᵥ WithLp.ofLp x)).symm
        calc ‖matrixEuclideanCLM A x‖ ^ 2
            = ⟪x, matrixEuclideanCLM (Aᵀ * A) x⟫ := hinner
          _ ≤ ‖x‖ * ‖matrixEuclideanCLM (Aᵀ * A) x‖ :=
              (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ ‖x‖ * (‖matrixEuclideanCLM (Aᵀ * A)‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖matrixEuclideanCLM (Aᵀ * A)‖ * ‖x‖ ^ 2 := by ring
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      exact hquad
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at hpow
  · refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun x ↦ ?_
    let y : EuclideanSpace ℝ (StencilIdx R) := matrixEuclideanCLM (Aᵀ * A) x
    have hinner : ‖y‖ ^ 2 = ⟪matrixEuclideanCLM A x, matrixEuclideanCLM A y⟫ := by
      have hy_ofLp : WithLp.ofLp y = (Aᵀ * A) *ᵥ WithLp.ofLp x := rfl
      have hnorm : ‖y‖ ^ 2 = WithLp.ofLp y ⬝ᵥ WithLp.ofLp y := by
        simpa using norm_sq_toLp_eq_dotProduct (WithLp.ofLp y)
      rw [hnorm, dotProduct_comm]
      conv_rhs =>
        rw [matrixEuclideanCLM_def, matrixEuclideanCLM_def, inner_toLp_eq_dotProduct,
          ← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, ← hy_ofLp]
    have hsq : ‖y‖ ^ 2 ≤ (‖matrixEuclideanCLM A‖ ^ 2 * ‖x‖) * ‖y‖ := by
      calc ‖y‖ ^ 2
          = ⟪matrixEuclideanCLM A x, matrixEuclideanCLM A y⟫ := hinner
        _ ≤ ‖matrixEuclideanCLM A x‖ * ‖matrixEuclideanCLM A y‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ (‖matrixEuclideanCLM A‖ * ‖x‖) * (‖matrixEuclideanCLM A‖ * ‖y‖) :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (‖matrixEuclideanCLM A‖ ^ 2 * ‖x‖) * ‖y‖ := by ring
    by_cases hy0 : ‖y‖ = 0
    · change ‖y‖ ≤ ‖matrixEuclideanCLM A‖ ^ 2 * ‖x‖
      rw [hy0]; positivity
    · exact le_of_mul_le_mul_right (by simpa [sq, y] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0))

/-- Exact Hilbert-space gradient of `lsObjLp A b lam` on `EuclideanSpace ℝ (StencilIdx R)`. -/
theorem hasGradientAt_lsObjLp {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ (StencilIdx R)) :
    HasGradientAt (lsObjLp A b lam) (WithLp.toLp 2 (lsGrad A b lam (WithLp.ofLp w))) w := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := (‖matrixEuclideanCLM A‖ ^ 2 + |lam|) / 2
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hbound : ∀ h : EuclideanSpace ℝ (StencilIdx R),
      ‖lsObjLp A b lam (w + h) - lsObjLp A b lam w -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (StencilIdx R))
          (WithLp.toLp 2 (lsGrad A b lam (WithLp.ofLp w)))) h‖ ≤ C * ‖h‖ ^ 2 := by
    intro h
    have hadd : WithLp.ofLp (w + h) = WithLp.ofLp w + WithLp.ofLp h := rfl
    have hinner : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (StencilIdx R))
          (WithLp.toLp 2 (lsGrad A b lam (WithLp.ofLp w)))) h =
        lsGrad A b lam (WithLp.ofLp w) ⬝ᵥ WithLp.ofLp h := by
      rw [InnerProductSpace.toDual_apply_apply]
      simpa using inner_toLp_eq_dotProduct (lsGrad A b lam (WithLp.ofLp w)) (WithLp.ofLp h)
    have hn1 : (A *ᵥ WithLp.ofLp h) ⬝ᵥ (A *ᵥ WithLp.ofLp h) = ‖matrixEuclideanCLM A h‖ ^ 2 := by
      rw [matrixEuclideanCLM_def, norm_sq_toLp_eq_dotProduct]
    have hn2 : WithLp.ofLp h ⬝ᵥ WithLp.ofLp h = ‖h‖ ^ 2 := by
      simpa using (norm_sq_toLp_eq_dotProduct (WithLp.ofLp h)).symm
    have hrem : lsObjLp A b lam (w + h) - lsObjLp A b lam w -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (StencilIdx R))
              (WithLp.toLp 2 (lsGrad A b lam (WithLp.ofLp w)))) h =
          (1 / 2 : ℝ) * ‖matrixEuclideanCLM A h‖ ^ 2 + (lam / 2 : ℝ) * ‖h‖ ^ 2 := by
      rw [lsObjLp_apply, lsObjLp_apply, hadd, lsObj_add_eq, hinner, hn1, hn2]; ring
    rw [hrem, Real.norm_eq_abs]
    have hop : ‖matrixEuclideanCLM A h‖ ^ 2 ≤ (‖matrixEuclideanCLM A‖ * ‖h‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ h) 2
    have habs : |((1 / 2 : ℝ) * ‖matrixEuclideanCLM A h‖ ^ 2 + (lam / 2 : ℝ) * ‖h‖ ^ 2)| ≤
        (1 / 2 : ℝ) * ‖matrixEuclideanCLM A h‖ ^ 2 + (|lam| / 2 : ℝ) * ‖h‖ ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg ‖matrixEuclideanCLM A h‖), abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg ‖h‖)]
    refine habs.trans ?_; dsimp only [C]; nlinarith
  have ho : (fun h : EuclideanSpace ℝ (StencilIdx R) ↦ C * ‖h‖ ^ 2) =o[𝓝 0] id := by
    have hsq : (fun h : EuclideanSpace ℝ (StencilIdx R) ↦ ‖h‖ ^ 2) =o[𝓝 0]
        (fun h : EuclideanSpace ℝ (StencilIdx R) ↦ ‖h‖) := by
      rw [Asymptotics.isLittleO_iff]; intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (StencilIdx R)) hc] with h hh
      rw [mem_ball_zero_iff] at hh
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (norm_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
    have hnorm : (fun h : EuclideanSpace ℝ (StencilIdx R) ↦ ‖h‖) =O[𝓝 0] id :=
      Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun h ↦ by simp⟩
    exact (hsq.trans_isBigO hnorm).const_mul_left C
  exact (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ by
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg hC0 (sq_nonneg _))]
    exact hbound h)).trans_isLittleO ho

/-- Smoothness constant `L = ‖A‖_2^2 + λ` of `lsObj A b lam` (Section 3.2). -/
noncomputable def lsSmoothConst {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (lam : ℝ) : ℝ :=
  ‖matrixEuclideanCLM A‖ ^ 2 + lam

/-- Definitional formula for `lsSmoothConst`. -/
theorem lsSmoothConst_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (lam : ℝ) :
    lsSmoothConst A lam = ‖matrixEuclideanCLM A‖ ^ 2 + lam := by rfl

/-- Equivalent Gram-matrix spectral-norm formula `L = ‖Aᵀ A‖_2 + λ` (Section 3.2). -/
theorem lsSmoothConst_eq_norm_transpose_mul {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (lam : ℝ) :
    lsSmoothConst A lam = ‖matrixEuclideanCLM (Aᵀ * A)‖ + lam := by
  rw [lsSmoothConst_def, norm_matrixEuclideanCLM_sq_eq_norm_transpose_mul]

/-- Nonnegativity of `lsSmoothConst A lam` when `0 ≤ lam`. -/
theorem lsSmoothConst_nonneg {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ lsSmoothConst A lam := by rw [lsSmoothConst_def]; positivity

/-- Quadratic form bound `(A *ᵥ v) ⬝ᵥ (A *ᵥ v) + lam * (v ⬝ᵥ v) ≤ lsSmoothConst A lam * (v ⬝ᵥ v)`.
-/
theorem dotProduct_mulVec_add_mul_le {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (lam : ℝ) (v : StencilIdx R → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) + lam * (v ⬝ᵥ v) ≤ lsSmoothConst A lam * (v ⬝ᵥ v) := by
  have h1 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = ‖matrixEuclideanCLM A (WithLp.toLp 2 v)‖ ^ 2 := by
    rw [matrixEuclideanCLM_def, norm_sq_toLp_eq_dotProduct]
  have h2 : ‖matrixEuclideanCLM A (WithLp.toLp 2 v)‖ ^ 2 ≤
      ‖matrixEuclideanCLM A‖ ^ 2 * (v ⬝ᵥ v) := by
    have hop : ‖matrixEuclideanCLM A (WithLp.toLp 2 v)‖ ^ 2 ≤
        (‖matrixEuclideanCLM A‖ * ‖WithLp.toLp 2 v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (ContinuousLinearMap.le_opNorm (matrixEuclideanCLM A) (WithLp.toLp 2 v)) 2
    rw [mul_pow, norm_sq_toLp_eq_dotProduct v] at hop; exact hop
  rw [lsSmoothConst_def]; linarith

private lemma dotProduct_transpose_mulVec_sq_le {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (u : m → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) ≤ ‖matrixEuclideanCLM A‖ ^ 2 * (u ⬝ᵥ u) := by
  let g := WithLp.toLp 2 (Aᵀ *ᵥ u)
  have hinner : ‖g‖ ^ 2 = ⟪WithLp.toLp 2 u, matrixEuclideanCLM A g⟫ := by
    rw [norm_sq_toLp_eq_dotProduct, matrixEuclideanCLM_def, inner_toLp_eq_dotProduct]
    exact dotProduct_transpose_mulVec A u (Aᵀ *ᵥ u)
  have hsq : ‖g‖ ^ 2 ≤ ‖matrixEuclideanCLM A‖ * ‖WithLp.toLp 2 u‖ * ‖g‖ := by
    calc ‖g‖ ^ 2 = |⟪WithLp.toLp 2 u, matrixEuclideanCLM A g⟫| := by
          rw [← hinner, abs_of_nonneg (sq_nonneg ‖g‖)]
      _ ≤ ‖WithLp.toLp 2 u‖ * ‖matrixEuclideanCLM A g‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖WithLp.toLp 2 u‖ * (‖matrixEuclideanCLM A‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖matrixEuclideanCLM A‖ * ‖WithLp.toLp 2 u‖ * ‖g‖ := by ring
  have hnorm : ‖g‖ ≤ ‖matrixEuclideanCLM A‖ * ‖WithLp.toLp 2 u‖ := by
    by_cases hg0 : ‖g‖ = 0
    · rw [hg0]; positivity
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0))
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct] at hpow; exact hpow

/-- Difference formula for `lsGrad A b lam`. -/
theorem lsGrad_sub_eq {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (w₁ w₂ : StencilIdx R → ℝ) :
    lsGrad A b lam w₁ - lsGrad A b lam w₂ = Aᵀ *ᵥ (A *ᵥ (w₁ - w₂)) + lam • (w₁ - w₂) := by
  ext ℓ
  have h1 : A *ᵥ w₁ - b - (A *ᵥ w₂ - b) = A *ᵥ (w₁ - w₂) := by
    rw [sub_sub_sub_cancel_right, Matrix.mulVec_sub]
  have h2 : Aᵀ *ᵥ (A *ᵥ w₁ - b) - Aᵀ *ᵥ (A *ᵥ w₂ - b) = Aᵀ *ᵥ (A *ᵥ (w₁ - w₂)) := by
    rw [← Matrix.mulVec_sub, h1]
  have hℓ := congrFun h2 ℓ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lsGrad_apply] at hℓ ⊢
  linarith

/-- Global Lipschitz norm bound for `lsGrad A b lam` with constant `lsSmoothConst A lam`. -/
theorem norm_lsGrad_sub_le {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (w₁ w₂ : StencilIdx R → ℝ) :
    ‖WithLp.toLp 2 (lsGrad A b lam w₁ - lsGrad A b lam w₂)‖ ≤
      lsSmoothConst A lam * ‖WithLp.toLp 2 (w₁ - w₂)‖ := by
  let g := WithLp.toLp 2 (lsGrad A b lam w₁ - lsGrad A b lam w₂)
  let v := WithLp.toLp 2 (w₁ - w₂)
  have hinner : ‖g‖ ^ 2 = ⟪matrixEuclideanCLM A v, matrixEuclideanCLM A g⟫ + lam * ⟪v, g⟫ := by
    rw [norm_sq_toLp_eq_dotProduct, matrixEuclideanCLM_def, matrixEuclideanCLM_def,
      inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct]
    have hdot : (lsGrad A b lam w₁ - lsGrad A b lam w₂) ⬝ᵥ (lsGrad A b lam w₁ - lsGrad A b lam w₂) =
        (A *ᵥ (w₁ - w₂)) ⬝ᵥ (A *ᵥ (lsGrad A b lam w₁ - lsGrad A b lam w₂)) +
          lam * ((w₁ - w₂) ⬝ᵥ (lsGrad A b lam w₁ - lsGrad A b lam w₂)) := by
      rw [lsGrad_sub_eq A b lam w₁ w₂, add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_transpose_mulVec]
    exact hdot
  have hb1 : ⟪matrixEuclideanCLM A v, matrixEuclideanCLM A g⟫ ≤
      ‖matrixEuclideanCLM A‖ ^ 2 * ‖v‖ * ‖g‖ := by
    calc ⟪matrixEuclideanCLM A v, matrixEuclideanCLM A g⟫
        ≤ ‖matrixEuclideanCLM A v‖ * ‖matrixEuclideanCLM A g‖ :=
          (abs_real_inner_le_norm _ _).trans' (le_abs_self _)
      _ ≤ (‖matrixEuclideanCLM A‖ * ‖v‖) * (‖matrixEuclideanCLM A‖ * ‖g‖) :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖matrixEuclideanCLM A‖ ^ 2 * ‖v‖ * ‖g‖ := by ring
  have hb2 : lam * ⟪v, g⟫ ≤ lam * ‖v‖ * ‖g‖ := by
    have hcs : ⟪v, g⟫ ≤ ‖v‖ * ‖g‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    linarith [mul_le_mul_of_nonneg_left hcs hlam]
  have hsq : ‖g‖ ^ 2 ≤ lsSmoothConst A lam * ‖v‖ * ‖g‖ := by
    rw [hinner, lsSmoothConst_def]; linarith
  by_cases hg0 : ‖g‖ = 0
  · rw [show ‖WithLp.toLp 2 (lsGrad A b lam w₁ - lsGrad A b lam w₂)‖ = ‖g‖ from rfl, hg0]
    exact mul_nonneg (lsSmoothConst_nonneg A hlam) (norm_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa [sq, g, v] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0))

/-- Global `lsSmoothConst A lam`-Lipschitz continuity of the gradient of `lsObjLp A b lam`. -/
theorem lipschitzWith_lsGrad {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    LipschitzWith ⟨lsSmoothConst A lam, lsSmoothConst_nonneg A hlam⟩
      (fun w : EuclideanSpace ℝ (StencilIdx R) ↦
        WithLp.toLp 2 (lsGrad A b lam (WithLp.ofLp w))) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]; have hlhs : WithLp.toLp 2 (lsGrad A b lam (WithLp.ofLp w₁)) -
      WithLp.toLp 2 (lsGrad A b lam (WithLp.ofLp w₂)) =
      WithLp.toLp 2 (lsGrad A b lam (WithLp.ofLp w₁) - lsGrad A b lam (WithLp.ofLp w₂)) :=
    WithLp.ofLp_injective 2 rfl
  have hrhs : w₁ - w₂ = WithLp.toLp 2 (WithLp.ofLp w₁ - WithLp.ofLp w₂) :=
    WithLp.ofLp_injective 2 rfl
  rw [hlhs, hrhs]; exact norm_lsGrad_sub_le A b hlam (WithLp.ofLp w₁) (WithLp.ofLp w₂)

/-- Projected gradient (PG) update on `eqFeasibleSet R d` (Section 3.2). -/
noncomputable def pgStep {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam α : ℝ) (w : StencilIdx R → ℝ) : StencilIdx R → ℝ :=
  projEq (constraintMatrix R) d (w - α • lsGrad A b lam w)

/-- Definitional formula for `pgStep`. -/
theorem pgStep_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam α : ℝ) (w : StencilIdx R → ℝ) :
    pgStep A b d lam α w = projEq (constraintMatrix R) d (w - α • lsGrad A b lam w) := by rfl

/-- Pointwise evaluation of `pgStep`. -/
@[simp, grind =] theorem pgStep_apply {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam α : ℝ) (w : StencilIdx R → ℝ) (ℓ : StencilIdx R) :
    pgStep A b d lam α w ℓ = projEq (constraintMatrix R) d (w - α • lsGrad A b lam w) ℓ := by rfl

/-- Every projected gradient iterate lies in `eqFeasibleSet R d`. -/
theorem pgStep_mem_eqFeasibleSet {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam α : ℝ) (w : StencilIdx R → ℝ) :
    pgStep A b d lam α w ∈ eqFeasibleSet R d :=
  projEq_constraintMatrix_mem_eqFeasibleSet R d _

/-- For homogeneous constraints `d = 0`, every projected gradient iterate is skew-symmetric. -/
theorem isSkewStencil_pgStep_zero {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam α : ℝ) (w : StencilIdx R → ℝ) :
    IsSkewStencil (pgStep A b 0 lam α w) :=
  isSkewStencil_projEq_constraintMatrix_zero R _

private lemma grad_dotProduct_sub_nonneg_of_isMinOn_eqFeasibleSet {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) {d : Fin (R + 1) → ℝ}
    {w v : StencilIdx R → ℝ} (hw : w ∈ eqFeasibleSet R d) (hv : v ∈ eqFeasibleSet R d)
    (hmin : IsMinOn (lsObj A b lam) (eqFeasibleSet R d) w) :
    0 ≤ lsGrad A b lam w ⬝ᵥ (v - w) := by
  let a := lsGrad A b lam w ⬝ᵥ (v - w)
  let c := (1 / 2 : ℝ) * ((A *ᵥ (v - w)) ⬝ᵥ (A *ᵥ (v - w))) +
    (lam / 2 : ℝ) * ((v - w) ⬝ᵥ (v - w))
  refine nonneg_of_quad_poly_nonneg (a := a) (c := c) zero_lt_one fun t ht ↦ ?_
  have hmem : (1 - t) • w + t • v ∈ eqFeasibleSet R d :=
    convex_eqFeasibleSet R d hw hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hcombo : (1 - t) • w + t • v = w + t • (v - w) := by ext ℓ; simp; ring
  have hle : lsObj A b lam w ≤ lsObj A b lam (w + t • (v - w)) := hcombo ▸ hmin hmem
  rw [lsObj_add_eq A b lam w (t • (v - w))] at hle
  have h1 : lsGrad A b lam w ⬝ᵥ (t • (v - w)) = t * a := by rw [dotProduct_smul, smul_eq_mul]
  have h2 : (A *ᵥ (t • (v - w))) ⬝ᵥ (A *ᵥ (t • (v - w))) =
      t ^ 2 * ((A *ᵥ (v - w)) ⬝ᵥ (A *ᵥ (v - w))) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have h3 : (t • (v - w)) ⬝ᵥ (t • (v - w)) = t ^ 2 * ((v - w) ⬝ᵥ (v - w)) := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [h1, h2, h3] at hle; dsimp only [c]; linarith

/-- Fixed-point optimality characterization for projected gradient (`0 < α`, `0 ≤ lam`). -/
theorem pgStep_eq_self_iff_isMinOn {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (w : StencilIdx R → ℝ) :
    pgStep A b d lam α w = w ↔
      w ∈ eqFeasibleSet R d ∧ IsMinOn (lsObj A b lam) (eqFeasibleSet R d) w := by
  constructor
  · intro hfix
    have hw : w ∈ eqFeasibleSet R d := hfix ▸ pgStep_mem_eqFeasibleSet A b d lam α w
    refine ⟨hw, fun v hv ↦ ?_⟩
    have horth := sub_projEq_dotProduct_eq_zero (isUnit_det_constraintMatrix_mul_transpose R)
      (w - α • lsGrad A b lam w) (mem_eqFeasibleSet.mp hv)
    change ((w - α • lsGrad A b lam w) - pgStep A b d lam α w) ⬝ᵥ
      (v - pgStep A b d lam α w) = 0 at horth
    rw [hfix, sub_sub_cancel_left, neg_dotProduct, smul_dotProduct, smul_eq_mul,
      neg_eq_zero, mul_eq_zero] at horth
    have hgrad : lsGrad A b lam w ⬝ᵥ (v - w) = 0 := horth.resolve_left hα.ne'
    have hexp := lsObj_add_eq A b lam w (v - w)
    rw [show w + (v - w) = v by ext ℓ; simp, hgrad] at hexp
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * ((A *ᵥ (v - w)) ⬝ᵥ (A *ᵥ (v - w))) :=
      mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
    have hnn2 : 0 ≤ (lam / 2 : ℝ) * ((v - w) ⬝ᵥ (v - w)) :=
      mul_nonneg (by positivity) (dotProduct_self_nonneg _)
    change lsObj A b lam w ≤ lsObj A b lam v; linarith
  · rintro ⟨hw, hmin⟩
    let p := pgStep A b d lam α w
    have hgrad := grad_dotProduct_sub_nonneg_of_isMinOn_eqFeasibleSet A b lam hw
      (pgStep_mem_eqFeasibleSet A b d lam α w) hmin
    have horth := sub_projEq_dotProduct_eq_zero (isUnit_det_constraintMatrix_mul_transpose R)
      (w - α • lsGrad A b lam w) (mem_eqFeasibleSet.mp hw)
    change ((w - α • lsGrad A b lam w) - p) ⬝ᵥ (w - p) = 0 at horth
    have hsplit : (w - α • lsGrad A b lam w) - p = (w - p) - α • lsGrad A b lam w := by
      ext ℓ; simp; ring
    rw [hsplit, sub_dotProduct, smul_dotProduct, smul_eq_mul] at horth
    have hneg : lsGrad A b lam w ⬝ᵥ (w - p) = -(lsGrad A b lam w ⬝ᵥ (p - w)) := by
      rw [show w - p = -(p - w) by ext ℓ; simp, dotProduct_neg]
    rw [hneg] at horth
    have hzero : (w - p) ⬝ᵥ (w - p) = 0 := le_antisymm (by nlinarith) (dotProduct_self_nonneg _)
    exact (sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp hzero)).symm

/-- Sufficient decrease for a projected gradient step (`0 ≤ lam`, `0 < α`, `α * L ≤ 1`). -/
theorem lsObj_pgStep_le_sub {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {d : Fin (R + 1) → ℝ}
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (hstep : α * lsSmoothConst A lam ≤ 1)
    {w : StencilIdx R → ℝ} (hw : w ∈ eqFeasibleSet R d) :
    lsObj A b lam (pgStep A b d lam α w) ≤
      lsObj A b lam w -
        (1 / (2 * α)) * ((pgStep A b d lam α w - w) ⬝ᵥ (pgStep A b d lam α w - w)) := by
  let p := pgStep A b d lam α w; have hexp := lsObj_add_eq A b lam w (p - w)
  rw [show w + (p - w) = p by ext ℓ; simp] at hexp
  have hsmooth := dotProduct_mulVec_add_mul_le A lam (p - w)
  have hdesc : lsObj A b lam p ≤ lsObj A b lam w + lsGrad A b lam w ⬝ᵥ (p - w) +
      (lsSmoothConst A lam / 2) * ((p - w) ⬝ᵥ (p - w)) := by linarith
  have horth := sub_projEq_dotProduct_eq_zero (isUnit_det_constraintMatrix_mul_transpose R)
    (w - α • lsGrad A b lam w) (mem_eqFeasibleSet.mp hw)
  change ((w - α • lsGrad A b lam w) - p) ⬝ᵥ (w - p) = 0 at horth
  have hsplit : (w - α • lsGrad A b lam w) - p = (w - p) - α • lsGrad A b lam w := by
    ext ℓ; simp; ring
  rw [hsplit, sub_dotProduct, smul_dotProduct, smul_eq_mul] at horth
  have hpw : (w - p) ⬝ᵥ (w - p) = (p - w) ⬝ᵥ (p - w) := by
    have hneg : w - p = -(p - w) := by ext ℓ; simp
    rw [hneg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hgrad_pw : lsGrad A b lam w ⬝ᵥ (p - w) = -(1 / α) * ((p - w) ⬝ᵥ (p - w)) := by
    have hneg : lsGrad A b lam w ⬝ᵥ (w - p) = -(lsGrad A b lam w ⬝ᵥ (p - w)) := by
      rw [show w - p = -(p - w) by ext ℓ; simp, dotProduct_neg]
    rw [hpw, hneg] at horth
    have hmul : α * (lsGrad A b lam w ⬝ᵥ (p - w)) = -((p - w) ⬝ᵥ (p - w)) := by linarith
    calc lsGrad A b lam w ⬝ᵥ (p - w)
        = α⁻¹ * (α * (lsGrad A b lam w ⬝ᵥ (p - w))) := by field_simp [hα.ne']
      _ = α⁻¹ * -((p - w) ⬝ᵥ (p - w)) := by rw [hmul]
      _ = -(1 / α) * ((p - w) ⬝ᵥ (p - w)) := by ring
  have hL_le : lsSmoothConst A lam ≤ 1 / α := (le_div_iff₀ hα).mpr (by linarith)
  have hhalf : (1 / α : ℝ) / 2 = 1 / (2 * α) := by ring
  have hnn : 0 ≤ (p - w) ⬝ᵥ (p - w) := dotProduct_self_nonneg _
  have hL_nn : 0 ≤ lsSmoothConst A lam := lsSmoothConst_nonneg A hlam
  have hcomb : lsGrad A b lam w ⬝ᵥ (p - w) + (lsSmoothConst A lam / 2) * ((p - w) ⬝ᵥ (p - w)) ≤
      -(1 / (2 * α)) * ((p - w) ⬝ᵥ (p - w)) := by rw [hgrad_pw]; nlinarith
  linarith

/-- Monotone objective decrease of a projected gradient step. -/
theorem lsObj_pgStep_le {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {d : Fin (R + 1) → ℝ}
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (hstep : α * lsSmoothConst A lam ≤ 1)
    {w : StencilIdx R → ℝ} (hw : w ∈ eqFeasibleSet R d) :
    lsObj A b lam (pgStep A b d lam α w) ≤ lsObj A b lam w := by
  have h := lsObj_pgStep_le_sub A b hlam hα hstep hw
  have hnn : 0 ≤ (1 / (2 * α)) * ((pgStep A b d lam α w - w) ⬝ᵥ (pgStep A b d lam α w - w)) :=
    mul_nonneg (by positivity) (dotProduct_self_nonneg _); linarith

/-- Single-step geometric contraction bound for projected gradient. -/
theorem norm_pgStep_sub_sq_le {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {d : Fin (R + 1) → ℝ}
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (hstep : α * lsSmoothConst A lam ≤ 1)
    {wStar : StencilIdx R → ℝ} (hwStar : wStar ∈ eqFeasibleSet R d)
    (hmin : IsMinOn (lsObj A b lam) (eqFeasibleSet R d) wStar) (w : StencilIdx R → ℝ) :
    ‖WithLp.toLp 2 (pgStep A b d lam α w - wStar)‖ ^ 2 ≤
      (1 - α * lam) * ‖WithLp.toLp 2 (w - wStar)‖ ^ 2 := by
  have hfix : pgStep A b d lam α wStar = wStar :=
    (pgStep_eq_self_iff_isMinOn A b d hlam hα wStar).mpr ⟨hwStar, hmin⟩
  have hnonexp := dotProduct_projEq_sub_le (isUnit_det_constraintMatrix_mul_transpose R) d
    (w - α • lsGrad A b lam w) (wStar - α • lsGrad A b lam wStar)
  change (pgStep A b d lam α w - pgStep A b d lam α wStar) ⬝ᵥ
      (pgStep A b d lam α w - pgStep A b d lam α wStar) ≤ _ at hnonexp
  rw [hfix] at hnonexp
  let v := w - wStar; let g := lsGrad A b lam w - lsGrad A b lam wStar
  have hdiff : (w - α • lsGrad A b lam w) - (wStar - α • lsGrad A b lam wStar) = v - α • g := by
    ext ℓ; simp [v, g]; ring
  have h_diff_exp : (v - α • g) ⬝ᵥ (v - α • g) =
      v ⬝ᵥ v - 2 * (α * (v ⬝ᵥ g)) + α * (α * (g ⬝ᵥ g)) := by
    rw [dotProduct_sub_expand, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [hdiff, h_diff_exp] at hnonexp
  have hg_eq : g = Aᵀ *ᵥ (A *ᵥ v) + lam • v := lsGrad_sub_eq A b lam w wStar
  let u := A *ᵥ v
  have hgv : g ⬝ᵥ v = u ⬝ᵥ u + lam * (v ⬝ᵥ v) := by
    rw [hg_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_transpose_mulVec]
  have hgg : g ⬝ᵥ g = (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) + 2 * lam * (u ⬝ᵥ u) + lam ^ 2 * (v ⬝ᵥ v) := by
    have hmid : (Aᵀ *ᵥ (A *ᵥ v)) ⬝ᵥ v = u ⬝ᵥ u := dotProduct_transpose_mulVec A (A *ᵥ v) v
    have hfirst : (Aᵀ *ᵥ (A *ᵥ v)) ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) = (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) := rfl
    rw [hg_eq, dotProduct_add_self_expand, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hmid, hfirst]; ring
  have hATu := dotProduct_transpose_mulVec_sq_le A u
  have hAu : u ⬝ᵥ u ≤ ‖matrixEuclideanCLM A‖ ^ 2 * (v ⬝ᵥ v) := by
    simpa [lsSmoothConst_def] using dotProduct_mulVec_add_mul_le A 0 v
  have hcoco : g ⬝ᵥ g ≤ lsSmoothConst A lam * (g ⬝ᵥ v) := by
    have hlam_diff : 0 ≤ lam * (‖matrixEuclideanCLM A‖ ^ 2 * (v ⬝ᵥ v) - u ⬝ᵥ u) :=
      mul_nonneg hlam (sub_nonneg.mpr hAu)
    rw [lsSmoothConst_def, hgv]; linarith
  have hgv_ge : lam * (v ⬝ᵥ v) ≤ g ⬝ᵥ v := by linarith [dotProduct_self_nonneg u]
  have hgv_nn : 0 ≤ g ⬝ᵥ v := (mul_nonneg hlam (dotProduct_self_nonneg v)).trans hgv_ge
  have hαL : α ^ 2 * lsSmoothConst A lam ≤ α := by nlinarith
  have h_quad : α * (α * (g ⬝ᵥ g)) ≤ α ^ 2 * lsSmoothConst A lam * (g ⬝ᵥ v) := by
    have h := mul_le_mul_of_nonneg_left hcoco (sq_nonneg α); linarith
  have hvg : v ⬝ᵥ g = g ⬝ᵥ v := dotProduct_comm v g
  have h_bound : v ⬝ᵥ v - 2 * (α * (v ⬝ᵥ g)) + α * (α * (g ⬝ᵥ g)) ≤
      (1 - α * lam) * (v ⬝ᵥ v) := by nlinarith
  rw [norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct]; exact hnonexp.trans h_bound

/-- Multi-step geometric convergence bound for `k` iterations of projected gradient. -/
theorem norm_pgStep_iterate_sub_sq_le {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {d : Fin (R + 1) → ℝ}
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (hstep : α * lsSmoothConst A lam ≤ 1)
    {wStar : StencilIdx R → ℝ} (hwStar : wStar ∈ eqFeasibleSet R d)
    (hmin : IsMinOn (lsObj A b lam) (eqFeasibleSet R d) wStar)
    (w : StencilIdx R → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 ((pgStep A b d lam α)^[k] w - wStar)‖ ^ 2 ≤
      (1 - α * lam) ^ k * ‖WithLp.toLp 2 (w - wStar)‖ ^ 2 := by
  have hlam_le : lam ≤ lsSmoothConst A lam := by
    rw [lsSmoothConst_def]; linarith [sq_nonneg ‖matrixEuclideanCLM A‖]
  have hfactor_nn : 0 ≤ 1 - α * lam := by nlinarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hpow : (1 - α * lam) ^ (k + 1) = (1 - α * lam) * (1 - α * lam) ^ k := pow_succ' _ _
    rw [hpow, mul_assoc]; exact (norm_pgStep_sub_sq_le A b hlam hα hstep hwStar hmin
      ((pgStep A b d lam α)^[k] w)).trans (mul_le_mul_of_nonneg_left ih hfactor_nn)

/-- Strict contraction factor `< 1` for projected gradient (`0 < lam`, `0 < α`, `α * L ≤ 1`). -/
theorem one_sub_mul_lt_one {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hstep : α * lsSmoothConst A lam ≤ 1) :
    0 ≤ 1 - α * lam ∧ 1 - α * lam < 1 := by
  have hlam_le : lam ≤ lsSmoothConst A lam := by
    rw [lsSmoothConst_def]; linarith [sq_nonneg ‖matrixEuclideanCLM A‖]
  exact ⟨by nlinarith, by nlinarith [mul_pos hα hlam]⟩

/-- Standard FISTA/Nesterov momentum parameter sequence `t_k` (Section 3.2). -/
noncomputable def nagParamT : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * nagParamT k ^ 2)) / 2

/-- Zero-step evaluation of `nagParamT`. -/
@[simp, grind =] theorem nagParamT_zero : nagParamT 0 = 1 := by rfl

/-- Successor recurrence for `nagParamT`. -/
@[simp, grind =] theorem nagParamT_succ (k : ℕ) :
    nagParamT (k + 1) = (1 + Real.sqrt (1 + 4 * nagParamT k ^ 2)) / 2 := by rfl

/-- Lower bound `1 ≤ nagParamT k` for all `k`. -/
theorem nagParamT_ge_one (k : ℕ) : 1 ≤ nagParamT k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nagParamT_succ]
    have hsqrt : 1 ≤ Real.sqrt (1 + 4 * nagParamT k ^ 2) := by
      have hge : 1 ≤ 1 + 4 * nagParamT k ^ 2 := by linarith [sq_nonneg (nagParamT k)]
      simpa using Real.sqrt_le_sqrt hge
    linarith

/-- Strict positivity `0 < nagParamT k` for all `k`. -/
theorem nagParamT_pos (k : ℕ) : 0 < nagParamT k :=
  lt_of_lt_of_le zero_lt_one (nagParamT_ge_one k)

/-- Fundamental FISTA quadratic identity `t_{k+1}^2 - t_{k+1} = t_k^2`. -/
theorem nagParamT_succ_sq_sub (k : ℕ) :
    nagParamT (k + 1) ^ 2 - nagParamT (k + 1) = nagParamT k ^ 2 := by
  rw [nagParamT_succ]; have hnn : 0 ≤ 1 + 4 * nagParamT k ^ 2 := by positivity
  calc ((1 + Real.sqrt (1 + 4 * nagParamT k ^ 2)) / 2) ^ 2 -
        (1 + Real.sqrt (1 + 4 * nagParamT k ^ 2)) / 2
      = ((Real.sqrt (1 + 4 * nagParamT k ^ 2)) ^ 2 - 1) / 4 := by ring
    _ = ((1 + 4 * nagParamT k ^ 2) - 1) / 4 := by rw [Real.sq_sqrt hnn]
    _ = nagParamT k ^ 2 := by ring

private lemma nagParamT_add_half_le_succ (k : ℕ) : nagParamT k + 1 / 2 ≤ nagParamT (k + 1) := by
  rw [nagParamT_succ]
  have hsqrt : 2 * nagParamT k ≤ Real.sqrt (1 + 4 * nagParamT k ^ 2) := by
    rw [← Real.sqrt_sq (by linarith [nagParamT_pos k] : 0 ≤ 2 * nagParamT k)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Strict monotonicity of `nagParamT`. -/
theorem nagParamT_strictMono : StrictMono nagParamT :=
  strictMono_nat_of_lt_succ fun k ↦ by linarith [nagParamT_add_half_le_succ k]

/-- Linear growth lower bound `(k : ℝ) / 2 + 1 ≤ nagParamT k`. -/
theorem half_mul_add_one_le_nagParamT (k : ℕ) : (k : ℝ) / 2 + 1 ≤ nagParamT k := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; linarith [nagParamT_add_half_le_succ k]

/-- Nesterov extrapolation coefficient `β_k = (t_k - 1) / t_{k+1}` (Section 3.2). -/
noncomputable def nagBeta (k : ℕ) : ℝ :=
  (nagParamT k - 1) / nagParamT (k + 1)

/-- Definitional formula for `nagBeta`. -/
theorem nagBeta_def (k : ℕ) : nagBeta k = (nagParamT k - 1) / nagParamT (k + 1) := by rfl

/-- Nonnegativity `0 ≤ nagBeta k` for all `k`. -/
theorem nagBeta_nonneg (k : ℕ) : 0 ≤ nagBeta k :=
  div_nonneg (sub_nonneg.mpr (nagParamT_ge_one k)) (nagParamT_pos (k + 1)).le

/-- Strict upper bound `nagBeta k < 1` for all `k`. -/
theorem nagBeta_lt_one (k : ℕ) : nagBeta k < 1 := by
  rw [nagBeta_def, div_lt_one (nagParamT_pos (k + 1))]
  linarith [nagParamT_strictMono (Nat.lt_succ_self k)]

/-- Nesterov extrapolated point `y^k = w^k + β_k (w^k - w^{k-1})` (Section 3.2). -/
noncomputable def nagExtrapolate {R : ℕ} (k : ℕ)
    (wCur wPrev : StencilIdx R → ℝ) : StencilIdx R → ℝ :=
  wCur + nagBeta k • (wCur - wPrev)

/-- Definitional formula for `nagExtrapolate`. -/
theorem nagExtrapolate_def {R : ℕ} (k : ℕ) (wCur wPrev : StencilIdx R → ℝ) :
    nagExtrapolate k wCur wPrev = wCur + nagBeta k • (wCur - wPrev) := by rfl

/-- Pointwise evaluation of `nagExtrapolate`. -/
@[simp, grind =]
theorem nagExtrapolate_apply {R : ℕ} (k : ℕ) (wCur wPrev : StencilIdx R → ℝ) (ℓ : StencilIdx R) :
    nagExtrapolate k wCur wPrev ℓ = wCur ℓ + nagBeta k * (wCur ℓ - wPrev ℓ) := by rfl

/-- Affine invariance of `nagExtrapolate` on `eqFeasibleSet R d`. -/
theorem nagExtrapolate_mem_eqFeasibleSet {R : ℕ} {d : Fin (R + 1) → ℝ} (k : ℕ)
    {wCur wPrev : StencilIdx R → ℝ}
    (hCur : wCur ∈ eqFeasibleSet R d) (hPrev : wPrev ∈ eqFeasibleSet R d) :
    nagExtrapolate k wCur wPrev ∈ eqFeasibleSet R d := by
  rw [mem_eqFeasibleSet, nagExtrapolate_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_sub, mem_eqFeasibleSet.mp hCur, mem_eqFeasibleSet.mp hPrev,
    sub_self, smul_zero, add_zero]

/-- Nesterov-accelerated projected gradient step (Section 3.2). -/
noncomputable def nagStep {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam α : ℝ) (k : ℕ) (wCur wPrev : StencilIdx R → ℝ) : StencilIdx R → ℝ :=
  pgStep A b d lam α (nagExtrapolate k wCur wPrev)

/-- Definitional formula for `nagStep`. -/
theorem nagStep_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam α : ℝ) (k : ℕ) (wCur wPrev : StencilIdx R → ℝ) :
    nagStep A b d lam α k wCur wPrev = pgStep A b d lam α (nagExtrapolate k wCur wPrev) := by rfl

/-- Pointwise evaluation of `nagStep`. -/
@[simp, grind =] theorem nagStep_apply {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam α : ℝ) (k : ℕ) (wCur wPrev : StencilIdx R → ℝ) (ℓ : StencilIdx R) :
    nagStep A b d lam α k wCur wPrev ℓ =
      pgStep A b d lam α (nagExtrapolate k wCur wPrev) ℓ := by rfl

/-- Every NAG iterate lies in `eqFeasibleSet R d`. -/
theorem nagStep_mem_eqFeasibleSet {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam α : ℝ) (k : ℕ) (wCur wPrev : StencilIdx R → ℝ) :
    nagStep A b d lam α k wCur wPrev ∈ eqFeasibleSet R d :=
  pgStep_mem_eqFeasibleSet A b d lam α _

/-- For homogeneous constraints `d = 0`, every NAG iterate is skew-symmetric. -/
theorem isSkewStencil_nagStep_zero {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    (lam α : ℝ) (k : ℕ) (wCur wPrev : StencilIdx R → ℝ) :
    IsSkewStencil (nagStep A b 0 lam α k wCur wPrev) :=
  isSkewStencil_pgStep_zero A b lam α _

/-- Stationary-pair optimality for NAG (`0 < α`, `0 ≤ lam`). -/
theorem nagStep_self_eq_self_iff_isMinOn {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (k : ℕ) (w : StencilIdx R → ℝ) :
    nagStep A b d lam α k w w = w ↔
      w ∈ eqFeasibleSet R d ∧ IsMinOn (lsObj A b lam) (eqFeasibleSet R d) w := by
  have hex : nagExtrapolate k w w = w := by rw [nagExtrapolate_def, sub_self, smul_zero, add_zero]
  rw [nagStep_def, hex]; exact pgStep_eq_self_iff_isMinOn A b d hlam hα w

end FirstOrderSolvers

/-! ### Box Projection and Alternating-Projection Counterexamples -/

section BoxProjectionAndRemark1

/-- Componentwise box clipping onto `[-M, M]^{2R+1}` (Section 3.2). -/
def projBox {R : ℕ} (M : ℝ) (z : StencilIdx R → ℝ) : StencilIdx R → ℝ :=
  fun ℓ ↦ min M (max (-M) (z ℓ))

/-- Definitional formula for `projBox`. -/
theorem projBox_def {R : ℕ} (M : ℝ) (z : StencilIdx R → ℝ) :
    projBox M z = fun ℓ ↦ min M (max (-M) (z ℓ)) := by rfl

/-- Pointwise evaluation of `projBox`. -/
@[simp, grind =] theorem projBox_apply {R : ℕ} (M : ℝ) (z : StencilIdx R → ℝ) (ℓ : StencilIdx R) :
    projBox M z ℓ = min M (max (-M) (z ℓ)) := by rfl

/-- When `0 ≤ M`, `projBox M z` belongs to `boxSet R M`. -/
theorem projBox_mem_boxSet {R : ℕ} {M : ℝ} (hM : 0 ≤ M) (z : StencilIdx R → ℝ) :
    projBox M z ∈ boxSet R M := by
  rw [mem_boxSet]; intro ℓ; rw [projBox_apply]
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

/-- Any stencil already in `boxSet R M` is fixed by `projBox M`. -/
theorem projBox_eq_self_of_mem_boxSet {R : ℕ} {M : ℝ} {z : StencilIdx R → ℝ}
    (hz : z ∈ boxSet R M) : projBox M z = z := by
  ext ℓ; have hℓ := mem_boxSet.mp hz ℓ; rw [projBox_apply, max_eq_right hℓ.1, min_eq_right hℓ.2]

/-- Idempotence of `projBox M`. -/
theorem projBox_idem {R : ℕ} (M : ℝ) (z : StencilIdx R → ℝ) :
    projBox M (projBox M z) = projBox M z := by
  ext ℓ; simp only [projBox_apply]
  rcases le_total (-M) M with hM | hM
  · rw [max_eq_right (le_min hM (le_max_left _ _)), min_eq_right (min_le_left _ _)]
  · have h2 : min M (max (-M) (z ℓ)) = M := min_eq_left (hM.trans (le_max_left _ _))
    rw [h2, max_eq_left hM, min_eq_left hM]

/-- Variational inequality characterizing `projBox M z` on `boxSet R M`. -/
theorem sub_projBox_dotProduct_le_zero {R : ℕ} {M : ℝ} (z : StencilIdx R → ℝ)
    {w : StencilIdx R → ℝ} (hw : w ∈ boxSet R M) :
    (z - projBox M z) ⬝ᵥ (w - projBox M z) ≤ 0 := by
  rw [dotProduct]; refine Finset.sum_nonpos fun ℓ _ ↦ ?_
  have hℓ := mem_boxSet.mp hw ℓ; simp only [Pi.sub_apply, projBox_apply]
  rcases le_or_gt (z ℓ) (-M) with hlo | hlo
  · rw [max_eq_left hlo, min_eq_right (hℓ.1.trans hℓ.2)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) (sub_nonneg.mpr hℓ.1)
  · rcases le_or_gt (z ℓ) M with hhi | hhi
    · rw [max_eq_right hlo.le, min_eq_right hhi, sub_self, zero_mul]
    · rw [max_eq_right (hℓ.1.trans (hℓ.2.trans hhi.le)), min_eq_left hhi.le]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhi.le) (sub_nonpos.mpr hℓ.2)

/-- Firm Pythagorean inequality for `projBox M z` on `boxSet R M`. -/
theorem dotProduct_sub_projBox_add_le {R : ℕ} {M : ℝ} (z : StencilIdx R → ℝ)
    {w : StencilIdx R → ℝ} (hw : w ∈ boxSet R M) :
    (w - projBox M z) ⬝ᵥ (w - projBox M z) +
        (projBox M z - z) ⬝ᵥ (projBox M z - z) ≤ (w - z) ⬝ᵥ (w - z) := by
  have hsplit : w - z = (w - projBox M z) + (projBox M z - z) := by ext ℓ; simp
  have hvi := sub_projBox_dotProduct_le_zero z hw
  have hcross : 0 ≤ (w - projBox M z) ⬝ᵥ (projBox M z - z) := by
    have hneg : projBox M z - z = -(z - projBox M z) := by ext ℓ; simp
    rw [dotProduct_comm, hneg, neg_dotProduct]; linarith
  have hexp : (w - z) ⬝ᵥ (w - z) = (w - projBox M z) ⬝ᵥ (w - projBox M z) +
      2 * ((w - projBox M z) ⬝ᵥ (projBox M z - z)) +
        (projBox M z - z) ⬝ᵥ (projBox M z - z) := by rw [hsplit, dotProduct_add_self_expand]
  linarith

/-- `projBox M z` minimizes squared Euclidean distance to `z` over `boxSet R M`. -/
theorem isMinOn_projBox {R : ℕ} (M : ℝ) (z : StencilIdx R → ℝ) :
    IsMinOn (fun w ↦ (w - z) ⬝ᵥ (w - z)) (boxSet R M) (projBox M z) := by
  intro w hw; change (projBox M z - z) ⬝ᵥ (projBox M z - z) ≤ (w - z) ⬝ᵥ (w - z)
  linarith [dotProduct_sub_projBox_add_le z hw, dotProduct_self_nonneg (w - projBox M z)]

/-- Existence and uniqueness of the Euclidean nearest point in `boxSet R M` to `z` (`0 ≤ M`). -/
theorem existsUnique_isMinOn_projBox {R : ℕ} {M : ℝ} (hM : 0 ≤ M) (z : StencilIdx R → ℝ) :
    ∃! wStar ∈ boxSet R M,
      ∀ w ∈ boxSet R M, (wStar - z) ⬝ᵥ (wStar - z) ≤ (w - z) ⬝ᵥ (w - z) := by
  refine ⟨projBox M z, ⟨projBox_mem_boxSet hM z, isMinOn_projBox M z⟩, ?_⟩
  rintro w ⟨hw, hwmin⟩
  have hle := hwmin (projBox M z) (projBox_mem_boxSet hM z)
  have hpyth := dotProduct_sub_projBox_add_le z hw
  have hzero : (w - projBox M z) ⬝ᵥ (w - projBox M z) = 0 :=
    le_antisymm (by linarith) (dotProduct_self_nonneg _)
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp hzero)

/-- Nonexpansiveness of `projBox M` in the squared Euclidean norm. -/
theorem dotProduct_projBox_sub_le {R : ℕ} (M : ℝ) (z₁ z₂ : StencilIdx R → ℝ) :
    (projBox M z₁ - projBox M z₂) ⬝ᵥ (projBox M z₁ - projBox M z₂) ≤ (z₁ - z₂) ⬝ᵥ (z₁ - z₂) := by
  rw [dotProduct, dotProduct]; refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  simp only [Pi.sub_apply, projBox_apply]; rw [← sq, ← sq, sq_le_sq]
  have h1 : ∀ a b : ℝ, |min M (max (-M) a) - min M (max (-M) b)| ≤
      |max (-M) a - max (-M) b| := fun a b ↦ by
    rcases le_total M (max (-M) a) with ha | ha <;> rcases le_total M (max (-M) b) with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb),
        abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (sub_nonpos.mpr ha),
        abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
    · rw [min_eq_right ha, min_eq_right hb]
  have h2 : ∀ a b : ℝ, |max (-M) a - max (-M) b| ≤ |a - b| := fun a b ↦ by
    rcases le_total (-M) a with ha | ha <;> rcases le_total (-M) b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (sub_nonneg.mpr ha),
        abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (sub_nonpos.mpr hb),
        abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact (h1 (z₁ ℓ) (z₂ ℓ)).trans (h2 (z₁ ℓ) (z₂ ℓ))

/-- `projBox M` is `1`-Lipschitz on `EuclideanSpace ℝ (StencilIdx R)`. -/
theorem lipschitzWith_projBox {R : ℕ} (M : ℝ) : LipschitzWith 1
      (fun z : EuclideanSpace ℝ (StencilIdx R) ↦ WithLp.toLp 2 (projBox M (WithLp.ofLp z))) :=
  lipschitzWith_one_of_dotProduct_le (projBox M) (dotProduct_projBox_sub_le M)

/-- Alternating-projection counterexample (box clipping followed by affine projection). -/
theorem remark_seq_proj_box_then_eq_not_exact :
    let z : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ.1 = 1 then 3 else 0
    let wStar : StencilIdx 1 → ℝ := fun ℓ ↦ (ℓ.1 : ℝ)
    let wSeq : StencilIdx 1 → ℝ := projEq (constraintMatrix 1) 0 (projBox 1 z)
    wStar ∈ qpFeasibleSet 1 0 1 ∧
      (∀ w ∈ qpFeasibleSet 1 0 1, (wStar - z) ⬝ᵥ (wStar - z) ≤ (w - z) ⬝ᵥ (w - z)) ∧
      wSeq (stencilOfNat 1 le_rfl) = 1 / 2 ∧
      (wStar - z) ⬝ᵥ (wStar - z) = 5 ∧ (wSeq - z) ⬝ᵥ (wSeq - z) = 13 / 2 ∧
      ¬ IsMinOn (fun w ↦ (w - z) ⬝ᵥ (w - z)) (qpFeasibleSet 1 0 1) wSeq := by
  let z : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ.1 = 1 then 3 else 0
  let wStar : StencilIdx 1 → ℝ := fun ℓ ↦ (ℓ.1 : ℝ)
  let wSeq : StencilIdx 1 → ℝ := projEq (constraintMatrix 1) 0 (projBox 1 z)
  have hwStar_skew : IsSkewStencil wStar := (isSkewStencil_iff wStar).mpr fun ℓ ↦ by simp [wStar]
  have hwStar_mem : wStar ∈ qpFeasibleSet 1 0 1 := by
    refine mem_qpFeasibleSet.mpr ⟨(mem_eqFeasibleSet_zero_iff_isSkewStencil wStar).mpr hwStar_skew,
      mem_boxSet.mpr fun ℓ ↦ ?_⟩
    rcases stencilIdx_one_cases ℓ with rfl | rfl | rfl <;> simp [wStar]
  have hwStar_dist : (wStar - z) ⬝ᵥ (wStar - z) = 5 := by
    rw [dotProduct_stencilIdx_one]
    simp only [Pi.sub_apply, wStar, z, coe_stencilNegNat, coe_stencilZero, coe_stencilOfNat]
    norm_num
  have hwSeq_vals : wSeq (stencilNegNat 1 le_rfl) = -(1 / 2) ∧
        wSeq stencilZero = 0 ∧ wSeq (stencilOfNat 1 le_rfl) = 1 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [wSeq, projEq_constraintMatrix_zero_apply, projBox_apply, z,
        stencilNeg_stencilNegNat, stencilNeg_stencilZero, stencilNeg_stencilOfNat,
        coe_stencilNegNat, coe_stencilZero, coe_stencilOfNat]; norm_num
  have hwSeq_dist : (wSeq - z) ⬝ᵥ (wSeq - z) = 13 / 2 := by
    rw [dotProduct_stencilIdx_one]
    simp only [Pi.sub_apply, hwSeq_vals.1, hwSeq_vals.2.1, hwSeq_vals.2.2, z,
      coe_stencilNegNat, coe_stencilZero, coe_stencilOfNat]; norm_num
  refine ⟨hwStar_mem, ?_, hwSeq_vals.2.2, hwStar_dist, hwSeq_dist, ?_⟩
  · intro w hw; rw [hwStar_dist, dotProduct_stencilIdx_one]
    have hw' := mem_qpFeasibleSet.mp hw
    have hw_skew : IsSkewStencil w := (mem_eqFeasibleSet_zero_iff_isSkewStencil w).mp hw'.1
    have hw0 : w stencilZero = 0 := hw_skew.zero_apply
    have hwm : w (stencilNegNat 1 le_rfl) = -w (stencilOfNat 1 le_rfl) := by
      have h := hw_skew.neg_apply (stencilOfNat 1 le_rfl)
      rwa [stencilNeg_stencilOfNat] at h
    have hw_box := mem_boxSet.mp hw'.2 (stencilOfNat 1 le_rfl)
    simp only [Pi.sub_apply, hw0, hwm, coe_stencilNegNat, coe_stencilZero, coe_stencilOfNat]
    norm_num; nlinarith [sq_nonneg (w (stencilOfNat 1 le_rfl) - 1), hw_box.2]
  · intro hmin
    have hle : (wSeq - z) ⬝ᵥ (wSeq - z) ≤ (wStar - z) ⬝ᵥ (wStar - z) := hmin hwStar_mem
    rw [hwSeq_dist, hwStar_dist] at hle; norm_num at hle

/-- Alternating-projection counterexample (affine projection followed by box clipping). -/
theorem remark_seq_proj_eq_then_box_infeasible :
    let d : Fin 2 → ℝ := fun k ↦ if (k : ℕ) = 0 then 0 else 1
    let z : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ.1 = -1 then -2 else if ℓ.1 = 1 then 3 else 0
    (qpFeasibleSet 1 d 1).Nonempty ∧
      projBox 1 (projEq (constraintMatrix 1) d z) ∉ qpFeasibleSet 1 d 1 := by
  let d : Fin 2 → ℝ := fun k ↦ if (k : ℕ) = 0 then 0 else 1
  let z : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ.1 = -1 then -2 else if ℓ.1 = 1 then 3 else 0
  let wWit : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ.1 = 1 then 1 else 0
  have hwWit_eq : constraintMatrix 1 *ᵥ wWit = d := by
    rw [funext_iff, Fin.forall_fin_two]; constructor
    · simp [wWit, d]
    · change (constraintMatrix 1 *ᵥ wWit) (Fin.succ 0) = d 1
      rw [constraintMatrix_mulVec_succ]; simp [wWit, d]
  have hwWit_box : wWit ∈ boxSet 1 1 := mem_boxSet.mpr fun ℓ ↦ by
    rcases stencilIdx_one_cases ℓ with rfl | rfl | rfl <;> simp [wWit]
  have hz_eq : constraintMatrix 1 *ᵥ z = d := by
    rw [funext_iff, Fin.forall_fin_two]; constructor
    · simp [z, d]
    · change (constraintMatrix 1 *ᵥ z) (Fin.succ 0) = d 1
      rw [constraintMatrix_mulVec_succ]; simp [z, d]; norm_num
  refine ⟨⟨wWit, mem_qpFeasibleSet.mpr ⟨mem_eqFeasibleSet.mpr hwWit_eq, hwWit_box⟩⟩, ?_⟩; intro hmem
  have hproj : projEq (constraintMatrix 1) d z = z := projEq_eq_self_of_mulVec_eq hz_eq
  have hrow1 := congrFun (mem_eqFeasibleSet.mp (mem_qpFeasibleSet.mp hmem).1) 1
  change (constraintMatrix 1 *ᵥ projBox 1 (projEq (constraintMatrix 1) d z)) (Fin.succ 0) = d 1
    at hrow1
  rw [hproj, constraintMatrix_mulVec_succ] at hrow1
  simp only [Fin.val_zero, zero_add, projBox_apply, z, coe_stencilNegNat, coe_stencilOfNat, d]
    at hrow1
  norm_num at hrow1

end BoxProjectionAndRemark1

end Papers.arxiv_2601_01902
