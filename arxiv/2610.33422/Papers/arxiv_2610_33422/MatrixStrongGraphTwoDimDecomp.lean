module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi,
   "Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra",
   arXiv:2610.33422, https://arxiv.org/abs/2610.33422. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33422.Defs
public import Papers.arxiv_2610_33422.Properties

import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Characterizations
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNilpotent
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNum
import PaperLib.Analysis.Matrix.NumericalRange

/-!
# Two-Dimensional Rank-One Decompositions and Bipartite Transitions (`arXiv:2610.33422`, Section 4)

This module formalizes the `2 × 2` singular rank-one factorizations and the bipartite transitions
between `NI₁` and `NI₂` in Section 4 of Shaoxing Sun, Jinchuan Hou, and
Xiaofei Qi, *Orthograph related to mutual (strong) numerical radius orthogonality on operator
algebra* (`arXiv:2610.33422`).

## Main declarations

- `Papers.arxiv_2610_33422.singular_finTwo_rankOne_decomp`,
  `Papers.arxiv_2610_33422.singular_finTwo_unitNorm_rankOne_decomp`: orthonormal rank-one
  factorizations of nonzero singular `2 × 2` complex matrices.
- `Papers.arxiv_2610_33422.prop_3_2_one_aux`, `Papers.arxiv_2610_33422.prop_3_2_two_aux`,
  `Papers.arxiv_2610_33422.prop_3_2_i`, `Papers.arxiv_2610_33422.prop_3_2_ii`: bipartite
  transitions between `NI₁` and `NI₂`.

## Source correspondence

- `orthograph-SQH.tex`, Section 4 (lines 682–706):
  - `\label{prop3.2}` (lines 689–706): `prop_3_2_one_aux`, `prop_3_2_two_aux`, `prop_3_2_i`,
    `prop_3_2_ii`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace LinearAlgebra.Projectivization Matrix Matrix.Norms.L2Operator
open scoped ComplexConjugate
open Filter

namespace Papers.arxiv_2610_33422

/-! ### Auxiliary Helpers for `2 × 2` Matrices and Rank-One Factorizations -/

section Helpers

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma norm_inv_norm_smul_euclidean {n : ℕ} {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0) :
    ‖((‖v‖ : ℂ)⁻¹) • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']

private lemma inner_finTwo_eq (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, ← RCLike.star_def]
  ring

private lemma inner_self_unit {n : ℕ} {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]

/-- Unit-norm criterion for complex linear combinations of an orthonormal pair. -/
lemma norm_complex_linComb_eq_one {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0)
    {α β : ℂ} (hsum : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ‖α • x + β • y‖ = 1 := by
  refine norm_eq_one_of_sq ?_
  have horth : ⟪α • x, β • y⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, hxy, mul_zero, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simp only [← sq, norm_smul, hx, hy, mul_one] at h
  linarith

/-- Unit-norm criterion for real linear combinations of an orthonormal pair. -/
lemma norm_real_linComb_eq_one {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0)
    {a b : ℝ} (hsum : a ^ 2 + b ^ 2 = 1) :
    ‖(a : ℂ) • x + (b : ℂ) • y‖ = 1 := by
  refine norm_complex_linComb_eq_one hx hy hxy ?_
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsum

/-- The matrix trace of `Matrix.rankOne ℂ u v` equals `⟪v, u⟫_ℂ`. -/
lemma trace_rankOne {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    Matrix.trace (Matrix.rankOne ℂ u v) = ⟪v, u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.rankOne_def, Matrix.vecMulVec_apply,
    Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]

/-- The L2 operator norm of `Matrix.rankOne ℂ u v` equals `‖u‖ * ‖v‖`. -/
lemma norm_rankOne {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.rankOne ℂ u v‖ = ‖u‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, Matrix.toEuclideanCLM_rankOne,
    InnerProductSpace.norm_rankOne]

/-- Left scalar linearity of `Matrix.rankOne`. -/
lemma rankOne_smul_left {n : ℕ} (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    Matrix.rankOne ℂ (c • u) v = c • Matrix.rankOne ℂ u v := by
  ext i j
  simp [Matrix.rankOne_def, Matrix.vecMulVec_apply, mul_assoc]

/-- Right conjugate-scalar linearity of `Matrix.rankOne`. -/
lemma rankOne_smul_right {n : ℕ} (c : ℂ) (u v : EuclideanSpace ℂ (Fin n)) :
    Matrix.rankOne ℂ u (c • v) = (star c) • Matrix.rankOne ℂ u v := by
  ext i j
  simp [Matrix.rankOne_def, Matrix.vecMulVec_apply]
  ring

/-- A rank-one matrix formed by two unit vectors is nonzero. -/
lemma rankOne_ne_zero_of_unit {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Matrix.rankOne ℂ x y ≠ 0 := by
  intro h0
  rw [Matrix.rankOne_eq_zero_iff] at h0
  rcases h0 with rfl | rfl
  · rw [norm_zero] at hx; exact zero_ne_one hx
  · rw [norm_zero] at hy; exact zero_ne_one hy

/-- Every `2 × 2` rank-one matrix with nonzero second vector is singular. -/
lemma rankOne_not_isUnit_finTwo {x y : EuclideanSpace ℂ (Fin 2)} (hy : y ≠ 0) :
    ¬ IsUnit (Matrix.rankOne ℂ x y) := by
  intro hu
  let y₀ := Matrix.orthComplementFinTwo y
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    apply hy
    have h0' : y₀ 0 = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    have h1' : y₀ 1 = 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
    simp only [y₀, Matrix.orthComplementFinTwo_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_eq_zero, star_eq_zero] at h0' h1'
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    · exact h1'
    · exact h0'
  have hyy₀ : ⟪y, y₀⟫_ℂ = 0 := Matrix.inner_orthComplementFinTwo y
  have happly : (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.rankOne ℂ x y)) y₀ = 0 := by
    rw [Matrix.toEuclideanCLM_rankOne, InnerProductSpace.rankOne_apply, hyy₀, zero_smul]
  obtain ⟨u, hu_eq⟩ := hu.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toMonoidHom
  have hu1 : (u : BoundedOp (EuclideanSpace ℂ (Fin 2))) y₀ = 0 := by
    have hcoe : (u : BoundedOp (EuclideanSpace ℂ (Fin 2))) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.rankOne ℂ x y) := hu_eq
    rw [hcoe]
    exact happly
  have hy₀_eq : y₀ = 0 := by
    have hinv := congrArg (fun S : BoundedOp (EuclideanSpace ℂ (Fin 2)) ↦ S y₀) u.inv_mul
    change (((u⁻¹ : (BoundedOp (EuclideanSpace ℂ (Fin 2)))ˣ) :
      BoundedOp (EuclideanSpace ℂ (Fin 2))) (u.1 y₀)) = y₀ at hinv
    rw [hu1, map_zero] at hinv
    exact hinv.symm
  exact hy₀_ne hy₀_eq

/-- Kernel characterization of `(Matrix.rankOne ℂ u v)ᴴ` on `EuclideanSpace ℂ (Fin 2)` when
`v ≠ 0`. -/
lemma rankOne_conjTranspose_mulVec_eq_zero_iff {u v x : EuclideanSpace ℂ (Fin 2)}
    (hv : v ≠ 0) : (Matrix.rankOne ℂ u v)ᴴ *ᵥ x.ofLp = 0 ↔ ⟪u, x⟫_ℂ = 0 := by
  have hcomp : ∀ i : Fin 2, ((Matrix.rankOne ℂ u v)ᴴ *ᵥ x.ofLp) i = v i * ⟪u, x⟫_ℂ := by
    intro i
    simp only [Matrix.rankOne_def, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, inner_finTwo_eq, star_mul',
      star_star]
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun i ↦ by rw [Pi.zero_apply, hcomp i, h, mul_zero]⟩
  have hex : ∃ i : Fin 2, v i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hv (WithLp.ofLp_injective 2 (funext h0))
  obtain ⟨i, hi⟩ := hex
  have hi0 := congrFun h i
  rw [hcomp i, Pi.zero_apply] at hi0
  exact (mul_eq_zero.mp hi0).resolve_left hi

/-- Orthonormal basis expansion in `EuclideanSpace ℂ (Fin 2)`. -/
lemma orthonormal_finTwo_expand {e₁ e₂ : EuclideanSpace ℂ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    (v : EuclideanSpace ℂ (Fin 2)) :
    v = ⟪e₁, v⟫_ℂ • e₁ + ⟪e₂, v⟫_ℂ • e₂ := by
  let U := Matrix.unitaryOfOrthonormalFinTwo he₁ he₂ he₁₂
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp
        (Matrix.unitaryOfOrthonormalFinTwo_mem_unitaryGroup he₁ he₂ he₁₂)
  have hU'v : Uᴴ *ᵥ v.ofLp = ![⟪e₁, v⟫_ℂ, ⟪e₂, v⟫_ℂ] := by
    ext j
    fin_cases j <;> simp [U, inner_finTwo_eq, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Matrix.unitaryOfOrthonormalFinTwo_apply, Fin.sum_univ_two]
  have hUmul : ∀ a b : ℂ, U *ᵥ ![a, b] = a • e₁.ofLp + b • e₂.ofLp := by
    intro a b
    ext i
    simp only [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.unitaryOfOrthonormalFinTwo_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply WithLp.ofLp_injective 2
  calc v.ofLp = (U * Uᴴ) *ᵥ v.ofLp := by rw [hUU, Matrix.one_mulVec]
    _ = U *ᵥ (Uᴴ *ᵥ v.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = U *ᵥ ![⟪e₁, v⟫_ℂ, ⟪e₂, v⟫_ℂ] := by rw [hU'v]
    _ = ⟪e₁, v⟫_ℂ • e₁.ofLp + ⟪e₂, v⟫_ℂ • e₂.ofLp := hUmul _ _

/-- Parseval identity for an orthonormal pair in `EuclideanSpace ℂ (Fin 2)`. -/
lemma orthonormal_finTwo_norm_sq_sum {e₁ e₂ : EuclideanSpace ℂ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℂ = 0)
    (v : EuclideanSpace ℂ (Fin 2)) :
    ‖⟪e₁, v⟫_ℂ‖ ^ 2 + ‖⟪e₂, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  have hv := orthonormal_finTwo_expand he₁ he₂ he₁₂ v
  have horth : ⟪⟪e₁, v⟫_ℂ • e₁, ⟪e₂, v⟫_ℂ • e₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, he₁₂, mul_zero, mul_zero]
  have hsq : ‖v‖ ^ 2 = ‖⟪e₁, v⟫_ℂ • e₁‖ ^ 2 + ‖⟪e₂, v⟫_ℂ • e₂‖ ^ 2 := by
    conv_lhs => rw [hv, sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    simp [sq]
  rw [norm_smul, he₁, mul_one, norm_smul, he₂, mul_one] at hsq
  exact hsq.symm

/-- Equality case of Cauchy--Schwarz for unit vectors in `EuclideanSpace ℂ (Fin 2)`. -/
lemma eq_smul_of_norm_inner_eq_one {a b : EuclideanSpace ℂ (Fin 2)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖⟪a, b⟫_ℂ‖ = 1) :
    b = ⟪a, b⟫_ℂ • a := by
  let r : EuclideanSpace ℂ (Fin 2) := b - ⟪a, b⟫_ℂ • a
  have har : ⟪a, r⟫_ℂ = 0 := by
    dsimp only [r]
    rw [inner_sub_right, inner_smul_right, inner_self_unit ha, mul_one, sub_self]
  have horth : ⟪⟪a, b⟫_ℂ • a, r⟫_ℂ = 0 := by
    rw [inner_smul_left, har, mul_zero]
  have hb_eq : b = ⟪a, b⟫_ℂ • a + r := by simp [r]
  have hsq : ‖b‖ ^ 2 = ‖⟪a, b⟫_ℂ • a‖ ^ 2 + ‖r‖ ^ 2 := by
    conv_lhs => rw [hb_eq, sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    simp [sq]
  rw [hb, norm_smul, ha, hab, one_mul, one_pow] at hsq
  have hr0 : r = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg r])
  exact sub_eq_zero.mp hr0

private lemma exists_unit_ker_of_not_isUnit_finTwo {A : ComplexMat 2} (hnot : ¬ IsUnit A) :
    ∃ e₁ : EuclideanSpace ℂ (Fin 2), ‖e₁‖ = 1 ∧ A.toEuclideanLin e₁ = 0 := by
  have hdet0 : A.det = 0 :=
    by_contra fun hd ↦ hnot ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hd))
  obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let w₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 w₀
  have hw₁_ne : w₁ ≠ 0 := fun h ↦ hw₀_ne (congrArg WithLp.ofLp h)
  refine ⟨((‖w₁‖ : ℂ)⁻¹) • w₁, norm_inv_norm_smul_euclidean hw₁_ne, ?_⟩
  apply WithLp.ofLp_injective 2
  change A *ᵥ (((‖w₁‖ : ℂ)⁻¹) • w₀) = 0
  rw [Matrix.mulVec_smul, hw₀_ker, smul_zero]

/-- Every nonzero singular `2 × 2` complex matrix factors as
`c • Matrix.rankOne ℂ x (α • x + β • y)` for an orthonormal basis `{x, y}` and scalars `c ≠ 0`,
`‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`, with `A ^ 2 = 0 ↔ α = 0`. -/
lemma singular_finTwo_rankOne_decomp {A : ComplexMat 2} (hnot : ¬ IsUnit A) (hAne : A ≠ 0) :
    ∃ (c α β : ℂ) (x y : EuclideanSpace ℂ (Fin 2)),
      c ≠ 0 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
        A = c • Matrix.rankOne ℂ x (α • x + β • y) ∧ (A ^ 2 = 0 ↔ α = 0) := by
  obtain ⟨e₁, he₁, hAe₁⟩ := exists_unit_ker_of_not_isUnit_finTwo hnot
  let e₂ : EuclideanSpace ℂ (Fin 2) := Matrix.orthComplementFinTwo e₁
  have he₂ : ‖e₂‖ = 1 := Matrix.norm_orthComplementFinTwo he₁
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := Matrix.inner_orthComplementFinTwo e₁
  let z : EuclideanSpace ℂ (Fin 2) := A.toEuclideanLin e₂
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hAne
    apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) A) v = (Matrix.toEuclideanCLM (𝕜 := ℂ) 0) v
    rw [Matrix.toEuclideanCLM_apply, map_zero, zero_apply]
    conv_lhs => rw [orthonormal_finTwo_expand he₁ he₂ he₁₂ v]
    rw [map_add, map_smul, map_smul, hAe₁, smul_zero, zero_add]
    change ⟪e₂, v⟫_ℂ • z = 0
    rw [hz0, smul_zero]
  obtain ⟨c, x, hc, hx, hz_eq⟩ :
      ∃ (c : ℂ) (x : EuclideanSpace ℂ (Fin 2)), c ≠ 0 ∧ ‖x‖ = 1 ∧ z = c • x := by
    refine ⟨(‖z‖ : ℂ), ((‖z‖ : ℂ)⁻¹) • z,
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne),
      norm_inv_norm_smul_euclidean hz_ne, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)),
      one_smul]
  have hA_eq1 : A = c • Matrix.rankOne ℂ x e₂ := by
    apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) A) v =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (c • Matrix.rankOne ℂ x e₂)) v
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
    calc A.toEuclideanLin v
        = A.toEuclideanLin (⟪e₁, v⟫_ℂ • e₁ + ⟪e₂, v⟫_ℂ • e₂) := by
            rw [← orthonormal_finTwo_expand he₁ he₂ he₁₂ v]
      _ = ⟪e₁, v⟫_ℂ • A.toEuclideanLin e₁ + ⟪e₂, v⟫_ℂ • A.toEuclideanLin e₂ := by
            rw [map_add, map_smul, map_smul]
      _ = ⟪e₂, v⟫_ℂ • (c • x) := by rw [hAe₁, smul_zero, zero_add]; exact congrArg _ hz_eq
      _ = c • (⟪e₂, v⟫_ℂ • x) := smul_comm _ _ _
      _ = (c • Matrix.rankOne ℂ x e₂).toEuclideanLin v := by
            rw [← Matrix.toEuclideanCLM_apply, map_smul, smul_apply,
              Matrix.toEuclideanCLM_rankOne, InnerProductSpace.rankOne_apply]
  let y : EuclideanSpace ℂ (Fin 2) := Matrix.orthComplementFinTwo x
  have hy : ‖y‖ = 1 := Matrix.norm_orthComplementFinTwo hx
  have hxy : ⟪x, y⟫_ℂ = 0 := Matrix.inner_orthComplementFinTwo x
  let α : ℂ := ⟪x, e₂⟫_ℂ
  let β : ℂ := ⟪y, e₂⟫_ℂ
  have he₂_exp : e₂ = α • x + β • y := orthonormal_finTwo_expand hx hy hxy e₂
  have hsum : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have h := orthonormal_finTwo_norm_sq_sum hx hy hxy e₂
    rwa [he₂, one_pow] at h
  have hA_eq : A = c • Matrix.rankOne ℂ x (α • x + β • y) := by rw [← he₂_exp, hA_eq1]
  refine ⟨c, α, β, x, y, hc, hx, hy, hxy, hsum, hA_eq, ?_⟩
  have hsq : A ^ 2 = (c ^ 2 * star α) • Matrix.rankOne ℂ x (α • x + β • y) := by
    rw [hA_eq, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.rankOne_mul_rankOne, smul_smul,
      smul_smul]
    have hinner : ⟪α • x + β • y, x⟫_ℂ = star α := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_self_unit hx,
        inner_eq_zero_symm.mpr hxy, mul_one, mul_zero, add_zero, Complex.star_def]
    rw [hinner]
    congr 1
    ring
  have hr_ne : Matrix.rankOne ℂ x (α • x + β • y) ≠ 0 :=
    rankOne_ne_zero_of_unit hx (by rwa [← he₂_exp])
  rw [hsq, smul_eq_zero]
  simp [hc, hr_ne]

/-- Unit-norm specialization of `singular_finTwo_rankOne_decomp`. -/
lemma singular_finTwo_unitNorm_rankOne_decomp {A : ComplexMat 2}
    (hnot : ¬ IsUnit A) (hAnorm : ‖A‖ = 1) :
    ∃ (α β : ℂ) (x y : EuclideanSpace ℂ (Fin 2)),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
        A = Matrix.rankOne ℂ x (α • x + β • y) ∧ (A ^ 2 = 0 ↔ α = 0) := by
  have hAne : A ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hAnorm; exact zero_ne_one hAnorm
  obtain ⟨c, α, β, x, y, hc, hx, hy, hxy, hsum, hA_eq, hsq⟩ :=
    singular_finTwo_rankOne_decomp hnot hAne
  have hv_norm : ‖α • x + β • y‖ = 1 := norm_complex_linComb_eq_one hx hy hxy hsum
  have hc_norm : ‖c‖ = 1 := by
    have hn : ‖A‖ = ‖c‖ * (‖x‖ * ‖α • x + β • y‖) := by
      rw [hA_eq, norm_smul, norm_rankOne]
    rw [hAnorm, hx, hv_norm, mul_one, mul_one] at hn
    exact hn.symm
  let α' : ℂ := star c * α
  let β' : ℂ := star c * β
  have hsum' : ‖α'‖ ^ 2 + ‖β'‖ ^ 2 = 1 := by
    dsimp only [α', β']
    simp only [norm_mul, norm_star, hc_norm, one_mul]
    exact hsum
  have hA_eq' : A = Matrix.rankOne ℂ x (α' • x + β' • y) := by
    have hvec : α' • x + β' • y = star c • (α • x + β • y) := by
      dsimp only [α', β']
      rw [smul_add, smul_smul, smul_smul]
    rw [hvec, rankOne_smul_right, star_star, ← hA_eq]
  refine ⟨α', β', x, y, hx, hy, hxy, hsum', hA_eq', ?_⟩
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc
  rw [hsq]
  exact ⟨fun h ↦ by simp [α', h], fun h ↦ (mul_eq_zero.mp h).resolve_left hsc⟩

end Helpers

/-! ### Bipartite Transitions Between `NI₁` and `NI₂` -/

section Prop3_2

private lemma rankOne_realCoeff_mutual_nilpotent {x y : EuclideanSpace ℂ (Fin 2)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0)
    {a b : ℝ} (ha_pos : 0 < a) (hb_nonneg : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) :
    let u := (Real.sqrt ((1 - a) / 2) : ℂ) • x - (Real.sqrt ((1 + a) / 2) : ℂ) • y
    let z := (Real.sqrt ((1 + a) / 2) : ℂ) • x + (Real.sqrt ((1 - a) / 2) : ℂ) • y
    let A₀ := Matrix.rankOne ℂ x ((a : ℂ) • x + (b : ℂ) • y)
    let B₀ := Matrix.rankOne ℂ u z
    (¬ IsUnit A₀ ∧ A₀ ^ 2 ≠ 0) ∧ (¬ IsUnit B₀ ∧ B₀ ^ 2 = 0) ∧ B₀ ≠ 0 ∧
      ‖u‖ = 1 ∧ ‖z‖ = 1 ∧ ⟪u, z⟫_ℂ = 0 ∧ matMutualStrongNumRadiusOrth A₀ B₀ := by
  intro u z A₀ B₀
  have ha_le1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hm_nonneg : 0 ≤ (1 - a) / 2 := by linarith
  have hp_pos : 0 < (1 + a) / 2 := by linarith
  set sm : ℝ := Real.sqrt ((1 - a) / 2)
  set sp : ℝ := Real.sqrt ((1 + a) / 2)
  have hsm_nonneg : 0 ≤ sm := Real.sqrt_nonneg _
  have hsp_pos : 0 < sp := Real.sqrt_pos.mpr hp_pos
  have hsm_sq : sm ^ 2 = (1 - a) / 2 := Real.sq_sqrt hm_nonneg
  have hsp_sq : sp ^ 2 = (1 + a) / 2 := Real.sq_sqrt hp_pos.le
  have hsm_sp : sm * sp = b / 2 := by
    have hprod : (sm * sp) ^ 2 = (b / 2) ^ 2 := by
      calc (sm * sp) ^ 2 = sm ^ 2 * sp ^ 2 := by ring
        _ = ((1 - a) / 2) * ((1 + a) / 2) := by rw [hsm_sq, hsp_sq]
        _ = (1 - a ^ 2) / 4 := by ring
        _ = (b / 2) ^ 2 := by linear_combination -hab / 4
    exact (sq_eq_sq₀ (mul_nonneg hsm_nonneg hsp_pos.le) (by positivity)).mp hprod
  have hu_norm : ‖u‖ = 1 := by
    have hu_eq : u = (sm : ℂ) • x + ((-sp : ℝ) : ℂ) • y := by
      dsimp only [u, sm, sp]; push_cast; module
    rw [hu_eq]
    exact norm_real_linComb_eq_one hx hy hxy (by linarith)
  have hz_norm : ‖z‖ = 1 :=
    norm_real_linComb_eq_one hx hy hxy (by linarith)
  have huz : ⟪u, z⟫_ℂ = 0 := by
    dsimp only [u, z]
    simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_self_unit hx, inner_self_unit hy, hxy, inner_eq_zero_symm.mpr hxy,
      Complex.conj_ofReal, mul_one, mul_zero]
    ring
  have hv_norm : ‖(a : ℂ) • x + (b : ℂ) • y‖ = 1 :=
    norm_real_linComb_eq_one hx hy hxy hab
  have hv_ne : (a : ℂ) • x + (b : ℂ) • y ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hA₀_sq : A₀ ^ 2 = (a : ℂ) • A₀ := by
    dsimp only [A₀]
    rw [sq, Matrix.rankOne_mul_rankOne]
    have hinner : ⟪(a : ℂ) • x + (b : ℂ) • y, x⟫_ℂ = (a : ℂ) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_self_unit hx,
        inner_eq_zero_symm.mpr hxy, mul_one, mul_zero, add_zero, Complex.conj_ofReal]
    rw [hinner]
  have hA₀_mem : ¬ IsUnit A₀ ∧ A₀ ^ 2 ≠ 0 := by
    refine ⟨rankOne_not_isUnit_finTwo hv_ne, ?_⟩
    rw [hA₀_sq]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne')
      (rankOne_ne_zero_of_unit hx hv_norm)
  have hB₀_mem : ¬ IsUnit B₀ ∧ B₀ ^ 2 = 0 := by
    refine ⟨rankOne_not_isUnit_finTwo (norm_ne_zero_iff.mp (by
      rw [hz_norm]; exact one_ne_zero)), ?_⟩
    dsimp only [B₀]
    rw [sq, Matrix.rankOne_mul_rankOne, inner_eq_zero_symm.mpr huz, zero_smul]
  have hB₀_ne : B₀ ≠ 0 := rankOne_ne_zero_of_unit hu_norm hz_norm
  have hwA₀ : A₀.numericalRadius = (1 + a) / 2 := by
    rw [← Matrix.numericalRadius_toEuclideanCLM, Matrix.toEuclideanCLM_rankOne,
      ContinuousLinearMap.numericalRadius_rankOne, hx, hv_norm, one_mul]
    have hinner : ⟪(a : ℂ) • x + (b : ℂ) • y, x⟫_ℂ = (a : ℂ) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_self_unit hx,
        inner_eq_zero_symm.mpr hxy, mul_one, mul_zero, add_zero, Complex.conj_ofReal]
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
  have hzx : ⟪z, x⟫_ℂ = (sp : ℂ) := by
    dsimp only [z]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_self_unit hx,
      inner_eq_zero_symm.mpr hxy, mul_one, mul_zero, add_zero, Complex.conj_ofReal]
  have hzy : ⟪z, y⟫_ℂ = (sm : ℂ) := by
    dsimp only [z]
    rw [inner_add_left, inner_smul_left, inner_smul_left, hxy, inner_self_unit hy,
      mul_zero, zero_add, mul_one, Complex.conj_ofReal]
  have hz_max : ‖⟪z, A₀.toEuclideanLin z⟫_ℂ‖ = A₀.numericalRadius := by
    have hAz : A₀.toEuclideanLin z = ⟪(a : ℂ) • x + (b : ℂ) • y, z⟫_ℂ • x := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_rankOne,
        InnerProductSpace.rankOne_apply]
    have hvz : ⟪(a : ℂ) • x + (b : ℂ) • y, z⟫_ℂ = (a * sp + b * sm : ℂ) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
        Complex.conj_ofReal, ← inner_conj_symm x z, hzx, Complex.conj_ofReal,
        ← inner_conj_symm y z, hzy, Complex.conj_ofReal]
    have hquad : ⟪z, A₀.toEuclideanLin z⟫_ℂ = (((1 + a) / 2 : ℝ) : ℂ) := by
      rw [hAz, inner_smul_right, hzx, hvz]
      have hreal : (a * sp + b * sm) * sp = (1 + a) / 2 := by
        calc (a * sp + b * sm) * sp = a * sp ^ 2 + b * (sm * sp) := by ring
          _ = a * ((1 + a) / 2) + b * (b / 2) := by rw [hsp_sq, hsm_sp]
          _ = (a + (a ^ 2 + b ^ 2)) / 2 := by ring
          _ = (1 + a) / 2 := by rw [hab]; ring
      exact_mod_cast hreal
    rw [hquad, Complex.norm_real, Real.norm_of_nonneg hp_pos.le, hwA₀]
  have hAB : Matrix.IsStrongNumericalRadiusOrthogonal A₀ B₀ := by
    rw [← Matrix.isStrongNumericalRadiusOrthogonal_toEuclideanCLM_iff]
    refine ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal.of_tendsto_inner_tendsto_adjoint
      (x := fun _ ↦ z) (fun _ ↦ hz_norm) ?_ ?_
    · have hconst : (fun _ : ℕ ↦ ‖⟪z, (Matrix.toEuclideanCLM (𝕜 := ℂ) A₀) z⟫_ℂ‖) =
          fun _ ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) A₀).numericalRadius := by
        ext _
        rw [Matrix.toEuclideanCLM_apply, Matrix.numericalRadius_toEuclideanCLM, hz_max]
      rw [hconst]
      exact tendsto_const_nhds
    · have hconst : (fun _ : ℕ ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B₀).adjoint z‖) =
          fun _ ↦ (0 : ℝ) := by
        ext _
        rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_rankOne,
          Matrix.toEuclideanCLM_rankOne, InnerProductSpace.rankOne_apply, huz, zero_smul, norm_zero]
      rw [hconst]
      exact tendsto_const_nhds
  have hBA : Matrix.IsStrongNumericalRadiusOrthogonal B₀ A₀ := by
    have hxu : ‖⟪x, u⟫_ℂ‖ = sm := by
      have h1 : ⟪x, u⟫_ℂ = (sm : ℂ) := by
        dsimp only [u]
        rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_self_unit hx, hxy,
          mul_one, mul_zero, sub_zero]
      rw [h1, Complex.norm_real, Real.norm_of_nonneg hsm_nonneg]
    have hxz : ‖⟪x, z⟫_ℂ‖ = sp := by
      rw [norm_inner_symm, hzx, Complex.norm_real, Real.norm_of_nonneg hsp_pos.le]
    have hlt : ‖⟪x, u⟫_ℂ‖ < ‖⟪x, z⟫_ℂ‖ := by
      rw [hxu, hxz]
      exact Real.sqrt_lt_sqrt hm_nonneg (by linarith)
    have hB₀_eq : B₀ = (1 : ℂ) • Matrix.rankOne ℂ u z := by rw [one_smul]
    simpa only [← hB₀_eq] using
      ((Matrix.isStrongNumericalRadiusOrthogonal_finTwo_of_sq_eq_zero_rankOne
        one_ne_zero hu_norm hz_norm huz hx_ne hv_ne).1 hlt).1
  refine ⟨hA₀_mem, hB₀_mem, hB₀_ne, hu_norm, hz_norm, huz, ?_⟩
  rw [matMutualStrongNumRadiusOrth_iff]
  exact ⟨hAB, hBA⟩

/-- Auxiliary form of `\label{prop3.2}`, part 1: every `A` with `¬ IsUnit A` and `A ^ 2 ≠ 0` is
mutually strong numerical radius orthogonal to a nonzero nilpotent matrix `B`. -/
theorem prop_3_2_one_aux {A : ComplexMat 2} (hAnot : ¬ IsUnit A) (hA2 : A ^ 2 ≠ 0) :
    ∃ B : ComplexMat 2, ¬ IsUnit B ∧ B ^ 2 = 0 ∧ B ≠ 0 ∧ matMutualStrongNumRadiusOrth A B := by
  have hAne : A ≠ 0 := fun h0 ↦ hA2 (by rw [h0, zero_pow (by decide)])
  obtain ⟨c, α, β, x, y, hc, hx, hy, hxy, hsum, hA_eq, hsq⟩ :=
    singular_finTwo_rankOne_decomp hAnot hAne
  have hα_ne : α ≠ 0 := mt hsq.mpr hA2
  set a : ℝ := ‖α‖
  set b : ℝ := ‖β‖
  have ha_pos : 0 < a := norm_pos_iff.mpr hα_ne
  let ω₁ : ℂ := α / (a : ℂ)
  have hω₁_norm : ‖ω₁‖ = 1 := by
    dsimp only [ω₁]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_self ha_pos.ne']
  let ω₂ : ℂ := if β = 0 then 1 else β / (b : ℂ)
  have hω₂_norm : ‖ω₂‖ = 1 := by
    by_cases hβ0 : β = 0
    · simp [ω₂, hβ0]
    · have hb_pos : 0 < b := norm_pos_iff.mpr hβ0
      simp only [ω₂, hβ0, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le, div_self hb_pos.ne']
  let η : ℂ := star ω₁ * ω₂
  have hη_norm : ‖η‖ = 1 := by simp [η, hω₁_norm, hω₂_norm]
  let y' : EuclideanSpace ℂ (Fin 2) := η • y
  have hy' : ‖y'‖ = 1 := by rw [norm_smul, hη_norm, hy, mul_one]
  have hxy' : ⟪x, y'⟫_ℂ = 0 := by rw [inner_smul_right, hxy, mul_zero]
  have hω₁_mul : ω₁ * star ω₁ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω₁_norm]; norm_num
  have hvec : α • x + β • y = ω₁ • ((a : ℂ) • x + (b : ℂ) • y') := by
    have hα_eq : ω₁ * (a : ℂ) = α := by
      dsimp only [ω₁]; exact div_mul_cancel₀ α (Complex.ofReal_ne_zero.mpr ha_pos.ne')
    have hβ_eq : ω₁ * (b : ℂ) * η = β := by
      by_cases hβ0 : β = 0
      · simp [b, hβ0]
      · have hb_pos : 0 < b := norm_pos_iff.mpr hβ0
        have h2 : (b : ℂ) * ω₂ = β := by
          simp only [ω₂, hβ0, ↓reduceIte]
          exact mul_div_cancel₀ β (Complex.ofReal_ne_zero.mpr hb_pos.ne')
        calc ω₁ * (b : ℂ) * (star ω₁ * ω₂) = (ω₁ * star ω₁) * ((b : ℂ) * ω₂) := by ring
          _ = 1 * β := by rw [hω₁_mul, h2]
          _ = β := one_mul _
    have hβ_smul : ω₁ • ((b : ℂ) • y') = β • y := by
      change ω₁ • ((b : ℂ) • (η • y)) = β • y
      rw [smul_smul, smul_smul, hβ_eq]
    rw [smul_add, smul_smul, hα_eq, hβ_smul]
  have hA_scale : A = (c * star ω₁) • Matrix.rankOne ℂ x ((a : ℂ) • x + (b : ℂ) • y') := by
    rw [hA_eq, hvec, rankOne_smul_right, smul_smul]
  have hc'_ne : c * star ω₁ ≠ 0 :=
    mul_ne_zero hc (star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hω₁_norm]; exact one_ne_zero)))
  obtain ⟨-, ⟨hBnot, hB2⟩, hB₀_ne, -, -, -, horth⟩ :=
    rankOne_realCoeff_mutual_nilpotent hx hy' hxy' ha_pos (norm_nonneg β) hsum
  refine ⟨_, hBnot, hB2, hB₀_ne, ?_⟩
  rw [hA_scale, matMutualStrongNumRadiusOrth_iff]
  rw [matMutualStrongNumRadiusOrth_iff] at horth
  exact ⟨(Matrix.isStrongNumericalRadiusOrthogonal_smul_left_iff hc'_ne).mpr horth.1,
    (Matrix.isStrongNumericalRadiusOrthogonal_smul_right_iff hc'_ne).mpr horth.2⟩

/-- Auxiliary form of `\label{prop3.2}`, part 2: every nonzero `A` with `A ^ 2 = 0` is
mutually strong numerical radius orthogonal to some `B` with `¬ IsUnit B` and `B ^ 2 ≠ 0`. -/
theorem prop_3_2_two_aux {A : ComplexMat 2} (hA2 : A ^ 2 = 0) (hAne : A ≠ 0) :
    ∃ B : ComplexMat 2, ¬ IsUnit B ∧ B ^ 2 ≠ 0 ∧ matMutualStrongNumRadiusOrth A B := by
  obtain ⟨c, u, z, hc, hu, hz, huz, hA_eq⟩ := matTwo_sq_eq_zero_rankOne_decomp hAne hA2
  set a : ℝ := 1 / 2
  set b : ℝ := Real.sqrt 3 / 2
  have ha_pos : 0 < a := by norm_num
  have hb_nonneg : 0 ≤ b := by positivity
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  set sm : ℝ := Real.sqrt ((1 - a) / 2)
  set sp : ℝ := Real.sqrt ((1 + a) / 2)
  have hsm_eq : sm = 1 / 2 := by
    dsimp only [sm, a]
    rw [show (1 - 1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsp_eq : sp = Real.sqrt 3 / 2 := by
    dsimp only [sp, a]
    rw [show (1 + 1 / 2 : ℝ) / 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsm_sq : sm ^ 2 = 1 / 4 := by rw [hsm_eq]; norm_num
  have hsp_sq : sp ^ 2 = 3 / 4 := by
    rw [hsp_eq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let x : EuclideanSpace ℂ (Fin 2) := (sm : ℂ) • u + (sp : ℂ) • z
  let y : EuclideanSpace ℂ (Fin 2) := (sm : ℂ) • z - (sp : ℂ) • u
  have hx : ‖x‖ = 1 := norm_real_linComb_eq_one hu hz huz (by linarith)
  have hy : ‖y‖ = 1 := by
    have hy_eq : y = (sm : ℂ) • z + ((-sp : ℝ) : ℂ) • u := by
      dsimp only [y]; push_cast; module
    rw [hy_eq]
    exact norm_real_linComb_eq_one hz hu (inner_eq_zero_symm.mpr huz) (by linarith)
  have hxy : ⟪x, y⟫_ℂ = 0 := by
    dsimp only [x, y]
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_self_unit hu, inner_self_unit hz, huz, inner_eq_zero_symm.mpr huz,
      Complex.conj_ofReal, mul_one, mul_zero]
    ring
  have hu_eq : u = (sm : ℂ) • x - (sp : ℂ) • y := by
    dsimp only [x, y]
    have hc1 : ((sm ^ 2 + sp ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by linarith : sm ^ 2 + sp ^ 2 = 1)
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    calc u = (1 : ℂ) • u + (0 : ℂ) • z := by simp
      _ = ((sm ^ 2 + sp ^ 2 : ℝ) : ℂ) • u + (0 : ℂ) • z := by rw [hc1]
      _ = ((sm : ℂ) * (sm : ℂ)) • u + ((sm : ℂ) * (sp : ℂ)) • z -
            (((sp : ℂ) * (sm : ℂ)) • z - ((sp : ℂ) * (sp : ℂ)) • u) := by
          push_cast; module
  have hz_eq : z = (sp : ℂ) • x + (sm : ℂ) • y := by
    dsimp only [x, y]
    have hc1 : ((sm ^ 2 + sp ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by linarith : sm ^ 2 + sp ^ 2 = 1)
    rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    calc z = (0 : ℂ) • u + (1 : ℂ) • z := by simp
      _ = (0 : ℂ) • u + ((sm ^ 2 + sp ^ 2 : ℝ) : ℂ) • z := by rw [hc1]
      _ = ((sp : ℂ) * (sm : ℂ)) • u + ((sp : ℂ) * (sp : ℂ)) • z +
            (((sm : ℂ) * (sm : ℂ)) • z - ((sm : ℂ) * (sp : ℂ)) • u) := by
          push_cast; module
  obtain ⟨⟨hBnot, hB2⟩, -, -, -, -, -, horth⟩ :=
    rankOne_realCoeff_mutual_nilpotent hx hy hxy ha_pos hb_nonneg hab
  refine ⟨Matrix.rankOne ℂ x ((a : ℂ) • x + (b : ℂ) • y), hBnot, hB2, ?_⟩
  have hB₀_eq :
      Matrix.rankOne ℂ ((sm : ℂ) • x - (sp : ℂ) • y) ((sp : ℂ) • x + (sm : ℂ) • y) =
        Matrix.rankOne ℂ u z := by
    rw [← hu_eq, ← hz_eq]
  rw [hB₀_eq] at horth
  rw [hA_eq, matMutualStrongNumRadiusOrth_iff]
  rw [matMutualStrongNumRadiusOrth_iff] at horth
  exact ⟨(Matrix.isStrongNumericalRadiusOrthogonal_smul_left_iff hc).mpr horth.2,
    (Matrix.isStrongNumericalRadiusOrthogonal_smul_right_iff hc).mpr horth.1⟩

/-- **Proposition 4.4 (`\label{prop3.2}`, part 1)**: every `A ∈ NI₁` is mutually strong
numerical radius orthogonal to some nonzero `B ∈ NI₂`. -/
theorem prop_3_2_i {A : ComplexMat 2} (hA : A ∈ nonInvertibleMatTwoOne) :
    ∃ B ∈ nonInvertibleMatTwoTwo, B ≠ 0 ∧ matMutualStrongNumRadiusOrth A B := by
  rw [mem_nonInvertibleMatTwoOne_iff] at hA
  obtain ⟨B, hBnot, hB2, hBne, horth⟩ := prop_3_2_one_aux hA.1 hA.2
  exact ⟨B, mem_nonInvertibleMatTwoTwo_iff.mpr ⟨hBnot, hB2⟩, hBne, horth⟩

/-- **Proposition 4.4 (`\label{prop3.2}`, part 2)**: every `A ∈ NI₂` is mutually strong
numerical radius orthogonal to some `B ∈ NI₁`. -/
theorem prop_3_2_ii {A : ComplexMat 2} (hA : A ∈ nonInvertibleMatTwoTwo) :
    ∃ B ∈ nonInvertibleMatTwoOne, matMutualStrongNumRadiusOrth A B := by
  rw [mem_nonInvertibleMatTwoTwo_iff] at hA
  by_cases hAne : A = 0
  · let e₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    have he₀ : ‖e₀‖ = 1 :=
      norm_eq_one_of_sq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀])
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
    let B : ComplexMat 2 := Matrix.rankOne ℂ e₀ e₀
    have hB_sq : B ^ 2 ≠ 0 := by
      rw [sq, Matrix.rankOne_mul_rankOne, inner_self_unit he₀, one_smul]
      exact rankOne_ne_zero_of_unit he₀ he₀
    refine ⟨B, mem_nonInvertibleMatTwoOne_iff.mpr ⟨rankOne_not_isUnit_finTwo he₀_ne, hB_sq⟩, ?_⟩
    rw [hAne, matMutualStrongNumRadiusOrth_iff]
    exact ⟨Matrix.isStrongNumericalRadiusOrthogonal_zero_left B,
      Matrix.isStrongNumericalRadiusOrthogonal_zero_right B⟩
  · obtain ⟨B, hBnot, hB2, horth⟩ := prop_3_2_two_aux hA.2 hAne
    exact ⟨B, mem_nonInvertibleMatTwoOne_iff.mpr ⟨hBnot, hB2⟩, horth⟩

end Prop3_2

end Papers.arxiv_2610_33422
