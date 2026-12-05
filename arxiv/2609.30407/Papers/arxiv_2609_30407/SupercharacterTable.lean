module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Nguyen Duy Tân, Enrique
   Treviño, "Supercharacter theory and applications to Ramanujan sums over a finite Frobenius
   ring", arXiv:2609.30407, https://arxiv.org/abs/2609.30407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30407.SupercharacterBasic

/-!
# Orthogonality, Determinant, and Dual Sums of Abelian Supercharacter Tables

This module develops the matrix orthogonality, determinant formula, and dual-sum reciprocity
properties of the supercharacter table $S = (\sigma_X(K))_{X, K}$ of a finite abelian group $G$:

* Row orthogonality
  $\frac{1}{|G|} \sum_{K} |K| \sigma_X(K) \overline{\sigma_Y(K)} = |X| \delta_{X, Y}$.
* Diagonal rescalings $D = \mathrm{diag}(\sqrt{|K|})$ and
  $L = \frac{1}{\sqrt{|G|}} \mathrm{diag}(|X|^{-1/2})$, unitarity of $U = L S D$, and weighted and
  unweighted column orthogonality of $S$.
* The general determinant identity $|\det(S)|^2 = |G|^m \prod_{i=1}^m \frac{|X_i|}{|K_i|}$ and
  its equicardinal specialization $|\det(S)| = |G|^{m/2}$.
* The dual superclass sums $\Omega_K(X) = \sum_{k \in K} \chi(k)$ ($\chi \in X$) under
  `AddSupercharacterTheory.IsDualConstant` and `AddSupercharacterTheory.IsSymmetric`, including
  reciprocity $\Omega_K(X) / |K| = \sigma_X(K) / |X|$, reality $\Omega_K(X) \in \mathbb{R}$, and
  dual orthogonality relations.

## Main declarations

* `Papers.arxiv_2609_30407.AddSupercharacterTheory.row_orthogonality`: row orthogonality of $S$.
* `Papers.arxiv_2609_30407.AddSupercharacterTheory.rightMultiplier`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.leftMultiplier`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.unitaryTable`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.unitaryTable_mul_conjTranspose`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.conjTranspose_mul_unitaryTable`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.column_orthogonality_weighted`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.column_orthogonality`: diagonal rescalings,
  unitarity of $U = L S D$, and column orthogonality.
* `Papers.arxiv_2609_30407.AddSupercharacterTheory.norm_det_table_sq`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.norm_det_table_of_card_eq`: general
  determinant norm-squared formula and its $|K_i| = |X_i|$ specialization.
* `Papers.arxiv_2609_30407.AddSupercharacterTheory.dualSuperclassSum`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.realDualSuperclassSum`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.dualSuperclassSum_div_card_eq`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.unitaryTable_apply_of_isDualConstant`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.dual_orthogonality_conj`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.conj_dualSuperclassSum_eq_self`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.dual_orthogonality`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.realDual_orthogonality`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.dual_orthogonality_self`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.realDual_orthogonality_self`,
  `Papers.arxiv_2609_30407.AddSupercharacterTheory.sum_card_mul_dualSuperclassSum_sq`: dual
  superclass sums $\Omega_K(X)$, reciprocity, reality, and dual orthogonality.

## Source correspondence

`arXiv:2609.30407v1`, Section 2.1 (, lines 330–373 of
`main_arxiv.tex`):
*  (line 330): `AddSupercharacterTheory.row_orthogonality`.
* Diagonal matrices $D, L$, $(SD)(SD)^*$, and unitary matrix $U = LSD$ (lines 333–342):
  `AddSupercharacterTheory.rightMultiplier`, `AddSupercharacterTheory.leftMultiplier`,
  `AddSupercharacterTheory.unitaryTable`, `AddSupercharacterTheory.unitaryTable_eq_mul`,
  `AddSupercharacterTheory.table_mul_rightMultiplier_mul_conjTranspose`,
  `AddSupercharacterTheory.unitaryTable_mul_conjTranspose`,
  `AddSupercharacterTheory.conjTranspose_mul_unitaryTable`.
*  (line 343):
  `AddSupercharacterTheory.column_orthogonality_weighted`,
  `AddSupercharacterTheory.column_orthogonality`.
*  (lines 348–352):
  `AddSupercharacterTheory.norm_det_table_sq`,
  `AddSupercharacterTheory.norm_det_table_of_card_eq`.
* Reciprocity $\Omega_j(X_i)/|K_j| = \sigma_i(K_j)/|X_i|$ and unitary entry rewrite (lines 354–358):
  `AddSupercharacterTheory.dualSuperclassSum`,
  `AddSupercharacterTheory.dualSuperclassSum_div_card_eq`,
  `AddSupercharacterTheory.card_mul_dualSuperclassSum_eq`,
  `AddSupercharacterTheory.unitaryTable_apply_of_isDualConstant`.
*  (line 360): `AddSupercharacterTheory.dual_orthogonality_conj`.
* Reality of $\Omega_j(X_\ell)$ when $K_i = -K_i$ (line 364):
  `AddSupercharacterTheory.conj_dualSuperclassSum_eq_self`,
  `AddSupercharacterTheory.im_dualSuperclassSum_eq_zero`,
  `AddSupercharacterTheory.realDualSuperclassSum`,
  `AddSupercharacterTheory.ofReal_realDualSuperclassSum`.
*  (line 365):
  `AddSupercharacterTheory.dual_orthogonality`,
  `AddSupercharacterTheory.realDual_orthogonality`.
*  (line 370):
  `AddSupercharacterTheory.dual_orthogonality_self`,
  `AddSupercharacterTheory.realDual_orthogonality_self`,
  `AddSupercharacterTheory.sum_card_mul_dualSuperclassSum_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30407

open scoped Matrix Pointwise

namespace AddSupercharacterTheory

section TableAndDual

variable {G : Type*} [AddCommGroup G] [Finite G]

/-! ### Row orthogonality, diagonal rescalings, unitarity, and column orthogonality -/

/-- **Row orthogonality of the supercharacter table**:
`|G|⁻¹ * ∑ K, |K| * σ_X(K) * conj(σ_Y(K)) = |X| * δ_{X, Y}`. -/
theorem row_orthogonality (𝒯 : AddSupercharacterTheory G)
    [Fintype 𝒯.superclasses] [DecidableEq 𝒯.supercharBlocks]
    (X Y : 𝒯.supercharBlocks) :
    (Nat.card G : ℂ)⁻¹ *
        ∑ K : 𝒯.superclasses,
          (Nat.card K.1 : ℂ) * 𝒯.evalSupercharacter X K *
            starRingEnd ℂ (𝒯.evalSupercharacter Y K) =
      if X = Y then (Nat.card X.1 : ℂ) else 0 := by
  have hinner := 𝒯.addGroupInner_eq_sum_superclasses
    (𝒯.addSupercharacter_mem_superclassFunctions X)
    (𝒯.addSupercharacter_mem_superclassFunctions Y)
  simp only [evalSuperclassFunction_addSupercharacter] at hinner
  rw [← hinner]
  exact 𝒯.addGroupInner_addSupercharacter X Y

/-- The diagonal superclass rescaling matrix `D = diag(√|K|)` on `𝒯.superclasses`. -/
noncomputable def rightMultiplier (𝒯 : AddSupercharacterTheory G)
    [DecidableEq 𝒯.superclasses] :
    Matrix 𝒯.superclasses 𝒯.superclasses ℂ :=
  Matrix.diagonal fun K ↦ (Real.sqrt (Nat.card K.1 : ℝ) : ℂ)

/-- Definitional formula for `AddSupercharacterTheory.rightMultiplier`. -/
theorem rightMultiplier_def (𝒯 : AddSupercharacterTheory G)
    [DecidableEq 𝒯.superclasses] :
    𝒯.rightMultiplier =
      Matrix.diagonal fun K : 𝒯.superclasses ↦ (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) :=
  (rfl)

@[simp]
theorem rightMultiplier_apply_self (𝒯 : AddSupercharacterTheory G)
    [DecidableEq 𝒯.superclasses] (K : 𝒯.superclasses) :
    𝒯.rightMultiplier K K = (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) :=
  Matrix.diagonal_apply_eq _ K

@[simp]
theorem rightMultiplier_apply_of_ne (𝒯 : AddSupercharacterTheory G)
    [DecidableEq 𝒯.superclasses] {K L : 𝒯.superclasses} (h : K ≠ L) :
    𝒯.rightMultiplier K L = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- The diagonal character-block rescaling matrix `L = diag((√|G| * √|X|)⁻¹)` on
`𝒯.supercharBlocks`. -/
noncomputable def leftMultiplier (𝒯 : AddSupercharacterTheory G)
    [DecidableEq 𝒯.supercharBlocks] :
    Matrix 𝒯.supercharBlocks 𝒯.supercharBlocks ℂ :=
  Matrix.diagonal fun X ↦
    ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (Nat.card X.1 : ℝ))⁻¹ : ℂ)

/-- Definitional formula for `AddSupercharacterTheory.leftMultiplier`. -/
theorem leftMultiplier_def (𝒯 : AddSupercharacterTheory G)
    [DecidableEq 𝒯.supercharBlocks] :
    𝒯.leftMultiplier =
      Matrix.diagonal fun X : 𝒯.supercharBlocks ↦
        ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (Nat.card X.1 : ℝ))⁻¹ : ℂ) :=
  (rfl)

@[simp]
theorem leftMultiplier_apply_self (𝒯 : AddSupercharacterTheory G)
    [DecidableEq 𝒯.supercharBlocks] (X : 𝒯.supercharBlocks) :
    𝒯.leftMultiplier X X =
      ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (Nat.card X.1 : ℝ))⁻¹ : ℂ) :=
  Matrix.diagonal_apply_eq _ X

@[simp]
theorem leftMultiplier_apply_of_ne (𝒯 : AddSupercharacterTheory G)
    [DecidableEq 𝒯.supercharBlocks] {X Y : 𝒯.supercharBlocks} (h : X ≠ Y) :
    𝒯.leftMultiplier X Y = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- The **unitary rescaled supercharacter table** `U` with entries
`U_{X, K} = (√|G| * √|X|)⁻¹ * σ_X(K) * √|K|`. -/
noncomputable def unitaryTable (𝒯 : AddSupercharacterTheory G) :
    Matrix 𝒯.supercharBlocks 𝒯.superclasses ℂ :=
  Matrix.of fun X K ↦
    ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (Nat.card X.1 : ℝ))⁻¹ : ℂ) *
      𝒯.evalSupercharacter X K * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ)

/-- Definitional formula for `AddSupercharacterTheory.unitaryTable`. -/
theorem unitaryTable_def (𝒯 : AddSupercharacterTheory G) :
    𝒯.unitaryTable = Matrix.of fun X K ↦
      ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (Nat.card X.1 : ℝ))⁻¹ : ℂ) *
        𝒯.evalSupercharacter X K * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) :=
  (rfl)

@[simp]
theorem unitaryTable_apply (𝒯 : AddSupercharacterTheory G)
    (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) :
    𝒯.unitaryTable X K =
      ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (Nat.card X.1 : ℝ))⁻¹ : ℂ) *
        𝒯.evalSupercharacter X K * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) :=
  (rfl)

/-- Matrix factorization `U = L * S * D` of the unitary supercharacter table. -/
theorem unitaryTable_eq_mul (𝒯 : AddSupercharacterTheory G)
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.supercharBlocks]
    [Fintype 𝒯.superclasses] [DecidableEq 𝒯.superclasses] :
    𝒯.unitaryTable = 𝒯.leftMultiplier * 𝒯.table * 𝒯.rightMultiplier := by
  ext X K
  simp [leftMultiplier, rightMultiplier, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Matrix form of row orthogonality: `(S * D) * (S * D)ᴴ = |G| • diag(|X|)`. -/
theorem table_mul_rightMultiplier_mul_conjTranspose (𝒯 : AddSupercharacterTheory G)
    [Fintype 𝒯.superclasses] [DecidableEq 𝒯.superclasses] [DecidableEq 𝒯.supercharBlocks] :
    (𝒯.table * 𝒯.rightMultiplier) * (𝒯.table * 𝒯.rightMultiplier)ᴴ =
      (Nat.card G : ℂ) • Matrix.diagonal (fun X : 𝒯.supercharBlocks ↦ (Nat.card X.1 : ℂ)) := by
  ext X Y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  have hterm : ∀ K : 𝒯.superclasses,
      (𝒯.table * 𝒯.rightMultiplier) X K * (𝒯.table * 𝒯.rightMultiplier)ᴴ K Y =
        (Nat.card K.1 : ℂ) * 𝒯.evalSupercharacter X K *
          starRingEnd ℂ (𝒯.evalSupercharacter Y K) := fun K ↦ by
    have hsqrtK : (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) =
        (Nat.card K.1 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card K.1))
    simp only [Matrix.conjTranspose_apply, rightMultiplier_def, Matrix.mul_diagonal, table_apply,
      map_mul, Complex.star_def, Complex.conj_ofReal]
    calc
      𝒯.evalSupercharacter X K * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) *
          (starRingEnd ℂ (𝒯.evalSupercharacter Y K) * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ))
        = ((Real.sqrt (Nat.card K.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ)) *
            𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter Y K) := by ring
      _ = (Nat.card K.1 : ℂ) * 𝒯.evalSupercharacter X K *
            starRingEnd ℂ (𝒯.evalSupercharacter Y K) := by rw [hsqrtK]
  simp_rw [hterm]
  have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hrow := 𝒯.row_orthogonality X Y
  calc
    ∑ K : 𝒯.superclasses,
        (Nat.card K.1 : ℂ) * 𝒯.evalSupercharacter X K *
          starRingEnd ℂ (𝒯.evalSupercharacter Y K)
      = (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ *
          ∑ K : 𝒯.superclasses,
            (Nat.card K.1 : ℂ) * 𝒯.evalSupercharacter X K *
              starRingEnd ℂ (𝒯.evalSupercharacter Y K)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hGne, one_mul]
    _ = (Nat.card G : ℂ) * if X = Y then (Nat.card X.1 : ℂ) else 0 := by rw [hrow]

/-- **Right unitarity of `unitaryTable`**: `U * Uᴴ = 1`. -/
theorem unitaryTable_mul_conjTranspose (𝒯 : AddSupercharacterTheory G)
    [Fintype 𝒯.superclasses] [DecidableEq 𝒯.supercharBlocks] :
    𝒯.unitaryTable * 𝒯.unitaryTableᴴ = 1 := by
  ext X Y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsqrtG : (Real.sqrt (Nat.card G : ℝ) : ℂ) * (Real.sqrt (Nat.card G : ℝ) : ℂ) =
      (Nat.card G : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card G))
  have hterm : ∀ K : 𝒯.superclasses,
      𝒯.unitaryTable X K * 𝒯.unitaryTableᴴ K Y =
        ((Real.sqrt (Nat.card X.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card Y.1 : ℝ) : ℂ))⁻¹ *
          ((Nat.card G : ℂ)⁻¹ *
            ((Nat.card K.1 : ℂ) * 𝒯.evalSupercharacter X K *
              starRingEnd ℂ (𝒯.evalSupercharacter Y K))) := fun K ↦ by
    have hsqrtK : (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) =
        (Nat.card K.1 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card K.1))
    simp only [Matrix.conjTranspose_apply, unitaryTable_apply, star_mul', Complex.star_def,
      map_inv₀, map_mul, Complex.conj_ofReal]
    rw [← hsqrtG, ← hsqrtK, mul_inv, mul_inv, mul_inv, mul_inv]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [𝒯.row_orthogonality X Y]
  by_cases hXY : X = Y
  · subst hXY
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hsq : (Real.sqrt (Nat.card X.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card X.1 : ℝ) : ℂ) =
        (Nat.card X.1 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card X.1))
    rw [hsq]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (𝒯.card_supercharBlock_pos X.2).ne')
  · rw [ite_eq_right hXY, ite_eq_right hXY, mul_zero]

/-- **Left unitarity of `unitaryTable`**: `Uᴴ * U = 1`. -/
theorem conjTranspose_mul_unitaryTable (𝒯 : AddSupercharacterTheory G)
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.superclasses] :
    𝒯.unitaryTableᴴ * 𝒯.unitaryTable = 1 := by
  classical
  let _ : Fintype 𝒯.superclasses := Fintype.ofFinite 𝒯.superclasses
  exact (Matrix.mul_eq_one_comm_of_equiv
    𝒯.nonempty_equiv_supercharBlocks_superclasses.some).mp
    𝒯.unitaryTable_mul_conjTranspose

/-- **Weighted column orthogonality of the supercharacter table**:
`(√(|K| * |L|) / |G|) * ∑ X, σ_X(K) * conj(σ_X(L)) / |X| = δ_{K, L}`. -/
theorem column_orthogonality_weighted (𝒯 : AddSupercharacterTheory G)
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.superclasses]
    (K L : 𝒯.superclasses) :
    (((Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card L.1 : ℝ)) / (Nat.card G : ℝ)) : ℝ) : ℂ) *
        ∑ X : 𝒯.supercharBlocks,
          𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X L) /
            (Nat.card X.1 : ℂ) =
      if K = L then 1 else 0 := by
  have hLK := congrFun (congrFun 𝒯.conjTranspose_mul_unitaryTable L) K
  rw [Matrix.mul_apply, Matrix.one_apply] at hLK
  have hsqrtG : (Real.sqrt (Nat.card G : ℝ) : ℂ) * (Real.sqrt (Nat.card G : ℝ) : ℂ) =
      (Nat.card G : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card G))
  have hsqrtKL : Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card L.1 : ℝ)) =
      Real.sqrt (Nat.card K.1 : ℝ) * Real.sqrt (Nat.card L.1 : ℝ) :=
    Real.sqrt_mul (Nat.cast_nonneg _) _
  have hterm : ∀ X : 𝒯.supercharBlocks,
      𝒯.unitaryTableᴴ L X * 𝒯.unitaryTable X K =
        (((Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card L.1 : ℝ)) /
            (Nat.card G : ℝ)) : ℝ) : ℂ) *
          (𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X L) /
            (Nat.card X.1 : ℂ)) := fun X ↦ by
    have hsqX : (Real.sqrt (Nat.card X.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card X.1 : ℝ) : ℂ) =
        (Nat.card X.1 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card X.1))
    rw [hsqrtKL]
    simp only [Matrix.conjTranspose_apply, unitaryTable_apply, star_mul', Complex.star_def,
      map_inv₀, map_mul, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hsqrtG, ← hsqX, mul_inv, mul_inv, mul_inv]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hLK
  simpa [eq_comm] using hLK

/-- **Unweighted column orthogonality of the supercharacter table**:
`∑ X, σ_X(K) * conj(σ_X(L)) / |X| = δ_{K, L} * |G| / |K|`. -/
theorem column_orthogonality (𝒯 : AddSupercharacterTheory G)
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.superclasses]
    (K L : 𝒯.superclasses) :
    ∑ X : 𝒯.supercharBlocks,
        𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X L) /
          (Nat.card X.1 : ℂ) =
      if K = L then (Nat.card G : ℂ) / (Nat.card K.1 : ℂ) else 0 := by
  have hw := 𝒯.column_orthogonality_weighted K L
  have hKLpos : (0 : ℝ) < Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card L.1 : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (𝒯.card_superclass_pos K.2))
      (Nat.cast_pos.mpr (𝒯.card_superclass_pos L.2)))
  have hGpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hcne :
      (((Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card L.1 : ℝ)) /
        (Nat.card G : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos hKLpos hGpos).ne'
  by_cases hKL : K = L
  · subst hKL
    rw [ite_eq_left rfl] at hw ⊢
    have hsqK : Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card K.1 : ℝ)) =
        (Nat.card K.1 : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)
    rw [hsqK, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast] at hw
    have hKcast : (Nat.card K.1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (𝒯.card_superclass_pos K.2).ne'
    have hGcast : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    calc
      ∑ X : 𝒯.supercharBlocks,
          𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X K) /
            (Nat.card X.1 : ℂ)
        = ((Nat.card G : ℂ) / (Nat.card K.1 : ℂ)) *
            (((Nat.card K.1 : ℂ) / (Nat.card G : ℂ)) *
              ∑ X : 𝒯.supercharBlocks,
                𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X K) /
                  (Nat.card X.1 : ℂ)) := by
          field_simp [hKcast, hGcast]
      _ = (Nat.card G : ℂ) / (Nat.card K.1 : ℂ) := by rw [hw, mul_one]
  · rw [ite_eq_right hKL] at hw ⊢
    exact (mul_eq_zero.mp hw).resolve_left hcne

/-! ### Determinant of the supercharacter table -/

/-- **General determinant formula for the supercharacter table**: for any finite index type `ι`
and bijections `eX : ι ≃ 𝒯.supercharBlocks` and `eK : ι ≃ 𝒯.superclasses`,
`‖det(S.submatrix eX eK)‖ ^ 2 = |G| ^ |ι| * ∏ i, |X_{eX i}| / |K_{eK i}|`. -/
theorem norm_det_table_sq (𝒯 : AddSupercharacterTheory G)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eX : ι ≃ 𝒯.supercharBlocks) (eK : ι ≃ 𝒯.superclasses) :
    ‖(𝒯.table.submatrix eX eK).det‖ ^ 2 =
      (Nat.card G : ℝ) ^ Fintype.card ι *
        ∏ i : ι, (Nat.card (eX i).1 : ℝ) / (Nat.card (eK i).1 : ℝ) := by
  classical
  let _ : Fintype 𝒯.supercharBlocks := Fintype.ofFinite 𝒯.supercharBlocks
  let _ : Fintype 𝒯.superclasses := Fintype.ofFinite 𝒯.superclasses
  let U₀ : Matrix ι ι ℂ := 𝒯.unitaryTable.submatrix eX eK
  let S₀ : Matrix ι ι ℂ := 𝒯.table.submatrix eX eK
  let L₀ : Matrix ι ι ℂ :=
    Matrix.diagonal fun i : ι ↦
      ((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (Nat.card (eX i).1 : ℝ))⁻¹ : ℂ)
  let D₀ : Matrix ι ι ℂ :=
    Matrix.diagonal fun i : ι ↦ (Real.sqrt (Nat.card (eK i).1 : ℝ) : ℂ)
  have hU₀_unit : U₀ * U₀ᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hij := congrFun (congrFun 𝒯.unitaryTable_mul_conjTranspose (eX i)) (eX j)
    rw [Matrix.mul_apply, Matrix.one_apply] at hij
    have hrhs : (if eX i = eX j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · simp [h, eX.injective.ne h]
    rw [hrhs] at hij
    rw [← hij]
    exact Fintype.sum_equiv eK _ _ fun k ↦ rfl
  have hU₀_norm_sq : ‖U₀.det‖ ^ 2 = 1 := by
    have hdet := congrArg Matrix.det hU₀_unit
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def,
      Complex.mul_conj, ← Complex.ofReal_one] at hdet
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective hdet
  have hU₀_eq : U₀ = L₀ * S₀ * D₀ := by
    ext i j
    simp [U₀, S₀, L₀, D₀, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hdet_rel : ‖U₀.det‖ ^ 2 = ‖L₀.det‖ ^ 2 * ‖S₀.det‖ ^ 2 * ‖D₀.det‖ ^ 2 := by
    rw [hU₀_eq, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul]
    ring
  have hL₀_sq : ‖L₀.det‖ ^ 2 =
      ((Nat.card G : ℝ) ^ Fintype.card ι * ∏ i : ι, (Nat.card (eX i).1 : ℝ))⁻¹ := by
    rw [Matrix.det_diagonal, norm_prod, ← Finset.prod_pow]
    have hterm : ∀ i : ι,
        ‖((Real.sqrt (Nat.card G : ℝ) * Real.sqrt (Nat.card (eX i).1 : ℝ))⁻¹ : ℂ)‖ ^ 2 =
          ((Nat.card G : ℝ) * (Nat.card (eX i).1 : ℝ))⁻¹ := fun i ↦ by
      rw [norm_inv, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, inv_pow, mul_pow, sq_abs, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    simp_rw [hterm]
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hD₀_sq : ‖D₀.det‖ ^ 2 = ∏ i : ι, (Nat.card (eK i).1 : ℝ) := by
    rw [Matrix.det_diagonal, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hU₀_norm_sq, hL₀_sq, hD₀_sq] at hdet_rel
  have hGpos : (0 : ℝ) < (Nat.card G : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  have hXpos : (0 : ℝ) < ∏ i : ι, (Nat.card (eX i).1 : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (𝒯.card_supercharBlock_pos (eX i).2)
  have hKpos : (0 : ℝ) < ∏ i : ι, (Nat.card (eK i).1 : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (𝒯.card_superclass_pos (eK i).2)
  rw [Finset.prod_div_distrib]
  have hGne : (Nat.card G : ℝ) ^ Fintype.card ι ≠ 0 := hGpos.ne'
  have hXne : (∏ i : ι, (Nat.card (eX i).1 : ℝ)) ≠ 0 := hXpos.ne'
  have hKne : (∏ i : ι, (Nat.card (eK i).1 : ℝ)) ≠ 0 := hKpos.ne'
  calc
    ‖S₀.det‖ ^ 2
      = 1 * ((Nat.card G : ℝ) ^ Fintype.card ι *
          (∏ i : ι, (Nat.card (eX i).1 : ℝ)) / (∏ i : ι, (Nat.card (eK i).1 : ℝ))) *
          ((((Nat.card G : ℝ) ^ Fintype.card ι * ∏ i : ι, (Nat.card (eX i).1 : ℝ))⁻¹ *
            ‖S₀.det‖ ^ 2 * ∏ i : ι, (Nat.card (eK i).1 : ℝ)) / 1) := by
        field_simp [hGne, hXne, hKne]
    _ = (Nat.card G : ℝ) ^ Fintype.card ι *
          ((∏ i : ι, (Nat.card (eX i).1 : ℝ)) / ∏ i : ι, (Nat.card (eK i).1 : ℝ)) := by
        rw [← hdet_rel]
        ring

/-- **Equicardinal determinant formula**: if `|K_i| = |X_i|` for every index `i : ι`, then
`‖det(S.submatrix eX eK)‖ = |G| ^ (|ι| / 2)`. -/
theorem norm_det_table_of_card_eq (𝒯 : AddSupercharacterTheory G)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eX : ι ≃ 𝒯.supercharBlocks) (eK : ι ≃ 𝒯.superclasses)
    (hcard : ∀ i : ι, Nat.card (eK i).1 = Nat.card (eX i).1) :
    ‖(𝒯.table.submatrix eX eK).det‖ =
      (Nat.card G : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := by
  have hsq := 𝒯.norm_det_table_sq eX eK
  have hprod : (∏ i : ι, (Nat.card (eX i).1 : ℝ) / (Nat.card (eK i).1 : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hcard i]
    exact div_self (Nat.cast_ne_zero.mpr (𝒯.card_supercharBlock_pos (eX i).2).ne')
  rw [hprod, mul_one] at hsq
  have hGnn : (0 : ℝ) ≤ (Nat.card G : ℝ) := Nat.cast_nonneg _
  have hrpow_sq : ((Nat.card G : ℝ) ^ ((Fintype.card ι : ℝ) / 2)) ^ 2 =
      (Nat.card G : ℝ) ^ Fintype.card ι := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hGnn]
    norm_num
  rw [← hrpow_sq] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hGnn _)).mp hsq

/-! ### Dual superclass sums `Ω_K(X)`, reciprocity, reality, and dual orthogonality -/

/-- The **dual superclass sum** `Ω_K(X) = ∑ k ∈ K, χ(k)` for the canonical representative `χ ∈ X`,
which is independent of the choice of `χ ∈ X` whenever `𝒯.IsDualConstant` holds. -/
noncomputable def dualSuperclassSum (𝒯 : AddSupercharacterTheory G)
    (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks) : ℂ :=
  ∑ k ∈ (Set.toFinite K.1).toFinset, (𝒯.nonempty_of_mem_supercharBlocks X.2).some k

/-- Definitional formula for `AddSupercharacterTheory.dualSuperclassSum`. -/
theorem dualSuperclassSum_def (𝒯 : AddSupercharacterTheory G)
    (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks) :
    𝒯.dualSuperclassSum K X =
      ∑ k ∈ (Set.toFinite K.1).toFinset, (𝒯.nonempty_of_mem_supercharBlocks X.2).some k :=
  (rfl)

/-- Under `𝒯.IsDualConstant`, `𝒯.dualSuperclassSum K X` equals `∑ k ∈ K, χ(k)` for every
`χ ∈ X`. -/
theorem dualSuperclassSum_eq_of_mem {𝒯 : AddSupercharacterTheory G}
    (hDC : 𝒯.IsDualConstant) (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks)
    {χ : AddChar G ℂ} (hχ : χ ∈ X.1) :
    𝒯.dualSuperclassSum K X = ∑ k ∈ (Set.toFinite K.1).toFinset, χ k :=
  (𝒯.isDualConstant_iff.mp hDC) X.1 X.2 K.1 K.2 _
    (𝒯.nonempty_of_mem_supercharBlocks X.2).some_mem χ hχ

/-- Variant of `dualSuperclassSum_eq_of_mem` using an arbitrary `Fintype` instance on `K.1`. -/
theorem dualSuperclassSum_eq_sum_of_mem {𝒯 : AddSupercharacterTheory G}
    (hDC : 𝒯.IsDualConstant) (K : 𝒯.superclasses) [Fintype K.1] (X : 𝒯.supercharBlocks)
    {χ : AddChar G ℂ} (hχ : χ ∈ X.1) :
    𝒯.dualSuperclassSum K X = ∑ k ∈ K.1.toFinset, χ k := by
  rw [𝒯.dualSuperclassSum_eq_of_mem hDC K X hχ]
  exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

/-- Double-sum reciprocity identity `|X| * Ω_K(X) = |K| * σ_X(K)` under `𝒯.IsDualConstant`. -/
theorem card_mul_dualSuperclassSum_eq {𝒯 : AddSupercharacterTheory G}
    (hDC : 𝒯.IsDualConstant) (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks) :
    (Nat.card X.1 : ℂ) * 𝒯.dualSuperclassSum K X =
      (Nat.card K.1 : ℂ) * 𝒯.evalSupercharacter X K := by
  classical
  let _ : Fintype X.1 := Fintype.ofFinite X.1
  let _ : Fintype K.1 := Fintype.ofFinite K.1
  have h1 : ∑ χ ∈ (Set.toFinite X.1).toFinset, ∑ k ∈ (Set.toFinite K.1).toFinset, χ k =
      (Nat.card X.1 : ℂ) * 𝒯.dualSuperclassSum K X := by
    calc
      ∑ χ ∈ (Set.toFinite X.1).toFinset, ∑ k ∈ (Set.toFinite K.1).toFinset, χ k
        = ∑ _χ ∈ (Set.toFinite X.1).toFinset, 𝒯.dualSuperclassSum K X :=
          Finset.sum_congr rfl fun χ hχ ↦
            (𝒯.dualSuperclassSum_eq_of_mem hDC K X ((Set.Finite.mem_toFinset _).mp hχ)).symm
      _ = ((Set.toFinite X.1).toFinset.card : ℂ) * 𝒯.dualSuperclassSum K X := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.card X.1 : ℂ) * 𝒯.dualSuperclassSum K X := by
          congr 2
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
          exact congrArg Finset.card (by ext χ; simp)
  have h2 : ∑ k ∈ (Set.toFinite K.1).toFinset, ∑ χ ∈ (Set.toFinite X.1).toFinset, χ k =
      (Nat.card K.1 : ℂ) * 𝒯.evalSupercharacter X K := by
    calc
      ∑ k ∈ (Set.toFinite K.1).toFinset, ∑ χ ∈ (Set.toFinite X.1).toFinset, χ k
        = ∑ _k ∈ (Set.toFinite K.1).toFinset, 𝒯.evalSupercharacter X K :=
          Finset.sum_congr rfl fun k hk ↦
            ((𝒯.evalSupercharacter_eq_of_mem X K ((Set.Finite.mem_toFinset _).mp hk)).trans
              (addSupercharacter_eq_sum X.1 k)).symm
      _ = ((Set.toFinite K.1).toFinset.card : ℂ) * 𝒯.evalSupercharacter X K := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.card K.1 : ℂ) * 𝒯.evalSupercharacter X K := by
          congr 2
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
          exact congrArg Finset.card (by ext k; simp)
  rw [← h1, ← h2, Finset.sum_comm]

/-- **Reciprocity between dual superclass sums and block supercharacters**: under
`𝒯.IsDualConstant`, `Ω_K(X) / |K| = σ_X(K) / |X|`. -/
theorem dualSuperclassSum_div_card_eq {𝒯 : AddSupercharacterTheory G}
    (hDC : 𝒯.IsDualConstant) (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks) :
    𝒯.dualSuperclassSum K X / (Nat.card K.1 : ℂ) =
      𝒯.evalSupercharacter X K / (Nat.card X.1 : ℂ) := by
  have hKne : (Nat.card K.1 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (𝒯.card_superclass_pos K.2).ne'
  have hXne : (Nat.card X.1 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (𝒯.card_supercharBlock_pos X.2).ne'
  rw [div_eq_div_iff hKne hXne]
  simpa [mul_comm] using 𝒯.card_mul_dualSuperclassSum_eq hDC K X

/-- Under `𝒯.IsDualConstant`, the unitary supercharacter table has entries
`U_{X, K} = (√|G|)⁻¹ * (Ω_K(X) * √|X| / √|K|)`. -/
theorem unitaryTable_apply_of_isDualConstant {𝒯 : AddSupercharacterTheory G}
    (hDC : 𝒯.IsDualConstant) (X : 𝒯.supercharBlocks) (K : 𝒯.superclasses) :
    𝒯.unitaryTable X K =
      ((Real.sqrt (Nat.card G : ℝ))⁻¹ : ℂ) *
        (𝒯.dualSuperclassSum K X * (Real.sqrt (Nat.card X.1 : ℝ) : ℂ) /
          (Real.sqrt (Nat.card K.1 : ℝ) : ℂ)) := by
  have hXpos : (0 : ℝ) < Real.sqrt (Nat.card X.1 : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (𝒯.card_supercharBlock_pos X.2))
  have hKpos : (0 : ℝ) < Real.sqrt (Nat.card K.1 : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (𝒯.card_superclass_pos K.2))
  have hXne : (Real.sqrt (Nat.card X.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXpos.ne'
  have hKne : (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hKpos.ne'
  have hsqX : (Real.sqrt (Nat.card X.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card X.1 : ℝ) : ℂ) =
      (Nat.card X.1 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card X.1))
  have hsqK : (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) =
      (Nat.card K.1 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card K.1))
  have hrec := 𝒯.card_mul_dualSuperclassSum_eq hDC K X
  rw [← hsqX, ← hsqK] at hrec
  rw [unitaryTable_apply, mul_inv]
  field_simp [hXne, hKne]
  linear_combination -(Real.sqrt (Nat.card G : ℝ) : ℂ)⁻¹ * hrec

/-- **Hermitian orthogonality of dual superclass sums**: under `𝒯.IsDualConstant`,
`(|G| * √(|K| * |L|))⁻¹ * ∑ X, |X| * Ω_K(X) * conj(Ω_L(X)) = δ_{K, L}`. -/
theorem dual_orthogonality_conj {𝒯 : AddSupercharacterTheory G}
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.superclasses]
    (hDC : 𝒯.IsDualConstant) (K L : 𝒯.superclasses) :
    ((((Nat.card G : ℝ) * Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card L.1 : ℝ)))⁻¹ : ℝ) : ℂ) *
        ∑ X : 𝒯.supercharBlocks,
          (Nat.card X.1 : ℂ) * 𝒯.dualSuperclassSum K X *
            starRingEnd ℂ (𝒯.dualSuperclassSum L X) =
      if K = L then 1 else 0 := by
  have hw := 𝒯.column_orthogonality_weighted K L
  rw [← hw]
  have hsqrtKL : Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card L.1 : ℝ)) =
      Real.sqrt (Nat.card K.1 : ℝ) * Real.sqrt (Nat.card L.1 : ℝ) :=
    Real.sqrt_mul (Nat.cast_nonneg _) _
  have hsqK : (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) =
      (Nat.card K.1 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card K.1))
  have hsqL : (Real.sqrt (Nat.card L.1 : ℝ) : ℂ) * (Real.sqrt (Nat.card L.1 : ℝ) : ℂ) =
      (Nat.card L.1 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card L.1))
  have hKne : (Real.sqrt (Nat.card K.1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (𝒯.card_superclass_pos K.2))).ne'
  have hLne : (Real.sqrt (Nat.card L.1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (𝒯.card_superclass_pos L.2))).ne'
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have hXne : (Nat.card X.1 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (𝒯.card_supercharBlock_pos X.2).ne'
  have hσK : 𝒯.evalSupercharacter X K / (Nat.card X.1 : ℂ) =
      𝒯.dualSuperclassSum K X / (Nat.card K.1 : ℂ) :=
    (𝒯.dualSuperclassSum_div_card_eq hDC K X).symm
  have hσL : 𝒯.evalSupercharacter X L / (Nat.card X.1 : ℂ) =
      𝒯.dualSuperclassSum L X / (Nat.card L.1 : ℂ) :=
    (𝒯.dualSuperclassSum_div_card_eq hDC L X).symm
  have hrewrite :
      𝒯.evalSupercharacter X K * starRingEnd ℂ (𝒯.evalSupercharacter X L) / (Nat.card X.1 : ℂ) =
        (Nat.card X.1 : ℂ) * (𝒯.evalSupercharacter X K / (Nat.card X.1 : ℂ)) *
          starRingEnd ℂ (𝒯.evalSupercharacter X L / (Nat.card X.1 : ℂ)) := by
    rw [map_div₀, Complex.conj_natCast]
    field_simp [hXne]
  rw [hrewrite, hσK, hσL, map_div₀, Complex.conj_natCast, hsqrtKL, ← hsqK, ← hsqL]
  simp only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [hKne, hLne]

/-- **Reality of dual superclass sums under symmetry**: if `𝒯.IsSymmetric` (`-K = K`), then
`conj(Ω_K(X)) = Ω_K(X)`. -/
theorem conj_dualSuperclassSum_eq_self {𝒯 : AddSupercharacterTheory G}
    (hSymm : 𝒯.IsSymmetric) (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks) :
    starRingEnd ℂ (𝒯.dualSuperclassSum K X) = 𝒯.dualSuperclassSum K X := by
  classical
  rw [dualSuperclassSum_def, map_sum]
  let χ := (𝒯.nonempty_of_mem_supercharBlocks X.2).some
  refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
  · intro k hk
    exact (Set.Finite.mem_toFinset _).mpr
      ((𝒯.isSymmetric_iff.mp hSymm) K.1 K.2 k ((Set.Finite.mem_toFinset _).mp hk))
  · intro k₁ _ k₂ _ hneg
    exact neg_inj.mp hneg
  · intro k hk
    exact ⟨-k, (Set.Finite.mem_toFinset _).mpr
      ((𝒯.isSymmetric_iff.mp hSymm) K.1 K.2 k ((Set.Finite.mem_toFinset _).mp hk)), neg_neg k⟩
  · intro k _
    exact (AddChar.map_neg_eq_conj χ k).symm

/-- If `𝒯.IsSymmetric`, the imaginary part of `𝒯.dualSuperclassSum K X` vanishes. -/
theorem im_dualSuperclassSum_eq_zero {𝒯 : AddSupercharacterTheory G}
    (hSymm : 𝒯.IsSymmetric) (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks) :
    (𝒯.dualSuperclassSum K X).im = 0 :=
  Complex.conj_eq_iff_im.mp (𝒯.conj_dualSuperclassSum_eq_self hSymm K X)

/-- The real-valued dual superclass sum `re(Ω_K(X))`, equal to `Ω_K(X)` as a complex number
whenever `𝒯.IsSymmetric` holds. -/
noncomputable def realDualSuperclassSum (𝒯 : AddSupercharacterTheory G)
    (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks) : ℝ :=
  (𝒯.dualSuperclassSum K X).re

/-- Definitional formula for `AddSupercharacterTheory.realDualSuperclassSum`. -/
theorem realDualSuperclassSum_def (𝒯 : AddSupercharacterTheory G)
    (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks) :
    𝒯.realDualSuperclassSum K X = (𝒯.dualSuperclassSum K X).re :=
  (rfl)

/-- Under `𝒯.IsSymmetric`, coercing `𝒯.realDualSuperclassSum K X : ℝ` to `ℂ` recovers
`𝒯.dualSuperclassSum K X`. -/
theorem ofReal_realDualSuperclassSum {𝒯 : AddSupercharacterTheory G}
    (hSymm : 𝒯.IsSymmetric) (K : 𝒯.superclasses) (X : 𝒯.supercharBlocks) :
    (𝒯.realDualSuperclassSum K X : ℂ) = 𝒯.dualSuperclassSum K X :=
  Complex.conj_eq_iff_re.mp (𝒯.conj_dualSuperclassSum_eq_self hSymm K X)

/-- **Orthogonality of dual superclass sums under symmetry (complex form)**: under
`𝒯.IsDualConstant` and `𝒯.IsSymmetric`,
`(|G| * √(|K| * |L|))⁻¹ * ∑ X, |X| * Ω_K(X) * Ω_L(X) = δ_{K, L}`. -/
theorem dual_orthogonality {𝒯 : AddSupercharacterTheory G}
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.superclasses]
    (hDC : 𝒯.IsDualConstant) (hSymm : 𝒯.IsSymmetric) (K L : 𝒯.superclasses) :
    ((((Nat.card G : ℝ) * Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card L.1 : ℝ)))⁻¹ : ℝ) : ℂ) *
        ∑ X : 𝒯.supercharBlocks,
          (Nat.card X.1 : ℂ) * 𝒯.dualSuperclassSum K X * 𝒯.dualSuperclassSum L X =
      if K = L then 1 else 0 := by
  have h := 𝒯.dual_orthogonality_conj hDC K L
  simp_rw [𝒯.conj_dualSuperclassSum_eq_self hSymm L] at h
  exact h

/-- **Orthogonality of dual superclass sums under symmetry (real form)**: under
`𝒯.IsDualConstant` and `𝒯.IsSymmetric`,
`(|G| * √(|K| * |L|))⁻¹ * ∑ X, |X| * Ω_K(X) * Ω_L(X) = δ_{K, L}` in `ℝ`. -/
theorem realDual_orthogonality {𝒯 : AddSupercharacterTheory G}
    [Fintype 𝒯.supercharBlocks] [DecidableEq 𝒯.superclasses]
    (hDC : 𝒯.IsDualConstant) (hSymm : 𝒯.IsSymmetric) (K L : 𝒯.superclasses) :
    ((Nat.card G : ℝ) * Real.sqrt ((Nat.card K.1 : ℝ) * (Nat.card L.1 : ℝ)))⁻¹ *
        ∑ X : 𝒯.supercharBlocks,
          (Nat.card X.1 : ℝ) * 𝒯.realDualSuperclassSum K X * 𝒯.realDualSuperclassSum L X =
      if K = L then 1 else 0 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [𝒯.ofReal_realDualSuperclassSum hSymm]
  have h := 𝒯.dual_orthogonality hDC hSymm K L
  split_ifs at h ⊢ <;> simpa using h

/-- **Self-orthogonality of dual superclass sums under symmetry (complex form)**: under
`𝒯.IsDualConstant` and `𝒯.IsSymmetric`,
`(|K| * |G|)⁻¹ * ∑ X, |X| * Ω_K(X) ^ 2 = 1`. -/
theorem dual_orthogonality_self {𝒯 : AddSupercharacterTheory G}
    [Fintype 𝒯.supercharBlocks]
    (hDC : 𝒯.IsDualConstant) (hSymm : 𝒯.IsSymmetric) (K : 𝒯.superclasses) :
    (((Nat.card K.1 : ℂ) * (Nat.card G : ℂ))⁻¹) *
        ∑ X : 𝒯.supercharBlocks,
          (Nat.card X.1 : ℂ) * 𝒯.dualSuperclassSum K X ^ 2 = 1 := by
  classical
  have h := 𝒯.dual_orthogonality hDC hSymm K K
  rw [ite_eq_left rfl, Real.sqrt_mul_self (Nat.cast_nonneg _), mul_comm (Nat.card G : ℝ)] at h
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast] at h
  simpa [sq, mul_assoc] using h

/-- **Self-orthogonality of dual superclass sums under symmetry (real form)**: under
`𝒯.IsDualConstant` and `𝒯.IsSymmetric`,
`(|K| * |G|)⁻¹ * ∑ X, |X| * Ω_K(X) ^ 2 = 1` in `ℝ`. -/
theorem realDual_orthogonality_self {𝒯 : AddSupercharacterTheory G}
    [Fintype 𝒯.supercharBlocks]
    (hDC : 𝒯.IsDualConstant) (hSymm : 𝒯.IsSymmetric) (K : 𝒯.superclasses) :
    ((Nat.card K.1 : ℝ) * (Nat.card G : ℝ))⁻¹ *
        ∑ X : 𝒯.supercharBlocks,
          (Nat.card X.1 : ℝ) * 𝒯.realDualSuperclassSum K X ^ 2 = 1 := by
  classical
  have h := 𝒯.realDual_orthogonality hDC hSymm K K
  rw [ite_eq_left rfl, Real.sqrt_mul_self (Nat.cast_nonneg _), mul_comm (Nat.card G : ℝ)] at h
  simpa [sq, mul_assoc] using h

/-- **Cleared-denominator self-orthogonality of dual superclass sums**: under `𝒯.IsDualConstant`
and `𝒯.IsSymmetric`, `∑ X, |X| * Ω_K(X) ^ 2 = |K| * |G|`. -/
theorem sum_card_mul_dualSuperclassSum_sq {𝒯 : AddSupercharacterTheory G}
    [Fintype 𝒯.supercharBlocks]
    (hDC : 𝒯.IsDualConstant) (hSymm : 𝒯.IsSymmetric) (K : 𝒯.superclasses) :
    ∑ X : 𝒯.supercharBlocks, (Nat.card X.1 : ℂ) * 𝒯.dualSuperclassSum K X ^ 2 =
      (Nat.card K.1 : ℂ) * (Nat.card G : ℂ) := by
  have h := 𝒯.dual_orthogonality_self hDC hSymm K
  have hKne : (Nat.card K.1 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (𝒯.card_superclass_pos K.2).ne'
  have hGne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hKGne : (Nat.card K.1 : ℂ) * (Nat.card G : ℂ) ≠ 0 := mul_ne_zero hKne hGne
  calc
    ∑ X : 𝒯.supercharBlocks, (Nat.card X.1 : ℂ) * 𝒯.dualSuperclassSum K X ^ 2
      = ((Nat.card K.1 : ℂ) * (Nat.card G : ℂ)) *
          ((((Nat.card K.1 : ℂ) * (Nat.card G : ℂ))⁻¹) *
            ∑ X : 𝒯.supercharBlocks, (Nat.card X.1 : ℂ) * 𝒯.dualSuperclassSum K X ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hKGne, one_mul]
    _ = (Nat.card K.1 : ℂ) * (Nat.card G : ℂ) := by rw [h, mul_one]

/-- **Cleared-denominator real self-orthogonality of dual superclass sums**: under
`𝒯.IsDualConstant` and `𝒯.IsSymmetric`, `∑ X, |X| * Ω_K(X) ^ 2 = |K| * |G|` in `ℝ`. -/
theorem sum_card_mul_realDualSuperclassSum_sq {𝒯 : AddSupercharacterTheory G}
    [Fintype 𝒯.supercharBlocks]
    (hDC : 𝒯.IsDualConstant) (hSymm : 𝒯.IsSymmetric) (K : 𝒯.superclasses) :
    ∑ X : 𝒯.supercharBlocks, (Nat.card X.1 : ℝ) * 𝒯.realDualSuperclassSum K X ^ 2 =
      (Nat.card K.1 : ℝ) * (Nat.card G : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [𝒯.ofReal_realDualSuperclassSum hSymm]
  exact 𝒯.sum_card_mul_dualSuperclassSum_sq hDC hSymm K

end TableAndDual

end AddSupercharacterTheory

end Papers.arxiv_2609_30407
