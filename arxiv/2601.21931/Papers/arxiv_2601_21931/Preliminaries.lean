module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Ignacio Echave-Sustaeta
   Rodríguez, Frank Röttger, "Extremal conditional independence for Hüsler-Reiss distributions
   via modular functions", arXiv:2601.21931, https://arxiv.org/abs/2601.21931. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21931.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density
import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Section 2 Preliminaries: Precision Matrices, Conditional Densities, and Extremal CI

This module formalizes the structural results of Section 2 and
Proposition 4.1 of Devriendt, Echave-Sustaeta Rodríguez, and
Röttger, *Extremal conditional independence for Hüsler–Reiss distributions via modular functions*
(`arXiv:2601.21931v1`):

1. **Positive definiteness of proper principal submatrices of $\Theta$ and Eq. (4)**:
   `posDef_precisionMatrix_submatrix`, `precisionMatrix_submatrix_ne_eq_inv_sigmaK`,
   `det_precisionMatrix_submatrix_ne`, and `hrExponentDensity_eq_precisionMatrix`.
2. **Block Schur complement, conditional Gaussian densities, and Kron reduction**:
   `unionSplitEquiv`, `cayleyMenger_marginalVariogram_union_submatrix`, `isSymm_condCovMatrix`,
   `inv_condCovMatrix_eq_marginalPrecision_submatrix`, `posDef_condCovMatrix`,
   `det_condCovMatrix`, `hrConditionalDensity_eq_gaussian`,
   `hrConditionalDensity_eq_multivariateGaussianPDFReal`, and Kron reduction
   (`marginalPrecision_eq_schur`, `marginalCurvature_eq_schur`, `marginalSigmaSq_eq_schur`).
3. **Parametric characterization of extremal conditional independence**:
   `extremalCondIndep_iff_marginalPrecision_offDiag_eq_zero`,
   `extremalCondIndep_iff_condCovMatrix_offDiag_eq_zero`, and `extremalCondIndep_iff_marginal`.
4. **Lemma 2.1 and pairwise specialization**:
   `lemma_appendixCEGR_tfae` and `extremalCondIndep_pair_compl_iff`.
5. **Example 1**:
   `fourCycleGraph`, `fourCycleVariogram`, `isVariogram_fourCycleVariogram`,
   `precisionMatrix_fourCycleVariogram`, `isEMTP2_fourCycleVariogram`, and
   `resistanceCurvature_fourCycleVariogram_pos`.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Matrix Real

namespace Papers.arxiv_2601_21931

/-! ### 0. Congruent relabeling and block linear algebra helpers -/

private theorem isUnit_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : IsUnit M :=
  (isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private theorem dotProduct_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (e : κ ≃ ι) (v : ι → ℝ) :
    (v ∘ e) ⬝ᵥ (M.submatrix e e *ᵥ (v ∘ e)) = v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  trans (∑ a : κ, v (e a) * ∑ b : ι, M (e a) b * v b)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    exact Equiv.sum_comp e (fun b ↦ M (e a) b * v b)
  · exact Equiv.sum_comp e (fun a ↦ v a * ∑ b : ι, M a b * v b)

private theorem cayleyMenger_submatrix_equiv {ι κ : Type*} (Γ : Matrix ι ι ℝ) (e : κ ≃ ι) :
    cayleyMenger (Γ.submatrix e e) =
      (cayleyMenger Γ).submatrix (Equiv.sumCongr e (Equiv.refl Unit))
        (Equiv.sumCongr e (Equiv.refl Unit)) := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp

private theorem precisionMatrix_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Γ : Matrix ι ι ℝ) (e : κ ≃ ι) :
    precisionMatrix (Γ.submatrix e e) = (precisionMatrix Γ).submatrix e e := by
  ext i j
  simp only [precisionMatrix_apply, cayleyMenger_submatrix_equiv, Matrix.inv_submatrix_equiv,
    submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl]

private theorem hrExponentDensity_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Γ : Matrix ι ι ℝ) (e : κ ≃ ι) (y : ι → ℝ) :
    hrExponentDensity (Γ.submatrix e e) (y ∘ e) = hrExponentDensity Γ y := by
  rw [hrExponentDensity_def, hrExponentDensity_def, Fintype.card_congr e]
  set eS : κ ⊕ Unit ≃ ι ⊕ Unit := Equiv.sumCongr e (Equiv.refl Unit)
  have hcm := cayleyMenger_submatrix_equiv Γ e
  have hdet : (cayleyMenger (Γ.submatrix e e)).det = (cayleyMenger Γ).det := by
    rw [hcm, Matrix.det_submatrix_equiv_self]
  have hvec : Sum.elim (y ∘ e) (fun _ : Unit ↦ (1 : ℝ)) =
      Sum.elim y (fun _ : Unit ↦ (1 : ℝ)) ∘ eS := by
    ext (i | ⟨⟩) <;> rfl
  rw [hdet, hcm, Matrix.inv_submatrix_equiv, hvec,
    dotProduct_submatrix_equiv (cayleyMenger Γ)⁻¹ eS]

/-- Block quadratic form identity for the inverse of a symmetric $2 \times 2$ block matrix. -/
private theorem quadForm_inv_fromBlocks₂₂ {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Matrix α α ℝ) (Q : Matrix α β ℝ) (D : Matrix β β ℝ)
    (hD_symm : D.IsSymm) (hD : IsUnit D) (hM : IsUnit (Matrix.fromBlocks P Q Qᵀ D))
    (u : α → ℝ) (v : β → ℝ) :
    let S := P - Q * D⁻¹ * Qᵀ
    let m := (Q * D⁻¹) *ᵥ v
    Sum.elim u v ⬝ᵥ ((Matrix.fromBlocks P Q Qᵀ D)⁻¹ *ᵥ Sum.elim u v) -
        v ⬝ᵥ (D⁻¹ *ᵥ v) =
      (u - m) ⬝ᵥ (S⁻¹ *ᵥ (u - m)) := by
  intro S m
  let _ : Invertible D := hD.invertible
  let _ : Invertible (Matrix.fromBlocks P Q Qᵀ D) := hM.invertible
  let _ : Invertible (P - Q * ⅟D * Qᵀ) := Matrix.invertibleOfFromBlocks₂₂Invertible P Q Qᵀ D
  have hinv : (Matrix.fromBlocks P Q Qᵀ D)⁻¹ =
      Matrix.fromBlocks S⁻¹ (-(S⁻¹ * Q * D⁻¹)) (-(D⁻¹ * Qᵀ * S⁻¹))
        (D⁻¹ + D⁻¹ * Qᵀ * S⁻¹ * Q * D⁻¹) := by
    rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq]
    simp only [Matrix.invOf_eq_nonsing_inv, S]
  have hmul : (Matrix.fromBlocks P Q Qᵀ D)⁻¹ *ᵥ Sum.elim u v =
      Sum.elim (S⁻¹ *ᵥ (u - m)) (D⁻¹ *ᵥ v - (D⁻¹ * Qᵀ) *ᵥ (S⁻¹ *ᵥ (u - m))) := by
    rw [hinv, Matrix.fromBlocks_mulVec]
    congr 1
    · simp only [m, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_mulVec, Matrix.mul_assoc,
        ← mulVec_mulVec, mulVec_sub]
      abel
    · simp only [m, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.neg_mulVec,
        Matrix.mul_assoc, ← mulVec_mulVec, mulVec_sub]
      abel
  rw [hmul]
  have helim : ∀ (a₁ a₂ : α → ℝ) (b₁ b₂ : β → ℝ),
      Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := fun a₁ a₂ b₁ b₂ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [helim]
  have hcross : v ⬝ᵥ ((D⁻¹ * Qᵀ) *ᵥ (S⁻¹ *ᵥ (u - m))) = m ⬝ᵥ (S⁻¹ *ᵥ (u - m)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      hD_symm.inv.eq]
  rw [dotProduct_sub, hcross, sub_dotProduct]
  ring

/-! ### 1. Principal submatrix positive definiteness of $\Theta$ and Eq. (4) -/

/-- Every proper principal submatrix of the Hüsler–Reiss precision matrix $\Theta(\Gamma)$ is
positive definite. -/
theorem posDef_precisionMatrix_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] [Nonempty ι] {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ)
    {e : κ → ι} (he : Function.Injective e) (hmiss : ∃ k : ι, k ∉ Set.range e) :
    ((precisionMatrix Γ).submatrix e e).PosDef := by
  classical
  have := Fintype.ofFinite κ
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr ((isSymm_precisionMatrix hΓ.isSymm).submatrix e)) fun x hx ↦ ?_
  rw [star_trivial]
  let y : ι → ℝ := fun i ↦ ∑ a : κ, if e a = i then x a else 0
  have hy_apply : ∀ a : κ, y (e a) = x a := fun a ↦ by
    simp only [y]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [he.ne ha']
    · simp
  have hy_sum : ∀ f : ι → ℝ, (∑ i : ι, y i * f i) = ∑ a : κ, x a * f (e a) := fun f ↦ by
    simp only [y, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ by simp
  have hy_ne : y ≠ 0 := by
    intro hy0; apply hx; ext a
    simpa [hy_apply a] using congrFun hy0 (e a)
  obtain ⟨k, hk⟩ := hmiss
  have hy_k : y k = 0 := by
    simp only [y]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [show e a ≠ k from fun h ↦ hk ⟨a, h⟩]
  have hquad : x ⬝ᵥ ((precisionMatrix Γ).submatrix e e *ᵥ x) =
      y ⬝ᵥ (precisionMatrix Γ *ᵥ y) := by
    simp only [dotProduct, mulVec, submatrix_apply]
    rw [hy_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    simp_rw [mul_comm (precisionMatrix Γ (e a) _)]
    exact (hy_sum (fun j ↦ precisionMatrix Γ (e a) j)).symm
  rw [hquad]
  have hnonneg : 0 ≤ y ⬝ᵥ (precisionMatrix Γ *ᵥ y) := by
    simpa [star_trivial] using (posSemidef_precisionMatrix hΓ).dotProduct_mulVec_nonneg y
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  obtain ⟨c, hc⟩ := (dotProduct_precisionMatrix_mulVec_eq_zero_iff hΓ y).mp hzero.symm
  have hc0 : c = 0 := by simpa [hy_k] using (congrFun hc k).symm
  subst hc0
  exact hy_ne (by simpa using hc)

/-- Deleting a single index $k$ from $\Theta(\Gamma)$ yields a positive definite matrix. -/
theorem posDef_precisionMatrix_submatrix_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k : ι) :
    ((precisionMatrix Γ).submatrix (Subtype.val : {i : ι // i ≠ k} → ι) Subtype.val).PosDef := by
  have : Nonempty ι := ⟨k⟩
  refine posDef_precisionMatrix_submatrix hΓ Subtype.val_injective ⟨k, ?_⟩
  rintro ⟨⟨i, hi⟩, h⟩
  exact hi h

private def anchorSplit {ι : Type*} [DecidableEq ι] (k : ι) :
    {i : ι // i ≠ k} ⊕ (Unit ⊕ Unit) ≃ ι ⊕ Unit where
  toFun
    | Sum.inl i => Sum.inl i.1
    | Sum.inr (Sum.inl ()) => Sum.inl k
    | Sum.inr (Sum.inr ()) => Sum.inr ()
  invFun
    | Sum.inl i => if h : i ≠ k then Sum.inl ⟨i, h⟩ else Sum.inr (Sum.inl ())
    | Sum.inr () => Sum.inr (Sum.inr ())
  left_inv x := by
    rcases x with i | (⟨⟩ | ⟨⟩)
    · simp [i.2]
    · simp
    · rfl
  right_inv y := by
    rcases y with i | ⟨⟩
    · by_cases h : i ≠ k
      · simp [h]
      · simp only [h, ↓reduceDIte]
        rw [ne_eq, Decidable.not_not] at h
        subst h; rfl
    · rfl

/-- Deleting any anchor index $k \in \iota$ from the precision matrix $\Theta(\Gamma)$ yields the
inverse of the anchor covariance matrix $\Sigma^{(k)}$:
$\Theta_{\setminus k, \setminus k} = (\Sigma^{(k)})^{-1}$. -/
theorem precisionMatrix_submatrix_ne_eq_inv_sigmaK {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k : ι) :
    (precisionMatrix Γ).submatrix (Subtype.val : {i : ι // i ≠ k} → ι) Subtype.val =
      (sigmaK Γ k)⁻¹ := by
  have : Nonempty ι := ⟨k⟩
  let A : Matrix {i : ι // i ≠ k} {i : ι // i ≠ k} ℝ :=
    Matrix.of fun i j ↦ -(1 / 2 : ℝ) * Γ i.1 j.1
  let B : Matrix {i : ι // i ≠ k} (Unit ⊕ Unit) ℝ :=
    Matrix.of fun i j ↦ Sum.casesOn j (fun _ ↦ -(1 / 2 : ℝ) * Γ i.1 k) (fun _ ↦ 1)
  let C : Matrix (Unit ⊕ Unit) {i : ι // i ≠ k} ℝ :=
    Matrix.of fun i j ↦ Sum.casesOn i (fun _ ↦ -(1 / 2 : ℝ) * Γ k j.1) (fun _ ↦ 1)
  let D : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ := Matrix.fromBlocks 0 1 1 0
  have hsub : (cayleyMenger Γ).submatrix (anchorSplit k) (anchorSplit k) =
      Matrix.fromBlocks A B C D := by
    ext (i | (⟨⟩ | ⟨⟩)) (j | (⟨⟩ | ⟨⟩)) <;>
      simp [anchorSplit, A, B, C, D, hΓ.diag_eq_zero k]
  have hD_sq : D * D = 1 := by simp [D, Matrix.fromBlocks_multiply]
  let _ : Invertible D := ⟨D, hD_sq, hD_sq⟩
  have hschur : A - B * ⅟D * C = sigmaK Γ k := by
    change A - B * D * C = sigmaK Γ k
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      A, B, C, D, sigmaK_apply, of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply_eq]
    ring
  let _ : Invertible (sigmaK Γ k) := (isUnit_of_posDef (posDef_sigmaK hΓ k)).invertible
  let _ : Invertible (A - B * ⅟D * C) := hschur.symm ▸ ‹Invertible (sigmaK Γ k)›
  let _ : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₂₂Invertible A B C D
  have hinv_eq : ((cayleyMenger Γ)⁻¹).submatrix (anchorSplit k) (anchorSplit k) =
      ⅟(Matrix.fromBlocks A B C D) := by
    rw [← Matrix.inv_submatrix_equiv, hsub, Matrix.invOf_eq_nonsing_inv]
  have h11 := congrArg Matrix.toBlocks₁₁ hinv_eq
  rw [Matrix.invOf_fromBlocks₂₂_eq, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, hschur] at h11
  ext i j
  have hij := congrFun (congrFun h11 i) j
  simpa [Matrix.toBlocks₁₁, anchorSplit, precisionMatrix_apply] using hij

/-- For every anchor index $k \in \iota$,
$\det \Theta_{\setminus k, \setminus k} = -(\det \mathrm{CM}(\Gamma))^{-1}$. -/
theorem det_precisionMatrix_submatrix_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k : ι) :
    ((precisionMatrix Γ).submatrix (Subtype.val : {i : ι // i ≠ k} → ι) Subtype.val).det =
      -((cayleyMenger Γ).det)⁻¹ := by
  rw [precisionMatrix_submatrix_ne_eq_inv_sigmaK hΓ k, Matrix.det_nonsing_inv,
    det_cayleyMenger_eq_neg_det_sigmaK (hΓ.diag_eq_zero k), Ring.inverse_eq_inv',
    inv_neg, neg_neg]

/-- Expansion of the bordered quadratic form in $\mathrm{CM}(\Gamma)^{-1}$ in terms of
$(\Theta, \mathbf{p}, \sigma^2)$. -/
theorem quadForm_inv_cayleyMenger {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.IsSymm) (y : ι → ℝ) :
    Sum.elim y (fun _ : Unit ↦ 1) ⬝ᵥ
        ((cayleyMenger Γ)⁻¹ *ᵥ Sum.elim y (fun _ : Unit ↦ 1)) =
      y ⬝ᵥ (precisionMatrix Γ *ᵥ y) + 2 * (resistanceCurvature Γ ⬝ᵥ y) +
        resistanceRadius Γ := by
  rw [inv_cayleyMenger_eq_blockBorder hΓ, Matrix.blockBorder_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hcomm : (∑ x : ι, y x * resistanceCurvature Γ x) =
      ∑ x : ι, resistanceCurvature Γ x * y x :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hcomm]
  ring

/-- **Equation (4) (`arxiv_v1.tex:239`)**: expression of the Hüsler–Reiss exponent measure density
$\lambda(\mathbf{y})$ in terms of $(\Theta, \mathbf{p}, \sigma^2)$ and any anchor $k \in \iota$. -/
theorem hrExponentDensity_eq_precisionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) (k : ι) (y : ι → ℝ) :
    hrExponentDensity Γ y =
      Real.sqrt ((2 * Real.pi) ^ (1 - (Fintype.card ι : ℤ)) *
          ((precisionMatrix Γ).submatrix (Subtype.val : {i : ι // i ≠ k} → ι) Subtype.val).det) *
        Real.exp (-(1 / 2 : ℝ) *
          (y ⬝ᵥ (precisionMatrix Γ *ᵥ y) + 2 * (resistanceCurvature Γ ⬝ᵥ y) +
            resistanceRadius Γ)) := by
  rw [hrExponentDensity_def, det_precisionMatrix_submatrix_ne hΓ k,
    quadForm_inv_cayleyMenger hΓ.isSymm y]
  congr 2
  ring

/-! ### 2. Block Schur complement for disjoint subsets, conditional Gaussian density, and Kron -/

/-- Equivalence splitting `↥(A ∪ C) ⊕ Unit` into `A ⊕ (C ⊕ Unit)` for disjoint subsets `A, C`. -/
def unionSplitEquiv {ι : Type*} [DecidableEq ι] {A C : Finset ι} (hAC : Disjoint A C) :
    A ⊕ (C ⊕ Unit) ≃ ↥(A ∪ C) ⊕ Unit where
  toFun
    | Sum.inl a => Sum.inl ⟨a.1, Finset.mem_union_left C a.2⟩
    | Sum.inr (Sum.inl c) => Sum.inl ⟨c.1, Finset.mem_union_right A c.2⟩
    | Sum.inr (Sum.inr u) => Sum.inr u
  invFun
    | Sum.inl x =>
      if h : x.1 ∈ A then Sum.inl ⟨x.1, h⟩
      else Sum.inr (Sum.inl ⟨x.1, (Finset.mem_union.mp x.2).resolve_left h⟩)
    | Sum.inr u => Sum.inr (Sum.inr u)
  left_inv x := by
    rcases x with a | (c | ⟨⟩)
    · simp [a.2]
    · simp [Finset.disjoint_right.mp hAC c.2]
    · rfl
  right_inv y := by
    rcases y with x | ⟨⟩
    · by_cases h : x.1 ∈ A <;> simp [h]
    · rfl

/-- Block form of $\mathrm{CM}(\Gamma_{A \cup C, A \cup C})$ under `unionSplitEquiv`. -/
theorem cayleyMenger_marginalVariogram_union_submatrix {ι : Type*} [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.IsSymm) {A C : Finset ι} (hAC : Disjoint A C) :
    (cayleyMenger (marginalVariogram Γ (A ∪ C))).submatrix
        (unionSplitEquiv hAC) (unionSplitEquiv hAC) =
      Matrix.fromBlocks (-(1 / 2 : ℝ) • marginalVariogram Γ A)
        (condBorderBlock Γ A C)
        (condBorderBlock Γ A C)ᵀ
        (cayleyMenger (marginalVariogram Γ C)) := by
  ext (a | (c | ⟨⟩)) (a' | (c' | ⟨⟩)) <;>
    simp [unionSplitEquiv, hΓ.apply]

/-- The conditional covariance matrix $\Sigma^*(A \mid C)$ is symmetric. -/
theorem isSymm_condCovMatrix {ι : Type*} [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : Γ.IsSymm) (A C : Finset ι) :
    (condCovMatrix Γ A C).IsSymm := by
  rw [condCovMatrix_def]
  have h1 : (-(1 / 2 : ℝ) • marginalVariogram Γ A).IsSymm := by
    rw [marginalVariogram_def]
    exact (hΓ.submatrix Subtype.val).smul _
  have hC : (cayleyMenger (marginalVariogram Γ C))⁻¹.IsSymm := by
    rw [marginalVariogram_def]
    exact (isSymm_cayleyMenger (hΓ.submatrix Subtype.val)).inv
  have h2 : (condBorderBlock Γ A C * (cayleyMenger (marginalVariogram Γ C))⁻¹ *
      (condBorderBlock Γ A C)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hC.eq, Matrix.mul_assoc]
  exact h1.sub h2

/-- Block inversion of $\mathrm{CM}(\Gamma_{A \cup C, A \cup C})$:
$(\Sigma^*(A \mid C))^{-1} = \Theta(A \cup C)_{A, A}$. -/
theorem inv_condCovMatrix_eq_marginalPrecision_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A C : Finset ι}
    (hC : C.Nonempty) (hAC : Disjoint A C) :
    (condCovMatrix Γ A C)⁻¹ =
      (marginalPrecision Γ (A ∪ C)).submatrix
        (fun a : A ↦ ⟨a.1, Finset.mem_union_left C a.2⟩)
        (fun a : A ↦ ⟨a.1, Finset.mem_union_left C a.2⟩) := by
  have : Nonempty C := hC.to_subtype
  have : Nonempty ↥(A ∪ C) := (hC.mono Finset.subset_union_right).to_subtype
  have hΓ_C := isVariogram_marginalVariogram hΓ C
  have hΓ_AC := isVariogram_marginalVariogram hΓ (A ∪ C)
  let P : Matrix A A ℝ := -(1 / 2 : ℝ) • marginalVariogram Γ A
  let Q : Matrix A (C ⊕ Unit) ℝ := condBorderBlock Γ A C
  let D : Matrix (C ⊕ Unit) (C ⊕ Unit) ℝ := cayleyMenger (marginalVariogram Γ C)
  have hsub := cayleyMenger_marginalVariogram_union_submatrix hΓ.isSymm hAC
  let _ : Invertible D := (isUnit_cayleyMenger hΓ_C).invertible
  have hM_unit : IsUnit (Matrix.fromBlocks P Q Qᵀ D) := by
    rw [← hsub, isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (isUnit_iff_isUnit_det _).mp (isUnit_cayleyMenger hΓ_AC)
  let _ : Invertible (Matrix.fromBlocks P Q Qᵀ D) := hM_unit.invertible
  let _ : Invertible (P - Q * ⅟D * Qᵀ) := Matrix.invertibleOfFromBlocks₂₂Invertible P Q Qᵀ D
  have hinv_eq : ((cayleyMenger (marginalVariogram Γ (A ∪ C)))⁻¹).submatrix
      (unionSplitEquiv hAC) (unionSplitEquiv hAC) = ⅟(Matrix.fromBlocks P Q Qᵀ D) := by
    rw [← Matrix.inv_submatrix_equiv, hsub, Matrix.invOf_eq_nonsing_inv]
  have h11 := congrArg Matrix.toBlocks₁₁ hinv_eq
  rw [Matrix.invOf_fromBlocks₂₂_eq, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv] at h11
  ext a a'
  have haa' := (congrFun (congrFun h11 a) a').symm
  rw [← condCovMatrix_def] at haa'
  simpa [Matrix.toBlocks₁₁, unionSplitEquiv, marginalPrecision_def, precisionMatrix_apply]
    using haa'

/-- For disjoint subsets $A, C$ with $C \neq \emptyset$, the conditional covariance matrix
$\Sigma^*(A \mid C)$ is positive definite. -/
theorem posDef_condCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A C : Finset ι}
    (hC : C.Nonempty) (hAC : Disjoint A C) :
    (condCovMatrix Γ A C).PosDef := by
  have : Nonempty C := hC.to_subtype
  have : Nonempty ↥(A ∪ C) := (hC.mono Finset.subset_union_right).to_subtype
  have hΓ_C := isVariogram_marginalVariogram hΓ C
  have hΓ_AC := isVariogram_marginalVariogram hΓ (A ∪ C)
  let e : A → ↥(A ∪ C) := fun a ↦ ⟨a.1, Finset.mem_union_left C a.2⟩
  have he : Function.Injective e := fun a₁ a₂ h ↦
    Subtype.ext (by simpa [e] using congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := hC
  have hmiss : ∃ k : ↥(A ∪ C), k ∉ Set.range e := by
    refine ⟨⟨c, Finset.mem_union_right A hc⟩, ?_⟩
    rintro ⟨a, ha⟩
    exact Finset.disjoint_left.mp hAC a.2 ((congrArg Subtype.val ha) ▸ hc)
  have hinv_pd : (condCovMatrix Γ A C)⁻¹.PosDef := by
    rw [inv_condCovMatrix_eq_marginalPrecision_submatrix hΓ ⟨c, hc⟩ hAC, marginalPrecision_def]
    exact posDef_precisionMatrix_submatrix hΓ_AC he hmiss
  have hunit : IsUnit (condCovMatrix Γ A C) := by
    let P : Matrix A A ℝ := -(1 / 2 : ℝ) • marginalVariogram Γ A
    let Q : Matrix A (C ⊕ Unit) ℝ := condBorderBlock Γ A C
    let D : Matrix (C ⊕ Unit) (C ⊕ Unit) ℝ := cayleyMenger (marginalVariogram Γ C)
    have hsub := cayleyMenger_marginalVariogram_union_submatrix hΓ.isSymm hAC
    let _ : Invertible D := (isUnit_cayleyMenger hΓ_C).invertible
    have hM_unit : IsUnit (Matrix.fromBlocks P Q Qᵀ D) := by
      rw [← hsub, isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
      exact (isUnit_iff_isUnit_det _).mp (isUnit_cayleyMenger hΓ_AC)
    rw [Matrix.isUnit_fromBlocks_iff_of_invertible₂₂, Matrix.invOf_eq_nonsing_inv] at hM_unit
    rwa [← condCovMatrix_def] at hM_unit
  rw [← Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)]
  exact hinv_pd.inv

/-- Schur-complement determinant formula for the conditional covariance matrix:
$\det \Sigma^*(A \mid C) = \det \mathrm{CM}(\Gamma_{A \cup C, A \cup C}) /
\det \mathrm{CM}(\Gamma_{C, C})$. -/
theorem det_condCovMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A C : Finset ι}
    (hC : C.Nonempty) (hAC : Disjoint A C) :
    (condCovMatrix Γ A C).det =
      (cayleyMenger (marginalVariogram Γ (A ∪ C))).det /
        (cayleyMenger (marginalVariogram Γ C)).det := by
  have : Nonempty C := hC.to_subtype
  have hΓ_C := isVariogram_marginalVariogram hΓ C
  let _ : Invertible (cayleyMenger (marginalVariogram Γ C)) :=
    (isUnit_cayleyMenger hΓ_C).invertible
  have hdet : (cayleyMenger (marginalVariogram Γ (A ∪ C))).det =
      (cayleyMenger (marginalVariogram Γ C)).det * (condCovMatrix Γ A C).det := by
    rw [← Matrix.det_submatrix_equiv_self (unionSplitEquiv hAC),
      cayleyMenger_marginalVariogram_union_submatrix hΓ.isSymm hAC,
      Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, ← condCovMatrix_def]
  rw [hdet, mul_div_cancel_left₀ _ (det_cayleyMenger_ne_zero hΓ_C)]

/-- Quadratic form decomposition for the conditional exponent measure density. -/
private theorem quadForm_marginal_union_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A C : Finset ι}
    (hC : C.Nonempty) (hAC : Disjoint A C) (y : ι → ℝ) :
    Sum.elim (fun i : ↥(A ∪ C) ↦ y i.1) (fun _ : Unit ↦ 1) ⬝ᵥ
        ((cayleyMenger (marginalVariogram Γ (A ∪ C)))⁻¹ *ᵥ
          Sum.elim (fun i : ↥(A ∪ C) ↦ y i.1) (fun _ : Unit ↦ 1)) -
      Sum.elim (fun i : C ↦ y i.1) (fun _ : Unit ↦ 1) ⬝ᵥ
        ((cayleyMenger (marginalVariogram Γ C))⁻¹ *ᵥ
          Sum.elim (fun i : C ↦ y i.1) (fun _ : Unit ↦ 1)) =
      ((fun a : A ↦ y a.1) - condMeanVec Γ A C (fun c ↦ y c.1)) ⬝ᵥ
        ((condCovMatrix Γ A C)⁻¹ *ᵥ
          ((fun a : A ↦ y a.1) - condMeanVec Γ A C (fun c ↦ y c.1))) := by
  have : Nonempty C := hC.to_subtype
  have : Nonempty ↥(A ∪ C) := (hC.mono Finset.subset_union_right).to_subtype
  have hΓ_C := isVariogram_marginalVariogram hΓ C
  have hΓ_AC := isVariogram_marginalVariogram hΓ (A ∪ C)
  have hsub := cayleyMenger_marginalVariogram_union_submatrix hΓ.isSymm hAC
  have hM_unit : IsUnit (Matrix.fromBlocks (-(1 / 2 : ℝ) • marginalVariogram Γ A)
      (condBorderBlock Γ A C) (condBorderBlock Γ A C)ᵀ (cayleyMenger (marginalVariogram Γ C))) := by
    rw [← hsub, isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (isUnit_iff_isUnit_det _).mp (isUnit_cayleyMenger hΓ_AC)
  have hvec : Sum.elim (fun i : ↥(A ∪ C) ↦ y i.1) (fun _ : Unit ↦ (1 : ℝ)) ∘
      unionSplitEquiv hAC =
      Sum.elim (fun a : A ↦ y a.1) (Sum.elim (fun c : C ↦ y c.1) (fun _ : Unit ↦ 1)) := by
    ext (a | (c | ⟨⟩)) <;> rfl
  have hrew : Sum.elim (fun i : ↥(A ∪ C) ↦ y i.1) (fun _ : Unit ↦ 1) ⬝ᵥ
        ((cayleyMenger (marginalVariogram Γ (A ∪ C)))⁻¹ *ᵥ
          Sum.elim (fun i : ↥(A ∪ C) ↦ y i.1) (fun _ : Unit ↦ 1)) =
      Sum.elim (fun a : A ↦ y a.1) (Sum.elim (fun c : C ↦ y c.1) (fun _ : Unit ↦ 1)) ⬝ᵥ
        ((Matrix.fromBlocks (-(1 / 2 : ℝ) • marginalVariogram Γ A)
          (condBorderBlock Γ A C) (condBorderBlock Γ A C)ᵀ
          (cayleyMenger (marginalVariogram Γ C)))⁻¹ *ᵥ
          Sum.elim (fun a : A ↦ y a.1) (Sum.elim (fun c : C ↦ y c.1) (fun _ : Unit ↦ 1))) := by
    rw [← hvec, ← hsub, Matrix.inv_submatrix_equiv,
      dotProduct_submatrix_equiv (cayleyMenger (marginalVariogram Γ (A ∪ C)))⁻¹
        (unionSplitEquiv hAC)]
  rw [hrew, condCovMatrix_def, condMeanVec_def]
  exact quadForm_inv_fromBlocks₂₂ _ _ _ (isSymm_cayleyMenger hΓ_C.isSymm)
    (isUnit_cayleyMenger hΓ_C) hM_unit _ _

/-- **Conditional Gaussian density theorem (`arxiv_v1.tex:258-275`, Lemma 2 of EGR2025)**:
for disjoint subsets $A, C$ with $C \neq \emptyset$, the conditional Hüsler–Reiss exponent measure
density $\lambda(\mathbf{y}_A \mid \mathbf{y}_C)$ is a multivariate Gaussian density with mean
$\mu^*(A \mid C)(\mathbf{y}_C)$ and covariance matrix $\Sigma^*(A \mid C)$. -/
theorem hrConditionalDensity_eq_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A C : Finset ι}
    (hC : C.Nonempty) (hAC : Disjoint A C) (y : ι → ℝ) :
    hrConditionalDensity Γ A C y =
      (2 * Real.pi) ^ (-(A.card : ℝ) / 2) * (condCovMatrix Γ A C).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) *
          (((fun a : A ↦ y a.1) - condMeanVec Γ A C (fun c ↦ y c.1)) ⬝ᵥ
            ((condCovMatrix Γ A C)⁻¹ *ᵥ
              ((fun a : A ↦ y a.1) - condMeanVec Γ A C (fun c ↦ y c.1))))) := by
  have : Nonempty C := hC.to_subtype
  have : Nonempty ↥(A ∪ C) := (hC.mono Finset.subset_union_right).to_subtype
  have hΓ_C := isVariogram_marginalVariogram hΓ C
  have hΓ_AC := isVariogram_marginalVariogram hΓ (A ∪ C)
  rw [hrConditionalDensity_def, hrMarginalDensity_def, hrMarginalDensity_def,
    hrExponentDensity_def, hrExponentDensity_def, mul_div_mul_comm, ← Real.exp_sub,
    ← mul_sub, quadForm_marginal_union_sub hΓ hC hAC y]
  congr 1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdetC_neg := det_cayleyMenger_neg hΓ_C
  have hdetAC_neg := det_cayleyMenger_neg hΓ_AC
  have hnumAC_pos : 0 < -(2 * Real.pi) ^ (1 - (Fintype.card ↥(A ∪ C) : ℤ)) /
      (cayleyMenger (marginalVariogram Γ (A ∪ C))).det :=
    div_pos_of_neg_of_neg (neg_neg_of_pos (zpow_pos h2pi_pos _)) hdetAC_neg
  rw [← Real.sqrt_div hnumAC_pos.le]
  have hcard : (1 - (Fintype.card ↥(A ∪ C) : ℤ)) - (1 - (Fintype.card C : ℤ)) =
      -(A.card : ℤ) := by
    simp only [Fintype.card_coe, Finset.card_union_of_disjoint hAC]
    omega
  have hpow : (2 * Real.pi) ^ (1 - (Fintype.card ↥(A ∪ C) : ℤ)) /
      (2 * Real.pi) ^ (1 - (Fintype.card C : ℤ)) = (2 * Real.pi) ^ (-(A.card : ℤ)) := by
    rw [← zpow_sub₀ h2pi_pos.ne', hcard]
  have hinside :
      (-(2 * Real.pi) ^ (1 - (Fintype.card ↥(A ∪ C) : ℤ)) /
          (cayleyMenger (marginalVariogram Γ (A ∪ C))).det) /
        (-(2 * Real.pi) ^ (1 - (Fintype.card C : ℤ)) /
          (cayleyMenger (marginalVariogram Γ C)).det) =
      (2 * Real.pi) ^ (-(A.card : ℤ)) * ((condCovMatrix Γ A C).det)⁻¹ := by
    rw [det_condCovMatrix hΓ hC hAC, inv_div, ← hpow]
    have hpC : (2 * Real.pi) ^ (1 - (Fintype.card C : ℤ)) ≠ 0 := (zpow_pos h2pi_pos _).ne'
    field_simp [hdetAC_neg.ne, hdetC_neg.ne, hpC]
  rw [hinside, Real.sqrt_mul (zpow_nonneg h2pi_pos.le _)]
  have hsqrt1 : Real.sqrt ((2 * Real.pi) ^ (-(A.card : ℤ))) =
      (2 * Real.pi) ^ (-(A.card : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul h2pi_pos.le]
    congr 1; push_cast; ring
  have hdetS_pos : 0 < (condCovMatrix Γ A C).det := (posDef_condCovMatrix hΓ hC hAC).det_pos
  have hsqrt2 : Real.sqrt ((condCovMatrix Γ A C).det)⁻¹ =
      (condCovMatrix Γ A C).det ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hdetS_pos.le, ← Real.rpow_neg hdetS_pos.le]
    congr 1; ring
  rw [hsqrt1, hsqrt2]

/-- Direct link between `hrConditionalDensity` and `TauCeti.Probability.multivariateGaussianPDFReal`
on `EuclideanSpace ℝ A`. -/
theorem hrConditionalDensity_eq_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A C : Finset ι}
    (hC : C.Nonempty) (hAC : Disjoint A C) (y : ι → ℝ) :
    hrConditionalDensity Γ A C y =
      TauCeti.Probability.multivariateGaussianPDFReal
        ((WithLp.equiv 2 (A → ℝ)).symm (condMeanVec Γ A C (fun c ↦ y c.1)))
        (condCovMatrix Γ A C)
        ((WithLp.equiv 2 (A → ℝ)).symm (fun a : A ↦ y a.1)) := by
  rw [hrConditionalDensity_eq_gaussian hΓ hC hAC y,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_coe]
  congr 2
  have hinner :
      inner ℝ ((WithLp.equiv 2 (A → ℝ)).symm (fun a : A ↦ y a.1) -
          (WithLp.equiv 2 (A → ℝ)).symm (condMeanVec Γ A C (fun c ↦ y c.1)))
        ((condCovMatrix Γ A C)⁻¹.toEuclideanLin
          ((WithLp.equiv 2 (A → ℝ)).symm (fun a : A ↦ y a.1) -
            (WithLp.equiv 2 (A → ℝ)).symm (condMeanVec Γ A C (fun c ↦ y c.1)))) =
      ((fun a : A ↦ y a.1) - condMeanVec Γ A C (fun c ↦ y c.1)) ⬝ᵥ
        ((condCovMatrix Γ A C)⁻¹ *ᵥ
          ((fun a : A ↦ y a.1) - condMeanVec Γ A C (fun c ↦ y c.1))) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_comm]
    congr 1
  rw [hinner]
  ring

private def kronSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    (I ⊕ Unit) ⊕ ↥(Iᶜ) ≃ ι ⊕ Unit where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl i.1
    | Sum.inl (Sum.inr u) => Sum.inr u
    | Sum.inr j => Sum.inl j.1
  invFun
    | Sum.inl x =>
      if h : x ∈ I then Sum.inl (Sum.inl ⟨x, h⟩)
      else Sum.inr ⟨x, Finset.mem_compl.mpr h⟩
    | Sum.inr u => Sum.inl (Sum.inr u)
  left_inv x := by
    rcases x with (i | ⟨⟩) | j
    · simp [i.2]
    · rfl
    · simp [Finset.mem_compl.mp j.2]
  right_inv y := by
    rcases y with x | ⟨⟩
    · by_cases h : x ∈ I <;> simp [h]
    · rfl

/-- Core block Schur-complement identity for Kron reduction (`arxiv_v1.tex:601-619`,
Proposition 4.1). -/
private theorem inv_cayleyMenger_marginal_eq_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    let e := kronSplitEquiv I
    let M := ((cayleyMenger Γ)⁻¹).submatrix e e
    (cayleyMenger (marginalVariogram Γ I))⁻¹ =
      M.toBlocks₁₁ - M.toBlocks₁₂ *
        ((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹ *
        M.toBlocks₂₁ := by
  have : Nonempty I := hI.to_subtype
  have : Nonempty ι := ⟨hI.choose⟩
  let e := kronSplitEquiv I
  let M := ((cayleyMenger Γ)⁻¹).submatrix e e
  have hM_blocks : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M).symm
  have h22_eq : M.toBlocks₂₂ =
      (precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val := by
    ext j₁ j₂
    simp [M, e, kronSplitEquiv, Matrix.toBlocks₂₂, precisionMatrix_apply]
  have h22_pd : M.toBlocks₂₂.PosDef := by
    rw [h22_eq]
    obtain ⟨i₀, hi₀⟩ := hI
    refine posDef_precisionMatrix_submatrix hΓ Subtype.val_injective ⟨i₀, ?_⟩
    rintro ⟨⟨j, hj⟩, h⟩
    have hj' : j = i₀ := h
    exact Finset.mem_compl.mp hj (hj' ▸ hi₀)
  let _ : Invertible M.toBlocks₂₂ := (isUnit_of_posDef h22_pd).invertible
  have hM_inv : M⁻¹ = (cayleyMenger Γ).submatrix e e := by
    simp only [M, Matrix.inv_submatrix_equiv,
      Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_cayleyMenger hΓ))]
  have hM_unit : IsUnit M := by
    rw [isUnit_iff_isUnit_det]
    simp only [M, Matrix.det_submatrix_equiv_self, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (det_cayleyMenger_ne_zero hΓ))
  let _ : Invertible M := hM_unit.invertible
  let _ : Invertible (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) :=
    hM_blocks ▸ ‹Invertible M›
  let _ : Invertible (M.toBlocks₁₁ - M.toBlocks₁₂ * ⅟M.toBlocks₂₂ * M.toBlocks₂₁) :=
    Matrix.invertibleOfFromBlocks₂₂Invertible M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
  have h11 : (M⁻¹).toBlocks₁₁ =
      (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁)⁻¹ := by
    have hinv_eq : M⁻¹ =
        ⅟(Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) := by
      rw [Matrix.invOf_eq_nonsing_inv, ← hM_blocks]
    rw [hinv_eq, Matrix.invOf_fromBlocks₂₂_eq, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.invOf_eq_nonsing_inv, Matrix.invOf_eq_nonsing_inv]
  have hcm_eq : (M⁻¹).toBlocks₁₁ = cayleyMenger (marginalVariogram Γ I) := by
    rw [hM_inv]
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [e, kronSplitEquiv, Matrix.toBlocks₁₁]
  rw [← h22_eq, ← hcm_eq, h11]
  have hschur_unit : IsUnit (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁) := by
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact isUnit_of_invertible _
  exact Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hschur_unit)

/-- **Kron reduction for the precision matrix** (Proposition 4.1,
`arxiv_v1.tex:593`):
$\Theta(I) = \Theta_{I,I} - \Theta_{I, I^c} (\Theta_{I^c, I^c})^{-1} \Theta_{I^c, I}$. -/
theorem marginalPrecision_eq_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    marginalPrecision Γ I =
      (precisionMatrix Γ).submatrix (Subtype.val : I → ι) Subtype.val -
        (precisionMatrix Γ).submatrix (Subtype.val : I → ι) (Subtype.val : ↥(Iᶜ) → ι) *
          ((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹ *
          (precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) (Subtype.val : I → ι) := by
  have hschur := inv_cayleyMenger_marginal_eq_schur hΓ hI
  ext i₁ i₂
  have hij := congrFun (congrFun hschur (Sum.inl i₁)) (Sum.inl i₂)
  simpa [marginalPrecision_def, precisionMatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, kronSplitEquiv] using hij

/-- **Kron reduction for the resistance curvature vector** (Proposition 4.1, `arxiv_v1.tex:595`):
$\mathbf{p}(I) = \mathbf{p}_I - \Theta_{I, I^c} (\Theta_{I^c, I^c})^{-1} \mathbf{p}_{I^c}$. -/
theorem marginalCurvature_eq_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    marginalCurvature Γ I =
      (fun i : I ↦ resistanceCurvature Γ i.1) -
        ((precisionMatrix Γ).submatrix (Subtype.val : I → ι) (Subtype.val : ↥(Iᶜ) → ι) *
          ((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹) *ᵥ
          (fun j : ↥(Iᶜ) ↦ resistanceCurvature Γ j.1) := by
  have hschur := inv_cayleyMenger_marginal_eq_schur hΓ hI
  have hsymm : (cayleyMenger Γ)⁻¹.IsSymm := (isSymm_cayleyMenger hΓ.isSymm).inv
  ext i
  have hi := congrFun (congrFun hschur (Sum.inl i)) (Sum.inr ())
  have hrev : ∀ j : ↥(Iᶜ),
      (cayleyMenger Γ)⁻¹ (Sum.inl j.1) (Sum.inr ()) =
        (cayleyMenger Γ)⁻¹ (Sum.inr ()) (Sum.inl j.1) := fun j ↦
    (hsymm.apply (Sum.inl j.1) (Sum.inr ())).symm
  simpa [marginalCurvature_def, resistanceCurvature_apply, precisionMatrix_apply,
    Matrix.sub_apply, Matrix.mul_apply, mulVec, dotProduct, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, kronSplitEquiv, hrev] using hi

/-- **Kron reduction for the resistance radius** (Proposition 4.1, `arxiv_v1.tex:597`):
$\sigma^2(I) = \sigma^2 - \mathbf{p}_{I^c}^\top (\Theta_{I^c, I^c})^{-1} \mathbf{p}_{I^c}$. -/
theorem marginalSigmaSq_eq_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {I : Finset ι} (hI : I.Nonempty) :
    marginalSigmaSq Γ I =
      resistanceRadius Γ -
        (fun j : ↥(Iᶜ) ↦ resistanceCurvature Γ j.1) ⬝ᵥ
          (((precisionMatrix Γ).submatrix (Subtype.val : ↥(Iᶜ) → ι) Subtype.val)⁻¹ *ᵥ
            (fun j : ↥(Iᶜ) ↦ resistanceCurvature Γ j.1)) := by
  have hschur := inv_cayleyMenger_marginal_eq_schur hΓ hI
  have hsymm : (cayleyMenger Γ)⁻¹.IsSymm := (isSymm_cayleyMenger hΓ.isSymm).inv
  have h00 := congrFun (congrFun hschur (Sum.inr ())) (Sum.inr ())
  have hrev : ∀ j : ↥(Iᶜ),
      (cayleyMenger Γ)⁻¹ (Sum.inr ()) (Sum.inl j.1) = resistanceCurvature Γ j.1 := fun j ↦ by
    rw [resistanceCurvature_apply]
    exact hsymm.apply (Sum.inl j.1) (Sum.inr ())
  rw [marginalSigmaSq_def, resistanceRadius_def, resistanceRadius_def, h00]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, kronSplitEquiv, submatrix_apply, Equiv.coe_fn_mk, Matrix.of_apply]
  congr 1
  simp only [dotProduct, mulVec, hrev, resistanceCurvature_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

/-! ### 3. Characterization of `ExtremalCondIndep` for general nonempty disjoint $A, B, C$ -/

private def disjointUnionEquiv {ι : Type*} [DecidableEq ι] {A B : Finset ι} (hAB : Disjoint A B) :
    A ⊕ B ≃ ↥(A ∪ B) where
  toFun
    | Sum.inl a => ⟨a.1, Finset.mem_union_left B a.2⟩
    | Sum.inr b => ⟨b.1, Finset.mem_union_right A b.2⟩
  invFun x :=
    if h : x.1 ∈ A then Sum.inl ⟨x.1, h⟩
    else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left h⟩
  left_inv x := by
    rcases x with a | b
    · simp [a.2]
    · simp [Finset.disjoint_right.mp hAB b.2]
  right_inv x := by
    by_cases h : x.1 ∈ A <;> simp [h]

private theorem condCovMatrix_union_blocks {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) {A B C : Finset ι} (hAB : Disjoint A B) :
    Matrix.toBlocks₁₁ ((condCovMatrix Γ (A ∪ B) C).submatrix
        (disjointUnionEquiv hAB) (disjointUnionEquiv hAB)) = condCovMatrix Γ A C ∧
      Matrix.toBlocks₂₂ ((condCovMatrix Γ (A ∪ B) C).submatrix
        (disjointUnionEquiv hAB) (disjointUnionEquiv hAB)) = condCovMatrix Γ B C := by
  constructor <;> ext x y <;>
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, submatrix_apply, disjointUnionEquiv,
      Equiv.coe_fn_mk, condCovMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      marginalVariogram_apply, Matrix.mul_apply, condBorderBlock_def, Matrix.transpose_apply,
      of_apply]

private theorem condMeanVec_union_inl {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) {A B C : Finset ι} (hAB : Disjoint A B) (yC : C → ℝ) (a : A) :
    condMeanVec Γ (A ∪ B) C yC (disjointUnionEquiv hAB (Sum.inl a)) =
      condMeanVec Γ A C yC a := by
  simp only [condMeanVec_def, mulVec, dotProduct, Matrix.mul_apply, condBorderBlock_def, of_apply,
    disjointUnionEquiv, Equiv.coe_fn_mk]

private theorem condMeanVec_union_inr {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) {A B C : Finset ι} (hAB : Disjoint A B) (yC : C → ℝ) (b : B) :
    condMeanVec Γ (A ∪ B) C yC (disjointUnionEquiv hAB (Sum.inr b)) =
      condMeanVec Γ B C yC b := by
  simp only [condMeanVec_def, mulVec, dotProduct, Matrix.mul_apply, condBorderBlock_def, of_apply,
    disjointUnionEquiv, Equiv.coe_fn_mk]

private theorem block_offDiag_zero_iff_inv_offDiag_zero {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℝ} (hM : M.PosDef) :
    M.toBlocks₁₂ = 0 ↔ M⁻¹.toBlocks₁₂ = 0 := by
  have hdir : ∀ {N : Matrix (α ⊕ β) (α ⊕ β) ℝ}, N.PosDef → N.toBlocks₁₂ = 0 →
      N⁻¹.toBlocks₁₂ = 0 := by
    intro N hN h12
    have h21 : N.toBlocks₂₁ = 0 := by
      ext b a
      have hba := (isHermitian_iff_isSymm.mp hN.isHermitian).apply (Sum.inl a) (Sum.inr b)
      simpa [Matrix.toBlocks₂₁] using hba.trans (congrFun (congrFun h12 a) b)
    have hN_eq : N = Matrix.fromBlocks N.toBlocks₁₁ 0 0 N.toBlocks₂₂ := by
      rw [← h12, ← h21, Matrix.fromBlocks_toBlocks]
    have h11_u : IsUnit N.toBlocks₁₁ := isUnit_of_posDef (hN.submatrix Sum.inl_injective)
    have h22_u : IsUnit N.toBlocks₂₂ := isUnit_of_posDef (hN.submatrix Sum.inr_injective)
    rw [hN_eq, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true h11_u h22_u)]
    simp
  refine ⟨hdir hM, fun h ↦ ?_⟩
  have h2 := hdir hM.inv h
  rwa [Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')] at h2

/-- Equivalence between `ExtremalCondIndep Γ A B C` and vanishing of the $(A, B)$ off-diagonal
block of the marginal precision matrix $\Theta(A \cup B \cup C)$. -/
theorem extremalCondIndep_iff_marginalPrecision_offDiag_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ExtremalCondIndep Γ A B C ↔
      ∀ (a : ι) (ha : a ∈ A) (b : ι) (hb : b ∈ B),
        marginalPrecision Γ (A ∪ B ∪ C)
          ⟨a, Finset.mem_union_left C (Finset.mem_union_left B ha)⟩
          ⟨b, Finset.mem_union_left C (Finset.mem_union_right A hb)⟩ = 0 := by
  have : Nonempty C := hC.to_subtype
  have hΓ_C := isVariogram_marginalVariogram hΓ C
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  let e := disjointUnionEquiv hAB
  let S : Matrix (A ⊕ B) (A ⊕ B) ℝ := (condCovMatrix Γ (A ∪ B) C).submatrix e e
  have hS_pd : S.PosDef := (posDef_condCovMatrix hΓ hC hABC).submatrix e.injective
  have hS_inv : S⁻¹ = ((marginalPrecision Γ (A ∪ B ∪ C)).submatrix
      (fun x : ↥(A ∪ B) ↦ ⟨x.1, Finset.mem_union_left C x.2⟩)
      (fun x : ↥(A ∪ B) ↦ ⟨x.1, Finset.mem_union_left C x.2⟩)).submatrix e e := by
    rw [Matrix.inv_submatrix_equiv, inv_condCovMatrix_eq_marginalPrecision_submatrix hΓ hC hABC]
  have hS_blocks := condCovMatrix_union_blocks Γ (C := C) hAB
  have hcond_iff : ∀ y : ι → ℝ,
      hrMarginalDensity Γ (A ∪ B ∪ C) (fun i ↦ y i.1) * hrMarginalDensity Γ C (fun i ↦ y i.1) =
        hrMarginalDensity Γ (A ∪ C) (fun i ↦ y i.1) * hrMarginalDensity Γ (B ∪ C) (fun i ↦ y i.1) ↔
      hrConditionalDensity Γ (A ∪ B) C y =
        hrConditionalDensity Γ A C y * hrConditionalDensity Γ B C y := by
    intro y
    have hpos : 0 < hrMarginalDensity Γ C (fun i ↦ y i.1) := by
      rw [hrMarginalDensity_def]
      exact hrExponentDensity_pos hΓ_C _
    rw [hrConditionalDensity_def, hrConditionalDensity_def, hrConditionalDensity_def,
      div_mul_div_comm, div_eq_div_iff hpos.ne' (mul_ne_zero hpos.ne' hpos.ne')]
    constructor <;> intro h <;> nlinarith
  rw [extremalCondIndep_def]
  constructor
  · intro hci a ha b hb
    have ⟨c₀, hc₀⟩ := hC
    let yC : C → ℝ := fun _ ↦ 1
    let mA : A → ℝ := condMeanVec Γ A C yC
    let mB : B → ℝ := condMeanVec Γ B C yC
    let mkY : (A → ℝ) → (B → ℝ) → (ι → ℝ) := fun u v x ↦
      if hxA : x ∈ A then mA ⟨x, hxA⟩ + u ⟨x, hxA⟩
      else if hxB : x ∈ B then mB ⟨x, hxB⟩ + v ⟨x, hxB⟩
      else if x ∈ C then 1 else 0
    have hmkY_A : ∀ u v (x : A), mkY u v x.1 = mA x + u x := fun u v x ↦ by simp [mkY, x.2]
    have hmkY_B : ∀ u v (x : B), mkY u v x.1 = mB x + v x := fun u v x ↦ by
      simp [mkY, Finset.disjoint_right.mp hAB x.2, x.2]
    have hmkY_C : ∀ u v (x : C), mkY u v x.1 = 1 := fun u v x ↦ by
      simp [mkY, Finset.disjoint_right.mp hAC x.2, Finset.disjoint_right.mp hBC x.2, x.2]
    let QA : Matrix A A ℝ := (condCovMatrix Γ A C)⁻¹
    let QB : Matrix B B ℝ := (condCovMatrix Γ B C)⁻¹
    let f : (A → ℝ) → (B → ℝ) → ℝ := fun u v ↦
      Sum.elim u v ⬝ᵥ (S⁻¹ *ᵥ Sum.elim u v) - u ⬝ᵥ (QA *ᵥ u) - v ⬝ᵥ (QB *ᵥ v)
    have hf_const : ∀ u v, f u v = f 0 0 := by
      have hlog : ∀ u' v',
          0 = Real.log ((2 * Real.pi) ^ (-((A ∪ B).card : ℝ) / 2) *
              (condCovMatrix Γ (A ∪ B) C).det ^ (-(1 : ℝ) / 2)) -
            Real.log ((2 * Real.pi) ^ (-(A.card : ℝ) / 2) *
              (condCovMatrix Γ A C).det ^ (-(1 : ℝ) / 2)) -
            Real.log ((2 * Real.pi) ^ (-(B.card : ℝ) / 2) *
              (condCovMatrix Γ B C).det ^ (-(1 : ℝ) / 2)) -
            (1 / 2 : ℝ) * f u' v' := by
        intro u' v'
        have hsupp : (fun i : ↥(A ∪ B ∪ C) ↦ mkY u' v' i.1) ∈ paretoSupport ↥(A ∪ B ∪ C) := by
          rw [mem_paretoSupport_iff]
          refine ⟨⟨c₀, Finset.mem_union_right (A ∪ B) hc₀⟩, ?_⟩
          rw [hmkY_C u' v' ⟨c₀, hc₀⟩]; norm_num
        have hEq := (hcond_iff (mkY u' v')).mp (hci (mkY u' v') hsupp)
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have hcAB := mul_pos (Real.rpow_pos_of_pos h2pi (-((A ∪ B).card : ℝ) / 2))
          (Real.rpow_pos_of_pos (posDef_condCovMatrix hΓ hC hABC).det_pos (-(1 : ℝ) / 2))
        have hcA := mul_pos (Real.rpow_pos_of_pos h2pi (-(A.card : ℝ) / 2))
          (Real.rpow_pos_of_pos (posDef_condCovMatrix hΓ hC hAC).det_pos (-(1 : ℝ) / 2))
        have hcB := mul_pos (Real.rpow_pos_of_pos h2pi (-(B.card : ℝ) / 2))
          (Real.rpow_pos_of_pos (posDef_condCovMatrix hΓ hC hBC).det_pos (-(1 : ℝ) / 2))
        have hyc : (fun c : C ↦ mkY u' v' c.1) = yC := funext (hmkY_C u' v')
        have hdA : (fun x : A ↦ mkY u' v' x.1) - condMeanVec Γ A C yC = u' := by
          ext x; simp [hmkY_A, mA]
        have hdB : (fun x : B ↦ mkY u' v' x.1) - condMeanVec Γ B C yC = v' := by
          ext x; simp [hmkY_B, mB]
        have hdAB : ((fun x : ↥(A ∪ B) ↦ mkY u' v' x.1) - condMeanVec Γ (A ∪ B) C yC) ∘ e =
            Sum.elim u' v' := by
          ext (x | x)
          · change mkY u' v' x.1 -
              condMeanVec Γ (A ∪ B) C yC (disjointUnionEquiv hAB (Sum.inl x)) = u' x
            rw [condMeanVec_union_inl, hmkY_A]
            simp [mA]
          · change mkY u' v' x.1 -
              condMeanVec Γ (A ∪ B) C yC (disjointUnionEquiv hAB (Sum.inr x)) = v' x
            rw [condMeanVec_union_inr, hmkY_B]
            simp [mB]
        have hqAB : ((fun x : ↥(A ∪ B) ↦ mkY u' v' x.1) - condMeanVec Γ (A ∪ B) C yC) ⬝ᵥ
              ((condCovMatrix Γ (A ∪ B) C)⁻¹ *ᵥ
                ((fun x : ↥(A ∪ B) ↦ mkY u' v' x.1) - condMeanVec Γ (A ∪ B) C yC)) =
            Sum.elim u' v' ⬝ᵥ (S⁻¹ *ᵥ Sum.elim u' v') := by
          rw [← hdAB, Matrix.inv_submatrix_equiv, dotProduct_submatrix_equiv]
        have h0 : Real.log (hrConditionalDensity Γ (A ∪ B) C (mkY u' v')) -
            Real.log (hrConditionalDensity Γ A C (mkY u' v') *
              hrConditionalDensity Γ B C (mkY u' v')) = 0 := by rw [hEq, sub_self]
        rw [hrConditionalDensity_eq_gaussian hΓ hC hABC,
          hrConditionalDensity_eq_gaussian hΓ hC hAC,
          hrConditionalDensity_eq_gaussian hΓ hC hBC,
          hyc, hdA, hdB, hqAB,
          Real.log_mul (mul_pos hcA (Real.exp_pos _)).ne' (mul_pos hcB (Real.exp_pos _)).ne',
          Real.log_mul hcAB.ne' (Real.exp_pos _).ne',
          Real.log_mul hcA.ne' (Real.exp_pos _).ne',
          Real.log_mul hcB.ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp, Real.log_exp] at h0
        simp only [f, QA, QB]
        linarith
      intro u v
      linarith [hlog u v, hlog 0 0]
    have h21 : S⁻¹.toBlocks₂₁ = S⁻¹.toBlocks₁₂ᵀ := by
      ext x y
      exact (isHermitian_iff_isSymm.mp hS_pd.inv.isHermitian).apply (Sum.inl y) (Sum.inr x)
    have hq : ∀ (u' : A → ℝ) (v' : B → ℝ),
        Sum.elim u' v' ⬝ᵥ (S⁻¹ *ᵥ Sum.elim u' v') =
          u' ⬝ᵥ (S⁻¹.toBlocks₁₁ *ᵥ u') + 2 * (u' ⬝ᵥ (S⁻¹.toBlocks₁₂ *ᵥ v')) +
            v' ⬝ᵥ (S⁻¹.toBlocks₂₂ *ᵥ v') := by
      intro u' v'
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks S⁻¹]
      rw [Matrix.fromBlocks_mulVec]
      have hsum_dp : ∀ (a₁ a₂ : A → ℝ) (b₁ b₂ : B → ℝ),
          Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := fun a₁ a₂ b₁ b₂ ↦ by
        simp [dotProduct, Fintype.sum_sum_type]
      rw [hsum_dp, dotProduct_add, dotProduct_add, h21]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      have htr : v' ⬝ᵥ (S⁻¹.toBlocks₁₂ᵀ *ᵥ u') = u' ⬝ᵥ (S⁻¹.toBlocks₁₂ *ᵥ v') := by
        rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
      rw [htr]
      ring
    have hzero_uv : ∀ (u : A → ℝ) (v : B → ℝ), u ⬝ᵥ (S⁻¹.toBlocks₁₂ *ᵥ v) = 0 := by
      intro u v
      have hpol : f u v - f u 0 - f 0 v + f 0 0 = 2 * (u ⬝ᵥ (S⁻¹.toBlocks₁₂ *ᵥ v)) := by
        simp only [f, hq, zero_dotProduct, mulVec_zero, dotProduct_zero]; ring
      linarith [hf_const u v, hf_const u 0, hf_const 0 v]
    have hab := hzero_uv (Pi.single ⟨a, ha⟩ 1) (Pi.single ⟨b, hb⟩ 1)
    simpa [single_dotProduct, mulVec_single, Matrix.toBlocks₁₂, hS_inv, e, disjointUnionEquiv]
      using hab
  · intro hzero y _
    rw [hcond_iff y]
    have hSinv12 : S⁻¹.toBlocks₁₂ = 0 := by
      ext a b
      simpa [Matrix.toBlocks₁₂, hS_inv, e, disjointUnionEquiv] using hzero a.1 a.2 b.1 b.2
    have hS12 : S.toBlocks₁₂ = 0 := (block_offDiag_zero_iff_inv_offDiag_zero hS_pd).mpr hSinv12
    have hS21 : S.toBlocks₂₁ = 0 := by
      ext b a
      exact ((isHermitian_iff_isSymm.mp hS_pd.isHermitian).apply (Sum.inl a) (Sum.inr b)).trans
        (congrFun (congrFun hS12 a) b)
    have hS_diag : S = Matrix.fromBlocks (condCovMatrix Γ A C) 0 0 (condCovMatrix Γ B C) := by
      rw [← hS_blocks.1, ← hS_blocks.2, ← hS12, ← hS21, Matrix.fromBlocks_toBlocks]
    have hdet_eq : (condCovMatrix Γ (A ∪ B) C).det =
        (condCovMatrix Γ A C).det * (condCovMatrix Γ B C).det := by
      rw [← Matrix.det_submatrix_equiv_self e, show (condCovMatrix Γ (A ∪ B) C).submatrix e e = S
        from rfl, hS_diag, Matrix.det_fromBlocks_zero₂₁]
    have hSinv_diag : S⁻¹ =
        Matrix.fromBlocks (condCovMatrix Γ A C)⁻¹ 0 0 (condCovMatrix Γ B C)⁻¹ := by
      have hAu := isUnit_of_posDef (posDef_condCovMatrix hΓ hC hAC)
      have hBu := isUnit_of_posDef (posDef_condCovMatrix hΓ hC hBC)
      rw [hS_diag, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true hAu hBu)]
      simp
    rw [hrConditionalDensity_eq_gaussian hΓ hC hABC,
      hrConditionalDensity_eq_gaussian hΓ hC hAC,
      hrConditionalDensity_eq_gaussian hΓ hC hBC]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcard_rpow : (2 * Real.pi) ^ (-((A ∪ B).card : ℝ) / 2) =
        (2 * Real.pi) ^ (-(A.card : ℝ) / 2) * (2 * Real.pi) ^ (-(B.card : ℝ) / 2) := by
      rw [← Real.rpow_add h2pi, Finset.card_union_of_disjoint hAB]
      congr 1; push_cast; ring
    have hdet_rpow : (condCovMatrix Γ (A ∪ B) C).det ^ (-(1 : ℝ) / 2) =
        (condCovMatrix Γ A C).det ^ (-(1 : ℝ) / 2) *
          (condCovMatrix Γ B C).det ^ (-(1 : ℝ) / 2) := by
      rw [hdet_eq, Real.mul_rpow (posDef_condCovMatrix hΓ hC hAC).det_pos.le
        (posDef_condCovMatrix hΓ hC hBC).det_pos.le]
    have hdiffAB : ((fun x : ↥(A ∪ B) ↦ y x.1) - condMeanVec Γ (A ∪ B) C (fun c ↦ y c.1)) ∘ e =
        Sum.elim ((fun a : A ↦ y a.1) - condMeanVec Γ A C (fun c ↦ y c.1))
          ((fun b : B ↦ y b.1) - condMeanVec Γ B C (fun c ↦ y c.1)) := by
      ext (a | b)
      · change y a.1 - condMeanVec Γ (A ∪ B) C (fun c ↦ y c.1)
          (disjointUnionEquiv hAB (Sum.inl a)) = y a.1 - condMeanVec Γ A C (fun c ↦ y c.1) a
        rw [condMeanVec_union_inl]
      · change y b.1 - condMeanVec Γ (A ∪ B) C (fun c ↦ y c.1)
          (disjointUnionEquiv hAB (Sum.inr b)) = y b.1 - condMeanVec Γ B C (fun c ↦ y c.1) b
        rw [condMeanVec_union_inr]
    have hquad_split :
        ((fun x : ↥(A ∪ B) ↦ y x.1) - condMeanVec Γ (A ∪ B) C (fun c ↦ y c.1)) ⬝ᵥ
          ((condCovMatrix Γ (A ∪ B) C)⁻¹ *ᵥ
            ((fun x : ↥(A ∪ B) ↦ y x.1) - condMeanVec Γ (A ∪ B) C (fun c ↦ y c.1))) =
        ((fun a : A ↦ y a.1) - condMeanVec Γ A C (fun c ↦ y c.1)) ⬝ᵥ
            ((condCovMatrix Γ A C)⁻¹ *ᵥ
              ((fun a : A ↦ y a.1) - condMeanVec Γ A C (fun c ↦ y c.1))) +
          ((fun b : B ↦ y b.1) - condMeanVec Γ B C (fun c ↦ y c.1)) ⬝ᵥ
            ((condCovMatrix Γ B C)⁻¹ *ᵥ
              ((fun b : B ↦ y b.1) - condMeanVec Γ B C (fun c ↦ y c.1))) := by
      rw [← dotProduct_submatrix_equiv (condCovMatrix Γ (A ∪ B) C)⁻¹ e,
        ← Matrix.inv_submatrix_equiv, hdiffAB, hSinv_diag, Matrix.fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hcard_rpow, hdet_rpow, hquad_split, mul_add, Real.exp_add]
    ring

/-- Equivalence between `ExtremalCondIndep Γ A B C` and vanishing of the $(A, B)$ off-diagonal
block of the conditional covariance matrix $\Sigma^*(A \cup B \mid C)$. -/
theorem extremalCondIndep_iff_condCovMatrix_offDiag_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {A B C : Finset ι}
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ExtremalCondIndep Γ A B C ↔
      ∀ (a : ι) (ha : a ∈ A) (b : ι) (hb : b ∈ B),
        condCovMatrix Γ (A ∪ B) C
          ⟨a, Finset.mem_union_left B ha⟩ ⟨b, Finset.mem_union_right A hb⟩ = 0 := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  let e := disjointUnionEquiv hAB
  let S : Matrix (A ⊕ B) (A ⊕ B) ℝ := (condCovMatrix Γ (A ∪ B) C).submatrix e e
  have hS_pd : S.PosDef := (posDef_condCovMatrix hΓ hC hABC).submatrix e.injective
  have hS_inv : S⁻¹ = ((marginalPrecision Γ (A ∪ B ∪ C)).submatrix
      (fun x : ↥(A ∪ B) ↦ ⟨x.1, Finset.mem_union_left C x.2⟩)
      (fun x : ↥(A ∪ B) ↦ ⟨x.1, Finset.mem_union_left C x.2⟩)).submatrix e e := by
    rw [Matrix.inv_submatrix_equiv, inv_condCovMatrix_eq_marginalPrecision_submatrix hΓ hC hABC]
  rw [extremalCondIndep_iff_marginalPrecision_offDiag_eq_zero hΓ hC hAB hAC hBC]
  have h1 : (∀ (a : ι) (ha : a ∈ A) (b : ι) (hb : b ∈ B),
      marginalPrecision Γ (A ∪ B ∪ C)
        ⟨a, Finset.mem_union_left C (Finset.mem_union_left B ha)⟩
        ⟨b, Finset.mem_union_left C (Finset.mem_union_right A hb)⟩ = 0) ↔
      S⁻¹.toBlocks₁₂ = 0 := by
    constructor
    · intro h; ext a b
      simpa [Matrix.toBlocks₁₂, hS_inv, e, disjointUnionEquiv] using h a.1 a.2 b.1 b.2
    · intro h a ha b hb
      simpa [Matrix.toBlocks₁₂, hS_inv, e, disjointUnionEquiv] using
        congrFun (congrFun h ⟨a, ha⟩) ⟨b, hb⟩
  have h2 : (∀ (a : ι) (ha : a ∈ A) (b : ι) (hb : b ∈ B),
      condCovMatrix Γ (A ∪ B) C
        ⟨a, Finset.mem_union_left B ha⟩ ⟨b, Finset.mem_union_right A hb⟩ = 0) ↔
      S.toBlocks₁₂ = 0 := by
    constructor
    · intro h; ext a b
      simpa [Matrix.toBlocks₁₂, S, e, disjointUnionEquiv] using h a.1 a.2 b.1 b.2
    · intro h a ha b hb
      simpa [Matrix.toBlocks₁₂, S, e, disjointUnionEquiv] using
        congrFun (congrFun h ⟨a, ha⟩) ⟨b, hb⟩
  rw [h1, h2, ← block_offDiag_zero_iff_inv_offDiag_zero hS_pd]

/-- Extremal conditional independence $\mathbf{Y}_A \perp_e \mathbf{Y}_B \mid \mathbf{Y}_C$
depends only on the marginal variogram $\Gamma_{I,I}$ for any subset $I$ containing
$A \cup B \cup C$. -/
theorem extremalCondIndep_iff_marginal {ι : Type*} [DecidableEq ι]
    (Γ : Matrix ι ι ℝ) {I : Finset ι} (A' B' C' : Finset I) :
    ExtremalCondIndep (marginalVariogram Γ I) A' B' C' ↔
      ExtremalCondIndep Γ
        (A'.map ⟨Subtype.val, Subtype.val_injective⟩)
        (B'.map ⟨Subtype.val, Subtype.val_injective⟩)
        (C'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let emb : I ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let eqSub : ∀ S' : Finset I, ↥S' ≃ ↥(S'.map emb) := fun S' ↦
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦
        ⟨(Finset.mem_map (f := emb).mp y.2).choose,
          (Finset.mem_map (f := emb).mp y.2).choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact (Finset.mem_map (f := emb).mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2
      right_inv := fun y ↦ by
        apply Subtype.ext
        exact (Finset.mem_map (f := emb).mp y.2).choose_spec.2 }
  have hmarg : ∀ (S' : Finset I) (y : ι → ℝ),
      hrMarginalDensity (marginalVariogram Γ I) S' (fun x ↦ y x.1.1) =
        hrMarginalDensity Γ (S'.map emb) (fun x ↦ y x.1) := by
    intro S' y
    rw [hrMarginalDensity_def, hrMarginalDensity_def]
    have hvar : marginalVariogram (marginalVariogram Γ I) S' =
        (marginalVariogram Γ (S'.map emb)).submatrix (eqSub S') (eqSub S') := by
      ext a b; simp [eqSub]
    have hvec : (fun x : S' ↦ y x.1.1) = (fun x : ↥(S'.map emb) ↦ y x.1) ∘ eqSub S' := by
      ext x; rfl
    rw [hvar, hvec]
    exact hrExponentDensity_submatrix_equiv _ (eqSub S') _
  have hunion : (A' ∪ B' ∪ C').map emb = A'.map emb ∪ B'.map emb ∪ C'.map emb := by
    simp only [Finset.map_union]
  have hAC : (A' ∪ C').map emb = A'.map emb ∪ C'.map emb := by simp only [Finset.map_union]
  have hBC : (B' ∪ C').map emb = B'.map emb ∪ C'.map emb := by simp only [Finset.map_union]
  have hmarg_eq : ∀ {S₁ S₂ : Finset ι} (_ : S₁ = S₂) (y : ι → ℝ),
      hrMarginalDensity Γ S₁ (fun x ↦ y x.1) = hrMarginalDensity Γ S₂ (fun x ↦ y x.1) := by
    intro S₁ S₂ hS y
    subst hS; rfl
  rw [extremalCondIndep_def, extremalCondIndep_def]
  constructor
  · intro h y hy
    rw [mem_paretoSupport_iff] at hy
    have hy' : (fun x : ↥(A' ∪ B' ∪ C') ↦ y x.1.1) ∈ paretoSupport ↥(A' ∪ B' ∪ C') := by
      rw [mem_paretoSupport_iff]
      obtain ⟨⟨k, hk⟩, hpos⟩ := hy
      have hk' : k ∈ (A' ∪ B' ∪ C').map emb := hunion.symm ▸ hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hk'
      exact ⟨⟨x, hx⟩, hpos⟩
    have h1 := h (fun x : I ↦ y x.1) hy'
    rw [hmarg (A' ∪ B' ∪ C') y, hmarg C' y, hmarg (A' ∪ C') y, hmarg (B' ∪ C') y,
      hmarg_eq hunion y, hmarg_eq hAC y, hmarg_eq hBC y] at h1
    exact h1
  · intro h y hy
    rw [mem_paretoSupport_iff] at hy
    let yExt : ι → ℝ := fun x ↦ if hx : x ∈ I then y ⟨x, hx⟩ else 0
    have hyExt : ∀ x : I, yExt x.1 = y x := fun x ↦ by simp [yExt, x.2]
    have hy' : (fun x : ↥(A'.map emb ∪ B'.map emb ∪ C'.map emb) ↦ yExt x.1) ∈
        paretoSupport ↥(A'.map emb ∪ B'.map emb ∪ C'.map emb) := by
      rw [mem_paretoSupport_iff]
      obtain ⟨⟨x, hx⟩, hpos⟩ := hy
      refine ⟨⟨x.1, hunion ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩, ?_⟩
      simpa [hyExt x] using hpos
    have h1 := h yExt hy'
    have h1' : hrMarginalDensity Γ ((A' ∪ B' ∪ C').map emb) (fun x ↦ yExt x.1) *
          hrMarginalDensity Γ (C'.map emb) (fun x ↦ yExt x.1) =
        hrMarginalDensity Γ ((A' ∪ C').map emb) (fun x ↦ yExt x.1) *
          hrMarginalDensity Γ ((B' ∪ C').map emb) (fun x ↦ yExt x.1) := by
      rw [hmarg_eq hunion yExt, hmarg_eq hAC yExt, hmarg_eq hBC yExt]
      exact h1
    rw [← hmarg (A' ∪ B' ∪ C') yExt, ← hmarg C' yExt,
      ← hmarg (A' ∪ C') yExt, ← hmarg (B' ∪ C') yExt] at h1'
    simpa only [hyExt] using h1'

/-! ### 4. Lemma 2.1 and pairwise specialization -/

private def cmRowEquiv {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {C : Finset ι} (hiC : i ∉ C) (hjC : j ∉ C) :
    Option (Option C ⊕ Unit) ≃ ↥(C ∪ {i, j}) ⊕ Unit where
  toFun
    | none => Sum.inl ⟨j, Finset.mem_union_right C (by simp)⟩
    | some (Sum.inl none) => Sum.inl ⟨i, Finset.mem_union_right C (by simp)⟩
    | some (Sum.inl (some c)) => Sum.inl ⟨c.1, Finset.mem_union_left _ c.2⟩
    | some (Sum.inr u) => Sum.inr u
  invFun
    | Sum.inl x =>
      if h1 : x.1 = j then none
      else if h2 : x.1 = i then some (Sum.inl none)
      else
        have hxC : x.1 ∈ C := by
          rcases Finset.mem_union.mp x.2 with hC | hpair
          · exact hC
          · rcases Finset.mem_insert.mp hpair with hxi | hxj
            · exact absurd hxi h2
            · exact absurd (Finset.mem_singleton.mp hxj) h1
        some (Sum.inl (some ⟨x.1, hxC⟩))
    | Sum.inr u => some (Sum.inr u)
  left_inv x := by
    rcases x with _ | (⟨_ | c⟩ | ⟨⟩)
    · simp
    · simp [hij]
    · have hcj : c.1 ≠ j := fun h ↦ hjC (h ▸ c.2)
      have hci : c.1 ≠ i := fun h ↦ hiC (h ▸ c.2)
      simp [hcj, hci]
    · rfl
  right_inv y := by
    rcases y with ⟨x, hx⟩ | ⟨⟩
    · by_cases h1 : x = j
      · subst h1; simp
      · by_cases h2 : x = i
        · subst h2; simp [h1]
        · simp [h1, h2]
    · rfl

/-- Exact equivalence between $\Theta(C \cup \{i,j\})_{i,j} = 0$ and vanishing of the off-diagonal
Cayley–Menger minor $\det \mathrm{CM}(\Gamma_{C \cup \{i\}, C \cup \{j\}}) = 0$. -/
theorem marginalPrecision_eq_zero_iff_det_cayleyMengerSubmatrix_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {i j : ι} (hij : i ≠ j)
    {C : Finset ι} (hiC : i ∉ C) (hjC : j ∉ C) :
    marginalPrecision Γ (C ∪ {i, j})
        ⟨i, Finset.mem_union_right C (by simp)⟩
        ⟨j, Finset.mem_union_right C (by simp)⟩ = 0 ↔
      (cayleyMengerSubmatrix Γ
        (Option.elim' i Subtype.val : Option C → ι)
        (Option.elim' j Subtype.val : Option C → ι)).det = 0 := by
  let I : Finset ι := C ∪ {i, j}
  have hiI : i ∈ I := Finset.mem_union_right C (by simp)
  have hjI : j ∈ I := Finset.mem_union_right C (by simp)
  have : Nonempty I := ⟨⟨i, hiI⟩⟩
  have hΓ_I := isVariogram_marginalVariogram hΓ I
  let M : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ := cayleyMenger (marginalVariogram Γ I)
  let ui : I ⊕ Unit := Sum.inl ⟨i, hiI⟩
  let vj : I ⊕ Unit := Sum.inl ⟨j, hjI⟩
  have hne : ui ≠ vj := fun h ↦ hij (congrArg Subtype.val (Sum.inl.inj h))
  have hinv_iff : marginalPrecision Γ I ⟨i, hiI⟩ ⟨j, hjI⟩ = 0 ↔ M.adjugate ui vj = 0 := by
    rw [marginalPrecision_def, precisionMatrix_apply]
    change M⁻¹ ui vj = 0 ↔ M.adjugate ui vj = 0
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      mul_eq_zero, inv_eq_zero]
    exact or_iff_right (det_cayleyMenger_ne_zero hΓ_I)
  rw [hinv_iff, Matrix.adjugate_apply]
  let eRow := cmRowEquiv hij hiC hjC
  let eCol := eRow.trans (Equiv.swap ui vj)
  have heCol_none : eCol none = ui := by simp [eCol, eRow, cmRowEquiv, ui, vj]
  have heCol_sn : eCol (some (Sum.inl none)) = vj := by simp [eCol, eRow, cmRowEquiv, ui, vj]
  have hci_ne : ∀ c : C, (Sum.inl ⟨c.1, Finset.mem_union_left _ c.2⟩ : I ⊕ Unit) ≠ ui := by
    intro c h
    have h' : c.1 = i := congrArg Subtype.val (Sum.inl.inj h)
    exact hiC (h' ▸ c.2)
  have hcj_ne : ∀ c : C, (Sum.inl ⟨c.1, Finset.mem_union_left _ c.2⟩ : I ⊕ Unit) ≠ vj := by
    intro c h
    have h' : c.1 = j := congrArg Subtype.val (Sum.inl.inj h)
    exact hjC (h' ▸ c.2)
  have heCol_sc : ∀ c : C,
      eCol (some (Sum.inl (some c))) = Sum.inl ⟨c.1, Finset.mem_union_left _ c.2⟩ := fun c ↦ by
    simp [eCol, eRow, cmRowEquiv, Equiv.swap_apply_of_ne_of_ne (hci_ne c) (hcj_ne c)]
  have heCol_su : ∀ u : Unit, eCol (some (Sum.inr u)) = Sum.inr u := fun u ↦ by
    have h1 : (Sum.inr u : I ⊕ Unit) ≠ ui := Sum.inr_ne_inl
    have h2 : (Sum.inr u : I ⊕ Unit) ≠ vj := Sum.inr_ne_inl
    simp [eCol, eRow, cmRowEquiv, Equiv.swap_apply_of_ne_of_ne h1 h2]
  let A : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ := M.updateRow vj (Pi.single ui 1)
  let N : Matrix (Option (Option C ⊕ Unit)) (Option (Option C ⊕ Unit)) ℝ := A.submatrix eRow eCol
  have hN_det_A : N.det = -A.det := by
    have hN_eq : N = (A.submatrix id (Equiv.swap ui vj)).submatrix eRow eRow := by ext x y; rfl
    rw [hN_eq, Matrix.det_submatrix_equiv_self, Matrix.det_permute', Equiv.Perm.sign_swap hne]
    simp
  have hN_none_none : N none none = 1 := by simp [N, A, eRow, cmRowEquiv, heCol_none, vj]
  have hN_none_some : ∀ y, N none (some y) = 0 := fun y ↦ by
    have hne' : eCol (some y) ≠ ui := fun h ↦
      Option.some_ne_none y (eCol.injective (h.trans heCol_none.symm))
    simp [N, A, eRow, cmRowEquiv, vj, Pi.single_eq_of_ne hne']
  have hN_sub : N.submatrix some some =
      cayleyMengerSubmatrix Γ (Option.elim' i Subtype.val : Option C → ι)
        (Option.elim' j Subtype.val : Option C → ι) := by
    ext (x | ⟨⟩) (y | ⟨⟩)
    · rcases x with _ | cx <;> rcases y with _ | cy
      · simp [N, A, M, eRow, cmRowEquiv, heCol_sn, Matrix.updateRow_ne hne,
          cayleyMengerSubmatrix_def, ui, vj]
      · simp [N, A, M, eRow, cmRowEquiv, heCol_sc, Matrix.updateRow_ne hne,
          cayleyMengerSubmatrix_def, ui]
      · simp [N, A, M, eRow, cmRowEquiv, heCol_sn, Matrix.updateRow_ne (hcj_ne cx),
          cayleyMengerSubmatrix_def, vj]
      · simp [N, A, M, eRow, cmRowEquiv, heCol_sc, Matrix.updateRow_ne (hcj_ne cx),
          cayleyMengerSubmatrix_def]
    · rcases x with _ | cx
      · simp [N, A, M, eRow, cmRowEquiv, heCol_su, Matrix.updateRow_ne hne,
          cayleyMengerSubmatrix_def, ui]
      · simp [N, A, M, eRow, cmRowEquiv, heCol_su, Matrix.updateRow_ne (hcj_ne cx),
          cayleyMengerSubmatrix_def]
    · rcases y with _ | cy
      · simp [N, A, M, eRow, cmRowEquiv, heCol_sn, cayleyMengerSubmatrix_def, vj]
      · simp [N, A, M, eRow, cmRowEquiv, heCol_sc, cayleyMengerSubmatrix_def]
    · simp [N, A, M, eRow, cmRowEquiv, heCol_su, cayleyMengerSubmatrix_def]
  have hN_det_cm : N.det =
      (cayleyMengerSubmatrix Γ (Option.elim' i Subtype.val : Option C → ι)
        (Option.elim' j Subtype.val : Option C → ι)).det := by
    rw [Matrix.det_option_eq_submatrix_some, hN_none_none, mul_one, hN_sub]
    have h0 : (fun y ↦ N none (some y)) = 0 := funext hN_none_some
    rw [h0, zero_dotProduct, sub_zero]
  rw [← hN_det_cm, hN_det_A, neg_eq_zero]

/-- Exact equivalence between $\Theta(C \cup \{i,j\})_{i,j} = 0$ and vanishing of the off-diagonal
precision minor $\det \Theta_{\setminus(C \cup \{i\}), \setminus(C \cup \{j\})} = 0$. -/
theorem marginalPrecision_eq_zero_iff_det_precisionMatrix_submatrix_eq_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ)
    {i j : ι} {C : Finset ι} :
    marginalPrecision Γ (C ∪ {i, j})
        ⟨i, Finset.mem_union_right C (by simp)⟩
        ⟨j, Finset.mem_union_right C (by simp)⟩ = 0 ↔
      ((precisionMatrix Γ).submatrix
        (Option.elim' j Subtype.val : Option ↥((C ∪ {i, j})ᶜ) → ι)
        (Option.elim' i Subtype.val : Option ↥((C ∪ {i, j})ᶜ) → ι)).det = 0 := by
  let I : Finset ι := C ∪ {i, j}
  have hiI : i ∈ I := Finset.mem_union_right C (by simp)
  have hjI : j ∈ I := Finset.mem_union_right C (by simp)
  have hI : I.Nonempty := ⟨i, hiI⟩
  have : Nonempty ι := ⟨i⟩
  let K : Finset ι := Iᶜ
  let D : Matrix K K ℝ := (precisionMatrix Γ).submatrix Subtype.val Subtype.val
  have hD_pd : D.PosDef := by
    refine posDef_precisionMatrix_submatrix hΓ Subtype.val_injective ⟨i, ?_⟩
    rintro ⟨⟨k, hk⟩, h⟩
    have hk' : k = i := h
    exact Finset.mem_compl.mp hk (hk' ▸ hiI)
  let _ : Invertible D := (isUnit_of_posDef hD_pd).invertible
  let e : Unit ⊕ K ≃ Option K :=
    { toFun | Sum.inl () => none | Sum.inr k => some k
      invFun | none => Sum.inl () | some k => Sum.inr k
      left_inv := fun x ↦ by rcases x with ⟨⟩ | k <;> rfl
      right_inv := fun x ↦ by rcases x with _ | k <;> rfl }
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ precisionMatrix Γ j i
  let B : Matrix Unit K ℝ := Matrix.of fun _ k ↦ precisionMatrix Γ j k.1
  let Cmat : Matrix K Unit ℝ := Matrix.of fun k _ ↦ precisionMatrix Γ k.1 i
  have hsub : ((precisionMatrix Γ).submatrix
      (Option.elim' j Subtype.val : Option K → ι)
      (Option.elim' i Subtype.val : Option K → ι)).submatrix e e =
      Matrix.fromBlocks A B Cmat D := by
    ext (⟨⟩ | k₁) (⟨⟩ | k₂) <;> simp [e, A, B, Cmat, D]
  have hdet : ((precisionMatrix Γ).submatrix
      (Option.elim' j Subtype.val : Option K → ι)
      (Option.elim' i Subtype.val : Option K → ι)).det =
      D.det * marginalPrecision Γ I ⟨j, hjI⟩ ⟨i, hiI⟩ := by
    rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks₂₂,
      Matrix.invOf_eq_nonsing_inv, Matrix.det_unique (A := A - B * D⁻¹ * Cmat)]
    congr 1
    rw [marginalPrecision_eq_schur hΓ hI]
    simp only [Matrix.sub_apply, Matrix.mul_apply, A, B, Cmat, D, submatrix_apply, of_apply]
    rfl
  have hsymm : marginalPrecision Γ I ⟨j, hjI⟩ ⟨i, hiI⟩ =
      marginalPrecision Γ I ⟨i, hiI⟩ ⟨j, hjI⟩ := by
    rw [marginalPrecision_def]
    exact (isSymm_precisionMatrix (isVariogram_marginalVariogram hΓ I).isSymm).apply
      ⟨i, hiI⟩ ⟨j, hjI⟩
  rw [hdet, hsymm, mul_eq_zero, iff_false_intro hD_pd.det_pos.ne', false_or]

/-- **Lemma 2.1 (`\label{LEM:APPENDIXCEGR}`, `arxiv_v1.tex:281-289`)**:
four-way equivalence between $Y_i \perp_e Y_j \mid \mathbf{Y}_C$, $\Theta(Cij)_{ij} = 0$,
$\det \mathrm{CM}(\Gamma_{Ci,Cj}) = 0$, and $\det \Theta_{\setminus Ci, \setminus Cj} = 0$. -/
theorem lemma_appendixCEGR_tfae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {i j : ι} (hij : i ≠ j)
    {C : Finset ι} (hC : C.Nonempty) (hiC : i ∉ C) (hjC : j ∉ C) :
    List.TFAE
      [ ExtremalCondIndep Γ {i} {j} C,
        marginalPrecision Γ (C ∪ {i, j})
          ⟨i, Finset.mem_union_right C (by simp)⟩
          ⟨j, Finset.mem_union_right C (by simp)⟩ = 0,
        (cayleyMengerSubmatrix Γ
          (Option.elim' i Subtype.val : Option C → ι)
          (Option.elim' j Subtype.val : Option C → ι)).det = 0,
        ((precisionMatrix Γ).submatrix
          (Option.elim' j Subtype.val : Option ↥((C ∪ {i, j})ᶜ) → ι)
          (Option.elim' i Subtype.val : Option ↥((C ∪ {i, j})ᶜ) → ι)).det = 0 ] := by
  have h12 : ExtremalCondIndep Γ {i} {j} C ↔
      marginalPrecision Γ (C ∪ {i, j})
        ⟨i, Finset.mem_union_right C (by simp)⟩
        ⟨j, Finset.mem_union_right C (by simp)⟩ = 0 := by
    have hdisj_ij : Disjoint ({i} : Finset ι) {j} := Finset.disjoint_singleton.mpr hij
    have hdisj_iC : Disjoint ({i} : Finset ι) C := Finset.disjoint_singleton_left.mpr hiC
    have hdisj_jC : Disjoint ({j} : Finset ι) C := Finset.disjoint_singleton_left.mpr hjC
    rw [extremalCondIndep_iff_marginalPrecision_offDiag_eq_zero hΓ hC hdisj_ij hdisj_iC hdisj_jC]
    let eSet : ↥(({i} : Finset ι) ∪ {j} ∪ C) ≃ ↥(C ∪ {i, j}) :=
      Equiv.subtypeEquivRight fun x ↦ by
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        tauto
    have hmp : marginalPrecision Γ (({i} : Finset ι) ∪ {j} ∪ C) =
        (marginalPrecision Γ (C ∪ {i, j})).submatrix eSet eSet := by
      have hmv : marginalVariogram Γ (({i} : Finset ι) ∪ {j} ∪ C) =
          (marginalVariogram Γ (C ∪ {i, j})).submatrix eSet eSet := by
        ext a b
        rw [marginalVariogram_apply, Matrix.submatrix_apply, marginalVariogram_apply]
        rfl
      rw [marginalPrecision_def, hmv, precisionMatrix_submatrix_equiv, ← marginalPrecision_def]
    constructor
    · intro h
      have h0 := h i (Finset.mem_singleton_self i) j (Finset.mem_singleton_self j)
      rw [hmp] at h0
      exact h0
    · intro h a ha b hb
      rcases Finset.mem_singleton.mp ha with rfl
      rcases Finset.mem_singleton.mp hb with rfl
      rw [hmp]
      exact h
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := marginalPrecision_eq_zero_iff_det_cayleyMengerSubmatrix_eq_zero hΓ hij hiC hjC
  tfae_have 2 ↔ 4 := marginalPrecision_eq_zero_iff_det_precisionMatrix_submatrix_eq_zero hΓ
  tfae_finish

/-- Pairwise specialization (`arxiv_v1.tex:292`):
$Y_i \perp_e Y_j \mid \mathbf{Y}_{\setminus ij} \iff \Theta_{ij} = 0$. -/
theorem extremalCondIndep_pair_compl_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Matrix ι ι ℝ} (hΓ : IsVariogram Γ) {i j : ι} (hij : i ≠ j)
    (hC : (Finset.univ \ ({i, j} : Finset ι)).Nonempty) :
    ExtremalCondIndep Γ {i} {j} (Finset.univ \ {i, j}) ↔ precisionMatrix Γ i j = 0 := by
  let C : Finset ι := Finset.univ \ {i, j}
  have hiC : i ∉ C := by simp [C]
  have hjC : j ∉ C := by simp [C]
  have h12 := (lemma_appendixCEGR_tfae hΓ hij hC hiC hjC).out 1 2
  rw [h12]
  have huniv : C ∪ {i, j} = Finset.univ := by ext x; simp [C]
  let e : ↥(C ∪ {i, j}) ≃ ι :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, huniv ▸ Finset.mem_univ x⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  have hmv : marginalVariogram Γ (C ∪ {i, j}) = Γ.submatrix e e := by
    ext a b; simp [e]
  have hmp : marginalPrecision Γ (C ∪ {i, j}) = (precisionMatrix Γ).submatrix e e := by
    rw [marginalPrecision_def, hmv, precisionMatrix_submatrix_equiv]
  rw [hmp]
  rfl

/-! ### 5. Example 1 (`\label{example: four-cycle}`, `arxiv_v1.tex:296-309`) -/

/-- The undirected four-cycle graph $C_4$ on `Fin 4` with edges $0\text{--}1$, $1\text{--}2$,
$2\text{--}3$, $3\text{--}0$ (`arxiv_v1.tex:296-309`). -/
def fourCycleGraph : SimpleGraph (Fin 4) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance instDecidableRelFourCycleGraphAdj : DecidableRel fourCycleGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1))

@[simp]
theorem fourCycleGraph_adj (i j : Fin 4) :
    fourCycleGraph.Adj i j ↔ j = i + 1 ∨ i = j + 1 := by rfl

/-- Explicit unit-weight four-cycle effective-resistance variogram witness:
$\Gamma_{ij} = 3/4$ on edges of $C_4$, $\Gamma_{ij} = 1$ on diagonals, and $\Gamma_{ii} = 0$. -/
def fourCycleVariogram : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 3 / 4, 1, 3 / 4;
     3 / 4, 0, 3 / 4, 1;
     1, 3 / 4, 0, 3 / 4;
     3 / 4, 1, 3 / 4, 0]

theorem fourCycleVariogram_def :
    fourCycleVariogram =
      !![0, 3 / 4, 1, 3 / 4;
         3 / 4, 0, 3 / 4, 1;
         1, 3 / 4, 0, 3 / 4;
         3 / 4, 1, 3 / 4, 0] := by rfl

/-- `fourCycleVariogram` is a valid variogram in $\mathcal{D}^4$. -/
theorem isVariogram_fourCycleVariogram : IsVariogram fourCycleVariogram := by
  rw [isVariogram_def]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [fourCycleVariogram]
  · intro i
    fin_cases i <;> simp [fourCycleVariogram]
  · intro x hx horth
    have hsum : x 0 + x 1 + x 2 + x 3 = 0 := by
      simpa [onesVec_dotProduct, Fin.sum_univ_four] using horth
    have hquad : x ⬝ᵥ (fourCycleVariogram *ᵥ x) =
        (3 / 4 : ℝ) * (x 0 + x 1 + x 2 + x 3) ^ 2 -
          (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
          (1 / 4 : ℝ) * ((x 0 - x 2) ^ 2 + (x 1 - x 3) ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_four, fourCycleVariogram]
      ring
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      by_contra hle
      push Not at hle
      have s0 := sq_nonneg (x 0); have s1 := sq_nonneg (x 1)
      have s2 := sq_nonneg (x 2); have s3 := sq_nonneg (x 3)
      have h0 : x 0 = 0 := by nlinarith
      have h1 : x 1 = 0 := by nlinarith
      have h2 : x 2 = 0 := by nlinarith
      have h3 : x 3 = 0 := by nlinarith
      apply hx; ext i; fin_cases i <;> assumption
    rw [hquad, hsum]
    nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 3)]

/-- Closed-form inverse of $\mathrm{CM}(\text{fourCycleVariogram})$. -/
private theorem inv_cayleyMenger_fourCycleVariogram :
    (cayleyMenger fourCycleVariogram)⁻¹ =
      Matrix.blockBorder
        !![(2 : ℝ), -1, 0, -1;
           -1, 2, -1, 0;
           0, -1, 2, -1;
           -1, 0, -1, 2]
        (fun _ : Fin 4 ↦ (1 / 4 : ℝ))
        (5 / 16 : ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext (i | ⟨⟩) (j | ⟨⟩)
  · fin_cases i <;> fin_cases j <;>
      simp [fourCycleVariogram, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_four] <;> norm_num
  · fin_cases i <;>
      simp [fourCycleVariogram, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_four] <;> norm_num
  · fin_cases j <;>
      simp [fourCycleVariogram, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_four] <;> norm_num
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Explicit precision matrix of `fourCycleVariogram` (the unit-weight graph Laplacian of $C_4$). -/
theorem precisionMatrix_fourCycleVariogram :
    precisionMatrix fourCycleVariogram =
      !![(2 : ℝ), -1, 0, -1;
         -1, 2, -1, 0;
         0, -1, 2, -1;
         -1, 0, -1, 2] := by
  ext i j
  rw [precisionMatrix_apply, inv_cayleyMenger_fourCycleVariogram]
  simp

/-- Explicit resistance curvature of `fourCycleVariogram`: $\mathbf{p} = (1/4, 1/4, 1/4, 1/4)$. -/
theorem resistanceCurvature_fourCycleVariogram :
    resistanceCurvature fourCycleVariogram = fun _ : Fin 4 ↦ (1 / 4 : ℝ) := by
  ext i
  rw [resistanceCurvature_apply, inv_cayleyMenger_fourCycleVariogram]
  simp

/-- Explicit resistance radius of `fourCycleVariogram`: $\sigma^2 = 5/16$. -/
theorem resistanceRadius_fourCycleVariogram :
    resistanceRadius fourCycleVariogram = (5 / 16 : ℝ) := by
  rw [resistanceRadius_def, inv_cayleyMenger_fourCycleVariogram]
  simp

/-- `fourCycleVariogram` is $\mathrm{EMTP}_2$. -/
theorem isEMTP2_fourCycleVariogram : IsEMTP2 fourCycleVariogram := by
  rw [isEMTP2_iff, precisionMatrix_fourCycleVariogram]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `fourCycleVariogram` has strictly positive resistance curvature at every coordinate. -/
theorem resistanceCurvature_fourCycleVariogram_pos (i : Fin 4) :
    0 < resistanceCurvature fourCycleVariogram i := by
  rw [resistanceCurvature_fourCycleVariogram]
  norm_num

end Papers.arxiv_2601_21931

end
