module

public import Papers.arxiv_2603_00419.StationaryConvergence

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Eigenstructure Analysis of the Odd IBS Preconditioned Matrices (`IBS1` and `IBS3`)

This module formalizes the real and complex spectral analysis and eigenspace structure of the
odd-indexed inexact block-splitting preconditioned matrices `M₁⁻¹ A` (`ibs1PrecondMatrix`) and
`M₃⁻¹ A` (`ibs3PrecondMatrix`) for `3 × 3` block indefinite least squares systems:

1. **Reality and `(0, 2)` enclosure of complex eigenvalues**: under `Phat.PosDef` alone, every
   complex eigenvalue `μ` of `ibs1PrecondMatrix` and `ibs3PrecondMatrix` satisfies `μ.im = 0`;
   under the stationary convergence hypotheses, every eigenvalue is real and lies in `(0, 2)`.
2. **Eigenspace independence and dimension splitting**: for any finite square real matrix `T`,
   `eigenspace T.mulVecLin 1` is disjoint from `⨆ μ ≠ 1, eigenspace T.mulVecLin μ`, so total
   eigenvector dimension splits as `finrank(eigenspace 1) + h`.
3. **Eigenstructure of `ibs1PrecondMatrix`**: unit-eigenspace characterization `y = 0 ∧
   A₂ᵀ *ᵥ z = 0`, linear equivalence `(ι₁ → ℝ) × ker A₂ᵀ`, basis lifting, exact multiplicity
   `card ι₁ + card ι₃ - A₂.rank`, non-unit submodule `ibsQuadraticSubmodule`, individual bound
   `h_μ ≤ card ι₂`, and sharp total non-unit bound `h ≤ card ι₂ + A₂.rank`.
4. **Eigenstructure of `ibs3PrecondMatrix`**: unit-eigenspace characterization `A₂ *ᵥ y = 0 ∧
   (Phat - A₁ᵀ A₁) *ᵥ y = A₂ᵀ *ᵥ z`, general multiplicity `card ι₁ + card ι₃ - A₂.rank +
   finrank (ibs3UnitMidSubmodule A₁ A₂ Phat)`, positive-semidefinite decoupling to
   `(Phat - A₁ᵀ A₁) *ᵥ y = 0 ∧ A₂ *ᵥ y = 0 ∧ A₂ᵀ *ᵥ z = 0` with `3`-way basis lifting, exact
   `BS3` (`Phat = A₁ᵀ A₁`) formula `card ι₁ + card ι₃ + card ι₂ - 2 * A₂.rank`, and non-unit
   characterization `x = -A₁ *ᵥ y`, `z = (μ - 1)⁻¹ • (A₂ *ᵥ y)` with `h ≤ card ι₂ + A₂.rank`.
5. **Non-degenerate counterexamples**: `Fin 2 × Fin 2 × Fin 2` witnesses satisfying all standing
   and local positive-definiteness assumptions with `h = 4 > 2 = card ι₂` (`IBS1`/`IBS3`) and unit
   multiplicity `3 ≠ 4` (`IBS3`).

## Main declarations

- **Complex eigenvalue reality and `(0, 2)` interval enclosure**:
  `im_eq_zero_of_mem_spectrum_ibs1PrecondMatrix`,
  `im_eq_zero_of_mem_spectrum_ibs3PrecondMatrix`,
  `eigenvalue_ibs1PrecondMatrix_mem_Ioo`, `eigenvalue_ibs3PrecondMatrix_mem_Ioo`,
  `eigenvalue_ibs1PrecondMatrix_mem_Ioo_of_sub_posSemidef`,
  `eigenvalue_ibs3PrecondMatrix_mem_Ioo_of_sub_posSemidef`.
- **General eigenspace decomposition helpers**:
  `disjoint_eigenspace_mulVecLin_one_iSup_ne_one`,
  `finrank_iSup_eigenspace_mulVecLin_eq_add`,
  `finrank_eigenspace_mulVecLin_le_iSup_ne_one`.
- **Eigenstructure of `ibs1PrecondMatrix`**:
  `ibs1PrecondMatrix_mulVec_eq_smul_iff`, `mem_eigenspace_ibs1PrecondMatrix_one_iff`,
  `ibs1UnitEigenspaceEquiv`, `linearIndependent_span_ibs1UnitEigenvectors`,
  `rank_le_card_height_and_finrank_ker_transpose`,
  `finrank_eigenspace_ibs1PrecondMatrix_one`,
  `ibsQuadraticSubmodule`, `ibsQuadraticSubmodule_def`,
  `mem_ibsQuadraticSubmodule_iff`, `mem_eigenspace_ibs1PrecondMatrix_ne_one_iff`,
  `ibs1NonUnitEigenspaceEquiv`, `linearIndependent_ibs1NonUnitEigenvectors`,
  `linearIndependent_span_ibs1NonUnitEigenvectors`,
  `finrank_eigenspace_ibs1PrecondMatrix_ne_one_le`,
  `ibs1PrecondMatrix_eigenstructure_of_posDef`, `ibs1PrecondMatrix_eigenstructure`.
- **Eigenstructure of `ibs3PrecondMatrix`**:
  `ibs3PrecondMatrix_mulVec_eq_smul_iff`, `mem_eigenspace_ibs3PrecondMatrix_one_iff`,
  `ibs3UnitMidSubmodule`, `ibs3UnitMidSubmodule_def`,
  `mem_ibs3UnitMidSubmodule_iff`, `finrank_eigenspace_ibs3PrecondMatrix_one`,
  `ibs3_unit_blocks_iff_of_sub_posSemidef`,
  `mem_eigenspace_ibs3PrecondMatrix_one_iff_of_sub_posSemidef`,
  `ibs3UnitMidSubmodule_eq_of_sub_posSemidef`,
  `ibs3UnitEigenspaceEquivOfPosSemidef`,
  `linearIndependent_span_ibs3UnitEigenvectors_of_sub_posSemidef`,
  `finrank_eigenspace_ibs3PrecondMatrix_one_of_sub_posSemidef`,
  `finrank_eigenspace_ibs3PrecondMatrix_one_self`,
  `finrank_eigenspace_ibs3PrecondMatrix_one_self_of_ils_posDef`,
  `mem_eigenspace_ibs3PrecondMatrix_ne_one_iff`, `ibs3NonUnitEigenspaceEquiv`,
  `linearIndependent_ibs3NonUnitEigenvectors`,
  `linearIndependent_span_ibs3NonUnitEigenvectors`,
  `finrank_eigenspace_ibs3PrecondMatrix_ne_one_le`,
  `ibs3PrecondMatrix_eigenstructure_of_isUnit`, `ibs3PrecondMatrix_eigenstructure`.
- **Counterexamples**:
  `theorprec1_3_nonunit_count_counterexample`,
  `theorprec3_unit_multiplicity_counterexample`.

## Source correspondence

Corresponds to Mohaddese Kaveh Shaldehi and Davod Khojasteh Salkuyeh, *"Inexact versions of
several block-splitting preconditioners for indefinite least squares problems"*
(`arXiv:2603.00419`, `Kaveh-Salkuyeh-Rev2.tex`):
- Section 3 (`\label{sec.3}`), Theorem 3.1 (`\label{Theorprec1}`, lines 437–503), including
  `\eqref{precsystem1block}`, `\eqref{precsystem1}`, `\eqref{precsystem1.1}`,
  `\eqref{precsystem1.2}`, and `\eqref{relationprec1}`:
  `im_eq_zero_of_mem_spectrum_ibs1PrecondMatrix`,
  `eigenvalue_ibs1PrecondMatrix_mem_Ioo`, `mem_eigenspace_ibs1PrecondMatrix_one_iff`,
  `ibs1UnitEigenspaceEquiv`, `linearIndependent_span_ibs1UnitEigenvectors`,
  `finrank_eigenspace_ibs1PrecondMatrix_one`, `ibsQuadraticSubmodule`,
  `mem_eigenspace_ibs1PrecondMatrix_ne_one_iff`, `ibs1NonUnitEigenspaceEquiv`,
  `linearIndependent_ibs1NonUnitEigenvectors`,
  `finrank_eigenspace_ibs1PrecondMatrix_ne_one_le`,
  `ibs1PrecondMatrix_eigenstructure`.
- Section 3 (`\label{sec.3}`), Theorem 3.3 (`\label{Theorprec3}`, lines 527–535 and 547):
  `im_eq_zero_of_mem_spectrum_ibs3PrecondMatrix`,
  `eigenvalue_ibs3PrecondMatrix_mem_Ioo`, `mem_eigenspace_ibs3PrecondMatrix_one_iff`,
  `ibs3UnitMidSubmodule`, `finrank_eigenspace_ibs3PrecondMatrix_one`,
  `ibs3_unit_blocks_iff_of_sub_posSemidef`, `ibs3UnitEigenspaceEquivOfPosSemidef`,
  `linearIndependent_span_ibs3UnitEigenvectors_of_sub_posSemidef`,
  `finrank_eigenspace_ibs3PrecondMatrix_one_of_sub_posSemidef`,
  `finrank_eigenspace_ibs3PrecondMatrix_one_self`,
  `mem_eigenspace_ibs3PrecondMatrix_ne_one_iff`, `ibs3NonUnitEigenspaceEquiv`,
  `linearIndependent_ibs3NonUnitEigenvectors`,
  `finrank_eigenspace_ibs3PrecondMatrix_ne_one_le`,
  `ibs3PrecondMatrix_eigenstructure`.
-/

public section

namespace Papers.arxiv_2603_00419

open Matrix

/-! ### 1. Private Helpers -/

section PrivateHelpers

private lemma isSymm_transpose_mul_self_real {m n : Type*} [Fintype m] (B : Matrix m n ℝ) :
    (Bᵀ * B).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

private lemma posSemidef_transpose_mul_self_real {m n : Type*} [Fintype m] [Finite n]
    (B : Matrix m n ℝ) : (Bᵀ * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B

private lemma map_ofReal_transpose_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (y : n → ℂ) :
    Bᵀ.map Complex.ofReal *ᵥ (B.map Complex.ofReal *ᵥ y) =
      (Bᵀ * B).map Complex.ofReal *ᵥ y := by
  have hmul : Bᵀ.map Complex.ofReal * B.map Complex.ofReal = (Bᵀ * B).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [mulVec_mulVec, hmul]

private lemma inv_mul_mulVec_eq_smul_iff {I : Type*} [Fintype I] [DecidableEq I]
    {M A : Matrix I I ℝ} (hM : IsUnit M) (μ : ℝ) (v : I → ℝ) :
    (M⁻¹ * A) *ᵥ v = μ • v ↔ A *ᵥ v = μ • (M *ᵥ v) := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congr_arg (M *ᵥ ·) h
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv M hdet, Matrix.one_mul,
      mulVec_smul] at hmul
  · have hmul := congr_arg (M⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec] at hmul

private lemma im_eq_zero_of_ibs_odd_precond_blocks
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {y : ι₂ → ℂ} {z : ι₃ → ℂ} (hy : y ≠ 0) {μ : ℂ}
    (hmid : (A₁ᵀ * A₁).map Complex.ofReal *ᵥ y + A₂ᵀ.map Complex.ofReal *ᵥ z =
      μ • (Phat.map Complex.ofReal *ᵥ y))
    (hbot : A₂.map Complex.ofReal *ᵥ y + z = μ • z) :
    μ.im = 0 := by
  have hz_rel : (1 - μ) • z = -(A₂.map Complex.ofReal *ᵥ y) := by
    calc (1 - μ) • z = z - μ • z := by rw [sub_smul, one_smul]
      _ = z - (A₂.map Complex.ofReal *ᵥ y + z) := by rw [← hbot]
      _ = -(A₂.map Complex.ofReal *ᵥ y) := by abel
  have hmid_sub :
      (A₁ᵀ * A₁).map Complex.ofReal *ᵥ y - μ • (Phat.map Complex.ofReal *ᵥ y) =
        -(A₂ᵀ.map Complex.ofReal *ᵥ z) := by
    calc (A₁ᵀ * A₁).map Complex.ofReal *ᵥ y - μ • (Phat.map Complex.ofReal *ᵥ y)
        = ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ y + A₂ᵀ.map Complex.ofReal *ᵥ z) -
            A₂ᵀ.map Complex.ofReal *ᵥ z - μ • (Phat.map Complex.ofReal *ᵥ y) := by abel
      _ = -(A₂ᵀ.map Complex.ofReal *ᵥ z) := by rw [hmid]; abel
  have hquad_vec :
      (1 - μ) • ((A₁ᵀ * A₁).map Complex.ofReal *ᵥ y - μ • (Phat.map Complex.ofReal *ᵥ y)) =
        (A₂ᵀ * A₂).map Complex.ofReal *ᵥ y := by
    rw [hmid_sub, smul_neg, ← mulVec_smul, hz_rel, mulVec_neg, neg_neg,
      map_ofReal_transpose_mul_mulVec]
  have hdot := congr_arg (star y ⬝ᵥ ·) hquad_vec
  have hsymP : Phat.IsSymm := hPhat.isHermitian.isSymm
  have hsymA₁ : (A₁ᵀ * A₁).IsSymm := isSymm_transpose_mul_self_real A₁
  have hsymA₂ : (A₂ᵀ * A₂).IsSymm := isSymm_transpose_mul_self_real A₂
  rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hsymA₁.star_dotProduct_map_ofReal_mulVec_eq_ofReal,
    hsymP.star_dotProduct_map_ofReal_mulVec_eq_ofReal,
    hsymA₂.star_dotProduct_map_ofReal_mulVec_eq_ofReal] at hdot
  set πhat : ℝ := complexQuadForm Phat y
  set π : ℝ := complexQuadForm (A₁ᵀ * A₁) y
  set α₂ : ℝ := complexQuadForm (A₂ᵀ * A₂) y
  have hπhat_pos : 0 < πhat := hPhat.complexQuadForm_pos hy
  have hα₂_nn : 0 ≤ α₂ := (posSemidef_transpose_mul_self_real A₂).complexQuadForm_nonneg y
  have hpoly :
      (πhat : ℂ) * μ ^ 2 - ((πhat + π : ℝ) : ℂ) * μ + ((π - α₂ : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination hdot
  have hre : πhat * (μ.re ^ 2 - μ.im ^ 2) - (πhat + π) * μ.re + (π - α₂) = 0 := by
    have h := congr_arg Complex.re hpoly
    simpa [sq, Complex.mul_re, Complex.sub_re, Complex.add_re] using h
  have him : μ.im * (2 * πhat * μ.re - (πhat + π)) = 0 := by
    have h := congr_arg Complex.im hpoly
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] at h
    linarith
  by_contra hb
  have hlin : 2 * πhat * μ.re - (πhat + π) = 0 := (mul_eq_zero.mp him).resolve_left hb
  have hsum_zero : 4 * πhat ^ 2 * μ.im ^ 2 + (πhat - π) ^ 2 + 4 * πhat * α₂ = 0 := by
    linear_combination (2 * πhat * μ.re - (πhat + π)) * hlin - 4 * πhat * hre
  have hpos : 0 < 4 * πhat ^ 2 * μ.im ^ 2 := by positivity
  nlinarith [sq_nonneg (πhat - π)]

private lemma re_mem_Ioo_zero_two_of_im_eq_zero_of_norm_sub_one_lt_one {μ : ℂ}
    (him : μ.im = 0) (hdisk : ‖μ - 1‖ < 1) : μ.re ∈ Set.Ioo 0 2 := by
  have hμ_eq : μ = (μ.re : ℂ) := by symm; simpa [him] using Complex.re_add_im μ
  rw [hμ_eq, show (μ.re : ℂ) - 1 = ((μ.re - 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_lt] at hdisk
  exact ⟨by linarith, by linarith⟩

private lemma linearIndependent_vec3_of_mid {ι₁ ι₂ ι₃ κ : Type*}
    (x_fam : κ → ι₁ → ℝ) {y_fam : κ → ι₂ → ℝ} (z_fam : κ → ι₃ → ℝ)
    (hlin : LinearIndependent ℝ y_fam) :
    LinearIndependent ℝ (fun i ↦ vec3 (x_fam i) (y_fam i) (z_fam i)) := by
  let projMid : ((ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) →ₗ[ℝ] (ι₂ → ℝ) :=
    { toFun := fun v j ↦ v (Sum.inl (Sum.inr j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : (projMid ∘ fun i ↦ vec3 (x_fam i) (y_fam i) (z_fam i)) = y_fam := by
    ext i j; simp [projMid]
  have hlin' : LinearIndependent ℝ (projMid ∘ fun i ↦ vec3 (x_fam i) (y_fam i) (z_fam i)) := by
    rwa [hcomp]
  exact LinearIndependent.of_comp projMid hlin'

private lemma linearIndependent_and_span_eq_of_basis_subtype
    {V κ : Type*} [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ V}
    (b : Module.Basis κ ℝ ↥S) {f : κ → V} (hf : ∀ k, f k = (b k : V)) :
    LinearIndependent ℝ f ∧ Submodule.span ℝ (Set.range f) = S := by
  have hf_comp : f = S.subtype ∘ b := funext hf
  refine ⟨?_, ?_⟩
  · rw [hf_comp]
    exact b.linearIndependent.map' S.subtype S.ker_subtype
  · calc Submodule.span ℝ (Set.range f)
        = Submodule.span ℝ (S.subtype '' Set.range b) := by rw [hf_comp, Set.range_comp]
      _ = (Submodule.span ℝ (Set.range b)).map S.subtype := (Submodule.map_span S.subtype _).symm
      _ = (⊤ : Submodule ℝ ↥S).map S.subtype := by rw [b.span_eq]
      _ = S := S.map_subtype_top

end PrivateHelpers

/-! ### 2. Reality and `(0, 2)` Interval Enclosure of Complex Eigenvalues -/

section ComplexEigenvalueReality

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- When `Phat` is symmetric positive definite, every complex eigenvalue `μ` of
`ibs1PrecondMatrix A₁ A₂ Phat` is purely real (`μ.im = 0`). -/
theorem im_eq_zero_of_mem_spectrum_ibs1PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {μ : ℂ}
    (hμ_mem : μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 := by
  by_cases hμ : μ = 1
  · simp [hμ]
  · obtain ⟨v, hv, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
    rw [ibs1PrecondMatrix_map_ofReal_mulVec_eq_smul_iff A₁ A₂ hPhat.isUnit] at heig
    rw [← vec3_surjective v] at hv heig
    set x := fun i ↦ v (Sum.inl (Sum.inl i))
    set y := fun j ↦ v (Sum.inl (Sum.inr j))
    set z := fun k ↦ v (Sum.inr k)
    rw [ilsBlockMatrix_map_ofReal_mulVec_vec3, ibs1M_map_ofReal_mulVec_vec3, vec3_smul,
      vec3_ext_iff] at heig
    rcases heig with ⟨htop, hmid, hbot⟩
    have hy : y ≠ 0 := fun hy0 ↦ hv <| by
      rw [hy0, mulVec_zero, add_zero] at htop
      rw [hy0, mulVec_zero, zero_add] at hbot
      have hx0 : x = 0 := (smul_eq_zero.mp
        (show (1 - μ) • x = 0 by rw [sub_smul, one_smul, ← htop, sub_self])).resolve_left
        (sub_ne_zero.mpr (Ne.symm hμ))
      have hz0 : z = 0 := (smul_eq_zero.mp
        (show (1 - μ) • z = 0 by rw [sub_smul, one_smul, ← hbot, sub_self])).resolve_left
        (sub_ne_zero.mpr (Ne.symm hμ))
      exact vec3_eq_zero_iff.mpr ⟨hx0, hy0, hz0⟩
    exact im_eq_zero_of_ibs_odd_precond_blocks hPhat hy hmid hbot

/-- When `Phat` is symmetric positive definite, every complex eigenvalue `μ` of
`ibs3PrecondMatrix A₁ A₂ Phat` is purely real (`μ.im = 0`). -/
theorem im_eq_zero_of_mem_spectrum_ibs3PrecondMatrix
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) {μ : ℂ}
    (hμ_mem : μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 := by
  by_cases hμ : μ = 1
  · simp [hμ]
  · obtain ⟨v, hv, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
    rw [ibs3PrecondMatrix_map_ofReal_mulVec_eq_smul_iff A₁ A₂ hPhat.isUnit] at heig
    rw [← vec3_surjective v] at hv heig
    set x := fun i ↦ v (Sum.inl (Sum.inl i))
    set y := fun j ↦ v (Sum.inl (Sum.inr j))
    set z := fun k ↦ v (Sum.inr k)
    rw [ilsBlockMatrix_map_ofReal_mulVec_vec3, ibs3M_map_ofReal_mulVec_vec3, vec3_smul,
      vec3_ext_iff] at heig
    rcases heig with ⟨htop, hmid, hbot⟩
    have hy : y ≠ 0 := fun hy0 ↦ hv <| by
      rw [hy0, mulVec_zero, add_zero] at htop
      rw [hy0, mulVec_zero, zero_add] at hbot
      have hx0 : x = 0 := (smul_eq_zero.mp
        (show (1 - μ) • x = 0 by rw [sub_smul, one_smul, ← htop, sub_self])).resolve_left
        (sub_ne_zero.mpr (Ne.symm hμ))
      have hz0 : z = 0 := (smul_eq_zero.mp
        (show (1 - μ) • z = 0 by rw [sub_smul, one_smul, ← hbot, sub_self])).resolve_left
        (sub_ne_zero.mpr (Ne.symm hμ))
      exact vec3_eq_zero_iff.mpr ⟨hx0, hy0, hz0⟩
    exact im_eq_zero_of_ibs_odd_precond_blocks hPhat hy hmid hbot

/-- Under the `IBS1`/`IBS3` positive-definiteness conditions, every complex eigenvalue `μ` of
`ibs1PrecondMatrix A₁ A₂ Phat` is real and lies strictly in `(0, 2)`. -/
theorem eigenvalue_ibs1PrecondMatrix_mem_Ioo
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2 := by
  have him := im_eq_zero_of_mem_spectrum_ibs1PrecondMatrix hPhat hμ
  exact ⟨him, re_mem_Ioo_zero_two_of_im_eq_zero_of_norm_sub_one_lt_one him
    (norm_sub_one_lt_one_ibs1PrecondMatrix hPhat hspd h1 h2 hμ)⟩

/-- Under the `IBS1`/`IBS3` positive-definiteness conditions, every complex eigenvalue `μ` of
`ibs3PrecondMatrix A₁ A₂ Phat` is real and lies strictly in `(0, 2)`. -/
theorem eigenvalue_ibs3PrecondMatrix_mem_Ioo
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2 := by
  have him := im_eq_zero_of_mem_spectrum_ibs3PrecondMatrix hPhat hμ
  exact ⟨him, re_mem_Ioo_zero_two_of_im_eq_zero_of_norm_sub_one_lt_one him
    (norm_sub_one_lt_one_ibs3PrecondMatrix hPhat hspd h1 h2 hμ)⟩

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, every complex
eigenvalue `μ` of `ibs1PrecondMatrix A₁ A₂ Phat` is real and lies strictly in `(0, 2)`. -/
theorem eigenvalue_ibs1PrecondMatrix_mem_Ioo_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2 :=
  eigenvalue_ibs1PrecondMatrix_mem_Ioo
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff)
    (posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef hspd hdiff) hμ

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `(Phat - A₁ᵀ * A₁).PosSemidef`, every complex
eigenvalue `μ` of `ibs3PrecondMatrix A₁ A₂ Phat` is real and lies strictly in `(0, 2)`. -/
theorem eigenvalue_ibs3PrecondMatrix_mem_Ioo_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2 :=
  eigenvalue_ibs3PrecondMatrix_mem_Ioo
    (posDef_of_ils_posDef_of_sub_posSemidef hspd hdiff) hspd
    (posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff)
    (posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef hspd hdiff) hμ

end ComplexEigenvalueReality

/-! ### 3. General Eigenspace Decomposition Helpers -/

section EigenspaceDecomposition

variable {I : Type*} [Fintype I]

/-- For any real square matrix `T`, its unit eigenspace `eigenspace T.mulVecLin 1` is disjoint
from the supremum of its non-unit eigenspaces `⨆ μ ≠ 1, eigenspace T.mulVecLin μ`. -/
theorem disjoint_eigenspace_mulVecLin_one_iSup_ne_one (T : Matrix I I ℝ) :
    Disjoint (Module.End.eigenspace T.mulVecLin 1)
      (⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace T.mulVecLin μ) :=
  iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep T.mulVecLin) 1

/-- For any real square matrix `T`, the dimension of the supremum of all real eigenspaces splits
as the dimension of the unit eigenspace plus the dimension of the supremum of all non-unit
eigenspaces. -/
theorem finrank_iSup_eigenspace_mulVecLin_eq_add (T : Matrix I I ℝ) :
    Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace T.mulVecLin μ) =
      Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin 1) +
        Module.finrank ℝ ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace T.mulVecLin μ) := by
  set E := Module.End.eigenspace T.mulVecLin
  have hsup : (⨆ μ : ℝ, E μ) = E 1 ⊔ (⨆ (μ : ℝ) (_ : μ ≠ 1), E μ) := by
    refine le_antisymm (iSup_le fun μ ↦ ?_) (sup_le (le_iSup E 1) (iSup₂_le fun μ _ ↦ le_iSup E μ))
    by_cases hμ : μ = 1
    · subst hμ; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂ (f := fun (μ' : ℝ) (_ : μ' ≠ 1) ↦ E μ') μ hμ)
  have hdisj := disjoint_eigenspace_mulVecLin_one_iSup_ne_one T
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (E 1) (⨆ (μ : ℝ) (_ : μ ≠ 1), E μ)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
  rw [hsup, hadd]

/-- For any real square matrix `T` and any non-unit scalar `μ ≠ 1`, the geometric multiplicity of
`μ` is bounded above by the dimension of the supremum of all non-unit eigenspaces. -/
theorem finrank_eigenspace_mulVecLin_le_iSup_ne_one (T : Matrix I I ℝ) {μ : ℝ} (hμ : μ ≠ 1) :
    Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ) ≤
      Module.finrank ℝ ↥(⨆ (μ' : ℝ) (_ : μ' ≠ 1), Module.End.eigenspace T.mulVecLin μ') :=
  Submodule.finrank_mono
    (le_iSup₂ (f := fun (μ' : ℝ) (_ : μ' ≠ 1) ↦ Module.End.eigenspace T.mulVecLin μ') μ hμ)

end EigenspaceDecomposition

/-! ### 4. Quadratic Submodule and Rank-Nullity Helper -/

section QuadraticSubmoduleAndRank

/-- The middle-block submodule of vectors `y : ι₂ → ℝ` satisfying the quadratic eigenvalue
relation `(1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y) = (A₂ᵀ * A₂) *ᵥ y` governing non-unit
eigenvalues of both `ibs1PrecondMatrix` and `ibs3PrecondMatrix`. -/
def ibsQuadraticSubmodule {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) (μ : ℝ) :
    Submodule ℝ (ι₂ → ℝ) :=
  LinearMap.ker (((1 - μ) • (A₁ᵀ * A₁ - μ • Phat) - A₂ᵀ * A₂).mulVecLin)

/-- Definitional unfolding of `ibsQuadraticSubmodule`. -/
theorem ibsQuadraticSubmodule_def {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) (μ : ℝ) :
    ibsQuadraticSubmodule A₁ A₂ Phat μ =
      LinearMap.ker (((1 - μ) • (A₁ᵀ * A₁ - μ • Phat) - A₂ᵀ * A₂).mulVecLin) := by
  rfl

@[simp, grind =]
theorem mem_ibsQuadraticSubmodule_iff {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} {μ : ℝ}
    {y : ι₂ → ℝ} :
    y ∈ ibsQuadraticSubmodule A₁ A₂ Phat μ ↔
      (1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y) = (A₂ᵀ * A₂) *ᵥ y := by
  rw [ibsQuadraticSubmodule_def, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec,
    sub_eq_zero]

/-- For any real matrix `A₂ : Matrix ι₃ ι₂ ℝ`, its rank is at most `Fintype.card ι₃` and the
nullity of `A₂ᵀ` equals `Fintype.card ι₃ - A₂.rank`. -/
theorem rank_le_card_height_and_finrank_ker_transpose {ι₂ ι₃ : Type*} [Fintype ι₂] [Fintype ι₃]
    (A₂ : Matrix ι₃ ι₂ ℝ) :
    A₂.rank ≤ Fintype.card ι₃ ∧
      Module.finrank ℝ ↥(LinearMap.ker A₂ᵀ.mulVecLin) = Fintype.card ι₃ - A₂.rank := by
  have hle : A₂.rank ≤ Fintype.card ι₃ := A₂.rank_le_card_height
  have hrn := LinearMap.finrank_range_add_finrank_ker A₂ᵀ.mulVecLin
  rw [Module.finrank_pi ℝ] at hrn
  have hrange : Module.finrank ℝ ↥(LinearMap.range A₂ᵀ.mulVecLin) = A₂.rank := A₂.rank_transpose
  rw [hrange] at hrn
  exact ⟨hle, by omega⟩

private lemma ibs_odd_mid_bot_ne_one_iff {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    {μ : ℝ} (hμ : μ ≠ 1) {y : ι₂ → ℝ} {z : ι₃ → ℝ} :
    ((A₁ᵀ * A₁) *ᵥ y + A₂ᵀ *ᵥ z = μ • (Phat *ᵥ y) ∧ A₂ *ᵥ y + z = μ • z) ↔
      z = (μ - 1)⁻¹ • (A₂ *ᵥ y) ∧
        (1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y) = (A₂ᵀ * A₂) *ᵥ y := by
  have hμ_sub : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
  have h1μ_sub : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hz_iff : A₂ *ᵥ y + z = μ • z ↔ z = (μ - 1)⁻¹ • (A₂ *ᵥ y) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsub : (μ - 1) • z = A₂ *ᵥ y := by
        rw [sub_smul, one_smul, ← h, add_sub_cancel_right]
      rw [← hsub, smul_smul, inv_mul_cancel₀ hμ_sub, one_smul]
    · rw [h]
      nth_rw 1 [← one_smul ℝ (A₂ *ᵥ y)]
      rw [← add_smul, smul_smul]
      congr 1; field_simp [hμ_sub]; ring
  have hinv_prod : (1 - μ) * (μ - 1)⁻¹ = -1 := by field_simp [hμ_sub]; ring
  refine ⟨fun ⟨hmid, hbot⟩ ↦ ?_, fun ⟨hz, hquad⟩ ↦ ?_⟩
  · have hz := hz_iff.mp hbot
    refine ⟨hz, ?_⟩
    have hdiff : (A₁ᵀ * A₁ - μ • Phat) *ᵥ y = -(A₂ᵀ *ᵥ z) := by
      rw [sub_mulVec, smul_mulVec]
      calc (A₁ᵀ * A₁) *ᵥ y - μ • (Phat *ᵥ y)
          = ((A₁ᵀ * A₁) *ᵥ y + A₂ᵀ *ᵥ z) - A₂ᵀ *ᵥ z - μ • (Phat *ᵥ y) := by abel
        _ = -(A₂ᵀ *ᵥ z) := by rw [hmid]; abel
    rw [hdiff, hz, smul_neg, mulVec_smul, smul_smul, hinv_prod, neg_one_smul, neg_neg,
      mulVec_mulVec]
  · refine ⟨?_, hz_iff.mpr hz⟩
    have hscaled : (1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y + A₂ᵀ *ᵥ z) = 0 := by
      rw [smul_add, hquad, hz, mulVec_smul, smul_smul, hinv_prod, neg_one_smul, mulVec_mulVec,
        add_neg_cancel]
    have hzero := (smul_eq_zero.mp hscaled).resolve_left h1μ_sub
    rw [sub_mulVec, smul_mulVec] at hzero
    calc (A₁ᵀ * A₁) *ᵥ y + A₂ᵀ *ᵥ z
        = ((A₁ᵀ * A₁) *ᵥ y - μ • (Phat *ᵥ y) + A₂ᵀ *ᵥ z) + μ • (Phat *ᵥ y) := by abel
      _ = μ • (Phat *ᵥ y) := by rw [hzero, zero_add]

private lemma finrank_ambient_vec3 (ι₁ ι₂ ι₃ : Type*) [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] :
    Module.finrank ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) =
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ := by
  rw [Module.finrank_pi ℝ, Fintype.card_sum, Fintype.card_sum]

end QuadraticSubmoduleAndRank

/-! ### 5. Eigenstructure of `ibs1PrecondMatrix` -/

section IBS1Eigenstructure

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Real generalized eigenpair characterization for `ibs1PrecondMatrix` under `IsUnit Phat`. -/
theorem ibs1PrecondMatrix_mulVec_eq_smul_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (μ : ℝ) (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    ibs1PrecondMatrix A₁ A₂ Phat *ᵥ v = μ • v ↔
      ilsBlockMatrix A₁ A₂ *ᵥ v = μ • (ibs1M ι₁ ι₃ Phat *ᵥ v) := by
  rw [ibs1PrecondMatrix_def]
  exact inv_mul_mulVec_eq_smul_iff (isUnit_ibs1M_iff.mpr hP) μ v

/-- Under `Phat.PosDef` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, a `3`-block vector `vec3 x y z`
lies in the unit eigenspace of `ibs1PrecondMatrix A₁ A₂ Phat` if and only if `y = 0` and
`A₂ᵀ *ᵥ z = 0`. -/
theorem mem_eigenspace_ibs1PrecondMatrix_one_iff
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} {z : ι₃ → ℝ} :
    vec3 x y z ∈ Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1 ↔
      y = 0 ∧ A₂ᵀ *ᵥ z = 0 := by
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply,
    ibs1PrecondMatrix_mulVec_eq_smul_iff A₁ A₂ hPhat.isUnit, one_smul,
    ilsBlockMatrix_mulVec_vec3, ibs1M_mulVec_vec3, vec3_ext_iff]
  refine ⟨fun ⟨htop, hmid, _⟩ ↦ ?_, fun ⟨hy, hz⟩ ↦ ?_⟩
  · have hyA₁ : A₁ *ᵥ y = 0 := by simpa using congr_arg (-x + ·) htop
    have hy : y = 0 := (mulVec_eq_zero_iff_of_ils_posDef hspd).mp hyA₁
    rw [hy, mulVec_zero, zero_add, mulVec_zero] at hmid
    exact ⟨hy, hmid⟩
  · subst hy; simp [hz]

/-- Linear equivalence between `(ι₁ → ℝ) × ker A₂ᵀ` and the unit eigenspace of
`ibs1PrecondMatrix A₁ A₂ Phat` sending `(x, z)` to `vec3 x 0 z`. -/
noncomputable def ibs1UnitEigenspaceEquiv
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    ((ι₁ → ℝ) × ↥(LinearMap.ker A₂ᵀ.mulVecLin)) ≃ₗ[ℝ]
      ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1) where
  toFun p := ⟨vec3 p.1 0 p.2.1,
    (mem_eigenspace_ibs1PrecondMatrix_one_iff hPhat hspd).mpr
      ⟨rfl, LinearMap.mem_ker.mp p.2.2⟩⟩
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp
  invFun v :=
    (fun i ↦ v.1 (Sum.inl (Sum.inl i)),
      ⟨fun k ↦ v.1 (Sum.inr k), by
        have hv := v.2; rw [← vec3_surjective v.1] at hv
        exact LinearMap.mem_ker.mpr
          ((mem_eigenspace_ibs1PrecondMatrix_one_iff hPhat hspd).mp hv).2⟩)
  left_inv p := by ext <;> simp
  right_inv v := by
    ext1
    have hv := v.2; rw [← vec3_surjective v.1] at hv
    have hy : (fun j ↦ v.1 (Sum.inl (Sum.inr j))) = 0 :=
      ((mem_eigenspace_ibs1PrecondMatrix_one_iff hPhat hspd).mp hv).1
    calc vec3 (fun i ↦ v.1 (Sum.inl (Sum.inl i))) 0 (fun k ↦ v.1 (Sum.inr k))
        = vec3 (fun i ↦ v.1 (Sum.inl (Sum.inl i)))
            (fun j ↦ v.1 (Sum.inl (Sum.inr j))) (fun k ↦ v.1 (Sum.inr k)) := by rw [hy]
      _ = v.1 := vec3_surjective v.1

@[simp, grind =]
theorem ibs1UnitEigenspaceEquiv_apply
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (p : (ι₁ → ℝ) × ↥(LinearMap.ker A₂ᵀ.mulVecLin)) :
    (ibs1UnitEigenspaceEquiv hPhat hspd p : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) = vec3 p.1 0 p.2.1 := by
  rfl

@[simp, grind =]
theorem ibs1UnitEigenspaceEquiv_symm_apply
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (v : ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1)) :
    (ibs1UnitEigenspaceEquiv hPhat hspd).symm v =
      (fun i ↦ v.1 (Sum.inl (Sum.inl i)),
        ⟨fun k ↦ v.1 (Sum.inr k), by
          have hv := v.2; rw [← vec3_surjective v.1] at hv
          exact LinearMap.mem_ker.mpr
            ((mem_eigenspace_ibs1PrecondMatrix_one_iff hPhat hspd).mp hv).2⟩) := by
  rfl

/-- Given bases `bx` of `ι₁ → ℝ` and `bz` of `ker A₂ᵀ`, lifting `bx` to `(x_i; 0; 0)` and `bz` to
`(0; 0; z_j)` yields a linearly independent spanning family for the unit eigenspace of
`ibs1PrecondMatrix A₁ A₂ Phat`. -/
theorem linearIndependent_span_ibs1UnitEigenvectors {κ₁ κ₃ : Type*}
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ))
    (bz : Module.Basis κ₃ ℝ ↥(LinearMap.ker A₂ᵀ.mulVecLin)) :
    LinearIndependent ℝ
        (Sum.elim (fun i ↦ vec3 (bx i) (0 : ι₂ → ℝ) 0)
          (fun j ↦ vec3 (0 : ι₁ → ℝ) (0 : ι₂ → ℝ) (bz j).1)) ∧
      Submodule.span ℝ
          (Set.range (Sum.elim (fun i ↦ vec3 (bx i) (0 : ι₂ → ℝ) 0)
            (fun j ↦ vec3 (0 : ι₁ → ℝ) (0 : ι₂ → ℝ) (bz j).1))) =
        Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1 := by
  let b := (bx.prod bz).map (ibs1UnitEigenspaceEquiv hPhat hspd)
  refine linearIndependent_and_span_eq_of_basis_subtype b fun k ↦ ?_
  rcases k with i | j <;> simp [b]

/-- Under `Phat.PosDef` and `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the geometric multiplicity of the
eigenvalue `1` of `ibs1PrecondMatrix A₁ A₂ Phat` equals `Fintype.card ι₁ + Fintype.card ι₃ -
A₂.rank`. -/
theorem finrank_eigenspace_ibs1PrecondMatrix_one
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank := by
  obtain ⟨hle, hker⟩ := rank_le_card_height_and_finrank_ker_transpose A₂
  rw [← (ibs1UnitEigenspaceEquiv hPhat hspd).finrank_eq, Module.finrank_prod,
    Module.finrank_pi ℝ, hker]
  omega

/-- Under `IsUnit Phat` and `μ ≠ 1`, a `3`-block vector `vec3 x y z` belongs to the `μ`-eigenspace
of `ibs1PrecondMatrix A₁ A₂ Phat` if and only if `x = (μ - 1)⁻¹ • (A₁ *ᵥ y)`,
`z = (μ - 1)⁻¹ • (A₂ *ᵥ y)`, and `(1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y) = (A₂ᵀ * A₂) *ᵥ y`. -/
theorem mem_eigenspace_ibs1PrecondMatrix_ne_one_iff
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1) {x : ι₁ → ℝ} {y : ι₂ → ℝ} {z : ι₃ → ℝ} :
    vec3 x y z ∈ Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ ↔
      x = (μ - 1)⁻¹ • (A₁ *ᵥ y) ∧
        z = (μ - 1)⁻¹ • (A₂ *ᵥ y) ∧
        (1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y) = (A₂ᵀ * A₂) *ᵥ y := by
  have hμ_sub : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply,
    ibs1PrecondMatrix_mulVec_eq_smul_iff A₁ A₂ hP,
    ilsBlockMatrix_mulVec_vec3, ibs1M_mulVec_vec3, vec3_smul, vec3_ext_iff,
    ibs_odd_mid_bot_ne_one_iff hμ]
  refine and_congr_left fun _ ↦ ⟨fun htop ↦ ?_, fun hx ↦ ?_⟩
  · have hsub : (μ - 1) • x = A₁ *ᵥ y := by
      rw [sub_smul, one_smul, ← htop, add_sub_cancel_left]
    rw [← hsub, smul_smul, inv_mul_cancel₀ hμ_sub, one_smul]
  · rw [hx]
    nth_rw 2 [← one_smul ℝ (A₁ *ᵥ y)]
    rw [← add_smul, smul_smul]
    congr 1; field_simp [hμ_sub]; ring

/-- Linear equivalence between `ibsQuadraticSubmodule A₁ A₂ Phat μ` and the non-unit `μ`-eigenspace
of `ibs1PrecondMatrix A₁ A₂ Phat` (`μ ≠ 1`) sending `y` to
`vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y)) y ((μ - 1)⁻¹ • (A₂ *ᵥ y))`. -/
noncomputable def ibs1NonUnitEigenspaceEquiv
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1) :
    ↥(ibsQuadraticSubmodule A₁ A₂ Phat μ) ≃ₗ[ℝ]
      ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ) where
  toFun y := ⟨vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y.1)) y.1 ((μ - 1)⁻¹ • (A₂ *ᵥ y.1)),
    (mem_eigenspace_ibs1PrecondMatrix_ne_one_iff hP hμ).mpr
      ⟨rfl, rfl, mem_ibsQuadraticSubmodule_iff.mp y.2⟩⟩
  map_add' _ _ := by ext1; simp [mulVec_add, smul_add]
  map_smul' c _ := by ext1; simp [mulVec_smul, smul_comm c]
  invFun v := ⟨fun j ↦ v.1 (Sum.inl (Sum.inr j)), by
    have hv := v.2; rw [← vec3_surjective v.1] at hv
    exact mem_ibsQuadraticSubmodule_iff.mpr
      ((mem_eigenspace_ibs1PrecondMatrix_ne_one_iff hP hμ).mp hv).2.2⟩
  left_inv y := by ext j; simp
  right_inv v := by
    ext1
    have hv := v.2; rw [← vec3_surjective v.1] at hv
    obtain ⟨hx, hz, _⟩ := (mem_eigenspace_ibs1PrecondMatrix_ne_one_iff hP hμ).mp hv
    calc vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ fun j ↦ v.1 (Sum.inl (Sum.inr j))))
          (fun j ↦ v.1 (Sum.inl (Sum.inr j)))
          ((μ - 1)⁻¹ • (A₂ *ᵥ fun j ↦ v.1 (Sum.inl (Sum.inr j))))
        = vec3 (fun i ↦ v.1 (Sum.inl (Sum.inl i)))
            (fun j ↦ v.1 (Sum.inl (Sum.inr j))) (fun k ↦ v.1 (Sum.inr k)) := by rw [← hx, ← hz]
      _ = v.1 := vec3_surjective v.1

@[simp, grind =]
theorem ibs1NonUnitEigenspaceEquiv_apply
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1)
    (y : ↥(ibsQuadraticSubmodule A₁ A₂ Phat μ)) :
    (ibs1NonUnitEigenspaceEquiv hP hμ y : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) =
      vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y.1)) y.1 ((μ - 1)⁻¹ • (A₂ *ᵥ y.1)) := by
  rfl

@[simp, grind =]
theorem ibs1NonUnitEigenspaceEquiv_symm_apply
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1)
    (v : ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ)) :
    ((ibs1NonUnitEigenspaceEquiv hP hμ).symm v : ι₂ → ℝ) =
      fun j ↦ v.1 (Sum.inl (Sum.inr j)) := by
  rfl

/-- Any linearly independent family `y_fam` in `ibsQuadraticSubmodule A₁ A₂ Phat μ` (`μ ≠ 1`)
lifts to a linearly independent family of `μ`-eigenvectors of `ibs1PrecondMatrix A₁ A₂ Phat`. -/
theorem linearIndependent_ibs1NonUnitEigenvectors {κ : Type*}
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1) {y_fam : κ → ι₂ → ℝ}
    (hlin : LinearIndependent ℝ y_fam)
    (hy : ∀ i, (1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y_fam i) = (A₂ᵀ * A₂) *ᵥ y_fam i) :
    (∀ i, vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i)) ∈
        Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ∧
      LinearIndependent ℝ (fun i ↦
        vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) :=
  ⟨fun i ↦ (mem_eigenspace_ibs1PrecondMatrix_ne_one_iff hP hμ).mpr ⟨rfl, rfl, hy i⟩,
    linearIndependent_vec3_of_mid _ _ hlin⟩

/-- Given a basis `by_` of `ibsQuadraticSubmodule A₁ A₂ Phat μ` (`μ ≠ 1`), the lifted vectors
`vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ y_i)) y_i ((μ - 1)⁻¹ • (A₂ *ᵥ y_i))` are linearly independent and span
the `μ`-eigenspace of `ibs1PrecondMatrix A₁ A₂ Phat`. -/
theorem linearIndependent_span_ibs1NonUnitEigenvectors {κ : Type*}
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1)
    (by_ : Module.Basis κ ℝ ↥(ibsQuadraticSubmodule A₁ A₂ Phat μ)) :
    LinearIndependent ℝ (fun i ↦
        vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ (by_ i).1)) (by_ i).1 ((μ - 1)⁻¹ • (A₂ *ᵥ (by_ i).1))) ∧
      Submodule.span ℝ (Set.range (fun i ↦
          vec3 ((μ - 1)⁻¹ • (A₁ *ᵥ (by_ i).1)) (by_ i).1 ((μ - 1)⁻¹ • (A₂ *ᵥ (by_ i).1)))) =
        Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ :=
  linearIndependent_and_span_eq_of_basis_subtype
    (by_.map (ibs1NonUnitEigenspaceEquiv hP hμ)) fun _ ↦ rfl

/-- Under `IsUnit Phat`, every individual non-unit eigenvalue `μ ≠ 1` of
`ibs1PrecondMatrix A₁ A₂ Phat` has geometric multiplicity at most `Fintype.card ι₂`. -/
theorem finrank_eigenspace_ibs1PrecondMatrix_ne_one_le
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≤
      Fintype.card ι₂ := by
  rw [← (ibs1NonUnitEigenspaceEquiv hP hμ).finrank_eq]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_pi ℝ)

/-- Algebraic eigenstructure of `ibs1PrecondMatrix A₁ A₂ Phat` under `Phat.PosDef` and
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, giving the exact unit geometric multiplicity, total linearly
independent eigenvector decomposition, individual non-unit bound `≤ card ι₂`, and sharp total
non-unit bound `h ≤ card ι₂ + A₂.rank`. -/
theorem ibs1PrecondMatrix_eigenstructure_of_posDef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    let T := ibs1PrecondMatrix A₁ A₂ Phat
    let h := Module.finrank ℝ ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace T.mulVecLin μ)
    Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace T.mulVecLin μ) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank + h ∧
      Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
      (∀ μ : ℝ, μ ≠ 1 →
        Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ) ≤ Fintype.card ι₂ ∧
          Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ) ≤ h) ∧
      h ≤ Fintype.card ι₂ + A₂.rank := by
  dsimp only
  set T := ibs1PrecondMatrix A₁ A₂ Phat
  set h := Module.finrank ℝ ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace T.mulVecLin μ)
  have h1_dim : Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank :=
    finrank_eigenspace_ibs1PrecondMatrix_one hPhat hspd
  have htot := finrank_iSup_eigenspace_mulVecLin_eq_add T
  rw [h1_dim] at htot
  have hle_amb : Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace T.mulVecLin μ) ≤
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ :=
    (Submodule.finrank_le _).trans_eq (finrank_ambient_vec3 ι₁ ι₂ ι₃)
  have hrk : A₂.rank ≤ Fintype.card ι₃ := A₂.rank_le_card_height
  refine ⟨htot, h1_dim, fun μ hμ ↦ ⟨finrank_eigenspace_ibs1PrecondMatrix_ne_one_le hPhat.isUnit hμ,
    finrank_eigenspace_mulVecLin_le_iSup_ne_one T hμ⟩, ?_⟩
  omega

/-- Complete eigenstructure and spectral enclosure for `ibs1PrecondMatrix A₁ A₂ Phat` under the
`IBS1` stationary convergence conditions: all complex eigenvalues are real and lie in `(0, 2)`,
the unit eigenvalue has geometric multiplicity `card ι₁ + card ι₃ - A₂.rank`, each non-unit
eigenvalue has multiplicity `≤ card ι₂` and `≤ h`, total linearly independent eigenvectors number
`card ι₁ + card ι₃ - A₂.rank + h`, and `h ≤ card ι₂ + A₂.rank`. -/
theorem ibs1PrecondMatrix_eigenstructure
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef) :
    let T := ibs1PrecondMatrix A₁ A₂ Phat
    let h := Module.finrank ℝ ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace T.mulVecLin μ)
    (∀ μ ∈ spectrum ℂ (T.map Complex.ofReal), μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace T.mulVecLin μ) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank + h ∧
      Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
      (∀ μ : ℝ, μ ≠ 1 →
        Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ) ≤ Fintype.card ι₂ ∧
          Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ) ≤ h) ∧
      h ≤ Fintype.card ι₂ + A₂.rank :=
  ⟨fun _ hμ ↦ eigenvalue_ibs1PrecondMatrix_mem_Ioo hPhat hspd h1 h2 hμ,
    ibs1PrecondMatrix_eigenstructure_of_posDef hPhat hspd⟩

end IBS1Eigenstructure

/-! ### 6. Eigenstructure of `ibs3PrecondMatrix` -/

section IBS3UnitSubmodule

/-- The middle-block submodule `ker A₂ ⊓ (Phat - A₁ᵀ A₁)⁻¹(range A₂ᵀ)` governing the middle
component `y` of unit eigenvectors of `ibs3PrecondMatrix A₁ A₂ Phat` for general `Phat`. -/
def ibs3UnitMidSubmodule {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    Submodule ℝ (ι₂ → ℝ) :=
  LinearMap.ker A₂.mulVecLin ⊓
    (LinearMap.range A₂ᵀ.mulVecLin).comap (Phat - A₁ᵀ * A₁).mulVecLin

/-- Definitional unfolding of `ibs3UnitMidSubmodule`. -/
theorem ibs3UnitMidSubmodule_def {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) :
    ibs3UnitMidSubmodule A₁ A₂ Phat =
      LinearMap.ker A₂.mulVecLin ⊓
        (LinearMap.range A₂ᵀ.mulVecLin).comap (Phat - A₁ᵀ * A₁).mulVecLin := by
  rfl

@[simp, grind =]
theorem mem_ibs3UnitMidSubmodule_iff {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} {y : ι₂ → ℝ} :
    y ∈ ibs3UnitMidSubmodule A₁ A₂ Phat ↔
      A₂ *ᵥ y = 0 ∧ ∃ z : ι₃ → ℝ, A₂ᵀ *ᵥ z = (Phat - A₁ᵀ * A₁) *ᵥ y := by
  rw [ibs3UnitMidSubmodule_def, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_comap,
    LinearMap.mem_range]
  simp only [mulVecLin_apply]

/-- When `Phat - A₁ᵀ * A₁` is positive semidefinite, the coupled unit-eigenspace condition
`A₂ *ᵥ y = 0 ∧ (Phat - A₁ᵀ * A₁) *ᵥ y = A₂ᵀ *ᵥ z` decouples into
`(Phat - A₁ᵀ * A₁) *ᵥ y = 0 ∧ A₂ *ᵥ y = 0 ∧ A₂ᵀ *ᵥ z = 0`. -/
theorem ibs3_unit_blocks_iff_of_sub_posSemidef {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) {y : ι₂ → ℝ} {z : ι₃ → ℝ} :
    (A₂ *ᵥ y = 0 ∧ (Phat - A₁ᵀ * A₁) *ᵥ y = A₂ᵀ *ᵥ z) ↔
      (Phat - A₁ᵀ * A₁) *ᵥ y = 0 ∧ A₂ *ᵥ y = 0 ∧ A₂ᵀ *ᵥ z = 0 := by
  refine ⟨fun ⟨hyA₂, hmid⟩ ↦ ?_, fun ⟨hPy, hyA₂, hz⟩ ↦ ⟨hyA₂, hPy.trans hz.symm⟩⟩
  have hquad : star y ⬝ᵥ ((Phat - A₁ᵀ * A₁) *ᵥ y) = 0 := by
    rw [star_trivial, hmid, dotProduct_mulVec, vecMul_transpose, hyA₂, zero_dotProduct]
  have hPy : (Phat - A₁ᵀ * A₁) *ᵥ y = 0 := hdiff.dotProduct_mulVec_zero_iff.mp hquad
  exact ⟨hPy, hyA₂, hmid.symm.trans hPy⟩

/-- Under `(Phat - A₁ᵀ * A₁).PosSemidef`, `ibs3UnitMidSubmodule A₁ A₂ Phat` equals
`ker (Phat - A₁ᵀ * A₁) ⊓ ker A₂`. -/
theorem ibs3UnitMidSubmodule_eq_of_sub_posSemidef {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    ibs3UnitMidSubmodule A₁ A₂ Phat =
      LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin := by
  ext y
  rw [mem_ibs3UnitMidSubmodule_iff, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    mulVecLin_apply, mulVecLin_apply]
  refine ⟨fun ⟨hyA₂, z, hz⟩ ↦ ?_, fun ⟨hPy, hyA₂⟩ ↦ ⟨hyA₂, 0, by rw [mulVec_zero, hPy]⟩⟩
  have hdec := (ibs3_unit_blocks_iff_of_sub_posSemidef hdiff).mp ⟨hyA₂, hz.symm⟩
  exact ⟨hdec.1, hdec.2.1⟩

end IBS3UnitSubmodule

section IBS3Eigenstructure

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Real generalized eigenpair characterization for `ibs3PrecondMatrix` under `IsUnit Phat`. -/
theorem ibs3PrecondMatrix_mulVec_eq_smul_iff (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ)
    {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) (μ : ℝ) (v : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) :
    ibs3PrecondMatrix A₁ A₂ Phat *ᵥ v = μ • v ↔
      ilsBlockMatrix A₁ A₂ *ᵥ v = μ • (ibs3M ι₃ A₁ Phat *ᵥ v) := by
  rw [ibs3PrecondMatrix_def]
  exact inv_mul_mulVec_eq_smul_iff (isUnit_ibs3M_iff.mpr hP) μ v

/-- Under `IsUnit Phat`, a `3`-block vector `vec3 x y z` lies in the unit eigenspace of
`ibs3PrecondMatrix A₁ A₂ Phat` if and only if `A₂ *ᵥ y = 0` and
`(Phat - A₁ᵀ * A₁) *ᵥ y = A₂ᵀ *ᵥ z`. -/
theorem mem_eigenspace_ibs3PrecondMatrix_one_iff
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {x : ι₁ → ℝ} {y : ι₂ → ℝ} {z : ι₃ → ℝ} :
    vec3 x y z ∈ Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1 ↔
      A₂ *ᵥ y = 0 ∧ (Phat - A₁ᵀ * A₁) *ᵥ y = A₂ᵀ *ᵥ z := by
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply,
    ibs3PrecondMatrix_mulVec_eq_smul_iff A₁ A₂ hP, one_smul,
    ilsBlockMatrix_mulVec_vec3, ibs3M_mulVec_vec3, vec3_ext_iff]
  refine ⟨fun ⟨_, hmid, hbot⟩ ↦ ⟨by simpa using congr_arg (· - z) hbot, ?_⟩,
    fun ⟨hyA₂, hmid⟩ ↦ ⟨rfl, ?_, by rw [hyA₂, zero_add]⟩⟩
  · rw [sub_mulVec, ← hmid, add_sub_cancel_left]
  · rw [sub_mulVec] at hmid
    calc (A₁ᵀ * A₁) *ᵥ y + A₂ᵀ *ᵥ z
        = (A₁ᵀ * A₁) *ᵥ y + (Phat *ᵥ y - (A₁ᵀ * A₁) *ᵥ y) := by rw [← hmid]
      _ = Phat *ᵥ y := add_sub_cancel _ _

/-- General geometric multiplicity formula for the unit eigenvalue `1` of
`ibs3PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat`. -/
theorem finrank_eigenspace_ibs3PrecondMatrix_one
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank +
        Module.finrank ℝ ↥(ibs3UnitMidSubmodule A₁ A₂ Phat) := by
  let f₁ : ((ι₂ → ℝ) × (ι₃ → ℝ)) →ₗ[ℝ] (ι₃ → ℝ) :=
    A₂.mulVecLin.comp (LinearMap.fst ℝ (ι₂ → ℝ) (ι₃ → ℝ))
  let f₂ : ((ι₂ → ℝ) × (ι₃ → ℝ)) →ₗ[ℝ] (ι₂ → ℝ) :=
    (Phat - A₁ᵀ * A₁).mulVecLin.comp (LinearMap.fst ℝ (ι₂ → ℝ) (ι₃ → ℝ)) -
      A₂ᵀ.mulVecLin.comp (LinearMap.snd ℝ (ι₂ → ℝ) (ι₃ → ℝ))
  let W : Submodule ℝ ((ι₂ → ℝ) × (ι₃ → ℝ)) := LinearMap.ker f₁ ⊓ LinearMap.ker f₂
  have hmemW : ∀ p : (ι₂ → ℝ) × (ι₃ → ℝ),
      p ∈ W ↔ A₂ *ᵥ p.1 = 0 ∧ (Phat - A₁ᵀ * A₁) *ᵥ p.1 = A₂ᵀ *ᵥ p.2 := fun p ↦ by
    simp only [W, f₁, f₂, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply, mulVecLin_apply, sub_eq_zero]
  let eE : ((ι₁ → ℝ) × ↥W) ≃ₗ[ℝ]
      ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) :=
    { toFun := fun q ↦ ⟨vec3 q.1 q.2.1.1 q.2.1.2,
        (mem_eigenspace_ibs3PrecondMatrix_one_iff hP).mpr ((hmemW q.2.1).mp q.2.2)⟩
      map_add' := fun _ _ ↦ by ext1; simp
      map_smul' := fun _ _ ↦ by ext1; simp
      invFun := fun v ↦
        (fun i ↦ v.1 (Sum.inl (Sum.inl i)),
          ⟨(fun j ↦ v.1 (Sum.inl (Sum.inr j)), fun k ↦ v.1 (Sum.inr k)), by
            have hv := v.2; rw [← vec3_surjective v.1] at hv
            exact (hmemW _).mpr ((mem_eigenspace_ibs3PrecondMatrix_one_iff hP).mp hv)⟩)
      left_inv := fun q ↦ by ext <;> simp
      right_inv := fun v ↦ by ext1; exact vec3_surjective v.1 }
  let π : ↥W →ₗ[ℝ] (ι₂ → ℝ) := (LinearMap.fst ℝ (ι₂ → ℝ) (ι₃ → ℝ)).comp W.subtype
  have hrange : LinearMap.range π = ibs3UnitMidSubmodule A₁ A₂ Phat := by
    ext y
    rw [LinearMap.mem_range, mem_ibs3UnitMidSubmodule_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨hyA₂, z, hz⟩ ↦ ?_⟩
    · subst hw
      obtain ⟨hyA₂, hmid⟩ := (hmemW w.1).mp w.2
      exact ⟨hyA₂, w.1.2, hmid.symm⟩
    · exact ⟨⟨(y, z), (hmemW (y, z)).mpr ⟨hyA₂, hz.symm⟩⟩, rfl⟩
  let eKer : ↥(LinearMap.ker π) ≃ₗ[ℝ] ↥(LinearMap.ker A₂ᵀ.mulVecLin) :=
    { toFun := fun u ↦ ⟨u.1.1.2, by
        have hy0 : u.1.1.1 = 0 := LinearMap.mem_ker.mp u.2
        obtain ⟨_, hmid⟩ := (hmemW u.1.1).mp u.1.2
        rw [hy0, mulVec_zero] at hmid
        exact LinearMap.mem_ker.mpr hmid.symm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨⟨(0, z.1), (hmemW (0, z.1)).mpr
        ⟨by dsimp only; rw [mulVec_zero],
          by dsimp only; rw [mulVec_zero]; exact (LinearMap.mem_ker.mp z.2).symm⟩⟩, rfl⟩
      left_inv := fun u ↦ by
        ext1; ext1
        have hy0 : u.1.1.1 = 0 := LinearMap.mem_ker.mp u.2
        exact Prod.ext hy0.symm rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨hle, hkerA₂⟩ := rank_le_card_height_and_finrank_ker_transpose A₂
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hrange, eKer.finrank_eq, hkerA₂] at hrn
  rw [← eE.finrank_eq, Module.finrank_prod, Module.finrank_pi ℝ, ← hrn]
  omega

/-- Under `IsUnit Phat` and `(Phat - A₁ᵀ * A₁).PosSemidef`, a `3`-block vector `vec3 x y z` belongs
to the unit eigenspace of `ibs3PrecondMatrix A₁ A₂ Phat` if and only if
`(Phat - A₁ᵀ * A₁) *ᵥ y = 0`, `A₂ *ᵥ y = 0`, and `A₂ᵀ *ᵥ z = 0`. -/
theorem mem_eigenspace_ibs3PrecondMatrix_one_iff_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} {z : ι₃ → ℝ} :
    vec3 x y z ∈ Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1 ↔
      (Phat - A₁ᵀ * A₁) *ᵥ y = 0 ∧ A₂ *ᵥ y = 0 ∧ A₂ᵀ *ᵥ z = 0 :=
  (mem_eigenspace_ibs3PrecondMatrix_one_iff hP).trans
    (ibs3_unit_blocks_iff_of_sub_posSemidef hdiff)

/-- Under `IsUnit Phat` and `(Phat - A₁ᵀ * A₁).PosSemidef`, linear equivalence between
`(ι₁ → ℝ) × ↥(ker (Phat - A₁ᵀ A₁) ⊓ ker A₂) × ↥(ker A₂ᵀ)` and the unit eigenspace of
`ibs3PrecondMatrix A₁ A₂ Phat` sending `(x, y, z)` to `vec3 x y z`. -/
noncomputable def ibs3UnitEigenspaceEquivOfPosSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    ((ι₁ → ℝ) ×
      ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin) ×
      ↥(LinearMap.ker A₂ᵀ.mulVecLin)) ≃ₗ[ℝ]
      ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) where
  toFun p := ⟨vec3 p.1 p.2.1.1 p.2.2.1,
    (mem_eigenspace_ibs3PrecondMatrix_one_iff_of_sub_posSemidef hP hdiff).mpr
      ⟨LinearMap.mem_ker.mp p.2.1.2.1, LinearMap.mem_ker.mp p.2.1.2.2,
        LinearMap.mem_ker.mp p.2.2.2⟩⟩
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp
  invFun v :=
    (fun i ↦ v.1 (Sum.inl (Sum.inl i)),
      (⟨fun j ↦ v.1 (Sum.inl (Sum.inr j)), by
          have hv := v.2; rw [← vec3_surjective v.1] at hv
          obtain ⟨hPy, hyA₂, _⟩ :=
            (mem_eigenspace_ibs3PrecondMatrix_one_iff_of_sub_posSemidef hP hdiff).mp hv
          exact ⟨LinearMap.mem_ker.mpr hPy, LinearMap.mem_ker.mpr hyA₂⟩⟩,
        ⟨fun k ↦ v.1 (Sum.inr k), by
          have hv := v.2; rw [← vec3_surjective v.1] at hv
          exact LinearMap.mem_ker.mpr
            ((mem_eigenspace_ibs3PrecondMatrix_one_iff_of_sub_posSemidef hP hdiff).mp hv).2.2⟩))
  left_inv p := by ext <;> simp
  right_inv v := by ext1; exact vec3_surjective v.1

@[simp, grind =]
theorem ibs3UnitEigenspaceEquivOfPosSemidef_apply
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    (p : (ι₁ → ℝ) ×
      ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin) ×
      ↥(LinearMap.ker A₂ᵀ.mulVecLin)) :
    (ibs3UnitEigenspaceEquivOfPosSemidef hP hdiff p : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) =
      vec3 p.1 p.2.1.1 p.2.2.1 := by
  rfl

@[simp, grind =]
theorem ibs3UnitEigenspaceEquivOfPosSemidef_symm_apply
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    (v : ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1)) :
    (ibs3UnitEigenspaceEquivOfPosSemidef hP hdiff).symm v =
      (fun i ↦ v.1 (Sum.inl (Sum.inl i)),
        (⟨fun j ↦ v.1 (Sum.inl (Sum.inr j)), by
            have hv := v.2; rw [← vec3_surjective v.1] at hv
            obtain ⟨hPy, hyA₂, _⟩ :=
              (mem_eigenspace_ibs3PrecondMatrix_one_iff_of_sub_posSemidef hP hdiff).mp hv
            exact ⟨LinearMap.mem_ker.mpr hPy, LinearMap.mem_ker.mpr hyA₂⟩⟩,
          ⟨fun k ↦ v.1 (Sum.inr k), by
            have hv := v.2; rw [← vec3_surjective v.1] at hv
            exact LinearMap.mem_ker.mpr
              ((mem_eigenspace_ibs3PrecondMatrix_one_iff_of_sub_posSemidef hP hdiff).mp
                hv).2.2⟩)) := by
  rfl

/-- Under `IsUnit Phat` and `(Phat - A₁ᵀ * A₁).PosSemidef`, bases `bx` of `ι₁ → ℝ`, `by_` of
`ker (Phat - A₁ᵀ A₁) ⊓ ker A₂`, and `bz` of `ker A₂ᵀ` lift via `(x_i; 0; 0)`, `(0; y_j; 0)`, and
`(0; 0; z_k)` to a linearly independent spanning family for the unit eigenspace of
`ibs3PrecondMatrix A₁ A₂ Phat`. -/
theorem linearIndependent_span_ibs3UnitEigenvectors_of_sub_posSemidef {κ₁ κ₂ κ₃ : Type*}
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef)
    (bx : Module.Basis κ₁ ℝ (ι₁ → ℝ))
    (by_ : Module.Basis κ₂ ℝ
      ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin))
    (bz : Module.Basis κ₃ ℝ ↥(LinearMap.ker A₂ᵀ.mulVecLin)) :
    let fam : (κ₁ ⊕ κ₂) ⊕ κ₃ → (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ :=
      Sum.elim
        (Sum.elim (fun i ↦ vec3 (bx i) 0 0) (fun j ↦ vec3 0 (by_ j).1 0))
        (fun k ↦ vec3 0 0 (bz k).1)
    LinearIndependent ℝ fam ∧
      Submodule.span ℝ (Set.range fam) =
        Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1 := by
  dsimp only
  let b := ((bx.prod (by_.prod bz)).reindex (Equiv.sumAssoc κ₁ κ₂ κ₃).symm).map
    (ibs3UnitEigenspaceEquivOfPosSemidef hP hdiff)
  refine linearIndependent_and_span_eq_of_basis_subtype b fun idx ↦ ?_
  rcases idx with (i | j) | k <;> simp [b]

/-- Under `IsUnit Phat` and `(Phat - A₁ᵀ * A₁).PosSemidef`, the geometric multiplicity of the
unit eigenvalue `1` of `ibs3PrecondMatrix A₁ A₂ Phat` equals
`Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank + finrank (ker (Phat - A₁ᵀ A₁) ⊓ ker A₂)`. -/
theorem finrank_eigenspace_ibs3PrecondMatrix_one_of_sub_posSemidef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) (hdiff : (Phat - A₁ᵀ * A₁).PosSemidef) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank +
        Module.finrank ℝ
          ↥(LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin) := by
  rw [finrank_eigenspace_ibs3PrecondMatrix_one hP,
    ibs3UnitMidSubmodule_eq_of_sub_posSemidef hdiff]

/-- At the exact `BS3` choice `Phat = A₁ᵀ * A₁` (with `IsUnit (A₁ᵀ * A₁)`), the geometric
multiplicity of the eigenvalue `1` of `ibs3PrecondMatrix A₁ A₂ (A₁ᵀ * A₁)` equals
`Fintype.card ι₁ + Fintype.card ι₃ + Fintype.card ι₂ - 2 * A₂.rank`. -/
theorem finrank_eigenspace_ibs3PrecondMatrix_one_self
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} (hP : IsUnit (A₁ᵀ * A₁)) :
    Module.finrank ℝ
        ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ (A₁ᵀ * A₁)).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ + Fintype.card ι₂ - 2 * A₂.rank := by
  have hdiff : (A₁ᵀ * A₁ - A₁ᵀ * A₁).PosSemidef := by rw [sub_self]; exact PosSemidef.zero
  rw [finrank_eigenspace_ibs3PrecondMatrix_one_of_sub_posSemidef hP hdiff]
  have hker_top :
      LinearMap.ker (A₁ᵀ * A₁ - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin =
        LinearMap.ker A₂.mulVecLin := by
    rw [sub_self, mulVecLin_zero, LinearMap.ker_zero, top_inf_eq]
  rw [hker_top]
  have hrn := LinearMap.finrank_range_add_finrank_ker A₂.mulVecLin
  rw [Module.finrank_pi ℝ] at hrn
  have hrange : Module.finrank ℝ ↥(LinearMap.range A₂.mulVecLin) = A₂.rank := rfl
  rw [hrange] at hrn
  have hle₃ : A₂.rank ≤ Fintype.card ι₃ := A₂.rank_le_card_height
  omega

/-- Specialization of `finrank_eigenspace_ibs3PrecondMatrix_one_self` under the standing
indefinite least squares positive-definiteness assumption `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`. -/
theorem finrank_eigenspace_ibs3PrecondMatrix_one_self_of_ils_posDef
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    Module.finrank ℝ
        ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ (A₁ᵀ * A₁)).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ + Fintype.card ι₂ - 2 * A₂.rank :=
  finrank_eigenspace_ibs3PrecondMatrix_one_self (isUnit_transpose_mul_self_of_ils_posDef hspd)

/-- Under `IsUnit Phat` and `μ ≠ 1`, a `3`-block vector `vec3 x y z` belongs to the `μ`-eigenspace
of `ibs3PrecondMatrix A₁ A₂ Phat` if and only if `x = -(A₁ *ᵥ y)`, `z = (μ - 1)⁻¹ • (A₂ *ᵥ y)`,
and `(1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y) = (A₂ᵀ * A₂) *ᵥ y`. -/
theorem mem_eigenspace_ibs3PrecondMatrix_ne_one_iff
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1) {x : ι₁ → ℝ} {y : ι₂ → ℝ} {z : ι₃ → ℝ} :
    vec3 x y z ∈ Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ ↔
      x = -(A₁ *ᵥ y) ∧
        z = (μ - 1)⁻¹ • (A₂ *ᵥ y) ∧
        (1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y) = (A₂ᵀ * A₂) *ᵥ y := by
  have h1μ_sub : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply,
    ibs3PrecondMatrix_mulVec_eq_smul_iff A₁ A₂ hP,
    ilsBlockMatrix_mulVec_vec3, ibs3M_mulVec_vec3, vec3_smul, vec3_ext_iff,
    ibs_odd_mid_bot_ne_one_iff hμ]
  refine and_congr_left fun _ ↦ ⟨fun htop ↦ ?_, fun hx ↦ ?_⟩
  · have hsub : (1 - μ) • (x + A₁ *ᵥ y) = 0 := by rw [sub_smul, one_smul, ← htop, sub_self]
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hsub).resolve_left h1μ_sub)
  · rw [hx, neg_add_cancel, smul_zero]

/-- Linear equivalence between `ibsQuadraticSubmodule A₁ A₂ Phat μ` and the non-unit `μ`-eigenspace
of `ibs3PrecondMatrix A₁ A₂ Phat` (`μ ≠ 1`) sending `y` to
`vec3 (-(A₁ *ᵥ y)) y ((μ - 1)⁻¹ • (A₂ *ᵥ y))`. -/
noncomputable def ibs3NonUnitEigenspaceEquiv
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1) :
    ↥(ibsQuadraticSubmodule A₁ A₂ Phat μ) ≃ₗ[ℝ]
      ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ) where
  toFun y := ⟨vec3 (-(A₁ *ᵥ y.1)) y.1 ((μ - 1)⁻¹ • (A₂ *ᵥ y.1)),
    (mem_eigenspace_ibs3PrecondMatrix_ne_one_iff hP hμ).mpr
      ⟨rfl, rfl, mem_ibsQuadraticSubmodule_iff.mp y.2⟩⟩
  map_add' _ _ := by ext1; simp [mulVec_add, smul_add]; abel
  map_smul' c _ := by ext1; simp [mulVec_smul, smul_comm c]
  invFun v := ⟨fun j ↦ v.1 (Sum.inl (Sum.inr j)), by
    have hv := v.2; rw [← vec3_surjective v.1] at hv
    exact mem_ibsQuadraticSubmodule_iff.mpr
      ((mem_eigenspace_ibs3PrecondMatrix_ne_one_iff hP hμ).mp hv).2.2⟩
  left_inv y := by ext j; simp
  right_inv v := by
    ext1
    have hv := v.2; rw [← vec3_surjective v.1] at hv
    obtain ⟨hx, hz, _⟩ := (mem_eigenspace_ibs3PrecondMatrix_ne_one_iff hP hμ).mp hv
    calc vec3 (-(A₁ *ᵥ fun j ↦ v.1 (Sum.inl (Sum.inr j))))
          (fun j ↦ v.1 (Sum.inl (Sum.inr j)))
          ((μ - 1)⁻¹ • (A₂ *ᵥ fun j ↦ v.1 (Sum.inl (Sum.inr j))))
        = vec3 (fun i ↦ v.1 (Sum.inl (Sum.inl i)))
            (fun j ↦ v.1 (Sum.inl (Sum.inr j))) (fun k ↦ v.1 (Sum.inr k)) := by rw [← hx, ← hz]
      _ = v.1 := vec3_surjective v.1

@[simp, grind =]
theorem ibs3NonUnitEigenspaceEquiv_apply
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1)
    (y : ↥(ibsQuadraticSubmodule A₁ A₂ Phat μ)) :
    (ibs3NonUnitEigenspaceEquiv hP hμ y : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ) =
      vec3 (-(A₁ *ᵥ y.1)) y.1 ((μ - 1)⁻¹ • (A₂ *ᵥ y.1)) := by
  rfl

@[simp, grind =]
theorem ibs3NonUnitEigenspaceEquiv_symm_apply
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1)
    (v : ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ)) :
    ((ibs3NonUnitEigenspaceEquiv hP hμ).symm v : ι₂ → ℝ) =
      fun j ↦ v.1 (Sum.inl (Sum.inr j)) := by
  rfl

/-- Any linearly independent family `y_fam` in `ibsQuadraticSubmodule A₁ A₂ Phat μ` (`μ ≠ 1`)
lifts to a linearly independent family of `μ`-eigenvectors of `ibs3PrecondMatrix A₁ A₂ Phat`. -/
theorem linearIndependent_ibs3NonUnitEigenvectors {κ : Type*}
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1) {y_fam : κ → ι₂ → ℝ}
    (hlin : LinearIndependent ℝ y_fam)
    (hy : ∀ i, (1 - μ) • ((A₁ᵀ * A₁ - μ • Phat) *ᵥ y_fam i) = (A₂ᵀ * A₂) *ᵥ y_fam i) :
    (∀ i, vec3 (-(A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i)) ∈
        Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ∧
      LinearIndependent ℝ (fun i ↦
        vec3 (-(A₁ *ᵥ y_fam i)) (y_fam i) ((μ - 1)⁻¹ • (A₂ *ᵥ y_fam i))) :=
  ⟨fun i ↦ (mem_eigenspace_ibs3PrecondMatrix_ne_one_iff hP hμ).mpr ⟨rfl, rfl, hy i⟩,
    linearIndependent_vec3_of_mid _ _ hlin⟩

/-- Given a basis `by_` of `ibsQuadraticSubmodule A₁ A₂ Phat μ` (`μ ≠ 1`), the lifted vectors
`vec3 (-(A₁ *ᵥ y_i)) y_i ((μ - 1)⁻¹ • (A₂ *ᵥ y_i))` are linearly independent and span the
`μ`-eigenspace of `ibs3PrecondMatrix A₁ A₂ Phat`. -/
theorem linearIndependent_span_ibs3NonUnitEigenvectors {κ : Type*}
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1)
    (by_ : Module.Basis κ ℝ ↥(ibsQuadraticSubmodule A₁ A₂ Phat μ)) :
    LinearIndependent ℝ (fun i ↦
        vec3 (-(A₁ *ᵥ (by_ i).1)) (by_ i).1 ((μ - 1)⁻¹ • (A₂ *ᵥ (by_ i).1))) ∧
      Submodule.span ℝ (Set.range (fun i ↦
          vec3 (-(A₁ *ᵥ (by_ i).1)) (by_ i).1 ((μ - 1)⁻¹ • (A₂ *ᵥ (by_ i).1)))) =
        Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ :=
  linearIndependent_and_span_eq_of_basis_subtype
    (by_.map (ibs3NonUnitEigenspaceEquiv hP hμ)) fun _ ↦ rfl

/-- Under `IsUnit Phat`, every individual non-unit eigenvalue `μ ≠ 1` of
`ibs3PrecondMatrix A₁ A₂ Phat` has geometric multiplicity at most `Fintype.card ι₂`. -/
theorem finrank_eigenspace_ibs3PrecondMatrix_ne_one_le
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hP : IsUnit Phat) {μ : ℝ} (hμ : μ ≠ 1) :
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ) ≤
      Fintype.card ι₂ := by
  rw [← (ibs3NonUnitEigenspaceEquiv hP hμ).finrank_eq]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_pi ℝ)

/-- Algebraic eigenstructure of `ibs3PrecondMatrix A₁ A₂ Phat` under `IsUnit Phat`, giving the
general unit geometric multiplicity formula, total linearly independent eigenvector decomposition,
individual non-unit bound `≤ card ι₂`, and sharp total non-unit bound `h ≤ card ι₂ + A₂.rank`. -/
theorem ibs3PrecondMatrix_eigenstructure_of_isUnit
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ} (hP : IsUnit Phat) :
    let T := ibs3PrecondMatrix A₁ A₂ Phat
    let h := Module.finrank ℝ ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace T.mulVecLin μ)
    Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace T.mulVecLin μ) =
        Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin 1) + h ∧
      Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank +
          Module.finrank ℝ ↥(ibs3UnitMidSubmodule A₁ A₂ Phat) ∧
      (∀ μ : ℝ, μ ≠ 1 →
        Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ) ≤ Fintype.card ι₂ ∧
          Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ) ≤ h) ∧
      h ≤ Fintype.card ι₂ + A₂.rank := by
  dsimp only
  set T := ibs3PrecondMatrix A₁ A₂ Phat
  set h := Module.finrank ℝ ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace T.mulVecLin μ)
  have h1_dim : Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank +
        Module.finrank ℝ ↥(ibs3UnitMidSubmodule A₁ A₂ Phat) :=
    finrank_eigenspace_ibs3PrecondMatrix_one hP
  have htot := finrank_iSup_eigenspace_mulVecLin_eq_add T
  have hle_amb : Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace T.mulVecLin μ) ≤
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ :=
    (Submodule.finrank_le _).trans_eq (finrank_ambient_vec3 ι₁ ι₂ ι₃)
  have hrk : A₂.rank ≤ Fintype.card ι₃ := A₂.rank_le_card_height
  refine ⟨htot, h1_dim, fun μ hμ ↦ ⟨finrank_eigenspace_ibs3PrecondMatrix_ne_one_le hP hμ,
    finrank_eigenspace_mulVecLin_le_iSup_ne_one T hμ⟩, ?_⟩
  omega

/-- Complete eigenstructure and spectral enclosure for `ibs3PrecondMatrix A₁ A₂ Phat` under the
`IBS3` stationary convergence conditions: all complex eigenvalues are real and lie in `(0, 2)`,
the unit eigenvalue has geometric multiplicity `card ι₁ + card ι₃ - A₂.rank +
finrank (ibs3UnitMidSubmodule A₁ A₂ Phat)`, each non-unit eigenvalue has multiplicity
`≤ card ι₂` and `≤ h`, total linearly independent eigenvectors number `finrank(eigenspace 1) + h`,
and `h ≤ card ι₂ + A₂.rank`. -/
theorem ibs3PrecondMatrix_eigenstructure
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ} {Phat : Matrix ι₂ ι₂ ℝ}
    (hPhat : Phat.PosDef) (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef)
    (h2 : (Phat - A₂ᵀ * A₂).PosDef) :
    let T := ibs3PrecondMatrix A₁ A₂ Phat
    let h := Module.finrank ℝ ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace T.mulVecLin μ)
    (∀ μ ∈ spectrum ℂ (T.map Complex.ofReal), μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      Module.finrank ℝ ↥(⨆ μ : ℝ, Module.End.eigenspace T.mulVecLin μ) =
        Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin 1) + h ∧
      Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank +
          Module.finrank ℝ ↥(ibs3UnitMidSubmodule A₁ A₂ Phat) ∧
      (∀ μ : ℝ, μ ≠ 1 →
        Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ) ≤ Fintype.card ι₂ ∧
          Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ) ≤ h) ∧
      h ≤ Fintype.card ι₂ + A₂.rank :=
  ⟨fun _ hμ ↦ eigenvalue_ibs3PrecondMatrix_mem_Ioo hPhat hspd h1 h2 hμ,
    ibs3PrecondMatrix_eigenstructure_of_isUnit hPhat.isUnit⟩

end IBS3Eigenstructure

/-! ### 7. Non-Degenerate Counterexamples -/

section Counterexamples

/-- **Non-degenerate counterexample to `h ≤ card ι₂` for both `IBS1` and `IBS3`**: on
`ι₁ = ι₂ = ι₃ = Fin 2` with `A₁ = 1`, `A₂ = (1 / 2 : ℝ) • 1`, and `Phat = (2 : ℝ) • 1`, every
standing and stationary-convergence positive-definiteness assumption holds (`A₁ᵀ A₁ - A₂ᵀ A₂ ≻ 0`,
`Phat ≻ 0`, `2 • Phat - A₁ᵀ A₁ - A₂ᵀ A₂ ≻ 0`, `Phat - A₂ᵀ A₂ ≻ 0`, `Phat - A₁ᵀ A₁ ≻ 0`,
`A₂ ≠ 0`), yet the total number `h` of linearly independent non-unit eigenvectors equals `4`
(`> 2 = Fintype.card (Fin 2)`, attaining `card ι₂ + A₂.rank = 4`) for both `ibs1PrecondMatrix`
and `ibs3PrecondMatrix`. -/
theorem theorprec1_3_nonunit_count_counterexample :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Phat : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
      Phat.PosDef ∧
      ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
      (Phat - A₂ᵀ * A₂).PosDef ∧
      (Phat - A₁ᵀ * A₁).PosDef ∧
      A₂ ≠ 0 ∧
      Module.finrank ℝ
          ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
            Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ) = 4 ∧
      Module.finrank ℝ
          ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
            Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ) = 4 := by
  dsimp only
  set A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  set Phat : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
    have heq : A₁ᵀ * A₁ - A₂ᵀ * A₂ = diagonal ![3 / 4, 3 / 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂] <;> norm_num
    rw [heq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPhat : Phat.PosDef := by
    have heq : Phat = diagonal ![2, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Phat]
    rw [heq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdiff_pd : (Phat - A₁ᵀ * A₁).PosDef := by
    have heq : Phat - A₁ᵀ * A₁ = 1 := by simp [Phat, A₁, two_smul]
    rw [heq]; exact PosDef.one
  have h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef :=
    posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff_pd.posSemidef
  have h2 : (Phat - A₂ᵀ * A₂).PosDef :=
    posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef hspd hdiff_pd.posSemidef
  have hA₂_ne : A₂ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; simp [A₂] at h00
  let s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let μ₁ : ℝ := (3 - s) / 4
  let μ₂ : ℝ := (3 + s) / 4
  have hμ₁_ne : μ₁ ≠ 1 := fun h ↦ by dsimp [μ₁] at h; linarith
  have hμ₂_ne : μ₂ ≠ 1 := fun h ↦ by
    have hs1 : s = 1 := by dsimp [μ₂] at h; linarith
    rw [hs1] at hs_sq; norm_num at hs_sq
  have hμ₁₂ : μ₁ ≠ μ₂ := fun h ↦ by dsimp [μ₁, μ₂] at h; linarith
  have hquad_top : ∀ {μ : ℝ}, (1 - μ) * (1 - 2 * μ) = 1 / 4 →
      ibsQuadraticSubmodule A₁ A₂ Phat μ = ⊤ := fun {μ} hroot ↦ by
    rw [eq_top_iff]
    intro y _
    rw [mem_ibsQuadraticSubmodule_iff]
    ext j
    have hA₁_id : A₁ᵀ * A₁ = 1 := by simp [A₁]
    have hA₂_id : A₂ᵀ * A₂ = (1 / 4 : ℝ) • 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [A₂] <;> norm_num
    rw [hA₁_id, hA₂_id]
    simp only [Phat, sub_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    linear_combination (y j) * hroot
  have hsub₁ : ibsQuadraticSubmodule A₁ A₂ Phat μ₁ = ⊤ :=
    hquad_top (by dsimp [μ₁]; linear_combination hs_sq / 8)
  have hsub₂ : ibsQuadraticSubmodule A₁ A₂ Phat μ₂ = ⊤ :=
    hquad_top (by dsimp [μ₂]; linear_combination hs_sq / 8)
  have hfour_le : ∀ (T : Matrix (((Fin 2 ⊕ Fin 2) ⊕ Fin 2)) (((Fin 2 ⊕ Fin 2) ⊕ Fin 2)) ℝ),
      Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ₁) = 2 →
      Module.finrank ℝ ↥(Module.End.eigenspace T.mulVecLin μ₂) = 2 →
      4 ≤ Module.finrank ℝ ↥(⨆ (μ : ℝ) (_ : μ ≠ 1), Module.End.eigenspace T.mulVecLin μ) :=
    fun T hd₁ hd₂ ↦ by
      set E := Module.End.eigenspace T.mulVecLin
      have hdisj : Disjoint (E μ₁) (E μ₂) :=
        (Module.End.eigenspaces_iSupIndep T.mulVecLin).pairwiseDisjoint hμ₁₂
      have hsup_dim : Module.finrank ℝ ↥(E μ₁ ⊔ E μ₂) = 4 := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (E μ₁) (E μ₂)
        rw [hdisj.eq_bot, finrank_bot, add_zero, hd₁, hd₂] at hadd
        exact hadd
      have hle : E μ₁ ⊔ E μ₂ ≤ ⨆ (μ : ℝ) (_ : μ ≠ 1), E μ :=
        sup_le (le_iSup₂ (f := fun (μ : ℝ) (_ : μ ≠ 1) ↦ E μ) μ₁ hμ₁_ne)
          (le_iSup₂ (f := fun (μ : ℝ) (_ : μ ≠ 1) ↦ E μ) μ₂ hμ₂_ne)
      rw [← hsup_dim]
      exact Submodule.finrank_mono hle
  have htop_dim : Module.finrank ℝ ↥(⊤ : Submodule ℝ (Fin 2 → ℝ)) = 2 := by
    rw [finrank_top, Module.finrank_pi ℝ, Fintype.card_fin]
  have hrk_le : A₂.rank ≤ 2 := A₂.rank_le_width
  have hibs1_eq : Module.finrank ℝ
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
        Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ) = 4 := by
    have hd₁ : Module.finrank ℝ
        ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ₁) = 2 := by
      rw [← (ibs1NonUnitEigenspaceEquiv hPhat.isUnit hμ₁_ne).finrank_eq, hsub₁, htop_dim]
    have hd₂ : Module.finrank ℝ
        ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin μ₂) = 2 := by
      rw [← (ibs1NonUnitEigenspaceEquiv hPhat.isUnit hμ₂_ne).finrank_eq, hsub₂, htop_dim]
    have hlo := hfour_le (ibs1PrecondMatrix A₁ A₂ Phat) hd₁ hd₂
    have hhi := (ibs1PrecondMatrix_eigenstructure_of_posDef hPhat hspd).2.2.2
    rw [Fintype.card_fin] at hhi
    omega
  have hibs3_eq : Module.finrank ℝ
      ↥(⨆ (μ : ℝ) (_ : μ ≠ 1),
        Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ) = 4 := by
    have hd₁ : Module.finrank ℝ
        ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ₁) = 2 := by
      rw [← (ibs3NonUnitEigenspaceEquiv hPhat.isUnit hμ₁_ne).finrank_eq, hsub₁, htop_dim]
    have hd₂ : Module.finrank ℝ
        ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin μ₂) = 2 := by
      rw [← (ibs3NonUnitEigenspaceEquiv hPhat.isUnit hμ₂_ne).finrank_eq, hsub₂, htop_dim]
    have hlo := hfour_le (ibs3PrecondMatrix A₁ A₂ Phat) hd₁ hd₂
    have hhi := (ibs3PrecondMatrix_eigenstructure_of_isUnit
      (A₁ := A₁) (A₂ := A₂) hPhat.isUnit).2.2.2
    rw [Fintype.card_fin] at hhi
    omega
  exact ⟨hspd, hPhat, h1, h2, hdiff_pd, hA₂_ne, hibs1_eq, hibs3_eq⟩

/-- **Non-degenerate counterexample to the `IBS3` unit-eigenvalue multiplicity formula
`card ι₁ + card ι₃ + card ι₂ - 2 * A₂.rank`**: on `ι₁ = ι₂ = ι₃ = Fin 2` with `A₁ = 1`,
`A₂ = diagonal ![1 / 2, 0]`, and `Phat = (2 : ℝ) • 1`, every standing and stationary-convergence
positive-definiteness assumption holds (`A₂ ≠ 0`, `A₂.rank = 1`), the formula
`card ι₁ + card ι₃ + card ι₂ - 2 * A₂.rank` evaluates to `4`, yet the geometric multiplicity of
`1` for `ibs3PrecondMatrix A₁ A₂ Phat` equals `3` and the nonzero vector `y₀ = ![0, 1] ∈ ker A₂`
does not lift to a unit eigenvector `vec3 0 y₀ 0`. -/
theorem theorprec3_unit_multiplicity_counterexample :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 / 2 : ℝ), 0]
    let Phat : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let y₀ : Fin 2 → ℝ := ![0, 1]
    (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
      Phat.PosDef ∧
      ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
      (Phat - A₂ᵀ * A₂).PosDef ∧
      (Phat - A₁ᵀ * A₁).PosDef ∧
      A₂ ≠ 0 ∧
      A₂.rank = 1 ∧
      Fintype.card (Fin 2) + Fintype.card (Fin 2) + Fintype.card (Fin 2) - 2 * A₂.rank = 4 ∧
      Module.finrank ℝ
          ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) = 3 ∧
      y₀ ≠ 0 ∧
      A₂ *ᵥ y₀ = 0 ∧
      vec3 0 y₀ 0 ∉ Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1 := by
  dsimp only
  set A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set A₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 / 2 : ℝ), 0]
  set Phat : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  set y₀ : Fin 2 → ℝ := ![0, 1]
  have hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
    have heq : A₁ᵀ * A₁ - A₂ᵀ * A₂ = diagonal ![3 / 4, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂]; norm_num
    rw [heq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPhat : Phat.PosDef := by
    have heq : Phat = diagonal ![2, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Phat]
    rw [heq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdiff_eq : Phat - A₁ᵀ * A₁ = 1 := by simp [Phat, A₁, two_smul]
  have hdiff_pd : (Phat - A₁ᵀ * A₁).PosDef := by rw [hdiff_eq]; exact PosDef.one
  have h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef :=
    posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff_pd.posSemidef
  have h2 : (Phat - A₂ᵀ * A₂).PosDef :=
    posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef hspd hdiff_pd.posSemidef
  have hA₂_ne : A₂ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; simp [A₂] at h00
  have hrk : A₂.rank = 1 := by
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [e₀] at h
    have hrange : LinearMap.range A₂.mulVecLin = Submodule.span ℝ {e₀} := by
      ext v
      rw [LinearMap.mem_range, Submodule.mem_span_singleton]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨(1 / 2 : ℝ) * u 0, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨![2 * c, 0], ?_⟩⟩
      · rw [← hu]; ext i; fin_cases i <;> simp [A₂, e₀, mulVec_diagonal]
      · rw [← hc]; ext i; fin_cases i <;> simp [A₂, e₀, mulVec_diagonal]
    change Module.finrank ℝ ↥(LinearMap.range A₂.mulVecLin) = 1
    rw [hrange]
    exact finrank_span_singleton he₀_ne
  have hformula :
      Fintype.card (Fin 2) + Fintype.card (Fin 2) + Fintype.card (Fin 2) - 2 * A₂.rank = 4 := by
    rw [hrk, Fintype.card_fin]
  have hdim3 :
      Module.finrank ℝ
        ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) = 3 := by
    rw [finrank_eigenspace_ibs3PrecondMatrix_one_of_sub_posSemidef hPhat.isUnit
      hdiff_pd.posSemidef]
    have hker_bot :
        LinearMap.ker (Phat - A₁ᵀ * A₁).mulVecLin ⊓ LinearMap.ker A₂.mulVecLin = ⊥ := by
      rw [hdiff_eq, mulVecLin_one, LinearMap.ker_id, bot_inf_eq]
    rw [hker_bot, finrank_bot, hrk, Fintype.card_fin]
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by have h := congr_fun h0 1; simp [y₀] at h
  have hy₀_ker : A₂ *ᵥ y₀ = 0 := by ext i; fin_cases i <;> simp [A₂, y₀, mulVec_diagonal]
  have hy₀_not_eig :
      vec3 0 y₀ 0 ∉ Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1 := by
    rw [mem_eigenspace_ibs3PrecondMatrix_one_iff hPhat.isUnit, hdiff_eq, one_mulVec, mulVec_zero]
    exact fun ⟨_, h⟩ ↦ hy₀_ne h
  exact ⟨hspd, hPhat, h1, h2, hdiff_pd, hA₂_ne, hrk, hformula, hdim3, hy₀_ne, hy₀_ker,
    hy₀_not_eig⟩

end Counterexamples

end Papers.arxiv_2603_00419
