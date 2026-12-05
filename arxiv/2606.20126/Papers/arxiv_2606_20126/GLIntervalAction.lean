module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.MobiusOrderIso
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# General Linear Group Möbius Action on the Unit Matrix Interval `[0, I]`

Formalization of Lemma `\ref{MZ}` and its consequences in Section 3 of Peter Šemrl's paper,
establishing the order-automorphism action `φ_T(X) = T (X (Tᵀ T - I) + I)⁻¹ X Tᵀ` of
`GL(n, ℝ)` on `[0, I]`, the homomorphism law `φ_{ST} = φ_S ∘ φ_T`, transitivity on the open
matrix interval `(0, I)`, and the congruence specialization `φ_O(X) = O X Oᵀ` for orthogonal `O`,
all proved under standard Lean axioms.

## Main declarations

* `isHermitian_transpose_mul_sub_one`, `Icc_zero_one_subset_domainU_gramSub`: `[0, I]` lies in
  `U_{Tᵀ T - I}` for every invertible real matrix `T`.
* `isHermitian_phiGLMat`, `phiGLSymm`, `coe_phiGLSymm`, `phiGLSymm_zero`, `phiGLSymm_one`,
  `phiGLSymm_mem_Icc_zero_one`: symmetry, endpoint preservation, and self-mapping on `[0, I]`.
* `phiGLMat_mul`, `phiGLSymm_mul`: composition homomorphism `φ_{S T}(X) = φ_S(φ_T(X))`
  (`\ref{mmaay}`).
* `lemma_MZ`: `φ_T` is an order isomorphism of `[0, I]` onto itself (`\ref{MZ}`, `\ref{lpy}`).
* `phiGLMat_half_one`, `exists_isUnit_phiGLMat_half_one_eq`, `exists_isUnit_phiGLMat_eq`:
  explicit formula `φ_T((1/2) I) = (I + (T Tᵀ)⁻¹)⁻¹` and transitivity of the `GL(n, ℝ)` action on
  the open matrix interval `(0, I)`.
* `phiGLMat_orthogonal`: orthogonal specialization `φ_O(X) = O X Oᵀ`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 3):
* Lemma `\ref{MZ}` and eqs. `\ref{lpy}`, `\ref{mmaay}` (lines 964–983):
  `Icc_zero_one_subset_domainU_gramSub`, `isHermitian_phiGLMat`, `phiGLSymm`, `phiGLMat_mul`,
  `phiGLSymm_mul`, `lemma_MZ`.
* Lines 984–990: `phiGLMat_half_one`, `exists_isUnit_phiGLMat_half_one_eq`,
  `exists_isUnit_phiGLMat_eq`, `phiGLMat_orthogonal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

section GLIntervalAction

private lemma isUnit_transpose_of_isUnit {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) : IsUnit Tᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hT

private lemma posDef_transpose_mul_self_of_isUnit {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) : (Tᵀ * T).PosDef := by
  let _ : Invertible T := hT.invertible
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosDef.conjTranspose_mul_self T fun v₁ v₂ hv ↦ ?_
  have h1 := congr_arg (T⁻¹ *ᵥ ·) hv
  simpa [Matrix.mulVec_mulVec] using h1

private lemma isHermitian_congruence {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) : (T * M * Tᵀ).IsHermitian := by
  have h := Matrix.isHermitian_conjTranspose_mul_mul Tᵀ hM
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma congruence_posSemidef {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) : (T * M * Tᵀ).PosSemidef := by
  have h := hM.conjTranspose_mul_mul_same Tᵀ
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma symm_congruence_le_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T)
    {A B : SymmetricMatrix n} :
    symmOf (T * (A : Matrix (Fin n) (Fin n) ℝ) * Tᵀ)
        (isHermitian_congruence T (symm_isHermitian A)) ≤
      symmOf (T * (B : Matrix (Fin n) (Fin n) ℝ) * Tᵀ)
        (isHermitian_congruence T (symm_isHermitian B)) ↔
      A ≤ B := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rw [symm_le_iff] at hle ⊢
    simp only [coe_symmOf] at hle
    let _ : Invertible T := hT.invertible
    let _ : Invertible Tᵀ := (isUnit_transpose_of_isUnit hT).invertible
    have hconj := congruence_posSemidef T⁻¹ hle
    have hmat : T⁻¹ * (T * (B : Matrix (Fin n) (Fin n) ℝ) * Tᵀ - T * A * Tᵀ) * (T⁻¹)ᵀ =
        (B : Matrix (Fin n) (Fin n) ℝ) - A := by
      rw [Matrix.transpose_nonsing_inv, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rwa [hmat] at hconj
  · rw [symm_le_iff] at hle ⊢
    simp only [coe_symmOf]
    have hmat : T * (B : Matrix (Fin n) (Fin n) ℝ) * Tᵀ - T * A * Tᵀ =
        T * ((B : Matrix (Fin n) (Fin n) ℝ) - A) * Tᵀ := by
      noncomm_ring
    rw [hmat]
    exact congruence_posSemidef T hle

/-- The matrix `Tᵀ * T - 1` is Hermitian for every `T : Matrix (Fin n) (Fin n) ℝ`. -/
theorem isHermitian_transpose_mul_sub_one {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    (Tᵀ * T - 1).IsHermitian := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isHermitian_conjTranspose_mul_self T).sub Matrix.isHermitian_one

/-- For every invertible real matrix `T`, the closed unit matrix interval `[0, I]` is contained
in `U_{Tᵀ T - I}`. -/
theorem Icc_zero_one_subset_domainU_gramSub {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) :
    Set.Icc (0 : SymmetricMatrix n) 1 ⊆
      domainU (symmOf (Tᵀ * T - 1) (isHermitian_transpose_mul_sub_one T)) := by
  let A : SymmetricMatrix n := symmOf (Tᵀ * T - 1) (isHermitian_transpose_mul_sub_one T)
  let γ : unitInterval → SymmetricMatrix n := fun t ↦ (t : ℝ) • 1
  have hγ_cont : Continuous γ := continuous_subtype_val.smul continuous_const
  have hγ_mem : γ '' Set.univ ⊆ domainW A := by
    rintro _ ⟨t, -, rfl⟩
    rw [mem_domainW_iff]
    have hmat : ((γ t : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) * A + 1 =
        (1 - (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (t : ℝ) • (Tᵀ * T) := by
      simp only [γ, A, coe_smul_symm, coe_one_symm, coe_symmOf]
      ext i j; simp; ring
    rw [hmat]
    exact (Matrix.PosDef.one_sub_smul_add_smul Matrix.PosDef.one
      (posDef_transpose_mul_self_of_isUnit hT) t.2).isUnit
  have h0_mem : (0 : SymmetricMatrix n) ∈ γ '' Set.univ := ⟨0, Set.mem_univ _, by simp [γ]⟩
  have h1_memU : (1 : SymmetricMatrix n) ∈ domainU A := by
    rw [domainU_def]
    exact ((isPreconnected_univ.image γ hγ_cont.continuousOn).subset_connectedComponentIn
      h0_mem hγ_mem) ⟨1, Set.mem_univ _, by simp [γ]⟩
  exact lemma_uzivee A (zero_mem_domainU A) h1_memU

/-- When `X ∈ W_{Tᵀ T - I}`, the Möbius action `φ_T(X) = T (X (Tᵀ T - I) + I)⁻¹ X Tᵀ` is
symmetric (Hermitian). -/
theorem isHermitian_phiGLMat {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) {X : SymmetricMatrix n}
    (hX : X ∈ domainW (symmOf (Tᵀ * T - 1) (isHermitian_transpose_mul_sub_one T))) :
    (phiGLMat T X).IsHermitian := by
  let A : SymmetricMatrix n := symmOf (Tᵀ * T - 1) (isHermitian_transpose_mul_sub_one T)
  have heq : phiGLMat T (X : Matrix (Fin n) (Fin n) ℝ) = T * psiMat A X * Tᵀ := by
    simp only [phiGLMat_def, mobiusMat_def, psiMat_def, A, coe_symmOf, Matrix.mul_assoc]
  rw [heq]
  exact isHermitian_congruence T (isHermitian_psiMat hX)

/-- The `GL(n, ℝ)` Möbius action `φ_T : [0, I] → S_n` given by `\ref{lpy}`. -/
@[expose] noncomputable def phiGLSymm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T)
    (X : Set.Icc (0 : SymmetricMatrix n) 1) : SymmetricMatrix n :=
  symmOf (phiGLMat T X.1)
    (isHermitian_phiGLMat T (domainU_subset_domainW _ (Icc_zero_one_subset_domainU_gramSub hT X.2)))

/-- Definitional expansion of `phiGLSymm`. -/
theorem phiGLSymm_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T)
    (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    phiGLSymm T hT X = symmOf (phiGLMat T X.1)
      (isHermitian_phiGLMat T
        (domainU_subset_domainW _ (Icc_zero_one_subset_domainU_gramSub hT X.2))) :=
  rfl

/-- Coercion of `phiGLSymm T hT X` to `Matrix (Fin n) (Fin n) ℝ`. -/
@[simp, grind =]
theorem coe_phiGLSymm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T)
    (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    ((phiGLSymm T hT X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = phiGLMat T X.1 :=
  rfl

/-- `φ_T(0) = 0`. -/
@[simp]
theorem phiGLSymm_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T)
    (h0 : (0 : SymmetricMatrix n) ∈ Set.Icc (0 : SymmetricMatrix n) 1) :
    phiGLSymm T hT ⟨0, h0⟩ = 0 := by
  apply ext_symm
  simp [phiGLMat_def, mobiusMat_def]

/-- `φ_T(I) = I` for every invertible `T`. -/
@[simp]
theorem phiGLSymm_one {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T)
    (h1 : (1 : SymmetricMatrix n) ∈ Set.Icc (0 : SymmetricMatrix n) 1) :
    phiGLSymm T hT ⟨1, h1⟩ = 1 := by
  apply ext_symm
  simp only [coe_phiGLSymm, coe_one_symm, phiGLMat_def, mobiusMat_def, Matrix.one_mul,
    sub_add_cancel, Matrix.mul_one]
  let _ : Invertible T := hT.invertible
  let _ : Invertible Tᵀ := (isUnit_transpose_of_isUnit hT).invertible
  have hinv : (Tᵀ * T)⁻¹ = T⁻¹ * (Tᵀ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, Matrix.mul_inv_of_invertible, Matrix.one_mul,
      Matrix.mul_inv_of_invertible]
  rw [hinv]
  calc T * (T⁻¹ * (Tᵀ)⁻¹) * Tᵀ
    _ = (T * T⁻¹) * ((Tᵀ)⁻¹ * Tᵀ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.mul_one]

private lemma phiGLSymm_eq_congruence_psiSymm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    let A := symmOf (Tᵀ * T - 1) (isHermitian_transpose_mul_sub_one T)
    let hXW := domainU_subset_domainW A (Icc_zero_one_subset_domainU_gramSub hT X.2)
    phiGLSymm T hT X =
      symmOf (T * (psiSymm A ⟨X.1, hXW⟩ : Matrix (Fin n) (Fin n) ℝ) * Tᵀ)
        (isHermitian_congruence T (symm_isHermitian _)) := by
  apply ext_symm
  simp only [coe_phiGLSymm, phiGLMat_def, mobiusMat_def, coe_symmOf, coe_psiSymm, psiMat_def,
    Matrix.mul_assoc]

/-- `φ_T` maps `[0, I]` into `[0, I]`. -/
theorem phiGLSymm_mem_Icc_zero_one {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T)
    (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    phiGLSymm T hT X ∈ Set.Icc (0 : SymmetricMatrix n) 1 := by
  let A : SymmetricMatrix n := symmOf (Tᵀ * T - 1) (isHermitian_transpose_mul_sub_one T)
  have h01 : (0 : SymmetricMatrix n) ≤ 1 := strictlyLoewnerLT_zero_one.le
  have h0_mem : (0 : SymmetricMatrix n) ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
    Set.left_mem_Icc.mpr h01
  have h1_mem : (1 : SymmetricMatrix n) ∈ Set.Icc (0 : SymmetricMatrix n) 1 :=
    Set.right_mem_Icc.mpr h01
  have h0U : (0 : SymmetricMatrix n) ∈ domainU A := zero_mem_domainU A
  have hXU : X.1 ∈ domainU A := Icc_zero_one_subset_domainU_gramSub hT X.2
  have h1U : (1 : SymmetricMatrix n) ∈ domainU A :=
    Icc_zero_one_subset_domainU_gramSub hT h1_mem
  have hle0 : psiSymm A ⟨0, domainU_subset_domainW A h0U⟩ ≤
      psiSymm A ⟨X.1, domainU_subset_domainW A hXU⟩ :=
    (psiSymm_le_psiSymm_iff_of_mem_domainU A h0U hXU).mpr X.2.1
  have hle1 : psiSymm A ⟨X.1, domainU_subset_domainW A hXU⟩ ≤
      psiSymm A ⟨1, domainU_subset_domainW A h1U⟩ :=
    (psiSymm_le_psiSymm_iff_of_mem_domainU A hXU h1U).mpr X.2.2
  have h0_le : phiGLSymm T hT ⟨0, h0_mem⟩ ≤ phiGLSymm T hT X := by
    rw [phiGLSymm_eq_congruence_psiSymm hT ⟨0, h0_mem⟩,
      phiGLSymm_eq_congruence_psiSymm hT X, symm_congruence_le_iff hT]
    exact hle0
  have h1_le : phiGLSymm T hT X ≤ phiGLSymm T hT ⟨1, h1_mem⟩ := by
    rw [phiGLSymm_eq_congruence_psiSymm hT X,
      phiGLSymm_eq_congruence_psiSymm hT ⟨1, h1_mem⟩, symm_congruence_le_iff hT]
    exact hle1
  exact ⟨by simpa only [phiGLSymm_zero hT h0_mem] using h0_le,
    by simpa only [phiGLSymm_one hT h1_mem] using h1_le⟩

private lemma phiGLMat_mul_of_isUnit {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hDT : IsUnit (X * (Tᵀ * T - 1) + 1))
    (hDST : IsUnit (X * ((S * T)ᵀ * (S * T) - 1) + 1)) :
    phiGLMat (S * T) X = phiGLMat S (phiGLMat T X) := by
  let DT : Matrix (Fin n) (Fin n) ℝ := X * (Tᵀ * T - 1) + 1
  let DST : Matrix (Fin n) (Fin n) ℝ := X * ((S * T)ᵀ * (S * T) - 1) + 1
  let Y : Matrix (Fin n) (Fin n) ℝ := phiGLMat T X
  let M : Matrix (Fin n) (Fin n) ℝ := Y * (Sᵀ * S - 1) + 1
  let _ : Invertible T := hT.invertible
  let _ : Invertible DT := hDT.invertible
  let _ : Invertible DST := hDST.invertible
  have hDST_eq : DST = X * Tᵀ * (Sᵀ * S - 1) * T + DT := by
    dsimp only [DST, DT]
    rw [Matrix.transpose_mul]
    noncomm_ring
  have hM_fac : M = T * DT⁻¹ * DST * T⁻¹ := by
    dsimp only [M, Y, phiGLMat_def, mobiusMat_def]
    calc T * DT⁻¹ * X * Tᵀ * (Sᵀ * S - 1) + 1
      _ = T * DT⁻¹ * (X * Tᵀ * (Sᵀ * S - 1) * T) * T⁻¹ +
            T * DT⁻¹ * DT * T⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one,
            Matrix.inv_mul_of_invertible]
      _ = T * DT⁻¹ * (X * Tᵀ * (Sᵀ * S - 1) * T + DT) * T⁻¹ := by noncomm_ring
      _ = T * DT⁻¹ * DST * T⁻¹ := by rw [hDST_eq]
  have hM_inv : M⁻¹ = T * DST⁻¹ * DT * T⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hM_fac]
    calc (T * DT⁻¹ * DST * T⁻¹) * (T * DST⁻¹ * DT * T⁻¹)
      _ = T * DT⁻¹ * DST * (T⁻¹ * T) * DST⁻¹ * DT * T⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * DT⁻¹ * (DST * DST⁻¹) * DT * T⁻¹ := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = T * (DT⁻¹ * DT) * T⁻¹ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]
  dsimp only [phiGLMat_def, mobiusMat_def]
  change (S * T) * DST⁻¹ * X * (S * T)ᵀ = S * M⁻¹ * Y * Sᵀ
  rw [hM_inv]
  dsimp only [Y, phiGLMat_def, mobiusMat_def]
  calc (S * T) * DST⁻¹ * X * (S * T)ᵀ
    _ = S * T * DST⁻¹ * X * Tᵀ * Sᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = S * T * DST⁻¹ * (DT * (T⁻¹ * T) * DT⁻¹) * X * Tᵀ * Sᵀ := by
        rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible,
          Matrix.mul_one]
    _ = S * (T * DST⁻¹ * DT * T⁻¹) * (T * DT⁻¹ * X * Tᵀ) * Sᵀ := by
        simp only [Matrix.mul_assoc]

/-- Equation `\ref{mmaay}`: for invertible `S, T` and `X ∈ [0, I]`,
`φ_{S T}(X) = φ_S(φ_T(X))`. -/
theorem phiGLMat_mul {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) (hT : IsUnit T)
    {X : SymmetricMatrix n} (hX : X ∈ Set.Icc (0 : SymmetricMatrix n) 1) :
    phiGLMat (S * T) X = phiGLMat S (phiGLMat T X) := by
  have hDT : IsUnit ((X : Matrix (Fin n) (Fin n) ℝ) * (Tᵀ * T - 1) + 1) := by
    have hW := domainU_subset_domainW _ (Icc_zero_one_subset_domainU_gramSub hT hX)
    simpa [mem_domainW_iff] using hW
  have hDST : IsUnit ((X : Matrix (Fin n) (Fin n) ℝ) * ((S * T)ᵀ * (S * T) - 1) + 1) := by
    have hW := domainU_subset_domainW _ (Icc_zero_one_subset_domainU_gramSub (hS.mul hT) hX)
    simpa [mem_domainW_iff] using hW
  exact phiGLMat_mul_of_isUnit hT hDT hDST

/-- Composition law for `phiGLSymm` on `[0, I]`: `φ_{S T}(X) = φ_S(φ_T(X))`. -/
theorem phiGLSymm_mul {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) (hT : IsUnit T)
    (X : Set.Icc (0 : SymmetricMatrix n) 1) :
    phiGLSymm (S * T) (hS.mul hT) X =
      phiGLSymm S hS ⟨phiGLSymm T hT X, phiGLSymm_mem_Icc_zero_one T hT X⟩ := by
  apply ext_symm
  simpa only [coe_phiGLSymm] using phiGLMat_mul hS hT X.2

private lemma phiGLMat_one {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    phiGLMat 1 X = X := by
  simp [phiGLMat_def, mobiusMat_def]

/-- **Lemma `MZ`**: For every invertible real `n × n` matrix `T`, the map
`φ_T : [0, I] → [0, I]` defined by `\ref{lpy}` is an order isomorphism of `[0, I]` onto itself. -/
theorem lemma_MZ {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T) :
    IsOrderIsoOn (Set.Icc (0 : SymmetricMatrix n) 1) (Set.Icc (0 : SymmetricMatrix n) 1)
      (fun X ↦ ⟨phiGLSymm T hT X, phiGLSymm_mem_Icc_zero_one T hT X⟩) := by
  have hT_inv : IsUnit T⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hT
  let _ : Invertible T := hT.invertible
  let f : Set.Icc (0 : SymmetricMatrix n) 1 → Set.Icc (0 : SymmetricMatrix n) 1 :=
    fun X ↦ ⟨phiGLSymm T hT X, phiGLSymm_mem_Icc_zero_one T hT X⟩
  let g : Set.Icc (0 : SymmetricMatrix n) 1 → Set.Icc (0 : SymmetricMatrix n) 1 :=
    fun Y ↦ ⟨phiGLSymm T⁻¹ hT_inv Y, phiGLSymm_mem_Icc_zero_one T⁻¹ hT_inv Y⟩
  have hgf : ∀ X : Set.Icc (0 : SymmetricMatrix n) 1, g (f X) = X := fun X ↦ by
    apply Subtype.ext; apply ext_symm
    change ((phiGLSymm T⁻¹ hT_inv ⟨phiGLSymm T hT X, _⟩ : SymmetricMatrix n) :
      Matrix (Fin n) (Fin n) ℝ) = X.1
    rw [coe_phiGLSymm, coe_phiGLSymm, ← phiGLMat_mul hT_inv hT X.2, Matrix.inv_mul_of_invertible,
      phiGLMat_one]
  have hfg : ∀ Y : Set.Icc (0 : SymmetricMatrix n) 1, f (g Y) = Y := fun Y ↦ by
    apply Subtype.ext; apply ext_symm
    change ((phiGLSymm T hT ⟨phiGLSymm T⁻¹ hT_inv Y, _⟩ : SymmetricMatrix n) :
      Matrix (Fin n) (Fin n) ℝ) = Y.1
    rw [coe_phiGLSymm, coe_phiGLSymm, ← phiGLMat_mul hT hT_inv Y.2, Matrix.mul_inv_of_invertible,
      phiGLMat_one]
  refine ⟨Function.bijective_iff_has_inverse.mpr ⟨g, hgf, hfg⟩, fun X Y ↦ ?_⟩
  let A : SymmetricMatrix n := symmOf (Tᵀ * T - 1) (isHermitian_transpose_mul_sub_one T)
  have hXU : X.1 ∈ domainU A := Icc_zero_one_subset_domainU_gramSub hT X.2
  have hYU : Y.1 ∈ domainU A := Icc_zero_one_subset_domainU_gramSub hT Y.2
  change X.1 ≤ Y.1 ↔ phiGLSymm T hT X ≤ phiGLSymm T hT Y
  rw [phiGLSymm_eq_congruence_psiSymm hT X, phiGLSymm_eq_congruence_psiSymm hT Y,
    symm_congruence_le_iff hT]
  exact (psiSymm_le_psiSymm_iff_of_mem_domainU A hXU hYU).symm

/-- Explicit value of `φ_T` at `(1 / 2) • I`: `φ_T((1 / 2) I) = (I + (T Tᵀ)⁻¹)⁻¹`. -/
theorem phiGLMat_half_one {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T) :
    phiGLMat T ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = (1 + (T * Tᵀ)⁻¹)⁻¹ := by
  let B : Matrix (Fin n) (Fin n) ℝ := Tᵀ * T + 1
  have hB_pd : B.PosDef := (posDef_transpose_mul_self_of_isUnit hT).add Matrix.PosDef.one
  let _ : Invertible T := hT.invertible
  let _ : Invertible Tᵀ := (isUnit_transpose_of_isUnit hT).invertible
  let _ : Invertible B := hB_pd.isUnit.invertible
  have hhalf_eq : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (Tᵀ * T - 1) + 1 =
      (1 / 2 : ℝ) • B := by
    ext i j; simp [B]; ring
  have hhalf_inv : ((1 / 2 : ℝ) • B)⁻¹ = (2 : ℝ) • B⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      one_smul, Matrix.mul_inv_of_invertible]
  have hleft : phiGLMat T ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = T * B⁻¹ * Tᵀ := by
    rw [phiGLMat_def, mobiusMat_def, hhalf_eq, hhalf_inv]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    norm_num
  have hTTt_inv : (T * Tᵀ)⁻¹ = (Tᵀ)⁻¹ * T⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, Matrix.mul_inv_of_invertible, Matrix.one_mul,
      Matrix.mul_inv_of_invertible]
  have hright : (1 + (T * Tᵀ)⁻¹)⁻¹ = T * B⁻¹ * Tᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hTTt_inv]
    have hfac : (1 : Matrix (Fin n) (Fin n) ℝ) + (Tᵀ)⁻¹ * T⁻¹ = (Tᵀ)⁻¹ * B * T⁻¹ := by
      dsimp only [B]
      rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (Tᵀ)⁻¹ Tᵀ T,
        Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_inv_of_invertible,
        Matrix.mul_one, add_comm]
    rw [hfac]
    calc ((Tᵀ)⁻¹ * B * T⁻¹) * (T * B⁻¹ * Tᵀ)
      _ = (Tᵀ)⁻¹ * B * (T⁻¹ * T) * B⁻¹ * Tᵀ := by simp only [Matrix.mul_assoc]
      _ = (Tᵀ)⁻¹ * (B * B⁻¹) * Tᵀ := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.inv_mul_of_invertible]
  exact hleft.trans hright.symm

/-- Transitivity from `(1 / 2) I`: for every `C ∈ (0, I)`, there exists an invertible `T` with
`φ_T((1 / 2) I) = C`. -/
theorem exists_isUnit_phiGLMat_half_one_eq {n : ℕ} {C : SymmetricMatrix n}
    (hC : C ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T ∧
      phiGLMat T ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = C := by
  let CM : Matrix (Fin n) (Fin n) ℝ := C
  have hC0 : CM.PosDef := by simpa [CM, strictlyLoewnerLT_iff] using hC.1
  have h1C : (1 - CM).PosDef := by simpa [CM, strictlyLoewnerLT_iff] using hC.2
  have hCM_le_one : CM ≤ 1 := Matrix.le_iff.mpr (by simpa [CM] using symm_le_iff.mp hC.2.le)
  have hone_le_inv : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ CM⁻¹ := by
    simpa using hC0.inv_le_inv hCM_le_one
  let _ : Invertible CM := hC0.isUnit.invertible
  let S : Matrix (Fin n) (Fin n) ℝ := CM⁻¹ - 1
  have hS_unit : IsUnit S := by
    have hfac : S = CM⁻¹ * (1 - CM) := by
      dsimp only [S]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.inv_mul_of_invertible]
    rw [hfac]
    exact hC0.inv.isUnit.mul h1C.isUnit
  have hS_pd : S.PosDef := (Matrix.le_iff.mp hone_le_inv).posDef_iff_isUnit.mpr hS_unit
  obtain ⟨G, hG⟩ := hS_pd.inv.exists_generalLinearGroup_mul_transpose_eq
  refine ⟨(G : Matrix (Fin n) (Fin n) ℝ), G.isUnit, ?_⟩
  rw [phiGLMat_half_one G.isUnit, hG]
  let _ : Invertible S := hS_pd.isUnit.invertible
  rw [Matrix.inv_inv_of_invertible]
  have hadd : (1 : Matrix (Fin n) (Fin n) ℝ) + S = CM⁻¹ := by
    dsimp only [S]; abel
  rw [hadd, Matrix.inv_inv_of_invertible]

/-- Full transitivity on `(0, I)`: for every `C, D ∈ (0, I)`, there exists an invertible `R`
with `φ_R(C) = D`. -/
theorem exists_isUnit_phiGLMat_eq {n : ℕ} {C D : SymmetricMatrix n}
    (hC : C ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    (hD : D ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, IsUnit R ∧ phiGLMat R C = D := by
  obtain ⟨T₁, hT₁, hphi₁⟩ := exists_isUnit_phiGLMat_half_one_eq hC
  obtain ⟨T₂, hT₂, hphi₂⟩ := exists_isUnit_phiGLMat_half_one_eq hD
  let _ : Invertible T₁ := hT₁.invertible
  let R : Matrix (Fin n) (Fin n) ℝ := T₂ * T₁⁻¹
  have hR : IsUnit R := hT₂.mul (Matrix.isUnit_nonsing_inv_iff.mpr hT₁)
  refine ⟨R, hR, ?_⟩
  have hhalf_mem : ((1 / 2 : ℝ) • (1 : SymmetricMatrix n)) ∈ Set.Icc (0 : SymmetricMatrix n) 1 := by
    refine ⟨?_, ?_⟩
    · rw [symm_le_iff, coe_smul_symm, coe_zero_symm, sub_zero, coe_one_symm]
      exact Matrix.PosDef.one.posSemidef.smul (by norm_num)
    · rw [symm_le_iff, coe_one_symm, coe_smul_symm, coe_one_symm]
      have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
        ext i j; simp; ring
      rw [hmat]
      exact Matrix.PosDef.one.posSemidef.smul (by norm_num)
  have hmul_eq : R * T₁ = T₂ := by
    dsimp only [R]
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  have hcomp := phiGLMat_mul hR hT₁ hhalf_mem
  rw [hmul_eq, coe_smul_symm, coe_one_symm, hphi₁, hphi₂] at hcomp
  exact hcomp.symm

/-- Orthogonal specialization: if `O ∈ O(n)`, then `φ_O(X) = O X Oᵀ` for every `X`. -/
@[simp]
theorem phiGLMat_orthogonal {n : ℕ} (O : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    phiGLMat (O : Matrix (Fin n) (Fin n) ℝ) X =
      (O : Matrix (Fin n) (Fin n) ℝ) * X * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have hOtO : (O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (O : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self O
  simp [phiGLMat_def, mobiusMat_def, hOtO]

end GLIntervalAction

end Papers.arxiv_2606_20126
