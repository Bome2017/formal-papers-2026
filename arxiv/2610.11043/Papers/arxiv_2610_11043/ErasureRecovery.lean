module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deguang Han, Shankhadeep Mondal, Kai Liu,
   Omar Nour, "Vanishing Moment Dilations and Applications to Balanced and Graph Frames",
   arXiv:2610.11043, https://arxiv.org/abs/2610.11043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11043.DualFrames
public import Papers.arxiv_2610_11043.TotalNonsingularity
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.LinearAlgebra.Lagrange

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Exact and Approximate Erasure Recovery for `A`-Balanced Frames

Formalization of Section 2 (Subsections 2.1 and 2.2) of `main.tex`
(`arXiv:2610.11043`):

1. **Exact recovery from vanishing `A`-moments (Subsection 2.1)**:
   * Column-submatrix and subvector restrictions `colSubmatrix`, `complColSubmatrix`,
     `erasedSubvec`, `survivingSubvec`, and the erasure-complement balancing relation
     `A_Λ *ᵥ c_Λ = -(A_{Λᶜ} *ᵥ c_{Λᶜ})`.
   * Unique recovery under injective column submatrices, the normal-equation formula
     `c_Λ = -((A_Λᴴ * A_Λ)⁻¹ * A_Λᴴ * A_{Λᶜ}) *ᵥ c_{Λᶜ}`, the square invertible formula
     `c_Λ = -(A_Λ⁻¹ * A_{Λᶜ}) *ᵥ c_{Λᶜ}`, and uniform recovery for totally nonsingular
     matrices `IsTotallyNonsingular A`.
   * Explicit 1-erasure and 2-erasure recovery formulas (`single_erasure_recovery`,
     `two_erasure_recovery`).
   * Rectangular Vandermonde erasure recovery (`vandermonde_erasure_recovery_matrix`), explicit
     Vandermonde inverse via Lagrange basis polynomials (`vandermondeRect_submatrix_inv_apply`,
     `vandermonde_erasure_recovery_lagrange`), and 1- and 2-erasure Vandermonde formulas.
   * Example 2.1 (`example21_erasure_zero_two_four`, `example21_uniform_erasure_recovery`):
     exact recovery for the 5-vector `vandermondeRect 3 (oneBasedNodes 5)`-balanced frame in `ℝ²`.
2. **RIP iterative approximation and exponential convergence (Subsection 2.2)**:
   * Restricted Isometry Property `HasRIP 𝕜 k δ A` and equivalence with
     `Matrix.IsRestrictedIsometry` over `ℝ` (`hasRIP_real_iff_isRestrictedIsometry`).
   * Diagonal erasure projector `erasureDiagMatrix 𝕜 Λ`, erasure and surviving frame operators
     `erasureOp 𝕜 F G Λ` and `survivingOp 𝕜 F G Λ`, decomposition `x = E_Λ x + R_Λ x`, and
     factorization `E_Λ = Θ_G^* ∘ D_Λ ∘ Θ_F`.
   * Equivalence of `HasRIP 𝕜 k δ A` with operator-norm bounds
     `‖Matrix.toEuclideanCLM (D_Λ - D_Λ * Aᴴ * A * D_Λ)‖ ≤ δ` and
     `‖1 - Matrix.toEuclideanCLM (A_Λᴴ * A_Λ)‖ ≤ δ` (`hasRIP_iff_forall_opNorm_le`).
   * Non-erased-data reformulation `A * D_Λ *ᵥ (Θ_F x) = -(A * (1 - D_Λ) *ᵥ (Θ_F x))`.
   * Iterative approximations `approxIterMat A Λ m` and `approxSignal 𝕜 F G A Λ m x`, error
     identity `x - x^{(m)} = Θ_G^* (D_Λ - D_Λ * Aᴴ * A * D_Λ)^m Θ_F x`, and exponential decay
     `‖x - x^{(m)}‖ ≤ δ ^ m * Real.sqrt B_F * Real.sqrt B_G * ‖x‖`.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_11043

open FiniteFrame
open scoped InnerProductSpace InnerProduct Matrix

/-! ### 1. Submatrix/Subvector Restrictions and Balancing Relation (Subsection 2.1) -/

section SubmatrixRestrictions

variable {κ ι R : Type*}

/-- The column submatrix `A_Λ` of `A : Matrix κ ι R` indexed by columns in `Λ : Finset ι`. -/
@[expose] def colSubmatrix (A : Matrix κ ι R) (Λ : Finset ι) : Matrix κ Λ R :=
  A.submatrix id Subtype.val

/-- Definitional equation for `colSubmatrix`. -/
@[simp]
theorem colSubmatrix_def (A : Matrix κ ι R) (Λ : Finset ι) :
    colSubmatrix A Λ = A.submatrix id Subtype.val := rfl

/-- Entrywise evaluation of `colSubmatrix`. -/
@[simp, grind =]
theorem colSubmatrix_apply (A : Matrix κ ι R) (Λ : Finset ι) (i : κ) (j : Λ) :
    colSubmatrix A Λ i j = A i j.1 := rfl

/-- The complementary column submatrix `A_{Λᶜ}` of `A : Matrix κ ι R` indexed by `j ∉ Λ`. -/
@[expose] def complColSubmatrix (A : Matrix κ ι R) (Λ : Finset ι) : Matrix κ {j : ι // j ∉ Λ} R :=
  A.submatrix id Subtype.val

/-- Definitional equation for `complColSubmatrix`. -/
@[simp]
theorem complColSubmatrix_def (A : Matrix κ ι R) (Λ : Finset ι) :
    complColSubmatrix A Λ = A.submatrix id Subtype.val := rfl

/-- Entrywise evaluation of `complColSubmatrix`. -/
@[simp, grind =]
theorem complColSubmatrix_apply (A : Matrix κ ι R) (Λ : Finset ι) (i : κ)
    (j : {j : ι // j ∉ Λ}) :
    complColSubmatrix A Λ i j = A i j.1 := rfl

/-- Restriction `c_Λ` of a coefficient vector `c : ι → R` to an erasure subset `Λ : Finset ι`. -/
@[expose] def erasedSubvec (c : ι → R) (Λ : Finset ι) : Λ → R :=
  fun j ↦ c j.1

/-- Definitional equation for `erasedSubvec`. -/
@[simp]
theorem erasedSubvec_def (c : ι → R) (Λ : Finset ι) :
    erasedSubvec c Λ = fun j : Λ ↦ c j.1 := rfl

/-- Entrywise evaluation of `erasedSubvec`. -/
@[simp, grind =]
theorem erasedSubvec_apply (c : ι → R) (Λ : Finset ι) (j : Λ) :
    erasedSubvec c Λ j = c j.1 := rfl

/-- Restriction `c_{Λᶜ}` of a coefficient vector `c : ι → R` to surviving indices `j ∉ Λ`. -/
@[expose] def survivingSubvec (c : ι → R) (Λ : Finset ι) : {j : ι // j ∉ Λ} → R :=
  fun j ↦ c j.1

/-- Definitional equation for `survivingSubvec`. -/
@[simp]
theorem survivingSubvec_def (c : ι → R) (Λ : Finset ι) :
    survivingSubvec c Λ = fun j : {j : ι // j ∉ Λ} ↦ c j.1 := rfl

/-- Entrywise evaluation of `survivingSubvec`. -/
@[simp, grind =]
theorem survivingSubvec_apply (c : ι → R) (Λ : Finset ι) (j : {j : ι // j ∉ Λ}) :
    survivingSubvec c Λ j = c j.1 := rfl

/-- Splitting `A *ᵥ c` across an erasure index set `Λ` and its complement `Λᶜ`. -/
theorem colSubmatrix_mulVec_add_complColSubmatrix_mulVec [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (A : Matrix κ ι R) (c : ι → R) (Λ : Finset ι) :
    (colSubmatrix A Λ) *ᵥ (erasedSubvec c Λ) +
      (complColSubmatrix A Λ) *ᵥ (survivingSubvec c Λ) = A *ᵥ c := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, colSubmatrix_apply, erasedSubvec_apply,
    complColSubmatrix_apply, survivingSubvec_apply]
  have h1 : (∑ j : Λ, A i j.1 * c j.1) = ∑ j ∈ Λ, A i j * c j :=
    Finset.sum_coe_sort Λ (fun j ↦ A i j * c j)
  have h2 : (∑ j : {j : ι // j ∉ Λ}, A i j.1 * c j.1) = ∑ j ∈ Λᶜ, A i j * c j :=
    (Finset.sum_subtype Λᶜ (fun _ ↦ Finset.mem_compl) (fun j ↦ A i j * c j)).symm
  rw [h1, h2, Finset.sum_add_sum_compl]

/-- Erasure-complement balancing relation `A_Λ *ᵥ c_Λ = -(A_{Λᶜ} *ᵥ c_{Λᶜ})` whenever
`A *ᵥ c = 0`. -/
theorem colSubmatrix_mulVec_erasedSubvec_eq_neg [CommRing R] [Fintype ι] [DecidableEq ι]
    {A : Matrix κ ι R} {c : ι → R} (hAc : A *ᵥ c = 0) (Λ : Finset ι) :
    (colSubmatrix A Λ) *ᵥ (erasedSubvec c Λ) =
      -((complColSubmatrix A Λ) *ᵥ (survivingSubvec c Λ)) := by
  have hsplit := colSubmatrix_mulVec_add_complColSubmatrix_mulVec A c Λ
  rw [hAc] at hsplit
  exact eq_neg_of_add_eq_zero_left hsplit

end SubmatrixRestrictions

section VanishingMomentCoefficients

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- If `F` has vanishing `A`-moments, then `A *ᵥ (fun j ↦ ⟪x, F j⟫_𝕜) = 0` for every `x : E`. -/
theorem mulVec_inner_left_eq_zero_of_hasVanishingAMoment {A : Matrix κ ι 𝕜} {F : ι → E}
    (hF : HasVanishingAMoment 𝕜 A F) (x : E) :
    A *ᵥ (fun j ↦ ⟪x, F j⟫_𝕜) = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hi : ∑ j : ι, A i j • F j = 0 := hF i
  have hinner : ⟪x, ∑ j : ι, A i j • F j⟫_𝕜 = 0 := by rw [hi, inner_zero_right]
  rw [inner_sum] at hinner
  simpa only [inner_smul_right] using hinner

/-- Erasure-complement balancing relation `A_Λ *ᵥ c_Λ = -(A_{Λᶜ} *ᵥ c_{Λᶜ})` for the inner
product coefficients `c j = ⟪x, F j⟫_𝕜` of an `A`-balanced frame. -/
theorem colSubmatrix_mulVec_erasedSubvec_inner_eq_neg [DecidableEq ι] {A : Matrix κ ι 𝕜}
    {F : ι → E} (hF : HasVanishingAMoment 𝕜 A F) (x : E) (Λ : Finset ι) :
    (colSubmatrix A Λ) *ᵥ (erasedSubvec (fun j ↦ ⟪x, F j⟫_𝕜) Λ) =
      -((complColSubmatrix A Λ) *ᵥ (survivingSubvec (fun j ↦ ⟪x, F j⟫_𝕜) Λ)) :=
  colSubmatrix_mulVec_erasedSubvec_eq_neg
    (mulVec_inner_left_eq_zero_of_hasVanishingAMoment hF x) Λ

end VanishingMomentCoefficients

/-! ### 2. General Exact Recovery Formulas (Subsection 2.1) -/

section ExactRecoveryGeneral

variable {κ ι R : Type*}

/-- Uniqueness of erased coefficients when `colSubmatrix A Λ` has injective `mulVec` (full column
rank). -/
theorem erasedSubvec_unique_of_injective [CommRing R] [Fintype ι] [DecidableEq ι]
    {A : Matrix κ ι R} {c : ι → R} (hAc : A *ᵥ c = 0) {Λ : Finset ι}
    (hinj : Function.Injective (colSubmatrix A Λ).mulVec) {y : Λ → R}
    (hy : (colSubmatrix A Λ) *ᵥ y = -((complColSubmatrix A Λ) *ᵥ (survivingSubvec c Λ))) :
    erasedSubvec c Λ = y :=
  hinj ((colSubmatrix_mulVec_erasedSubvec_eq_neg hAc Λ).trans hy.symm)

/-- Normal-equation exact recovery formula
`c_Λ = -((A_Λᴴ * A_Λ)⁻¹ * A_Λᴴ * A_{Λᶜ}) *ᵥ c_{Λᶜ}` when `A_Λᴴ * A_Λ` is invertible. -/
theorem erasedSubvec_eq_normal [CommRing R] [StarRing R] [Fintype κ] [Fintype ι] [DecidableEq ι]
    {A : Matrix κ ι R} {c : ι → R} (hAc : A *ᵥ c = 0) {Λ : Finset ι}
    (hGram : IsUnit ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)) :
    erasedSubvec c Λ =
      -((((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)⁻¹ * (colSubmatrix A Λ)ᴴ *
          complColSubmatrix A Λ) *ᵥ (survivingSubvec c Λ)) := by
  have hbal := colSubmatrix_mulVec_erasedSubvec_eq_neg hAc Λ
  have hdet : IsUnit ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hGram
  have hinv : ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)⁻¹ *
      ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  calc erasedSubvec c Λ
      = (1 : Matrix Λ Λ R) *ᵥ (erasedSubvec c Λ) := (Matrix.one_mulVec _).symm
    _ = (((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)⁻¹ *
          ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)) *ᵥ (erasedSubvec c Λ) := by rw [hinv]
    _ = ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)⁻¹ *ᵥ
          ((colSubmatrix A Λ)ᴴ *ᵥ ((colSubmatrix A Λ) *ᵥ (erasedSubvec c Λ))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)⁻¹ *ᵥ
          ((colSubmatrix A Λ)ᴴ *ᵥ (-((complColSubmatrix A Λ) *ᵥ (survivingSubvec c Λ)))) := by
        rw [hbal]
    _ = -((((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)⁻¹ * (colSubmatrix A Λ)ᴴ *
          complColSubmatrix A Λ) *ᵥ (survivingSubvec c Λ)) := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Square invertible exact recovery formula `c_Λ = -(A_Λ⁻¹ * A_{Λᶜ}) *ᵥ c_{Λᶜ}` when
`Λ.card = m` and `A_Λ` is invertible. -/
theorem erasedSubvec_eq_inv_mulVec [CommRing R] [Fintype ι] [DecidableEq ι] {m : ℕ}
    {A : Matrix (Fin m) ι R} {c : ι → R} (hAc : A *ᵥ c = 0) {Λ : Finset ι} (hΛ : Λ.card = m)
    (e : Fin m ≃ Λ) (hdet : IsUnit ((colSubmatrix A Λ).submatrix id e).det) :
    erasedSubvec c Λ ∘ e =
      -((((colSubmatrix A Λ).submatrix id e)⁻¹ * complColSubmatrix A Λ) *ᵥ
        (survivingSubvec c Λ)) := by
  have _ := hΛ
  set M : Matrix (Fin m) (Fin m) R := (colSubmatrix A Λ).submatrix id e
  have hbal : M *ᵥ (erasedSubvec c Λ ∘ e) =
      -((complColSubmatrix A Λ) *ᵥ (survivingSubvec c Λ)) := by
    rw [← colSubmatrix_mulVec_erasedSubvec_eq_neg hAc Λ]
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact Equiv.sum_comp e (fun j : Λ ↦ colSubmatrix A Λ i j * erasedSubvec c Λ j)
  calc erasedSubvec c Λ ∘ e
      = (1 : Matrix (Fin m) (Fin m) R) *ᵥ (erasedSubvec c Λ ∘ e) := (Matrix.one_mulVec _).symm
    _ = (M⁻¹ * M) *ᵥ (erasedSubvec c Λ ∘ e) := by rw [Matrix.nonsing_inv_mul M hdet]
    _ = M⁻¹ *ᵥ (M *ᵥ (erasedSubvec c Λ ∘ e)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = M⁻¹ *ᵥ (-((complColSubmatrix A Λ) *ᵥ (survivingSubvec c Λ))) := by rw [hbal]
    _ = -((M⁻¹ * complColSubmatrix A Λ) *ᵥ (survivingSubvec c Λ)) := by
        rw [Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]

/-- Total nonsingularity guarantees exact unique recovery of every erasure pattern `Λ` of
cardinality at most `Fintype.card κ`. -/
theorem IsTotallyNonsingular.erasedSubvec_unique [CommRing R] [IsDomain R] [Fintype κ]
    [Fintype ι] {A : Matrix κ ι R} (hA : IsTotallyNonsingular A)
    {c c' : ι → R} (hAc : A *ᵥ c = 0) (hAc' : A *ᵥ c' = 0) {Λ : Finset ι}
    (hΛ : Λ.card ≤ Fintype.card κ) (hsurv : survivingSubvec c' Λ = survivingSubvec c Λ) :
    erasedSubvec c' Λ = erasedSubvec c Λ := by
  classical
  refine (erasedSubvec_unique_of_injective hAc (hA.mulVec_col_submatrix_injective Λ hΛ) ?_).symm
  rw [← hsurv]
  exact colSubmatrix_mulVec_erasedSubvec_eq_neg hAc' Λ

/-- Explicit 1-erasure recovery formula: if `A *ᵥ c = 0` and `A i lam ≠ 0`, then
`c lam = -(A i lam)⁻¹ * ∑ j ∈ Finset.univ.erase lam, A i j * c j`. -/
theorem single_erasure_recovery {𝕜 : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix κ ι 𝕜} {c : ι → 𝕜} (hAc : A *ᵥ c = 0) (lam : ι) (i : κ)
    (hilam : A i lam ≠ 0) :
    c lam = -(A i lam)⁻¹ * ∑ j ∈ Finset.univ.erase lam, A i j * c j := by
  have hi0 : (A *ᵥ c) i = 0 := congrFun hAc i
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ lam)] at hi0
  have hmul : A i lam * c lam = -(∑ j ∈ Finset.univ.erase lam, A i j * c j) :=
    eq_neg_of_add_eq_zero_left hi0
  calc c lam = (A i lam)⁻¹ * (A i lam * c lam) := by
        rw [← mul_assoc, inv_mul_cancel₀ hilam, one_mul]
    _ = -(A i lam)⁻¹ * ∑ j ∈ Finset.univ.erase lam, A i j * c j := by
        rw [hmul, mul_neg, neg_mul]

/-- Total nonsingularity guarantees exact 1-erasure recovery from any single erased coefficient. -/
theorem IsTotallyNonsingular.single_erasure_recovery {𝕜 : Type*} [Field 𝕜] [Fintype ι]
    [DecidableEq ι] [Nonempty κ] {A : Matrix κ ι 𝕜} (hA : IsTotallyNonsingular A)
    {c : ι → 𝕜} (hAc : A *ᵥ c = 0) (lam : ι) :
    ∃ (i : κ), A i lam ≠ 0 ∧
      c lam = -(A i lam)⁻¹ * ∑ j ∈ Finset.univ.erase lam, A i j * c j := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hdet : (A.submatrix (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ lam)).det ≠ 0 :=
    hA (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [Matrix.det_fin_one] at hdet
  exact ⟨i₀, hdet, Papers.arxiv_2610_11043.single_erasure_recovery hAc lam i₀ hdet⟩

/-- Explicit 2-erasure recovery formula via Cramér's rule / `2 × 2` matrix inversion whenever
`Δ = A i₁ lam₁ * A i₂ lam₂ - A i₁ lam₂ * A i₂ lam₁ ≠ 0`. -/
theorem two_erasure_recovery {𝕜 : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix κ ι 𝕜} {c : ι → 𝕜} (hAc : A *ᵥ c = 0) {lam₁ lam₂ : ι} (hlam : lam₁ ≠ lam₂)
    (i₁ i₂ : κ) (hdet : A i₁ lam₁ * A i₂ lam₂ - A i₁ lam₂ * A i₂ lam₁ ≠ 0) :
    let Λ : Finset ι := {lam₁, lam₂}
    let S₁ : 𝕜 := ∑ j ∈ Finset.univ \ Λ, A i₁ j * c j
    let S₂ : 𝕜 := ∑ j ∈ Finset.univ \ Λ, A i₂ j * c j
    let Δ : 𝕜 := A i₁ lam₁ * A i₂ lam₂ - A i₁ lam₂ * A i₂ lam₁
    c lam₁ = -(A i₂ lam₂ * S₁ - A i₁ lam₂ * S₂) / Δ ∧
      c lam₂ = -(-A i₂ lam₁ * S₁ + A i₁ lam₁ * S₂) / Δ := by
  intro Λ S₁ S₂ Δ
  have hrow : ∀ r : κ,
      A r lam₁ * c lam₁ + A r lam₂ * c lam₂ = -(∑ j ∈ Finset.univ \ Λ, A r j * c j) := by
    intro r
    have hr0 : (A *ᵥ c) r = 0 := congrFun hAc r
    rw [Matrix.mulVec, dotProduct,
      ← Finset.sum_sdiff (Finset.subset_univ Λ)] at hr0
    have hpair : ∑ j ∈ Λ, A r j * c j = A r lam₁ * c lam₁ + A r lam₂ * c lam₂ := by
      simp [Λ, Finset.sum_pair hlam]
    rw [hpair] at hr0
    exact eq_neg_of_add_eq_zero_right hr0
  have heq₁ : A i₁ lam₁ * c lam₁ + A i₁ lam₂ * c lam₂ = -S₁ := hrow i₁
  have heq₂ : A i₂ lam₁ * c lam₁ + A i₂ lam₂ * c lam₂ = -S₂ := hrow i₂
  constructor
  · have hlin : Δ * c lam₁ = -(A i₂ lam₂ * S₁ - A i₁ lam₂ * S₂) := by
      calc Δ * c lam₁
          = A i₂ lam₂ * (A i₁ lam₁ * c lam₁ + A i₁ lam₂ * c lam₂) -
              A i₁ lam₂ * (A i₂ lam₁ * c lam₁ + A i₂ lam₂ * c lam₂) := by
            dsimp only [Δ]; ring
        _ = A i₂ lam₂ * (-S₁) - A i₁ lam₂ * (-S₂) := by rw [heq₁, heq₂]
        _ = -(A i₂ lam₂ * S₁ - A i₁ lam₂ * S₂) := by ring
    exact (eq_div_iff hdet).mpr (by rw [mul_comm, hlin])
  · have hlin : Δ * c lam₂ = -(-A i₂ lam₁ * S₁ + A i₁ lam₁ * S₂) := by
      calc Δ * c lam₂
          = -A i₂ lam₁ * (A i₁ lam₁ * c lam₁ + A i₁ lam₂ * c lam₂) +
              A i₁ lam₁ * (A i₂ lam₁ * c lam₁ + A i₂ lam₂ * c lam₂) := by
            dsimp only [Δ]; ring
        _ = -A i₂ lam₁ * (-S₁) + A i₁ lam₁ * (-S₂) := by rw [heq₁, heq₂]
        _ = -(-A i₂ lam₁ * S₁ + A i₁ lam₁ * S₂) := by ring
    exact (eq_div_iff hdet).mpr (by rw [mul_comm, hlin])

end ExactRecoveryGeneral

/-! ### 3. Vandermonde Exact Recovery and Lagrange Interpolation Inverse (Subsection 2.1) -/

section VandermondeRecovery

variable {𝕜 ι : Type*} [Field 𝕜]

/-- Determinant of a square `r × r` Vandermonde submatrix `vandermondeRect r (t ∘ lam)`. -/
theorem det_vandermondeRect_comp {r : ℕ} (t : ι → 𝕜) (lam : Fin r → ι) :
    (vandermondeRect r (t ∘ lam)).det =
      ∏ p : Fin r, ∏ q ∈ Finset.Ioi p, (t (lam q) - t (lam p)) := by
  rw [← Matrix.det_transpose, vandermondeRect_transpose_eq_vandermonde, Matrix.det_vandermonde]
  rfl

/-- Invertibility of a square `r × r` Vandermonde submatrix `vandermondeRect r (t ∘ lam)` when `t`
and `lam` are injective. -/
theorem det_vandermondeRect_comp_ne_zero {r : ℕ} {t : ι → 𝕜} (ht : Function.Injective t)
    {lam : Fin r → ι} (hlam : Function.Injective lam) :
    (vandermondeRect r (t ∘ lam)).det ≠ 0 := by
  rw [← Matrix.det_transpose, vandermondeRect_transpose_eq_vandermonde,
    Matrix.det_vandermonde_ne_zero_iff]
  exact ht.comp hlam

/-- Explicit matrix inverse of `V_Λ = vandermondeRect Λ.card (fun q ↦ t (eΛ q).1)` in terms of
the coefficients of the Lagrange basis polynomials `Lagrange.basis Λ t (eΛ q).1`. -/
theorem vandermondeRect_submatrix_inv_apply [DecidableEq ι] {t : ι → 𝕜}
    (ht : Function.Injective t) (Λ : Finset ι) (eΛ : Fin Λ.card ≃ Λ)
    (q k : Fin Λ.card) :
    (vandermondeRect Λ.card (fun p ↦ t (eΛ p).1))⁻¹ q k =
      (Lagrange.basis Λ t (eΛ q).1).coeff k.1 := by
  set V : Matrix (Fin Λ.card) (Fin Λ.card) 𝕜 := vandermondeRect Λ.card (fun p ↦ t (eΛ p).1)
  set Γ : Matrix (Fin Λ.card) (Fin Λ.card) 𝕜 :=
    Matrix.of fun a b ↦ (Lagrange.basis Λ t (eΛ a).1).coeff b.1
  have hmul : Γ * V = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have ha_mem : (eΛ a).1 ∈ Λ := (eΛ a).2
    have hb_mem : (eΛ b).1 ∈ Λ := (eΛ b).2
    have hdeg : (Lagrange.basis Λ t (eΛ a).1).natDegree = Λ.card - 1 :=
      Lagrange.natDegree_basis ht.injOn ha_mem
    have hpos : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨(eΛ a).1, ha_mem⟩
    have heval : (Lagrange.basis Λ t (eΛ a).1).eval (t (eΛ b).1) =
        ∑ j : Fin Λ.card, Γ a j * V j b := by
      rw [Polynomial.eval_eq_sum_range' (n := Λ.card) (by omega), Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.mem_range.mp hj, Γ, V, vandermondeRect_apply]
    rw [← heval]
    by_cases hab : a = b
    · subst hab
      simp [Lagrange.eval_basis_self ht.injOn ha_mem]
    · have hne : (eΛ a).1 ≠ (eΛ b).1 := fun h ↦ hab (eΛ.injective (Subtype.ext h))
      simp [hab, Lagrange.eval_basis_of_ne hne hb_mem]
  have hinv : V⁻¹ = Γ := Matrix.inv_eq_left_inv hmul
  rw [hinv]
  rfl

/-- Matrix-inverse Vandermonde exact recovery formula for an erasure set `Λ` with `Λ.card ≤ m`
and injective nodes `t : ι → 𝕜`. -/
theorem vandermonde_erasure_recovery_matrix [Fintype ι] [DecidableEq ι] {m : ℕ} {t : ι → 𝕜}
    (ht : Function.Injective t) {c : ι → 𝕜} (hAc : (vandermondeRect m t) *ᵥ c = 0)
    {Λ : Finset ι} (hr : Λ.card ≤ m) (eΛ : Fin Λ.card ≃ Λ) :
    erasedSubvec c Λ ∘ eΛ =
      -(((vandermondeRect Λ.card (fun p ↦ t (eΛ p).1))⁻¹ *
          complColSubmatrix (vandermondeRect Λ.card t) Λ) *ᵥ (survivingSubvec c Λ)) := by
  have hAc_r : (vandermondeRect Λ.card t) *ᵥ c = 0 := by
    rw [← vandermondeRect_castLE hr t]
    ext p
    exact congrFun hAc (Fin.castLE hr p)
  have hdet : IsUnit ((colSubmatrix (vandermondeRect Λ.card t) Λ).submatrix id eΛ).det :=
    (det_vandermondeRect_comp_ne_zero ht (Subtype.val_injective.comp eΛ.injective)).isUnit
  exact erasedSubvec_eq_inv_mulVec hAc_r rfl eΛ hdet

/-- Explicit Lagrange interpolation recovery formula
`c u = -∑ j ∈ Λᶜ, (Lagrange.basis Λ t u).eval (t j) * c j` for every erased index `u ∈ Λ` when
`Λ.card ≤ m` and `t : ι → 𝕜` is injective. -/
theorem vandermonde_erasure_recovery_lagrange [Fintype ι] [DecidableEq ι] {m : ℕ} {t : ι → 𝕜}
    (ht : Function.Injective t) {c : ι → 𝕜} (hAc : (vandermondeRect m t) *ᵥ c = 0)
    {Λ : Finset ι} (hr : Λ.card ≤ m) {u : ι} (hu : u ∈ Λ) :
    c u = -∑ j ∈ Λᶜ, (Lagrange.basis Λ t u).eval (t j) * c j := by
  let eΛ : Fin Λ.card ≃ Λ := (Fintype.equivFinOfCardEq (Fintype.card_coe Λ)).symm
  let q : Fin Λ.card := eΛ.symm ⟨u, hu⟩
  have hq : (eΛ q).1 = u := congrArg Subtype.val (eΛ.apply_symm_apply ⟨u, hu⟩)
  have hmat := congrFun (vandermonde_erasure_recovery_matrix ht hAc hr eΛ) q
  simp only [Function.comp_apply, erasedSubvec_apply, Pi.neg_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, vandermondeRect_submatrix_inv_apply ht Λ eΛ,
    complColSubmatrix_apply, vandermondeRect_apply, survivingSubvec_apply] at hmat
  rw [hq] at hmat
  have hdeg : (Lagrange.basis Λ t u).natDegree = Λ.card - 1 :=
    Lagrange.natDegree_basis ht.injOn hu
  have hpos : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨u, hu⟩
  have hsum_compl :
      (∑ x : {j : ι // j ∉ Λ},
        (∑ k : Fin Λ.card, (Lagrange.basis Λ t u).coeff k.1 * t x.1 ^ k.1) * c x.1) =
        ∑ j ∈ Λᶜ,
          (∑ k : Fin Λ.card, (Lagrange.basis Λ t u).coeff k.1 * t j ^ k.1) * c j :=
    (Finset.sum_subtype Λᶜ (fun _ ↦ Finset.mem_compl)
      (fun j ↦ (∑ k : Fin Λ.card, (Lagrange.basis Λ t u).coeff k.1 * t j ^ k.1) * c j)).symm
  rw [hmat, neg_inj, hsum_compl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_eq_sum_range' (n := Λ.card) (by omega), Finset.sum_fin_eq_sum_range]
  refine congrArg (· * c j) (Finset.sum_congr rfl fun k hk ↦ ?_)
  simp [Finset.mem_range.mp hk]

/-- Vandermonde 1-erasure recovery formula `c lam = -∑ j ∈ Finset.univ.erase lam, c j` for
`1 ≤ m`. -/
theorem vandermonde_single_erasure_recovery [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    (t : ι → 𝕜) {c : ι → 𝕜} (hAc : (vandermondeRect m t) *ᵥ c = 0) (lam : ι) :
    c lam = -∑ j ∈ Finset.univ.erase lam, c j := by
  have h0 : ((vandermondeRect m t) *ᵥ c) ⟨0, hm⟩ = 0 := congrFun hAc ⟨0, hm⟩
  simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply, pow_zero, one_mul] at h0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lam)] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Vandermonde 2-erasure recovery formulas for `2 ≤ m` and distinct nodes `t lam₁ ≠ t lam₂`. -/
theorem vandermonde_two_erasure_recovery [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 2 ≤ m)
    {t : ι → 𝕜} {c : ι → 𝕜} (hAc : (vandermondeRect m t) *ᵥ c = 0) {lam₁ lam₂ : ι}
    (hlam : lam₁ ≠ lam₂) (ht : t lam₁ ≠ t lam₂) :
    let Λ : Finset ι := {lam₁, lam₂}
    c lam₁ = (∑ j ∈ Finset.univ \ Λ, (t j - t lam₂) * c j) / (t lam₂ - t lam₁) ∧
      c lam₂ = (∑ j ∈ Finset.univ \ Λ, (t lam₁ - t j) * c j) / (t lam₂ - t lam₁) := by
  intro Λ
  have hdet :
      (vandermondeRect m t) ⟨0, by omega⟩ lam₁ * (vandermondeRect m t) ⟨1, hm⟩ lam₂ -
        (vandermondeRect m t) ⟨0, by omega⟩ lam₂ * (vandermondeRect m t) ⟨1, hm⟩ lam₁ ≠ 0 := by
    simp only [vandermondeRect_apply, pow_zero, pow_one, one_mul]
    exact sub_ne_zero.mpr ht.symm
  obtain ⟨h1, h2⟩ :=
    two_erasure_recovery hAc hlam ⟨0, by omega⟩ ⟨1, hm⟩ hdet
  simp only [vandermondeRect_apply, pow_zero, pow_one, one_mul] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    congr 1
    dsimp only [Λ]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [h2]
    congr 1
    dsimp only [Λ]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

end VandermondeRecovery

/-! ### 4. Example 2.1: Exact Erasure Recovery on the 5-Vector Balanced Frame in `ℝ²` -/

section Example21

/-- `vandermondeBalancedFrameFinFive` has vanishing `vandermondeRect 3 (oneBasedNodes 5)`-moments.
-/
theorem hasVanishingAMoment_vandermondeBalancedFrameFinFive :
    HasVanishingAMoment ℝ (vandermondeRect 3 (oneBasedNodes 5))
      vandermondeBalancedFrameFinFive :=
  sum_vandermondeRect_smul_vandermondeBalancedFrameFinFive

/-- For any `x : EuclideanSpace ℝ (Fin 2)`, the frame coefficients
`c j = ⟪x, vandermondeBalancedFrameFinFive j⟫_ℝ` satisfy
`(vandermondeRect 3 (oneBasedNodes 5)) *ᵥ c = 0`. -/
theorem vandermondeRect_mulVec_vandermondeBalancedFrameFinFive_eq_zero
    (x : EuclideanSpace ℝ (Fin 2)) :
    (vandermondeRect 3 (oneBasedNodes 5)) *ᵥ
      (fun j ↦ ⟪x, vandermondeBalancedFrameFinFive j⟫_ℝ) = 0 :=
  mulVec_inner_left_eq_zero_of_hasVanishingAMoment
    hasVanishingAMoment_vandermondeBalancedFrameFinFive x

/-- **Example 2.1 (erasure pattern `{0, 2, 4}`, corresponding to 1-based `{1, 3, 5}`)**:
for any `x : EuclideanSpace ℝ (Fin 2)` and `c j = ⟪x, vandermondeBalancedFrameFinFive j⟫_ℝ`,
the three erased coefficients `c 0, c 2, c 4` are uniquely recovered from `c 1, c 3` by
`c 0 = -(3 / 8) * c 1 + (1 / 8) * c 3`, `c 2 = -(3 / 4) * c 1 - (3 / 4) * c 3`, and
`c 4 = (1 / 8) * c 1 - (3 / 8) * c 3`. -/
theorem example21_erasure_zero_two_four (x : EuclideanSpace ℝ (Fin 2)) :
    let c : Fin 5 → ℝ := fun j ↦ ⟪x, vandermondeBalancedFrameFinFive j⟫_ℝ
    c 0 = -(3 / 8 : ℝ) * c 1 + (1 / 8 : ℝ) * c 3 ∧
      c 2 = -(3 / 4 : ℝ) * c 1 - (3 / 4 : ℝ) * c 3 ∧
      c 4 = (1 / 8 : ℝ) * c 1 - (3 / 8 : ℝ) * c 3 := by
  intro c
  have hAc := vandermondeRect_mulVec_vandermondeBalancedFrameFinFive_eq_zero x
  have hr0 : c 0 + c 1 + c 2 + c 3 + c 4 = 0 := by
    have h := congrFun hAc 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, vandermondeRect_apply,
      oneBasedNodes_apply, Pi.zero_apply] at h
    norm_num at h
    linarith
  have hr1 : c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3 + 5 * c 4 = 0 := by
    have h := congrFun hAc 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, vandermondeRect_apply,
      oneBasedNodes_apply, Pi.zero_apply] at h
    norm_num at h
    linarith
  have hr2 : c 0 + 4 * c 1 + 9 * c 2 + 16 * c 3 + 25 * c 4 = 0 := by
    have h := congrFun hAc 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, vandermondeRect_apply,
      oneBasedNodes_apply, Pi.zero_apply] at h
    norm_num at h
    linarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Example 2.1 (uniform recovery for at most 3 erasures)**: for every erasure set
`Λ : Finset (Fin 5)` with `Λ.card ≤ 3`, the erased coefficients of
`vandermondeBalancedFrameFinFive` are uniquely determined by the surviving coefficients. -/
theorem example21_uniform_erasure_recovery (x : EuclideanSpace ℝ (Fin 2))
    {Λ : Finset (Fin 5)} (hΛ : Λ.card ≤ 3) {c' : Fin 5 → ℝ}
    (hAc' : (vandermondeRect 3 (oneBasedNodes 5)) *ᵥ c' = 0)
    (hsurv : survivingSubvec c' Λ =
      survivingSubvec (fun j ↦ ⟪x, vandermondeBalancedFrameFinFive j⟫_ℝ) Λ) :
    erasedSubvec c' Λ =
      erasedSubvec (fun j ↦ ⟪x, vandermondeBalancedFrameFinFive j⟫_ℝ) Λ :=
  isTotallyNonsingular_vandermondeRect_oneBased_three_five.erasedSubvec_unique
    (vandermondeRect_mulVec_vandermondeBalancedFrameFinFive_eq_zero x) hAc'
    (by simpa using hΛ) hsurv

end Example21

/-! ### 5. Restricted Isometry Property and Iterative Approximation (Subsection 2.2) -/

section RIPDefinitions

variable {𝕜 ι κ : Type*}

variable (𝕜) in
/-- A vector `x : EuclideanSpace 𝕜 ι` is `k`-sparse if it vanishes outside some finite subset
`S : Finset ι` of cardinality at most `k`. -/
@[expose] def IsKSparseVec [Zero 𝕜] (k : ℕ) (x : EuclideanSpace 𝕜 ι) : Prop :=
  ∃ S : Finset ι, S.card ≤ k ∧ ∀ j ∉ S, x j = 0

variable (𝕜) in
/-- Definitional equation for `IsKSparseVec`. -/
@[simp]
theorem isKSparseVec_def [Zero 𝕜] (k : ℕ) (x : EuclideanSpace 𝕜 ι) :
    IsKSparseVec 𝕜 k x = ∃ S : Finset ι, S.card ≤ k ∧ ∀ j ∉ S, x j = 0 := rfl

/-- Characterization of `IsKSparseVec`. -/
@[simp, grind =]
theorem isKSparseVec_iff [Zero 𝕜] {k : ℕ} {x : EuclideanSpace 𝕜 ι} :
    IsKSparseVec 𝕜 k x ↔ ∃ S : Finset ι, S.card ≤ k ∧ ∀ j ∉ S, x j = 0 := Iff.rfl

variable (𝕜) in
/-- Restricted Isometry Property (RIP) of order `k` with constant `δ ∈ (0, 1)`:
`(1 - δ) * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2` for every `k`-sparse
vector `x : EuclideanSpace 𝕜 ι`. -/
@[expose] def HasRIP [RCLike 𝕜] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (δ : ℝ) (A : Matrix κ ι 𝕜) : Prop :=
  0 < δ ∧ δ < 1 ∧ ∀ x : EuclideanSpace 𝕜 ι, IsKSparseVec 𝕜 k x →
    (1 - δ) * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 ∧
      ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `HasRIP`. -/
@[simp]
theorem hasRIP_def [RCLike 𝕜] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (δ : ℝ) (A : Matrix κ ι 𝕜) :
    HasRIP 𝕜 k δ A =
      (0 < δ ∧ δ < 1 ∧ ∀ x : EuclideanSpace 𝕜 ι, IsKSparseVec 𝕜 k x →
        (1 - δ) * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 ∧
          ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2) := rfl

/-- Characterization of `HasRIP`. -/
@[grind =]
theorem hasRIP_iff [RCLike 𝕜] [Fintype κ] [Fintype ι] [DecidableEq ι]
    {k : ℕ} {δ : ℝ} {A : Matrix κ ι 𝕜} :
    HasRIP 𝕜 k δ A ↔
      0 < δ ∧ δ < 1 ∧ ∀ x : EuclideanSpace 𝕜 ι, IsKSparseVec 𝕜 k x →
        (1 - δ) * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 ∧
          ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 := Iff.rfl

/-- Over `ℝ`, `HasRIP ℝ k δ A` is equivalent to `0 < δ ∧ δ < 1 ∧ A.IsRestrictedIsometry k δ`. -/
theorem hasRIP_real_iff_isRestrictedIsometry [Fintype κ] [Fintype ι] [DecidableEq ι]
    (k : ℕ) (δ : ℝ) (A : Matrix κ ι ℝ) :
    HasRIP ℝ k δ A ↔ 0 < δ ∧ δ < 1 ∧ A.IsRestrictedIsometry k δ := by
  rw [hasRIP_iff, Matrix.isRestrictedIsometry_iff]
  refine and_congr_right fun hδ0 ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ ⟨hδ0.le, fun v hv ↦ ?_⟩, fun ⟨_, h⟩ x hx ↦ ?_⟩
  · have hx : IsKSparseVec ℝ k (WithLp.toLp 2 v) := hv
    obtain ⟨hL, hU⟩ := h (WithLp.toLp 2 v) hx
    have hv_norm :
        PaperLib.Matrix.vecL2NormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 := by
      rw [← Matrix.sq_vecL2Norm, Matrix.vecL2Norm_eq_norm_toLp]
    have hAv_norm : PaperLib.Matrix.vecL2NormSq (A *ᵥ v) =
        ‖Matrix.toEuclideanLin A (WithLp.toLp 2 v)‖ ^ 2 := by
      rw [← Matrix.sq_vecL2Norm, Matrix.vecL2Norm_eq_norm_toLp]
      rfl
    rw [hv_norm, hAv_norm]
    exact ⟨hL, hU⟩
  · obtain ⟨hL, hU⟩ := h x.ofLp hx
    have hx_norm : PaperLib.Matrix.vecL2NormSq x.ofLp = ‖x‖ ^ 2 := by
      rw [← Matrix.sq_vecL2Norm, Matrix.vecL2Norm_eq_norm_toLp]
    have hAx_norm : PaperLib.Matrix.vecL2NormSq (A *ᵥ x.ofLp) =
        ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
      rw [← Matrix.sq_vecL2Norm, Matrix.vecL2Norm_eq_norm_toLp]
      rfl
    rw [← hx_norm, ← hAx_norm]
    exact ⟨hL, hU⟩

end RIPDefinitions

section ErasureOperators

variable {𝕜 E ι : Type*}

variable (𝕜) in
/-- Diagonal erasure indicator matrix `D_Λ` with entry `1` on `(i, i)` for `i ∈ Λ` and `0`
elsewhere. -/
@[expose] def erasureDiagMatrix [Semiring 𝕜] [DecidableEq ι] (Λ : Finset ι) : Matrix ι ι 𝕜 :=
  Matrix.diagonal fun i ↦ if i ∈ Λ then (1 : 𝕜) else 0

variable (𝕜) in
/-- Definitional equation for `erasureDiagMatrix`. -/
@[simp]
theorem erasureDiagMatrix_def [Semiring 𝕜] [DecidableEq ι] (Λ : Finset ι) :
    erasureDiagMatrix 𝕜 Λ = Matrix.diagonal fun i ↦ if i ∈ Λ then (1 : 𝕜) else 0 := rfl

/-- Entrywise evaluation of `erasureDiagMatrix`. -/
@[simp, grind =]
theorem erasureDiagMatrix_apply [Semiring 𝕜] [DecidableEq ι] (Λ : Finset ι) (i j : ι) :
    erasureDiagMatrix 𝕜 Λ i j = if i = j then (if i ∈ Λ then (1 : 𝕜) else 0) else 0 :=
  Matrix.diagonal_apply _ i j

/-- `erasureDiagMatrix 𝕜 Λ` is Hermitian. -/
theorem erasureDiagMatrix_conjTranspose [RCLike 𝕜] [DecidableEq ι] (Λ : Finset ι) :
    (erasureDiagMatrix 𝕜 Λ)ᴴ = erasureDiagMatrix 𝕜 Λ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ Λ <;> simp [hi]
  · simp [hij, Ne.symm hij]

/-- `erasureDiagMatrix 𝕜 Λ` is idempotent: `D_Λ * D_Λ = D_Λ`. -/
theorem erasureDiagMatrix_mul_self [Semiring 𝕜] [Fintype ι] [DecidableEq ι] (Λ : Finset ι) :
    erasureDiagMatrix 𝕜 Λ * erasureDiagMatrix 𝕜 Λ = erasureDiagMatrix 𝕜 Λ := by
  rw [erasureDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hi : i ∈ Λ <;> simp [hi]

variable (𝕜) in
/-- The erasure operator `E_Λ x = ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i`. -/
@[expose] def erasureOp [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F G : ι → E) (Λ : Finset ι) : E →ₗ[𝕜] E where
  toFun x := ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i
  map_add' x y := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply]

variable (𝕜) in
/-- Definitional equation for `erasureOp`. -/
@[simp]
theorem erasureOp_def [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F G : ι → E) (Λ : Finset ι) :
    erasureOp 𝕜 F G Λ =
      { toFun := fun x ↦ ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i
        map_add' := fun x y ↦ by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply] } := rfl

/-- Evaluation of `erasureOp`. -/
@[simp, grind =]
theorem erasureOp_apply [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F G : ι → E) (Λ : Finset ι) (x : E) :
    erasureOp 𝕜 F G Λ x = ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i := rfl

variable (𝕜) in
/-- The surviving-component operator `R_Λ = LinearMap.id - erasureOp 𝕜 F G Λ`. -/
@[expose] def survivingOp [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F G : ι → E) (Λ : Finset ι) : E →ₗ[𝕜] E :=
  LinearMap.id - erasureOp 𝕜 F G Λ

variable (𝕜) in
/-- Definitional equation for `survivingOp`. -/
@[simp]
theorem survivingOp_def [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F G : ι → E) (Λ : Finset ι) :
    survivingOp 𝕜 F G Λ = LinearMap.id - erasureOp 𝕜 F G Λ := rfl

/-- Evaluation of `survivingOp`. -/
@[simp, grind =]
theorem survivingOp_apply [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F G : ι → E) (Λ : Finset ι) (x : E) :
    survivingOp 𝕜 F G Λ x = x - ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i := rfl

/-- Exact decomposition `E_Λ + R_Λ = LinearMap.id`. -/
theorem erasureOp_add_survivingOp_eq_id [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F G : ι → E) (Λ : Finset ι) :
    erasureOp 𝕜 F G Λ + survivingOp 𝕜 F G Λ = LinearMap.id :=
  add_sub_cancel _ _

/-- Pointwise signal decomposition `E_Λ x + R_Λ x = x`. -/
theorem erasureOp_add_survivingOp_apply [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F G : ι → E) (Λ : Finset ι) (x : E) :
    erasureOp 𝕜 F G Λ x + survivingOp 𝕜 F G Λ x = x :=
  add_sub_cancel _ _

/-- For a dual frame pair `(F, G)`, `R_Λ x = ∑ i ∈ Λᶜ, ⟪F i, x⟫_𝕜 • G i`. -/
theorem survivingOp_apply_eq_sum_compl [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [DecidableEq ι] {F G : ι → E} (hFG : IsDualFrame 𝕜 F G)
    (Λ : Finset ι) (x : E) :
    survivingOp 𝕜 F G Λ x = ∑ i ∈ Λᶜ, ⟪F i, x⟫_𝕜 • G i := by
  have hrec : ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i + ∑ i ∈ Λᶜ, ⟪F i, x⟫_𝕜 • G i = x := by
    rw [Finset.sum_add_sum_compl]
    exact hFG.sum_inner_smul_left x
  rw [survivingOp_apply]
  conv_lhs => arg 1; rw [← hrec]
  exact add_sub_cancel_left _ _

private lemma toEuclideanLin_apply_apply {κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι 𝕜) (v : EuclideanSpace 𝕜 ι) (i : κ) :
    Matrix.toEuclideanLin M v i = ∑ j : ι, M i j * v j := rfl

/-- Operator factorization `E_Λ = Θ_G^* ∘ₗ Matrix.toEuclideanLin (erasureDiagMatrix 𝕜 Λ) ∘ₗ Θ_F`.
-/
theorem erasureOp_eq_synthesis_comp_diag_comp_analysis [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] (F G : ι → E) (Λ : Finset ι) :
    erasureOp 𝕜 F G Λ =
      (TauCeti.synthesisMap 𝕜 G).comp
        ((Matrix.toEuclideanLin (erasureDiagMatrix 𝕜 Λ)).comp (TauCeti.analysisMap 𝕜 F)) := by
  ext x
  simp only [erasureOp_apply, LinearMap.comp_apply, TauCeti.synthesisMap_apply,
    toEuclideanLin_apply_apply]
  have hterm : ∀ i : ι,
      (∑ j : ι, erasureDiagMatrix 𝕜 Λ i j * (TauCeti.analysisMap 𝕜 F x) j) • G i =
        if i ∈ Λ then ⟪F i, x⟫_𝕜 • G i else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · by_cases hi : i ∈ Λ <;> simp [hi, TauCeti.analysisMap_apply]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end ErasureOperators

section RIPOperatorNormAndIteration

variable {𝕜 ι κ : Type*} [RCLike 𝕜]

private lemma toEuclideanCLM_erasureDiagMatrix_apply [Fintype ι] [DecidableEq ι]
    (Λ : Finset ι) (x : EuclideanSpace 𝕜 ι) (i : ι) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 Λ) x i = if i ∈ Λ then x i else 0 := by
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp only [erasureDiagMatrix_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ Λ <;> simp [hi]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma isSelfAdjoint_toEuclideanCLM_diagSubGram [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := 𝕜)
      (erasureDiagMatrix 𝕜 Λ - erasureDiagMatrix 𝕜 Λ * Aᴴ * A * erasureDiagMatrix 𝕜 Λ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', Matrix.adjoint_toEuclideanCLM]
  congr 1
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    erasureDiagMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma re_inner_diagSubGram_apply_self [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := 𝕜)
        (erasureDiagMatrix 𝕜 Λ - erasureDiagMatrix 𝕜 Λ * Aᴴ * A * erasureDiagMatrix 𝕜 Λ) x, x⟫_𝕜 =
      ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 Λ) x‖ ^ 2 -
        ‖Matrix.toEuclideanLin A
          (Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 Λ) x)‖ ^ 2 := by
  classical
  set D : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι :=
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 Λ)
  have hD_adj : D.adjoint = D := by
    simp only [D, Matrix.adjoint_toEuclideanCLM, erasureDiagMatrix_conjTranspose]
  have hmat : erasureDiagMatrix 𝕜 Λ - erasureDiagMatrix 𝕜 Λ * Aᴴ * A * erasureDiagMatrix 𝕜 Λ =
      erasureDiagMatrix 𝕜 Λ - erasureDiagMatrix 𝕜 Λ * (Aᴴ * A) * erasureDiagMatrix 𝕜 Λ := by
    simp only [Matrix.mul_assoc]
  have hT_eq : Matrix.toEuclideanCLM (𝕜 := 𝕜)
      (erasureDiagMatrix 𝕜 Λ - erasureDiagMatrix 𝕜 Λ * Aᴴ * A * erasureDiagMatrix 𝕜 Λ) =
      D - D * Matrix.toEuclideanCLM (𝕜 := 𝕜) (Aᴴ * A) * D := by
    rw [hmat]
    simp only [D, map_sub, map_mul]
  rw [hT_eq, sub_apply, inner_sub_left, map_sub]
  congr 1
  · have hDD : D (D x) = D x := by
      ext i
      rw [toEuclideanCLM_erasureDiagMatrix_apply, toEuclideanCLM_erasureDiagMatrix_apply]
      by_cases hi : i ∈ Λ <;> simp [hi]
    calc RCLike.re ⟪D x, x⟫_𝕜
        = RCLike.re ⟪D (D x), x⟫_𝕜 := by rw [hDD]
      _ = RCLike.re ⟪D x, D.adjoint x⟫_𝕜 := by rw [ContinuousLinearMap.adjoint_inner_right]
      _ = RCLike.re ⟪D x, D x⟫_𝕜 := by rw [hD_adj]
      _ = ‖D x‖ ^ 2 := inner_self_eq_norm_sq (D x)
  · have hmul : Matrix.toEuclideanCLM (𝕜 := 𝕜) (Aᴴ * A) (D x) =
        Aᴴ.toEuclideanLin (Matrix.toEuclideanLin A (D x)) := by
      rw [Matrix.toEuclideanCLM_apply]
      ext i
      exact congrFun (Matrix.mulVec_mulVec (D x).ofLp Aᴴ A).symm i
    have hinner : ⟪(D * Matrix.toEuclideanCLM (𝕜 := 𝕜) (Aᴴ * A) * D) x, x⟫_𝕜 =
        ⟪Matrix.toEuclideanLin A (D x), Matrix.toEuclideanLin A (D x)⟫_𝕜 := by
      calc ⟪D ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (Aᴴ * A)) (D x)), x⟫_𝕜
          = ⟪(Matrix.toEuclideanCLM (𝕜 := 𝕜) (Aᴴ * A)) (D x), D.adjoint x⟫_𝕜 :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪Aᴴ.toEuclideanLin (Matrix.toEuclideanLin A (D x)), D x⟫_𝕜 := by
            rw [hD_adj, hmul]
        _ = ⟪Matrix.toEuclideanLin A (D x), A.toEuclideanLin (D x)⟫_𝕜 := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hinner, inner_self_eq_norm_sq]

private lemma isSelfAdjoint_one_sub_colGram [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) :
    IsSelfAdjoint ((1 : EuclideanSpace 𝕜 Λ →L[𝕜] EuclideanSpace 𝕜 Λ) -
      Matrix.toEuclideanCLM (𝕜 := 𝕜) ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, ContinuousLinearMap.adjoint_one,
    Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma re_inner_one_sub_colGram_apply_self [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) (y : EuclideanSpace 𝕜 Λ) :
    RCLike.re ⟪((1 : EuclideanSpace 𝕜 Λ →L[𝕜] EuclideanSpace 𝕜 Λ) -
        Matrix.toEuclideanCLM (𝕜 := 𝕜) ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)) y, y⟫_𝕜 =
      ‖y‖ ^ 2 - ‖Matrix.toEuclideanLin (colSubmatrix A Λ) y‖ ^ 2 := by
  classical
  rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub]
  congr 1
  · exact inner_self_eq_norm_sq y
  · have hmul : Matrix.toEuclideanCLM (𝕜 := 𝕜) ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ) y =
        (colSubmatrix A Λ)ᴴ.toEuclideanLin (Matrix.toEuclideanLin (colSubmatrix A Λ) y) := by
      rw [Matrix.toEuclideanCLM_apply]
      ext i
      exact congrFun (Matrix.mulVec_mulVec y.ofLp (colSubmatrix A Λ)ᴴ (colSubmatrix A Λ)).symm i
    have hinner :
        ⟪(Matrix.toEuclideanCLM (𝕜 := 𝕜) ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)) y, y⟫_𝕜 =
          ⟪Matrix.toEuclideanLin (colSubmatrix A Λ) y,
            Matrix.toEuclideanLin (colSubmatrix A Λ) y⟫_𝕜 := by
      calc ⟪(Matrix.toEuclideanCLM (𝕜 := 𝕜) ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)) y, y⟫_𝕜
          = ⟪(colSubmatrix A Λ)ᴴ.toEuclideanLin
              (Matrix.toEuclideanLin (colSubmatrix A Λ) y), y⟫_𝕜 := by
            rw [hmul]
        _ = ⟪Matrix.toEuclideanLin (colSubmatrix A Λ) y,
              Matrix.toEuclideanLin (colSubmatrix A Λ) y⟫_𝕜 := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hinner, inner_self_eq_norm_sq]

/-- Operator-norm characterization of `HasRIP 𝕜 k δ A`: `HasRIP 𝕜 k δ A` holds if and only if
`0 < δ < 1` and `‖Matrix.toEuclideanCLM (D_Λ - D_Λ * Aᴴ * A * D_Λ)‖ ≤ δ` for every erasure
subset `Λ` of cardinality at most `k`. -/
theorem hasRIP_iff_forall_opNorm_le [Fintype ι] [Fintype κ] [DecidableEq ι]
    (k : ℕ) (δ : ℝ) (A : Matrix κ ι 𝕜) :
    HasRIP 𝕜 k δ A ↔
      0 < δ ∧ δ < 1 ∧ ∀ Λ : Finset ι, Λ.card ≤ k →
        ‖Matrix.toEuclideanCLM (𝕜 := 𝕜)
          (erasureDiagMatrix 𝕜 Λ -
            erasureDiagMatrix 𝕜 Λ * Aᴴ * A * erasureDiagMatrix 𝕜 Λ)‖ ≤ δ := by
  rw [hasRIP_iff]
  refine and_congr_right fun hδ0 ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hrip Λ hΛ ↦ ?_, fun hop x ⟨S, hS, hx0⟩ ↦ ?_⟩
  · have hsa := isSelfAdjoint_toEuclideanCLM_diagSubGram A Λ
    rw [hsa.opNorm_le_iff_smul_one_bounds hδ0.le,
      ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hsa,
      ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
    simp only [Submodule.mem_top, forall_true_left, re_inner_diagSubGram_apply_self]
    have hpt : ∀ x : EuclideanSpace 𝕜 ι,
        -δ * ‖x‖ ^ 2 ≤
          ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 Λ) x‖ ^ 2 -
            ‖Matrix.toEuclideanLin A
              (Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 Λ) x)‖ ^ 2 ∧
        ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 Λ) x‖ ^ 2 -
          ‖Matrix.toEuclideanLin A
            (Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 Λ) x)‖ ^ 2 ≤
          δ * ‖x‖ ^ 2 := by
      intro x
      set Dx := Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 Λ) x
      have hDx_sp : IsKSparseVec 𝕜 k Dx := by
        refine ⟨Λ, hΛ, fun j hj ↦ ?_⟩
        dsimp only [Dx]
        rw [toEuclideanCLM_erasureDiagMatrix_apply]
        simp [hj]
      obtain ⟨hL, hU⟩ := hrip Dx hDx_sp
      have hDx_le : ‖Dx‖ ≤ ‖x‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp only [Dx]
        rw [toEuclideanCLM_erasureDiagMatrix_apply]
        by_cases hi : i ∈ Λ <;> simp [hi]
      have hDx_sq : δ * ‖Dx‖ ^ 2 ≤ δ * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hDx_le) hδ0.le
      exact ⟨by linarith, by linarith⟩
    exact ⟨fun x ↦ (hpt x).1, fun x ↦ (hpt x).2⟩
  · have hsa := isSelfAdjoint_toEuclideanCLM_diagSubGram A S
    have hnorm := hop S hS
    rw [hsa.opNorm_le_iff_smul_one_bounds hδ0.le,
      ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hsa,
      ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff] at hnorm
    have hlo := hnorm.1 x (Submodule.mem_top)
    have hhi := hnorm.2 x (Submodule.mem_top)
    simp only [re_inner_diagSubGram_apply_self] at hlo hhi
    have hDx_eq : Matrix.toEuclideanCLM (𝕜 := 𝕜) (erasureDiagMatrix 𝕜 S) x = x := by
      ext j
      rw [toEuclideanCLM_erasureDiagMatrix_apply]
      by_cases hj : j ∈ S
      · simp [hj]
      · simp [hj, hx0 j hj]
    rw [hDx_eq] at hlo hhi
    exact ⟨by linarith, by linarith⟩

/-- Submatrix Gram operator-norm characterization of `HasRIP 𝕜 k δ A`: `HasRIP 𝕜 k δ A` holds if
and only if `0 < δ < 1` and
`‖1 - Matrix.toEuclideanCLM ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)‖ ≤ δ`
for every subset `Λ` of cardinality at most `k`. -/
theorem hasRIP_iff_forall_colGram_opNorm_le [Fintype ι] [Fintype κ] [DecidableEq ι]
    (k : ℕ) (δ : ℝ) (A : Matrix κ ι 𝕜) :
    HasRIP 𝕜 k δ A ↔
      0 < δ ∧ δ < 1 ∧ ∀ Λ : Finset ι, Λ.card ≤ k →
        ‖(1 : EuclideanSpace 𝕜 Λ →L[𝕜] EuclideanSpace 𝕜 Λ) -
          Matrix.toEuclideanCLM (𝕜 := 𝕜) ((colSubmatrix A Λ)ᴴ * colSubmatrix A Λ)‖ ≤ δ := by
  rw [hasRIP_iff]
  refine and_congr_right fun hδ0 ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun hrip Λ hΛ ↦ ?_, fun hop x ⟨S, hS, hx0⟩ ↦ ?_⟩
  · have hsa := isSelfAdjoint_one_sub_colGram A Λ
    rw [hsa.opNorm_le_iff_smul_one_bounds hδ0.le,
      ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hsa,
      ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff]
    simp only [Submodule.mem_top, forall_true_left, re_inner_one_sub_colGram_apply_self]
    have hpt : ∀ y : EuclideanSpace 𝕜 Λ,
        -δ * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 - ‖Matrix.toEuclideanLin (colSubmatrix A Λ) y‖ ^ 2 ∧
        ‖y‖ ^ 2 - ‖Matrix.toEuclideanLin (colSubmatrix A Λ) y‖ ^ 2 ≤ δ * ‖y‖ ^ 2 := by
      intro y
      let x : EuclideanSpace 𝕜 ι :=
        WithLp.toLp 2 fun j : ι ↦ if hj : j ∈ Λ then y ⟨j, hj⟩ else 0
      have hx_sp : IsKSparseVec 𝕜 k x :=
        ⟨Λ, hΛ, fun j hj ↦ by simp [x, hj]⟩
      have hx_norm_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.univ_eq_attach]
        have hsub : (∑ j : ι, ‖x.ofLp j‖ ^ 2) = ∑ j ∈ Λ, ‖x.ofLp j‖ ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ Λ)]
          intro j _ hj
          simp [x, hj]
        rw [hsub, ← Finset.sum_attach Λ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [x, j.2]
      have hAx_eq : Matrix.toEuclideanLin A x = Matrix.toEuclideanLin (colSubmatrix A Λ) y := by
        ext i
        rw [toEuclideanLin_apply_apply, toEuclideanLin_apply_apply]
        simp only [colSubmatrix_apply, Finset.univ_eq_attach]
        rw [← Finset.sum_subset (Finset.subset_univ Λ)]
        · rw [← Finset.sum_attach Λ]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [x, j.2]
        · intro j _ hj
          simp [x, hj]
      obtain ⟨hL, hU⟩ := hrip x hx_sp
      rw [hx_norm_sq, hAx_eq] at hL hU
      exact ⟨by linarith, by linarith⟩
    exact ⟨fun y ↦ (hpt y).1, fun y ↦ (hpt y).2⟩
  · have hsa := isSelfAdjoint_one_sub_colGram A S
    have hnorm := hop S hS
    rw [hsa.opNorm_le_iff_smul_one_bounds hδ0.le,
      ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds hsa,
      ContinuousLinearMap.lowerFormBoundOn_iff, ContinuousLinearMap.upperFormBoundOn_iff] at hnorm
    let y : EuclideanSpace 𝕜 S := WithLp.toLp 2 fun j : S ↦ x j.1
    have hlo := hnorm.1 y (Submodule.mem_top)
    have hhi := hnorm.2 y (Submodule.mem_top)
    simp only [re_inner_one_sub_colGram_apply_self] at hlo hhi
    have hy_norm_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Finset.sum_coe_sort S (fun j ↦ ‖x.ofLp j‖ ^ 2)]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hj
      simp [hx0 j hj]
    have hAy_eq : Matrix.toEuclideanLin (colSubmatrix A S) y = Matrix.toEuclideanLin A x := by
      ext i
      rw [toEuclideanLin_apply_apply, toEuclideanLin_apply_apply]
      simp only [colSubmatrix_apply]
      rw [Finset.sum_coe_sort S (fun j ↦ A i j * x j)]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hj
      simp [hx0 j hj]
    rw [hy_norm_sq, hAy_eq] at hlo hhi
    exact ⟨by linarith, by linarith⟩

/-- Non-erased-data reformulation for `A`-balanced frames with `A.map star = A`:
`A * D_Λ *ᵥ (Θ_F x).ofLp = -(A * (1 - D_Λ) *ᵥ (Θ_F x).ofLp)`. -/
theorem mul_erasureDiagMatrix_mulVec_analysisMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] {A : Matrix κ ι 𝕜} {F : ι → E}
    (hF : HasVanishingAMoment 𝕜 A F) (hA : A.map star = A) (Λ : Finset ι) (x : E) :
    (A * erasureDiagMatrix 𝕜 Λ) *ᵥ (TauCeti.analysisMap 𝕜 F x).ofLp =
      -((A * (1 - erasureDiagMatrix 𝕜 Λ)) *ᵥ (TauCeti.analysisMap 𝕜 F x).ofLp) := by
  have hAc : A *ᵥ (TauCeti.analysisMap 𝕜 F x).ofLp = 0 := by
    have h := (hasVanishingAMoment_iff_analysisMap_map_star.mp hF) x
    rwa [hA] at h
  have hsum : (A * erasureDiagMatrix 𝕜 Λ) *ᵥ (TauCeti.analysisMap 𝕜 F x).ofLp +
      (A * (1 - erasureDiagMatrix 𝕜 Λ)) *ᵥ (TauCeti.analysisMap 𝕜 F x).ofLp = 0 := by
    rw [← Matrix.add_mulVec, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one, hAc]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Over `ℝ`, vanishing `A`-moments directly give
`A * D_Λ *ᵥ (Θ_F x).ofLp = -(A * (1 - D_Λ) *ᵥ (Θ_F x).ofLp)`. -/
theorem mul_erasureDiagMatrix_mulVec_analysisMap_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ} {F : ι → E}
    (hF : HasVanishingAMoment ℝ A F) (Λ : Finset ι) (x : E) :
    (A * erasureDiagMatrix ℝ Λ) *ᵥ (TauCeti.analysisMap ℝ F x).ofLp =
      -((A * (1 - erasureDiagMatrix ℝ Λ)) *ᵥ (TauCeti.analysisMap ℝ F x).ofLp) :=
  mul_erasureDiagMatrix_mulVec_analysisMap hF (by ext i j; simp) Λ x

/-- Iterative recovery matrix sequence `Ẽ^{(m)}_Λ`: `Ẽ^{(0)}_Λ = 0`, `Ẽ^{(1)}_Λ = D_Λ Aᴴ A D_Λ`,
and `Ẽ^{(m+1)}_Λ = Ẽ^{(1)}_Λ + (D_Λ - Ẽ^{(1)}_Λ) * Ẽ^{(m)}_Λ`. -/
@[expose] def approxIterMat [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) (m : ℕ) : Matrix ι ι 𝕜 :=
  let D := erasureDiagMatrix 𝕜 Λ
  let E1 := D * Aᴴ * A * D
  Nat.rec 0 (fun _ acc ↦ E1 + (D - E1) * acc) m

/-- Definitional equation for `approxIterMat`. -/
theorem approxIterMat_def [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) (m : ℕ) :
    approxIterMat A Λ m =
      let D := erasureDiagMatrix 𝕜 Λ
      let E1 := D * Aᴴ * A * D
      Nat.rec 0 (fun _ acc ↦ E1 + (D - E1) * acc) m := rfl

/-- Definitional base equation `approxIterMat A Λ 0 = 0`. -/
@[simp]
theorem approxIterMat_zero [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) :
    approxIterMat A Λ 0 = 0 := by
  simp [approxIterMat_def]

/-- Definitional recurrence equation for `approxIterMat`. -/
@[simp]
theorem approxIterMat_succ [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) (m : ℕ) :
    approxIterMat A Λ (m + 1) =
      let D := erasureDiagMatrix 𝕜 Λ
      let E1 := D * Aᴴ * A * D
      E1 + (D - E1) * approxIterMat A Λ m := by
  simp [approxIterMat_def]

/-- First-order iterative matrix `approxIterMat A Λ 1 = D_Λ * Aᴴ * A * D_Λ`. -/
theorem approxIterMat_one [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) :
    approxIterMat A Λ 1 =
      erasureDiagMatrix 𝕜 Λ * Aᴴ * A * erasureDiagMatrix 𝕜 Λ := by
  simp

/-- Error matrix identity `D_Λ - Ẽ^{(m)}_Λ = (D_Λ - D_Λ * Aᴴ * A * D_Λ) ^ m` for every `m ≥ 1`.
-/
theorem erasureDiagMatrix_sub_approxIterMat [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι 𝕜) (Λ : Finset ι) :
    ∀ m : ℕ, 1 ≤ m →
      erasureDiagMatrix 𝕜 Λ - approxIterMat A Λ m =
        (erasureDiagMatrix 𝕜 Λ - erasureDiagMatrix 𝕜 Λ * Aᴴ * A * erasureDiagMatrix 𝕜 Λ) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
      set D := erasureDiagMatrix 𝕜 Λ
      set E1 := D * Aᴴ * A * D
      have ih := erasureDiagMatrix_sub_approxIterMat A Λ (m + 1) (by omega)
      have hD_right : (D - E1) * D = D - E1 := by
        calc (D - E1) * D
            = D * D - (D * Aᴴ * A * D) * D := Matrix.sub_mul _ _ _
          _ = D * D - D * Aᴴ * A * (D * D) := by simp only [Matrix.mul_assoc]
          _ = D - E1 := by rw [erasureDiagMatrix_mul_self]
      calc D - approxIterMat A Λ (m + 2)
          = (D - E1) - (D - E1) * approxIterMat A Λ (m + 1) := by
            simp only [approxIterMat_succ, D, E1]
            abel
        _ = (D - E1) * D - (D - E1) * approxIterMat A Λ (m + 1) := by rw [hD_right]
        _ = (D - E1) * (D - approxIterMat A Λ (m + 1)) := (Matrix.mul_sub _ _ _).symm
        _ = (D - E1) * (D - E1) ^ (m + 1) := by rw [ih]
        _ = (D - E1) ^ (m + 2) := (pow_succ' (D - E1) (m + 1)).symm

variable (𝕜) in
/-- The `m`-th order iterative signal approximation
`x^{(m)} = Θ_G^* Ẽ^{(m)}_Λ Θ_F x + R_Λ x`. -/
@[expose] def approxSignal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (F G : ι → E) (A : Matrix κ ι 𝕜) (Λ : Finset ι) (m : ℕ) (x : E) : E :=
  TauCeti.synthesisMap 𝕜 G
      (Matrix.toEuclideanLin (approxIterMat A Λ m) (TauCeti.analysisMap 𝕜 F x)) +
    survivingOp 𝕜 F G Λ x

variable (𝕜) in
/-- Definitional equation for `approxSignal`. -/
@[simp]
theorem approxSignal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (F G : ι → E) (A : Matrix κ ι 𝕜) (Λ : Finset ι) (m : ℕ) (x : E) :
    approxSignal 𝕜 F G A Λ m x =
      TauCeti.synthesisMap 𝕜 G
          (Matrix.toEuclideanLin (approxIterMat A Λ m) (TauCeti.analysisMap 𝕜 F x)) +
        survivingOp 𝕜 F G Λ x := rfl

/-- Exact error identity for a dual frame pair `(F, G)` and `m ≥ 1`:
`x - x^{(m)} = Θ_G^* (D_Λ - D_Λ * Aᴴ * A * D_Λ)^m Θ_F x`. -/
theorem sub_approxSignal_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {F G : ι → E} (hFG : IsDualFrame 𝕜 F G) (A : Matrix κ ι 𝕜) (Λ : Finset ι)
    {m : ℕ} (hm : 1 ≤ m) (x : E) :
    x - approxSignal 𝕜 F G A Λ m x =
      TauCeti.synthesisMap 𝕜 G
        (Matrix.toEuclideanLin
          ((erasureDiagMatrix 𝕜 Λ - erasureDiagMatrix 𝕜 Λ * Aᴴ * A * erasureDiagMatrix 𝕜 Λ) ^ m)
          (TauCeti.analysisMap 𝕜 F x)) := by
  have hx : x = erasureOp 𝕜 F G Λ x + survivingOp 𝕜 F G Λ x := by
    rw [erasureOp_apply, survivingOp_apply_eq_sum_compl hFG, Finset.sum_add_sum_compl]
    exact (hFG.sum_inner_smul_left x).symm
  have hE : erasureOp 𝕜 F G Λ x =
      TauCeti.synthesisMap 𝕜 G
        (Matrix.toEuclideanLin (erasureDiagMatrix 𝕜 Λ) (TauCeti.analysisMap 𝕜 F x)) := by
    rw [erasureOp_eq_synthesis_comp_diag_comp_analysis, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [approxSignal_def]
  conv_lhs => arg 1; rw [hx]
  rw [add_sub_add_right_eq_sub, hE, ← map_sub, ← LinearMap.sub_apply,
    ← map_sub Matrix.toEuclideanLin, erasureDiagMatrix_sub_approxIterMat A Λ m hm]

private lemma norm_analysisMap_le_sqrt_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {A_F B_F : ℝ} {F : ι → E}
    (hF : HasBounds 𝕜 A_F B_F F) (x : E) :
    ‖TauCeti.analysisMap 𝕜 F x‖ ≤ Real.sqrt B_F * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [TauCeti.norm_analysisMap_sq, mul_pow, Real.sq_sqrt hF.pos_upper.le]
  exact hF.upper_bound x

private lemma norm_synthesisMap_le_sqrt_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {A_G B_G : ℝ} {G : ι → E}
    (hG : HasBounds 𝕜 A_G B_G G) (y : EuclideanSpace 𝕜 ι) :
    ‖TauCeti.synthesisMap 𝕜 G y‖ ≤ Real.sqrt B_G * ‖y‖ := by
  set z : E := TauCeti.synthesisMap 𝕜 G y
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt B_G * ‖y‖) * ‖z‖ := by
    calc ‖z‖ ^ 2
        = RCLike.re ⟪z, z⟫_𝕜 := (inner_self_eq_norm_sq z).symm
      _ = RCLike.re ⟪∑ i : ι, y i • G i, z⟫_𝕜 := by
          dsimp only [z]
          rw [TauCeti.synthesisMap_apply]
      _ = ∑ i : ι, RCLike.re (starRingEnd 𝕜 (y i) * ⟪G i, z⟫_𝕜) := by
          simp_rw [sum_inner, inner_smul_left, map_sum]
      _ ≤ ∑ i : ι, ‖starRingEnd 𝕜 (y i) * ⟪G i, z⟫_𝕜‖ :=
          Finset.sum_le_sum fun i _ ↦ RCLike.re_le_norm _
      _ = ∑ i : ι, ‖y i‖ * ‖⟪G i, z⟫_𝕜‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, RCLike.norm_conj]
      _ ≤ Real.sqrt (∑ i : ι, ‖y i‖ ^ 2) * Real.sqrt (∑ i : ι, ‖⟪G i, z⟫_𝕜‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖y i‖) (fun i ↦ ‖⟪G i, z⟫_𝕜‖)
      _ ≤ ‖y‖ * (Real.sqrt B_G * ‖z‖) := by
          have hy_eq : Real.sqrt (∑ i : ι, ‖y i‖ ^ 2) = ‖y‖ := by
            rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg y)]
          have hGz_le : Real.sqrt (∑ i : ι, ‖⟪G i, z⟫_𝕜‖ ^ 2) ≤ Real.sqrt B_G * ‖z‖ := by
            rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul hG.pos_upper.le]
            exact Real.sqrt_le_sqrt (hG.upper_bound z)
          rw [hy_eq]
          exact mul_le_mul_of_nonneg_left hGz_le (norm_nonneg y)
      _ = (Real.sqrt B_G * ‖y‖) * ‖z‖ := by ring
  nlinarith

private lemma opNorm_pow_apply_le {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (T : H →L[𝕜] H) (m : ℕ) (v : H) :
    ‖(T ^ m) v‖ ≤ ‖T‖ ^ m * ‖v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', pow_succ']
      change ‖T ((T ^ m) v)‖ ≤ _
      calc ‖T ((T ^ m) v)‖
          ≤ ‖T‖ * ‖(T ^ m) v‖ := ContinuousLinearMap.le_opNorm T _
        _ ≤ ‖T‖ * (‖T‖ ^ m * ‖v‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg T)
        _ = ‖T‖ * ‖T‖ ^ m * ‖v‖ := by ring

/-- **Exponential convergence bound (Subsection 2.2)**: if `(F, G)` is a dual frame pair with
frame bounds `(A_F, B_F)` and `(A_G, B_G)`, `A` satisfies `HasRIP 𝕜 k δ A`, `Λ.card ≤ k`, and
`1 ≤ m`, then `‖x - x^{(m)}‖ ≤ δ ^ m * Real.sqrt B_F * Real.sqrt B_G * ‖x‖`. -/
theorem norm_sub_approxSignal_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {F G : ι → E} (hFG : IsDualFrame 𝕜 F G) {A_F B_F A_G B_G : ℝ}
    (hF : HasBounds 𝕜 A_F B_F F) (hG : HasBounds 𝕜 A_G B_G G)
    {A : Matrix κ ι 𝕜} {k : ℕ} {δ : ℝ} (hRIP : HasRIP 𝕜 k δ A)
    {Λ : Finset ι} (hΛ : Λ.card ≤ k) {m : ℕ} (hm : 1 ≤ m) (x : E) :
    ‖x - approxSignal 𝕜 F G A Λ m x‖ ≤ δ ^ m * Real.sqrt B_F * Real.sqrt B_G * ‖x‖ := by
  set M : Matrix ι ι 𝕜 :=
    erasureDiagMatrix 𝕜 Λ - erasureDiagMatrix 𝕜 Λ * Aᴴ * A * erasureDiagMatrix 𝕜 Λ
  have hM_norm : ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) M‖ ≤ δ :=
    ((hasRIP_iff_forall_opNorm_le k δ A).mp hRIP).2.2 Λ hΛ
  have hpow_le : ‖Matrix.toEuclideanLin (M ^ m) (TauCeti.analysisMap 𝕜 F x)‖ ≤
      δ ^ m * ‖TauCeti.analysisMap 𝕜 F x‖ := by
    have heq : Matrix.toEuclideanLin (M ^ m) (TauCeti.analysisMap 𝕜 F x) =
        ((Matrix.toEuclideanCLM (𝕜 := 𝕜) M) ^ m) (TauCeti.analysisMap 𝕜 F x) := by
      rw [← map_pow, Matrix.toEuclideanCLM_apply]
    rw [heq]
    exact (opNorm_pow_apply_le _ m _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hM_norm m) (norm_nonneg _))
  rw [sub_approxSignal_eq hFG A Λ hm x]
  calc ‖TauCeti.synthesisMap 𝕜 G
          (Matrix.toEuclideanLin (M ^ m) (TauCeti.analysisMap 𝕜 F x))‖
      ≤ Real.sqrt B_G * ‖Matrix.toEuclideanLin (M ^ m) (TauCeti.analysisMap 𝕜 F x)‖ :=
        norm_synthesisMap_le_sqrt_mul hG _
    _ ≤ Real.sqrt B_G * (δ ^ m * ‖TauCeti.analysisMap 𝕜 F x‖) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg B_G)
    _ ≤ Real.sqrt B_G * (δ ^ m * (Real.sqrt B_F * ‖x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_analysisMap_le_sqrt_mul hF x)
            (pow_nonneg hRIP.1.le m))
          (Real.sqrt_nonneg B_G)
    _ = δ ^ m * Real.sqrt B_F * Real.sqrt B_G * ‖x‖ := by ring

end RIPOperatorNormAndIteration

end Papers.arxiv_2610_11043
