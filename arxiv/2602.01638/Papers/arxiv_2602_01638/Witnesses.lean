module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Spherical Codes", arXiv:2602.01638 (v1), https://arxiv.org/abs/2602.01638 (DOI:
   10.26117/2079-6641-2025-52-3-44-52). Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Papers.arxiv_2602_01638.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Noncommutative Spherical Codes: `M₂(ℂ)` Pauli Matrix Constructions and Witnesses

Explicit noncommutative spherical code constructions and tightness witnesses over the
noncommutative unital C⋆-algebra `A = CStarMatrix (Fin 2) (Fin 2) ℂ` for Section 2 of
K. Mahesh Krishna, *Noncommutative Spherical Codes*, arXiv:2602.01638v1
(`CODES.tex`, lines 179–271).

## Main declarations

* **Pauli and skew-symmetric `2 × 2` complex matrices**:
  `Papers.arxiv_2602_01638.pauliX`, `Papers.arxiv_2602_01638.pauliY`,
  `Papers.arxiv_2602_01638.pauliZ`, and `Papers.arxiv_2602_01638.pauliJ`.
* **Non-converse to norm separation**:
  `Papers.arxiv_2602_01638.exists_norm_sub_ge_not_isNoncommSphericalCode` exhibits noncommuting
  unit-normed vectors in `C⋆ᵐᵒᵈ(M₂(ℂ), Fin 1 → M₂(ℂ))` satisfying the Euclidean norm separation
  `√(2(1 - cos(π/3))) ≤ ‖τ j - τ k‖` while failing to be a noncommutative `(1, 2, π / 3)`-code.
* **Noncommutative Pauli spherical codes**:
  - `Papers.arxiv_2602_01638.isNoncommSphericalCode_pauliFour`: the 4-element Pauli code
    `{iI, X, Y, Z}` in `C⋆ᵐᵒᵈ(M₂(ℂ), Fin 1 → M₂(ℂ))` at `θ = π / 2`.
  - `Papers.arxiv_2602_01638.isNoncommSphericalCode_pauliEight`: the 8-element signed Pauli code
    `{±iI, ±X, ±Y, ±Z}` in `C⋆ᵐᵒᵈ(M₂(ℂ), Fin 1 → M₂(ℂ))` at `θ = π / 2`.
  - `Papers.arxiv_2602_01638.isNoncommSphericalCode_pauliHexagon`: the 6-element non-orthogonal
    harmonic frame `(cos(jπ/3) X, sin(jπ/3) Z)` in `C⋆ᵐᵒᵈ(M₂(ℂ), Fin 2 → M₂(ℂ))` at `θ = π / 3`
    (witnessing Example 2.3).
* **Joint non-vacuity and sharpness witnesses for the noncommutative Pfender bounds**:
  - `Papers.arxiv_2602_01638.exists_tight_pdgsp_witness_m2`: sharpness of Theorem 2.4 at `(d, n,
    θ) = (1, 4, π / 2)` on `M₂(ℂ)⁺`.
  - `Papers.arxiv_2602_01638.exists_tight_kissing_witness_m2`: sharpness of Corollary 2.5
    (`θ = π / 3`) at `(d, n) = (2, 2)` on `M₂(ℂ)⁺`.
  - `Papers.arxiv_2602_01638.exists_tight_diffSet_witness_m2`: sharpness of Theorem 2.6
    (subset-domain Pfender bound) at `(d, n, θ) = (1, 4, π / 2)`.

## Source correspondence

* `CODES.tex`, Section 2 (`lines 179–271`):
  - Example 2.3 (`lines 204–207`): `Papers.arxiv_2602_01638.isNoncommSphericalCode_pauliHexagon`.
  - Inequality (`\label{PN}`, `lines 208–212`):
    `Papers.arxiv_2602_01638.exists_norm_sub_ge_not_isNoncommSphericalCode`.
  - Theorem 2.4 (`\label{PDGSP}`, `lines 214–241`):
    `Papers.arxiv_2602_01638.exists_tight_pdgsp_witness_m2`.
  - Corollary 2.5 (`lines 242–253`):
    `Papers.arxiv_2602_01638.exists_tight_kissing_witness_m2`.
  - Theorem 2.6 (`lines 254–270`):
    `Papers.arxiv_2602_01638.exists_tight_diffSet_witness_m2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_01638

open CStarMatrix
open scoped WithCStarModule ComplexOrder

section MatrixHelpers

/-- Helper constructor for 2×2 complex `CStarMatrix` elements without `!![...]` literals. -/
private def mat2 (a b c d : ℂ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  ofMatrix <| Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private lemma mat2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_neg (a b c d : ℂ) :
    -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_smul (z a b c d : ℂ) :
    z • mat2 a b c d = mat2 (z * a) (z * b) (z * c) (z * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_star (a b c d : ℂ) :
    star (mat2 a b c d) = mat2 (star a) (star c) (star b) (star d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [star_apply, mat2]

private lemma mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
           (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply, Fin.sum_univ_two, mat2]

private lemma mat2_one : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) = mat2 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat2_algebraMap_real (r : ℝ) :
    algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) r = mat2 (r : ℂ) 0 0 (r : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, mat2_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat2_diag_nonneg_of_le {M N : CStarMatrix (Fin 2) (Fin 2) ℂ}
    (h : M ≤ N) (i : Fin 2) : 0 ≤ N i i - M i i := by
  have hpos : (ofMatrix.symm (N - M)).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  simpa using hpos.diag_nonneg (i := i)

end MatrixHelpers

section PauliMatrices

/-- Pauli matrix `σₓ = [[0, 1], [1, 0]]` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[expose]
def pauliX : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  ofMatrix <| Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

/-- Pauli matrix `σ_y = [[0, -i], [i, 0]]` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[expose]
def pauliY : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  ofMatrix <| Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0

/-- Pauli matrix `σ_z = [[1, 0], [0, -1]]` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[expose]
def pauliZ : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  ofMatrix <| Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1

/-- Skew-symmetric orthogonal matrix `J = [[0, 1], [-1, 0]]` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
@[expose]
def pauliJ : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  ofMatrix <| Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0

private lemma pauliX_eq_mat2 : pauliX = mat2 0 1 1 0 := rfl
private lemma pauliY_eq_mat2 : pauliY = mat2 0 (-Complex.I) Complex.I 0 := rfl
private lemma pauliZ_eq_mat2 : pauliZ = mat2 1 0 0 (-1) := rfl
private lemma pauliJ_eq_mat2 : pauliJ = mat2 0 1 (-1) 0 := rfl

private lemma pauliI_mul_star :
    (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) *
      star (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  rw [star_smul, Complex.star_def, Complex.conj_I, star_one, smul_mul_assoc,
    mul_smul_comm, one_mul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private lemma pauliX_mul_star : pauliX * star pauliX = 1 := by
  rw [pauliX_eq_mat2, mat2_star, mat2_mul, mat2_one]
  simp

private lemma pauliY_mul_star : pauliY * star pauliY = 1 := by
  rw [pauliY_eq_mat2, mat2_star, mat2_mul, mat2_one]
  simp

private lemma pauliZ_mul_star : pauliZ * star pauliZ = 1 := by
  rw [pauliZ_eq_mat2, mat2_star, mat2_mul, mat2_one]
  simp

private lemma pauliJ_mul_star : pauliJ * star pauliJ = 1 := by
  rw [pauliJ_eq_mat2, mat2_star, mat2_mul, mat2_one]
  simp

private lemma pauliX_star : star pauliX = pauliX := by
  rw [pauliX_eq_mat2, mat2_star]
  simp

private lemma pauliY_star : star pauliY = pauliY := by
  rw [pauliY_eq_mat2, mat2_star]
  simp

private lemma pauliZ_star : star pauliZ = pauliZ := by
  rw [pauliZ_eq_mat2, mat2_star]
  simp

private lemma pauliX_mul_pauliZ_ne : pauliX * pauliZ ≠ pauliZ * pauliX := by
  intro h
  have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  rw [pauliX_eq_mat2, pauliZ_eq_mat2, mat2_mul, mat2_mul] at h01
  simp [mat2] at h01
  norm_num at h01

private lemma pauliX_mul_pauliJ_ne : pauliX * pauliJ ≠ pauliJ * pauliX := by
  intro h
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  rw [pauliX_eq_mat2, pauliJ_eq_mat2, mat2_mul, mat2_mul] at h00
  simp [mat2] at h00
  norm_num at h00

end PauliMatrices

section Witnesses

private lemma algebraMap_real_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {r : ℝ} (hr : 0 ≤ r) : (0 : A) ≤ algebraMap ℝ A r := by
  rw [← Real.mul_self_sqrt hr, map_mul]
  have hsa : IsSelfAdjoint (algebraMap ℝ A √r) := IsSelfAdjoint.algebraMap A (star_trivial _)
  simpa [hsa.star_eq] using star_mul_self_nonneg (algebraMap ℝ A √r)

private lemma algebraMap_real_mono {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {r s : ℝ} (hrs : r ≤ s) :
    algebraMap ℝ A r ≤ algebraMap ℝ A s := by
  rw [← sub_nonneg, ← map_sub]
  exact algebraMap_real_nonneg (sub_nonneg.mpr hrs)

private lemma norm_sub_std_finOne {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (x : C⋆ᵐᵒᵈ(A, Fin 1 → A)) : ‖x‖ = ‖x 0‖ := by
  have hsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by
    rw [norm_sq_eq_norm_leftInner_self (A := A), leftInner_std_eq, Fin.sum_univ_one,
      CStarRing.norm_self_mul_star, sq]
  nlinarith [norm_nonneg x, norm_nonneg (x 0)]

/-- **Non-converse to `IsNoncommSphericalCode.norm_sub_ge`**: over the noncommutative unital
C⋆-algebra `A = CStarMatrix (Fin 2) (Fin 2) ℂ`, there exists a pair of noncommuting unit-normed
vectors in `C⋆ᵐᵒᵈ(A, Fin 1 → A)` satisfying `√(2(1 - cos(π/3))) ≤ ‖τ j - τ k‖` for `j ≠ k` that
fails to be a noncommutative `(1, 2, π / 3)`-spherical code. -/
theorem exists_norm_sub_ge_not_isNoncommSphericalCode :
    ∃ τ : Fin 2 → C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ),
      τ 0 0 * τ 1 0 ≠ τ 1 0 * τ 0 0 ∧
      (∀ j : Fin 2, leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) (τ j) (τ j) = 1) ∧
      (∀ j k : Fin 2, j ≠ k →
        Real.sqrt (2 * (1 - Real.cos (Real.pi / 3))) ≤ ‖τ j - τ k‖) ∧
      ¬ IsNoncommSphericalCode 1 2 (Real.pi / 3) τ := by
  let A := CStarMatrix (Fin 2) (Fin 2) ℂ
  let vec1 : A → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
    fun a ↦ (WithCStarModule.equiv A (Fin 1 → A)).symm fun _ ↦ a
  let τ : Fin 2 → C⋆ᵐᵒᵈ(A, Fin 1 → A) := ![vec1 pauliX, vec1 pauliJ]
  have h00 : τ 0 0 = pauliX := rfl
  have h10 : τ 1 0 = pauliJ := rfl
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · simpa [h00, h10] using pauliX_mul_pauliJ_ne
  · intro j
    rw [leftInner_std_eq, Fin.sum_univ_one]
    fin_cases j
    · simpa [τ, vec1] using pauliX_mul_star
    · simpa [τ, vec1] using pauliJ_mul_star
  · intro j k hjk
    have hpi : Real.sqrt (2 * (1 - Real.cos (Real.pi / 3))) = 1 := by
      rw [Real.cos_pi_div_three]; norm_num
    rw [hpi, norm_sub_std_finOne, WithCStarModule.sub_apply]
    have hdiff : ‖τ j 0 - τ k 0‖ ≥ 2 := by
      have hentry : ‖(τ j 0 - τ k 0) (1 : Fin 2) (0 : Fin 2)‖ ≤ ‖τ j 0 - τ k 0‖ :=
        CStarMatrix.norm_entry_le_norm
      have hval : ‖(τ j 0 - τ k 0) (1 : Fin 2) (0 : Fin 2)‖ = 2 := by
        fin_cases j <;> fin_cases k
        · exact absurd rfl hjk
        · change ‖(pauliX - pauliJ) 1 0‖ = 2
          simp [pauliX, pauliJ]
          norm_num
        · change ‖(pauliJ - pauliX) 1 0‖ = 2
          simp [pauliX, pauliJ]
          norm_num
        · exact absurd rfl hjk
      linarith
    linarith
  · intro hcode
    have hle := hcode.le_inner_sub (j := 0) (k := 1) (by decide)
    rw [Real.cos_pi_div_three,
      show (2 * (1 - (1 / 2 : ℝ)) : ℝ) = 1 by norm_num, map_one] at hle
    have hdiff : leftInner A (τ 0 - τ 1) (τ 0 - τ 1) = mat2 0 0 0 4 := by
      rw [leftInner_std_eq, Fin.sum_univ_one]
      have hsub : (τ 0 - τ 1) 0 = mat2 0 0 2 0 := by
        change τ 0 0 - τ 1 0 = _
        rw [h00, h10, pauliX_eq_mat2, pauliJ_eq_mat2, mat2_sub]
        norm_num
      rw [hsub, mat2_star, mat2_mul]
      norm_num
    rw [hdiff] at hle
    have hdiag := mat2_diag_nonneg_of_le hle 0
    have hneg : (0 : ℂ) ≤ (-1 : ℂ) := by simpa [mat2] using hdiag
    have hre : (0 : ℝ) ≤ -1 := (Complex.nonneg_iff.mp hneg).1
    linarith

private lemma pauli_diff_eq_two {A : Type*} [Ring A] [StarRing A] {u v : A}
    (hu : u * star u = 1) (hv : v * star v = 1) (hcross : u * star v + v * star u = 0) :
    (u - v) * star (u - v) = 2 := by
  have hexp : (u - v) * star (u - v) =
      u * star u - (u * star v + v * star u) + v * star v := by
    rw [star_sub, sub_mul, mul_sub, mul_sub]
    abel
  rw [hexp, hu, hv, hcross, sub_zero, one_add_one_eq_two]

private def pauliGen : Fin 4 → CStarMatrix (Fin 2) (Fin 2) ℂ :=
  ![Complex.I • 1, pauliX, pauliY, pauliZ]

private lemma pauliGen_mul_star (a : Fin 4) : pauliGen a * star (pauliGen a) = 1 := by
  fin_cases a
  · exact pauliI_mul_star
  · exact pauliX_mul_star
  · exact pauliY_mul_star
  · exact pauliZ_mul_star

private lemma pauliI_anticomm {u : CStarMatrix (Fin 2) (Fin 2) ℂ} (hu : star u = u) :
    (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) * star u +
      u * star (Complex.I • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  rw [hu, star_smul, Complex.star_def, Complex.conj_I, star_one, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, neg_smul, add_neg_cancel]

private lemma pauliXY_anticomm : pauliX * star pauliY + pauliY * star pauliX = 0 := by
  rw [pauliX_star, pauliY_star]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, CStarMatrix.mul_apply, Fin.sum_univ_two]

private lemma pauliXZ_anticomm : pauliX * star pauliZ + pauliZ * star pauliX = 0 := by
  rw [pauliX_star, pauliZ_star]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, CStarMatrix.mul_apply, Fin.sum_univ_two]

private lemma pauliYZ_anticomm : pauliY * star pauliZ + pauliZ * star pauliY = 0 := by
  rw [pauliY_star, pauliZ_star]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, CStarMatrix.mul_apply, Fin.sum_univ_two]

private lemma pauliGen_anticomm {a b : Fin 4} (hab : a ≠ b) :
    pauliGen a * star (pauliGen b) + pauliGen b * star (pauliGen a) = 0 := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact pauliI_anticomm pauliX_star
  · exact pauliI_anticomm pauliY_star
  · exact pauliI_anticomm pauliZ_star
  · rw [add_comm]; exact pauliI_anticomm pauliX_star
  · exact absurd rfl hab
  · exact pauliXY_anticomm
  · exact pauliXZ_anticomm
  · rw [add_comm]; exact pauliI_anticomm pauliY_star
  · rw [add_comm]; exact pauliXY_anticomm
  · exact absurd rfl hab
  · exact pauliYZ_anticomm
  · rw [add_comm]; exact pauliI_anticomm pauliZ_star
  · rw [add_comm]; exact pauliXZ_anticomm
  · rw [add_comm]; exact pauliYZ_anticomm
  · exact absurd rfl hab

private lemma leftInner_pauliFour_eq (j k : Fin 4) (hjk : j ≠ k) :
    leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ)
      ((WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
          (Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm (fun _ ↦ pauliGen j) -
        (WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
          (Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm (fun _ ↦ pauliGen k))
      ((WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
          (Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm (fun _ ↦ pauliGen j) -
        (WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
          (Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm (fun _ ↦ pauliGen k)) = 2 := by
  rw [leftInner_std_eq, Fin.sum_univ_one]
  exact pauli_diff_eq_two (pauliGen_mul_star j) (pauliGen_mul_star k) (pauliGen_anticomm hjk)

/-- Noncommutative 4-vector Pauli code `{iI, X, Y, Z}` in `M₂(ℂ)¹` at `θ = π / 2`: all
pairwise distinct differences satisfy `leftInner A (τ j - τ k) (τ j - τ k) = 2`, and the
generators do not commute (`pauliX * pauliZ ≠ pauliZ * pauliX`). -/
theorem isNoncommSphericalCode_pauliFour :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    let vec1 : A → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
      fun a ↦ (WithCStarModule.equiv A (Fin 1 → A)).symm fun _ ↦ a
    let τ : Fin 4 → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
      ![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY, vec1 pauliZ]
    τ 1 0 * τ 3 0 ≠ τ 3 0 * τ 1 0 ∧
      IsNoncommSphericalCode 1 4 (Real.pi / 2) τ ∧
      ∀ j k : Fin 4, j ≠ k → leftInner A (τ j - τ k) (τ j - τ k) = 2 := by
  dsimp only
  let vec1 : CStarMatrix (Fin 2) (Fin 2) ℂ →
      C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    fun a ↦ (WithCStarModule.equiv _ (Fin 1 → _)).symm fun _ ↦ a
  have hτ_eq (j : Fin 4) :
      (![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY, vec1 pauliZ] : Fin 4 → _) j =
        vec1 (pauliGen j) := by
    fin_cases j <;> rfl
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simpa [vec1] using pauliX_mul_pauliZ_ne
  · intro j
    change leftInner _ ((![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY, vec1 pauliZ] :
      Fin 4 → _) j) _ = 1
    rw [hτ_eq j, leftInner_std_eq, Fin.sum_univ_one]
    exact pauliGen_mul_star j
  · intro j k hjk
    change algebraMap ℝ _ _ ≤ leftInner _ ((![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY,
      vec1 pauliZ] : Fin 4 → _) j - (![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY,
      vec1 pauliZ] : Fin 4 → _) k) _
    rw [hτ_eq j, hτ_eq k, leftInner_pauliFour_eq j k hjk, Real.cos_pi_div_two]
    simp [map_ofNat]
  · intro j k hjk
    change leftInner _ ((![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY,
      vec1 pauliZ] : Fin 4 → _) j - (![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY,
      vec1 pauliZ] : Fin 4 → _) k) _ = 2
    rw [hτ_eq j, hτ_eq k]
    exact leftInner_pauliFour_eq j k hjk

private def pauliSign (s : Bool) (x : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix (Fin 2) (Fin 2) ℂ :=
  if s then x else -x

private lemma pauliSigned_diff_ge_two (a b : Fin 4) (s₁ s₂ : Bool)
    (hne : a ≠ b ∨ s₁ ≠ s₂) :
    (2 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≤
      (pauliSign s₁ (pauliGen a) - pauliSign s₂ (pauliGen b)) *
        star (pauliSign s₁ (pauliGen a) - pauliSign s₂ (pauliGen b)) := by
  by_cases hab : a = b
  · subst hab
    have hs : s₁ ≠ s₂ := hne.resolve_left (fun h ↦ h rfl)
    have h2le4 : (2 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≤ 4 := by
      rw [← map_ofNat (algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ)) 2,
        ← map_ofNat (algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ)) 4]
      exact algebraMap_real_mono (by norm_num)
    have h4 : (pauliSign s₁ (pauliGen a) - pauliSign s₂ (pauliGen a)) *
        star (pauliSign s₁ (pauliGen a) - pauliSign s₂ (pauliGen a)) = 4 := by
      cases s₁ <;> cases s₂
      · exact absurd rfl hs
      · simp only [pauliSign, Bool.false_eq_true, ↓reduceIte, star_sub, star_neg,
          sub_mul, mul_sub, neg_mul, mul_neg, pauliGen_mul_star a]
        norm_num
      · simp only [pauliSign, ↓reduceIte, Bool.false_eq_true, sub_neg_eq_add,
          star_add, add_mul, mul_add, pauliGen_mul_star a]
        norm_num
      · exact absurd rfl hs
    rw [h4]
    exact h2le4
  · have hu : pauliSign s₁ (pauliGen a) * star (pauliSign s₁ (pauliGen a)) = 1 := by
      cases s₁ <;> simp [pauliSign, pauliGen_mul_star a]
    have hv : pauliSign s₂ (pauliGen b) * star (pauliSign s₂ (pauliGen b)) = 1 := by
      cases s₂ <;> simp [pauliSign, pauliGen_mul_star b]
    have hcross : pauliSign s₁ (pauliGen a) * star (pauliSign s₂ (pauliGen b)) +
        pauliSign s₂ (pauliGen b) * star (pauliSign s₁ (pauliGen a)) = 0 := by
      have hc := pauliGen_anticomm hab
      cases s₁ <;> cases s₂ <;>
        simp only [pauliSign, Bool.false_eq_true, ↓reduceIte, star_neg, neg_mul, mul_neg, neg_neg]
      · exact hc
      · rw [show -(pauliGen a * star (pauliGen b)) + -(pauliGen b * star (pauliGen a)) =
            -(pauliGen a * star (pauliGen b) + pauliGen b * star (pauliGen a)) by abel,
          hc, neg_zero]
      · rw [show -(pauliGen a * star (pauliGen b)) + -(pauliGen b * star (pauliGen a)) =
            -(pauliGen a * star (pauliGen b) + pauliGen b * star (pauliGen a)) by abel,
          hc, neg_zero]
      · exact hc
    rw [pauli_diff_eq_two hu hv hcross]

/-- Noncommutative 8-vector Pauli code `{±iI, ±X, ±Y, ±Z}` in `M₂(ℂ)¹` at `θ = π / 2`: exceeds the
classical `d = 1` bound (`2`) and `ℂ¹` orthogonal bound (`4`), witnessing a `(1, 8, π / 2)`-
noncommutative spherical code with pairwise noncommuting generators. -/
theorem isNoncommSphericalCode_pauliEight :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    let vec1 : A → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
      fun a ↦ (WithCStarModule.equiv A (Fin 1 → A)).symm fun _ ↦ a
    let τ : Fin 8 → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
      ![vec1 (Complex.I • 1), vec1 (-(Complex.I • 1)), vec1 pauliX, vec1 (-pauliX),
        vec1 pauliY, vec1 (-pauliY), vec1 pauliZ, vec1 (-pauliZ)]
    τ 2 0 * τ 6 0 ≠ τ 6 0 * τ 2 0 ∧ IsNoncommSphericalCode 1 8 (Real.pi / 2) τ := by
  dsimp only
  let vec1 : CStarMatrix (Fin 2) (Fin 2) ℂ →
      C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    fun a ↦ (WithCStarModule.equiv _ (Fin 1 → _)).symm fun _ ↦ a
  let idxA : Fin 8 → Fin 4 := fun j ↦ ⟨j.1 / 2, by omega⟩
  let idxS : Fin 8 → Bool := fun j ↦ decide (j.1 % 2 = 0)
  have hτ_eq (j : Fin 8) :
      (![vec1 (Complex.I • 1), vec1 (-(Complex.I • 1)), vec1 pauliX, vec1 (-pauliX),
          vec1 pauliY, vec1 (-pauliY), vec1 pauliZ, vec1 (-pauliZ)] : Fin 8 → _) j =
        vec1 (pauliSign (idxS j) (pauliGen (idxA j))) := by
    fin_cases j <;> rfl
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · simpa [vec1] using pauliX_mul_pauliZ_ne
  · intro j
    change leftInner _ ((![vec1 (Complex.I • 1), vec1 (-(Complex.I • 1)), vec1 pauliX,
      vec1 (-pauliX), vec1 pauliY, vec1 (-pauliY), vec1 pauliZ, vec1 (-pauliZ)] :
      Fin 8 → _) j) _ = 1
    rw [hτ_eq j, leftInner_std_eq, Fin.sum_univ_one]
    cases idxS j <;> simp [pauliSign, vec1, pauliGen_mul_star]
  · intro j k hjk
    change algebraMap ℝ _ _ ≤ leftInner _ ((![vec1 (Complex.I • 1), vec1 (-(Complex.I • 1)),
      vec1 pauliX, vec1 (-pauliX), vec1 pauliY, vec1 (-pauliY), vec1 pauliZ,
      vec1 (-pauliZ)] : Fin 8 → _) j - (![vec1 (Complex.I • 1), vec1 (-(Complex.I • 1)),
      vec1 pauliX, vec1 (-pauliX), vec1 pauliY, vec1 (-pauliY), vec1 pauliZ,
      vec1 (-pauliZ)] : Fin 8 → _) k) _
    rw [hτ_eq j, hτ_eq k, leftInner_std_eq, Fin.sum_univ_one, Real.cos_pi_div_two]
    simp only [sub_zero, mul_one, map_ofNat]
    have hne : idxA j ≠ idxA k ∨ idxS j ≠ idxS k := by
      by_contra hboth
      push Not at hboth
      apply hjk
      ext
      have h1 : j.1 / 2 = k.1 / 2 := congrArg Fin.val hboth.1
      have h2 : decide (j.1 % 2 = 0) = decide (k.1 % 2 = 0) := hboth.2
      by_cases hj : j.1 % 2 = 0 <;> by_cases hk : k.1 % 2 = 0 <;> simp_all <;> omega
    exact pauliSigned_diff_ge_two (idxA j) (idxA k) (idxS j) (idxS k) hne

private lemma pauli_fin2_inner (a b c d : ℝ) :
    leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ)
      ((WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm ![a • pauliX, b • pauliZ])
      ((WithCStarModule.equiv (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ)).symm ![c • pauliX, d • pauliZ]) =
      algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) (a * c + b * d) := by
  rw [leftInner_std_eq, Fin.sum_univ_two]
  simp only [WithCStarModule.equiv_symm_pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, pauliX_mul_star, pauliZ_mul_star,
    smul_smul]
  rw [← add_smul, ← Algebra.algebraMap_eq_smul_one, mul_comm c a, mul_comm d b]

/-- Noncommutative non-orthonormal harmonic frame `(cos(jπ/3) X, sin(jπ/3) Z)` in `M₂(ℂ)²`:
exhibits a redundant non-orthogonal unit-normed family with noncommuting coordinates that forms a
noncommutative `(2, 6, π / 3)`-spherical code. -/
theorem isNoncommSphericalCode_pauliHexagon :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    let vec2 : A → A → C⋆ᵐᵒᵈ(A, Fin 2 → A) := fun x y ↦
      (WithCStarModule.equiv A (Fin 2 → A)).symm ![x, y]
    let τ : Fin 6 → C⋆ᵐᵒᵈ(A, Fin 2 → A) := fun j ↦
      vec2 (Real.cos ((j : ℝ) * (Real.pi / 3)) • pauliX)
        (Real.sin ((j : ℝ) * (Real.pi / 3)) • pauliZ)
    τ 0 0 * τ 1 1 ≠ τ 1 1 * τ 0 0 ∧ IsNoncommSphericalCode 2 6 (Real.pi / 3) τ := by
  dsimp only
  let vec2 : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ →
      C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    fun x y ↦ (WithCStarModule.equiv _ (Fin 2 → _)).symm ![x, y]
  let τ : Fin 6 → C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ,
      Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ) := fun j ↦
    vec2 (Real.cos ((j : ℝ) * (Real.pi / 3)) • pauliX)
      (Real.sin ((j : ℝ) * (Real.pi / 3)) • pauliZ)
  refine ⟨?_, isNoncommSphericalCode_iff_two_sub.mpr ⟨?_, ?_⟩⟩
  · have hne : Real.sin (Real.pi / 3) ≠ 0 := by
      rw [Real.sin_pi_div_three]; positivity
    have h00 : τ 0 0 = pauliX := by simp [τ, vec2]
    have h11 : τ 1 1 = Real.sin (Real.pi / 3) • pauliZ := by simp [τ, vec2]
    intro h
    change τ 0 0 * τ 1 1 = τ 1 1 * τ 0 0 at h
    rw [h00, h11, mul_smul_comm, smul_mul_assoc] at h
    exact pauliX_mul_pauliZ_ne ((smul_right_inj hne).mp h)
  · intro j
    change leftInner _ (τ j) (τ j) = 1
    have h := pauli_fin2_inner (Real.cos ((j : ℝ) * (Real.pi / 3)))
      (Real.sin ((j : ℝ) * (Real.pi / 3))) (Real.cos ((j : ℝ) * (Real.pi / 3)))
      (Real.sin ((j : ℝ) * (Real.pi / 3)))
    have h1 : Real.cos ((j : ℝ) * (Real.pi / 3)) * Real.cos ((j : ℝ) * (Real.pi / 3)) +
        Real.sin ((j : ℝ) * (Real.pi / 3)) * Real.sin ((j : ℝ) * (Real.pi / 3)) = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq ((j : ℝ) * (Real.pi / 3))
    change leftInner _ (vec2 _ _) (vec2 _ _) = 1
    rw [h, h1, map_one]
  · intro j k hjk
    have hjk_eq : leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) (τ j) (τ k) =
        algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ)
          (Real.cos (((j : ℝ) - (k : ℝ)) * (Real.pi / 3))) := by
      have h := pauli_fin2_inner (Real.cos ((j : ℝ) * (Real.pi / 3)))
        (Real.sin ((j : ℝ) * (Real.pi / 3))) (Real.cos ((k : ℝ) * (Real.pi / 3)))
        (Real.sin ((k : ℝ) * (Real.pi / 3)))
      have hcos : Real.cos ((j : ℝ) * (Real.pi / 3)) * Real.cos ((k : ℝ) * (Real.pi / 3)) +
          Real.sin ((j : ℝ) * (Real.pi / 3)) * Real.sin ((k : ℝ) * (Real.pi / 3)) =
          Real.cos (((j : ℝ) - (k : ℝ)) * (Real.pi / 3)) := by
        simpa [sub_mul] using
          (Real.cos_sub ((j : ℝ) * (Real.pi / 3)) ((k : ℝ) * (Real.pi / 3))).symm
      change leftInner _ (vec2 _ _) (vec2 _ _) = _
      rw [h, hcos]
    have hkj_eq : leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) (τ k) (τ j) =
        algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ)
          (Real.cos (((j : ℝ) - (k : ℝ)) * (Real.pi / 3))) := by
      rw [← star_leftInner, hjk_eq]
      exact (IsSelfAdjoint.algebraMap _ (star_trivial _)).star_eq
    change algebraMap ℝ _ _ ≤ 2 - leftInner _ (τ j) (τ k) - leftInner _ (τ k) (τ j)
    rw [hjk_eq, hkj_eq, ← map_ofNat (algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ)) 2,
      ← map_sub, ← map_sub]
    refine algebraMap_real_mono ?_
    let d : ℕ := if j.1 < k.1 then k.1 - j.1 else j.1 - k.1
    have hd_pos : 1 ≤ d := by
      have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      dsimp only [d]; split_ifs <;> omega
    have hd_le : d ≤ 5 := by
      have hj6 := j.isLt
      have hk6 := k.isLt
      dsimp only [d]; split_ifs <;> omega
    have hcos_d : Real.cos (((j : ℝ) - (k : ℝ)) * (Real.pi / 3)) =
        Real.cos ((d : ℝ) * (Real.pi / 3)) := by
      dsimp only [d]
      split_ifs with hlt
      · rw [← Real.cos_neg, Nat.cast_sub hlt.le]
        congr 1; ring
      · rw [Nat.cast_sub (le_of_not_gt hlt)]
    have hle_cos : Real.cos ((d : ℝ) * (Real.pi / 3)) ≤ Real.cos (Real.pi / 3) := by
      rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with h | h | h | h | h <;> rw [h]
      · simp
      · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by norm_num; ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
      · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by norm_num; ring, Real.cos_pi,
          Real.cos_pi_div_three]; norm_num
      · rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by norm_num; ring,
          Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
      · rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by norm_num; ring,
          Real.cos_two_pi_sub]
    linarith [hcos_d, hle_cos]

/-- **Joint non-vacuity and tightness witness for Theorem 2.4**: on the
noncommutative C⋆-algebra `A = CStarMatrix (Fin 2) (Fin 2) ℂ`, the Pauli code
`τ = ![iI, X, Y, Z]` (`d = 1, n = 4, θ = π / 2`), `c = 1`, and `φ a = 3 - 2 * ‖(a : A)‖`
satisfy every hypothesis of the positive-cone Pfender bound and achieve exact equality
`(4 : ℝ) = (φ 0 + c) / c`. -/
theorem exists_tight_pdgsp_witness_m2 :
    ∃ (τ : Fin 4 → C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ))
      (c : ℝ) (φ : positiveCone (CStarMatrix (Fin 2) (Fin 2) ℂ) → ℝ),
      τ 1 0 * τ 3 0 ≠ τ 3 0 * τ 1 0 ∧
      0 < c ∧ IsNoncommSphericalCode 1 4 (Real.pi / 2) τ ∧
      (0 ≤ ∑ j : Fin 4, ∑ k : Fin 4,
        φ ⟨leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) (τ j - τ k) (τ j - τ k),
          mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩) ∧
      (∀ a : positiveCone (CStarMatrix (Fin 2) (Fin 2) ℂ),
        algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) (2 * (1 - Real.cos (Real.pi / 2))) ≤
          (a : CStarMatrix (Fin 2) (Fin 2) ℂ) → φ a + c ≤ 0) ∧
      (4 : ℝ) = (φ ⟨0, zero_mem_positiveCone _⟩ + c) / c := by
  let A := CStarMatrix (Fin 2) (Fin 2) ℂ
  let vec1 : A → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
    fun a ↦ (WithCStarModule.equiv A (Fin 1 → A)).symm fun _ ↦ a
  let τ : Fin 4 → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
    ![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY, vec1 pauliZ]
  let φ : positiveCone A → ℝ := fun a ↦ 3 - 2 * ‖(a : A)‖
  have ⟨hnc, hcode, hoff⟩ := isNoncommSphericalCode_pauliFour
  refine ⟨τ, 1, φ, hnc, one_pos, hcode, ?_, ?_, ?_⟩
  · have hsum : ∑ j : Fin 4, ∑ k : Fin 4,
        φ ⟨leftInner A (τ j - τ k) (τ j - τ k),
          mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩ = 0 := by
      have hterm (j : Fin 4) : ∑ k : Fin 4,
          φ ⟨leftInner A (τ j - τ k) (τ j - τ k),
            mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩ = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hdiag : φ ⟨leftInner A (τ j - τ j) (τ j - τ j),
            mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩ = 3 := by
          simp [φ]
        have heach : ∀ k ∈ Finset.univ.erase j,
            φ ⟨leftInner A (τ j - τ k) (τ j - τ k),
              mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩ = -1 := by
          intro k hk
          have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
          have h2eq : leftInner A (τ j - τ k) (τ j - τ k) = (2 : A) := hoff j k hjk
          have hnorm2 : ‖(2 : A)‖ = 2 := by
            rw [show (2 : A) = (2 : ℂ) • (1 : A) by
              rw [two_smul, one_add_one_eq_two], norm_smul, norm_one, mul_one]
            norm_num
          dsimp only [φ]
          rw [h2eq, hnorm2]
          norm_num
        rw [hdiag, Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem
          (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        norm_num
      exact Finset.sum_eq_zero fun j _ ↦ hterm j
    linarith
  · intro a ha
    rw [Real.cos_pi_div_two] at ha
    have h2 : (2 : A) ≤ (a : A) := by
      rw [show (2 : ℝ) * (1 - 0) = (2 : ℝ) by norm_num, map_ofNat] at ha
      exact ha
    have h02 : (0 : A) ≤ 2 := by simp
    have hnorm : (2 : ℝ) ≤ ‖(a : A)‖ := by
      have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg h2 h02
      have hnorm2 : ‖(2 : A)‖ = 2 := by
        rw [show (2 : A) = (2 : ℂ) • (1 : A) by
          rw [two_smul, one_add_one_eq_two], norm_smul, norm_one, mul_one]
        norm_num
      linarith
    dsimp only [φ]
    linarith
  · simp [φ]
    norm_num

/-- **Joint non-vacuity and tightness witness for Corollary 2.5** (`θ = π / 3`): on `M₂(ℂ)²`,
the noncommuting 2-element code `τ = ![(X, 0), ((1/2) X, (√3/2) Z)]` with `c = 1` and
`φ a = 1 - 2 * ‖(a : A)‖` satisfies every hypothesis of the noncommutative kissing-number bound
and achieves exact equality `(2 : ℝ) = (φ 0 + c) / c`. -/
theorem exists_tight_kissing_witness_m2 :
    ∃ (τ : Fin 2 → C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ))
      (c : ℝ) (φ : positiveCone (CStarMatrix (Fin 2) (Fin 2) ℂ) → ℝ),
      τ 0 0 * τ 1 1 ≠ τ 1 1 * τ 0 0 ∧
      0 < c ∧ IsNoncommSphericalCode 2 2 (Real.pi / 3) τ ∧
      (0 ≤ ∑ j : Fin 2, ∑ k : Fin 2,
        φ ⟨leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) (τ j - τ k) (τ j - τ k),
          mem_positiveCone_iff_nonneg.mpr leftInner_self_nonneg⟩) ∧
      (∀ a : positiveCone (CStarMatrix (Fin 2) (Fin 2) ℂ),
        (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≤ (a : CStarMatrix (Fin 2) (Fin 2) ℂ) →
          φ a + c ≤ 0) ∧
      (2 : ℝ) = (φ ⟨0, zero_mem_positiveCone _⟩ + c) / c := by
  let vec2 : CStarMatrix (Fin 2) (Fin 2) ℂ → CStarMatrix (Fin 2) (Fin 2) ℂ →
      C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ, Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    fun x y ↦ (WithCStarModule.equiv _ (Fin 2 → _)).symm ![x, y]
  let τ₀ := vec2 ((1 : ℝ) • pauliX) ((0 : ℝ) • pauliZ)
  let τ₁ := vec2 ((1 / 2 : ℝ) • pauliX) ((Real.sqrt 3 / 2 : ℝ) • pauliZ)
  let τ : Fin 2 → C⋆ᵐᵒᵈ(CStarMatrix (Fin 2) (Fin 2) ℂ,
      Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ) := ![τ₀, τ₁]
  let φ : positiveCone (CStarMatrix (Fin 2) (Fin 2) ℂ) → ℝ :=
    fun a ↦ 1 - 2 * ‖(a : CStarMatrix (Fin 2) (Fin 2) ℂ)‖
  have h0_inner : leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) τ₀ τ₀ = 1 := by
    change leftInner _ (vec2 ((1 : ℝ) • pauliX) ((0 : ℝ) • pauliZ))
      (vec2 ((1 : ℝ) • pauliX) ((0 : ℝ) • pauliZ)) = 1
    rw [pauli_fin2_inner]
    norm_num
  have h1_inner : leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) τ₁ τ₁ = 1 := by
    change leftInner _ (vec2 ((1 / 2 : ℝ) • pauliX) ((Real.sqrt 3 / 2 : ℝ) • pauliZ))
      (vec2 ((1 / 2 : ℝ) • pauliX) ((Real.sqrt 3 / 2 : ℝ) • pauliZ)) = 1
    rw [pauli_fin2_inner]
    have hsq : (1 / 2 : ℝ) * (1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hsq, map_one]
  have hdiff01 : leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) (τ 0 - τ 1) (τ 0 - τ 1) = 1 := by
    have h01 : leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) τ₀ τ₁ =
        algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) (1 / 2) := by
      change leftInner _ (vec2 ((1 : ℝ) • pauliX) ((0 : ℝ) • pauliZ))
        (vec2 ((1 / 2 : ℝ) • pauliX) ((Real.sqrt 3 / 2 : ℝ) • pauliZ)) = algebraMap ℝ _ (1 / 2)
      rw [pauli_fin2_inner]
      norm_num
    have h10 : leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) τ₁ τ₀ =
        algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ) (1 / 2) := by
      rw [← star_leftInner, h01]
      exact (IsSelfAdjoint.algebraMap _ (star_trivial _)).star_eq
    rw [show τ 0 - τ 1 = τ₀ - τ₁ by rfl,
      ← leftInner_sub_self_eq_two_sub h0_inner h1_inner, h01, h10]
    rw [← map_ofNat (algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ)) 2, ← map_sub, ← map_sub]
    norm_num
  have hdiff10 : leftInner (CStarMatrix (Fin 2) (Fin 2) ℂ) (τ 1 - τ 0) (τ 1 - τ 0) = 1 := by
    rw [show τ 1 - τ 0 = -(τ 0 - τ 1) by abel, leftInner_neg_left, leftInner_neg_right, neg_neg]
    exact hdiff01
  refine ⟨τ, 1, φ, ?_, one_pos, ?_, ?_, ?_, ?_⟩
  · have h00 : τ 0 0 = pauliX := by simp [τ, τ₀, vec2]
    have h11 : τ 1 1 = (Real.sqrt 3 / 2 : ℝ) • pauliZ := by simp [τ, τ₁, vec2]
    intro h
    rw [h00, h11, mul_smul_comm, smul_mul_assoc] at h
    exact pauliX_mul_pauliZ_ne ((smul_right_inj (by positivity)).mp h)
  · refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · fin_cases j
      · exact h0_inner
      · exact h1_inner
    · rw [Real.cos_pi_div_three, show (2 * (1 - (1 / 2 : ℝ)) : ℝ) = 1 by norm_num, map_one]
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact hdiff01.symm.le
      · exact hdiff10.symm.le
      · exact absurd rfl hjk
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [φ]
    rw [sub_self, sub_self, leftInner_zero_left, hdiff01, hdiff10, norm_zero, norm_one]
    norm_num
  · intro a ha
    have hnorm : (1 : ℝ) ≤ ‖(a : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ := by
      have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg ha zero_le_one
      simpa using h
    dsimp only [φ]
    linarith
  · simp [φ]
    norm_num

/-- **Joint non-vacuity and tightness witness for Theorem 2.6** (subset-domain Pfender bound):
on `A = CStarMatrix (Fin 2) (Fin 2) ℂ`, the 4-vector Pauli code `τ = ![iI, X, Y, Z]`
(`d = 1, n = 4, θ = π / 2`), `c = 1`, and
`φ : {a : A | ∃ j k : Fin 4, a = leftInner A (τ j - τ k) (τ j - τ k)} → ℝ` given by
`φ a = 3 - 2 * ‖(a : A)‖` satisfy every hypothesis of the subset-domain Pfender bound and
achieve exact equality `(4 : ℝ) = (φ 0 + c) / c`. -/
theorem exists_tight_diffSet_witness_m2 :
    let A := CStarMatrix (Fin 2) (Fin 2) ℂ
    let vec1 : A → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
      fun a ↦ (WithCStarModule.equiv A (Fin 1 → A)).symm fun _ ↦ a
    let τ : Fin 4 → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
      ![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY, vec1 pauliZ]
    ∃ (c : ℝ) (φ : {a : A | ∃ j k : Fin 4, a = leftInner A (τ j - τ k) (τ j - τ k)} → ℝ),
      τ 1 0 * τ 3 0 ≠ τ 3 0 * τ 1 0 ∧
      0 < c ∧ IsNoncommSphericalCode 1 4 (Real.pi / 2) τ ∧
      (0 ≤ ∑ j : Fin 4, ∑ k : Fin 4,
        φ ⟨leftInner A (τ j - τ k) (τ j - τ k), ⟨j, k, rfl⟩⟩) ∧
      (∀ a : {a : A | ∃ j k : Fin 4, a = leftInner A (τ j - τ k) (τ j - τ k)},
        (a : A) ∈ {a : A | ∃ j k : Fin 4, j ≠ k ∧ a = leftInner A (τ j - τ k) (τ j - τ k)} →
          φ a + c ≤ 0) ∧
      (4 : ℝ) = (φ ⟨0, ⟨0, 0, by simp⟩⟩ + c) / c := by
  dsimp only
  let A := CStarMatrix (Fin 2) (Fin 2) ℂ
  let vec1 : A → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
    fun a ↦ (WithCStarModule.equiv A (Fin 1 → A)).symm fun _ ↦ a
  let τ : Fin 4 → C⋆ᵐᵒᵈ(A, Fin 1 → A) :=
    ![vec1 (Complex.I • 1), vec1 pauliX, vec1 pauliY, vec1 pauliZ]
  let φ : {a : A | ∃ j k : Fin 4, a = leftInner A (τ j - τ k) (τ j - τ k)} → ℝ :=
    fun a ↦ 3 - 2 * ‖(a : A)‖
  have ⟨hnc, hcode, hoff⟩ := isNoncommSphericalCode_pauliFour
  refine ⟨1, φ, hnc, one_pos, hcode, ?_, ?_, ?_⟩
  · have hsum : ∑ j : Fin 4, ∑ k : Fin 4,
        φ ⟨leftInner A (τ j - τ k) (τ j - τ k), ⟨j, k, rfl⟩⟩ = 0 := by
      have hterm (j : Fin 4) : ∑ k : Fin 4,
          φ ⟨leftInner A (τ j - τ k) (τ j - τ k), ⟨j, k, rfl⟩⟩ = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        have hdiag : φ ⟨leftInner A (τ j - τ j) (τ j - τ j), ⟨j, j, rfl⟩⟩ = 3 := by
          simp [φ]
        have heach : ∀ k ∈ Finset.univ.erase j,
            φ ⟨leftInner A (τ j - τ k) (τ j - τ k), ⟨j, k, rfl⟩⟩ = -1 := by
          intro k hk
          have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
          have h2eq : leftInner A (τ j - τ k) (τ j - τ k) = (2 : A) := hoff j k hjk
          have hnorm2 : ‖(2 : A)‖ = 2 := by
            rw [show (2 : A) = (2 : ℂ) • (1 : A) by
              rw [two_smul, one_add_one_eq_two], norm_smul, norm_one, mul_one]
            norm_num
          dsimp only [φ]
          rw [h2eq, hnorm2]
          norm_num
        rw [hdiag, Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem
          (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        norm_num
      exact Finset.sum_eq_zero fun j _ ↦ hterm j
    linarith
  · rintro a ⟨j, k, hjk, ha⟩
    have h2eq : (a : A) = (2 : A) := ha.trans (hoff j k hjk)
    have hnorm2 : ‖(2 : A)‖ = 2 := by
      rw [show (2 : A) = (2 : ℂ) • (1 : A) by
        rw [two_smul, one_add_one_eq_two], norm_smul, norm_one, mul_one]
      norm_num
    dsimp only [φ]
    rw [h2eq, hnorm2]
    norm_num
  · simp [φ]
    norm_num

end Witnesses

end Papers.arxiv_2602_01638

end
