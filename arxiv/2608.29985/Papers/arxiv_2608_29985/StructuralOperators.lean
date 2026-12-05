module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhdomi, Davod Khojasteh Salkuyeh,
   "A variant of the block preconditioner for indefinite complex symmetric linear systems",
   arXiv:2608.29985, https://arxiv.org/abs/2608.29985. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29985/README.md.
-/

public import Papers.arxiv_2608_29985.HelmholtzOperators

/-!
# Structural Dynamics Test Operators and Exact `2 × 2` Grid Evaluations

This module formalizes the structural dynamics frequency-response test operators from Section 5
(Example 2) and closed-form spectral evaluations on the `m = 2` (`Fin 2 × Fin 2`) grid for both
the Helmholtz and structural dynamics test families from Mehdi Makhdomi and Davod Khojasteh
Salkuyeh, *A variant of the block preconditioner for indefinite complex symmetric linear systems*
(`arXiv:2608.29985v1`, https://arxiv.org/abs/2608.29985), under standard Lean axioms.

## Main declarations

- **Structural dynamics test operators**:
  `structDynW`, `structDynW_def`, `structDynW_apply`, `isSymm_structDynW`, `structDynT`,
  `structDynT_def`, `structDynT_apply`, `isSymm_structDynT`, `structTestW`, `structTestW_def`,
  `structTestW_apply`, `structTestT`, `structTestT_def`, `structTestT_apply`, `isSymm_structTestW`,
  `isSymm_structTestT`, `structTestW_eq_dstTwoMatrix_mul_diagonal`,
  `structTestT_eq_dstTwoMatrix_mul_diagonal`, `commute_structTestW_structTestT`,
  `posDef_structTestT`, `spectrum_structTestW`, `spectrum_structTestT`,
  `minEigenvalue_structTestW`, `maxEigenvalue_structTestW`, `spectrum_structTestW_subset_Icc`,
  `minEigenvalue_structTestT`, `maxEigenvalue_structTestT`, `spectrum_structTestT_subset_Icc`,
  `structTestW_indefinite_iff`, `isSymmIndefinite_structTestW_iff`.
- **Concrete `m = 2` (`Fin 2 × Fin 2`) exact spectral evaluations**:
  `poissonTridiagEig_two_zero`, `poissonTridiagEig_two_one`, `spectrum_helmholtzTestW_two`,
  `minEigenvalue_helmholtzTestW_two`, `maxEigenvalue_helmholtzTestW_two`,
  `minEigenvalue_helmholtzTestW_two_six_lt_zero`, `maxEigenvalue_helmholtzTestW_two_six_pos`,
  `isSymmIndefinite_helmholtzTestW_two_six`, `minEigenvalue_helmholtzTestT_two`,
  `maxEigenvalue_helmholtzTestT_two`, `minEigenvalue_helmholtzTestT_two_one`,
  `maxEigenvalue_helmholtzTestT_two_one`, `minEigenvalue_structTestW_two`,
  `maxEigenvalue_structTestW_two`, `minEigenvalue_structTestW_two_six_lt_zero`,
  `maxEigenvalue_structTestW_two_six_pos`, `isSymmIndefinite_structTestW_two_six`,
  `minEigenvalue_structTestT_two`, `maxEigenvalue_structTestT_two`.

## Source correspondence

Corresponds to `VBP.tex`, Section 5, Example 2
(`\label{EX2}`, lines 1041--1047):
- Equation `\label{KCV}` (line 1044) and `h²`-scaled 2D specialization (lines 1046--1047):
  `structDynW`, `structDynT`, `structTestW`, `structTestT`, `posDef_structTestT`,
  `minEigenvalue_structTestW`, `maxEigenvalue_structTestW`, `minEigenvalue_structTestT`,
  `maxEigenvalue_structTestT`, `structTestW_indefinite_iff`, `isSymmIndefinite_structTestW_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_29985

open Matrix

/-! ### 1. Structural dynamics frequency-response test operators -/

section StructuralDynamics

/-- Real-part dynamic stiffness operator `-(ω ^ 2) • M + K` constructed from an inertia matrix `M`,
a stiffness matrix `K`, and circular driving frequency `ω`. -/
def structDynW {I : Type*} (M K : Matrix I I ℝ) (ω : ℝ) : Matrix I I ℝ :=
  -(ω ^ 2) • M + K

/-- Definitional unfolding of `structDynW`. -/
theorem structDynW_def {I : Type*} (M K : Matrix I I ℝ) (ω : ℝ) :
    structDynW M K ω = -(ω ^ 2) • M + K := by
  rfl

@[simp, grind =]
theorem structDynW_apply {I : Type*} (M K : Matrix I I ℝ) (ω : ℝ) (i j : I) :
    structDynW M K ω i j = -(ω ^ 2) * M i j + K i j := by
  rfl

/-- `structDynW M K ω` is symmetric whenever `M` and `K` are symmetric. -/
theorem isSymm_structDynW {I : Type*} {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ω : ℝ) : (structDynW M K ω).IsSymm := by
  rw [structDynW_def]
  exact (hM.smul _).add hK

/-- Imaginary-part damping operator `ω • C_V + C_H` constructed from viscous damping `C_V`,
hysteretic damping `C_H`, and circular driving frequency `ω`. -/
def structDynT {I : Type*} (C_V C_H : Matrix I I ℝ) (ω : ℝ) : Matrix I I ℝ :=
  ω • C_V + C_H

/-- Definitional unfolding of `structDynT`. -/
theorem structDynT_def {I : Type*} (C_V C_H : Matrix I I ℝ) (ω : ℝ) :
    structDynT C_V C_H ω = ω • C_V + C_H := by
  rfl

@[simp, grind =]
theorem structDynT_apply {I : Type*} (C_V C_H : Matrix I I ℝ) (ω : ℝ) (i j : I) :
    structDynT C_V C_H ω i j = ω * C_V i j + C_H i j := by
  rfl

/-- `structDynT C_V C_H ω` is symmetric whenever `C_V` and `C_H` are symmetric. -/
theorem isSymm_structDynT {I : Type*} {C_V C_H : Matrix I I ℝ} (hV : C_V.IsSymm) (hH : C_H.IsSymm)
    (ω : ℝ) : (structDynT C_V C_H ω).IsSymm := by
  rw [structDynT_def]
  exact (hV.smul _).add hH

/-- Mesh-normalized (`h²`-scaled) 2D structural dynamics real-part operator
`W = h² • (-(ω²) • 1 + K)` on `Fin m × Fin m`. -/
noncomputable def structTestW (m : ℕ) (ω : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (fdMeshStep m) ^ 2 • structDynW 1 (dirichletLaplacian2D m) ω

/-- Definitional unfolding of `structTestW`. -/
theorem structTestW_def (m : ℕ) (ω : ℝ) :
    structTestW m ω = (fdMeshStep m) ^ 2 • structDynW 1 (dirichletLaplacian2D m) ω := by
  rfl

@[simp, grind =]
theorem structTestW_apply (m : ℕ) (ω : ℝ) (ij kl : Fin m × Fin m) :
    structTestW m ω ij kl =
      (fdMeshStep m) ^ 2 * (-(ω ^ 2) * (if ij = kl then 1 else 0) +
        dirichletLaplacian2D m ij kl) := by
  simp [structTestW_def, Matrix.one_apply]

/-- Mesh-normalized (`h²`-scaled) 2D structural dynamics imaginary-part operator
`T = h² • (ω • (10 • 1) + τ • K)` on `Fin m × Fin m`. -/
noncomputable def structTestT (m : ℕ) (ω τ : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (fdMeshStep m) ^ 2 • structDynT ((10 : ℝ) • 1) (τ • dirichletLaplacian2D m) ω

/-- Definitional unfolding of `structTestT`. -/
theorem structTestT_def (m : ℕ) (ω τ : ℝ) :
    structTestT m ω τ =
      (fdMeshStep m) ^ 2 • structDynT ((10 : ℝ) • 1) (τ • dirichletLaplacian2D m) ω := by
  rfl

@[simp, grind =]
theorem structTestT_apply (m : ℕ) (ω τ : ℝ) (ij kl : Fin m × Fin m) :
    structTestT m ω τ ij kl =
      (fdMeshStep m) ^ 2 * (ω * (10 * (if ij = kl then 1 else 0)) +
        τ * dirichletLaplacian2D m ij kl) := by
  simp [structTestT_def, Matrix.one_apply]

/-- `structTestW m ω` is symmetric for all `m : ℕ` and `ω : ℝ`. -/
theorem isSymm_structTestW (m : ℕ) (ω : ℝ) : (structTestW m ω).IsSymm := by
  rw [structTestW_def]
  exact (isSymm_structDynW isSymm_one (isSymm_dirichletLaplacian2D m) ω).smul _

/-- `structTestT m ω τ` is symmetric for all `m : ℕ` and `ω, τ : ℝ`. -/
theorem isSymm_structTestT (m : ℕ) (ω τ : ℝ) : (structTestT m ω τ).IsSymm := by
  rw [structTestT_def]
  exact (isSymm_structDynT (isSymm_one.smul _) ((isSymm_dirichletLaplacian2D m).smul _) ω).smul _

/-- Exact 2D DST-I diagonalization of `structTestW m ω`. -/
theorem structTestW_eq_dstTwoMatrix_mul_diagonal (m : ℕ) (ω : ℝ) :
    structTestW m ω =
      dstTwoMatrix m *
        diagonal (fun pq : Fin m × Fin m ↦
          -(ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
            poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) *
        dstTwoMatrix m := by
  rw [structTestW_def, structDynW_def, smul_add,
    smul_dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal, smul_smul, fdMeshStep_sq_eq]
  have hsc : (1 / ((m : ℝ) + 1) ^ 2 * -(ω ^ 2)) •
      (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) =
      dstTwoMatrix m *
        diagonal (fun _ : Fin m × Fin m ↦ -(ω ^ 2) / ((m : ℝ) + 1) ^ 2) *
        dstTwoMatrix m := by
    rw [one_div_mul_eq_div]
    exact dstTwoMatrix_conj_scalar m _
  rw [hsc, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  exact congrArg (fun M ↦ dstTwoMatrix m * M * dstTwoMatrix m)
    (congrArg diagonal (funext fun _ ↦ by ring))

/-- Exact 2D DST-I diagonalization of `structTestT m ω τ`. -/
theorem structTestT_eq_dstTwoMatrix_mul_diagonal (m : ℕ) (ω τ : ℝ) :
    structTestT m ω τ =
      dstTwoMatrix m *
        diagonal (fun pq : Fin m × Fin m ↦
          (10 * ω) / ((m : ℝ) + 1) ^ 2 +
            τ * (poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2)) *
        dstTwoMatrix m := by
  rw [structTestT_def, structDynT_def, smul_add, smul_comm ((fdMeshStep m) ^ 2) τ,
    smul_dirichletLaplacian2D_eq_dstTwoMatrix_mul_diagonal,
    ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul, fdMeshStep_sq_eq]
  have hsc : (1 / ((m : ℝ) + 1) ^ 2) • (ω • ((10 : ℝ) •
      (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ))) =
      dstTwoMatrix m *
        diagonal (fun _ : Fin m × Fin m ↦ (10 * ω) / ((m : ℝ) + 1) ^ 2) *
        dstTwoMatrix m := by
    rw [smul_smul, smul_smul]
    have hcoeff : 1 / ((m : ℝ) + 1) ^ 2 * ω * 10 = (10 * ω) / ((m : ℝ) + 1) ^ 2 := by ring
    rw [hcoeff]
    exact dstTwoMatrix_conj_scalar m _
  rw [hsc, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  rfl

/-- `structTestW m ω` and `structTestT m ω τ` commute for all `m`, `ω`, `τ`. -/
theorem commute_structTestW_structTestT (m : ℕ) (ω τ : ℝ) :
    Commute (structTestW m ω) (structTestT m ω τ) :=
  commute_of_eq_dstTwoMatrix_mul_diagonal (structTestW_eq_dstTwoMatrix_mul_diagonal m ω)
    (structTestT_eq_dstTwoMatrix_mul_diagonal m ω τ)

/-- `structTestT m ω τ` is symmetric positive definite whenever `0 < ω` and `0 ≤ τ`. -/
theorem posDef_structTestT (m : ℕ) {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 ≤ τ) :
    (structTestT m ω τ).PosDef := by
  refine posDef_of_eq_dstTwoMatrix_mul_diagonal
    (structTestT_eq_dstTwoMatrix_mul_diagonal m ω τ) fun pq ↦ ?_
  have h1 : 0 < (10 * ω) / ((m : ℝ) + 1) ^ 2 := by positivity
  have h2 : 0 ≤ τ * (poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) :=
    mul_nonneg hτ (add_pos (poissonTridiagEig_pos m pq.1) (poissonTridiagEig_pos m pq.2)).le
  linarith

/-- Exact `ℝ`-spectrum of `structTestW m ω` as the range of its 2D DST-I eigenvalues. -/
theorem spectrum_structTestW (m : ℕ) (ω : ℝ) :
    spectrum ℝ (structTestW m ω) =
      Set.range (fun pq : Fin m × Fin m ↦
        -(ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
          poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2) :=
  spectrum_eq_range_of_eq_dstTwoMatrix_mul_diagonal
    (structTestW_eq_dstTwoMatrix_mul_diagonal m ω)

/-- Exact `ℝ`-spectrum of `structTestT m ω τ` as the range of its 2D DST-I eigenvalues. -/
theorem spectrum_structTestT (m : ℕ) (ω τ : ℝ) :
    spectrum ℝ (structTestT m ω τ) =
      Set.range (fun pq : Fin m × Fin m ↦
        (10 * ω) / ((m : ℝ) + 1) ^ 2 +
          τ * (poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2)) :=
  spectrum_eq_range_of_eq_dstTwoMatrix_mul_diagonal
    (structTestT_eq_dstTwoMatrix_mul_diagonal m ω τ)

/-- Exact smallest eigenvalue of `structTestW m ω` for `[NeZero m]`. -/
theorem minEigenvalue_structTestW (m : ℕ) [NeZero m] (ω : ℝ) :
    (isSymm_structTestW m ω).minEigenvalue =
      -(ω ^ 2) / ((m : ℝ) + 1) ^ 2 + 4 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) :=
  minEigenvalue_shift_add_poissonTridiagEig (isSymm_structTestW m ω) _
    (structTestW_eq_dstTwoMatrix_mul_diagonal m ω)

/-- Exact largest eigenvalue of `structTestW m ω` for `[NeZero m]`. -/
theorem maxEigenvalue_structTestW (m : ℕ) [NeZero m] (ω : ℝ) :
    (isSymm_structTestW m ω).maxEigenvalue =
      -(ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
        4 * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) :=
  maxEigenvalue_shift_add_poissonTridiagEig (isSymm_structTestW m ω) _
    (structTestW_eq_dstTwoMatrix_mul_diagonal m ω)

/-- Spectral interval enclosure for `structTestW m ω`, valid for all `m : ℕ` and `ω : ℝ`. -/
theorem spectrum_structTestW_subset_Icc (m : ℕ) (ω : ℝ) :
    spectrum ℝ (structTestW m ω) ⊆
      Set.Icc
        (-(ω ^ 2) / ((m : ℝ) + 1) ^ 2 + 4 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))))
        (-(ω ^ 2) / ((m : ℝ) + 1) ^ 2 +
          4 * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1)))) := by
  rw [spectrum_structTestW]
  rintro _ ⟨pq, rfl⟩
  exact shift_add_poissonTridiagEig_bounds m (-(ω ^ 2) / ((m : ℝ) + 1) ^ 2) pq

/-- Exact smallest eigenvalue of `structTestT m ω τ` for `[NeZero m]` and `0 ≤ τ`. -/
theorem minEigenvalue_structTestT (m : ℕ) [NeZero m] (ω : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (isSymm_structTestT m ω τ).minEigenvalue =
      (10 * ω) / ((m : ℝ) + 1) ^ 2 + 4 * τ * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) := by
  rw [minEigenvalue_of_eq_dstTwoMatrix_mul_diagonal (isSymm_structTestT m ω τ)
    (structTestT_eq_dstTwoMatrix_mul_diagonal m ω τ) (pq₀ := (0, 0)) (fun pq ↦ by
      simp only [poissonTridiagEig_zero]
      have hsum : 2 * (2 - 2 * Real.cos (Real.pi / ((m : ℝ) + 1))) ≤
          poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2 := by
        linarith [two_sub_two_cos_le_poissonTridiagEig m pq.1,
          two_sub_two_cos_le_poissonTridiagEig m pq.2]
      linarith [mul_le_mul_of_nonneg_left hsum hτ])]
  simp only [poissonTridiagEig_zero]
  ring

/-- Exact largest eigenvalue of `structTestT m ω τ` for `[NeZero m]` and `0 ≤ τ`. -/
theorem maxEigenvalue_structTestT (m : ℕ) [NeZero m] (ω : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (isSymm_structTestT m ω τ).maxEigenvalue =
      (10 * ω) / ((m : ℝ) + 1) ^ 2 +
        4 * τ * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) := by
  let km : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
  rw [maxEigenvalue_of_eq_dstTwoMatrix_mul_diagonal (isSymm_structTestT m ω τ)
    (structTestT_eq_dstTwoMatrix_mul_diagonal m ω τ) (pq₁ := (km, km)) (fun pq ↦ by
      dsimp [km]
      rw [poissonTridiagEig_sub_one]
      have hsum : poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2 ≤
          2 * (2 - 2 * Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) := by
        linarith [poissonTridiagEig_le_two_sub_two_cos m pq.1,
          poissonTridiagEig_le_two_sub_two_cos m pq.2]
      linarith [mul_le_mul_of_nonneg_left hsum hτ])]
  dsimp [km]
  rw [poissonTridiagEig_sub_one]
  ring

/-- Spectral interval enclosure for `structTestT m ω τ` whenever `0 ≤ τ`. -/
theorem spectrum_structTestT_subset_Icc (m : ℕ) (ω : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    spectrum ℝ (structTestT m ω τ) ⊆
      Set.Icc
        ((10 * ω) / ((m : ℝ) + 1) ^ 2 + 4 * τ * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))))
        ((10 * ω) / ((m : ℝ) + 1) ^ 2 +
          4 * τ * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1)))) := by
  rw [spectrum_structTestT]
  rintro _ ⟨pq, rfl⟩
  have hlo_sum : 4 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) ≤
      poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2 := by
    linarith [two_sub_two_cos_le_poissonTridiagEig m pq.1,
      two_sub_two_cos_le_poissonTridiagEig m pq.2]
  have hhi_sum : poissonTridiagEig m pq.1 + poissonTridiagEig m pq.2 ≤
      4 * (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) := by
    linarith [poissonTridiagEig_le_two_sub_two_cos m pq.1,
      poissonTridiagEig_le_two_sub_two_cos m pq.2]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hlo_sum hτ],
    by linarith [mul_le_mul_of_nonneg_left hhi_sum hτ]⟩

/-- Sharp frequency criterion for `structTestW m ω` (`[NeZero m]`, `0 ≤ ω`) to have both strictly
negative and strictly positive eigenvalues. -/
theorem structTestW_indefinite_iff (m : ℕ) [NeZero m] {ω : ℝ} (hω : 0 ≤ ω) :
    ((isSymm_structTestW m ω).minEigenvalue < 0 ∧
      0 < (isSymm_structTestW m ω).maxEigenvalue) ↔
      (2 * ((m : ℝ) + 1) * Real.sqrt (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) < ω ∧
        ω < 2 * ((m : ℝ) + 1) *
          Real.sqrt (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1)))) := by
  rw [minEigenvalue_structTestW, maxEigenvalue_structTestW]
  have hiff := neg_div_sq_add_four_indefinite_iff (s := (m : ℝ) + 1) (c := 1)
    (a := 1 - Real.cos (Real.pi / ((m : ℝ) + 1)))
    (b := 1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1)))
    (ω := ω) (by positivity) one_pos
    (by linarith [Real.cos_le_one (Real.pi / ((m : ℝ) + 1))])
    (by linarith [Real.cos_le_one (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))]) hω
  simpa only [one_mul, div_one] using hiff

/-- Sharp `IsSymmIndefinite` characterization for `structTestW m ω` (`[NeZero m]`, `0 ≤ ω`). -/
theorem isSymmIndefinite_structTestW_iff (m : ℕ) [NeZero m] {ω : ℝ} (hω : 0 ≤ ω) :
    IsSymmIndefinite (structTestW m ω) ↔
      (2 * ((m : ℝ) + 1) * Real.sqrt (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) < ω ∧
        ω < 2 * ((m : ℝ) + 1) *
          Real.sqrt (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1)))) := by
  have : Nonempty (Fin m × Fin m) := ⟨(⟨0, NeZero.pos m⟩, ⟨0, NeZero.pos m⟩)⟩
  rw [isSymmIndefinite_iff_minEigenvalue_lt_zero_and_pos_maxEigenvalue (isSymm_structTestW m ω)]
  exact structTestW_indefinite_iff m hω

/-- Whenever `2 ≤ m`, the lower frequency threshold for indefiniteness of `helmholtzTestW` is
strictly smaller than the upper frequency threshold, so the indefiniteness interval is nonempty. -/
theorem helmholtzTestW_freq_lower_lt_upper {m : ℕ} (hm : 2 ≤ m) :
    2 * ((m : ℝ) + 1) *
        Real.sqrt ((1 - Real.cos (Real.pi / ((m : ℝ) + 1))) / (3 - Real.sqrt 3)) <
      2 * ((m : ℝ) + 1) *
        Real.sqrt ((1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) /
          (3 - Real.sqrt 3)) := by
  have hc : 0 < 3 - Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hlo_mem : Real.pi / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
      (by nlinarith [Real.pi_pos, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])⟩
  have hhi_mem : ((m : ℝ) * Real.pi) / ((m : ℝ) + 1) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
  have hlt_ang : Real.pi / ((m : ℝ) + 1) < ((m : ℝ) * Real.pi) / ((m : ℝ) + 1) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have hm_gt : (1 : ℝ) < (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    nlinarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos hlo_mem hhi_mem hlt_ang
  have hdiv_lt : (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) / (3 - Real.sqrt 3) <
      (1 - Real.cos (((m : ℝ) * Real.pi) / ((m : ℝ) + 1))) / (3 - Real.sqrt 3) :=
    div_lt_div_of_pos_right (by linarith) hc
  have hdiv_nn : 0 ≤ (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) / (3 - Real.sqrt 3) :=
    div_nonneg (by linarith [Real.cos_le_one (Real.pi / ((m : ℝ) + 1))]) hc.le
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hdiv_nn hdiv_lt) (by positivity)

end StructuralDynamics

/-! ### 2. Concrete `m = 2` (`Fin 2 × Fin 2`) exact spectral evaluations -/

section TwoByTwoGrid

/-- At `m = 2`, the fundamental 1D tridiagonal stencil eigenvalue `poissonTridiagEig 2 0` equals
`1`. -/
@[simp]
theorem poissonTridiagEig_two_zero : poissonTridiagEig 2 0 = 1 := by
  rw [poissonTridiagEig_eq_two_sub_two_cos]
  have harg : (((0 : Fin 2).1 + 1 : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by
    norm_num
  rw [harg, Real.cos_pi_div_three]
  norm_num

/-- At `m = 2`, the second 1D tridiagonal stencil eigenvalue `poissonTridiagEig 2 1` equals `3`. -/
@[simp]
theorem poissonTridiagEig_two_one : poissonTridiagEig 2 1 = 3 := by
  rw [poissonTridiagEig_eq_two_sub_two_cos]
  have harg : (((1 : Fin 2).1 + 1 : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1) =
      Real.pi - Real.pi / 3 := by
    norm_num
    ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private lemma cos_two_pi_div_three_aux :
    Real.cos ((((2 : ℕ) : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1)) = -(1 / 2 : ℝ) := by
  have harg : (((2 : ℕ) : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1) = Real.pi - Real.pi / 3 := by
    norm_num
    ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- Closed-form three-point `ℝ`-spectrum of `helmholtzTestW 2 ω` on the `2 × 2` interior grid
(`Fin 2 × Fin 2`). -/
theorem spectrum_helmholtzTestW_two (ω : ℝ) :
    spectrum ℝ (helmholtzTestW 2 ω) =
      {-((3 - Real.sqrt 3) * ω ^ 2) / 9 + 2,
        -((3 - Real.sqrt 3) * ω ^ 2) / 9 + 4,
        -((3 - Real.sqrt 3) * ω ^ 2) / 9 + 6} := by
  rw [spectrum_helmholtzTestW]
  ext μ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.exists]
  have hden : (((2 : ℕ) : ℝ) + 1) ^ 2 = (9 : ℝ) := by norm_num
  constructor
  · rintro ⟨p, q, rfl⟩
    rw [hden]
    fin_cases p <;> fin_cases q
    · left; rw [Fin.zero_eta, poissonTridiagEig_two_zero]; ring
    · right; left; rw [Fin.zero_eta, Fin.mk_one, poissonTridiagEig_two_zero,
        poissonTridiagEig_two_one]; ring
    · right; left; rw [Fin.mk_one, Fin.zero_eta, poissonTridiagEig_two_one,
        poissonTridiagEig_two_zero]; ring
    · right; right; rw [Fin.mk_one, poissonTridiagEig_two_one]; ring
  · rintro (rfl | rfl | rfl)
    · refine ⟨0, 0, ?_⟩; rw [hden, poissonTridiagEig_two_zero]; ring
    · refine ⟨0, 1, ?_⟩; rw [hden, poissonTridiagEig_two_zero, poissonTridiagEig_two_one]; ring
    · refine ⟨1, 1, ?_⟩; rw [hden, poissonTridiagEig_two_one]; ring

/-- Closed-form smallest eigenvalue of `helmholtzTestW 2 ω`. -/
theorem minEigenvalue_helmholtzTestW_two (ω : ℝ) :
    (isSymm_helmholtzTestW 2 ω).minEigenvalue = -((3 - Real.sqrt 3) * ω ^ 2) / 9 + 2 := by
  rw [minEigenvalue_helmholtzTestW]
  have harg : Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by norm_num
  rw [harg, Real.cos_pi_div_three]
  norm_num

/-- Closed-form largest eigenvalue of `helmholtzTestW 2 ω`. -/
theorem maxEigenvalue_helmholtzTestW_two (ω : ℝ) :
    (isSymm_helmholtzTestW 2 ω).maxEigenvalue = -((3 - Real.sqrt 3) * ω ^ 2) / 9 + 6 := by
  rw [maxEigenvalue_helmholtzTestW, cos_two_pi_div_three_aux]
  norm_num

/-- At `(m = 2, ω = 6)`, `helmholtzTestW 2 6` has strictly negative smallest eigenvalue
`4 √3 - 10 < 0`. -/
theorem minEigenvalue_helmholtzTestW_two_six_lt_zero :
    (isSymm_helmholtzTestW 2 6).minEigenvalue < 0 := by
  rw [minEigenvalue_helmholtzTestW_two]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-- At `(m = 2, ω = 6)`, `helmholtzTestW 2 6` has strictly positive largest eigenvalue
`4 √3 - 6 > 0`. -/
theorem maxEigenvalue_helmholtzTestW_two_six_pos :
    0 < (isSymm_helmholtzTestW 2 6).maxEigenvalue := by
  rw [maxEigenvalue_helmholtzTestW_two]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-- At `(m = 2, ω = 6)`, the 2D Helmholtz finite-difference operator `helmholtzTestW 2 6` is
symmetric indefinite on `Fin 2 × Fin 2`. -/
theorem isSymmIndefinite_helmholtzTestW_two_six : IsSymmIndefinite (helmholtzTestW 2 6) :=
  (isSymmIndefinite_iff_minEigenvalue_lt_zero_and_pos_maxEigenvalue
    (isSymm_helmholtzTestW 2 6)).mpr
    ⟨minEigenvalue_helmholtzTestW_two_six_lt_zero, maxEigenvalue_helmholtzTestW_two_six_pos⟩

/-- Closed-form smallest eigenvalue of `helmholtzTestT 2 τ`. -/
theorem minEigenvalue_helmholtzTestT_two (τ : ℝ) :
    (isSymm_helmholtzTestT 2 τ).minEigenvalue = ((3 + Real.sqrt 3) * τ ^ 2) / 9 + 2 := by
  rw [minEigenvalue_helmholtzTestT]
  have harg : Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by norm_num
  rw [harg, Real.cos_pi_div_three]
  norm_num

/-- Closed-form largest eigenvalue of `helmholtzTestT 2 τ`. -/
theorem maxEigenvalue_helmholtzTestT_two (τ : ℝ) :
    (isSymm_helmholtzTestT 2 τ).maxEigenvalue = ((3 + Real.sqrt 3) * τ ^ 2) / 9 + 6 := by
  rw [maxEigenvalue_helmholtzTestT, cos_two_pi_div_three_aux]
  norm_num

/-- Closed-form smallest eigenvalue of `helmholtzTestT 2 1`. -/
theorem minEigenvalue_helmholtzTestT_two_one :
    (isSymm_helmholtzTestT 2 1).minEigenvalue = (3 + Real.sqrt 3) / 9 + 2 := by
  rw [minEigenvalue_helmholtzTestT_two]
  ring

/-- Closed-form largest eigenvalue of `helmholtzTestT 2 1`. -/
theorem maxEigenvalue_helmholtzTestT_two_one :
    (isSymm_helmholtzTestT 2 1).maxEigenvalue = (3 + Real.sqrt 3) / 9 + 6 := by
  rw [maxEigenvalue_helmholtzTestT_two]
  ring

/-- Closed-form smallest eigenvalue of `structTestW 2 ω`. -/
theorem minEigenvalue_structTestW_two (ω : ℝ) :
    (isSymm_structTestW 2 ω).minEigenvalue = -(ω ^ 2) / 9 + 2 := by
  rw [minEigenvalue_structTestW]
  have harg : Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by norm_num
  rw [harg, Real.cos_pi_div_three]
  norm_num

/-- Closed-form largest eigenvalue of `structTestW 2 ω`. -/
theorem maxEigenvalue_structTestW_two (ω : ℝ) :
    (isSymm_structTestW 2 ω).maxEigenvalue = -(ω ^ 2) / 9 + 6 := by
  rw [maxEigenvalue_structTestW, cos_two_pi_div_three_aux]
  norm_num

/-- At `(m = 2, ω = 6)`, `structTestW 2 6` has strictly negative smallest eigenvalue `-2`. -/
theorem minEigenvalue_structTestW_two_six_lt_zero :
    (isSymm_structTestW 2 6).minEigenvalue < 0 := by
  rw [minEigenvalue_structTestW_two]
  norm_num

/-- At `(m = 2, ω = 6)`, `structTestW 2 6` has strictly positive largest eigenvalue `2`. -/
theorem maxEigenvalue_structTestW_two_six_pos :
    0 < (isSymm_structTestW 2 6).maxEigenvalue := by
  rw [maxEigenvalue_structTestW_two]
  norm_num

/-- At `(m = 2, ω = 6)`, the 2D structural dynamics operator `structTestW 2 6` is symmetric
indefinite on `Fin 2 × Fin 2`. -/
theorem isSymmIndefinite_structTestW_two_six : IsSymmIndefinite (structTestW 2 6) :=
  (isSymmIndefinite_iff_minEigenvalue_lt_zero_and_pos_maxEigenvalue
    (isSymm_structTestW 2 6)).mpr
    ⟨minEigenvalue_structTestW_two_six_lt_zero, maxEigenvalue_structTestW_two_six_pos⟩

/-- Closed-form smallest eigenvalue of `structTestT 2 ω τ` for `0 ≤ τ`. -/
theorem minEigenvalue_structTestT_two (ω : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (isSymm_structTestT 2 ω τ).minEigenvalue = (10 * ω) / 9 + 2 * τ := by
  rw [minEigenvalue_structTestT 2 ω hτ]
  have harg : Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by norm_num
  rw [harg, Real.cos_pi_div_three]
  norm_num
  ring

/-- Closed-form largest eigenvalue of `structTestT 2 ω τ` for `0 ≤ τ`. -/
theorem maxEigenvalue_structTestT_two (ω : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (isSymm_structTestT 2 ω τ).maxEigenvalue = (10 * ω) / 9 + 6 * τ := by
  rw [maxEigenvalue_structTestT 2 ω hτ, cos_two_pi_div_three_aux]
  norm_num
  ring

end TwoByTwoGrid

end Papers.arxiv_2608_29985
