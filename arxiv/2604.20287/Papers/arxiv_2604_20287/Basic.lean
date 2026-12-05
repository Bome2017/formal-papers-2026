module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Setting of the Semi-Discrete Dislocation Problem in Two Dimensions

This module formalizes the foundational objects of Scardia and Tolotti (`arXiv:2604.20287`,
Section 1.1 and Section 2.3): the planar crystal domain `\Omega = [-L, L] \times [-2L, 0]`,
planar rotation matrices `R_\theta \in \mathrm{SO}(2)`, rank-one tensors, the Frobenius distance
squared `\mathrm{dist}^2(\cdot, \mathrm{SO}(2))`, the two-dimensional Bravais lattice
`\mathcal{B} = \mathrm{span}_{\mathbb{Z}}\{b_1, b_2\}`, the admissibility conditions `(H1)`--`(H3)`
defining `\mathcal{C}_\varepsilon(\Omega)`, the semi-discrete dislocation energy
`\mathcal{F}_\varepsilon(\beta, S)`, and the sign normalization of lattice generators.

## Main declarations

* `crystalDomain`: the rectangular crystal cross-section `[-L, L] \times [-2L, 0]`.
* `rotMat`, `rotMat_mem_SO2`: counterclockwise rotation matrix `R_\theta` and membership in
  `Matrix.specialOrthogonalGroup (Fin 2) ℝ`.
* `frobeniusNormSq`, `distSqSO2`: squared Frobenius norm and squared distance to `\mathrm{SO}(2)`.
* `bravaisLattice`, `IsBravaisGenerators`, `exists_oriented_lattice_basis`: two-dimensional
  Bravais lattice and sign-normalized basis construction.
* `IsCurlFreeOff`, `HasQuantizedCirculation`, `HasSymmetricBC`, `IsAdmissible`: conditions
  `(H1)`--`(H3)` defining `\mathcal{C}_\varepsilon(\Omega)`.
* `dislocationEnergy`: the semi-discrete elastic plus core energy `\mathcal{F}_\varepsilon`.

## Source correspondence

* `main.tex`, Section 1.1 (`\label{quant-circulation}`,
  `\label{BL:energy}`, `(H1)`--`(H3)`), Section 2.3 (`\label{condition-sign-1}`,
  `\label{condition-sign-2}`).

## Formalization notes

None in this module; see `README.md#formalization-notes` for a minor domain typo in the
partition formula of Section 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2604_20287

open MeasureTheory Set
open scoped Matrix ContDiff

attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

/-- Planar vector constructor in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- First standard basis vector `e₁ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e₁ : EuclideanSpace ℝ (Fin 2) := mkVec 1 0

/-- Second standard basis vector `e₂ = (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e₂ : EuclideanSpace ℝ (Fin 2) := mkVec 0 1

@[simp]
theorem mkVec_apply_zero (x y : ℝ) : mkVec x y 0 = x := rfl

@[simp]
theorem mkVec_apply_one (x y : ℝ) : mkVec x y 1 = y := rfl

@[simp]
theorem e₁_apply_zero : e₁ 0 = 1 := rfl

@[simp]
theorem e₁_apply_one : e₁ 1 = 0 := rfl

@[simp]
theorem e₂_apply_zero : e₂ 0 = 0 := rfl

@[simp]
theorem e₂_apply_one : e₂ 1 = 1 := rfl

@[ext]
theorem vec_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

theorem norm_sq_vec (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Unit vector `(cos α, sin α)` on the unit circle `𝕊¹ ⊂ ℝ²`. -/
noncomputable def unitDir (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkVec (Real.cos α) (Real.sin α)

@[simp]
theorem unitDir_apply_zero (α : ℝ) : unitDir α 0 = Real.cos α := rfl

@[simp]
theorem unitDir_apply_one (α : ℝ) : unitDir α 1 = Real.sin α := rfl

@[simp]
theorem norm_unitDir (α : ℝ) : ‖unitDir α‖ = 1 := by
  have hsq : ‖unitDir α‖ ^ 2 = 1 := by
    rw [norm_sq_vec]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitDir α)]

theorem unitDir_add_pi (α : ℝ) : unitDir (α + Real.pi) = -unitDir α := by
  ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Every unit vector in `ℝ²` can be represented as `(cos α, sin α)` for some `α : ℝ`. -/
theorem exists_unitDir_eq {b : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ = 1) :
    ∃ α : ℝ, unitDir α = b := by
  have hsq : b 0 ^ 2 + b 1 ^ 2 = 1 := by
    have := norm_sq_vec b
    rw [hb] at this
    linarith
  by_cases h0 : b 0 = 0
  · have h1sq : b 1 ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp h1sq with h1 | h1
    · refine ⟨Real.pi / 2, ?_⟩
      ext <;> simp [h0, h1]
    · refine ⟨-Real.pi / 2, ?_⟩
      ext
      · simp [h0, neg_div]
      · simp [h1, neg_div]
  · by_cases h0pos : 0 < b 0
    · refine ⟨Real.arctan (b 1 / b 0), ?_⟩
      have hsec : 1 + (b 1 / b 0) ^ 2 = (1 / b 0) ^ 2 := by
        field_simp
        linarith
      have hsqrt : Real.sqrt (1 + (b 1 / b 0) ^ 2) = 1 / b 0 := by
        rw [hsec, Real.sqrt_sq (by positivity)]
      ext
      · simp only [unitDir_apply_zero, Real.cos_arctan, hsqrt]
        field_simp
      · simp only [unitDir_apply_one, Real.sin_arctan, hsqrt]
        field_simp
    · have h0neg : b 0 < 0 := lt_of_le_of_ne (not_lt.mp h0pos) h0
      have hneg_inv : 0 ≤ -1 / b 0 := by
        rw [neg_div]
        exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one (le_of_lt h0neg))
      refine ⟨Real.arctan (b 1 / b 0) + Real.pi, ?_⟩
      have hsec : 1 + (b 1 / b 0) ^ 2 = (-1 / b 0) ^ 2 := by
        field_simp
        linarith
      have hsqrt : Real.sqrt (1 + (b 1 / b 0) ^ 2) = -1 / b 0 := by
        rw [hsec, Real.sqrt_sq hneg_inv]
      ext
      · simp only [unitDir_apply_zero, Real.cos_add_pi, Real.cos_arctan, hsqrt]
        field_simp
      · simp only [unitDir_apply_one, Real.sin_add_pi, Real.sin_arctan, hsqrt]
        field_simp

/-- The crystal cross-section `\Omega = [-L, L] \times [-2L, 0] \subset \mathbb{R}^2`. -/
def crystalDomain (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-L) L ∧ x 1 ∈ Icc (-2 * L) 0}

theorem mem_crystalDomain_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ crystalDomain L ↔ -L ≤ x 0 ∧ x 0 ≤ L ∧ -2 * L ≤ x 1 ∧ x 1 ≤ 0 := by
  simp [crystalDomain, and_assoc]

theorem isCompact_crystalDomain (L : ℝ) : IsCompact (crystalDomain L) := by
  have heq : crystalDomain L =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' Set.pi univ (fun i : Fin 2 ↦
        if i = 0 then Icc (-L) L else Icc (-2 * L) 0) := by
    ext x
    simp only [mem_crystalDomain_iff, mem_image, mem_pi, mem_univ, forall_true_left,
      Fin.forall_fin_two]
    constructor
    · rintro ⟨h0a, h0b, h1a, h1b⟩
      refine ⟨![x 0, x 1], ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ?_⟩
      ext <;> rfl
    · rintro ⟨y, ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, rfl⟩
      exact ⟨h0a, h0b, h1a, h1b⟩
  rw [heq]
  have hcont : Continuous (WithLp.equiv 2 (Fin 2 → ℝ)).symm := by
    have heq2 : (WithLp.equiv 2 (Fin 2 → ℝ)).symm =
        fun y : Fin 2 → ℝ ↦ y 0 • e₁ + y 1 • e₂ := by
      funext y
      ext <;> simp
    rw [heq2]
    exact ((continuous_apply 0).smul continuous_const).add
      ((continuous_apply 1).smul continuous_const)
  refine (isCompact_univ_pi fun i ↦ ?_).image hcont
  fin_cases i <;> exact isCompact_Icc

theorem isClosed_crystalDomain (L : ℝ) : IsClosed (crystalDomain L) :=
  (isCompact_crystalDomain L).isClosed

/-- Counterclockwise planar rotation matrix `R_\theta \in \mathrm{SO}(2)`. -/
noncomputable def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Real.cos θ
    else if i = 0 ∧ j = 1 then -Real.sin θ
    else if i = 1 ∧ j = 0 then Real.sin θ
    else Real.cos θ

@[simp]
theorem rotMat_zero_zero (θ : ℝ) : rotMat θ 0 0 = Real.cos θ := rfl

@[simp]
theorem rotMat_zero_one (θ : ℝ) : rotMat θ 0 1 = -Real.sin θ := rfl

@[simp]
theorem rotMat_one_zero (θ : ℝ) : rotMat θ 1 0 = Real.sin θ := rfl

@[simp]
theorem rotMat_one_one (θ : ℝ) : rotMat θ 1 1 = Real.cos θ := rfl

@[simp]
theorem rotMat_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

theorem rotMat_transpose (θ : ℝ) : (rotMat θ)ᵀ = rotMat (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

theorem rotMat_mul_rotMat (θ₁ θ₂ : ℝ) : rotMat θ₁ * rotMat θ₂ = rotMat (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Every `rotMat θ` belongs to `Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem rotMat_mem_SO2 (θ : ℝ) : rotMat θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      rotMat_transpose, rotMat_mul_rotMat, neg_add_cancel, rotMat_zero]
  · simp [Matrix.det_fin_two]
    nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Rank-one outer product `u \otimes v \in \mathbb{R}^{2 \times 2}` with
`(u \otimes v)_{ij} = u_i v_j`. -/
def rankOne (u v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ u i * v j

@[simp]
theorem rankOne_apply (u v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    rankOne u v i j = u i * v j := rfl

/-- Squared Frobenius norm `\sum_{i,j} A_{ij}^2` on `2 × 2` real matrices. -/
def frobeniusNormSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2

theorem frobeniusNormSq_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNormSq A = ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2 := rfl

theorem frobeniusNormSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobeniusNormSq A := by
  unfold frobeniusNormSq
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)

theorem frobeniusNormSq_rankOne (u v : EuclideanSpace ℝ (Fin 2)) :
    frobeniusNormSq (rankOne u v) = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  unfold frobeniusNormSq
  rw [norm_sq_vec u, norm_sq_vec v]
  simp only [Fin.sum_univ_two, rankOne_apply]
  ring

/-- Squared Frobenius distance `\mathrm{dist}^2(A, \mathrm{SO}(2))` to the special orthogonal
group. -/
noncomputable def distSqSO2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  sInf {d : ℝ | ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, d = frobeniusNormSq (A - R)}

theorem distSqSO2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    distSqSO2 A =
      sInf {d : ℝ | ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ, d = frobeniusNormSq (A - R)} :=
  rfl

theorem distSqSO2_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ distSqSO2 A := by
  refine Real.sInf_nonneg ?_
  rintro d ⟨R, _, rfl⟩
  exact frobeniusNormSq_nonneg _

theorem distSqSO2_le_of_mem_SO2 {A R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    distSqSO2 A ≤ frobeniusNormSq (A - R) := by
  refine csInf_le ⟨0, ?_⟩ ⟨R, hR, rfl⟩
  rintro d ⟨R', _, rfl⟩
  exact frobeniusNormSq_nonneg _

theorem distSqSO2_eq_zero_of_mem_SO2 {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    distSqSO2 R = 0 := by
  apply le_antisymm _ (distSqSO2_nonneg R)
  calc
    distSqSO2 R ≤ frobeniusNormSq (R - R) := distSqSO2_le_of_mem_SO2 hR
    _ = 0 := by simp [frobeniusNormSq]

/-- Two-dimensional Bravais lattice `\mathcal{B} = \mathrm{span}_{\mathbb{Z}}\{b_1, b_2\}`. -/
def bravaisLattice (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ ({b₁, b₂} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Unit-length linearly independent generators `b_1, b_2 \in \mathbb{S}^1` of a 2D Bravais
lattice. -/
def IsBravaisGenerators (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ‖b₁‖ = 1 ∧ ‖b₂‖ = 1 ∧ LinearIndependent ℝ ![b₁, b₂]

theorem bravaisLattice_swap (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    bravaisLattice b₁ b₂ = bravaisLattice b₂ b₁ := by
  simp [bravaisLattice, Set.pair_comm]

theorem bravaisLattice_neg_left (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    bravaisLattice (-b₁) b₂ = bravaisLattice b₁ b₂ := by
  unfold bravaisLattice
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (hx | hx)
    · rw [hx]
      exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · rw [hx]
      exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    rintro x (hx | hx)
    · rw [hx, ← neg_neg b₁]
      exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · rw [hx]
      exact Submodule.subset_span (by simp)

theorem bravaisLattice_neg_right (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    bravaisLattice b₁ (-b₂) = bravaisLattice b₁ b₂ := by
  rw [bravaisLattice_swap, bravaisLattice_neg_left, bravaisLattice_swap]

private lemma linearIndependent_fin2_iff (u v : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ ![u, v] ↔ u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨hv, hnu⟩ hdet
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (vec_ext hv0 hv1)
      have hu0 : u 0 = 0 := by
        rw [hv0] at hdet
        have hmul : u 0 * v 1 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_right hv1
      refine hnu (u 1 / v 1) ?_
      ext
      · simp [hu0, hv0]
      · simp [div_mul_cancel₀ _ hv1]
    · refine hnu (u 0 / v 0) ?_
      ext
      · simp [div_mul_cancel₀ _ hv0]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp
        linarith
  · intro hdet
    refine ⟨fun hv ↦ hdet (by simp [hv]), fun a ha ↦ hdet ?_⟩
    have h0 : a * v 0 = u 0 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) ha
    have h1 : a * v 1 = u 1 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ha
    rw [← h0, ← h1]
    ring

/-- Up to swapping `b₁, b₂` and negating generators (preserving `\mathcal{B}`), any Bravais
generators not collinear with `e₁` admit angles `\varphi, \eta` satisfying the sign conditions
`\sin(\varphi - \eta) > 0`, `\sin\varphi > 0`, and `\sin\eta < 0`. -/
theorem exists_oriented_lattice_basis {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hb : IsBravaisGenerators b₁ b₂) (hb₁ : b₁ 1 ≠ 0) (hb₂ : b₂ 1 ≠ 0) :
    ∃ (b₁' b₂' : EuclideanSpace ℝ (Fin 2)) (φ η : ℝ),
      bravaisLattice b₁' b₂' = bravaisLattice b₁ b₂ ∧
      IsBravaisGenerators b₁' b₂' ∧
      b₁' = unitDir φ ∧ b₂' = unitDir η ∧
      0 < Real.sin (φ - η) ∧ 0 < Real.sin φ ∧ Real.sin η < 0 := by
  rcases hb with ⟨hn₁, hn₂, hli⟩
  have hdet0 : b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0 ≠ 0 := (linearIndependent_fin2_iff b₁ b₂).mp hli
  rcases exists_unitDir_eq hn₁ with ⟨φ₀, hφ₀⟩
  rcases exists_unitDir_eq hn₂ with ⟨η₀, hη₀⟩
  have hsinφ₀ : Real.sin φ₀ ≠ 0 := by
    rw [← unitDir_apply_one φ₀, hφ₀]; exact hb₁
  have hsinη₀ : Real.sin η₀ ≠ 0 := by
    rw [← unitDir_apply_one η₀, hη₀]; exact hb₂
  have h1 : ∃ (u₁ : EuclideanSpace ℝ (Fin 2)) (φ₁ : ℝ),
      bravaisLattice u₁ b₂ = bravaisLattice b₁ b₂ ∧
      IsBravaisGenerators u₁ b₂ ∧ u₁ = unitDir φ₁ ∧ 0 < Real.sin φ₁ := by
    rcases lt_or_gt_of_ne hsinφ₀ with hneg | hpos
    · refine ⟨-b₁, φ₀ + Real.pi, bravaisLattice_neg_left b₁ b₂, ?_, ?_, ?_⟩
      · refine ⟨by simp [hn₁], hn₂, (linearIndependent_fin2_iff (-b₁) b₂).mpr ?_⟩
        simp only [PiLp.neg_apply]
        intro h
        exact hdet0 (by linarith)
      · rw [unitDir_add_pi, hφ₀]
      · simp [Real.sin_add_pi, hneg]
    · exact ⟨b₁, φ₀, rfl, ⟨hn₁, hn₂, hli⟩, hφ₀.symm, hpos⟩
  rcases h1 with ⟨u₁, φ₁, hlat1, hli1, hu₁, hsinφ₁⟩
  rcases hli1 with ⟨hnu₁, _, hliu1⟩
  have hdet1 : u₁ 0 * b₂ 1 - u₁ 1 * b₂ 0 ≠ 0 := (linearIndependent_fin2_iff u₁ b₂).mp hliu1
  have h2 : ∃ (u₂ : EuclideanSpace ℝ (Fin 2)) (η₁ : ℝ),
      bravaisLattice u₁ u₂ = bravaisLattice b₁ b₂ ∧
      IsBravaisGenerators u₁ u₂ ∧ u₂ = unitDir η₁ ∧ Real.sin η₁ < 0 := by
    rcases lt_or_gt_of_ne hsinη₀ with hneg | hpos
    · exact ⟨b₂, η₀, hlat1, ⟨hnu₁, hn₂, hliu1⟩, hη₀.symm, hneg⟩
    · refine ⟨-b₂, η₀ + Real.pi, (bravaisLattice_neg_right u₁ b₂).trans hlat1, ?_, ?_, ?_⟩
      · refine ⟨hnu₁, by simp [hn₂], (linearIndependent_fin2_iff u₁ (-b₂)).mpr ?_⟩
        simp only [PiLp.neg_apply]
        intro h
        exact hdet1 (by linarith)
      · rw [unitDir_add_pi, hη₀]
      · simp [Real.sin_add_pi, hpos]
  rcases h2 with ⟨u₂, η₁, hlat2, hli2, hu₂, hsinη₁⟩
  rcases hli2 with ⟨_, hnu₂, hliu2⟩
  have hdet2 : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := (linearIndependent_fin2_iff u₁ u₂).mp hliu2
  have hsin_diff : Real.sin (φ₁ - η₁) ≠ 0 := by
    rw [Real.sin_sub]
    have hcosφ : Real.cos φ₁ = u₁ 0 := by rw [hu₁]; rfl
    have hsinφ : Real.sin φ₁ = u₁ 1 := by rw [hu₁]; rfl
    have hcosη : Real.cos η₁ = u₂ 0 := by rw [hu₂]; rfl
    have hsinη : Real.sin η₁ = u₂ 1 := by rw [hu₂]; rfl
    rw [hcosφ, hsinφ, hcosη, hsinη]
    intro h
    exact hdet2 (by linarith)
  rcases lt_or_gt_of_ne hsin_diff with hneg | hpos
  · refine ⟨-u₂, -u₁, η₁ + Real.pi, φ₁ + Real.pi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bravaisLattice_neg_left, bravaisLattice_neg_right, bravaisLattice_swap, hlat2]
    · refine ⟨by simp [hnu₂], by simp [hnu₁],
        (linearIndependent_fin2_iff (-u₂) (-u₁)).mpr ?_⟩
      simp only [PiLp.neg_apply]
      intro h
      exact hdet2 (by linarith)
    · rw [unitDir_add_pi, hu₂]
    · rw [unitDir_add_pi, hu₁]
    · have hsub : η₁ + Real.pi - (φ₁ + Real.pi) = -(φ₁ - η₁) := by ring
      rw [hsub, Real.sin_neg]
      linarith
    · simp [Real.sin_add_pi, hsinη₁]
    · simp [Real.sin_add_pi, hsinφ₁]
  · exact ⟨u₁, u₂, φ₁, η₁, hlat2, ⟨hnu₁, hnu₂, hliu2⟩, hu₁, hu₂, hpos, hsinφ₁, hsinη₁⟩

/-- Condition `(H1)`: `\beta \in L^2(\Omega \setminus \overline{B_{\lambda\varepsilon}(S)})`
and `\mathrm{supp}(\mathrm{Curl}\,\beta) \subset S` in the sense of distributions. -/
def IsCurlFreeOff (L lam eps : ℝ)
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  MemLp β 2 (volume.restrict (crystalDomain L \ closure (Metric.thickening (lam * eps) S))) ∧
    ∀ (r : Fin 2) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ interior (crystalDomain L) \ S →
      ∫ x in crystalDomain L, (β x r 0 * fderiv ℝ φ x e₂ - β x r 1 * fderiv ℝ φ x e₁) = 0

/-- A simple closed Lipschitz curve in `U \subset \mathbb{R}^2`. -/
def IsSimpleClosedLipschitzCurve (U : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ K : NNReal, LipschitzWith K γ ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Ico 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U

/-- Condition `(H2)`: for every simple closed Lipschitz curve `\gamma` in
`\Omega \setminus \overline{B_{\lambda\varepsilon}(S)}`, the tangent circulation
`\int_0^1 \beta(\gamma(s)) \dot\gamma(s)\,ds` belongs to `\tau\varepsilon \mathcal{B}`. -/
def HasQuantizedCirculation (L τ lam eps : ℝ) (b₁ b₂ : EuclideanSpace ℝ (Fin 2))
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2),
    IsSimpleClosedLipschitzCurve
      (crystalDomain L \ closure (Metric.thickening (lam * eps) S)) γ →
    ∃ z₁ z₂ : ℤ,
      (∫ s in (0 : ℝ)..1,
        mkVec
          (β (γ s) 0 0 * deriv γ s 0 + β (γ s) 0 1 * deriv γ s 1)
          (β (γ s) 1 0 * deriv γ s 0 + β (γ s) 1 1 * deriv γ s 1)) =
        (τ * eps) • (z₁ • b₁ + z₂ • b₂)

/-- Condition `(H3)`: symmetric boundary conditions `\beta = R_{-\theta}` on
`[-L, -L+l] \times [-2L, 0]` and `\beta = R_\theta` on `[L-l, L] \times [-2L, 0]`. -/
def HasSymmetricBC (L l θ : ℝ)
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ x, x 0 ∈ Icc (-L) (-L + l) → x 1 ∈ Icc (-2 * L) 0 → β x = rotMat (-θ)) ∧
    (∀ x, x 0 ∈ Icc (L - l) L → x 1 ∈ Icc (-2 * L) 0 → β x = rotMat θ)

/-- Admissible class `\mathcal{C}_\varepsilon(\Omega)` of pairs `(\beta, S)` satisfying
`\beta \in L^1(\Omega)`, `S \subset \Omega` relatively closed, and `(H1)`--`(H3)`. -/
def IsAdmissible (L l τ lam eps θ : ℝ) (b₁ b₂ : EuclideanSpace ℝ (Fin 2))
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  MemLp β 1 (volume.restrict (crystalDomain L)) ∧
    IsClosed S ∧ S ⊆ crystalDomain L ∧
    IsCurlFreeOff L lam eps β S ∧
    HasQuantizedCirculation L τ lam eps b₁ b₂ β S ∧
    HasSymmetricBC L l θ β

/-- Semi-discrete dislocation energy `\mathcal{F}_\varepsilon(\beta, S)`: elastic energy away from
`B_{\lambda\varepsilon}(S)` plus core energy
`(\tau^2 / \lambda^2) \mathcal{L}^2(B_{\lambda\varepsilon}(S))`. -/
noncomputable def dislocationEnergy (L τ lam eps : ℝ)
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (∫ x in crystalDomain L \ Metric.thickening (lam * eps) S, distSqSO2 (β x)) +
    (τ ^ 2 / lam ^ 2) * volume.real (Metric.thickening (lam * eps) S)

theorem dislocationEnergy_def (L τ lam eps : ℝ)
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    dislocationEnergy L τ lam eps β S =
      (∫ x in crystalDomain L \ Metric.thickening (lam * eps) S, distSqSO2 (β x)) +
        (τ ^ 2 / lam ^ 2) * volume.real (Metric.thickening (lam * eps) S) :=
  rfl

theorem isBravaisGenerators_iff (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    IsBravaisGenerators b₁ b₂ ↔ ‖b₁‖ = 1 ∧ ‖b₂‖ = 1 ∧ LinearIndependent ℝ ![b₁, b₂] :=
  Iff.rfl

theorem mem_bravaisLattice_iff {b₁ b₂ v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ bravaisLattice b₁ b₂ ↔ ∃ z₁ z₂ : ℤ, z₁ • b₁ + z₂ • b₂ = v := by
  unfold bravaisLattice
  rw [Submodule.mem_span_pair]

theorem isCurlFreeOff_iff (L lam eps : ℝ)
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCurlFreeOff L lam eps β S ↔
      MemLp β 2 (volume.restrict (crystalDomain L \ closure (Metric.thickening (lam * eps) S))) ∧
        ∀ (r : Fin 2) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
          ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ interior (crystalDomain L) \ S →
          ∫ x in crystalDomain L,
            (β x r 0 * fderiv ℝ φ x e₂ - β x r 1 * fderiv ℝ φ x e₁) = 0 :=
  Iff.rfl

theorem isSimpleClosedLipschitzCurve_iff (U : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsSimpleClosedLipschitzCurve U γ ↔
      ∃ K : NNReal, LipschitzWith K γ ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Ico 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U :=
  Iff.rfl

theorem hasQuantizedCirculation_iff (L τ lam eps : ℝ) (b₁ b₂ : EuclideanSpace ℝ (Fin 2))
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    HasQuantizedCirculation L τ lam eps b₁ b₂ β S ↔
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        IsSimpleClosedLipschitzCurve
          (crystalDomain L \ closure (Metric.thickening (lam * eps) S)) γ →
        ∃ z₁ z₂ : ℤ,
          (∫ s in (0 : ℝ)..1,
            mkVec
              (β (γ s) 0 0 * deriv γ s 0 + β (γ s) 0 1 * deriv γ s 1)
              (β (γ s) 1 0 * deriv γ s 0 + β (γ s) 1 1 * deriv γ s 1)) =
            (τ * eps) • (z₁ • b₁ + z₂ • b₂) :=
  Iff.rfl

theorem hasSymmetricBC_iff (L l θ : ℝ)
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    HasSymmetricBC L l θ β ↔
      (∀ x, x 0 ∈ Icc (-L) (-L + l) → x 1 ∈ Icc (-2 * L) 0 → β x = rotMat (-θ)) ∧
        (∀ x, x 0 ∈ Icc (L - l) L → x 1 ∈ Icc (-2 * L) 0 → β x = rotMat θ) :=
  Iff.rfl

theorem isAdmissible_iff (L l τ lam eps θ : ℝ) (b₁ b₂ : EuclideanSpace ℝ (Fin 2))
    (β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsAdmissible L l τ lam eps θ b₁ b₂ β S ↔
      MemLp β 1 (volume.restrict (crystalDomain L)) ∧
        IsClosed S ∧ S ⊆ crystalDomain L ∧
        IsCurlFreeOff L lam eps β S ∧
        HasQuantizedCirculation L τ lam eps b₁ b₂ β S ∧
        HasSymmetricBC L l θ β :=
  Iff.rfl

end Papers.arxiv_2604_20287
