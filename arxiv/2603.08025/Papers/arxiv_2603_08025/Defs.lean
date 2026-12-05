module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Mokhtar, Noboru Inoue, Takashi
   Tsuchimochi, "Classically Driven Hybrid Quantum Algorithms with Sequential Givens Rotations
   for Reduced Measurement Cost", arXiv:2603.08025, https://arxiv.org/abs/2603.08025. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Jacobi with Sequential Givens Rotations (`arXiv:2603.08025`)

Core mathematical objects for Benjamin Mokhtar, Noboru Inoue, and Takashi Tsuchimochi,
*"Classically Driven Hybrid Quantum Algorithms with Sequential Givens Rotations for Reduced
Measurement Cost"* (`arXiv:2603.08025`), Sections 2.1–2.7.

## Main definitions

* `matrixElem`, `energy`, `residualAmp`, `residualVec`, `offDiagFrobSq`: matrix elements,
  reference energy, residual vector `|r⟩ = (H - E)|Φ₀⟩` (`eq:residual`), and full off-diagonal
  Frobenius squared norm.
* `effBlock2x2`, `givensPaper`, `givensRot`, `jacobiLowerEig`, `jacobiAngleArctan`,
  `jacobiAngleOpt`: the `2 × 2` effective Hamiltonian (`Matrix M`), Givens rotation matrices
  (`eq:GMG`), lower eigenvalue, and rotation angles (`theta_formula` and complete branch-resolved
  optimal angle).
* `IsTransferGenerator`, `givensUnitary`: Hermitian two-level transfer generators (`eq:10`–`eq:11`)
  and Givens rotation unitaries `exp(i θ μ̂)` (`eq:9`).
* `commutator`, `hermPauliString`, `pauliHamiltonian`: algebraic commutator, Hermitian self-inverse
  Pauli strings built over `Cslib.Quantum.pauliString`, and Pauli-sum Hamiltonians (`H_Pauli`).
* `jwPrefix`, `singleBit`, `jwAnnihilate`, `jwCreate`, `numberOpAt`, `totalNumberOp`, `spinZOp`,
  `fermionExcitation`, `fermionAntiHerm`, `fermionGenerator`: Jordan–Wigner fermionic creation
  and annihilation operators, normal-ordered `n`-body excitation operators (`excitation_term`),
  symmetry operators, and anti-Hermitian fermionic generators (`Fermion exp`).
-/

public section

namespace Papers.arxiv_2603_08025

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-! ### Algebraic commutator and expectation values -/

/-- The algebraic commutator `[A, B] = A * B - B * A`. -/
@[expose] def commutator {R : Type*} [Ring R] (A B : R) : R :=
  A * B - B * A

/-- Matrix element `⟨Φ_μ | H | Φ_ν⟩` in the computational basis of `ι` (equals `H μ ν`). -/
@[expose] def matrixElem {ι : Type*} (H : Matrix ι ι ℂ) (μ ν : ι) : ℂ :=
  H μ ν

/-- Reference expectation energy `E = ⟨Φ₀ | H | Φ₀⟩` (`eq:Hamiltonian_expectation`). -/
@[expose] def energy {ι : Type*} (H : Matrix ι ι ℂ) (φ₀ : ι) : ℂ :=
  H φ₀ φ₀

/-- Residual amplitude `c_μ = ⟨Φ_μ | (H - E) | Φ₀⟩` (`eq:residual`). -/
@[expose] def residualAmp {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) (φ₀ μ : ι) : ℂ :=
  if μ = φ₀ then 0 else H μ φ₀

/-- Residual state vector `|r⟩ = (H - E) |Φ₀⟩` in `EuclideanSpace ℂ ι` (`eq:residual`). -/
noncomputable def residualVec {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) (φ₀ : ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun μ ↦ residualAmp H φ₀ μ)

/-- Squared full off-diagonal Frobenius norm `∑_{μ ≠ ν} ‖H μ ν‖^2` of a matrix. -/
noncomputable def offDiagFrobSq {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : ℝ :=
  ∑ μ : ι, ∑ ν : ι, if μ = ν then 0 else ‖H μ ν‖ ^ 2

/-- Entry formula for `residualVec`. -/
theorem residualVec_apply {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) (φ₀ μ : ι) :
    (residualVec H φ₀).ofLp μ = residualAmp H φ₀ μ := by
  rfl

/-- Characterization of the algebraic commutator `[A, B] = A * B - B * A`. -/
theorem commutator_eq_sub {R : Type*} [Ring R] (A B : R) :
    commutator A B = A * B - B * A :=
  rfl

/-- Characterization of `matrixElem H μ ν` as the `(μ, ν)` matrix entry `H μ ν`. -/
theorem matrixElem_eq_entry {ι : Type*} (H : Matrix ι ι ℂ) (μ ν : ι) :
    matrixElem H μ ν = H μ ν :=
  rfl

/-- Characterization of `energy H φ₀` as the diagonal entry `H φ₀ φ₀`. -/
theorem energy_eq_diag {ι : Type*} (H : Matrix ι ι ℂ) (φ₀ : ι) :
    energy H φ₀ = H φ₀ φ₀ :=
  rfl

/-- The `φ₀`-component of the residual amplitude vanishes (`c_{φ₀} = 0`). -/
@[simp] theorem residualAmp_self {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) (φ₀ : ι) :
    residualAmp H φ₀ φ₀ = 0 := by
  simp [residualAmp]

/-- For `μ ≠ φ₀`, the residual amplitude equals the off-diagonal matrix element `H μ φ₀`. -/
theorem residualAmp_of_ne {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) {φ₀ μ : ι}
    (h : μ ≠ φ₀) : residualAmp H φ₀ μ = H μ φ₀ := by
  simp [residualAmp, h]

/-- `residualVec` equals `(H - E • 1) *ᵥ ket φ₀` coordinatewise (`eq:residual`). -/
theorem residualVec_eq_sub_energy_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (φ₀ : ι) (μ : ι) :
    (residualVec H φ₀).ofLp μ =
      ((H - energy H φ₀ • (1 : Matrix ι ι ℂ)) *ᵥ (ket φ₀).ofLp) μ := by
  rw [residualVec_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single φ₀]
  · simp only [ket_apply, ite_true, mul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, residualAmp, energy]
    by_cases h : μ = φ₀ <;> simp [h]
  · intro ν _ hν
    simp [ket_apply, hν]
  · intro h; exact absurd (Finset.mem_univ φ₀) h

/-- Squared norm of the residual vector equals `∑_{μ ≠ φ₀} ‖H μ φ₀‖^2`. -/
theorem norm_sq_residualVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (φ₀ : ι) :
    ‖residualVec H φ₀‖ ^ 2 = ∑ μ : ι, if μ = φ₀ then 0 else ‖H μ φ₀‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [residualVec_apply, residualAmp]
  split_ifs with h
  · simp
  · rfl

/-- `offDiagFrobSq` is always nonnegative. -/
theorem offDiagFrobSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :
    0 ≤ offDiagFrobSq H := by
  refine Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ ?_
  split_ifs
  · exact le_rfl
  · positivity

/-- Expansion of `offDiagFrobSq` as a double sum over off-diagonal entries. -/
theorem offDiagFrobSq_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :
    offDiagFrobSq H = ∑ μ : ι, ∑ ν : ι, if μ = ν then 0 else ‖H μ ν‖ ^ 2 := by
  rfl

/-! ### Effective 2×2 Hamiltonian block and Givens rotations (`main.tex:282-320`) -/

/-- Effective `2 × 2` Hermitian Hamiltonian block `M = [[E₀, c*], [c, E₁]]` (`Matrix M`). -/
def effBlock2x2 (E₀ E₁ : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (E₀ : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => star c
    | ⟨1, _⟩, ⟨0, _⟩ => c
    | ⟨1, _⟩, ⟨1, _⟩ => (E₁ : ℂ)

/-- Real symmetric `2 × 2` effective Hamiltonian block `[[E₀, c], [c, E₁]]`. -/
def effBlock2x2Real (E₀ E₁ c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => E₀
    | ⟨0, _⟩, ⟨1, _⟩ => c
    | ⟨1, _⟩, ⟨0, _⟩ => c
    | ⟨1, _⟩, ⟨1, _⟩ => E₁

/-- The Givens rotation matrix as printed in `main.tex:297-301`:
`[[cos θ, sin θ], [-sin θ, cos θ]]`. -/
noncomputable def givensPaper (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Real.cos θ
    | ⟨0, _⟩, ⟨1, _⟩ => Real.sin θ
    | ⟨1, _⟩, ⟨0, _⟩ => -Real.sin θ
    | ⟨1, _⟩, ⟨1, _⟩ => Real.cos θ

/-- The active Givens rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]` induced by
`exp(i θ μ̂) = exp(θ Â)` on `span{|Φ₀⟩, |Φ_μ⟩}` when `i μ̂ |Φ₀⟩ = |Φ_μ⟩`. -/
noncomputable def givensRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Real.cos θ
    | ⟨0, _⟩, ⟨1, _⟩ => -Real.sin θ
    | ⟨1, _⟩, ⟨0, _⟩ => Real.sin θ
    | ⟨1, _⟩, ⟨1, _⟩ => Real.cos θ

/-- Lower eigenvalue of the `2 × 2` effective Hamiltonian (`main.tex:313`):
`(E₀ + E₁)/2 - √(((E₀ - E₁)/2)^2 + ‖c‖^2)`. -/
noncomputable def jacobiLowerEig (E₀ E₁ : ℝ) (c : ℂ) : ℝ :=
  (E₀ + E₁) / 2 - Real.sqrt (((E₀ - E₁) / 2) ^ 2 + ‖c‖ ^ 2)

/-- Principal-branch arctangent rotation angle from Eq. (`theta_formula`, `main.tex:318`):
`θ = (1/2) arctan(2 c / (E₀ - E₁))`. -/
noncomputable def jacobiAngleArctan (E₀ E₁ c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.arctan (2 * c / (E₀ - E₁))

/-- Complete branch-resolved optimal Givens rotation angle that always places `jacobiLowerEig`
in the `(0, 0)` entry of `(givensRot θ)ᵀ * effBlock2x2Real E₀ E₁ c * givensRot θ`. -/
noncomputable def jacobiAngleOpt (E₀ E₁ c : ℝ) : ℝ :=
  if E₀ < E₁ then
    jacobiAngleArctan E₀ E₁ c
  else if E₁ < E₀ then
    jacobiAngleArctan E₀ E₁ c + Real.pi / 2
  else if 0 ≤ c then
    -(Real.pi / 4)
  else
    Real.pi / 4

/-- `effBlock2x2` is Hermitian for all real diagonal energies `E₀, E₁` and complex coupling `c`. -/
theorem effBlock2x2_isHermitian (E₀ E₁ : ℝ) (c : ℂ) :
    (effBlock2x2 E₀ E₁ c).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [effBlock2x2, Matrix.conjTranspose_apply, Complex.conj_ofReal]

/-- `givensPaper θ` is the transpose of `givensRot θ`. -/
theorem givensPaper_eq_transpose_givensRot (θ : ℝ) :
    givensPaper θ = (givensRot θ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [givensPaper, givensRot]

/-- `givensRot θ` is orthogonal: `(givensRot θ)ᵀ * givensRot θ = 1`. -/
theorem givensRot_transpose_mul_self (θ : ℝ) :
    (givensRot θ)ᵀ * givensRot θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, givensRot,
      Matrix.of_apply, Matrix.one_apply, ite_true, ite_false, Fin.mk.injEq,
      Nat.zero_ne_one, Nat.one_ne_zero]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

/-- `givensRot θ` is orthogonal on the right: `givensRot θ * (givensRot θ)ᵀ = 1`. -/
theorem givensRot_mul_transpose_self (θ : ℝ) :
    givensRot θ * (givensRot θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, givensRot,
      Matrix.of_apply, Matrix.one_apply, ite_true, ite_false, Fin.mk.injEq,
      Nat.zero_ne_one, Nat.one_ne_zero]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

/-- Entry `(0, 0)` of `effBlock2x2`. -/
@[simp] theorem effBlock2x2_00 (E₀ E₁ : ℝ) (c : ℂ) : effBlock2x2 E₀ E₁ c 0 0 = (E₀ : ℂ) := by rfl

/-- Entry `(0, 1)` of `effBlock2x2`. -/
@[simp] theorem effBlock2x2_01 (E₀ E₁ : ℝ) (c : ℂ) : effBlock2x2 E₀ E₁ c 0 1 = star c := by rfl

/-- Entry `(1, 0)` of `effBlock2x2`. -/
@[simp] theorem effBlock2x2_10 (E₀ E₁ : ℝ) (c : ℂ) : effBlock2x2 E₀ E₁ c 1 0 = c := by rfl

/-- Entry `(1, 1)` of `effBlock2x2`. -/
@[simp] theorem effBlock2x2_11 (E₀ E₁ : ℝ) (c : ℂ) : effBlock2x2 E₀ E₁ c 1 1 = (E₁ : ℂ) := by rfl

/-- Entry equations for `effBlock2x2Real`. -/
@[simp] theorem effBlock2x2Real_00 (E₀ E₁ c : ℝ) : effBlock2x2Real E₀ E₁ c 0 0 = E₀ := by rfl

/-- Entry `(0, 1)` of `effBlock2x2Real`. -/
@[simp] theorem effBlock2x2Real_01 (E₀ E₁ c : ℝ) : effBlock2x2Real E₀ E₁ c 0 1 = c := by rfl

/-- Entry `(1, 0)` of `effBlock2x2Real`. -/
@[simp] theorem effBlock2x2Real_10 (E₀ E₁ c : ℝ) : effBlock2x2Real E₀ E₁ c 1 0 = c := by rfl

/-- Entry `(1, 1)` of `effBlock2x2Real`. -/
@[simp] theorem effBlock2x2Real_11 (E₀ E₁ c : ℝ) : effBlock2x2Real E₀ E₁ c 1 1 = E₁ := by rfl

/-- Entry `(0, 0)` of `givensRot`. -/
@[simp] theorem givensRot_00 (θ : ℝ) : givensRot θ 0 0 = Real.cos θ := by rfl

/-- Entry `(0, 1)` of `givensRot`. -/
@[simp] theorem givensRot_01 (θ : ℝ) : givensRot θ 0 1 = -Real.sin θ := by rfl

/-- Entry `(1, 0)` of `givensRot`. -/
@[simp] theorem givensRot_10 (θ : ℝ) : givensRot θ 1 0 = Real.sin θ := by rfl

/-- Entry `(1, 1)` of `givensRot`. -/
@[simp] theorem givensRot_11 (θ : ℝ) : givensRot θ 1 1 = Real.cos θ := by rfl

/-- Entry `(0, 0)` of `givensPaper`. -/
@[simp] theorem givensPaper_00 (θ : ℝ) : givensPaper θ 0 0 = Real.cos θ := by rfl

/-- Entry `(0, 1)` of `givensPaper`. -/
@[simp] theorem givensPaper_01 (θ : ℝ) : givensPaper θ 0 1 = Real.sin θ := by rfl

/-- Entry `(1, 0)` of `givensPaper`. -/
@[simp] theorem givensPaper_10 (θ : ℝ) : givensPaper θ 1 0 = -Real.sin θ := by rfl

/-- Entry `(1, 1)` of `givensPaper`. -/
@[simp] theorem givensPaper_11 (θ : ℝ) : givensPaper θ 1 1 = Real.cos θ := by rfl

/-- Closed-form expression for `jacobiLowerEig`. -/
theorem jacobiLowerEig_eq (E₀ E₁ : ℝ) (c : ℂ) :
    jacobiLowerEig E₀ E₁ c = (E₀ + E₁) / 2 - Real.sqrt (((E₀ - E₁) / 2) ^ 2 + ‖c‖ ^ 2) := by
  rfl

/-- Closed-form expression for `jacobiAngleArctan`. -/
theorem jacobiAngleArctan_eq (E₀ E₁ c : ℝ) :
    jacobiAngleArctan E₀ E₁ c = (1 / 2 : ℝ) * Real.arctan (2 * c / (E₀ - E₁)) := by
  rfl

/-- When `E₀ < E₁`, `jacobiAngleOpt` agrees with `jacobiAngleArctan`. -/
theorem jacobiAngleOpt_of_lt {E₀ E₁ : ℝ} (h : E₀ < E₁) (c : ℝ) :
    jacobiAngleOpt E₀ E₁ c = jacobiAngleArctan E₀ E₁ c := by
  simp [jacobiAngleOpt, h]

/-- When `E₁ < E₀`, `jacobiAngleOpt` shifts `jacobiAngleArctan` by `π / 2`. -/
theorem jacobiAngleOpt_of_gt {E₀ E₁ : ℝ} (h : E₁ < E₀) (c : ℝ) :
    jacobiAngleOpt E₀ E₁ c = jacobiAngleArctan E₀ E₁ c + Real.pi / 2 := by
  have hnot : ¬ E₀ < E₁ := not_lt_of_gt h
  simp [jacobiAngleOpt, hnot, h]

/-- When `E₀ = E₁` and `0 ≤ c`, `jacobiAngleOpt` is `-π / 4`. -/
theorem jacobiAngleOpt_of_eq_nonneg {E : ℝ} {c : ℝ} (hc : 0 ≤ c) :
    jacobiAngleOpt E E c = -(Real.pi / 4) := by
  simp [jacobiAngleOpt, hc]

/-- When `E₀ = E₁` and `c < 0`, `jacobiAngleOpt` is `π / 4`. -/
theorem jacobiAngleOpt_of_eq_neg {E : ℝ} {c : ℝ} (hc : c < 0) :
    jacobiAngleOpt E E c = Real.pi / 4 := by
  have hnot : ¬ 0 ≤ c := not_le_of_gt hc
  simp [jacobiAngleOpt, hnot]

/-- Two-dimensional Givens rotation embedded in an ambient finite basis `ι` acting on the
distinct basis states `φ₀ ≠ φ₁` (and fixing all other basis states). -/
noncomputable def embeddedGivens {ι : Type*} [DecidableEq ι] (φ₀ φ₁ : ι) (θ : ℝ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j ↦
    if i = φ₀ ∧ j = φ₀ then (Real.cos θ : ℂ)
    else if i = φ₀ ∧ j = φ₁ then -(Real.sin θ : ℂ)
    else if i = φ₁ ∧ j = φ₀ then (Real.sin θ : ℂ)
    else if i = φ₁ ∧ j = φ₁ then (Real.cos θ : ℂ)
    else if i = j then 1
    else 0

/-- Entry evaluation of `embeddedGivens`. -/
theorem embeddedGivens_apply {ι : Type*} [DecidableEq ι] (φ₀ φ₁ : ι) (θ : ℝ) (i j : ι) :
    embeddedGivens φ₀ φ₁ θ i j =
      if i = φ₀ ∧ j = φ₀ then (Real.cos θ : ℂ)
      else if i = φ₀ ∧ j = φ₁ then -(Real.sin θ : ℂ)
      else if i = φ₁ ∧ j = φ₀ then (Real.sin θ : ℂ)
      else if i = φ₁ ∧ j = φ₁ then (Real.cos θ : ℂ)
      else if i = j then 1
      else 0 := by
  rfl

/-! ### Hermitian two-level transfer generators (`eq:9`–`eq:11`) -/

/-- A Hermitian operator `μ` is a real-rotation transfer generator between distinct basis states
`φ₀` and `φ₁` (`eq:10`–`eq:11` with phase `-i`, matching both the fermionic generator `-i(E - E†)`
in Eq. (`Fermion exp`) and the single-`Y` Pauli generator in Section 2.2) if `μ` is Hermitian,
`i μ |φ₀⟩ = |φ₁⟩`, `i μ |φ₁⟩ = -|φ₀⟩`, and `μ` preserves the `2`-dimensional subspace
`span{|φ₀⟩, |φ₁⟩}`. -/
structure IsTransferGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Matrix ι ι ℂ) (φ₀ φ₁ : ι) : Prop where
  /-- Distinct basis states. -/
  ne : φ₀ ≠ φ₁
  /-- The generator is Hermitian (`μ† = μ`). -/
  isHermitian : μ.IsHermitian
  /-- Action on the reference state: `i μ |φ₀⟩ = |φ₁⟩` (equivalently `μ |φ₀⟩ = -i |φ₁⟩`). -/
  mulVec_ref : (Complex.I • μ) *ᵥ (ket φ₀).ofLp = (ket φ₁).ofLp
  /-- Action on the target state: `i μ |φ₁⟩ = -|φ₀⟩` (equivalently `μ |φ₁⟩ = i |φ₀⟩`). -/
  mulVec_target : (Complex.I • μ) *ᵥ (ket φ₁).ofLp = -((ket φ₀).ofLp)

/-- The Givens rotation unitary `u(θ) = exp(i θ μ)` (`eq:9`). -/
noncomputable def givensUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • μ)

/-- Exponential formula for `givensUnitary`. -/
theorem givensUnitary_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Matrix ι ι ℂ) (θ : ℝ) :
    givensUnitary μ θ = NormedSpace.exp ((Complex.I * (θ : ℂ)) • μ) := by
  rfl

/-! ### Hermitian Pauli strings and Pauli-sum Hamiltonians (`main.tex:331-355`) -/

/-- Number of qubit sites where both `a` and `b` are `true` (i.e., `Y` sites). -/
def pauliYCount {ι : Type*} [Fintype ι] (a b : ι → Bool) : ℕ :=
  (Finset.univ.filter fun j : ι ↦ a j = true ∧ b j = true).card

/-- Formula for `pauliYCount`. -/
theorem pauliYCount_eq_card {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    pauliYCount a b = (Finset.univ.filter fun j : ι ↦ a j = true ∧ b j = true).card := by
  rfl

/-- Hermitian self-inverse Pauli string `P(a, b) = i^{#(a ∧ b)} X^a Z^b` built over
`Cslib.Quantum.pauliString a b` (`main.tex:336`). -/
noncomputable def hermPauliString {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  (Complex.I ^ pauliYCount a b) • pauliString a b

/-- Formula expressing `hermPauliString` via `Cslib.Quantum.pauliString`. -/
theorem hermPauliString_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) :
    hermPauliString a b = (Complex.I ^ pauliYCount a b) • pauliString a b := by
  rfl

/-- Pauli-sum Hamiltonian `H = ∑ i, h i • P_i` (`H_Pauli`, `main.tex:332`). -/
noncomputable def pauliHamiltonian {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (h : κ → ℂ) (a b : κ → ι → Bool) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  ∑ k : κ, h k • hermPauliString (a k) (b k)

/-- Sum formula for `pauliHamiltonian`. -/
theorem pauliHamiltonian_eq_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (h : κ → ℂ) (a b : κ → ι → Bool) :
    pauliHamiltonian h a b = ∑ k : κ, h k • hermPauliString (a k) (b k) := by
  rfl

/-! ### Jordan–Wigner fermionic operators (`main.tex:194-200`, `329`, `361-411`) -/

/-- Prefix mask `j ↦ (j < p)` for the Jordan–Wigner parity string `Z_{< p}`. -/
def jwPrefix {n : ℕ} (p : Fin n) : Fin n → Bool :=
  fun j ↦ decide (j < p)

/-- Evaluation of `jwPrefix`. -/
@[simp] theorem jwPrefix_apply {n : ℕ} (p j : Fin n) :
    jwPrefix p j = decide (j < p) := by
  rfl

/-- Single-site bit mask `j ↦ (j = p)`. -/
def singleBit {n : ℕ} (p : Fin n) : Fin n → Bool :=
  fun j ↦ decide (j = p)

/-- Evaluation of `singleBit`. -/
@[simp] theorem singleBit_apply {n : ℕ} (p j : Fin n) :
    singleBit p j = decide (j = p) := by
  rfl

/-- Jordan–Wigner fermionic annihilation operator `a_p = ½ (X_p + i Y_p) Z_{< p}` acting on the
`n`-qubit Fock space `(Fin n → Bool) → ℂ`. -/
noncomputable def jwAnnihilate {n : ℕ} (p : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y z ↦
    if z p = true ∧ y = z + singleBit p then
      (signVal (jwPrefix p ⬝ᵥ z) : ℂ)
    else 0

/-- Entry formula for `jwAnnihilate`. -/
theorem jwAnnihilate_apply {n : ℕ} (p : Fin n) (y z : Fin n → Bool) :
    jwAnnihilate p y z =
      if z p = true ∧ y = z + singleBit p then
        (signVal (jwPrefix p ⬝ᵥ z) : ℂ)
      else 0 := by
  rfl

/-- Jordan–Wigner fermionic creation operator `a_p† = (a_p)ᴴ`. -/
noncomputable def jwCreate {n : ℕ} (p : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (jwAnnihilate p)ᴴ

/-- Adjoint identity `jwCreate p = (jwAnnihilate p)ᴴ`. -/
theorem jwCreate_eq_conjTranspose {n : ℕ} (p : Fin n) :
    jwCreate p = (jwAnnihilate p)ᴴ := by
  rfl

/-- Mode occupation number operator `n_p = a_p† a_p`. -/
noncomputable def numberOpAt {n : ℕ} (p : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  jwCreate p * jwAnnihilate p

/-- Product formula for `numberOpAt`. -/
theorem numberOpAt_eq_mul {n : ℕ} (p : Fin n) :
    numberOpAt p = jwCreate p * jwAnnihilate p := by
  rfl

/-- Total particle-number operator `N̂ = ∑_p a_p† a_p`. -/
noncomputable def totalNumberOp (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ p : Fin n, numberOpAt p

/-- Sum formula for `totalNumberOp`. -/
theorem totalNumberOp_eq_sum (n : ℕ) :
    totalNumberOp n = ∑ p : Fin n, numberOpAt p := by
  rfl

/-- Spin projection operator `Ŝ_z = ½ ∑_p s(p) a_p† a_p`, where `s : Fin n → Bool` marks spin-up
(`false ↦ +1`) vs spin-down (`true ↦ -1`) spin-orbitals. -/
noncomputable def spinZOp {n : ℕ} (spin : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • ∑ p : Fin n, (signVal (spin p) : ℂ) • numberOpAt p

/-- Sum formula for `spinZOp`. -/
theorem spinZOp_eq_sum {n : ℕ} (spin : Fin n → Bool) :
    spinZOp spin = (1 / 2 : ℂ) • ∑ p : Fin n, (signVal (spin p) : ℂ) • numberOpAt p := by
  rfl

/-- Product of creation operators `a_{p₁}† ⋯ a_{p_k}†` for a list of orbital indices. -/
noncomputable def createProd {n : ℕ} : List (Fin n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | p :: ps => jwCreate p * createProd ps

/-- `createProd` on the empty list is `1`. -/
@[simp] theorem createProd_nil {n : ℕ} :
    createProd ([] : List (Fin n)) = 1 := by
  rfl

/-- `createProd` on `p :: ps`. -/
@[simp] theorem createProd_cons {n : ℕ} (p : Fin n) (ps : List (Fin n)) :
    createProd (p :: ps) = jwCreate p * createProd ps := by
  rfl

/-- Product of annihilation operators `a_{q_k} ⋯ a_{q₁}` (reverse order matching
`excitation_term`, `main.tex:198`). -/
noncomputable def annihilateProd {n : ℕ} : List (Fin n) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | q :: qs => annihilateProd qs * jwAnnihilate q

/-- `annihilateProd` on the empty list is `1`. -/
@[simp] theorem annihilateProd_nil {n : ℕ} :
    annihilateProd ([] : List (Fin n)) = 1 := by
  rfl

/-- `annihilateProd` on `q :: qs`. -/
@[simp] theorem annihilateProd_cons {n : ℕ} (q : Fin n) (qs : List (Fin n)) :
    annihilateProd (q :: qs) = annihilateProd qs * jwAnnihilate q := by
  rfl

/-- Normal-ordered excitation operator
`Ê^{p₁⋯p_k}_{q₁⋯q_k} = a_{p₁}† ⋯ a_{p_k}† a_{q_k} ⋯ a_{q₁}` (`excitation_term`, `main.tex:198`). -/
noncomputable def fermionExcitation {n : ℕ} (ps qs : List (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  createProd ps * annihilateProd qs

/-- Factorization of `fermionExcitation` into `createProd` and `annihilateProd`. -/
theorem fermionExcitation_eq_mul {n : ℕ} (ps qs : List (Fin n)) :
    fermionExcitation ps qs = createProd ps * annihilateProd qs := by
  rfl

/-- Anti-Hermitian fermionic excitation/de-excitation operator `Â = Ê - Ê†` (`main.tex:363`). -/
noncomputable def fermionAntiHerm {n : ℕ} (ps qs : List (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fermionExcitation ps qs - (fermionExcitation ps qs)ᴴ

/-- Difference formula for `fermionAntiHerm`. -/
theorem fermionAntiHerm_eq_sub {n : ℕ} (ps qs : List (Fin n)) :
    fermionAntiHerm ps qs = fermionExcitation ps qs - (fermionExcitation ps qs)ᴴ := by
  rfl

/-- Hermitian fermionic generator `μ̂ = -i Â = -i (Ê - Ê†)` (`Fermion exp`, `main.tex:363`). -/
noncomputable def fermionGenerator {n : ℕ} (ps qs : List (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-Complex.I) • fermionAntiHerm ps qs

/-- Scalar-multiple formula for `fermionGenerator`. -/
theorem fermionGenerator_eq_smul {n : ℕ} (ps qs : List (Fin n)) :
    fermionGenerator ps qs = (-Complex.I) • fermionAntiHerm ps qs := by
  rfl

/-- Occupation count (Hamming weight / particle number) of a Slater determinant bitstring. -/
def occupationCount {n : ℕ} (z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n ↦ z p = true).card

/-- Formula for `occupationCount`. -/
theorem occupationCount_eq_card {n : ℕ} (z : Fin n → Bool) :
    occupationCount z = (Finset.univ.filter fun p : Fin n ↦ z p = true).card := by
  rfl

end Papers.arxiv_2603_08025
