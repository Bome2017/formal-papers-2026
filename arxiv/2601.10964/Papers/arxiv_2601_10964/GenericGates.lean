module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. C. Papadopoulos, Ramin
   Ayanzadeh, "Stabilizer Code-Generic Universal Fault-Tolerant Quantum Computation",
   arXiv:2601.10964, https://arxiv.org/abs/2601.10964. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2601_10964.IntermediateCode

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilizer Code-Generic Universal Fault-Tolerant Gate Protocols (Clifford + `T`)

This module formalizes the ancilla-mediated universal gate-set architecture of Papadopoulos and
Ayanzadeh (`arXiv:2601.10964`, `main.tex:28-31, 86-96, 114-121, 133`). Using only the pieceable
transversal controlled-flip primitive from `GSCH` / `GSC` ancillas (`PieceableControlledFlip.lean`),
ancilla `|+⟩` / `|0⟩` preparation, ancilla `X`-basis measurement, and logical Pauli corrections
(without ever measuring or altering data codes), we obtain exact entanglement-preserving
implementations for arbitrary finite reference registers `ρ`:

1. **1-Bit `GSCH` Hadamard Teleportation (`hadamardTeleport`)**: implements logical `H` between
   two `GSCH` ancillas using only `CZ`, `|+⟩` prep, `X`-measurement, and `X^m`.
2. **Stabilizer-Generic Controlled-Flip (`CX` and `CZ`)** between arbitrary heterogeneous codes
   `D₁, D₂` (`genericControlledFlipBlueprint_correct` and `genericControlledFlipMediated_correct`).
3. **Stabilizer-Generic Hadamard (`H`)** on any stabilizer code `D`
   (`genericHadamardBlueprint_correct` and `genericHadamardMediated_correct`).
4. **Stabilizer-Generic `R_z(θ)`, `S`, and `T` Gates** (`genericRzMeasurement_correct`,
   `genericRzUnitary_correct`, `genericS_correct`, `genericT_correct`) via a helper code `C_T`
   supporting logical `R_z(θ)` / `T` (`main.tex:86, 95`), matching `Cslib.Quantum.Gate.phaseT`
   and completing universal Clifford + `T` fault-tolerant quantum computation across arbitrary
   heterogeneous stabilizer codes.

## Main definitions

* `Papers.arxiv_2601_10964.hadamardUnitary`, `Papers.arxiv_2601_10964.pauliXUnitary`,
  `Papers.arxiv_2601_10964.pauliZUnitary`, `Papers.arxiv_2601_10964.cnotUnitary`:
  bundled Clifford unitaries from `CslibFrontier`.
* `Papers.arxiv_2601_10964.rzUnitary`, `Papers.arxiv_2601_10964.phaseSUnitary`,
  `Papers.arxiv_2601_10964.phaseTUnitary`: diagonal `Z`-rotation `diag(1, e^{i θ})` and its
  `S` (`π / 2`) and `T` (`π / 4`) specializations.
* `Papers.arxiv_2601_10964.ctrlOpUnitary`: unified logical `CZ` (`false`) / `CX` (`true`) gate.
* `Papers.arxiv_2601_10964.hadamardTeleportState`: pre-measurement state of 1-bit `GSCH`
  Hadamard teleportation.
* `Papers.arxiv_2601_10964.genericControlledFlipBlueprintState`,
  `Papers.arxiv_2601_10964.genericControlledFlipStage2State`: logical and `GSCH`-mediated
  heterogeneous `CX` / `CZ` protocol states.
* `Papers.arxiv_2601_10964.genericHadamardBlueprintState`,
  `Papers.arxiv_2601_10964.genericHadamardStage3State`: logical and `GSCH`-mediated
  stabilizer-generic Hadamard protocol states.
* `Papers.arxiv_2601_10964.genericRzMeasureState`,
  `Papers.arxiv_2601_10964.genericRzUnitaryState`: measurement-based and unitary-uncompute
  `R_z(θ)` / `T` protocol states.

## Main results

* `Papers.arxiv_2601_10964.phaseTUnitary_eq_gatePhaseT`,
  `Papers.arxiv_2601_10964.phaseTUnitary_sq`,
  `Papers.arxiv_2601_10964.phaseSUnitary_sq`: exact agreement with `Cslib.Quantum.Gate.phaseT`
  and Clifford/phase group relations.
* `Papers.arxiv_2601_10964.hadamardTeleport_correct`: exact uniformity and fidelity of 1-bit
  `GSCH` Hadamard teleportation.
* `Papers.arxiv_2601_10964.genericControlledFlipBlueprint_correct`,
  `Papers.arxiv_2601_10964.genericControlledFlipMediated_correct`: exact stabilizer-generic
  `CX` and `CZ` across arbitrary heterogeneous codes.
* `Papers.arxiv_2601_10964.genericHadamardBlueprint_correct`,
  `Papers.arxiv_2601_10964.genericHadamardMediated_correct`: exact stabilizer-generic Hadamard.
* `Papers.arxiv_2601_10964.genericRzMeasurement_correct`,
  `Papers.arxiv_2601_10964.genericRzUnitary_correct`,
  `Papers.arxiv_2601_10964.genericS_correct`,
  `Papers.arxiv_2601_10964.genericT_correct`: exact stabilizer-generic `R_z(θ)`, `S`, and `T`.
* `Papers.arxiv_2601_10964.physical_mediated_primitives_exist`: physical pieceable transversal
  realization of every entangling step on arbitrary `EncodedQubit`s with sufficient `GSCH` width.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10964

open Complex Finset Matrix
open InformationTheory.Coding
open Cslib.Quantum
open scoped BigOperators

/-! ### 1. Logical single-qubit and two-qubit gate primitives -/

section GatePrimitives

/-- Bundled logical Hadamard unitary on `Bool`. -/
def hadamardUnitary : Matrix.unitaryGroup Bool ℂ :=
  ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩

/-- Bundled logical Pauli-`X` unitary on `Bool`. -/
def pauliXUnitary : Matrix.unitaryGroup Bool ℂ :=
  ⟨pauliX, pauliX_mem_unitaryGroup⟩

/-- Bundled logical Pauli-`Z` unitary on `Bool`. -/
def pauliZUnitary : Matrix.unitaryGroup Bool ℂ :=
  ⟨pauliZ, pauliZ_mem_unitaryGroup⟩

/-- Bundled logical `CNOT` unitary (`|a, b⟩ ↦ |a, b ⊕ a⟩`) on `Bool × Bool`. -/
def cnotUnitary : Matrix.unitaryGroup (Bool × Bool) ℂ :=
  ⟨Gate.cnotMatrix, Gate.cnotMatrix_mem_unitaryGroup⟩

/-- Conditional Pauli/unitary correction `U^m` (`1` when `m = false`, `U` when `m = true`). -/
def pauliPow {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℂ) (m : Bool) : Matrix.unitaryGroup κ ℂ :=
  if m then U else 1

@[simp] theorem pauliPow_false {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℂ) : pauliPow U false = 1 := by
  rfl

@[simp] theorem pauliPow_true {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup κ ℂ) : pauliPow U true = U := by
  rfl

theorem pauliPow_pauliX_mulVec (m : Bool) (v : Bool → ℂ) (b : Bool) :
    ((pauliPow pauliXUnitary m : Matrix Bool Bool ℂ) *ᵥ v) b = v (b ^^ m) := by
  cases m <;> cases b <;> simp [pauliXUnitary]

theorem pauliPow_pauliZ_mulVec (m : Bool) (v : Bool → ℂ) (b : Bool) :
    ((pauliPow pauliZUnitary m : Matrix Bool Bool ℂ) *ᵥ v) b =
      (if m && b then -1 else 1) * v b := by
  cases m <;> cases b <;> simp [pauliZUnitary]

theorem hadamardUnitary_mulVec (v : Bool → ℂ) (b : Bool) :
    ((hadamardUnitary : Matrix Bool Bool ℂ) *ᵥ v) b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (v false + (if b then -1 else 1) * v true) := by
  exact Gate.hadamardMatrix_mulVec v b

theorem hadamardUnitary_mul_self : hadamardUnitary * hadamardUnitary = 1 := by
  apply Subtype.ext
  have h := Matrix.mem_unitaryGroup_iff.mp Gate.hadamardMatrix_mem_unitaryGroup
  rw [Gate.star_hadamardMatrix] at h
  exact h

/-- Logical `|+⟩ = H |0⟩` state on `Bool`. -/
def ketPlus : EuclideanSpace ℂ Bool :=
  unitaryEquiv hadamardUnitary (ket false)

theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [ketPlus, LinearIsometryEquiv.norm_map, norm_ket]

theorem ketPlus_apply (b : Bool) :
    ketPlus.ofLp b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [ketPlus, unitaryEquiv_apply, hadamardUnitary_mulVec]
  cases b <;> simp

/-- Diagonal logical `Z`-rotation unitary `R_z(θ) = diag(1, e^{i θ})` (up to global phase
`e^{-i θ / 2}` equivalent to `exp(-i θ Z / 2)`). -/
def rzUnitary (θ : ℝ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal fun b : Bool ↦ if b then Complex.exp (Complex.I * θ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab
        cases a
        · simp
        · simp only [↓reduceIte, star_def, ← Complex.exp_conj, ← Complex.exp_add]
          have h0 : (starRingEnd ℂ) (Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ) = 0 := by
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
            ring
          rw [h0, Complex.exp_zero]
      · simp [hab]
    · intro c _ hc; simp [hc]
    · intro h; exact (h (mem_univ _)).elim⟩

theorem rzUnitary_mulVec (θ : ℝ) (v : Bool → ℂ) (b : Bool) :
    ((rzUnitary θ : Matrix Bool Bool ℂ) *ᵥ v) b =
      (if b then Complex.exp (Complex.I * θ) else 1) * v b := by
  simp [rzUnitary, Matrix.mulVec_diagonal]

theorem rzUnitary_mul (θ φ : ℝ) : rzUnitary θ * rzUnitary φ = rzUnitary (θ + φ) := by
  apply Subtype.ext
  ext a b
  simp only [Submonoid.coe_mul, rzUnitary, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    cases a
    · simp
    · simp only [↓reduceIte, ← Complex.exp_add, Complex.ofReal_add]
      congr 1; ring
  · simp [hab]

/-- Logical phase gate `S = R_z(π / 2) = diag(1, i)`. -/
def phaseSUnitary : Matrix.unitaryGroup Bool ℂ :=
  rzUnitary (Real.pi / 2)

theorem phaseSUnitary_mulVec (v : Bool → ℂ) (b : Bool) :
    ((phaseSUnitary : Matrix Bool Bool ℂ) *ᵥ v) b =
      (if b then Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) else 1) * v b :=
  rzUnitary_mulVec (Real.pi / 2) v b

/-- Logical `T` (`π / 8`) gate `T = R_z(π / 4) = diag(1, e^{i π / 4})`. -/
def phaseTUnitary : Matrix.unitaryGroup Bool ℂ :=
  rzUnitary (Real.pi / 4)

theorem phaseTUnitary_mulVec (v : Bool → ℂ) (b : Bool) :
    ((phaseTUnitary : Matrix Bool Bool ℂ) *ᵥ v) b =
      (if b then Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) * v b :=
  rzUnitary_mulVec (Real.pi / 4) v b

/-- Exact agreement between `phaseTUnitary` and upstream `Cslib.Quantum.Gate.phaseT` via
`Equiv.funUnique (Fin 1) Bool`. -/
theorem phaseTUnitary_eq_gatePhaseT :
    (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (phaseTUnitary : Matrix Bool Bool ℂ).submatrix
        (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) := by
  ext y x
  simp only [Gate.phaseT_apply, Matrix.submatrix_apply, Equiv.funUnique_apply, Fin.default_eq_zero,
    phaseTUnitary, rzUnitary, Matrix.diagonal_apply]
  by_cases h : y 0 = x 0
  · rw [ite_eq_left h, ite_eq_left h, h]
    push_cast
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem phaseTUnitary_sq : phaseTUnitary * phaseTUnitary = phaseSUnitary := by
  rw [phaseTUnitary, phaseSUnitary, rzUnitary_mul]
  congr 1; ring

theorem rzUnitary_pi : rzUnitary Real.pi = pauliZUnitary := by
  apply Subtype.ext
  ext a b
  simp only [rzUnitary, pauliZUnitary, pauliZ_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    cases a
    · simp
    · simp [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  · simp [hab]

theorem phaseSUnitary_sq : phaseSUnitary * phaseSUnitary = pauliZUnitary := by
  rw [phaseSUnitary, rzUnitary_mul, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring,
    rzUnitary_pi]

/-- Unified two-qubit controlled-Pauli gate: `CZ` when `isX = false`, `CX` (`CNOT`) when
`isX = true`. -/
def ctrlOpUnitary (isX : Bool) : Matrix.unitaryGroup (Bool × Bool) ℂ :=
  if isX then cnotUnitary else czUnitary

theorem ctrlOpUnitary_false : ctrlOpUnitary false = czUnitary := by rfl

theorem ctrlOpUnitary_true : ctrlOpUnitary true = cnotUnitary := by rfl

theorem ctrlOpUnitary_mulVec (isX : Bool) (v : Bool × Bool → ℂ) (a b : Bool) :
    ((ctrlOpUnitary isX : Matrix (Bool × Bool) (Bool × Bool) ℂ) *ᵥ v) (a, b) =
      if isX then v (a, b ^^ a) else (if a && b then -1 else 1) * v (a, b) := by
  cases isX
  · simp [ctrlOpUnitary, czUnitary_mulVec]
  · simp [ctrlOpUnitary, cnotUnitary, Gate.cnotMatrix_mulVec]

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt_two_norm :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ = (Real.sqrt 2)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]

private lemma inv_sqrt_two_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]

private lemma piLpCongrLeft_ofLp {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (v : EuclideanSpace ℂ α) (b : β) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e v).ofLp b = v.ofLp (e.symm b) := by
  simp [LinearIsometryEquiv.piLpCongrLeft_apply]

/-- General uniform-outcome and post-measurement recovery lemma for single-qubit measurement
circuits (`p(m) = 1 / 2` for each `m : Bool`). -/
private lemma uniform_bool_and_postMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Φ : EuclideanSpace ℂ (Bool × κ)) (target : EuclideanSpace ℂ κ)
    (corr : Bool → Matrix.unitaryGroup κ ℂ)
    (hΦnorm : ‖Φ‖ = ‖target‖) (htarget : ‖target‖ = 1)
    (hcond : ∀ m : Bool,
      unitaryEquiv (corr m) (condState m Φ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • target) :
    (measure Φ (hΦnorm.trans htarget)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype Bool ∧
      ∀ m : Bool, unitaryEquiv (corr m) (postMeasure m Φ) = target := by
  have hnorm_cond : ∀ m : Bool, ‖condState m Φ‖ = (Real.sqrt 2)⁻¹ := fun m ↦ by
    rw [← LinearIsometryEquiv.norm_map (unitaryEquiv (corr m)), hcond m, norm_smul,
      inv_sqrt_two_norm, htarget, mul_one]
  refine ⟨?_, ?_⟩
  · ext m
    rw [measure_map_fst_apply Φ (hΦnorm.trans htarget), hnorm_cond m, inv_sqrt_two_sq,
      ENNReal.ofReal_inv_of_pos (by norm_num), Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool]
    norm_num
  · intro m
    rw [postMeasure_def, LinearIsometryEquiv.map_smul, hcond m, hnorm_cond m, smul_smul,
      inv_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
      Complex.ofReal_one, one_smul]

end GatePrimitives

/-! ### 2. 1-Bit `GSCH` Hadamard Teleportation (`A₁ → A₂`) -/

section HadamardTeleport

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

private def swapA1A2Equiv (ρ : Type*) :
    (ρ × Bool) × Bool ≃ (Bool × Bool) × ρ where
  toFun := fun ⟨⟨r, a₁⟩, a₂⟩ ↦ ((a₁, a₂), r)
  invFun := fun ⟨⟨a₁, a₂⟩, r⟩ ↦ ((r, a₁), a₂)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private def splitA1Equiv (ρ : Type*) :
    (Bool × Bool) × ρ ≃ Bool × (ρ × Bool) where
  toFun := fun ⟨⟨a₁, a₂⟩, r⟩ ↦ (a₁, (r, a₂))
  invFun := fun ⟨a₁, ⟨r, a₂⟩⟩ ↦ ((a₁, a₂), r)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

/-- Pre-measurement state of **1-bit `GSCH` Hadamard teleportation**: starting from an arbitrary
entangled state `Ψ` on `(R, A₁)` tensored with `|+⟩` on `A₂`, apply `CZ` between `A₁` and `A₂`,
and rotate `A₁` by `H` to measure `A₁` in the `X`-basis. Output is grouped as `(A₁, (R, A₂))`. -/
def hadamardTeleportState (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    EuclideanSpace ℂ (Bool × (ρ × Bool)) :=
  let init := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapA1A2Equiv ρ) (prodState Ψ ketPlus)
  let afterCZ := unitaryEquiv (onFirst czUnitary) init
  let regrouped := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitA1Equiv ρ) afterCZ
  unitaryEquiv (onFirst hadamardUnitary) regrouped

theorem norm_hadamardTeleportState (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    ‖hadamardTeleportState Ψ‖ = ‖Ψ‖ := by
  simp only [hadamardTeleportState, LinearIsometryEquiv.norm_map, norm_prodState, norm_ketPlus,
    mul_one]

theorem hadamardTeleportState_apply (Ψ : EuclideanSpace ℂ (ρ × Bool))
    (m : Bool) (r : ρ) (a₂ : Bool) :
    (hadamardTeleportState Ψ).ofLp (m, (r, a₂)) =
      (1 / 2 : ℂ) * (Ψ.ofLp (r, false) + (if m ^^ a₂ then -1 else 1) * Ψ.ofLp (r, true)) := by
  simp only [hadamardTeleportState, unitaryEquiv_apply, coe_onFirst,
    Matrix.kronecker_one_mulVec_apply, hadamardUnitary_mulVec,
    piLpCongrLeft_ofLp, splitA1Equiv, Equiv.coe_fn_symm_mk,
    czUnitary_mulVec, swapA1A2Equiv, prodState_apply, ketPlus_apply]
  cases m <;> cases a₂ <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
    Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  · linear_combination (Ψ.ofLp (r, false) + Ψ.ofLp (r, true)) * inv_sqrt_two_mul_self
  · linear_combination (Ψ.ofLp (r, false) - Ψ.ofLp (r, true)) * inv_sqrt_two_mul_self
  · linear_combination (Ψ.ofLp (r, false) - Ψ.ofLp (r, true)) * inv_sqrt_two_mul_self
  · linear_combination (Ψ.ofLp (r, false) + Ψ.ofLp (r, true)) * inv_sqrt_two_mul_self

/-- **1-Bit `GSCH` Hadamard Teleportation Theorem**: measuring `A₁` in the `X`-basis yields a
uniformly random bit `m ∈ Bool` (prob `1 / 2` each, independent of `Ψ`), and applying logical
`X^m` to `A₂` deterministically recovers `(I_R ⊗ H) Ψ` on `(R, A₂)`. -/
theorem hadamardTeleport_correct (Ψ : EuclideanSpace ℂ (ρ × Bool)) (hΨ : ‖Ψ‖ = 1) :
    (measure (hadamardTeleportState Ψ) ((norm_hadamardTeleportState Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype Bool ∧
      ∀ m : Bool,
        unitaryEquiv (onSecond (pauliPow pauliXUnitary m))
            (postMeasure m (hadamardTeleportState Ψ)) =
          unitaryEquiv (onSecond hadamardUnitary) Ψ := by
  have htarget_norm : ‖unitaryEquiv (onSecond (ι := ρ) hadamardUnitary) Ψ‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hΨ]
  have hPhi_norm : ‖hadamardTeleportState Ψ‖ =
      ‖unitaryEquiv (onSecond (ι := ρ) hadamardUnitary) Ψ‖ := by
    rw [norm_hadamardTeleportState, LinearIsometryEquiv.norm_map]
  refine uniform_bool_and_postMeasure (hadamardTeleportState Ψ)
    (unitaryEquiv (onSecond hadamardUnitary) Ψ)
    (fun m ↦ onSecond (pauliPow pauliXUnitary m)) hPhi_norm htarget_norm fun m ↦ ?_
  ext ⟨r, a₂⟩
  simp only [unitaryEquiv_apply, coe_onSecond, Matrix.one_kronecker_mulVec_apply,
    pauliPow_pauliX_mulVec, condState_apply, hadamardTeleportState_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, hadamardUnitary_mulVec]
  cases m <;> cases a₂ <;> simp only [Bool.xor_false, Bool.xor_true,
    Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  · linear_combination -(Ψ.ofLp (r, false) + Ψ.ofLp (r, true)) * inv_sqrt_two_mul_self
  · linear_combination -(Ψ.ofLp (r, false) - Ψ.ofLp (r, true)) * inv_sqrt_two_mul_self
  · linear_combination -(Ψ.ofLp (r, false) + Ψ.ofLp (r, true)) * inv_sqrt_two_mul_self
  · linear_combination -(Ψ.ofLp (r, false) - Ψ.ofLp (r, true)) * inv_sqrt_two_mul_self

end HadamardTeleport

/-! ### 3. Stabilizer Code-Generic Controlled-Flip (`CX` and `CZ`, heterogeneous `D₁, D₂`) -/

section GenericControlledFlip

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

private def ctrlStep1Equiv (ρ : Type*) :
    (ρ × (Bool × Bool)) × Bool ≃ (Bool × Bool) × (ρ × Bool) where
  toFun := fun ⟨⟨r, ⟨d₁, d₂⟩⟩, a⟩ ↦ ((a, d₁), (r, d₂))
  invFun := fun ⟨⟨a, d₁⟩, ⟨r, d₂⟩⟩ ↦ ((r, (d₁, d₂)), a)
  left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private def ctrlStep2Equiv (ρ : Type*) :
    (Bool × Bool) × (ρ × Bool) ≃ (Bool × Bool) × (ρ × Bool) where
  toFun := fun ⟨⟨a, d₁⟩, ⟨r, d₂⟩⟩ ↦ ((a, d₂), (r, d₁))
  invFun := fun ⟨⟨a, d₂⟩, ⟨r, d₁⟩⟩ ↦ ((a, d₁), (r, d₂))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private def ctrlOutEquiv (ρ : Type*) :
    (Bool × Bool) × (ρ × Bool) ≃ Bool × (ρ × (Bool × Bool)) where
  toFun := fun ⟨⟨a, d₂⟩, ⟨r, d₁⟩⟩ ↦ (a, (r, (d₁, d₂)))
  invFun := fun ⟨a, ⟨r, ⟨d₁, d₂⟩⟩⟩ ↦ ((a, d₂), (r, d₁))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ ↦ rfl

private def ctrlToTeleEquiv (ρ : Type*) :
    (Bool × Bool) × (ρ × Bool) ≃ (ρ × (Bool × Bool)) × Bool where
  toFun := fun ⟨⟨a, d₁⟩, ⟨r, d₂⟩⟩ ↦ ((r, (d₁, d₂)), a)
  invFun := fun ⟨⟨r, ⟨d₁, d₂⟩⟩, a⟩ ↦ ((a, d₁), (r, d₂))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl

/-- **1-Ancilla Logical Blueprint State** for stabilizer code-generic `CO_{D₁ → D₂}`
(`O = CZ` for `isX = false`, `O = CX` for `isX = true`, `main.tex:91-93, 115`):
1. Prepare ancilla `A` in `|+⟩_A`.
2. Apply `CZ_{A → D₁}`.
3. Apply `H_A`.
4. Apply `CO_{A → D₂}`.
5. Rotate `A` by `H_A` for `X`-basis measurement. -/
def genericControlledFlipBlueprintState (isX : Bool)
    (Ψ : EuclideanSpace ℂ (ρ × (Bool × Bool))) :
    EuclideanSpace ℂ (Bool × (ρ × (Bool × Bool))) :=
  let s0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlStep1Equiv ρ) (prodState Ψ ketPlus)
  let s1 := unitaryEquiv (onFirst czUnitary) s0
  let s2 := unitaryEquiv (onFirst (onFirst hadamardUnitary)) s1
  let s3 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlStep2Equiv ρ) s2
  let s4 := unitaryEquiv (onFirst (ctrlOpUnitary isX)) s3
  let s5 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlOutEquiv ρ) s4
  unitaryEquiv (onFirst hadamardUnitary) s5

theorem norm_genericControlledFlipBlueprintState (isX : Bool)
    (Ψ : EuclideanSpace ℂ (ρ × (Bool × Bool))) :
    ‖genericControlledFlipBlueprintState isX Ψ‖ = ‖Ψ‖ := by
  simp only [genericControlledFlipBlueprintState, LinearIsometryEquiv.norm_map, norm_prodState,
    norm_ketPlus, mul_one]

theorem genericControlledFlipBlueprintState_apply (isX : Bool)
    (Ψ : EuclideanSpace ℂ (ρ × (Bool × Bool))) (m : Bool) (r : ρ) (d₁ d₂ : Bool) :
    (genericControlledFlipBlueprintState isX Ψ).ofLp (m, (r, (d₁, d₂))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if m && d₁ then -1 else 1) *
        (unitaryEquiv (onSecond (ctrlOpUnitary isX)) Ψ).ofLp (r, (d₁, d₂)) := by
  simp only [genericControlledFlipBlueprintState, unitaryEquiv_apply, coe_onFirst, coe_onSecond,
    Matrix.kronecker_one_mulVec_apply, Matrix.one_kronecker_mulVec_apply, hadamardUnitary_mulVec,
    piLpCongrLeft_ofLp, ctrlOutEquiv, ctrlStep2Equiv, ctrlStep1Equiv,
    Equiv.coe_fn_symm_mk, ctrlOpUnitary_mulVec, czUnitary_mulVec, prodState_apply, ketPlus_apply]
  have hs := inv_sqrt_two_mul_self
  cases isX <;> cases m <;> cases d₁ <;> cases d₂ <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, one_mul,
      neg_one_mul]
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (false, false))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (false, true))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (true, false))) * hs
  · linear_combination (-2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (true, true))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (false, false))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (false, true))) * hs
  · linear_combination (-2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (true, false))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (true, true))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (false, false))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (false, true))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (true, true))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (true, false))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (false, false))) * hs
  · linear_combination (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (false, true))) * hs
  · linear_combination (-2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (true, true))) * hs
  · linear_combination (-2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (r, (true, false))) * hs

/-- **Stabilizer Code-Generic Controlled-Flip Blueprint Theorem (`main.tex:91-93, 115`)**:
for any entangled state `Ψ` on `(R, (D₁, D₂))` (`‖Ψ‖ = 1`), measuring the `GSCH` ancilla in the
`X`-basis yields a uniform bit `m ∈ Bool`, and applying logical `Z_{D₁}^m` deterministically
implements `CZ_{D₁ → D₂}` (`isX = false`) or `CX_{D₁ → D₂}` (`isX = true`) across arbitrary
heterogeneous stabilizer codes `D₁, D₂` without ever measuring `D₁` or `D₂`. -/
theorem genericControlledFlipBlueprint_correct (isX : Bool)
    (Ψ : EuclideanSpace ℂ (ρ × (Bool × Bool))) (hΨ : ‖Ψ‖ = 1) :
    (measure (genericControlledFlipBlueprintState isX Ψ)
          ((norm_genericControlledFlipBlueprintState isX Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype Bool ∧
      ∀ m : Bool,
        unitaryEquiv (onSecond (onFirst (pauliPow pauliZUnitary m)))
            (postMeasure m (genericControlledFlipBlueprintState isX Ψ)) =
          unitaryEquiv (onSecond (ctrlOpUnitary isX)) Ψ := by
  have htarget_norm : ‖unitaryEquiv (onSecond (ι := ρ) (ctrlOpUnitary isX)) Ψ‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hΨ]
  have hPhi_norm : ‖genericControlledFlipBlueprintState isX Ψ‖ =
      ‖unitaryEquiv (onSecond (ι := ρ) (ctrlOpUnitary isX)) Ψ‖ := by
    rw [norm_genericControlledFlipBlueprintState, LinearIsometryEquiv.norm_map]
  refine uniform_bool_and_postMeasure (genericControlledFlipBlueprintState isX Ψ)
    (unitaryEquiv (onSecond (ctrlOpUnitary isX)) Ψ)
    (fun m ↦ onSecond (onFirst (pauliPow pauliZUnitary m))) hPhi_norm htarget_norm fun m ↦ ?_
  ext ⟨r, ⟨d₁, d₂⟩⟩
  simp only [unitaryEquiv_apply, coe_onSecond, coe_onFirst, Matrix.one_kronecker_mulVec_apply,
    Matrix.kronecker_one_mulVec_apply, pauliPow_pauliZ_mulVec, condState_apply,
    genericControlledFlipBlueprintState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  cases m <;> cases d₁ <;> simp

/-- **Stage 1 of Two-`GSCH`-Ancilla Mediated Controlled-Flip**: apply `CZ_{A₁ → D₁}` then
1-bit `GSCH` Hadamard teleportation `A₁ → A₂` (using ONLY `GSCH`-controlled `CZ`, `|+⟩` prep,
and `GSCH` `X`-measurement — zero direct Hadamards!). -/
def genericControlledFlipStage1State (Ψ : EuclideanSpace ℂ (ρ × (Bool × Bool))) :
    EuclideanSpace ℂ (Bool × ((ρ × (Bool × Bool)) × Bool)) :=
  let s0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlStep1Equiv ρ) (prodState Ψ ketPlus)
  let s1 := unitaryEquiv (onFirst czUnitary) s0
  hadamardTeleportState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlToTeleEquiv ρ) s1)

theorem norm_genericControlledFlipStage1State (Ψ : EuclideanSpace ℂ (ρ × (Bool × Bool))) :
    ‖genericControlledFlipStage1State Ψ‖ = ‖Ψ‖ := by
  simp only [genericControlledFlipStage1State, norm_hadamardTeleportState,
    LinearIsometryEquiv.norm_map, norm_prodState, norm_ketPlus, mul_one]

/-- **Stage 2 of Two-`GSCH`-Ancilla Mediated Controlled-Flip**: given Stage 1 outcome `m₁`,
apply Pauli correction `X_{A₂}^{m₁}`, then `CO_{A₂ → D₂}`, then rotate `A₂` by `H` for
`X`-basis measurement. -/
def genericControlledFlipStage2State (isX : Bool)
    (Ψ : EuclideanSpace ℂ (ρ × (Bool × Bool))) (m₁ : Bool) :
    EuclideanSpace ℂ (Bool × (ρ × (Bool × Bool))) :=
  let afterStage1 :=
    unitaryEquiv (onSecond (pauliPow pauliXUnitary m₁))
      (postMeasure m₁ (genericControlledFlipStage1State Ψ))
  let s2 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlToTeleEquiv ρ).symm afterStage1
  let s3 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlStep2Equiv ρ) s2
  let s4 := unitaryEquiv (onFirst (ctrlOpUnitary isX)) s3
  let s5 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlOutEquiv ρ) s4
  unitaryEquiv (onFirst hadamardUnitary) s5

/-- **Full Two-`GSCH`-Ancilla Mediated Controlled-Flip Theorem (`main.tex:89-93, 115`)**:
every entangling step is a `GSCH`-controlled Pauli (`CZ_{A₁ → D₁}`, `CZ_{A₂ → A₁}`,
`CO_{A₂ → D₂}`), every measurement is a `GSCH` `X`-basis measurement with uniform outcome
distribution `PMF.uniformOfFintype Bool`, and for every pair of outcomes `(m₁, m₂)` the final
`(R, (D₁, D₂))` state is deterministically `unitaryEquiv (onSecond (ctrlOpUnitary isX)) Ψ`. -/
theorem genericControlledFlipMediated_correct (isX : Bool)
    (Ψ : EuclideanSpace ℂ (ρ × (Bool × Bool))) (hΨ : ‖Ψ‖ = 1) :
    (measure (genericControlledFlipStage1State Ψ)
          ((norm_genericControlledFlipStage1State Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype Bool ∧
      ∀ m₁ : Bool,
        ∃ h2 : ‖genericControlledFlipStage2State isX Ψ m₁‖ = 1,
          (measure (genericControlledFlipStage2State isX Ψ m₁) h2).map Prod.fst =
              Cslib.Probability.PMF.uniformOfFintype Bool ∧
            ∀ m₂ : Bool,
              unitaryEquiv (onSecond (onFirst (pauliPow pauliZUnitary m₂)))
                  (postMeasure m₂ (genericControlledFlipStage2State isX Ψ m₁)) =
                unitaryEquiv (onSecond (ctrlOpUnitary isX)) Ψ := by
  let s0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlStep1Equiv ρ) (prodState Ψ ketPlus)
  let s1 := unitaryEquiv (onFirst czUnitary) s0
  let s1' := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlToTeleEquiv ρ) s1
  have hs1'_norm : ‖s1'‖ = 1 := by
    simp only [s1', s1, s0, LinearIsometryEquiv.norm_map, norm_prodState, norm_ketPlus, hΨ, mul_one]
  obtain ⟨hmeas1, hcorr1⟩ := hadamardTeleport_correct s1' hs1'_norm
  refine ⟨hmeas1, fun m₁ ↦ ?_⟩
  have hstage2_eq :
      genericControlledFlipStage2State isX Ψ m₁ =
        genericControlledFlipBlueprintState isX Ψ := by
    have htele := hcorr1 m₁
    have hmid :
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlToTeleEquiv ρ).symm
            (unitaryEquiv (onSecond (pauliPow pauliXUnitary m₁))
              (postMeasure m₁ (genericControlledFlipStage1State Ψ))) =
          unitaryEquiv (onFirst (onFirst hadamardUnitary)) s1 := by
      change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlToTeleEquiv ρ).symm
          (unitaryEquiv (onSecond (pauliPow pauliXUnitary m₁))
            (postMeasure m₁ (hadamardTeleportState s1'))) = _
      rw [htele]
      ext ⟨⟨a, d₁⟩, ⟨r, d₂⟩⟩
      simp only [piLpCongrLeft_ofLp, ctrlToTeleEquiv, Equiv.symm_symm,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, unitaryEquiv_apply, coe_onSecond, coe_onFirst,
        Matrix.one_kronecker_mulVec_apply, Matrix.kronecker_one_mulVec_apply,
        hadamardUnitary_mulVec, s1']
    change unitaryEquiv (onFirst hadamardUnitary)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlOutEquiv ρ)
          (unitaryEquiv (onFirst (ctrlOpUnitary isX))
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlStep2Equiv ρ)
              (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlToTeleEquiv ρ).symm
                (unitaryEquiv (onSecond (pauliPow pauliXUnitary m₁))
                  (postMeasure m₁ (genericControlledFlipStage1State Ψ))))))) = _
    rw [hmid]
    rfl
  refine ⟨by rw [hstage2_eq, norm_genericControlledFlipBlueprintState, hΨ], ?_⟩
  have hbp := genericControlledFlipBlueprint_correct isX Ψ hΨ
  simpa only [hstage2_eq] using hbp

end GenericControlledFlip

/-! ### 4. Stabilizer Code-Generic Hadamard Gate (`H_D` on arbitrary stabilizer code `D`) -/

section GenericHadamard

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

private def hadStep1Equiv (ρ : Type*) :
    (ρ × Bool) × Bool ≃ (Bool × Bool) × ρ where
  toFun := fun ⟨⟨r, d⟩, a⟩ ↦ ((d, a), r)
  invFun := fun ⟨⟨d, a⟩, r⟩ ↦ ((r, d), a)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private def hadSwapEquiv (ρ : Type*) :
    (Bool × Bool) × ρ ≃ (Bool × Bool) × ρ where
  toFun := fun ⟨⟨d, a⟩, r⟩ ↦ ((a, d), r)
  invFun := fun ⟨⟨a, d⟩, r⟩ ↦ ((d, a), r)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private def hadOutEquiv (ρ : Type*) :
    (Bool × Bool) × ρ ≃ Bool × (ρ × Bool) where
  toFun := fun ⟨⟨a, d⟩, r⟩ ↦ (a, (r, d))
  invFun := fun ⟨a, ⟨r, d⟩⟩ ↦ ((a, d), r)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

private def hadMed1Equiv (ρ : Type*) :
    (ρ × Bool) × Bool ≃ (Bool × Bool) × ρ where
  toFun := fun ⟨⟨r, d⟩, a⟩ ↦ ((a, d), r)
  invFun := fun ⟨⟨a, d⟩, r⟩ ↦ ((r, d), a)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private def hadToTeleEquiv (ρ : Type*) :
    (Bool × Bool) × ρ ≃ (ρ × Bool) × Bool where
  toFun := fun ⟨⟨a, d⟩, r⟩ ↦ ((r, d), a)
  invFun := fun ⟨⟨r, d⟩, a⟩ ↦ ((a, d), r)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- **1-Ancilla Logical Blueprint State** for stabilizer code-generic Hadamard `H_D`
(`main.tex:89-93`):
1. Prepare ancilla `A` in `|0⟩_A`.
2. Apply `CX_{D → A}` (directly realized via `GSC` basis-change `fullControlledFlip_gsc_logZ`).
3. Apply `CX_{A → D}` (uncomputes `D` to `|0⟩_D`, transferring `Ψ` to `A` without measuring `D`).
4. Apply `H_A`.
5. Apply `CX_{A → D}` and rotate `A` by `H_A` for `X`-basis measurement. -/
def genericHadamardBlueprintState (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    EuclideanSpace ℂ (Bool × (ρ × Bool)) :=
  let s0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadStep1Equiv ρ) (prodState Ψ (ket false))
  let s1 := unitaryEquiv (onFirst cnotUnitary) s0
  let s2 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadSwapEquiv ρ) s1
  let s3 := unitaryEquiv (onFirst cnotUnitary) s2
  let s4 := unitaryEquiv (onFirst (onFirst hadamardUnitary)) s3
  let s5 := unitaryEquiv (onFirst cnotUnitary) s4
  let s6 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadOutEquiv ρ) s5
  unitaryEquiv (onFirst hadamardUnitary) s6

theorem norm_genericHadamardBlueprintState (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    ‖genericHadamardBlueprintState Ψ‖ = ‖Ψ‖ := by
  simp only [genericHadamardBlueprintState, LinearIsometryEquiv.norm_map, norm_prodState, norm_ket,
    mul_one]

theorem genericHadamardBlueprintState_apply (Ψ : EuclideanSpace ℂ (ρ × Bool))
    (m : Bool) (r : ρ) (d : Bool) :
    (genericHadamardBlueprintState Ψ).ofLp (m, (r, d)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if m && d then -1 else 1) *
        (unitaryEquiv (onSecond hadamardUnitary) Ψ).ofLp (r, d) := by
  simp only [genericHadamardBlueprintState, unitaryEquiv_apply, coe_onFirst, coe_onSecond,
    Matrix.kronecker_one_mulVec_apply, Matrix.one_kronecker_mulVec_apply, hadamardUnitary_mulVec,
    piLpCongrLeft_ofLp, hadOutEquiv, hadSwapEquiv, hadStep1Equiv,
    Equiv.coe_fn_symm_mk, cnotUnitary, Gate.cnotMatrix_mulVec, prodState_apply, ket_apply]
  cases m <;> cases d <;> simp

/-- **Stabilizer Code-Generic Hadamard Blueprint Theorem (`main.tex:89-93`)**:
for any entangled state `Ψ` on `(R, D)` (`‖Ψ‖ = 1`), measuring the ancilla in the `X`-basis
yields a uniform bit `m ∈ Bool`, and applying logical `Z_D^m` deterministically implements
`(I_R ⊗ H_D) Ψ` on any stabilizer code `D` without ever measuring `D`. -/
theorem genericHadamardBlueprint_correct (Ψ : EuclideanSpace ℂ (ρ × Bool)) (hΨ : ‖Ψ‖ = 1) :
    (measure (genericHadamardBlueprintState Ψ)
          ((norm_genericHadamardBlueprintState Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype Bool ∧
      ∀ m : Bool,
        unitaryEquiv (onSecond (pauliPow pauliZUnitary m))
            (postMeasure m (genericHadamardBlueprintState Ψ)) =
          unitaryEquiv (onSecond hadamardUnitary) Ψ := by
  have htarget_norm : ‖unitaryEquiv (onSecond (ι := ρ) hadamardUnitary) Ψ‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hΨ]
  have hPhi_norm : ‖genericHadamardBlueprintState Ψ‖ =
      ‖unitaryEquiv (onSecond (ι := ρ) hadamardUnitary) Ψ‖ := by
    rw [norm_genericHadamardBlueprintState, LinearIsometryEquiv.norm_map]
  refine uniform_bool_and_postMeasure (genericHadamardBlueprintState Ψ)
    (unitaryEquiv (onSecond hadamardUnitary) Ψ)
    (fun m ↦ onSecond (pauliPow pauliZUnitary m)) hPhi_norm htarget_norm fun m ↦ ?_
  ext ⟨r, d⟩
  simp only [unitaryEquiv_apply, coe_onSecond, Matrix.one_kronecker_mulVec_apply,
    pauliPow_pauliZ_mulVec, condState_apply, genericHadamardBlueprintState_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  cases m <;> cases d <;> simp

/-- **Stage 1 of Two-`GSCH`-Ancilla Mediated Hadamard**: copy `D` into `A₂` via `CZ_{A₁ → D}` +
1-bit `GSCH` Hadamard teleportation `A₁ → A₂` (using ONLY `GSCH`-controlled `CZ`, `|+⟩` prep,
and `GSCH` `X`-measurement). -/
def genericHadamardStage1State (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    EuclideanSpace ℂ (Bool × ((ρ × Bool) × Bool)) :=
  let s0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadMed1Equiv ρ) (prodState Ψ ketPlus)
  let s1 := unitaryEquiv (onFirst czUnitary) s0
  hadamardTeleportState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ) s1)

theorem norm_genericHadamardStage1State (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    ‖genericHadamardStage1State Ψ‖ = ‖Ψ‖ := by
  simp only [genericHadamardStage1State, norm_hadamardTeleportState, LinearIsometryEquiv.norm_map,
    norm_prodState, norm_ketPlus, mul_one]

/-- **Stage 2 of Two-`GSCH`-Ancilla Mediated Hadamard**: apply `X_{A₂}^{m₁}` correction, uncompute
`D` via `CX_{A₂ → D}` (leaving `D` in `|0⟩_D`), and apply 1-bit `GSCH` Hadamard teleportation
`A₂ → A₁` onto fresh `|+⟩_{A₁}`. -/
def genericHadamardStage2State (Ψ : EuclideanSpace ℂ (ρ × Bool)) (m₁ : Bool) :
    EuclideanSpace ℂ (Bool × ((ρ × Bool) × Bool)) :=
  let afterStage1 :=
    unitaryEquiv (onSecond (pauliPow pauliXUnitary m₁))
      (postMeasure m₁ (genericHadamardStage1State Ψ))
  let s2 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ).symm afterStage1
  let s3 := unitaryEquiv (onFirst cnotUnitary) s2
  hadamardTeleportState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ) s3)

/-- **Stage 3 of Two-`GSCH`-Ancilla Mediated Hadamard**: apply `X_{A₁}^{m₂}` correction, then
`CX_{A₁ → D}`, then rotate `A₁` by `H` for `X`-basis measurement. -/
def genericHadamardStage3State (Ψ : EuclideanSpace ℂ (ρ × Bool)) (m₁ m₂ : Bool) :
    EuclideanSpace ℂ (Bool × (ρ × Bool)) :=
  let afterStage2 :=
    unitaryEquiv (onSecond (pauliPow pauliXUnitary m₂))
      (postMeasure m₂ (genericHadamardStage2State Ψ m₁))
  let s4 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ).symm afterStage2
  let s5 := unitaryEquiv (onFirst cnotUnitary) s4
  let s6 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadOutEquiv ρ) s5
  unitaryEquiv (onFirst hadamardUnitary) s6

/-- **Full Two-`GSCH`-Ancilla Mediated Hadamard Theorem (`main.tex:89-93`)**:
using ONLY `GSCH`-controlled `CZ`/`CX`, `GSCH` `|+⟩` preparation, `GSCH` `X`-basis measurement,
and logical Pauli corrections (zero direct Hadamards and zero data measurements), all three
ancilla measurement outcomes `(m₁, m₂, m₃)` are uniform on `Bool`, and applying `Z_D^{m₃}`
deterministically yields `(I_R ⊗ H_D) Ψ` on `(R, D)`. -/
theorem genericHadamardMediated_correct (Ψ : EuclideanSpace ℂ (ρ × Bool)) (hΨ : ‖Ψ‖ = 1) :
    (measure (genericHadamardStage1State Ψ)
          ((norm_genericHadamardStage1State Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype Bool ∧
      ∀ m₁ : Bool,
        ∃ h2 : ‖genericHadamardStage2State Ψ m₁‖ = 1,
          (measure (genericHadamardStage2State Ψ m₁) h2).map Prod.fst =
              Cslib.Probability.PMF.uniformOfFintype Bool ∧
            ∀ m₂ : Bool,
              ∃ h3 : ‖genericHadamardStage3State Ψ m₁ m₂‖ = 1,
                (measure (genericHadamardStage3State Ψ m₁ m₂) h3).map Prod.fst =
                    Cslib.Probability.PMF.uniformOfFintype Bool ∧
                  ∀ m₃ : Bool,
                    unitaryEquiv (onSecond (pauliPow pauliZUnitary m₃))
                        (postMeasure m₃ (genericHadamardStage3State Ψ m₁ m₂)) =
                      unitaryEquiv (onSecond hadamardUnitary) Ψ := by
  let s0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadMed1Equiv ρ) (prodState Ψ ketPlus)
  let s1 := unitaryEquiv (onFirst czUnitary) s0
  let s1' := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ) s1
  have hs1'_norm : ‖s1'‖ = 1 := by
    simp only [s1', s1, s0, LinearIsometryEquiv.norm_map, norm_prodState, norm_ketPlus, hΨ, mul_one]
  obtain ⟨hmeas1, hcorr1⟩ := hadamardTeleport_correct s1' hs1'_norm
  refine ⟨hmeas1, fun m₁ ↦ ?_⟩
  let b0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadStep1Equiv ρ) (prodState Ψ (ket false))
  let b1 := unitaryEquiv (onFirst cnotUnitary) b0
  let b2 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadSwapEquiv ρ) b1
  let b3 := unitaryEquiv (onFirst cnotUnitary) b2
  have hcopy_uncomp :
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ).symm
          (unitaryEquiv (onSecond (pauliPow pauliXUnitary m₁))
            (postMeasure m₁ (genericHadamardStage1State Ψ))) = b2 := by
    change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ).symm
        (unitaryEquiv (onSecond (pauliPow pauliXUnitary m₁))
          (postMeasure m₁ (hadamardTeleportState s1'))) = b2
    rw [hcorr1 m₁]
    ext ⟨⟨a, d⟩, r⟩
    simp only [piLpCongrLeft_ofLp, hadToTeleEquiv, Equiv.symm_symm,
      Equiv.coe_fn_mk, unitaryEquiv_apply, coe_onSecond, coe_onFirst,
      Matrix.one_kronecker_mulVec_apply, Matrix.kronecker_one_mulVec_apply,
      hadamardUnitary_mulVec, s1', s1, s0, hadMed1Equiv, czUnitary_mulVec, prodState_apply,
      ketPlus_apply, b2, b1, b0, hadSwapEquiv, hadStep1Equiv, cnotUnitary, Gate.cnotMatrix_mulVec,
      ket_apply, Equiv.coe_fn_symm_mk]
    have hs := inv_sqrt_two_mul_self
    cases a <;> cases d <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, one_mul,
      neg_one_mul, mul_one, mul_zero]
    · linear_combination (2 * Ψ.ofLp (r, false)) * hs
    · ring
    · ring
    · linear_combination (2 * Ψ.ofLp (r, true)) * hs
  let b3' := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ) b3
  have hstage2_eq : genericHadamardStage2State Ψ m₁ = hadamardTeleportState b3' := by
    change hadamardTeleportState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ)
        (unitaryEquiv (onFirst cnotUnitary)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ).symm
            (unitaryEquiv (onSecond (pauliPow pauliXUnitary m₁))
              (postMeasure m₁ (genericHadamardStage1State Ψ)))))) = _
    rw [hcopy_uncomp]
  have hb3'_norm : ‖b3'‖ = 1 := by
    simp only [b3', b3, b2, b1, b0, LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, hΨ,
      mul_one]
  obtain ⟨hmeas2, hcorr2⟩ := hadamardTeleport_correct b3' hb3'_norm
  refine ⟨by rw [hstage2_eq, norm_hadamardTeleportState, hb3'_norm], ?_, fun m₂ ↦ ?_⟩
  · simpa only [hstage2_eq] using hmeas2
  · have hstage3_eq :
        genericHadamardStage3State Ψ m₁ m₂ = genericHadamardBlueprintState Ψ := by
      have hmid :
          LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ).symm
              (unitaryEquiv (onSecond (pauliPow pauliXUnitary m₂))
                (postMeasure m₂ (genericHadamardStage2State Ψ m₁))) =
            unitaryEquiv (onFirst (onFirst hadamardUnitary)) b3 := by
        rw [hstage2_eq, hcorr2 m₂]
        ext ⟨⟨a, d⟩, r⟩
        simp only [piLpCongrLeft_ofLp, hadToTeleEquiv, Equiv.symm_symm,
          Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, unitaryEquiv_apply, coe_onSecond, coe_onFirst,
          Matrix.one_kronecker_mulVec_apply, Matrix.kronecker_one_mulVec_apply,
          hadamardUnitary_mulVec, b3']
      change unitaryEquiv (onFirst hadamardUnitary)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadOutEquiv ρ)
            (unitaryEquiv (onFirst cnotUnitary)
              (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hadToTeleEquiv ρ).symm
                (unitaryEquiv (onSecond (pauliPow pauliXUnitary m₂))
                  (postMeasure m₂ (genericHadamardStage2State Ψ m₁)))))) = _
      rw [hmid]
      rfl
    refine ⟨by rw [hstage3_eq, norm_genericHadamardBlueprintState, hΨ], ?_⟩
    have hbp := genericHadamardBlueprint_correct Ψ hΨ
    simpa only [hstage3_eq] using hbp

end GenericHadamard

/-! ### 5. Stabilizer Code-Generic `R_z(θ)`, `S`, and `T` Gates (`main.tex:86, 95, 114-119`) -/

section GenericPhaseAndT

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

private def rzStepEquiv (ρ : Type*) :
    (ρ × Bool) × Bool ≃ (Bool × Bool) × ρ where
  toFun := fun ⟨⟨r, d⟩, t⟩ ↦ ((d, t), r)
  invFun := fun ⟨⟨d, t⟩, r⟩ ↦ ((r, d), t)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private def rzMeasOutEquiv (ρ : Type*) :
    (Bool × Bool) × ρ ≃ Bool × (ρ × Bool) where
  toFun := fun ⟨⟨d, t⟩, r⟩ ↦ (t, (r, d))
  invFun := fun ⟨t, ⟨r, d⟩⟩ ↦ ((d, t), r)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

/-- **Measurement-Based `R_z(θ)` / `T` Protocol State (`main.tex:95`)**:
given arbitrary entangled state `Ψ` on `(R, D)` and helper qubit `C_T` prepared in `|0⟩_{C_T}`,
apply `CX_{D → C_T}`, apply `R_z(θ)` on `C_T`, and rotate `C_T` by `H` for `X`-basis measurement.
Output is grouped as `(C_T, (R, D))`. -/
def genericRzMeasureState (θ : ℝ) (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    EuclideanSpace ℂ (Bool × (ρ × Bool)) :=
  let s0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (rzStepEquiv ρ) (prodState Ψ (ket false))
  let s1 := unitaryEquiv (onFirst cnotUnitary) s0
  let s2 := unitaryEquiv (onFirst (onSecond (rzUnitary θ))) s1
  let s3 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (rzMeasOutEquiv ρ) s2
  unitaryEquiv (onFirst hadamardUnitary) s3

theorem norm_genericRzMeasureState (θ : ℝ) (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    ‖genericRzMeasureState θ Ψ‖ = ‖Ψ‖ := by
  simp only [genericRzMeasureState, LinearIsometryEquiv.norm_map, norm_prodState, norm_ket,
    mul_one]

theorem genericRzMeasureState_apply (θ : ℝ) (Ψ : EuclideanSpace ℂ (ρ × Bool))
    (m : Bool) (r : ρ) (d : Bool) :
    (genericRzMeasureState θ Ψ).ofLp (m, (r, d)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if m && d then -1 else 1) *
        (unitaryEquiv (onSecond (rzUnitary θ)) Ψ).ofLp (r, d) := by
  simp only [genericRzMeasureState, unitaryEquiv_apply, coe_onFirst, coe_onSecond,
    Matrix.kronecker_one_mulVec_apply, Matrix.one_kronecker_mulVec_apply, hadamardUnitary_mulVec,
    piLpCongrLeft_ofLp, rzMeasOutEquiv, rzStepEquiv, Equiv.coe_fn_symm_mk,
    rzUnitary_mulVec, cnotUnitary, Gate.cnotMatrix_mulVec, prodState_apply, ket_apply]
  cases m <;> cases d <;> simp

/-- **Stabilizer Code-Generic `R_z(θ)` Measurement Theorem (`main.tex:86, 95`)**:
for any stabilizer code `D`, any helper code `C_T` supporting logical `R_z(θ)`, and any entangled
state `Ψ` on `(R, D)` (`‖Ψ‖ = 1`), measuring `C_T` in the `X`-basis yields a uniform bit `m`
(independent of `Ψ` and `θ`), and applying `Z_D^m` deterministically realizes
`(I_R ⊗ R_z(θ)_D) Ψ`. -/
theorem genericRzMeasurement_correct (θ : ℝ) (Ψ : EuclideanSpace ℂ (ρ × Bool)) (hΨ : ‖Ψ‖ = 1) :
    (measure (genericRzMeasureState θ Ψ)
          ((norm_genericRzMeasureState θ Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype Bool ∧
      ∀ m : Bool,
        unitaryEquiv (onSecond (pauliPow pauliZUnitary m))
            (postMeasure m (genericRzMeasureState θ Ψ)) =
          unitaryEquiv (onSecond (rzUnitary θ)) Ψ := by
  have htarget_norm : ‖unitaryEquiv (onSecond (ι := ρ) (rzUnitary θ)) Ψ‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hΨ]
  have hPhi_norm : ‖genericRzMeasureState θ Ψ‖ =
      ‖unitaryEquiv (onSecond (ι := ρ) (rzUnitary θ)) Ψ‖ := by
    rw [norm_genericRzMeasureState, LinearIsometryEquiv.norm_map]
  refine uniform_bool_and_postMeasure (genericRzMeasureState θ Ψ)
    (unitaryEquiv (onSecond (rzUnitary θ)) Ψ)
    (fun m ↦ onSecond (pauliPow pauliZUnitary m)) hPhi_norm htarget_norm fun m ↦ ?_
  ext ⟨r, d⟩
  simp only [unitaryEquiv_apply, coe_onSecond, Matrix.one_kronecker_mulVec_apply,
    pauliPow_pauliZ_mulVec, condState_apply, genericRzMeasureState_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  cases m <;> cases d <;> simp

/-- **Unitary-Uncompute `R_z(θ)` / `T` Protocol State (`main.tex:95`)**:
apply `CX_{D → C_T}`, then `R_z(θ)_{C_T}`, then uncompute `CX_{D → C_T}` on `Ψ ⊗ |0⟩_{C_T}`. -/
def genericRzUnitaryState (θ : ℝ) (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    EuclideanSpace ℂ ((ρ × Bool) × Bool) :=
  let s0 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (rzStepEquiv ρ) (prodState Ψ (ket false))
  let s1 := unitaryEquiv (onFirst cnotUnitary) s0
  let s2 := unitaryEquiv (onFirst (onSecond (rzUnitary θ))) s1
  let s3 := unitaryEquiv (onFirst cnotUnitary) s2
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (rzStepEquiv ρ).symm s3

/-- **Stabilizer Code-Generic `R_z(θ)` Unitary Uncompute Theorem (`main.tex:95`)**:
the circuit `CX_{D → C_T} ∘ (I_D ⊗ R_z(θ)_{C_T}) ∘ CX_{D → C_T}` maps `Ψ ⊗ |0⟩_{C_T}`
deterministically to `((I_R ⊗ R_z(θ)_D) Ψ) ⊗ |0⟩_{C_T}`, disentangling and returning the helper
qubit `C_T` cleanly to `|0⟩_{C_T}` with zero measurements. -/
theorem genericRzUnitary_correct (θ : ℝ) (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    genericRzUnitaryState θ Ψ =
      prodState (unitaryEquiv (onSecond (rzUnitary θ)) Ψ) (ket false) := by
  ext ⟨⟨r, d⟩, t⟩
  simp only [genericRzUnitaryState, piLpCongrLeft_ofLp, rzStepEquiv,
    Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, unitaryEquiv_apply, coe_onFirst,
    coe_onSecond, Matrix.kronecker_one_mulVec_apply, Matrix.one_kronecker_mulVec_apply,
    cnotUnitary, Gate.cnotMatrix_mulVec, rzUnitary_mulVec, prodState_apply, ket_apply]
  cases d <;> cases t <;> simp

/-- **Stabilizer Code-Generic `S` Gate Theorem (`θ = π / 2`)**. -/
theorem genericS_correct (Ψ : EuclideanSpace ℂ (ρ × Bool)) (hΨ : ‖Ψ‖ = 1) :
    (measure (genericRzMeasureState (Real.pi / 2) Ψ)
          ((norm_genericRzMeasureState (Real.pi / 2) Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype Bool ∧
      ∀ m : Bool,
        unitaryEquiv (onSecond (pauliPow pauliZUnitary m))
            (postMeasure m (genericRzMeasureState (Real.pi / 2) Ψ)) =
          unitaryEquiv (onSecond phaseSUnitary) Ψ :=
  genericRzMeasurement_correct (Real.pi / 2) Ψ hΨ

/-- **Stabilizer Code-Generic `T` Gate Theorem (`θ = π / 4`, `main.tex:86, 95, 114-119`)**:
implements logical `T` (`phaseTUnitary`, matching `Cslib.Quantum.Gate.phaseT`) on ANY stabilizer
code `D` using a helper code `C_T` (such as the `[[15, 1, 3]]` punctured quantum Reed–Muller
code) with fault-tolerant logical `T`. -/
theorem genericT_correct (Ψ : EuclideanSpace ℂ (ρ × Bool)) (hΨ : ‖Ψ‖ = 1) :
    (measure (genericRzMeasureState (Real.pi / 4) Ψ)
          ((norm_genericRzMeasureState (Real.pi / 4) Ψ).trans hΨ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype Bool ∧
      ∀ m : Bool,
        unitaryEquiv (onSecond (pauliPow pauliZUnitary m))
            (postMeasure m (genericRzMeasureState (Real.pi / 4) Ψ)) =
          unitaryEquiv (onSecond phaseTUnitary) Ψ :=
  genericRzMeasurement_correct (Real.pi / 4) Ψ hΨ

theorem genericT_unitary_correct (Ψ : EuclideanSpace ℂ (ρ × Bool)) :
    genericRzUnitaryState (Real.pi / 4) Ψ =
      prodState (unitaryEquiv (onSecond phaseTUnitary) Ψ) (ket false) :=
  genericRzUnitary_correct (Real.pi / 4) Ψ

end GenericPhaseAndT

/-! ### 6. Physical pieceable-transversal instantiation across arbitrary heterogeneous codes -/

section PhysicalInstantiation

/-- **Physical Realization of Every Ancilla-Mediated Entangling Step (`main.tex:89-96, 115`)**:
for any two (possibly heterogeneous) stabilizer codes `D₁ : EncodedQubit ι₁` and
`D₂ : EncodedQubit ι₂` and any `GSCH_{a, b}` ancilla with `0 < a`, `0 < b`, and
`max D₁.logZ.weight (max D₂.logX.weight (max D₂.logZ.weight a)) ≤ b`, there exist physical
`a`-round pieceable transversal unitaries `U_CZ1`, `U_CZ_anc`, `U_CX2`, `U_CZ2` realizing exact
logical `CZ_{GSCH → D₁}`, `CZ_{GSCH → GSCH}`, `CX_{GSCH → D₂}`, and `CZ_{GSCH → D₂}`, AND
preserving partition distance `≥ min (min a b) C.minDist` at every intermediate QEC round. -/
theorem physical_mediated_primitives_exist {a b : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ha : 0 < a) (hb : 0 < b) (D₁ : EncodedQubit ι₁) (D₂ : EncodedQubit ι₂)
    (hZ1 : D₁.logZ.weight ≤ b) (hX2 : D₂.logX.weight ≤ b) (hZ2 : D₂.logZ.weight ≤ b)
    (ha_le : a ≤ b) :
    (∃ assign₁ : D₁.logZ.support ↪ Fin b,
      (∀ Ψ, unitaryEquiv (fullControlledFlip (a := a) hb D₁.logZ D₁.logZ_mul_self assign₁)
          (encodePair (gschEncoded a b ha hb) D₁ Ψ) =
        encodePair (gschEncoded a b ha hb) D₁ (unitaryEquiv czUnitary Ψ)) ∧
      (∀ k : ℕ, min (min a b) D₁.code.minDist ≤
        (intermediateCode a b k hb D₁.code D₁.logZ D₁.logZ_mem_centralizer
          D₁.logZ_mul_self).minDist)) ∧
    (∃ assignA : (gschEncoded a b ha hb).logZ.support ↪ Fin b,
      ∀ Ψ, unitaryEquiv (fullControlledFlip (a := a) hb (gschEncoded a b ha hb).logZ
          (gschEncoded a b ha hb).logZ_mul_self assignA)
          (encodePair (gschEncoded a b ha hb) (gschEncoded a b ha hb) Ψ) =
        encodePair (gschEncoded a b ha hb) (gschEncoded a b ha hb) (unitaryEquiv czUnitary Ψ)) ∧
    (∃ assign₂X : D₂.logX.support ↪ Fin b,
      (∀ Ψ, unitaryEquiv (fullControlledFlip (a := a) hb D₂.logX D₂.logX_mul_self assign₂X)
          (encodePair (gschEncoded a b ha hb) D₂ Ψ) =
        encodePair (gschEncoded a b ha hb) D₂ (unitaryEquiv cnotUnitary Ψ)) ∧
      (∀ k : ℕ, min (min a b) D₂.code.minDist ≤
        (intermediateCode a b k hb D₂.code D₂.logX D₂.logX_mem_centralizer
          D₂.logX_mul_self).minDist)) ∧
    (∃ assign₂Z : D₂.logZ.support ↪ Fin b,
      (∀ Ψ, unitaryEquiv (fullControlledFlip (a := a) hb D₂.logZ D₂.logZ_mul_self assign₂Z)
          (encodePair (gschEncoded a b ha hb) D₂ Ψ) =
        encodePair (gschEncoded a b ha hb) D₂ (unitaryEquiv czUnitary Ψ)) ∧
      (∀ k : ℕ, min (min a b) D₂.code.minDist ≤
        (intermediateCode a b k hb D₂.code D₂.logZ D₂.logZ_mem_centralizer
          D₂.logZ_mul_self).minDist)) := by
  obtain ⟨assign₁⟩ := exists_subregisterAssignment hZ1
  obtain ⟨assign₂X⟩ := exists_subregisterAssignment hX2
  obtain ⟨assign₂Z⟩ := exists_subregisterAssignment hZ2
  have hwtA : (gschEncoded a b ha hb).logZ.weight ≤ b := by
    rw [weight_gschEncoded_logZ]
    exact ha_le
  obtain ⟨assignA⟩ := exists_subregisterAssignment hwtA
  refine ⟨⟨assign₁, fullControlledFlip_encodePair_logZ ha hb D₁ assign₁,
      fun k ↦ minDist_ge_intermediateCode ha hb k D₁.code D₁.logZ D₁.logZ_mem_centralizer
        D₁.logZ_mul_self⟩,
    ⟨assignA, fullControlledFlip_encodePair_logZ ha hb (gschEncoded a b ha hb) assignA⟩,
    ⟨assign₂X, fullControlledFlip_encodePair_logX ha hb D₂ assign₂X,
      fun k ↦ minDist_ge_intermediateCode ha hb k D₂.code D₂.logX D₂.logX_mem_centralizer
        D₂.logX_mul_self⟩,
    ⟨assign₂Z, fullControlledFlip_encodePair_logZ ha hb D₂ assign₂Z,
      fun k ↦ minDist_ge_intermediateCode ha hb k D₂.code D₂.logZ D₂.logZ_mem_centralizer
        D₂.logZ_mul_self⟩⟩

end PhysicalInstantiation

end Papers.arxiv_2601_10964
