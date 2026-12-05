module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Belli, Michele Amoretti, "Algebraic
   Reduction to Improve an Optimally Bounded Quantum State Preparation Algorithm",
   arXiv:2602.06535, https://arxiv.org/abs/2602.06535. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Gates, Gate-Set Switching, and Euler ZYZ Decomposition

This module formalizes the single-qubit gate primitives and algebraic identities used in Sections 2
and 3 of Belli and Amoretti (`arXiv:2602.06535`, `main.tex`):

- The phase gate `S = diag(1, i)`, its adjoint `S† = diag(1, -i)`, arbitrary diagonal phase
  gates `R_φ = diag(1, e^{iφ})`, and single-qubit rotations `R_z(θ)` and `R_y(θ)` as
  `Bool`-indexed matrices and as `Cslib.Quantum.Gate 1` register gates.
- Membership of `R_z(θ)` and `R_y(θ)` in `SU(2)` (`Matrix.specialUnitaryGroup Bool ℂ`) and of
  `S`, `S†`, `R_φ` in `U(2)` (`Matrix.unitaryGroup Bool ℂ`), matching Equation (4) (`main.tex:223`).
- The gate-set switching identity `R_y(γ) = (S H) R_z(γ) (H S†)` (`main.tex:107`, Equation (5)
  `main.tex:227`).
- The Euler ZYZ decomposition `V = e^{iα} R_z(β) R_y(γ) R_z(δ)` for every `V ∈ U(2)`
  (`main.tex:105`).

## Main definitions

- `Papers.arxiv_2602_06535.phaseS`, `phaseSDag`, `phaseGate`, `rotZ`, `rotY`: `Bool`-indexed
  single-qubit gate matrices.
- `Papers.arxiv_2602_06535.liftGate1`: canonical lift of `Matrix.unitaryGroup Bool ℂ` to
  `Cslib.Quantum.Gate 1`.
- `Papers.arxiv_2602_06535.phaseSGate`, `phaseSDagGate`, `phaseGate1`, `rotZGate`, `rotYGate`:
  `Cslib.Quantum.Gate 1` register gates.

## Main results

- `Papers.arxiv_2602_06535.rotY_mem_specialUnitaryGroup`: `R_y(θ) ∈ SU(2)`.
- `Papers.arxiv_2602_06535.rotY_eq_phaseS_mul_hadamard_mul_rotZ`:
  `R_y(γ) = (S H) R_z(γ) (H S†)` (`main.tex:107`, Eq. (5) `main.tex:227`).
- `Papers.arxiv_2602_06535.exists_zyz_decomp`: Euler ZYZ decomposition of every `V ∈ U(2)`
  (`main.tex:105`).
-/

public section

namespace Papers.arxiv_2602_06535

open Matrix Complex Cslib.Quantum

private lemma exp_I_mul_star (θ : ℝ) :
    Complex.exp (I * (θ : ℂ)) * star (Complex.exp (I * (θ : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h : I * (θ : ℂ) + (starRingEnd ℂ) (I * (θ : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h, Complex.exp_zero]

private lemma star_exp_I_mul (θ : ℝ) :
    star (Complex.exp (I * (θ : ℂ))) = Complex.exp (-(I * (θ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma diagonal_exp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) :
    Matrix.diagonal (fun i => Complex.exp (I * (f i : ℂ))) ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, exp_I_mul_star]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

/-- The single-qubit phase gate `S = diag(1, i)` indexed by `Bool`. -/
noncomputable def phaseS : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then I else 1

/-- The adjoint phase gate `S† = diag(1, -i)` indexed by `Bool`. -/
noncomputable def phaseSDag : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then -I else 1

/-- The arbitrary single-qubit diagonal phase-shift gate `R_φ = diag(1, e^{iφ})` indexed by `Bool`
(used as `R_φ` in Figure 7, `main.tex:284-298`). -/
noncomputable def phaseGate (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.exp (I * (φ : ℂ)) else 1

/-- The single-qubit `Z`-rotation `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` indexed by `Bool`. -/
noncomputable def rotZ (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b =>
    if b then Complex.exp (I * ((θ / 2 : ℝ) : ℂ))
    else Complex.exp (I * ((-(θ / 2) : ℝ) : ℂ))

/-- The single-qubit `Y`-rotation
`R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]` indexed by `Bool`. -/
noncomputable def rotY (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c =>
    match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -(Real.sin (θ / 2) : ℂ)
    | true, false => (Real.sin (θ / 2) : ℂ)
    | true, true => (Real.cos (θ / 2) : ℂ)

/-- Entry evaluation of `phaseS`. -/
@[simp]
theorem phaseS_apply (b c : Bool) :
    phaseS b c = if b = c then (if b then I else 1) else 0 := by
  simp [phaseS, Matrix.diagonal_apply]

/-- Entry evaluation of `phaseSDag`. -/
@[simp]
theorem phaseSDag_apply (b c : Bool) :
    phaseSDag b c = if b = c then (if b then -I else 1) else 0 := by
  simp [phaseSDag, Matrix.diagonal_apply]

/-- Entry evaluation of `phaseGate`. -/
@[simp]
theorem phaseGate_apply (φ : ℝ) (b c : Bool) :
    phaseGate φ b c = if b = c then (if b then Complex.exp (I * (φ : ℂ)) else 1) else 0 := by
  simp [phaseGate, Matrix.diagonal_apply]

/-- Entry evaluation of `rotZ`. -/
@[simp]
theorem rotZ_apply (θ : ℝ) (b c : Bool) :
    rotZ θ b c =
      if b = c then
        if b then Complex.exp (I * ((θ / 2 : ℝ) : ℂ))
        else Complex.exp (I * ((-(θ / 2) : ℝ) : ℂ))
      else 0 := by
  simp [rotZ, Matrix.diagonal_apply]

/-- Entry evaluation of `rotY`. -/
@[simp]
theorem rotY_apply (θ : ℝ) (b c : Bool) :
    rotY θ b c =
      match b, c with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -(Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ) := by
  rfl

/-- `S†` is the conjugate transpose (`star`) of `S`. -/
@[simp]
theorem star_phaseS : star phaseS = phaseSDag := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.star_apply]

/-- `S` is the conjugate transpose (`star`) of `S†`. -/
@[simp]
theorem star_phaseSDag : star phaseSDag = phaseS := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.star_apply]

/-- `S * S† = I`. -/
@[simp]
theorem phaseS_mul_phaseSDag : phaseS * phaseSDag = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `S† * S = I`. -/
@[simp]
theorem phaseSDag_mul_phaseS : phaseSDag * phaseS = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- The phase gate `S` is unitary. -/
theorem phaseS_mem_unitaryGroup : phaseS ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_phaseS, phaseS_mul_phaseSDag]

/-- The adjoint phase gate `S†` is unitary. -/
theorem phaseSDag_mem_unitaryGroup : phaseSDag ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_phaseSDag, phaseSDag_mul_phaseS]

/-- Every diagonal phase gate `R_φ` is unitary. -/
theorem phaseGate_mem_unitaryGroup (φ : ℝ) : phaseGate φ ∈ unitaryGroup Bool ℂ := by
  have h : phaseGate φ =
      Matrix.diagonal (fun b => Complex.exp (I * (((if b then φ else 0) : ℝ) : ℂ))) := by
    ext b c
    cases b <;> cases c <;>
      simp only [phaseGate_apply, Matrix.diagonal_apply, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [h]
  exact diagonal_exp_mem_unitaryGroup _

/-- Every `Z`-rotation `R_z(θ)` is unitary. -/
theorem rotZ_mem_unitaryGroup (θ : ℝ) : rotZ θ ∈ unitaryGroup Bool ℂ := by
  have h : rotZ θ =
      Matrix.diagonal (fun b => Complex.exp (I * ((if b then θ / 2 else -(θ / 2) : ℝ) : ℂ))) := by
    ext b c
    cases b <;> cases c <;>
      simp only [rotZ_apply, Matrix.diagonal_apply, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte]
  rw [h]
  exact diagonal_exp_mem_unitaryGroup _

/-- The determinant of `R_z(θ)` is `1`. -/
@[simp]
theorem det_rotZ (θ : ℝ) : (rotZ θ).det = 1 := by
  rw [rotZ, Matrix.det_diagonal, Fintype.prod_bool]
  simp only [↓reduceIte, Bool.false_eq_true, ← Complex.exp_add]
  have h0 : I * ((θ / 2 : ℝ) : ℂ) + I * ((-(θ / 2) : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero]

/-- Every `Z`-rotation `R_z(θ)` lies in `SU(2)`. -/
theorem rotZ_mem_specialUnitaryGroup (θ : ℝ) : rotZ θ ∈ specialUnitaryGroup Bool ℂ :=
  ⟨rotZ_mem_unitaryGroup θ, det_rotZ θ⟩

/-- Every `Y`-rotation `R_y(θ)` is unitary. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hcs : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = 1 := by
    exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq (θ / 2)] :
      Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1)
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, rotY_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def,
      map_neg, Complex.conj_ofReal]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- The determinant of `R_y(θ)` is `1`. -/
@[simp]
theorem det_rotY (θ : ℝ) : (rotY θ).det = 1 := by
  have heq : (rotY θ).det =
      ((rotY θ).submatrix (fun i : Fin 2 => i == 1) (fun i : Fin 2 => i == 1)).det := by
    let e : Fin 2 ≃ Bool :=
      { toFun := fun i => i == 1
        invFun := fun b => if b then 1 else 0
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun b => by cases b <;> rfl }
    exact (Matrix.det_submatrix_equiv_self e (rotY θ)).symm
  rw [heq, Matrix.det_fin_two]
  have h00 : ((rotY θ).submatrix (fun i : Fin 2 => i == 1) (fun i : Fin 2 => i == 1)) 0 0 =
      (Real.cos (θ / 2) : ℂ) := rfl
  have h01 : ((rotY θ).submatrix (fun i : Fin 2 => i == 1) (fun i : Fin 2 => i == 1)) 0 1 =
      -(Real.sin (θ / 2) : ℂ) := rfl
  have h10 : ((rotY θ).submatrix (fun i : Fin 2 => i == 1) (fun i : Fin 2 => i == 1)) 1 0 =
      (Real.sin (θ / 2) : ℂ) := rfl
  have h11 : ((rotY θ).submatrix (fun i : Fin 2 => i == 1) (fun i : Fin 2 => i == 1)) 1 1 =
      (Real.cos (θ / 2) : ℂ) := rfl
  rw [h00, h01, h10, h11]
  have hcs : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination hcs

/-- Every `Y`-rotation `R_y(θ)` lies in `SU(2)` (Equation (4), `main.tex:223`). -/
theorem rotY_mem_specialUnitaryGroup (θ : ℝ) : rotY θ ∈ specialUnitaryGroup Bool ℂ :=
  ⟨rotY_mem_unitaryGroup θ, det_rotY θ⟩

/-- `R_y(0) = I`. -/
@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  ext b c
  cases b <;> cases c <;> simp [rotY_apply]

/-- `R_z(0) = I`. -/
@[simp]
theorem rotZ_zero : rotZ 0 = 1 := by
  ext b c
  cases b <;> cases c <;> simp [rotZ_apply]

/-- Action of `R_y(θ)` on `|0⟩`: `(R_y(θ) |0⟩)_0 = cos(θ/2)`, `(R_y(θ) |0⟩)_1 = sin(θ/2)`. -/
theorem rotY_mulVec_false (θ : ℝ) (b : Bool) :
    (rotY θ *ᵥ fun c => if c = false then (1 : ℂ) else 0) b =
      if b then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ) := by
  cases b <;> simp [Matrix.mulVec, dotProduct, rotY_apply]

/-- **Gate-set switching identity** (`main.tex:107`, Equation (5) `main.tex:227`):
`R_y(γ) = (S H) R_z(γ) (H S†)`. -/
theorem rotY_eq_phaseS_mul_hadamard_mul_rotZ (γ : ℝ) :
    rotY γ = (phaseS * Gate.hadamardMatrix) * rotZ γ * (Gate.hadamardMatrix * phaseSDag) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hcos :
      (Real.cos (γ / 2) : ℂ) =
        (Complex.exp (I * ((γ / 2 : ℝ) : ℂ)) + Complex.exp (I * ((-(γ / 2) : ℝ) : ℂ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1
    push_cast
    ring_nf
  have hsin :
      (Real.sin (γ / 2) : ℂ) =
        (Complex.exp (I * ((-(γ / 2) : ℝ) : ℂ)) -
          Complex.exp (I * ((γ / 2 : ℝ) : ℂ))) * I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    rw [show ((-(γ / 2) : ℝ) : ℂ) = -((γ / 2 : ℝ) : ℂ) by push_cast; ring, mul_neg]
    have harg1 : ((γ / 2 : ℝ) : ℂ) * I = I * ((γ / 2 : ℝ) : ℂ) := mul_comm _ _
    have harg2 : -((γ / 2 : ℝ) : ℂ) * I = -(I * ((γ / 2 : ℝ) : ℂ)) := by ring
    rw [harg2, harg1]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, rotY_apply, phaseS_apply, phaseSDag_apply,
      rotZ_apply, Gate.hadamardMatrix, Bool.and_true, Bool.and_false, Bool.false_and,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul, hcos, hsin]
  · linear_combination
      (Complex.exp (I * ((γ / 2 : ℝ) : ℂ)) + Complex.exp (I * ((-(γ / 2) : ℝ) : ℂ))) * (-h2)
  · linear_combination
      (Complex.exp (I * ((γ / 2 : ℝ) : ℂ)) - Complex.exp (I * ((-(γ / 2) : ℝ) : ℂ))) * I * (-h2)
  · linear_combination
      (Complex.exp (I * ((γ / 2 : ℝ) : ℂ)) - Complex.exp (I * ((-(γ / 2) : ℝ) : ℂ))) * I * h2
  · linear_combination
      (Complex.exp (I * ((γ / 2 : ℝ) : ℂ)) + Complex.exp (I * ((-(γ / 2) : ℝ) : ℂ))) *
        (-h2 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * Complex.I_sq)

/-- The `Bool`-indexed unitary `S`. -/
noncomputable def phaseSUnitary : unitaryGroup Bool ℂ :=
  ⟨phaseS, phaseS_mem_unitaryGroup⟩

/-- Underlying matrix of `phaseSUnitary`. -/
@[simp]
theorem coe_phaseSUnitary : (phaseSUnitary : Matrix Bool Bool ℂ) = phaseS := by
  rfl

/-- The `Bool`-indexed unitary `S†`. -/
noncomputable def phaseSDagUnitary : unitaryGroup Bool ℂ :=
  ⟨phaseSDag, phaseSDag_mem_unitaryGroup⟩

/-- Underlying matrix of `phaseSDagUnitary`. -/
@[simp]
theorem coe_phaseSDagUnitary : (phaseSDagUnitary : Matrix Bool Bool ℂ) = phaseSDag := by
  rfl

/-- The `Bool`-indexed unitary `H` (`Cslib.Quantum.Gate.hadamardMatrix`). -/
noncomputable def hadamardUnitary : unitaryGroup Bool ℂ :=
  ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩

/-- Underlying matrix of `hadamardUnitary`. -/
@[simp]
theorem coe_hadamardUnitary : (hadamardUnitary : Matrix Bool Bool ℂ) = Gate.hadamardMatrix := by
  rfl

/-- The `Bool`-indexed unitary `R_φ`. -/
noncomputable def phaseGateUnitary (φ : ℝ) : unitaryGroup Bool ℂ :=
  ⟨phaseGate φ, phaseGate_mem_unitaryGroup φ⟩

/-- Underlying matrix of `phaseGateUnitary`. -/
@[simp]
theorem coe_phaseGateUnitary (φ : ℝ) :
    (phaseGateUnitary φ : Matrix Bool Bool ℂ) = phaseGate φ := by
  rfl

/-- The `Bool`-indexed unitary `R_z(θ)`. -/
noncomputable def rotZUnitary (θ : ℝ) : unitaryGroup Bool ℂ :=
  ⟨rotZ θ, rotZ_mem_unitaryGroup θ⟩

/-- Underlying matrix of `rotZUnitary`. -/
@[simp]
theorem coe_rotZUnitary (θ : ℝ) : (rotZUnitary θ : Matrix Bool Bool ℂ) = rotZ θ := by
  rfl

/-- The `Bool`-indexed unitary `R_y(θ)`. -/
noncomputable def rotYUnitary (θ : ℝ) : unitaryGroup Bool ℂ :=
  ⟨rotY θ, rotY_mem_unitaryGroup θ⟩

/-- Underlying matrix of `rotYUnitary`. -/
@[simp]
theorem coe_rotYUnitary (θ : ℝ) : (rotYUnitary θ : Matrix Bool Bool ℂ) = rotY θ := by
  rfl

/-- Reindex a `Bool`-indexed single-qubit unitary into a `Cslib.Quantum.Gate 1`. -/
noncomputable def liftGate1 : unitaryGroup Bool ℂ →* Gate 1 where
  toFun U :=
    ⟨(U : Matrix Bool Bool ℂ).submatrix (Equiv.funUnique (Fin 1) Bool)
        (Equiv.funUnique (Fin 1) Bool),
      Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩
  map_one' := Subtype.ext <| by
    change (1 : Matrix Bool Bool ℂ).submatrix (Equiv.funUnique (Fin 1) Bool)
        (Equiv.funUnique (Fin 1) Bool) = 1
    exact Matrix.submatrix_one_equiv (Equiv.funUnique (Fin 1) Bool)
  map_mul' U V := Subtype.ext <| by
    change ((U : Matrix Bool Bool ℂ) * (V : Matrix Bool Bool ℂ)).submatrix
        (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) =
      (U : Matrix Bool Bool ℂ).submatrix (Equiv.funUnique (Fin 1) Bool)
        (Equiv.funUnique (Fin 1) Bool) *
      (V : Matrix Bool Bool ℂ).submatrix (Equiv.funUnique (Fin 1) Bool)
        (Equiv.funUnique (Fin 1) Bool)
    exact (Matrix.submatrix_mul_equiv (U : Matrix Bool Bool ℂ) (V : Matrix Bool Bool ℂ)
      (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
      (Equiv.funUnique (Fin 1) Bool)).symm

/-- Entry evaluation of `liftGate1`. -/
@[simp]
theorem liftGate1_apply (U : unitaryGroup Bool ℂ) (y x : Fin 1 → Bool) :
    (liftGate1 U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (U : Matrix Bool Bool ℂ) (y 0) (x 0) := by
  rfl

/-- `liftGate1 hadamardUnitary = Cslib.Quantum.Gate.hadamard`. -/
@[simp]
theorem liftGate1_hadamardUnitary : liftGate1 hadamardUnitary = Gate.hadamard := by
  rfl

/-- Single-qubit `S` gate as a `Cslib.Quantum.Gate 1`. -/
noncomputable def phaseSGate : Gate 1 := liftGate1 phaseSUnitary

/-- `liftGate1 phaseSUnitary = phaseSGate`. -/
@[simp]
theorem liftGate1_phaseSUnitary : liftGate1 phaseSUnitary = phaseSGate := by
  rfl

/-- Single-qubit `S†` gate as a `Cslib.Quantum.Gate 1`. -/
noncomputable def phaseSDagGate : Gate 1 := liftGate1 phaseSDagUnitary

/-- `liftGate1 phaseSDagUnitary = phaseSDagGate`. -/
@[simp]
theorem liftGate1_phaseSDagUnitary : liftGate1 phaseSDagUnitary = phaseSDagGate := by
  rfl

/-- Single-qubit `R_φ` gate as a `Cslib.Quantum.Gate 1`. -/
noncomputable def phaseGate1 (φ : ℝ) : Gate 1 := liftGate1 (phaseGateUnitary φ)

/-- `liftGate1 (phaseGateUnitary φ) = phaseGate1 φ`. -/
@[simp]
theorem liftGate1_phaseGateUnitary (φ : ℝ) : liftGate1 (phaseGateUnitary φ) = phaseGate1 φ := by
  rfl

/-- Single-qubit `R_z(θ)` gate as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotZGate (θ : ℝ) : Gate 1 := liftGate1 (rotZUnitary θ)

/-- `liftGate1 (rotZUnitary θ) = rotZGate θ`. -/
@[simp]
theorem liftGate1_rotZUnitary (θ : ℝ) : liftGate1 (rotZUnitary θ) = rotZGate θ := by
  rfl

/-- Single-qubit `R_y(θ)` gate as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotYGate (θ : ℝ) : Gate 1 := liftGate1 (rotYUnitary θ)

/-- `liftGate1 (rotYUnitary θ) = rotYGate θ`. -/
@[simp]
theorem liftGate1_rotYUnitary (θ : ℝ) : liftGate1 (rotYUnitary θ) = rotYGate θ := by
  rfl

/-- Register-gate version of the gate-set switching identity:
`R_y(γ) = (S H) R_z(γ) (H S†)` in `Cslib.Quantum.Gate 1` (`main.tex:107, 227`). -/
theorem rotYGate_eq_phaseSGate_mul_hadamard_mul_rotZGate (γ : ℝ) :
    rotYGate γ =
      (phaseSGate * Gate.hadamard) * rotZGate γ * (Gate.hadamard * phaseSDagGate) := by
  have h : rotYUnitary γ =
      (phaseSUnitary * hadamardUnitary) * rotZUnitary γ *
        (hadamardUnitary * phaseSDagUnitary) := by
    apply Subtype.ext
    exact rotY_eq_phaseS_mul_hadamard_mul_rotZ γ
  simp only [rotYGate, phaseSGate, phaseSDagGate, rotZGate, ← liftGate1_hadamardUnitary,
    ← map_mul, h]

/-- **Euler ZYZ decomposition of `U(2)`** (`main.tex:105`): every single-qubit unitary
`V ∈ U(2)` can be written as `V = e^{iα} R_z(β) R_y(γ) R_z(δ)` for real parameters
`α, β, γ, δ ∈ ℝ`. -/
theorem exists_zyz_decomp (V : unitaryGroup Bool ℂ) :
    ∃ α β γ δ : ℝ,
      (V : Matrix Bool Bool ℂ) =
        Complex.exp (I * (α : ℂ)) • (rotZ β * rotY γ * rotZ δ) := by
  let M : Matrix Bool Bool ℂ := V
  have hU : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
  have hU' : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
  -- Extract the 2x2 determinant `det M` via `Fin 2 ≃ Bool`
  let e : Fin 2 ≃ Bool :=
    { toFun := fun i => i == 1
      invFun := fun b => if b then 1 else 0
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  have hdet_eq : M.det = M false false * M true true - M false true * M true false := by
    rw [← Matrix.det_submatrix_equiv_self e M, Matrix.det_fin_two]
    rfl
  have hdet_norm : ‖M.det‖ = 1 := by
    have hmul : M.det * star M.det = 1 := by
      rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, ← Matrix.star_eq_conjTranspose, hU,
        Matrix.det_one]
    have hsq : ‖M.det‖ ^ 2 = 1 := by
      have h1 : (‖M.det‖ ^ 2 : ℂ) = M.det * star M.det := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [hmul] at h1
      exact_mod_cast h1
    nlinarith [norm_nonneg M.det]
  -- Set α = arg(det M) / 2 so that e^{2 i α} = det M
  let α : ℝ := Complex.arg M.det / 2
  have hexp_2α : Complex.exp (I * ((2 * α : ℝ) : ℂ)) = M.det := by
    have h2α : 2 * α = Complex.arg M.det := by ring
    have hpolar := Complex.norm_mul_exp_arg_mul_I M.det
    rw [hdet_norm, Complex.ofReal_one, one_mul] at hpolar
    rw [h2α, mul_comm I, hpolar]
  -- Rescale `W = e^{-iα} • M ∈ SU(2)`
  let W : Matrix Bool Bool ℂ := Complex.exp (I * ((-α : ℝ) : ℂ)) • M
  have hW_unit' : star W * W = 1 := by
    simp only [W, Matrix.smul_mul, Matrix.mul_smul, star_smul, smul_smul]
    rw [exp_I_mul_star (-α), one_smul, hU']
  have hW_det : W false false * W true true - W false true * W true false = 1 := by
    simp only [W, Matrix.smul_apply, smul_eq_mul]
    have hfac :
        Complex.exp (I * ((-α : ℝ) : ℂ)) * M false false *
            (Complex.exp (I * ((-α : ℝ) : ℂ)) * M true true) -
          Complex.exp (I * ((-α : ℝ) : ℂ)) * M false true *
            (Complex.exp (I * ((-α : ℝ) : ℂ)) * M true false) =
          Complex.exp (I * ((-α : ℝ) : ℂ)) * Complex.exp (I * ((-α : ℝ) : ℂ)) * M.det := by
      rw [hdet_eq]; ring
    rw [hfac, ← hexp_2α, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : I * ((-α : ℝ) : ℂ) + I * ((-α : ℝ) : ℂ) + I * ((2 * α : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  -- Unitary relations on entries of W via adjugate: W * adjW = 1 implies star W = adjW
  let adjW : Matrix Bool Bool ℂ :=
    Matrix.of fun b c =>
      match b, c with
      | false, false => W true true
      | false, true => -W false true
      | true, false => -W true false
      | true, true => W false false
  have hW_adj : W * adjW = 1 := by
    ext b c
    cases b <;> cases c <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, adjW, Matrix.of_apply, Matrix.one_apply,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · linear_combination hW_det
    · ring
    · ring
    · linear_combination hW_det
  have hstarW_eq_adj : star W = adjW := by
    calc star W = star W * 1 := (Matrix.mul_one _).symm
      _ = star W * (W * adjW) := by rw [hW_adj]
      _ = (star W * W) * adjW := (Matrix.mul_assoc _ _ _).symm
      _ = adjW := by rw [hW_unit', Matrix.one_mul]
  have hW11 : W true true = star (W false false) := by
    have h := congrFun (congrFun hstarW_eq_adj false) false
    simpa only [Matrix.star_apply, adjW, Matrix.of_apply] using h.symm
  have hW01 : W false true = -star (W true false) := by
    have h := congrFun (congrFun hstarW_eq_adj false) true
    simp only [Matrix.star_apply, adjW, Matrix.of_apply] at h
    linear_combination h
  have hcol0 : star (W false false) * W false false + star (W true false) * W true false = 1 := by
    have h := congrFun (congrFun hW_unit' false) false
    simpa [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, add_comm] using h
  -- Norm-squared relation |W₀₀|² + |W₁₀|² = 1
  have hnorm_sq : ‖W false false‖ ^ 2 + ‖W true false‖ ^ 2 = 1 := by
    have hc0 : star (W false false) * W false false = ((‖W false false‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hc1 : star (W true false) * W true false = ((‖W true false‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : ((‖W false false‖ ^ 2 + ‖W true false‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, ← hc0, ← hc1]
      exact hcol0
    exact_mod_cast h1
  -- Angles γ, β, δ
  let γ : ℝ := 2 * Real.arccos ‖W false false‖
  let ψ₀ : ℝ := Complex.arg (W false false)
  let ψ₁ : ℝ := Complex.arg (W true false)
  let β : ℝ := ψ₁ - ψ₀
  let δ : ℝ := -(ψ₁ + ψ₀)
  have h00_le : ‖W false false‖ ≤ 1 := by
    nlinarith [norm_nonneg (W false false), sq_nonneg ‖W true false‖, hnorm_sq]
  have hcos_γ : Real.cos (γ / 2) = ‖W false false‖ := by
    have hhalf : γ / 2 = Real.arccos ‖W false false‖ := by ring
    rw [hhalf, Real.cos_arccos (by linarith [norm_nonneg (W false false)]) h00_le]
  have hsin_γ : Real.sin (γ / 2) = ‖W true false‖ := by
    have hhalf : γ / 2 = Real.arccos ‖W false false‖ := by ring
    rw [hhalf, Real.sin_arccos]
    have hsub : 1 - ‖W false false‖ ^ 2 = ‖W true false‖ ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq (norm_nonneg _)]
  have hw00 : (Real.cos (γ / 2) : ℂ) * Complex.exp (I * (ψ₀ : ℂ)) = W false false := by
    rw [hcos_γ, mul_comm I, Complex.norm_mul_exp_arg_mul_I]
  have hw10 : (Real.sin (γ / 2) : ℂ) * Complex.exp (I * (ψ₁ : ℂ)) = W true false := by
    rw [hsin_γ, mul_comm I, Complex.norm_mul_exp_arg_mul_I]
  have hw11 : (Real.cos (γ / 2) : ℂ) * Complex.exp (-(I * (ψ₀ : ℂ))) = W true true := by
    rw [hW11, ← hw00, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      star_exp_I_mul, mul_comm]
  have hw01 : -((Real.sin (γ / 2) : ℂ) * Complex.exp (-(I * (ψ₁ : ℂ)))) = W false true := by
    rw [hW01, ← hw10, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      star_exp_I_mul, mul_comm]
  refine ⟨α, β, γ, δ, ?_⟩
  -- Multiply W = R_z(β) R_y(γ) R_z(δ) by e^{iα}
  have hW_eq : W = rotZ β * rotY γ * rotZ δ := by
    ext b c
    cases b <;> cases c <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, rotZ_apply, rotY_apply,
        Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    · rw [← hw00]
      have hexp : Complex.exp (I * ((-(β / 2) : ℝ) : ℂ)) *
          Complex.exp (I * ((-(δ / 2) : ℝ) : ℂ)) = Complex.exp (I * (ψ₀ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp only [β, δ]; push_cast; ring
      linear_combination -(Real.cos (γ / 2) : ℂ) * hexp
    · rw [← hw01]
      have hexp : Complex.exp (I * ((-(β / 2) : ℝ) : ℂ)) *
          Complex.exp (I * ((δ / 2 : ℝ) : ℂ)) = Complex.exp (-(I * (ψ₁ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; simp only [β, δ]; push_cast; ring
      linear_combination (Real.sin (γ / 2) : ℂ) * hexp
    · rw [← hw10]
      have hexp : Complex.exp (I * ((β / 2 : ℝ) : ℂ)) *
          Complex.exp (I * ((-(δ / 2) : ℝ) : ℂ)) = Complex.exp (I * (ψ₁ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp only [β, δ]; push_cast; ring
      linear_combination -(Real.sin (γ / 2) : ℂ) * hexp
    · rw [← hw11]
      have hexp : Complex.exp (I * ((β / 2 : ℝ) : ℂ)) *
          Complex.exp (I * ((δ / 2 : ℝ) : ℂ)) = Complex.exp (-(I * (ψ₀ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; simp only [β, δ]; push_cast; ring
      linear_combination -(Real.cos (γ / 2) : ℂ) * hexp
  rw [← hW_eq]
  change M = Complex.exp (I * (α : ℂ)) • (Complex.exp (I * ((-α : ℝ) : ℂ)) • M)
  rw [smul_smul, ← Complex.exp_add]
  have h0 : I * (α : ℂ) + I * ((-α : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_smul]

end Papers.arxiv_2602_06535
