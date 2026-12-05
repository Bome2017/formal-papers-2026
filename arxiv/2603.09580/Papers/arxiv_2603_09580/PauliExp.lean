module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.LocalAction

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Ring

/-!
# Pauli Exponentials and Pushing Past Linear Maps (Section 5.1–5.2)

This module formalizes Definition 5.1 and Proposition 5.2 (`prop:push-Pauli`) of Aleks Kissinger
and John van de Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic Computation with
ZX-Diagrams"* (`arXiv:2603.09580`):

## Main definitions

- `pauliExp`: **Definition 5.1** — the Pauli exponential (Pauli gadget)
  `P[α] := exp (-(i α / 2) P)` as a `2^m × 2^m` complex matrix via `NormedSpace.exp`.
- `singleZ`, `singleX`: single-qubit `Z_i` and `X_i` Pauli operators on `Fin n`.

## Main results

- `pauliExp_eq_cos_sub_sin`, `pauliExp_conjTranspose_mul_self`, `pauliExp_mul_conjTranspose`:
  Euler decomposition `P[α] = cos(α/2) I - i sin(α/2) P` and unitarity for involutive Pauli
  operators `P`.
- `push_pauliExp`: **Proposition 5.2 (`prop:push-Pauli`)** — if `L * P = Q * L` for any linear map
  `L` and Pauli operators `P, Q`, then `L * P[α] = Q[α] * L`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 5.
-/

public section

namespace Papers.arxiv_2603_09580

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators Matrix

section PauliExponentials

/-- Single-qubit Pauli `Z_i` operator on `Fin n`. -/
abbrev singleZ {n : ℕ} (i : Fin n) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 fun i' ↦ if i' = i then (0, 1) else (0, 0)

/-- Single-qubit Pauli `X_i` operator on `Fin n`. -/
abbrev singleX {n : ℕ} (i : Fin n) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 fun i' ↦ if i' = i then (1, 0) else (0, 0)

/-- `singleZ i` is involutive. -/
theorem singleZ_mul_self {n : ℕ} (i : Fin n) : singleZ i * singleZ i = 1 :=
  PauliOp.ofLocalFactors_zero_mul_self _

/-- `singleX i` is involutive. -/
theorem singleX_mul_self {n : ℕ} (i : Fin n) : singleX i * singleX i = 1 :=
  PauliOp.ofLocalFactors_zero_mul_self _

/-- Equality characterization for `singleZ i` against `PauliOp.ofLocalFactors 0 f`. -/
theorem ofLocalFactors_zero_eq_singleZ {n : ℕ} {f : Fin n → ZMod 2 × ZMod 2} {i : Fin n}
    (hf : ∀ i', f i' = if i' = i then (0, 1) else (0, 0)) :
    PauliOp.ofLocalFactors 0 f = singleZ i := by
  dsimp only [singleZ]; congr 1; exact funext hf

/-- Equality characterization for `singleX i` against `PauliOp.ofLocalFactors 0 f`. -/
theorem ofLocalFactors_zero_eq_singleX {n : ℕ} {f : Fin n → ZMod 2 × ZMod 2} {i : Fin n}
    (hf : ∀ i', f i' = if i' = i then (1, 0) else (0, 0)) :
    PauliOp.ofLocalFactors 0 f = singleX i := by
  dsimp only [singleX]; congr 1; exact funext hf

/-- **Definition 5.1** (Pauli exponential / Pauli gadget): for an `m`-qubit Pauli operator `P` and
angle `α ∈ ℝ`, the matrix exponential `P[α] := exp (-(i α / 2) P)`. -/
noncomputable def pauliExp {m : ℕ} (P : PauliOp (Fin m)) (α : ℝ) :
    Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ :=
  let : NormedRing (Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) := Matrix.frobeniusNormedRing
  let : NormedAlgebra ℂ (Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) :=
    Matrix.frobeniusNormedAlgebra
  NormedSpace.exp ((-Complex.I * ((α / 2 : ℝ) : ℂ)) • P.toMatrix)

/-- Entrywise power-series `HasSum` for `NormedSpace.exp` under the Frobenius norm. -/
private theorem hasSum_matrix_exp_entry {m : ℕ}
    (X : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) (y x : Fin m → ZMod 2) :
    let : NormedRing (Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) := Matrix.frobeniusNormedRing
    let : NormedAlgebra ℂ (Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) :=
      Matrix.frobeniusNormedAlgebra
    HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * (X ^ k) y x)
      ((NormedSpace.exp X) y x) := by
  let : NormedRing (Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) := Matrix.frobeniusNormedRing
  let : NormedAlgebra ℂ (Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) :=
    Matrix.frobeniusNormedAlgebra
  let ev : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ A y x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcont : Continuous ev := ev.continuous_of_finiteDimensional
  have hmap := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map ev.toAddMonoidHom hcont
  exact hmap.congr_fun fun k ↦ rfl

/-- Any involutive Pauli operator `P` (`P * P = 1`) has Hermitian matrix `P.toMatrixᴴ = P.toMatrix`
and `P.toMatrix ^ 2 = 1`. -/
theorem pauliOp_toMatrix_sq_and_hermitian {m : ℕ} {P : PauliOp (Fin m)} (hsq : P * P = 1) :
    P.toMatrix ^ 2 = 1 ∧ P.toMatrix.conjTranspose = P.toMatrix := by
  have h2 : P.toMatrix * P.toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, hsq, PauliOp.toMatrix_one]
  refine ⟨by rw [sq, h2], ?_⟩
  calc
    P.toMatrix.conjTranspose = P.toMatrix.conjTranspose * 1 := (Matrix.mul_one _).symm
    _ = P.toMatrix.conjTranspose * (P.toMatrix * P.toMatrix) := by rw [h2]
    _ = (P.toMatrix.conjTranspose * P.toMatrix) * P.toMatrix := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * P.toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self]
    _ = P.toMatrix := Matrix.one_mul _

/-- Euler formula for a Pauli exponential of any involutive Pauli operator (`P.toMatrix ^ 2 = 1`):
`P[α] = cos(α/2) I - i sin(α/2) P`. -/
theorem pauliExp_eq_cos_sub_sin {m : ℕ} {P : PauliOp (Fin m)}
    (hsq : P.toMatrix ^ 2 = 1) (α : ℝ) :
    pauliExp P α =
      (Complex.cos ((α / 2 : ℝ) : ℂ)) • (1 : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ) -
      (Complex.I * Complex.sin ((α / 2 : ℝ) : ℂ)) • P.toMatrix := by
  let z : ℂ := ((α / 2 : ℝ) : ℂ)
  let X : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ := (-Complex.I * z) • P.toMatrix
  let Ep : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ := (1 / 2 : ℂ) • (1 + P.toMatrix)
  let Em : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ := (1 / 2 : ℂ) • (1 - P.toMatrix)
  have hP2 : P.toMatrix * P.toMatrix = 1 := by simpa [sq] using hsq
  have hsumE : Ep + Em = 1 := by
    ext y x
    simp only [Ep, Em, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hEp2 : Ep * Ep = Ep := by
    dsimp only [Ep]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext y x; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hEm2 : Em * Em = Em := by
    dsimp only [Em]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext y x; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hEpEm : Ep * Em = 0 := by
    dsimp only [Ep, Em]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext y x
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hEmEp : Em * Ep = 0 := by
    dsimp only [Ep, Em]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext y x
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hXeq : X = (-Complex.I * z) • Ep + (Complex.I * z) • Em := by
    ext y x
    simp only [X, Ep, Em, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hXpow : ∀ k : ℕ, X ^ k = (-Complex.I * z) ^ k • Ep + (Complex.I * z) ^ k • Em := by
    intro k
    induction k with
    | zero => simp [hsumE]
    | succ k ih =>
      rw [pow_succ, ih, hXeq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEp2, hEm2, hEpEm, hEmEp, smul_zero,
        add_zero, zero_add, pow_succ']
  ext y x
  have hL := hasSum_matrix_exp_entry X y x
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * ((-Complex.I * z) ^ k * Ep y x))
      (Complex.exp (-Complex.I * z) * Ep y x) := by
    have h0 := (NormedSpace.expSeries_div_hasSum_exp (-Complex.I * z)).mul_right (Ep y x)
    rw [← Complex.exp_eq_exp_ℂ] at h0
    refine h0.congr_fun fun k ↦ ?_
    ring
  have h2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * ((Complex.I * z) ^ k * Em y x))
      (Complex.exp (Complex.I * z) * Em y x) := by
    have h0 := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * z)).mul_right (Em y x)
    rw [← Complex.exp_eq_exp_ℂ] at h0
    refine h0.congr_fun fun k ↦ ?_
    ring
  have hR : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * (X ^ k) y x)
      (Complex.exp (-Complex.I * z) * Ep y x + Complex.exp (Complex.I * z) * Em y x) := by
    refine (h1.add h2).congr_fun fun k ↦ ?_
    rw [hXpow k]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have huniq : pauliExp P α y x =
      Complex.exp (-Complex.I * z) * Ep y x + Complex.exp (Complex.I * z) * Em y x :=
    hL.unique hR
  rw [huniq]
  have he1 : Complex.exp (Complex.I * z) = Complex.cos z + Complex.sin z * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
  have he2 : Complex.exp (-Complex.I * z) = Complex.cos z - Complex.sin z * Complex.I := by
    have : -Complex.I * z = (-z) * Complex.I := by ring
    rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [he1, he2]
  simp only [Ep, Em, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- For any involutive Pauli operator `P` (`P * P = 1`), `pauliExp P α` is unitary
(`P[α]ᴴ * P[α] = 1`). -/
theorem pauliExp_conjTranspose_mul_self {m : ℕ} {P : PauliOp (Fin m)} (hsq : P * P = 1) (α : ℝ) :
    (pauliExp P α).conjTranspose * pauliExp P α = 1 := by
  obtain ⟨hP2, hPherm⟩ := pauliOp_toMatrix_sq_and_hermitian hsq
  have hP2' : P.toMatrix * P.toMatrix = 1 := by simpa [sq] using hP2
  rw [pauliExp_eq_cos_sub_sin hP2 α]
  have hcos_star : star (Complex.cos ((α / 2 : ℝ) : ℂ)) = Complex.cos ((α / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.star_def, Complex.conj_ofReal]
  have hsin_star : star (Complex.I * Complex.sin ((α / 2 : ℝ) : ℂ)) =
      -(Complex.I * Complex.sin ((α / 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_sin, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hPherm, hcos_star, hsin_star, neg_smul, sub_neg_eq_add]
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, hP2']
  have hcs : Complex.cos ((α / 2 : ℝ) : ℂ) ^ 2 + Complex.sin ((α / 2 : ℝ) : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq _
  ext y x
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = (Complex.cos ((α / 2 : ℝ) : ℂ) ^ 2 -
          Complex.I ^ 2 * Complex.sin ((α / 2 : ℝ) : ℂ) ^ 2) * (1 : Matrix _ _ ℂ) y x := by ring
    _ = (Complex.cos ((α / 2 : ℝ) : ℂ) ^ 2 + Complex.sin ((α / 2 : ℝ) : ℂ) ^ 2) *
          (1 : Matrix _ _ ℂ) y x := by rw [Complex.I_sq]; ring
    _ = (1 : Matrix _ _ ℂ) y x := by rw [hcs, one_mul]

/-- For any involutive Pauli operator `P` (`P * P = 1`), `P[α] * P[α]ᴴ = 1`. -/
theorem pauliExp_mul_conjTranspose {m : ℕ} {P : PauliOp (Fin m)} (hsq : P * P = 1) (α : ℝ) :
    pauliExp P α * (pauliExp P α).conjTranspose = 1 := by
  obtain ⟨hP2, hPherm⟩ := pauliOp_toMatrix_sq_and_hermitian hsq
  have hcomm : pauliExp P α * (pauliExp P α).conjTranspose =
      (pauliExp P α).conjTranspose * pauliExp P α := by
    rw [pauliExp_eq_cos_sub_sin hP2 α]
    have hcos_star : star (Complex.cos ((α / 2 : ℝ) : ℂ)) = Complex.cos ((α / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Complex.star_def, Complex.conj_ofReal]
    have hsin_star : star (Complex.I * Complex.sin ((α / 2 : ℝ) : ℂ)) =
        -(Complex.I * Complex.sin ((α / 2 : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_sin, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hPherm, hcos_star, hsin_star, neg_smul, sub_neg_eq_add]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    ext y x
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcomm, pauliExp_conjTranspose_mul_self hsq α]

/-- **Proposition 5.2 (`prop:push-Pauli`)**: for any linear map `L : (ℂ²)^{⊗n} → (ℂ²)^{⊗m}` and
Pauli operators `P ∈ 𝒫_n, Q ∈ 𝒫_m`, if `L * P = Q * L` then `L * P[α] = Q[α] * L`. -/
theorem push_pauliExp {n m : ℕ}
    (L : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ)
    (P : PauliOp (Fin n)) (Q : PauliOp (Fin m)) (α : ℝ)
    (hcomm : L * P.toMatrix = Q.toMatrix * L) :
    L * pauliExp P α = pauliExp Q α * L := by
  let c : ℂ := -Complex.I * ((α / 2 : ℝ) : ℂ)
  let X : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := c • P.toMatrix
  let Y : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ := c • Q.toMatrix
  have hXY : L * X = Y * L := by
    simp only [X, Y, Matrix.mul_smul, Matrix.smul_mul, hcomm]
  have hpow : ∀ k : ℕ, L * X ^ k = Y ^ k * L := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hXY, ← Matrix.mul_assoc]
  ext y x
  have hL : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * (L * X ^ k) y x)
      ((L * pauliExp P α) y x) := by
    have hsum : HasSum (fun k : ℕ ↦ ∑ z : Fin n → ZMod 2,
        L y z * (((k.factorial : ℂ)⁻¹) * (X ^ k) z x))
        (∑ z : Fin n → ZMod 2, L y z * (pauliExp P α) z x) :=
      hasSum_sum fun z _ ↦ (hasSum_matrix_exp_entry X z x).mul_left (L y z)
    rw [Matrix.mul_apply]
    refine hsum.congr_fun fun k ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hR : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * (Y ^ k * L) y x)
      ((pauliExp Q α * L) y x) := by
    have hsum : HasSum (fun k : ℕ ↦ ∑ z : Fin m → ZMod 2,
        (((k.factorial : ℂ)⁻¹) * (Y ^ k) y z) * L z x)
        (∑ z : Fin m → ZMod 2, (pauliExp Q α) y z * L z x) :=
      hasSum_sum fun z _ ↦ (hasSum_matrix_exp_entry Y y z).mul_right (L z x)
    rw [Matrix.mul_apply]
    refine hsum.congr_fun fun k ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hR' : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) * (L * X ^ k) y x)
      ((pauliExp Q α * L) y x) := hR.congr_fun fun k ↦ by rw [hpow k]
  exact hL.unique hR'

end PauliExponentials

end Papers.arxiv_2603_09580
