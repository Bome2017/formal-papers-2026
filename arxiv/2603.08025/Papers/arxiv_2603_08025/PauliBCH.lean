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

public import Papers.arxiv_2603_08025.Defs
public import Papers.arxiv_2603_08025.JacobiGivens

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pauli String Algebra, Closed-Form BCH Conjugation, and Real-Unitary Generators

Formalizes Section 2.2 (`main.tex:326-356`) of Mokhtar–Inoue–Tsuchimochi (`arXiv:2603.08025`),
building directly on `Cslib.Quantum.pauliString`.

## Main definitions

* `singleYPauliGen`: minimal single-`Y` Pauli excitation generator connecting distinct determinants
  `z₀ ≠ z₁` (`main.tex:353-354`).

## Main results

* `hermPauliString_isHermitian`, `hermPauliString_mul_self`, `hermPauliString_mem_unitaryGroup`,
  `hermPauliString_comm_or_anticomm`: Hermitian, self-inverse, unitary, and symplectic
  commutation/anticommutation dichotomy for `hermPauliString a b`.
* `givensUnitary_of_mul_self`: Euler expansion `exp(i θ P) = cos θ • 1 + i sin θ • P` for any
  involutory operator `P^2 = 1`.
* `pauli_bch_of_commute`, `pauli_bch_of_anticommute`, `hermPauliString_bch`,
  `pauliHamiltonian_bch`: exact closed-form Pauli BCH conjugation (`BCHPauli`, `main.tex:344-351`)
  and term-by-term Hamiltonian update (`H_Pauli`).
* `singleYPauliGen_isTransferGenerator`, `givensUnitary_singleYPauliGen_real`,
  `givensUnitary_singleYPauliGen_preserves_real`: real-valuedness and transfer-generator properties
  of the minimal single-`Y` Pauli construction (`main.tex:353-355`).
* `pauli_generator_breaks_particle_number`: concrete 2-qubit witness that the single-`Y` Pauli
  generator does not commute with `totalNumberOp 2` (`main.tex:355`).
-/

public section

namespace Papers.arxiv_2603_08025

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Hermitian self-inverse Pauli strings over `Cslib.Quantum.pauliString` -/

/-- The Boolean dot product `a ⬝ᵥ b` equals the parity of the number of common `true` sites
(`pauliYCount a b`), expressed via `signVal`. -/
theorem signVal_dotProduct_eq_neg_one_pow_pauliYCount {ι : Type*} [Fintype ι]
    (a b : ι → Bool) :
    (signVal (a ⬝ᵥ b) : ℂ) = (-1 : ℂ) ^ pauliYCount a b := by
  have hreal : ∀ s : Finset ι,
      signVal (∑ j ∈ s, a j * b j) =
        (-1 : ℝ) ^ (s.filter fun j ↦ a j = true ∧ b j = true).card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.filter_empty, Finset.card_empty, pow_zero]
      exact signVal_false
    | insert x s hxs ih =>
      rw [Finset.sum_insert hxs]
      change signVal ((a x && b x) ^^ (∑ j ∈ s, a j * b j)) = _
      rw [signVal_xor, ih, Finset.filter_insert]
      by_cases hx : a x = true ∧ b x = true
      · simp [hx.1, hx.2, hxs, pow_succ, mul_comm]
      · have hab : (a x && b x) = false := by
          cases ha : a x <;> cases hb : b x <;> simp_all
        simp [hx, hab]
  have h0 := hreal Finset.univ
  rw [show (∑ j ∈ Finset.univ, a j * b j) = a ⬝ᵥ b from rfl] at h0
  rw [← pauliYCount_eq_card] at h0
  exact_mod_cast h0

/-- Conjugating `I ^ k` multiplies by `(-1) ^ k`. -/
private lemma star_I_pow (k : ℕ) : star (Complex.I ^ k) = (-1 : ℂ) ^ k * Complex.I ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, star_mul', ih, Complex.star_def, Complex.conj_I, pow_succ]
    ring

/-- Every `hermPauliString a b` is Hermitian (`Pᴴ = P`). -/
theorem hermPauliString_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) : (hermPauliString a b).IsHermitian := by
  rw [Matrix.IsHermitian, hermPauliString_eq_smul, Matrix.conjTranspose_smul, star_I_pow]
  have hps : (pauliString a b)ᴴ = (signVal (a ⬝ᵥ b) : ℂ) • pauliString a b := by
    rw [pauliString, Matrix.conjTranspose_mul, (pauliZPow_isHermitian b).eq,
      (pauliXPow_isHermitian a).eq, pauliZPow_mul_pauliXPow]
  rw [hps, smul_smul, signVal_dotProduct_eq_neg_one_pow_pauliYCount]
  congr 1
  calc (-1 : ℂ) ^ pauliYCount a b * Complex.I ^ pauliYCount a b * (-1 : ℂ) ^ pauliYCount a b
      = ((-1 : ℂ) * (-1 : ℂ)) ^ pauliYCount a b * Complex.I ^ pauliYCount a b := by
          rw [mul_pow]; ring
    _ = Complex.I ^ pauliYCount a b := by norm_num

/-- Every `hermPauliString a b` is self-inverse (`P^2 = 1`, `main.tex:341`). -/
theorem hermPauliString_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) : hermPauliString a b * hermPauliString a b = 1 := by
  rw [hermPauliString_eq_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hps2 : pauliString a b * pauliString a b = (signVal (a ⬝ᵥ b) : ℂ) • (1 : Matrix _ _ ℂ) := by
    calc pauliString a b * pauliString a b
        = pauliXPow a * (pauliZPow b * pauliXPow a) * pauliZPow b := by
            simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow a * ((signVal (a ⬝ᵥ b) : ℂ) • (pauliXPow a * pauliZPow b)) * pauliZPow b := by
            rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (a ⬝ᵥ b) : ℂ) •
            ((pauliXPow a * pauliXPow a) * (pauliZPow b * pauliZPow b)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (a ⬝ᵥ b) : ℂ) • 1 := by
            rw [pauliXPow_mul_self, pauliZPow_mul_self, mul_one]
  rw [hps2, smul_smul, signVal_dotProduct_eq_neg_one_pow_pauliYCount]
  have hcoeff : Complex.I ^ pauliYCount a b * Complex.I ^ pauliYCount a b *
      (-1 : ℂ) ^ pauliYCount a b = 1 := by
    calc Complex.I ^ pauliYCount a b * Complex.I ^ pauliYCount a b * (-1 : ℂ) ^ pauliYCount a b
        = ((Complex.I * Complex.I) * (-1 : ℂ)) ^ pauliYCount a b := by
            rw [mul_pow, mul_pow]
      _ = 1 := by
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            rw [hI2]; norm_num
  rw [hcoeff, one_smul]

/-- Every `hermPauliString a b` is unitary (`P ∈ unitaryGroup`). -/
theorem hermPauliString_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) : hermPauliString a b ∈ unitaryGroup (ι → Bool) ℂ :=
  (hermPauliString_isHermitian a b).mem_unitaryGroup_of_mul_self (hermPauliString_mul_self a b)

/-- Symplectic commutation relation between any two Hermitian Pauli strings:
`P₁ * P₂ = (-1)^{a₁·b₂ ⊕ b₁·a₂} • (P₂ * P₁)`. -/
theorem hermPauliString_mul_comm_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ b₁ a₂ b₂ : ι → Bool) :
    hermPauliString a₁ b₁ * hermPauliString a₂ b₂ =
      (signVal (b₁ ⬝ᵥ a₂ ^^ a₁ ⬝ᵥ b₂) : ℂ) • (hermPauliString a₂ b₂ * hermPauliString a₁ b₁) := by
  have h12 : pauliString a₁ b₁ * pauliString a₂ b₂ =
      (signVal (b₁ ⬝ᵥ a₂) : ℂ) • pauliString (a₁ + a₂) (b₁ + b₂) := by
    calc pauliString a₁ b₁ * pauliString a₂ b₂
        = pauliXPow a₁ * (pauliZPow b₁ * pauliXPow a₂) * pauliZPow b₂ := by
            simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow a₁ * ((signVal (a₂ ⬝ᵥ b₁) : ℂ) • (pauliXPow a₂ * pauliZPow b₁)) *
            pauliZPow b₂ := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (b₁ ⬝ᵥ a₂) : ℂ) •
            ((pauliXPow a₁ * pauliXPow a₂) * (pauliZPow b₁ * pauliZPow b₂)) := by
            rw [dotProduct_comm a₂ b₁]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (b₁ ⬝ᵥ a₂) : ℂ) • pauliString (a₁ + a₂) (b₁ + b₂) := by
            rw [pauliXPow_mul, pauliZPow_mul]; rfl
  have h21 : pauliString a₂ b₂ * pauliString a₁ b₁ =
      (signVal (a₁ ⬝ᵥ b₂) : ℂ) • pauliString (a₁ + a₂) (b₁ + b₂) := by
    calc pauliString a₂ b₂ * pauliString a₁ b₁
        = pauliXPow a₂ * (pauliZPow b₂ * pauliXPow a₁) * pauliZPow b₁ := by
            simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow a₂ * ((signVal (a₁ ⬝ᵥ b₂) : ℂ) • (pauliXPow a₁ * pauliZPow b₂)) *
            pauliZPow b₁ := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (a₁ ⬝ᵥ b₂) : ℂ) •
            ((pauliXPow a₂ * pauliXPow a₁) * (pauliZPow b₂ * pauliZPow b₁)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (a₁ ⬝ᵥ b₂) : ℂ) • pauliString (a₁ + a₂) (b₁ + b₂) := by
            rw [pauliXPow_mul, pauliZPow_mul, add_comm a₂ a₁, add_comm b₂ b₁]; rfl
  rw [hermPauliString_eq_smul, hermPauliString_eq_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, h12, h21, smul_smul, smul_smul, smul_smul, smul_smul,
    smul_smul, signVal_xor]
  congr 1
  push_cast
  have hsq : (signVal (a₁ ⬝ᵥ b₂) : ℂ) * (signVal (a₁ ⬝ᵥ b₂) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (a₁ ⬝ᵥ b₂)
  linear_combination -(Complex.I ^ pauliYCount a₁ b₁ * Complex.I ^ pauliYCount a₂ b₂ *
    (signVal (b₁ ⬝ᵥ a₂) : ℂ)) * hsq

/-- Dichotomy: any two Hermitian Pauli strings either commute or anticommute. -/
theorem hermPauliString_comm_or_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ b₁ a₂ b₂ : ι → Bool) :
    commutator (hermPauliString a₁ b₁) (hermPauliString a₂ b₂) = 0 ∨
      hermPauliString a₁ b₁ * hermPauliString a₂ b₂ =
        -(hermPauliString a₂ b₂ * hermPauliString a₁ b₁) := by
  have h := hermPauliString_mul_comm_sign a₁ b₁ a₂ b₂
  cases hs : (b₁ ⬝ᵥ a₂ ^^ a₁ ⬝ᵥ b₂)
  · left
    rw [hs, signVal_false, Complex.ofReal_one, one_smul] at h
    rw [commutator_eq_sub, h, sub_self]
  · right
    rw [hs, signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
    exact h

/-! ### Euler formula and exact Pauli BCH conjugation (`BCHPauli`, `main.tex:341-351`) -/

/-- Euler formula for any involutory matrix `P^2 = 1`:
`exp(i θ P) = cos θ • 1 + i sin θ • P` (`main.tex:341`). -/
theorem givensUnitary_of_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP2 : P * P = 1) (θ : ℝ) :
    givensUnitary P θ = (Real.cos θ : ℂ) • 1 + (Complex.I * (Real.sin θ : ℂ)) • P := by
  rw [givensUnitary_eq_exp]
  suffices hvec : ∀ v : ι → ℂ,
      NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) *ᵥ v =
        ((Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.sin θ : ℂ)) • P) *ᵥ v by
    ext i j
    have hj := congrFun (hvec (ket j).ofLp) i
    simpa [Matrix.mulVec, dotProduct, ket_apply] using hj
  intro v
  let vPlus : ι → ℂ := v + P *ᵥ v
  let vMinus : ι → ℂ := v - P *ᵥ v
  have hPlus : ((Complex.I * (θ : ℂ)) • P) *ᵥ vPlus = (Complex.I * (θ : ℂ)) • vPlus := by
    dsimp only [vPlus]
    rw [Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hP2, Matrix.one_mulVec,
      add_comm]
  have hMinus : ((Complex.I * (θ : ℂ)) • P) *ᵥ vMinus = (-(Complex.I * (θ : ℂ))) • vMinus := by
    dsimp only [vMinus]
    rw [Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP2, Matrix.one_mulVec,
      neg_smul, ← smul_neg, neg_sub]
  have hv : v = (2 : ℂ)⁻¹ • vPlus + (2 : ℂ)⁻¹ • vMinus := by
    ext i; simp only [vPlus, vMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    exp_mulVec_of_eigenvector _ vPlus _ hPlus, exp_mulVec_of_eigenvector _ vMinus _ hMinus]
  rw [← hv, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i
  simp only [vPlus, vMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.sin]
  have hpos : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  rw [hpos, neg_mul]
  linear_combination ((Complex.exp ((θ : ℂ) * Complex.I) -
    Complex.exp (-((θ : ℂ) * Complex.I))) * (P *ᵥ v) i / 2) * Complex.I_sq

/-- Commuting Pauli BCH case (`main.tex:351`): if `P^2 = 1` and `[Q, P] = 0`, then
`e^{-i θ P} Q e^{i θ P} = Q`. -/
theorem pauli_bch_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP2 : P * P = 1) (hcomm : commutator Q P = 0) (θ : ℝ) :
    givensUnitary P (-θ) * Q * givensUnitary P θ = Q := by
  have hQP : Q * P = P * Q := sub_eq_zero.mp hcomm
  rw [givensUnitary_of_mul_self hP2 (-θ), givensUnitary_of_mul_self hP2 θ,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  have hpy : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (c • 1 + (Complex.I * -s) • P) * Q * (c • 1 + (Complex.I * s) • P)
      = (c * c) • Q + (c * (Complex.I * s)) • (Q * P) +
          ((Complex.I * -s) * c) • (P * Q) +
          ((Complex.I * -s) * (Complex.I * s)) • (P * Q * P) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            smul_add, smul_smul, one_mul, mul_one, Matrix.mul_assoc]
          module
    _ = (c ^ 2 + s ^ 2) • Q := by
          have hPQP : P * Q * P = Q := by rw [← hQP, Matrix.mul_assoc, hP2, mul_one]
          rw [hQP, hPQP]
          have hc : (c * c) • Q + (c * (Complex.I * s)) • (P * Q) +
              (Complex.I * -s * c) • (P * Q) + (Complex.I * -s * (Complex.I * s)) • Q =
              (c * c + Complex.I * -s * (Complex.I * s)) • Q +
              (c * (Complex.I * s) + Complex.I * -s * c) • (P * Q) := by module
          rw [hc]
          have hz : c * (Complex.I * s) + Complex.I * -s * c = 0 := by ring
          have h1 : c * c + Complex.I * -s * (Complex.I * s) = c ^ 2 + s ^ 2 := by
            linear_combination -s ^ 2 * hI2
          rw [hz, zero_smul, add_zero, h1]
    _ = Q := by rw [hpy, one_smul]

/-- Anticommuting Pauli BCH case (`BCHPauli`, `main.tex:344-350`): if `P^2 = 1` and
`Q * P = -(P * Q)`, then
`e^{-i θ P} Q e^{i θ P} = (cos^2 θ - sin^2 θ) • Q + (i/2) sin(2θ) • [Q, P]`. -/
theorem pauli_bch_of_anticommute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP2 : P * P = 1) (hanti : Q * P = -(P * Q)) (θ : ℝ) :
    givensUnitary P (-θ) * Q * givensUnitary P θ =
      ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) • Q +
        ((Complex.I / 2) * (Real.sin (2 * θ) : ℂ)) • commutator Q P := by
  rw [givensUnitary_of_mul_self hP2 (-θ), givensUnitary_of_mul_self hP2 θ,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsin2 : (Real.sin (2 * θ) : ℂ) = 2 * s * c := by
    dsimp only [c, s]
    exact_mod_cast Real.sin_two_mul θ
  have hPQP : P * Q * P = -Q := by
    calc P * Q * P = P * (Q * P) := Matrix.mul_assoc P Q P
      _ = P * (-(P * Q)) := by rw [hanti]
      _ = -((P * P) * Q) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -Q := by rw [hP2, one_mul]
  have hcomm_eq : commutator Q P = (2 : ℂ) • (Q * P) := by
    have hPQ : P * Q = -(Q * P) := by rw [hanti, neg_neg]
    rw [commutator_eq_sub, hPQ, sub_neg_eq_add, two_smul]
  calc (c • 1 + (Complex.I * -s) • P) * Q * (c • 1 + (Complex.I * s) • P)
      = (c * c) • Q + (c * (Complex.I * s)) • (Q * P) +
          ((Complex.I * -s) * c) • (P * Q) +
          ((Complex.I * -s) * (Complex.I * s)) • (P * Q * P) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            smul_add, smul_smul, one_mul, mul_one, Matrix.mul_assoc]
          module
    _ = ((c * c) - (Complex.I * -s) * (Complex.I * s)) • Q +
          (c * (Complex.I * s) - (Complex.I * -s) * c) • (Q * P) := by
          have hPQ : P * Q = -(Q * P) := by rw [hanti, neg_neg]
          rw [hPQP, hPQ, smul_neg, smul_neg, sub_smul, sub_smul]
          abel
    _ = ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) • Q +
          ((Complex.I / 2) * (Real.sin (2 * θ) : ℂ)) • commutator Q P := by
          rw [hcomm_eq, smul_smul, hsin2]
          congr 1
          · congr 1
            have hcast : ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) = c ^ 2 - s ^ 2 := by
              simp [c, s]
            rw [hcast]; linear_combination s ^ 2 * hI2
          · congr 1; ring

/-- Exact closed-form BCH conjugation for any two Hermitian Pauli strings (`BCHPauli`,
`main.tex:344-351`): leaves commuting terms invariant and rotates non-commuting terms via
Eq. (`BCHPauli`). -/
theorem hermPauliString_bch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a_i b_i a_μ b_μ : ι → Bool) (θ : ℝ) :
    let P_i := hermPauliString a_i b_i
    let P_μ := hermPauliString a_μ b_μ
    (commutator P_i P_μ = 0 →
      (givensUnitary P_μ θ)ᴴ * P_i * givensUnitary P_μ θ = P_i) ∧
    (commutator P_i P_μ ≠ 0 →
      (givensUnitary P_μ θ)ᴴ * P_i * givensUnitary P_μ θ =
        ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) • P_i +
          ((Complex.I / 2) * (Real.sin (2 * θ) : ℂ)) • commutator P_i P_μ) := by
  intro P_i P_μ
  have hH := hermPauliString_isHermitian a_μ b_μ
  have h2 := hermPauliString_mul_self a_μ b_μ
  rw [givensUnitary_conjTranspose hH]
  refine ⟨fun hcomm ↦ pauli_bch_of_commute h2 hcomm θ, fun hne ↦ ?_⟩
  rcases hermPauliString_comm_or_anticomm a_i b_i a_μ b_μ with hcomm | hanti
  · exact absurd hcomm hne
  · exact pauli_bch_of_anticommute h2 hanti θ

/-- Term-by-term closed-form BCH transformation of a Pauli-sum Hamiltonian (`H_Pauli` +
`BCHPauli`, `main.tex:332, 344-351`). -/
theorem pauliHamiltonian_bch {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (h : κ → ℂ) (a b : κ → ι → Bool) (a_μ b_μ : ι → Bool) (θ : ℝ) :
    let P_μ := hermPauliString a_μ b_μ
    (givensUnitary P_μ θ)ᴴ * pauliHamiltonian h a b * givensUnitary P_μ θ =
      ∑ k : κ, h k •
        if commutator (hermPauliString (a k) (b k)) P_μ = 0 then
          hermPauliString (a k) (b k)
        else
          ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) • hermPauliString (a k) (b k) +
            ((Complex.I / 2) * (Real.sin (2 * θ) : ℂ)) •
              commutator (hermPauliString (a k) (b k)) P_μ := by
  intro P_μ
  rw [pauliHamiltonian_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hbch := hermPauliString_bch (a k) (b k) a_μ b_μ θ
  split_ifs with hc
  · exact hbch.1 hc
  · exact hbch.2 hc

/-! ### Minimal single-`Y` Pauli excitation generator (`main.tex:353-355`) -/

/-- Minimal real-rotation Pauli generator connecting distinct basis bitstrings `z₀ ≠ z₁`, with
`X` on every qubit where `z₀` and `z₁` differ except a single designated differing qubit `j₀`
where `Y` is placed (`main.tex:353-354`), signed so that `i P̂ |z₀⟩ = |z₁⟩`. -/
noncomputable def singleYPauliGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ z₁ : ι → Bool) (j₀ : ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  (-(signVal (z₀ j₀)) : ℂ) • hermPauliString (z₀ + z₁) (fun j ↦ decide (j = j₀))

/-- When `z₀ j₀ ≠ z₁ j₀`, the single-`Y` generator has `pauliYCount = 1`. -/
theorem pauliYCount_singleY {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z₀ z₁ : ι → Bool} {j₀ : ι} (hj₀ : z₀ j₀ ≠ z₁ j₀) :
    pauliYCount (z₀ + z₁) (fun j ↦ decide (j = j₀)) = 1 := by
  rw [pauliYCount_eq_card]
  have hfilt : (Finset.univ.filter fun j : ι ↦
      (z₀ + z₁) j = true ∧ decide (j = j₀) = true) = {j₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      decide_eq_true_eq]
    constructor
    · exact fun h ↦ h.2
    · intro hj
      subst hj
      refine ⟨?_, rfl⟩
      change (z₀ j ^^ z₁ j) = true
      cases h0 : z₀ j <;> cases h1 : z₁ j <;> simp_all
  rw [hfilt, Finset.card_singleton]

/-- `singleYPauliGen` is Hermitian. -/
theorem singleYPauliGen_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ z₁ : ι → Bool) (j₀ : ι) : (singleYPauliGen z₀ z₁ j₀).IsHermitian := by
  rw [singleYPauliGen, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    (hermPauliString_isHermitian _ _).eq]
  congr 1
  simp [Complex.conj_ofReal]

/-- `singleYPauliGen` is self-inverse (`P^2 = 1`). -/
theorem singleYPauliGen_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z₀ z₁ : ι → Bool) (j₀ : ι) :
    singleYPauliGen z₀ z₁ j₀ * singleYPauliGen z₀ z₁ j₀ = 1 := by
  rw [singleYPauliGen, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliString_mul_self]
  have hsq : (-(signVal (z₀ j₀)) : ℂ) * (-(signVal (z₀ j₀)) : ℂ) = 1 := by
    rw [neg_mul_neg]
    exact_mod_cast signVal_mul_self (z₀ j₀)
  rw [hsq, one_smul]

/-- Every matrix entry of `i • singleYPauliGen z₀ z₁ j₀` is real (`im = 0`) when `z₀ j₀ ≠ z₁ j₀`
(`main.tex:353-354`). -/
theorem i_smul_singleYPauliGen_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z₀ z₁ : ι → Bool} {j₀ : ι} (hj₀ : z₀ j₀ ≠ z₁ j₀) (y z : ι → Bool) :
    ((Complex.I • singleYPauliGen z₀ z₁ j₀) y z).im = 0 := by
  rw [singleYPauliGen, hermPauliString_eq_smul, pauliYCount_singleY hj₀, pow_one,
    smul_smul, smul_smul, Matrix.smul_apply, pauliString_apply]
  have hI2 : Complex.I * (-(signVal (z₀ j₀)) : ℂ) * Complex.I = (signVal (z₀ j₀) : ℂ) := by
    linear_combination -(signVal (z₀ j₀) : ℂ) * Complex.I_sq
  rw [hI2, smul_eq_mul]
  split_ifs <;> simp

/-- `singleYPauliGen z₀ z₁ j₀` is a genuine `IsTransferGenerator` between `z₀` and `z₁`
(`eq:10`–`eq:11` and `main.tex:353-354`). -/
theorem singleYPauliGen_isTransferGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z₀ z₁ : ι → Bool} {j₀ : ι} (hj₀ : z₀ j₀ ≠ z₁ j₀) :
    IsTransferGenerator (singleYPauliGen z₀ z₁ j₀) z₀ z₁ := by
  have hne : z₀ ≠ z₁ := fun h ↦ hj₀ (congrFun h j₀)
  have hI_simp : Complex.I • singleYPauliGen z₀ z₁ j₀ =
      (signVal (z₀ j₀) : ℂ) • pauliString (z₀ + z₁) (fun j ↦ decide (j = j₀)) := by
    rw [singleYPauliGen, hermPauliString_eq_smul, pauliYCount_singleY hj₀, pow_one,
      smul_smul, smul_smul]
    congr 1
    linear_combination -(signVal (z₀ j₀) : ℂ) * Complex.I_sq
  have hdot : ∀ w : ι → Bool, (fun j ↦ decide (j = j₀)) ⬝ᵥ w = w j₀ := by
    intro w
    rw [dotProduct, Finset.sum_eq_single j₀]
    · simp only [decide_true]
      exact one_mul (w j₀)
    · intro j _ hj
      simp only [decide_eq_false hj]
      exact zero_mul (w j)
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hsign0 : (signVal (z₀ j₀) : ℂ) * (signVal (z₀ j₀) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (z₀ j₀)
  have hsign01 : (signVal (z₀ j₀) : ℂ) * (signVal (z₁ j₀) : ℂ) = -1 := by
    have hreal : signVal (z₀ j₀) * signVal (z₁ j₀) = -1 := by
      rw [signVal_mul_signVal, ite_eq_right (fun h ↦ absurd h hj₀)]
    exact_mod_cast hreal
  refine ⟨hne, singleYPauliGen_isHermitian z₀ z₁ j₀, ?_, ?_⟩
  · ext y
    rw [hI_simp, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single z₀]
    · simp only [ket_apply, ite_true, mul_one, pauliString_apply, hdot, smul_eq_mul]
      have heq : (z₀ = y + (z₀ + z₁)) ↔ (y = z₁) := by
        constructor
        · intro h
          calc y = y + (z₀ + z₁) + (z₀ + z₁) := by
                rw [add_assoc, Cslib.BitString.add_self, add_zero]
            _ = z₀ + (z₀ + z₁) := by rw [← h]
            _ = z₁ := by rw [← add_assoc, Cslib.BitString.add_self, zero_add]
        · intro hy
          rw [hy, add_comm z₀ z₁, ← add_assoc, Cslib.BitString.add_self, zero_add]
      by_cases hy : y = z₁
      · have hcond : z₀ = y + (z₀ + z₁) := heq.mpr hy
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          ite_eq_left_iff.mpr fun h ↦ absurd hy h, hsign0]
      · rw [ite_eq_right (fun h ↦ absurd (heq.mp h) hy), ite_eq_right (fun h ↦ absurd h hy),
          mul_zero]
    · intro z _ hz; simp [ket_apply, hz]
    · intro h; exact absurd (Finset.mem_univ z₀) h
  · ext y
    rw [hI_simp, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single z₁]
    · simp only [ket_apply, ite_true, mul_one, pauliString_apply, hdot, smul_eq_mul, Pi.neg_apply]
      have heq : (z₁ = y + (z₀ + z₁)) ↔ (y = z₀) := by
        constructor
        · intro h
          calc y = y + (z₀ + z₁) + (z₀ + z₁) := by
                rw [add_assoc, Cslib.BitString.add_self, add_zero]
            _ = z₁ + (z₀ + z₁) := by rw [← h]
            _ = z₀ := by rw [add_comm z₀ z₁, ← add_assoc, Cslib.BitString.add_self, zero_add]
        · intro hy
          rw [hy, ← add_assoc, Cslib.BitString.add_self, zero_add]
      by_cases hy : y = z₀
      · have hcond : z₁ = y + (z₀ + z₁) := heq.mpr hy
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
          ite_eq_left_iff.mpr fun h ↦ absurd hy h, hsign01]
      · rw [ite_eq_right (fun h ↦ absurd (heq.mp h) hy), ite_eq_right (fun h ↦ absurd h hy),
          mul_zero, neg_zero]
    · intro z _ hz; simp [ket_apply, hz]
    · intro h; exact absurd (Finset.mem_univ z₁) h

/-- The Givens rotation unitary `exp(i θ P_μ)` generated by `singleYPauliGen` has all real entries
(`main.tex:354`). -/
theorem givensUnitary_singleYPauliGen_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z₀ z₁ : ι → Bool} {j₀ : ι} (hj₀ : z₀ j₀ ≠ z₁ j₀) (θ : ℝ) (y z : ι → Bool) :
    (givensUnitary (singleYPauliGen z₀ z₁ j₀) θ y z).im = 0 := by
  rw [givensUnitary_of_mul_self (singleYPauliGen_mul_self z₀ z₁ j₀) θ]
  have h1 : (((Real.cos θ : ℂ) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) y z).im = 0 := by
    rw [Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have h2 : (((Complex.I * (Real.sin θ : ℂ)) • singleYPauliGen z₀ z₁ j₀) y z).im = 0 := by
    have hrew : (Complex.I * (Real.sin θ : ℂ)) • singleYPauliGen z₀ z₁ j₀ =
        (Real.sin θ : ℂ) • (Complex.I • singleYPauliGen z₀ z₁ j₀) := by
      rw [smul_smul, mul_comm]
    rw [hrew, Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, i_smul_singleYPauliGen_real hj₀ y z]
    ring
  simp only [Matrix.add_apply, Complex.add_im, h1, h2, add_zero]

/-- Conjugating a real-valued Hamiltonian `H` by the single-`Y` Pauli Givens unitary preserves
real-valuedness of all matrix entries (`main.tex:354`). -/
theorem givensUnitary_singleYPauliGen_preserves_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z₀ z₁ : ι → Bool} {j₀ : ι} (hj₀ : z₀ j₀ ≠ z₁ j₀) (θ : ℝ)
    (H : Matrix (ι → Bool) (ι → Bool) ℂ) (hH : ∀ y z, (H y z).im = 0) (y z : ι → Bool) :
    (((givensUnitary (singleYPauliGen z₀ z₁ j₀) θ)ᴴ * H *
      givensUnitary (singleYPauliGen z₀ z₁ j₀) θ) y z).im = 0 := by
  set U := givensUnitary (singleYPauliGen z₀ z₁ j₀) θ
  have hU : ∀ a b, (U a b).im = 0 := givensUnitary_singleYPauliGen_real hj₀ θ
  have hU_conj : ∀ a b, (Uᴴ a b).im = 0 := by
    intro a b
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, hU b a, neg_zero]
  have hmul_real : ∀ (A B : Matrix (ι → Bool) (ι → Bool) ℂ),
      (∀ a b, (A a b).im = 0) → (∀ a b, (B a b).im = 0) → ∀ a b, ((A * B) a b).im = 0 := by
    intro A B hA hB a b
    rw [Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Complex.mul_im, hA a k, hB k b]
    ring
  exact hmul_real (Uᴴ * H) U (hmul_real Uᴴ H hU_conj hH) hU y z

/-- **Symmetry-breaking witness (`main.tex:355`)**: on 2 qubits (`Fin 2`), the minimal single-`Y`
Pauli generator connecting `|10⟩` and `|01⟩` (`X₀ Y₁`) does not commute with `totalNumberOp 2`
because it couples the 0-electron state `|00⟩` to the 2-electron state `|11⟩`. -/
theorem pauli_generator_breaks_particle_number :
    let z₀ : Fin 2 → Bool := ![true, false]
    let z₁ : Fin 2 → Bool := ![false, true]
    commutator (singleYPauliGen z₀ z₁ 1) (totalNumberOp 2) ≠ 0 := by
  intro z₀ z₁ hcomm
  set P := singleYPauliGen z₀ z₁ 1
  have h01 : z₀ 1 ≠ z₁ 1 := by decide
  have hP_val : P = (-Complex.I) • pauliString (z₀ + z₁) (fun j ↦ decide (j = 1)) := by
    dsimp only [P]
    rw [singleYPauliGen, hermPauliString_eq_smul, pauliYCount_singleY h01, pow_one, smul_smul]
    have hz : z₀ 1 = false := rfl
    rw [hz, signVal_false, Complex.ofReal_one]
    congr 1; ring
  let z00 : Fin 2 → Bool := ![false, false]
  let z11 : Fin 2 → Bool := ![true, true]
  have hN_diag : ∀ w : Fin 2 → Bool,
      totalNumberOp 2 *ᵥ (ket w).ofLp = ((occupationCount w : ℕ) : ℂ) • (ket w).ofLp := by
    intro w
    ext y
    rw [totalNumberOp_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
    have hterm : ∀ p : Fin 2, (numberOpAt p *ᵥ (ket w).ofLp) y =
        (if w p = true then (1 : ℂ) else 0) * (ket w).ofLp y := by
      intro p
      rw [numberOpAt_eq_mul, jwCreate_eq_conjTranspose, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single w]
      · simp only [ket_apply, ite_true, mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
          jwAnnihilate_apply]
        by_cases hwp : w p = true
        · rw [Finset.sum_eq_single (w + singleBit p)]
          · by_cases hyw : y = w
            · subst hyw
              have hsq : (signVal (jwPrefix p ⬝ᵥ y) : ℂ) *
                  (signVal (jwPrefix p ⬝ᵥ y) : ℂ) = 1 := by
                exact_mod_cast signVal_mul_self (jwPrefix p ⬝ᵥ y)
              simp only [hwp, and_self, ite_true, Complex.star_def, Complex.conj_ofReal, hsq,
                mul_one]
            · have hy_ne : ¬ (y p = true ∧ w + singleBit p = y + singleBit p) := by
                rintro ⟨_, heq⟩
                exact hyw (add_right_cancel heq).symm
              rw [ite_eq_right (fun h ↦ absurd h hy_ne), ite_eq_right (fun h ↦ absurd h hyw)]
              simp
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hwp]
      · intro v _ hv; simp [ket_apply, hv]
      · intro h; exact absurd (Finset.mem_univ w) h
    simp_rw [hterm]
    rw [← Finset.sum_mul, occupationCount_eq_card, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_boole]
  have hentry := congrFun (congrFun hcomm z11) z00
  rw [commutator_eq_sub, Matrix.sub_apply, Matrix.zero_apply] at hentry
  have hPN : (P * totalNumberOp 2) z11 z00 = 0 := by
    have hN00 : totalNumberOp 2 *ᵥ (ket z00).ofLp = 0 := by
      rw [hN_diag z00]
      have hcnt : occupationCount z00 = 0 := by rw [occupationCount_eq_card]; decide
      rw [hcnt]; simp
    have hmul : ((P * totalNumberOp 2) *ᵥ (ket z00).ofLp) z11 = (P * totalNumberOp 2) z11 z00 := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z00]
      · simp [ket_apply]
      · intro v _ hv; simp [ket_apply, hv]
      · intro h; exact absurd (Finset.mem_univ z00) h
    rw [← hmul, ← Matrix.mulVec_mulVec, hN00, Matrix.mulVec_zero, Pi.zero_apply]
  have hNP : (totalNumberOp 2 * P) z11 z00 = 2 * P z11 z00 := by
    have hN11 : ∀ v : Fin 2 → Bool, totalNumberOp 2 z11 v = if z11 = v then 2 else 0 := by
      intro v
      have hcol := congrFun (hN_diag v) z11
      have hmul : (totalNumberOp 2 *ᵥ (ket v).ofLp) z11 = totalNumberOp 2 z11 v := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v]
        · simp [ket_apply]
        · intro x _ hx; simp [ket_apply, hx]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [hmul, Pi.smul_apply, ket_apply, smul_eq_mul] at hcol
      by_cases hzv : z11 = v
      · subst hzv
        have hcnt : occupationCount z11 = 2 := by rw [occupationCount_eq_card]; decide
        simpa [hcnt] using hcol
      · simpa [hzv] using hcol
    rw [Matrix.mul_apply]
    simp_rw [hN11]
    rw [Finset.sum_eq_single z11]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ z11) h
  have hP11_00 : P z11 z00 = -Complex.I := by
    rw [hP_val, Matrix.smul_apply, pauliString_apply, smul_eq_mul]
    have hsum : z00 = z11 + (z₀ + z₁) := by ext i; fin_cases i <;> decide
    have hdot : (fun j : Fin 2 ↦ decide (j = 1)) ⬝ᵥ z00 = false := by decide
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h, hdot, signVal_false, Complex.ofReal_one,
      mul_one]
  rw [hPN, hNP, hP11_00] at hentry
  have : (2 : ℂ) * (-Complex.I) = 0 := by linear_combination -hentry
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  apply hI
  linear_combination -this / 2

end Papers.arxiv_2603_08025
