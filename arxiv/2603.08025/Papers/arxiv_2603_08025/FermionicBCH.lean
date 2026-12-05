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

public import Papers.arxiv_2603_08025.FermionicCAR

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fermionic Closed-Form BCH and Symmetry Preservation

Formalizes the Rodrigues exponential formula (`main.tex:372`), the Evangelista–Magoulas
closed-form fermionic BCH theorems (`main.tex:374-387`, Eqs. `eq:order1`, `eq:order2`), and
particle-number and `S_z` symmetry preservation (`main.tex:372`) of Mokhtar–Inoue–Tsuchimochi
(`arXiv:2603.08025`).

## Main results

* `exp_smul_of_cube_eq_neg`: Rodrigues formula `exp(θ A) = 1 + sin θ A + (1 - cos θ) A^2`.
* `bch_of_cube_eq_neg_comm`, `bch_of_cube_eq_neg_case1`, `bch_of_cube_eq_neg_case2`,
  `fermionExcitation_bch_dichotomy`: exact closed-form fermionic BCH theorems (`eq:order1`,
  `eq:order2`, `main.tex:374-387`).
* `commutator_fermionExcitation_totalNumberOp`, `commutator_fermionUnitary_totalNumberOp`,
  `commutator_fermionExcitation_spinZOp`, `commutator_fermionUnitary_spinZOp`: exact preservation
  of particle-number and `S_z` symmetries (`main.tex:372`).
-/

public section

namespace Papers.arxiv_2603_08025

open Matrix Finset Cslib.Quantum Cslib.BitString

/-- **Rodrigues exponential formula (`main.tex:372`)**: for ANY matrix `A` satisfying
`A * A * A = -A`, `exp(θ • A) = 1 + sin θ • A + (1 - cos θ) • A^2`. -/
theorem exp_smul_of_cube_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA3 : A * A * A = -A) (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • A) =
      1 + (Real.sin θ : ℂ) • A + (1 - (Real.cos θ : ℂ)) • (A * A) := by
  suffices hvec : ∀ v : ι → ℂ,
      NormedSpace.exp ((θ : ℂ) • A) *ᵥ v =
        (1 + (Real.sin θ : ℂ) • A + (1 - (Real.cos θ : ℂ)) • (A * A)) *ᵥ v by
    exact matrix_eq_of_mulVec_ket fun z ↦ hvec (ket z).ofLp
  intro v
  let v₀ : ι → ℂ := v + (A * A) *ᵥ v
  let vPlus : ι → ℂ := -((A * A) *ᵥ v) - Complex.I • (A *ᵥ v)
  let vMinus : ι → ℂ := -((A * A) *ᵥ v) + Complex.I • (A *ᵥ v)
  have h0 : ((θ : ℂ) • A) *ᵥ v₀ = (0 : ℂ) • v₀ := by
    dsimp only [v₀]
    rw [Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hA3,
      Matrix.neg_mulVec, add_neg_cancel, smul_zero, zero_smul]
  have hPlus : ((θ : ℂ) • A) *ᵥ vPlus = (Complex.I * (θ : ℂ)) • vPlus := by
    dsimp only [vPlus]
    rw [Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hA3, Matrix.neg_mulVec, neg_neg, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (θ : ℂ) * (A *ᵥ v) i * Complex.I_sq
  have hMinus : ((θ : ℂ) • A) *ᵥ vMinus = (-(Complex.I * (θ : ℂ))) • vMinus := by
    dsimp only [vMinus]
    rw [Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hA3, Matrix.neg_mulVec, neg_neg, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (θ : ℂ) * (A *ᵥ v) i * Complex.I_sq
  have hv : v = v₀ + (2 : ℂ)⁻¹ • vPlus + (2 : ℂ)⁻¹ • vMinus := by
    ext i; simp only [v₀, vPlus, vMinus, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    exp_mulVec_of_eigenvector _ v₀ _ h0,
    exp_mulVec_of_eigenvector _ vPlus _ hPlus,
    exp_mulVec_of_eigenvector _ vMinus _ hMinus]
  rw [← hv, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec]
  ext i
  simp only [v₀, vPlus, vMinus, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, Complex.exp_zero, Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos,
    Complex.sin]
  have hpos : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  rw [hpos, neg_mul]
  ring

/-- Commuting fermionic BCH case (`main.tex:374`): if `A^3 = -A` and `[B, A] = 0`, then
`e^{-θ A} B e^{θ A} = B`. -/
theorem bch_of_cube_eq_neg_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA3 : A * A * A = -A) (hcomm : commutator B A = 0) (θ : ℝ) :
    NormedSpace.exp (-(θ : ℂ) • A) * B * NormedSpace.exp ((θ : ℂ) • A) = B := by
  have hBA : B * A = A * B := sub_eq_zero.mp hcomm
  have hBA2 : B * (A * A) = (A * A) * B := by
    rw [← Matrix.mul_assoc, hBA, Matrix.mul_assoc, hBA, ← Matrix.mul_assoc]
  have hneg : -(θ : ℂ) • A = ((-θ : ℝ) : ℂ) • A := by simp
  rw [hneg, exp_smul_of_cube_eq_neg hA3 (-θ), exp_smul_of_cube_eq_neg hA3 θ,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  have hcomm_exp : Commute (1 + (-(Real.sin θ : ℂ)) • A + (1 - (Real.cos θ : ℂ)) • (A * A)) B := by
    change _ * B = B * _
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      hBA, hBA2]
  have hcancel : (1 + (-(Real.sin θ : ℂ)) • A + (1 - (Real.cos θ : ℂ)) • (A * A)) *
      (1 + (Real.sin θ : ℂ) • A + (1 - (Real.cos θ : ℂ)) • (A * A)) = 1 := by
    set c : ℂ := (Real.cos θ : ℂ)
    set s : ℂ := (Real.sin θ : ℂ)
    have hpy : c ^ 2 + s ^ 2 = 1 := by dsimp only [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq θ
    calc (1 + (-s) • A + (1 - c) • (A * A)) * (1 + s • A + (1 - c) • (A * A))
        = (1 : Matrix ι ι ℂ) +
            (-s + s + (-s) * (1 - c) * (-1) + (1 - c) * s * (-1)) • A +
            ((1 - c) + (1 - c) + (-s) * s + (1 - c) * (1 - c) * (-1)) • (A * A) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              smul_add, smul_smul, one_mul, mul_one, ← Matrix.mul_assoc, hA3, Matrix.neg_mul,
              smul_neg]
            module
      _ = 1 := by
            have h1 : -s + s + (-s) * (1 - c) * (-1) + (1 - c) * s * (-1) = 0 := by ring
            have h2 : (1 - c) + (1 - c) + (-s) * s + (1 - c) * (1 - c) * (-1) = 0 := by
              linear_combination -hpy
            rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero]
  rw [hcomm_exp.eq, Matrix.mul_assoc, hcancel, mul_one]

/-- **Evangelista–Magoulas closed-form fermionic BCH, Case 1 (`eq:order1`, `main.tex:374-378`)**:
for ANY `A, B` with `A^3 = -A`, if `A [B, A] A = 0`, then
`e^{-θ A} B e^{θ A} = B + sin θ [B, A] + (1 - cos θ) [[B, A], A]`. -/
theorem bch_of_cube_eq_neg_case1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA3 : A * A * A = -A)
    (hvanish : A * commutator B A * A = 0) (θ : ℝ) :
    NormedSpace.exp (-(θ : ℂ) • A) * B * NormedSpace.exp ((θ : ℂ) • A) =
      B + (Real.sin θ : ℂ) • commutator B A +
        (1 - (Real.cos θ : ℂ)) • commutator (commutator B A) A := by
  have h1 : A * B * (A * A) = (A * A) * B * A := by
    have h0 : A * B * (A * A) - (A * A) * B * A = 0 := by
      simpa [commutator_eq_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using hvanish
    exact sub_eq_zero.mp h0
  have h2 : A * B * A = -((A * A) * B * (A * A)) := by
    have hmul := congrArg (fun M ↦ M * A) h1
    simp only [Matrix.mul_assoc] at hmul
    rw [← Matrix.mul_assoc A A A, hA3, Matrix.mul_neg] at hmul
    have h3 : -(A * B * A) = A * A * B * (A * A) := by
      simpa [Matrix.mul_assoc] using hmul
    exact neg_eq_iff_eq_neg.mp h3
  have hA2BA2_eq : (A * A) * B * (A * A) = -(A * B * A) := by rw [h2, neg_neg]
  have hneg : -(θ : ℂ) • A = ((-θ : ℝ) : ℂ) • A := by simp
  rw [hneg, exp_smul_of_cube_eq_neg hA3 (-θ), exp_smul_of_cube_eq_neg hA3 θ,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  have hpy : c ^ 2 + s ^ 2 = 1 := by dsimp only [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hcomm1 : commutator B A = B * A - A * B := rfl
  have hcomm2 :
      commutator (commutator B A) A = B * (A * A) - (2 : ℂ) • (A * B * A) + (A * A) * B := by
    simp only [commutator_eq_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, two_smul]
    abel
  rw [hcomm2, hcomm1]
  have hexp_lhs :
      (1 + (-s) • A + (1 - c) • (A * A)) * B * (1 + s • A + (1 - c) • (A * A)) =
        B + s • (B * A) + (-s) • (A * B) + (1 - c) • (B * (A * A)) + (1 - c) • ((A * A) * B) +
        ((-s) * s) • (A * B * A) + ((-s) * (1 - c)) • (A * B * (A * A)) +
        ((1 - c) * s) • ((A * A) * B * A) + ((1 - c) * (1 - c)) • ((A * A) * B * (A * A)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul, one_mul, mul_one, Matrix.mul_assoc]
    module
  rw [hexp_lhs, h1, hA2BA2_eq]
  have hc_cancel : ((-s) * (1 - c)) • (A * A * B * A) + ((1 - c) * s) • (A * A * B * A) = 0 := by
    rw [← add_smul]
    have : (-s) * (1 - c) + (1 - c) * s = 0 := by ring
    rw [this, zero_smul]
  have hc_aba : ((-s) * s) • (A * B * A) + ((1 - c) * (1 - c)) • (-(A * B * A)) =
      (-(2 * (1 - c))) • (A * B * A) := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    linear_combination -hpy
  have hrew : B + s • (B * A) + (-s) • (A * B) + (1 - c) • (B * (A * A)) +
        (1 - c) • (A * A * B) + ((-s) * s) • (A * B * A) +
        ((-s) * (1 - c)) • (A * A * B * A) + ((1 - c) * s) • (A * A * B * A) +
        ((1 - c) * (1 - c)) • -(A * B * A) =
      B + s • (B * A) + (-s) • (A * B) + (1 - c) • (B * (A * A)) + (1 - c) • (A * A * B) +
        (((-s) * (1 - c)) • (A * A * B * A) + ((1 - c) * s) • (A * A * B * A)) +
        (((-s) * s) • (A * B * A) + ((1 - c) * (1 - c)) • -(A * B * A)) := by abel
  rw [hrew, hc_cancel, hc_aba, add_zero]
  module

/-- **Evangelista–Magoulas closed-form fermionic BCH, Case 2 (`eq:order2`, `main.tex:380-386`)**:
for ANY `A, B` with `A^3 = -A`, letting `P = -(A * A)` and `Q = 1 - P`, if `Q B P = 0` and
`P B Q = 0`, then
`e^{-θ A} B e^{θ A} = B + ½ sin(2θ) [B, A] + ½ sin^2 θ [[B, A], A]`. -/
theorem bch_of_cube_eq_neg_case2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA3 : A * A * A = -A)
    (hQBP : (1 + A * A) * B * (-(A * A)) = 0)
    (hPBQ : (-(A * A)) * B * (1 + A * A) = 0) (θ : ℝ) :
    NormedSpace.exp (-(θ : ℂ) • A) * B * NormedSpace.exp ((θ : ℂ) • A) =
      B + ((1 / 2 : ℂ) * (Real.sin (2 * θ) : ℂ)) • commutator B A +
        ((1 / 2 : ℂ) * (Real.sin θ : ℂ) ^ 2) • commutator (commutator B A) A := by
  set X := (A * A) * B * (A * A)
  have hBA2 : B * (A * A) = -X := by
    have h0 : B * (A * A) + X = 0 := by
      have h := congrArg Neg.neg hQBP
      simpa [X, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_assoc] using h
    exact eq_neg_of_add_eq_zero_left h0
  have hA2B : (A * A) * B = -X := by
    have h0 : (A * A) * B + X = 0 := by
      have h := congrArg Neg.neg hPBQ
      simpa [X, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc] using h
    exact eq_neg_of_add_eq_zero_left h0
  have hA2BA : (A * A) * B * A = -(B * A) := by
    calc (A * A) * B * A = (-X) * A := by rw [← hA2B]
      _ = B * (A * A) * A := by rw [← hBA2]
      _ = B * (A * A * A) := by simp only [Matrix.mul_assoc]
      _ = -(B * A) := by rw [hA3, Matrix.mul_neg]
  have hABA2 : A * B * (A * A) = -(A * B) := by
    calc A * B * (A * A) = A * (B * (A * A)) := by simp only [Matrix.mul_assoc]
      _ = A * (-X) := by rw [hBA2]
      _ = A * ((A * A) * B) := by rw [← hA2B]
      _ = (A * A * A) * B := by simp only [Matrix.mul_assoc]
      _ = -(A * B) := by rw [hA3, Matrix.neg_mul]
  have hneg : -(θ : ℂ) • A = ((-θ : ℝ) : ℂ) • A := by simp
  rw [hneg, exp_smul_of_cube_eq_neg hA3 (-θ), exp_smul_of_cube_eq_neg hA3 θ,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  have hpy : c ^ 2 + s ^ 2 = 1 := by dsimp only [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hsin2 : (Real.sin (2 * θ) : ℂ) = 2 * s * c := by
    dsimp only [c, s]; exact_mod_cast Real.sin_two_mul θ
  have hexp_lhs :
      (1 + (-s) • A + (1 - c) • (A * A)) * B * (1 + s • A + (1 - c) • (A * A)) =
        B + s • (B * A) + (-s) • (A * B) + (1 - c) • (B * (A * A)) + (1 - c) • ((A * A) * B) +
        ((-s) * s) • (A * B * A) + ((-s) * (1 - c)) • (A * B * (A * A)) +
        ((1 - c) * s) • ((A * A) * B * A) + ((1 - c) * (1 - c)) • X := by
    dsimp only [X]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul, one_mul, mul_one, Matrix.mul_assoc]
    module
  have hcomm1 : commutator B A = B * A - A * B := rfl
  have hcomm2 : commutator (commutator B A) A =
      (-(2 : ℂ)) • X - (2 : ℂ) • (A * B * A) := by
    calc commutator (commutator B A) A
        = B * (A * A) - A * B * A - A * B * A + (A * A) * B := by
            simp only [commutator_eq_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = (-X) - A * B * A - A * B * A + (-X) := by rw [hBA2, hA2B]
      _ = (-(2 : ℂ)) • X - (2 : ℂ) • (A * B * A) := by module
  rw [hexp_lhs, hABA2, hA2BA, hBA2, hA2B, hsin2, hcomm2, hcomm1]
  have hcoeff_a2ba2 : (1 - c) * (-1) + (1 - c) * (-1) + (1 - c) * (1 - c) = -(s ^ 2) := by
    linear_combination hpy
  have hrew_l : B + s • (B * A) + (-s) • (A * B) + (1 - c) • (-X) +
        (1 - c) • (-X) + ((-s) * s) • (A * B * A) +
        ((-s) * (1 - c)) • -(A * B) + ((1 - c) * s) • -(B * A) +
        ((1 - c) * (1 - c)) • X =
      B + (s * c) • (B * A - A * B) +
        ((1 - c) * (-1) + (1 - c) * (-1) + (1 - c) * (1 - c)) • X +
        (-(s ^ 2)) • (A * B * A) := by
    module
  rw [hrew_l, hcoeff_a2ba2]
  module

/-- **Full Fermionic BCH Dichotomy Theorem (`main.tex:374-387`)**:
for EVERY normal-ordered excitation operator `B = fermionExcitation rs ss` and EVERY pure
fermionic generator `A = fermionAntiHerm ps qs`, either `A [B, A] A = 0` (so Eq. (`eq:order1`)
holds for all `θ`), or `Q B P = 0 ∧ P B Q = 0` (so Eq. (`eq:order2`) holds for all `θ`). -/
theorem fermionExcitation_bch_dichotomy {n : ℕ} (rs ss : List (Fin n))
    {ps qs : List (Fin n)} (h : IsPureExcitation ps qs) :
    let B := fermionExcitation rs ss
    let A := fermionAntiHerm ps qs
    (A * commutator B A * A = 0 ∧
      ∀ θ : ℝ, NormedSpace.exp (-(θ : ℂ) • A) * B * NormedSpace.exp ((θ : ℂ) • A) =
        B + (Real.sin θ : ℂ) • commutator B A +
          (1 - (Real.cos θ : ℂ)) • commutator (commutator B A) A) ∨
    ((1 + A * A) * B * (-(A * A)) = 0 ∧ (-(A * A)) * B * (1 + A * A) = 0 ∧
      ∀ θ : ℝ, NormedSpace.exp (-(θ : ℂ) • A) * B * NormedSpace.exp ((θ : ℂ) • A) =
        B + ((1 / 2 : ℂ) * (Real.sin (2 * θ) : ℂ)) • commutator B A +
          ((1 / 2 : ℂ) * (Real.sin θ : ℂ) ^ 2) • commutator (commutator B A) A) := by
  intro B A
  have hA3 : A * A * A = -A := fermionAntiHerm_cube_eq_neg h
  by_cases hvan : A * commutator B A * A = 0
  · exact .inl ⟨hvan, fun θ ↦ bch_of_cube_eq_neg_case1 hA3 hvan θ⟩
  · right
    -- Since A [B, A] A ≠ 0, the P-P block P B P is nonzero, hence B preserves membership in P.
    set P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := -(A * A)
    set Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := 1 + A * A
    let inP : (Fin n → Bool) → Prop := fun z ↦
      ((∀ q ∈ qs, z q = true) ∧ (∀ p ∈ ps, z p = false)) ∨
      ((∀ p ∈ ps, z p = true) ∧ (∀ q ∈ qs, z q = false))
    have hP_ket : ∀ z : Fin n → Bool,
        P *ᵥ (ket z).ofLp = (if inP z then (1 : ℂ) else 0) • (ket z).ofLp := by
      intro z
      have hA2 : A * A = -(fermionExcitation ps qs * (fermionExcitation ps qs)ᴴ +
          (fermionExcitation ps qs)ᴴ * fermionExcitation ps qs) := by
        dsimp only [A]
        rw [fermionAntiHerm_eq_sub]
        have hE2 := fermionExcitation_mul_self_of_pure h
        have hEd2 : (fermionExcitation ps qs)ᴴ * (fermionExcitation ps qs)ᴴ = 0 := by
          rw [fermionExcitation_conjTranspose]; exact fermionExcitation_mul_self_of_pure h.symm
        calc (fermionExcitation ps qs - (fermionExcitation ps qs)ᴴ) *
              (fermionExcitation ps qs - (fermionExcitation ps qs)ᴴ)
            = fermionExcitation ps qs * fermionExcitation ps qs -
              fermionExcitation ps qs * (fermionExcitation ps qs)ᴴ -
              (fermionExcitation ps qs)ᴴ * fermionExcitation ps qs +
              (fermionExcitation ps qs)ᴴ * (fermionExcitation ps qs)ᴴ := by
                simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
          _ = _ := by rw [hE2, hEd2]; abel
      have hP_eq : P = fermionExcitation ps qs * (fermionExcitation ps qs)ᴴ +
          (fermionExcitation ps qs)ᴴ * fermionExcitation ps qs := by
        dsimp only [P]; rw [hA2, neg_neg]
      rw [hP_eq, Matrix.add_mulVec]
      have h1 := fermionExcitation_conjTranspose_mul_self_of_pure h z
      have h2 := fermionExcitation_conjTranspose_mul_self_of_pure h.symm z
      rw [fermionExcitation_conjTranspose, ← fermionExcitation_conjTranspose ps qs] at h2
      rw [h1, h2, ← add_smul]
      congr 1
      by_cases hc1 : (∀ q ∈ qs, z q = true) ∧ (∀ p ∈ ps, z p = false)
      · have hnot2 : ¬ ((∀ p ∈ ps, z p = true) ∧ (∀ q ∈ qs, z q = false)) := by
          obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil ps (List.ne_nil_of_length_pos h.pos)
          rintro ⟨h1', _⟩; have := h1' p₀ hp₀; simp [hc1.2 p₀ hp₀] at this
        have hin : inP z := .inl hc1
        rw [ite_eq_right (fun hc ↦ absurd hc hnot2),
          ite_eq_left_iff.mpr fun hc ↦ absurd hc1 hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd hin hc, zero_add]
      · by_cases hc2 : (∀ p ∈ ps, z p = true) ∧ (∀ q ∈ qs, z q = false)
        · have hin : inP z := .inr hc2
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hc2 hc,
            ite_eq_right (fun hc ↦ absurd hc hc1),
            ite_eq_left_iff.mpr fun hc ↦ absurd hin hc, add_zero]
        · have hnot : ¬ inP z := fun hin ↦ hin.elim hc1 hc2
          rw [ite_eq_right (fun hc ↦ absurd hc hc2),
            ite_eq_right (fun hc ↦ absurd hc hc1),
            ite_eq_right (fun hc ↦ absurd hc hnot), add_zero]
    have hQ_ket : ∀ z : Fin n → Bool,
        Q *ᵥ (ket z).ofLp = (if inP z then (0 : ℂ) else 1) • (ket z).ofLp := by
      intro z
      have hQ_eq : Q = 1 - P := by dsimp only [Q, P]; abel
      rw [hQ_eq, Matrix.sub_mulVec, Matrix.one_mulVec, hP_ket]
      by_cases hin : inP z <;> simp [hin]
    -- Because A [B, A] A ≠ 0, there exist z, y with inP z, inP y, and B y z ≠ 0.
    have hPBP_ne : P * B * P ≠ 0 := by
      intro hzero
      apply hvan
      have hPA : P * A = A := by dsimp only [P]; rw [Matrix.neg_mul, hA3, neg_neg]
      have hAP : A * P = A := by
        dsimp only [P]; rw [Matrix.mul_neg, ← Matrix.mul_assoc, hA3, neg_neg]
      calc A * commutator B A * A
          = A * B * (A * A) - (A * A) * B * A := by
              simp only [commutator_eq_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (A * P) * B * (-P) - (-P) * B * (P * A) := by
              rw [hAP, hPA]; dsimp only [P]; simp only [neg_neg]
        _ = -(A * (P * B * P)) + (P * B * P) * A := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_neg_eq_add]
        _ = 0 := by rw [hzero]; simp
    have hex_zy : ∃ z y : Fin n → Bool, inP z ∧ inP y ∧ B y z ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hPBP_ne
      refine matrix_eq_of_mulVec_ket fun z ↦ ?_
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_ket z]
      by_cases hz : inP z
      · simp only [hz, ite_true, one_smul]
        ext y
        rw [Pi.zero_apply]
        have hProw : ∀ v : (Fin n → Bool) → ℂ, (P *ᵥ v) y = if inP y then v y else 0 := by
          intro v
          have hP_entry : ∀ w : Fin n → Bool, P y w = if inP y ∧ y = w then 1 else 0 := by
            intro w
            have hcol := congrFun (hP_ket w) y
            have hmul : (P *ᵥ (ket w).ofLp) y = P y w := by
              rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
              · simp [ket_apply]
              · intro x _ hx; simp [ket_apply, hx]
              · intro hc; exact absurd (Finset.mem_univ w) hc
            rw [hmul, Pi.smul_apply, ket_apply, smul_eq_mul] at hcol
            by_cases hyw : y = w
            · subst hyw; by_cases hy : inP y <;> simpa [hy] using hcol
            · simpa [hyw] using hcol
          rw [Matrix.mulVec, dotProduct]
          simp_rw [hP_entry]
          rw [Finset.sum_eq_single y]
          · by_cases hy : inP y <;> simp [hy]
          · intro w _ hwy; simp [Ne.symm hwy]
          · intro hc; exact absurd (Finset.mem_univ y) hc
        rw [hProw]
        by_cases hy : inP y
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hy hc]
          have hBz : (B *ᵥ (ket z).ofLp) y = B y z := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
            · simp [ket_apply]
            · intro x _ hx; simp [ket_apply, hx]
            · intro hc; exact absurd (Finset.mem_univ z) hc
          rw [hBz]
          exact hall z y hz hy
        · simp [hy]
      · simp [hz]
    obtain ⟨z₀, y₀, hz₀, hy₀, hByz⟩ := hex_zy
    -- Because B y₀ z₀ ≠ 0, rs and ss are nodup and B sends every active w to w + mask!
    have hnd_s : ss.Nodup := by
      by_contra hns
      have h0 : B *ᵥ (ket z₀).ofLp = 0 := by
        dsimp only [B]; rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec,
          annihilateProd_mulVec_ket_eq_zero ss z₀ (.inl hns), Matrix.mulVec_zero]
      have hval := congrFun h0 y₀
      have hBz : (B *ᵥ (ket z₀).ofLp) y₀ = B y₀ z₀ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z₀]
        · simp [ket_apply]
        · intro x _ hx; simp [ket_apply, hx]
        · intro hc; exact absurd (Finset.mem_univ z₀) hc
      exact hByz (hBz.symm.trans hval)
    have hnd_r : rs.Nodup := by
      by_contra hnr
      have h0 : B *ᵥ (ket z₀).ofLp = 0 := by
        dsimp only [B]; rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec]
        by_cases hocc : ∀ q ∈ ss, z₀ q = true
        · obtain ⟨s₁, _, ha⟩ := annihilateProd_mulVec_ket_of_nodup hnd_s hocc
          rw [ha, Matrix.mulVec_smul, createProd_mulVec_ket_eq_zero rs _ (.inl hnr), smul_zero]
        · push Not at hocc; obtain ⟨q, hq, hzq⟩ := hocc
          rw [annihilateProd_mulVec_ket_eq_zero ss z₀ (.inr ⟨q, hq, Bool.eq_false_iff.mpr hzq⟩),
            Matrix.mulVec_zero]
      have hval := congrFun h0 y₀
      have hBz : (B *ᵥ (ket z₀).ofLp) y₀ = B y₀ z₀ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z₀]
        · simp [ket_apply]
        · intro x _ hx; simp [ket_apply, hx]
        · intro hc; exact absurd (Finset.mem_univ z₀) hc
      exact hByz (hBz.symm.trans hval)
    -- Characterize exact support of B y w ≠ 0 for arbitrary w, y!
    have hB_support : ∀ w y : Fin n → Bool, B y w ≠ 0 →
        (∀ s ∈ ss, w s = true) ∧ (∀ r ∈ rs, (w + listMask ss) r = false) ∧
        y = w + listMask ss + listMask rs := by
      intro w y hne
      have hocc : ∀ s ∈ ss, w s = true := by
        by_contra hnot; push Not at hnot; obtain ⟨s, hs, hws⟩ := hnot
        have h0 : B *ᵥ (ket w).ofLp = 0 := by
          dsimp only [B]; rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec,
            annihilateProd_mulVec_ket_eq_zero ss w (.inr ⟨s, hs, Bool.eq_false_iff.mpr hws⟩),
            Matrix.mulVec_zero]
        have hBz : (B *ᵥ (ket w).ofLp) y = B y w := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
          · simp [ket_apply]
          · intro x _ hx; simp [ket_apply, hx]
          · intro hc; exact absurd (Finset.mem_univ w) hc
        exact hne (hBz.symm.trans (congrFun h0 y))
      obtain ⟨s₁, _, ha⟩ := annihilateProd_mulVec_ket_of_nodup hnd_s hocc
      have hemp : ∀ r ∈ rs, (w + listMask ss) r = false := by
        by_contra hnot; push Not at hnot; obtain ⟨r, hr, hwr⟩ := hnot
        have h0 : B *ᵥ (ket w).ofLp = 0 := by
          dsimp only [B]; rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec, ha,
            Matrix.mulVec_smul,
            createProd_mulVec_ket_eq_zero rs _ (.inr ⟨r, hr, Bool.eq_true_of_not_eq_false hwr⟩),
            smul_zero]
        have hBz : (B *ᵥ (ket w).ofLp) y = B y w := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
          · simp [ket_apply]
          · intro x _ hx; simp [ket_apply, hx]
          · intro hc; exact absurd (Finset.mem_univ w) hc
        exact hne (hBz.symm.trans (congrFun h0 y))
      obtain ⟨s₂, _, hc⟩ := createProd_mulVec_ket_of_nodup hnd_r hemp
      have hact : B *ᵥ (ket w).ofLp = (s₁ * s₂) • (ket (w + listMask ss + listMask rs)).ofLp := by
        dsimp only [B]
        rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul, hc,
          smul_smul]
      have hyeq : y = w + listMask ss + listMask rs := by
        by_contra hyn
        have hBz : (B *ᵥ (ket w).ofLp) y = B y w := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
          · simp [ket_apply]
          · intro x _ hx; simp [ket_apply, hx]
          · intro hc; exact absurd (Finset.mem_univ w) hc
        have h0 := congrFun hact y
        rw [hBz, Pi.smul_apply, ket_apply, ite_eq_right (fun hc ↦ absurd hc hyn), smul_zero] at h0
        exact hne h0
      exact ⟨hocc, hemp, hyeq⟩
    -- Key dichotomy: from z₀, y₀ ∈ P with B y₀ z₀ ≠ 0, prove ∀ w y, B y w ≠ 0 → (inP w ↔ inP y)!
    have hpres : ∀ w y : Fin n → Bool, B y w ≠ 0 → (inP w ↔ inP y) := by
      obtain ⟨hocc₀, hemp₀, hy₀_eq⟩ := hB_support z₀ y₀ hByz
      -- Note: (listMask ss + listMask rs) i = true iff y₀ i ≠ z₀ i, independent of w!
      have hflip : ∀ (w y : Fin n → Bool), y = w + listMask ss + listMask rs →
          ∀ i : Fin n, y i = (w i ^^ (listMask ss i ^^ listMask rs i)) := by
        intro w y hy i
        rw [hy, Pi.add_apply, Pi.add_apply]
        change ((w i ^^ listMask ss i) ^^ listMask rs i) = _
        cases w i <;> cases listMask ss i <;> cases listMask rs i <;> rfl
      rcases hz₀ with hzq | hzp <;> rcases hy₀ with hyq | hyp
      · -- Case (i): Type q → Type q ⇒ flip mask is false on ps ∪ qs
        have hnoflip : ∀ i : Fin n, i ∈ ps ∨ i ∈ qs → (listMask ss i ^^ listMask rs i) = false := by
          intro i hi
          have heq : y₀ i = z₀ i := by
            rcases hi with hip | hiq
            · rw [hyq.2 i hip, hzq.2 i hip]
            · rw [hyq.1 i hiq, hzq.1 i hiq]
          have hf := hflip z₀ y₀ hy₀_eq i
          rw [heq] at hf
          cases hz : z₀ i <;> cases hm : (listMask ss i ^^ listMask rs i) <;>
            simp [hz, hm] at hf ⊢
        intro w y hne
        obtain ⟨_, _, hyeq⟩ := hB_support w y hne
        have hsame : ∀ i : Fin n, i ∈ ps ∨ i ∈ qs → y i = w i := by
          intro i hi; rw [hflip w y hyeq i, hnoflip i hi]; cases w i <;> rfl
        have hiff1 : ((∀ q ∈ qs, w q = true) ∧ (∀ p ∈ ps, w p = false)) ↔
            ((∀ q ∈ qs, y q = true) ∧ (∀ p ∈ ps, y p = false)) := by
          constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun q hq ↦ ?_, fun p hp ↦ ?_⟩
          · rw [hsame q (.inr hq)]; exact h1 q hq
          · rw [hsame p (.inl hp)]; exact h2 p hp
          · rw [← hsame q (.inr hq)]; exact h1 q hq
          · rw [← hsame p (.inl hp)]; exact h2 p hp
        have hiff2 : ((∀ p ∈ ps, w p = true) ∧ (∀ q ∈ qs, w q = false)) ↔
            ((∀ p ∈ ps, y p = true) ∧ (∀ q ∈ qs, y q = false)) := by
          constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
          · rw [hsame p (.inl hp)]; exact h1 p hp
          · rw [hsame q (.inr hq)]; exact h2 q hq
          · rw [← hsame p (.inl hp)]; exact h1 p hp
          · rw [← hsame q (.inr hq)]; exact h2 q hq
        exact or_congr hiff1 hiff2
      · -- Case (iii): Type q → Type p ⇒ qs ⊆ ss and ps ⊆ rs \ ss, so every active w is Type q
        -- and its image y is Type p!
        have hq_in_s : ∀ q ∈ qs, q ∈ ss := by
          intro q hq
          have hf := hflip z₀ y₀ hy₀_eq q
          rw [hzq.1 q hq, hyp.2 q hq] at hf
          have hm : (listMask ss q ^^ listMask rs q) = true := by
            cases h1 : (listMask ss q ^^ listMask rs q) <;> simp [h1] at hf ⊢
          rw [listMask_apply_of_nodup hnd_s, listMask_apply_of_nodup hnd_r] at hm
          by_contra hqns
          have hqr : q ∈ rs := by
            by_contra hqnr; simp [hqns, hqnr] at hm
          have := hemp₀ q hqr
          rw [Pi.add_apply, listMask_apply_of_nodup hnd_s] at this
          change (z₀ q ^^ decide (q ∈ ss)) = false at this
          simp [hzq.1 q hq, hqns] at this
        have hp_in_r : ∀ p ∈ ps, p ∈ rs ∧ p ∉ ss := by
          intro p hp
          have hpns : p ∉ ss := fun hps ↦ by
            have := hocc₀ p hps; simp [hzq.2 p hp] at this
          have hf := hflip z₀ y₀ hy₀_eq p
          rw [hzq.2 p hp, hyp.1 p hp] at hf
          have hm : (listMask ss p ^^ listMask rs p) = true := by
            cases h1 : (listMask ss p ^^ listMask rs p) <;> simp [h1] at hf ⊢
          rw [listMask_apply_of_nodup hnd_s, listMask_apply_of_nodup hnd_r] at hm
          have hpr : p ∈ rs := by by_contra hpnr; simp [hpns, hpnr] at hm
          exact ⟨hpr, hpns⟩
        have hq_not_r : ∀ q ∈ qs, q ∉ rs := by
          intro q hq hqr
          have hf := hflip z₀ y₀ hy₀_eq q
          rw [hzq.1 q hq, hyp.2 q hq, listMask_apply_of_nodup hnd_s,
            listMask_apply_of_nodup hnd_r] at hf
          simp [hq_in_s q hq, hqr] at hf
        intro w y hne
        obtain ⟨hocc, hemp, hyeq⟩ := hB_support w y hne
        have hw_in : inP w := .inl ⟨fun q hq ↦ hocc q (hq_in_s q hq), fun p hp ↦ by
          obtain ⟨hpr, hpns⟩ := hp_in_r p hp
          have := hemp p hpr
          rw [Pi.add_apply, listMask_apply_of_nodup hnd_s] at this
          change (w p ^^ decide (p ∈ ss)) = false at this
          simpa [hpns] using this⟩
        have hy_in : inP y := .inr ⟨fun p hp ↦ by
          obtain ⟨hpr, hpns⟩ := hp_in_r p hp
          have hwp : w p = false := by
            have := hemp p hpr
            rw [Pi.add_apply, listMask_apply_of_nodup hnd_s] at this
            change (w p ^^ decide (p ∈ ss)) = false at this
            simpa [hpns] using this
          rw [hflip w y hyeq p, listMask_apply_of_nodup hnd_s, listMask_apply_of_nodup hnd_r]
          simp [hwp, hpns, hpr], fun q hq ↦ by
          rw [hflip w y hyeq q, listMask_apply_of_nodup hnd_s, listMask_apply_of_nodup hnd_r]
          simp [hocc q (hq_in_s q hq), hq_in_s q hq, hq_not_r q hq]⟩
        exact ⟨fun _ ↦ hy_in, fun _ ↦ hw_in⟩
      · -- Case (iv): Type p → Type q (symmetric to Case (iii))
        have hp_in_s : ∀ p ∈ ps, p ∈ ss := by
          intro p hp
          have hf := hflip z₀ y₀ hy₀_eq p
          rw [hzp.1 p hp, hyq.2 p hp] at hf
          have hm : (listMask ss p ^^ listMask rs p) = true := by
            cases h1 : (listMask ss p ^^ listMask rs p) <;> simp [h1] at hf ⊢
          rw [listMask_apply_of_nodup hnd_s, listMask_apply_of_nodup hnd_r] at hm
          by_contra hpns
          have hpr : p ∈ rs := by by_contra hpnr; simp [hpns, hpnr] at hm
          have := hemp₀ p hpr
          rw [Pi.add_apply, listMask_apply_of_nodup hnd_s] at this
          change (z₀ p ^^ decide (p ∈ ss)) = false at this
          simp [hzp.1 p hp, hpns] at this
        have hq_in_r : ∀ q ∈ qs, q ∈ rs ∧ q ∉ ss := by
          intro q hq
          have hqns : q ∉ ss := fun hqs ↦ by
            have := hocc₀ q hqs; simp [hzp.2 q hq] at this
          have hf := hflip z₀ y₀ hy₀_eq q
          rw [hzp.2 q hq, hyq.1 q hq] at hf
          have hm : (listMask ss q ^^ listMask rs q) = true := by
            cases h1 : (listMask ss q ^^ listMask rs q) <;> simp [h1] at hf ⊢
          rw [listMask_apply_of_nodup hnd_s, listMask_apply_of_nodup hnd_r] at hm
          have hqr : q ∈ rs := by by_contra hqnr; simp [hqns, hqnr] at hm
          exact ⟨hqr, hqns⟩
        have hp_not_r : ∀ p ∈ ps, p ∉ rs := by
          intro p hp hpr
          have hf := hflip z₀ y₀ hy₀_eq p
          rw [hzp.1 p hp, hyq.2 p hp, listMask_apply_of_nodup hnd_s,
            listMask_apply_of_nodup hnd_r] at hf
          simp [hp_in_s p hp, hpr] at hf
        intro w y hne
        obtain ⟨hocc, hemp, hyeq⟩ := hB_support w y hne
        have hw_in : inP w := .inr ⟨fun p hp ↦ hocc p (hp_in_s p hp), fun q hq ↦ by
          obtain ⟨hqr, hqns⟩ := hq_in_r q hq
          have := hemp q hqr
          rw [Pi.add_apply, listMask_apply_of_nodup hnd_s] at this
          change (w q ^^ decide (q ∈ ss)) = false at this
          simpa [hqns] using this⟩
        have hy_in : inP y := .inl ⟨fun q hq ↦ by
          obtain ⟨hqr, hqns⟩ := hq_in_r q hq
          have hwq : w q = false := by
            have := hemp q hqr
            rw [Pi.add_apply, listMask_apply_of_nodup hnd_s] at this
            change (w q ^^ decide (q ∈ ss)) = false at this
            simpa [hqns] using this
          rw [hflip w y hyeq q, listMask_apply_of_nodup hnd_s, listMask_apply_of_nodup hnd_r]
          simp [hwq, hqns, hqr], fun p hp ↦ by
          rw [hflip w y hyeq p, listMask_apply_of_nodup hnd_s, listMask_apply_of_nodup hnd_r]
          simp [hocc p (hp_in_s p hp), hp_in_s p hp, hp_not_r p hp]⟩
        exact ⟨fun _ ↦ hy_in, fun _ ↦ hw_in⟩
      · -- Case (ii): Type p → Type p ⇒ flip mask is false on ps ∪ qs
        have hnoflip : ∀ i : Fin n, i ∈ ps ∨ i ∈ qs → (listMask ss i ^^ listMask rs i) = false := by
          intro i hi
          have heq : y₀ i = z₀ i := by
            rcases hi with hip | hiq
            · rw [hyp.1 i hip, hzp.1 i hip]
            · rw [hyp.2 i hiq, hzp.2 i hiq]
          have hf := hflip z₀ y₀ hy₀_eq i
          rw [heq] at hf
          cases hz : z₀ i <;> cases hm : (listMask ss i ^^ listMask rs i) <;>
            simp [hz, hm] at hf ⊢
        intro w y hne
        obtain ⟨_, _, hyeq⟩ := hB_support w y hne
        have hsame : ∀ i : Fin n, i ∈ ps ∨ i ∈ qs → y i = w i := by
          intro i hi; rw [hflip w y hyeq i, hnoflip i hi]; cases w i <;> rfl
        have hiff1 : ((∀ q ∈ qs, w q = true) ∧ (∀ p ∈ ps, w p = false)) ↔
            ((∀ q ∈ qs, y q = true) ∧ (∀ p ∈ ps, y p = false)) := by
          constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun q hq ↦ ?_, fun p hp ↦ ?_⟩
          · rw [hsame q (.inr hq)]; exact h1 q hq
          · rw [hsame p (.inl hp)]; exact h2 p hp
          · rw [← hsame q (.inr hq)]; exact h1 q hq
          · rw [← hsame p (.inl hp)]; exact h2 p hp
        have hiff2 : ((∀ p ∈ ps, w p = true) ∧ (∀ q ∈ qs, w q = false)) ↔
            ((∀ p ∈ ps, y p = true) ∧ (∀ q ∈ qs, y q = false)) := by
          constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
          · rw [hsame p (.inl hp)]; exact h1 p hp
          · rw [hsame q (.inr hq)]; exact h2 q hq
          · rw [← hsame p (.inl hp)]; exact h1 p hp
          · rw [← hsame q (.inr hq)]; exact h2 q hq
        exact or_congr hiff1 hiff2
    -- Conclude Q * B * P = 0 and P * B * Q = 0 from hpres!
    have hdiag_apply : ∀ (D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (f : (Fin n → Bool) → ℂ),
        (∀ z, D *ᵥ (ket z).ofLp = f z • (ket z).ofLp) →
        ∀ (v : (Fin n → Bool) → ℂ) (y : Fin n → Bool), (D *ᵥ v) y = f y * v y := by
      intro D f hDf v y
      have hD_entry : ∀ w, D y w = if y = w then f y else 0 := by
        intro w
        have hcol := congrFun (hDf w) y
        have hmul : (D *ᵥ (ket w).ofLp) y = D y w := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
          · simp [ket_apply]
          · intro x _ hx; simp [ket_apply, hx]
          · intro hc; exact absurd (Finset.mem_univ w) hc
        rw [hmul, Pi.smul_apply, ket_apply, smul_eq_mul] at hcol
        by_cases hyw : y = w
        · subst hyw; simpa using hcol
        · simpa [hyw] using hcol
      rw [Matrix.mulVec, dotProduct]
      simp_rw [hD_entry]
      rw [Finset.sum_eq_single y]
      · simp
      · intro w _ hwy; simp [Ne.symm hwy]
      · intro hc; exact absurd (Finset.mem_univ y) hc
    have hQBP : Q * B * P = 0 := by
      refine matrix_eq_of_mulVec_ket fun w ↦ ?_
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_ket w]
      by_cases hw : inP w
      · simp only [hw, ite_true, one_smul]
        ext y
        rw [Pi.zero_apply, hdiag_apply Q _ hQ_ket]
        by_cases hy : inP y
        · simp [hy]
        · have hByw : B y w = 0 := by
            by_contra hne; exact hy ((hpres w y hne).mp hw)
          have hBz : (B *ᵥ (ket w).ofLp) y = B y w := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
            · simp [ket_apply]
            · intro x _ hx; simp [ket_apply, hx]
            · intro hc; exact absurd (Finset.mem_univ w) hc
          rw [hBz, hByw, mul_zero]
      · simp [hw]
    have hPBQ : P * B * Q = 0 := by
      refine matrix_eq_of_mulVec_ket fun w ↦ ?_
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ_ket w]
      by_cases hw : inP w
      · simp [hw]
      · simp only [hw, ite_false, one_smul]
        ext y
        rw [Pi.zero_apply, hdiag_apply P _ hP_ket]
        by_cases hy : inP y
        · have hByw : B y w = 0 := by
            by_contra hne; exact hw ((hpres w y hne).mpr hy)
          have hBz : (B *ᵥ (ket w).ofLp) y = B y w := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
            · simp [ket_apply]
            · intro x _ hx; simp [ket_apply, hx]
            · intro hc; exact absurd (Finset.mem_univ w) hc
          rw [hBz, hByw, mul_zero]
        · simp [hy]
    exact ⟨hQBP, hPBQ, fun θ ↦ bch_of_cube_eq_neg_case2 hA3 hQBP hPBQ θ⟩

/-! ### Particle-number and `S_z` symmetry preservation (`main.tex:372`) -/

/-- Helper: a single creation operator raises `occupationCount` by `1` on an unoccupied mode. -/
private lemma occupationCount_add_singleBit_of_false {n : ℕ} {z : Fin n → Bool} {p : Fin n}
    (hp : z p = false) :
    occupationCount (z + singleBit p) = occupationCount z + 1 := by
  rw [occupationCount_eq_card, occupationCount_eq_card]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ (z + singleBit p) j = true) =
      insert p (Finset.univ.filter fun j : Fin n ↦ z j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [bit_add_singleBit]
    by_cases hjp : j = p
    · subst hjp; simp [hp]
    · simp [hjp]
  have hnotmem : p ∉ Finset.univ.filter (fun j : Fin n ↦ z j = true) := by
    simp [hp]
  rw [hfilt, Finset.card_insert_of_notMem hnotmem]

private lemma occupationCount_add_singleBit_of_true {n : ℕ} {z : Fin n → Bool} {p : Fin n}
    (hp : z p = true) :
    occupationCount (z + singleBit p) + 1 = occupationCount z := by
  have hfalse : (z + singleBit p) p = false := by
    rw [bit_add_singleBit]; simp [hp]
  have h := occupationCount_add_singleBit_of_false hfalse
  rw [add_assoc, Cslib.BitString.add_self, add_zero] at h
  exact h.symm

private lemma occupationCount_createProd {n : ℕ} {ps : List (Fin n)} (hnd : ps.Nodup)
    {z : Fin n → Bool} (hemp : ∀ p ∈ ps, z p = false) :
    occupationCount (z + listMask ps) = occupationCount z + ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hzp : (z + listMask ps) p = false := by
      rw [Pi.add_apply, listMask_apply_of_nodup hnd.2]
      change (z p ^^ decide (p ∈ ps)) = false
      simp [hemp p (by simp), hnd.1]
    rw [listMask_cons, add_comm (singleBit p), ← add_assoc,
      occupationCount_add_singleBit_of_false hzp, ih hnd.2 (fun x hx ↦ hemp x (by simp [hx])),
      List.length_cons]
    omega

private lemma occupationCount_annihilateProd {n : ℕ} {qs : List (Fin n)} (hnd : qs.Nodup)
    {z : Fin n → Bool} (hocc : ∀ q ∈ qs, z q = true) :
    occupationCount (z + listMask qs) + qs.length = occupationCount z := by
  induction qs generalizing z with
  | nil => simp
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    have hzq : z q = true := hocc q (by simp)
    have hocc' : ∀ x ∈ qs, (z + singleBit q) x = true := by
      intro x hx
      have hne : x ≠ q := fun h ↦ hnd.1 (h ▸ hx)
      rw [bit_add_singleBit]; simp [hocc x (by simp [hx]), hne]
    have h1 := ih hnd.2 hocc'
    have h2 := occupationCount_add_singleBit_of_true hzq
    rw [listMask_cons, ← add_assoc, List.length_cons]
    omega

/-- Any particle-conserving excitation operator (`ps.length = qs.length`) commutes with
`totalNumberOp n` (`main.tex:372`). -/
theorem commutator_fermionExcitation_totalNumberOp {n : ℕ} {ps qs : List (Fin n)}
    (hlen : ps.length = qs.length) :
    commutator (fermionExcitation ps qs) (totalNumberOp n) = 0 := by
  rw [commutator_eq_sub, sub_eq_zero]
  refine matrix_eq_of_mulVec_ket fun z ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, totalNumberOp_mulVec_ket,
    Matrix.mulVec_smul]
  rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec]
  by_cases hq : qs.Nodup ∧ ∀ q ∈ qs, z q = true
  · obtain ⟨s₁, _, ha⟩ := annihilateProd_mulVec_ket_of_nodup hq.1 hq.2
    rw [ha, Matrix.mulVec_smul]
    by_cases hp : ps.Nodup ∧ ∀ p ∈ ps, (z + listMask qs) p = false
    · obtain ⟨s₂, _, hc⟩ := createProd_mulVec_ket_of_nodup hp.1 hp.2
      rw [hc, Matrix.mulVec_smul, Matrix.mulVec_smul, totalNumberOp_mulVec_ket]
      simp only [smul_smul]
      congr 1
      have hcnt1 := occupationCount_annihilateProd hq.1 hq.2
      have hcnt2 := occupationCount_createProd hp.1 hp.2
      have hcnt : occupationCount (z + listMask qs + listMask ps) = occupationCount z := by
        omega
      rw [hcnt]; ring
    · have hzero : createProd ps *ᵥ (ket (z + listMask qs)).ofLp = 0 := by
        apply createProd_mulVec_ket_eq_zero
        by_cases hnd : ps.Nodup
        · right; by_contra hall; push Not at hall
          exact hp ⟨hnd, fun p hp' ↦ Bool.eq_false_iff.mpr (hall p hp')⟩
        · exact .inl hnd
      rw [hzero, smul_zero, Matrix.mulVec_zero, smul_zero]
  · have hzero : annihilateProd qs *ᵥ (ket z).ofLp = 0 := by
      apply annihilateProd_mulVec_ket_eq_zero
      by_cases hnd : qs.Nodup
      · right; by_contra hall; push Not at hall
        exact hq ⟨hnd, fun q hq' ↦ Bool.eq_true_of_not_eq_false (hall q hq')⟩
      · exact .inl hnd
    rw [hzero, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]

/-- **Particle-number symmetry preservation (`main.tex:372`)**: for any pure excitation
`IsPureExcitation ps qs`, the fermionic Givens unitary `e^{θ Â}` commutes with `totalNumberOp n`,
so `e^{-θ Â} H e^{θ Â}` commutes with `totalNumberOp n` whenever `H` does. -/
theorem commutator_fermionUnitary_totalNumberOp {n : ℕ} {ps qs : List (Fin n)}
    (h : IsPureExcitation ps qs) (θ : ℝ) :
    commutator (NormedSpace.exp ((θ : ℂ) • fermionAntiHerm ps qs)) (totalNumberOp n) = 0 := by
  have hA3 := fermionAntiHerm_cube_eq_neg h
  have hE := sub_eq_zero.mp (commutator_fermionExcitation_totalNumberOp h.len_eq)
  have hEd : (fermionExcitation ps qs)ᴴ * totalNumberOp n =
      totalNumberOp n * (fermionExcitation ps qs)ᴴ := by
    rw [fermionExcitation_conjTranspose]
    exact sub_eq_zero.mp (commutator_fermionExcitation_totalNumberOp h.len_eq.symm)
  have hA : fermionAntiHerm ps qs * totalNumberOp n = totalNumberOp n * fermionAntiHerm ps qs := by
    rw [fermionAntiHerm_eq_sub, Matrix.sub_mul, Matrix.mul_sub, hE, hEd]
  have hA2 : (fermionAntiHerm ps qs * fermionAntiHerm ps qs) * totalNumberOp n =
      totalNumberOp n * (fermionAntiHerm ps qs * fermionAntiHerm ps qs) := by
    rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  rw [exp_smul_of_cube_eq_neg hA3 θ, commutator_eq_sub, sub_eq_zero]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    hA, hA2]

private lemma spinSum_add_singleBit_of_false {n : ℕ} (spin : Fin n → Bool)
    {z : Fin n → Bool} {p : Fin n} (hp : z p = false) :
    (∑ j : Fin n, if (z + singleBit p) j = true then (signVal (spin j) : ℂ) else 0) =
      (∑ j : Fin n, if z j = true then (signVal (spin j) : ℂ) else 0) +
        (signVal (spin p) : ℂ) := by
  have hterm : ∀ j : Fin n,
      (if (z + singleBit p) j = true then (signVal (spin j) : ℂ) else 0) =
        (if z j = true then (signVal (spin j) : ℂ) else 0) +
        (if j = p then (signVal (spin p) : ℂ) else 0) := by
    intro j
    by_cases hjp : j = p
    · subst hjp
      have hzp : (z + singleBit j) j = true := by
        rw [bit_add_singleBit]; simp [hp]
      simp [hzp, hp]
    · have hsame : (z + singleBit p) j = z j := by
        rw [bit_add_singleBit]; simp [hjp]
      simp [hsame, hjp]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp

private lemma spinSum_add_singleBit_of_true {n : ℕ} (spin : Fin n → Bool)
    {z : Fin n → Bool} {p : Fin n} (hp : z p = true) :
    (∑ j : Fin n, if (z + singleBit p) j = true then (signVal (spin j) : ℂ) else 0) +
      (signVal (spin p) : ℂ) =
      ∑ j : Fin n, if z j = true then (signVal (spin j) : ℂ) else 0 := by
  have hfalse : (z + singleBit p) p = false := by
    rw [bit_add_singleBit]; simp [hp]
  have h := spinSum_add_singleBit_of_false spin hfalse
  rw [add_assoc, Cslib.BitString.add_self, add_zero] at h
  exact h.symm

private lemma spinSum_createProd {n : ℕ} (spin : Fin n → Bool) {ps : List (Fin n)}
    (hnd : ps.Nodup) {z : Fin n → Bool} (hemp : ∀ p ∈ ps, z p = false) :
    (∑ j : Fin n, if (z + listMask ps) j = true then (signVal (spin j) : ℂ) else 0) =
      (∑ j : Fin n, if z j = true then (signVal (spin j) : ℂ) else 0) +
        (ps.map fun p ↦ (signVal (spin p) : ℂ)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hzp : (z + listMask ps) p = false := by
      rw [Pi.add_apply, listMask_apply_of_nodup hnd.2]
      change (z p ^^ decide (p ∈ ps)) = false
      simp [hemp p (by simp), hnd.1]
    rw [listMask_cons, add_comm (singleBit p), ← add_assoc,
      spinSum_add_singleBit_of_false spin hzp, ih hnd.2 (fun x hx ↦ hemp x (by simp [hx])),
      List.map_cons, List.sum_cons]
    ring

private lemma spinSum_annihilateProd {n : ℕ} (spin : Fin n → Bool) {qs : List (Fin n)}
    (hnd : qs.Nodup) {z : Fin n → Bool} (hocc : ∀ q ∈ qs, z q = true) :
    (∑ j : Fin n, if (z + listMask qs) j = true then (signVal (spin j) : ℂ) else 0) +
      (qs.map fun q ↦ (signVal (spin q) : ℂ)).sum =
      ∑ j : Fin n, if z j = true then (signVal (spin j) : ℂ) else 0 := by
  induction qs generalizing z with
  | nil => simp
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    have hzq : z q = true := hocc q (by simp)
    have hocc' : ∀ x ∈ qs, (z + singleBit q) x = true := by
      intro x hx
      have hne : x ≠ q := fun h ↦ hnd.1 (h ▸ hx)
      rw [bit_add_singleBit]; simp [hocc x (by simp [hx]), hne]
    have h1 := ih hnd.2 hocc'
    have h2 := spinSum_add_singleBit_of_true spin hzq
    rw [listMask_cons, ← add_assoc, List.map_cons, List.sum_cons]
    linear_combination h1 + h2

/-- Any spin-conserving excitation operator (`∑_{p ∈ ps} s(p) = ∑_{q ∈ qs} s(q)`) commutes with
`spinZOp spin` (`main.tex:372`). -/
theorem commutator_fermionExcitation_spinZOp {n : ℕ} (spin : Fin n → Bool)
    {ps qs : List (Fin n)}
    (hspin : (ps.map fun p ↦ (signVal (spin p) : ℂ)).sum =
      (qs.map fun q ↦ (signVal (spin q) : ℂ)).sum) :
    commutator (fermionExcitation ps qs) (spinZOp spin) = 0 := by
  rw [commutator_eq_sub, sub_eq_zero]
  refine matrix_eq_of_mulVec_ket fun z ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, spinZOp_mulVec_ket, Matrix.mulVec_smul]
  rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec]
  by_cases hq : qs.Nodup ∧ ∀ q ∈ qs, z q = true
  · obtain ⟨s₁, _, ha⟩ := annihilateProd_mulVec_ket_of_nodup hq.1 hq.2
    rw [ha, Matrix.mulVec_smul]
    by_cases hp : ps.Nodup ∧ ∀ p ∈ ps, (z + listMask qs) p = false
    · obtain ⟨s₂, _, hc⟩ := createProd_mulVec_ket_of_nodup hp.1 hp.2
      rw [hc, Matrix.mulVec_smul, Matrix.mulVec_smul, spinZOp_mulVec_ket]
      simp only [smul_smul]
      congr 1
      have h1 := spinSum_annihilateProd spin hq.1 hq.2
      have h2 := spinSum_createProd spin hp.1 hp.2
      have hsum_eq :
          (∑ j : Fin n,
              if (z + listMask qs + listMask ps) j = true then (signVal (spin j) : ℂ) else 0) =
            ∑ j : Fin n, if z j = true then (signVal (spin j) : ℂ) else 0 := by
        linear_combination h2 + h1 + hspin
      rw [hsum_eq]; ring
    · have hzero : createProd ps *ᵥ (ket (z + listMask qs)).ofLp = 0 := by
        apply createProd_mulVec_ket_eq_zero
        by_cases hnd : ps.Nodup
        · right; by_contra hall; push Not at hall
          exact hp ⟨hnd, fun p hp' ↦ Bool.eq_false_iff.mpr (hall p hp')⟩
        · exact .inl hnd
      rw [hzero, smul_zero, Matrix.mulVec_zero, smul_zero]
  · have hzero : annihilateProd qs *ᵥ (ket z).ofLp = 0 := by
      apply annihilateProd_mulVec_ket_eq_zero
      by_cases hnd : qs.Nodup
      · right; by_contra hall; push Not at hall
        exact hq ⟨hnd, fun q hq' ↦ Bool.eq_true_of_not_eq_false (hall q hq')⟩
      · exact .inl hnd
    rw [hzero, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]

/-- **`S_z` symmetry preservation (`main.tex:372`)**: for any spin-conserving pure excitation,
the fermionic Givens unitary `e^{θ Â}` commutes with `spinZOp spin`. -/
theorem commutator_fermionUnitary_spinZOp {n : ℕ} (spin : Fin n → Bool)
    {ps qs : List (Fin n)} (h : IsPureExcitation ps qs)
    (hspin : (ps.map fun p ↦ (signVal (spin p) : ℂ)).sum =
      (qs.map fun q ↦ (signVal (spin q) : ℂ)).sum) (θ : ℝ) :
    commutator (NormedSpace.exp ((θ : ℂ) • fermionAntiHerm ps qs)) (spinZOp spin) = 0 := by
  have hA3 := fermionAntiHerm_cube_eq_neg h
  have hE := sub_eq_zero.mp (commutator_fermionExcitation_spinZOp spin hspin)
  have hEd : (fermionExcitation ps qs)ᴴ * spinZOp spin =
      spinZOp spin * (fermionExcitation ps qs)ᴴ := by
    rw [fermionExcitation_conjTranspose]
    exact sub_eq_zero.mp (commutator_fermionExcitation_spinZOp spin hspin.symm)
  have hA : fermionAntiHerm ps qs * spinZOp spin = spinZOp spin * fermionAntiHerm ps qs := by
    rw [fermionAntiHerm_eq_sub, Matrix.sub_mul, Matrix.mul_sub, hE, hEd]
  have hA2 : (fermionAntiHerm ps qs * fermionAntiHerm ps qs) * spinZOp spin =
      spinZOp spin * (fermionAntiHerm ps qs * fermionAntiHerm ps qs) := by
    rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  rw [exp_smul_of_cube_eq_neg hA3 θ, commutator_eq_sub, sub_eq_zero]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    hA, hA2]


end Papers.arxiv_2603_08025
