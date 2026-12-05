module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "The QAOA on the ring of
   disagrees", arXiv:2606.29562, https://arxiv.org/abs/2606.29562. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2606_29562.LaurentDefs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QAOA on the Ring of Disagrees

This module sets up the core quantum-mechanical and Laurent-polynomial definitions for the
formalization of Kunal Marwaha, *"The QAOA on the ring of disagrees"* (`arXiv:2606.29562`):

- Single-site Pauli operators $X_i, Y_i, Z_i$ on the $n$-qubit space `Cslib.Quantum.Qubits n`,
  lifting `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`.
- The ring-of-disagrees cost Hamiltonian $H_C = \sum_{i=1}^n \frac{1}{2}(I - Z_i Z_{i+1})$,
  Ising coupling sum $\tilde{H}_C = \sum_{i=1}^n Z_i Z_{i+1}$, and mixer Hamiltonian
  $H_M = \sum_{i=1}^n X_i$ (with indices modulo $n$).
- The depth-$p$ QAOA state $\ket{\vec{\gamma}, \vec{\beta}}$, cost expectation
  $\bra{\vec{\gamma}, \vec{\beta}} H_C \ket{\vec{\gamma}, \vec{\beta}}$, and cut fraction.
- The single-qubit Hamiltonian $h_c(\theta) = X \cos \theta + Z \sin \theta$, Pauli rotations
  $R_P(\phi) = e^{-i \phi P}$, and single-qubit QAOA state $\ket{\chi(\theta)}$.
- Laurent polynomial degree (`laurentDegree`), the QSP Laurent-pair class $\mathcal{S}_r$
  (`laurentPairClass`, `main.tex` `\label{eq:S-n}`), and the amplitude Laurent polynomial $F(z)$.
- General matrix-exponential identities for involutions ($e^{-i \phi P} = \cos \phi \, I -
  i \sin \phi \, P$) and cut-size upper bounds on even and odd cycles.
-/

public section

namespace Papers.arxiv_2606_29562

open Complex Finset Matrix NormedSpace
open scoped BigOperators ComplexConjugate InnerProductSpace LaurentPolynomial

/-! ### 1. Matrix exponential identities for involutions and Hermitian matrices -/

/-- For an idempotent matrix `E * E = E` over `ℂ`, `exp (a • E) = 1 + (exp a - 1) • E`. -/
theorem exp_smul_of_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℂ) {E : Matrix ι ι ℂ} (hE : E * E = E) :
    NormedSpace.exp (a • E) = 1 + (Complex.exp a - 1) • E := by
  have hpow : ∀ k : ℕ, (a • E) ^ (k + 1) = (a ^ (k + 1)) • E := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, hE, ← pow_succ]
  open scoped Matrix.Norms.Operator in
  exact
    (by
      have hsum :
          HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • (a • E) ^ n)
            (NormedSpace.exp (a • E)) :=
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (a • E)
      have hcsum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) * a ^ n) (Complex.exp a) := by
        have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a
        simpa [Complex.exp_eq_exp_ℂ] using h
      have hshift :
          HasSum (fun k : ℕ ↦ ((Nat.factorial (k + 1) : ℂ)⁻¹) * a ^ (k + 1))
            (Complex.exp a - 1) := by
        have h1 :=
          (hasSum_nat_add_iff' (f := fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) * a ^ n) 1).mpr hcsum
        simpa using h1
      have hsmul :
          HasSum (fun k : ℕ ↦ (((Nat.factorial (k + 1) : ℂ)⁻¹) * a ^ (k + 1)) • E)
            ((Complex.exp a - 1) • E) :=
        hshift.smul_const E
      have htarget :
          HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • (a • E) ^ n)
            (1 + (Complex.exp a - 1) • E) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
          one_smul, add_sub_cancel_left]
        convert hsmul using 1
        ext k
        rw [hpow k, smul_smul]
      exact hsum.unique htarget)

/-- Euler's formula for any matrix involution `P * P = 1`:
`exp ((-i * φ) • P) = cos φ • 1 - (i * sin φ) • P`. -/
theorem exp_neg_I_smul_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = 1) (φ : ℝ) :
    NormedSpace.exp ((-Complex.I * (φ : ℂ)) • P) =
      (Real.cos φ : ℂ) • (1 : Matrix ι ι ℂ) - (Complex.I * (Real.sin φ : ℂ)) • P := by
  let Pp : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • (1 + P)
  let Pm : Matrix ι ι ℂ := ((2 : ℂ)⁻¹) • (1 - P)
  have hPp : Pp * Pp = Pp := by
    dsimp only [Pp]
    simp only [smul_mul_smul_comm, mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, hP]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPm : Pm * Pm = Pm := by
    dsimp only [Pm]
    simp only [smul_mul_smul_comm, mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one, hP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hPpm : Pp * Pm = 0 := by
    dsimp only [Pp, Pm]
    simp only [smul_mul_smul_comm, mul_sub, add_mul, Matrix.one_mul, Matrix.mul_one, hP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hPmp : Pm * Pp = 0 := by
    dsimp only [Pp, Pm]
    simp only [smul_mul_smul_comm, mul_add, sub_mul, Matrix.one_mul, Matrix.mul_one, hP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hsplit : (-Complex.I * (φ : ℂ)) • P =
      (-Complex.I * (φ : ℂ)) • Pp + (Complex.I * (φ : ℂ)) • Pm := by
    dsimp only [Pp, Pm]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-Complex.I * (φ : ℂ)) • Pp) ((Complex.I * (φ : ℂ)) • Pm) := by
    simp only [Commute, SemiconjBy, smul_mul_smul_comm, hPpm, hPmp, smul_zero]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm,
    exp_smul_of_idempotent _ hPp, exp_smul_of_idempotent _ hPm]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_smul_comm, hPpm, smul_zero,
    add_zero]
  have hcos : (Real.cos φ : ℂ) = (Complex.exp (-(φ : ℂ) * Complex.I) +
      Complex.exp ((φ : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring
  have hsin : (Real.sin φ : ℂ) = (Complex.exp ((φ : ℂ) * Complex.I) -
      Complex.exp (-(φ : ℂ) * Complex.I)) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    field_simp [hI]
    linear_combination
      (Complex.exp (-((φ : ℂ) * Complex.I)) - Complex.exp ((φ : ℂ) * Complex.I)) * hI2
  have he1 : -Complex.I * (φ : ℂ) = -(φ : ℂ) * Complex.I := by ring
  have he2 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := by ring
  rw [he1, he2, hcos, hsin]
  dsimp only [Pp, Pm]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- For a Hermitian matrix `H`, `exp ((-i * t) • H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ = 1
  have hconj : ((-Complex.I * (t : ℂ)) • H)ᴴ = (Complex.I * (t : ℂ)) • H := by
    rw [Matrix.conjTranspose_smul, hH.eq]
    congr 1
    simp
  have hneg : ((-Complex.I * (t : ℂ)) • H)ᴴ = -((-Complex.I * (t : ℂ)) • H) := by
    rw [hconj, ← neg_smul]
    congr 1
    ring
  rw [← Matrix.exp_conjTranspose, hneg]
  have hcomm : Commute ((-Complex.I * (t : ℂ)) • H) (-((-Complex.I * (t : ℂ)) • H)) :=
    Commute.neg_right rfl
  rw [← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel, NormedSpace.exp_zero]

/-- Conjugation by a unitary `U` preserves the matrix exponential:
`exp (U * A * Uᴴ) = U * exp A * Uᴴ`. -/
theorem exp_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    NormedSpace.exp (U * A * Uᴴ) = U * NormedSpace.exp A * Uᴴ := by
  have hmul : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hmul' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  let u : (Matrix ι ι ℂ)ˣ := ⟨U, Uᴴ, hmul, hmul'⟩
  simpa [u] using Matrix.exp_units_conj u A

/-- Multiplication rule for `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin ψ = A.toEuclideanLin (B.toEuclideanLin ψ) := by
  ext i
  change ((A * B) *ᵥ ψ.ofLp) i = (A *ᵥ (B *ᵥ ψ.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Expectation value `⟪ψ, H ψ⟫_ℂ` of a Hermitian matrix is real. -/
theorem im_inner_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    (⟪ψ, H.toEuclideanLin ψ⟫_ℂ).im = 0 := by
  have hsymm : starRingEnd ℂ ⟪ψ, H.toEuclideanLin ψ⟫_ℂ = ⟪ψ, H.toEuclideanLin ψ⟫_ℂ := by
    rw [inner_conj_symm]
    have hadj : H.toEuclideanLin.adjoint = H.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hH.eq]
    rw [← LinearMap.adjoint_inner_right, hadj]
  exact Complex.conj_eq_iff_im.mp hsymm

/-- For a Hermitian matrix `H`, `((⟪ψ, H ψ⟫_ℂ).re : ℂ) = ⟪ψ, H ψ⟫_ℂ`. -/
theorem ofReal_re_inner_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    ((⟪ψ, H.toEuclideanLin ψ⟫_ℂ).re : ℂ) = ⟪ψ, H.toEuclideanLin ψ⟫_ℂ := by
  apply Complex.ext
  · simp
  · simp [im_inner_hermitian hH ψ]

/-- Identity rule for `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin ψ = ψ := by
  ext i
  change ((1 : Matrix ι ι ℂ) *ᵥ ψ.ofLp) i = ψ.ofLp i
  rw [Matrix.one_mulVec]

/-- Unitary invariance of `⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ`. -/
theorem inner_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    ⟪U.toEuclideanLin ψ, U.toEuclideanLin φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have hmul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← toEuclideanLin_mul_apply, hmul, toEuclideanLin_one_apply]

/-! ### 2. Single-site Pauli operators on `n` qubits -/

/-- Lift a single-qubit matrix `M : Matrix Bool Bool ℂ` to act on qubit `i : Fin n` of an
`n`-qubit register, acting as the identity on all other qubits. -/
noncomputable def siteOp {n : ℕ} (i : Fin n) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x ↦ if ∀ j : Fin n, j ≠ i → y j = x j then M (y i) (x i) else 0

/-- Entry formula for `siteOp`. -/
theorem siteOp_apply {n : ℕ} (i : Fin n) (M : Matrix Bool Bool ℂ) (y x : Fin n → Bool) :
    siteOp i M y x = if ∀ j : Fin n, j ≠ i → y j = x j then M (y i) (x i) else 0 := by
  rfl

/-- `siteOp i` preserves the identity matrix. -/
@[simp]
theorem siteOp_one {n : ℕ} (i : Fin n) :
    siteOp i (1 : Matrix Bool Bool ℂ) = 1 := by
  ext y x
  simp only [siteOp_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · by_cases hne : ∀ j : Fin n, j ≠ i → y j = x j
    · have hi : y i ≠ x i := by
        intro heq
        apply h
        funext j
        by_cases hj : j = i
        · exact hj ▸ heq
        · exact hne j hj
      simp [h, hi]
    · simp [hne, h]

/-- `siteOp i` preserves scalar multiplication. -/
@[simp]
theorem siteOp_smul {n : ℕ} (i : Fin n) (c : ℂ) (M : Matrix Bool Bool ℂ) :
    siteOp i (c • M) = c • siteOp i M := by
  ext y x
  simp only [siteOp_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- `siteOp i` preserves addition. -/
@[simp]
theorem siteOp_add {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i (A + B) = siteOp i A + siteOp i B := by
  ext y x
  simp only [siteOp_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `siteOp i` preserves subtraction. -/
@[simp]
theorem siteOp_sub {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i (A - B) = siteOp i A - siteOp i B := by
  ext y x
  simp only [siteOp_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- `siteOp i` preserves negation. -/
@[simp]
theorem siteOp_neg {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i (-A) = -siteOp i A := by
  ext y x
  simp only [siteOp_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- `siteOp i` preserves conjugate transpose. -/
theorem siteOp_conjTranspose {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) :
    (siteOp i A)ᴴ = siteOp i Aᴴ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, siteOp_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 fun j hj ↦ (h1 j hj).symm
  · exfalso; exact h1 fun j hj ↦ (h2 j hj).symm
  · exact star_zero ℂ

/-- `siteOp i` preserves Hermiticity. -/
theorem isHermitian_siteOp {n : ℕ} (i : Fin n) {A : Matrix Bool Bool ℂ} (hA : A.IsHermitian) :
    (siteOp i A).IsHermitian := by
  rw [Matrix.IsHermitian, siteOp_conjTranspose, hA.eq]

/-- `siteOp i` is a multiplicative homomorphism on the same site `i`. -/
theorem siteOp_mul_same {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  ext y x
  simp only [Matrix.mul_apply, siteOp_apply]
  split_ifs with h
  · have hsum :
        ∑ z : Fin n → Bool,
            (if ∀ j : Fin n, j ≠ i → y j = z j then A (y i) (z i) else 0) *
            (if ∀ j : Fin n, j ≠ i → z j = x j then B (z i) (x i) else 0) =
        ∑ b : Bool, A (y i) b * B b (x i) := by
      rw [← Finset.sum_subset (s₁ := {Function.update x i false, Function.update x i true})
        (Finset.subset_univ _)]
      · have hne : Function.update x i false ≠ Function.update x i true := by
          intro heq
          have := congr_fun heq i
          simp at this
        rw [Finset.sum_pair hne, Fintype.sum_bool]
        have hf1 : ∀ j : Fin n, j ≠ i → y j = Function.update x i false j := fun j hj ↦ by
          rw [Function.update_of_ne hj]; exact h j hj
        have hf2 : ∀ j : Fin n, j ≠ i → Function.update x i false j = x j := fun j hj ↦
          Function.update_of_ne hj _ _
        have ht1 : ∀ j : Fin n, j ≠ i → y j = Function.update x i true j := fun j hj ↦ by
          rw [Function.update_of_ne hj]; exact h j hj
        have ht2 : ∀ j : Fin n, j ≠ i → Function.update x i true j = x j := fun j hj ↦
          Function.update_of_ne hj _ _
        split_ifs
        simp only [Function.update_self]; ring
      · intro z _ hz
        by_cases hz2 : ∀ j : Fin n, j ≠ i → z j = x j
        · exfalso
          apply hz
          have hzeq : z = Function.update x i (z i) := by
            funext j
            by_cases hj : j = i
            · rw [hj, Function.update_self]
            · rw [Function.update_of_ne hj]; exact hz2 j hj
          rw [Finset.mem_insert, Finset.mem_singleton]
          cases hb : z i
          · left; rw [← hb]; exact hzeq
          · right; rw [← hb]; exact hzeq
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hz2), mul_zero]
    exact hsum
  · apply Finset.sum_eq_zero
    intro z _
    split_ifs with h1 h2
    · exact (h fun j hj ↦ (h1 j hj).trans (h2 j hj)).elim
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

/-- `siteOp i A` and `siteOp k B` commute whenever `i ≠ k`. -/
theorem commute_siteOp_of_ne {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp k B) := by
  rw [Commute, SemiconjBy]
  ext y x
  simp only [Matrix.mul_apply, siteOp_apply]
  by_cases h : ∀ j : Fin n, j ≠ i → j ≠ k → y j = x j
  · let z1 : Fin n → Bool := Function.update y i (x i)
    let z2 : Fin n → Bool := Function.update y k (x k)
    have hL :
        ∑ z : Fin n → Bool,
            (if ∀ j : Fin n, j ≠ i → y j = z j then A (y i) (z i) else 0) *
            (if ∀ j : Fin n, j ≠ k → z j = x j then B (z k) (x k) else 0) =
        A (y i) (x i) * B (y k) (x k) := by
      rw [Finset.sum_eq_single z1]
      · have hz1a : ∀ j : Fin n, j ≠ i → y j = z1 j := fun j hj ↦ by
          simp [z1, Function.update_of_ne hj]
        have hz1b : ∀ j : Fin n, j ≠ k → z1 j = x j := fun j hjk ↦ by
          by_cases hji : j = i
          · subst hji; simp [z1]
          · simp [z1, Function.update_of_ne hji, h j hji hjk]
        have hzk : z1 k = y k := Function.update_of_ne hik.symm _ _
        have hzi : z1 i = x i := Function.update_self i (x i) y
        rw [ite_eq_left_of_eq_true _ _ (eq_true hz1a), ite_eq_left_of_eq_true _ _ (eq_true hz1b),
          hzi, hzk]
      · intro z _ hzne
        split_ifs with h1 h2
        · exfalso
          apply hzne
          funext j
          by_cases hji : j = i
          · rw [hji]
            change z i = Function.update y i (x i) i
            rw [Function.update_self]; exact h2 i hik
          · change z j = Function.update y i (x i) j
            rw [Function.update_of_ne hji]; exact (h1 j hji).symm
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
      · intro hmem; exact (hmem (Finset.mem_univ z1)).elim
    have hR :
        ∑ z : Fin n → Bool,
            (if ∀ j : Fin n, j ≠ k → y j = z j then B (y k) (z k) else 0) *
            (if ∀ j : Fin n, j ≠ i → z j = x j then A (z i) (x i) else 0) =
        B (y k) (x k) * A (y i) (x i) := by
      rw [Finset.sum_eq_single z2]
      · have hz2a : ∀ j : Fin n, j ≠ k → y j = z2 j := fun j hj ↦ by
          simp [z2, Function.update_of_ne hj]
        have hz2b : ∀ j : Fin n, j ≠ i → z2 j = x j := fun j hji ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [z2]
          · simp [z2, Function.update_of_ne hjk, h j hji hjk]
        have hzi : z2 i = y i := Function.update_of_ne hik _ _
        have hzk : z2 k = x k := Function.update_self k (x k) y
        rw [ite_eq_left_of_eq_true _ _ (eq_true hz2a), ite_eq_left_of_eq_true _ _ (eq_true hz2b),
          hzk, hzi]
      · intro z _ hzne
        split_ifs with h1 h2
        · exfalso
          apply hzne
          funext j
          by_cases hjk : j = k
          · rw [hjk]
            change z k = Function.update y k (x k) k
            rw [Function.update_self]; exact h2 k hik.symm
          · change z j = Function.update y k (x k) j
            rw [Function.update_of_ne hjk]; exact (h1 j hjk).symm
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
      · intro hmem; exact (hmem (Finset.mem_univ z2)).elim
    rw [hL, hR, mul_comm]
  · have hL0 :
        ∑ z : Fin n → Bool,
            (if ∀ j : Fin n, j ≠ i → y j = z j then A (y i) (z i) else 0) *
            (if ∀ j : Fin n, j ≠ k → z j = x j then B (z k) (x k) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      split_ifs with h1 h2
      · exact (h fun j hji hjk ↦ (h1 j hji).trans (h2 j hjk)).elim
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    have hR0 :
        ∑ z : Fin n → Bool,
            (if ∀ j : Fin n, j ≠ k → y j = z j then B (y k) (z k) else 0) *
            (if ∀ j : Fin n, j ≠ i → z j = x j then A (z i) (x i) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      split_ifs with h1 h2
      · exact (h fun j hji hjk ↦ (h1 j hjk).trans (h2 j hji)).elim
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [hL0, hR0]

/-- Single-site Pauli $X_i$ acting on qubit `i` of an `n`-qubit system. -/
noncomputable def sitePauliX {n : ℕ} (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  siteOp i Cslib.Quantum.pauliX

/-- `sitePauliX i` equals `siteOp i pauliX`. -/
theorem sitePauliX_eq {n : ℕ} (i : Fin n) :
    sitePauliX i = siteOp i Cslib.Quantum.pauliX := by
  rfl

/-- Single-site Pauli $Y_i$ acting on qubit `i` of an `n`-qubit system. -/
noncomputable def sitePauliY {n : ℕ} (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  siteOp i Cslib.Quantum.pauliY

/-- `sitePauliY i` equals `siteOp i pauliY`. -/
theorem sitePauliY_eq {n : ℕ} (i : Fin n) :
    sitePauliY i = siteOp i Cslib.Quantum.pauliY := by
  rfl

/-- Single-site Pauli $Z_i$ acting on qubit `i` of an `n`-qubit system. -/
noncomputable def sitePauliZ {n : ℕ} (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  siteOp i Cslib.Quantum.pauliZ

/-- `sitePauliZ i` equals `siteOp i pauliZ`. -/
theorem sitePauliZ_eq {n : ℕ} (i : Fin n) :
    sitePauliZ i = siteOp i Cslib.Quantum.pauliZ := by
  rfl

/-- Cyclic single-qubit Pauli product `X * Y = i • Z`. -/
theorem pauliX_mul_pauliY_eq :
    Cslib.Quantum.pauliX * Cslib.Quantum.pauliY = Complex.I • Cslib.Quantum.pauliZ := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Cyclic single-qubit Pauli product `Y * Z = i • X`. -/
theorem pauliY_mul_pauliZ_eq :
    Cslib.Quantum.pauliY * Cslib.Quantum.pauliZ = Complex.I • Cslib.Quantum.pauliX := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Cyclic single-qubit Pauli product `Z * X = i • Y`. -/
theorem pauliZ_mul_pauliX_eq :
    Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX = Complex.I • Cslib.Quantum.pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Y * X = -i • Z`. -/
theorem pauliY_mul_pauliX_eq :
    Cslib.Quantum.pauliY * Cslib.Quantum.pauliX = (-Complex.I) • Cslib.Quantum.pauliZ := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `Z * Y = -i • X`. -/
theorem pauliZ_mul_pauliY_eq :
    Cslib.Quantum.pauliZ * Cslib.Quantum.pauliY = (-Complex.I) • Cslib.Quantum.pauliX := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `X * Z = -i • Y`. -/
theorem pauliX_mul_pauliZ_eq :
    Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ = (-Complex.I) • Cslib.Quantum.pauliY := by
  ext b c; cases b <;> cases c <;> simp [Matrix.mul_apply]

theorem sitePauliX_isHermitian {n : ℕ} (i : Fin n) : (sitePauliX i).IsHermitian :=
  isHermitian_siteOp i Cslib.Quantum.pauliX_isHermitian

theorem sitePauliY_isHermitian {n : ℕ} (i : Fin n) : (sitePauliY i).IsHermitian :=
  isHermitian_siteOp i Cslib.Quantum.pauliY_isHermitian

theorem sitePauliZ_isHermitian {n : ℕ} (i : Fin n) : (sitePauliZ i).IsHermitian :=
  isHermitian_siteOp i Cslib.Quantum.pauliZ_isHermitian

@[simp]
theorem sitePauliX_mul_self {n : ℕ} (i : Fin n) : sitePauliX i * sitePauliX i = 1 := by
  rw [sitePauliX, siteOp_mul_same, Cslib.Quantum.pauliX_mul_self, siteOp_one]

@[simp]
theorem sitePauliY_mul_self {n : ℕ} (i : Fin n) : sitePauliY i * sitePauliY i = 1 := by
  rw [sitePauliY, siteOp_mul_same, Cslib.Quantum.pauliY_mul_self, siteOp_one]

@[simp]
theorem sitePauliZ_mul_self {n : ℕ} (i : Fin n) : sitePauliZ i * sitePauliZ i = 1 := by
  rw [sitePauliZ, siteOp_mul_same, Cslib.Quantum.pauliZ_mul_self, siteOp_one]

/-- `sitePauliZ i` is diagonal with entry `±1` given by qubit `i`. -/
theorem sitePauliZ_eq_diagonal {n : ℕ} (i : Fin n) :
    sitePauliZ i = Matrix.diagonal fun x : Fin n → Bool ↦ if x i then (-1 : ℂ) else 1 := by
  ext y x
  simp only [sitePauliZ, siteOp_apply, Cslib.Quantum.pauliZ_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · by_cases hne : ∀ j : Fin n, j ≠ i → y j = x j
    · have hi : y i ≠ x i := by
        intro heq
        apply h
        funext j
        by_cases hj : j = i
        · exact hj ▸ heq
        · exact hne j hj
      simp [h, hi]
    · simp [hne, h]

/-- Action of `sitePauliX i` on a vector `v : (Fin n → Bool) → ℂ`: flips bit `i`. -/
@[simp]
theorem sitePauliX_mulVec {n : ℕ} (i : Fin n) (v : (Fin n → Bool) → ℂ) (y : Fin n → Bool) :
    (sitePauliX i *ᵥ v) y = v (Function.update y i (!y i)) := by
  simp only [Matrix.mulVec, dotProduct, sitePauliX, siteOp_apply, Cslib.Quantum.pauliX_apply]
  rw [Finset.sum_eq_single (Function.update y i (!y i))]
  · have h1 : ∀ j : Fin n, j ≠ i → y j = Function.update y i (!y i) j := fun j hj ↦ by
      rw [Function.update_of_ne hj]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), Function.update_self, Bool.not_not,
      ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
  · intro x _ hxne
    by_cases h1 : ∀ j : Fin n, j ≠ i → y j = x j
    · have hxi : y i = x i := by
        by_contra hneq
        apply hxne
        funext j
        by_cases hj : j = i
        · subst hj
          cases hy : y j <;> cases hx : x j <;> simp_all
        · rw [Function.update_of_ne hj]; exact (h1 j hj).symm
      have hne2 : y i ≠ !x i := by
        rw [hxi]; cases x i <;> decide
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false hne2),
        zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Action of `sitePauliZ i` on a vector `v : (Fin n → Bool) → ℂ`. -/
@[simp]
theorem sitePauliZ_mulVec {n : ℕ} (i : Fin n) (v : (Fin n → Bool) → ℂ) (y : Fin n → Bool) :
    (sitePauliZ i *ᵥ v) y = (if y i then (-1 : ℂ) else 1) * v y := by
  rw [sitePauliZ_eq_diagonal, Matrix.mulVec_diagonal]

/-! ### 3. Cycle graph QAOA Hamiltonians, states, and expectations -/

/-- Next vertex `(i + 1) mod n` along the cycle `C_n`. -/
def cycleNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩

/-- Value formula for `cycleNext i`. -/
theorem cycleNext_val {n : ℕ} (i : Fin n) : (cycleNext i).val = (i.val + 1) % n := by
  rfl

/-- `cycleNext` is a bijection on `Fin n`. -/
theorem cycleNext_bijective (n : ℕ) : Function.Bijective (cycleNext (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro i j hij
  have hval : (i.val + 1) % n = (j.val + 1) % n := congr_arg Fin.val hij
  have h1 : i.val + 1 < n ∨ i.val + 1 = n := by omega
  have h2 : j.val + 1 < n ∨ j.val + 1 = n := by omega
  ext
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
  · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at hval; omega
  · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
  · omega

/-- The Ising coupling Hamiltonian $\tilde{H}_C = \sum_{i=1}^n Z_i Z_{i+1}$ on $C_n$. -/
noncomputable def zzHamiltonian (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, sitePauliZ i * sitePauliZ (cycleNext i)

/-- Sum expansion of `zzHamiltonian n`. -/
theorem zzHamiltonian_eq (n : ℕ) :
    zzHamiltonian n = ∑ i : Fin n, sitePauliZ i * sitePauliZ (cycleNext i) := by
  rfl

/-- The ring-of-disagrees cost Hamiltonian
$H_C = \sum_{i=1}^n \frac{1}{2}(I - Z_i Z_{i+1})$ on $C_n$. -/
noncomputable def costHamiltonian (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, ((2 : ℂ)⁻¹) • (1 - sitePauliZ i * sitePauliZ (cycleNext i))

/-- Sum expansion of `costHamiltonian n`. -/
theorem costHamiltonian_eq (n : ℕ) :
    costHamiltonian n =
      ∑ i : Fin n, ((2 : ℂ)⁻¹) • (1 - sitePauliZ i * sitePauliZ (cycleNext i)) := by
  rfl

/-- The transverse-field mixer Hamiltonian $H_M = \sum_{i=1}^n X_i$ on $C_n$. -/
noncomputable def mixerHamiltonian (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, sitePauliX i

/-- Sum expansion of `mixerHamiltonian n`. -/
theorem mixerHamiltonian_eq (n : ℕ) :
    mixerHamiltonian n = ∑ i : Fin n, sitePauliX i := by
  rfl

/-- Relation $H_C = \frac{n}{2} I - \frac{1}{2} \tilde{H}_C$. -/
theorem costHamiltonian_eq_half_sub_zz (n : ℕ) :
    costHamiltonian n = ((n : ℂ) / 2) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
      ((2 : ℂ)⁻¹) • zzHamiltonian n := by
  simp only [costHamiltonian, zzHamiltonian, smul_sub, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, div_eq_mul_inv]

theorem zzHamiltonian_isHermitian (n : ℕ) : (zzHamiltonian n).IsHermitian := by
  rw [Matrix.IsHermitian, zzHamiltonian, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_mul, (sitePauliZ_isHermitian i).eq,
    (sitePauliZ_isHermitian (cycleNext i)).eq]
  by_cases h : i = cycleNext i
  · rw [← h]
  · exact (commute_siteOp_of_ne h _ _).symm.eq

theorem costHamiltonian_isHermitian (n : ℕ) : (costHamiltonian n).IsHermitian := by
  rw [costHamiltonian_eq_half_sub_zz, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    (zzHamiltonian_isHermitian n).eq]
  simp

theorem mixerHamiltonian_isHermitian (n : ℕ) : (mixerHamiltonian n).IsHermitian := by
  rw [Matrix.IsHermitian, mixerHamiltonian, Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (sitePauliX_isHermitian i).eq

/-- `costHamiltonian n` is diagonal in the computational basis, with diagonal entry equal to
the number of cut edges of bitstring `x` on the cycle `C_n`. -/
theorem costHamiltonian_eq_diagonal (n : ℕ) :
    costHamiltonian n = Matrix.diagonal fun x : Fin n → Bool ↦
      ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℂ) := by
  ext y x
  simp only [costHamiltonian, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
  have hmul : ∀ i : Fin n, (sitePauliZ i * sitePauliZ (cycleNext i)) y x =
      if y = x then (if y i then (-1 : ℂ) else 1) * (if y (cycleNext i) then (-1 : ℂ) else 1)
      else 0 := by
    intro i
    rw [sitePauliZ_eq_diagonal, sitePauliZ_eq_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
  simp_rw [hmul]
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases y i <;> cases y (cycleNext i) <;> norm_num
  · simp [h]

/-- The uniform superposition state $\ket{+}^{\otimes n} \in \mathrm{Qubits}\ n$. -/
noncomputable def plusState (n : ℕ) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun _ : Fin n → Bool ↦ ((Real.sqrt 2 : ℂ) ^ n)⁻¹

/-- Coordinate formula for `plusState n`. -/
theorem plusState_ofLp (n : ℕ) (x : Fin n → Bool) :
    (plusState n).ofLp x = ((Real.sqrt 2 : ℂ) ^ n)⁻¹ := by
  rfl

/-- `plusState n` is a unit vector: `‖plusState n‖ = 1`. -/
theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  have hsq : ‖plusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [plusState, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    rw [inv_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num), Nat.cast_pow,
      Nat.cast_ofNat]
    have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
    exact mul_inv_cancel₀ hpos
  have hnn : 0 ≤ ‖plusState n‖ := norm_nonneg _
  nlinarith

/-- Each `sitePauliX i` fixes `plusState n`. -/
theorem sitePauliX_plusState {n : ℕ} (i : Fin n) :
    (sitePauliX i).toEuclideanLin (plusState n) = plusState n := by
  ext y
  change (sitePauliX i *ᵥ (plusState n).ofLp) y = (plusState n).ofLp y
  rw [sitePauliX_mulVec]
  rfl

/-- One layer $e^{-i \beta H_M} e^{-i \gamma H_C}$ of the $n$-qubit QAOA unitary. -/
noncomputable def qaoaLayer (n : ℕ) (γ β : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) *
    NormedSpace.exp ((-Complex.I * (γ : ℂ)) • costHamiltonian n)

/-- Product formula for `qaoaLayer`. -/
theorem qaoaLayer_eq (n : ℕ) (γ β : ℝ) :
    qaoaLayer n γ β =
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) *
        NormedSpace.exp ((-Complex.I * (γ : ℂ)) • costHamiltonian n) := by
  rfl

theorem qaoaLayer_mem_unitary (n : ℕ) (γ β : ℝ) :
    qaoaLayer n γ β ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Submonoid.mul_mem _
    (exp_neg_I_smul_mem_unitary (mixerHamiltonian_isHermitian n) β)
    (exp_neg_I_smul_mem_unitary (costHamiltonian_isHermitian n) γ)

/-- The depth-$p$ QAOA unitary
$U(\vec{\gamma}, \vec{\beta}) = e^{-i\beta_p H_M} e^{-i\gamma_p H_C} \cdots
e^{-i\beta_1 H_M} e^{-i\gamma_1 H_C}$. -/
noncomputable def qaoaUnitary (n : ℕ) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _, _ => 1
  | p + 1, γ, β =>
      qaoaLayer n (γ (Fin.last p)) (β (Fin.last p)) *
        qaoaUnitary n p (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc)

/-- Depth-`0` QAOA unitary is the identity matrix. -/
theorem qaoaUnitary_zero (n : ℕ) (γ β : Fin 0 → ℝ) : qaoaUnitary n 0 γ β = 1 := by
  rfl

/-- Depth-`p + 1` QAOA unitary recursion equation. -/
theorem qaoaUnitary_succ (n p : ℕ) (γ β : Fin (p + 1) → ℝ) :
    qaoaUnitary n (p + 1) γ β =
      qaoaLayer n (γ (Fin.last p)) (β (Fin.last p)) *
        qaoaUnitary n p (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc) := by
  rfl

theorem qaoaUnitary_mem_unitary (n : ℕ) :
    ∀ (p : ℕ) (γ β : Fin p → ℝ),
      qaoaUnitary n p γ β ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ
  | 0, _, _ => Submonoid.one_mem _
  | p + 1, _, _ =>
      Submonoid.mul_mem _ (qaoaLayer_mem_unitary n _ _) (qaoaUnitary_mem_unitary n p _ _)

/-- The depth-$p$ QAOA state $\ket{\vec{\gamma}, \vec{\beta}}$ on $C_n$. -/
noncomputable def qaoaState (n p : ℕ) (γ β : Fin p → ℝ) : Cslib.Quantum.Qubits n :=
  (qaoaUnitary n p γ β).toEuclideanLin (plusState n)

/-- Formula for `qaoaState`. -/
theorem qaoaState_eq (n p : ℕ) (γ β : Fin p → ℝ) :
    qaoaState n p γ β = (qaoaUnitary n p γ β).toEuclideanLin (plusState n) := by
  rfl

theorem norm_qaoaState (n p : ℕ) (γ β : Fin p → ℝ) : ‖qaoaState n p γ β‖ = 1 := by
  have hsq : ‖qaoaState n p γ β‖ ^ 2 = 1 := by
    have h1 : (‖qaoaState n p γ β‖ ^ 2 : ℂ) = ⟪qaoaState n p γ β, qaoaState n p γ β⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    have h2 : ⟪qaoaState n p γ β, qaoaState n p γ β⟫_ℂ = ⟪plusState n, plusState n⟫_ℂ :=
      inner_unitary_mulVec (qaoaUnitary_mem_unitary n p γ β) _ _
    have h3 : ⟪plusState n, plusState n⟫_ℂ = (‖plusState n‖ ^ 2 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    have h4 : (‖qaoaState n p γ β‖ ^ 2 : ℂ) = (1 : ℂ) := by
      rw [h1, h2, h3, norm_plusState]; simp
    exact_mod_cast h4
  have hnn : 0 ≤ ‖qaoaState n p γ β‖ := norm_nonneg _
  nlinarith

/-- The expected cut size $\bra{\vec{\gamma}, \vec{\beta}} H_C \ket{\vec{\gamma}, \vec{\beta}}$
(as a real number, equal to the complex inner product since $H_C$ is Hermitian). -/
noncomputable def qaoaCostExpectation (n p : ℕ) (γ β : Fin p → ℝ) : ℝ :=
  (⟪qaoaState n p γ β, (costHamiltonian n).toEuclideanLin (qaoaState n p γ β)⟫_ℂ).re

/-- Formula for `qaoaCostExpectation`. -/
theorem qaoaCostExpectation_eq (n p : ℕ) (γ β : Fin p → ℝ) :
    qaoaCostExpectation n p γ β =
      (⟪qaoaState n p γ β, (costHamiltonian n).toEuclideanLin (qaoaState n p γ β)⟫_ℂ).re := by
  rfl

/-- The normalized cut fraction $\frac{1}{n} \bra{\vec{\gamma}, \vec{\beta}} H_C
\ket{\vec{\gamma}, \vec{\beta}}$. -/
noncomputable def qaoaRatio (n p : ℕ) (γ β : Fin p → ℝ) : ℝ :=
  (1 / (n : ℝ)) * qaoaCostExpectation n p γ β

/-- Formula for `qaoaRatio`. -/
theorem qaoaRatio_eq (n p : ℕ) (γ β : Fin p → ℝ) :
    qaoaRatio n p γ β = (1 / (n : ℝ)) * qaoaCostExpectation n p γ β := by
  rfl

/-- Exact complex equality for `qaoaCostExpectation`. -/
theorem ofReal_qaoaCostExpectation (n p : ℕ) (γ β : Fin p → ℝ) :
    (qaoaCostExpectation n p γ β : ℂ) =
      ⟪qaoaState n p γ β, (costHamiltonian n).toEuclideanLin (qaoaState n p γ β)⟫_ℂ :=
  ofReal_re_inner_hermitian (costHamiltonian_isHermitian n) _

/-- Zero-angle padding: any depth-$k$ QAOA state can be reproduced at depth $p \ge k$ by
appending zero angles. -/
theorem qaoaCostExpectation_mono_depth {n k p : ℕ} (hkp : k ≤ p) (γ β : Fin k → ℝ) :
    ∃ γ' β' : Fin p → ℝ, qaoaCostExpectation n p γ' β' = qaoaCostExpectation n k γ β := by
  induction p with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkp
    subst hk0
    exact ⟨γ, β, rfl⟩
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le hkp with rfl | hlt
    · exact ⟨γ, β, rfl⟩
    · obtain ⟨γ', β', hEq⟩ := ih (Nat.lt_succ_iff.mp hlt)
      refine ⟨Fin.snoc γ' 0, Fin.snoc β' 0, ?_⟩
      suffices hU : qaoaUnitary n (p + 1) (Fin.snoc γ' 0) (Fin.snoc β' 0) =
          qaoaUnitary n p γ' β' by
        simp only [qaoaCostExpectation, qaoaState, hU]
        exact hEq
      simp only [qaoaUnitary, Fin.snoc_last, Fin.snoc_castSucc, qaoaLayer,
        Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

/-- At depth $p = 0$ on $C_n$ ($n \ge 2$), the expected cut fraction is $1/2$. -/
theorem qaoaRatio_zero {n : ℕ} (hn : 2 ≤ n) (γ β : Fin 0 → ℝ) :
    qaoaRatio n 0 γ β = 1 / 2 := by
  have hzz : ⟪plusState n, (zzHamiltonian n).toEuclideanLin (plusState n)⟫_ℂ = 0 := by
    rw [zzHamiltonian, map_sum, LinearMap.sum_apply, inner_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hne : i ≠ cycleNext i := by
      intro heq
      have hval : i.val = (i.val + 1) % n := congr_arg Fin.val heq
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have htop : i.val + 1 = n := by omega
        rw [htop, Nat.mod_self] at hval; omega
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ x : Fin n → Bool,
      ((sitePauliZ i * sitePauliZ (cycleNext i)) *ᵥ (plusState n).ofLp) x *
        star ((plusState n).ofLp x) = 0
    have hterm : ∀ x : Fin n → Bool,
        ((sitePauliZ i * sitePauliZ (cycleNext i)) *ᵥ (plusState n).ofLp) x *
          star ((plusState n).ofLp x) =
        ((if x i then (-1 : ℂ) else 1) * (if x (cycleNext i) then (-1 : ℂ) else 1)) *
          ((plusState n).ofLp x * star ((plusState n).ofLp x)) := by
      intro x
      rw [← Matrix.mulVec_mulVec, sitePauliZ_mulVec, sitePauliZ_mulVec]
      ring
    simp_rw [hterm]
    have hc : ∀ x : Fin n → Bool,
        (plusState n).ofLp x * star ((plusState n).ofLp x) = ((2 : ℂ) ^ n)⁻¹ := by
      intro x
      simp only [plusState, star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    simp_rw [hc, ← Finset.sum_mul]
    suffices h0 : ∑ x : Fin n → Bool,
        (if x i then (-1 : ℂ) else 1) * (if x (cycleNext i) then (-1 : ℂ) else 1) = 0 by
      rw [h0, zero_mul]
    have hflip : ∀ x : Fin n → Bool,
        (if (Function.update x i (!x i)) i then (-1 : ℂ) else 1) *
          (if (Function.update x i (!x i)) (cycleNext i) then (-1 : ℂ) else 1) =
        -((if x i then (-1 : ℂ) else 1) * (if x (cycleNext i) then (-1 : ℂ) else 1)) := by
      intro x
      rw [Function.update_self, Function.update_of_ne hne.symm]
      cases x i <;> cases x (cycleNext i) <;> norm_num
    have hbij :
        ∑ x : Fin n → Bool,
          (if x i then (-1 : ℂ) else 1) * (if x (cycleNext i) then (-1 : ℂ) else 1) =
        ∑ x : Fin n → Bool,
          (if (Function.update x i (!x i)) i then (-1 : ℂ) else 1) *
            (if (Function.update x i (!x i)) (cycleNext i) then (-1 : ℂ) else 1) := by
      symm
      refine Fintype.sum_bijective (fun x ↦ Function.update x i (!x i)) ?_ _ _ fun _ ↦ rfl
      refine Function.Involutive.bijective fun x ↦ ?_
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    have hneg :
        ∑ x : Fin n → Bool,
          (if x i then (-1 : ℂ) else 1) * (if x (cycleNext i) then (-1 : ℂ) else 1) =
        -(∑ x : Fin n → Bool,
          (if x i then (-1 : ℂ) else 1) * (if x (cycleNext i) then (-1 : ℂ) else 1)) := by
      conv_lhs => rw [hbij]
      simp_rw [hflip, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * ∑ x : Fin n → Bool,
        (if x i then (-1 : ℂ) else 1) * (if x (cycleNext i) then (-1 : ℂ) else 1) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hexp : qaoaCostExpectation n 0 γ β = (n : ℝ) / 2 := by
    have hC : ⟪plusState n, (costHamiltonian n).toEuclideanLin (plusState n)⟫_ℂ = (n : ℂ) / 2 := by
      rw [costHamiltonian_eq_half_sub_zz, map_sub, map_smul, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
        inner_sub_right, inner_smul_right, inner_smul_right, hzz, mul_zero, sub_zero,
        inner_self_eq_norm_sq_to_K, norm_plusState]
      simp
    have hst : qaoaState n 0 γ β = plusState n := by
      simp [qaoaState, qaoaUnitary]
    rw [qaoaCostExpectation, hst, hC]
    simp
  rw [qaoaRatio, hexp]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

/-- Any bitstring coloring of an odd cycle `C_n` cuts at most `n - 1` edges. -/
theorem odd_cycle_cut_card_le {n : ℕ} (hodd : Odd n) (x : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card ≤ n - 1 := by
  have hprod : ∏ i : Fin n, (if x i = x (cycleNext i) then (1 : ℤ) else -1) = 1 := by
    have hfac : ∀ i : Fin n,
        (if x i = x (cycleNext i) then (1 : ℤ) else -1) =
          (if x i then (-1 : ℤ) else 1) * (if x (cycleNext i) then (-1 : ℤ) else 1) := by
      intro i
      cases x i <;> cases x (cycleNext i) <;> norm_num
    simp_rw [hfac, Finset.prod_mul_distrib]
    have hshift :
        ∏ i : Fin n, (if x (cycleNext i) then (-1 : ℤ) else 1) =
        ∏ i : Fin n, (if x i then (-1 : ℤ) else 1) :=
      Fintype.prod_bijective cycleNext (cycleNext_bijective n) _ _ fun _ ↦ rfl
    rw [hshift, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases x i <;> norm_num
  have hnegpow :
      ∏ i : Fin n, (if x i = x (cycleNext i) then (1 : ℤ) else -1) =
        (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hpow1 : (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card = 1 :=
    hnegpow.symm.trans hprod
  have heven : Even (Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card :=
    neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1) |>.mp hpow1
  have hle : (Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  have hne : (Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card ≠ n := by
    intro heq
    rw [heq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  omega

/-- Universal upper bound: for any $n \ge 1$, `qaoaCostExpectation n p γ β ≤ n`. -/
theorem qaoaCostExpectation_le_n (n p : ℕ) (γ β : Fin p → ℝ) :
    qaoaCostExpectation n p γ β ≤ (n : ℝ) := by
  have hexp :
      qaoaCostExpectation n p γ β =
        ∑ x : Fin n → Bool,
          ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℝ) *
            ‖(qaoaState n p γ β).ofLp x‖ ^ 2 := by
    have hC := ofReal_qaoaCostExpectation n p γ β
    rw [costHamiltonian_eq_diagonal, EuclideanSpace.inner_eq_star_dotProduct] at hC
    have hdot :
        ((Matrix.diagonal fun x : Fin n → Bool ↦
            ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℂ)) *ᵥ
            (qaoaState n p γ β).ofLp) ⬝ᵥ star (qaoaState n p γ β).ofLp =
        ∑ x : Fin n → Bool,
          ((((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℝ) *
            ‖(qaoaState n p γ β).ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
      apply Finset.sum_congr rfl
      intro x _
      have hmul : (qaoaState n p γ β).ofLp x * conj ((qaoaState n p γ β).ofLp x) =
          ((‖(qaoaState n p γ β).ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, hmul, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hC' : (qaoaCostExpectation n p γ β : ℂ) =
        ((Matrix.diagonal fun x : Fin n → Bool ↦
            ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℂ)) *ᵥ
            (qaoaState n p γ β).ofLp) ⬝ᵥ star (qaoaState n p γ β).ofLp := hC
    rw [hdot, ← Complex.ofReal_sum] at hC'
    exact Complex.ofReal_injective hC'
  rw [hexp]
  calc
    ∑ x : Fin n → Bool,
        ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℝ) *
          ‖(qaoaState n p γ β).ofLp x‖ ^ 2
      ≤ ∑ x : Fin n → Bool, (n : ℝ) * ‖(qaoaState n p γ β).ofLp x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)
    _ = (n : ℝ) * ∑ x : Fin n → Bool, ‖(qaoaState n p γ β).ofLp x‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (n : ℝ) * ‖qaoaState n p γ β‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
    _ = (n : ℝ) := by
        rw [norm_qaoaState]; ring

/-- Universal upper bound on odd cycles: `qaoaCostExpectation n p γ β ≤ n - 1`. -/
theorem qaoaCostExpectation_le_sub_one_of_odd {n : ℕ} (hodd : Odd n) (p : ℕ)
    (γ β : Fin p → ℝ) :
    qaoaCostExpectation n p γ β ≤ (n : ℝ) - 1 := by
  have hn1 : 1 ≤ n := by
    obtain ⟨k, rfl⟩ := hodd; omega
  have hexp :
      qaoaCostExpectation n p γ β =
        ∑ x : Fin n → Bool,
          ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℝ) *
            ‖(qaoaState n p γ β).ofLp x‖ ^ 2 := by
    have hC := ofReal_qaoaCostExpectation n p γ β
    rw [costHamiltonian_eq_diagonal, EuclideanSpace.inner_eq_star_dotProduct] at hC
    have hdot :
        ((Matrix.diagonal fun x : Fin n → Bool ↦
            ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℂ)) *ᵥ
            (qaoaState n p γ β).ofLp) ⬝ᵥ star (qaoaState n p γ β).ofLp =
        ∑ x : Fin n → Bool,
          ((((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℝ) *
            ‖(qaoaState n p γ β).ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
      apply Finset.sum_congr rfl
      intro x _
      have hmul : (qaoaState n p γ β).ofLp x * conj ((qaoaState n p γ β).ofLp x) =
          ((‖(qaoaState n p γ β).ofLp x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, hmul, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hC' : (qaoaCostExpectation n p γ β : ℂ) =
        ((Matrix.diagonal fun x : Fin n → Bool ↦
            ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℂ)) *ᵥ
            (qaoaState n p γ β).ofLp) ⬝ᵥ star (qaoaState n p γ β).ofLp := hC
    rw [hdot, ← Complex.ofReal_sum] at hC'
    exact Complex.ofReal_injective hC'
  rw [hexp]
  calc
    ∑ x : Fin n → Bool,
        ((Finset.univ.filter fun i : Fin n ↦ x i ≠ x (cycleNext i)).card : ℝ) *
          ‖(qaoaState n p γ β).ofLp x‖ ^ 2
      ≤ ∑ x : Fin n → Bool, ((n - 1 : ℕ) : ℝ) * ‖(qaoaState n p γ β).ofLp x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast odd_cycle_cut_card_le hodd x
    _ = ((n - 1 : ℕ) : ℝ) * ∑ x : Fin n → Bool, ‖(qaoaState n p γ β).ofLp x‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = ((n - 1 : ℕ) : ℝ) * ‖qaoaState n p γ β‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
    _ = (n : ℝ) - 1 := by
        rw [norm_qaoaState, Nat.cast_sub hn1]; simp

/-! ### 4. One-qubit QAOA Hamiltonians, rotations, and states -/

/-- The single-qubit cost Hamiltonian $h_c(\theta) = X \cos \theta + Z \sin \theta$. -/
noncomputable def oneQubitCost (θ : ℝ) : Matrix Bool Bool ℂ :=
  (Real.cos θ : ℂ) • Cslib.Quantum.pauliX + (Real.sin θ : ℂ) • Cslib.Quantum.pauliZ

/-- Linear combination formula for `oneQubitCost θ`. -/
theorem oneQubitCost_eq (θ : ℝ) :
    oneQubitCost θ =
      (Real.cos θ : ℂ) • Cslib.Quantum.pauliX + (Real.sin θ : ℂ) • Cslib.Quantum.pauliZ := by
  rfl

theorem oneQubitCost_isHermitian (θ : ℝ) : (oneQubitCost θ).IsHermitian := by
  rw [oneQubitCost, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Cslib.Quantum.pauliX_isHermitian.eq, Cslib.Quantum.pauliZ_isHermitian.eq]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem oneQubitCost_mul_self (θ : ℝ) : oneQubitCost θ * oneQubitCost θ = 1 := by
  have hc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [oneQubitCost]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, Fintype.sum_bool, smul_eq_mul,
      Bool.not_false, Bool.not_true, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  · linear_combination hc
  · ring
  · ring
  · linear_combination hc

/-- Single-qubit rotation $R_P(\phi) = e^{-i \phi P}$ around a $2 \times 2$ matrix $P$. -/
noncomputable def pauliRot (P : Matrix Bool Bool ℂ) (φ : ℝ) : Matrix Bool Bool ℂ :=
  NormedSpace.exp ((-Complex.I * (φ : ℂ)) • P)

/-- Exponential formula for `pauliRot P φ`. -/
theorem pauliRot_eq (P : Matrix Bool Bool ℂ) (φ : ℝ) :
    pauliRot P φ = NormedSpace.exp ((-Complex.I * (φ : ℂ)) • P) := by
  rfl

/-- `pauliRot P φ` is unitary whenever `P` is Hermitian. -/
theorem pauliRot_mem_unitary {P : Matrix Bool Bool ℂ} (hP : P.IsHermitian) (φ : ℝ) :
    pauliRot P φ ∈ Matrix.unitaryGroup Bool ℂ :=
  exp_neg_I_smul_mem_unitary hP φ

theorem pauliRot_add (P : Matrix Bool Bool ℂ) (φ ψ : ℝ) :
    pauliRot P φ * pauliRot P ψ = pauliRot P (φ + ψ) := by
  have hcomm : Commute ((-Complex.I * (φ : ℂ)) • P) ((-Complex.I * (ψ : ℂ)) • P) := by
    simp only [Commute, SemiconjBy, smul_mul_smul_comm, mul_comm]
  rw [pauliRot, pauliRot, pauliRot, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 2
  push_cast
  ring

theorem pauliRot_zero (P : Matrix Bool Bool ℂ) : pauliRot P 0 = 1 := by
  simp [pauliRot]

/-- The single-qubit plus state $\ket{+} = \frac{1}{\sqrt{2}} (\ket{0} + \ket{1})$. -/
noncomputable def oneQubitPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun _ : Bool ↦ ((Real.sqrt 2 : ℂ))⁻¹

/-- Coordinate formula for `oneQubitPlus`. -/
theorem oneQubitPlus_ofLp (b : Bool) : oneQubitPlus.ofLp b = ((Real.sqrt 2 : ℂ))⁻¹ := by
  rfl

theorem norm_oneQubitPlus : ‖oneQubitPlus‖ = 1 := by
  have hsq : ‖oneQubitPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [oneQubitPlus, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnn : 0 ≤ ‖oneQubitPlus‖ := norm_nonneg _
  nlinarith

/-- One layer $e^{-i \tilde{\beta} X} e^{-i \tilde{\gamma} h_c(\theta)}$ of single-qubit QAOA. -/
noncomputable def oneQubitQaoaLayer (θ γ β : ℝ) : Matrix Bool Bool ℂ :=
  pauliRot Cslib.Quantum.pauliX β * pauliRot (oneQubitCost θ) γ

/-- Product formula for `oneQubitQaoaLayer`. -/
theorem oneQubitQaoaLayer_eq (θ γ β : ℝ) :
    oneQubitQaoaLayer θ γ β =
      pauliRot Cslib.Quantum.pauliX β * pauliRot (oneQubitCost θ) γ := by
  rfl

/-- The depth-$p$ single-qubit QAOA unitary
$e^{-i \tilde{\beta}_p X} e^{-i \tilde{\gamma}_p h_c(\theta)} \cdots
e^{-i \tilde{\beta}_1 X} e^{-i \tilde{\gamma}_1 h_c(\theta)}$. -/
noncomputable def oneQubitQaoaUnitary (θ : ℝ) :
    (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Matrix Bool Bool ℂ
  | 0, _, _ => 1
  | p + 1, γ, β =>
      oneQubitQaoaLayer θ (γ (Fin.last p)) (β (Fin.last p)) *
        oneQubitQaoaUnitary θ p (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc)

/-- Depth-`0` single-qubit QAOA unitary is `1`. -/
theorem oneQubitQaoaUnitary_zero (θ : ℝ) (γ β : Fin 0 → ℝ) :
    oneQubitQaoaUnitary θ 0 γ β = 1 := by
  rfl

/-- Depth-`p + 1` single-qubit QAOA unitary recursion equation. -/
theorem oneQubitQaoaUnitary_succ (θ : ℝ) (p : ℕ) (γ β : Fin (p + 1) → ℝ) :
    oneQubitQaoaUnitary θ (p + 1) γ β =
      oneQubitQaoaLayer θ (γ (Fin.last p)) (β (Fin.last p)) *
        oneQubitQaoaUnitary θ p (fun j ↦ γ j.castSucc) (fun j ↦ β j.castSucc) := by
  rfl

theorem oneQubitQaoaUnitary_mem_unitary (θ : ℝ) :
    ∀ (p : ℕ) (γ β : Fin p → ℝ),
      oneQubitQaoaUnitary θ p γ β ∈ Matrix.unitaryGroup Bool ℂ
  | 0, _, _ => Submonoid.one_mem _
  | p + 1, _, _ =>
      Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (exp_neg_I_smul_mem_unitary Cslib.Quantum.pauliX_isHermitian _)
          (exp_neg_I_smul_mem_unitary (oneQubitCost_isHermitian θ) _))
        (oneQubitQaoaUnitary_mem_unitary θ p _ _)

/-- The depth-$p$ single-qubit QAOA state $\ket{\chi(\theta)}$. -/
noncomputable def oneQubitQaoaState (p : ℕ) (θ : ℝ) (γ β : Fin p → ℝ) : EuclideanSpace ℂ Bool :=
  (oneQubitQaoaUnitary θ p γ β).toEuclideanLin oneQubitPlus

/-- Formula for `oneQubitQaoaState`. -/
theorem oneQubitQaoaState_eq (p : ℕ) (θ : ℝ) (γ β : Fin p → ℝ) :
    oneQubitQaoaState p θ γ β = (oneQubitQaoaUnitary θ p γ β).toEuclideanLin oneQubitPlus := by
  rfl

/-- The single-qubit QAOA expectation $\bra{\chi(\theta)} h_c(\theta) \ket{\chi(\theta)}$. -/
noncomputable def oneQubitExpectation (p : ℕ) (θ : ℝ) (γ β : Fin p → ℝ) : ℝ :=
  (⟪oneQubitQaoaState p θ γ β, (oneQubitCost θ).toEuclideanLin (oneQubitQaoaState p θ γ β)⟫_ℂ).re

/-- Formula for `oneQubitExpectation`. -/
theorem oneQubitExpectation_eq (p : ℕ) (θ : ℝ) (γ β : Fin p → ℝ) :
    oneQubitExpectation p θ γ β =
      (⟪oneQubitQaoaState p θ γ β,
        (oneQubitCost θ).toEuclideanLin (oneQubitQaoaState p θ γ β)⟫_ℂ).re := by
  rfl

theorem ofReal_oneQubitExpectation (p : ℕ) (θ : ℝ) (γ β : Fin p → ℝ) :
    (oneQubitExpectation p θ γ β : ℂ) =
      ⟪oneQubitQaoaState p θ γ β, (oneQubitCost θ).toEuclideanLin (oneQubitQaoaState p θ γ β)⟫_ℂ :=
  ofReal_re_inner_hermitian (oneQubitCost_isHermitian θ) _

end Papers.arxiv_2606_29562
