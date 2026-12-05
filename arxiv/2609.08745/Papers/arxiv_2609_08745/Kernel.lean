module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Expectations, Intrinsic Variance, and Permutation Unitaries

This module formalizes the foundational operator calculus from Section II-A of `arXiv:2609.08745v1`:
1. Real-valued quantum expectation `qExpect`, intrinsic quantum variance `qVar`, nonnegativity on
   density states (`qVar_nonneg`), and shift/scaling identities.
2. Permutation unitaries `permMatrix` on `Fin m → d`, tensor-factor conjugation
   `permMatrix_conj_piKronecker`, commutation with i.i.d. tensor powers `ρ^{⊗ m}`, the backward
   cyclic shift `backwardCycle`, ordered matrix products `finMatProd`, and the cyclic tensor-trace
   identities.

## Main declarations

* `Papers.arxiv_2609_08745.qExpect`, `Papers.arxiv_2609_08745.qVar`,
  `Papers.arxiv_2609_08745.qVar_nonneg`, `Papers.arxiv_2609_08745.qVar_add_smul_one`,
  `Papers.arxiv_2609_08745.re_trace_mul_nonneg`.
* `Papers.arxiv_2609_08745.permMatrix`, `Papers.arxiv_2609_08745.backwardCycle`,
  `Papers.arxiv_2609_08745.finMatProd`,
  `Papers.arxiv_2609_08745.trace_permMatrix_backwardCycle_piKronecker`,
  `Papers.arxiv_2609_08745.trace_piKronecker_mul_permMatrix_backwardCycle_mul`,
  `Papers.arxiv_2609_08745.trace_permMatrix_backwardCycle_inv_piKronecker`.

## Source correspondence

Source file: `main.tex` (`arXiv:2609.08745v1`, Section II-A).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section ExpectVar

/-! ### Quantum Expectation, Intrinsic Variance, and Trace Positivity -/

section BasicExpectVar

variable {α : Type*} [Fintype α]

/-- Quantum expectation value `Re Tr(O * ρ)` of an operator `O` in state `ρ`. -/
def qExpect (ρ O : Matrix α α ℂ) : ℝ :=
  RCLike.re (O * ρ).trace

theorem qExpect_def (ρ O : Matrix α α ℂ) : qExpect ρ O = RCLike.re (O * ρ).trace :=
  rfl

/-- Intrinsic quantum variance `Tr(ρ O²) - (Tr(ρ O))²` of an observable `O` in state `ρ`. -/
def qVar [DecidableEq α] (ρ O : Matrix α α ℂ) : ℝ :=
  qExpect ρ (O ^ 2) - (qExpect ρ O) ^ 2

theorem qVar_def [DecidableEq α] (ρ O : Matrix α α ℂ) :
    qVar ρ O = qExpect ρ (O ^ 2) - (qExpect ρ O) ^ 2 :=
  rfl

@[simp, grind =]
theorem qExpect_zero_right (ρ : Matrix α α ℂ) : qExpect ρ 0 = 0 := by
  simp [qExpect_def]

@[simp, grind =]
theorem qExpect_add (ρ O₁ O₂ : Matrix α α ℂ) :
    qExpect ρ (O₁ + O₂) = qExpect ρ O₁ + qExpect ρ O₂ := by
  simp [qExpect_def, Matrix.add_mul, Matrix.trace_add]

@[simp, grind =]
theorem qExpect_sub (ρ O₁ O₂ : Matrix α α ℂ) :
    qExpect ρ (O₁ - O₂) = qExpect ρ O₁ - qExpect ρ O₂ := by
  simp [qExpect_def, Matrix.sub_mul, Matrix.trace_sub]

@[simp, grind =]
theorem qExpect_neg (ρ O : Matrix α α ℂ) : qExpect ρ (-O) = -qExpect ρ O := by
  simp [qExpect_def]

@[simp, grind =]
theorem qExpect_smul_real (ρ : Matrix α α ℂ) (c : ℝ) (O : Matrix α α ℂ) :
    qExpect ρ (c • O) = c * qExpect ρ O := by
  simp [qExpect_def, Matrix.smul_mul]

@[simp, grind =]
theorem qExpect_one [DecidableEq α] {ρ : Matrix α α ℂ} (hρ : ρ.trace = 1) :
    qExpect ρ 1 = 1 := by
  simp [qExpect_def, hρ]

/-- For Hermitian `O` and `ρ`, `Tr(O * ρ)` is real and equals `qExpect ρ O`. -/
theorem trace_mul_eq_ofReal_qExpect {ρ O : Matrix α α ℂ}
    (hρ : ρ.IsHermitian) (hO : O.IsHermitian) :
    (O * ρ).trace = (qExpect ρ O : ℂ) := by
  rw [qExpect_def, RCLike.re_eq_complex_re]
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  change star (O * ρ).trace = (O * ρ).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, hO.eq, Matrix.trace_mul_comm]

/-- For two positive semidefinite matrices `A` and `B`, `Re Tr(A * B) ≥ 0`. -/
theorem re_trace_mul_nonneg {A B : Matrix α α ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  have htr : (A * B).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * (Uᴴ * B * U)).trace := by
    have htr0 : A * B =
        U * Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) * Uᴴ * B :=
      congrArg (· * B) hspec
    rw [htr0, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [htr]
  have hUB : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply,
    map_sum, RCLike.re_eq_complex_re]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hlam : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  have hre : 0 ≤ ((Uᴴ * B * U) i i).re := (Complex.nonneg_iff.mp (hUB.diag_nonneg (i := i))).1
  rw [show (RCLike.ofReal (hA.isHermitian.eigenvalues i) : ℂ) =
      ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) from rfl,
    Complex.re_ofReal_mul]
  exact mul_nonneg hlam hre

/-- Expectation of `Bᴴ * B` against a density matrix is nonnegative. -/
theorem qExpect_conjTranspose_mul_self_nonneg
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) (B : Matrix α α ℂ) :
    0 ≤ qExpect ρ (Bᴴ * B) := by
  classical
  rw [qExpect_def, Matrix.trace_mul_comm]
  exact re_trace_mul_nonneg hρ.posSemidef (Matrix.posSemidef_conjTranspose_mul_self B)

/-- Centered second-moment identity for the quantum variance of an observable. -/
theorem qVar_eq_qExpect_sub_sq [DecidableEq α] {ρ O : Matrix α α ℂ}
    (hρ : ρ.IsDensityMatrix) :
    qVar ρ O = qExpect ρ ((O - qExpect ρ O • (1 : Matrix α α ℂ)) ^ 2) := by
  let c : ℝ := qExpect ρ O
  have hsq :
      (O - c • (1 : Matrix α α ℂ)) ^ 2 =
        O ^ 2 - (2 * c) • O + (c ^ 2) • (1 : Matrix α α ℂ) := by
    have hsm : (c • (1 : Matrix α α ℂ)) * (c • (1 : Matrix α α ℂ)) =
        (c ^ 2) • (1 : Matrix α α ℂ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]
    have hcr : O * (c • (1 : Matrix α α ℂ)) + (c • (1 : Matrix α α ℂ)) * O = (2 * c) • O := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← add_smul, ← two_mul]
    rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hsm, ← sq]
    calc
      O ^ 2 - O * (c • 1) - (c • 1 * O - c ^ 2 • 1)
        = O ^ 2 - (O * (c • 1) + c • 1 * O) + c ^ 2 • 1 := by abel
      _ = O ^ 2 - (2 * c) • O + c ^ 2 • 1 := by rw [hcr]
  rw [hsq, qExpect_add, qExpect_sub, qExpect_smul_real, qExpect_smul_real, qExpect_one hρ.trace,
    qVar_def]
  change qExpect ρ (O ^ 2) - c ^ 2 = qExpect ρ (O ^ 2) - 2 * c * c + c ^ 2 * 1
  ring

/-- Quantum variance of a Hermitian observable in a density state is nonnegative. -/
theorem qVar_nonneg [DecidableEq α] {ρ O : Matrix α α ℂ}
    (hρ : ρ.IsDensityMatrix) (hO : O.IsHermitian) :
    0 ≤ qVar ρ O := by
  rw [qVar_eq_qExpect_sub_sq hρ]
  have hHerm : (O - qExpect ρ O • (1 : Matrix α α ℂ)).IsHermitian :=
    hO.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))
  have hsq : (O - qExpect ρ O • (1 : Matrix α α ℂ)) ^ 2 =
      (O - qExpect ρ O • (1 : Matrix α α ℂ))ᴴ * (O - qExpect ρ O • (1 : Matrix α α ℂ)) := by
    rw [hHerm.eq, sq]
  rw [hsq]
  exact qExpect_conjTranspose_mul_self_nonneg hρ _

@[simp, grind =]
theorem qVar_add_smul_one [DecidableEq α] {ρ : Matrix α α ℂ} (hρ : ρ.trace = 1)
    (O : Matrix α α ℂ) (c : ℝ) :
    qVar ρ (O + c • (1 : Matrix α α ℂ)) = qVar ρ O := by
  have hsq :
      (O + c • (1 : Matrix α α ℂ)) ^ 2 =
        O ^ 2 + (2 * c) • O + (c ^ 2) • (1 : Matrix α α ℂ) := by
    have hsm : (c • (1 : Matrix α α ℂ)) * (c • (1 : Matrix α α ℂ)) =
        (c ^ 2) • (1 : Matrix α α ℂ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]
    have hcr : O * (c • (1 : Matrix α α ℂ)) + (c • (1 : Matrix α α ℂ)) * O = (2 * c) • O := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← add_smul, ← two_mul]
    rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hsm, ← sq]
    calc
      O ^ 2 + O * (c • 1) + (c • 1 * O + c ^ 2 • 1)
        = O ^ 2 + (O * (c • 1) + c • 1 * O) + c ^ 2 • 1 := by abel
      _ = O ^ 2 + (2 * c) • O + c ^ 2 • 1 := by rw [hcr]
  rw [qVar_def, hsq, qExpect_add, qExpect_add, qExpect_smul_real, qExpect_smul_real,
    qExpect_one hρ, qExpect_add, qExpect_smul_real, qExpect_one hρ, qVar_def]
  ring

@[simp, grind =]
theorem qVar_sub_smul_one [DecidableEq α] {ρ : Matrix α α ℂ} (hρ : ρ.trace = 1)
    (O : Matrix α α ℂ) (c : ℝ) :
    qVar ρ (O - c • (1 : Matrix α α ℂ)) = qVar ρ O := by
  simpa [sub_eq_add_neg, neg_smul] using qVar_add_smul_one hρ O (-c)

@[simp, grind =]
theorem qVar_smul_real [DecidableEq α] (ρ : Matrix α α ℂ) (c : ℝ) (O : Matrix α α ℂ) :
    qVar ρ (c • O) = c ^ 2 * qVar ρ O := by
  rw [qVar_def, smul_pow, qExpect_smul_real, qExpect_smul_real, qVar_def]
  ring

@[simp, grind =]
theorem qVar_neg [DecidableEq α] (ρ O : Matrix α α ℂ) : qVar ρ (-O) = qVar ρ O := by
  simpa using qVar_smul_real ρ (-1) O

theorem qVar_eq_zero_of_eq_smul_one [DecidableEq α] {ρ O : Matrix α α ℂ}
    (hρ : ρ.trace = 1) {c : ℝ} (hO : O = c • (1 : Matrix α α ℂ)) :
    qVar ρ O = 0 := by
  subst hO
  simp [qVar_def, hρ, sq]

end BasicExpectVar

end ExpectVar

section PermutationUnitary

/-! ### Permutation Unitaries, Cyclic Shift, and Monomial Trace Identity -/

/-- The permutation unitary `P_π` on `Fin m → d`, acting on basis kets as
`P_π |x⟩ = |x ∘ π⁻¹⟩`, so `(P_π) x y = 1` iff `x ∘ π = y`. -/
def permMatrix {d : Type*} [DecidableEq d] {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Matrix (Fin m → d) (Fin m → d) ℂ :=
  Matrix.of fun x y ↦ if x ∘ π = y then 1 else 0

theorem permMatrix_def {d : Type*} [DecidableEq d] {m : ℕ} (π : Equiv.Perm (Fin m)) :
    permMatrix (d := d) π = Matrix.of fun x y ↦ if x ∘ π = y then 1 else 0 :=
  rfl

@[simp, grind =]
theorem permMatrix_apply {d : Type*} [DecidableEq d] {m : ℕ} (π : Equiv.Perm (Fin m))
    (x y : Fin m → d) :
    permMatrix (d := d) π x y = if x ∘ π = y then 1 else 0 :=
  rfl

@[simp, grind =]
theorem permMatrix_one {d : Type*} [DecidableEq d] {m : ℕ} :
    permMatrix (d := d) (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x y
  simp [permMatrix_apply, Matrix.one_apply]

@[simp, grind =]
theorem permMatrix_conjTranspose {d : Type*} [DecidableEq d] {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (permMatrix (d := d) π)ᴴ = permMatrix (d := d) π⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permMatrix_apply]
  have hiff : y ∘ ⇑π = x ↔ x ∘ ⇑π.symm = y := by
    constructor <;> intro h <;> ext i
    · simpa using (congrFun h (π.symm i)).symm
    · simpa using (congrFun h (π i)).symm
  rw [Equiv.Perm.inv_def]
  by_cases h1 : y ∘ ⇑π = x
  · simp only [h1, hiff.mp h1, ↓reduceIte, star_one]
  · simp only [h1, mt hiff.mpr h1, ↓reduceIte, star_zero]

@[simp, grind =]
theorem permMatrix_mul {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ}
    (π σ : Equiv.Perm (Fin m)) :
    permMatrix (d := d) π * permMatrix (d := d) σ = permMatrix (d := d) (π * σ) := by
  ext x z
  simp only [Matrix.mul_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (x ∘ ⇑π)]
  · simp only [↓reduceIte, one_mul]
    have hiff : (x ∘ ⇑π) ∘ ⇑σ = z ↔ x ∘ ⇑(π * σ) = z := by
      constructor <;> intro h <;> ext i <;>
        simpa [Function.comp_def, Equiv.Perm.mul_apply] using congrFun h i
    by_cases h : x ∘ ⇑(π * σ) = z
    · simp only [h, hiff.mpr h, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem permMatrix_conjTranspose_mul_self {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ}
    (π : Equiv.Perm (Fin m)) :
    (permMatrix (d := d) π)ᴴ * permMatrix (d := d) π = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul, inv_mul_cancel, permMatrix_one]

theorem permMatrix_mul_conjTranspose_self {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ}
    (π : Equiv.Perm (Fin m)) :
    permMatrix (d := d) π * (permMatrix (d := d) π)ᴴ = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Express `ρ.kroneckerPower (Fin m)` as `Matrix.piKronecker (fun _ ↦ ρ)`. -/
theorem kroneckerPower_eq_piKronecker {d : Type*} {m : ℕ} (ρ : Matrix d d ℂ) :
    ρ.kroneckerPower (Fin m) = Matrix.piKronecker (fun _ : Fin m ↦ ρ) := by
  ext x y
  simp [Matrix.kroneckerPower_apply, Matrix.piKronecker_apply]

/-- Tensor powers `ρ^{⊗ m}` of a density matrix are density matrices. -/
theorem kroneckerPower_isDensityMatrix {d : Type*} [Fintype d] {m : ℕ} {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) : (ρ.kroneckerPower (Fin m)).IsDensityMatrix := by
  classical
  rw [kroneckerPower_eq_piKronecker, Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.piKronecker fun _ ↦ hρ.posSemidef, ?_⟩
  rw [Matrix.trace_piKronecker, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hρ.trace, one_pow]

private lemma fin_snoc_cons {d : Type*} {m : ℕ} (c : d) (x : Fin m → d) (b : d) :
    Fin.snoc (α := fun _ ↦ d) (Fin.cons (α := fun _ ↦ d) c x) b =
      Fin.cons (α := fun _ ↦ d) c (Fin.snoc (α := fun _ ↦ d) x b) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    simp
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Fin.succ_last, Fin.snoc_last]
      simp
    · rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
      simp [Fin.snoc_castSucc]

section PermOps

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Conjugation by `permMatrix π` permutes tensor factors of `piKronecker M`. -/
theorem permMatrix_conj_piKronecker {m : ℕ} (π : Equiv.Perm (Fin m))
    (M : Fin m → Matrix d d ℂ) :
    permMatrix (d := d) π * Matrix.piKronecker M * (permMatrix (d := d) π)ᴴ =
      Matrix.piKronecker (fun i ↦ M (π⁻¹ i)) := by
  ext x z
  simp only [Matrix.mul_apply, permMatrix_apply, Matrix.piKronecker_apply, permMatrix_conjTranspose]
  rw [Finset.sum_eq_single (z ∘ ⇑π)]
  · have hz : (z ∘ ⇑π) ∘ ⇑π⁻¹ = z := by ext i; simp
    simp only [hz, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (x ∘ ⇑π)]
    · simp only [↓reduceIte, one_mul]
      refine (Equiv.prod_comp π⁻¹ fun i ↦ M i (x (π i)) (z (π i))).symm.trans ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Equiv.Perm.inv_def]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  · intro w _ hw
    have hneq : w ∘ ⇑π.symm ≠ z := fun heq ↦ hw (by
      ext i
      simpa using congrFun heq (π i))
    simp only [Equiv.Perm.inv_def, hneq, ↓reduceIte, mul_zero]
  · simp

theorem permMatrix_inv_conj_piKronecker {m : ℕ} (π : Equiv.Perm (Fin m))
    (M : Fin m → Matrix d d ℂ) :
    (permMatrix (d := d) π)ᴴ * Matrix.piKronecker M * permMatrix (d := d) π =
      Matrix.piKronecker (fun i ↦ M (π i)) := by
  simpa [permMatrix_conjTranspose] using permMatrix_conj_piKronecker (d := d) π⁻¹ M

/-- Every permutation matrix `P_π` commutes with any identical tensor power `ρ^{⊗ m}`. -/
theorem permMatrix_mul_kroneckerPower {m : ℕ} (π : Equiv.Perm (Fin m)) (ρ : Matrix d d ℂ) :
    permMatrix (d := d) π * ρ.kroneckerPower (Fin m) =
      ρ.kroneckerPower (Fin m) * permMatrix (d := d) π := by
  have hconj := permMatrix_conj_piKronecker (d := d) π (fun _ : Fin m ↦ ρ)
  rw [← kroneckerPower_eq_piKronecker] at hconj
  calc
    permMatrix (d := d) π * ρ.kroneckerPower (Fin m)
      = permMatrix (d := d) π * ρ.kroneckerPower (Fin m) *
          ((permMatrix (d := d) π)ᴴ * permMatrix (d := d) π) := by
          rw [permMatrix_conjTranspose_mul_self, Matrix.mul_one]
    _ = (permMatrix (d := d) π * ρ.kroneckerPower (Fin m) * (permMatrix (d := d) π)ᴴ) *
          permMatrix (d := d) π := by
          simp only [Matrix.mul_assoc]
    _ = ρ.kroneckerPower (Fin m) * permMatrix (d := d) π := by
          rw [hconj]

theorem permMatrix_inv_conj_kroneckerPower {m : ℕ} (π : Equiv.Perm (Fin m)) (ρ : Matrix d d ℂ) :
    (permMatrix (d := d) π)ᴴ * ρ.kroneckerPower (Fin m) * permMatrix (d := d) π =
      ρ.kroneckerPower (Fin m) := by
  rw [Matrix.mul_assoc, ← permMatrix_mul_kroneckerPower, ← Matrix.mul_assoc,
    permMatrix_conjTranspose_mul_self, Matrix.one_mul]

/-- Backward cyclic permutation `γ_m = (0 1 ... m-1)⁻¹` mapping `i ↦ i - 1` modulo `m`,
so `P_{γ_m} |x_0, x_1, ..., x_{m-1}⟩ = |x_1, ..., x_{m-1}, x_0⟩`. -/
def backwardCycle : (m : ℕ) → Equiv.Perm (Fin m)
  | 0 => 1
  | _ + 1 =>
      { toFun := fun i ↦ i - 1
        invFun := fun i ↦ i + 1
        left_inv := fun i ↦ sub_add_cancel i 1
        right_inv := fun i ↦ add_sub_cancel_right i 1 }

@[simp, grind =]
theorem backwardCycle_succ_apply {m : ℕ} (i : Fin (m + 1)) :
    backwardCycle (m + 1) i = i - 1 :=
  rfl

@[simp, grind =]
theorem backwardCycle_succ_symm_apply {m : ℕ} (i : Fin (m + 1)) :
    (backwardCycle (m + 1))⁻¹ i = i + 1 :=
  rfl

/-- Ordered matrix product `∏_{i=0}^{m-1} B i` on `Fin m`. -/
def finMatProd : {m : ℕ} → (Fin m → Matrix d d ℂ) → Matrix d d ℂ
  | 0, _ => 1
  | _ + 1, B => B 0 * finMatProd (Fin.tail B)

@[simp]
theorem finMatProd_zero (B : Fin 0 → Matrix d d ℂ) : finMatProd B = 1 :=
  rfl

@[simp]
theorem finMatProd_succ {m : ℕ} (B : Fin (m + 1) → Matrix d d ℂ) :
    finMatProd B = B 0 * finMatProd (Fin.tail B) :=
  rfl

theorem finMatProd_const {m : ℕ} (A : Matrix d d ℂ) :
    finMatProd (fun _ : Fin m ↦ A) = A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [finMatProd_succ, pow_succ', show Fin.tail (fun _ : Fin (m + 1) ↦ A) =
      (fun _ : Fin m ↦ A) from rfl, ih]

private lemma finMatProd_cast {a b : ℕ} (h : a = b) (B : Fin b → Matrix d d ℂ) :
    finMatProd (B ∘ finCongr h) = finMatProd B := by
  subst h; rfl

theorem finMatProd_append {r s : ℕ} (A : Fin r → Matrix d d ℂ) (B : Fin s → Matrix d d ℂ) :
    finMatProd (Fin.append A B) = finMatProd A * finMatProd B := by
  induction r with
  | zero =>
    rw [finMatProd_zero, Matrix.one_mul]
    have happ : Fin.append A B = B ∘ finCongr (zero_add s) := by
      ext i j k
      simp [Fin.append, Fin.addCases]
    rw [happ, finMatProd_cast]
  | succ r ih =>
    have happ' : (Fin.append A B) ∘ finCongr (Nat.succ_add r s).symm =
        Fin.cons (A 0) (Fin.append (Fin.tail A) B) := by
      ext1 i
      refine Fin.cases ?_ (fun t ↦ ?_) i
      · simp only [Function.comp_apply, Fin.cons_zero, finCongr_apply]
        have hc : Fin.cast (Nat.succ_add r s).symm 0 = Fin.castAdd s (0 : Fin (r + 1)) := by
          ext; simp
        rw [hc, Fin.append_left]
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) t
        · simp only [Function.comp_apply, Fin.cons_succ, Fin.append_left, finCongr_apply]
          have hc : Fin.cast (Nat.succ_add r s).symm (Fin.castAdd s a).succ =
              Fin.castAdd s a.succ := by
            ext; simp
          rw [hc, Fin.append_left]
          rfl
        · simp only [Function.comp_apply, Fin.cons_succ, Fin.append_right, finCongr_apply]
          have hc : Fin.cast (Nat.succ_add r s).symm (Fin.natAdd r b).succ =
              Fin.natAdd (r + 1) b := by
            ext; simp; omega
          rw [hc, Fin.append_right]
    have happ : Fin.append A B =
        (Fin.cons (A 0) (Fin.append (Fin.tail A) B)) ∘ finCongr (Nat.succ_add r s) := by
      ext1 i
      exact congrFun happ' (finCongr (Nat.succ_add r s) i)
    rw [happ, finMatProd_cast, finMatProd_succ, Fin.cons_zero, Fin.tail_cons, ih,
      finMatProd_succ, Matrix.mul_assoc]

private lemma finMatProd_apply_eq_sum (m : ℕ) (B : Fin (m + 1) → Matrix d d ℂ) (a b : d) :
    finMatProd B a b =
      ∑ x : Fin m → d,
        ∏ i : Fin (m + 1),
          B i ((Fin.cons (α := fun _ ↦ d) a x) i)
            ((Fin.snoc (α := fun _ ↦ d) x b) i) := by
  induction m generalizing a b with
  | zero =>
    rw [finMatProd_succ, finMatProd_zero, Matrix.mul_one, Fintype.sum_unique, Fin.prod_univ_one]
    simp [Fin.snoc]
  | succ m ih =>
    rw [finMatProd_succ, Matrix.mul_apply]
    have heq := Fintype.sum_equiv (Fin.insertNthEquiv (fun _ ↦ d) 0)
      (fun p : d × (Fin m → d) ↦
        B 0 a p.1 * ∏ i : Fin (m + 1),
          (Fin.tail B) i ((Fin.cons (α := fun _ ↦ d) p.1 p.2) i)
            ((Fin.snoc (α := fun _ ↦ d) p.2 b) i))
      (fun x : Fin (m + 1) → d ↦
        ∏ i : Fin (m + 2),
          B i ((Fin.cons (α := fun _ ↦ d) a x) i)
            ((Fin.snoc (α := fun _ ↦ d) x b) i))
      (fun p ↦ by
        conv_rhs => rw [Fin.prod_univ_succ]
        simp only [Fin.insertNthEquiv_apply, Fin.insertNth_zero, Fin.cons_zero, fin_snoc_cons,
          Fin.cons_succ]
        rfl)
    rw [← heq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ih, Finset.mul_sum]

/-- **Cyclic tensor-trace identity** (Section II-A/C): for `m ≥ 1`,
`Tr[P_{γ_m} (⨂_{i=0}^{m-1} B_i)] = Tr[∏_{i=0}^{m-1} B_i]`. -/
theorem trace_permMatrix_backwardCycle_piKronecker {m : ℕ}
    (B : Fin (m + 1) → Matrix d d ℂ) :
    (permMatrix (d := d) (backwardCycle (m + 1)) * Matrix.piKronecker B).trace =
      (finMatProd B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permMatrix_apply,
    Matrix.piKronecker_apply]
  have hdiag (x : Fin (m + 1) → d) :
      (∑ y : Fin (m + 1) → d,
        (if x ∘ backwardCycle (m + 1) = y then (1 : ℂ) else 0) *
          ∏ i : Fin (m + 1), B i (y i) (x i)) =
        ∏ i : Fin (m + 1), B i (x (i - 1)) (x i) := by
    rw [Finset.sum_eq_single (x ∘ backwardCycle (m + 1))]
    · simp [Function.comp_def]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [hdiag]
  cases m with
  | zero =>
    simp only [finMatProd_succ, finMatProd_zero, Matrix.mul_one]
    change (∑ x : Fin 1 → d, ∏ i : Fin 1, B i (x (i - 1)) (x i)) = ∑ i : d, B 0 i i
    simp_rw [Fin.prod_univ_one, Subsingleton.elim (0 - 1 : Fin 1) 0]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) d) _ _ fun _ ↦ rfl
  | succ k =>
    have h0sub : (0 - 1 : Fin (k + 2)) = (Fin.last k).succ :=
      sub_eq_of_eq_add (by ext; simp [Fin.last, Fin.val_add])
    have hjsub (j : Fin (k + 1)) : (j.succ - 1 : Fin (k + 2)) = j.castSucc :=
      sub_eq_of_eq_add (by
        ext
        rw [Fin.val_add_one_of_lt (by simpa [Fin.lt_def] using j.isLt)]
        simp)
    have heq1 := Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ d))
      (fun p : d × (Fin (k + 1) → d) ↦
        B 0 (p.2 (Fin.last k)) p.1 * ∏ j : Fin (k + 1),
          B j.succ ((Fin.cons (α := fun _ ↦ d) p.1 p.2) j.castSucc) (p.2 j))
      (fun x : Fin (k + 2) → d ↦
        ∏ i : Fin (k + 2), B i (x (i - 1)) (x i))
      (fun p ↦ by
        conv_rhs => rw [Fin.prod_univ_succ]
        simp only [Fin.consEquiv_apply, Fin.cons_zero, h0sub, Fin.cons_succ]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hjsub])
    rw [← heq1, Fintype.sum_prod_type]
    have heq2 (a : d) := Fintype.sum_equiv
      (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ d))
      (fun p : d × (Fin k → d) ↦
        B 0 p.1 a * ∏ j : Fin (k + 1),
          (Fin.tail B) j ((Fin.cons (α := fun _ ↦ d) a p.2) j)
            ((Fin.snoc (α := fun _ ↦ d) p.2 p.1) j))
      (fun y : Fin (k + 1) → d ↦
        B 0 (y (Fin.last k)) a * ∏ j : Fin (k + 1),
          B j.succ ((Fin.cons (α := fun _ ↦ d) a y) j.castSucc) (y j))
      (fun p ↦ by
        simp only [Fin.snocEquiv_apply, Fin.snoc_last]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [Fin.tail]
        refine congrArg₂ (B j.succ) ?_ rfl
        refine Fin.cases ?_ (fun l ↦ ?_) j
        · simp
        · simp [Fin.cons_succ, Fin.snoc_castSucc])
    calc
      ∑ a : d, ∑ y : Fin (k + 1) → d,
          B 0 (y (Fin.last k)) a * ∏ j : Fin (k + 1),
            B j.succ ((Fin.cons (α := fun _ ↦ d) a y) j.castSucc) (y j)
        = ∑ a : d, ∑ p : d × (Fin k → d),
            B 0 p.1 a * ∏ j : Fin (k + 1),
              (Fin.tail B) j ((Fin.cons (α := fun _ ↦ d) a p.2) j)
                ((Fin.snoc (α := fun _ ↦ d) p.2 p.1) j) := by
          refine Finset.sum_congr rfl fun a _ ↦ (heq2 a).symm
      _ = ∑ a : d, ∑ b : d, ∑ x : Fin k → d,
            B 0 b a * ∏ j : Fin (k + 1),
              (Fin.tail B) j ((Fin.cons (α := fun _ ↦ d) a x) j)
                ((Fin.snoc (α := fun _ ↦ d) x b) j) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fintype.sum_prod_type]
      _ = ∑ b : d, ∑ a : d, B 0 b a * finMatProd (Fin.tail B) a b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [finMatProd_apply_eq_sum, Finset.mul_sum]
      _ = (finMatProd B).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, finMatProd_succ, Matrix.mul_apply]

/-- Cyclic trace identity for `P_{γ_m}` on the right:
`Tr[(⨂ A_i) * P_{γ_m} * (⨂ C_i)] = Tr[∏_{i=0}^{m-1} (C_i * A_i)]`. -/
theorem trace_piKronecker_mul_permMatrix_backwardCycle_mul {m : ℕ}
    (A C : Fin (m + 1) → Matrix d d ℂ) :
    (Matrix.piKronecker A * permMatrix (d := d) (backwardCycle (m + 1)) *
        Matrix.piKronecker C).trace =
      (finMatProd (fun i ↦ C i * A i)).trace := by
  calc
    (Matrix.piKronecker A * permMatrix (d := d) (backwardCycle (m + 1)) *
        Matrix.piKronecker C).trace
      = (Matrix.piKronecker A *
          (permMatrix (d := d) (backwardCycle (m + 1)) * Matrix.piKronecker C)).trace := by
          rw [Matrix.mul_assoc]
    _ = ((permMatrix (d := d) (backwardCycle (m + 1)) * Matrix.piKronecker C) *
          Matrix.piKronecker A).trace := Matrix.trace_mul_comm _ _
    _ = (permMatrix (d := d) (backwardCycle (m + 1)) *
          (Matrix.piKronecker C * Matrix.piKronecker A)).trace := by
          rw [Matrix.mul_assoc]
    _ = (finMatProd (fun i ↦ C i * A i)).trace := by
          rw [Matrix.piKronecker_mul, trace_permMatrix_backwardCycle_piKronecker]

/-- Cyclic trace identity with the adjoint cycle `P_{γ_m}ᴴ` on the left:
`Tr[P_{γ_m}ᴴ * (⨂ B_i)] = Tr[∏_{j=0}^{m-1} B_{m - 1 - j}]`. -/
theorem trace_permMatrix_backwardCycle_inv_piKronecker {m : ℕ}
    (B : Fin (m + 1) → Matrix d d ℂ) :
    ((permMatrix (d := d) (backwardCycle (m + 1)))ᴴ * Matrix.piKronecker B).trace =
      (finMatProd (fun j : Fin (m + 1) ↦ B j.rev)).trace := by
  let revPerm : Equiv.Perm (Fin (m + 1)) :=
    { toFun := Fin.rev
      invFun := Fin.rev
      left_inv := Fin.rev_rev
      right_inv := Fin.rev_rev }
  have hconj_cycle :
      (permMatrix (d := d) revPerm)ᴴ * permMatrix (d := d) (backwardCycle (m + 1)) *
          permMatrix (d := d) revPerm =
        (permMatrix (d := d) (backwardCycle (m + 1)))ᴴ := by
    rw [permMatrix_conjTranspose, permMatrix_mul, permMatrix_mul, permMatrix_conjTranspose]
    congr 1
    refine Equiv.Perm.ext fun i ↦ ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, backwardCycle_succ_apply]
    dsimp [revPerm]
    change Fin.rev (Fin.rev i - 1) = (backwardCycle (m + 1))⁻¹ i
    rw [backwardCycle_succ_symm_apply]
    have hsub : Fin.rev i - 1 = Fin.rev (i + 1) := sub_eq_of_eq_add <| by
      have hlast : Fin.last m + 1 = 0 := Fin.ext (by simp [Fin.last, Fin.val_add])
      by_cases him : i.1 = m
      · have hi : i = Fin.last m := Fin.ext him
        rw [hi, hlast, Fin.rev_zero, Fin.rev_last, hlast]
      · have hlt : i < Fin.last m := Fin.lt_def.mpr (by rw [Fin.val_last]; omega)
        have hadd1 : (i + 1).1 = i.1 + 1 := Fin.val_add_one_of_lt hlt
        have hrev_lt : Fin.rev (i + 1) < Fin.last m := by
          rw [Fin.lt_def, Fin.val_rev, Fin.val_last, hadd1]
          omega
        ext
        rw [Fin.val_add_one_of_lt hrev_lt, Fin.val_rev, Fin.val_rev, hadd1]
        omega
    rw [hsub, Fin.rev_rev]
  rw [← hconj_cycle]
  calc
    ((permMatrix (d := d) revPerm)ᴴ * permMatrix (d := d) (backwardCycle (m + 1)) *
        permMatrix (d := d) revPerm * Matrix.piKronecker B).trace
      = (permMatrix (d := d) (backwardCycle (m + 1)) *
          (permMatrix (d := d) revPerm * Matrix.piKronecker B *
            (permMatrix (d := d) revPerm)ᴴ)).trace := by
          rw [Matrix.mul_assoc ((permMatrix (d := d) revPerm)ᴴ),
            Matrix.mul_assoc ((permMatrix (d := d) revPerm)ᴴ), Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = (permMatrix (d := d) (backwardCycle (m + 1)) *
          Matrix.piKronecker (fun i ↦ B (revPerm⁻¹ i))).trace := by
          rw [permMatrix_conj_piKronecker]
    _ = (finMatProd (fun j : Fin (m + 1) ↦ B j.rev)).trace := by
          rw [trace_permMatrix_backwardCycle_piKronecker]
          rfl

end PermOps

end PermutationUnitary

end arxiv_2609_08745

end Papers
