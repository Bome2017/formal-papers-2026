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

public import Papers.arxiv_2609_08745.Kernel

import TauCeti.LinearAlgebra.Matrix.Trace.Duality

/-!
# Symmetrization, Quantum Rao–Blackwell Variance Reduction, and Monomial Kernels

This module formalizes Section II-A of `arXiv:2609.08745v1`:
1. Permutation-invariance `IsPermInvariant`, the `S_m`-twirling channel `symmetrizeKernel`,
expectation preservation `qExpect_symmetrizeKernel`, and
   Proposition 1 (`\label{prop:rao_blackwell}`, `qVar_symmetrizeKernel_le`: finite-copy quantum
   Rao–Blackwell variance reduction).
2. The self-adjoint local monomial kernel `monoHermKernel` (repaired `\label{eq:mono_kernel_cons}`
   with `P_{γ_m}ᴴ` on the right) and its unbiasedness `qExpect_monoHermKernel`.

## Formalization Notes

* In `\label{eq:mono_kernel_cons}`, the second term omits `†` on `P_{γ_m}`; for `m ≥ 3` that
  operator is non-Hermitian. `monoHermKernel` includes `P_{γ_m}ᴴ` so it is always self-adjoint.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section SymmetrizationRaoBlackwell

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Permutation invariance of an `m`-copy operator `O` under conjugation by `S_m`. -/
def IsPermInvariant {m : ℕ} (O : Matrix (Fin m → d) (Fin m → d) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin m), (permMatrix (d := d) π)ᴴ * O * permMatrix (d := d) π = O

theorem isPermInvariant_def {m : ℕ} (O : Matrix (Fin m → d) (Fin m → d) ℂ) :
    IsPermInvariant O ↔
      ∀ π : Equiv.Perm (Fin m), (permMatrix (d := d) π)ᴴ * O * permMatrix (d := d) π = O :=
  Iff.rfl

theorem isPermInvariant_iff_commute {m : ℕ} (O : Matrix (Fin m → d) (Fin m → d) ℂ) :
    IsPermInvariant O ↔ ∀ π : Equiv.Perm (Fin m), Commute (permMatrix (d := d) π) O := by
  refine ⟨fun h π ↦ ?_, fun h π ↦ ?_⟩
  · rw [Commute, SemiconjBy]
    have h1 := congrArg (permMatrix (d := d) π * ·) (h π)
    simp only [← Matrix.mul_assoc, permMatrix_mul_conjTranspose_self, Matrix.one_mul] at h1
    exact h1.symm
  · rw [Matrix.mul_assoc, ← (h π).eq, ← Matrix.mul_assoc, permMatrix_conjTranspose_mul_self,
      Matrix.one_mul]

@[simp]
theorem isPermInvariant_one {m : ℕ} :
    IsPermInvariant (1 : Matrix (Fin m → d) (Fin m → d) ℂ) := by
  intro π
  rw [Matrix.mul_one, permMatrix_conjTranspose_mul_self]

theorem isPermInvariant_smul {m : ℕ} (c : ℂ) {O : Matrix (Fin m → d) (Fin m → d) ℂ}
    (hO : IsPermInvariant O) : IsPermInvariant (c • O) := by
  intro π
  rw [Matrix.mul_smul, Matrix.smul_mul, hO π]

theorem isPermInvariant_add {m : ℕ} {O₁ O₂ : Matrix (Fin m → d) (Fin m → d) ℂ}
    (h₁ : IsPermInvariant O₁) (h₂ : IsPermInvariant O₂) : IsPermInvariant (O₁ + O₂) := by
  intro π
  rw [Matrix.mul_add, Matrix.add_mul, h₁ π, h₂ π]

theorem isPermInvariant_sub {m : ℕ} {O₁ O₂ : Matrix (Fin m → d) (Fin m → d) ℂ}
    (h₁ : IsPermInvariant O₁) (h₂ : IsPermInvariant O₂) : IsPermInvariant (O₁ - O₂) := by
  intro π
  rw [Matrix.mul_sub, Matrix.sub_mul, h₁ π, h₂ π]

/-- The `S_m`-twirling symmetrization channel (eq. `\label{eq:sym_kernel}`):
`O^{sym} = (1 / m!) ∑_{π ∈ S_m} P_{π⁻¹} O P_π`. -/
def symmetrizeKernel {m : ℕ} (O : Matrix (Fin m → d) (Fin m → d) ℂ) :
    Matrix (Fin m → d) (Fin m → d) ℂ :=
  ((Nat.factorial m : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin m),
    (permMatrix (d := d) π)ᴴ * O * permMatrix (d := d) π

theorem symmetrizeKernel_def {m : ℕ} (O : Matrix (Fin m → d) (Fin m → d) ℂ) :
    symmetrizeKernel O =
      ((Nat.factorial m : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin m),
        (permMatrix (d := d) π)ᴴ * O * permMatrix (d := d) π :=
  rfl

theorem isPermInvariant_symmetrizeKernel {m : ℕ}
    (O : Matrix (Fin m → d) (Fin m → d) ℂ) :
    IsPermInvariant (symmetrizeKernel O) := by
  intro σ
  rw [symmetrizeKernel_def, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
  refine (Finset.sum_congr rfl fun π _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.mulRight σ) fun π ↦
      (permMatrix (d := d) π)ᴴ * (O * permMatrix (d := d) π))
  rw [← Matrix.mul_assoc ((permMatrix (d := d) σ)ᴴ), ← Matrix.conjTranspose_mul, permMatrix_mul]
  rfl

theorem IsHermitian.symmetrizeKernel {m : ℕ} {O : Matrix (Fin m → d) (Fin m → d) ℂ}
    (hO : O.IsHermitian) : (symmetrizeKernel O).IsHermitian := by
  rw [Matrix.IsHermitian, symmetrizeKernel_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have hstar : star ((Nat.factorial m : ℂ)⁻¹) = (Nat.factorial m : ℂ)⁻¹ := by simp
  rw [hstar]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hO.eq, Matrix.mul_assoc]

theorem symmetrizeKernel_eq_self {m : ℕ} {O : Matrix (Fin m → d) (Fin m → d) ℂ}
    (hO : IsPermInvariant O) : symmetrizeKernel O = O := by
  rw [symmetrizeKernel_def]
  simp_rw [hO _]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]

/-- Symmetrizing over `S_m` preserves expectation on every i.i.d. state `ρ^{⊗ m}`. -/
theorem qExpect_symmetrizeKernel {m : ℕ} (ρ : Matrix d d ℂ)
    (O : Matrix (Fin m → d) (Fin m → d) ℂ) :
    qExpect (ρ.kroneckerPower (Fin m)) (symmetrizeKernel O) =
      qExpect (ρ.kroneckerPower (Fin m)) O := by
  rw [qExpect_def, symmetrizeKernel_def, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul,
    Matrix.trace_sum]
  have hterm (π : Equiv.Perm (Fin m)) :
      ((permMatrix (d := d) π)ᴴ * O * permMatrix (d := d) π *
          ρ.kroneckerPower (Fin m)).trace =
        (O * ρ.kroneckerPower (Fin m)).trace := by
    rw [Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ), Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ),
      Matrix.trace_mul_comm, Matrix.mul_assoc O (permMatrix (d := d) π),
      permMatrix_mul_kroneckerPower, ← Matrix.mul_assoc O, Matrix.mul_assoc (O * _),
      permMatrix_mul_conjTranspose_self, Matrix.mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    one_mul, qExpect_def]

/-- **Proposition 1 (`\label{prop:rao_blackwell}`, Variance Reduction via Symmetrization)**:
for any density matrix `ρ` and Hermitian `m`-copy observable `O`, permutation-averaging
over `S_m` cannot increase the quantum variance on `ρ^{⊗ m}`. -/
theorem qVar_symmetrizeKernel_le {m : ℕ} {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {O : Matrix (Fin m → d) (Fin m → d) ℂ} (hO : O.IsHermitian) :
    qVar (ρ.kroneckerPower (Fin m)) (symmetrizeKernel O) ≤
      qVar (ρ.kroneckerPower (Fin m)) O := by
  rw [qVar_def, qVar_def, qExpect_symmetrizeKernel]
  suffices hmom :
      qExpect (ρ.kroneckerPower (Fin m)) ((symmetrizeKernel O) ^ 2) ≤
        qExpect (ρ.kroneckerPower (Fin m)) (O ^ 2) by
    linarith
  let N : ℝ := (Nat.factorial m : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  let X : Equiv.Perm (Fin m) → Matrix (Fin m → d) (Fin m → d) ℂ :=
    fun π ↦ (permMatrix (d := d) π)ᴴ * O * permMatrix (d := d) π
  let M : Matrix (Fin m → d) (Fin m → d) ℂ := symmetrizeKernel O
  have hM_def : (N : ℂ) • M = ∑ π : Equiv.Perm (Fin m), X π := by
    simp only [M, symmetrizeKernel_def, X, N, Complex.ofReal_natCast]
    rw [← mul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_smul]
  have hX_herm (π : Equiv.Perm (Fin m)) : (X π).IsHermitian := by
    simp only [X, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hO.eq, Matrix.mul_assoc]
  have hM_herm : M.IsHermitian := IsHermitian.symmetrizeKernel hO
  have hcard : (Fintype.card (Equiv.Perm (Fin m)) : ℂ) = N := by
    simp [N, Fintype.card_perm]
  have hid :
      (∑ π : Equiv.Perm (Fin m), (X π - M) ^ 2) =
        (∑ π : Equiv.Perm (Fin m), (X π) ^ 2) - (N : ℂ) • M ^ 2 := by
    have hterm (π : Equiv.Perm (Fin m)) :
        (X π - M) ^ 2 = (X π) ^ 2 - X π * M - M * X π + M ^ 2 := by
      rw [sq, sq, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← hM_def, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, hcard]
    have hsm : (N : ℂ) • M * M = (N : ℂ) • M ^ 2 := by rw [Matrix.smul_mul, sq]
    have hms : M * ((N : ℂ) • M) = (N : ℂ) • M ^ 2 := by rw [Matrix.mul_smul, sq]
    rw [hsm, hms]
    abel
  have hρm : (ρ.kroneckerPower (Fin m)).IsDensityMatrix := kroneckerPower_isDensityMatrix hρ
  have hdiff_nonneg :
      0 ≤ qExpect (ρ.kroneckerPower (Fin m)) (∑ π : Equiv.Perm (Fin m), (X π - M) ^ 2) := by
    rw [qExpect_def, Finset.sum_mul, Matrix.trace_sum, map_sum]
    refine Finset.sum_nonneg fun π _ ↦ ?_
    have hHerm : (X π - M).IsHermitian := (hX_herm π).sub hM_herm
    have hsq : (X π - M) ^ 2 = (X π - M)ᴴ * (X π - M) := by rw [hHerm.eq, sq]
    change 0 ≤ qExpect (ρ.kroneckerPower (Fin m)) ((X π - M) ^ 2)
    rw [hsq]
    exact qExpect_conjTranspose_mul_self_nonneg hρm _
  rw [hid, qExpect_sub, show (N : ℂ) • M ^ 2 = N • M ^ 2 from rfl, qExpect_smul_real]
    at hdiff_nonneg
  have hX_exp (π : Equiv.Perm (Fin m)) :
      qExpect (ρ.kroneckerPower (Fin m)) ((X π) ^ 2) =
        qExpect (ρ.kroneckerPower (Fin m)) (O ^ 2) := by
    have hX2 : (X π) ^ 2 = (permMatrix (d := d) π)ᴴ * O ^ 2 * permMatrix (d := d) π := by
      simp only [X, sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (permMatrix (d := d) π) (permMatrix (d := d) π)ᴴ,
        permMatrix_mul_conjTranspose_self, Matrix.one_mul]
    rw [hX2, qExpect_def, qExpect_def, Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ),
      Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ), Matrix.trace_mul_comm,
      Matrix.mul_assoc (O ^ 2) (permMatrix (d := d) π), permMatrix_mul_kroneckerPower,
      ← Matrix.mul_assoc (O ^ 2), Matrix.mul_assoc (O ^ 2 * _),
      permMatrix_mul_conjTranspose_self, Matrix.mul_one]
  have hsum_exp :
      qExpect (ρ.kroneckerPower (Fin m)) (∑ π : Equiv.Perm (Fin m), (X π) ^ 2) =
        N * qExpect (ρ.kroneckerPower (Fin m)) (O ^ 2) := by
    rw [qExpect_def, Finset.sum_mul, Matrix.trace_sum, map_sum]
    simp_rw [← qExpect_def, hX_exp]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_exp] at hdiff_nonneg
  nlinarith

/-- Self-adjoint local kernel (repaired `\label{eq:mono_kernel_cons}` with `P_{γ_m}ᴴ` on the
right) for the homogeneous monomial `Tr[B ρ^m]`. -/
def monoHermKernel (m : ℕ) (B : Matrix d d ℂ) :
    Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ :=
  (1 / 2 : ℂ) •
    (permMatrix (d := d) (backwardCycle (m + 1)) * Matrix.subsystemLift 0 B +
      Matrix.subsystemLift 0 B * (permMatrix (d := d) (backwardCycle (m + 1)))ᴴ)

theorem IsHermitian.monoHermKernel {m : ℕ} {B : Matrix d d ℂ} (hB : B.IsHermitian) :
    (monoHermKernel m B).IsHermitian := by
  rw [Matrix.IsHermitian, Papers.arxiv_2609_08745.monoHermKernel, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.subsystemLift_conjTranspose, hB.eq]
  congr 1
  · simp
  · exact add_comm _ _

end SymmetrizationRaoBlackwell

theorem subsystemLift_zero_eq_piKronecker {d : Type*} [DecidableEq d] {m : ℕ}
    (B : Matrix d d ℂ) :
    Matrix.subsystemLift (0 : Fin (m + 1)) B =
      Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) B fun _ ↦ 1) := by
  ext u v
  simp only [Matrix.subsystemLift_apply, Matrix.piKronecker_apply, Fin.prod_univ_succ,
    Fin.cases_zero, Fin.cases_succ, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ,
    true_implies]
  have hiff : (∀ j : Fin (m + 1), j ≠ 0 → u j = v j) ↔ ∀ i : Fin m, u i.succ = v i.succ := by
    rw [Fin.forall_fin_succ]
    simp [Fin.succ_ne_zero]
  split_ifs with h1 h2 h3
  · rw [mul_one]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rw [mul_zero]

theorem qExpect_monoHermKernel {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ}
    {ρ B : Matrix d d ℂ} (hρ : ρ.IsHermitian) (hB : B.IsHermitian) :
    qExpect (ρ.kroneckerPower (Fin (m + 1))) (monoHermKernel m B) =
      RCLike.re (B * ρ ^ (m + 1)).trace := by
  have hpi (A : Matrix d d ℂ) :
      Matrix.subsystemLift (0 : Fin (m + 1)) B *
          Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) A fun _ : Fin m ↦ ρ) =
        Matrix.piKronecker
          (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (B * A) fun _ : Fin m ↦ ρ) := by
    rw [subsystemLift_zero_eq_piKronecker, Matrix.piKronecker_mul]
    refine congrArg Matrix.piKronecker (funext fun i ↦ Fin.cases rfl (fun _ ↦ by simp) i)
  have hkr : ρ.kroneckerPower (Fin (m + 1)) =
      Matrix.piKronecker (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) ρ fun _ ↦ ρ) := by
    ext x y
    simp only [Matrix.kroneckerPower_apply, Matrix.piKronecker_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Fin.cases rfl (fun _ ↦ rfl) i
  have htr1 :
      (permMatrix (d := d) (backwardCycle (m + 1)) * Matrix.subsystemLift 0 B *
          ρ.kroneckerPower (Fin (m + 1))).trace =
        (B * ρ ^ (m + 1)).trace := by
    rw [Matrix.mul_assoc, hkr, hpi, trace_permMatrix_backwardCycle_piKronecker, finMatProd_succ,
      show Fin.tail (Fin.cases (motive := fun _ ↦ Matrix d d ℂ) (B * ρ) fun _ : Fin m ↦ ρ) =
        fun _ : Fin m ↦ ρ by ext; rfl,
      finMatProd_const, Fin.cases_zero, Matrix.mul_assoc, ← pow_succ']
  have htr2_conj :
      ((Matrix.subsystemLift (0 : Fin (m + 1)) B *
          (permMatrix (d := d) (backwardCycle (m + 1)))ᴴ *
          ρ.kroneckerPower (Fin (m + 1)))ᴴ).trace =
        (B * ρ ^ (m + 1)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.subsystemLift_conjTranspose, hB.eq,
      show (ρ.kroneckerPower (Fin (m + 1)))ᴴ = ρ.kroneckerPower (Fin (m + 1)) by
        rw [kroneckerPower_eq_piKronecker, Matrix.piKronecker_conjTranspose]
        congr 1
        funext _
        exact hρ.eq,
      Matrix.trace_mul_comm (ρ.kroneckerPower (Fin (m + 1))), htr1]
  have htr2 :
      (Matrix.subsystemLift (0 : Fin (m + 1)) B *
          (permMatrix (d := d) (backwardCycle (m + 1)))ᴴ *
          ρ.kroneckerPower (Fin (m + 1))).trace =
        star ((B * ρ ^ (m + 1)).trace) := by
    rw [← star_star (Matrix.trace _), ← Matrix.trace_conjTranspose, htr2_conj]
  have hreal : star ((B * ρ ^ (m + 1)).trace) = (B * ρ ^ (m + 1)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
      hρ.eq, hB.eq, Matrix.trace_mul_comm]
  rw [qExpect_def, monoHermKernel, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul,
    Matrix.trace_add, htr1, htr2, hreal, ← two_mul, smul_eq_mul]
  have hhalf : (1 / 2 : ℂ) * (2 * (B * ρ ^ (m + 1)).trace) = (B * ρ ^ (m + 1)).trace := by ring
  rw [hhalf]

end arxiv_2609_08745

end Papers
