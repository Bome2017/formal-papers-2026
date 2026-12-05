module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyuan Yang, Charles Yuan, "The
   Time-Space Complexity of Checking Multiple Assertions in Quantum Programs", arXiv:2607.11665,
   https://arxiv.org/abs/2607.11665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Multiple-Assertion Checking

This module defines the mathematical framework of Shengyuan Yang and Charles Yuan,
*The Time-Space Complexity of Checking Multiple Assertions in Quantum Programs*
(`arXiv:2607.11665`), using canonical `Mathlib` and `Cslib.Quantum` carriers.

## Main definitions

* `IsProjector`: orthogonal projectors (`P * P = P` and `P.IsHermitian`).
* `permMatrix`, `ancillaBitFlip`: permutation and single-ancilla Pauli-`X` unitaries.
* `singleAncillaChecker`, `checkerUnitary`: checker unitaries `P ⊗ I + (I - P) ⊗ X`.
* `QuantumProgram`, `bareStep`, `bareStateBefore`, `bareFinalState`, `failProb`:
  quantum programs with `n` projector assertions on `q` program qubits.
* `HasDeterministicFailurePattern`, `HasGapPromise`: deterministic and gapped promises.
* `taskList`, `taskExist`, `taskFirst`, `listAllProb`, `existFailProb`, `firstFailProb`:
  the three assertion-checking and bit-string distinguishing tasks.
* `BlockOp`, `Instrumentation`, `execStateBefore`, `execStateAfter`, `execFinalState`,
  `Readout`, `readoutProb`, `Strategy`, `Strategy.SolvesTask`: terminal-measurement
  instrumentations and multi-round assertion-checking strategies.
* `UnitaryTransitionSystem`, `MultiRoundUTS`, `segmentUnitary`, `inputOperator`,
  `finalState`, `prefixZeroState`, `MultiRoundUTS.SolvesTask`: finite-dimensional
  unitary transition systems (Section 4, Definitions `def:unitary-transition-system`
  and `def:distinguish`).
-/

public section

namespace Papers.arxiv_2607_11665

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Unitary action on `EuclideanSpace` and Kronecker products -/

/-- Applying a unitary matrix preserves the inner product on `EuclideanSpace`. -/
theorem inner_toEuclideanCLM_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U ψ)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U φ) = inner ℂ ψ φ := by
  have hnorm : ∀ v : EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v‖ = ‖v‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU
  let f : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    { toLinearMap := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U).toLinearMap
      norm_map' := hnorm }
  exact f.inner_map_map ψ φ

/-- Adjoint identity for `Matrix.toEuclideanCLM`. -/
theorem inner_toEuclideanCLM_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ) φ =
      inner ℂ ψ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Aᴴ φ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  ring

/-- Adjoint identity on the right for `Matrix.toEuclideanCLM`. -/
theorem inner_toEuclideanCLM_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ ψ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A φ) =
      inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Aᴴ ψ) φ := by
  simpa [Matrix.conjTranspose_conjTranspose] using
    (inner_toEuclideanCLM_left Aᴴ ψ φ).symm

/-- Norm preservation for a unitary matrix acting via `Matrix.toEuclideanCLM`. -/
theorem norm_toEuclideanCLM_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U ψ‖ = ‖ψ‖ :=
  (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU ψ

/-- Kronecker product action on a product state in `EuclideanSpace`. -/
theorem toEuclideanCLM_kronecker_prodState {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (A ⊗ₖ B) (prodState ψ φ) =
      prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ)
        (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) B φ) := by
  ext p
  simp only [Matrix.ofLp_toEuclideanCLM, prodState_apply]
  exact congrFun (kronecker_mulVec_prodState A B ψ φ) p

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU hV ⊢
  rw [Matrix.star_eq_conjTranspose] at hU hV ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

/-- Every unitary matrix has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    @Norm.norm (Matrix ι ι ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm U ≤ 1 := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℂ)
  change ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [one_mul, norm_toEuclideanCLM_unitary hU]

/-! ### Orthogonal projectors -/

/-- A square complex matrix `P` is an orthogonal projector if `P^2 = P` and `Pᴴ = P`. -/
def IsProjector {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  P * P = P ∧ P.IsHermitian

theorem isProjector_iff {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) :
    IsProjector P ↔ P * P = P ∧ P.IsHermitian :=
  Iff.rfl

theorem IsProjector.mul_self {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsProjector P) : P * P = P :=
  hP.1

theorem IsProjector.isHermitian {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsProjector P) : P.IsHermitian :=
  hP.2

theorem IsProjector.one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsProjector P) : IsProjector (1 - P) := by
  refine ⟨?_, ?_⟩
  · calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP.1]; abel
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.2.eq]

theorem IsProjector.mul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsProjector P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.1, sub_self]

theorem IsProjector.one_sub_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsProjector P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.1, sub_self]

/-- Outer product `|ψ⟩⟨ψ|` of a unit vector is an orthogonal projector. -/
theorem IsProjector.pureState {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : IsProjector (pureState ψ) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, pureState_apply]
    have hsum : ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k = 1 := by
      have h1 : inner ℂ ψ ψ = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hψ]; simp
      rw [PiLp.inner_apply] at h1
      simpa only [RCLike.inner_apply, RCLike.star_def, mul_comm] using h1
    calc ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
        = ψ.ofLp i * (∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k) * star (ψ.ofLp j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hsum, mul_one]
  · ext i j
    simp [Matrix.conjTranspose_apply, pureState_apply, mul_comm]

/-- Pythagorean decomposition for an orthogonal projector: `‖Pψ‖² + ‖(I - P)ψ‖² = ‖ψ‖²`. -/
theorem IsProjector.pythagorean {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsProjector P) (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P ψ‖ ^ 2 +
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have horth : inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P ψ)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P) ψ) = 0 := by
    rw [inner_toEuclideanCLM_left, hP.2.eq]
    have hmul : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P) ψ) = 0 := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← map_mul, hP.mul_one_sub, map_zero, zero_apply]
    rw [hmul, inner_zero_right]
  have hsum : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P ψ +
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P) ψ = ψ := by
    rw [← add_apply, ← map_add, add_sub_cancel, map_one, one_apply_eq_self]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at hsq
  simpa only [sq] using hsq.symm

/-- Failing probability is zero iff `Pψ = ψ`. -/
theorem norm_one_sub_sq_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P) ψ‖ ^ 2 = 0 ↔
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P ψ = ψ := by
  rw [sq_eq_zero_iff, norm_eq_zero, map_sub, map_one, sub_apply, one_apply_eq_self,
    sub_eq_zero, eq_comm]

/-- For a unit vector `ψ`, failing probability is `1` iff `Pψ = 0`. -/
theorem IsProjector.norm_one_sub_sq_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P) ψ‖ ^ 2 = 1 ↔
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P ψ = 0 := by
  have hpyth := hP.pythagorean ψ
  rw [hψ, one_pow] at hpyth
  constructor
  · intro h1
    have h0 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P ψ‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at hpyth
    exact hpyth

/-! ### Permutation matrices, ancilla bit-flip, and checker unitaries -/

/-- The permutation matrix sending `|x⟩ ↦ |σ x⟩`. -/
noncomputable def permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    Matrix ι ι ℂ :=
  fun i j => if i = σ j then 1 else 0

@[simp]
theorem permMatrix_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    permMatrix σ i j = if i = σ j then 1 else 0 := by
  rfl

theorem permMatrix_one {ι : Type*} [DecidableEq ι] :
    permMatrix (1 : Equiv.Perm ι) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [permMatrix_apply, Matrix.one_apply, h]

theorem permMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ τ : Equiv.Perm ι) :
    permMatrix σ * permMatrix τ = permMatrix (σ * τ) := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (τ j)]
  · by_cases h : i = σ (τ j) <;> simp [h]
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMatrix_conjTranspose {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    (permMatrix σ)ᴴ = permMatrix σ⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permMatrix_apply]
  split_ifs with h₁ h₂ h₃
  · exact star_one ℂ
  · exfalso; exact h₂ (by rw [h₁]; exact (Equiv.symm_apply_apply σ i).symm)
  · exfalso; exact h₁ (by rw [h₃]; exact (Equiv.apply_symm_apply σ j).symm)
  · exact star_zero ℂ

/-- Every permutation matrix is unitary. -/
theorem permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : permMatrix σ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    permMatrix_conjTranspose, permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- A permutation matrix maps computational basis state `|x⟩` to `|σ x⟩`. -/
theorem toEuclideanCLM_permMatrix_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (x : ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (permMatrix σ) (ket x) = ket (σ x) := by
  ext i
  change ∑ j : ι, permMatrix σ i j * (ket x).ofLp j = (ket (σ x)).ofLp i
  rw [Finset.sum_eq_single x]
  · simp [permMatrix_apply, ket_apply]
  · intro j _ hj; simp [ket_apply, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The involution on `m`-bit strings flipping coordinate `a`. -/
def bitFlipPerm {m : ℕ} (a : Fin m) : Equiv.Perm (Fin m → Bool) where
  toFun x := Function.update x a (!x a)
  invFun x := Function.update x a (!x a)
  left_inv x := by
    ext i
    by_cases hi : i = a
    · subst hi; simp
    · simp [Function.update, hi]
  right_inv x := by
    ext i
    by_cases hi : i = a
    · subst hi; simp
    · simp [Function.update, hi]

@[simp]
theorem bitFlipPerm_apply {m : ℕ} (a : Fin m) (x : Fin m → Bool) :
    bitFlipPerm a x = Function.update x a (!x a) := by
  rfl

theorem bitFlipPerm_inv {m : ℕ} (a : Fin m) : (bitFlipPerm a)⁻¹ = bitFlipPerm a := by
  rfl

theorem bitFlipPerm_mul_self {m : ℕ} (a : Fin m) : bitFlipPerm a * bitFlipPerm a = 1 := by
  ext x i
  by_cases hi : i = a
  · subst hi; simp
  · simp [Function.update, hi]

/-- The ancilla-only Pauli-`X` gate `X_a` acting on ancilla qubit `a : Fin m`. -/
noncomputable def ancillaBitFlip (m : ℕ) (a : Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  permMatrix (bitFlipPerm a)

theorem ancillaBitFlip_isHermitian (m : ℕ) (a : Fin m) :
    (ancillaBitFlip m a).IsHermitian := by
  rw [Matrix.IsHermitian, ancillaBitFlip, permMatrix_conjTranspose, bitFlipPerm_inv]

theorem ancillaBitFlip_mul_self (m : ℕ) (a : Fin m) :
    ancillaBitFlip m a * ancillaBitFlip m a = 1 := by
  rw [ancillaBitFlip, permMatrix_mul, bitFlipPerm_mul_self, permMatrix_one]

theorem ancillaBitFlip_mem_unitaryGroup (m : ℕ) (a : Fin m) :
    ancillaBitFlip m a ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  permMatrix_mem_unitaryGroup (bitFlipPerm a)

theorem toEuclideanCLM_ancillaBitFlip_ket (m : ℕ) (a : Fin m) (x : Fin m → Bool) :
    Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (ancillaBitFlip m a) (ket x) =
      ket (Function.update x a (!x a)) :=
  toEuclideanCLM_permMatrix_ket (bitFlipPerm a) x

/-- Single-ancilla checker unitary `C = P ⊗ I + (I - P) ⊗ X` (Eq. `eq:checker`, Appendix A.1). -/
noncomputable def singleAncillaChecker {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ) :
    Matrix (ι × Bool) (ι × Bool) ℂ :=
  P ⊗ₖ (1 : Matrix Bool Bool ℂ) + (1 - P) ⊗ₖ pauliX

theorem singleAncillaChecker_eq {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ) :
    singleAncillaChecker P = P ⊗ₖ (1 : Matrix Bool Bool ℂ) + (1 - P) ⊗ₖ pauliX := by
  rfl

theorem singleAncillaChecker_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) :
    (singleAncillaChecker P).IsHermitian := by
  rw [Matrix.IsHermitian, singleAncillaChecker, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    hP.2.eq, hP.one_sub.2.eq, Matrix.conjTranspose_one, pauliX_isHermitian.eq]

/-- The single-ancilla checker unitary is Hermitian, involutive, and unitary. -/
theorem singleAncillaChecker_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) :
    singleAncillaChecker P ∈ Matrix.unitaryGroup (ι × Bool) ℂ := by
  have hH := singleAncillaChecker_isHermitian hP
  have hsq : singleAncillaChecker P * singleAncillaChecker P = 1 := by
    rw [singleAncillaChecker]
    calc (P ⊗ₖ (1 : Matrix Bool Bool ℂ) + (1 - P) ⊗ₖ pauliX) *
          (P ⊗ₖ (1 : Matrix Bool Bool ℂ) + (1 - P) ⊗ₖ pauliX)
        = (P * P) ⊗ₖ (1 * 1) + (P * (1 - P)) ⊗ₖ (1 * pauliX) +
          ((1 - P) * P) ⊗ₖ (pauliX * 1) + ((1 - P) * (1 - P)) ⊗ₖ (pauliX * pauliX) := by
            rw [add_mul, mul_add, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; abel
      _ = P ⊗ₖ 1 + (1 - P) ⊗ₖ 1 := by
            rw [hP.1, hP.mul_one_sub, hP.one_sub_mul, hP.one_sub.1, pauliX_mul_self,
              mul_one, Matrix.zero_kronecker, Matrix.zero_kronecker, add_zero, add_zero]
      _ = (P + (1 - P)) ⊗ₖ 1 := (Matrix.add_kronecker P (1 - P) 1).symm
      _ = 1 := by rw [add_sub_cancel, Matrix.one_kronecker_one]
  exact hH.mem_unitaryGroup_of_mul_self hsq

/-- Multi-ancilla checker unitary `C_{P → a} = P ⊗ I + (I - P) ⊗ X_a`. -/
noncomputable def checkerUnitary {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ)
    (m : ℕ) (a : Fin m) :
    Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ :=
  P ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) + (1 - P) ⊗ₖ ancillaBitFlip m a

theorem checkerUnitary_eq {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℂ)
    (m : ℕ) (a : Fin m) :
    checkerUnitary P m a =
      P ⊗ₖ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) + (1 - P) ⊗ₖ ancillaBitFlip m a := by
  rfl

/-- The multi-ancilla checker unitary `C_{P → a}` is unitary for every orthogonal projector `P`. -/
theorem checkerUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsProjector P) (m : ℕ) (a : Fin m) :
    checkerUnitary P m a ∈ Matrix.unitaryGroup (ι × (Fin m → Bool)) ℂ := by
  have hH : (checkerUnitary P m a).IsHermitian := by
    rw [Matrix.IsHermitian, checkerUnitary, Matrix.conjTranspose_add,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      hP.2.eq, hP.one_sub.2.eq, Matrix.conjTranspose_one, (ancillaBitFlip_isHermitian m a).eq]
  have hsq : checkerUnitary P m a * checkerUnitary P m a = 1 := by
    rw [checkerUnitary]
    calc (P ⊗ₖ (1 : Matrix _ _ ℂ) + (1 - P) ⊗ₖ ancillaBitFlip m a) *
          (P ⊗ₖ (1 : Matrix _ _ ℂ) + (1 - P) ⊗ₖ ancillaBitFlip m a)
        = (P * P) ⊗ₖ (1 * 1) + (P * (1 - P)) ⊗ₖ (1 * ancillaBitFlip m a) +
          ((1 - P) * P) ⊗ₖ (ancillaBitFlip m a * 1) +
          ((1 - P) * (1 - P)) ⊗ₖ (ancillaBitFlip m a * ancillaBitFlip m a) := by
            rw [add_mul, mul_add, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; abel
      _ = P ⊗ₖ 1 + (1 - P) ⊗ₖ 1 := by
            rw [hP.1, hP.mul_one_sub, hP.one_sub_mul, hP.one_sub.1,
              ancillaBitFlip_mul_self m a, mul_one, Matrix.zero_kronecker,
              Matrix.zero_kronecker, add_zero, add_zero]
      _ = (P + (1 - P)) ⊗ₖ 1 := (Matrix.add_kronecker P (1 - P) 1).symm
      _ = 1 := by rw [add_sub_cancel, Matrix.one_kronecker_one]
  exact hH.mem_unitaryGroup_of_mul_self hsq

/-- Action of `checkerUnitary P m a` on a product state `|φ⟩ ⊗ |ξ⟩`. -/
theorem toEuclideanCLM_checkerUnitary_prodState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (m : ℕ) (a : Fin m)
    (φ : EuclideanSpace ℂ ι) (ξ : EuclideanSpace ℂ (Fin m → Bool)) :
    Matrix.toEuclideanCLM (n := ι × (Fin m → Bool)) (𝕜 := ℂ) (checkerUnitary P m a)
        (prodState φ ξ) =
      prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P φ) ξ +
      prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P) φ)
        (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (ancillaBitFlip m a) ξ) := by
  rw [checkerUnitary, map_add, add_apply,
    toEuclideanCLM_kronecker_prodState, toEuclideanCLM_kronecker_prodState,
    map_one, one_apply_eq_self]

/-- On a passing program state `P|φ⟩ = |φ⟩`, `checkerUnitary` acts as the identity. -/
theorem toEuclideanCLM_checkerUnitary_pass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} {φ : EuclideanSpace ℂ ι}
    (hpass : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P φ = φ)
    (m : ℕ) (a : Fin m) (ξ : EuclideanSpace ℂ (Fin m → Bool)) :
    Matrix.toEuclideanCLM (n := ι × (Fin m → Bool)) (𝕜 := ℂ) (checkerUnitary P m a)
        (prodState φ ξ) = prodState φ ξ := by
  rw [toEuclideanCLM_checkerUnitary_prodState, hpass]
  have hsub : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P) φ = 0 := by
    rw [map_sub, map_one, sub_apply, one_apply_eq_self, hpass, sub_self]
  rw [hsub]
  ext p
  simp [prodState_apply]

/-- On a failing program state `P|φ⟩ = 0`, `checkerUnitary` acts as `I ⊗ X_a`. -/
theorem toEuclideanCLM_checkerUnitary_fail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} {φ : EuclideanSpace ℂ ι}
    (hfail : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) P φ = 0)
    (m : ℕ) (a : Fin m) (ξ : EuclideanSpace ℂ (Fin m → Bool)) :
    Matrix.toEuclideanCLM (n := ι × (Fin m → Bool)) (𝕜 := ℂ) (checkerUnitary P m a)
        (prodState φ ξ) =
      prodState φ (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (ancillaBitFlip m a) ξ) := by
  rw [toEuclideanCLM_checkerUnitary_prodState, hfail]
  have hsub : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - P) φ = φ := by
    rw [map_sub, map_one, sub_apply, one_apply_eq_self, hfail, sub_zero]
  rw [hsub]
  ext p
  simp [prodState_apply]

/-! ### Quantum programs with assertions -/

/-- A `q`-qubit quantum program with `n` runtime assertions `A₁, ..., Aₙ` interleaved with
`n + 1` unitary program segments `U₀, ..., Uₙ`. -/
structure QuantumProgram (q n : ℕ) where
  /-- Initial pure state `|φ₀⟩` of the program register. -/
  init : EuclideanSpace ℂ (Fin q → Bool)
  /-- The initial state is a unit vector. -/
  init_norm : ‖init‖ = 1
  /-- Unitary program segments `U₀, ..., Uₙ`. -/
  segments : Fin (n + 1) → Matrix.unitaryGroup (Fin q → Bool) ℂ
  /-- Orthogonal projectors `P₁, ..., Pₙ` (0-indexed) defining the pass subspaces. -/
  projectors : Fin n → Matrix (Fin q → Bool) (Fin q → Bool) ℂ
  /-- Each assertion operator is an orthogonal projector. -/
  isProjector : ∀ i : Fin n, IsProjector (projectors i)

/-- Bare execution trajectory `|φ_k⟩`: `bareStep Q 0 = |φ₀⟩`, and for `k ≤ n`,
`bareStep Q (k + 1) = U_k (bareStep Q k)`. -/
noncomputable def bareStep {q n : ℕ} (Q : QuantumProgram q n) :
    ℕ → EuclideanSpace ℂ (Fin q → Bool)
  | 0 => Q.init
  | k + 1 =>
      if h : k ≤ n then
        Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
          (Q.segments ⟨k, Nat.lt_succ_of_le h⟩).1 (bareStep Q k)
      else
        bareStep Q k

@[simp]
theorem bareStep_zero {q n : ℕ} (Q : QuantumProgram q n) :
    bareStep Q 0 = Q.init := by
  rfl

theorem bareStep_succ_of_le {q n : ℕ} (Q : QuantumProgram q n) {k : ℕ} (hk : k ≤ n) :
    bareStep Q (k + 1) =
      Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
        (Q.segments ⟨k, Nat.lt_succ_of_le hk⟩).1 (bareStep Q k) := by
  simp [bareStep, hk]

theorem bareStep_succ_of_gt {q n : ℕ} (Q : QuantumProgram q n) {k : ℕ} (hk : ¬ k ≤ n) :
    bareStep Q (k + 1) = bareStep Q k := by
  simp [bareStep, hk]

/-- Bare-execution state `|φ_{i+1}⟩` immediately before the `i`-th assertion (0-indexed). -/
noncomputable def bareStateBefore {q n : ℕ} (Q : QuantumProgram q n) (i : Fin n) :
    EuclideanSpace ℂ (Fin q → Bool) :=
  bareStep Q (i.1 + 1)

theorem bareStateBefore_eq {q n : ℕ} (Q : QuantumProgram q n) (i : Fin n) :
    bareStateBefore Q i = bareStep Q (i.1 + 1) := by
  rfl

/-- Final bare-execution state `U_n |φ_n⟩` after all segments. -/
noncomputable def bareFinalState {q n : ℕ} (Q : QuantumProgram q n) :
    EuclideanSpace ℂ (Fin q → Bool) :=
  bareStep Q (n + 1)

theorem bareFinalState_eq {q n : ℕ} (Q : QuantumProgram q n) :
    bareFinalState Q = bareStep Q (n + 1) := by
  rfl

theorem norm_bareStep {q n : ℕ} (Q : QuantumProgram q n) (k : ℕ) :
    ‖bareStep Q k‖ = 1 := by
  induction k with
  | zero => exact Q.init_norm
  | succ k ih =>
    by_cases h : k ≤ n
    · rw [bareStep_succ_of_le Q h, norm_toEuclideanCLM_unitary (Q.segments _).2, ih]
    · simp [bareStep, h, ih]

theorem norm_bareStateBefore {q n : ℕ} (Q : QuantumProgram q n) (i : Fin n) :
    ‖bareStateBefore Q i‖ = 1 :=
  norm_bareStep Q (i.1 + 1)

theorem norm_bareFinalState {q n : ℕ} (Q : QuantumProgram q n) :
    ‖bareFinalState Q‖ = 1 :=
  norm_bareStep Q (n + 1)

/-- The bare-execution failure probability `p_i = ‖(I - P_i)|φ_i⟩‖²` of assertion `i`. -/
noncomputable def failProb {q n : ℕ} (Q : QuantumProgram q n) (i : Fin n) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
    (1 - Q.projectors i) (bareStateBefore Q i)‖ ^ 2

theorem failProb_eq {q n : ℕ} (Q : QuantumProgram q n) (i : Fin n) :
    failProb Q i =
      ‖Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
        (1 - Q.projectors i) (bareStateBefore Q i)‖ ^ 2 := by
  rfl

theorem failProb_nonneg {q n : ℕ} (Q : QuantumProgram q n) (i : Fin n) :
    0 ≤ failProb Q i :=
  sq_nonneg _

theorem failProb_le_one {q n : ℕ} (Q : QuantumProgram q n) (i : Fin n) :
    failProb Q i ≤ 1 := by
  have hpyth := (Q.isProjector i).pythagorean (bareStateBefore Q i)
  rw [norm_bareStateBefore, one_pow] at hpyth
  have hnn : 0 ≤ ‖Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
      (Q.projectors i) (bareStateBefore Q i)‖ ^ 2 := sq_nonneg _
  rw [failProb]
  linarith

/-- A program `Q` has deterministic failure pattern `F : Fin n → Bool` if every assertion
fails with probability `1` when `F i = true` and `0` when `F i = false`. -/
def HasDeterministicFailurePattern {q n : ℕ} (Q : QuantumProgram q n)
    (F : Fin n → Bool) : Prop :=
  ∀ i : Fin n, failProb Q i = if F i then 1 else 0

theorem hasDeterministicFailurePattern_iff {q n : ℕ} (Q : QuantumProgram q n)
    (F : Fin n → Bool) :
    HasDeterministicFailurePattern Q F ↔
      ∀ i : Fin n,
        (F i = false → Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
          (Q.projectors i) (bareStateBefore Q i) = bareStateBefore Q i) ∧
        (F i = true → Matrix.toEuclideanCLM (n := Fin q → Bool) (𝕜 := ℂ)
          (Q.projectors i) (bareStateBefore Q i) = 0) := by
  constructor
  · intro h i
    have hi := h i
    constructor
    · intro hf
      rw [hf] at hi
      exact (norm_one_sub_sq_eq_zero_iff (Q.projectors i) (bareStateBefore Q i)).mp hi
    · intro ht
      rw [ht] at hi
      exact ((Q.isProjector i).norm_one_sub_sq_eq_one_iff (norm_bareStateBefore Q i)).mp hi
  · intro h i
    cases hb : F i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (norm_one_sub_sq_eq_zero_iff (Q.projectors i) (bareStateBefore Q i)).mpr
        ((h i).1 hb)
    · simp only [↓reduceIte]
      exact ((Q.isProjector i).norm_one_sub_sq_eq_one_iff (norm_bareStateBefore Q i)).mpr
        ((h i).2 hb)

/-- Gap promise with parameter `η > 0`: every assertion's bare failure probability is either
`0` or at least `η`. -/
def HasGapPromise {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) : Prop :=
  0 < η ∧ ∀ i : Fin n, failProb Q i = 0 ∨ η ≤ failProb Q i

theorem hasGapPromise_iff {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) :
    HasGapPromise Q η ↔ 0 < η ∧ ∀ i : Fin n, failProb Q i = 0 ∨ η ≤ failProb Q i :=
  Iff.rfl

theorem HasDeterministicFailurePattern.hasGapPromise {q n : ℕ} {Q : QuantumProgram q n}
    {F : Fin n → Bool} (hF : HasDeterministicFailurePattern Q F) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) : HasGapPromise Q η := by
  refine ⟨hη0, fun i => ?_⟩
  have hi := hF i
  cases hFi : F i
  · left; rw [hFi] at hi; exact hi
  · right; rw [hFi] at hi; simpa only [↓reduceIte] using hη1.trans_eq hi.symm

/-! ### Assertion-checking and bit-string distinguishing tasks -/

/-- `ListAll` / `List`: set of all failing assertion indices `{i | x i = true}`. -/
def taskList {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

@[simp]
theorem mem_taskList {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    i ∈ taskList x ↔ x i = true := by
  simp [taskList]

/-- `ExistFail` / `Exist`: whether at least one assertion fails. -/
def taskExist {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, x i = true)

/-- `FirstFail` / `First`: the least index `i : Fin n` with `x i = true`, or `none`. -/
def taskFirst {n : ℕ} (x : Fin n → Bool) : Option (Fin n) :=
  (List.finRange n).find? (fun i => x i)

theorem taskList_injective (n : ℕ) : Function.Injective (@taskList n) := by
  intro x y h
  ext i
  have hi : i ∈ taskList x ↔ i ∈ taskList y := by rw [h]
  simp only [taskList, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem taskExist_eq_true_iff {n : ℕ} (x : Fin n → Bool) :
    taskExist x = true ↔ ∃ i : Fin n, x i = true := by
  simp [taskExist]

theorem taskExist_eq_false_iff {n : ℕ} (x : Fin n → Bool) :
    taskExist x = false ↔ x = fun _ => false := by
  simp only [taskExist, decide_eq_false_iff_not, not_exists, Bool.not_eq_true]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem taskFirst_eq_none_iff {n : ℕ} (x : Fin n → Bool) :
    taskFirst x = none ↔ x = fun _ => false := by
  rw [taskFirst, List.find?_eq_none]
  constructor
  · intro h
    ext i
    have hi := h i (List.mem_finRange i)
    simpa using hi
  · intro h i _
    simp [h]

theorem taskFirst_eq_some_iff {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    taskFirst x = some i ↔ x i = true ∧ ∀ j : Fin n, j < i → x j = false := by
  constructor
  · intro h
    have hx : x i = true := List.find?_some h
    refine ⟨hx, fun j hj => ?_⟩
    by_contra hne
    have hjtrue : x j = true := by cases hxj : x j <;> simp_all
    have hidx_j : (List.finRange n)[j.1]'(by simp) = j := by simp
    have hlt : j.1 < (List.finRange n).length := by simp
    have hne_none : taskFirst x ≠ none := by rw [h]; simp
    have hfind := List.find?_eq_some_iff_getElem.mp h
    rcases hfind with ⟨_, ⟨k, hk, hget, hmin⟩⟩
    have hk_eq : k = i.1 := by
      have : (⟨k, by simpa using hk⟩ : Fin n) = i := by simpa using hget
      exact congrArg Fin.val this
    have hj_lt_k : j.1 < k := by rw [hk_eq]; exact hj
    have hfalse := hmin j.1 hj_lt_k
    simp [hjtrue] at hfalse
  · rintro ⟨hxi, hmin⟩
    rw [taskFirst, List.find?_eq_some_iff_getElem]
    refine ⟨hxi, i.1, by simp, by simp, ?_⟩
    intro k hk
    have hk_lt : k < n := lt_trans hk i.2
    have hfk := hmin ⟨k, hk_lt⟩ hk
    simp [hfk]

/-- Probabilistic failure pattern under threshold `η`: `i` fails iff `η ≤ failProb Q i`. -/
noncomputable def probFailurePattern {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) :
    Fin n → Bool :=
  fun i => decide (η ≤ failProb Q i)

theorem probFailurePattern_apply {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) (i : Fin n) :
    probFailurePattern Q η i = decide (η ≤ failProb Q i) := by
  rfl

/-- Bare-execution `ListAll_η` answer on a quantum program `Q`: indices whose bare failure
probability is at least `η`. -/
noncomputable def listAllProb {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) : Finset (Fin n) :=
  taskList (probFailurePattern Q η)

theorem listAllProb_eq {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) :
    listAllProb Q η = taskList (probFailurePattern Q η) := by
  rfl

/-- Bare-execution `ExistFail_η` answer on a quantum program `Q`: whether some assertion has bare
failure probability at least `η`. -/
noncomputable def existFailProb {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) : Bool :=
  taskExist (probFailurePattern Q η)

theorem existFailProb_eq {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) :
    existFailProb Q η = taskExist (probFailurePattern Q η) := by
  rfl

/-- Bare-execution `FirstFail_η` answer on a quantum program `Q`: the least index whose bare
failure probability is at least `η`, or `none`. -/
noncomputable def firstFailProb {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) : Option (Fin n) :=
  taskFirst (probFailurePattern Q η)

theorem firstFailProb_eq {q n : ℕ} (Q : QuantumProgram q n) (η : ℝ) :
    firstFailProb Q η = taskFirst (probFailurePattern Q η) := by
  rfl

theorem probFailurePattern_eq_of_deterministic {q n : ℕ} {Q : QuantumProgram q n}
    {F : Fin n → Bool} (hF : HasDeterministicFailurePattern Q F)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    probFailurePattern Q η = F := by
  ext i
  simp only [probFailurePattern, hF i]
  cases F i
  · simp [not_le.mpr hη0]
  · simp [hη1]

/-! ### Instrumentations and multi-round strategies -/

/-- An elementary operation inside an assertion-handling block `B_i` on an `m`-qubit ancilla
register: either a checker-unitary call `C_{i → a}` or an ancilla-only unitary `V`. -/
inductive BlockOp (m : ℕ) where
  | checker (a : Fin m) : BlockOp m
  | ancillaUnitary (V : Matrix.unitaryGroup (Fin m → Bool) ℂ) : BlockOp m

/-- An instrumentation `I` for a program with `n` assertions using `ancillas` ancilla qubits,
enabling assertions in `enabled`, applying block `block i` at each `i ∈ enabled`, and
terminally measuring the subset `measured` of ancilla qubits. -/
structure Instrumentation (n : ℕ) where
  /-- Number of ancilla qubits allocated by this round. -/
  ancillas : ℕ
  /-- Subset of assertions enabled in this round. -/
  enabled : Finset (Fin n)
  /-- Assertion-handling gate block executed at each enabled assertion index. -/
  block : Fin n → List (BlockOp ancillas)
  /-- Subset of ancilla qubits measured at program termination. -/
  measured : Finset (Fin ancillas)

/-- Joint unitary matrix of a single `BlockOp` at an assertion with projector `P`. -/
noncomputable def applyBlockOp {q m : ℕ} (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    BlockOp m →
      Matrix ((Fin q → Bool) × (Fin m → Bool)) ((Fin q → Bool) × (Fin m → Bool)) ℂ
  | .checker a => checkerUnitary P m a
  | .ancillaUnitary V => (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) ⊗ₖ V.1

@[simp]
theorem applyBlockOp_checker {q m : ℕ} (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (a : Fin m) :
    applyBlockOp P (.checker a) = checkerUnitary P m a := by
  rfl

@[simp]
theorem applyBlockOp_ancillaUnitary {q m : ℕ} (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (V : Matrix.unitaryGroup (Fin m → Bool) ℂ) :
    applyBlockOp P (.ancillaUnitary V) =
      (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) ⊗ₖ V.1 := by
  rfl

theorem applyBlockOp_mem_unitaryGroup {q m : ℕ}
    {P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ} (hP : IsProjector P) (op : BlockOp m) :
    applyBlockOp P op ∈ Matrix.unitaryGroup ((Fin q → Bool) × (Fin m → Bool)) ℂ := by
  cases op with
  | checker a => exact checkerUnitary_mem_unitaryGroup hP m a
  | ancillaUnitary V => exact kronecker_mem_unitaryGroup (one_mem _) V.2

/-- Apply a list of `BlockOp`s sequentially left-to-right to a joint state. -/
noncomputable def applyBlock {q m : ℕ} (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (ops : List (BlockOp m))
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin m → Bool))) :
    EuclideanSpace ℂ ((Fin q → Bool) × (Fin m → Bool)) :=
  ops.foldl (fun st op =>
    Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin m → Bool)) (𝕜 := ℂ)
      (applyBlockOp P op) st) Ψ

@[simp]
theorem applyBlock_nil {q m : ℕ} (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin m → Bool))) :
    applyBlock P [] Ψ = Ψ := by
  rfl

@[simp]
theorem applyBlock_cons {q m : ℕ} (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (op : BlockOp m) (ops : List (BlockOp m))
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin m → Bool))) :
    applyBlock P (op :: ops) Ψ =
      applyBlock P ops (Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin m → Bool)) (𝕜 := ℂ)
        (applyBlockOp P op) Ψ) := by
  rfl

theorem applyBlock_append {q m : ℕ} (P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (ops₁ ops₂ : List (BlockOp m))
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin m → Bool))) :
    applyBlock P (ops₁ ++ ops₂) Ψ = applyBlock P ops₂ (applyBlock P ops₁ Ψ) :=
  List.foldl_append

theorem norm_applyBlock {q m : ℕ} {P : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hP : IsProjector P) (ops : List (BlockOp m))
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin m → Bool))) :
    ‖applyBlock P ops Ψ‖ = ‖Ψ‖ := by
  induction ops generalizing Ψ with
  | nil => rfl
  | cons op ops ih =>
    rw [applyBlock_cons, ih, norm_toEuclideanCLM_unitary (applyBlockOp_mem_unitaryGroup hP op)]

/-- All-zeros bit-string on `m` qubits. -/
def zeroBits (m : ℕ) : Fin m → Bool := fun _ => false

@[simp]
theorem zeroBits_apply (m : ℕ) (i : Fin m) : zeroBits m i = false := by
  rfl

/-- Joint state after executing the first `k` segments and assertion positions of `I(Q)`:
`execStep I Q 0 = |φ₀⟩ ⊗ |0^m⟩`, and for `k < n`, `execStep I Q (k + 1)` applies `U_k ⊗ I`
followed by block `B_k` if `k ∈ I.enabled`. -/
noncomputable def execStep {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n) :
    ℕ → EuclideanSpace ℂ ((Fin q → Bool) × (Fin I.ancillas → Bool))
  | 0 => prodState Q.init (ket (zeroBits I.ancillas))
  | k + 1 =>
      if h : k < n then
        let before := Matrix.toEuclideanCLM
          (n := (Fin q → Bool) × (Fin I.ancillas → Bool)) (𝕜 := ℂ)
          ((Q.segments ⟨k, Nat.lt_succ_of_lt h⟩).1 ⊗ₖ (1 : Matrix _ _ ℂ)) (execStep I Q k)
        if ⟨k, h⟩ ∈ I.enabled then
          applyBlock (Q.projectors ⟨k, h⟩) (I.block ⟨k, h⟩) before
        else
          before
      else
        execStep I Q k

@[simp]
theorem execStep_zero {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n) :
    execStep I Q 0 = prodState Q.init (ket (zeroBits I.ancillas)) := by
  rfl

theorem execStep_succ_of_lt {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    {k : ℕ} (hk : k < n) :
    execStep I Q (k + 1) =
      let before := Matrix.toEuclideanCLM
        (n := (Fin q → Bool) × (Fin I.ancillas → Bool)) (𝕜 := ℂ)
        ((Q.segments ⟨k, Nat.lt_succ_of_lt hk⟩).1 ⊗ₖ (1 : Matrix _ _ ℂ)) (execStep I Q k)
      if ⟨k, hk⟩ ∈ I.enabled then
        applyBlock (Q.projectors ⟨k, hk⟩) (I.block ⟨k, hk⟩) before
      else
        before := by
  simp [execStep, hk]

/-- Joint state immediately before the `i`-th assertion position in `I(Q)`. -/
noncomputable def execStateBefore {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (i : Fin n) : EuclideanSpace ℂ ((Fin q → Bool) × (Fin I.ancillas → Bool)) :=
  Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin I.ancillas → Bool)) (𝕜 := ℂ)
    ((Q.segments i.castSucc).1 ⊗ₖ (1 : Matrix _ _ ℂ)) (execStep I Q i.1)

theorem execStateBefore_eq {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (i : Fin n) :
    execStateBefore I Q i =
      Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin I.ancillas → Bool)) (𝕜 := ℂ)
        ((Q.segments i.castSucc).1 ⊗ₖ (1 : Matrix _ _ ℂ)) (execStep I Q i.1) := by
  rfl

/-- Joint state immediately after the `i`-th assertion position in `I(Q)`. -/
noncomputable def execStateAfter {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (i : Fin n) : EuclideanSpace ℂ ((Fin q → Bool) × (Fin I.ancillas → Bool)) :=
  execStep I Q (i.1 + 1)

theorem execStateAfter_eq_execStep {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (i : Fin n) : execStateAfter I Q i = execStep I Q (i.1 + 1) := by
  rfl

/-- Final joint state of `I(Q)` after the last segment `U_n`. -/
noncomputable def execFinalState {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n) :
    EuclideanSpace ℂ ((Fin q → Bool) × (Fin I.ancillas → Bool)) :=
  Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin I.ancillas → Bool)) (𝕜 := ℂ)
    ((Q.segments ⟨n, Nat.lt_succ_self n⟩).1 ⊗ₖ (1 : Matrix _ _ ℂ)) (execStep I Q n)

theorem execFinalState_eq {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n) :
    execFinalState I Q =
      Matrix.toEuclideanCLM (n := (Fin q → Bool) × (Fin I.ancillas → Bool)) (𝕜 := ℂ)
        ((Q.segments ⟨n, Nat.lt_succ_self n⟩).1 ⊗ₖ (1 : Matrix _ _ ℂ)) (execStep I Q n) := by
  rfl

theorem execStateAfter_eq {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (i : Fin n) :
    execStateAfter I Q i =
      if i ∈ I.enabled then
        applyBlock (Q.projectors i) (I.block i) (execStateBefore I Q i)
      else
        execStateBefore I Q i := by
  have hcast : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = i.castSucc := rfl
  simp [execStateAfter, execStep, execStateBefore, i.2, hcast]

theorem norm_execStep {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n) (k : ℕ) :
    ‖execStep I Q k‖ = 1 := by
  induction k with
  | zero =>
    rw [execStep, norm_prodState, Q.init_norm, norm_ket, mul_one]
  | succ k ih =>
    by_cases h : k < n
    · have hseg : ((Q.segments ⟨k, Nat.lt_succ_of_lt h⟩).1 ⊗ₖ
          (1 : Matrix (Fin I.ancillas → Bool) (Fin I.ancillas → Bool) ℂ)) ∈
          Matrix.unitaryGroup ((Fin q → Bool) × (Fin I.ancillas → Bool)) ℂ :=
        kronecker_mem_unitaryGroup (Q.segments _).2 (one_mem _)
      have hbefore : ‖Matrix.toEuclideanCLM
          (n := (Fin q → Bool) × (Fin I.ancillas → Bool)) (𝕜 := ℂ)
          ((Q.segments ⟨k, Nat.lt_succ_of_lt h⟩).1 ⊗ₖ (1 : Matrix _ _ ℂ))
          (execStep I Q k)‖ = 1 := by
        rw [norm_toEuclideanCLM_unitary hseg, ih]
      simp only [execStep, h, ↓reduceDIte]
      split_ifs
      · rw [norm_applyBlock (Q.isProjector ⟨k, h⟩), hbefore]
      · exact hbefore
    · simp [execStep, h, ih]

theorem norm_execStateBefore {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (i : Fin n) : ‖execStateBefore I Q i‖ = 1 := by
  have hseg := kronecker_mem_unitaryGroup (Q.segments i.castSucc).2
    (one_mem (Matrix.unitaryGroup (Fin I.ancillas → Bool) ℂ))
  rw [execStateBefore, norm_toEuclideanCLM_unitary hseg, norm_execStep]

theorem norm_execStateAfter {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n)
    (i : Fin n) : ‖execStateAfter I Q i‖ = 1 :=
  norm_execStep I Q (i.1 + 1)

theorem norm_execFinalState {q n : ℕ} (I : Instrumentation n) (Q : QuantumProgram q n) :
    ‖execFinalState I Q‖ = 1 := by
  have hseg := kronecker_mem_unitaryGroup (Q.segments ⟨n, Nat.lt_succ_self n⟩).2
    (one_mem (Matrix.unitaryGroup (Fin I.ancillas → Bool) ℂ))
  rw [execFinalState, norm_toEuclideanCLM_unitary hseg, norm_execStep]

/-- Classical readout type obtained by measuring the designated ancillas `I.measured`. -/
abbrev Readout {n : ℕ} (I : Instrumentation n) : Type :=
  { a : Fin I.ancillas // a ∈ I.measured } → Bool

/-- Restrict a full ancilla basis outcome `y : Fin I.ancillas → Bool` to `I.measured`. -/
def restrictReadout {n : ℕ} (I : Instrumentation n) (y : Fin I.ancillas → Bool) : Readout I :=
  fun a => y a.1

@[simp]
theorem restrictReadout_apply {n : ℕ} (I : Instrumentation n) (y : Fin I.ancillas → Bool)
    (a : { a : Fin I.ancillas // a ∈ I.measured }) :
    restrictReadout I y a = y a.1 := by
  rfl

/-- Marginal probability of observing classical readout `r : Readout I` from joint state `Ψ`. -/
noncomputable def readoutProb {q n : ℕ} (I : Instrumentation n)
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin I.ancillas → Bool)))
    (r : Readout I) : ℝ :=
  measureProb Ψ (Finset.univ.filter fun p => restrictReadout I p.2 = r)

theorem readoutProb_eq {q n : ℕ} (I : Instrumentation n)
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin I.ancillas → Bool)))
    (r : Readout I) :
    readoutProb I Ψ r =
      measureProb Ψ (Finset.univ.filter fun p => restrictReadout I p.2 = r) := by
  rfl

theorem readoutProb_nonneg {q n : ℕ} (I : Instrumentation n)
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin I.ancillas → Bool)))
    (r : Readout I) : 0 ≤ readoutProb I Ψ r :=
  measureProb_nonneg _ _

/-- The readout probabilities over all `r : Readout I` sum to `‖Ψ‖²`. -/
theorem sum_readoutProb {q n : ℕ} (I : Instrumentation n)
    (Ψ : EuclideanSpace ℂ ((Fin q → Bool) × (Fin I.ancillas → Bool))) :
    ∑ r : Readout I, readoutProb I Ψ r = ‖Ψ‖ ^ 2 := by
  simp only [readoutProb, measureProb]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin q → Bool) × (Fin I.ancillas → Bool) =>
    restrictReadout I p.2) (fun _ _ => Finset.mem_univ _)]
  exact measureProb_univ Ψ

/-- For a product state `|φ⟩ ⊗ |ξ⟩` with unit `|φ⟩`, the readout distribution depends only on
the ancilla factor `|ξ⟩`. -/
theorem readoutProb_prodState {q n : ℕ} (I : Instrumentation n)
    {φ : EuclideanSpace ℂ (Fin q → Bool)} (hφ : ‖φ‖ = 1)
    (ξ : EuclideanSpace ℂ (Fin I.ancillas → Bool)) (r : Readout I) :
    readoutProb I (prodState φ ξ) r =
      measureProb ξ (Finset.univ.filter fun y => restrictReadout I y = r) := by
  simp only [readoutProb, measureProb]
  have hfilt : (Finset.univ.filter fun p : (Fin q → Bool) × (Fin I.ancillas → Bool) =>
      restrictReadout I p.2 = r) =
      (Finset.univ : Finset (Fin q → Bool)) ×ˢ
        (Finset.univ.filter fun y => restrictReadout I y = r) := by
    ext ⟨x, y⟩; simp
  rw [hfilt, Finset.sum_product_right]
  have hφsum : ∑ x : Fin q → Bool, ‖φ.ofLp x‖ ^ 2 = 1 := by
    have hu := measureProb_univ φ
    rw [hφ, one_pow] at hu
    exact hu
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ x : Fin q → Bool, ‖(prodState φ ξ).ofLp (x, y)‖ ^ 2
      = ∑ x : Fin q → Bool, ‖φ.ofLp x‖ ^ 2 * ‖ξ.ofLp y‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [prodState_apply, mul_pow]
    _ = (∑ x : Fin q → Bool, ‖φ.ofLp x‖ ^ 2) * ‖ξ.ofLp y‖ ^ 2 := (Finset.sum_mul ..).symm
    _ = ‖ξ.ofLp y‖ ^ 2 := by rw [hφsum, one_mul]

/-- A `T`-round assertion-checking strategy consists of `T` instrumentations run independently. -/
structure Strategy (n T : ℕ) where
  /-- Instrumentation executed in each round `t : Fin T`. -/
  rounds : Fin T → Instrumentation n

/-- A strategy is *disjoint* if distinct rounds enable disjoint sets of assertions. -/
def Strategy.isDisjoint {n T : ℕ} (S : Strategy n T) : Prop :=
  ∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (S.rounds t₁).enabled (S.rounds t₂).enabled

theorem Strategy.isDisjoint_iff {n T : ℕ} (S : Strategy n T) :
    S.isDisjoint ↔
      ∀ t₁ t₂ : Fin T, t₁ ≠ t₂ → Disjoint (S.rounds t₁).enabled (S.rounds t₂).enabled :=
  Iff.rfl

/-- Maximum number of ancilla qubits used across all rounds of `S`. -/
def Strategy.spaceBudget {n T : ℕ} (S : Strategy n T) : ℕ :=
  Finset.univ.sup (fun t : Fin T => (S.rounds t).ancillas)

theorem Strategy.spaceBudget_eq {n T : ℕ} (S : Strategy n T) :
    S.spaceBudget = Finset.univ.sup (fun t : Fin T => (S.rounds t).ancillas) := by
  rfl

theorem Strategy.ancillas_le_spaceBudget {n T : ℕ} (S : Strategy n T) (t : Fin T) :
    (S.rounds t).ancillas ≤ S.spaceBudget :=
  Finset.le_sup (f := fun t : Fin T => (S.rounds t).ancillas) (Finset.mem_univ t)

/-- Classical transcript `(R₁, ..., R_T)` produced by a `T`-round strategy. -/
abbrev Strategy.Transcript {n T : ℕ} (S : Strategy n T) : Type :=
  ∀ t : Fin T, Readout (S.rounds t)

/-- Probability of observing transcript `R` across `T` independent rounds on program `Q`. -/
noncomputable def Strategy.transcriptProb {q n T : ℕ} (S : Strategy n T)
    (Q : QuantumProgram q n) (R : S.Transcript) : ℝ :=
  ∏ t : Fin T, readoutProb (S.rounds t) (execFinalState (S.rounds t) Q) (R t)

theorem Strategy.transcriptProb_eq {q n T : ℕ} (S : Strategy n T)
    (Q : QuantumProgram q n) (R : S.Transcript) :
    S.transcriptProb Q R =
      ∏ t : Fin T, readoutProb (S.rounds t) (execFinalState (S.rounds t) Q) (R t) := by
  rfl

theorem Strategy.transcriptProb_nonneg {q n T : ℕ} (S : Strategy n T)
    (Q : QuantumProgram q n) (R : S.Transcript) :
    0 ≤ S.transcriptProb Q R :=
  Finset.prod_nonneg fun _ _ => readoutProb_nonneg _ _ _

theorem Strategy.sum_transcriptProb {q n T : ℕ} (S : Strategy n T)
    (Q : QuantumProgram q n) :
    ∑ R : S.Transcript, S.transcriptProb Q R = 1 := by
  simp only [Strategy.transcriptProb]
  rw [← Fintype.prod_sum (fun t r => readoutProb (S.rounds t) (execFinalState (S.rounds t) Q) r)]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [sum_readoutProb, norm_execFinalState, one_pow]

/-- Every program induces at least one transcript with strictly positive probability. -/
theorem Strategy.exists_pos_transcriptProb {q n T : ℕ} (S : Strategy n T)
    (Q : QuantumProgram q n) :
    ∃ R : S.Transcript, 0 < S.transcriptProb Q R := by
  by_contra h
  push Not at h
  have hzero : ∀ R : S.Transcript, S.transcriptProb Q R = 0 :=
    fun R => le_antisymm (h R) (S.transcriptProb_nonneg Q R)
  have hsum := S.sum_transcriptProb Q
  simp [hzero] at hsum

/-- A `T`-round strategy `S` solves a bit-string task `task` if there exists a classical
decoder `dec` that outputs `task F` on every positive-probability transcript of every program
with deterministic failure pattern `F`. -/
def Strategy.SolvesTask {n T : ℕ} (S : Strategy n T) {α : Type*}
    (task : (Fin n → Bool) → α) : Prop :=
  ∃ dec : S.Transcript → α,
    ∀ (q : ℕ) (Q : QuantumProgram q n) (F : Fin n → Bool),
      HasDeterministicFailurePattern Q F →
      ∀ R : S.Transcript, 0 < S.transcriptProb Q R → dec R = task F

theorem Strategy.solvesTask_iff {n T : ℕ} (S : Strategy n T) {α : Type*}
    (task : (Fin n → Bool) → α) :
    S.SolvesTask task ↔
      ∃ dec : S.Transcript → α,
        ∀ (q : ℕ) (Q : QuantumProgram q n) (F : Fin n → Bool),
          HasDeterministicFailurePattern Q F →
          ∀ R : S.Transcript, 0 < S.transcriptProb Q R → dec R = task F :=
  Iff.rfl

/-- Solving a task with certainty is equivalent to probability 1 on the correct answer. -/
theorem Strategy.solvesTask_iff_prob_one {n T : ℕ} (S : Strategy n T) {α : Type*}
    [DecidableEq α] (task : (Fin n → Bool) → α) :
    S.SolvesTask task ↔
      ∃ dec : S.Transcript → α,
        ∀ (q : ℕ) (Q : QuantumProgram q n) (F : Fin n → Bool),
          HasDeterministicFailurePattern Q F →
          ∑ R ∈ Finset.univ.filter (fun R : S.Transcript => dec R = task F),
            S.transcriptProb Q R = 1 := by
  refine exists_congr fun dec => ?_
  constructor
  · intro h q Q F hF
    rw [← S.sum_transcriptProb Q]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun R _ hR => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
    by_contra hne
    have hpos : 0 < S.transcriptProb Q R :=
      lt_of_le_of_ne (S.transcriptProb_nonneg Q R) (Ne.symm hne)
    exact hR (h q Q F hF R hpos)
  · intro h q Q F hF R hpos
    by_contra hne
    have hsum1 := h q Q F hF
    have htot := S.sum_transcriptProb Q
    have hcomp : ∑ r ∈ Finset.univ.filter (fun R : S.Transcript => ¬ dec R = task F),
        S.transcriptProb Q r = 0 := by
      have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun R : S.Transcript => dec R = task F) (fun R => S.transcriptProb Q R)
      linarith
    have hle : S.transcriptProb Q R ≤
        ∑ r ∈ Finset.univ.filter (fun R : S.Transcript => ¬ dec R = task F),
          S.transcriptProb Q r :=
      Finset.single_le_sum (fun r _ => S.transcriptProb_nonneg Q r)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ R, hne⟩)
    linarith

/-! ### Finite-dimensional unitary transition systems (Section 4) -/

/-- A one-round finite-dimensional unitary transition system for input bit-strings of length `n`
(Definition `def:unitary-transition-system`, `main.tex:350-377`). The Hilbert space is
`EuclideanSpace ℂ ι` with computational basis `{|k⟩ | k ∈ ι}`. -/
structure UnitaryTransitionSystem (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Unitary transition operators `T_0^{(i)}, T_1^{(i)}` for each step `i : Fin n`. -/
  trans : Fin n → Bool → Matrix.unitaryGroup ι ℂ
  /-- Initial unit state `|ψ₀⟩`. -/
  init : EuclideanSpace ℂ ι
  /-- Normalization `‖|ψ₀⟩‖ = 1`. -/
  init_norm : ‖init‖ = 1

/-- Segment unitary `T^{[i]}_u = T^{(i+ℓ)}_{u_ℓ} ⋯ T^{(i+1)}_{u_1}` reading bit-string `u`
of length `ℓ` starting after step `i` (`i + ℓ ≤ n`). -/
noncomputable def segmentUnitary {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (i : ℕ) :
    ∀ (ℓ : ℕ), i + ℓ ≤ n → (Fin ℓ → Bool) → Matrix.unitaryGroup ι ℂ
  | 0, _, _ => 1
  | ℓ + 1, h, u =>
      U.trans ⟨i + ℓ, by omega⟩ (u ⟨ℓ, Nat.lt_succ_self ℓ⟩) *
        segmentUnitary U i ℓ (by omega) (fun j => u j.castSucc)

@[simp]
theorem segmentUnitary_zero {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (i : ℕ) (h : i + 0 ≤ n) (u : Fin 0 → Bool) :
    segmentUnitary U i 0 h u = 1 := by
  rfl

theorem segmentUnitary_succ {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (i ℓ : ℕ) (h : i + (ℓ + 1) ≤ n) (u : Fin (ℓ + 1) → Bool) :
    segmentUnitary U i (ℓ + 1) h u =
      U.trans ⟨i + ℓ, by omega⟩ (u ⟨ℓ, Nat.lt_succ_self ℓ⟩) *
        segmentUnitary U i ℓ (by omega) (fun j => u j.castSucc) := by
  rfl

/-- Concatenation of bit-strings `w : Fin ℓ₁ → Bool` and `u : Fin ℓ₂ → Bool`. -/
def concatBits {ℓ₁ ℓ₂ : ℕ} (w : Fin ℓ₁ → Bool) (u : Fin ℓ₂ → Bool) :
    Fin (ℓ₁ + ℓ₂) → Bool :=
  fun j => if h : j.1 < ℓ₁ then w ⟨j.1, h⟩ else u ⟨j.1 - ℓ₁, by omega⟩

theorem concatBits_left {ℓ₁ ℓ₂ : ℕ} (w : Fin ℓ₁ → Bool) (u : Fin ℓ₂ → Bool)
    (j : Fin (ℓ₁ + ℓ₂)) (hj : j.1 < ℓ₁) :
    concatBits w u j = w ⟨j.1, hj⟩ := by
  simp [concatBits, hj]

theorem concatBits_right {ℓ₁ ℓ₂ : ℕ} (w : Fin ℓ₁ → Bool) (u : Fin ℓ₂ → Bool)
    (j : Fin (ℓ₁ + ℓ₂)) (hj : ℓ₁ ≤ j.1) :
    concatBits w u j = u ⟨j.1 - ℓ₁, by omega⟩ := by
  simp [concatBits, not_lt.mpr hj]

/-- Segment composition law: `T^{[i]}_{w ++ u} = T^{[i + ℓ₁]}_u * T^{[i]}_w`. -/
theorem segmentUnitary_append {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (i ℓ₁ ℓ₂ : ℕ) (h : i + (ℓ₁ + ℓ₂) ≤ n)
    (w : Fin ℓ₁ → Bool) (u : Fin ℓ₂ → Bool) :
    segmentUnitary U i (ℓ₁ + ℓ₂) h (concatBits w u) =
      segmentUnitary U (i + ℓ₁) ℓ₂ (by omega) u *
        segmentUnitary U i ℓ₁ (by omega) w := by
  induction ℓ₂ with
  | zero =>
    simp only [segmentUnitary_zero, one_mul]
    congr 1
    ext j
    exact concatBits_left w u j j.2
  | succ ℓ₂ ih =>
    have hsucc : segmentUnitary U i (ℓ₁ + (ℓ₂ + 1)) h (concatBits w u) =
        U.trans ⟨i + (ℓ₁ + ℓ₂), by omega⟩
          (concatBits (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂ + 1) w u ⟨ℓ₁ + ℓ₂, by omega⟩) *
          segmentUnitary U i (ℓ₁ + ℓ₂) (by omega)
            (fun j => concatBits (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂ + 1) w u j.castSucc) :=
      segmentUnitary_succ U i (ℓ₁ + ℓ₂) h (concatBits (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂ + 1) w u)
    rw [hsucc]
    have hlast : concatBits (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂ + 1) w u ⟨ℓ₁ + ℓ₂, by omega⟩ =
        u ⟨ℓ₂, Nat.lt_succ_self ℓ₂⟩ := by
      rw [concatBits_right (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂ + 1) w u ⟨ℓ₁ + ℓ₂, by omega⟩
        (Nat.le_add_right ℓ₁ ℓ₂)]
      congr 1
      ext
      dsimp
      omega
    have hpref : (fun j : Fin (ℓ₁ + ℓ₂) =>
          concatBits (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂ + 1) w u j.castSucc) =
        concatBits w (fun j : Fin ℓ₂ => u j.castSucc) := by
      ext j
      by_cases hj : j.1 < ℓ₁
      · rw [concatBits_left (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂ + 1) w u j.castSucc hj,
          concatBits_left w _ j hj]
        rfl
      · rw [concatBits_right (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂ + 1) w u j.castSucc (not_lt.mp hj),
          concatBits_right w _ j (not_lt.mp hj)]
        rfl
    rw [hlast, hpref, ih (by omega) (fun j => u j.castSucc), ← mul_assoc]
    have hidx : (⟨i + (ℓ₁ + ℓ₂), by omega⟩ : Fin n) = ⟨i + ℓ₁ + ℓ₂, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx, ← segmentUnitary_succ]

/-- Congruence of `segmentUnitary` under equal start indices, lengths, and strings. -/
theorem segmentUnitary_congr {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) {i₁ i₂ ℓ : ℕ} (hi : i₁ = i₂)
    {h₁ : i₁ + ℓ ≤ n} {h₂ : i₂ + ℓ ≤ n}
    {u v : Fin ℓ → Bool} (huv : u = v) :
    segmentUnitary U i₁ ℓ h₁ u = segmentUnitary U i₂ ℓ h₂ v := by
  subst hi; subst huv; rfl

/-- Full input operator `T_x = T^{[0]}_x = T^{(n)}_{x_n} ⋯ T^{(1)}_{x_1}`. -/
noncomputable def inputOperator {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (x : Fin n → Bool) : Matrix.unitaryGroup ι ℂ :=
  segmentUnitary U 0 n (by omega) x

theorem inputOperator_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (x : Fin n → Bool) :
    inputOperator U x = segmentUnitary U 0 n (by omega) x := by
  rfl

/-- Final state `|ψ(x)⟩ = T_x |ψ₀⟩` on input `x : Fin n → Bool`. -/
noncomputable def finalState {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (x : Fin n → Bool) : EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (inputOperator U x).1 U.init

theorem finalState_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (x : Fin n → Bool) :
    finalState U x = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (inputOperator U x).1 U.init := by
  rfl

/-- Intermediate all-zero prefix state `|s_k⟩ = T^{[0]}_{0^k} |ψ₀⟩` (`0 ≤ k ≤ n`). -/
noncomputable def prefixZeroState {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (k : ℕ) (hk : k ≤ n) : EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
    (segmentUnitary U 0 k (by omega) (zeroBits k)).1 U.init

theorem prefixZeroState_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (k : ℕ) (hk : k ≤ n) :
    prefixZeroState U k hk =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (segmentUnitary U 0 k (by omega) (zeroBits k)).1 U.init := by
  rfl

theorem norm_finalState {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (x : Fin n → Bool) :
    ‖finalState U x‖ = 1 := by
  rw [finalState, norm_toEuclideanCLM_unitary (inputOperator U x).2, U.init_norm]

theorem norm_prefixZeroState {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (k : ℕ) (hk : k ≤ n) :
    ‖prefixZeroState U k hk‖ = 1 := by
  rw [prefixZeroState, norm_toEuclideanCLM_unitary (segmentUnitary U 0 k _ _).2, U.init_norm]

theorem prefixZeroState_zero {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) :
    prefixZeroState U 0 (Nat.zero_le n) = U.init := by
  simp [prefixZeroState]

theorem prefixZeroState_n {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) :
    prefixZeroState U n (le_refl n) = finalState U (zeroBits n) := by
  rfl

theorem prefixZeroState_add {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : UnitaryTransitionSystem n ι) (i ℓ : ℕ) (h : i + ℓ ≤ n) :
    prefixZeroState U (i + ℓ) h =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (segmentUnitary U i ℓ h (zeroBits ℓ)).1 (prefixZeroState U i (by omega)) := by
  have happ : zeroBits (i + ℓ) = concatBits (zeroBits i) (zeroBits ℓ) := by
    ext j
    by_cases hj : j.1 < i
    · simp [zeroBits, concatBits_left _ _ j hj]
    · simp [zeroBits, concatBits_right _ _ j (not_lt.mp hj)]
  simp only [prefixZeroState]
  have hseg : segmentUnitary U 0 (i + ℓ) (by omega) (zeroBits (i + ℓ)) =
      segmentUnitary U i ℓ h (zeroBits ℓ) * segmentUnitary U 0 i (by omega) (zeroBits i) := by
    calc segmentUnitary U 0 (i + ℓ) (by omega) (zeroBits (i + ℓ))
        = segmentUnitary U 0 (i + ℓ) (by omega) (concatBits (zeroBits i) (zeroBits ℓ)) :=
            segmentUnitary_congr U rfl happ
      _ = segmentUnitary U (0 + i) ℓ (by omega) (zeroBits ℓ) *
            segmentUnitary U 0 i (by omega) (zeroBits i) :=
            segmentUnitary_append U 0 i ℓ (by omega) (zeroBits i) (zeroBits ℓ)
      _ = segmentUnitary U i ℓ h (zeroBits ℓ) *
            segmentUnitary U 0 i (by omega) (zeroBits i) := by
            rw [segmentUnitary_congr U (zero_add i) rfl]
  have hcast : (segmentUnitary U 0 (i + ℓ) (by omega) (zeroBits (i + ℓ))).1 =
      (segmentUnitary U i ℓ h (zeroBits ℓ)).1 * (segmentUnitary U 0 i (by omega) (zeroBits i)).1 :=
    congrArg Subtype.val hseg
  rw [hcast, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- A `T`-round unitary transition system `(U¹_n, ..., U^T_n)` sharing input length `n`
(Definition `def:unitary-transition-system`, `main.tex:376`). -/
structure MultiRoundUTS (n T : ℕ) (ι : Fin T → Type*)
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)] where
  /-- Single-round unitary transition system executed in round `t : Fin T`. -/
  rounds : ∀ t : Fin T, UnitaryTransitionSystem n (ι t)

/-- A `T`-round unitary transition system solves a distinguishing task `task` with certainty
(Definition `def:distinguish`, `main.tex:379-383`). -/
def MultiRoundUTS.SolvesTask {n T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (U : MultiRoundUTS n T ι) {α : Type*} (task : (Fin n → Bool) → α) : Prop :=
  ∃ dec : (∀ t : Fin T, ι t) → α,
    ∀ x : Fin n → Bool, ∀ r : (∀ t : Fin T, ι t),
      (∀ t : Fin T, (finalState (U.rounds t) x).ofLp (r t) ≠ 0) →
      dec r = task x

theorem MultiRoundUTS.solvesTask_iff {n T : ℕ} {ι : Fin T → Type*}
    [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (U : MultiRoundUTS n T ι) {α : Type*} (task : (Fin n → Bool) → α) :
    U.SolvesTask task ↔
      ∃ dec : (∀ t : Fin T, ι t) → α,
        ∀ x : Fin n → Bool, ∀ r : (∀ t : Fin T, ι t),
          (∀ t : Fin T, (finalState (U.rounds t) x).ofLp (r t) ≠ 0) →
          dec r = task x :=
  Iff.rfl

end Papers.arxiv_2607_11665
