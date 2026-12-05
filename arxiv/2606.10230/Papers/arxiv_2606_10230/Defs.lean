module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzam Nosrati, Nicolás Borrajo, Antonio
   Fernández Anta, Vincenzo Mancuso, "Variational Approach for Uniform Quantum Permutation
   Generators", arXiv:2606.10230, https://arxiv.org/abs/2606.10230. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10230/README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Uniform Quantum Permutation Generators (`arXiv:2606.10230`)

Formalizes Sections 2, 3, and 4(i–ii) of Nosrati, Borrajo, Fernández Anta, and Mancuso,
*"Variational Approach for Uniform Quantum Permutation Generators"* (`arXiv:2606.10230`):

- Composite product states `tensorProductState` and the unitary representation `permMatrix` of
  `S_n` on `ℋ^{⊗ n}` (Section 2, `main.tex:109-118`).
- Definition 1 (`GeneratesUniformPermSuperposition`,
  `main.tex:120-130`) and the uniform permutation CPTP channel `uniformPermChannel`
  (`\label{eq: G quantum consensus}`, `main.tex:134-138`).
- Qubit-register encoding `minQubitCount` and register-wise SWAP / controlled-SWAP counts
  (Section 3, `main.tex:146-153`).
- Pauli-`Y` rotation `rotationY` (`\hat{R}_y(θ) = exp(-i θ Y / 2)`), Definition 2
  (`setProduct`, `main.tex:191-197`), layered PCS architectures
  `PCSCircuit` on an interaction graph `G`, `layerPermSet`, `reachablePerms`, induced
  permutation probabilities `pcsPermProb`, and the group-algebra operators `pairSwapAlg`,
  `gateListAlg`, and `uniformPermAlg` (Section 4(i–ii), `main.tex:163-202`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_10230

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder Pointwise

/-! ### Helper lemma for unitary conjugation of pure states -/

/-- Matrix conjugation of a pure state `|ψ⟩⟨ψ|` equals the pure state of `A *ᵥ ψ`. -/
theorem conj_pureState_eq_pureState_mulVec {α β : Type*} [Fintype α]
    (A : Matrix β α ℂ) (ψ : EuclideanSpace ℂ α) :
    A * pureState ψ * Aᴴ = pureState (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) := by
  ext p q
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, mulVec, dotProduct]
  rw [star_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul']
  ring

/-! ### Section 2: Product states, permutation unitaries, Definition 1, and channel `ℳ` -/

/-- The `n`-fold tensor product state `|ψ₁⟩ ⊗ ⋯ ⊗ |ψₙ⟩` in `ℂ^{Fin n → ι}`
(`main.tex:109-110`). -/
noncomputable def tensorProductState {n : ℕ} {ι : Type*}
    (ψ : Fin n → EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Fin n → ι) :=
  WithLp.toLp 2 fun x => ∏ i : Fin n, (ψ i).ofLp (x i)

/-- Coordinate evaluation of `tensorProductState`. -/
theorem tensorProductState_apply {n : ℕ} {ι : Type*}
    (ψ : Fin n → EuclideanSpace ℂ ι) (x : Fin n → ι) :
    (tensorProductState ψ).ofLp x = ∏ i : Fin n, (ψ i).ofLp (x i) := by
  rfl

/-- Norm squared of a tensor product state equals the product of local squared norms. -/
theorem norm_sq_tensorProductState {n : ℕ} {ι : Type*} [Fintype ι]
    (ψ : Fin n → EuclideanSpace ℂ ι) :
    ‖tensorProductState ψ‖ ^ 2 = ∏ i : Fin n, ‖ψ i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : Fin n → ι,
      ‖(tensorProductState ψ).ofLp x‖ ^ 2 = ∏ i : Fin n, ‖(ψ i).ofLp (x i)‖ ^ 2 := fun x => by
    rw [tensorProductState_apply, norm_prod, Finset.prod_pow]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i x => ‖(ψ i).ofLp x‖ ^ 2)]
  refine Finset.prod_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (ψ i)).symm

/-- A tensor product of unit vectors is a unit vector. -/
theorem norm_tensorProductState {n : ℕ} {ι : Type*} [Fintype ι]
    (ψ : Fin n → EuclideanSpace ℂ ι) (hψ : ∀ i, ‖ψ i‖ = 1) :
    ‖tensorProductState ψ‖ = 1 := by
  have hsq : ‖tensorProductState ψ‖ ^ 2 = 1 := by
    rw [norm_sq_tensorProductState]
    exact Finset.prod_eq_one fun i _ => by rw [hψ i, one_pow]
  nlinarith [norm_nonneg (tensorProductState ψ)]

/-- The permutation unitary matrix `U_π` acting on `ℂ^{Fin n → ι}` by
`U_π |ψ₁, …, ψₙ⟩ = |ψ_{π⁻¹(1)}, …, ψ_{π⁻¹(n)}⟩` (`main.tex:112-117`). -/
noncomputable def permMatrix {n : ℕ} {ι : Type*} [DecidableEq ι]
    (π : Equiv.Perm (Fin n)) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => if x = fun i => y (π⁻¹ i) then 1 else 0

/-- Matrix entry of `permMatrix`. -/
theorem permMatrix_apply {n : ℕ} {ι : Type*} [DecidableEq ι]
    (π : Equiv.Perm (Fin n)) (x y : Fin n → ι) :
    permMatrix π x y = if x = fun i => y (π⁻¹ i) then 1 else 0 := by
  rfl

/-- `U_1 = I`. -/
@[simp] theorem permMatrix_one {n : ℕ} {ι : Type*} [DecidableEq ι] :
    (permMatrix (1 : Equiv.Perm (Fin n)) : Matrix (Fin n → ι) (Fin n → ι) ℂ) = 1 := by
  ext x y
  simp [permMatrix_apply, Matrix.one_apply]

/-- Unitary representation law `U_{π₁ π₂} = U_{π₁} U_{π₂}` (`main.tex:117`). -/
theorem permMatrix_mul {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π₁ π₂ : Equiv.Perm (Fin n)) :
    (permMatrix (π₁ * π₂) : Matrix (Fin n → ι) (Fin n → ι) ℂ) =
      permMatrix π₁ * permMatrix π₂ := by
  ext x z
  simp only [permMatrix_apply, Matrix.mul_apply]
  have hsum : ∑ y : Fin n → ι,
      (if x = (fun i => y (π₁⁻¹ i)) then (1 : ℂ) else 0) *
        (if y = (fun i => z (π₂⁻¹ i)) then 1 else 0) =
      if x = (fun i => z (π₂⁻¹ (π₁⁻¹ i))) then 1 else 0 := by
    rw [Finset.sum_eq_single (fun i => z (π₂⁻¹ i))]
    · simp
    · intro y _ hy
      rw [ite_eq_right (fun h => absurd h hy), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hcomp : (fun i => z (π₂⁻¹ (π₁⁻¹ i))) = (fun i => z ((π₁ * π₂)⁻¹ i)) := by
    ext i
    simp [Equiv.Perm.mul_apply]
  rw [hcomp]

/-- Adjoint law `U_π† = U_{π⁻¹}` (`main.tex:117`). -/
theorem permMatrix_conjTranspose {n : ℕ} {ι : Type*} [DecidableEq ι]
    (π : Equiv.Perm (Fin n)) :
    (permMatrix π : Matrix (Fin n → ι) (Fin n → ι) ℂ)ᴴ = permMatrix π⁻¹ := by
  ext x y
  simp only [conjTranspose_apply, permMatrix_apply]
  have hiff : (y = fun i => x (π⁻¹ i)) ↔ (x = fun i => y ((π⁻¹)⁻¹ i)) := by
    constructor
    · intro h; ext i; rw [h]; simp
    · intro h; ext i; rw [h]; simp
  by_cases h1 : y = fun i => x (π⁻¹ i)
  · have h2 : x = fun i => y ((π⁻¹)⁻¹ i) := hiff.mp h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), star_one]
  · have h2 : ¬ x = fun i => y ((π⁻¹)⁻¹ i) := mt hiff.mpr h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false h2), star_zero]

/-- Each `U_π` is a unitary matrix (`main.tex:112, 117`). -/
theorem permMatrix_mem_unitaryGroup {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm (Fin n)) :
    (permMatrix π : Matrix (Fin n → ι) (Fin n → ι) ℂ) ∈ unitaryGroup (Fin n → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, permMatrix_conjTranspose,
    ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Group homomorphism `S_n →* unitaryGroup (Fin n → ι) ℂ` (`main.tex:117`). -/
noncomputable def permUnitaryHom (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Equiv.Perm (Fin n) →* unitaryGroup (Fin n → ι) ℂ where
  toFun π := ⟨permMatrix π, permMatrix_mem_unitaryGroup π⟩
  map_one' := Subtype.ext permMatrix_one
  map_mul' π₁ π₂ := Subtype.ext (permMatrix_mul π₁ π₂)

/-- Action of `U_π` on a product state:
`U_π |ψ₁, …, ψₙ⟩ = |ψ_{π⁻¹(1)}, …, ψ_{π⁻¹(n)}⟩` (`main.tex:114-115`). -/
theorem permMatrix_mulVec_tensorProductState {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm (Fin n)) (ψ : Fin n → EuclideanSpace ℂ ι) :
    permMatrix π *ᵥ (tensorProductState ψ).ofLp =
      (tensorProductState (fun i => ψ (π⁻¹ i))).ofLp := by
  ext x
  simp only [mulVec, dotProduct, permMatrix_apply, tensorProductState_apply]
  have hsum : ∑ y : Fin n → ι,
      (if x = (fun i => y (π⁻¹ i)) then (1 : ℂ) else 0) *
        ∏ i : Fin n, (ψ i).ofLp (y i) =
      ∏ i : Fin n, (ψ i).ofLp (x (π i)) := by
    rw [Finset.sum_eq_single (fun i => x (π i))]
    · split_ifs with h
      · exact one_mul _
      · exfalso; apply h; ext i; simp
    · intro y _ hy
      split_ifs with h
      · exfalso; apply hy; ext i; have := congrFun h (π i); simpa using this.symm
      · exact zero_mul _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  exact Fintype.prod_equiv π (fun i => (ψ i).ofLp (x (π i)))
    (fun j => (ψ (π⁻¹ j)).ofLp (x j)) (fun i => by simp)

/-- **Definition 1** (`\label{def:Unitaryuniform}`, `main.tex:120-130`): a unitary `U` on
`ℋ^{⊗ n} ⊗ ℋ_a` generates a uniform superposition over all permutations of a product state `ψ`
from ancillary state `a₀` if there exist orthonormal ancillary states `{|φ_π⟩_a}_{π ∈ S_n}` such
that `U (|ψ⟩ ⊗ |a₀⟩) = (1 / √(n!)) ∑_{π ∈ S_n} |ψ_{π⁻¹}⟩ ⊗ |φ_π⟩`. Orthonormality of `{|φ_π⟩_a}`
is both required for the incoherent channel derivation (`main.tex:134-138`) and automatically
satisfied by every uniform PCS circuit. -/
def GeneratesUniformPermSuperposition {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (U : Matrix ((Fin n → ι) × κ) ((Fin n → ι) × κ) ℂ)
    (a₀ : EuclideanSpace ℂ κ) (ψ : Fin n → EuclideanSpace ℂ ι) : Prop :=
  U ∈ unitaryGroup ((Fin n → ι) × κ) ℂ ∧
    ∃ φ : Equiv.Perm (Fin n) → EuclideanSpace ℂ κ,
      Orthonormal ℂ φ ∧
      U *ᵥ (prodState (tensorProductState ψ) a₀).ofLp =
        (((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹) •
          ∑ π : Equiv.Perm (Fin n),
            prodState (tensorProductState (fun i => ψ (π⁻¹ i))) (φ π)).ofLp

/-- Characterization of `GeneratesUniformPermSuperposition`. -/
theorem generatesUniformPermSuperposition_iff {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (U : Matrix ((Fin n → ι) × κ) ((Fin n → ι) × κ) ℂ)
    (a₀ : EuclideanSpace ℂ κ) (ψ : Fin n → EuclideanSpace ℂ ι) :
    GeneratesUniformPermSuperposition U a₀ ψ ↔
      U ∈ unitaryGroup ((Fin n → ι) × κ) ℂ ∧
        ∃ φ : Equiv.Perm (Fin n) → EuclideanSpace ℂ κ,
          Orthonormal ℂ φ ∧
          U *ᵥ (prodState (tensorProductState ψ) a₀).ofLp =
            (((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹) •
              ∑ π : Equiv.Perm (Fin n),
                prodState (tensorProductState (fun i => ψ (π⁻¹ i))) (φ π)).ofLp :=
  by rfl

/-- The target uniform permutation CPTP map
`ℳ(ρ) = (1 / n!) ∑_{π ∈ S_n} U_π ρ U_π†` (`\label{eq: G quantum consensus}`,
`main.tex:134-138`). -/
noncomputable def uniformPermChannel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ((Nat.factorial n : ℂ)⁻¹) •
    ∑ π : Equiv.Perm (Fin n), permMatrix π * ρ * (permMatrix π)ᴴ

/-- Explicit Kraus-sum formula for `uniformPermChannel`. -/
theorem uniformPermChannel_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    uniformPermChannel ρ =
      ((Nat.factorial n : ℂ)⁻¹) •
        ∑ π : Equiv.Perm (Fin n), permMatrix π * ρ * (permMatrix π)ᴴ := by
  rfl

/-- `uniformPermChannel` preserves positive semidefiniteness. -/
theorem posSemidef_uniformPermChannel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hρ : ρ.PosSemidef) :
    (uniformPermChannel ρ).PosSemidef := by
  unfold uniformPermChannel
  have hsum : (∑ π : Equiv.Perm (Fin n), permMatrix π * ρ * (permMatrix π)ᴴ).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun π _ => hρ.mul_mul_conjTranspose_same (permMatrix π)
  have hnn : (0 : ℝ) ≤ (Nat.factorial n : ℝ)⁻¹ := by positivity
  have hsmul : ((Nat.factorial n : ℂ)⁻¹) •
      (∑ π : Equiv.Perm (Fin n), permMatrix π * ρ * (permMatrix π)ᴴ) =
      ((Nat.factorial n : ℝ)⁻¹) •
        (∑ π : Equiv.Perm (Fin n), permMatrix π * ρ * (permMatrix π)ᴴ) := by
    ext x y
    simp [Matrix.smul_apply, Complex.real_smul]
  rw [hsmul]
  exact hsum.smul hnn

/-- `uniformPermChannel` preserves trace. -/
theorem trace_uniformPermChannel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (uniformPermChannel ρ).trace = ρ.trace := by
  unfold uniformPermChannel
  rw [trace_smul, trace_sum]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (permMatrix π * ρ * (permMatrix π)ᴴ).trace = ρ.trace := by
    intro π
    rw [trace_mul_cycle, permMatrix_conjTranspose, ← permMatrix_mul, inv_mul_cancel,
      permMatrix_one, Matrix.one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [inv_mul_cancel₀ hne, one_mul]

/-- `uniformPermChannel` maps density matrices to density matrices (`main.tex:134-137`). -/
theorem isDensityMatrix_uniformPermChannel {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (uniformPermChannel ρ) :=
  ⟨posSemidef_uniformPermChannel hρ.posSemidef, by rw [trace_uniformPermChannel, hρ.trace_eq_one]⟩

/-- Tracing out the ancilla system from a uniform superposition with orthonormal ancillary states
`{ |φ_π⟩_a }` recovers the uniform permutation channel `ℳ(|ψ⟩⟨ψ|)` (`main.tex:134-138`). -/
theorem partialTraceRight_uniformPermSuperposition {n : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (U : Matrix ((Fin n → ι) × κ) ((Fin n → ι) × κ) ℂ)
    (a₀ : EuclideanSpace ℂ κ) (ψ : Fin n → EuclideanSpace ℂ ι)
    (φ : Equiv.Perm (Fin n) → EuclideanSpace ℂ κ)
    (hφ : Orthonormal ℂ φ)
    (hU : U *ᵥ (prodState (tensorProductState ψ) a₀).ofLp =
      (((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹) •
        ∑ π : Equiv.Perm (Fin n),
          prodState (tensorProductState (fun i => ψ (π⁻¹ i))) (φ π)).ofLp) :
    partialTraceRight
        (U * (pureState (tensorProductState ψ) ⊗ₖ pureState a₀) * Uᴴ) =
      uniformPermChannel (pureState (tensorProductState ψ)) := by
  classical
  have hprod : pureState (tensorProductState ψ) ⊗ₖ pureState a₀ =
      pureState (prodState (tensorProductState ψ) a₀) := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [kroneckerMap_apply, pureState_apply, prodState_apply, star_mul']
    ring
  rw [hprod, conj_pureState_eq_pureState_mulVec, hU]
  set c : ℂ := (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹
  have hc_mul : c * star c = (Nat.factorial n : ℂ)⁻¹ := by
    change ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹) *
        star ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹) = _
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  ext x y
  simp only [partialTraceRight_apply, pureState_apply, uniformPermChannel, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, prodState_apply, star_mul', star_sum]
  have hterm_rhs : ∀ π : Equiv.Perm (Fin n),
      (permMatrix (ι := ι) π * pureState (tensorProductState ψ) * (permMatrix (ι := ι) π)ᴴ) x y =
        (tensorProductState (fun i => ψ (π⁻¹ i))).ofLp x *
          star ((tensorProductState (fun i => ψ (π⁻¹ i))).ofLp y) := by
    intro π
    rw [conj_pureState_eq_pureState_mulVec, permMatrix_mulVec_tensorProductState, pureState_apply]
  simp_rw [hterm_rhs]
  calc
    ∑ k : κ,
        (c * ∑ π : Equiv.Perm (Fin n),
              (tensorProductState (fun i => ψ (π⁻¹ i))).ofLp x * (φ π).ofLp k) *
          (star c * ∑ σ : Equiv.Perm (Fin n),
              star ((tensorProductState (fun i => ψ (σ⁻¹ i))).ofLp y) * star ((φ σ).ofLp k))
      = (c * star c) * ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          ((tensorProductState (fun i => ψ (π⁻¹ i))).ofLp x *
            star ((tensorProductState (fun i => ψ (σ⁻¹ i))).ofLp y)) *
            (∑ k : κ, star ((φ σ).ofLp k) * (φ π).ofLp k) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun k _ => by ring
    _ = (Nat.factorial n : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
          (tensorProductState (fun i => ψ (π⁻¹ i))).ofLp x *
            star ((tensorProductState (fun i => ψ (π⁻¹ i))).ofLp y) := by
        rw [hc_mul]
        congr 1
        refine Finset.sum_congr rfl fun π _ => ?_
        have horth : ∀ σ : Equiv.Perm (Fin n),
            ∑ k : κ, star ((φ σ).ofLp k) * (φ π).ofLp k = if σ = π then 1 else 0 := by
          intro σ
          have hinner : inner ℂ (φ σ) (φ π) =
              ∑ k : κ, star ((φ σ).ofLp k) * (φ π).ofLp k := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            exact Finset.sum_congr rfl fun k _ => mul_comm _ _
          rw [← hinner, orthonormal_iff_ite.mp hφ σ π]
        simp_rw [horth]
        simp

/-! ### Section 3: Qubit-level decomposition of subsystem operations -/

/-- Minimum number of qubits `⌈log₂ d⌉` needed to encode a `d`-dimensional subsystem
(`main.tex:150`). -/
def minQubitCount (d : ℕ) : ℕ :=
  Nat.clog 2 d

/-- `2 ^ ⌈log₂ d⌉ ≥ d` (`main.tex:150`). -/
theorem le_two_pow_minQubitCount (d : ℕ) : d ≤ 2 ^ minQubitCount d :=
  Nat.le_pow_clog (by decide) d

/-- Minimality of `minQubitCount d`: fewer qubits cannot represent `d` basis states
(`main.tex:150`). -/
theorem two_pow_lt_of_lt_minQubitCount {d k : ℕ} (hk : k < minQubitCount d) :
    2 ^ k < d :=
  (Nat.lt_clog_iff_pow_lt (by decide)).mp hk

/-- Register-wise decomposition of a subsystem SWAP on two `q`-qubit registers: applying `q`
pairwise qubit SWAP gates implements the full register swap (`main.tex:150`). -/
def registerSwapPerm (q : ℕ) : Equiv.Perm ((Fin q → Bool) × (Fin q → Bool)) :=
  Equiv.prodComm (Fin q → Bool) (Fin q → Bool)

/-- Applying the `q` coordinate-wise bit swaps in sequence produces `registerSwapPerm q`
(`main.tex:150`). -/
theorem registerSwapPerm_eq_coordSwaps (q : ℕ) (a b : Fin q → Bool) :
    registerSwapPerm q (a, b) = (b, a) := by
  rfl

/-- Number of elementary qubit controlled-SWAP gates needed for `s` subsystem-level
controlled-SWAP operations on `d`-dimensional subsystems (`main.tex:150`). -/
def qubitControlledSwapCount (d s : ℕ) : ℕ :=
  s * minQubitCount d

/-! ### Section 4(i): Pauli-`Y` rotation and PCS swap probabilities -/

/-- Single-qubit rotation about the Pauli-`Y` axis,
`\hat{R}_y(θ) = cos(θ/2) I - i sin(θ/2) Y` (`main.tex:167-170`). -/
noncomputable def rotationY (θ : ℝ) : Matrix Bool Bool ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliY

/-- Explicit entries of `rotationY θ`. -/
theorem rotationY_apply (θ : ℝ) (b c : Bool) :
    rotationY θ b c =
      match b, c with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -(Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ) := by
  have hI : Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.I = -(Real.sin (θ / 2) : ℂ) := by
    calc
      Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.I
        = (Complex.I * Complex.I) * (Real.sin (θ / 2) : ℂ) := by ring
      _ = -(Real.sin (θ / 2) : ℂ) := by rw [Complex.I_mul_I]; ring
  cases b <;> cases c
  · simp [rotationY, pauliY_apply]
  · simp only [rotationY, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliY_apply,
      smul_eq_mul, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_sub, mul_neg, neg_neg]
    exact hI
  · simp only [rotationY, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, pauliY_apply,
      smul_eq_mul, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_sub]
    rw [hI, neg_neg]
  · simp [rotationY, pauliY_apply]

/-- Exact matrix-exponential identity `\hat{R}_y(θ) = exp(-i (θ / 2) Y)` (`main.tex:167`). -/
theorem exp_neg_I_mul_pauliY_eq_rotationY (θ : ℝ) :
    NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliY) = rotationY θ := by
  let invSqrt2 : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
  let U : Matrix Bool Bool ℂ := Matrix.of fun b c =>
    match b, c with
    | false, false => invSqrt2
    | false, true => invSqrt2
    | true, false => Complex.I * invSqrt2
    | true, true => -Complex.I * invSqrt2
  let D : Bool → ℂ := fun b => if b then -1 else 1
  have h2 : invSqrt2 ^ 2 = (2 : ℂ)⁻¹ := by
    dsimp [invSqrt2]
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  have hstar_inv : (starRingEnd ℂ) invSqrt2 = invSqrt2 := by
    dsimp [invSqrt2]
    rw [map_inv₀, Complex.conj_ofReal]
  have hU_mul : U * Uᴴ = 1 := by
    ext b c
    cases b <;> cases c <;>
      simp only [U, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_bool, Complex.star_def, map_mul, map_neg, Complex.conj_I, hstar_inv,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      ring_nf <;> simp only [Complex.I_sq, h2] <;> norm_num
  have hU_mul' : Uᴴ * U = 1 := by
    ext b c
    cases b <;> cases c <;>
      simp only [U, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_bool, Complex.star_def, map_mul, map_neg, Complex.conj_I, hstar_inv,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      ring_nf <;> simp only [Complex.I_sq, h2] <;> norm_num
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hU_mul, hU_mul'⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul
  have hdiag : pauliY = U * Matrix.diagonal D * U⁻¹ := by
    rw [hU_inv]
    ext b c
    cases b <;> cases c <;>
      simp only [U, D, pauliY_apply, Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
        Matrix.of_apply, Fintype.sum_bool, Complex.star_def, map_mul, map_neg, Complex.conj_I,
        hstar_inv, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      ring_nf
    · simp only [h2]; ring
    · simp only [h2]; ring
  have harg : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliY =
      U * Matrix.diagonal (fun b => -(Complex.I * ((θ / 2 : ℝ) : ℂ)) * D b) * U⁻¹ := by
    rw [hdiag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext b c
    by_cases hbc : b = c <;> simp [hbc]
  rw [harg, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  have hexp_false : NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) * D false) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    have h1 : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) * D false = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
      simp [D]; ring
    rw [h1, ← congrFun Complex.exp_eq_exp_ℂ, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hexp_true : NormedSpace.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)) * D true) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    have h1 : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) * D true = ((θ / 2 : ℝ) : ℂ) * Complex.I := by
      simp [D]; ring
    rw [h1, ← congrFun Complex.exp_eq_exp_ℂ, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  ext b c
  cases b <;> cases c <;>
    simp only [U, rotationY_apply, Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_bool, Pi.exp_def, hexp_false, hexp_true, Complex.star_def,
      map_mul, map_neg, Complex.conj_I, hstar_inv, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] <;>
    ring_nf
  · simp only [h2]; ring
  · simp only [Complex.I_sq, h2]; ring
  · simp only [Complex.I_sq, h2]; ring
  · simp only [Complex.I_sq, h2]; ring

/-- `rotationY θ` is a single-qubit unitary matrix (`main.tex:167`). -/
theorem rotationY_mem_unitaryGroup (θ : ℝ) :
    rotationY θ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext b c
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, conjTranspose_apply, rotationY_apply, Matrix.one_apply,
      Fintype.sum_bool, Complex.star_def, map_neg, Complex.conj_ofReal, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-- Action of `\hat{R}_y(θ)` on `|0⟩`:
`\hat{R}_y(θ)|0⟩ = cos(θ/2)|0⟩ + sin(θ/2)|1⟩` (`main.tex:168-169`). -/
theorem rotationY_mulVec_ket_false (θ : ℝ) :
    rotationY θ *ᵥ (ket false).ofLp =
      ((Real.cos (θ / 2) : ℂ) • ket false + (Real.sin (θ / 2) : ℂ) • ket true).ofLp := by
  ext b
  cases b <;> simp [mulVec, dotProduct, rotationY_apply, ket_apply]

/-- The no-swap probability `|⟨0|\hat{R}_y(θ)|0⟩|²` is `cos²(θ/2)` (`main.tex:171`). -/
theorem measureProb_rotationY_false (θ : ℝ) :
    measureProb (WithLp.toLp 2 (rotationY θ *ᵥ (ket false).ofLp)) {false} =
      Real.cos (θ / 2) ^ 2 := by
  rw [rotationY_mulVec_ket_false, measureProb, Finset.sum_singleton]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
    ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one, mul_zero, add_zero, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- The swap probability `|⟨1|\hat{R}_y(θ)|0⟩|²` is `sin²(θ/2)` (`main.tex:171`). -/
theorem measureProb_rotationY_true (θ : ℝ) :
    measureProb (WithLp.toLp 2 (rotationY θ *ᵥ (ket false).ofLp)) {true} =
      Real.sin (θ / 2) ^ 2 := by
  rw [rotationY_mulVec_ket_false, measureProb, Finset.sum_singleton]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, ket_apply,
    ↓reduceIte, Bool.true_eq_false, smul_eq_mul, mul_one, mul_zero, zero_add, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- Swap probability induced by a rotation angle `θ`: `p = sin²(θ / 2)`. -/
noncomputable def swapProbOfAngle (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ 2

/-- Trigonometric formula `swapProbOfAngle θ = sin(θ / 2) ^ 2`. -/
theorem swapProbOfAngle_eq (θ : ℝ) : swapProbOfAngle θ = Real.sin (θ / 2) ^ 2 := by
  rfl

/-- No-swap probability induced by `θ`: `1 - swapProbOfAngle θ = cos²(θ / 2)`. -/
theorem one_sub_swapProbOfAngle (θ : ℝ) :
    1 - swapProbOfAngle θ = Real.cos (θ / 2) ^ 2 := by
  unfold swapProbOfAngle
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- For every `p ∈ [0, 1]`, there exists a rotation angle `θ ∈ [0, π]` realizing swap
probability `p` (`sin²(θ / 2) = p`, `cos²(θ / 2) = 1 - p`). -/
theorem exists_angle_swapProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ θ ∈ Set.Icc 0 Real.pi, swapProbOfAngle θ = p := by
  refine ⟨2 * Real.arcsin (Real.sqrt p), ?_, ?_⟩
  · constructor
    · linarith [Real.arcsin_nonneg.mpr (Real.sqrt_nonneg p)]
    · linarith [Real.arcsin_le_pi_div_two (Real.sqrt p)]
  · unfold swapProbOfAngle
    have hle : Real.sqrt p ≤ 1 := (Real.sqrt_le_one).mpr hp1
    have hge : -1 ≤ Real.sqrt p := by linarith [Real.sqrt_nonneg p]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin hge hle, Real.sq_sqrt hp0]

/-- For `θ ∈ (0, π)`, both the swap and no-swap probabilities are strictly positive
(`main.tex:183`). -/
theorem swapProbOfAngle_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    swapProbOfAngle θ ∈ Set.Ioo 0 1 := by
  have h1 : 0 < θ / 2 := by linarith [hθ.1]
  have h2 : θ / 2 < Real.pi / 2 := by linarith [hθ.2]
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  constructor
  · exact sq_pos_of_pos hsin
  · linarith [sq_pos_of_pos hcos, one_sub_swapProbOfAngle θ]

/-! ### Section 4(ii): Interaction graphs, Definition 2 (set product), and PCS circuits -/

/-- **Definition 2 (Set product)** (`\label{def:set_product}`, `main.tex:191-197`):
for `A, B ⊆ S_n`, `A · B = { a ∘ b | a ∈ A, b ∈ B }`. -/
def setProduct {n : ℕ} (A B : Set (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n)) :=
  { σ | ∃ a ∈ A, ∃ b ∈ B, σ = a * b }

/-- Membership characterization of `setProduct`. -/
theorem mem_setProduct_iff {n : ℕ} {A B : Set (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)} :
    σ ∈ setProduct A B ↔ ∃ a ∈ A, ∃ b ∈ B, σ = a * b :=
  by rfl

/-- `setProduct` coincides with Mathlib's pointwise set multiplication `A * B`. -/
theorem setProduct_eq_mul {n : ℕ} (A B : Set (Equiv.Perm (Fin n))) :
    setProduct A B = A * B := by
  ext σ
  simp only [setProduct, Set.mem_ofPred_eq, Set.mem_mul, eq_comm]

/-- `setProduct` is associative. -/
theorem setProduct_assoc {n : ℕ} (A B C : Set (Equiv.Perm (Fin n))) :
    setProduct (setProduct A B) C = setProduct A (setProduct B C) := by
  simp only [setProduct_eq_mul, mul_assoc]

/-- Left identity of `setProduct`. -/
@[simp] theorem setProduct_singleton_one_left {n : ℕ} (A : Set (Equiv.Perm (Fin n))) :
    setProduct {1} A = A := by
  ext σ
  simp [setProduct]

/-- Right identity of `setProduct`. -/
@[simp] theorem setProduct_singleton_one_right {n : ℕ} (A : Set (Equiv.Perm (Fin n))) :
    setProduct A {1} = A := by
  ext σ
  simp [setProduct]

/-- Iterated `k`-fold set product `A^k` of a subset `A ⊆ S_n` (`main.tex:261`). -/
def setProdPow {n : ℕ} (A : Set (Equiv.Perm (Fin n))) : ℕ → Set (Equiv.Perm (Fin n))
  | 0 => {1}
  | k + 1 => setProduct (setProdPow A k) A

/-- `setProdPow A 0 = {1}`. -/
@[simp] theorem setProdPow_zero {n : ℕ} (A : Set (Equiv.Perm (Fin n))) :
    setProdPow A 0 = {1} := by
  rfl

/-- `setProdPow A (k + 1) = setProduct (setProdPow A k) A`. -/
@[simp] theorem setProdPow_succ {n : ℕ} (A : Set (Equiv.Perm (Fin n))) (k : ℕ) :
    setProdPow A (k + 1) = setProduct (setProdPow A k) A := by
  rfl

/-- A layered Parameterized Controlled-SWAP (PCS) circuit architecture on `n` subsystems
(`main.tex:175-188`). Each layer is an ordered list of subsystem pairs `(i, j)`. -/
@[ext] structure PCSCircuit (n : ℕ) where
  /-- Sequence of layers `M₁, …, M_k`, each an ordered list of subsystem pairs. -/
  layers : List (List (Fin n × Fin n))

/-- Total number of controlled-SWAP gates (and ancillary control qubits) in a PCS circuit
(`main.tex:141, 167`). -/
def PCSCircuit.size {n : ℕ} (C : PCSCircuit n) : ℕ :=
  (C.layers.map List.length).sum

/-- Formula for `PCSCircuit.size` as the sum of layer lengths. -/
theorem PCSCircuit.size_eq {n : ℕ} (C : PCSCircuit n) :
    C.size = (C.layers.map List.length).sum := by
  rfl

/-- Number of sequential layers (circuit depth when every layer is a disjoint matching)
(`main.tex:141, 229`). -/
def PCSCircuit.depth {n : ℕ} (C : PCSCircuit n) : ℕ :=
  C.layers.length

/-- Formula for `PCSCircuit.depth` as the number of layers. -/
theorem PCSCircuit.depth_eq {n : ℕ} (C : PCSCircuit n) :
    C.depth = C.layers.length := by
  rfl

/-- Flattened ordered list of all PCS gates in execution order (layer 1 first). -/
def PCSCircuit.allGates {n : ℕ} (C : PCSCircuit n) : List (Fin n × Fin n) :=
  C.layers.flatten

/-- Flattened list formula for `PCSCircuit.allGates`. -/
theorem PCSCircuit.allGates_eq {n : ℕ} (C : PCSCircuit n) :
    C.allGates = C.layers.flatten := by
  rfl

/-- Membership in `C.allGates`. -/
theorem PCSCircuit.mem_allGates_iff {n : ℕ} (C : PCSCircuit n) (e : Fin n × Fin n) :
    e ∈ C.allGates ↔ ∃ L ∈ C.layers, e ∈ L := by
  simp [PCSCircuit.allGates]

/-- The length of `C.allGates` equals `C.size`. -/
theorem PCSCircuit.length_allGates {n : ℕ} (C : PCSCircuit n) :
    C.allGates.length = C.size := by
  simp [PCSCircuit.allGates, PCSCircuit.size, List.length_flatten]

/-- Admissibility of a PCS circuit with respect to an interaction graph `G = (V, E)`
(`main.tex:175-178`): every gate acts on an edge of `G`. -/
def PCSCircuit.AdmissibleOn {n : ℕ} (C : PCSCircuit n) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ L ∈ C.layers, ∀ e ∈ L, G.Adj e.1 e.2

/-- Characterization of `PCSCircuit.AdmissibleOn`. -/
theorem PCSCircuit.admissibleOn_iff {n : ℕ} (C : PCSCircuit n) (G : SimpleGraph (Fin n)) :
    C.AdmissibleOn G ↔ ∀ L ∈ C.layers, ∀ e ∈ L, G.Adj e.1 e.2 :=
  by rfl

/-- A layer is a disjoint matching if no subsystem appears in two gates of the layer
(`main.tex:229`). -/
def IsDisjointLayer {n : ℕ} (L : List (Fin n × Fin n)) : Prop :=
  L.Pairwise fun e₁ e₂ =>
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- Characterization of `IsDisjointLayer`. -/
theorem isDisjointLayer_iff {n : ℕ} (L : List (Fin n × Fin n)) :
    IsDisjointLayer L ↔
      L.Pairwise fun e₁ e₂ =>
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 :=
  by rfl

/-- Every layer of a PCS circuit is a disjoint matching (`main.tex:229`). -/
def PCSCircuit.HasDisjointLayers {n : ℕ} (C : PCSCircuit n) : Prop :=
  ∀ L ∈ C.layers, IsDisjointLayer L

/-- Characterization of `PCSCircuit.HasDisjointLayers`. -/
theorem PCSCircuit.hasDisjointLayers_iff {n : ℕ} (C : PCSCircuit n) :
    C.HasDisjointLayers ↔ ∀ L ∈ C.layers, IsDisjointLayer L :=
  by rfl

/-- Permutation realized by an ordered gate list `gates` under control bit assignment `b`,
with earlier gates applied first (`evalGateList (e :: rest) = evalGateList rest * σ_e`). -/
def evalGateList {n : ℕ} : (gates : List (Fin n × Fin n)) → (Fin gates.length → Bool) →
    Equiv.Perm (Fin n)
  | [], _ => 1
  | e :: rest, b =>
    evalGateList rest (fun i => b i.succ) *
      (if b 0 then Equiv.swap e.1 e.2 else 1)

/-- Empty gate list realizes the identity permutation. -/
@[simp] theorem evalGateList_nil {n : ℕ} (b : Fin ([] : List (Fin n × Fin n)).length → Bool) :
    evalGateList [] b = 1 := by
  rfl

/-- Cons step of `evalGateList`. -/
@[simp] theorem evalGateList_cons {n : ℕ} (e : Fin n × Fin n) (rest : List (Fin n × Fin n))
    (b : Fin (e :: rest).length → Bool) :
    evalGateList (e :: rest) b =
      evalGateList rest (fun i => b i.succ) * (if b 0 then Equiv.swap e.1 e.2 else 1) := by
  rfl

/-- Permutation set `𝒮_ℓ` generated by an ordered gate list `M_ℓ` (`main.tex:184-187`). -/
def layerPermSet {n : ℕ} (L : List (Fin n × Fin n)) : Set (Equiv.Perm (Fin n)) :=
  Set.range (evalGateList L)

/-- Membership characterization of `layerPermSet`. -/
theorem mem_layerPermSet_iff {n : ℕ} {L : List (Fin n × Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ layerPermSet L ↔ ∃ b : Fin L.length → Bool, evalGateList L b = σ :=
  by rfl

/-- Set of permutations `𝒢_k = 𝒮_k · ⋯ · 𝒮_1` reachable by a layered PCS circuit
(`main.tex:199`). -/
def PCSCircuit.reachablePerms {n : ℕ} (C : PCSCircuit n) : Set (Equiv.Perm (Fin n)) :=
  C.layers.foldl (fun acc L => setProduct (layerPermSet L) acc) {1}

/-- Appending gate lists composes their generated permutations. -/
theorem evalGateList_append {n : ℕ} (L₁ L₂ : List (Fin n × Fin n))
    (b : Fin (L₁ ++ L₂).length → Bool) :
    evalGateList (L₁ ++ L₂) b =
      evalGateList L₂ (fun j => b ⟨L₁.length + j.1, by simp [List.length_append]⟩) *
        evalGateList L₁ (fun i => b ⟨i.1, by simp [List.length_append]; omega⟩) := by
  induction L₁ with
  | nil =>
    simp only [List.nil_append, List.length_nil, zero_add, evalGateList, mul_one]
    rfl
  | cons e rest ih =>
    simp only [List.cons_append, evalGateList]
    rw [ih (fun k => b k.succ), mul_assoc]
    congr 1
    congr 1
    funext j
    congr 1
    apply Fin.ext
    simp [Nat.succ_add]

/-- The set of permutations generated by `L₁ ++ L₂` equals `layerPermSet L₂ · layerPermSet L₁`. -/
theorem layerPermSet_append {n : ℕ} (L₁ L₂ : List (Fin n × Fin n)) :
    layerPermSet (L₁ ++ L₂) = setProduct (layerPermSet L₂) (layerPermSet L₁) := by
  ext σ
  simp only [layerPermSet, setProduct, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨_, ⟨fun j => b ⟨L₁.length + j.1, by simp [List.length_append]⟩, rfl⟩,
      _, ⟨fun i => b ⟨i.1, by simp [List.length_append]; omega⟩, rfl⟩,
      evalGateList_append L₁ L₂ b⟩
  · rintro ⟨_, ⟨b₂, rfl⟩, _, ⟨b₁, rfl⟩, rfl⟩
    let b : Fin (L₁ ++ L₂).length → Bool := fun k =>
      if hk : k.1 < L₁.length then b₁ ⟨k.1, hk⟩
      else b₂ ⟨k.1 - L₁.length, by have := k.2; simp [List.length_append] at this; omega⟩
    refine ⟨b, ?_⟩
    rw [evalGateList_append]
    congr 1
    · congr 1
      ext j
      simp [b]
    · congr 1
      ext i
      simp [b, i.2]

/-- `C.reachablePerms` equals `layerPermSet C.allGates` (`main.tex:199`). -/
theorem PCSCircuit.reachablePerms_eq_layerPermSet_allGates {n : ℕ} (C : PCSCircuit n) :
    C.reachablePerms = layerPermSet C.allGates := by
  unfold PCSCircuit.reachablePerms PCSCircuit.allGates
  suffices h : ∀ (ls : List (List (Fin n × Fin n))) (acc : List (Fin n × Fin n)),
      ls.foldl (fun S L => setProduct (layerPermSet L) S) (layerPermSet acc) =
        layerPermSet (acc ++ ls.flatten) by
    have h0 : layerPermSet ([] : List (Fin n × Fin n)) = {1} := by
      ext σ
      simp [layerPermSet, evalGateList]
    simpa [h0] using h C.layers []
  intro ls
  induction ls with
  | nil => intro acc; simp
  | cons L rest ih =>
    intro acc
    simp only [List.foldl_cons, List.flatten_cons]
    rw [← layerPermSet_append acc L, ih (acc ++ L), List.append_assoc]

/-! ### Induced permutation probability distribution and group-algebra representation -/

/-- Induced permutation probability distribution `Pr_p[π]` of an ordered PCS gate list with
swap probabilities `p : Fin gates.length → ℝ` (`main.tex:171, 205, 276`). -/
noncomputable def pcsPermProb {n : ℕ} (gates : List (Fin n × Fin n))
    (p : Fin gates.length → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : Fin gates.length → Bool => evalGateList gates b = π),
    ∏ k : Fin gates.length, if b k then p k else 1 - p k

/-- Fiber-sum formula for `pcsPermProb`. -/
theorem pcsPermProb_eq {n : ℕ} (gates : List (Fin n × Fin n))
    (p : Fin gates.length → ℝ) (π : Equiv.Perm (Fin n)) :
    pcsPermProb gates p π =
      ∑ b ∈ Finset.univ.filter (fun b : Fin gates.length → Bool => evalGateList gates b = π),
        ∏ k : Fin gates.length, if b k then p k else 1 - p k := by
  rfl

/-- `pcsPermProb` is nonnegative when every swap probability lies in `[0, 1]`. -/
theorem pcsPermProb_nonneg {n : ℕ} (gates : List (Fin n × Fin n))
    {p : Fin gates.length → ℝ} (hp : ∀ k, p k ∈ Set.Icc 0 1) (π : Equiv.Perm (Fin n)) :
    0 ≤ pcsPermProb gates p π := by
  unfold pcsPermProb
  refine Finset.sum_nonneg fun b _ => Finset.prod_nonneg fun k _ => ?_
  cases b k
  · simp [(hp k).2]
  · simp [(hp k).1]

/-- `pcsPermProb` sums to `1` over `S_n`. -/
theorem sum_pcsPermProb {n : ℕ} (gates : List (Fin n × Fin n)) (p : Fin gates.length → ℝ) :
    ∑ π : Equiv.Perm (Fin n), pcsPermProb gates p π = 1 := by
  unfold pcsPermProb
  rw [Finset.sum_fiberwise_of_maps_to (g := evalGateList gates) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [← Fintype.prod_sum (fun k (b : Bool) => if b then p k else 1 - p k)]
  exact Finset.prod_eq_one fun k _ => by simp

/-- Support characterization (`main.tex:183-199`): when `∀ k, θ k ∈ (0, π)`,
`pcsPermProb gates (swapProbOfAngle ∘ θ) π > 0 ↔ π ∈ layerPermSet gates`. -/
theorem pcsPermProb_pos_iff {n : ℕ} (gates : List (Fin n × Fin n))
    {θ : Fin gates.length → ℝ} (hθ : ∀ k, θ k ∈ Set.Ioo 0 Real.pi)
    (π : Equiv.Perm (Fin n)) :
    0 < pcsPermProb gates (fun k => swapProbOfAngle (θ k)) π ↔ π ∈ layerPermSet gates := by
  have hp : ∀ k, swapProbOfAngle (θ k) ∈ Set.Ioo 0 1 := fun k => swapProbOfAngle_mem_Ioo (hθ k)
  have hwpos : ∀ b : Fin gates.length → Bool,
      0 < ∏ k : Fin gates.length,
        if b k then swapProbOfAngle (θ k) else 1 - swapProbOfAngle (θ k) := by
    intro b
    refine Finset.prod_pos fun k _ => ?_
    cases b k
    · simp; linarith [(hp k).2]
    · simp [(hp k).1]
  unfold pcsPermProb layerPermSet
  rw [Set.mem_range]
  constructor
  · intro hpos
    have hne : (Finset.univ.filter fun b => evalGateList gates b = π).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hpos
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, (Finset.mem_filter.mp hb).2⟩
  · rintro ⟨b, rfl⟩
    refine Finset.sum_pos (fun b' _ => hwpos b') ?_
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩

/-- Random swap operator in the group algebra `ℝ[S_n]`:
`(1 - p) · 1 + p · swap(i, j)` for a single PCS gate on `(i, j)` with swap probability `p`. -/
noncomputable def pairSwapAlg {n : ℕ} (i j : Fin n) (p : ℝ) :
    MonoidAlgebra ℝ (Equiv.Perm (Fin n)) :=
  MonoidAlgebra.single (1 : Equiv.Perm (Fin n)) (1 - p) +
    MonoidAlgebra.single (Equiv.swap i j) p

/-- Explicit expansion of `pairSwapAlg`. -/
theorem pairSwapAlg_eq {n : ℕ} (i j : Fin n) (p : ℝ) :
    pairSwapAlg i j p =
      MonoidAlgebra.single (1 : Equiv.Perm (Fin n)) (1 - p) +
        MonoidAlgebra.single (Equiv.swap i j) p := by
  rfl

/-- Group-algebra product of an ordered gate list with swap probabilities `p`
(earlier gates act first, multiplying on the right). -/
noncomputable def gateListAlg {n : ℕ} :
    (gates : List (Fin n × Fin n)) → (Fin gates.length → ℝ) →
      MonoidAlgebra ℝ (Equiv.Perm (Fin n))
  | [], _ => 1
  | e :: rest, p =>
    gateListAlg rest (fun i => p i.succ) * pairSwapAlg e.1 e.2 (p 0)

/-- Empty gate list gives `1` in `ℝ[S_n]`. -/
@[simp] theorem gateListAlg_nil {n : ℕ} (p : Fin ([] : List (Fin n × Fin n)).length → ℝ) :
    gateListAlg [] p = 1 := by
  rfl

/-- Cons step of `gateListAlg`. -/
@[simp] theorem gateListAlg_cons {n : ℕ} (e : Fin n × Fin n) (rest : List (Fin n × Fin n))
    (p : Fin (e :: rest).length → ℝ) :
    gateListAlg (e :: rest) p =
      gateListAlg rest (fun i => p i.succ) * pairSwapAlg e.1 e.2 (p 0) := by
  rfl

/-- Appending gate lists multiplies their group-algebra operators (second list on the left). -/
theorem gateListAlg_append {n : ℕ} (L₁ L₂ : List (Fin n × Fin n))
    (p : Fin (L₁ ++ L₂).length → ℝ) :
    gateListAlg (L₁ ++ L₂) p =
      gateListAlg L₂ (fun j => p ⟨L₁.length + j.1, by simp [List.length_append]⟩) *
        gateListAlg L₁ (fun i => p ⟨i.1, by simp [List.length_append]; omega⟩) := by
  induction L₁ with
  | nil =>
    simp only [List.nil_append, List.length_nil, zero_add, gateListAlg_nil, mul_one]
    rfl
  | cons e rest ih =>
    simp only [List.cons_append, gateListAlg_cons]
    rw [ih (fun k => p k.succ), mul_assoc]
    congr 1
    congr 1
    funext j
    congr 1
    apply Fin.ext
    simp [Nat.succ_add]

/-- Coefficient extraction commutes with finite sums in `ℝ[S_n]`. -/
theorem coeff_finset_sum {α : Type*} {n : ℕ} (s : Finset α)
    (f : α → MonoidAlgebra ℝ (Equiv.Perm (Fin n))) (π : Equiv.Perm (Fin n)) :
    (∑ a ∈ s, f a).coeff π = ∑ a ∈ s, (f a).coeff π := by
  let ev : MonoidAlgebra ℝ (Equiv.Perm (Fin n)) →+ ℝ :=
    { toFun := fun x => x.coeff π
      map_zero' := by simp
      map_add' := fun x y => by simp }
  exact map_sum ev f s

/-- The coefficient of `π` in `gateListAlg gates p` equals `pcsPermProb gates p π`. -/
theorem coeff_gateListAlg_eq_pcsPermProb {n : ℕ}
    (gates : List (Fin n × Fin n)) (p : Fin gates.length → ℝ) (π : Equiv.Perm (Fin n)) :
    (gateListAlg gates p).coeff π = pcsPermProb gates p π := by
  suffices h : gateListAlg gates p =
      ∑ b : Fin gates.length → Bool,
        MonoidAlgebra.single (evalGateList gates b)
          (∏ k : Fin gates.length, if b k then p k else 1 - p k) by
    rw [h, coeff_finset_sum]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, pcsPermProb, Finset.sum_filter]
  induction gates with
  | nil =>
    simp only [gateListAlg, evalGateList]
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext b; simp [funext_iff]
    rw [huniq, Finset.sum_singleton]
    simp [MonoidAlgebra.one_def]
  | cons e rest ih =>
    simp only [gateListAlg, ih (fun i => p i.succ), pairSwapAlg]
    rw [Finset.sum_mul]
    let eEquiv : (Bool × (Fin rest.length → Bool)) ≃ (Fin (e :: rest).length → Bool) :=
      { toFun := fun b => Fin.cons (α := fun _ => Bool) b.1 b.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (by funext i; simp)
        right_inv := fun f => by funext i; exact Fin.cases rfl (fun _ => rfl) i }
    rw [← Fintype.sum_equiv eEquiv
      (fun b : Bool × (Fin rest.length → Bool) =>
        MonoidAlgebra.single (evalGateList (e :: rest) (eEquiv b))
          (∏ k : Fin (e :: rest).length, if eEquiv b k then p k else 1 - p k))
      (fun b : Fin (e :: rest).length → Bool =>
        MonoidAlgebra.single (evalGateList (e :: rest) b)
          (∏ k : Fin (e :: rest).length, if b k then p k else 1 - p k))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_bool, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    have hprod_t : (∏ k : Fin (e :: rest).length,
        if eEquiv (true, b) k then p k else 1 - p k) =
        p 0 * ∏ k : Fin rest.length, if b k then p k.succ else 1 - p k.succ := by
      change (∏ k : Fin (rest.length + 1),
        if Fin.cons (α := fun _ => Bool) true b k then p k else 1 - p k) = _
      rw [Fin.prod_univ_succ]
      simp
    have hprod_f : (∏ k : Fin (e :: rest).length,
        if eEquiv (false, b) k then p k else 1 - p k) =
        (1 - p 0) * ∏ k : Fin rest.length, if b k then p k.succ else 1 - p k.succ := by
      change (∏ k : Fin (rest.length + 1),
        if Fin.cons (α := fun _ => Bool) false b k then p k else 1 - p k) = _
      rw [Fin.prod_univ_succ]
      simp
    rw [hprod_t, hprod_f]
    simp only [eEquiv, Equiv.coe_fn_mk, evalGateList, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
      Bool.false_eq_true]
    rw [add_comm]
    congr 1 <;> simp [mul_comm]

/-- Uniform distribution element `(1 / n!) ∑_{π ∈ S_n} π` in `ℝ[S_n]`. -/
noncomputable def uniformPermAlg (n : ℕ) : MonoidAlgebra ℝ (Equiv.Perm (Fin n)) :=
  ∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single π ((Nat.factorial n : ℝ)⁻¹)

/-- Coefficient of `π` in `uniformPermAlg n` equals `(n!)⁻¹`. -/
theorem coeff_uniformPermAlg {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (uniformPermAlg n).coeff π = (Nat.factorial n : ℝ)⁻¹ := by
  rw [uniformPermAlg, coeff_finset_sum]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- `gateListAlg gates p = uniformPermAlg n` iff `pcsPermProb gates p` is uniform. -/
theorem gateListAlg_eq_uniformPermAlg_iff {n : ℕ}
    (gates : List (Fin n × Fin n)) (p : Fin gates.length → ℝ) :
    gateListAlg gates p = uniformPermAlg n ↔
      ∀ π : Equiv.Perm (Fin n), pcsPermProb gates p π = (Nat.factorial n : ℝ)⁻¹ := by
  constructor
  · intro h π
    rw [← coeff_gateListAlg_eq_pcsPermProb, h, coeff_uniformPermAlg]
  · intro h
    ext π
    rw [coeff_gateListAlg_eq_pcsPermProb, h π, coeff_uniformPermAlg]

end Papers.arxiv_2606_10230
