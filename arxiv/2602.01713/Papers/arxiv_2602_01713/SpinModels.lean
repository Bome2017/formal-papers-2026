module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Sangjin Lee, Kyunghyun Baek,
   "Dual channel multi-product formulas", arXiv:2602.01713v1, https://arxiv.org/abs/2602.01713v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2602_01713.Defs
public import Papers.arxiv_2602_01713.MPF
public import Papers.arxiv_2602_01713.ProductFormulas
public import Papers.arxiv_2602_01713.Vandermonde

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Spin-Chain Models and Non-Vacuity Witnesses

This module formalizes the concrete Pauli operators, 1D transverse-field Ising model (TFIM),
XXZ spin-chain model, and non-degenerate joint non-vacuity witnesses for Seung Park,
Sangjin Lee, and Kyunghyun Baek, *"Dual channel multi-product formulas"*
(`arXiv:2602.01713`, Section 4).

## Main definitions

* `QubitOp`, `ketZero`, `pauliXOp`, `pauliYOp`, `pauliZOp`: single-qubit Pauli operators on
  `EuclideanSpace ℂ Bool` lifted from `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ` via
  `Matrix.toEuclideanCLM`.
* `sitePauliX`, `sitePauliY`, `sitePauliZ`: single-site Pauli operators on an `N`-qubit spin
  chain `EuclideanSpace ℂ (Fin N → Bool)`.
* `tfimHamiltonian`, `tfimMagnetization`, `centeredFoldings`: 1D transverse-field Ising model
  Hamiltonian, global `z`-magnetization observable, and centered odd-`K` folding schedule
  (Section 4.1, `main.tex` lines 167–174).
* `xxzHamiltonian`, `xxzEvenMagnetization`, `neelState`: XXZ spin-chain Hamiltonian with
  external magnetic field, even-site magnetization observable, and unit-norm Néel initial state
  (Section 4.2, `main.tex` lines 188–195).

## Main results

* `pauliXOp_mul_pauliZOp_ne_comm`: concrete non-commutativity of `pauliXOp` and `pauliZOp`.
* `tfim_dcmpf_expectation_order`: instantiation of `dcmpf_expectation_odd` to the 1D TFIM
  Hamiltonian with centered folding schedules and global `z`-magnetization.
* `witness_dcmpf_firstOrder_K2`, `witness_conventional_mpf_regular_K2`,
  `witness_conventional_mpf_symmetric_K2`: non-degenerate joint non-vacuity witnesses on
  `pauliXOp + pauliZOp`.
-/

public section

open Filter Topology Asymptotics Finset
open scoped BigOperators Matrix InnerProductSpace

noncomputable section

namespace Papers.arxiv_2602_01713

/-! ### Single-qubit Pauli operators lifted from `Cslib.Quantum` -/

/-- Bounded linear operators on a single qubit `EuclideanSpace ℂ Bool`. -/
abbrev QubitOp := EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool

/-- Computational basis state `|0⟩` (`false ↦ 1, true ↦ 0`) in `EuclideanSpace ℂ Bool`. -/
def ketZero : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun b : Bool ↦ if b then (0 : ℂ) else 1)

/-- Pauli-`Y` matrix `[[0, -i], [i, 0]]` on `Bool`. -/
def pauliYMat : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0

/-- Single-qubit Pauli-`X` operator on `EuclideanSpace ℂ Bool`, lifted from
`Cslib.Quantum.pauliX`. -/
def pauliXOp : QubitOp :=
  Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) Cslib.Quantum.pauliX

/-- Single-qubit Pauli-`Y` operator on `EuclideanSpace ℂ Bool`. -/
def pauliYOp : QubitOp :=
  Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) pauliYMat

/-- Single-qubit Pauli-`Z` operator on `EuclideanSpace ℂ Bool`, lifted from
`Cslib.Quantum.pauliZ`. -/
def pauliZOp : QubitOp :=
  Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) Cslib.Quantum.pauliZ

theorem pauliYMat_isHermitian : Matrix.IsHermitian pauliYMat := by
  ext b c
  simp only [Matrix.conjTranspose_apply, pauliYMat, Matrix.of_apply]
  cases b <;> cases c <;> simp

theorem pauliXOp_isSelfAdjoint : IsSelfAdjoint pauliXOp := by
  rw [IsSelfAdjoint, pauliXOp, ← map_star]
  exact congrArg (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)) Cslib.Quantum.pauliX_isHermitian

theorem pauliYOp_isSelfAdjoint : IsSelfAdjoint pauliYOp := by
  rw [IsSelfAdjoint, pauliYOp, ← map_star]
  exact congrArg (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)) pauliYMat_isHermitian

theorem pauliZOp_isSelfAdjoint : IsSelfAdjoint pauliZOp := by
  rw [IsSelfAdjoint, pauliZOp, ← map_star]
  exact congrArg (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)) Cslib.Quantum.pauliZ_isHermitian

theorem pauliXOp_mul_self : pauliXOp * pauliXOp = 1 := by
  rw [pauliXOp, ← map_mul, Cslib.Quantum.pauliX_mul_self, map_one]

theorem pauliZOp_mul_self : pauliZOp * pauliZOp = 1 := by
  rw [pauliZOp, ← map_mul, Cslib.Quantum.pauliZ_mul_self, map_one]

theorem pauliZOp_mul_pauliXOp : pauliZOp * pauliXOp = -(pauliXOp * pauliZOp) := by
  rw [pauliZOp, pauliXOp, ← map_mul, Cslib.Quantum.pauliZ_mul_pauliX, map_neg, map_mul]

theorem pauliXOp_add_pauliZOp_sq :
    (pauliXOp + pauliZOp) ^ 2 = (2 : ℂ) • (1 : QubitOp) := by
  rw [sq, add_mul, mul_add, mul_add, pauliXOp_mul_self, pauliZOp_mul_self,
    pauliZOp_mul_pauliXOp, two_smul]
  abel

theorem pauliXOp_ketZero_apply (b : Bool) :
    (pauliXOp ketZero) b = if b then (1 : ℂ) else 0 := by
  rw [pauliXOp, ketZero, Matrix.toEuclideanCLM_toLp]
  change (Cslib.Quantum.pauliX *ᵥ fun c : Bool ↦ if c then (0 : ℂ) else 1) b = _
  rw [Cslib.Quantum.pauliX_mulVec]
  cases b <;> simp

theorem pauliZOp_ketZero : pauliZOp ketZero = ketZero := by
  rw [pauliZOp, ketZero, Matrix.toEuclideanCLM_toLp]
  ext b
  change (Cslib.Quantum.pauliZ *ᵥ fun c : Bool ↦ if c then (0 : ℂ) else 1) b =
    if b then (0 : ℂ) else 1
  rw [Cslib.Quantum.pauliZ_mulVec]
  cases b <;> simp

theorem ketZero_false : ketZero false = 1 := by rfl

theorem ketZero_true : ketZero true = 0 := by rfl

/-- `pauliXOp` and `pauliZOp` do not commute. -/
theorem pauliXOp_mul_pauliZOp_ne_comm : pauliXOp * pauliZOp ≠ pauliZOp * pauliXOp := by
  intro h
  have h1 : ((pauliXOp * pauliZOp) ketZero) true = ((pauliZOp * pauliXOp) ketZero) true := by
    rw [h]
  change (pauliXOp (pauliZOp ketZero)) true = (pauliZOp (pauliXOp ketZero)) true at h1
  rw [pauliZOp_ketZero, pauliXOp_ketZero_apply] at h1
  have h2 : (pauliZOp (pauliXOp ketZero)) true = -1 := by
    have hX : pauliXOp ketZero = WithLp.toLp 2 (fun b : Bool ↦ if b then (1 : ℂ) else 0) := by
      ext b; exact pauliXOp_ketZero_apply b
    rw [hX, pauliZOp, Matrix.toEuclideanCLM_toLp]
    change (Cslib.Quantum.pauliZ *ᵥ fun b : Bool ↦ if b then (1 : ℂ) else 0) true = -1
    rw [Cslib.Quantum.pauliZ_mulVec]
    simp
  rw [h2] at h1
  norm_num at h1

/-! ### Multi-qubit spin-chain models (Section 4.1 TFIM and Section 4.2 XXZ) -/

/-- Flip bit `j` of a computational-basis bitstring `a : Fin N → Bool`. -/
def toggleBit {N : ℕ} (j : Fin N) (a : Fin N → Bool) : Fin N → Bool :=
  Function.update a j (!(a j))

private lemma toggleBit_toggleBit {N : ℕ} (j : Fin N) (a : Fin N → Bool) :
    toggleBit j (toggleBit j a) = a := by
  ext k
  by_cases h : k = j
  · subst h; simp [toggleBit]
  · simp [toggleBit, h]

private lemma toggleBit_eq_iff {N : ℕ} (j : Fin N) (a b : Fin N → Bool) :
    a = toggleBit j b ↔ b = toggleBit j a := by
  constructor <;> rintro rfl <;> exact (toggleBit_toggleBit j _).symm

private lemma toggleBit_comm {N : ℕ} {j k : Fin N} (hjk : j ≠ k) (a : Fin N → Bool) :
    toggleBit j (toggleBit k a) = toggleBit k (toggleBit j a) := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [toggleBit, hjk]
  · by_cases hik : i = k
    · subst hik; simp [toggleBit, hjk.symm]
    · simp [toggleBit, hij, hik]

/-- Single-site Pauli-`X` matrix on `N` qubits acting on site `j`. -/
def sitePauliXMat (N : ℕ) (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun a b ↦ if a = toggleBit j b then 1 else 0

/-- Single-site Pauli-`Y` matrix on `N` qubits acting on site `j`. -/
def sitePauliYMat (N : ℕ) (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun a b ↦
    if a = toggleBit j b then (if a j then Complex.I else -Complex.I) else 0

/-- Single-site Pauli-`Z` matrix on `N` qubits acting on site `j`. -/
def sitePauliZMat (N : ℕ) (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun a ↦ if a j then (-1 : ℂ) else 1

/-- Single-site Pauli-`X` operator on `EuclideanSpace ℂ (Fin N → Bool)`. -/
def sitePauliX (N : ℕ) (j : Fin N) :
    EuclideanSpace ℂ (Fin N → Bool) →L[ℂ] EuclideanSpace ℂ (Fin N → Bool) :=
  Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (sitePauliXMat N j)

/-- Single-site Pauli-`Y` operator on `EuclideanSpace ℂ (Fin N → Bool)`. -/
def sitePauliY (N : ℕ) (j : Fin N) :
    EuclideanSpace ℂ (Fin N → Bool) →L[ℂ] EuclideanSpace ℂ (Fin N → Bool) :=
  Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (sitePauliYMat N j)

/-- Single-site Pauli-`Z` operator on `EuclideanSpace ℂ (Fin N → Bool)`. -/
def sitePauliZ (N : ℕ) (j : Fin N) :
    EuclideanSpace ℂ (Fin N → Bool) →L[ℂ] EuclideanSpace ℂ (Fin N → Bool) :=
  Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ) (sitePauliZMat N j)

theorem sitePauliX_isSelfAdjoint (N : ℕ) (j : Fin N) : IsSelfAdjoint (sitePauliX N j) := by
  rw [IsSelfAdjoint, sitePauliX, ← map_star]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ)) ?_
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, sitePauliXMat,
    Matrix.of_apply, toggleBit_eq_iff j b a]
  split_ifs <;> simp

theorem sitePauliY_isSelfAdjoint (N : ℕ) (j : Fin N) : IsSelfAdjoint (sitePauliY N j) := by
  rw [IsSelfAdjoint, sitePauliY, ← map_star]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ)) ?_
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, sitePauliYMat,
    Matrix.of_apply]
  by_cases h : a = toggleBit j b
  · have h' : b = toggleBit j a := (toggleBit_eq_iff j a b).mp h
    have hbj : b j = !(a j) := by rw [h']; simp [toggleBit]
    have hL : (if b = toggleBit j a then (if b j then Complex.I else -Complex.I) else 0) =
        if b j then Complex.I else -Complex.I := by simp [h']
    have hR : (if a = toggleBit j b then (if a j then Complex.I else -Complex.I) else 0) =
        if a j then Complex.I else -Complex.I := by simp [h]
    rw [hL, hR, hbj]
    cases a j <;> simp
  · have h' : ¬ (b = toggleBit j a) := fun hc ↦ h ((toggleBit_eq_iff j a b).mpr hc)
    simp [h, h']

theorem sitePauliZ_isSelfAdjoint (N : ℕ) (j : Fin N) : IsSelfAdjoint (sitePauliZ N j) := by
  rw [IsSelfAdjoint, sitePauliZ, ← map_star]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ)) ?_
  ext a b
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, sitePauliZMat,
    Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases a j <;> simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

theorem sitePauliX_comm_of_ne {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    sitePauliX N j * sitePauliX N k = sitePauliX N k * sitePauliX N j := by
  rw [sitePauliX, sitePauliX, ← map_mul, ← map_mul]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ)) ?_
  ext a c
  simp only [Matrix.mul_apply, sitePauliXMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (toggleBit k c), Finset.sum_eq_single (toggleBit j c)]
  · simp [toggleBit_comm hjk]
  · intro b _ hb
    have hne : ¬ (b = toggleBit j c) := hb
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have hne : ¬ (b = toggleBit k c) := hb
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sitePauliY_comm_of_ne {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    sitePauliY N j * sitePauliY N k = sitePauliY N k * sitePauliY N j := by
  rw [sitePauliY, sitePauliY, ← map_mul, ← map_mul]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ)) ?_
  ext a c
  simp only [Matrix.mul_apply, sitePauliYMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (toggleBit k c), Finset.sum_eq_single (toggleBit j c)]
  · simp only [↓reduceIte, toggleBit_comm hjk]
    by_cases h : a = toggleBit k (toggleBit j c)
    · simp only [h, ↓reduceIte, toggleBit, Function.update_self, Function.update_of_ne hjk,
        Function.update_of_ne hjk.symm, mul_comm]
    · simp [h]
  · intro b _ hb
    have hne : ¬ (b = toggleBit j c) := hb
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have hne : ¬ (b = toggleBit k c) := hb
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sitePauliZ_comm_of_ne {N : ℕ} (j k : Fin N) :
    sitePauliZ N j * sitePauliZ N k = sitePauliZ N k * sitePauliZ N j := by
  rw [sitePauliZ, sitePauliZ, ← map_mul, ← map_mul]
  refine congrArg (Matrix.toEuclideanCLM (n := Fin N → Bool) (𝕜 := ℂ)) ?_
  simp only [sitePauliZMat, Matrix.diagonal_mul_diagonal]
  congr 1
  ext a
  exact mul_comm _ _

private lemma isSelfAdjoint_mul_of_comm {A : Type*} [Ring A] [StarRing A] {x y : A}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (hxy : x * y = y * x) :
    IsSelfAdjoint (x * y) := by
  rw [IsSelfAdjoint, star_mul, hx.star_eq, hy.star_eq, hxy]

private lemma isSelfAdjoint_real_smul {A : Type*} [CStarAlgebra A] (r : ℝ) {x : A}
    (hx : IsSelfAdjoint x) : IsSelfAdjoint (r • x) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, hx.star_eq]

private lemma isSelfAdjoint_finset_sum {ι A : Type*} [AddCommMonoid A] [StarAddMonoid A]
    (s : Finset ι) {f : ι → A} (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i ∈ s, f i) := by
  rw [IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).star_eq

/-- Nearest-neighbor `ZZ` coupling term `-J ∑_{j=0}^{N-2} σ_j^z σ_{j+1}^z` of the 1D TFIM
(Section 4.1, line 167). -/
def tfimZZTerm (N : ℕ) (J : ℝ) :
    EuclideanSpace ℂ (Fin N → Bool) →L[ℂ] EuclideanSpace ℂ (Fin N → Bool) :=
  (-J) • ∑ j : Fin (N - 1),
    sitePauliZ N ⟨j.val, by omega⟩ * sitePauliZ N ⟨j.val + 1, by omega⟩

/-- Transverse magnetic field term `h ∑_{j=0}^{N-1} σ_j^x` of the 1D TFIM
(Section 4.1, line 167). -/
def tfimXTerm (N : ℕ) (h : ℝ) :
    EuclideanSpace ℂ (Fin N → Bool) →L[ℂ] EuclideanSpace ℂ (Fin N → Bool) :=
  h • ∑ j : Fin N, sitePauliX N j

/-- 1D transverse-field Ising model Hamiltonian
`H = -J ∑_{j=1}^{N-1} σ_j^z σ_{j+1}^z + h ∑_{j=1}^N σ_j^x` (Section 4.1, line 167). -/
def tfimHamiltonian (N : ℕ) (J h : ℝ) :
    EuclideanSpace ℂ (Fin N → Bool) →L[ℂ] EuclideanSpace ℂ (Fin N → Bool) :=
  tfimZZTerm N J + tfimXTerm N h

/-- Global `z`-magnetization observable `(1 / N) ∑_{j=1}^N σ_j^z` (Section 4.1, line 169). -/
def tfimMagnetization (N : ℕ) :
    EuclideanSpace ℂ (Fin N → Bool) →L[ℂ] EuclideanSpace ℂ (Fin N → Bool) :=
  ((N : ℝ)⁻¹) • ∑ j : Fin N, sitePauliZ N j

theorem tfimZZTerm_isSelfAdjoint (N : ℕ) (J : ℝ) : IsSelfAdjoint (tfimZZTerm N J) := by
  refine isSelfAdjoint_real_smul (-J) (isSelfAdjoint_finset_sum Finset.univ fun _ _ ↦ ?_)
  exact isSelfAdjoint_mul_of_comm (sitePauliZ_isSelfAdjoint N _) (sitePauliZ_isSelfAdjoint N _)
    (sitePauliZ_comm_of_ne _ _)

theorem tfimXTerm_isSelfAdjoint (N : ℕ) (h : ℝ) : IsSelfAdjoint (tfimXTerm N h) :=
  isSelfAdjoint_real_smul h (isSelfAdjoint_finset_sum Finset.univ fun j _ ↦
    sitePauliX_isSelfAdjoint N j)

theorem tfimHamiltonian_isSelfAdjoint (N : ℕ) (J h : ℝ) :
    IsSelfAdjoint (tfimHamiltonian N J h) :=
  (tfimZZTerm_isSelfAdjoint N J).add (tfimXTerm_isSelfAdjoint N h)

theorem tfimMagnetization_isSelfAdjoint (N : ℕ) : IsSelfAdjoint (tfimMagnetization N) :=
  isSelfAdjoint_real_smul _ (isSelfAdjoint_finset_sum Finset.univ fun j _ ↦
    sitePauliZ_isSelfAdjoint N j)

/-- Centered odd-`K` folding schedule `{n_mid - m, ..., n_mid, ..., n_mid + m}` for
`K = 2m + 1` (Section 4.1, line 173). -/
def centeredFoldings (nMid m : ℕ) : Fin (2 * m + 1) → ℕ :=
  fun i ↦ nMid - m + i.val

theorem centeredFoldings_pos {nMid m : ℕ} (hm : m < nMid) (i : Fin (2 * m + 1)) :
    1 ≤ centeredFoldings nMid m i := by
  dsimp [centeredFoldings]
  omega

theorem centeredFoldings_injective (nMid m : ℕ) :
    Function.Injective (centeredFoldings nMid m) := by
  intro i j hij
  dsimp [centeredFoldings] at hij
  exact Fin.ext (by omega)

/-- First-order Lie–Trotter PF for the 1D TFIM decomposition `[tfimZZTerm, tfimXTerm]`. -/
theorem tfim_firstOrderPF_isProductFormula (N : ℕ) (J h : ℝ) :
    IsProductFormula (tfimHamiltonian N J h) 1
      (firstOrderPF [tfimZZTerm N J, tfimXTerm N h]) := by
  have hsum : ([tfimZZTerm N J, tfimXTerm N h]).sum = tfimHamiltonian N J h := by
    simp [tfimHamiltonian]
  rw [← hsum]
  refine firstOrderPF_isProductFormula fun H hH ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl
  · exact tfimZZTerm_isSelfAdjoint N J
  · exact tfimXTerm_isSelfAdjoint N h

/-- Second-order symmetric Trotter PF for the 1D TFIM decomposition. -/
theorem tfim_secondOrderPF_isProductFormula (N : ℕ) (J h : ℝ) :
    IsProductFormula (tfimHamiltonian N J h) 2
      (secondOrderPF [tfimZZTerm N J, tfimXTerm N h]) := by
  have hsum : ([tfimZZTerm N J, tfimXTerm N h]).sum = tfimHamiltonian N J h := by
    simp [tfimHamiltonian]
  rw [← hsum]
  refine secondOrderPF_isProductFormula fun H hH ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl
  · exact tfimZZTerm_isSelfAdjoint N J
  · exact tfimXTerm_isSelfAdjoint N h

/-- **Section 4.1 theoretical scaling for the 1D TFIM**: using centered folding schedules
`n_mid - m, ..., n_mid + m` (`K = 2m + 1`, `m < n_mid`) and the first-order Lie–Trotter PF,
there exists a unique coefficient vector `c` solving the dual Vandermonde system whose DCMPF
global `z`-magnetization achieves `O(t^(1 + 2K)) = O(t^(4m + 3))` accuracy. -/
theorem tfim_dcmpf_expectation_order (N : ℕ) (J h : ℝ) {nMid m : ℕ} (hm : m < nMid)
    (ψ : EuclideanSpace ℂ (Fin N → Bool)) :
    ∃! c : Fin (2 * m + 1) → ℝ,
      SatisfiesDualVandermonde 1 c (centeredFoldings nMid m) ∧
      (fun t : ℝ ↦
          dcmpfExpectation ψ (tfimMagnetization N)
            (firstOrderPF [tfimZZTerm N J, tfimXTerm N h]) c (centeredFoldings nMid m) t -
            expectationVal ψ (tfimMagnetization N)
              (timeEvolution (tfimHamiltonian N J h) t)) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ (1 + 2 * (2 * m + 1)) := by
  have huniq := existsUnique_dualVandermonde (K := 2 * m + 1) (α := 1) (by omega) odd_one
    (centeredFoldings_pos hm) (centeredFoldings_injective nMid m)
  obtain ⟨c, hc, hc_uniq⟩ := huniq
  refine ⟨c, ⟨hc, ?_⟩, fun c' hc' ↦ hc_uniq c' hc'.1⟩
  exact dcmpf_expectation_odd odd_one (tfimHamiltonian_isSelfAdjoint N J h)
    (tfimMagnetization N) ψ (tfim_firstOrderPF_isProductFormula N J h)
    (centeredFoldings_pos hm) hc

/-- XXZ spin-chain Hamiltonian with external magnetic field
`H = -J ∑_{j=1}^{N-1} (σ_j^x σ_{j+1}^x + σ_j^y σ_{j+1}^y + δ σ_j^z σ_{j+1}^z)
  + h ∑_{j=1}^N σ_j^z` (Section 4.2, line 188). -/
def xxzHamiltonian (N : ℕ) (J δ h : ℝ) :
    EuclideanSpace ℂ (Fin N → Bool) →L[ℂ] EuclideanSpace ℂ (Fin N → Bool) :=
  (-J) • ∑ j : Fin (N - 1),
      (sitePauliX N ⟨j.val, by omega⟩ * sitePauliX N ⟨j.val + 1, by omega⟩ +
        sitePauliY N ⟨j.val, by omega⟩ * sitePauliY N ⟨j.val + 1, by omega⟩ +
        δ • (sitePauliZ N ⟨j.val, by omega⟩ * sitePauliZ N ⟨j.val + 1, by omega⟩)) +
    h • ∑ j : Fin N, sitePauliZ N j

theorem xxzHamiltonian_isSelfAdjoint (N : ℕ) (J δ h : ℝ) :
    IsSelfAdjoint (xxzHamiltonian N J δ h) := by
  refine (isSelfAdjoint_real_smul (-J) (isSelfAdjoint_finset_sum Finset.univ fun j _ ↦ ?_)).add
    (isSelfAdjoint_real_smul h (isSelfAdjoint_finset_sum Finset.univ fun j _ ↦
      sitePauliZ_isSelfAdjoint N j))
  have hne : (⟨j.val, by omega⟩ : Fin N) ≠ ⟨j.val + 1, by omega⟩ := by
    intro hEq
    have := congrArg Fin.val hEq
    dsimp at this
    omega
  refine ((isSelfAdjoint_mul_of_comm (sitePauliX_isSelfAdjoint N _)
      (sitePauliX_isSelfAdjoint N _) (sitePauliX_comm_of_ne hne)).add
    (isSelfAdjoint_mul_of_comm (sitePauliY_isSelfAdjoint N _)
      (sitePauliY_isSelfAdjoint N _) (sitePauliY_comm_of_ne hne))).add
    (isSelfAdjoint_real_smul δ (isSelfAdjoint_mul_of_comm (sitePauliZ_isSelfAdjoint N _)
      (sitePauliZ_isSelfAdjoint N _) (sitePauliZ_comm_of_ne _ _)))

/-- Even-site `z`-magnetization observable `(1 / M) ∑_{j=1}^M σ_{2j}^z` on `2 M` spins
(Section 4.2, line 193; `M = 4` gives `N = 8`). -/
def xxzEvenMagnetization (M : ℕ) :
    EuclideanSpace ℂ (Fin (2 * M) → Bool) →L[ℂ] EuclideanSpace ℂ (Fin (2 * M) → Bool) :=
  ((M : ℝ)⁻¹) • ∑ j : Fin M, sitePauliZ (2 * M) ⟨2 * j.val + 1, by omega⟩

theorem xxzEvenMagnetization_isSelfAdjoint (M : ℕ) :
    IsSelfAdjoint (xxzEvenMagnetization M) :=
  isSelfAdjoint_real_smul _ (isSelfAdjoint_finset_sum Finset.univ fun _ _ ↦
    sitePauliZ_isSelfAdjoint (2 * M) _)

/-- Alternating Néel computational-basis bitstring `|↓↑↓↑...⟩` on `2 M` spins. -/
def neelConfig (M : ℕ) : Fin (2 * M) → Bool :=
  fun j ↦ decide (j.val % 2 = 0)

/-- Néel initial state `|↓↑↓↑...⟩` in `EuclideanSpace ℂ (Fin (2 * M) → Bool)`
(Section 4.2, line 195). -/
def neelState (M : ℕ) : EuclideanSpace ℂ (Fin (2 * M) → Bool) :=
  WithLp.toLp 2 (fun a : Fin (2 * M) → Bool ↦ if a = neelConfig M then (1 : ℂ) else 0)

theorem norm_neelState (M : ℕ) : ‖neelState M‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ a : Fin (2 * M) → Bool, ‖(neelState M) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (neelConfig M)]
    · simp [neelState]
    · intro a _ ha
      simp [neelState, ha]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum, Real.sqrt_one]

/-! ### Non-degenerate joint non-vacuity witnesses on `pauliXOp + pauliZOp` -/

/-- Concrete `K = 2` non-degenerate witness for `dcmpf_operator_odd` and
`dcmpf_expectation_odd` on the non-commuting Pauli Hamiltonian `H = σ_x + σ_z` with
`T₁(t) = e^{-it σ_x} e^{-it σ_z}`, `n = (1, 2)`, `c = (-1/3, 4/3)`, and condition number `5/3`. -/
theorem witness_dcmpf_firstOrder_K2 :
    let H : QubitOp := pauliXOp + pauliZOp
    let T : ℝ → QubitOp := firstOrderPF [pauliXOp, pauliZOp]
    let c : Fin 2 → ℝ := ![-1 / 3, 4 / 3]
    let n : Fin 2 → ℕ := ![1, 2]
    pauliXOp * pauliZOp ≠ pauliZOp * pauliXOp ∧
    IsProductFormula H 1 T ∧
    SatisfiesDualVandermonde 1 c n ∧
    conditionNumber c = 5 / 3 ∧
    ((fun t : ℝ ↦ dcmpfOperator T c n t - timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 5) ∧
    ((fun t : ℝ ↦ dcmpfExpectation ketZero pauliZOp T c n t -
        expectationVal ketZero pauliZOp (timeEvolution H t)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 5) := by
  intro H T c n
  have hH : IsSelfAdjoint H := pauliXOp_isSelfAdjoint.add pauliZOp_isSelfAdjoint
  have hT : IsProductFormula H 1 T := by
    have hsum : ([pauliXOp, pauliZOp]).sum = H := by simp [H]
    rw [← hsum]
    refine firstOrderPF_isProductFormula fun K hK ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl
    · exact pauliXOp_isSelfAdjoint
    · exact pauliZOp_isSelfAdjoint
  have hn : ∀ i : Fin 2, 1 ≤ n i := by
    intro i; fin_cases i <;> simp [n]
  have hV : SatisfiesDualVandermonde 1 c n := by
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_two, c]; norm_num
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [Fin.sum_univ_two, c, n]
      norm_num
  have hcond : conditionNumber c = 5 / 3 := by
    rw [conditionNumber_eq, Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨pauliXOp_mul_pauliZOp_ne_comm, hT, hV, hcond, ?_, ?_⟩
  · simpa using dcmpf_operator_odd odd_one hH hT hn hV
  · simpa using dcmpf_expectation_odd odd_one hH pauliZOp ketZero hT hn hV

/-- Concrete `K = 2` non-degenerate witness for `conventional_mpf_regular` and
`conventional_mpf_expectation_regular` with `n = (1, 2)`, `c = (-1, 2)`. -/
theorem witness_conventional_mpf_regular_K2 :
    let H : QubitOp := pauliXOp + pauliZOp
    let T : ℝ → QubitOp := firstOrderPF [pauliXOp, pauliZOp]
    let c : Fin 2 → ℝ := ![-1, 2]
    let n : Fin 2 → ℕ := ![1, 2]
    IsProductFormula H 1 T ∧
    SatisfiesRegularVandermonde 1 c n ∧
    ((fun t : ℝ ↦ mpfOperator T c n t - timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 3) ∧
    ((fun t : ℝ ↦ mpfExpectation ketZero pauliZOp T c n t -
        expectationVal ketZero pauliZOp (timeEvolution H t)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 3) := by
  intro H T c n
  have hT : IsProductFormula H 1 T := by
    have hsum : ([pauliXOp, pauliZOp]).sum = H := by simp [H]
    rw [← hsum]
    refine firstOrderPF_isProductFormula fun K hK ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl
    · exact pauliXOp_isSelfAdjoint
    · exact pauliZOp_isSelfAdjoint
  have hn : ∀ i : Fin 2, 1 ≤ n i := by
    intro i; fin_cases i <;> simp [n]
  have hV : SatisfiesRegularVandermonde 1 c n := by
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_two, c]; norm_num
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [Fin.sum_univ_two, c, n]
  refine ⟨hT, hV, ?_, ?_⟩
  · simpa using conventional_mpf_regular (le_refl 1) hT hn hV
  · simpa using conventional_mpf_expectation_regular (le_refl 1) pauliZOp ketZero hT hn hV

/-- Concrete `K = 2` non-degenerate witness for `conventional_mpf_symmetric` and
`conventional_mpf_expectation_symmetric` on `secondOrderPF [pauliXOp, pauliZOp]` with
`n = (1, 2)`, `c = (-1/3, 4/3)`. -/
theorem witness_conventional_mpf_symmetric_K2 :
    let H : QubitOp := pauliXOp + pauliZOp
    let T : ℝ → QubitOp := secondOrderPF [pauliXOp, pauliZOp]
    let c : Fin 2 → ℝ := ![-1 / 3, 4 / 3]
    let n : Fin 2 → ℕ := ![1, 2]
    IsProductFormula H 2 T ∧
    IsSymmetricPF T ∧
    SatisfiesSymmetricVandermonde 2 c n ∧
    ((fun t : ℝ ↦ mpfOperator T c n t - timeEvolution H t) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 5) ∧
    ((fun t : ℝ ↦ mpfExpectation ketZero pauliZOp T c n t -
        expectationVal ketZero pauliZOp (timeEvolution H t)) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 5) := by
  intro H T c n
  have hT : IsProductFormula H 2 T := by
    have hsum : ([pauliXOp, pauliZOp]).sum = H := by simp [H]
    rw [← hsum]
    refine secondOrderPF_isProductFormula fun K hK ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl
    · exact pauliXOp_isSelfAdjoint
    · exact pauliZOp_isSelfAdjoint
  have hSym : IsSymmetricPF T := secondOrderPF_isSymmetric [pauliXOp, pauliZOp]
  have hn : ∀ i : Fin 2, 1 ≤ n i := by
    intro i; fin_cases i <;> simp [n]
  have hV : SatisfiesSymmetricVandermonde 2 c n := by
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_two, c]; norm_num
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [Fin.sum_univ_two, c, n]
      norm_num
  refine ⟨hT, hSym, hV, ?_, ?_⟩
  · simpa using conventional_mpf_symmetric (by omega) ⟨1, rfl⟩ hT hSym hn hV
  · simpa using conventional_mpf_expectation_symmetric (by omega) ⟨1, rfl⟩ pauliZOp ketZero
      hT hSym hn hV

end Papers.arxiv_2602_01713
