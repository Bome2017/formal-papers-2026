module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kremer, Nicolas Dupuis, "Efficient
   Classical Simulation of Heuristic Peaked Quantum Circuits", arXiv:2604.21908,
   https://arxiv.org/abs/2604.21908. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2604_21908.Defs

import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrix Product States, Matrix Product Operators, and Cut SVD Compression

This module formalizes the one-dimensional tensor network structures and singular-value
compression properties used in Kremer and Dupuis,
*"Efficient Classical Simulation of Heuristic Peaked Quantum Circuits"* (`arXiv:2604.21908`,
Sections 1–2):

- Genuine `MPS` and `MPO` structures with exact contraction semantics (`MPS.toState`,
  `MPO.toMatrix`), tensor element count (`MPO.tensorElements`, i.e., `size(M)` in Algorithm 1),
  identity MPO (`MPO.id`), MPO composition (`MPO.mul`), and application to `|0⟩^{⊗ N}`
  (`MPO.applyToZero`).
- Bipartite operator matricization (`bipartiteMatricize`) across cut `(i, i + 1)`, unitary
  invariance of `LinearMap.singularValues` (`singularValues_isometry_comp_isometry`), ordered cut
  singular values (`cutSingVal`), exact operator Schmidt rank (`opSchmidtRank`), and `ε`-cutoff
  bond dimension (`epsBondDim`).
- Rank-`r` and `ε`-cutoff SVD truncation (`cutTruncate`, `cutCompressEps`) with exact squared
  Frobenius approximation error identities (`frobenius_norm_sub_cutTruncate_sq`,
  `frobenius_norm_sub_cutCompressEps_sq`, `cutCompressEps_zero`).
- Fundamental MPO bond-dimension lower bound (`opSchmidtRank_le_mpo_bondDim`).
-/

public section

namespace Papers.arxiv_2604_21908

open Cslib.Quantum Matrix Finset
open scoped Matrix.Norms.Frobenius Kronecker

/-! ### Matrix Product States (MPS) and Matrix Product Operators (MPO) -/

/-- An `N`-qubit Matrix Product State (MPS) with bond dimensions `bondDim k` (`bondDim 0 = 1`,
`bondDim N = 1`) and site tensors `tensor k b` of shape `(χ_k, χ_{k+1})` (Section 1,
Section 2.3). -/
structure MPS (N : ℕ) where
  /-- Bond dimensions `χ_0, χ_1, ..., χ_N` along the 1D chain. -/
  bondDim : Fin (N + 1) → ℕ
  /-- Left boundary bond dimension `χ_0 = 1`. -/
  left_boundary : bondDim ⟨0, Nat.zero_lt_succ N⟩ = 1
  /-- Right boundary bond dimension `χ_N = 1`. -/
  right_boundary : bondDim ⟨N, Nat.lt_succ_self N⟩ = 1
  /-- Site tensor `A^{[k]b}` at site `k` and physical bit `b`. -/
  tensor : (k : Fin N) → Bool →
    Matrix (Fin (bondDim ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
      (Fin (bondDim ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) ℂ

/-- Left-to-right contraction of the first `k` MPS site tensors for bitstring `x`. -/
def MPS.contractPrefix {N : ℕ} (M : MPS N) (x : Fin N → Bool) :
    (k : ℕ) → (hk : k ≤ N) →
      Matrix (Fin (M.bondDim ⟨0, Nat.zero_lt_succ N⟩))
        (Fin (M.bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) ℂ
  | 0, _ => 1
  | k + 1, hk =>
    M.contractPrefix x k (Nat.le_of_succ_le hk) * M.tensor ⟨k, hk⟩ (x ⟨k, hk⟩)

/-- Base case of `MPS.contractPrefix`: contracting zero sites gives the identity matrix. -/
theorem MPS.contractPrefix_zero {N : ℕ} (M : MPS N) (x : Fin N → Bool) (hk : 0 ≤ N) :
    M.contractPrefix x 0 hk = 1 := by rfl

/-- Step equation of `MPS.contractPrefix`: contracting `k + 1` sites multiplies on the right by
site tensor `k`. -/
theorem MPS.contractPrefix_succ {N : ℕ} (M : MPS N) (x : Fin N → Bool) (k : ℕ) (hk : k + 1 ≤ N) :
    M.contractPrefix x (k + 1) hk =
      M.contractPrefix x k (Nat.le_of_succ_le hk) * M.tensor ⟨k, hk⟩ (x ⟨k, hk⟩) := by rfl

/-- The complex amplitude `⟨x | ψ⟩` represented by an MPS `M`. -/
def MPS.amp {N : ℕ} (M : MPS N) (x : Fin N → Bool) : ℂ :=
  M.contractPrefix x N le_rfl ⟨0, by rw [M.left_boundary]; exact zero_lt_one⟩
    ⟨0, by rw [M.right_boundary]; exact zero_lt_one⟩

/-- Entry formula for `MPS.amp` in terms of `MPS.contractPrefix`. -/
theorem MPS.amp_eq {N : ℕ} (M : MPS N) (x : Fin N → Bool) :
    M.amp x = M.contractPrefix x N le_rfl ⟨0, by rw [M.left_boundary]; exact zero_lt_one⟩
      ⟨0, by rw [M.right_boundary]; exact zero_lt_one⟩ := by rfl

/-- The `N`-qubit statevector `|ψ⟩ ∈ Qubits N` represented by an MPS `M`. -/
noncomputable def MPS.toState {N : ℕ} (M : MPS N) : Qubits N :=
  WithLp.toLp 2 (fun x ↦ M.amp x)

/-- Amplitude evaluation of `MPS.toState`. -/
theorem MPS.toState_apply {N : ℕ} (M : MPS N) (x : Fin N → Bool) :
    M.toState.ofLp x = M.amp x := by rfl

/-- Total number of scalar tensor elements in an MPS. -/
def MPS.tensorElements {N : ℕ} (M : MPS N) : ℕ :=
  ∑ k : Fin N,
    2 * M.bondDim ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
      M.bondDim ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- An `N`-qubit Matrix Product Operator (MPO) with bond dimensions `bondDim k` (`bondDim 0 = 1`,
`bondDim N = 1`) and site tensors `tensor k y x` (Sections 1–2). -/
structure MPO (N : ℕ) where
  /-- Bond dimensions `χ_0, χ_1, ..., χ_N` along the 1D chain. -/
  bondDim : Fin (N + 1) → ℕ
  /-- Left boundary bond dimension `χ_0 = 1`. -/
  left_boundary : bondDim ⟨0, Nat.zero_lt_succ N⟩ = 1
  /-- Right boundary bond dimension `χ_N = 1`. -/
  right_boundary : bondDim ⟨N, Nat.lt_succ_self N⟩ = 1
  /-- Site tensor `W^{[k]}_{y, x}` at site `k` with output bit `y` and input bit `x`. -/
  tensor : (k : Fin N) → Bool → Bool →
    Matrix (Fin (bondDim ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
      (Fin (bondDim ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) ℂ

/-- Left-to-right contraction of the first `k` MPO site tensors for output/input bitstrings
`y, x`. -/
def MPO.contractPrefix {N : ℕ} (M : MPO N) (y x : Fin N → Bool) :
    (k : ℕ) → (hk : k ≤ N) →
      Matrix (Fin (M.bondDim ⟨0, Nat.zero_lt_succ N⟩))
        (Fin (M.bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) ℂ
  | 0, _ => 1
  | k + 1, hk =>
    M.contractPrefix y x k (Nat.le_of_succ_le hk) * M.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) (x ⟨k, hk⟩)

/-- The `2^N × 2^N` linear operator represented by an MPO `M`. -/
def MPO.toMatrix {N : ℕ} (M : MPO N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x ↦
    M.contractPrefix y x N le_rfl ⟨0, by rw [M.left_boundary]; exact zero_lt_one⟩
      ⟨0, by rw [M.right_boundary]; exact zero_lt_one⟩

/-- Total number of scalar tensor elements in an MPO (`size(M)` in Algorithm 1 line 125 and
Section 3.1). -/
def MPO.tensorElements {N : ℕ} (M : MPO N) : ℕ :=
  ∑ k : Fin N,
    4 * M.bondDim ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ *
      M.bondDim ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- The identity MPO `I^{⊗ N}` of bond dimension 1 at every bond (Algorithm 1 line 122). -/
@[expose] def MPO.id (N : ℕ) : MPO N where
  bondDim := fun _ ↦ 1
  left_boundary := rfl
  right_boundary := rfl
  tensor := fun _ y x ↦ if y = x then 1 else 0

/-- Every bond dimension of the identity MPO is 1. -/
theorem MPO.id_bondDim (N : ℕ) (k : Fin (N + 1)) : (MPO.id N).bondDim k = 1 := by rfl

/-- The identity MPO contains `4 * N` tensor elements. -/
theorem MPO.id_tensorElements (N : ℕ) : (MPO.id N).tensorElements = 4 * N := by
  simp [MPO.tensorElements, MPO.id, Nat.mul_comm]

private theorem MPO.id_contractPrefix (N : ℕ) (y x : Fin N → Bool) (k : ℕ) (hk : k ≤ N) :
    (MPO.id N).contractPrefix y x k hk =
      if ∀ j : Fin N, j.val < k → y j = x j then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0 := by
  induction k with
  | zero =>
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) = _
    simp
  | succ k ih =>
    simp only [MPO.contractPrefix]
    rw [ih (Nat.le_of_succ_le hk)]
    change (if ∀ j : Fin N, j.val < k → y j = x j then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) *
      (if y ⟨k, hk⟩ = x ⟨k, hk⟩ then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0) = _
    by_cases h1 : ∀ j : Fin N, j.val < k → y j = x j
    · by_cases h2 : y ⟨k, hk⟩ = x ⟨k, hk⟩
      · have hall : ∀ j : Fin N, j.val < k + 1 → y j = x j := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact h1 j hlt
          · exact (Fin.ext heq : j = ⟨k, hk⟩) ▸ h2
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h2)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hall)), mul_one]
      · have hnot : ¬∀ j : Fin N, j.val < k + 1 → y j = x j := fun hall ↦
          h2 (hall ⟨k, hk⟩ (Nat.lt_succ_self k))
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1)),
          ite_eq_right_iff.mpr (fun hp ↦ False.elim (h2 hp)),
          ite_eq_right_iff.mpr (fun hp ↦ False.elim (hnot hp)), mul_zero]
    · have hnot : ¬∀ j : Fin N, j.val < k + 1 → y j = x j := fun hall ↦
        h1 (fun j hj ↦ hall j (Nat.lt_succ_of_lt hj))
      rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h1 hp)),
        ite_eq_right_iff.mpr (fun hp ↦ False.elim (hnot hp)), zero_mul]

/-- The identity MPO represents the identity matrix `1` on `N` qubits (Algorithm 1 line 122). -/
theorem MPO.id_toMatrix (N : ℕ) : (MPO.id N).toMatrix = 1 := by
  ext y x
  simp only [MPO.toMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [MPO.id_contractPrefix]
  have hiff : (∀ j : Fin N, j.val < N → y j = x j) ↔ y = x := by
    constructor
    · intro h
      funext j
      exact h j j.isLt
    · intro h j _
      exact congrFun h j
  by_cases h : y = x
  · have hall := hiff.mpr h
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hall)),
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
    rfl
  · have hnot : ¬∀ j : Fin N, j.val < N → y j = x j := fun hall ↦ h (hiff.mp hall)
    rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (hnot hp)),
      ite_eq_right_iff.mpr (fun hp ↦ False.elim (h hp))]
    rfl

/-- Apply an MPO `M` to the all-zero state `|0⟩^{⊗ N}` to obtain an MPS with identical bond
dimensions (Algorithm 1 line 154, Section 2.3). -/
@[expose] def MPO.applyToZero {N : ℕ} (M : MPO N) : MPS N where
  bondDim := M.bondDim
  left_boundary := M.left_boundary
  right_boundary := M.right_boundary
  tensor := fun k b ↦ M.tensor k b false

/-- Applying `M` to `|0⟩^{⊗ N}` preserves every bond dimension. -/
theorem MPO.applyToZero_bondDim {N : ℕ} (M : MPO N) (k : Fin (N + 1)) :
    M.applyToZero.bondDim k = M.bondDim k := by rfl

private theorem MPO.applyToZero_contractPrefix {N : ℕ} (M : MPO N) (y : Fin N → Bool)
    (k : ℕ) (hk : k ≤ N)
    (a : Fin (M.bondDim ⟨0, Nat.zero_lt_succ N⟩))
    (b : Fin (M.bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) :
    M.applyToZero.contractPrefix y k hk a b = M.contractPrefix y (allZero N) k hk a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ∑ c : Fin (M.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        M.applyToZero.contractPrefix y k (Nat.le_of_succ_le hk) a c *
          M.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) false c b =
      ∑ c : Fin (M.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        M.contractPrefix y (allZero N) k (Nat.le_of_succ_le hk) a c *
          M.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) false c b
    exact Finset.sum_congr rfl fun c _ ↦
      congrArg (· * M.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) false c b) (ih (Nat.le_of_succ_le hk) c)

/-- Applying an MPO `M` to `|0⟩^{⊗ N}` produces the exact statevector `M |0⟩^{⊗ N}`
(Algorithm 1 line 154, Section 2.3). -/
theorem MPO.applyToZero_toState {N : ℕ} (M : MPO N) :
    M.applyToZero.toState.ofLp = M.toMatrix *ᵥ (allZeroKet N).ofLp := by
  funext y
  simp only [MPS.toState_apply, MPS.amp, Matrix.mulVec, dotProduct, allZeroKet_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    MPO.toMatrix, Matrix.of_apply]
  exact MPO.applyToZero_contractPrefix M y N le_rfl
    ⟨0, by rw [M.left_boundary]; exact zero_lt_one⟩
    ⟨0, by rw [M.right_boundary]; exact zero_lt_one⟩

private theorem mpo_contractPrefix_congr {N : ℕ} (M : MPO N)
    {y₁ y₂ x₁ x₂ : Fin N → Bool} (k : ℕ) (hk : k ≤ N)
    (hy : ∀ j : Fin N, j.val < k → y₁ j = y₂ j)
    (hx : ∀ j : Fin N, j.val < k → x₁ j = x₂ j) :
    M.contractPrefix y₁ x₁ k hk = M.contractPrefix y₂ x₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [MPO.contractPrefix]
    rw [ih (Nat.le_of_succ_le hk) (fun j hj ↦ hy j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)),
      hy ⟨k, hk⟩ (Nat.lt_succ_self k), hx ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- Exact composition (product) of two MPOs via sitewise Kronecker product summed over the shared
physical index. -/
@[expose] def MPO.mul {N : ℕ} (M₁ M₂ : MPO N) : MPO N where
  bondDim := fun k ↦ M₁.bondDim k * M₂.bondDim k
  left_boundary := by rw [M₁.left_boundary, M₂.left_boundary, mul_one]
  right_boundary := by rw [M₁.right_boundary, M₂.right_boundary, mul_one]
  tensor := fun k y x ↦
    ∑ z : Bool,
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (M₁.tensor k y z ⊗ₖ M₂.tensor k z x)

/-- Product MPO bond dimensions are the products of the factor bond dimensions. -/
theorem MPO.mul_bondDim {N : ℕ} (M₁ M₂ : MPO N) (k : Fin (N + 1)) :
    (M₁.mul M₂).bondDim k = M₁.bondDim k * M₂.bondDim k := by rfl

private theorem sum_reindex_kronecker_apply {a₁ a₂ b₁ b₂ : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin a₁) (Fin b₁) ℂ) (B : ι → Matrix (Fin a₂) (Fin b₂) ℂ)
    (m : Fin (a₁ * a₂)) (j : Fin (b₁ * b₂)) :
    (∑ b : ι, Matrix.reindex finProdFinEquiv finProdFinEquiv (A b ⊗ₖ B b)) m j =
      ∑ b : ι, A b (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm j).1 *
        B b (finProdFinEquiv.symm m).2 (finProdFinEquiv.symm j).2 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

private theorem MPO.mul_contractPrefix {N : ℕ} (M₁ M₂ : MPO N) (y x : Fin N → Bool)
    (k : ℕ) (hk : k ≤ N)
    (i : Fin (M₁.bondDim ⟨0, Nat.zero_lt_succ N⟩ * M₂.bondDim ⟨0, Nat.zero_lt_succ N⟩))
    (j : Fin (M₁.bondDim ⟨k, Nat.lt_succ_of_le hk⟩ * M₂.bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (M₁.mul M₂).contractPrefix y x k hk i j =
      ∑ z : Fin k → Bool,
        M₁.contractPrefix y (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) k hk
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        M₂.contractPrefix (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) x k hk
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
  induction k with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext q
      exact q.elim0
    rw [huniq, Finset.sum_singleton]
    change (1 : Matrix (Fin (M₁.bondDim ⟨0, Nat.zero_lt_succ N⟩ *
        M₂.bondDim ⟨0, Nat.zero_lt_succ N⟩)) _ ℂ) i j =
      (1 : Matrix _ _ ℂ) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      (1 : Matrix _ _ ℂ) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    have hiff : i = j ↔ (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
        (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
    split_ifs <;> simp_all
  | succ k ih =>
    have hmul_lhs : (M₁.mul M₂).contractPrefix y x (k + 1) hk i j =
        ∑ m : Fin (M₁.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ *
            M₂.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
          (M₁.mul M₂).contractPrefix y x k (Nat.le_of_succ_le hk) i m *
            (∑ b : Bool,
              M₁.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) b (finProdFinEquiv.symm m).1
                (finProdFinEquiv.symm j).1 *
              M₂.tensor ⟨k, hk⟩ b (x ⟨k, hk⟩) (finProdFinEquiv.symm m).2
                (finProdFinEquiv.symm j).2) := by
      change ∑ m : Fin (M₁.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ *
          M₂.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        (M₁.mul M₂).contractPrefix y x k (Nat.le_of_succ_le hk) i m *
          (∑ b : Bool, Matrix.reindex finProdFinEquiv finProdFinEquiv
            (M₁.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) b ⊗ₖ M₂.tensor ⟨k, hk⟩ b (x ⟨k, hk⟩))) m j = _
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sum_reindex_kronecker_apply]
    rw [hmul_lhs]
    have hstep : ∀ m : Fin (M₁.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ *
        M₂.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        (M₁.mul M₂).contractPrefix y x k (Nat.le_of_succ_le hk) i m *
          (∑ b : Bool,
            M₁.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) b (finProdFinEquiv.symm m).1
              (finProdFinEquiv.symm j).1 *
            M₂.tensor ⟨k, hk⟩ b (x ⟨k, hk⟩) (finProdFinEquiv.symm m).2
              (finProdFinEquiv.symm j).2) =
        ∑ z : Fin k → Bool, ∑ b : Bool,
          (M₁.contractPrefix y (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) k
              (Nat.le_of_succ_le hk) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm m).1 *
            M₁.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) b (finProdFinEquiv.symm m).1
              (finProdFinEquiv.symm j).1) *
          (M₂.contractPrefix (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) x k
              (Nat.le_of_succ_le hk) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm m).2 *
            M₂.tensor ⟨k, hk⟩ b (x ⟨k, hk⟩) (finProdFinEquiv.symm m).2
              (finProdFinEquiv.symm j).2) := by
      intro m
      rw [ih (Nat.le_of_succ_le hk) m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hcomm : ∀ z : Fin k → Bool,
        ∑ m : Fin (M₁.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ *
            M₂.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
          ∑ b : Bool,
            (M₁.contractPrefix y (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) k
                (Nat.le_of_succ_le hk) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm m).1 *
              M₁.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) b (finProdFinEquiv.symm m).1
                (finProdFinEquiv.symm j).1) *
            (M₂.contractPrefix (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) x k
                (Nat.le_of_succ_le hk) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm m).2 *
              M₂.tensor ⟨k, hk⟩ b (x ⟨k, hk⟩) (finProdFinEquiv.symm m).2
                (finProdFinEquiv.symm j).2) =
        ∑ b : Bool,
          (M₁.contractPrefix y (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) k
              (Nat.le_of_succ_le hk) * M₁.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) b)
            (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
          (M₂.contractPrefix (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) x k
              (Nat.le_of_succ_le hk) * M₂.tensor ⟨k, hk⟩ b (x ⟨k, hk⟩))
            (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
      intro z
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Equiv.sum_comp finProdFinEquiv.symm (fun p ↦
        (M₁.contractPrefix y (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) k
            (Nat.le_of_succ_le hk) (finProdFinEquiv.symm i).1 p.1 *
          M₁.tensor ⟨k, hk⟩ (y ⟨k, hk⟩) b p.1 (finProdFinEquiv.symm j).1) *
        (M₂.contractPrefix (fun q ↦ if hq : q.val < k then z ⟨q.val, hq⟩ else false) x k
            (Nat.le_of_succ_le hk) (finProdFinEquiv.symm i).2 p.2 *
          M₂.tensor ⟨k, hk⟩ b (x ⟨k, hk⟩) p.2 (finProdFinEquiv.symm j).2))]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum]
      rfl
    simp_rw [hcomm]
    let e : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun f ↦ (fun q ↦ f q.castSucc, f ⟨k, Nat.lt_succ_self k⟩)
        invFun := fun p q ↦ if hq : q.val < k then p.1 ⟨q.val, hq⟩ else p.2
        left_inv := fun f ↦ by
          funext q
          by_cases hq : q.val < k
          · simp [hq]
          · have hq' : q.val < k + 1 := q.isLt
            have heq : q = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
            simp [heq]
        right_inv := fun ⟨g, b⟩ ↦ by
          ext q
          · simp [q.isLt]
          · simp }
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv e _ _ fun z ↦ ?_
    simp only [MPO.contractPrefix]
    have hM1 := mpo_contractPrefix_congr M₁ k (Nat.le_of_succ_le hk)
      (y₁ := y) (y₂ := y)
      (x₁ := fun q ↦ if hq : q.val < k + 1 then z ⟨q.val, hq⟩ else false)
      (x₂ := fun q ↦ if hq : q.val < k then (e z).1 ⟨q.val, hq⟩ else false)
      (fun _ _ ↦ rfl)
      (fun q hq ↦ by simp [hq, Nat.lt_succ_of_lt hq, e])
    have hM2 := mpo_contractPrefix_congr M₂ k (Nat.le_of_succ_le hk)
      (y₁ := fun q ↦ if hq : q.val < k + 1 then z ⟨q.val, hq⟩ else false)
      (y₂ := fun q ↦ if hq : q.val < k then (e z).1 ⟨q.val, hq⟩ else false)
      (x₁ := x) (x₂ := x)
      (fun q hq ↦ by simp [hq, Nat.lt_succ_of_lt hq, e]) (fun _ _ ↦ rfl)
    rw [hM1, hM2]
    simp [e]

/-- MPO multiplication realizes exact matrix multiplication of the represented operators. -/
theorem MPO.mul_toMatrix {N : ℕ} (M₁ M₂ : MPO N) :
    (M₁.mul M₂).toMatrix = M₁.toMatrix * M₂.toMatrix := by
  ext y x
  simp only [MPO.toMatrix, Matrix.of_apply, Matrix.mul_apply]
  let i0 : Fin (M₁.bondDim ⟨0, Nat.zero_lt_succ N⟩ * M₂.bondDim ⟨0, Nat.zero_lt_succ N⟩) :=
    ⟨0, by rw [M₁.left_boundary, M₂.left_boundary]; exact zero_lt_one⟩
  let j0 : Fin (M₁.bondDim ⟨N, Nat.lt_succ_self N⟩ * M₂.bondDim ⟨N, Nat.lt_succ_self N⟩) :=
    ⟨0, by rw [M₁.right_boundary, M₂.right_boundary]; exact zero_lt_one⟩
  have hmul := MPO.mul_contractPrefix M₁ M₂ y x N le_rfl i0 j0
  refine hmul.trans (Finset.sum_congr rfl fun z _ ↦ ?_)
  have hz : (fun q : Fin N ↦ if hq : q.val < N then z ⟨q.val, hq⟩ else false) = z := by
    funext q
    simp [q.isLt]
  rw [hz]
  have hL1 : (finProdFinEquiv.symm i0).1 = ⟨0, by rw [M₁.left_boundary]; exact zero_lt_one⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq (finProdFinEquiv.symm i0).1.isLt M₁.left_boundary))
  have hL2 : (finProdFinEquiv.symm i0).2 = ⟨0, by rw [M₂.left_boundary]; exact zero_lt_one⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq (finProdFinEquiv.symm i0).2.isLt M₂.left_boundary))
  have hR1 : (finProdFinEquiv.symm j0).1 = ⟨0, by rw [M₁.right_boundary]; exact zero_lt_one⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq (finProdFinEquiv.symm j0).1.isLt M₁.right_boundary))
  have hR2 : (finProdFinEquiv.symm j0).2 = ⟨0, by rw [M₂.right_boundary]; exact zero_lt_one⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq (finProdFinEquiv.symm j0).2.isLt M₂.right_boundary))
  rw [hL1, hL2, hR1, hR2]

/-! ### Bipartite Matricization, Cut Singular Values, and SVD Compression -/

/-- Canonical bipartition of `N` qubit bits across bond `i ∈ {0, ..., N - 2}` into the left block
`{0, ..., i}` of size `i + 1` and the right block `{i + 1, ..., N - 1}` of size `N - i - 1`. -/
@[expose] def cutBitEquiv {N : ℕ} (i : Fin (N - 1)) :
    (Fin N → Bool) ≃ (Fin (i.val + 1) → Bool) × (Fin (N - i.val - 1) → Bool) where
  toFun x :=
    (fun q ↦ x ⟨q.val, by omega⟩, fun q ↦ x ⟨i.val + 1 + q.val, by omega⟩)
  invFun p q :=
    if h : q.val ≤ i.val then p.1 ⟨q.val, by omega⟩
    else p.2 ⟨q.val - (i.val + 1), by omega⟩
  left_inv x := by
    funext q
    by_cases h : q.val ≤ i.val
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv p := by
    ext q
    · have h : q.val ≤ i.val := by omega
      simp [h]
    · have h : ¬(i.val + 1 + q.val ≤ i.val) := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

/-- Evaluation of the inverse bipartition equivalence `(cutBitEquiv i).symm` at qubit `q`. -/
theorem cutBitEquiv_symm_apply {N : ℕ} (i : Fin (N - 1))
    (p : (Fin (i.val + 1) → Bool) × (Fin (N - i.val - 1) → Bool)) (q : Fin N) :
    (cutBitEquiv i).symm p q =
      if h : q.val ≤ i.val then p.1 ⟨q.val, by omega⟩
      else p.2 ⟨q.val - (i.val + 1), by omega⟩ := by rfl

/-- Evaluation of `(cutBitEquiv i).symm` on the left block (`q ≤ i`). -/
theorem cutBitEquiv_symm_apply_le {N : ℕ} (i : Fin (N - 1))
    (p : (Fin (i.val + 1) → Bool) × (Fin (N - i.val - 1) → Bool))
    {q : Fin N} (hq : q.val ≤ i.val) :
    (cutBitEquiv i).symm p q = p.1 ⟨q.val, by omega⟩ := by
  simp only [cutBitEquiv_symm_apply, hq, ↓reduceDIte]

/-- Evaluation of `(cutBitEquiv i).symm` on the right block (`i < q`). -/
theorem cutBitEquiv_symm_apply_gt {N : ℕ} (i : Fin (N - 1))
    (p : (Fin (i.val + 1) → Bool) × (Fin (N - i.val - 1) → Bool))
    {q : Fin N} (hq : i.val < q.val) :
    (cutBitEquiv i).symm p q = p.2 ⟨q.val - (i.val + 1), by omega⟩ := by
  have hnot : ¬q.val ≤ i.val := by omega
  simp only [cutBitEquiv_symm_apply, hnot, ↓reduceDIte]

/-- Bipartite operator matricization of `A` across bond `i`, grouping left output/input indices
`(y_L, x_L)` as rows and right output/input indices `(y_R, x_R)` as columns. -/
@[expose] def bipartiteMatricize {N : ℕ} (i : Fin (N - 1))
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool))
      ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) ℂ :=
  Matrix.of fun pL pR ↦
    A ((cutBitEquiv i).symm (pL.1, pR.1)) ((cutBitEquiv i).symm (pL.2, pR.2))

/-- Matrix entry evaluation of `bipartiteMatricize`. -/
theorem bipartiteMatricize_apply {N : ℕ} (i : Fin (N - 1))
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (pL : (Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool))
    (pR : (Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) :
    bipartiteMatricize i A pL pR =
      A ((cutBitEquiv i).symm (pL.1, pR.1)) ((cutBitEquiv i).symm (pL.2, pR.2)) := by rfl

/-- Inverse of `bipartiteMatricize`: reconstruct an `N`-qubit operator from its cut-`i`
bipartite matricization. -/
@[expose] def bipartiteUnmatricize {N : ℕ} (i : Fin (N - 1))
    (B : Matrix ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool))
      ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y x ↦
    B ((cutBitEquiv i y).1, (cutBitEquiv i x).1) ((cutBitEquiv i y).2, (cutBitEquiv i x).2)

@[simp] theorem bipartiteUnmatricize_bipartiteMatricize {N : ℕ} (i : Fin (N - 1))
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    bipartiteUnmatricize i (bipartiteMatricize i A) = A := by
  ext y x
  simp [bipartiteUnmatricize, bipartiteMatricize]

@[simp] theorem bipartiteMatricize_bipartiteUnmatricize {N : ℕ} (i : Fin (N - 1))
    (B : Matrix ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool))
      ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) ℂ) :
    bipartiteMatricize i (bipartiteUnmatricize i B) = B := by
  ext pL pR
  simp [bipartiteUnmatricize, bipartiteMatricize]

/-- Unitary invariance of `LinearMap.singularValues`: pre- and post-composing a finite-dimensional
linear map `T` with linear isometric equivalences `U` and `V` preserves all singular values. -/
theorem singularValues_isometry_comp_isometry
    {E E' F F' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (U : F ≃ₗᵢ[ℂ] F') (T : E →ₗ[ℂ] F) (V : E' ≃ₗᵢ[ℂ] E) :
    (U.toLinearMap ∘ₗ T ∘ₗ V.toLinearMap).singularValues = T.singularValues := by
  let S : E' →ₗ[ℂ] F' := U.toLinearMap ∘ₗ T ∘ₗ V.toLinearMap
  have hdim : Module.finrank ℂ E' = Module.finrank ℂ E := V.toLinearEquiv.finrank_eq
  have hadj : S.adjoint ∘ₗ S =
      V.symm.toLinearEquiv.conj (T.adjoint ∘ₗ T) := by
    have hU : U.toLinearMap.adjoint ∘ₗ U.toLinearMap = LinearMap.id := by
      ext x
      apply ext_inner_left ℂ
      intro y
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.id_apply]
      exact U.inner_map_map y x
    have hV : V.toLinearMap.adjoint = V.symm.toLinearMap := by
      ext x
      apply ext_inner_left ℂ
      intro y
      rw [LinearMap.adjoint_inner_right]
      simpa using V.inner_map_map y (V.symm x)
    change (U.toLinearMap ∘ₗ (T ∘ₗ V.toLinearMap)).adjoint ∘ₗ
        (U.toLinearMap ∘ₗ (T ∘ₗ V.toLinearMap)) = _
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hV]
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.conj_apply]
    have hUx : U.toLinearMap.adjoint (U.toLinearMap (T (V.toLinearMap x))) = T (V.toLinearMap x) :=
      LinearMap.congr_fun hU (T (V.toLinearMap x))
    rw [hUx]
    rfl
  have hchar : (S.adjoint ∘ₗ S).charpoly = (T.adjoint ∘ₗ T).charpoly := by
    rw [hadj]
    exact V.symm.toLinearEquiv.charpoly_conj (T.adjoint ∘ₗ T)
  have heig :
      S.isSymmetric_adjoint_comp_self.eigenvalues hdim =
        T.isSymmetric_adjoint_comp_self.eigenvalues rfl :=
    (S.isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff hdim
      T.isSymmetric_adjoint_comp_self rfl).mpr hchar
  ext k
  by_cases hk : k < Module.finrank ℂ E
  · rw [S.singularValues_of_lt hdim hk, T.singularValues_of_lt rfl hk, heig]
  · have hge : Module.finrank ℂ E ≤ k := Nat.le_of_not_lt hk
    rw [S.singularValues_of_finrank_le (hdim ▸ hge), T.singularValues_of_finrank_le hge]

/-- The ordered singular values `σ_0 ≥ σ_1 ≥ ⋯ ≥ 0` of an `N`-qubit operator `A` across cut
`(i, i + 1)`, defined via Mathlib's `LinearMap.singularValues` on its bipartite matricization. -/
noncomputable def cutSingVal {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (i : Fin (N - 1)) : ℕ →₀ ℝ :=
  (bipartiteMatricize i A).toEuclideanLin.singularValues

/-- The exact operator Schmidt rank (minimum exact MPO bond dimension) of `A` across cut
`(i, i + 1)`. -/
noncomputable def opSchmidtRank {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (i : Fin (N - 1)) : ℕ :=
  (bipartiteMatricize i A).rank

/-- The `ε`-SVD bond dimension of `A` across cut `(i, i + 1)`: the number of positive singular
values strictly exceeding cutoff `ε` (Algorithm 1 lines 128, 137; Section 2.2.1). -/
noncomputable def epsBondDim {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (ε : ℝ) (i : Fin (N - 1)) : ℕ :=
  ((cutSingVal A i).support.filter fun k ↦ ε < cutSingVal A i k).card

/-- `cutSingVal A i` equals `LinearMap.singularValues` of the cut-`i` bipartite matricization. -/
theorem cutSingVal_eq_singularValues {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) :
    cutSingVal A i = (bipartiteMatricize i A).toEuclideanLin.singularValues := by rfl

/-- `opSchmidtRank A i` equals the matrix rank of the cut-`i` bipartite matricization. -/
theorem opSchmidtRank_eq_rank {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) :
    opSchmidtRank A i = (bipartiteMatricize i A).rank := by rfl

/-- Equal cut singular value spectra imply equal `ε`-cutoff bond dimensions. -/
theorem epsBondDim_eq_of_cutSingVal_eq {N : ℕ}
    {A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {i : Fin (N - 1)}
    (h : cutSingVal A i = cutSingVal B i) (ε : ℝ) :
    epsBondDim A ε i = epsBondDim B ε i := by
  simp only [epsBondDim, h]

/-- `opSchmidtRank A i` equals the range dimension of `(bipartiteMatricize i A).toEuclideanLin`. -/
theorem opSchmidtRank_eq_finrank_range {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) :
    opSchmidtRank A i =
      Module.finrank ℂ (LinearMap.range (bipartiteMatricize i A).toEuclideanLin) := by
  unfold opSchmidtRank Matrix.rank
  let eL := (EuclideanSpace.equiv
    ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) ℂ).toLinearEquiv
  let eR := (EuclideanSpace.equiv
    ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) ℂ).toLinearEquiv
  have hcomp : (bipartiteMatricize i A).toEuclideanLin =
      eL.symm.toLinearMap ∘ₗ (bipartiteMatricize i A).mulVecLin ∘ₗ eR.toLinearMap := by
    ext v j
    rfl
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]

/-- Support of `cutSingVal A i` is `Finset.range (opSchmidtRank A i)`. -/
theorem support_cutSingVal {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) :
    (cutSingVal A i).support = Finset.range (opSchmidtRank A i) := by
  rw [opSchmidtRank_eq_finrank_range]
  exact (bipartiteMatricize i A).toEuclideanLin.support_singularValues

/-- At cutoff `ε = 0`, the SVD bond dimension coincides with the exact operator Schmidt rank. -/
theorem epsBondDim_zero_eq_opSchmidtRank {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) :
    epsBondDim A 0 i = opSchmidtRank A i := by
  unfold epsBondDim
  have hfilt : ((cutSingVal A i).support.filter fun k ↦ 0 < cutSingVal A i k) =
      (cutSingVal A i).support := by
    ext k
    simp only [Finset.mem_filter, and_iff_left_iff_imp, Finsupp.mem_support_iff]
    intro hk
    exact lt_of_le_of_ne ((bipartiteMatricize i A).toEuclideanLin.singularValues_nonneg k) hk.symm
  rw [hfilt, support_cutSingVal, Finset.card_range]

/-- `epsBondDim` is antitone in the SVD cutoff `ε`. -/
theorem epsBondDim_antitone {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (i : Fin (N - 1)) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    epsBondDim A ε₂ i ≤ epsBondDim A ε₁ i := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, lt_of_le_of_lt h hk.2⟩

/-- Every `ε`-bond dimension is bounded above by the exact operator Schmidt rank. -/
theorem epsBondDim_le_opSchmidtRank {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (i : Fin (N - 1)) (ε : ℝ) :
    epsBondDim A ε i ≤ opSchmidtRank A i := by
  unfold epsBondDim
  calc
    ((cutSingVal A i).support.filter fun k ↦ ε < cutSingVal A i k).card
      ≤ (cutSingVal A i).support.card := Finset.card_filter_le _ _
    _ = opSchmidtRank A i := by rw [support_cutSingVal, Finset.card_range]

/-- Bipartite matricization preserves the Frobenius norm identically. -/
theorem frobenius_norm_bipartiteMatricize {N : ℕ} (i : Fin (N - 1))
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ‖bipartiteMatricize i A‖ = ‖A‖ := by
  have hsq : ‖bipartiteMatricize i A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
    have hnonneg1 : 0 ≤ ∑ r, ∑ c, ‖bipartiteMatricize i A r c‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hnonneg2 : 0 ≤ ∑ y, ∑ x, ‖A y x‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg1, ← Real.rpow_natCast,
      ← Real.rpow_mul hnonneg2]
    norm_num
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : (((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) ×
        ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool))) ≃
        ((Fin N → Bool) × (Fin N → Bool)) :=
      { toFun := fun p ↦
          ((cutBitEquiv i).symm (p.1.1, p.2.1), (cutBitEquiv i).symm (p.1.2, p.2.2))
        invFun := fun q ↦
          (((cutBitEquiv i q.1).1, (cutBitEquiv i q.2).1),
           ((cutBitEquiv i q.1).2, (cutBitEquiv i q.2).2))
        left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ by simp
        right_inv := fun ⟨y, x⟩ ↦ by simp }
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    simp [bipartiteMatricize, e]
  nlinarith [norm_nonneg (bipartiteMatricize i A), norm_nonneg A]

private theorem sum_norm_apply_orthonormalBasis_eq_adjoint {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [Fintype ι] (T : E →ₗ[ℂ] F) (b : OrthonormalBasis ι ℂ E) :
    ∑ a, ‖T (b a)‖ ^ 2 = ∑ g, ‖T.adjoint (stdOrthonormalBasis ℂ F g)‖ ^ 2 := by
  let f := stdOrthonormalBasis ℂ F
  calc
    ∑ a, ‖T (b a)‖ ^ 2 = ∑ a, ∑ g, ‖inner ℂ (f g) (T (b a))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simpa [OrthonormalBasis.repr_apply_apply] using (f.sum_sq_norm_inner_right (T (b a))).symm
    _ = ∑ g, ∑ a, ‖inner ℂ (b a) (T.adjoint (f g))‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← LinearMap.adjoint_inner_left, norm_inner_symm]
    _ = ∑ g, ‖T.adjoint (f g)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      exact b.sum_sq_norm_inner_right (T.adjoint (f g))

private theorem sum_norm_apply_orthonormalBasis_sq {E F ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [Fintype ι] [Fintype κ]
    (T : E →ₗ[ℂ] F) (b₁ : OrthonormalBasis ι ℂ E) (b₂ : OrthonormalBasis κ ℂ E) :
    ∑ i, ‖T (b₁ i)‖ ^ 2 = ∑ k, ‖T (b₂ k)‖ ^ 2 := by
  rw [sum_norm_apply_orthonormalBasis_eq_adjoint T b₁,
    sum_norm_apply_orthonormalBasis_eq_adjoint T b₂]

private theorem frobenius_norm_sq_eq_sum_orthonormalBasis {ι κ γ : Type*}
    [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (b : OrthonormalBasis γ ℂ (EuclideanSpace ℂ κ)) :
    ‖M‖ ^ 2 = ∑ k, ‖M.toEuclideanLin (b k)‖ ^ 2 := by
  let e := EuclideanSpace.basisFun κ ℂ
  rw [← sum_norm_apply_orthonormalBasis_sq M.toEuclideanLin e b]
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ r, ∑ c, ‖M r c‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcol : (M.toEuclideanLin (e c)).ofLp r = M r c := by
    change (M *ᵥ (e c).ofLp) r = M r c
    simp [e, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  rw [hcol]

/-- Rank-`r` truncated linear map of `T`, projecting onto the top `r` right singular vectors
from the eigenbasis of `T† ∘ₗ T`. -/
noncomputable def linearTruncSVD {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (T : E →ₗ[ℂ] F) (r : ℕ) : E →ₗ[ℂ] F :=
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  ∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℂ E) ↦ k.val < r),
    (LinearMap.toSpanSingleton ℂ F (T (b k))).comp (innerSL ℂ (b k)).toLinearMap

/-- Action of `linearTruncSVD T r` on the right singular eigenbasis vectors. -/
theorem linearTruncSVD_apply_basis {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (T : E →ₗ[ℂ] F) (r : ℕ) (j : Fin (Module.finrank ℂ E)) :
    linearTruncSVD T r (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j) =
      if j.val < r then T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j) else 0 := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  unfold linearTruncSVD
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, LinearMap.toSpanSingleton_apply]
  have horth : ∀ k : Fin (Module.finrank ℂ E), inner ℂ (b k) (b j) = if k = j then 1 else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp [b.orthonormal.1]
    · simp [hkj, b.orthonormal.2 hkj]
  simp only [b] at horth
  simp only [horth, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- `linearTruncSVD T r` has range dimension at most `r`. -/
theorem finrank_range_linearTruncSVD_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (T : E →ₗ[ℂ] F) (r : ℕ) :
    Module.finrank ℂ (LinearMap.range (linearTruncSVD T r)) ≤ r := by
  classical
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  let S : Finset (Fin (Module.finrank ℂ E)) :=
    Finset.univ.filter fun k ↦ k.val < r
  have hsub : LinearMap.range (linearTruncSVD T r) ≤
      Submodule.span ℂ ((fun k ↦ T (b k)) '' (S : Set (Fin (Module.finrank ℂ E)))) := by
    rintro _ ⟨v, rfl⟩
    unfold linearTruncSVD
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, LinearMap.toSpanSingleton_apply]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨k, hk, rfl⟩
  have hcard : S.card ≤ r := by
    have hinj : ∀ a ∈ S, ∀ b ∈ S, a.val = b.val → a = b := fun _ _ _ _ h ↦ Fin.ext h
    have hmap : (S.image Fin.val) ⊆ Finset.range r := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hk
      exact Finset.mem_range.mpr hk
    calc
      S.card = (S.image Fin.val).card := (Finset.card_image_of_injOn fun a ha b hb h ↦
        hinj a ha b hb h).symm
      _ ≤ (Finset.range r).card := Finset.card_le_card hmap
      _ = r := Finset.card_range r
  calc
    Module.finrank ℂ (LinearMap.range (linearTruncSVD T r))
      ≤ Module.finrank ℂ (Submodule.span ℂ ((fun k ↦ T (b k)) '' (S : Set _))) :=
        Submodule.finrank_mono hsub
    _ ≤ ((S.image fun k ↦ T (b k)).card) := by
        rw [← Finset.coe_image]
        simpa [Finset.toFinset_coe] using
          (finrank_span_le_card (R := ℂ) ((S.image fun k ↦ T (b k)) : Set F))
    _ ≤ S.card := Finset.card_image_le
    _ ≤ r := hcard

/-- Cut-`i` rank-`r` truncated SVD of an `N`-qubit operator `A`. -/
noncomputable def cutTruncate {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (i : Fin (N - 1)) (r : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  bipartiteUnmatricize i
    (LinearMap.toMatrix (EuclideanSpace.basisFun _ ℂ).toBasis
      (EuclideanSpace.basisFun _ ℂ).toBasis
      (linearTruncSVD (bipartiteMatricize i A).toEuclideanLin r))

/-- Cut-`i` `ε`-cutoff SVD compression of `A`: discards all singular values `≤ ε`
(Algorithm 1 lines 128, 137; Section 2.2.1). -/
noncomputable def cutCompressEps {N : ℕ} (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (i : Fin (N - 1)) (ε : ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  cutTruncate A i (epsBondDim A ε i)

private theorem toEuclideanLin_bipartiteMatricize_cutTruncate {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) (r : ℕ) :
    (bipartiteMatricize i (cutTruncate A i r)).toEuclideanLin =
      linearTruncSVD (bipartiteMatricize i A).toEuclideanLin r := by
  rw [cutTruncate, bipartiteMatricize_bipartiteUnmatricize]
  let bL := (EuclideanSpace.basisFun
    ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool)) ℂ).toBasis
  let bR := (EuclideanSpace.basisFun
    ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) ℂ).toBasis
  apply bR.ext
  intro c
  ext row
  have h1 : ((LinearMap.toMatrix bR bL
      (linearTruncSVD (bipartiteMatricize i A).toEuclideanLin r)).toEuclideanLin (bR c)).ofLp row =
      (LinearMap.toMatrix bR bL
        (linearTruncSVD (bipartiteMatricize i A).toEuclideanLin r)) row c := by
    change ((LinearMap.toMatrix bR bL
        (linearTruncSVD (bipartiteMatricize i A).toEuclideanLin r)) *ᵥ (bR c).ofLp) row = _
    simp [bR, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  have h2 : (LinearMap.toMatrix bR bL
      (linearTruncSVD (bipartiteMatricize i A).toEuclideanLin r)) row c =
      (linearTruncSVD (bipartiteMatricize i A).toEuclideanLin r (bR c)).ofLp row := by
    rw [LinearMap.toMatrix_apply]
    simp [bL, EuclideanSpace.basisFun_repr]
  exact h1.trans h2

/-- Rank-`r` cut-`i` SVD truncation has operator Schmidt rank at most `r`. -/
theorem opSchmidtRank_cutTruncate_le {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) (r : ℕ) :
    opSchmidtRank (cutTruncate A i r) i ≤ r := by
  rw [opSchmidtRank_eq_finrank_range, toEuclideanLin_bipartiteMatricize_cutTruncate]
  exact finrank_range_linearTruncSVD_le _ r

/-- `ε`-cutoff SVD compression at cut `i` achieves operator Schmidt rank at most `epsBondDim`. -/
theorem opSchmidtRank_cutCompressEps_le {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) (ε : ℝ) :
    opSchmidtRank (cutCompressEps A i ε) i ≤ epsBondDim A ε i :=
  opSchmidtRank_cutTruncate_le A i (epsBondDim A ε i)

private theorem bipartiteMatricize_sub {N : ℕ} (i : Fin (N - 1))
    (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    bipartiteMatricize i (A - B) = bipartiteMatricize i A - bipartiteMatricize i B := by
  ext pL pR
  simp [bipartiteMatricize]

/-- Exact squared Frobenius approximation error of rank-`r` cut-`i` SVD truncation equals the sum
of squared discarded singular values `σ_k^2` for `r ≤ k < opSchmidtRank A i`. -/
theorem frobenius_norm_sub_cutTruncate_sq {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) (r : ℕ) :
    ‖A - cutTruncate A i r‖ ^ 2 =
      ∑ k ∈ Finset.Ico r (opSchmidtRank A i), cutSingVal A i k ^ 2 := by
  let M := bipartiteMatricize i A
  let T := M.toEuclideanLin
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  rw [← frobenius_norm_bipartiteMatricize i (A - cutTruncate A i r), bipartiteMatricize_sub,
    frobenius_norm_sq_eq_sum_orthonormalBasis _ b]
  have hsub : (M - bipartiteMatricize i (cutTruncate A i r)).toEuclideanLin =
      T - linearTruncSVD T r := by
    rw [map_sub, toEuclideanLin_bipartiteMatricize_cutTruncate]
  have hbasis : ∀ k, linearTruncSVD T r (b k) = if k.val < r then T (b k) else 0 :=
    linearTruncSVD_apply_basis T r
  change ∑ k, ‖(M - bipartiteMatricize i (cutTruncate A i r)).toEuclideanLin (b k)‖ ^ 2 = _
  simp_rw [hsub, LinearMap.sub_apply, hbasis]
  have hterm : ∀ k : Fin (Module.finrank ℂ _),
      ‖T (b k) - if k.val < r then T (b k) else 0‖ ^ 2 =
        if r ≤ k.val then cutSingVal A i k.val ^ 2 else 0 := by
    intro k
    by_cases hkr : k.val < r
    · have hnot : ¬r ≤ k.val := Nat.not_le_of_lt hkr
      simp [hkr, hnot]
    · have hle : r ≤ k.val := Nat.le_of_not_lt hkr
      simp only [hkr, ↓reduceIte, sub_zero, hle]
      have hsq : ‖T (b k)‖ ^ 2 = (T.singularValues k.val) ^ 2 := by
        have hinner : inner ℂ (T (b k)) (T (b k)) =
            (T.isSymmetric_adjoint_comp_self.eigenvalues rfl k : ℂ) := by
          rw [← LinearMap.adjoint_inner_right]
          have heig := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl k
          change inner ℂ (b k) ((T.adjoint ∘ₗ T) (b k)) = _
          rw [heig, inner_smul_right]
          have hnorm1 : inner ℂ (b k) (b k) = 1 := by
            rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
            norm_num
          rw [hnorm1, mul_one]
          rfl
        have hre := congrArg RCLike.re hinner
        rw [inner_self_eq_norm_sq] at hre
        simpa [T.sq_singularValues_fin rfl k] using hre
      exact hsq
  simp_rw [hterm]
  let d := Module.finrank ℂ (EuclideanSpace ℂ
    ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)))
  have hrank_le : opSchmidtRank A i ≤ d := by
    rw [opSchmidtRank_eq_finrank_range]
    exact LinearMap.finrank_range_le T
  rw [← Finset.sum_filter]
  have hsum_eq :
      ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ r ≤ k.val),
        cutSingVal A i k.val ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ r ≤ k.val ∧ k.val < opSchmidtRank A i),
        cutSingVal A i k.val ^ 2 := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.1
    · intro k hk hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hnot
      have hle : opSchmidtRank A i ≤ k.val := by
        by_contra hlt
        exact hnot ⟨hk, Nat.lt_of_not_le hlt⟩
      have h0 : cutSingVal A i k.val = 0 := by
        rw [cutSingVal, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← opSchmidtRank_eq_finrank_range]
        exact hle
      simp [h0]
  change ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ r ≤ k.val), cutSingVal A i k.val ^ 2 = _
  rw [hsum_eq]
  refine Finset.sum_nbij Fin.val ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_Ico.mpr hk
  · intro a _ b _ h
    exact Fin.ext h
  · intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hrn, hnr⟩
    exact ⟨⟨n, lt_of_lt_of_le hnr hrank_le⟩, by simp [hrn, hnr], rfl⟩
  · intro _ _
    rfl

/-- Exact squared Frobenius error of `ε`-cutoff SVD compression equals the sum of squared
discarded positive singular values `≤ ε` (Section 2.2.1, Section 3.2). -/
theorem frobenius_norm_sub_cutCompressEps_sq {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) (ε : ℝ) :
    ‖A - cutCompressEps A i ε‖ ^ 2 =
      ∑ k ∈ (cutSingVal A i).support.filter (fun k ↦ cutSingVal A i k ≤ ε),
        cutSingVal A i k ^ 2 := by
  rw [cutCompressEps, frobenius_norm_sub_cutTruncate_sq]
  congr 1
  ext k
  simp only [Finset.mem_Ico, Finset.mem_filter, support_cutSingVal, Finset.mem_range]
  have hanti : Antitone (cutSingVal A i) :=
    (bipartiteMatricize i A).toEuclideanLin.singularValues_antitone
  constructor
  · rintro ⟨hle, hlt⟩
    refine ⟨hlt, ?_⟩
    by_contra hgt
    push Not at hgt
    have hsub : Finset.range (k + 1) ⊆
        (cutSingVal A i).support.filter (fun j ↦ ε < cutSingVal A i j) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjlt : j < opSchmidtRank A i := lt_of_le_of_lt hjk hlt
      simp only [Finset.mem_filter, support_cutSingVal, Finset.mem_range]
      exact ⟨hjlt, lt_of_lt_of_le hgt (hanti hjk)⟩
    have hcard : k + 1 ≤ epsBondDim A ε i := by
      simpa [epsBondDim, Finset.card_range] using Finset.card_le_card hsub
    omega
  · rintro ⟨hlt, hkε⟩
    refine ⟨?_, hlt⟩
    have hsub : ((cutSingVal A i).support.filter fun j ↦ ε < cutSingVal A i j) ⊆
        Finset.range k := by
      intro j hj
      simp only [Finset.mem_filter] at hj
      refine Finset.mem_range.mpr ?_
      by_contra hge
      push Not at hge
      have := hanti hge
      linarith [hj.2, hkε]
    simpa [epsBondDim, Finset.card_range] using Finset.card_le_card hsub

/-- At cutoff `ε = 0`, cut-`i` SVD compression is exact (`cutCompressEps A i 0 = A`). -/
theorem cutCompressEps_zero {N : ℕ}
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) :
    cutCompressEps A i 0 = A := by
  have hsq : ‖A - cutCompressEps A i 0‖ ^ 2 = 0 := by
    rw [frobenius_norm_sub_cutCompressEps_sq A i 0]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter] at hk
    have h0 : cutSingVal A i k = 0 :=
      le_antisymm hk.2 ((bipartiteMatricize i A).toEuclideanLin.singularValues_nonneg k)
    simp [h0]
  have hnorm : ‖A - cutCompressEps A i 0‖ = 0 := by
    nlinarith [norm_nonneg (A - cutCompressEps A i 0)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-! ### MPO Bond Dimension Lower Bound -/

private def mpoSuffix {N : ℕ} (M : MPO N) (y x : Fin N → Bool) :
    (d k : ℕ) → (hk : k + d = N) →
      Matrix (Fin (M.bondDim ⟨k, by omega⟩))
        (Fin (M.bondDim ⟨N, Nat.lt_succ_self N⟩)) ℂ
  | 0, k, hk => by
    have hkN : k = N := by omega
    subst hkN
    exact 1
  | d + 1, k, hk =>
    M.tensor ⟨k, by omega⟩ (y ⟨k, by omega⟩) (x ⟨k, by omega⟩) *
      mpoSuffix M y x d (k + 1) (by omega)

private theorem mpo_contractPrefix_mul_suffix {N : ℕ} (M : MPO N) (y x : Fin N → Bool)
    (d k : ℕ) (hk : k + d = N) :
    M.contractPrefix y x k (by omega) * mpoSuffix M y x d k hk =
      M.contractPrefix y x N le_rfl := by
  induction d generalizing k with
  | zero =>
    have hkN : k = N := by omega
    subst hkN
    simp only [mpoSuffix]
    exact Matrix.mul_one _
  | succ d ih =>
    simp only [mpoSuffix, ← Matrix.mul_assoc]
    exact ih (k + 1) (by omega)

private theorem mpoSuffix_congr {N : ℕ} (M : MPO N)
    {y₁ y₂ x₁ x₂ : Fin N → Bool} (d k : ℕ) (hk : k + d = N)
    (hy : ∀ j : Fin N, k ≤ j.val → y₁ j = y₂ j)
    (hx : ∀ j : Fin N, k ≤ j.val → x₁ j = x₂ j) :
    mpoSuffix M y₁ x₁ d k hk = mpoSuffix M y₂ x₂ d k hk := by
  induction d generalizing k with
  | zero =>
    have hkN : k = N := by omega
    subst hkN
    rfl
  | succ d ih =>
    simp only [mpoSuffix]
    rw [hy ⟨k, by omega⟩ le_rfl, hx ⟨k, by omega⟩ le_rfl,
      ih (k + 1) (by omega) (fun j hj ↦ hy j (by omega)) (fun j hj ↦ hx j (by omega))]

/-- Fundamental MPO bond-dimension lower bound: at every cut `i`, the exact operator Schmidt rank
of `M.toMatrix` is bounded above by the bond dimension `M.bondDim (i + 1)`. -/
theorem opSchmidtRank_le_mpo_bondDim {N : ℕ} (M : MPO N) (i : Fin (N - 1)) :
    opSchmidtRank M.toMatrix i ≤ M.bondDim ⟨i.val + 1, by omega⟩ := by
  let L : Matrix ((Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool))
      (Fin (M.bondDim ⟨i.val + 1, by omega⟩)) ℂ :=
    Matrix.of fun pL α ↦
      M.contractPrefix ((cutBitEquiv i).symm (pL.1, fun _ ↦ false))
        ((cutBitEquiv i).symm (pL.2, fun _ ↦ false)) (i.val + 1) (by omega)
        ⟨0, by rw [M.left_boundary]; exact zero_lt_one⟩ α
  let R : Matrix (Fin (M.bondDim ⟨i.val + 1, by omega⟩))
      ((Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool)) ℂ :=
    Matrix.of fun α pR ↦
      mpoSuffix M ((cutBitEquiv i).symm (fun _ ↦ false, pR.1))
        ((cutBitEquiv i).symm (fun _ ↦ false, pR.2)) (N - (i.val + 1)) (i.val + 1) (by omega)
        α ⟨0, by rw [M.right_boundary]; exact zero_lt_one⟩
  have hfac : bipartiteMatricize i M.toMatrix = L * R := by
    ext pL pR
    simp only [bipartiteMatricize, MPO.toMatrix, Matrix.of_apply, Matrix.mul_apply, L, R]
    rw [← mpo_contractPrefix_mul_suffix M ((cutBitEquiv i).symm (pL.1, pR.1))
      ((cutBitEquiv i).symm (pL.2, pR.2)) (N - (i.val + 1)) (i.val + 1) (by omega)]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hpre := mpo_contractPrefix_congr M (i.val + 1) (by omega)
      (y₁ := (cutBitEquiv i).symm (pL.1, pR.1))
      (y₂ := (cutBitEquiv i).symm (pL.1, fun _ ↦ false))
      (x₁ := (cutBitEquiv i).symm (pL.2, pR.2))
      (x₂ := (cutBitEquiv i).symm (pL.2, fun _ ↦ false))
      (fun j hj ↦ by simp [cutBitEquiv, show j.val ≤ i.val by omega])
      (fun j hj ↦ by simp [cutBitEquiv, show j.val ≤ i.val by omega])
    have hsuf := mpoSuffix_congr M (N - (i.val + 1)) (i.val + 1) (by omega)
      (y₁ := (cutBitEquiv i).symm (pL.1, pR.1))
      (y₂ := (cutBitEquiv i).symm (fun _ ↦ false, pR.1))
      (x₁ := (cutBitEquiv i).symm (pL.2, pR.2))
      (x₂ := (cutBitEquiv i).symm (fun _ ↦ false, pR.2))
      (fun j hj ↦ by simp [cutBitEquiv, show ¬j.val ≤ i.val by omega])
      (fun j hj ↦ by simp [cutBitEquiv, show ¬j.val ≤ i.val by omega])
    rw [hpre, hsuf]
  unfold opSchmidtRank
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_card_width L)

end Papers.arxiv_2604_21908
