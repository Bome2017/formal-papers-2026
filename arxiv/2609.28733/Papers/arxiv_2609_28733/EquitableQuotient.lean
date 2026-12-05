module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margherita Bertè, Thierry Njougouo, Paolo
   Sarti, Tommaso Gili, "Conditional preservation of chimera states under equitable network
   coarse-graining", arXiv:2609.28733 (v1), https://arxiv.org/abs/2609.28733v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equitable Partitions, Quotient Adjacency, and Exact Cluster-Synchronous Dynamics

This module formalizes the general equitable-partition quotient framework and exact dynamical
reduction on the cluster-synchronous subspace from `arXiv:2609.28733v1`:

1. **Partition indicator and quotient adjacency**: For a partition `π : V → K`, we define the
   indicator matrix `P` (`indicatorMatrix`), cell cardinalities `cellCard`, the quotient
   adjacency matrix `quotientAdj π A = (Pᵀ * P)⁻¹ * Pᵀ * A * P`, and prove that `Pᵀ * P` is
   diagonal and invertible for surjective partitions, that `quotientAdj π A` recovers the
   cell-averaged inter-cluster degree `w_{αβ}`, and that `Matrix.IsEquitablePartition π M A` is
   equivalent to the intertwining relation `A * P = P * M`.
2. **Spectral lifting**: Every eigenpair `(μ, u)` of the quotient matrix `M` lifts to an eigenpair
   `(μ, P *ᵥ u)` of the full adjacency matrix `A` (with `P *ᵥ u ≠ 0` when `u ≠ 0` and `π` is
   surjective), and for `k`-regular graphs (`k ≠ 0`) the degree-normalized diffusive operator
   `L_diff = k⁻¹ • A - 1` maps `P *ᵥ u` to `(μ / k - 1) • (P *ᵥ u)`.
3. **Cluster-synchronous subspace and ODE reduction**: We define the cluster-synchronous subspace
   `clusterSyncSubspace π` (`Δ_π`) and state lifting `liftState π`, and prove exact invariance
   and bidirectional ODE trajectory equivalence between full-network and quotient dynamics for
   both nonlocally coupled FitzHugh–Nagumo (FHN) oscillators and Stuart–Landau (SL) oscillators.
4. **Approximate equitability defect**: We define the Frobenius-norm structural equitability
   defect `equitabilityDefect π A` (`ε_π = ‖A P - P A^π‖_F / ‖A P‖_F`) and prove that it
   vanishes if and only if `π` is an exact equitable partition (whenever `A P ≠ 0`).

## Main declarations

- `Papers.arxiv_2609_28733.cellCard`: Cardinality `|C_α|` of cluster `α`.
- `Papers.arxiv_2609_28733.indicatorMatrix`: Binary partition indicator matrix `P`.
- `Papers.arxiv_2609_28733.quotientAdj`: Quotient adjacency matrix `(Pᵀ * P)⁻¹ * Pᵀ * A * P`.
- `Papers.arxiv_2609_28733.isEquitablePartition_iff_mul_indicator`: Equivalence between
  `Matrix.IsEquitablePartition π M A` and `A * indicatorMatrix π = indicatorMatrix π * M`.
- `Papers.arxiv_2609_28733.diffusiveOperator`: Normalized diffusive coupling `k⁻¹ • A - 1`.
- `Papers.arxiv_2609_28733.clusterSyncSubspace`: Cluster-synchronous subspace `Δ_π`.
- `Papers.arxiv_2609_28733.fhnVectorField`: Coupled FitzHugh–Nagumo vector field.
- `Papers.arxiv_2609_28733.fhn_hasDerivAt_liftState_iff`: Exact FHN ODE trajectory reduction on
  `Δ_π`.
- `Papers.arxiv_2609_28733.slVectorField`: Coupled Stuart–Landau vector field.
- `Papers.arxiv_2609_28733.sl_hasDerivAt_liftState_iff`: Exact Stuart–Landau ODE trajectory
  reduction on `Δ_π`.
- `Papers.arxiv_2609_28733.equitabilityDefect`: Structural equitability defect `ε_π`.

## Source correspondence

- `Arxiv_main_with_supplement.tex`, Eqs. (`eq:EP`), (`eq:interdegree`), (`eq:qw`), (`eq:Api`),
  and cluster-synchronous subspace `Δ_π` (lines 130–181).
- `Arxiv_main_with_supplement.tex`, Eq. (`eq::fhn`) (lines 80–126) and spectral resolution
  discussion (lines 286–295).
- `Arxiv_main_with_supplement.tex`, Supplemental Material `app:spectral-details` (lines 316–321),
  `sec:sl-fronts` Eq. (`eq::sl`) (lines 416–445), and `app:approximate-ep`
  Eqs. (`eq:projected-Arho`), (`eq:equitability-defect`) (lines 684–695).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28733

open scoped BigOperators Matrix

section PartitionIndicator

/-- The cluster (cell) `C_α = π⁻¹({α})` associated with quotient index `α`. -/
def clusterFinset {V K : Type*} [Fintype V] [DecidableEq K] (π : V → K) (α : K) : Finset V :=
  Finset.univ.filter fun i ↦ π i = α

theorem clusterFinset_def {V K : Type*} [Fintype V] [DecidableEq K] (π : V → K) (α : K) :
    clusterFinset π α = Finset.univ.filter fun i ↦ π i = α := by
  unfold clusterFinset
  rfl

@[simp]
theorem mem_clusterFinset {V K : Type*} [Fintype V] [DecidableEq K] {π : V → K} {α : K} {i : V} :
    i ∈ clusterFinset π α ↔ π i = α := by
  unfold clusterFinset
  simp

/-- The cardinality `|C_α|` of cluster `α` under partition `π`. -/
def cellCard {V K : Type*} [Fintype V] [DecidableEq K] (π : V → K) (α : K) : ℕ :=
  (clusterFinset π α).card

theorem cellCard_eq_card_clusterFinset {V K : Type*} [Fintype V] [DecidableEq K]
    (π : V → K) (α : K) :
    cellCard π α = (clusterFinset π α).card := by
  unfold cellCard
  rfl

theorem cellCard_def {V K : Type*} [Fintype V] [DecidableEq K] (π : V → K) (α : K) :
    cellCard π α = (Finset.univ.filter fun i ↦ π i = α).card := by
  unfold cellCard clusterFinset
  rfl

/-- Every cluster of a surjective partition has strictly positive cardinality. -/
theorem cellCard_pos_of_surjective {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) (α : K) :
    0 < cellCard π α := by
  obtain ⟨i, rfl⟩ := hπ α
  unfold cellCard
  exact Finset.card_pos.mpr ⟨i, mem_clusterFinset.mpr rfl⟩

/-- Every cluster of a surjective partition has nonzero real cardinality. -/
theorem cellCard_ne_zero_of_surjective {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) (α : K) :
    (cellCard π α : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (cellCard_pos_of_surjective hπ α).ne'

/-- The binary partition indicator matrix `P ∈ {0,1}^{V × K}` with `P_{iα} = 1` iff `π i = α`. -/
def indicatorMatrix {V K : Type*} [DecidableEq K] (π : V → K)
    (R : Type*) [Zero R] [One R] : Matrix V K R :=
  Matrix.of fun i α ↦ if π i = α then 1 else 0

theorem indicatorMatrix_def {V K : Type*} [DecidableEq K] (π : V → K)
    (R : Type*) [Zero R] [One R] :
    indicatorMatrix π R = Matrix.of fun i α ↦ if π i = α then 1 else 0 := by
  unfold indicatorMatrix
  rfl

@[simp]
theorem indicatorMatrix_apply {V K : Type*} [DecidableEq K] (π : V → K)
    (R : Type*) [Zero R] [One R] (i : V) (α : K) :
    indicatorMatrix π R i α = if π i = α then 1 else 0 := by
  unfold indicatorMatrix
  rfl

/-- Multiplying the indicator matrix `P` on the right by a quotient vector `v` lifts `v` to
`v ∘ π` on full-network nodes. -/
@[simp]
theorem indicatorMatrix_mulVec {V K R : Type*} [Fintype K] [DecidableEq K] [NonAssocSemiring R]
    (π : V → K) (v : K → R) :
    indicatorMatrix π R *ᵥ v = v ∘ π := by
  ext i
  simp [Matrix.mulVec, dotProduct, indicatorMatrix_apply]

/-- Multiplying a full-network matrix `A` by the indicator matrix `P` sums entries of `A`
across each cluster `C_β`. -/
theorem mul_indicatorMatrix_apply {V K R : Type*} [Fintype V] [DecidableEq K] [NonAssocSemiring R]
    (A : Matrix V V R) (π : V → K) (i : V) (β : K) :
    (A * indicatorMatrix π R) i β = ∑ j ∈ clusterFinset π β, A i j := by
  simp [Matrix.mul_apply, indicatorMatrix_apply, clusterFinset, Finset.sum_filter]

/-- Multiplying the indicator matrix `P` on the right by a quotient matrix `M` evaluates
`M (π i) β`. -/
@[simp]
theorem indicatorMatrix_mul_apply {V K R : Type*} [Fintype K] [DecidableEq K] [NonAssocSemiring R]
    (π : V → K) (M : Matrix K K R) (i : V) (β : K) :
    (indicatorMatrix π R * M) i β = M (π i) β := by
  simp [Matrix.mul_apply, indicatorMatrix_apply]

/-- The Gram matrix `Pᵀ * P` is diagonal with entries equal to the cluster cardinalities `|C_α|`.
-/
theorem transpose_indicatorMatrix_mul_self {V K R : Type*} [Fintype V] [DecidableEq K]
    [NonAssocSemiring R] (π : V → K) :
    (indicatorMatrix π R)ᵀ * indicatorMatrix π R =
      Matrix.diagonal (fun α ↦ (cellCard π α : R)) := by
  ext α β
  by_cases hαβ : α = β
  · subst hαβ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, indicatorMatrix_apply,
      Matrix.diagonal_apply_eq, cellCard_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, indicatorMatrix_apply,
      Matrix.diagonal_apply_ne _ hαβ]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h1 h2
    · exact False.elim (hαβ (h1.symm.trans h2))
    · simp
    · simp
    · simp

/-- For a surjective partition, `Pᵀ * P` is invertible over `ℝ` with inverse
`diag(|C_α|⁻¹)`. -/
theorem inv_transpose_indicatorMatrix_mul_self {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] {π : V → K} (hπ : Function.Surjective π) :
    ((indicatorMatrix π ℝ)ᵀ * indicatorMatrix π ℝ)⁻¹ =
      Matrix.diagonal (fun α ↦ ((cellCard π α : ℝ))⁻¹) := by
  rw [transpose_indicatorMatrix_mul_self]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext α β
  by_cases hαβ : α = β
  · subst hαβ
    simp [mul_inv_cancel₀ (cellCard_ne_zero_of_surjective hπ α)]
  · simp [hαβ]

/-- The quotient adjacency matrix `A^π = (Pᵀ P)⁻¹ Pᵀ A P` defined in Eq. (`eq:Api`). -/
noncomputable def quotientAdj {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) : Matrix K K ℝ :=
  ((indicatorMatrix π ℝ)ᵀ * indicatorMatrix π ℝ)⁻¹ *
    (indicatorMatrix π ℝ)ᵀ * A * indicatorMatrix π ℝ

theorem quotientAdj_def {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) :
    quotientAdj π A =
      ((indicatorMatrix π ℝ)ᵀ * indicatorMatrix π ℝ)⁻¹ *
        (indicatorMatrix π ℝ)ᵀ * A * indicatorMatrix π ℝ := by
  unfold quotientAdj
  rfl

/-- Entrywise formula for the quotient adjacency matrix: for a surjective partition `π`,
`(A^π)_{αβ} = |C_α|⁻¹ ∑_{i ∈ C_α} ∑_{ℓ ∈ C_β} A_{iℓ}`, matching Eq. (`eq:qw`). -/
theorem quotientAdj_apply {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) (A : Matrix V V ℝ) (α β : K) :
    quotientAdj π A α β =
      ((cellCard π α : ℝ))⁻¹ * ∑ i ∈ clusterFinset π α, ∑ ℓ ∈ clusterFinset π β, A i ℓ := by
  have hmul :
      quotientAdj π A =
        Matrix.diagonal (fun γ ↦ ((cellCard π γ : ℝ))⁻¹) *
          ((indicatorMatrix π ℝ)ᵀ * (A * indicatorMatrix π ℝ)) := by
    rw [quotientAdj_def, inv_transpose_indicatorMatrix_mul_self hπ]
    simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.diagonal_mul, Matrix.mul_apply]
  have hsum :
      (∑ i : V, (indicatorMatrix π ℝ)ᵀ α i * (A * indicatorMatrix π ℝ) i β) =
        ∑ i ∈ clusterFinset π α, ∑ ℓ ∈ clusterFinset π β, A i ℓ := by
    simp only [Matrix.transpose_apply, indicatorMatrix_apply, mul_indicatorMatrix_apply,
      ite_mul, one_mul, zero_mul, clusterFinset, Finset.sum_filter]
  rw [hsum]

/-- An equitable partition `π` with quotient matrix `M` satisfies `quotientAdj π A = M`
(`w_{αβ} = d_{αβ}`). -/
theorem quotientAdj_eq_of_isEquitablePartition {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] {π : V → K} (hπ : Function.Surjective π)
    {M : Matrix K K ℝ} {A : Matrix V V ℝ} (h : Matrix.IsEquitablePartition π M A) :
    quotientAdj π A = M := by
  ext α β
  rw [quotientAdj_apply hπ]
  have hrow : ∀ i ∈ clusterFinset π α, ∑ ℓ ∈ clusterFinset π β, A i ℓ = M α β := by
    intro i hi
    rw [mem_clusterFinset] at hi
    subst hi
    exact (Matrix.isEquitablePartition_iff π M A).mp h i β
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  have hcard : (clusterFinset π α).card = cellCard π α := by
    unfold cellCard
    rfl
  rw [hcard]
  exact inv_mul_cancel_left₀ (cellCard_ne_zero_of_surjective hπ α) (M α β)

/-- Intertwining characterization of equitable partitions: `Matrix.IsEquitablePartition π M A`
holds if and only if `A * P = P * M`. -/
theorem isEquitablePartition_iff_mul_indicator {V K R : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] [NonAssocSemiring R] (π : V → K) (M : Matrix K K R) (A : Matrix V V R) :
    Matrix.IsEquitablePartition π M A ↔ A * indicatorMatrix π R = indicatorMatrix π R * M := by
  rw [Matrix.isEquitablePartition_iff]
  constructor
  · intro h
    ext i β
    rw [mul_indicatorMatrix_apply, indicatorMatrix_mul_apply]
    exact h i β
  · intro h i β
    have hEntry := congr_fun (congr_fun h i) β
    rwa [mul_indicatorMatrix_apply, indicatorMatrix_mul_apply] at hEntry

/-- For any surjective equitable partition `π`, the canonical quotient adjacency matrix
`quotientAdj π A` satisfies `A * P = P * quotientAdj π A`. -/
theorem mul_indicatorMatrix_quotientAdj {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) :
    A * indicatorMatrix π ℝ = indicatorMatrix π ℝ * quotientAdj π A := by
  rw [quotientAdj_eq_of_isEquitablePartition hπ h]
  exact (isEquitablePartition_iff_mul_indicator π M A).mp h

end PartitionIndicator

section SpectralLifting

/-- Every eigenvector `u` of the quotient matrix `M` (`M *ᵥ u = μ • u`) lifts to an eigenvector
`P *ᵥ u = u ∘ π` of `A` with the same eigenvalue `μ`. -/
theorem mulVec_indicatorMatrix_of_mulVec_eq {V K R : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] [Semiring R] {π : V → K} {M : Matrix K K R} {A : Matrix V V R}
    (h : Matrix.IsEquitablePartition π M A) {u : K → R} {μ : R} (hu : M *ᵥ u = μ • u) :
    A *ᵥ (indicatorMatrix π R *ᵥ u) = μ • (indicatorMatrix π R *ᵥ u) := by
  rw [indicatorMatrix_mulVec, h.mulVec_comp, hu]
  rfl

/-- When `π` is surjective, lifting a nonzero quotient vector `u ≠ 0` via `P *ᵥ u` produces a
nonzero full-network vector. -/
theorem indicatorMatrix_mulVec_ne_zero {V K R : Type*} [Fintype K] [DecidableEq K]
    [NonAssocSemiring R] {π : V → K} (hπ : Function.Surjective π)
    {u : K → R} (hu : u ≠ 0) :
    indicatorMatrix π R *ᵥ u ≠ 0 := by
  rw [indicatorMatrix_mulVec]
  intro hzero
  apply hu
  ext α
  obtain ⟨i, rfl⟩ := hπ α
  exact congr_fun hzero i

/-- Degree-normalized diffusive coupling operator `L_diff = k⁻¹ • A - 1` (`SM I`, line 320). -/
noncomputable def diffusiveOperator (n : Type*) [DecidableEq n] (k : ℝ) (A : Matrix n n ℝ) :
    Matrix n n ℝ :=
  k⁻¹ • A - 1

theorem diffusiveOperator_def (n : Type*) [DecidableEq n] (k : ℝ) (A : Matrix n n ℝ) :
    diffusiveOperator n k A = k⁻¹ • A - 1 := by
  unfold diffusiveOperator
  rfl

/-- For a `k`-regular graph (`k ≠ 0`), an eigenvector `u` of `M` with eigenvalue `μ` satisfies
`L_diff(M) *ᵥ u = (μ / k - 1) • u`. -/
theorem diffusiveOperator_mulVec_of_mulVec_eq {K : Type*} [Fintype K] [DecidableEq K]
    {k μ : ℝ} (hk : k ≠ 0) {M : Matrix K K ℝ} {u : K → ℝ} (hu : M *ᵥ u = μ • u) :
    diffusiveOperator K k M *ᵥ u = (μ / k - 1) • u := by
  rw [diffusiveOperator_def, Matrix.sub_mulVec, Matrix.smul_mulVec, hu, Matrix.one_mulVec]
  ext α
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hk]

/-- Lifting a quotient eigenvector `u` (`M *ᵥ u = μ • u`) gives an eigenvector `P *ᵥ u` of the
full-network diffusive operator `L_diff(A)` with eigenvalue `ν = μ / k - 1`. -/
theorem diffusiveOperator_full_mulVec_of_mulVec_eq {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {π : V → K} {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) {k μ : ℝ} (hk : k ≠ 0)
    {u : K → ℝ} (hu : M *ᵥ u = μ • u) :
    diffusiveOperator V k A *ᵥ (indicatorMatrix π ℝ *ᵥ u) =
      (μ / k - 1) • (indicatorMatrix π ℝ *ᵥ u) := by
  rw [diffusiveOperator_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    mulVec_indicatorMatrix_of_mulVec_eq h hu, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hk]

end SpectralLifting

section ClusterSynchronousODE

/-- The cluster-synchronous subspace `Δ_π = {X : V → ℝ × ℝ | ∀ i j, π i = π j → X i = X j}` of
states that are constant on every cluster of `π`. -/
def clusterSyncSubspace {V K : Type*} (π : V → K) : Submodule ℝ (V → ℝ × ℝ) where
  carrier := {X | ∀ i j : V, π i = π j → X i = X j}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j hij := by
    simp only [Pi.add_apply]
    rw [hx i j hij, hy i j hij]
  smul_mem' c x hx i j hij := by
    simp only [Pi.smul_apply]
    rw [hx i j hij]

@[simp]
theorem mem_clusterSyncSubspace_iff {V K : Type*} {π : V → K} {X : V → ℝ × ℝ} :
    X ∈ clusterSyncSubspace π ↔ ∀ i j : V, π i = π j → X i = X j := by
  unfold clusterSyncSubspace
  rfl

/-- Lifting a quotient state `U : K → ℝ × ℝ` to the full network by assigning `U (π i)` to
every node `i` in cluster `π i`. -/
def liftState {V K : Type*} (π : V → K) (U : K → ℝ × ℝ) : V → ℝ × ℝ :=
  fun i ↦ U (π i)

@[simp]
theorem liftState_apply {V K : Type*} (π : V → K) (U : K → ℝ × ℝ) (i : V) :
    liftState π U i = U (π i) := by
  unfold liftState
  rfl

/-- Every lifted state `liftState π U` lies in the cluster-synchronous subspace `Δ_π`. -/
theorem liftState_mem_clusterSyncSubspace {V K : Type*} (π : V → K) (U : K → ℝ × ℝ) :
    liftState π U ∈ clusterSyncSubspace π := by
  intro i j hij
  simp [liftState_apply, hij]

/-- A state `X` belongs to `Δ_π` if and only if it is the lift `liftState π U` of some quotient
state `U`. -/
theorem mem_clusterSyncSubspace_iff_exists_liftState {V K : Type*}
    (π : V → K) (X : V → ℝ × ℝ) :
    X ∈ clusterSyncSubspace π ↔ ∃ U : K → ℝ × ℝ, X = liftState π U := by
  classical
  constructor
  · intro hX
    refine ⟨fun α ↦ if h : ∃ i : V, π i = α then X h.choose else 0, ?_⟩
    funext i
    have hex : ∃ j : V, π j = π i := ⟨i, rfl⟩
    simp only [liftState_apply, dite_eq_left hex]
    exact hX i hex.choose hex.choose_spec.symm
  · rintro ⟨U, rfl⟩
    exact liftState_mem_clusterSyncSubspace π U

/-- When `π` is surjective, `liftState π` is injective. -/
theorem liftState_injective {V K : Type*} {π : V → K} (hπ : Function.Surjective π) :
    Function.Injective (liftState π) := by
  intro U₁ U₂ h
  funext α
  obtain ⟨i, rfl⟩ := hπ α
  exact congr_fun h i

/-- Weighted input degree `k_i = ∑_j A_{ij}` of node `i`. -/
def inDegree {V : Type*} [Fintype V] (A : Matrix V V ℝ) (i : V) : ℝ :=
  ∑ j : V, A i j

theorem inDegree_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (i : V) :
    inDegree A i = ∑ j : V, A i j := by
  unfold inDegree
  rfl

/-- For an equitable partition `π` with quotient matrix `M`, every full-network node `i` has
the same weighted input degree as its cluster `π i` in the quotient network: `k_i = k^π_{π(i)}`. -/
theorem inDegree_eq_of_isEquitablePartition {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    {π : V → K} {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (i : V) :
    inDegree A i = inDegree M (π i) := by
  rw [inDegree_def, inDegree_def]
  have hpart :
      (∑ j : V, A i j) =
        ∑ β : K, ∑ j ∈ Finset.univ.filter (fun j : V ↦ π j = β), A i j := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun j ↦ A i j)]
  rw [hpart]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact (Matrix.isEquitablePartition_iff π M A).mp h i β

/-- Diffusive sum `∑_j A_{ij} (u_j - u_i)` along a lifted scalar profile `u ∘ π` under an
equitable partition. -/
theorem sum_mul_sub_comp_of_isEquitablePartition {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] {π : V → K} {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (u : K → ℝ) (i : V) :
    ∑ j : V, A i j * (u (π j) - u (π i)) = ∑ β : K, M (π i) β * (u β - u (π i)) := by
  have hpart :
      (∑ j : V, A i j * (u (π j) - u (π i))) =
        ∑ β : K, ∑ j ∈ Finset.univ.filter (fun j : V ↦ π j = β), A i j * (u (π j) - u (π i)) := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun j ↦ A i j * (u (π j) - u (π i)))]
  rw [hpart]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hcongr :
      ∑ j ∈ Finset.univ.filter (fun j : V ↦ π j = β), A i j * (u (π j) - u (π i)) =
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ π j = β), A i j * (u β - u (π i)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, ← Finset.sum_mul]
  congr 1
  exact (Matrix.isEquitablePartition_iff π M A).mp h i β

/-- Coupled FitzHugh–Nagumo (FHN) vector field on a weighted network `A` with parameters
`(ε, a, σ, φ)` and rotational coupling matrix `D(φ)` (`Eq. (1)`). -/
noncomputable def fhnVectorField {V : Type*} [Fintype V] (ε a σ φ : ℝ) (A : Matrix V V ℝ)
    (X : V → ℝ × ℝ) (i : V) : ℝ × ℝ :=
  let xi := (X i).1
  let yi := (X i).2
  let ki := inDegree A i
  let sumX := ∑ j : V, A i j * ((X j).1 - xi)
  let sumY := ∑ j : V, A i j * ((X j).2 - yi)
  ( ε⁻¹ * (xi - xi ^ 3 / 3 - yi) + (σ / ki) * (Real.cos φ * sumX + Real.sin φ * sumY),
    xi + a + (σ / ki) * (-Real.sin φ * sumX + Real.cos φ * sumY) )

/-- Intertwining of the FHN vector field under an equitable partition: evaluating the full
network vector field on a lifted state `liftState π U` equals lifting the quotient vector field
evaluated at `U`. -/
theorem fhnVectorField_liftState {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    {π : V → K} {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (ε a σ φ : ℝ) (U : K → ℝ × ℝ) :
    fhnVectorField ε a σ φ A (liftState π U) = liftState π (fhnVectorField ε a σ φ M U) := by
  unfold fhnVectorField
  funext i
  simp only [liftState_apply, inDegree_eq_of_isEquitablePartition h i,
    sum_mul_sub_comp_of_isEquitablePartition h (fun α ↦ (U α).1) i,
    sum_mul_sub_comp_of_isEquitablePartition h (fun α ↦ (U α).2) i]

private lemma inDegree_eq_of_isEquitablePartition_eq {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) {i j : V} (hij : π i = π j) :
    inDegree A i = inDegree A j := by
  have hrow : ∀ v : V,
      inDegree A v = ∑ β ∈ Finset.univ.image π, M (π v) β := fun v ↦ by
    rw [inDegree_def, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image π)
      (fun l _ ↦ Finset.mem_image_of_mem π (Finset.mem_univ l)) (fun l ↦ A v l)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    exact (Matrix.isEquitablePartition_iff π M A).mp h v β
  rw [hrow i, hrow j, hij]

private lemma sum_mul_sub_eq_of_mem_clusterSyncSubspace {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (u : V → ℝ)
    (hu : ∀ a b : V, π a = π b → u a = u b) {i j : V} (hij : π i = π j) :
    ∑ l : V, A i l * (u l - u i) = ∑ l : V, A j l * (u l - u j) := by
  classical
  have hrow : ∀ v : V, ∑ l : V, A v l * (u l - u v) =
      ∑ β ∈ Finset.univ.image π,
        M (π v) β * (if hβ : ∃ a : V, π a = β then u hβ.choose - u v else 0) := fun v ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image π)
      (fun l _ ↦ Finset.mem_image_of_mem π (Finset.mem_univ l)) (fun l ↦ A v l * (u l - u v))]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hβ
    have hex : ∃ a' : V, π a' = β := ⟨a, ha⟩
    rw [dite_eq_left hex]
    have hcongr : ∑ l ∈ Finset.univ.filter (fun l : V ↦ π l = β), A v l * (u l - u v) =
        ∑ l ∈ Finset.univ.filter (fun l : V ↦ π l = β), A v l * (u hex.choose - u v) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hu l hex.choose ((Finset.mem_filter.mp hl).2.trans hex.choose_spec.symm)]
    rw [hcongr, ← Finset.sum_mul, (Matrix.isEquitablePartition_iff π M A).mp h v β]
  rw [hrow i, hrow j, hij, hu i j hij]

/-- The cluster-synchronous subspace `Δ_π` is invariant under the full-network FHN vector field. -/
theorem fhnVectorField_mem_clusterSyncSubspace {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (ε a σ φ : ℝ)
    {X : V → ℝ × ℝ} (hX : X ∈ clusterSyncSubspace π) :
    fhnVectorField ε a σ φ A X ∈ clusterSyncSubspace π := by
  intro i j hij
  have hXij : X i = X j := hX i j hij
  have h1 : ∀ a b : V, π a = π b → (X a).1 = (X b).1 := fun a b hab ↦ congrArg Prod.fst (hX a b hab)
  have h2 : ∀ a b : V, π a = π b → (X a).2 = (X b).2 := fun a b hab ↦ congrArg Prod.snd (hX a b hab)
  unfold fhnVectorField
  dsimp only
  rw [inDegree_eq_of_isEquitablePartition_eq h hij,
    sum_mul_sub_eq_of_mem_clusterSyncSubspace h _ h1 hij,
    sum_mul_sub_eq_of_mem_clusterSyncSubspace h _ h2 hij,
    congrArg Prod.fst hXij, congrArg Prod.snd hXij]

/-- Exact ODE reduction for coupled FHN oscillators (`Eq. (1)`): for a surjective equitable
partition `π`, a quotient trajectory `U : ℝ → (K → ℝ × ℝ)` solves the quotient FHN system on
`s` if and only if its lift `fun t ↦ liftState π (U t)` solves the full-network FHN system on
`s`. -/
theorem fhn_hasDerivAt_liftState_iff {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (ε a σ φ : ℝ) (U : ℝ → K → ℝ × ℝ) (s : Set ℝ) :
    (∀ t ∈ s, HasDerivAt U (fhnVectorField ε a σ φ M (U t)) t) ↔
      (∀ t ∈ s, HasDerivAt (fun τ ↦ liftState π (U τ))
        (fhnVectorField ε a σ φ A (liftState π (U t))) t) := by
  constructor
  · intro hU t ht
    rw [fhnVectorField_liftState h, hasDerivAt_pi]
    intro i
    exact (hasDerivAt_pi.mp (hU t ht)) (π i)
  · intro hX t ht
    have hX' := hX t ht
    rw [fhnVectorField_liftState h, hasDerivAt_pi] at hX'
    rw [hasDerivAt_pi]
    intro α
    obtain ⟨i, rfl⟩ := hπ α
    exact hX' i

/-- Coupled Stuart–Landau (SL) vector field on a weighted network `A` with linear growth rate `lam`,
frequency `ω`, and attractive/repulsive coupling strength `ε_SL` (`SM II`, `Eq. (7)`). -/
noncomputable def slVectorField {V : Type*} [Fintype V] (lam ω ε_SL : ℝ) (A : Matrix V V ℝ)
    (X : V → ℝ × ℝ) (i : V) : ℝ × ℝ :=
  let xi := (X i).1
  let yi := (X i).2
  let ki := inDegree A i
  let r2 := xi ^ 2 + yi ^ 2
  let sumX := ∑ j : V, A i j * ((X j).1 - xi)
  let sumY := ∑ j : V, A i j * ((X j).2 - yi)
  ( lam * xi - ω * yi - r2 * xi + (ε_SL / ki) * sumX,
    ω * xi + lam * yi - r2 * yi - (ε_SL / ki) * sumY )

/-- Intertwining of the Stuart–Landau vector field under an equitable partition. -/
theorem slVectorField_liftState {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    {π : V → K} {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (lam ω ε_SL : ℝ) (U : K → ℝ × ℝ) :
    slVectorField lam ω ε_SL A (liftState π U) = liftState π (slVectorField lam ω ε_SL M U) := by
  unfold slVectorField
  funext i
  simp only [liftState_apply, inDegree_eq_of_isEquitablePartition h i,
    sum_mul_sub_comp_of_isEquitablePartition h (fun α ↦ (U α).1) i,
    sum_mul_sub_comp_of_isEquitablePartition h (fun α ↦ (U α).2) i]

/-- The cluster-synchronous subspace `Δ_π` is invariant under the Stuart–Landau vector field. -/
theorem slVectorField_mem_clusterSyncSubspace {V K : Type*} [Fintype V] [DecidableEq K]
    {π : V → K} {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (lam ω ε_SL : ℝ)
    {X : V → ℝ × ℝ} (hX : X ∈ clusterSyncSubspace π) :
    slVectorField lam ω ε_SL A X ∈ clusterSyncSubspace π := by
  intro i j hij
  have hXij : X i = X j := hX i j hij
  have h1 : ∀ a b : V, π a = π b → (X a).1 = (X b).1 := fun a b hab ↦ congrArg Prod.fst (hX a b hab)
  have h2 : ∀ a b : V, π a = π b → (X a).2 = (X b).2 := fun a b hab ↦ congrArg Prod.snd (hX a b hab)
  unfold slVectorField
  dsimp only
  rw [inDegree_eq_of_isEquitablePartition_eq h hij,
    sum_mul_sub_eq_of_mem_clusterSyncSubspace h _ h1 hij,
    sum_mul_sub_eq_of_mem_clusterSyncSubspace h _ h2 hij,
    congrArg Prod.fst hXij, congrArg Prod.snd hXij]

/-- Exact ODE reduction for coupled Stuart–Landau oscillators (`SM II`, `Eq. (7)`): for a
surjective equitable partition `π`, a quotient trajectory `U` solves the quotient SL system on
`s` if and only if its lift `fun t ↦ liftState π (U t)` solves the full-network SL system on `s`.
-/
theorem sl_hasDerivAt_liftState_iff {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    {π : V → K} (hπ : Function.Surjective π) {M : Matrix K K ℝ} {A : Matrix V V ℝ}
    (h : Matrix.IsEquitablePartition π M A) (lam ω ε_SL : ℝ) (U : ℝ → K → ℝ × ℝ) (s : Set ℝ) :
    (∀ t ∈ s, HasDerivAt U (slVectorField lam ω ε_SL M (U t)) t) ↔
      (∀ t ∈ s, HasDerivAt (fun τ ↦ liftState π (U τ))
        (slVectorField lam ω ε_SL A (liftState π (U t))) t) := by
  constructor
  · intro hU t ht
    rw [slVectorField_liftState h, hasDerivAt_pi]
    intro i
    exact (hasDerivAt_pi.mp (hU t ht)) (π i)
  · intro hX t ht
    have hX' := hX t ht
    rw [slVectorField_liftState h, hasDerivAt_pi] at hX'
    rw [hasDerivAt_pi]
    intro α
    obtain ⟨i, rfl⟩ := hπ α
    exact hX' i

end ClusterSynchronousODE

section ApproximateEquitability

/-- Squared Frobenius norm `‖B‖_F^2 = ∑_{i,β} B_{iβ}^2` of a real rectangular matrix. -/
def frobeniusNormSq {V K : Type*} [Fintype V] [Fintype K] (B : Matrix V K ℝ) : ℝ :=
  ∑ i : V, ∑ β : K, (B i β) ^ 2

/-- Frobenius norm `‖B‖_F = √(∑_{i,β} B_{iβ}^2)` of a real rectangular matrix. -/
noncomputable def frobeniusNorm {V K : Type*} [Fintype V] [Fintype K] (B : Matrix V K ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq B)

theorem frobeniusNormSq_nonneg {V K : Type*} [Fintype V] [Fintype K] (B : Matrix V K ℝ) :
    0 ≤ frobeniusNormSq B := by
  unfold frobeniusNormSq
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusNorm_nonneg {V K : Type*} [Fintype V] [Fintype K] (B : Matrix V K ℝ) :
    0 ≤ frobeniusNorm B := by
  unfold frobeniusNorm
  exact Real.sqrt_nonneg _

theorem frobeniusNorm_eq_zero_iff {V K : Type*} [Fintype V] [Fintype K] (B : Matrix V K ℝ) :
    frobeniusNorm B = 0 ↔ B = 0 := by
  unfold frobeniusNorm
  rw [Real.sqrt_eq_zero (frobeniusNormSq_nonneg B)]
  unfold frobeniusNormSq
  constructor
  · intro h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : V) _ ↦ Finset.sum_nonneg fun (β : K) _ ↦ sq_nonneg (B i β))).mp h
    ext i β
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (β' : K) _ ↦ sq_nonneg (B i β'))).mp (h1 i (Finset.mem_univ i)) β (Finset.mem_univ β)
    exact sq_eq_zero_iff.mp h2
  · intro h
    simp [h]

/-- Structural equitability defect `ε_π = ‖A P - P A^π‖_F / ‖A P‖_F` measuring deviation from
the exact equitability relation `A P = P A^π` (`SM VI`, `Eq. (17)`). -/
noncomputable def equitabilityDefect {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) : ℝ :=
  let P := indicatorMatrix π ℝ
  let Api := quotientAdj π A
  frobeniusNorm (A * P - P * Api) / frobeniusNorm (A * P)

/-- The structural equitability defect `ε_π` is always nonnegative. -/
theorem equitabilityDefect_nonneg {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    (π : V → K) (A : Matrix V V ℝ) :
    0 ≤ equitabilityDefect π A := by
  unfold equitabilityDefect
  exact div_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)

/-- For any exact equitable partition (`Matrix.IsEquitablePartition π M A`), the structural
equitability defect vanishes: `ε_π = 0`. -/
theorem equitabilityDefect_eq_zero_of_isEquitablePartition {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] {π : V → K} (hπ : Function.Surjective π)
    {M : Matrix K K ℝ} {A : Matrix V V ℝ} (h : Matrix.IsEquitablePartition π M A) :
    equitabilityDefect π A = 0 := by
  unfold equitabilityDefect
  dsimp only
  have hinter : A * indicatorMatrix π ℝ - indicatorMatrix π ℝ * quotientAdj π A = 0 :=
    sub_eq_zero.mpr (mul_indicatorMatrix_quotientAdj hπ h)
  rw [hinter, (frobeniusNorm_eq_zero_iff _).mpr rfl, zero_div]

/-- Whenever `A * P ≠ 0`, vanishing of the structural equitability defect `ε_π = 0` implies
that `π` is an exact equitable partition with quotient matrix `quotientAdj π A`. -/
theorem isEquitablePartition_of_equitabilityDefect_eq_zero {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq K] (π : V → K) (A : Matrix V V ℝ)
    (hAP : A * indicatorMatrix π ℝ ≠ 0) (hdef : equitabilityDefect π A = 0) :
    Matrix.IsEquitablePartition π (quotientAdj π A) A := by
  unfold equitabilityDefect at hdef
  dsimp only at hdef
  have hden : frobeniusNorm (A * indicatorMatrix π ℝ) ≠ 0 := by
    intro hzero
    exact hAP ((frobeniusNorm_eq_zero_iff _).mp hzero)
  have hnum : frobeniusNorm (A * indicatorMatrix π ℝ - indicatorMatrix π ℝ * quotientAdj π A) = 0 :=
    (div_eq_zero_iff.mp hdef).resolve_right hden
  have hsub : A * indicatorMatrix π ℝ - indicatorMatrix π ℝ * quotientAdj π A = 0 :=
    (frobeniusNorm_eq_zero_iff _).mp hnum
  exact (isEquitablePartition_iff_mul_indicator π (quotientAdj π A) A).mpr (sub_eq_zero.mp hsub)

end ApproximateEquitability

section NonlocalRing

/-- Symmetric coupling offset set `{-p, ..., -1, 1, ..., p}` embedded in `ZMod N`. -/
def ringOffsets (N p : ℕ) : Finset (ZMod N) :=
  ((Finset.Icc (-(p : ℤ)) (p : ℤ)) \ {0}).image Int.cast

theorem ringOffsets_def (N p : ℕ) :
    ringOffsets N p = ((Finset.Icc (-(p : ℤ)) (p : ℤ)) \ {0}).image Int.cast := by
  unfold ringOffsets
  rfl

/-- `Int.cast : ℤ → ZMod N` is injective on `[-p, p]` whenever `2 * p < N`. -/
theorem injOn_intCast_Icc_of_two_mul_lt {N p : ℕ} (hp : 2 * p < N) :
    Set.InjOn (Int.cast : ℤ → ZMod N) ↑(Finset.Icc (-(p : ℤ)) (p : ℤ)) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
  have hlt : |b - a| < (N : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have hzero : b - a = 0 := Int.eq_zero_of_abs_lt_dvd hab hlt
  linarith

/-- For `2 * p < N`, the coupling offset set `ringOffsets N p` has cardinality `2 * p`. -/
theorem card_ringOffsets {N p : ℕ} (hp : 2 * p < N) :
    (ringOffsets N p).card = 2 * p := by
  rw [ringOffsets_def, Finset.card_image_of_injOn]
  · have hmem : (0 : ℤ) ∈ Finset.Icc (-(p : ℤ)) (p : ℤ) := by simp
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem),
      Finset.card_singleton, Int.card_Icc]
    omega
  · exact (injOn_intCast_Icc_of_two_mul_lt hp).mono (by simp)

/-- Zero is not a coupling offset when `2 * p < N`. -/
theorem zero_notMem_ringOffsets {N p : ℕ} (hp : 2 * p < N) :
    (0 : ZMod N) ∉ ringOffsets N p := by
  rw [ringOffsets_def, Finset.mem_image]
  rintro ⟨r, hr, hr0⟩
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hr
  have h0 : (0 : ZMod N) = ((0 : ℤ) : ZMod N) := by simp
  rw [h0] at hr0
  have heq : r = 0 :=
    injOn_intCast_Icc_of_two_mul_lt hp (by simp [hr.1.1, hr.1.2]) (by simp) hr0
  exact hr.2 heq

/-- The coupling offset set `ringOffsets N p` is symmetric under negation. -/
theorem neg_mem_ringOffsets_iff {N p : ℕ} (r : ZMod N) :
    -r ∈ ringOffsets N p ↔ r ∈ ringOffsets N p := by
  have haux : ∀ s : ZMod N, s ∈ ringOffsets N p → -s ∈ ringOffsets N p := by
    intro s hs
    rw [ringOffsets_def, Finset.mem_image] at hs ⊢
    obtain ⟨z, hz, rfl⟩ := hs
    refine ⟨-z, ?_, Int.cast_neg z⟩
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hz ⊢
    exact ⟨⟨by omega, by omega⟩, neg_ne_zero.mpr hz.2⟩
  exact ⟨fun h ↦ by simpa using haux (-r) h, haux r⟩

/-- Adjacency matrix of the `2p`-regular nonlocal ring on `ZMod N`: `A_{ij} = 1` iff
`j - i ∈ ringOffsets N p`. -/
def ringAdj (N p : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun i j ↦ if j - i ∈ ringOffsets N p then 1 else 0

theorem ringAdj_def (N p : ℕ) :
    ringAdj N p = Matrix.of fun i j ↦ if j - i ∈ ringOffsets N p then 1 else 0 := by
  unfold ringAdj
  rfl

@[simp]
theorem ringAdj_apply (N p : ℕ) (i j : ZMod N) :
    ringAdj N p i j = if j - i ∈ ringOffsets N p then 1 else 0 := by
  unfold ringAdj
  rfl

/-- The nonlocal ring adjacency matrix is symmetric. -/
theorem ringAdj_isSymm (N p : ℕ) : (ringAdj N p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ringAdj_apply]
  have hneg : i - j = -(j - i) := by ring
  simp only [hneg, neg_mem_ringOffsets_iff]

/-- Every node of the `2p`-regular nonlocal ring (`2 * p < N`) has weighted degree `2 * p`. -/
theorem inDegree_ringAdj {N p : ℕ} [NeZero N] (hp : 2 * p < N) (i : ZMod N) :
    inDegree (ringAdj N p) i = (2 * p : ℝ) := by
  rw [inDegree_def]
  simp only [ringAdj_apply, Finset.sum_boole]
  have hbij : (Finset.univ.filter fun j : ZMod N ↦ j - i ∈ ringOffsets N p) =
      (ringOffsets N p).image (fun r ↦ i + r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨j - i, hj, add_sub_cancel i j⟩
    · rintro ⟨r, hr, rfl⟩
      simpa [add_sub_cancel_left] using hr
  rw [hbij, Finset.card_image_of_injective _ (add_right_injective i), card_ringOffsets hp]
  push_cast
  ring

end NonlocalRing

end Papers.arxiv_2609_28733
