module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2605_17934.Coverage

/-!
# Network-Structured Data, Graph Automorphisms, and MPGNN Equivariance

This module formalizes Section 4.3, Appendix B, Appendix C.1,
and Appendix C.3 of Shen and Yu, *Conditional
Predictive Inference for General Structured Data with Group Symmetries* (`arXiv:2605.17934v1`),
under standard Lean axioms.

## Main declarations

* `permAdjMatrix`, `permAdjMatrix_eq_conj`, `matrixAutSubgroup`,
  `mem_matrixAutSubgroup_iff_conj`, `matrixAutSubgroup_one_eq_top`: permutation conjugation of an
  adjacency matrix $A$, its equivalence with $P(g) A P(g)^\top$ via `Matrix.permMatrixHom`, the
  graph automorphism subgroup $\mathrm{Aut}(A) \le S_m$, and recovery of global exchangeability
  $\mathrm{Aut}(I_m) = S_m$.
* `cycle4AdjMatrix`, `star4AdjMatrix`: concrete 4-cycle $C_4$ and 4-vertex star $K_{1,3}$
  adjacency matrices from Figure B.1 (`figures/adjacent_matrix_new.png`) together with verified
  non-trivial automorphisms and non-automorphisms.
* `graphNeighbors`, `mpgnnLayer`, `mpgnn`, `isDetEquivariant_mpgnnLayer`,
  `isDetEquivariant_mpgnn`: neighborhood aggregation and multi-layer message-passing graph neural
  networks, together with proofs of $\mathrm{Aut}(A)$-deterministic equivariance.
* `networkPairArray`, `IsJointlyExchangeableNetwork`, `IsEquivariantNetworkStat`, `nodeDegree`,
  `isEquivariantNetworkStat_nodeDegree`, `neighborCovAvg`,
  `isEquivariantNetworkStat_neighborCovAvg`, `networkTriplets`,
  `networkTriplets_exchangeable_of_jointlyExchangeable`: Assumptions C.1–C.2, concrete degree and
  neighborhood-covariate-average statistics, and Lunde–Levina–Zhu Theorem 1 establishing
  $S_m$-exchangeability of $(X_i, C_i, Y_i)_{1 \le i \le m}$.
* `networkObs`, `networkScoreTransform`, `networkProjEta`, `networkProj`, `networkCSymmpiObj`,
  `projCSymmpiObj_eq_networkCSymmpiObj`, `networkPredictionSet`,
  `network_near_conditional_coverage`: exact $(n + 1)! \to (n + 1)$ reduction and near-conditional
  coverage for C-SymmPI on jointly exchangeable networks.
* `networkAutPairArray`, `IsAutInvariantNetwork`, `IsAutEquivariantNetworkStat`,
  `networkTriplets_autInvariant_of_autNetwork`, `networkAut_symmpi_marginal_coverage`,
  `networkAut_cSymmpi_near_conditional_coverage`: Assumptions C.3–C.4, Lunde–Levina–Zhu
  Proposition 2 establishing $\mathrm{Aut}(A)$-distributional invariance of
  $(X_i, C_i, Y_i)_{1 \le i \le m}$, and both SymmPI marginal and C-SymmPI near-conditional
  coverage guarantees beyond joint exchangeability.

## Source correspondence

* Section 4.3 (`examples.tex:232-235`): deferred
  reference to Appendices C.1 and C.3.
* Appendix B (`appendix.tex:78-105`, Figure B.1
  `\label{fig:symmPI}`): `permAdjMatrix`, `permAdjMatrix_eq_conj`, `matrixAutSubgroup`,
  `matrixAutSubgroup_one_eq_top`, `cycle4AdjMatrix`, `star4AdjMatrix`, `graphNeighbors`,
  `mpgnnLayer`, `mpgnn`, `isDetEquivariant_mpgnn`.
* Appendix C.1 (`appendix.tex:109-161`, Assumptions
  `\label{assumption:joint_exchangeability}` and
  `\label{assumption:exchangeability_of_network_statistics}`): `IsJointlyExchangeableNetwork`,
  `IsEquivariantNetworkStat`, `nodeDegree`, `neighborCovAvg`,
  `networkTriplets_exchangeable_of_jointlyExchangeable`, `projCSymmpiObj_eq_networkCSymmpiObj`,
  `networkPredictionSet`, `network_near_conditional_coverage`.
* Appendix C.3 (`appendix.tex:215-236`,
  Assumptions `\label{assumption:network_automorphism}` and
  `\label{assumption:network_statistics_automorphism}`): `IsAutInvariantNetwork`,
  `IsAutEquivariantNetworkStat`, `networkTriplets_autInvariant_of_autNetwork`,
  `networkAut_symmpi_marginal_coverage`, `networkAut_cSymmpi_near_conditional_coverage`.
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Appendix B: Matrix Permutation Conjugation and Automorphism Subgroup -/

/-- Permuted adjacency matrix `(σ⁻¹ · A)_{ij} = A_{σ⁻¹(i), σ⁻¹(j)}` matching the simultaneous
row/column permutation action of `σ : Equiv.Perm (Fin m)`. -/
def permAdjMatrix {m : ℕ} {R : Type*} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ A (σ⁻¹ i) (σ⁻¹ j)

theorem permAdjMatrix_def {m : ℕ} {R : Type*} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin m) R) :
    permAdjMatrix σ A = Matrix.of fun i j ↦ A (σ⁻¹ i) (σ⁻¹ j) := by
  unfold permAdjMatrix; rfl

@[simp, grind =]
theorem permAdjMatrix_apply {m : ℕ} {R : Type*} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    permAdjMatrix σ A i j = A (σ⁻¹ i) (σ⁻¹ j) := by
  unfold permAdjMatrix; rfl

@[simp, grind =]
theorem permAdjMatrix_one {m : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin m) R) :
    permAdjMatrix (1 : Equiv.Perm (Fin m)) A = A := by
  ext i j
  simp

theorem permAdjMatrix_mul {m : ℕ} {R : Type*} (σ₁ σ₂ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin m) R) :
    permAdjMatrix (σ₁ * σ₂) A = permAdjMatrix σ₁ (permAdjMatrix σ₂ A) := by
  ext i j
  simp [mul_inv_rev]

@[simp, grind =]
theorem permAdjMatrix_inv_self {m : ℕ} {R : Type*} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin m) R) :
    permAdjMatrix σ⁻¹ (permAdjMatrix σ A) = A := by
  rw [← permAdjMatrix_mul, inv_mul_cancel, permAdjMatrix_one]

@[simp, grind =]
theorem permAdjMatrix_self_inv {m : ℕ} {R : Type*} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin m) R) :
    permAdjMatrix σ (permAdjMatrix σ⁻¹ A) = A := by
  rw [← permAdjMatrix_mul, mul_inv_cancel, permAdjMatrix_one]

theorem measurable_permAdjMatrix {m : ℕ} {R : Type*} [MeasurableSpace R]
    (σ : Equiv.Perm (Fin m)) :
    Measurable (permAdjMatrix σ : Matrix (Fin m) (Fin m) R → Matrix (Fin m) (Fin m) R) := by
  have heq : (permAdjMatrix σ : Matrix (Fin m) (Fin m) R → Matrix (Fin m) (Fin m) R) =
      fun A i j ↦ A (σ⁻¹ i) (σ⁻¹ j) := by
    ext A i j; simp
  rw [heq]
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  exact (measurable_pi_apply (σ⁻¹ j)).comp (measurable_pi_apply (σ⁻¹ i))

/-- The matrix of the linear permutation operator `(σ • v)_i = v_{σ⁻¹(i)}` (`Matrix.permMatrixHom`
in Mathlib, i.e., `Equiv.Perm.permMatrix R σ⁻¹`) acts on column vectors by `permAction σ`. -/
theorem permMatrixHom_mulVec {m : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin m)) (v : Fin m → R) :
    (Matrix.permMatrixHom σ : Matrix (Fin m) (Fin m) R) *ᵥ v = permAction σ v := by
  ext i
  rw [Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec]
  simp [permAction_apply]

/-- Matrix conjugation identity `permAdjMatrix σ A = P(σ) * A * P(σ)ᵀ` where
`P(σ) = Matrix.permMatrixHom σ = Equiv.Perm.permMatrix R σ⁻¹` is the matrix representing the
linear map `permAction σ` on `Fin m → R`. -/
theorem permAdjMatrix_eq_conj {m : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) R) :
    permAdjMatrix σ A =
      (Matrix.permMatrixHom σ : Matrix (Fin m) (Fin m) R) * A *
        (Matrix.permMatrixHom σ : Matrix (Fin m) (Fin m) R)ᵀ := by
  rw [Matrix.permMatrixHom_apply, Matrix.transpose_permMatrix, inv_inv]
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.permMatrix,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.submatrix_apply]

/-- Equivalent form of `permAdjMatrix_eq_conj` written directly in terms of
`Equiv.Perm.permMatrix R σ⁻¹`. -/
theorem permAdjMatrix_eq_permMatrix_inv_conj {m : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) R) :
    permAdjMatrix σ A =
      (Equiv.Perm.permMatrix R σ⁻¹) * A * (Equiv.Perm.permMatrix R σ⁻¹)ᵀ := by
  simpa [Matrix.permMatrixHom_apply] using permAdjMatrix_eq_conj (R := R) σ A

/-- Conjugation by `Equiv.Perm.permMatrix R σ` produces `permAdjMatrix σ⁻¹ A`. -/
theorem permAdjMatrix_inv_eq_conj {m : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin m) R) :
    permAdjMatrix σ⁻¹ A =
      (Equiv.Perm.permMatrix R σ) * A * (Equiv.Perm.permMatrix R σ)ᵀ := by
  simpa using permAdjMatrix_eq_permMatrix_inv_conj (R := R) σ⁻¹ A

/-- The graph automorphism subgroup `Aut(A) ≤ Equiv.Perm (Fin m)` consisting of node permutations
leaving the adjacency matrix `A` invariant under `permAdjMatrix`. -/
def matrixAutSubgroup {m : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin m) R) :
    Subgroup (Equiv.Perm (Fin m)) where
  carrier := {g | permAdjMatrix g A = A}
  one_mem' := permAdjMatrix_one A
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change permAdjMatrix (g₁ * g₂) A = A
    rw [permAdjMatrix_mul, hg₂, hg₁]
  inv_mem' {g} hg := by
    change permAdjMatrix g⁻¹ A = A
    calc
      permAdjMatrix g⁻¹ A = permAdjMatrix g⁻¹ (permAdjMatrix g A) := by rw [hg]
      _ = A := permAdjMatrix_inv_self g A

@[simp, grind =]
theorem mem_matrixAutSubgroup_iff {m : ℕ} {R : Type*} {A : Matrix (Fin m) (Fin m) R}
    {g : Equiv.Perm (Fin m)} :
    g ∈ matrixAutSubgroup A ↔ permAdjMatrix g A = A :=
  Iff.rfl

theorem mem_matrixAutSubgroup_iff_apply {m : ℕ} {R : Type*} {A : Matrix (Fin m) (Fin m) R}
    {g : Equiv.Perm (Fin m)} :
    g ∈ matrixAutSubgroup A ↔ ∀ i j : Fin m, A (g⁻¹ i) (g⁻¹ j) = A i j := by
  rw [mem_matrixAutSubgroup_iff]
  constructor
  · intro h i j
    have hij := congr_arg (fun M : Matrix (Fin m) (Fin m) R ↦ M i j) h
    simpa [permAdjMatrix_apply] using hij
  · intro h
    ext i j
    rw [permAdjMatrix_apply]
    exact h i j

/-- Characterization of `Aut(A)` via matrix conjugation `P(g) * A * P(g)ᵀ = A` using
`Matrix.permMatrixHom`. -/
theorem mem_matrixAutSubgroup_iff_conj {m : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin m) (Fin m) R} {g : Equiv.Perm (Fin m)} :
    g ∈ matrixAutSubgroup A ↔
      (Matrix.permMatrixHom g : Matrix (Fin m) (Fin m) R) * A *
        (Matrix.permMatrixHom g : Matrix (Fin m) (Fin m) R)ᵀ = A := by
  rw [mem_matrixAutSubgroup_iff, permAdjMatrix_eq_conj]

/-- Characterization of `Aut(A)` via `Equiv.Perm.permMatrix R g * A * (Equiv.Perm.permMatrix R g)ᵀ
= A` (using `g ∈ Aut(A) ↔ g⁻¹ ∈ Aut(A)`). -/
theorem mem_matrixAutSubgroup_iff_permMatrix_conj {m : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin m) (Fin m) R} {g : Equiv.Perm (Fin m)} :
    g ∈ matrixAutSubgroup A ↔
      (Equiv.Perm.permMatrix R g) * A * (Equiv.Perm.permMatrix R g)ᵀ = A := by
  rw [← Subgroup.inv_mem_iff, mem_matrixAutSubgroup_iff, permAdjMatrix_inv_eq_conj]

/-- For the identity matrix `1 : Matrix (Fin m) (Fin m) R`, `matrixAutSubgroup 1 = ⊤`,
recovering global exchangeability `S_m` (Appendix B). -/
theorem matrixAutSubgroup_one_eq_top {m : ℕ} {R : Type*} [Zero R] [One R] :
    matrixAutSubgroup (1 : Matrix (Fin m) (Fin m) R) = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true, mem_matrixAutSubgroup_iff_apply]
  intro i j
  simp [Matrix.one_apply]

/-! ### Appendix B (Figure B.1): 4-Cycle `C_4` and 4-Vertex Star `K_{1,3}` Examples -/

/-- Boolean edge predicate for the 4-cycle `C_4` from Figure B.1 (`figures/adjacent_matrix_new.png`,
left): edges `0-1`, `0-2`, `1-3`, `2-3`. -/
private def cycle4AdjBool (i j : Fin 4) : Bool :=
  match i, j with
  | 0, 1 | 0, 2 | 1, 0 | 1, 3 | 2, 0 | 2, 3 | 3, 1 | 3, 2 => true
  | _, _ => false

/-- Adjacency matrix of the 4-cycle `C_4` from Figure B.1 (`figures/adjacent_matrix_new.png`,
left): edges `0-1`, `0-2`, `1-3`, `2-3`. -/
def cycle4AdjMatrix (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ if cycle4AdjBool i j then 1 else 0

theorem cycle4AdjMatrix_apply (R : Type*) [Zero R] [One R] (i j : Fin 4) :
    cycle4AdjMatrix R i j =
      if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 3)) ∨
          (i = 2 ∧ (j = 0 ∨ j = 3)) ∨ (i = 3 ∧ (j = 1 ∨ j = 2)) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Adjacency matrix of the 4-vertex star `K_{1,3}` from Figure B.1
(`figures/adjacent_matrix_new.png`, right): center `0` connected to leaves `1, 2, 3`. -/
def star4AdjMatrix (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0

theorem star4AdjMatrix_apply (R : Type*) [Zero R] [One R] (i j : Fin 4) :
    star4AdjMatrix R i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := by
  unfold star4AdjMatrix; rfl

/-- Reflections and rotations in `Aut(C_4)` for `cycle4AdjMatrix ℝ` (Figure B.1 left), together
with a non-automorphism showing `⊥ < matrixAutSubgroup (cycle4AdjMatrix ℝ) < ⊤`. -/
theorem cycle4AdjMatrix_aut_examples :
    Equiv.swap (0 : Fin 4) 3 ∈ matrixAutSubgroup (cycle4AdjMatrix ℝ) ∧
    Equiv.swap (1 : Fin 4) 2 ∈ matrixAutSubgroup (cycle4AdjMatrix ℝ) ∧
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∈ matrixAutSubgroup (cycle4AdjMatrix ℝ) ∧
    Equiv.swap (0 : Fin 4) 1 ∉ matrixAutSubgroup (cycle4AdjMatrix ℝ) := by
  have hmem_of_bool : ∀ g : Equiv.Perm (Fin 4),
      (∀ i j : Fin 4, cycle4AdjBool (g⁻¹ i) (g⁻¹ j) = cycle4AdjBool i j) →
      g ∈ matrixAutSubgroup (cycle4AdjMatrix ℝ) := by
    intro g hg
    rw [mem_matrixAutSubgroup_iff_apply]
    intro i j
    simp only [cycle4AdjMatrix, Matrix.of_apply, hg i j]
  refine ⟨hmem_of_bool _ (by decide), hmem_of_bool _ (by decide),
    hmem_of_bool _ (by decide), ?_⟩
  intro h
  have h03 := (mem_matrixAutSubgroup_iff_apply.mp h) 0 3
  have hs0 : (Equiv.swap (0 : Fin 4) 1)⁻¹ 0 = 1 := by decide
  have hs3 : (Equiv.swap (0 : Fin 4) 1)⁻¹ 3 = 3 := by decide
  rw [hs0, hs3] at h03
  simp only [cycle4AdjMatrix_apply] at h03
  norm_num at h03

/-- Characterization of `Aut(K_{1,3})` for `star4AdjMatrix R` when `(0 : R) ≠ 1`: a permutation
belongs to `matrixAutSubgroup (star4AdjMatrix R)` if and only if it fixes the center `0`. -/
theorem mem_matrixAutSubgroup_star4AdjMatrix_iff {R : Type*} [Zero R] [One R]
    (h01 : (0 : R) ≠ 1) (g : Equiv.Perm (Fin 4)) :
    g ∈ matrixAutSubgroup (star4AdjMatrix R) ↔ g 0 = 0 := by
  rw [mem_matrixAutSubgroup_iff_apply]
  constructor
  · intro h
    by_contra hne
    have hinv_ne : g⁻¹ 0 ≠ 0 := fun hi ↦ hne (by simpa using congr_arg g hi |>.symm)
    have h1 := h 0 1
    by_cases hj1 : g⁻¹ 1 = 0
    · have h0j2 : g⁻¹ 2 ≠ 0 := fun h2' ↦ by
        have := g⁻¹.injective (hj1.trans h2'.symm); contradiction
      have h2 := h 0 2
      simp only [star4AdjMatrix_apply, hinv_ne, h0j2, false_and, or_self, ↓reduceIte,
        true_and] at h2
      exact h01 h2
    · simp only [star4AdjMatrix_apply, hinv_ne, hj1, false_and, or_self, ↓reduceIte,
        (by decide : (1 : Fin 4) ≠ 0), true_and] at h1
      exact h01 h1
  · intro hg0 i j
    have hinv0 : ∀ k : Fin 4, g⁻¹ k = 0 ↔ k = 0 := fun k ↦ by
      constructor
      · intro hk; simpa [hg0] using congr_arg g hk
      · rintro rfl; exact g.symm_apply_eq.mpr hg0.symm
    simp only [star4AdjMatrix_apply, hinv0 i, hinv0 j, ne_eq]

/-- Leaf permutations in `Aut(K_{1,3})` for `star4AdjMatrix ℝ` (Figure B.1 right), together with
a non-automorphism moving the center `0`. -/
theorem star4AdjMatrix_aut_examples :
    Equiv.swap (1 : Fin 4) 2 ∈ matrixAutSubgroup (star4AdjMatrix ℝ) ∧
    Equiv.swap (1 : Fin 4) 3 ∈ matrixAutSubgroup (star4AdjMatrix ℝ) ∧
    Equiv.swap (0 : Fin 4) 1 ∉ matrixAutSubgroup (star4AdjMatrix ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_matrixAutSubgroup_star4AdjMatrix_iff zero_ne_one]; decide
  · rw [mem_matrixAutSubgroup_star4AdjMatrix_iff zero_ne_one]; decide
  · rw [mem_matrixAutSubgroup_star4AdjMatrix_iff zero_ne_one]; decide

/-! ### Appendix B: Message-Passing GNN and `Aut(A)`-Equivariance -/

/-- Neighborhood `N(i) = {j | A_{ij} ≠ 0}` of node `i` with respect to adjacency matrix `A`. -/
def graphNeighbors {m : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin m) R) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j ↦ A i j ≠ 0)

theorem graphNeighbors_def {m : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    graphNeighbors A i = Finset.univ.filter (fun j ↦ A i j ≠ 0) := by
  unfold graphNeighbors; rfl

@[simp, grind =]
theorem mem_graphNeighbors_iff {m : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    j ∈ graphNeighbors A i ↔ A i j ≠ 0 := by
  simp [graphNeighbors]

/-- Any graph automorphism `g ∈ matrixAutSubgroup A` maps `graphNeighbors A i` onto
`graphNeighbors A (g i)`, equivalently `j ∈ graphNeighbors A (g⁻¹ i) ↔ g j ∈ graphNeighbors A i`. -/
theorem mem_graphNeighbors_perm_iff {m : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {A : Matrix (Fin m) (Fin m) R} {g : Equiv.Perm (Fin m)} (hg : g ∈ matrixAutSubgroup A)
    (i j : Fin m) :
    j ∈ graphNeighbors A (g⁻¹ i) ↔ g j ∈ graphNeighbors A i := by
  simp only [mem_graphNeighbors_iff]
  have h := (mem_matrixAutSubgroup_iff_apply.mp hg) i (g j)
  have hgj : g⁻¹ (g j) = j := by simp
  rw [hgj] at h
  rw [h]

theorem mem_graphNeighbors_perm_inv_iff {m : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {A : Matrix (Fin m) (Fin m) R} {g : Equiv.Perm (Fin m)} (hg : g ∈ matrixAutSubgroup A)
    (i j : Fin m) :
    g⁻¹ j ∈ graphNeighbors A (g⁻¹ i) ↔ j ∈ graphNeighbors A i := by
  simpa using mem_graphNeighbors_perm_iff hg i (g⁻¹ j)

/-- A single layer `F_l(z)_i = lam₀(z_i, ∑_{j ∈ N(i)} lam₁(z_i, z_j))` of a message-passing graph
neural network (Appendix B). -/
def mpgnnLayer {m : ℕ} {R Z₀ M : Type*} [Zero R] [DecidableEq R] [AddCommMonoid M]
    (A : Matrix (Fin m) (Fin m) R) (lam₀ : Z₀ → M → Z₀) (lam₁ : Z₀ → Z₀ → M)
    (z : Fin m → Z₀) : Fin m → Z₀ :=
  fun i ↦ lam₀ (z i) (∑ j ∈ graphNeighbors A i, lam₁ (z i) (z j))

theorem mpgnnLayer_def {m : ℕ} {R Z₀ M : Type*} [Zero R] [DecidableEq R] [AddCommMonoid M]
    (A : Matrix (Fin m) (Fin m) R) (lam₀ : Z₀ → M → Z₀) (lam₁ : Z₀ → Z₀ → M)
    (z : Fin m → Z₀) :
    mpgnnLayer A lam₀ lam₁ z = fun i ↦ lam₀ (z i) (∑ j ∈ graphNeighbors A i, lam₁ (z i) (z j)) := by
  unfold mpgnnLayer; rfl

@[simp, grind =]
theorem mpgnnLayer_apply {m : ℕ} {R Z₀ M : Type*} [Zero R] [DecidableEq R] [AddCommMonoid M]
    (A : Matrix (Fin m) (Fin m) R) (lam₀ : Z₀ → M → Z₀) (lam₁ : Z₀ → Z₀ → M)
    (z : Fin m → Z₀) (i : Fin m) :
    mpgnnLayer A lam₀ lam₁ z i = lam₀ (z i) (∑ j ∈ graphNeighbors A i, lam₁ (z i) (z j)) := by
  unfold mpgnnLayer; rfl

/-- An `L`-layer message-passing graph neural network `MPGNN_L(z) = (F_L ∘ ⋯ ∘ F_1)(z)` defined
by sequential layer composition (`appendix.tex:92-98`). -/
def mpgnn {m L : ℕ} {R Z₀ M : Type*} [Zero R] [DecidableEq R] [AddCommMonoid M]
    (A : Matrix (Fin m) (Fin m) R)
    (lam₀ : Fin L → Z₀ → M → Z₀) (lam₁ : Fin L → Z₀ → Z₀ → M) :
    (Fin m → Z₀) → (Fin m → Z₀) :=
  match L with
  | 0 => id
  | k + 1 => fun z ↦
      mpgnnLayer A (lam₀ (Fin.last k)) (lam₁ (Fin.last k))
        (mpgnn A (fun l ↦ lam₀ l.castSucc) (fun l ↦ lam₁ l.castSucc) z)

@[simp, grind =]
theorem mpgnn_zero {m : ℕ} {R Z₀ M : Type*} [Zero R] [DecidableEq R] [AddCommMonoid M]
    (A : Matrix (Fin m) (Fin m) R)
    (lam₀ : Fin 0 → Z₀ → M → Z₀) (lam₁ : Fin 0 → Z₀ → Z₀ → M) (z : Fin m → Z₀) :
    mpgnn A lam₀ lam₁ z = z := by
  unfold mpgnn; rfl

@[simp, grind =]
theorem mpgnn_succ {m k : ℕ} {R Z₀ M : Type*} [Zero R] [DecidableEq R] [AddCommMonoid M]
    (A : Matrix (Fin m) (Fin m) R)
    (lam₀ : Fin (k + 1) → Z₀ → M → Z₀) (lam₁ : Fin (k + 1) → Z₀ → Z₀ → M) (z : Fin m → Z₀) :
    mpgnn A lam₀ lam₁ z =
      mpgnnLayer A (lam₀ (Fin.last k)) (lam₁ (Fin.last k))
        (mpgnn A (fun l ↦ lam₀ l.castSucc) (fun l ↦ lam₁ l.castSucc) z) := by
  conv_lhs => unfold mpgnn

/-- Every `mpgnnLayer` is `Aut(A)`-deterministically equivariant under `permAction`. -/
theorem isDetEquivariant_mpgnnLayer {m : ℕ} {R Z₀ M : Type*} [Zero R] [DecidableEq R]
    [AddCommMonoid M] (A : Matrix (Fin m) (Fin m) R)
    (lam₀ : Z₀ → M → Z₀) (lam₁ : Z₀ → Z₀ → M) :
    IsDetEquivariant (fun g : matrixAutSubgroup A ↦ permAction g.1)
      (fun g : matrixAutSubgroup A ↦ permAction g.1) (mpgnnLayer A lam₀ lam₁) := by
  rw [isDetEquivariant_def]
  intro ⟨g, hg⟩ z
  ext i
  simp only [mpgnnLayer_apply, permAction_apply]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ g⁻¹ j)
    (fun j hj ↦ (mem_graphNeighbors_perm_inv_iff hg i j).mpr hj)
    (fun _ _ _ _ h ↦ g⁻¹.injective h)
    (fun j' hj' ↦ ⟨g j', (mem_graphNeighbors_perm_iff hg i j').mp hj', by simp⟩)
    (fun _ _ ↦ rfl)

/-- Every `L`-layer `mpgnn` is `Aut(A)`-deterministically equivariant under `permAction`
(`appendix.tex:98`). -/
theorem isDetEquivariant_mpgnn {m L : ℕ} {R Z₀ M : Type*} [Zero R] [DecidableEq R]
    [AddCommMonoid M] (A : Matrix (Fin m) (Fin m) R)
    (lam₀ : Fin L → Z₀ → M → Z₀) (lam₁ : Fin L → Z₀ → Z₀ → M) :
    IsDetEquivariant (fun g : matrixAutSubgroup A ↦ permAction g.1)
      (fun g : matrixAutSubgroup A ↦ permAction g.1) (mpgnn A lam₀ lam₁) := by
  induction L with
  | zero =>
    rw [isDetEquivariant_def]
    intro g z
    simp
  | succ k ih =>
    rw [isDetEquivariant_def]
    intro g z
    rw [mpgnn_succ, mpgnn_succ]
    have hih := (isDetEquivariant_def _ _ _).mp
      (ih (fun l ↦ lam₀ l.castSucc) (fun l ↦ lam₁ l.castSucc)) g z
    rw [hih]
    exact (isDetEquivariant_def _ _ _).mp
      (isDetEquivariant_mpgnnLayer A (lam₀ (Fin.last k)) (lam₁ (Fin.last k))) g _

/-! ### Appendix C.1: Jointly Exchangeable Networks and Lunde–Levina–Zhu Theorem 1 -/

/-- Pairwise network array `V_{ij} = (Y_i, Y_j, X_i, X_j, A_{ij})` (`appendix.tex:118`). -/
def networkPairArray {m : ℕ} {𝒳 : Type*} (Y : Fin m → ℝ) (X : Fin m → 𝒳)
    (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m × Fin m) : ℝ × ℝ × 𝒳 × 𝒳 × ℝ :=
  (Y p.1, Y p.2, X p.1, X p.2, A p.1 p.2)

theorem networkPairArray_def {m : ℕ} {𝒳 : Type*} (Y : Fin m → ℝ) (X : Fin m → 𝒳)
    (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m × Fin m) :
    networkPairArray Y X A p = (Y p.1, Y p.2, X p.1, X p.2, A p.1 p.2) := by
  unfold networkPairArray; rfl

@[simp, grind =]
theorem networkPairArray_apply {m : ℕ} {𝒳 : Type*} (Y : Fin m → ℝ) (X : Fin m → 𝒳)
    (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m × Fin m) :
    networkPairArray Y X A p = (Y p.1, Y p.2, X p.1, X p.2, A p.1 p.2) := by
  unfold networkPairArray; rfl

/-- Joint exchangeability of network data (Assumption C.1, `appendix.tex:119-125`): for every
node permutation
`σ : Equiv.Perm (Fin m)`, the array `(V_{σ⁻¹(i)σ⁻¹(j)})` has the same joint distribution as
`(V_{ij})`. -/
def IsJointlyExchangeableNetwork {m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) (Y : Ω → Fin m → ℝ) (X : Ω → Fin m → 𝒳)
    (A : Ω → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m),
    P.map (fun ω (p : Fin m × Fin m) ↦
      networkPairArray (Y ω) (X ω) (A ω) (σ⁻¹ p.1, σ⁻¹ p.2)) =
    P.map (fun ω p ↦ networkPairArray (Y ω) (X ω) (A ω) p)

theorem isJointlyExchangeableNetwork_def {m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (P : Measure Ω) (Y : Ω → Fin m → ℝ) (X : Ω → Fin m → 𝒳)
    (A : Ω → Matrix (Fin m) (Fin m) ℝ) :
    IsJointlyExchangeableNetwork P Y X A ↔
      ∀ σ : Equiv.Perm (Fin m),
        P.map (fun ω (p : Fin m × Fin m) ↦
          networkPairArray (Y ω) (X ω) (A ω) (σ⁻¹ p.1, σ⁻¹ p.2)) =
        P.map (fun ω p ↦ networkPairArray (Y ω) (X ω) (A ω) p) :=
  Iff.rfl

/-- Equivariance of local network statistics (Assumption C.2, `appendix.tex:128-136`):
`(C_1, ..., C_m) = ζ(A, X_1, ..., X_m)` and for every permutation `σ`,
`permAction σ C = ζ (permAdjMatrix σ A) (permAction σ X)` almost surely. -/
def IsEquivariantNetworkStat {m : ℕ} {Ω 𝒳 𝒞 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → Matrix (Fin m) (Fin m) ℝ) (X : Ω → Fin m → 𝒳)
    (C : Ω → Fin m → 𝒞) (ζ : Matrix (Fin m) (Fin m) ℝ → (Fin m → 𝒳) → Fin m → 𝒞) : Prop :=
  (∀ ω, C ω = ζ (A ω) (X ω)) ∧
    ∀ σ : Equiv.Perm (Fin m), ∀ᵐ ω ∂P,
      permAction σ (C ω) = ζ (permAdjMatrix σ (A ω)) (permAction σ (X ω))

theorem isEquivariantNetworkStat_def {m : ℕ} {Ω 𝒳 𝒞 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → Matrix (Fin m) (Fin m) ℝ) (X : Ω → Fin m → 𝒳)
    (C : Ω → Fin m → 𝒞) (ζ : Matrix (Fin m) (Fin m) ℝ → (Fin m → 𝒳) → Fin m → 𝒞) :
    IsEquivariantNetworkStat P A X C ζ ↔
      (∀ ω, C ω = ζ (A ω) (X ω)) ∧
        ∀ σ : Equiv.Perm (Fin m), ∀ᵐ ω ∂P,
          permAction σ (C ω) = ζ (permAdjMatrix σ (A ω)) (permAction σ (X ω)) :=
  Iff.rfl

/-- Node degree `D_i = ∑_{j ≠ i} A_{ij}` (`appendix.tex:127`). -/
def nodeDegree {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, A i j

theorem nodeDegree_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    nodeDegree A i = ∑ j ∈ Finset.univ.erase i, A i j := by
  unfold nodeDegree; rfl

@[simp, grind =]
theorem nodeDegree_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    nodeDegree A i = ∑ j ∈ Finset.univ.erase i, A i j := by
  unfold nodeDegree; rfl

theorem nodeDegree_permAdjMatrix {m : ℕ} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    nodeDegree (permAdjMatrix σ A) i = nodeDegree A (σ⁻¹ i) := by
  classical
  simp only [nodeDegree_apply, permAdjMatrix_apply]
  refine Finset.sum_bij (fun j _ ↦ σ⁻¹ j)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (σ⁻¹.injective h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ σ⁻¹.injective h)
    (fun j' hj' ↦ ⟨σ j', Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj').1 (by rw [← h]; simp), Finset.mem_univ _⟩,
      by simp⟩)
    (fun _ _ ↦ rfl)

/-- `nodeDegree` satisfies Assumption C.2 (`IsEquivariantNetworkStat`) deterministically
(`appendix.tex:127`). -/
theorem isEquivariantNetworkStat_nodeDegree {m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → Matrix (Fin m) (Fin m) ℝ) (X : Ω → Fin m → 𝒳) :
    IsEquivariantNetworkStat P A X (fun ω i ↦ nodeDegree (A ω) i)
      (fun A' _ i ↦ nodeDegree A' i) := by
  refine ⟨fun _ ↦ rfl, fun σ ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
  ext i
  rw [permAction_apply]
  dsimp only
  rw [nodeDegree_permAdjMatrix]

/-- Neighborhood covariate average `X̄_i = (∑_{j ≠ i} A_{ij} X_j) / D_i` (`appendix.tex:127`). -/
noncomputable def neighborCovAvg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (X : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, A i j * X j) / nodeDegree A i

theorem neighborCovAvg_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (X : Fin m → ℝ) (i : Fin m) :
    neighborCovAvg A X i = (∑ j ∈ Finset.univ.erase i, A i j * X j) / nodeDegree A i := by
  unfold neighborCovAvg; rfl

@[simp, grind =]
theorem neighborCovAvg_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (X : Fin m → ℝ) (i : Fin m) :
    neighborCovAvg A X i = (∑ j ∈ Finset.univ.erase i, A i j * X j) / nodeDegree A i := by
  unfold neighborCovAvg; rfl

theorem neighborCovAvg_permAdjMatrix {m : ℕ} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (X : Fin m → ℝ) (i : Fin m) :
    neighborCovAvg (permAdjMatrix σ A) (permAction σ X) i = neighborCovAvg A X (σ⁻¹ i) := by
  classical
  simp only [neighborCovAvg_apply, nodeDegree_permAdjMatrix, permAdjMatrix_apply, permAction_apply]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ σ⁻¹ j)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (σ⁻¹.injective h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ σ⁻¹.injective h)
    (fun j' hj' ↦ ⟨σ j', Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj').1 (by rw [← h]; simp), Finset.mem_univ _⟩,
      by simp⟩)
    (fun _ _ ↦ rfl)

/-- `neighborCovAvg` satisfies Assumption C.2 (`IsEquivariantNetworkStat`) deterministically
(`appendix.tex:127`). -/
theorem isEquivariantNetworkStat_neighborCovAvg {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → Matrix (Fin m) (Fin m) ℝ) (X : Ω → Fin m → ℝ) :
    IsEquivariantNetworkStat P A X (fun ω i ↦ neighborCovAvg (A ω) (X ω) i)
      (fun A' X' i ↦ neighborCovAvg A' X' i) := by
  refine ⟨fun _ ↦ rfl, fun σ ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
  ext i
  rw [permAction_apply]
  dsimp only
  rw [neighborCovAvg_permAdjMatrix]

theorem measurable_neighborCovAvg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (neighborCovAvg A) := by
  have heq : neighborCovAvg A =
      fun X i ↦ (∑ j ∈ Finset.univ.erase i, A i j * X j) / nodeDegree A i := by
    ext X i; simp [neighborCovAvg_apply]
  rw [heq]
  refine Measurable.of_eval fun i ↦ ?_
  exact (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)).div_const _

/-- Combined node triplet vector `Z(ω)_i = (X_i(ω), C_i(ω), Y_i(ω))`. -/
def networkTriplets {m : ℕ} {Ω 𝒳 𝒞 : Type*} (X : Ω → Fin m → 𝒳) (C : Ω → Fin m → 𝒞)
    (Y : Ω → Fin m → ℝ) (ω : Ω) (i : Fin m) : 𝒳 × 𝒞 × ℝ :=
  (X ω i, C ω i, Y ω i)

theorem networkTriplets_def {m : ℕ} {Ω 𝒳 𝒞 : Type*} (X : Ω → Fin m → 𝒳) (C : Ω → Fin m → 𝒞)
    (Y : Ω → Fin m → ℝ) (ω : Ω) (i : Fin m) :
    networkTriplets X C Y ω i = (X ω i, C ω i, Y ω i) := by
  unfold networkTriplets; rfl

@[simp, grind =]
theorem networkTriplets_apply {m : ℕ} {Ω 𝒳 𝒞 : Type*} (X : Ω → Fin m → 𝒳) (C : Ω → Fin m → 𝒞)
    (Y : Ω → Fin m → ℝ) (ω : Ω) (i : Fin m) :
    networkTriplets X C Y ω i = (X ω i, C ω i, Y ω i) := by
  unfold networkTriplets; rfl

theorem measurable_networkTriplets {m : ℕ} {Ω 𝒳 𝒞 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒞] {X : Ω → Fin m → 𝒳} {C : Ω → Fin m → 𝒞}
    {Y : Ω → Fin m → ℝ} (hX : Measurable X) (hC : Measurable C) (hY : Measurable Y) :
    Measurable (networkTriplets X C Y) := by
  refine Measurable.of_eval fun i ↦ ?_
  exact (measurable_pi_apply i |>.comp hX).prodMk
    ((measurable_pi_apply i |>.comp hC).prodMk (measurable_pi_apply i |>.comp hY))

/-- **Lunde–Levina–Zhu Theorem 1** (`appendix.tex:138`, citing Lunde, Levina, Zhu 2023 Theorem 1):
under Assumptions C.1 (`IsJointlyExchangeableNetwork`) and C.2 (`IsEquivariantNetworkStat`),
together with measurability of `Y`, `X`, `A`, and `ζ`, the triplet vector
`(X_i, C_i, Y_i)_{1 ≤ i ≤ m}` is `Equiv.Perm (Fin m)`-distributionally invariant under
`permAction`. -/
theorem networkTriplets_exchangeable_of_jointlyExchangeable {m : ℕ} {Ω 𝒳 𝒞 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (P : Measure Ω) (Y : Ω → Fin m → ℝ) (X : Ω → Fin m → 𝒳)
    (A : Ω → Matrix (Fin m) (Fin m) ℝ) (C : Ω → Fin m → 𝒞)
    (ζ : Matrix (Fin m) (Fin m) ℝ → (Fin m → 𝒳) → Fin m → 𝒞)
    (hY : Measurable Y) (hX : Measurable X) (hA : Measurable A)
    (hζ : Measurable (Function.uncurry ζ))
    (hjoint : IsJointlyExchangeableNetwork P Y X A)
    (hequiv : IsEquivariantNetworkStat P A X C ζ) :
    IsDistInvariant (permAction (n := m) (Z₀ := 𝒳 × 𝒞 × ℝ)) (P.map (networkTriplets X C Y)) := by
  rw [isDistInvariant_def]
  intro σ
  have hC : Measurable C := by
    have hCeq : C = fun ω ↦ Function.uncurry ζ (A ω, X ω) := by
      ext ω i
      simp [Function.uncurry, hequiv.1 ω]
    rw [hCeq]
    exact hζ.comp (hA.prodMk hX)
  have hZ : Measurable (networkTriplets X C Y) := measurable_networkTriplets hX hC hY
  cases m with
  | zero =>
    have hid : (permAction σ : (Fin 0 → 𝒳 × 𝒞 × ℝ) → Fin 0 → 𝒳 × 𝒞 × ℝ) = id := by
      funext z i; exact Fin.elim0 i
    rw [hid, Measure.map_id]
  | succ k =>
    let i₀ : Fin (k + 1) := 0
    let pair : Ω → (Fin (k + 1) × Fin (k + 1)) → ℝ × ℝ × 𝒳 × 𝒳 × ℝ :=
      fun ω p ↦ networkPairArray (Y ω) (X ω) (A ω) p
    let pairPerm : Ω → (Fin (k + 1) × Fin (k + 1)) → ℝ × ℝ × 𝒳 × 𝒳 × ℝ :=
      fun ω p ↦ networkPairArray (Y ω) (X ω) (A ω) (σ⁻¹ p.1, σ⁻¹ p.2)
    let extract : ((Fin (k + 1) × Fin (k + 1)) → ℝ × ℝ × 𝒳 × 𝒳 × ℝ) →
        (Fin (k + 1) → 𝒳) × Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ × (Fin (k + 1) → ℝ) :=
      fun v ↦ (fun i ↦ (v (i, i₀)).2.2.1, Matrix.of fun i j ↦ (v (i, j)).2.2.2.2,
        fun i ↦ (v (i, i₀)).1)
    let combine : (Fin (k + 1) → 𝒳) × Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ × (Fin (k + 1) → ℝ) →
        (Fin (k + 1) → 𝒳 × 𝒞 × ℝ) :=
      fun t i ↦ (t.1 i, ζ t.2.1 t.1 i, t.2.2 i)
    have hpair_meas : Measurable pair := by
      refine Measurable.of_eval fun p ↦ ?_
      exact (measurable_pi_apply p.1 |>.comp hY).prodMk
        ((measurable_pi_apply p.2 |>.comp hY).prodMk
          ((measurable_pi_apply p.1 |>.comp hX).prodMk
            ((measurable_pi_apply p.2 |>.comp hX).prodMk
              (hA.eval_matrix))))
    have hpairPerm_meas : Measurable pairPerm := by
      refine Measurable.of_eval fun p ↦ ?_
      exact (measurable_pi_apply (σ⁻¹ p.1) |>.comp hY).prodMk
        ((measurable_pi_apply (σ⁻¹ p.2) |>.comp hY).prodMk
          ((measurable_pi_apply (σ⁻¹ p.1) |>.comp hX).prodMk
            ((measurable_pi_apply (σ⁻¹ p.2) |>.comp hX).prodMk
              (hA.eval_matrix))))
    have hextract_meas : Measurable extract := by
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · refine Measurable.of_eval fun i ↦ ?_
        exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_pi_apply (i, i₀))))
      · refine Measurable.of_eval_matrix _ fun i j ↦ ?_
        exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_pi_apply (i, j)))))
      · refine Measurable.of_eval fun i ↦ ?_
        exact measurable_fst.comp (measurable_pi_apply (i, i₀))
    have hcombine_meas : Measurable combine := by
      refine Measurable.of_eval fun i ↦ ?_
      have hx : Measurable fun t :
          (Fin (k + 1) → 𝒳) × Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ × (Fin (k + 1) → ℝ) ↦ t.1 :=
        measurable_fst
      have ha : Measurable fun t :
          (Fin (k + 1) → 𝒳) × Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ × (Fin (k + 1) → ℝ) ↦ t.2.1 :=
        measurable_fst.comp measurable_snd
      have hy : Measurable fun t :
          (Fin (k + 1) → 𝒳) × Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ × (Fin (k + 1) → ℝ) ↦ t.2.2 :=
        measurable_snd.comp measurable_snd
      exact (measurable_pi_apply i |>.comp hx).prodMk
        ((measurable_pi_apply i |>.comp (hζ.comp (ha.prodMk hx))).prodMk
          (measurable_pi_apply i |>.comp hy))
    have hf_meas : Measurable (combine ∘ extract) := hcombine_meas.comp hextract_meas
    have hpush := congr_arg (Measure.map (combine ∘ extract)) (hjoint σ)
    rw [Measure.map_map hf_meas hpairPerm_meas, Measure.map_map hf_meas hpair_meas] at hpush
    have hrhs_eq : (combine ∘ extract) ∘ pair = networkTriplets X C Y := by
      funext ω i
      have hA_eq : (Matrix.of fun i j ↦ A ω i j) = A ω := rfl
      have hX_eq : (fun i ↦ X ω i) = X ω := rfl
      change (X ω i, ζ (Matrix.of fun a b ↦ A ω a b) (fun a ↦ X ω a) i, Y ω i) =
        (X ω i, C ω i, Y ω i)
      rw [hA_eq, hX_eq, ← hequiv.1 ω]
    have hlhs_ae : ((combine ∘ extract) ∘ pairPerm) =ᵐ[P]
        fun ω ↦ permAction σ (networkTriplets X C Y ω) := by
      filter_upwards [hequiv.2 σ] with ω hω
      funext i
      have hA_eq : (Matrix.of fun a b ↦ A ω (σ⁻¹ a) (σ⁻¹ b)) = permAdjMatrix σ (A ω) := by
        ext a b; simp
      have hX_eq : (fun a ↦ X ω (σ⁻¹ a)) = permAction σ (X ω) := by
        ext a; simp
      change (X ω (σ⁻¹ i),
        ζ (Matrix.of fun a b ↦ A ω (σ⁻¹ a) (σ⁻¹ b)) (fun a ↦ X ω (σ⁻¹ a)) i, Y ω (σ⁻¹ i)) =
        permAction σ (networkTriplets X C Y ω) i
      rw [hA_eq, hX_eq, ← congr_fun hω i]
      simp [permAction_apply]
    rw [Measure.map_congr hlhs_ae, hrhs_eq] at hpush
    rw [Measure.map_map (measurable_permAction σ) hZ]
    exact hpush

/-! ### Appendix C.1: C-SymmPI for Jointly Exchangeable Networks -/

/-- Network observation map (`appendix.tex:140`) revealing `((X_i, C_i, Y_i))_{1 ≤ i ≤ n}` and the
test node features `(X_{n+1}, C_{n+1})`. -/
def networkObs (n : ℕ) {𝒳 𝒞 : Type*} (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) :
    (Fin n → 𝒳 × 𝒞 × ℝ) × (𝒳 × 𝒞) :=
  (fun i ↦ z i.castSucc, ((z (Fin.last n)).1, (z (Fin.last n)).2.1))

theorem networkObs_def (n : ℕ) {𝒳 𝒞 : Type*} (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) :
    networkObs n z = (fun i ↦ z i.castSucc, ((z (Fin.last n)).1, (z (Fin.last n)).2.1)) := by
  unfold networkObs; rfl

@[simp, grind =]
theorem networkObs_apply (n : ℕ) {𝒳 𝒞 : Type*} (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) :
    networkObs n z = (fun i ↦ z i.castSucc, ((z (Fin.last n)).1, (z (Fin.last n)).2.1)) := by
  unfold networkObs; rfl

/-- Non-conformity score transformation `V(z)_i = |y_i - μhat(x_i, c_i)|` (`appendix.tex:146`). -/
def networkScoreTransform {m : ℕ} {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ)
    (z : Fin m → 𝒳 × 𝒞 × ℝ) : Fin m → ℝ :=
  fun i ↦ |(z i).2.2 - μhat ((z i).1, (z i).2.1)|

theorem networkScoreTransform_def {m : ℕ} {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ)
    (z : Fin m → 𝒳 × 𝒞 × ℝ) :
    networkScoreTransform μhat z = fun i ↦ |(z i).2.2 - μhat ((z i).1, (z i).2.1)| := by
  unfold networkScoreTransform; rfl

@[simp, grind =]
theorem networkScoreTransform_apply {m : ℕ} {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ)
    (z : Fin m → 𝒳 × 𝒞 × ℝ) (i : Fin m) :
    networkScoreTransform μhat z i = |(z i).2.2 - μhat ((z i).1, (z i).2.1)| := by
  unfold networkScoreTransform; rfl

theorem isDetEquivariant_networkScoreTransform {m : ℕ} {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ) :
    IsDetEquivariant (permAction (n := m) (Z₀ := 𝒳 × 𝒞 × ℝ))
      (permAction (n := m) (Z₀ := ℝ)) (networkScoreTransform μhat) := by
  rw [isDetEquivariant_def]
  intro g z
  ext i
  simp [permAction_apply, networkScoreTransform_apply]

theorem measurable_networkScoreTransform {m : ℕ} {𝒳 𝒞 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒞] {μhat : 𝒳 × 𝒞 → ℝ} (hμ : Measurable μhat) :
    Measurable (networkScoreTransform (m := m) μhat) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hi : Measurable fun z : Fin m → 𝒳 × 𝒞 × ℝ ↦ z i := measurable_pi_apply i
  have hxc : Measurable fun z : Fin m → 𝒳 × 𝒞 × ℝ ↦ ((z i).1, (z i).2.1) :=
    (measurable_fst.comp hi).prodMk (measurable_fst.comp (measurable_snd.comp hi))
  exact continuous_abs.measurable.comp
    ((measurable_snd.comp (measurable_snd.comp hi)).sub (hμ.comp hxc))

/-- Projection embedding `η(z_obs) = (x_{n+1}, c_{n+1})` extracting the target node features from
`networkObs n z`. -/
def networkProjEta (n : ℕ) {𝒳 𝒞 : Type*} (z_obs : (Fin n → 𝒳 × 𝒞 × ℝ) × (𝒳 × 𝒞)) : 𝒳 × 𝒞 :=
  z_obs.2

theorem networkProjEta_def (n : ℕ) {𝒳 𝒞 : Type*} :
    (networkProjEta n : ((Fin n → 𝒳 × 𝒞 × ℝ) × (𝒳 × 𝒞)) → 𝒳 × 𝒞) = Prod.snd := by
  unfold networkProjEta; rfl

@[simp, grind =]
theorem networkProjEta_apply (n : ℕ) {𝒳 𝒞 : Type*}
    (z_obs : (Fin n → 𝒳 × 𝒞 × ℝ) × (𝒳 × 𝒞)) :
    networkProjEta n z_obs = z_obs.2 := by
  unfold networkProjEta; rfl

/-- Target node feature projection `proj(z) = (x_{n+1}, c_{n+1})`. -/
def networkProj (n : ℕ) {𝒳 𝒞 : Type*} (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) : 𝒳 × 𝒞 :=
  ((z (Fin.last n)).1, (z (Fin.last n)).2.1)

theorem networkProj_def (n : ℕ) {𝒳 𝒞 : Type*} (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) :
    networkProj n z = ((z (Fin.last n)).1, (z (Fin.last n)).2.1) := by
  unfold networkProj; rfl

@[simp, grind =]
theorem networkProj_apply (n : ℕ) {𝒳 𝒞 : Type*} (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) :
    networkProj n z = ((z (Fin.last n)).1, (z (Fin.last n)).2.1) := by
  unfold networkProj; rfl

theorem measurable_networkProj (n : ℕ) {𝒳 𝒞 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒞] :
    Measurable (networkProj n : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞) := by
  have hi : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ ↦ z (Fin.last n) :=
    measurable_pi_apply (Fin.last n)
  exact (measurable_fst.comp hi).prodMk (measurable_fst.comp (measurable_snd.comp hi))

theorem projMap_networkObs_eq_networkProj (n : ℕ) {𝒳 𝒞 : Type*} :
    projMap (networkObs n) (networkProjEta n) =
      (networkProj n : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞) := by
  ext z <;> simp [projMap_apply, networkObs_apply, networkProjEta_apply, networkProj_apply]

theorem projMap_networkObs_apply (n : ℕ) {𝒳 𝒞 : Type*} (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) :
    projMap (networkObs n) (networkProjEta n) z =
      ((z (Fin.last n)).1, (z (Fin.last n)).2.1) := by
  rw [projMap_networkObs_eq_networkProj, networkProj_apply]

theorem networkProj_permAction (n : ℕ) {𝒳 𝒞 : Type*} (g : Equiv.Perm (Fin (n + 1)))
    (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) :
    networkProj n (permAction g z) =
      ((z (g⁻¹ (Fin.last n))).1, (z (g⁻¹ (Fin.last n))).2.1) := by
  simp [networkProj_apply, permAction_apply]

/-- Reduced C-SymmPI objective for network data (`appendix.tex:154`):
`(1 / (n + 1)) * ∑ i, ℓ_α(t(x_i, c_i), |y_i - μhat(x_i, c_i)|) + R(t)`. -/
noncomputable def networkCSymmpiObj (n : ℕ) {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ) (α : ℝ)
    (R : (𝒳 × 𝒞 → ℝ) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) (t : 𝒳 × 𝒞 → ℝ) : ℝ :=
  (1 / (n + 1 : ℝ)) *
    (∑ i : Fin (n + 1),
      pinballLoss α (t ((z i).1, (z i).2.1)) |(z i).2.2 - μhat ((z i).1, (z i).2.1)|) + R t

theorem networkCSymmpiObj_def (n : ℕ) {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ) (α : ℝ)
    (R : (𝒳 × 𝒞 → ℝ) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) (t : 𝒳 × 𝒞 → ℝ) :
    networkCSymmpiObj n μhat α R z t =
      (1 / (n + 1 : ℝ)) *
        (∑ i : Fin (n + 1),
          pinballLoss α (t ((z i).1, (z i).2.1)) |(z i).2.2 - μhat ((z i).1, (z i).2.1)|) +
        R t := by
  unfold networkCSymmpiObj; rfl

/-- Exact `(n + 1)! → (n + 1)` fiber reduction for network C-SymmPI (`appendix.tex:154`):
grouping permutations `g : Equiv.Perm (Fin (n + 1))` by `g⁻¹ (Fin.last n) = i` cancels `n!`. -/
theorem projCSymmpiObj_eq_networkCSymmpiObj (n : ℕ) {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ)
    (α : ℝ) (R : (𝒳 × 𝒞 → ℝ) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) (t : 𝒳 × 𝒞 → ℝ) :
    projCSymmpiObj (permAction (n := n + 1) (Z₀ := 𝒳 × 𝒞 × ℝ))
        (permAction (n := n + 1) (Z₀ := ℝ)) (networkObs n) (networkProjEta n)
        (networkScoreTransform μhat) (lastCoordProj n) α R z t =
      networkCSymmpiObj n μhat α R z t := by
  classical
  rw [projCSymmpiObj_def, cSymmpiObj_def, networkCSymmpiObj_def]
  congr 1
  have hterm :
      (∑ g : Equiv.Perm (Fin (n + 1)),
        pinballLoss α (t (projMap (networkObs n) (networkProjEta n) (permAction g z)))
          (lastCoordProj n (permAction g (networkScoreTransform μhat z)))) =
      ∑ g : Equiv.Perm (Fin (n + 1)),
        pinballLoss α (t ((z (g⁻¹ (Fin.last n))).1, (z (g⁻¹ (Fin.last n))).2.1))
          |(z (g⁻¹ (Fin.last n))).2.2 -
            μhat ((z (g⁻¹ (Fin.last n))).1, (z (g⁻¹ (Fin.last n))).2.1)| := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [projMap_networkObs_eq_networkProj, networkProj_permAction, lastCoordProj_apply,
      permAction_apply, networkScoreTransform_apply]
  have hfiber :
      (∑ g : Equiv.Perm (Fin (n + 1)),
        pinballLoss α (t ((z (g⁻¹ (Fin.last n))).1, (z (g⁻¹ (Fin.last n))).2.1))
          |(z (g⁻¹ (Fin.last n))).2.2 -
            μhat ((z (g⁻¹ (Fin.last n))).1, (z (g⁻¹ (Fin.last n))).2.1)|) =
      ∑ i : Fin (n + 1),
        ∑ _g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ (Fin.last n) = i),
          pinballLoss α (t ((z i).1, (z i).2.1)) |(z i).2.2 - μhat ((z i).1, (z i).2.1)| := by
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))))
      (g := fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ (Fin.last n))
      (f := fun g : Equiv.Perm (Fin (n + 1)) ↦
        pinballLoss α (t ((z (g⁻¹ (Fin.last n))).1, (z (g⁻¹ (Fin.last n))).2.1))
          |(z (g⁻¹ (Fin.last n))).2.2 -
            μhat ((z (g⁻¹ (Fin.last n))).1, (z (g⁻¹ (Fin.last n))).2.1)|)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun g hg ↦ ?_
    rw [(Finset.mem_filter.mp hg).2]
  have hcount :
      (∑ i : Fin (n + 1),
        ∑ _g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin (n + 1)) ↦ g⁻¹ (Fin.last n) = i),
          pinballLoss α (t ((z i).1, (z i).2.1)) |(z i).2.2 - μhat ((z i).1, (z i).2.1)|) =
      (n.factorial : ℝ) *
        ∑ i : Fin (n + 1),
          pinballLoss α (t ((z i).1, (z i).2.1)) |(z i).2.2 - μhat ((z i).1, (z i).2.1)| := by
    simp only [Finset.sum_const, nsmul_eq_mul, card_perm_inv_apply_eq n (Fin.last n) _,
      Finset.mul_sum]
  rw [hterm, hfiber, hcount, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
  push_cast
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac_ne, hn1_ne]

theorem networkCSymmpiObj_perm_invariant (n : ℕ) {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ) (α : ℝ)
    (R : (𝒳 × 𝒞 → ℝ) → ℝ) (g : Equiv.Perm (Fin (n + 1)))
    (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) (t : 𝒳 × 𝒞 → ℝ) :
    networkCSymmpiObj n μhat α R (permAction g z) t = networkCSymmpiObj n μhat α R z t := by
  rw [networkCSymmpiObj_def, networkCSymmpiObj_def]
  congr 2
  exact Fintype.sum_equiv g⁻¹ _ _ fun i ↦ by simp [permAction_apply]

theorem isCSymmpiThreshold_of_network (n : ℕ) {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ) (α : ℝ)
    (R : (𝒳 × 𝒞 → ℝ) → ℝ) {t_hat : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞 → ℝ}
    (ht_inv : ∀ (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ),
      t_hat (permAction g z) = t_hat z)
    (hopt : ∀ (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) (t : 𝒳 × 𝒞 → ℝ),
      networkCSymmpiObj n μhat α R z (t_hat z) ≤ networkCSymmpiObj n μhat α R z t) :
    IsCSymmpiThreshold (permAction (n := n + 1) (Z₀ := 𝒳 × 𝒞 × ℝ))
      (permAction (n := n + 1) (Z₀ := ℝ)) (projMap (networkObs n) (networkProjEta n))
      (networkScoreTransform μhat) (lastCoordProj n) α R t_hat := by
  rw [isCSymmpiThreshold_def]
  refine ⟨ht_inv, fun z f ε ↦ ?_⟩
  rw [← projCSymmpiObj_def, ← projCSymmpiObj_def, projCSymmpiObj_eq_networkCSymmpiObj,
    projCSymmpiObj_eq_networkCSymmpiObj]
  exact hopt z (t_hat z + ε • f)

/-- C-SymmPI prediction set for network response $y_{n+1}$ (`appendix.tex:158`):
`{y : ℝ | |y - μhat(x_{n+1}, c_{n+1})| ≤ t_hat z (x_{n+1}, c_{n+1})}`,
where `z = Fin.snoc z_obs.1 (z_obs.2.1, z_obs.2.2, y)`. -/
def networkPredictionSet (n : ℕ) {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ)
    (t_hat : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞 → ℝ)
    (z_obs : (Fin n → 𝒳 × 𝒞 × ℝ) × (𝒳 × 𝒞)) : Set ℝ :=
  {y : ℝ |
    |y - μhat z_obs.2| ≤
      t_hat (Fin.snoc z_obs.1 (z_obs.2.1, z_obs.2.2, y)) z_obs.2}

theorem networkPredictionSet_def (n : ℕ) {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ)
    (t_hat : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞 → ℝ)
    (z_obs : (Fin n → 𝒳 × 𝒞 × ℝ) × (𝒳 × 𝒞)) :
    networkPredictionSet n μhat t_hat z_obs =
      {y : ℝ |
        |y - μhat z_obs.2| ≤
          t_hat (Fin.snoc z_obs.1 (z_obs.2.1, z_obs.2.2, y)) z_obs.2} := by
  unfold networkPredictionSet; rfl

@[simp, grind =]
theorem mem_networkPredictionSet_iff (n : ℕ) {𝒳 𝒞 : Type*} (μhat : 𝒳 × 𝒞 → ℝ)
    (t_hat : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞 → ℝ)
    (z_obs : (Fin n → 𝒳 × 𝒞 × ℝ) × (𝒳 × 𝒞)) (y : ℝ) :
    y ∈ networkPredictionSet n μhat t_hat z_obs ↔
      |y - μhat z_obs.2| ≤
        t_hat (Fin.snoc z_obs.1 (z_obs.2.1, z_obs.2.2, y)) z_obs.2 := by
  unfold networkPredictionSet; rfl

theorem mem_networkPredictionSet_iff_mem_projCSymmpiSet (n : ℕ) {𝒳 𝒞 : Type*}
    (μhat : 𝒳 × 𝒞 → ℝ) (t_hat : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) :
    (z (Fin.last n)).2.2 ∈ networkPredictionSet n μhat t_hat (networkObs n z) ↔
      z ∈ projCSymmpiSet (networkObs n) (networkProjEta n)
        (networkScoreTransform μhat) (lastCoordProj n) t_hat (networkObs n z) := by
  have hsnoc : Fin.snoc (fun i : Fin n ↦ z i.castSucc)
      ((z (Fin.last n)).1, (z (Fin.last n)).2.1, (z (Fin.last n)).2.2) = z := by
    exact Fin.snoc_init_self z
  rw [mem_networkPredictionSet_iff, mem_projCSymmpiSet_self_iff, networkObs_apply, hsnoc,
    projMap_networkObs_apply, lastCoordProj_apply, networkScoreTransform_apply]

theorem indicator_mem_networkPredictionSet_eq_covIndicator (n : ℕ) {𝒳 𝒞 : Type*}
    (μhat : 𝒳 × 𝒞 → ℝ) (t_hat : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) :
    ({z' : Fin (n + 1) → 𝒳 × 𝒞 × ℝ |
        (z' (Fin.last n)).2.2 ∈ networkPredictionSet n μhat t_hat (networkObs n z')}.indicator
        (fun _ ↦ (1 : ℝ)) z) =
      covIndicator (networkObs n)
        (projCSymmpiSet (networkObs n) (networkProjEta n) (networkScoreTransform μhat)
          (lastCoordProj n) t_hat) z := by
  have hset :
      {z' : Fin (n + 1) → 𝒳 × 𝒞 × ℝ |
        (z' (Fin.last n)).2.2 ∈ networkPredictionSet n μhat t_hat (networkObs n z')} =
      covSet (networkObs n)
        (projCSymmpiSet (networkObs n) (networkProjEta n) (networkScoreTransform μhat)
          (lastCoordProj n) t_hat) := by
    ext z'
    exact (mem_networkPredictionSet_iff_mem_projCSymmpiSet n μhat t_hat z').trans
      (mem_covSet_iff _ _ z').symm
  rw [hset, covIndicator_apply]

/-- Near-conditional coverage guarantee for C-SymmPI on jointly exchangeable network data
(`appendix.tex:140-161`), deduced directly from `projCSymmpi_near_conditional_coverage` (Corollary
3.1) and `networkTriplets_exchangeable_of_jointlyExchangeable` (Lunde–Levina–Zhu Theorem 1). -/
theorem network_near_conditional_coverage (n : ℕ) {Ω 𝒳 𝒞 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒞] (P : Measure Ω)
    (Y : Ω → Fin (n + 1) → ℝ) (X : Ω → Fin (n + 1) → 𝒳)
    (A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (C : Ω → Fin (n + 1) → 𝒞)
    (ζ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → (Fin (n + 1) → 𝒳) → Fin (n + 1) → 𝒞)
    (hY : Measurable Y) (hX : Measurable X) (hA : Measurable A)
    (hζ : Measurable (Function.uncurry ζ))
    (hjoint : IsJointlyExchangeableNetwork P Y X A)
    (hequivStat : IsEquivariantNetworkStat P A X C ζ)
    (μhat : 𝒳 × 𝒞 → ℝ) (α : ℝ) {R : (𝒳 × 𝒞 → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    {t_hat : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞 → ℝ}
    (ht_inv : ∀ (g : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ),
      t_hat (permAction g z) = t_hat z)
    (hopt : ∀ (z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ) (t : 𝒳 × 𝒞 → ℝ),
      networkCSymmpiObj n μhat α R z (t_hat z) ≤ networkCSymmpiObj n μhat α R z t)
    (f : 𝒳 × 𝒞 → ℝ)
    (hres_int : Integrable (fun z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ ↦
      f ((z (Fin.last n)).1, (z (Fin.last n)).2.1) *
        (({z' : Fin (n + 1) → 𝒳 × 𝒞 × ℝ |
          (z' (Fin.last n)).2.2 ∈
            networkPredictionSet n μhat t_hat (networkObs n z')}.indicator
          (fun _ ↦ (1 : ℝ)) z) - (1 - α))) (P.map (networkTriplets X C Y)))
    (hdir_int : Integrable (fun z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ ↦ dirDeriv R (t_hat z) f)
      (P.map (networkTriplets X C Y)))
    (hitp_int : Integrable (fun z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ ↦
      if |(z (Fin.last n)).2.2 - μhat ((z (Fin.last n)).1, (z (Fin.last n)).2.1)| =
          t_hat z ((z (Fin.last n)).1, (z (Fin.last n)).2.1) then
        |f ((z (Fin.last n)).1, (z (Fin.last n)).2.1)| else 0)
      (P.map (networkTriplets X C Y))) :
    |∫ z, f ((z (Fin.last n)).1, (z (Fin.last n)).2.1) *
        (({z' : Fin (n + 1) → 𝒳 × 𝒞 × ℝ |
          (z' (Fin.last n)).2.2 ∈
            networkPredictionSet n μhat t_hat (networkObs n z')}.indicator
          (fun _ ↦ (1 : ℝ)) z) - (1 - α)) ∂(P.map (networkTriplets X C Y))| ≤
      penaltyError (P.map (networkTriplets X C Y)) R t_hat f +
        interpError (P.map (networkTriplets X C Y)) (networkProj n)
          (networkScoreTransform μhat) (lastCoordProj n) t_hat f := by
  have hexch := networkTriplets_exchangeable_of_jointlyExchangeable P Y X A C ζ
    hY hX hA hζ hjoint hequivStat
  have hcov := projCSymmpi_near_conditional_coverage (P.map (networkTriplets X C Y))
    (permAction (n := n + 1) (Z₀ := 𝒳 × 𝒞 × ℝ)) (permAction (n := n + 1) (Z₀ := ℝ))
    (networkObs n) (networkProjEta n) (networkScoreTransform μhat) (lastCoordProj n) α hR
    hexch (isDetEquivariant_networkScoreTransform μhat)
    (isCSymmpiThreshold_of_network n μhat α R ht_inv hopt)
    (fun g ↦ (measurable_permAction g).aemeasurable) f
  simp only [projMap_networkObs_eq_networkProj, networkProj_apply, lastCoordProj_apply,
    networkScoreTransform_apply, ← indicator_mem_networkPredictionSet_eq_covIndicator] at hcov
  exact hcov hres_int hdir_int hitp_int

/-! ### Appendix C.3: Network Data Beyond Joint Exchangeability (Lunde–Levina–Zhu Prop. 2) -/

/-- Pairwise node array `V_{ij} = (Y_i, Y_j, X_i, X_j)` when the adjacency matrix `A` is fixed
and known (`appendix.tex:218`). -/
def networkAutPairArray {m : ℕ} {𝒳 : Type*} (Y : Fin m → ℝ) (X : Fin m → 𝒳)
    (p : Fin m × Fin m) : ℝ × ℝ × 𝒳 × 𝒳 :=
  (Y p.1, Y p.2, X p.1, X p.2)

theorem networkAutPairArray_def {m : ℕ} {𝒳 : Type*} (Y : Fin m → ℝ) (X : Fin m → 𝒳)
    (p : Fin m × Fin m) :
    networkAutPairArray Y X p = (Y p.1, Y p.2, X p.1, X p.2) := by
  unfold networkAutPairArray; rfl

@[simp, grind =]
theorem networkAutPairArray_apply {m : ℕ} {𝒳 : Type*} (Y : Fin m → ℝ) (X : Fin m → 𝒳)
    (p : Fin m × Fin m) :
    networkAutPairArray Y X p = (Y p.1, Y p.2, X p.1, X p.2) := by
  unfold networkAutPairArray; rfl

/-- Automorphism invariance of network data for fixed adjacency matrix `A` (Assumption C.3,
`appendix.tex:220-226`). -/
def IsAutInvariantNetwork {m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Measure Ω)
    (Y : Ω → Fin m → ℝ) (X : Ω → Fin m → 𝒳) : Prop :=
  ∀ g : matrixAutSubgroup A,
    P.map (fun ω (p : Fin m × Fin m) ↦
      networkAutPairArray (Y ω) (X ω) (g.1⁻¹ p.1, g.1⁻¹ p.2)) =
    P.map (fun ω p ↦ networkAutPairArray (Y ω) (X ω) p)

theorem isAutInvariantNetwork_def {m : ℕ} {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Measure Ω)
    (Y : Ω → Fin m → ℝ) (X : Ω → Fin m → 𝒳) :
    IsAutInvariantNetwork A P Y X ↔
      ∀ g : matrixAutSubgroup A,
        P.map (fun ω (p : Fin m × Fin m) ↦
          networkAutPairArray (Y ω) (X ω) (g.1⁻¹ p.1, g.1⁻¹ p.2)) =
        P.map (fun ω p ↦ networkAutPairArray (Y ω) (X ω) p) :=
  Iff.rfl

/-- Automorphism equivariance of network statistics for fixed adjacency matrix `A` (Assumption
C.4, `appendix.tex:228-234`). -/
def IsAutEquivariantNetworkStat {m : ℕ} {Ω 𝒳 𝒞 : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Measure Ω) (X : Ω → Fin m → 𝒳)
    (C : Ω → Fin m → 𝒞) (ζ : (Fin m → 𝒳) → Fin m → 𝒞) : Prop :=
  (∀ ω, C ω = ζ (X ω)) ∧
    ∀ g : matrixAutSubgroup A, ∀ᵐ ω ∂P,
      permAction g.1 (C ω) = ζ (permAction g.1 (X ω))

theorem isAutEquivariantNetworkStat_def {m : ℕ} {Ω 𝒳 𝒞 : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Measure Ω) (X : Ω → Fin m → 𝒳)
    (C : Ω → Fin m → 𝒞) (ζ : (Fin m → 𝒳) → Fin m → 𝒞) :
    IsAutEquivariantNetworkStat A P X C ζ ↔
      (∀ ω, C ω = ζ (X ω)) ∧
        ∀ g : matrixAutSubgroup A, ∀ᵐ ω ∂P,
          permAction g.1 (C ω) = ζ (permAction g.1 (X ω)) :=
  Iff.rfl

/-- Any `S_m`-equivariant network statistic evaluated at a fixed adjacency matrix `A`
automatically satisfies `IsAutEquivariantNetworkStat A`. -/
theorem isAutEquivariantNetworkStat_of_equivariant {m : ℕ} {Ω 𝒳 𝒞 : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Measure Ω) (X : Ω → Fin m → 𝒳)
    (C : Ω → Fin m → 𝒞) (ζ : Matrix (Fin m) (Fin m) ℝ → (Fin m → 𝒳) → Fin m → 𝒞)
    (hC : ∀ ω, C ω = ζ A (X ω))
    (hequiv : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → 𝒳),
      permAction σ (ζ A x) = ζ (permAdjMatrix σ A) (permAction σ x)) :
    IsAutEquivariantNetworkStat A P X C (ζ A) := by
  refine ⟨hC, fun ⟨g, hg⟩ ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
  rw [hC ω, hequiv g (X ω), mem_matrixAutSubgroup_iff.mp hg]

/-- `neighborCovAvg A` satisfies Assumption C.4 (`IsAutEquivariantNetworkStat A`) for any fixed
adjacency matrix `A`. -/
theorem isAutEquivariantNetworkStat_neighborCovAvg {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Measure Ω) (X : Ω → Fin m → ℝ) :
    IsAutEquivariantNetworkStat A P X (fun ω ↦ neighborCovAvg A (X ω)) (neighborCovAvg A) := by
  refine isAutEquivariantNetworkStat_of_equivariant A P X (fun ω ↦ neighborCovAvg A (X ω))
    neighborCovAvg (fun _ ↦ rfl) fun σ x ↦ ?_
  ext i
  rw [permAction_apply, neighborCovAvg_permAdjMatrix]

/-- **Lunde–Levina–Zhu Proposition 2** (`appendix.tex:235`, citing Lunde, Levina, Zhu 2023
Proposition 2): under Assumptions C.3 (`IsAutInvariantNetwork`) and C.4
(`IsAutEquivariantNetworkStat`), together with measurability of `Y`, `X`, and `ζ`, the triplet
vector `(X_i, C_i, Y_i)_{1 ≤ i ≤ m}` is `matrixAutSubgroup A`-distributionally invariant under
`permAction`. -/
theorem networkTriplets_autInvariant_of_autNetwork {m : ℕ} {Ω 𝒳 𝒞 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Measure Ω)
    (Y : Ω → Fin m → ℝ) (X : Ω → Fin m → 𝒳) (C : Ω → Fin m → 𝒞)
    (ζ : (Fin m → 𝒳) → Fin m → 𝒞)
    (hY : Measurable Y) (hX : Measurable X) (hζ : Measurable ζ)
    (haut : IsAutInvariantNetwork A P Y X)
    (hequiv : IsAutEquivariantNetworkStat A P X C ζ) :
    IsDistInvariant (fun (g : matrixAutSubgroup A) z ↦ permAction g.1 z)
      (P.map (networkTriplets X C Y)) := by
  rw [isDistInvariant_def]
  intro g
  have hC : Measurable C := by
    have hCeq : C = fun ω ↦ ζ (X ω) := by
      ext ω i
      exact congr_fun (hequiv.1 ω) i
    rw [hCeq]
    exact hζ.comp hX
  have hZ : Measurable (networkTriplets X C Y) := measurable_networkTriplets hX hC hY
  cases m with
  | zero =>
    have hid : (permAction g.1 : (Fin 0 → 𝒳 × 𝒞 × ℝ) → Fin 0 → 𝒳 × 𝒞 × ℝ) = id := by
      funext z i; exact Fin.elim0 i
    rw [hid, Measure.map_id]
  | succ k =>
    let i₀ : Fin (k + 1) := 0
    let pair : Ω → (Fin (k + 1) × Fin (k + 1)) → ℝ × ℝ × 𝒳 × 𝒳 :=
      fun ω p ↦ networkAutPairArray (Y ω) (X ω) p
    let pairPerm : Ω → (Fin (k + 1) × Fin (k + 1)) → ℝ × ℝ × 𝒳 × 𝒳 :=
      fun ω p ↦ networkAutPairArray (Y ω) (X ω) (g.1⁻¹ p.1, g.1⁻¹ p.2)
    let extract : ((Fin (k + 1) × Fin (k + 1)) → ℝ × ℝ × 𝒳 × 𝒳) →
        (Fin (k + 1) → 𝒳) × (Fin (k + 1) → ℝ) :=
      fun v ↦ (fun i ↦ (v (i, i₀)).2.2.1, fun i ↦ (v (i, i₀)).1)
    let combine : (Fin (k + 1) → 𝒳) × (Fin (k + 1) → ℝ) → (Fin (k + 1) → 𝒳 × 𝒞 × ℝ) :=
      fun t i ↦ (t.1 i, ζ t.1 i, t.2 i)
    have hpair_meas : Measurable pair := by
      refine Measurable.of_eval fun p ↦ ?_
      exact (measurable_pi_apply p.1 |>.comp hY).prodMk
        ((measurable_pi_apply p.2 |>.comp hY).prodMk
          ((measurable_pi_apply p.1 |>.comp hX).prodMk (measurable_pi_apply p.2 |>.comp hX)))
    have hpairPerm_meas : Measurable pairPerm := by
      refine Measurable.of_eval fun p ↦ ?_
      exact (measurable_pi_apply (g.1⁻¹ p.1) |>.comp hY).prodMk
        ((measurable_pi_apply (g.1⁻¹ p.2) |>.comp hY).prodMk
          ((measurable_pi_apply (g.1⁻¹ p.1) |>.comp hX).prodMk
            (measurable_pi_apply (g.1⁻¹ p.2) |>.comp hX)))
    have hextract_meas : Measurable extract := by
      refine Measurable.prodMk ?_ ?_
      · refine Measurable.of_eval fun i ↦ ?_
        exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_pi_apply (i, i₀))))
      · refine Measurable.of_eval fun i ↦ ?_
        exact measurable_fst.comp (measurable_pi_apply (i, i₀))
    have hcombine_meas : Measurable combine := by
      refine Measurable.of_eval fun i ↦ ?_
      exact (measurable_pi_apply i |>.comp measurable_fst).prodMk
        ((measurable_pi_apply i |>.comp (hζ.comp measurable_fst)).prodMk
          (measurable_pi_apply i |>.comp measurable_snd))
    have hf_meas : Measurable (combine ∘ extract) := hcombine_meas.comp hextract_meas
    have hpush := congr_arg (Measure.map (combine ∘ extract)) (haut g)
    rw [Measure.map_map hf_meas hpairPerm_meas, Measure.map_map hf_meas hpair_meas] at hpush
    have hrhs_eq : (combine ∘ extract) ∘ pair = networkTriplets X C Y := by
      funext ω i
      have hX_eq : (fun a ↦ X ω a) = X ω := rfl
      change (X ω i, ζ (fun a ↦ X ω a) i, Y ω i) = (X ω i, C ω i, Y ω i)
      rw [hX_eq, ← hequiv.1 ω]
    have hlhs_ae : ((combine ∘ extract) ∘ pairPerm) =ᵐ[P]
        fun ω ↦ permAction g.1 (networkTriplets X C Y ω) := by
      filter_upwards [hequiv.2 g] with ω hω
      funext i
      have hX_eq : (fun a ↦ X ω (g.1⁻¹ a)) = permAction g.1 (X ω) := by
        ext a; simp
      change (X ω (g.1⁻¹ i), ζ (fun a ↦ X ω (g.1⁻¹ a)) i, Y ω (g.1⁻¹ i)) =
        permAction g.1 (networkTriplets X C Y ω) i
      rw [hX_eq, ← congr_fun hω i]
      simp [permAction_apply]
    rw [Measure.map_congr hlhs_ae, hrhs_eq] at hpush
    rw [Measure.map_map (measurable_permAction g.1) hZ]
    exact hpush

/-- **SymmPI marginal coverage beyond joint exchangeability** (`appendix.tex:235`): under
Assumptions C.3 and C.4, any `Aut(A)`-equivariant measurable transformation `V` and measurable
test function `ψ` achieve at least `1 - α` marginal coverage with the `Aut(A)` orbit-quantile
threshold. -/
theorem networkAut_symmpi_marginal_coverage {n : ℕ} {Ω 𝒳 𝒞 Ztilde : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒞] [MeasurableSpace Ztilde]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) [Fintype (matrixAutSubgroup A)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin (n + 1) → ℝ) (X : Ω → Fin (n + 1) → 𝒳) (C : Ω → Fin (n + 1) → 𝒞)
    (ζ : (Fin (n + 1) → 𝒳) → Fin (n + 1) → 𝒞)
    (hY : Measurable Y) (hX : Measurable X) (hζ : Measurable ζ)
    (haut : IsAutInvariantNetwork A P Y X)
    (hequivStat : IsAutEquivariantNetworkStat A P X C ζ)
    (ρtilde : matrixAutSubgroup A → Ztilde → Ztilde)
    (hact : ∀ g₁ g₂ : matrixAutSubgroup A, ∀ w : Ztilde,
      ρtilde (g₁ * g₂) w = ρtilde g₁ (ρtilde g₂ w))
    (V : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → Ztilde) (ψ : Ztilde → ℝ) (α : ℝ)
    (hV : Measurable V) (hψ : Measurable ψ)
    (hψ_comp : ∀ g : matrixAutSubgroup A, Measurable fun w : Ztilde ↦ ψ (ρtilde g w))
    (hV_equiv : IsDetEquivariant (fun (g : matrixAutSubgroup A) z ↦ permAction g.1 z) ρtilde V)
    (hα : 0 < α) :
    1 - α ≤
      (P.map (networkTriplets X C Y)).real
        {z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ |
          z ∈ symmpiPredictionSet (networkObs n) V ψ (orbitQuantile ρtilde ψ α)
            (networkObs n z)} := by
  have hC : Measurable C := by
    have hCeq : C = fun ω ↦ ζ (X ω) := by
      ext ω i
      exact congr_fun (hequivStat.1 ω) i
    rw [hCeq]
    exact hζ.comp hX
  have hZ : Measurable (networkTriplets X C Y) := measurable_networkTriplets hX hC hY
  have : IsProbabilityMeasure (P.map (networkTriplets X C Y)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hdist := networkTriplets_autInvariant_of_autNetwork A P Y X C ζ hY hX hζ haut hequivStat
  exact symmpiPredictionSet_orbitQuantile_marginal_coverage (P.map (networkTriplets X C Y))
    (fun (g : matrixAutSubgroup A) z ↦ permAction g.1 z) ρtilde hact (networkObs n) V ψ α
    (fun g ↦ measurable_permAction g.1) hV hψ hψ_comp hdist hV_equiv hα

/-- Specialization of `networkAut_symmpi_marginal_coverage` to the coordinatewise absolute
residual transform `V = networkScoreTransform μhat` and `ψ = lastCoordProj n`. -/
theorem networkAut_symmpi_absResidual_marginal_coverage {n : ℕ} {Ω 𝒳 𝒞 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) [Fintype (matrixAutSubgroup A)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin (n + 1) → ℝ) (X : Ω → Fin (n + 1) → 𝒳) (C : Ω → Fin (n + 1) → 𝒞)
    (ζ : (Fin (n + 1) → 𝒳) → Fin (n + 1) → 𝒞)
    (hY : Measurable Y) (hX : Measurable X) (hζ : Measurable ζ)
    (haut : IsAutInvariantNetwork A P Y X)
    (hequivStat : IsAutEquivariantNetworkStat A P X C ζ)
    (μhat : 𝒳 × 𝒞 → ℝ) (hμ : Measurable μhat) (α : ℝ) (hα : 0 < α) :
    1 - α ≤
      (P.map (networkTriplets X C Y)).real
        {z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ |
          z ∈ symmpiPredictionSet (networkObs n) (networkScoreTransform μhat) (lastCoordProj n)
            (orbitQuantile (fun (g : matrixAutSubgroup A) w ↦ permAction g.1 w)
              (lastCoordProj n) α)
            (networkObs n z)} := by
  refine networkAut_symmpi_marginal_coverage A P Y X C ζ hY hX hζ haut hequivStat
    (fun (g : matrixAutSubgroup A) w ↦ permAction g.1 w)
    (fun g₁ g₂ w ↦ permAction_mul g₁.1 g₂.1 w)
    (networkScoreTransform μhat) (lastCoordProj n) α
    (measurable_networkScoreTransform hμ)
    (by
      have heq : (lastCoordProj n : (Fin (n + 1) → ℝ) → ℝ) = fun w ↦ w (Fin.last n) := by
        ext w; simp [lastCoordProj_apply]
      rw [heq]
      exact measurable_pi_apply (Fin.last n))
    (fun g ↦ by
      have heq : (fun w : Fin (n + 1) → ℝ ↦ lastCoordProj n (permAction g.1 w)) =
          fun w ↦ w (g.1⁻¹ (Fin.last n)) := by
        ext w; simp [lastCoordProj_apply, permAction_apply]
      rw [heq]
      exact measurable_pi_apply (g.1⁻¹ (Fin.last n)))
    ?_ hα
  rw [isDetEquivariant_def]
  intro g z
  exact (isDetEquivariant_def _ _ _).mp (isDetEquivariant_networkScoreTransform μhat) g.1 z

/-- **C-SymmPI near-conditional coverage beyond joint exchangeability** (`appendix.tex:235`):
under Assumptions C.3 and C.4, applying `projCSymmpi_near_conditional_coverage` with the
automorphism group `matrixAutSubgroup A` yields near-conditional coverage for any
`Aut(A)`-equivariant transformation `V` and test function `f : 𝒳 × 𝒞 → ℝ`. -/
theorem networkAut_cSymmpi_near_conditional_coverage {n : ℕ} {Ω 𝒳 𝒞 Ztilde : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒞]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) [Fintype (matrixAutSubgroup A)]
    (P : Measure Ω)
    (Y : Ω → Fin (n + 1) → ℝ) (X : Ω → Fin (n + 1) → 𝒳) (C : Ω → Fin (n + 1) → 𝒞)
    (ζ : (Fin (n + 1) → 𝒳) → Fin (n + 1) → 𝒞)
    (hY : Measurable Y) (hX : Measurable X) (hζ : Measurable ζ)
    (haut : IsAutInvariantNetwork A P Y X)
    (hequivStat : IsAutEquivariantNetworkStat A P X C ζ)
    (ρtilde : matrixAutSubgroup A → Ztilde → Ztilde)
    (V : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → Ztilde) (ψ : Ztilde → ℝ) (α : ℝ)
    {R : (𝒳 × 𝒞 → ℝ) → ℝ} (hR : IsConvexDirDiff R)
    (hV_equiv : IsDetEquivariant (fun (g : matrixAutSubgroup A) z ↦ permAction g.1 z) ρtilde V)
    {t_hat : (Fin (n + 1) → 𝒳 × 𝒞 × ℝ) → 𝒳 × 𝒞 → ℝ}
    (ht : IsCSymmpiThreshold (fun (g : matrixAutSubgroup A) z ↦ permAction g.1 z)
      ρtilde (networkProj n) V ψ α R t_hat)
    (f : 𝒳 × 𝒞 → ℝ)
    (hres_int : Integrable (fun z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ ↦
      f (networkProj n z) *
        (covIndicator (networkObs n)
          (projCSymmpiSet (networkObs n) (networkProjEta n) V ψ t_hat) z - (1 - α)))
      (P.map (networkTriplets X C Y)))
    (hdir_int : Integrable (fun z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ ↦ dirDeriv R (t_hat z) f)
      (P.map (networkTriplets X C Y)))
    (hitp_int : Integrable (fun z : Fin (n + 1) → 𝒳 × 𝒞 × ℝ ↦
      if ψ (V z) = t_hat z (networkProj n z) then |f (networkProj n z)| else 0)
      (P.map (networkTriplets X C Y))) :
    |∫ z, f (networkProj n z) *
        (covIndicator (networkObs n)
          (projCSymmpiSet (networkObs n) (networkProjEta n) V ψ t_hat) z - (1 - α))
        ∂(P.map (networkTriplets X C Y))| ≤
      penaltyError (P.map (networkTriplets X C Y)) R t_hat f +
        interpError (P.map (networkTriplets X C Y)) (networkProj n) V ψ t_hat f := by
  have : Nonempty (matrixAutSubgroup A) := ⟨⟨1, (matrixAutSubgroup A).one_mem⟩⟩
  have hdist := networkTriplets_autInvariant_of_autNetwork A P Y X C ζ hY hX hζ haut hequivStat
  have hcov := projCSymmpi_near_conditional_coverage (P.map (networkTriplets X C Y))
    (fun (g : matrixAutSubgroup A) z ↦ permAction g.1 z) ρtilde (networkObs n)
    (networkProjEta n) V ψ α hR hdist hV_equiv
    (by simpa [projMap_networkObs_eq_networkProj] using ht)
    (fun g ↦ (measurable_permAction g.1).aemeasurable) f
  simp only [projMap_networkObs_eq_networkProj] at hcov
  exact hcov hres_int hdir_int hitp_int

/-! ### Non-Vacuity Witness for Appendix B and C.3 (`K_{1,3}` Star Graph) -/

/-- Non-degenerate intended-domain witness on the 4-vertex star graph `K_{1,3}` (`star4AdjMatrix ℝ`)
verifying joint satisfiability of `Aut(A)` non-triviality, 1-layer `mpgnn` equivariance,
Assumptions C.3–C.4 (`IsAutInvariantNetwork` and `IsAutEquivariantNetworkStat` with
`neighborCovAvg`), Lunde–Levina–Zhu Proposition 2, and `networkAut_symmpi_marginal_coverage`. -/
theorem exists_network_aut_joint_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := star4AdjMatrix ℝ
    let Ω := Fin 4 → Bool
    let P : Measure Ω := (16 : ℝ≥0∞)⁻¹ • ∑ ω : Ω, Measure.dirac ω
    let X : Ω → Fin 4 → ℝ := fun ω i ↦ if ω i then 1 else 0
    let Y : Ω → Fin 4 → ℝ := fun ω i ↦ (if ω i then 1 else 0) + neighborCovAvg A (X ω) i
    let C : Ω → Fin 4 → ℝ := fun ω ↦ neighborCovAvg A (X ω)
    let lam₀ : Fin 1 → ℝ → ℝ → ℝ := fun _ x m ↦ x + m
    let lam₁ : Fin 1 → ℝ → ℝ → ℝ := fun _ x y ↦ x * y
    ∃ (g : matrixAutSubgroup A), g.1 ≠ 1 ∧
      IsProbabilityMeasure P ∧
      IsDetEquivariant (fun h : matrixAutSubgroup A ↦ permAction h.1)
        (fun h : matrixAutSubgroup A ↦ permAction h.1) (mpgnn A lam₀ lam₁) ∧
      IsAutInvariantNetwork A P Y X ∧
      IsAutEquivariantNetworkStat A P X C (neighborCovAvg A) ∧
      IsDistInvariant (fun (h : matrixAutSubgroup A) z ↦ permAction h.1 z)
        (P.map (networkTriplets X C Y)) := by
  classical
  intro A Ω P X Y C lam₀ lam₁
  have hg_mem : Equiv.swap (1 : Fin 4) 2 ∈ matrixAutSubgroup A :=
    star4AdjMatrix_aut_examples.1
  have hg_ne : (⟨Equiv.swap (1 : Fin 4) 2, hg_mem⟩ : matrixAutSubgroup A).1 ≠ 1 := by
    intro h
    have h12 : (Equiv.swap (1 : Fin 4) 2) 1 = (1 : Equiv.Perm (Fin 4)) 1 :=
      congr_arg (fun σ : Equiv.Perm (Fin 4) ↦ σ 1) h
    have hne : (Equiv.swap (1 : Fin 4) 2) 1 ≠ (1 : Equiv.Perm (Fin 4)) 1 := by decide
    exact hne h12
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, smul_eq_mul]
    have hsum : (∑ ω : Ω, Measure.dirac ω) Set.univ = 16 := by
      simp [Ω]
    rw [hsum]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hmpgnn : IsDetEquivariant (fun h : matrixAutSubgroup A ↦ permAction h.1)
      (fun h : matrixAutSubgroup A ↦ permAction h.1) (mpgnn A lam₀ lam₁) :=
    isDetEquivariant_mpgnn A lam₀ lam₁
  have hX_meas : Measurable X := Measurable.of_discrete
  have hY_meas : Measurable Y := Measurable.of_discrete
  have hζ_meas : Measurable (neighborCovAvg A) := measurable_neighborCovAvg A
  have haut : IsAutInvariantNetwork A P Y X := by
    rw [isAutInvariantNetwork_def]
    intro ⟨h, hh⟩
    have hXperm : ∀ ω : Ω, X (permAction h ω) = permAction h (X ω) := fun ω ↦ by
      ext i; simp [X, permAction_apply]
    have hYperm : ∀ (ω : Ω) (i : Fin 4), Y (permAction h ω) i = Y ω (h⁻¹ i) := fun ω i ↦ by
      change (if permAction h ω i then (1 : ℝ) else 0) +
          neighborCovAvg A (X (permAction h ω)) i =
        (if ω (h⁻¹ i) then (1 : ℝ) else 0) + neighborCovAvg A (X ω) (h⁻¹ i)
      rw [hXperm ω, ← mem_matrixAutSubgroup_iff.mp hh, neighborCovAvg_permAdjMatrix,
        mem_matrixAutSubgroup_iff.mp hh]
      simp [permAction_apply]
    have hpair_eq : ∀ ω : Ω,
        (fun p : Fin 4 × Fin 4 ↦ networkAutPairArray (Y (permAction h ω)) (X (permAction h ω)) p) =
        (fun p : Fin 4 × Fin 4 ↦
          networkAutPairArray (Y ω) (X ω) (h⁻¹ p.1, h⁻¹ p.2)) := fun ω ↦ by
      ext p
      · exact hYperm ω p.1
      · exact hYperm ω p.2
      · simp [X, permAction_apply]
      · simp [X, permAction_apply]
    have hm1 : Measurable (fun ω (p : Fin 4 × Fin 4) ↦
        networkAutPairArray (Y ω) (X ω) (h⁻¹ p.1, h⁻¹ p.2)) := Measurable.of_discrete
    have hm2 : Measurable (fun ω (p : Fin 4 × Fin 4) ↦
        networkAutPairArray (Y ω) (X ω) p) := Measurable.of_discrete
    have hsum_eval : ∀ (t : Finset Ω) (f : Ω → Measure Ω) (E : Set Ω),
        (∑ ω ∈ t, f ω) E = ∑ ω ∈ t, f ω E := fun t f E ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
    ext s hs
    rw [Measure.map_apply hm1 hs, Measure.map_apply hm2 hs]
    simp only [P, smul_apply, smul_eq_mul, hsum_eval]
    congr 1
    refine Fintype.sum_equiv
      { toFun := fun ω ↦ permAction h ω
        invFun := fun ω ↦ permAction h⁻¹ ω
        left_inv := fun ω ↦ permAction_inv_self h ω
        right_inv := fun ω ↦ permAction_self_inv h ω } _ _ fun ω ↦ ?_
    simp only [Equiv.coe_fn_mk, Measure.dirac_apply' _ (hm1 hs),
      Measure.dirac_apply' _ (hm2 hs), Set.indicator, Set.mem_preimage, hpair_eq ω,
      Pi.one_apply]
  have hequivStat : IsAutEquivariantNetworkStat A P X C (neighborCovAvg A) :=
    isAutEquivariantNetworkStat_neighborCovAvg A P X
  exact ⟨⟨Equiv.swap (1 : Fin 4) 2, hg_mem⟩, hg_ne, hP, hmpgnn, haut, hequivStat,
    networkTriplets_autInvariant_of_autNetwork A P Y X C (neighborCovAvg A)
      hY_meas hX_meas hζ_meas haut hequivStat⟩

end Papers.arxiv_2605_17934
