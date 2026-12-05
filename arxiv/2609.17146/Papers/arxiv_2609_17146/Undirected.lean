module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Fabio Fagnani, Stephane
   Durand, "Intervention problems in the Linear Threshold Model: a general formulation and new
   results", arXiv:2609.17146, https://arxiv.org/abs/2609.17146. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17146.Model

/-!
# Undirected Linear Threshold Conservation Laws and Reversal Duality

This module develops the theory of the unit-linear Least-Cost Influence Problem (LCIS) in the
Linear Threshold Model (LTM) over undirected weighted networks:

1. **Undirected weight matrices and simple-graph bridge**:
   `IsUndirectedWeightMatrix` packages entrywise nonnegativity, symmetry, and zero
   diagonal (`W i i = 0`), bridging directly to `SimpleGraph.adjMatrix ℝ`.
2. **Conservation of endogenous activated weight and minimal shifts**:
   on any symmetric loopless matrix `W`, every activation permutation `σ` achieves the same total
   endogenous weight `(1 / 2) * ∑ i, W.outWeight i`, making `maxActivatedWeight W` constant across
   all permutations and fixing `∑ i, minInterventionVec W θ σ i`.
3. **Permutation reversal and complementary thresholds**:
   the order-reversing involution `reversePerm` satisfies
   `activatedWeight W (reversePerm σ) i = W.outWeight i - activatedWeight W σ i` on every loopless
   matrix, negating `minInterventionVec` when passing from `θ` to `1 - θ`.
4. **Dual permutation cost and optimal reversal duality**:
   comparing `lcisPermCost W (1 - θ) (reversePerm σ)` with `lcisPermCost W θ σ` yields the affine
   duality between `lcisOptimalCost W θ` and `lcisOptimalCost W (1 - θ)` and the exact bijection
   between `lcisOptimalPerms W θ` and `lcisOptimalPerms W (1 - θ)`.

## Main declarations

- **Undirected weight matrices and simple-graph bridge**:
  - `IsUndirectedWeightMatrix`,
    `isUndirectedWeightMatrix_adjMatrix`.
- **Conservation law on symmetric loopless matrices**:
  - `sum_activatedWeight_eq_half_sum_outWeight`,
    `maxActivatedWeight_eq_half_sum_outWeight`,
    `sum_activatedWeight_eq_maxActivatedWeight`,
    `sum_minInterventionVec_eq`,
    `maxActivatedWeight_adjMatrix`.
- **Reversed permutations and loopless weight complementation**:
  - `reversePerm`, `reversePermEquiv`,
    `activatedWeight_add_activatedWeight_reversePerm`,
    `activatedWeight_reversePerm`,
    `minInterventionVec_one_sub_reversePerm`.
- **Dual permutation cost under complementary thresholds**:
  - `lcisPermCost_one_sub_reversePerm_of_diag_zero`,
    `lcisPermCost_one_sub_reversePerm`,
    `lcisPermCost_one_sub_reversePerm_eq_sub_sum`.
- **Optimal reversal duality and sign-transposition counterexample**:
  - `lcisOptimalCost_one_sub`,
    `lcisOptimalCost_eq_one_sub_add`,
    `lcisOptimalCost_eq_one_sub_add_sum`,
    `mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub`,
    `lcisOptimalPerms_one_sub`,
    `exists_cycleGraph_three_reversal_sign_counterexample`.

## Source correspondence

- `Mitter-arxiv.tex`:
  - Section 2 (`\label{sec:model}`, lines 218–225) and Section 5 opening (lines 471–474):
    `IsUndirectedWeightMatrix`,
    `isUndirectedWeightMatrix_adjMatrix`.
  - Section 5, Proposition 5.1 (`\label{lemma:equalize}`, lines 475–490):
    `sum_activatedWeight_eq_half_sum_outWeight`,
    `maxActivatedWeight_eq_half_sum_outWeight`,
    `sum_activatedWeight_eq_maxActivatedWeight`,
    `sum_minInterventionVec_eq`,
    `sum_minInterventionVec_eq_half_sum_outWeight`,
    `IsUndirectedWeightMatrix.sum_activatedWeight_eq_half_sum_outWeight`,
    `IsUndirectedWeightMatrix.maxActivatedWeight_eq_half_sum_outWeight`,
    `IsUndirectedWeightMatrix.sum_activatedWeight_eq_maxActivatedWeight`,
    `IsUndirectedWeightMatrix.sum_minInterventionVec_eq`,
    `IsUndirectedWeightMatrix.sum_minInterventionVec_eq_half_sum_outWeight`,
    `maxActivatedWeight_adjMatrix`,
    `sum_activatedWeight_adjMatrix`,
    `sum_minInterventionVec_adjMatrix`.
  - Section 5 (lines 503–505, 514):
    `reversePerm`, `reversePermEquiv`,
    `activatedWeight_add_activatedWeight_reversePerm`,
    `activatedWeight_reversePerm`,
    `minInterventionVec_one_sub_reversePerm`.
  - Section 5, Lemma 5.2 (`\label{lemma:reversed}`, lines 506–524):
    `lcisPermCost_one_sub_reversePerm_of_diag_zero`,
    `lcisPermCost_one_sub_reversePerm`,
    `lcisPermCost_one_sub_reversePerm_eq_half_sum_outWeight`,
    `lcisPermCost_one_sub_reversePerm_eq_sub_sum`,
    `IsUndirectedWeightMatrix.lcisPermCost_one_sub_reversePerm`,
    `IsUndirectedWeightMatrix.lcisPermCost_one_sub_reversePerm_eq_sub_sum`.
  - Section 5, Corollary 5.3 (`\label{cor:rev}`, lines 528–536):
    `lcisOptimalCost_one_sub`,
    `lcisOptimalCost_eq_one_sub_add`,
    `lcisOptimalCost_eq_one_sub_add_sum`,
    `mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub`,
    `IsUndirectedWeightMatrix.mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub`,
    `lcisOptimalPerms_one_sub`,
    `exists_cycleGraph_three_reversal_sign_counterexample`.

## Formalization Notes

- **Sign transposition in Corollary 5.3 (`\label{cor:rev}`, line 530)**:
  Line 530 of `Mitter-arxiv.tex` states the optimal-cost reversal formula as
  `C*(𝒢, θ) = C*(𝒢, 1 - θ) - ∑_{i ∈ 𝒱} θ_i w_i + W*`. Taking the minimum over `σ ∈ 𝒮_n` in
  Lemma 5.2 (`\bar{C}(\bar{σ}) = C(σ) - ∑_{i ∈ 𝒱} θ_i w_i + W*`, line 508) gives
  `C*(𝒢, 1 - θ) = C*(𝒢, θ) - ∑_{i ∈ 𝒱} θ_i w_i + W*` (`lcisOptimalCost_one_sub`),
  so solving for `C*(𝒢, θ)` reverses the signs of the affine terms to yield
  `C*(𝒢, θ) = C*(𝒢, 1 - θ) + ∑_{i ∈ 𝒱} θ_i w_i - W*`
  (`lcisOptimalCost_eq_one_sub_add`, consistent with the sign later computed in
  Example 5.4, lines 583–584). On `SimpleGraph.cycleGraph 3` with constant threshold `θ_i = 3 / 4`,
  one has `C*(𝒢, θ) = 2`, `C*(𝒢, 1 - θ) = 1 / 2`, `∑_i θ_i w_i = 9 / 2`, and `W* = 3`, so the
  printed right-hand side evaluates to `1 / 2 - 9 / 2 + 3 = -1 ≠ 2`
  (`exists_cycleGraph_three_reversal_sign_counterexample`). The optimal-permutation
  equivalence `σ ∈ 𝒮*_{(𝒢, θ)} ↔ \bar{σ} ∈ 𝒮*_{(𝒢, 1 - θ)}` on line 532 holds as stated
  (`mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub`).
- **Explicit loopless hypothesis in Proposition 5.1 (`\label{lemma:equalize}`, line 486)**:
  Splitting the off-diagonal sum `∑_{1 ≤ s < t ≤ n} W_{σ_t, σ_s}` as half the full double sum
  `∑_{1 ≤ t ≤ n} ∑_{1 ≤ s ≤ n} W_{σ_t, σ_s}` relies on vanishing self-loop weights `W_{ii} = 0`,
  made explicit in `IsUndirectedWeightMatrix` and in the `hLoop : ∀ i, W i i = 0`
  hypotheses of the conservation and reversal theorems.
-/

@[expose] public section

namespace Papers.arxiv_2609_17146

/-! ### Undirected weight matrices and simple-graph adjacency bridge -/

section UndirectedMatrix

/-- A real square matrix `W` is an undirected weight matrix if it has nonnegative entries, is
symmetric (`Wᵀ = W`), and has zero diagonal (`∀ i, W i i = 0`, i.e. no self-loops). -/
def IsUndirectedWeightMatrix {V : Type*} (W : Matrix V V ℝ) : Prop :=
  W.IsNonnegWeightMatrix ∧ W.IsSymm ∧ ∀ i, W i i = 0

/-- Definitional unfolding of `IsUndirectedWeightMatrix`. -/
theorem isUndirectedWeightMatrix_def {V : Type*} (W : Matrix V V ℝ) :
    IsUndirectedWeightMatrix W ↔ W.IsNonnegWeightMatrix ∧ W.IsSymm ∧ ∀ i, W i i = 0 :=
  Iff.rfl

/-- Characterization of `IsUndirectedWeightMatrix` as nonnegativity, symmetry, and zero diagonal. -/
@[grind =]
theorem isUndirectedWeightMatrix_iff {V : Type*} {W : Matrix V V ℝ} :
    IsUndirectedWeightMatrix W ↔ W.IsNonnegWeightMatrix ∧ W.IsSymm ∧ ∀ i, W i i = 0 :=
  Iff.rfl

/-- Every undirected weight matrix is a nonnegative weight matrix. -/
theorem IsUndirectedWeightMatrix.isNonnegWeightMatrix {V : Type*} {W : Matrix V V ℝ}
    (hW : IsUndirectedWeightMatrix W) : W.IsNonnegWeightMatrix :=
  hW.1

/-- Every undirected weight matrix is symmetric. -/
theorem IsUndirectedWeightMatrix.isSymm {V : Type*} {W : Matrix V V ℝ}
    (hW : IsUndirectedWeightMatrix W) : W.IsSymm :=
  hW.2.1

/-- Every undirected weight matrix has zero diagonal entries. -/
theorem IsUndirectedWeightMatrix.diag_zero {V : Type*} {W : Matrix V V ℝ}
    (hW : IsUndirectedWeightMatrix W) (i : V) : W i i = 0 :=
  hW.2.2 i

/-- Every entry of an undirected weight matrix is nonnegative. -/
theorem IsUndirectedWeightMatrix.apply_nonneg {V : Type*} {W : Matrix V V ℝ}
    (hW : IsUndirectedWeightMatrix W) (i j : V) : 0 ≤ W i j :=
  hW.isNonnegWeightMatrix.apply_nonneg i j

/-- Entries of an undirected weight matrix are symmetric in their indices. -/
theorem IsUndirectedWeightMatrix.apply_comm {V : Type*} {W : Matrix V V ℝ}
    (hW : IsUndirectedWeightMatrix W) (i j : V) : W i j = W j i :=
  hW.isSymm.apply j i

/-- The support digraph of an undirected weight matrix is symmetric. -/
theorem IsUndirectedWeightMatrix.isSymmetric_supportDigraph {V : Type*} {W : Matrix V V ℝ}
    (hW : IsUndirectedWeightMatrix W) : W.supportDigraph.IsSymmetric := by
  rw [Digraph.isSymmetric_iff]
  intro i j hij
  rw [Matrix.supportDigraph_adj] at hij ⊢
  rwa [hW.apply_comm j i]

/-- The support digraph of an undirected weight matrix is loopless. -/
theorem IsUndirectedWeightMatrix.isLoopless_supportDigraph {V : Type*} {W : Matrix V V ℝ}
    (hW : IsUndirectedWeightMatrix W) : W.supportDigraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro i hi
  rw [Matrix.supportDigraph_adj, hW.diag_zero i] at hi
  exact lt_irrefl 0 hi

/-- Every finite undirected weight matrix is weight-balanced. -/
theorem IsUndirectedWeightMatrix.isWeightBalanced {V : Type*} [Fintype V] {W : Matrix V V ℝ}
    (hW : IsUndirectedWeightMatrix W) : W.IsWeightBalanced :=
  hW.isSymm.isWeightBalanced

/-- The zero matrix is an undirected weight matrix. -/
@[simp]
theorem isUndirectedWeightMatrix_zero {V : Type*} :
    IsUndirectedWeightMatrix (0 : Matrix V V ℝ) :=
  ⟨Matrix.isNonnegWeightMatrix_zero, Matrix.isSymm_zero, fun _ ↦ rfl⟩

/-- The real adjacency matrix of a simple graph is an undirected weight matrix. -/
@[simp]
theorem isUndirectedWeightMatrix_adjMatrix {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsUndirectedWeightMatrix (G.adjMatrix ℝ) :=
  ⟨(isUnweightedMatrix_adjMatrix G).isNonnegWeightMatrix, G.isSymm_adjMatrix,
    fun i ↦ by simp [SimpleGraph.adjMatrix_apply]⟩

end UndirectedMatrix

/-! ### Conservation law on symmetric loopless matrices -/

section ConservationLaw

/-- On a symmetric matrix `W` with zero diagonal, the sum of endogenous activated weights
`∑ i, activatedWeight W σ i` equals `(1 / 2) * ∑ i, W.outWeight i` for every permutation `σ`. -/
theorem sum_activatedWeight_eq_half_sum_outWeight {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0) (σ : Equiv.Perm (Fin n)) :
    ∑ i, activatedWeight W σ i = (1 / 2) * ∑ i, W.outWeight i := by
  have hlt_eq_gt :
      (∑ t, ∑ s ∈ Finset.univ.filter (· < t), W (σ t) (σ s)) =
        ∑ t, ∑ s ∈ Finset.univ.filter (t < ·), W (σ t) (σ s) := by
    calc ∑ t, ∑ s ∈ Finset.univ.filter (· < t), W (σ t) (σ s)
        = ∑ t, ∑ s ∈ Finset.univ.filter (· < t), W (σ s) (σ t) := by
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          exact hSymm.apply (σ s) (σ t)
      _ = ∑ t, ∑ s, if s < t then W (σ s) (σ t) else 0 := by
          simp only [Finset.sum_filter]
      _ = ∑ s, ∑ t, if s < t then W (σ s) (σ t) else 0 := Finset.sum_comm
      _ = ∑ s, ∑ t ∈ Finset.univ.filter (s < ·), W (σ s) (σ t) := by
          simp only [Finset.sum_filter]
  have hdouble :
      2 * (∑ i, activatedWeight W σ i) = ∑ i, W.outWeight i := by
    rw [← Equiv.sum_comp σ (activatedWeight W σ)]
    simp only [activatedWeight_apply_perm]
    have hsplit : ∀ t : Fin n,
        (∑ s ∈ Finset.univ.filter (· < t), W (σ t) (σ s)) +
          (∑ s ∈ Finset.univ.filter (t < ·), W (σ t) (σ s)) =
          W.outWeight (σ t) := by
      intro t
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
        Matrix.outWeight_def, ← Equiv.sum_comp σ (fun j ↦ W (σ t) j)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rcases lt_trichotomy s t with hst | rfl | hts
      · simp [hst, asymm hst]
      · simp [hLoop (σ s)]
      · simp [hts, asymm hts]
    have hsum_split :
        (∑ t, ∑ s ∈ Finset.univ.filter (· < t), W (σ t) (σ s)) +
          (∑ t, ∑ s ∈ Finset.univ.filter (t < ·), W (σ t) (σ s)) =
          ∑ i, W.outWeight i := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ ↦ hsplit t,
        Equiv.sum_comp σ W.outWeight]
    linarith
  linarith

/-- On a symmetric matrix `W` with zero diagonal, the maximum aggregate endogenous activated
weight `maxActivatedWeight W` equals `(1 / 2) * ∑ i, W.outWeight i`. -/
theorem maxActivatedWeight_eq_half_sum_outWeight {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0) :
    maxActivatedWeight W = (1 / 2) * ∑ i, W.outWeight i := by
  obtain ⟨σ, hσ⟩ := exists_sum_activatedWeight_eq_maxActivatedWeight W
  rw [← hσ, sum_activatedWeight_eq_half_sum_outWeight hSymm hLoop σ]

/-- On a symmetric matrix `W` with zero diagonal, every permutation `σ` attains
`maxActivatedWeight W`. -/
theorem sum_activatedWeight_eq_maxActivatedWeight {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0) (σ : Equiv.Perm (Fin n)) :
    ∑ i, activatedWeight W σ i = maxActivatedWeight W := by
  rw [sum_activatedWeight_eq_half_sum_outWeight hSymm hLoop σ,
    maxActivatedWeight_eq_half_sum_outWeight hSymm hLoop]

/-- On a symmetric matrix `W` with zero diagonal, the sum of signed minimal threshold shifts
`∑ i, minInterventionVec W θ σ i` equals `(∑ i, θ i * W.outWeight i) - maxActivatedWeight W`
for every threshold vector `θ` and permutation `σ`. -/
theorem sum_minInterventionVec_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ i, minInterventionVec W θ σ i = (∑ i, θ i * W.outWeight i) - maxActivatedWeight W := by
  simp only [minInterventionVec_apply, Finset.sum_sub_distrib,
    sum_activatedWeight_eq_maxActivatedWeight hSymm hLoop σ]

/-- On a symmetric matrix `W` with zero diagonal, `∑ i, minInterventionVec W θ σ i` equals
`(∑ i, θ i * W.outWeight i) - (1 / 2) * ∑ i, W.outWeight i`. -/
theorem sum_minInterventionVec_eq_half_sum_outWeight {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ i, minInterventionVec W θ σ i =
      (∑ i, θ i * W.outWeight i) - (1 / 2) * ∑ i, W.outWeight i := by
  rw [sum_minInterventionVec_eq hSymm hLoop θ σ,
    maxActivatedWeight_eq_half_sum_outWeight hSymm hLoop]

/-- Conservation of total endogenous activated weight `(1 / 2) * ∑ i, W.outWeight i` on an
undirected weight matrix `W`. -/
theorem IsUndirectedWeightMatrix.sum_activatedWeight_eq_half_sum_outWeight {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUndirectedWeightMatrix W)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, activatedWeight W σ i = (1 / 2) * ∑ i, W.outWeight i :=
  Papers.arxiv_2609_17146.sum_activatedWeight_eq_half_sum_outWeight hW.isSymm hW.diag_zero σ

/-- Explicit formula `maxActivatedWeight W = (1 / 2) * ∑ i, W.outWeight i` for an undirected
weight matrix `W`. -/
theorem IsUndirectedWeightMatrix.maxActivatedWeight_eq_half_sum_outWeight {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUndirectedWeightMatrix W) :
    maxActivatedWeight W = (1 / 2) * ∑ i, W.outWeight i :=
  Papers.arxiv_2609_17146.maxActivatedWeight_eq_half_sum_outWeight hW.isSymm hW.diag_zero

/-- Every permutation `σ` attains `maxActivatedWeight W` on an undirected weight matrix `W`. -/
theorem IsUndirectedWeightMatrix.sum_activatedWeight_eq_maxActivatedWeight {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUndirectedWeightMatrix W)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, activatedWeight W σ i = maxActivatedWeight W :=
  Papers.arxiv_2609_17146.sum_activatedWeight_eq_maxActivatedWeight hW.isSymm hW.diag_zero σ

/-- Conservation of the aggregate minimal intervention shift `∑ i, minInterventionVec W θ σ i` on
an undirected weight matrix `W`. -/
theorem IsUndirectedWeightMatrix.sum_minInterventionVec_eq {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUndirectedWeightMatrix W) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, minInterventionVec W θ σ i = (∑ i, θ i * W.outWeight i) - maxActivatedWeight W :=
  Papers.arxiv_2609_17146.sum_minInterventionVec_eq hW.isSymm hW.diag_zero θ σ

/-- Half-degree form of the aggregate minimal intervention shift on an undirected weight matrix
`W`. -/
theorem IsUndirectedWeightMatrix.sum_minInterventionVec_eq_half_sum_outWeight {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUndirectedWeightMatrix W) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, minInterventionVec W θ σ i =
      (∑ i, θ i * W.outWeight i) - (1 / 2) * ∑ i, W.outWeight i :=
  Papers.arxiv_2609_17146.sum_minInterventionVec_eq_half_sum_outWeight hW.isSymm hW.diag_zero θ σ

/-- For a simple graph `G` on `Fin n`, `maxActivatedWeight (G.adjMatrix ℝ)` equals half the sum of
its vertex degrees. -/
@[simp]
theorem maxActivatedWeight_adjMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    maxActivatedWeight (G.adjMatrix ℝ) = (1 / 2) * ∑ i, (G.degree i : ℝ) := by
  rw [(isUndirectedWeightMatrix_adjMatrix G).maxActivatedWeight_eq_half_sum_outWeight]
  simp only [outWeight_adjMatrix]

/-- For a simple graph `G` on `Fin n` and any permutation `σ`, the total activated weight on
`G.adjMatrix ℝ` equals half the sum of vertex degrees. -/
theorem sum_activatedWeight_adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, activatedWeight (G.adjMatrix ℝ) σ i = (1 / 2) * ∑ i, (G.degree i : ℝ) := by
  rw [(isUndirectedWeightMatrix_adjMatrix G).sum_activatedWeight_eq_half_sum_outWeight]
  simp only [outWeight_adjMatrix]

/-- For a simple graph `G` on `Fin n`, `∑ i, minInterventionVec (G.adjMatrix ℝ) θ σ i` equals
`(∑ i, θ i * (G.degree i : ℝ)) - (1 / 2) * ∑ i, (G.degree i : ℝ)`. -/
theorem sum_minInterventionVec_adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ i, minInterventionVec (G.adjMatrix ℝ) θ σ i =
      (∑ i, θ i * (G.degree i : ℝ)) - (1 / 2) * ∑ i, (G.degree i : ℝ) := by
  rw [(isUndirectedWeightMatrix_adjMatrix G).sum_minInterventionVec_eq,
    maxActivatedWeight_adjMatrix]
  simp only [outWeight_adjMatrix]

end ConservationLaw

/-! ### Reversed permutations and loopless endogenous weight complementation -/

section ReversedPerm

/-- The reversed activation permutation `σ̄` on `Fin n`, precomposing `σ` with the order-reversing
involution `Fin.revPerm` so that `(reversePerm σ) t = σ t.rev`. -/
def reversePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans σ

/-- Definitional unfolding of `reversePerm`. -/
theorem reversePerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    reversePerm σ = Fin.revPerm.trans σ :=
  rfl

/-- Evaluating `reversePerm σ` at activation step `t` gives `σ t.rev`. -/
@[simp, grind =]
theorem reversePerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Fin n) :
    reversePerm σ t = σ t.rev :=
  rfl

/-- Evaluating `(reversePerm σ).symm` at agent `i` reverses its activation rank `(σ.symm i).rev`. -/
@[simp, grind =]
theorem symm_reversePerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (reversePerm σ).symm i = (σ.symm i).rev := by
  simp [reversePerm_def]

/-- Reversing an activation permutation twice recovers the original permutation. -/
@[simp, grind =]
theorem reversePerm_reversePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    reversePerm (reversePerm σ) = σ := by
  ext t
  simp

/-- Permutation reversal `reversePerm` is involutive on `Equiv.Perm (Fin n)`. -/
theorem reversePerm_involutive {n : ℕ} : Function.Involutive (@reversePerm n) :=
  reversePerm_reversePerm

/-- Permutation reversal `reversePerm` is injective on `Equiv.Perm (Fin n)`. -/
theorem reversePerm_injective {n : ℕ} : Function.Injective (@reversePerm n) :=
  reversePerm_involutive.injective

/-- Permutation reversal `reversePerm` is surjective on `Equiv.Perm (Fin n)`. -/
theorem reversePerm_surjective {n : ℕ} : Function.Surjective (@reversePerm n) :=
  reversePerm_involutive.surjective

/-- Permutation reversal bundled as a self-inverse equivalence on `Equiv.Perm (Fin n)`. -/
def reversePermEquiv {n : ℕ} : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun := reversePerm
  invFun := reversePerm
  left_inv := reversePerm_reversePerm
  right_inv := reversePerm_reversePerm

/-- Definitional unfolding of `reversePermEquiv`. -/
theorem reversePermEquiv_def {n : ℕ} :
    (@reversePermEquiv n : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n)) =
      ⟨reversePerm, reversePerm, reversePerm_reversePerm, reversePerm_reversePerm⟩ :=
  rfl

/-- Evaluation of `reversePermEquiv` on a permutation `σ`. -/
@[simp, grind =]
theorem reversePermEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    reversePermEquiv σ = reversePerm σ :=
  rfl

/-- Evaluation of `reversePermEquiv.symm` on a permutation `σ`. -/
@[simp, grind =]
theorem reversePermEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    reversePermEquiv.symm σ = reversePerm σ :=
  rfl

/-- On any matrix `W` with zero diagonal (`∀ i, W i i = 0`), the endogenous weights activated
before agent `i` under `σ` and under `reversePerm σ` sum to the full out-weight `W.outWeight i`. -/
theorem activatedWeight_add_activatedWeight_reversePerm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hLoop : ∀ i, W i i = 0) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    activatedWeight W σ i + activatedWeight W (reversePerm σ) i = W.outWeight i := by
  rw [activatedWeight_eq_sum_filter_lt, activatedWeight_eq_sum_filter_lt]
  simp only [symm_reversePerm_apply, Fin.rev_lt_rev, Finset.sum_filter,
    ← Finset.sum_add_distrib, Matrix.outWeight_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (σ.symm j) (σ.symm i) with hlt | heq | hgt
  · simp [hlt, asymm hlt]
  · have hji : j = i := σ.symm.injective heq
    subst hji
    simp [hLoop j]
  · simp [hgt, asymm hgt]

/-- On any matrix `W` with zero diagonal (`∀ i, W i i = 0`), reversing the activation permutation
replaces `activatedWeight W σ i` by the complementary out-weight
`W.outWeight i - activatedWeight W σ i`. -/
theorem activatedWeight_reversePerm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hLoop : ∀ i, W i i = 0) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    activatedWeight W (reversePerm σ) i = W.outWeight i - activatedWeight W σ i := by
  have h := activatedWeight_add_activatedWeight_reversePerm hLoop σ i
  linarith

/-- On an undirected weight matrix `W`, `activatedWeight W (reversePerm σ) i` equals
`W.outWeight i - activatedWeight W σ i`. -/
theorem IsUndirectedWeightMatrix.activatedWeight_reversePerm {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUndirectedWeightMatrix W)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    activatedWeight W (reversePerm σ) i = W.outWeight i - activatedWeight W σ i :=
  Papers.arxiv_2609_17146.activatedWeight_reversePerm hW.diag_zero σ i

/-- On any matrix `W` with zero diagonal, replacing thresholds `θ` by `1 - θ` and reversing the
permutation `σ` negates every coordinate of `minInterventionVec`. -/
theorem minInterventionVec_one_sub_reversePerm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hLoop : ∀ i, W i i = 0) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    minInterventionVec W (1 - θ) (reversePerm σ) i = -minInterventionVec W θ σ i := by
  simp only [minInterventionVec_apply, Pi.sub_apply, Pi.one_apply,
    activatedWeight_reversePerm hLoop σ i]
  ring

end ReversedPerm

/-! ### Dual permutation cost under complementary thresholds -/

section DualCost

private lemma max_zero_neg_eq (x : ℝ) : max 0 (-x) = max 0 x - x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left (neg_nonpos.mpr hx), max_eq_right hx, sub_self]
  · rw [max_eq_right (neg_nonneg.mpr hx), max_eq_left hx, zero_sub]

/-- For any matrix `W` with zero diagonal (`∀ i, W i i = 0`), threshold vector `θ`, and activation
permutation `σ`, the LCIS cost of `reversePerm σ` at complementary thresholds `1 - θ` satisfies
`lcisPermCost W (1 - θ) (reversePerm σ) = lcisPermCost W θ σ - (∑ i, θ i * W.outWeight i) +
∑ i, activatedWeight W σ i`. -/
theorem lcisPermCost_one_sub_reversePerm_of_diag_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hLoop : ∀ i, W i i = 0) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    lcisPermCost W (1 - θ) (reversePerm σ) =
      lcisPermCost W θ σ - (∑ i, θ i * W.outWeight i) + ∑ i, activatedWeight W σ i := by
  have hterm : ∀ i : Fin n,
      max 0 ((1 - θ) i * W.outWeight i - activatedWeight W (reversePerm σ) i) =
        max 0 (θ i * W.outWeight i - activatedWeight W σ i) -
          (θ i * W.outWeight i - activatedWeight W σ i) := by
    intro i
    have hneg := minInterventionVec_one_sub_reversePerm hLoop θ σ i
    simp only [minInterventionVec_apply] at hneg
    rw [hneg, max_zero_neg_eq]
  rw [lcisPermCost_eq_sum, lcisPermCost_eq_sum]
  calc ∑ i, max 0 ((1 - θ) i * W.outWeight i - activatedWeight W (reversePerm σ) i)
      = ∑ i, (max 0 (θ i * W.outWeight i - activatedWeight W σ i) -
          (θ i * W.outWeight i - activatedWeight W σ i)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i, max 0 (θ i * W.outWeight i - activatedWeight W σ i)) -
          ((∑ i, θ i * W.outWeight i) - ∑ i, activatedWeight W σ i) := by
        simp only [Finset.sum_sub_distrib]
    _ = (∑ i, max 0 (θ i * W.outWeight i - activatedWeight W σ i)) -
          (∑ i, θ i * W.outWeight i) + ∑ i, activatedWeight W σ i := by
        ring

/-- On a symmetric matrix `W` with zero diagonal, the LCIS cost of `reversePerm σ` under
complementary thresholds `1 - θ` differs from `lcisPermCost W θ σ` by the σ-independent constant
`- (∑ i, θ i * W.outWeight i) + maxActivatedWeight W`. -/
theorem lcisPermCost_one_sub_reversePerm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    lcisPermCost W (1 - θ) (reversePerm σ) =
      lcisPermCost W θ σ - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W := by
  rw [lcisPermCost_one_sub_reversePerm_of_diag_zero hLoop θ σ,
    sum_activatedWeight_eq_maxActivatedWeight hSymm hLoop σ]

/-- Half-degree form of the dual permutation cost identity on a symmetric matrix `W` with zero
diagonal. -/
theorem lcisPermCost_one_sub_reversePerm_eq_half_sum_outWeight {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0)
    (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    lcisPermCost W (1 - θ) (reversePerm σ) =
      lcisPermCost W θ σ - (∑ i, θ i * W.outWeight i) + (1 / 2) * ∑ i, W.outWeight i := by
  rw [lcisPermCost_one_sub_reversePerm hSymm hLoop θ σ,
    maxActivatedWeight_eq_half_sum_outWeight hSymm hLoop]

/-- Centered `(θ i - 1 / 2)` form of the dual permutation cost identity on a symmetric matrix `W`
with zero diagonal. -/
theorem lcisPermCost_one_sub_reversePerm_eq_sub_sum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    lcisPermCost W (1 - θ) (reversePerm σ) =
      lcisPermCost W θ σ - ∑ i, (θ i - 1 / 2) * W.outWeight i := by
  rw [lcisPermCost_one_sub_reversePerm_eq_half_sum_outWeight hSymm hLoop θ σ]
  have hsum : ∑ i, (θ i - 1 / 2) * W.outWeight i =
      (∑ i, θ i * W.outWeight i) - (1 / 2) * ∑ i, W.outWeight i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Dual permutation cost identity on an undirected weight matrix `W`. -/
theorem IsUndirectedWeightMatrix.lcisPermCost_one_sub_reversePerm {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUndirectedWeightMatrix W) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    lcisPermCost W (1 - θ) (reversePerm σ) =
      lcisPermCost W θ σ - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W :=
  Papers.arxiv_2609_17146.lcisPermCost_one_sub_reversePerm hW.isSymm hW.diag_zero θ σ

/-- Centered `(θ i - 1 / 2)` form of the dual permutation cost identity on an undirected weight
matrix `W`. -/
theorem IsUndirectedWeightMatrix.lcisPermCost_one_sub_reversePerm_eq_sub_sum {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUndirectedWeightMatrix W) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    lcisPermCost W (1 - θ) (reversePerm σ) =
      lcisPermCost W θ σ - ∑ i, (θ i - 1 / 2) * W.outWeight i :=
  Papers.arxiv_2609_17146.lcisPermCost_one_sub_reversePerm_eq_sub_sum hW.isSymm hW.diag_zero θ σ

end DualCost

/-! ### Optimal reversal duality and sign-transposition counterexample -/

section ReversalDuality

/-- On an undirected weight matrix `W`, the optimal LCIS cost at complementary thresholds `1 - θ`
equals `lcisOptimalCost W θ - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W`. -/
theorem lcisOptimalCost_one_sub {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUndirectedWeightMatrix W) (θ : Fin n → ℝ) :
    lcisOptimalCost W (1 - θ) =
      lcisOptimalCost W θ - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := lcisOptimalPerms_nonempty W θ
    have hcost : lcisPermCost W θ σ = lcisOptimalCost W θ :=
      (mem_lcisOptimalPerms_iff_lcisPermCost_eq hW.isNonnegWeightMatrix θ σ).mp hσ
    calc lcisOptimalCost W (1 - θ)
        ≤ lcisPermCost W (1 - θ) (reversePerm σ) :=
          lcisOptimalCost_le_lcisPermCost hW.isNonnegWeightMatrix (1 - θ) (reversePerm σ)
      _ = lcisPermCost W θ σ - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W :=
          hW.lcisPermCost_one_sub_reversePerm θ σ
      _ = lcisOptimalCost W θ - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W := by
          rw [hcost]
  · rw [le_lcisOptimalCost_iff_forall_lcisPermCost hW.isNonnegWeightMatrix (1 - θ)]
    intro τ
    have hdual : lcisPermCost W (1 - θ) τ =
        lcisPermCost W θ (reversePerm τ) - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W := by
      simpa using hW.lcisPermCost_one_sub_reversePerm θ (reversePerm τ)
    have hle := lcisOptimalCost_le_lcisPermCost hW.isNonnegWeightMatrix θ (reversePerm τ)
    linarith

/-- Reversal duality for the optimal LCIS cost on an undirected weight matrix `W`:
`lcisOptimalCost W θ = lcisOptimalCost W (1 - θ) + (∑ i, θ i * W.outWeight i) -
maxActivatedWeight W`. -/
theorem lcisOptimalCost_eq_one_sub_add {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUndirectedWeightMatrix W) (θ : Fin n → ℝ) :
    lcisOptimalCost W θ =
      lcisOptimalCost W (1 - θ) + (∑ i, θ i * W.outWeight i) - maxActivatedWeight W := by
  have h := lcisOptimalCost_one_sub hW θ
  linarith

/-- Centered `(θ i - 1 / 2)` form of optimal LCIS reversal duality on an undirected weight matrix
`W`: `lcisOptimalCost W θ = lcisOptimalCost W (1 - θ) + ∑ i, (θ i - 1 / 2) * W.outWeight i`. -/
theorem lcisOptimalCost_eq_one_sub_add_sum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUndirectedWeightMatrix W) (θ : Fin n → ℝ) :
    lcisOptimalCost W θ =
      lcisOptimalCost W (1 - θ) + ∑ i, (θ i - 1 / 2) * W.outWeight i := by
  rw [lcisOptimalCost_eq_one_sub_add hW θ, hW.maxActivatedWeight_eq_half_sum_outWeight]
  have hsum : ∑ i, (θ i - 1 / 2) * W.outWeight i =
      (∑ i, θ i * W.outWeight i) - (1 / 2) * ∑ i, W.outWeight i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- On a symmetric matrix `W` with zero diagonal, an activation permutation `σ` is optimal for
`(W, θ)` if and only if `reversePerm σ` is optimal for `(W, 1 - θ)`. -/
theorem mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ lcisOptimalPerms W θ ↔ reversePerm σ ∈ lcisOptimalPerms W (1 - θ) := by
  simp only [mem_lcisOptimalPerms_iff]
  refine ⟨fun h τ ↦ ?_, fun h τ ↦ ?_⟩
  · have h1 := lcisPermCost_one_sub_reversePerm hSymm hLoop θ σ
    have h2 := lcisPermCost_one_sub_reversePerm hSymm hLoop θ (reversePerm τ)
    rw [reversePerm_reversePerm] at h2
    have hle := h (reversePerm τ)
    linarith
  · have h1 := lcisPermCost_one_sub_reversePerm hSymm hLoop θ σ
    have h2 := lcisPermCost_one_sub_reversePerm hSymm hLoop θ τ
    have hle := h (reversePerm τ)
    linarith

/-- On an undirected weight matrix `W`, `σ ∈ lcisOptimalPerms W θ` holds if and only if
`reversePerm σ ∈ lcisOptimalPerms W (1 - θ)`. -/
theorem IsUndirectedWeightMatrix.mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsUndirectedWeightMatrix W) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ lcisOptimalPerms W θ ↔ reversePerm σ ∈ lcisOptimalPerms W (1 - θ) :=
  Papers.arxiv_2609_17146.mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub
    hW.isSymm hW.diag_zero θ σ

/-- On a symmetric matrix `W` with zero diagonal, the optimal permutation set at `1 - θ` is the
image of `lcisOptimalPerms W θ` under `reversePerm`. -/
theorem lcisOptimalPerms_one_sub {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : W.IsSymm) (hLoop : ∀ i, W i i = 0) (θ : Fin n → ℝ) :
    lcisOptimalPerms W (1 - θ) = reversePerm '' lcisOptimalPerms W θ := by
  ext τ
  constructor
  · intro hτ
    refine ⟨reversePerm τ, ?_, reversePerm_reversePerm τ⟩
    rwa [mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub hSymm hLoop θ (reversePerm τ),
      reversePerm_reversePerm]
  · rintro ⟨σ, hσ, rfl⟩
    exact (mem_lcisOptimalPerms_iff_reversePerm_mem_one_sub hSymm hLoop θ σ).mp hσ

/-- Concrete counterexample on `SimpleGraph.cycleGraph 3`: for homogeneous strict thresholds
`θ_i = 3 / 4`, the unweighted 3-cycle has `lcisOptimalCost W θ = 2`,
`lcisOptimalCost W (1 - θ) = 1 / 2`, `maxActivatedWeight W = 3`, and
`∑ i, θ i * W.outWeight i = 9 / 2`, refuting the sign-transposed expression
`lcisOptimalCost W (1 - θ) - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W = -1`. -/
theorem exists_cycleGraph_three_reversal_sign_counterexample :
    ∃ θ : Fin 3 → ℝ,
      let W : Matrix (Fin 3) (Fin 3) ℝ := (SimpleGraph.cycleGraph 3).adjMatrix ℝ
      IsUndirectedWeightMatrix W ∧
        IsUnweightedMatrix W ∧
        (SimpleGraph.cycleGraph 3).Connected ∧
        (∀ i, θ i ∈ Set.Ioo 0 1) ∧
        lcisOptimalCost W θ = 2 ∧
        lcisOptimalCost W (1 - θ) = 1 / 2 ∧
        maxActivatedWeight W = 3 ∧
        (∑ i, θ i * W.outWeight i) = 9 / 2 ∧
        lcisOptimalCost W θ ≠
          lcisOptimalCost W (1 - θ) - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W := by
  refine ⟨fun _ ↦ 3 / 4, ?_⟩
  dsimp only
  set G : SimpleGraph (Fin 3) := SimpleGraph.cycleGraph 3
  set W : Matrix (Fin 3) (Fin 3) ℝ := G.adjMatrix ℝ
  set θ : Fin 3 → ℝ := fun _ ↦ 3 / 4
  have hUndir : IsUndirectedWeightMatrix W := isUndirectedWeightMatrix_adjMatrix G
  have hUnw : IsUnweightedMatrix W := isUnweightedMatrix_adjMatrix G
  have hConn : G.Connected := SimpleGraph.connected_cycleGraph_add_one
  have hθ : ∀ i, θ i ∈ Set.Ioo 0 1 := fun _ ↦ by norm_num [θ, Set.mem_Ioo]
  have hdeg : ∀ i : Fin 3, G.degree i = 2 := fun i ↦ by fin_cases i <;> decide
  have hout : ∀ i : Fin 3, W.outWeight i = 2 := fun i ↦ by
    simp [W, outWeight_adjMatrix, hdeg i]
  have hadj_ne : ∀ {i j : Fin 3}, i ≠ j → W i j = 1 := by
    intro i j hij
    have hadj : G.Adj i j := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    simp [W, SimpleGraph.adjMatrix_apply, hadj]
  have hMaxW : maxActivatedWeight W = 3 := by
    rw [maxActivatedWeight_adjMatrix, Fin.sum_univ_three]
    norm_num [hdeg]
  have hSumθ : (∑ i, θ i * W.outWeight i) = 9 / 2 := by
    rw [Fin.sum_univ_three]
    norm_num [θ, hout]
  have hPermCost : ∀ σ : Equiv.Perm (Fin 3), lcisPermCost W θ σ = 2 := by
    intro σ
    rw [lcisPermCost_eq_sum,
      ← Equiv.sum_comp σ (fun i ↦ max 0 (θ i * W.outWeight i - activatedWeight W σ i))]
    simp only [activatedWeight_apply_perm, θ, hout]
    have hf0 : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by decide
    have hf1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    have hf2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
    have h10 : W (σ 1) (σ 0) = 1 := hadj_ne (σ.injective.ne (by decide))
    have h20 : W (σ 2) (σ 0) = 1 := hadj_ne (σ.injective.ne (by decide))
    have h21 : W (σ 2) (σ 1) = 1 := hadj_ne (σ.injective.ne (by decide))
    rw [Fin.sum_univ_three, hf0, hf1, hf2]
    simp only [Finset.sum_empty, Finset.sum_singleton]
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), h10, h20, h21]
    norm_num
  have hOptθ : lcisOptimalCost W θ = 2 := by
    refine le_antisymm ?_ ?_
    · simpa [hPermCost 1] using lcisOptimalCost_le_lcisPermCost hUndir.isNonnegWeightMatrix θ 1
    · rw [le_lcisOptimalCost_iff_forall_lcisPermCost hUndir.isNonnegWeightMatrix θ]
      intro σ
      rw [hPermCost σ]
  have hOptSub : lcisOptimalCost W (1 - θ) = 1 / 2 := by
    rw [lcisOptimalCost_one_sub hUndir θ, hOptθ, hSumθ, hMaxW]
    norm_num
  have hNe : lcisOptimalCost W θ ≠
      lcisOptimalCost W (1 - θ) - (∑ i, θ i * W.outWeight i) + maxActivatedWeight W := by
    rw [hOptθ, hOptSub, hSumθ, hMaxW]
    norm_num
  exact ⟨hUndir, hUnw, hConn, hθ, hOptθ, hOptSub, hMaxW, hSumθ, hNe⟩

end ReversalDuality

end Papers.arxiv_2609_17146
