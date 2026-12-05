module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udit Raj, Sudeepto Bhattacharya, Prince
   Kanhya, "Nearest Graph Laplacians with Prescribed Connected Components: A Convex Framework
   for Network Reconstruction", arXiv:2608.18128, https://arxiv.org/abs/2608.18128v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18128.Optimization

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Blockwise Semidefinite Reduction, Early-Stopping Criterion, and Concrete Verification

Blockwise semidefinite decomposition, disagreement-basis equivalence, sharp early-stopping
characterization, weight-thresholding verification, and concrete eight-vertex intended-domain
instantiation for `arXiv:2608.18128` (`arXiv:2608.18128v1`):

1. **Per-block semidefinite subproblems and singleton-block reduction**: `IsBlockFeasible`,
   `blockFeasibleSet`, equivalence with `IsFeasibleProblemP`, unique per-block minimizer
   `nearestBlockLaplacian`, and `[0]` optimality when `Fintype.card α ≤ 1`.
2. **Reduced disagreement-basis equivalence**: `IsReducedBlockFeasible` ($Q_j^\top B Q_j \succeq
   \varepsilon I$), equivalence with `IsBlockFeasible` for every orthonormal basis $Q_j$ of
   $\mathbf{1}^\perp$, and basis-invariance of `nearestBlockLaplacian`.
3. **Orthogonal Frobenius decomposition and blockwise assembly**: decomposition of
   `frobObjective` into within-block objectives plus constant cross-block entries, and exact
   equality `nearestComponentLaplacian hC L hε = assembleBlocks hC (fun j ↦ nearestBlockLaplacian
   (principalBlock C L j) hε)`.
4. **Sharp early-stopping criterion, two-vertex counterexample, and weight cleanup**:
   characterization of $M^\star = L$ via $\lambda_2(L_j) \ge \varepsilon$, concrete `Fin 2`
   counterexample where $L$ has the prescribed component yet $M^\star \ne L$, and exact-tolerance
   preservation of weights, components, and spectral gap under `thresholdWeights`.
5. **Concrete `Fin 8` verification (`[3, 2, 2, 1]`)**: connected input `(⊤ : SimpleGraph (Fin 8))`
   with blocks `{0, 1, 2}, {3, 4}, {5, 6}, {7}` at $\varepsilon = 1/10$, jointly verifying strict
   perturbation, exact four-component reconstruction, nullity $4$, $\lambda_5(M^\star) > 0$, zero
   singleton block, and $\lambda_2(M^\star_j) \ge 1/10$ on non-singleton blocks.

## Source correspondence

Corresponds to `arXiv:2608.18128v1` (`latest_main_file.tex`):
* Section 7 Algorithm 1 (lines 901–950) & Section 10 (lines 1462–1468): `IsBlockFeasible`,
  `blockFeasibleSet`, `nearestBlockLaplacian`, `nearestBlockLaplacian_eq_zero_of_card_le_one`,
  `IsReducedBlockFeasible`, `isReducedBlockFeasible_iff_isBlockFeasible`,
  `eq_nearestBlockLaplacian_iff_reduced`, `nearestComponentLaplacian_eq_assembleBlocks`,
  `principalBlock_nearestComponentLaplacian`,
  `nearestComponentLaplacian_eq_self_iff_of_connectedComponents_eq`,
  `nearestComponentLaplacian_ne_self_fin2_counterexample`.
* Section 7 Algorithm 2 (lines 953–1000): `thresholdWeights`, `thresholdWeights_eq_self_of_le_pos`,
  `exists_pos_threshold_laplacianWeightMatrix`,
  `thresholdWeights_nearestComponentLaplacian_verification`.
* Section 8 Example 2 (lines 1179–1235): `partition3221`, `indexedPartition3221`,
  `inputLaplacian3221`, `MStar3221`, `example3221_joint_verification`.

## Formalization Notes

In `latest_main_file.tex` Section 7 Algorithm 1 (lines 915–917), the early-stopping check returns
$M^\star = L$ whenever `laplacianGraph L` already has connected components $C_1, \dots, C_k$. For
$\varepsilon > 0$, this condition is necessary but not sufficient:
`nearestComponentLaplacian_eq_self_iff_of_connectedComponents_eq` proves $M^\star = L$ iff
$\lambda_2(L_j) \ge \varepsilon$ on every block with $|C_j| \ge 2$, and
`nearestComponentLaplacian_ne_self_fin2_counterexample` exhibits $K_2$ on `Fin 2` ($\lambda_2 = 2$)
with single block `Set.univ` and $\varepsilon = 3$, where $L$ has the prescribed component yet
$M^\star \ne L$.
-/

public section

namespace Papers.arxiv_2608_18128

open scoped Matrix MatrixOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Per-Block Semidefinite Subproblems and Singleton-Block Optimality -/

section BlockSubproblem

section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Per-block semidefinite feasibility predicate on a finite vertex type `α`: zero row sums,
symmetry, nonpositive off-diagonals, and `ε • Matrix.consensusProjMatrix α ≤ B`. -/
def IsBlockFeasible (ε : ℝ) (B : Matrix α α ℝ) : Prop :=
  B *ᵥ 1 = 0 ∧ B.IsSymm ∧ (∀ p q : α, p ≠ q → B p q ≤ 0) ∧ ε • Matrix.consensusProjMatrix α ≤ B

theorem isBlockFeasible_def (ε : ℝ) (B : Matrix α α ℝ) :
    IsBlockFeasible ε B ↔ B *ᵥ 1 = 0 ∧ B.IsSymm ∧ (∀ p q : α, p ≠ q → B p q ≤ 0) ∧
      ε • Matrix.consensusProjMatrix α ≤ B := by rfl

@[simp, grind =] theorem isBlockFeasible_iff (ε : ℝ) (B : Matrix α α ℝ) :
    IsBlockFeasible ε B ↔ B *ᵥ 1 = 0 ∧ B.IsSymm ∧ (∀ p q : α, p ≠ q → B p q ≤ 0) ∧
      ε • Matrix.consensusProjMatrix α ≤ B := by rfl

/-- Every block-feasible matrix is a weighted graph Laplacian on `α`. -/
theorem IsBlockFeasible.isWeightedGraphLaplacian {ε : ℝ} {B : Matrix α α ℝ}
    (hB : IsBlockFeasible ε B) : IsWeightedGraphLaplacian B :=
  (isWeightedGraphLaplacian_iff B).mpr ⟨hB.2.1, hB.1, hB.2.2.1⟩

end

/-- Per-block semidefinite feasible set in `Matrix α α ℝ` at connectivity margin `ε`. -/
def blockFeasibleSet (α : Type*) [Fintype α] [DecidableEq α] (ε : ℝ) : Set (Matrix α α ℝ) :=
  {B | IsBlockFeasible ε B}

theorem blockFeasibleSet_def (α : Type*) [Fintype α] [DecidableEq α] (ε : ℝ) :
    blockFeasibleSet α ε = {B | IsBlockFeasible ε B} := by rfl

variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp, grind =] theorem mem_blockFeasibleSet_iff {ε : ℝ} {B : Matrix α α ℝ} :
    B ∈ blockFeasibleSet α ε ↔ IsBlockFeasible ε B := by rfl

/-- Global feasibility on `V` is equivalent to block-diagonal assembly together with per-block
feasibility on each prescribed component `C j`. -/
theorem isFeasibleProblemP_iff_assembleBlocks {V ι : Type*} [Fintype V] [DecidableEq V]
    {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C) {ε : ℝ} {M : Matrix V V ℝ} :
    IsFeasibleProblemP C ε M ↔
      M = assembleBlocks hC (principalBlock C M) ∧
        ∀ j : ι, IsBlockFeasible ε (principalBlock C M j) := by
  rw [isFeasibleProblemP_iff]
  refine ⟨fun ⟨hMU, hSymm, hOff, hLMI⟩ ↦ ⟨eq_assembleBlocks_principalBlock hC hMU hOff,
      fun j ↦ ?_⟩, fun ⟨hEq, hBlk⟩ ↦ ?_⟩
  · have hLap := isWeightedGraphLaplacian_principalBlock hC hMU hSymm hOff j
    exact ⟨hLap.mulVec_one, hLap.isSymm, fun _ _ hpq ↦ hLap.apply_nonpos_of_ne hpq, hLMI j⟩
  · have hLapAll : IsWeightedGraphLaplacian (assembleBlocks hC (principalBlock C M)) :=
      (isWeightedGraphLaplacian_assembleBlocks_iff hC).mpr fun j ↦
        (hBlk j).isWeightedGraphLaplacian
    have hMU : assembleBlocks hC (principalBlock C M) * blockIndicatorMatrix C = 0 :=
      (assembleBlocks_mul_blockIndicatorMatrix_eq_zero_iff hC).mpr fun j ↦ (hBlk j).1
    rw [← hEq] at hLapAll hMU
    exact ⟨hMU, hLapAll.isSymm, fun _ _ hil ↦ hLapAll.apply_nonpos_of_ne hil,
      fun j ↦ (hBlk j).2.2.2⟩

/-- Assembled block matrices `assembleBlocks hC B` are globally feasible iff every `B j` is
block-feasible. -/
theorem isFeasibleProblemP_assembleBlocks_iff {V ι : Type*} [Fintype V] [DecidableEq V]
    {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C) {ε : ℝ}
    {B : ∀ j : ι, Matrix (C j) (C j) ℝ} :
    IsFeasibleProblemP C ε (assembleBlocks hC B) ↔ ∀ j : ι, IsBlockFeasible ε (B j) := by
  rw [isFeasibleProblemP_iff_assembleBlocks hC]
  have hpb : principalBlock C (assembleBlocks hC B) = B :=
    funext (principalBlock_assembleBlocks hC B)
  simp [hpb]

/-- For `0 ≤ ε`, `ε • Matrix.consensusProjMatrix α` is block-feasible. -/
theorem isBlockFeasible_smul_consensusProjMatrix {ε : ℝ} (hε : 0 ≤ ε) :
    IsBlockFeasible ε (ε • Matrix.consensusProjMatrix α) := by
  have hLap : IsWeightedGraphLaplacian (ε • Matrix.consensusProjMatrix α) :=
    isWeightedGraphLaplacian_smul_consensusProjMatrix hε
  exact ⟨hLap.mulVec_one, hLap.isSymm, fun _ _ hpq ↦ hLap.apply_nonpos_of_ne hpq, le_rfl⟩

/-- For `0 ≤ ε`, `blockFeasibleSet α ε` is nonempty. -/
theorem blockFeasibleSet_nonempty {ε : ℝ} (hε : 0 ≤ ε) : (blockFeasibleSet α ε).Nonempty :=
  ⟨ε • Matrix.consensusProjMatrix α, isBlockFeasible_smul_consensusProjMatrix hε⟩

/-- `blockFeasibleSet α ε` is closed in `Matrix α α ℝ`. -/
theorem isClosed_blockFeasibleSet (ε : ℝ) :
    IsClosed (blockFeasibleSet α ε) := by
  let S₁ : Set (Matrix α α ℝ) := ⋂ p : α, {B : Matrix α α ℝ | (B *ᵥ 1) p = 0}
  let S₂ : Set (Matrix α α ℝ) := ⋂ (p : α) (q : α), {B : Matrix α α ℝ | B q p = B p q}
  let S₃ : Set (Matrix α α ℝ) := ⋂ (p : α) (q : α) (_ : p ≠ q), {B : Matrix α α ℝ | B p q ≤ 0}
  let S₄ : Set (Matrix α α ℝ) := {B : Matrix α α ℝ | ε • Matrix.consensusProjMatrix α ≤ B}
  have hEq : blockFeasibleSet α ε = ((S₁ ∩ S₂) ∩ S₃) ∩ S₄ := by
    ext B
    simp only [S₁, S₂, S₃, S₄, mem_blockFeasibleSet_iff, isBlockFeasible_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred, funext_iff, Pi.zero_apply, Matrix.IsSymm, ← Matrix.ext_iff,
      Matrix.transpose_apply]
    tauto
  rw [hEq]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
      (isClosed_le continuous_const continuous_id)
  · refine isClosed_iInter fun p ↦ isClosed_eq ?_ continuous_const
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]; fun_prop
  · exact isClosed_iInter fun p ↦ isClosed_iInter fun q ↦
      isClosed_eq ((continuous_apply p).comp (continuous_apply q))
        ((continuous_apply q).comp (continuous_apply p))
  · exact isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply q).comp (continuous_apply p)) continuous_const

/-- `blockFeasibleSet α ε` is convex in `Matrix α α ℝ`. -/
theorem convex_blockFeasibleSet (ε : ℝ) :
    Convex ℝ (blockFeasibleSet α ε) := by
  intro B₁ h₁ B₂ h₂ a b ha hb hab
  rw [mem_blockFeasibleSet_iff, isBlockFeasible_iff] at h₁ h₂ ⊢
  refine ⟨?_, (h₁.2.1.smul a).add (h₂.2.1.smul b), fun p q hpq ↦ ?_, ?_⟩
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, h₁.1, h₂.1, smul_zero,
      smul_zero, add_zero]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (h₁.2.2.1 p q hpq))
      (mul_nonpos_of_nonneg_of_nonpos hb (h₂.2.2.1 p q hpq))
  · rw [Matrix.le_iff]
    have hcomb : a • B₁ + b • B₂ - ε • Matrix.consensusProjMatrix α =
        a • (B₁ - ε • Matrix.consensusProjMatrix α) +
          b • (B₂ - ε • Matrix.consensusProjMatrix α) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hcomb]
    exact ((Matrix.le_iff.mp h₁.2.2.2).smul ha).add ((Matrix.le_iff.mp h₂.2.2.2).smul hb)

/-- Existence and uniqueness of the per-block Frobenius minimizer on `blockFeasibleSet α ε`. -/
theorem existsUnique_minimizer_block (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃! BStar : Matrix α α ℝ, BStar ∈ blockFeasibleSet α ε ∧
      ∀ B ∈ blockFeasibleSet α ε, frobObjective B₀ BStar ≤ frobObjective B₀ B := by
  obtain ⟨W₀, hW₀⟩ := blockFeasibleSet_nonempty (α := α) hε
  let K : Set (Matrix α α ℝ) := blockFeasibleSet α ε ∩ Metric.closedBall B₀ ‖W₀ - B₀‖
  have hK_ne : K.Nonempty := ⟨W₀, hW₀, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall B₀ ‖W₀ - B₀‖).inter_left (isClosed_blockFeasibleSet (α := α) ε)
  obtain ⟨BStar, ⟨hmem, _⟩, hminK⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_frobObjective B₀).continuousOn
  have hopt : ∀ B ∈ blockFeasibleSet α ε, frobObjective B₀ BStar ≤ frobObjective B₀ B :=
    fun B hB ↦ by
      by_cases hball : B ∈ Metric.closedBall B₀ ‖W₀ - B₀‖
      · exact hminK ⟨hB, hball⟩
      · have hgt : ‖W₀ - B₀‖ < ‖B - B₀‖ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hball
        have hle₁ : frobObjective B₀ BStar ≤ frobObjective B₀ W₀ :=
          hminK ⟨hW₀, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
        have hle₂ : frobObjective B₀ W₀ ≤ frobObjective B₀ B := by
          simp only [frobObjective_apply]
          exact sq_le_sq' (by linarith [norm_nonneg (W₀ - B₀), norm_nonneg (B - B₀)]) hgt.le
        exact hle₁.trans hle₂
  refine ⟨BStar, ⟨hmem, hopt⟩, fun B' ⟨hmem', hopt'⟩ ↦ ?_⟩
  by_contra hne
  have hmid : (1 / 2 : ℝ) • B' + (1 / 2 : ℝ) • BStar ∈ blockFeasibleSet α ε :=
    convex_blockFeasibleSet (α := α) ε hmem' hmem (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_frobObjective B₀).2 (Set.mem_univ B') (Set.mem_univ BStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  linarith [hopt _ hmid, hopt' BStar hmem, hopt B' hmem']

/-- Canonical unique minimizer $M_j^\star$ of `frobObjective B₀` over `blockFeasibleSet α ε`. -/
noncomputable def nearestBlockLaplacian (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Matrix α α ℝ :=
  (existsUnique_minimizer_block B₀ hε).choose

/-- `nearestBlockLaplacian B₀ hε` belongs to `blockFeasibleSet α ε`. -/
theorem nearestBlockLaplacian_mem_blockFeasibleSet (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    nearestBlockLaplacian B₀ hε ∈ blockFeasibleSet α ε :=
  (existsUnique_minimizer_block B₀ hε).choose_spec.1.1

/-- `nearestBlockLaplacian B₀ hε` satisfies `IsBlockFeasible ε`. -/
theorem isBlockFeasible_nearestBlockLaplacian (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsBlockFeasible ε (nearestBlockLaplacian B₀ hε) :=
  nearestBlockLaplacian_mem_blockFeasibleSet B₀ hε

/-- `nearestBlockLaplacian B₀ hε` is a weighted graph Laplacian. -/
theorem isWeightedGraphLaplacian_nearestBlockLaplacian (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsWeightedGraphLaplacian (nearestBlockLaplacian B₀ hε) :=
  (isBlockFeasible_nearestBlockLaplacian B₀ hε).isWeightedGraphLaplacian

/-- Optimality of `nearestBlockLaplacian B₀ hε` over `blockFeasibleSet α ε`. -/
theorem frobObjective_nearestBlockLaplacian_le (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {B : Matrix α α ℝ} (hB : B ∈ blockFeasibleSet α ε) :
    frobObjective B₀ (nearestBlockLaplacian B₀ hε) ≤ frobObjective B₀ B :=
  (existsUnique_minimizer_block B₀ hε).choose_spec.1.2 B hB

/-- Uniqueness characterization of `nearestBlockLaplacian B₀ hε`. -/
theorem nearestBlockLaplacian_unique (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε) {B : Matrix α α ℝ}
    (hmem : B ∈ blockFeasibleSet α ε)
    (hmin : ∀ N ∈ blockFeasibleSet α ε, frobObjective B₀ B ≤ frobObjective B₀ N) :
    B = nearestBlockLaplacian B₀ hε :=
  (existsUnique_minimizer_block B₀ hε).choose_spec.2 B ⟨hmem, hmin⟩

/-- Fixed-point characterization: `nearestBlockLaplacian B₀ hε = B₀ ↔ B₀ ∈ blockFeasibleSet α ε`.
-/
theorem nearestBlockLaplacian_eq_self_iff_mem_blockFeasibleSet (B₀ : Matrix α α ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    nearestBlockLaplacian B₀ hε = B₀ ↔ B₀ ∈ blockFeasibleSet α ε := by
  refine ⟨fun h ↦ h ▸ nearestBlockLaplacian_mem_blockFeasibleSet B₀ hε, fun hB₀ ↦ ?_⟩
  exact (nearestBlockLaplacian_unique B₀ hε hB₀ fun N _ ↦ by
    rw [frobObjective_self]; exact frobObjective_nonneg B₀ N).symm

/-- On a subsingleton vertex type, `Matrix.consensusProjMatrix α` vanishes identically. -/
theorem consensusProjMatrix_eq_zero_of_subsingleton [Subsingleton α] :
    Matrix.consensusProjMatrix α = 0 := by
  ext i j; cases Subsingleton.elim i j
  have hcard : Fintype.card α = 1 := Fintype.card_eq_one_iff.mpr ⟨i, fun y ↦ Subsingleton.elim y i⟩
  simp [Matrix.consensusProjMatrix_apply, hcard]

/-- On a subsingleton block, `0` is the unique block-feasible matrix at every `ε`. -/
theorem isBlockFeasible_iff_eq_zero_of_subsingleton [Subsingleton α] (ε : ℝ) (B : Matrix α α ℝ) :
    IsBlockFeasible ε B ↔ B = 0 := by
  rw [isBlockFeasible_iff, consensusProjMatrix_eq_zero_of_subsingleton, smul_zero]
  refine ⟨fun ⟨hB1, _, _, _⟩ ↦ Matrix.ext fun i j ↦ ?_, fun h0 ↦ ?_⟩
  · have hrow : ∑ k : α, B i k = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hB1 i
    rwa [Finset.sum_eq_single j (fun k _ hkj ↦ absurd (Subsingleton.elim k j) hkj)
      (fun habs ↦ absurd (Finset.mem_univ j) habs)] at hrow
  · subst h0; exact ⟨Matrix.zero_mulVec 1, Matrix.isSymm_zero, fun _ _ _ ↦ le_rfl, le_rfl⟩

/-- On a subsingleton block, `nearestBlockLaplacian B₀ hε = 0`. -/
@[simp] theorem nearestBlockLaplacian_eq_zero_of_subsingleton [Subsingleton α]
    (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    nearestBlockLaplacian B₀ hε = 0 :=
  (isBlockFeasible_iff_eq_zero_of_subsingleton ε _).mp
    (isBlockFeasible_nearestBlockLaplacian B₀ hε)

/-- When `Fintype.card α ≤ 1` (including singleton blocks), `nearestBlockLaplacian B₀ hε = 0`. -/
theorem nearestBlockLaplacian_eq_zero_of_card_le_one (hcard : Fintype.card α ≤ 1)
    (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    nearestBlockLaplacian B₀ hε = 0 := by
  have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hcard
  exact nearestBlockLaplacian_eq_zero_of_subsingleton B₀ hε

end BlockSubproblem

/-! ### 2. Reduced Disagreement-Basis Semidefinite Equivalence -/

section ReducedDisagreementSDP

variable {α κ : Type*}

/-- Reduced per-block feasibility predicate replacing the centering-projector inequality by the
reduced linear matrix inequality `ε • 1 ≤ Qᵀ * B * Q`. -/
def IsReducedBlockFeasible [Fintype α] [DecidableEq κ] (Q : Matrix α κ ℝ) (ε : ℝ)
    (B : Matrix α α ℝ) : Prop :=
  B *ᵥ 1 = 0 ∧ B.IsSymm ∧ (∀ p q : α, p ≠ q → B p q ≤ 0) ∧ ε • (1 : Matrix κ κ ℝ) ≤ Qᵀ * B * Q

theorem isReducedBlockFeasible_def [Fintype α] [DecidableEq κ] (Q : Matrix α κ ℝ) (ε : ℝ)
    (B : Matrix α α ℝ) :
    IsReducedBlockFeasible Q ε B ↔ B *ᵥ 1 = 0 ∧ B.IsSymm ∧ (∀ p q : α, p ≠ q → B p q ≤ 0) ∧
      ε • (1 : Matrix κ κ ℝ) ≤ Qᵀ * B * Q := by rfl

@[simp, grind =] theorem isReducedBlockFeasible_iff [Fintype α] [DecidableEq κ]
    (Q : Matrix α κ ℝ) (ε : ℝ) (B : Matrix α α ℝ) :
    IsReducedBlockFeasible Q ε B ↔ B *ᵥ 1 = 0 ∧ B.IsSymm ∧ (∀ p q : α, p ≠ q → B p q ≤ 0) ∧
      ε • (1 : Matrix κ κ ℝ) ≤ Qᵀ * B * Q := by rfl

/-- Reduced per-block semidefinite feasible set with respect to `Q : Matrix α κ ℝ`. -/
def reducedBlockFeasibleSet [Fintype α] [DecidableEq κ] (Q : Matrix α κ ℝ) (ε : ℝ) :
    Set (Matrix α α ℝ) :=
  {B | IsReducedBlockFeasible Q ε B}

theorem reducedBlockFeasibleSet_def [Fintype α] [DecidableEq κ] (Q : Matrix α κ ℝ) (ε : ℝ) :
    reducedBlockFeasibleSet Q ε = {B | IsReducedBlockFeasible Q ε B} := by rfl

@[simp, grind =] theorem mem_reducedBlockFeasibleSet_iff [Fintype α] [DecidableEq κ]
    {Q : Matrix α κ ℝ} {ε : ℝ} {B : Matrix α α ℝ} :
    B ∈ reducedBlockFeasibleSet Q ε ↔ IsReducedBlockFeasible Q ε B := by rfl

/-- Equivalence between `IsReducedBlockFeasible Q ε B` and `IsBlockFeasible ε B` for any
disagreement basis `Q`. -/
theorem isReducedBlockFeasible_iff_isBlockFeasible_of_isDisagreementBasis [Fintype α]
    [DecidableEq α] [Fintype κ] [DecidableEq κ] {Q : Matrix α κ ℝ}
    (hQ : Matrix.IsDisagreementBasis Q) (ε : ℝ) (B : Matrix α α ℝ) :
    IsReducedBlockFeasible Q ε B ↔ IsBlockFeasible ε B := by
  rw [isReducedBlockFeasible_iff, isBlockFeasible_iff]
  refine ⟨fun ⟨h1, hS, hO, hR⟩ ↦
      ⟨h1, hS, hO, (loewner_smul_consensusProjMatrix_iff_reduced hQ hS h1).mpr hR⟩,
    fun ⟨h1, hS, hO, hL⟩ ↦
      ⟨h1, hS, hO, (loewner_smul_consensusProjMatrix_iff_reduced hQ hS h1).mp hL⟩⟩

/-- On any nonempty finite block `α`, for every matrix `Q : Matrix α κ ℝ` of width
`Fintype.card α - 1` whose columns form an orthonormal basis of `1⊥` (`Qᵀ *ᵥ 1 = 0` and
`Qᵀ * Q = 1`), `IsReducedBlockFeasible Q ε B` is equivalent to `IsBlockFeasible ε B`. -/
theorem isReducedBlockFeasible_iff_isBlockFeasible [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype κ] [DecidableEq κ] {Q : Matrix α κ ℝ}
    (hcard : Fintype.card κ = Fintype.card α - 1) (hQ1 : Qᵀ *ᵥ (1 : α → ℝ) = 0)
    (hQtQ : Qᵀ * Q = 1) (ε : ℝ) (B : Matrix α α ℝ) :
    IsReducedBlockFeasible Q ε B ↔ IsBlockFeasible ε B :=
  isReducedBlockFeasible_iff_isBlockFeasible_of_isDisagreementBasis
    ((isDisagreementBasis_iff_transpose_mulVec_one_and_orthonormal hcard).mpr ⟨hQ1, hQtQ⟩) ε B

/-- Equality of `reducedBlockFeasibleSet Q ε` and `blockFeasibleSet α ε` for every orthonormal
basis `Q` of `1⊥`. -/
theorem reducedBlockFeasibleSet_eq_blockFeasibleSet [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype κ] [DecidableEq κ] {Q : Matrix α κ ℝ}
    (hcard : Fintype.card κ = Fintype.card α - 1) (hQ1 : Qᵀ *ᵥ (1 : α → ℝ) = 0)
    (hQtQ : Qᵀ * Q = 1) (ε : ℝ) :
    reducedBlockFeasibleSet Q ε = blockFeasibleSet α ε := by
  ext B; exact isReducedBlockFeasible_iff_isBlockFeasible hcard hQ1 hQtQ ε B

/-- Every nonempty finite block `α` admits an orthonormal basis matrix of `1⊥`. -/
theorem exists_orthonormal_basis_one_perp [Fintype α] [Nonempty α] :
    ∃ Q : Matrix α (Fin (Fintype.card α - 1)) ℝ, Qᵀ *ᵥ (1 : α → ℝ) = 0 ∧ Qᵀ * Q = 1 := by
  classical
  obtain ⟨Q, hQ⟩ := Matrix.exists_isDisagreementBasis (ι := α)
  exact ⟨Q, (isDisagreementBasis_iff_transpose_mulVec_one_and_orthonormal
    (Fintype.card_fin _)).mp hQ⟩

/-- Minimizing `frobObjective B₀` over `reducedBlockFeasibleSet Q ε` has the unique minimizer
`nearestBlockLaplacian B₀ hε`, independent of the choice of orthonormal basis `Q` of `1⊥`. -/
theorem eq_nearestBlockLaplacian_iff_reduced [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype κ] [DecidableEq κ] {Q : Matrix α κ ℝ}
    (hcard : Fintype.card κ = Fintype.card α - 1) (hQ1 : Qᵀ *ᵥ (1 : α → ℝ) = 0)
    (hQtQ : Qᵀ * Q = 1) (B₀ : Matrix α α ℝ) {ε : ℝ} (hε : 0 ≤ ε) {BStar : Matrix α α ℝ} :
    BStar = nearestBlockLaplacian B₀ hε ↔
      BStar ∈ reducedBlockFeasibleSet Q ε ∧
        ∀ B ∈ reducedBlockFeasibleSet Q ε, frobObjective B₀ BStar ≤ frobObjective B₀ B := by
  rw [reducedBlockFeasibleSet_eq_blockFeasibleSet hcard hQ1 hQtQ ε]
  exact ⟨fun h ↦ h ▸ ⟨nearestBlockLaplacian_mem_blockFeasibleSet B₀ hε,
      fun _ hB ↦ frobObjective_nearestBlockLaplacian_le B₀ hε hB⟩,
    fun ⟨hmem, hmin⟩ ↦ nearestBlockLaplacian_unique B₀ hε hmem hmin⟩

end ReducedDisagreementSDP

/-! ### 3. Orthogonal Frobenius Decomposition and Blockwise Assembly -/

section BlockwiseAssembly

private lemma finite_index_of_partition {V ι : Type*} [Finite V] {C : ι → Set V}
    (hC : IndexedPartition C) : Finite ι :=
  Finite.of_injective hC.some fun a b hab ↦ hC.eq_of_mem (hC.some_mem a) (hab ▸ hC.some_mem b)

/-- Orthogonal decomposition of `frobObjective L (assembleBlocks hC B)` into per-block objectives
plus the constant sum of squared cross-block entries of `L`. -/
theorem frobObjective_assembleBlocks_eq_sum_add_offDiag {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C)
    (B : ∀ j : ι, Matrix (C j) (C j) ℝ) (L : Matrix V V ℝ) :
    frobObjective L (assembleBlocks hC B) =
      (∑ j : ι, frobObjective (principalBlock C L j) (B j)) +
        ∑ j₁ : ι, ∑ j₂ ∈ Finset.univ.erase j₁, ∑ u : C j₁, ∑ v : C j₂, (L u.1 v.1) ^ 2 := by
  simp_rw [frobObjective_eq_sum_sq]; exact sum_sq_sub_assembleBlocks_eq_diag_add_offDiag hC B L

/-- For every `M ∈ feasibleSet C ε`, `frobObjective L M` decomposes into within-block Frobenius
objectives plus the constant off-diagonal block norm of `L`. -/
theorem frobObjective_eq_sum_principalBlock_add_offDiag {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} {M : Matrix V V ℝ} (hM : M ∈ feasibleSet C ε) :
    frobObjective L M =
      (∑ j : ι, frobObjective (principalBlock C L j) (principalBlock C M j)) +
        ∑ j₁ : ι, ∑ j₂ ∈ Finset.univ.erase j₁, ∑ u : C j₁, ∑ v : C j₂, (L u.1 v.1) ^ 2 := by
  rw [mem_feasibleSet_iff, isFeasibleProblemP_iff] at hM
  conv_lhs => rw [eq_assembleBlocks_principalBlock hC hM.1 hM.2.2.1]
  exact frobObjective_assembleBlocks_eq_sum_add_offDiag hC (principalBlock C M) L

/-- Assembling the independent per-block minimizers `nearestBlockLaplacian (principalBlock C L j)`
yields the unique global minimizer `nearestComponentLaplacian hC L hε`. -/
theorem nearestComponentLaplacian_eq_assembleBlocks {V ι : Type*} [Fintype V] [DecidableEq V]
    {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    nearestComponentLaplacian hC L hε =
      assembleBlocks hC (fun j ↦ nearestBlockLaplacian (principalBlock C L j) hε) := by
  have := finite_index_of_partition hC
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  let BStar : ∀ j : ι, Matrix (C j) (C j) ℝ :=
    fun j ↦ nearestBlockLaplacian (principalBlock C L j) hε
  have hmem : assembleBlocks hC BStar ∈ feasibleSet C ε :=
    (mem_feasibleSet_iff.trans (isFeasibleProblemP_assembleBlocks_iff hC)).mpr fun j ↦
      isBlockFeasible_nearestBlockLaplacian (principalBlock C L j) hε
  refine (nearestComponentLaplacian_unique hC L hε hmem fun N hN ↦ ?_).symm
  rw [frobObjective_assembleBlocks_eq_sum_add_offDiag hC BStar L,
    frobObjective_eq_sum_principalBlock_add_offDiag hC L hN]
  have hN_blk := ((isFeasibleProblemP_iff_assembleBlocks hC).mp (mem_feasibleSet_iff.mp hN)).2
  exact add_le_add_left (Finset.sum_le_sum fun j _ ↦
    frobObjective_nearestBlockLaplacian_le (principalBlock C L j) hε (hN_blk j)) _

/-- Each principal block of `nearestComponentLaplacian hC L hε` equals the corresponding per-block
minimizer `nearestBlockLaplacian (principalBlock C L j) hε`. -/
@[simp] theorem principalBlock_nearestComponentLaplacian {V ι : Type*} [Fintype V] [DecidableEq V]
    {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (j : ι) :
    principalBlock C (nearestComponentLaplacian hC L hε) j =
      nearestBlockLaplacian (principalBlock C L j) hε := by
  rw [nearestComponentLaplacian_eq_assembleBlocks hC L hε, principalBlock_assembleBlocks]

/-- On any block `C j` with `Fintype.card (C j) ≤ 1`, the `j`-th principal block of
`nearestComponentLaplacian hC L hε` vanishes identically. -/
theorem principalBlock_nearestComponentLaplacian_eq_zero_of_card_le_one {V ι : Type*} [Fintype V]
    [DecidableEq V] {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) {j : ι} (hj : Fintype.card (C j) ≤ 1) :
    principalBlock C (nearestComponentLaplacian hC L hε) j = 0 := by
  rw [principalBlock_nearestComponentLaplacian hC L hε j]
  exact nearestBlockLaplacian_eq_zero_of_card_le_one hj _ hε

end BlockwiseAssembly

/-! ### 4. Early-Stopping Sharp Characterization, `Fin 2` Counterexample, and Weight Cleanup -/

section EarlyStoppingAndCleanup

private lemma reachable_of_principalBlock {V ι : Type*} {C : ι → Set V} {M : Matrix V V ℝ}
    {j : ι} {u' v' : C j} (h : (laplacianGraph (principalBlock C M j)).Reachable u' v') :
    (laplacianGraph M).Reachable u'.1 v'.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b _ hadj _ ih =>
    rw [laplacianGraph_adj, principalBlock_apply, principalBlock_apply] at hadj
    exact ((laplacianGraph_adj M a.1 b.1).mpr ⟨Subtype.coe_ne_coe.mpr hadj.1, hadj.2⟩).reachable
      |>.trans ih

private lemma feasible_reachable_iff_index_eq {V ι : Type*} [Fintype V] [DecidableEq V]
    {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C) {ε : ℝ} (hε : 0 < ε)
    {M : Matrix V V ℝ} (hM : IsFeasibleProblemP C ε M) (u v : V) :
    (laplacianGraph M).Reachable u v ↔ hC.index u = hC.index v := by
  rcases (isFeasibleProblemP_iff C ε M).mp hM with ⟨hMU, hSymm, hOff, hLMI⟩
  refine ⟨fun hreach ↦ ?_, fun hidx ↦ ?_⟩
  · obtain ⟨w⟩ := hreach
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have hb : b ∈ C (hC.index a) := by
        by_contra hb_not
        exact not_laplacianGraph_adj_of_mem_of_notMem hC hMU hSymm hOff (hC.mem_index a) hb_not
          hadj
      exact (hC.mem_iff_index_eq.mp hb).symm.trans ih
  · let j := hC.index u
    have hBj : IsWeightedGraphLaplacian (principalBlock C M j) :=
      isWeightedGraphLaplacian_principalBlock hC hMU hSymm hOff j
    have : Nonempty (C j) := nonempty_block_of_indexedPartition hC j
    have hconn : (laplacianGraph (principalBlock C M j)).Connected :=
      hBj.connected_laplacianGraph_iff_ker_eq_span_one.mpr
        (ker_toLin'_eq_span_one_of_loewner_smul_consensusProjMatrix hε hBj.mulVec_one (hLMI j))
    exact reachable_of_principalBlock
      (hconn ⟨u, hC.mem_index u⟩ ⟨v, hC.mem_iff_index_eq.mpr hidx.symm⟩)

private noncomputable def feasible_connectedComponentEquiv {V ι : Type*} [Fintype V]
    [DecidableEq V] {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C) {ε : ℝ}
    (hε : 0 < ε) {M : Matrix V V ℝ} (hM : IsFeasibleProblemP C ε M) :
    (laplacianGraph M).ConnectedComponent ≃ ι where
  toFun := Quot.lift hC.index fun u v huv ↦
    (feasible_reachable_iff_index_eq hC hε hM u v).mp huv
  invFun j := (laplacianGraph M).connectedComponentMk (hC.some j)
  left_inv := SimpleGraph.ConnectedComponent.ind fun v ↦
    SimpleGraph.ConnectedComponent.eq.mpr
      ((feasible_reachable_iff_index_eq hC hε hM _ _).mpr (hC.index_some (hC.index v)))
  right_inv j := hC.index_some j

private lemma feasible_supp_connectedComponentMk_some {V ι : Type*} [Fintype V] [DecidableEq V]
    {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C) {ε : ℝ} (hε : 0 < ε)
    {M : Matrix V V ℝ} (hM : IsFeasibleProblemP C ε M) (j : ι) :
    ((laplacianGraph M).connectedComponentMk (hC.some j)).supp = C j := by
  ext v
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    feasible_reachable_iff_index_eq hC hε hM, hC.index_some, hC.mem_iff_index_eq]

private lemma feasible_range_supp_eq {V ι : Type*} [Fintype V] [DecidableEq V] {C : ι → Set V}
    [∀ j, Fintype (C j)] (hC : IndexedPartition C) {ε : ℝ} (hε : 0 < ε) {M : Matrix V V ℝ}
    (hM : IsFeasibleProblemP C ε M) :
    Set.range (SimpleGraph.ConnectedComponent.supp :
        (laplacianGraph M).ConnectedComponent → Set V) = Set.range C := by
  ext S; refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    let e := feasible_connectedComponentEquiv hC hε hM
    exact ⟨e c, (feasible_supp_connectedComponentMk_some hC hε hM (e c)).symm.trans
      (congrArg SimpleGraph.ConnectedComponent.supp (e.symm_apply_apply c))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(laplacianGraph M).connectedComponentMk (hC.some j),
      feasible_supp_connectedComponentMk_some hC hε hM j⟩

/-- For any weighted graph Laplacian `B` on `α`, `ε • Matrix.consensusProjMatrix α ≤ B` holds iff
`ε ≤ ascEigenvalues hB.posSemidef.isHermitian ⟨1, hcard⟩` whenever `2 ≤ Fintype.card α`. -/
theorem loewner_smul_consensusProjMatrix_iff_le_ascEigenvalues_one {α : Type*} [Fintype α]
    [DecidableEq α] {B : Matrix α α ℝ} (hB : IsWeightedGraphLaplacian B) {ε : ℝ} :
    ε • Matrix.consensusProjMatrix α ≤ B ↔
      ∀ hcard : 2 ≤ Fintype.card α, ε ≤ ascEigenvalues hB.posSemidef.isHermitian ⟨1, hcard⟩ := by
  by_cases hε : 0 ≤ ε
  · refine ⟨fun hle hcard ↦ le_ascEigenvalues_one_of_loewner_smul_consensusProjMatrix
        hB.posSemidef.isHermitian hε hB.mulVec_one hle hcard, fun heig ↦ ?_⟩
    by_cases hcard : 2 ≤ Fintype.card α
    · rcases eq_or_lt_of_le hε with rfl | hεpos
      · rw [zero_smul, Matrix.nonneg_iff_posSemidef]; exact hB.posSemidef
      · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
        have hconn : (laplacianGraph B).Connected :=
          (hB.connected_laplacianGraph_iff_ascEigenvalues_one_pos hcard).mpr
            (hεpos.trans_le (heig hcard))
        have hker_span := hB.connected_laplacianGraph_iff_ker_eq_span_one.mp hconn
        have hker : ∀ x, B *ᵥ x = 0 → ∀ i j, x i = x j := fun x hx i j ↦ by
          have hmem : x ∈ LinearMap.ker B.toLin' := by rwa [LinearMap.mem_ker, Matrix.toLin'_apply]
          rw [hker_span, Submodule.mem_span_singleton] at hmem; obtain ⟨c, rfl⟩ := hmem; rfl
        obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis (ι := α)
        refine (loewner_smul_consensusProjMatrix_iff_reduced hR hB.isSymm hB.mulVec_one).mpr ?_
        rw [Matrix.le_iff]
        have hSymmRed : (Rᵀ * B * R).IsSymm := Matrix.isHermitian_iff_isSymm.mp
          (Matrix.isHermitian_reducedMatrix hB.posSemidef.isHermitian R)
        have hHerm : (Rᵀ * B * R - ε • (1 : Matrix (Fin (Fintype.card α - 1)) _ ℝ)).IsHermitian :=
          Matrix.isHermitian_iff_isSymm.mpr (hSymmRed.sub (Matrix.isSymm_one.smul ε))
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
        have hsand :=
          (Matrix.reducedMatrix_rayleigh_sandwich hB.posSemidef hB.mulVec_one hker hcard hR w).1
        rw [← ascEigenvalues_one_eq_secondSmallestEigenvalue] at hsand
        have hle_w := mul_le_mul_of_nonneg_right (heig hcard) (dotProduct_self_star_nonneg w)
        simp only [star_trivial] at hle_w
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
        linarith
    · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [consensusProjMatrix_eq_zero_of_subsingleton, smul_zero, Matrix.nonneg_iff_posSemidef]
      exact hB.posSemidef
  · push Not at hε
    refine ⟨fun _ hcard ↦ hε.le.trans (ascEigenvalues_nonneg hB.posSemidef ⟨1, hcard⟩),
      fun _ ↦ ?_⟩
    rw [Matrix.le_iff]
    have hrewrite : B - ε • Matrix.consensusProjMatrix α =
        B + (-ε) • Matrix.consensusProjMatrix α := by rw [neg_smul, sub_eq_add_neg]
    rw [hrewrite]
    exact hB.posSemidef.add (Matrix.posSemidef_consensusProjMatrix.smul (by linarith))

private lemma mul_blockIndicatorMatrix_eq_zero_of_range_supp_eq {V ι : Type*} [Fintype V]
    {C : ι → Set V} {L : Matrix V V ℝ} (hL : IsWeightedGraphLaplacian L)
    (hcomp : Set.range (SimpleGraph.ConnectedComponent.supp :
        (laplacianGraph L).ConnectedComponent → Set V) = Set.range C) :
    L * blockIndicatorMatrix C = 0 := by
  classical
  rw [mul_blockIndicatorMatrix_eq_zero_iff]; intro j
  obtain ⟨c, hc⟩ : C j ∈ Set.range (SimpleGraph.ConnectedComponent.supp :
      (laplacianGraph L).ConnectedComponent → Set V) := hcomp.symm ▸ ⟨j, rfl⟩
  have hmem : blockIndicatorVec c.supp ∈ LinearMap.ker L.toLin' := by
    rw [hL.ker_toLin'_eq_span_connectedComponent_indicator]; exact Submodule.subset_span ⟨c, rfl⟩
  rwa [LinearMap.mem_ker, Matrix.toLin'_apply, hc] at hmem

/-- Sharp early-stopping characterization when `laplacianGraph L` already has connected components
`C`: `nearestComponentLaplacian hC L hε = L` holds iff `ε ≤ λ_2(L[C_j, C_j])` on every block `C_j`
with `2 ≤ Fintype.card (C j)`. -/
theorem nearestComponentLaplacian_eq_self_iff_of_connectedComponents_eq {V ι : Type*} [Fintype V]
    [DecidableEq V] {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C)
    {L : Matrix V V ℝ} (hL : IsWeightedGraphLaplacian L)
    (hcomp : Set.range (SimpleGraph.ConnectedComponent.supp :
        (laplacianGraph L).ConnectedComponent → Set V) = Set.range C)
    {ε : ℝ} (hε : 0 ≤ ε) :
    nearestComponentLaplacian hC L hε = L ↔
      ∀ j : ι, ∀ h2 : 2 ≤ Fintype.card (C j),
        ε ≤ ascEigenvalues
          (Matrix.isHermitian_iff_isSymm.mpr (isSymm_principalBlock hL.isSymm j)) ⟨1, h2⟩ := by
  rw [nearestComponentLaplacian_eq_self_iff_mem_feasibleSet, mem_feasibleSet_iff,
    isFeasibleProblemP_iff]
  have hLU := mul_blockIndicatorMatrix_eq_zero_of_range_supp_eq hL hcomp
  have hLj := isWeightedGraphLaplacian_principalBlock hC hLU hL.isSymm
    (fun _ _ hil ↦ hL.apply_nonpos_of_ne hil)
  exact ⟨fun ⟨_, _, _, hLMI⟩ j h2 ↦
      (loewner_smul_consensusProjMatrix_iff_le_ascEigenvalues_one (hLj j)).mp (hLMI j) h2,
    fun heig ↦ ⟨hLU, hL.isSymm, fun _ _ hil ↦ hL.apply_nonpos_of_ne hil, fun j ↦
      (loewner_smul_consensusProjMatrix_iff_le_ascEigenvalues_one (hLj j)).mpr (heig j)⟩⟩

/-- Unconditional fixed-point characterization for `0 < ε` on a weighted graph Laplacian `L`:
`nearestComponentLaplacian hC L hε.le = L` iff `laplacianGraph L` has connected components `C` and
every non-singleton block has second eigenvalue at least `ε`. -/
theorem nearestComponentLaplacian_eq_self_iff_connectedComponents_and_ascEigenvalues
    {V ι : Type*} [Fintype V] [DecidableEq V] {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) {L : Matrix V V ℝ} (hL : IsWeightedGraphLaplacian L) {ε : ℝ}
    (hε : 0 < ε) :
    nearestComponentLaplacian hC L hε.le = L ↔
      Set.range (SimpleGraph.ConnectedComponent.supp :
          (laplacianGraph L).ConnectedComponent → Set V) = Set.range C ∧
        ∀ j : ι, ∀ h2 : 2 ≤ Fintype.card (C j),
          ε ≤ ascEigenvalues
            (Matrix.isHermitian_iff_isSymm.mpr (isSymm_principalBlock hL.isSymm j)) ⟨1, h2⟩ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hcomp, heig⟩ ↦
    (nearestComponentLaplacian_eq_self_iff_of_connectedComponents_eq hC hL hcomp hε.le).mpr heig⟩
  have hcomp := feasible_range_supp_eq hC hε
    (heq ▸ isFeasibleProblemP_nearestComponentLaplacian hC L hε.le)
  exact ⟨hcomp, (nearestComponentLaplacian_eq_self_iff_of_connectedComponents_eq hC hL hcomp
    hε.le).mp heq⟩

/-- Single-block partition `Unit → Set (Fin 2)` assigning `() ↦ Set.univ`. -/
def fin2SinglePartition : IndexedPartition (fun _ : Unit ↦ (Set.univ : Set (Fin 2))) where
  eq_of_mem _ _ := rfl
  some _ := 0
  some_mem _ := trivial
  index _ := ()
  mem_index _ := trivial

/-- Concrete two-vertex counterexample showing that having the prescribed connected components
alone does not imply `nearestComponentLaplacian = L`: for `L = (⊤ : SimpleGraph (Fin 2)).lapMatrix`
($\lambda_2(L) = 2$), single block `Set.univ`, and `ε = 3 > 0`, `laplacianGraph L` already has the
prescribed connected component `Set.univ`, yet `L ∉ feasibleSet` and
`nearestComponentLaplacian ≠ L`. -/
theorem nearestComponentLaplacian_ne_self_fin2_counterexample :
    let L : Matrix (Fin 2) (Fin 2) ℝ := (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    let C : Unit → Set (Fin 2) := fun _ ↦ Set.univ
    IsWeightedGraphLaplacian L ∧
      Set.range (SimpleGraph.ConnectedComponent.supp :
          (laplacianGraph L).ConnectedComponent → Set (Fin 2)) = Set.range C ∧
      L ∉ feasibleSet C (3 : ℝ) ∧
      nearestComponentLaplacian fin2SinglePartition L (by norm_num : (0 : ℝ) ≤ 3) ≠ L := by
  intro L C
  have hL : IsWeightedGraphLaplacian L := isWeightedGraphLaplacian_lapMatrix ⊤
  have hcomp : Set.range (SimpleGraph.ConnectedComponent.supp :
      (laplacianGraph L).ConnectedComponent → Set (Fin 2)) = Set.range C := by
    rw [laplacianGraph_lapMatrix]
    have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.Connected.mk fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [huv])
    ext S; simp only [C, Set.mem_range]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨(), ?_⟩,
      fun ⟨_, hS⟩ ↦ ⟨(⊤ : SimpleGraph (Fin 2)).connectedComponentMk 0, ?_⟩⟩
    · rw [← hc]; ext v; obtain ⟨u, hu⟩ := c.nonempty_supp
      refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
      rw [← hu]; exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v u)
    · rw [← hS]; ext v; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v 0)
  have hnot_feas : L ∉ feasibleSet C (3 : ℝ) := by
    intro hfeas
    rw [mem_feasibleSet_iff, isFeasibleProblemP_iff] at hfeas
    let u₀ : C () := ⟨0, trivial⟩
    let u₁ : C () := ⟨1, trivial⟩
    let x : C () → ℝ := fun u ↦ if u.1 = 0 then 1 else -1
    have hsum_eq : ∀ f : C () → ℝ, (∑ u : C (), f u) = f u₀ + f u₁ := fun f ↦ by
      let e : Fin 2 ≃ C () := ⟨fun i ↦ ⟨i, trivial⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [← e.sum_comp, Fin.sum_univ_two]; rfl
    have hx1 : x ⬝ᵥ (1 : C () → ℝ) = 0 := by simp [dotProduct, hsum_eq, x, u₀, u₁]
    have hxx : x ⬝ᵥ x = 2 := by simp [dotProduct, hsum_eq, x, u₀, u₁]; norm_num
    have hLx : x ⬝ᵥ (principalBlock C L () *ᵥ x) = 4 := by
      simp only [dotProduct, Matrix.mulVec, hsum_eq, principalBlock_apply, x, u₀, u₁, L,
        lapMatrix_eq_graphLaplacianOfWeights, graphLaplacianOfWeights_apply,
        SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, Fin.sum_univ_two]
      norm_num
    have hge := dotProduct_ge_smul_of_loewner_smul_consensusProjMatrix (hfeas.2.2.2 ()) hx1
    rw [hxx, hLx] at hge; linarith
  exact ⟨hL, hcomp, hnot_feas, fun heq ↦ hnot_feas
    ((nearestComponentLaplacian_eq_self_iff_mem_feasibleSet fin2SinglePartition L
      (by norm_num : (0 : ℝ) ≤ 3)).mp heq)⟩

/-- Weight-cleanup operator setting entries of `W` with `|W i j| < τ` to `0` and retaining entries
with `τ ≤ |W i j|`. -/
noncomputable def thresholdWeights {V : Type*} (W : Matrix V V ℝ) (τ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ @ite _ (|W i j| < τ) (Classical.propDecidable _) 0 (W i j)

theorem thresholdWeights_def {V : Type*} (W : Matrix V V ℝ) (τ : ℝ) :
    thresholdWeights W τ =
      Matrix.of fun i j ↦ @ite _ (|W i j| < τ) (Classical.propDecidable _) 0 (W i j) := by rfl

@[simp] theorem thresholdWeights_apply_of_lt {V : Type*} (W : Matrix V V ℝ) {τ : ℝ} {i j : V}
    (h : |W i j| < τ) : thresholdWeights W τ i j = 0 := by
  classical simp [thresholdWeights_def, h]

@[simp] theorem thresholdWeights_apply_of_le {V : Type*} (W : Matrix V V ℝ) {τ : ℝ} {i j : V}
    (h : τ ≤ |W i j|) : thresholdWeights W τ i j = W i j := by
  classical simp [thresholdWeights_def, not_lt.mpr h]

/-- For `τ ≤ 0`, `thresholdWeights W τ = W`. -/
@[simp] theorem thresholdWeights_of_nonpos {V : Type*} (W : Matrix V V ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    thresholdWeights W τ = W := by
  ext i j; exact thresholdWeights_apply_of_le W (hτ.trans (abs_nonneg _))

/-- Symmetry is preserved by `thresholdWeights`. -/
theorem isSymm_thresholdWeights {V : Type*} {W : Matrix V V ℝ} (hW : W.IsSymm) (τ : ℝ) :
    (thresholdWeights W τ).IsSymm := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.transpose_apply]
  have hji : W j i = W i j := hW.apply i j
  by_cases h : |W i j| < τ
  · rw [thresholdWeights_apply_of_lt W (hji.symm ▸ h), thresholdWeights_apply_of_lt W h]
  · have hle : τ ≤ |W i j| := not_lt.mp h
    rw [thresholdWeights_apply_of_le W (hji.symm ▸ hle), thresholdWeights_apply_of_le W hle, hji]

/-- Nonnegativity is preserved by `thresholdWeights`. -/
theorem thresholdWeights_nonneg {V : Type*} {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (τ : ℝ)
    (i j : V) : 0 ≤ thresholdWeights W τ i j := by
  by_cases h : |W i j| < τ
  · rw [thresholdWeights_apply_of_lt W h]
  · rw [thresholdWeights_apply_of_le W (not_lt.mp h)]; exact hW i j

/-- Whenever `τ` does not exceed any positive entry of nonnegative `W`, `thresholdWeights W τ = W`.
-/
theorem thresholdWeights_eq_self_of_le_pos {V : Type*} {W : Matrix V V ℝ}
    (hW : ∀ i j : V, 0 ≤ W i j) {τ : ℝ} (hτ : ∀ i j : V, 0 < W i j → τ ≤ W i j) :
    thresholdWeights W τ = W := by
  ext i j
  rcases eq_or_lt_of_le (hW i j) with hzero | hpos
  · by_cases hlt : |W i j| < τ
    · rw [thresholdWeights_apply_of_lt W hlt, ← hzero]
    · exact thresholdWeights_apply_of_le W (not_lt.mp hlt)
  · exact thresholdWeights_apply_of_le W ((hτ i j hpos).trans (le_abs_self _))

/-- Every weighted graph Laplacian `M` on a finite vertex set admits a strictly positive cleanup
tolerance `τ > 0` below all positive entries of `laplacianWeightMatrix M`. -/
theorem exists_pos_threshold_laplacianWeightMatrix {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : IsWeightedGraphLaplacian M) :
    ∃ τ : ℝ, 0 < τ ∧
      (∀ i j : V, 0 < laplacianWeightMatrix M i j → τ ≤ laplacianWeightMatrix M i j) ∧
      thresholdWeights (laplacianWeightMatrix M) τ = laplacianWeightMatrix M := by
  classical
  let P : Finset (V × V) := Finset.univ.filter fun p ↦ 0 < laplacianWeightMatrix M p.1 p.2
  by_cases hP : P.Nonempty
  · let τ : ℝ := P.inf' hP fun p ↦ laplacianWeightMatrix M p.1 p.2
    have hτ_pos : 0 < τ := (Finset.lt_inf'_iff hP).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hτ_le : ∀ i j : V, 0 < laplacianWeightMatrix M i j → τ ≤ laplacianWeightMatrix M i j :=
      fun i j hij ↦ Finset.inf'_le (fun p ↦ laplacianWeightMatrix M p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
    exact ⟨τ, hτ_pos, hτ_le,
      thresholdWeights_eq_self_of_le_pos hM.laplacianWeightMatrix_nonneg hτ_le⟩
  · have hvac : ∀ i j : V,
        0 < laplacianWeightMatrix M i j → (1 : ℝ) ≤ laplacianWeightMatrix M i j :=
      fun i j hij ↦ absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hP
    exact ⟨1, zero_lt_one, hvac,
      thresholdWeights_eq_self_of_le_pos hM.laplacianWeightMatrix_nonneg hvac⟩

/-- End-to-end assembly, weight-extraction, cleanup, component, and eigenvalue verification for
`MStar = nearestComponentLaplacian hC L hε.le` (`0 < ε`) under any tolerance `τ` below positive
edge weights of `MStar`. -/
theorem thresholdWeights_nearestComponentLaplacian_verification {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] {C : ι → Set V} [∀ j, Fintype (C j)] (hC : IndexedPartition C)
    (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 < ε) {τ : ℝ}
    (hτ : ∀ i j : V,
      0 < laplacianWeightMatrix (nearestComponentLaplacian hC L hε.le) i j →
        τ ≤ laplacianWeightMatrix (nearestComponentLaplacian hC L hε.le) i j) :
    let MStar := nearestComponentLaplacian hC L hε.le
    let WClean := thresholdWeights (laplacianWeightMatrix MStar) τ
    WClean = laplacianWeightMatrix MStar ∧
      graphLaplacianOfWeights WClean = MStar ∧
      Set.range (SimpleGraph.ConnectedComponent.supp :
          (laplacianGraph (graphLaplacianOfWeights WClean)).ConnectedComponent → Set V) =
        Set.range C ∧
      (∀ i : Fin (Fintype.card V), i.val < Fintype.card ι →
        ascEigenvalues (isWeightedGraphLaplacian_nearestComponentLaplacian hC L hε.le
          |>.posSemidef.isHermitian) i = 0) ∧
      (∀ hlt : Fintype.card ι < Fintype.card V,
        0 < ascEigenvalues (isWeightedGraphLaplacian_nearestComponentLaplacian hC L hε.le
          |>.posSemidef.isHermitian) ⟨Fintype.card ι, hlt⟩) := by
  intro MStar WClean
  have hLap := isWeightedGraphLaplacian_nearestComponentLaplacian hC L hε.le
  have hFeas := isFeasibleProblemP_nearestComponentLaplacian hC L hε.le
  have hW : WClean = laplacianWeightMatrix MStar :=
    thresholdWeights_eq_self_of_le_pos hLap.laplacianWeightMatrix_nonneg hτ
  have hRec : graphLaplacianOfWeights WClean = MStar := by
    rw [hW, graphLaplacianOfWeights_def]; exact hLap.eq_diagonal_sub_laplacianWeightMatrix.symm
  have hNull : Module.finrank ℝ (LinearMap.ker MStar.toLin') = Fintype.card ι :=
    hLap.finrank_ker_toLin'_eq_card_connectedComponent.trans
      (Fintype.card_congr (feasible_connectedComponentEquiv hC hε hFeas))
  have hLe : Fintype.card ι ≤ Fintype.card V := by
    have h := Submodule.finrank_le (LinearMap.ker MStar.toLin')
    rwa [hNull, Module.finrank_pi ℝ] at h
  have hSpec := (finrank_ker_toLin'_eq_iff_ascEigenvalues hLap.posSemidef hLe).mp hNull
  refine ⟨hW, hRec, ?_, hSpec.1, hSpec.2⟩
  rw [hRec]; exact feasible_range_supp_eq hC hε hFeas

end EarlyStoppingAndCleanup

/-! ### 5. Concrete Non-Vacuity and Intended-Domain Verification on `Fin 8` (`[3, 2, 2, 1]`) -/

section ExampleFin8

/-- Block-index map on `Fin 8` assigning `{0, 1, 2} ↦ 0`, `{3, 4} ↦ 1`, `{5, 6} ↦ 2`, `{7} ↦ 3`.
-/
def blockIndex3221 (v : Fin 8) : Fin 4 :=
  if v.val < 3 then 0 else if v.val < 5 then 1 else if v.val < 7 then 2 else 3

/-- Explicit `Finset (Fin 8)` blocks `{0, 1, 2}`, `{3, 4}`, `{5, 6}`, `{7}` of sizes `[3, 2, 2, 1]`.
-/
def blocksFinset3221 (j : Fin 4) : Finset (Fin 8) :=
  match j with | 0 => {0, 1, 2} | 1 => {3, 4} | 2 => {5, 6} | 3 => {7}

/-- Prescribed four-block partition of `Fin 8` with component sizes `[3, 2, 2, 1]`. -/
abbrev partition3221 (j : Fin 4) : Set (Fin 8) := (blocksFinset3221 j : Set (Fin 8))

@[simp] theorem partition3221_zero : partition3221 0 = {0, 1, 2} := by
  simp [partition3221, blocksFinset3221]

@[simp] theorem partition3221_one : partition3221 1 = {3, 4} := by
  simp [partition3221, blocksFinset3221]

@[simp] theorem partition3221_two : partition3221 2 = {5, 6} := by
  simp [partition3221, blocksFinset3221]

@[simp] theorem partition3221_three : partition3221 3 = {7} := by
  simp [partition3221, blocksFinset3221]

/-- The block cardinalities of `partition3221` are `[3, 2, 2, 1]`. -/
theorem card_blocks_partition3221 :
    List.ofFn (fun j : Fin 4 ↦ Fintype.card (partition3221 j)) = [3, 2, 2, 1] := by
  have hcard : ∀ j : Fin 4, Fintype.card (partition3221 j) = (blocksFinset3221 j).card :=
    fun j ↦ Fintype.card_coe (blocksFinset3221 j)
  simp_rw [hcard]; decide

/-- `partition3221` forms an `IndexedPartition` of `Fin 8`. -/
def indexedPartition3221 : IndexedPartition partition3221 where
  eq_of_mem {i j x} hxi hxj := by
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all [partition3221, blocksFinset3221]
  some j := match j with | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 7
  some_mem j := by fin_cases j <;> simp [partition3221, blocksFinset3221]
  index := blockIndex3221
  mem_index x := by change x ∈ blocksFinset3221 (blockIndex3221 x); fin_cases x <;> decide

/-- Connected unweighted input Laplacian `(⊤ : SimpleGraph (Fin 8)).lapMatrix ℝ` on `Fin 8`. -/
noncomputable def inputLaplacian3221 : Matrix (Fin 8) (Fin 8) ℝ :=
  (⊤ : SimpleGraph (Fin 8)).lapMatrix ℝ

/-- Optimized nearest four-component Laplacian on `Fin 8` for `partition3221` at `ε = 1 / 10`. -/
noncomputable def MStar3221 : Matrix (Fin 8) (Fin 8) ℝ :=
  nearestComponentLaplacian indexedPartition3221 inputLaplacian3221
    (by norm_num : (0 : ℝ) ≤ 1 / 10)

/-- `inputLaplacian3221` is a connected unweighted graph Laplacian outside
`feasibleSet partition3221 (1 / 10)`. -/
theorem inputLaplacian3221_connected_and_notMem_feasibleSet :
    IsWeightedGraphLaplacian inputLaplacian3221 ∧
      (laplacianGraph inputLaplacian3221).Connected ∧
      inputLaplacian3221 ∉ feasibleSet partition3221 (1 / 10 : ℝ) := by
  refine ⟨isWeightedGraphLaplacian_lapMatrix ⊤, ?_, ?_⟩
  · rw [inputLaplacian3221, laplacianGraph_lapMatrix]
    exact SimpleGraph.Connected.mk fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [huv])
  · intro hfeas
    rw [mem_feasibleSet_iff, isFeasibleProblemP_iff] at hfeas
    have h0 : (0 : Fin 8) ∈ partition3221 0 := by simp
    have h3 : (3 : Fin 8) ∉ partition3221 0 := by simp
    have h03 : inputLaplacian3221 0 3 = 0 :=
      apply_eq_zero_of_mem_of_notMem indexedPartition3221 hfeas.1 hfeas.2.2.1 h0 h3
    have hval : inputLaplacian3221 0 3 = -1 := by
      rw [inputLaplacian3221, lapMatrix_eq_graphLaplacianOfWeights, graphLaplacianOfWeights_apply]
      simp [SimpleGraph.adjMatrix_apply]
    linarith

/-- Joint intended-domain verification on `Fin 8` with block sizes `[3, 2, 2, 1]` and `ε = 1 / 10`:
strictly positive Frobenius perturbation, exact connected-component supports
`{{0, 1, 2}, {3, 4}, {5, 6}, {7}}`, component count `4`, nullity `4`, positive fifth eigenvalue,
zero singleton block `3`, and connected non-singleton blocks `0, 1, 2` with second eigenvalue at
least `1 / 10`. -/
theorem example3221_joint_verification :
    0 < ‖MStar3221 - inputLaplacian3221‖ ∧
      IsWeightedGraphLaplacian MStar3221 ∧
      Fintype.card (laplacianGraph MStar3221).ConnectedComponent = 4 ∧
      Set.range (SimpleGraph.ConnectedComponent.supp :
          (laplacianGraph MStar3221).ConnectedComponent → Set (Fin 8)) =
        {{0, 1, 2}, {3, 4}, {5, 6}, {7}} ∧
      Module.finrank ℝ (LinearMap.ker MStar3221.toLin') = 4 ∧
      0 < ascEigenvalues (isWeightedGraphLaplacian_nearestComponentLaplacian indexedPartition3221
          inputLaplacian3221 (by norm_num : (0 : ℝ) ≤ 1 / 10) |>.posSemidef.isHermitian)
        ⟨4, by decide⟩ ∧
      principalBlock partition3221 MStar3221 3 = 0 ∧
      ∀ j : Fin 4, ∀ h2 : 2 ≤ Fintype.card (partition3221 j),
        (laplacianGraph (principalBlock partition3221 MStar3221 j)).Connected ∧
          (1 / 10 : ℝ) ≤ ascEigenvalues (Matrix.isHermitian_iff_isSymm.mpr
            (isSymm_principalBlock (isWeightedGraphLaplacian_nearestComponentLaplacian
              indexedPartition3221 inputLaplacian3221 (by norm_num : (0 : ℝ) ≤ 1 / 10)).isSymm j))
            ⟨1, h2⟩ := by
  have hεpos : (0 : ℝ) < 1 / 10 := by norm_num
  have hNe : MStar3221 ≠ inputLaplacian3221 := fun heq ↦
    inputLaplacian3221_connected_and_notMem_feasibleSet.2.2
      ((nearestComponentLaplacian_eq_self_iff_mem_feasibleSet indexedPartition3221
        inputLaplacian3221 hεpos.le).mp heq)
  have hLap : IsWeightedGraphLaplacian MStar3221 :=
    isWeightedGraphLaplacian_nearestComponentLaplacian indexedPartition3221 inputLaplacian3221
      hεpos.le
  have hFeas : IsFeasibleProblemP partition3221 (1 / 10) MStar3221 :=
    isFeasibleProblemP_nearestComponentLaplacian indexedPartition3221 inputLaplacian3221 hεpos.le
  rcases (isFeasibleProblemP_iff _ _ _).mp hFeas with ⟨hMU, hSymm, hOff, hLMI⟩
  have hCard : Fintype.card (laplacianGraph MStar3221).ConnectedComponent = 4 := by
    simpa using Fintype.card_congr (feasible_connectedComponentEquiv indexedPartition3221 hεpos
      hFeas)
  have hRangeEq : Set.range partition3221 = {{0, 1, 2}, {3, 4}, {5, 6}, {7}} := by
    ext S; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; fin_cases j <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl
                 · exact ⟨0, partition3221_zero⟩
                 · exact ⟨1, partition3221_one⟩
                 · exact ⟨2, partition3221_two⟩
                 · exact ⟨3, partition3221_three⟩⟩
  have hNull : Module.finrank ℝ (LinearMap.ker MStar3221.toLin') = 4 :=
    hLap.finrank_ker_toLin'_eq_card_connectedComponent.trans hCard
  have hLam5 : 0 < ascEigenvalues hLap.posSemidef.isHermitian ⟨4, by decide⟩ :=
    ((finrank_ker_toLin'_eq_iff_ascEigenvalues hLap.posSemidef
      (by decide : 4 ≤ Fintype.card (Fin 8))).mp hNull).2 (by decide)
  have hCard3 : Fintype.card (partition3221 3) ≤ 1 := by
    have hc := Fintype.card_coe (blocksFinset3221 3)
    change Fintype.card (partition3221 3) = (blocksFinset3221 3).card at hc
    rw [hc]; decide
  refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hNe), hLap, hCard,
    (feasible_range_supp_eq indexedPartition3221 hεpos hFeas).trans hRangeEq, hNull, hLam5,
    principalBlock_nearestComponentLaplacian_eq_zero_of_card_le_one indexedPartition3221
      inputLaplacian3221 hεpos.le hCard3, fun j h2 ↦ ?_⟩
  have hBj := isWeightedGraphLaplacian_principalBlock indexedPartition3221 hMU hSymm hOff j
  have hEig := le_ascEigenvalues_one_of_loewner_smul_consensusProjMatrix
    hBj.posSemidef.isHermitian hεpos.le hBj.mulVec_one (hLMI j) h2
  exact ⟨(hBj.connected_laplacianGraph_iff_ascEigenvalues_one_pos h2).mpr (hεpos.trans_le hEig),
    hEig⟩

end ExampleFin8

end Papers.arxiv_2608_18128
