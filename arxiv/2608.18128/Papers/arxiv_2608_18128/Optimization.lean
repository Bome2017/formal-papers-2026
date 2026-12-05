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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2608_18128.BlockPartitions
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Convex Semidefinite Problem Formulation, Feasibility, and Unique Minimizer

Convex semidefinite optimization framework for nearest graph Laplacians with prescribed connected
components (`arXiv:2608.18128`, `arXiv:2608.18128v1`):

1. **Squared Frobenius perturbation objective (`frobObjective`)**:
   squared Frobenius norm $\|M - L\|_F^2$ via `TauCeti.Analysis.Matrix.Frobenius`, entrywise sum
   of squares, trace identity, exact strong-convexity and directional quadratic identities, strict
   convexity, continuity, and coercivity.
2. **Strengthened semidefinite constraint set (`IsFeasibleProblemP`, `feasibleSet`)**:
   nullspace constraint $M U = 0$, symmetry $M = M^\top$, nonpositive off-diagonals $M_{ij} \le 0$,
   and principal-block linear matrix inequalities $M_j \succeq \varepsilon P_j$; explicit
   block-diagonal projector witness `feasibleWitness` proving nonemptiness, closedness, and
   convexity.
3. **Existence, uniqueness, and variational characterization (`nearestComponentLaplacian`)**:
   unique global minimizer $M^\star$ on `feasibleSet C ε` proved from closedness, coercivity, and
   strict convexity, strict optimality against every distinct feasible matrix, first-order
   Frobenius variational inequality, fixed-point criterion $M^\star = L \iff L \in \mathcal{F}$,
   and strict separation from the weak nullspace-only formulation `weakFeasibleSet`.

## Main declarations

* **Objective properties**: `frobenius_norm_sq_eq_sum_sq`, `frobObjective`,
  `frobObjective_eq_sum_sq`, `frobObjective_eq_trace`, `frobObjective_affine_comb`,
  `frobObjective_line_expansion`, `strictConvexOn_frobObjective`, `continuous_frobObjective`,
  `tendsto_frobObjective_cocompact_atTop`.
* **Feasible set & nonemptiness**: `IsFeasibleProblemP`, `feasibleSet`, `feasibleWitness`,
  `isFeasibleProblemP_feasibleWitness`, `feasibleSet_nonempty`, `isClosed_feasibleSet`,
  `convex_feasibleSet`.
* **Unique global minimizer**: `existsUnique_minimizer_problemP`, `nearestComponentLaplacian`,
  `nearestComponentLaplacian_mem_feasibleSet`, `isFeasibleProblemP_nearestComponentLaplacian`,
  `isWeightedGraphLaplacian_nearestComponentLaplacian`,
  `frobObjective_nearestComponentLaplacian_le`,
  `frobObjective_nearestComponentLaplacian_lt_of_ne`, `nearestComponentLaplacian_unique`,
  `eq_nearestComponentLaplacian_iff_inner_le_zero`,
  `nearestComponentLaplacian_eq_self_iff_mem_feasibleSet`.
* **Weak-formulation comparison**: `weakFeasibleSet`, `feasibleSet_subset_weakFeasibleSet`,
  `zero_mem_weakFeasibleSet`, `zero_notMem_feasibleSet_of_two_le_card`,
  `feasibleSet_ssubset_weakFeasibleSet`.

## Source correspondence

Corresponds to `arXiv:2608.18128v1` (`latest_main_file.tex`):
* `latest_main_file.tex` Section 4 Problem $(P)$ (lines 394–499) and Section 9 (lines 1394–1417):
  `frobObjective`, `IsFeasibleProblemP`, `feasibleSet`, `isClosed_feasibleSet`,
  `convex_feasibleSet`, `strictConvexOn_frobObjective`, `continuous_frobObjective`,
  `tendsto_frobObjective_cocompact_atTop`.
* `latest_main_file.tex` Section 4 Proposition 1 (lines 500–540):
  `feasibleWitness`, `isFeasibleProblemP_feasibleWitness`, `feasibleSet_nonempty`.
* `latest_main_file.tex` Section 4 Proposition 2 (lines 542–567):
  `existsUnique_minimizer_problemP`, `nearestComponentLaplacian`,
  `nearestComponentLaplacian_mem_feasibleSet`, `frobObjective_nearestComponentLaplacian_le`,
  `frobObjective_nearestComponentLaplacian_lt_of_ne`, `nearestComponentLaplacian_unique`,
  `eq_nearestComponentLaplacian_iff_inner_le_zero`.
* `latest_main_file.tex` Section 4 Remark (lines 569–579):
  `weakFeasibleSet`, `feasibleSet_subset_weakFeasibleSet`, `zero_notMem_feasibleSet_of_two_le_card`,
  `feasibleSet_ssubset_weakFeasibleSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_18128

open scoped Matrix MatrixOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Squared Frobenius Perturbation Objective -/

section FrobeniusObjective

variable {V : Type*} [Fintype V]

/-- Squared Frobenius norm of a real square matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum_sq (A : Matrix V V ℝ) :
    ‖A‖ ^ 2 = ∑ i : V, ∑ j : V, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Squared Frobenius perturbation objective $f_L(M) = \|M - L\|_F^2$. -/
noncomputable def frobObjective (L M : Matrix V V ℝ) : ℝ :=
  ‖M - L‖ ^ 2

theorem frobObjective_def (L M : Matrix V V ℝ) :
    frobObjective L M = ‖M - L‖ ^ 2 := by rfl

@[simp, grind =] theorem frobObjective_apply (L M : Matrix V V ℝ) :
    frobObjective L M = ‖M - L‖ ^ 2 := by rfl

/-- `frobObjective L L = 0` for every matrix `L`. -/
theorem frobObjective_self (L : Matrix V V ℝ) : frobObjective L L = 0 := by
  simp [frobObjective_apply]

/-- `frobObjective L M` is nonnegative for all `L` and `M`. -/
theorem frobObjective_nonneg (L M : Matrix V V ℝ) : 0 ≤ frobObjective L M :=
  sq_nonneg _

/-- `frobObjective L M = 0` if and only if `M = L`. -/
theorem frobObjective_eq_zero_iff (L M : Matrix V V ℝ) :
    frobObjective L M = 0 ↔ M = L := by
  rw [frobObjective_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Entrywise expansion $f_L(M) = \sum_{i, j} (M_{ij} - L_{ij})^2$. -/
theorem frobObjective_eq_sum_sq (L M : Matrix V V ℝ) :
    frobObjective L M = ∑ i : V, ∑ j : V, (M i j - L i j) ^ 2 := by
  rw [frobObjective_apply, frobenius_norm_sq_eq_sum_sq]
  rfl

/-- Trace expansion $f_L(M) = \mathrm{tr}((M - L)^\top (M - L))$. -/
theorem frobObjective_eq_trace (L M : Matrix V V ℝ) :
    frobObjective L M = ((M - L)ᵀ * (M - L)).trace := by
  rw [frobObjective_apply, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Exact strong-convexity identity along affine combinations (`a + b = 1`):
$f_L(a M_1 + b M_2) = a f_L(M_1) + b f_L(M_2) - a b \|M_1 - M_2\|_F^2$. -/
theorem frobObjective_affine_comb (L M₁ M₂ : Matrix V V ℝ) {a b : ℝ} (hab : a + b = 1) :
    frobObjective L (a • M₁ + b • M₂) =
      a * frobObjective L M₁ + b * frobObjective L M₂ - a * b * ‖M₁ - M₂‖ ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [frobObjective_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact quadratic expansion along a segment `M + t • (N - M)`:
$f_L(M + t(N - M)) = f_L(M) - 2t \langle L - M, N - M \rangle_F + t^2 \|N - M\|_F^2$. -/
theorem frobObjective_line_expansion (L M N : Matrix V V ℝ) (t : ℝ) :
    frobObjective L ((1 - t) • M + t • N) =
      frobObjective L M - 2 * t * ⟪L - M, N - M⟫_ℝ + t ^ 2 * ‖N - M‖ ^ 2 := by
  simp only [frobObjective_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The squared Frobenius objective `frobObjective L` is strictly convex on `Matrix V V ℝ`. -/
theorem strictConvexOn_frobObjective (L : Matrix V V ℝ) :
    StrictConvexOn ℝ Set.univ (frobObjective L) := by
  refine ⟨convex_univ, fun M₁ _ M₂ _ hne a b ha hb hab ↦ ?_⟩
  rw [frobObjective_affine_comb L M₁ M₂ hab]
  simp only [smul_eq_mul]
  have hnorm : 0 < ‖M₁ - M₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hprod : 0 < a * b * ‖M₁ - M₂‖ ^ 2 := mul_pos (mul_pos ha hb) hnorm
  linarith

/-- `frobObjective L` is continuous on `Matrix V V ℝ`. -/
theorem continuous_frobObjective (L : Matrix V V ℝ) : Continuous (frobObjective L) := by
  have h : frobObjective L = fun M : Matrix V V ℝ ↦ ‖M - L‖ ^ 2 := funext (frobObjective_def L)
  rw [h]
  exact (continuous_id.sub continuous_const).norm.pow 2

/-- `frobObjective L` is coercive: `frobObjective L M → +∞` along `Filter.cocompact`. -/
theorem tendsto_frobObjective_cocompact_atTop (L : Matrix V V ℝ) :
    Filter.Tendsto (frobObjective L) (Filter.cocompact (Matrix V V ℝ)) Filter.atTop := by
  have h : frobObjective L = fun M : Matrix V V ℝ ↦ ‖M - L‖ ^ 2 := funext (frobObjective_def L)
  rw [h]
  have hlow : Filter.Tendsto (fun M : Matrix V V ℝ ↦ ‖M‖ + -‖L‖)
      (Filter.cocompact (Matrix V V ℝ)) Filter.atTop :=
    Filter.Tendsto.atTop_add (tendsto_norm_cocompact_atTop (E := Matrix V V ℝ)) tendsto_const_nhds
  have hsub : Filter.Tendsto (fun M : Matrix V V ℝ ↦ ‖M - L‖)
      (Filter.cocompact (Matrix V V ℝ)) Filter.atTop :=
    Filter.tendsto_atTop_mono (fun M ↦ by linarith [norm_sub_norm_le M L]) hlow
  exact (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub

end FrobeniusObjective

/-! ### 2. Strengthened Constraint Set, Feasibility Witness, Closedness, and Convexity -/

section FeasibleSet

/-- Explicit block-diagonal projector witness
$\widehat{M} = \mathrm{diag}(\varepsilon P_1, \dots, \varepsilon P_k)$ in the original vertex
ordering. -/
noncomputable def feasibleWitness {V ι : Type*} [DecidableEq V] {C : ι → Set V}
    [∀ j, Fintype (C j)] (hC : IndexedPartition C) (ε : ℝ) : Matrix V V ℝ :=
  assembleBlocks hC fun j ↦ ε • Matrix.consensusProjMatrix (C j)

theorem feasibleWitness_def {V ι : Type*} [DecidableEq V] {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (ε : ℝ) :
    feasibleWitness hC ε = assembleBlocks hC fun j ↦ ε • Matrix.consensusProjMatrix (C j) := by rfl

@[simp] theorem principalBlock_feasibleWitness {V ι : Type*} [DecidableEq V] {C : ι → Set V}
    [∀ j, Fintype (C j)] (hC : IndexedPartition C) (ε : ℝ) (j : ι) :
    principalBlock C (feasibleWitness hC ε) j = ε • Matrix.consensusProjMatrix (C j) :=
  principalBlock_assembleBlocks hC _ j

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for the strengthened nearest-Laplacian semidefinite program $(P)$:
$M U = 0$, $M = M^\top$, $M_{il} \le 0$ for $i \ne l$, and
$M_j \succeq \varepsilon P_j$ for every prescribed block $C_j$. -/
def IsFeasibleProblemP (C : ι → Set V) [∀ j, Fintype (C j)] (ε : ℝ) (M : Matrix V V ℝ) : Prop :=
  M * blockIndicatorMatrix C = 0 ∧
    M.IsSymm ∧
    (∀ i l : V, i ≠ l → M i l ≤ 0) ∧
    ∀ j : ι, ε • Matrix.consensusProjMatrix (C j) ≤ principalBlock C M j

theorem isFeasibleProblemP_def (C : ι → Set V) [∀ j, Fintype (C j)] (ε : ℝ) (M : Matrix V V ℝ) :
    IsFeasibleProblemP C ε M ↔
      M * blockIndicatorMatrix C = 0 ∧
        M.IsSymm ∧
        (∀ i l : V, i ≠ l → M i l ≤ 0) ∧
        ∀ j : ι, ε • Matrix.consensusProjMatrix (C j) ≤ principalBlock C M j := by rfl

@[simp, grind =] theorem isFeasibleProblemP_iff (C : ι → Set V) [∀ j, Fintype (C j)] (ε : ℝ)
    (M : Matrix V V ℝ) :
    IsFeasibleProblemP C ε M ↔
      M * blockIndicatorMatrix C = 0 ∧
        M.IsSymm ∧
        (∀ i l : V, i ≠ l → M i l ≤ 0) ∧
        ∀ j : ι, ε • Matrix.consensusProjMatrix (C j) ≤ principalBlock C M j := by rfl

/-- Feasible set $\mathcal{F}(C, \varepsilon) \subseteq \mathbb{R}^{V \times V}$ of Problem $(P)$.
-/
def feasibleSet (C : ι → Set V) [∀ j, Fintype (C j)] (ε : ℝ) : Set (Matrix V V ℝ) :=
  {M | IsFeasibleProblemP C ε M}

theorem feasibleSet_def (C : ι → Set V) [∀ j, Fintype (C j)] (ε : ℝ) :
    feasibleSet C ε = {M | IsFeasibleProblemP C ε M} := by rfl

@[simp, grind =] theorem mem_feasibleSet_iff {C : ι → Set V} [∀ j, Fintype (C j)] {ε : ℝ}
    {M : Matrix V V ℝ} : M ∈ feasibleSet C ε ↔ IsFeasibleProblemP C ε M := by rfl

/-- Every matrix feasible for Problem $(P)$ is a weighted graph Laplacian. -/
theorem IsFeasibleProblemP.isWeightedGraphLaplacian {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) {ε : ℝ} {M : Matrix V V ℝ} (hM : IsFeasibleProblemP C ε M) :
    IsWeightedGraphLaplacian M :=
  isWeightedGraphLaplacian_of_mul_blockIndicatorMatrix_eq_zero hC hM.1 hM.2.1 hM.2.2.1

/-- For `0 ≤ ε`, `feasibleWitness hC ε` satisfies all constraints of Problem $(P)$. -/
theorem isFeasibleProblemP_feasibleWitness {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) {ε : ℝ} (hε : 0 ≤ ε) :
    IsFeasibleProblemP C ε (feasibleWitness hC ε) := by
  have hLap : IsWeightedGraphLaplacian (feasibleWitness hC ε) :=
    (isWeightedGraphLaplacian_assembleBlocks_iff hC).mpr fun j ↦
      isWeightedGraphLaplacian_smul_consensusProjMatrix hε
  refine ⟨?_, hLap.isSymm, fun i l hil ↦ hLap.apply_nonpos_of_ne hil, fun j ↦ ?_⟩
  · exact (assembleBlocks_mul_blockIndicatorMatrix_eq_zero_iff hC).mpr fun j ↦
      (isWeightedGraphLaplacian_smul_consensusProjMatrix hε).mulVec_one
  · rw [principalBlock_feasibleWitness]

/-- **Feasibility of Problem $(P)$**: for any partition `C` of `V` and `0 ≤ ε`, `feasibleSet C ε`
is nonempty. -/
theorem feasibleSet_nonempty {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) {ε : ℝ} (hε : 0 ≤ ε) :
    (feasibleSet C ε).Nonempty :=
  ⟨feasibleWitness hC ε, isFeasibleProblemP_feasibleWitness hC hε⟩

/-- `feasibleSet C ε` is closed in `Matrix V V ℝ`. -/
theorem isClosed_feasibleSet (C : ι → Set V) [∀ j, Fintype (C j)] (ε : ℝ) :
    IsClosed (feasibleSet C ε) := by
  let S₁ : Set (Matrix V V ℝ) :=
    ⋂ (i : V) (j : ι), {M : Matrix V V ℝ | (M * blockIndicatorMatrix C) i j = 0}
  let S₂ : Set (Matrix V V ℝ) := ⋂ (i : V) (l : V), {M : Matrix V V ℝ | M l i = M i l}
  let S₃ : Set (Matrix V V ℝ) := ⋂ (i : V) (l : V) (_ : i ≠ l), {M : Matrix V V ℝ | M i l ≤ 0}
  let S₄ : Set (Matrix V V ℝ) := ⋂ j : ι, {M : Matrix V V ℝ |
    ε • Matrix.consensusProjMatrix (C j) ≤ principalBlock C M j}
  have hEq : feasibleSet C ε = ((S₁ ∩ S₂) ∩ S₃) ∩ S₄ := by
    ext M
    simp only [S₁, S₂, S₃, S₄, mem_feasibleSet_iff, isFeasibleProblemP_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred, ← Matrix.ext_iff, Matrix.zero_apply, Matrix.IsSymm,
      Matrix.transpose_apply]
    tauto
  rw [hEq]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
    simp only [Matrix.mul_apply]
    fun_prop
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun l ↦
      isClosed_eq ((continuous_apply i).comp (continuous_apply l))
        ((continuous_apply l).comp (continuous_apply i))
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply l).comp (continuous_apply i)) continuous_const
  · refine isClosed_iInter fun j ↦ isClosed_le continuous_const ?_
    refine continuous_pi fun u ↦ continuous_pi fun v ↦ ?_
    simp_rw [principalBlock_apply]
    exact (continuous_apply v.1).comp (continuous_apply u.1)

/-- `feasibleSet C ε` is convex in `Matrix V V ℝ`. -/
theorem convex_feasibleSet (C : ι → Set V) [∀ j, Fintype (C j)] (ε : ℝ) :
    Convex ℝ (feasibleSet C ε) := by
  intro M₁ h₁ M₂ h₂ a b ha hb hab
  rw [mem_feasibleSet_iff, isFeasibleProblemP_iff] at h₁ h₂ ⊢
  refine ⟨?_, h₁.2.1.smul a |>.add (h₂.2.1.smul b), fun i l hil ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, h₁.1, h₂.1, smul_zero, smul_zero,
      add_zero]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (h₁.2.2.1 i l hil))
      (mul_nonpos_of_nonneg_of_nonpos hb (h₂.2.2.1 i l hil))
  · rw [Matrix.le_iff]
    have hpsd₁ : (principalBlock C M₁ j - ε • Matrix.consensusProjMatrix (C j)).PosSemidef :=
      Matrix.le_iff.mp (h₁.2.2.2 j)
    have hpsd₂ : (principalBlock C M₂ j - ε • Matrix.consensusProjMatrix (C j)).PosSemidef :=
      Matrix.le_iff.mp (h₂.2.2.2 j)
    have hcomb : principalBlock C (a • M₁ + b • M₂) j - ε • Matrix.consensusProjMatrix (C j) =
        a • (principalBlock C M₁ j - ε • Matrix.consensusProjMatrix (C j)) +
          b • (principalBlock C M₂ j - ε • Matrix.consensusProjMatrix (C j)) := by
      rw [principalBlock_add, principalBlock_smul, principalBlock_smul, smul_sub, smul_sub,
        ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hcomb]
    exact (hpsd₁.smul ha).add (hpsd₂.smul hb)

end FeasibleSet

/-! ### 3. Existence, Uniqueness, and Variational Characterization of the Minimizer -/

section UniqueMinimizer

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- **Existence and uniqueness of the global minimizer**: for any partition `C` of `V`, any target
matrix `L`, and any `0 ≤ ε`, Problem $(P)$ admits a unique global minimizer on `feasibleSet C ε`.
-/
theorem existsUnique_minimizer_problemP {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃! MStar : Matrix V V ℝ, MStar ∈ feasibleSet C ε ∧
      ∀ M ∈ feasibleSet C ε, frobObjective L MStar ≤ frobObjective L M := by
  obtain ⟨M₀, hM₀⟩ := feasibleSet_nonempty hC hε
  let K : Set (Matrix V V ℝ) := feasibleSet C ε ∩ Metric.closedBall L ‖M₀ - L‖
  have hK_ne : K.Nonempty := ⟨M₀, hM₀, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall L ‖M₀ - L‖).inter_left (isClosed_feasibleSet C ε)
  obtain ⟨MStar, ⟨hmem, _⟩, hminK⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_frobObjective L).continuousOn
  have hopt : ∀ M ∈ feasibleSet C ε, frobObjective L MStar ≤ frobObjective L M := fun M hM ↦ by
    by_cases hball : M ∈ Metric.closedBall L ‖M₀ - L‖
    · exact hminK ⟨hM, hball⟩
    · have hgt : ‖M₀ - L‖ < ‖M - L‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball
      have hMStar_le : frobObjective L MStar ≤ frobObjective L M₀ :=
        hminK ⟨hM₀, by simp [Metric.mem_closedBall, dist_eq_norm]⟩
      have hM₀_le : frobObjective L M₀ ≤ frobObjective L M := by
        simp only [frobObjective_apply]
        exact sq_le_sq' (by linarith [norm_nonneg (M₀ - L), norm_nonneg (M - L)]) hgt.le
      exact hMStar_le.trans hM₀_le
  have hconv : Convex ℝ (feasibleSet C ε) := convex_feasibleSet C ε
  refine ⟨MStar, ⟨hmem, hopt⟩, fun M' ⟨hmem', hopt'⟩ ↦ ?_⟩
  by_contra hne'
  have hmid_mem : (1 / 2 : ℝ) • M' + (1 / 2 : ℝ) • MStar ∈ feasibleSet C ε :=
    hconv hmem' hmem (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConvexOn_frobObjective L).2 (Set.mem_univ M') (Set.mem_univ MStar) hne'
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have hge := hopt _ hmid_mem
  have hle' := hopt' MStar hmem
  have hle'' := hopt M' hmem'
  linarith

/-- Canonical unique global minimizer $M^\star$ of Problem $(P)$ for target `L` and connectivity
margin `ε ≥ 0`. -/
noncomputable def nearestComponentLaplacian {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) : Matrix V V ℝ :=
  (existsUnique_minimizer_problemP hC L hε).choose

/-- `nearestComponentLaplacian hC L hε` belongs to `feasibleSet C ε`. -/
theorem nearestComponentLaplacian_mem_feasibleSet {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    nearestComponentLaplacian hC L hε ∈ feasibleSet C ε :=
  (existsUnique_minimizer_problemP hC L hε).choose_spec.1.1

/-- `nearestComponentLaplacian hC L hε` satisfies `IsFeasibleProblemP C ε`. -/
theorem isFeasibleProblemP_nearestComponentLaplacian {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsFeasibleProblemP C ε (nearestComponentLaplacian hC L hε) :=
  nearestComponentLaplacian_mem_feasibleSet hC L hε

/-- `nearestComponentLaplacian hC L hε` is a weighted graph Laplacian. -/
theorem isWeightedGraphLaplacian_nearestComponentLaplacian {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsWeightedGraphLaplacian (nearestComponentLaplacian hC L hε) :=
  (isFeasibleProblemP_nearestComponentLaplacian hC L hε).isWeightedGraphLaplacian hC

/-- Global optimality of `nearestComponentLaplacian hC L hε` on `feasibleSet C ε`. -/
theorem frobObjective_nearestComponentLaplacian_le {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) {M : Matrix V V ℝ}
    (hM : M ∈ feasibleSet C ε) :
    frobObjective L (nearestComponentLaplacian hC L hε) ≤ frobObjective L M :=
  (existsUnique_minimizer_problemP hC L hε).choose_spec.1.2 M hM

/-- Uniqueness characterization of `nearestComponentLaplacian hC L hε`. -/
theorem nearestComponentLaplacian_unique {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) {M : Matrix V V ℝ}
    (hmem : M ∈ feasibleSet C ε)
    (hmin : ∀ N ∈ feasibleSet C ε, frobObjective L M ≤ frobObjective L N) :
    M = nearestComponentLaplacian hC L hε :=
  (existsUnique_minimizer_problemP hC L hε).choose_spec.2 M ⟨hmem, hmin⟩

/-- Strict global optimality: for every feasible `M ≠ nearestComponentLaplacian hC L hε`,
`frobObjective L (nearestComponentLaplacian hC L hε) < frobObjective L M`. -/
theorem frobObjective_nearestComponentLaplacian_lt_of_ne {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) {M : Matrix V V ℝ}
    (hM : M ∈ feasibleSet C ε) (hne : M ≠ nearestComponentLaplacian hC L hε) :
    frobObjective L (nearestComponentLaplacian hC L hε) < frobObjective L M := by
  refine lt_of_le_of_ne (frobObjective_nearestComponentLaplacian_le hC L hε hM) fun heq ↦ hne ?_
  exact nearestComponentLaplacian_unique hC L hε hM fun N hN ↦
    heq.symm.trans_le (frobObjective_nearestComponentLaplacian_le hC L hε hN)

/-- First-order Frobenius variational inequality characterization of
`nearestComponentLaplacian hC L hε`:
`M = nearestComponentLaplacian hC L hε` iff `M ∈ feasibleSet C ε` and
`⟪L - M, N - M⟫_ℝ ≤ 0` for all `N ∈ feasibleSet C ε`. -/
theorem eq_nearestComponentLaplacian_iff_inner_le_zero {C : ι → Set V} [∀ j, Fintype (C j)]
    (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) {M : Matrix V V ℝ} :
    M = nearestComponentLaplacian hC L hε ↔
      M ∈ feasibleSet C ε ∧ ∀ N ∈ feasibleSet C ε, ⟪L - M, N - M⟫_ℝ ≤ 0 := by
  have hconv : Convex ℝ (feasibleSet C ε) := convex_feasibleSet C ε
  refine ⟨fun h ↦ ?_, fun ⟨hmem, hvi⟩ ↦ nearestComponentLaplacian_unique hC L hε hmem fun N hN ↦ ?_⟩
  · subst h
    let MStar := nearestComponentLaplacian hC L hε
    have hmem : MStar ∈ feasibleSet C ε := nearestComponentLaplacian_mem_feasibleSet hC L hε
    refine ⟨hmem, fun N hN ↦ ?_⟩
    by_contra hpos
    push Not at hpos
    let d : ℝ := ‖N - MStar‖ ^ 2 + 1
    have hd_pos : 0 < d := by positivity
    let t : ℝ := min 1 (⟪L - MStar, N - MStar⟫_ℝ / d)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hd_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ ⟪L - MStar, N - MStar⟫_ℝ / d := min_le_right _ _
    have hseg_mem : (1 - t) • MStar + t • N ∈ feasibleSet C ε :=
      hconv hmem hN (by linarith) ht_pos.le (by ring)
    have hge := frobObjective_nearestComponentLaplacian_le hC L hε hseg_mem
    change frobObjective L MStar ≤ frobObjective L ((1 - t) • MStar + t • N) at hge
    rw [frobObjective_line_expansion L MStar N t] at hge
    have htd : t * d ≤ ⟪L - MStar, N - MStar⟫_ℝ := (le_div_iff₀ hd_pos).mp ht_le_div
    have hquad : t ^ 2 * ‖N - MStar‖ ^ 2 < 2 * t * ⟪L - MStar, N - MStar⟫_ℝ := by
      have h1 : t * ‖N - MStar‖ ^ 2 < t * d :=
        mul_lt_mul_of_pos_left (by simp [d]) ht_pos
      have h2 : t * d ≤ 2 * ⟪L - MStar, N - MStar⟫_ℝ := by linarith
      nlinarith
    linarith
  · have hline := frobObjective_line_expansion L M N 1
    simp only [sub_self, zero_smul, one_smul, zero_add, one_pow, one_mul, mul_one] at hline
    have hle := hvi N hN
    have hsq : 0 ≤ ‖N - M‖ ^ 2 := sq_nonneg _
    linarith

/-- Fixed-point characterization: `nearestComponentLaplacian hC L hε = L` if and only if
`L ∈ feasibleSet C ε`. -/
theorem nearestComponentLaplacian_eq_self_iff_mem_feasibleSet {C : ι → Set V}
    [∀ j, Fintype (C j)] (hC : IndexedPartition C) (L : Matrix V V ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    nearestComponentLaplacian hC L hε = L ↔ L ∈ feasibleSet C ε := by
  refine ⟨fun h ↦ h ▸ nearestComponentLaplacian_mem_feasibleSet hC L hε, fun hL ↦ ?_⟩
  exact (nearestComponentLaplacian_unique hC L hε hL fun N _ ↦ by
    rw [frobObjective_self]; exact frobObjective_nonneg L N).symm

end UniqueMinimizer

/-! ### 4. Comparison with the Weak Nullspace-Only Formulation -/

section WeakFormulation

variable {V ι : Type*} [Fintype V]

/-- Weak nullspace-only feasible set omitting the block-connectivity LMIs
$M_j \succeq \varepsilon P_j$. -/
def weakFeasibleSet (C : ι → Set V) : Set (Matrix V V ℝ) :=
  {M | M * blockIndicatorMatrix C = 0 ∧ M.IsSymm ∧ ∀ i l : V, i ≠ l → M i l ≤ 0}

@[simp, grind =] theorem mem_weakFeasibleSet_iff {C : ι → Set V} {M : Matrix V V ℝ} :
    M ∈ weakFeasibleSet C ↔
      M * blockIndicatorMatrix C = 0 ∧ M.IsSymm ∧ ∀ i l : V, i ≠ l → M i l ≤ 0 := by rfl

/-- The zero matrix always belongs to `weakFeasibleSet C`. -/
theorem zero_mem_weakFeasibleSet (C : ι → Set V) : (0 : Matrix V V ℝ) ∈ weakFeasibleSet C :=
  ⟨Matrix.zero_mul _, Matrix.isSymm_zero, fun _ _ _ ↦ le_rfl⟩

/-- The strengthened feasible set `feasibleSet C ε` is contained in `weakFeasibleSet C`. -/
theorem feasibleSet_subset_weakFeasibleSet [DecidableEq V] (C : ι → Set V) [∀ j, Fintype (C j)]
    (ε : ℝ) : feasibleSet C ε ⊆ weakFeasibleSet C :=
  fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

/-- Whenever `0 < ε` and at least one block `C j` has `2 ≤ Fintype.card (C j)`, the zero matrix is
excluded from `feasibleSet C ε`. -/
theorem zero_notMem_feasibleSet_of_two_le_card [DecidableEq V] {C : ι → Set V}
    [∀ j, Fintype (C j)] {ε : ℝ} (hε : 0 < ε) {j : ι} (hj : 2 ≤ Fintype.card (C j)) :
    (0 : Matrix V V ℝ) ∉ feasibleSet C ε := by
  intro h0
  have hle := h0.2.2.2 j
  rw [principalBlock_zero] at hle
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card (C j) by omega)
  let x : C j → ℝ := Pi.single u 1 - Pi.single v 1
  have hx1 : x ⬝ᵥ (1 : C j → ℝ) = 0 := by
    simp [x, sub_dotProduct]
  have hxx : x ⬝ᵥ x = 2 := by
    simp [x, dotProduct_sub, Pi.single_eq_of_ne huv, Pi.single_eq_of_ne huv.symm]
    norm_num
  have hge := dotProduct_ge_smul_of_loewner_smul_consensusProjMatrix hle hx1
  rw [Matrix.zero_mulVec, dotProduct_zero, hxx] at hge
  linarith

/-- Strict inclusion `feasibleSet C ε ⊂ weakFeasibleSet C` whenever `0 < ε` and some block has
cardinality at least `2`; in particular, for `L = 0`, `0` uniquely minimizes `frobObjective 0`
over `weakFeasibleSet C` while splitting `C j` into disconnected singletons. -/
theorem feasibleSet_ssubset_weakFeasibleSet [DecidableEq V] {C : ι → Set V} [∀ j, Fintype (C j)]
    {ε : ℝ} (hε : 0 < ε) {j : ι} (hj : 2 ≤ Fintype.card (C j)) :
    feasibleSet C ε ⊂ weakFeasibleSet C :=
  Set.ssubset_iff_subset_ne.mpr ⟨feasibleSet_subset_weakFeasibleSet C ε, fun heq ↦
    zero_notMem_feasibleSet_of_two_le_card hε hj (heq ▸ zero_mem_weakFeasibleSet C)⟩

end WeakFormulation

end Papers.arxiv_2608_18128
