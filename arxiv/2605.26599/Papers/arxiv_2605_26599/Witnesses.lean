module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiyi Zhan, Dajun Huang, Lu Shi, Shaoshuai
   Zhang, "Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from
   Algorithmic Perspective", arXiv:2605.26599 (v1), https://arxiv.org/abs/2605.26599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26599.AlgebraicCorrectness
public import Papers.arxiv_2605_26599.Complexity
public import Papers.arxiv_2605_26599.ErrorPropagation
public import Papers.arxiv_2605_26599.RoundingAndDelta

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity Witnesses (`arXiv:2605.26599v1`)

Constructive verification under standard Lean axioms that all custom structures, hypothesis
bundles, and main theorems of Boundary-Row Divide-and-Conquer in Ruiyi Zhan, Dajun Huang, Lu Shi,
and Shaoshuai Zhang, *"Reducing Internal State in Eigenvalue-Only Divide-and-Conquer Tridiagonal
Eigensolvers"* (arXiv listing title: *"Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal
Eigensolver from Algorithmic Perspective"*), `arXiv:2605.26599v1`, are jointly inhabited on
non-degenerate `4 × 4` and height-2 `8 × 8` symmetric tridiagonal matrices and strictly positive
perturbation configurations:

1. **Concrete `4 × 4` and height-2 `8 × 8` symmetric tridiagonal D&C splits**:
   - Left `2 × 2` symmetric tridiagonal block `witnessTL` (`[[16, -12], [-12, 9]]`) diagonalized
     by the orthogonal matrix `witnessQL` (`[[3/5, -4/5], [4/5, 3/5]]`) with spectrum `(0, 25)`.
   - Right `2 × 2` symmetric tridiagonal block `witnessTR` (`[[144, -60], [-60, 25]]`)
     diagonalized by the orthogonal matrix `witnessQR` (`[[5/13, -12/13], [12/13, 5/13]]`) with
     spectrum `(0, 169)`.
   - Glued `4 × 4` tree `witnessTree` and height-2 `8 × 8` tree `witnessTree8` (with two non-root
     internal merges of size `4` and `nonrootSquareSum = 32`) verified to satisfy
     `Matrix.IsTridiagonal`, `Matrix.IsHermitian`, `canonical_brDCEigenvalues_spectral_correct`,
     and `brDC_spec` with `r = 2` boundary rows propagated across internal levels.
2. **Strictly positive tree error propagation, root perturbation, delta reconstruction, rounding,
   and workspace**:
   - Strictly positive boundary-perturbation witness `witness_tree_error_propagation` on
     `witnessTree8` verifying both conjuncts of `conditional_boundary_error_propagation`
     (`0 < boundaryStateDist` and `0 < ‖z_hat - z_exact‖ ≤ √(E_L² + E_R²) ≤ E_L + E_R`), and
     strictly positive problem/solver perturbation witness `witness_root_error_unconditional`
     (`0 < secularProblemDist P_hat P` and `0 < ‖lam_hat - secularEigenvalues P_hat‖`).
   - Concrete witnesses for `CompactDelta`, `CompactDeltaList`, `far_entry_rel_rounding_bound`,
     `seq_flDot_satisfies_error_model`, `wprod_abs_theta_le`, and the `N = 65,536` workspace
     comparison.

## Main declarations

- `Papers.arxiv_2605_26599.witnessTL`, `Papers.arxiv_2605_26599.witnessQL`,
  `Papers.arxiv_2605_26599.witnessTR`, `Papers.arxiv_2605_26599.witnessQR`,
  `Papers.arxiv_2605_26599.witnessTree`, `Papers.arxiv_2605_26599.witnessTree8`.
- `Papers.arxiv_2605_26599.witnessQL_orthogonal`,
  `Papers.arxiv_2605_26599.witnessQR_orthogonal`,
  `Papers.arxiv_2605_26599.witness_leaf_spectral`,
  `Papers.arxiv_2605_26599.witnessTree_tridiagonal_and_hermitian`,
  `Papers.arxiv_2605_26599.witness_orthogonal_reduction`,
  `Papers.arxiv_2605_26599.witness_canonical_brDC_correct`,
  `Papers.arxiv_2605_26599.witnessTree8_tridiagonal_and_hermitian`,
  `Papers.arxiv_2605_26599.witnessTree8_canonical_brDC_correct`.
- `Papers.arxiv_2605_26599.witness_tree_error_propagation`,
  `Papers.arxiv_2605_26599.witness_root_error_unconditional`,
  `Papers.arxiv_2605_26599.witnessCompactDelta`,
  `Papers.arxiv_2605_26599.witness_compact_delta_set_exact`,
  `Papers.arxiv_2605_26599.witnessCompactDeltaList`,
  `Papers.arxiv_2605_26599.witness_compact_delta_exact`,
  `Papers.arxiv_2605_26599.witness_far_entry_rel_bound`,
  `Papers.arxiv_2605_26599.witness_seq_flDot_model`,
  `Papers.arxiv_2605_26599.witness_wprod_bound`,
  `Papers.arxiv_2605_26599.witness_workspace_65536`.

## Source correspondence

- `sections/method.tex` `\eqref{eq:dc-split}`, `\eqref{eq:merge-problem}`,
  `\label{thm:br-correct}` (`witness_orthogonal_reduction`,
  `witness_canonical_brDC_correct`, `witnessTree8_canonical_brDC_correct`).
- `sections/experiments.tex` `\label{tab:workspace-design}` (`witness_workspace_65536`).
- `sections/appendix-proof.tex` Appendices C–F (`witnessCompactDelta`, `witnessCompactDeltaList`,
  `witness_far_entry_rel_bound`, `witness_seq_flDot_model`, `witness_wprod_bound`,
  `witness_tree_error_propagation`, `witness_root_error_unconditional`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26599

section MatrixWitness

/-- Left `2 × 2` symmetric tridiagonal leaf block `![![16, -12], ![-12, 9]]`. -/
def witnessTL : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![16, -12], ![-12, 9]]

/-- Orthogonal eigenvector matrix `![![3/5, -4/5], ![4/5, 3/5]]` for `witnessTL`. -/
noncomputable def witnessQL : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]

/-- Exact eigenvalues `(0, 25)` of `witnessTL`. -/
def witnessLamL : Fin 2 → ℝ := ![0, 25]

/-- Right `2 × 2` symmetric tridiagonal leaf block `![![144, -60], ![-60, 25]]`. -/
def witnessTR : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![144, -60], ![-60, 25]]

/-- Orthogonal eigenvector matrix `![![5/13, -12/13], ![12/13, 5/13]]` for `witnessTR`. -/
noncomputable def witnessQR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![5 / 13, -12 / 13], ![12 / 13, 5 / 13]]

/-- Exact eigenvalues `(0, 169)` of `witnessTR`. -/
def witnessLamR : Fin 2 → ℝ := ![0, 169]

/-- Concrete `4 × 4` merge tree splitting a symmetric tridiagonal matrix into `witnessTL` and
`witnessTR` with coupling `ρ = 1`. -/
def witnessTree : MergeTree :=
  .node (.leaf 2 (by decide) witnessTL) (.leaf 2 (by decide) witnessTR) 1

/-- Concrete height-2 `8 × 8` merge tree combining two `witnessTree` subtrees with coupling
`ρ = 1`, featuring two non-root internal merges of dimension `4`. -/
def witnessTree8 : MergeTree :=
  .node witnessTree witnessTree 1

/-- Both `witnessTL` and `witnessTR` are real symmetric (`Matrix.IsHermitian`). -/
theorem witnessTL_TR_hermitian :
    witnessTL.IsHermitian ∧ witnessTR.IsHermitian := by
  refine ⟨?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessTL, witnessTR, Matrix.conjTranspose_apply]

/-- `witnessQL` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem witnessQL_orthogonal : witnessQL ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessQL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `witnessQR` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem witnessQR_orthogonal : witnessQR ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessQR, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Exact spectral diagonalization `Q_Lᵀ T_L Q_L = diag(0, 25)` and
`Q_Rᵀ T_R Q_R = diag(0, 169)`. -/
theorem witness_leaf_spectral :
    witnessQL.transpose * witnessTL * witnessQL = Matrix.diagonal witnessLamL ∧
      witnessQR.transpose * witnessTR * witnessQR = Matrix.diagonal witnessLamR := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessQL, witnessTL, witnessLamL, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessQR, witnessTR, witnessLamR, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The glued `4 × 4` matrix `witnessTree.toMatrix 1` is genuinely symmetric and tridiagonal
(`Matrix.IsTridiagonal`). -/
theorem witnessTree_tridiagonal_and_hermitian :
    (witnessTree.toMatrix 1).IsTridiagonal ∧ (witnessTree.toMatrix 1).IsHermitian := by
  have hTL_tri : witnessTL.IsTridiagonal := by
    rw [Matrix.isTridiagonal_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
  have hTR_tri : witnessTR.IsTridiagonal := by
    rw [Matrix.isTridiagonal_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
  have htri : witnessTree.AllLeavesTridiagonal := by
    simp only [witnessTree, MergeTree.allLeavesTridiagonal_node,
      MergeTree.allLeavesTridiagonal_leaf]
    exact ⟨hTL_tri, hTR_tri⟩
  have hsym : witnessTree.AllLeavesSymmetric := by
    simp only [witnessTree, MergeTree.allLeavesSymmetric_node,
      MergeTree.allLeavesSymmetric_leaf]
    exact witnessTL_TR_hermitian
  exact ⟨witnessTree.toMatrix_isTridiagonal 1 htri,
    witnessTree.toMatrix_isHermitian 1 hsym⟩

/-- Instantiation of `dcSplit_orthogonal_reduction` on `witnessTL` and `witnessTR`:
`(Q_L ⊕ Q_R)ᵀ T (Q_L ⊕ Q_R)` equals `secularMatrix` with concatenated poles and boundary rows. -/
theorem witness_orthogonal_reduction :
    (blockDiagMatrix witnessQL witnessQR).transpose *
        dcSplitMatrix witnessTL witnessTR (by decide : 0 < 2) (by decide : 0 < 2) 1 1 *
        blockDiagMatrix witnessQL witnessQR =
      secularMatrix
        ⟨Fin.append witnessLamL witnessLamR,
          Fin.append (bhi (by decide) witnessQL) (blo (by decide) witnessQR),
          1⟩ := by
  have h := dcSplit_orthogonal_reduction (by decide : 0 < 2) (by decide : 0 < 2)
    (Λ_L := witnessLamL) (Λ_R := witnessLamR) 1 1
    witness_leaf_spectral.1 witness_leaf_spectral.2
  simpa only [one_mul] using h

/-- Non-vacuous end-to-end instantiation of `canonical_brDCEigenvalues_spectral_correct` on the
`4 × 4` symmetric tridiagonal tree `witnessTree`. -/
theorem witness_canonical_brDC_correct :
    (convDC canonicalMergeSolver witnessTree).2 ∈ Matrix.orthogonalGroup (Fin witnessTree.size) ℝ ∧
      brDCEigenvalues canonicalMergeSolver witnessTree =
        (convDC canonicalMergeSolver witnessTree).1 ∧
      witnessTree.toMatrix 1 =
        (convDC canonicalMergeSolver witnessTree).2 *
          Matrix.diagonal (brDCEigenvalues canonicalMergeSolver witnessTree) *
          (convDC canonicalMergeSolver witnessTree).2.transpose := by
  have hsym : witnessTree.AllLeavesSymmetric := by
    simp only [witnessTree, MergeTree.allLeavesSymmetric_node,
      MergeTree.allLeavesSymmetric_leaf]
    exact witnessTL_TR_hermitian
  exact canonical_brDCEigenvalues_spectral_correct witnessTree hsym

/-- The height-2 `8 × 8` matrix `witnessTree8.toMatrix 1` is symmetric and tridiagonal, with
non-root internal square sum `witnessTree8.nonrootSquareSum = 32`. -/
theorem witnessTree8_tridiagonal_and_hermitian :
    (witnessTree8.toMatrix 1).IsTridiagonal ∧
      (witnessTree8.toMatrix 1).IsHermitian ∧
      witnessTree8.nonrootSquareSum = 32 := by
  have hTL_tri : witnessTL.IsTridiagonal := by
    rw [Matrix.isTridiagonal_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
  have hTR_tri : witnessTR.IsTridiagonal := by
    rw [Matrix.isTridiagonal_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
  have htri8 : witnessTree8.AllLeavesTridiagonal := by
    simp only [witnessTree8, witnessTree, MergeTree.allLeavesTridiagonal_node,
      MergeTree.allLeavesTridiagonal_leaf]
    exact ⟨⟨hTL_tri, hTR_tri⟩, ⟨hTL_tri, hTR_tri⟩⟩
  have hsym8 : witnessTree8.AllLeavesSymmetric := by
    simp only [witnessTree8, witnessTree, MergeTree.allLeavesSymmetric_node,
      MergeTree.allLeavesSymmetric_leaf]
    exact ⟨witnessTL_TR_hermitian, witnessTL_TR_hermitian⟩
  refine ⟨witnessTree8.toMatrix_isTridiagonal 1 htri8,
    witnessTree8.toMatrix_isHermitian 1 hsym8, ?_⟩
  simp [witnessTree8, witnessTree]

/-- Non-vacuous height-2 instantiation on `witnessTree8` verifying spectral correctness and
multi-level `r = 2` boundary-row propagation (`![0, 7]`) across non-root internal merges. -/
theorem witnessTree8_canonical_brDC_correct :
    (convDC canonicalMergeSolver witnessTree8).2 ∈
        Matrix.orthogonalGroup (Fin witnessTree8.size) ℝ ∧
      brDCEigenvalues canonicalMergeSolver witnessTree8 =
        (convDC canonicalMergeSolver witnessTree8).1 ∧
      witnessTree8.toMatrix 1 =
        (convDC canonicalMergeSolver witnessTree8).2 *
          Matrix.diagonal (brDCEigenvalues canonicalMergeSolver witnessTree8) *
          (convDC canonicalMergeSolver witnessTree8).2.transpose ∧
      (brDC canonicalMergeSolver witnessTree8
          (![⟨0, by simp [witnessTree8, witnessTree]⟩,
             ⟨7, by simp [witnessTree8, witnessTree]⟩] :
            Fin 2 → Fin witnessTree8.size)).2 =
        rowSelect (convDC canonicalMergeSolver witnessTree8).2
          (![⟨0, by simp [witnessTree8, witnessTree]⟩,
             ⟨7, by simp [witnessTree8, witnessTree]⟩] :
            Fin 2 → Fin witnessTree8.size) := by
  have hsym8 : witnessTree8.AllLeavesSymmetric := by
    simp only [witnessTree8, witnessTree, MergeTree.allLeavesSymmetric_node,
      MergeTree.allLeavesSymmetric_leaf]
    exact ⟨witnessTL_TR_hermitian, witnessTL_TR_hermitian⟩
  obtain ⟨hO, hE, hM⟩ := canonical_brDCEigenvalues_spectral_correct witnessTree8 hsym8
  exact ⟨hO, hE, hM, (brDC_spec canonicalMergeSolver witnessTree8 _).2⟩

end MatrixWitness

section NumericalWitnesses

private theorem shift_boundaryStateDist_eq {n : ℕ} (B : BoundaryState n) (δ : ℝ) (hδ : 0 ≤ δ) :
    boundaryStateDist ⟨fun j ↦ B.lo j + δ, fun j ↦ B.hi j + δ⟩ B =
      Real.sqrt (2 * (n : ℝ)) * δ := by
  rw [boundaryStateDist_def]
  have hsum : (∑ j : Fin n, (B.lo j + δ - B.lo j) ^ 2 +
      ∑ j : Fin n, (B.hi j + δ - B.hi j) ^ 2) = (2 * (n : ℝ)) * δ ^ 2 := by
    simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq hδ]

private theorem sqrt_two_mul_le_two_mul {n : ℕ} (hn : 0 < n) :
    Real.sqrt (2 * (n : ℝ)) ≤ 2 * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith⟩

private theorem two_mul_size_le_treeErrorBound :
    ∀ u : MergeTree,
      2 * (u.size : ℝ) * (1e-6 : ℝ) ≤
        treeErrorBound
          (fun n _ _ ↦ 2 * (n : ℝ) * (1e-6 : ℝ))
          (fun _ _ _ η_L η_R η_D η_ρ η_round _ ↦ η_L + η_R + η_D + η_ρ + η_round)
          (fun _ ↦ 1e-7) (fun _ ↦ 1e-7) (fun _ ↦ 1e-7) (fun _ ↦ 1) u
  | .leaf n hn mat => by
      rw [treeErrorBound_leaf, MergeTree.size_leaf]
  | .node L R rho => by
      have ihL := two_mul_size_le_treeErrorBound L
      have ihR := two_mul_size_le_treeErrorBound R
      rw [treeErrorBound_node, MergeTree.size_node, Nat.cast_add]
      linarith

/-- Strictly positive perturbation instantiation of `conditional_boundary_error_propagation` on
the height-2 `8 × 8` tree `witnessTree8`: shifting every boundary coordinate by `10⁻⁶` gives
`0 < boundaryStateDist (compB witnessTree8) (exactB witnessTree8) ≤ E_{witnessTree8}` and
`0 < ‖z_hat - z_exact‖ ≤ √(E_L² + E_R²) ≤ E_L + E_R` at the root merge. -/
theorem witness_tree_error_propagation :
    let exactB : (u : MergeTree) → BoundaryState u.size :=
      fun u ↦ boundaryStateOf u.pos_size (convDC canonicalMergeSolver u).2
    let compB : (u : MergeTree) → BoundaryState u.size :=
      fun u ↦ ⟨fun j ↦ (exactB u).lo j + 1e-6, fun j ↦ (exactB u).hi j + 1e-6⟩
    let leafBound : (n : ℕ) → 0 < n → Matrix (Fin n) (Fin n) ℝ → ℝ :=
      fun n _ _ ↦ 2 * (n : ℝ) * (1e-6 : ℝ)
    let localMergeBound : (L R : MergeTree) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun _ _ _ η_L η_R η_D η_ρ η_round _ ↦ η_L + η_R + η_D + η_ρ + η_round
    let eta : MergeTree → ℝ := fun _ ↦ 1e-7
    let kap : MergeTree → ℝ := fun _ ↦ 1
    let E_sub := treeErrorBound leafBound localMergeBound eta eta eta kap witnessTree
    let z_hat := concatLp (WithLp.toLp 2 (compB witnessTree).hi)
      (WithLp.toLp 2 (compB witnessTree).lo)
    let z_exact := concatLp (WithLp.toLp 2 (exactB witnessTree).hi)
      (WithLp.toLp 2 (exactB witnessTree).lo)
    0 < boundaryStateDist (compB witnessTree8) (exactB witnessTree8) ∧
      boundaryStateDist (compB witnessTree8) (exactB witnessTree8) ≤
        treeErrorBound leafBound localMergeBound eta eta eta kap witnessTree8 ∧
      0 < ‖z_hat - z_exact‖ ∧
      ‖z_hat - z_exact‖ ≤ Real.sqrt (E_sub ^ 2 + E_sub ^ 2) ∧
      Real.sqrt (E_sub ^ 2 + E_sub ^ 2) ≤ E_sub + E_sub := by
  intro exactB compB leafBound localMergeBound eta kap E_sub z_hat z_exact
  have hprop := conditional_boundary_error_propagation witnessTree8 exactB compB
    leafBound localMergeBound eta eta eta kap
    (fun n hn mat _ ↦ by
      dsimp only [compB, leafBound]
      rw [shift_boundaryStateDist_eq (exactB (.leaf n hn mat)) (1e-6) (by norm_num)]
      exact mul_le_mul_of_nonneg_right (sqrt_two_mul_le_two_mul hn) (by norm_num))
    (fun L R rho _ _ _ ↦ by
      have hdist : boundaryStateDist (compB (.node L R rho)) (exactB (.node L R rho)) ≤
          2 * ((L.size + R.size : ℕ) : ℝ) * (1e-6 : ℝ) := by
        dsimp only [compB]
        rw [shift_boundaryStateDist_eq (exactB (.node L R rho)) (1e-6) (by norm_num)]
        exact mul_le_mul_of_nonneg_right
          (sqrt_two_mul_le_two_mul (MergeTree.node L R rho).pos_size) (by norm_num)
      have hEL := two_mul_size_le_treeErrorBound L
      have hER := two_mul_size_le_treeErrorBound R
      dsimp only [leafBound, localMergeBound, eta, kap] at hEL hER ⊢
      push_cast at hdist
      linarith)
  have hroot_pos : 0 < boundaryStateDist (compB witnessTree8) (exactB witnessTree8) := by
    dsimp only [compB]
    rw [shift_boundaryStateDist_eq (exactB witnessTree8) (1e-6) (by norm_num)]
    have hsz : 0 < (witnessTree8.size : ℝ) := Nat.cast_pos.mpr witnessTree8.pos_size
    positivity
  have hz_pos : 0 < ‖z_hat - z_exact‖ := by
    rw [norm_pos_iff]
    intro hzero
    have h0 := congrFun (congrArg WithLp.ofLp hzero)
      (Fin.castAdd witnessTree.size ⟨0, witnessTree.pos_size⟩)
    dsimp only [z_hat, z_exact, compB] at h0
    simp only [WithLp.ofLp_sub, Pi.sub_apply, concatLp_ofLp, Fin.append_left,
      WithLp.ofLp_zero, Pi.zero_apply] at h0
    linarith
  have hmem_root : (MergeTree.node witnessTree witnessTree 1).MemSubtree witnessTree8 := .refl
  have hz_bounds := hprop.2 witnessTree witnessTree 1 hmem_root
  exact ⟨hroot_pos, hprop.1 witnessTree8 .refl, hz_pos, hz_bounds.1, hz_bounds.2⟩

/-- Strictly positive perturbation instantiation of `root_values_only_error_unconditional` on the
`4 × 4` secular problem of `witnessTree` perturbing poles, secular vector, and coupling by `10⁻⁶`
(`secularProblemDist P_hat P = 3 × 10⁻⁶ > 0`) and solver output by `10⁻⁶`
(`‖lam_hat - secularEigenvalues P_hat‖ = 2 × 10⁻⁶ > 0`). -/
theorem witness_root_error_unconditional :
    let P : SecularProblem 4 :=
      ⟨Fin.append witnessLamL witnessLamR,
        Fin.append (bhi (by decide) witnessQL) (blo (by decide) witnessQR), 1⟩
    let P_hat : SecularProblem 4 :=
      ⟨fun i ↦ P.poles i + 1e-6, fun i ↦ P.vec i + 1e-6, P.rho + 1e-6⟩
    let lam_hat : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 (fun i ↦ (secularEigenvalues P_hat).ofLp i + 1e-6)
    0 < secularProblemDist P_hat P ∧
      0 < ‖lam_hat - secularEigenvalues P_hat‖ ∧
      ‖lam_hat - secularEigenvalues P‖ ≤
        (2e-6 : ℝ) + ((4 : ℝ) * Real.sqrt (4 : ℝ) *
          (1 + ‖WithLp.toLp 2 P_hat.vec‖ ^ 2 +
            |P.rho| * (‖WithLp.toLp 2 P_hat.vec‖ + ‖WithLp.toLp 2 P.vec‖))) * (3e-6 : ℝ) := by
  intro P P_hat lam_hat
  have hprob_eq : secularProblemDist P_hat P = 3e-6 := by
    rw [secularProblemDist_def]
    dsimp only [P_hat, P]
    simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show ((4 : ℕ) : ℝ) * (1e-6 : ℝ) ^ 2 + ((4 : ℕ) : ℝ) * (1e-6 : ℝ) ^ 2 + (1e-6 : ℝ) ^ 2 =
        (3e-6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsolv_eq : ‖lam_hat - secularEigenvalues P_hat‖ = 2e-6 := by
    rw [EuclideanSpace.norm_eq]
    dsimp only [lam_hat]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, add_sub_cancel_left,
      Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [show ((4 : ℕ) : ℝ) * (1e-6 : ℝ) ^ 2 = (2e-6 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [hprob_eq]; norm_num, by rw [hsolv_eq]; norm_num, ?_⟩
  exact root_values_only_error_unconditional P P_hat lam_hat (3e-6) (2e-6)
    (le_of_eq hprob_eq) (le_of_eq hsolv_eq)

/-- Concrete set-based `CompactDelta 4` witness caching near pole index `1`. -/
def witnessCompactDelta : CompactDelta 4 where
  poles := ![1.0, 2.0, 5.0, 9.0]
  origin := 2.0
  offset := 1e-8
  nearSet := {1}
  nearCache := fun _ ↦ -1e-8

/-- Exact reconstruction on `witnessCompactDelta` via `compact_delta_correctness`. -/
theorem witness_compact_delta_set_exact :
    reconstructDelta witnessCompactDelta =
      exactDelta witnessCompactDelta.poles witnessCompactDelta.origin
        witnessCompactDelta.offset := by
  refine compact_delta_correctness witnessCompactDelta fun i hi ↦ ?_
  dsimp only [witnessCompactDelta] at hi ⊢
  rw [Finset.mem_singleton] at hi
  subst hi
  simp [exactDelta_apply]

/-- Concrete list-based `CompactDeltaList 4 1` witness with `1` cached near entry. -/
def witnessCompactDeltaList : CompactDeltaList 4 1 where
  poles := ![1.0, 2.0, 5.0, 9.0]
  origin := 2.0
  offset := 1e-8
  nearIndices := ![1]
  nearValues := ![-1e-8]

/-- Exact reconstruction on `witnessCompactDeltaList` via `compact_delta_list_correctness`. -/
theorem witness_compact_delta_exact :
    reconstructDeltaList witnessCompactDeltaList =
      exactDelta witnessCompactDeltaList.poles witnessCompactDeltaList.origin
        witnessCompactDeltaList.offset := by
  refine compact_delta_list_correctness witnessCompactDeltaList fun k ↦ ?_
  fin_cases k
  simp [witnessCompactDeltaList, exactDelta_apply]

/-- Concrete non-vacuous instantiation of `far_entry_rel_rounding_bound` on a separated far pole
(`D_i = 5`, `D_org = 2`, `τ = 1`, `α = 1/2`, `u = 1e-6`, `η_D = η_τ = 1e-7`). -/
theorem witness_far_entry_rel_bound (δ₁ δ₂ : ℝ)
    (hδ₁ : |δ₁| ≤ (1e-6 : ℝ)) (hδ₂ : |δ₂| ≤ (1e-6 : ℝ)) :
    |FloatingPoint.flSub (FloatingPoint.flSub (5 + 1e-7) (2 - 1e-7) δ₁) (1 + 1e-7) δ₂ -
        (5 - 2 - 1)| / |5 - 2 - 1| ≤
      (1e-6 : ℝ) * (2 + 1e-6) / (1 / 2) +
        (1 + 1e-6) ^ 2 * (2 * (1e-7 : ℝ) + 1e-7) / |5 - 2 - 1| := by
  refine far_entry_rel_rounding_bound 5 2 1 (5 + 1e-7) (2 - 1e-7) (1 + 1e-7)
    δ₁ δ₂ (1e-6) (1e-7) (1e-7) (1 / 2)
    (by norm_num) (by norm_num) hδ₁ hδ₂ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Concrete instantiation of `seq_flDot_satisfies_error_model` for `k = 4`, `u = 1e-6`. -/
theorem witness_seq_flDot_model (δ η : Fin 4 → ℝ)
    (hδ : ∀ t, |δ t| ≤ (1e-6 : ℝ)) (hη : ∀ t, |η t| ≤ (1e-6 : ℝ)) :
    DotProductErrorModel 4 (FloatingPoint.gamma 4 (1e-6 : ℝ))
      (fun x y ↦ FloatingPoint.flDot x y δ η) :=
  (seq_flDot_satisfies_error_model δ η (by norm_num) hδ hη).2 (by norm_num)

/-- Concrete instantiation of `wprod_abs_theta_le` and `gammaPM_eq_of_le_one` for `m = 4`,
`u = 1e-6`. -/
theorem witness_wprod_bound (δ : Fin 4 → ℝ) (hδ : ∀ i : Fin 4, |δ i| ≤ (1e-6 : ℝ)) :
    |∏ i : Fin 4, (1 + δ i) - 1| ≤ (1 + (1e-6 : ℝ)) ^ 4 - 1 := by
  rw [← gammaPM_eq_of_le_one 4 (by norm_num) (by norm_num)]
  exact wprod_abs_theta_le δ (by norm_num) hδ

/-- Concrete `N = 65,536` workspace comparison verifying `brRealWorkspace 65536 = 1,048,576`,
`dlaed0RealWorkspace 65536 = 12,887,195,649`, `brIntWorkspace 65536 = 458,752`, and
`dlaed0IntWorkspace 65536 = 5,636,102`. -/
theorem witness_workspace_65536 :
    brRealWorkspace 65536 = 1048576 ∧
      dlaed0RealWorkspace 65536 = 12887195649 ∧
      brIntWorkspace 65536 = 458752 ∧
      dlaed0IntWorkspace 65536 = 5636102 ∧
      brRealWorkspace 65536 < dlaed0RealWorkspace 65536 ∧
      brIntWorkspace 65536 < dlaed0IntWorkspace 65536 := by
  have hclog : Nat.clog 2 65536 = 16 := by
    have hpow : 65536 = 2 ^ 16 := by norm_num
    rw [hpow, Nat.clog_pow _ _ (by norm_num)]
  refine ⟨by simp, ?_, by simp, ?_,
    brRealWorkspace_lt_dlaed0 (by omega), brIntWorkspace_lt_dlaed0 65536⟩
  · rw [dlaed0RealWorkspace_apply, hclog]; norm_num
  · rw [dlaed0IntWorkspace_apply, hclog]

end NumericalWitnesses

end Papers.arxiv_2605_26599
