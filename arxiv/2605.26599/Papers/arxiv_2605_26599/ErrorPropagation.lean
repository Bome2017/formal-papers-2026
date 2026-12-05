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

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import Papers.arxiv_2605_26599.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditioned Error Propagation and Spectral Perturbation (`arXiv:2605.26599v1`)

Formalization of secular-vector concatenation error bounds, tree-level conditioned boundary-error
propagation, unconditional eigenvalue perturbation bounds on `secularEigenvalues`, root
values-only error decomposition, balanced-tree error recurrences, and normalized forward/backward
accuracy metrics in Ruiyi Zhan, Dajun Huang, Lu Shi, and Shaoshuai Zhang, *"Reducing Internal
State in Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolvers"* (arXiv listing title:
*"Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from Algorithmic
Perspective"*), `arXiv:2605.26599v1`, proved under standard Lean axioms:

1. **Secular-vector concatenation and problem perturbation**: `norm_sq_concatLp`, `concatLp_sub`,
   `secular_vec_concat_bound`, and `secularProblemDist_concat_bound`.
2. **Tree-level conditioned boundary-error propagation**: `treeErrorBound`,
   `conditional_boundary_error_propagation`, and `internal_secular_vec_error_of_propagation`.
3. **Unconditional spectral perturbation and root error decomposition**:
   `norm_secularEigenvalues_sub_le_of_entry_le`, `norm_secularEigenvalues_sub_le_dist`,
   `root_values_only_error_decomposition`, and `root_values_only_error_of_lipschitz`.
4. **Balanced-tree error recurrences and normalized accuracy metrics**: `looseErrorRec`,
   `looseErrorRec_eq`, `sharpErrorRec`, `sharpErrorRec_eq`, `sharpErrorRec_le_looseErrorRec`,
   `fwdRelErr`, `bwdRelErr`, `bwdRelErr_le_fwdRelErr`, and `bwdRelErr_le_fwdRelErr_of_hermitian`.

## Main declarations

- `Papers.arxiv_2605_26599.norm_sq_concatLp`, `Papers.arxiv_2605_26599.concatLp_sub`,
  `Papers.arxiv_2605_26599.secular_vec_concat_bound`,
  `Papers.arxiv_2605_26599.secularProblemDist_concat_bound`.
- `Papers.arxiv_2605_26599.treeErrorBound`,
  `Papers.arxiv_2605_26599.conditional_boundary_error_propagation`,
  `Papers.arxiv_2605_26599.internal_secular_vec_error_of_propagation`.
- `Papers.arxiv_2605_26599.norm_secularEigenvalues_sub_le_of_entry_le`,
  `Papers.arxiv_2605_26599.norm_secularEigenvalues_sub_le_dist`,
  `Papers.arxiv_2605_26599.root_values_only_error_decomposition`,
  `Papers.arxiv_2605_26599.root_values_only_error_of_lipschitz`.
- `Papers.arxiv_2605_26599.looseErrorRec`, `Papers.arxiv_2605_26599.looseErrorRec_eq`,
  `Papers.arxiv_2605_26599.sharpErrorRec`, `Papers.arxiv_2605_26599.sharpErrorRec_eq`,
  `Papers.arxiv_2605_26599.sharpErrorRec_le_looseErrorRec`.
- `Papers.arxiv_2605_26599.fwdRelErr`, `Papers.arxiv_2605_26599.bwdRelErr`,
  `Papers.arxiv_2605_26599.bwdRelErr_le_fwdRelErr`,
  `Papers.arxiv_2605_26599.bwdRelErr_le_fwdRelErr_of_hermitian`.

## Source correspondence

- `sections/method.tex` lines 125–140 (`\eqref{eq:z-error}`): `norm_sq_concatLp`,
  `secular_vec_concat_bound`, `secularProblemDist_concat_bound`.
- `sections/experiments.tex` lines 15–23 (normalized accuracy metrics): `fwdRelErr`, `bwdRelErr`,
  `fwdRelErr_nonneg`, `bwdRelErr_nonneg`, `bwdRelErr_le_fwdRelErr`,
  `bwdRelErr_le_fwdRelErr_of_hermitian`.
- `sections/appendix-proof.tex` lines 198–269 (Appendix F: Tree-Level Propagation):
  `treeErrorBound`, `conditional_boundary_error_propagation`,
  `internal_secular_vec_error_of_propagation`, `norm_secularEigenvalues_sub_le_of_entry_le`,
  `norm_secularEigenvalues_sub_le_dist`, `root_values_only_error_decomposition`,
  `root_values_only_error_of_lipschitz`, `looseErrorRec`, `looseErrorRec_eq`, `sharpErrorRec`,
  `sharpErrorRec_eq`, `sharpErrorRec_le_looseErrorRec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26599

/-! ### Secular-vector concatenation and problem perturbation bounds -/

section SecularConcatError

/-- Exact Pythagorean identity for concatenated Euclidean vectors:
`‖concatLp x y‖₂² = ‖x‖₂² + ‖y‖₂²`. -/
theorem norm_sq_concatLp {kL kR : ℕ} (x : EuclideanSpace ℝ (Fin kL))
    (y : EuclideanSpace ℝ (Fin kR)) :
    ‖concatLp x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  simp only [concatLp_ofLp, Fin.append_left, Fin.append_right]

/-- Linearity of `concatLp` under vector subtraction. -/
theorem concatLp_sub {kL kR : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin kL))
    (y₁ y₂ : EuclideanSpace ℝ (Fin kR)) :
    concatLp x₁ y₁ - concatLp x₂ y₂ = concatLp (x₁ - x₂) (y₁ - y₂) := by
  ext c
  induction c using Fin.addCases <;> simp [concatLp_ofLp]

/-- Secular-vector concatenation norm identity and bounds: if `‖bhi_hat - bhi‖₂ ≤ η_L` and
`‖blo_hat - blo‖₂ ≤ η_R`, then the squared Euclidean error splits additively and satisfies
`‖z_hat - z‖₂² ≤ η_L² + η_R²` and `‖z_hat - z‖₂ ≤ √(η_L² + η_R²) ≤ η_L + η_R`. -/
theorem secular_vec_concat_bound {kL kR : ℕ}
    (bhi_hat bhi : EuclideanSpace ℝ (Fin kL)) (blo_hat blo : EuclideanSpace ℝ (Fin kR))
    {η_L η_R : ℝ} (hL : ‖bhi_hat - bhi‖ ≤ η_L) (hR : ‖blo_hat - blo‖ ≤ η_R) :
    ‖concatLp bhi_hat blo_hat - concatLp bhi blo‖ ^ 2 =
        ‖bhi_hat - bhi‖ ^ 2 + ‖blo_hat - blo‖ ^ 2 ∧
      ‖concatLp bhi_hat blo_hat - concatLp bhi blo‖ ^ 2 ≤ η_L ^ 2 + η_R ^ 2 ∧
      ‖concatLp bhi_hat blo_hat - concatLp bhi blo‖ ≤ Real.sqrt (η_L ^ 2 + η_R ^ 2) ∧
      Real.sqrt (η_L ^ 2 + η_R ^ 2) ≤ η_L + η_R := by
  have hηL : 0 ≤ η_L := le_trans (norm_nonneg _) hL
  have hηR : 0 ≤ η_R := le_trans (norm_nonneg _) hR
  have heq : ‖concatLp bhi_hat blo_hat - concatLp bhi blo‖ ^ 2 =
      ‖bhi_hat - bhi‖ ^ 2 + ‖blo_hat - blo‖ ^ 2 := by
    rw [concatLp_sub, norm_sq_concatLp]
  have hsq : ‖concatLp bhi_hat blo_hat - concatLp bhi blo‖ ^ 2 ≤ η_L ^ 2 + η_R ^ 2 := by
    rw [heq]
    exact add_le_add (sq_le_sq' (by linarith [norm_nonneg (bhi_hat - bhi)]) hL)
      (sq_le_sq' (by linarith [norm_nonneg (blo_hat - blo)]) hR)
  have hsqrt :
      ‖concatLp bhi_hat blo_hat - concatLp bhi blo‖ ≤ Real.sqrt (η_L ^ 2 + η_R ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (concatLp bhi_hat blo_hat - concatLp bhi blo))]
    exact Real.sqrt_le_sqrt hsq
  have hadd : Real.sqrt (η_L ^ 2 + η_R ^ 2) ≤ η_L + η_R :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  exact ⟨heq, hsq, hsqrt, hadd⟩

/-- Combined secular-problem perturbation bound from pole error `η_D`, child boundary errors
`η_L, η_R`, and coupling error `η_ρ`. -/
theorem secularProblemDist_concat_bound {kL kR : ℕ}
    (D_hat D : EuclideanSpace ℝ (Fin (kL + kR)))
    (bhi_hat bhi : EuclideanSpace ℝ (Fin kL)) (blo_hat blo : EuclideanSpace ℝ (Fin kR))
    (ρ_hat ρ η_D η_L η_R η_ρ : ℝ)
    (hD : ‖D_hat - D‖ ≤ η_D) (hL : ‖bhi_hat - bhi‖ ≤ η_L)
    (hR : ‖blo_hat - blo‖ ≤ η_R) (hρ : |ρ_hat - ρ| ≤ η_ρ) :
    secularProblemDist
        ⟨D_hat.ofLp, Fin.append bhi_hat.ofLp blo_hat.ofLp, ρ_hat⟩
        ⟨D.ofLp, Fin.append bhi.ofLp blo.ofLp, ρ⟩ ≤
      Real.sqrt (η_D ^ 2 + η_L ^ 2 + η_R ^ 2 + η_ρ ^ 2) := by
  have hηD : 0 ≤ η_D := le_trans (norm_nonneg _) hD
  have hηL : 0 ≤ η_L := le_trans (norm_nonneg _) hL
  have hηR : 0 ≤ η_R := le_trans (norm_nonneg _) hR
  have hηρ : 0 ≤ η_ρ := le_trans (abs_nonneg _) hρ
  rw [secularProblemDist_def, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hD_sq : ∑ i : Fin (kL + kR), (D_hat.ofLp i - D.ofLp i) ^ 2 ≤ η_D ^ 2 := by
    have h := sq_le_sq' (by linarith [norm_nonneg (D_hat - D)]) hD
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hz_sq : ∑ i : Fin (kL + kR),
      (Fin.append bhi_hat.ofLp blo_hat.ofLp i - Fin.append bhi.ofLp blo.ofLp i) ^ 2 ≤
      η_L ^ 2 + η_R ^ 2 := by
    have h := (secular_vec_concat_bound bhi_hat bhi blo_hat blo hL hR).2.1
    rw [EuclideanSpace.norm_sq_eq] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h
    simp [Real.norm_eq_abs, sq_abs]
  have hρ_sq : (ρ_hat - ρ) ^ 2 ≤ η_ρ ^ 2 := by
    rw [← sq_abs (ρ_hat - ρ)]
    exact sq_le_sq' (by linarith [abs_nonneg (ρ_hat - ρ)]) hρ
  rw [Real.sq_sqrt (by positivity)]
  dsimp only
  linarith

end SecularConcatError

/-! ### Tree-level conditioned boundary-error propagation -/

section TreePropagation

/-- Recursive tree error envelope `E_v` over `MergeTree` defined by leaf error bounds `leafBound`
and local internal merge bound function `localMergeBound L R rho η_L η_R η_D η_ρ η_round κ_v`. -/
def treeErrorBound
    (leafBound : (n : ℕ) → 0 < n → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (localMergeBound : (L R : MergeTree) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (etaD etaRho etaRound kappa : MergeTree → ℝ) : MergeTree → ℝ
  | .leaf n hn mat => leafBound n hn mat
  | .node L R rho =>
      localMergeBound L R rho
        (treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa L)
        (treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa R)
        (etaD (.node L R rho)) (etaRho (.node L R rho))
        (etaRound (.node L R rho)) (kappa (.node L R rho))

/-- Case-split characterization of `treeErrorBound`. -/
theorem treeErrorBound_def
    (leafBound : (n : ℕ) → 0 < n → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (localMergeBound : (L R : MergeTree) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (etaD etaRho etaRound kappa : MergeTree → ℝ) (t : MergeTree) :
    treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa t =
      match t with
      | .leaf n hn mat => leafBound n hn mat
      | .node L R rho =>
          localMergeBound L R rho
            (treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa L)
            (treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa R)
            (etaD (.node L R rho)) (etaRho (.node L R rho))
            (etaRound (.node L R rho)) (kappa (.node L R rho)) := by
  cases t <;> rfl

/-- Evaluation of `treeErrorBound` on a leaf node. -/
@[simp, grind =] theorem treeErrorBound_leaf
    (leafBound : (n : ℕ) → 0 < n → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (localMergeBound : (L R : MergeTree) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (etaD etaRho etaRound kappa : MergeTree → ℝ)
    (n : ℕ) (hn : 0 < n) (mat : Matrix (Fin n) (Fin n) ℝ) :
    treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa (.leaf n hn mat) =
      leafBound n hn mat := by rfl

/-- Evaluation of `treeErrorBound` on an internal merge node. -/
@[simp, grind =] theorem treeErrorBound_node
    (leafBound : (n : ℕ) → 0 < n → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (localMergeBound : (L R : MergeTree) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (etaD etaRho etaRound kappa : MergeTree → ℝ)
    (L R : MergeTree) (rho : ℝ) :
    treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa (.node L R rho) =
      localMergeBound L R rho
        (treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa L)
        (treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa R)
        (etaD (.node L R rho)) (etaRho (.node L R rho))
        (etaRound (.node L R rho)) (kappa (.node L R rho)) := by rfl

/-- Conditional boundary-error propagation across a divide-and-conquer merge tree `root`: if every
leaf subtree of `root` satisfies its declared boundary-state error bound and every internal merge
node of `root` satisfies its declared local bound whenever its left and right children satisfy their
declared input bounds `E_L` and `E_R`, then every subtree `u` of `root` satisfies
`boundaryStateDist (compB u) (exactB u) ≤ E_u` and every internal secular vector in `root`
satisfies `‖z_hat - z_exact‖₂ ≤ √(E_L² + E_R²) ≤ E_L + E_R`. -/
theorem conditional_boundary_error_propagation
    (root : MergeTree)
    (exactB compB : (u : MergeTree) → BoundaryState u.size)
    (leafBound : (n : ℕ) → 0 < n → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (localMergeBound : (L R : MergeTree) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (etaD etaRho etaRound kappa : MergeTree → ℝ)
    (hleaf : ∀ (n : ℕ) (hn : 0 < n) (mat : Matrix (Fin n) (Fin n) ℝ),
      (MergeTree.leaf n hn mat).MemSubtree root →
      boundaryStateDist (compB (.leaf n hn mat)) (exactB (.leaf n hn mat)) ≤ leafBound n hn mat)
    (hnode : ∀ (L R : MergeTree) (rho : ℝ),
      (MergeTree.node L R rho).MemSubtree root →
      let E_L := treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa L
      let E_R := treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa R
      boundaryStateDist (compB L) (exactB L) ≤ E_L →
      boundaryStateDist (compB R) (exactB R) ≤ E_R →
      boundaryStateDist (compB (.node L R rho)) (exactB (.node L R rho)) ≤
        localMergeBound L R rho E_L E_R (etaD (.node L R rho)) (etaRho (.node L R rho))
          (etaRound (.node L R rho)) (kappa (.node L R rho))) :
    (∀ u : MergeTree, u.MemSubtree root →
      boundaryStateDist (compB u) (exactB u) ≤
        treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa u) ∧
      (∀ (L R : MergeTree) (rho : ℝ), (MergeTree.node L R rho).MemSubtree root →
        let E_L := treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa L
        let E_R := treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa R
        let z_hat := concatLp (WithLp.toLp 2 (compB L).hi) (WithLp.toLp 2 (compB R).lo)
        let z_exact := concatLp (WithLp.toLp 2 (exactB L).hi) (WithLp.toLp 2 (exactB R).lo)
        ‖z_hat - z_exact‖ ≤ Real.sqrt (E_L ^ 2 + E_R ^ 2) ∧
          Real.sqrt (E_L ^ 2 + E_R ^ 2) ≤ E_L + E_R) := by
  have htree : ∀ u : MergeTree, u.MemSubtree root →
      boundaryStateDist (compB u) (exactB u) ≤
        treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa u := by
    intro u
    induction u with
    | leaf n hn mat => exact fun hmem ↦ hleaf n hn mat hmem
    | node L R rho ihL ihR =>
        intro hmem
        have hmemL : L.MemSubtree root := (MergeTree.MemSubtree.left .refl).trans hmem
        have hmemR : R.MemSubtree root := (MergeTree.MemSubtree.right .refl).trans hmem
        exact hnode L R rho hmem (ihL hmemL) (ihR hmemR)
  refine ⟨htree, fun L R rho hmem ↦ ?_⟩
  have hmemL : L.MemSubtree root := (MergeTree.MemSubtree.left .refl).trans hmem
  have hmemR : R.MemSubtree root := (MergeTree.MemSubtree.right .refl).trans hmem
  have hL_hi := (lo_and_hi_norm_le_of_boundaryStateDist_le (htree L hmemL)).2
  have hR_lo := (lo_and_hi_norm_le_of_boundaryStateDist_le (htree R hmemR)).1
  have hconcat := secular_vec_concat_bound
    (WithLp.toLp 2 (compB L).hi) (WithLp.toLp 2 (exactB L).hi)
    (WithLp.toLp 2 (compB R).lo) (WithLp.toLp 2 (exactB R).lo) hL_hi hR_lo
  exact ⟨hconcat.2.2.1, hconcat.2.2.2⟩

/-- Projection of `conditional_boundary_error_propagation` giving the secular-vector error bound
at any internal merge node `MergeTree.node L R rho` of `root`. -/
theorem internal_secular_vec_error_of_propagation
    (root : MergeTree)
    (exactB compB : (u : MergeTree) → BoundaryState u.size)
    (leafBound : (n : ℕ) → 0 < n → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (localMergeBound : (L R : MergeTree) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (etaD etaRho etaRound kappa : MergeTree → ℝ)
    (hleaf : ∀ (n : ℕ) (hn : 0 < n) (mat : Matrix (Fin n) (Fin n) ℝ),
      (MergeTree.leaf n hn mat).MemSubtree root →
      boundaryStateDist (compB (.leaf n hn mat)) (exactB (.leaf n hn mat)) ≤ leafBound n hn mat)
    (hnode : ∀ (L R : MergeTree) (rho : ℝ),
      (MergeTree.node L R rho).MemSubtree root →
      let E_L := treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa L
      let E_R := treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa R
      boundaryStateDist (compB L) (exactB L) ≤ E_L →
      boundaryStateDist (compB R) (exactB R) ≤ E_R →
      boundaryStateDist (compB (.node L R rho)) (exactB (.node L R rho)) ≤
        localMergeBound L R rho E_L E_R (etaD (.node L R rho)) (etaRho (.node L R rho))
          (etaRound (.node L R rho)) (kappa (.node L R rho)))
    {L R : MergeTree} {rho : ℝ} (hmem : (MergeTree.node L R rho).MemSubtree root) :
    let E_L := treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa L
    let E_R := treeErrorBound leafBound localMergeBound etaD etaRho etaRound kappa R
    let z_hat := concatLp (WithLp.toLp 2 (compB L).hi) (WithLp.toLp 2 (compB R).lo)
    let z_exact := concatLp (WithLp.toLp 2 (exactB L).hi) (WithLp.toLp 2 (exactB R).lo)
    ‖z_hat - z_exact‖ ≤ Real.sqrt (E_L ^ 2 + E_R ^ 2) ∧
      Real.sqrt (E_L ^ 2 + E_R ^ 2) ≤ E_L + E_R := by
  exact (conditional_boundary_error_propagation root exactB compB leafBound localMergeBound
    etaD etaRho etaRound kappa hleaf hnode).2 L R rho hmem

end TreePropagation

/-! ### Unconditional spectral perturbation and root values-only error decomposition -/

section SpectralPerturbationAndRoot

private theorem abs_apply_le_norm_toLp {K : ℕ} (w : Fin K → ℝ) (i : Fin K) :
    |w i| ≤ ‖WithLp.toLp 2 w‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (abs_nonneg (w i))]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun k : Fin K ↦ |w k| ^ 2) (fun k _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

/-- Unconditional entrywise Weyl perturbation bound for `secularEigenvalues`: if every entry of
`secularMatrix P_hat - secularMatrix P` is bounded in magnitude by `ε`, then
`‖secularEigenvalues P_hat - secularEigenvalues P‖₂ ≤ K √K ε`. -/
theorem norm_secularEigenvalues_sub_le_of_entry_le {K : ℕ}
    (P P_hat : SecularProblem K) {ε : ℝ}
    (hentry : ∀ i j : Fin K, |secularMatrix P_hat i j - secularMatrix P i j| ≤ ε) :
    ‖secularEigenvalues P_hat - secularEigenvalues P‖ ≤
      (K : ℝ) * Real.sqrt (K : ℝ) * ε := by
  cases K with
  | zero => simp [EuclideanSpace.norm_eq]
  | succ m =>
      have hε : 0 ≤ ε := le_trans (abs_nonneg _) (hentry 0 0)
      have hpt (i : Fin (m + 1)) :
          |(secularEigenvalues P_hat).ofLp i - (secularEigenvalues P).ofLp i| ≤
            ((m + 1 : ℕ) : ℝ) * ε := by
        rw [secularEigenvalues_ofLp, secularEigenvalues_ofLp]
        simpa [Fintype.card_fin] using Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le
          (secularMatrix_isHermitian P_hat) (secularMatrix_isHermitian P)
          (fun r c ↦ by simpa only [Real.norm_eq_abs] using hentry r c)
          (Fin.cast (Fintype.card_fin (m + 1)).symm i)
      rw [EuclideanSpace.norm_eq]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
      have hsum : ∑ i : Fin (m + 1),
          |(secularEigenvalues P_hat).ofLp i - (secularEigenvalues P).ofLp i| ^ 2 ≤
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ε) ^ 2 := by
        calc ∑ i : Fin (m + 1),
              |(secularEigenvalues P_hat).ofLp i - (secularEigenvalues P).ofLp i| ^ 2
            ≤ ∑ _ : Fin (m + 1), (((m + 1 : ℕ) : ℝ) * ε) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ sq_le_sq'
                  (by linarith [abs_nonneg ((secularEigenvalues P_hat).ofLp i -
                    (secularEigenvalues P).ofLp i), hpt i]) (hpt i)
          _ = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ε) ^ 2 := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hrhs : (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) * ε) ^ 2 =
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ε) ^ 2 := by
        calc (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) * ε) ^ 2
            = (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 * (((m + 1 : ℕ) : ℝ) * ε) ^ 2 := by ring
          _ = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ε) ^ 2 := by
                rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hrhs ▸ hsum

/-- Unconditional Lipschitz perturbation bound for `secularEigenvalues` with respect to
`secularProblemDist`. -/
theorem norm_secularEigenvalues_sub_le_dist {K : ℕ} (P P_hat : SecularProblem K) :
    ‖secularEigenvalues P_hat - secularEigenvalues P‖ ≤
      ((K : ℝ) * Real.sqrt (K : ℝ) *
        (1 + ‖WithLp.toLp 2 P_hat.vec‖ ^ 2 +
          |P.rho| * (‖WithLp.toLp 2 P_hat.vec‖ + ‖WithLp.toLp 2 P.vec‖))) *
        secularProblemDist P_hat P := by
  set d : ℝ := secularProblemDist P_hat P with hd_eq
  have hd_nonneg : 0 ≤ d := secularProblemDist_nonneg P_hat P
  have hsp : 0 ≤ ∑ k : Fin K, (P_hat.poles k - P.poles k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsv : 0 ≤ ∑ k : Fin K, (P_hat.vec k - P.vec k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpoles_le (i : Fin K) : |P_hat.poles i - P.poles i| ≤ d := by
    refine (abs_apply_le_norm_toLp (P_hat.poles - P.poles) i).trans ?_
    rw [EuclideanSpace.norm_eq, hd_eq, secularProblemDist_def]
    apply Real.sqrt_le_sqrt
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (P_hat.rho - P.rho)]
  have hvec_le (i : Fin K) : |P_hat.vec i - P.vec i| ≤ d := by
    refine (abs_apply_le_norm_toLp (P_hat.vec - P.vec) i).trans ?_
    rw [EuclideanSpace.norm_eq, hd_eq, secularProblemDist_def]
    apply Real.sqrt_le_sqrt
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (P_hat.rho - P.rho)]
  have hrho_le : |P_hat.rho - P.rho| ≤ d := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hd_eq, secularProblemDist_def]
    exact Real.sqrt_le_sqrt (by linarith)
  have hentry (i j : Fin K) :
      |secularMatrix P_hat i j - secularMatrix P i j| ≤
        (1 + ‖WithLp.toLp 2 P_hat.vec‖ ^ 2 +
          |P.rho| * (‖WithLp.toLp 2 P_hat.vec‖ + ‖WithLp.toLp 2 P.vec‖)) * d := by
    have hdiag : |(if i = j then P_hat.poles i else 0) -
        (if i = j then P.poles i else 0)| ≤ d := by
      split_ifs
      · exact hpoles_le i
      · simpa using hd_nonneg
    have hvv : |P_hat.vec i| * |P_hat.vec j| ≤ ‖WithLp.toLp 2 P_hat.vec‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul (abs_apply_le_norm_toLp _ i) (abs_apply_le_norm_toLp _ j)
        (abs_nonneg _) (norm_nonneg _)
    have ht1 : |(P_hat.rho - P.rho) * (P_hat.vec i * P_hat.vec j)| ≤
        ‖WithLp.toLp 2 P_hat.vec‖ ^ 2 * d := by
      rw [abs_mul, abs_mul, mul_comm (_ ^ 2) d]
      exact mul_le_mul hrho_le hvv (by positivity) hd_nonneg
    have ht2 : |P.rho * ((P_hat.vec i - P.vec i) * P_hat.vec j)| ≤
        |P.rho| * ‖WithLp.toLp 2 P_hat.vec‖ * d := by
      rw [abs_mul, abs_mul]
      have hdv := mul_le_mul (hvec_le i) (abs_apply_le_norm_toLp P_hat.vec j)
        (abs_nonneg _) hd_nonneg
      exact (mul_le_mul_of_nonneg_left hdv (abs_nonneg _)).trans_eq (by ring)
    have ht3 : |P.rho * (P.vec i * (P_hat.vec j - P.vec j))| ≤
        |P.rho| * ‖WithLp.toLp 2 P.vec‖ * d := by
      rw [abs_mul, abs_mul]
      have hvd := mul_le_mul (abs_apply_le_norm_toLp P.vec i) (hvec_le j)
        (abs_nonneg _) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left hvd (abs_nonneg _)).trans_eq (by ring)
    have hsplit : secularMatrix P_hat i j - secularMatrix P i j =
        ((if i = j then P_hat.poles i else 0) - (if i = j then P.poles i else 0)) +
          ((P_hat.rho - P.rho) * (P_hat.vec i * P_hat.vec j) +
            P.rho * ((P_hat.vec i - P.vec i) * P_hat.vec j) +
            P.rho * (P.vec i * (P_hat.vec j - P.vec j))) := by
      rw [secularMatrix_apply, secularMatrix_apply]; ring
    have htri4 (a b c e : ℝ) : |a + (b + c + e)| ≤ |a| + (|b| + |c| + |e|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
    rw [hsplit]
    exact (htri4 _ _ _ _).trans ((add_le_add hdiag (add_le_add (add_le_add ht1 ht2) ht3)).trans_eq
      (by ring))
  exact (norm_secularEigenvalues_sub_le_of_entry_le P P_hat hentry).trans_eq (by ring)

/-- Root values-only error decomposition on canonical `secularEigenvalues`: if
`‖secularEigenvalues P_hat - secularEigenvalues P‖₂ ≤ κ_pert * η_prob` and
`‖lam_hat - secularEigenvalues P_hat‖₂ ≤ η_solver`, then
`‖lam_hat - secularEigenvalues P‖₂ ≤ η_solver + κ_pert * η_prob`. -/
theorem root_values_only_error_decomposition {K : ℕ} (P P_hat : SecularProblem K)
    (lam_hat : EuclideanSpace ℝ (Fin K)) (η_prob κ_pert η_solver : ℝ)
    (hpert : ‖secularEigenvalues P_hat - secularEigenvalues P‖ ≤ κ_pert * η_prob)
    (hsolver : ‖lam_hat - secularEigenvalues P_hat‖ ≤ η_solver) :
    ‖lam_hat - secularEigenvalues P‖ ≤ η_solver + κ_pert * η_prob := by
  have htri : ‖lam_hat - secularEigenvalues P‖ ≤ ‖lam_hat - secularEigenvalues P_hat‖ +
      ‖secularEigenvalues P_hat - secularEigenvalues P‖ := by
    simpa only [dist_eq_norm] using
      dist_triangle lam_hat (secularEigenvalues P_hat) (secularEigenvalues P)
  exact le_trans htri (add_le_add hsolver hpert)

/-- Root values-only error decomposition combining `secularProblemDist P_hat P ≤ η_prob` with a
Lipschitz eigenvalue perturbation bound `‖secularEigenvalues P_hat - secularEigenvalues P‖₂ ≤
κ_pert * secularProblemDist P_hat P`. -/
theorem root_values_only_error_of_lipschitz {K : ℕ} (P P_hat : SecularProblem K)
    (lam_hat : EuclideanSpace ℝ (Fin K)) (η_prob κ_pert η_solver : ℝ) (hκ : 0 ≤ κ_pert)
    (hprob : secularProblemDist P_hat P ≤ η_prob)
    (hlip : ‖secularEigenvalues P_hat - secularEigenvalues P‖ ≤
      κ_pert * secularProblemDist P_hat P)
    (hsolver : ‖lam_hat - secularEigenvalues P_hat‖ ≤ η_solver) :
    ‖lam_hat - secularEigenvalues P‖ ≤ η_solver + κ_pert * η_prob := by
  exact root_values_only_error_decomposition P P_hat lam_hat η_prob κ_pert η_solver
    (le_trans hlip (mul_le_mul_of_nonneg_left hprob hκ)) hsolver

/-- Unconditional root values-only error bound instantiating `root_values_only_error_of_lipschitz`
with the Weyl perturbation factor from `norm_secularEigenvalues_sub_le_dist`. -/
theorem root_values_only_error_unconditional {K : ℕ} (P P_hat : SecularProblem K)
    (lam_hat : EuclideanSpace ℝ (Fin K)) (η_prob η_solver : ℝ)
    (hprob : secularProblemDist P_hat P ≤ η_prob)
    (hsolver : ‖lam_hat - secularEigenvalues P_hat‖ ≤ η_solver) :
    ‖lam_hat - secularEigenvalues P‖ ≤
      η_solver +
        ((K : ℝ) * Real.sqrt (K : ℝ) *
          (1 + ‖WithLp.toLp 2 P_hat.vec‖ ^ 2 +
            |P.rho| * (‖WithLp.toLp 2 P_hat.vec‖ + ‖WithLp.toLp 2 P.vec‖))) * η_prob :=
  root_values_only_error_of_lipschitz P P_hat lam_hat η_prob _ η_solver (by positivity) hprob
    (norm_secularEigenvalues_sub_le_dist P P_hat) hsolver

end SpectralPerturbationAndRoot

/-! ### Balanced-tree error recurrences and normalized accuracy metrics -/

section RecurrencesAndMetrics

/-- Loose balanced-tree error recurrence `E_0 = η₀`, `E_{h+1} = 2 E_h + μ`. -/
def looseErrorRec (η₀ μ : ℝ) : ℕ → ℝ
  | 0 => η₀
  | h + 1 => 2 * looseErrorRec η₀ μ h + μ

/-- Base-case evaluation of `looseErrorRec`. -/
@[simp, grind =] theorem looseErrorRec_zero (η₀ μ : ℝ) : looseErrorRec η₀ μ 0 = η₀ := by rfl

/-- Step equation for `looseErrorRec`. -/
@[simp, grind =] theorem looseErrorRec_succ (η₀ μ : ℝ) (h : ℕ) :
    looseErrorRec η₀ μ (h + 1) = 2 * looseErrorRec η₀ μ h + μ := by rfl

/-- Closed-form solution `E_h = 2^h η₀ + (2^h - 1) μ` for the loose tree recurrence. -/
theorem looseErrorRec_eq (η₀ μ : ℝ) (h : ℕ) :
    looseErrorRec η₀ μ h = 2 ^ h * η₀ + (2 ^ h - 1) * μ := by
  induction h with
  | zero => simp
  | succ k ih =>
      rw [looseErrorRec_succ, ih, pow_succ']
      ring

/-- Sharp balanced-tree error recurrence `U_0 = η₀`, `U_{h+1} = √2 U_h + μ`. -/
noncomputable def sharpErrorRec (η₀ μ : ℝ) : ℕ → ℝ
  | 0 => η₀
  | h + 1 => Real.sqrt 2 * sharpErrorRec η₀ μ h + μ

/-- Base-case evaluation of `sharpErrorRec`. -/
@[simp, grind =] theorem sharpErrorRec_zero (η₀ μ : ℝ) : sharpErrorRec η₀ μ 0 = η₀ := by rfl

/-- Step equation for `sharpErrorRec`. -/
@[simp, grind =] theorem sharpErrorRec_succ (η₀ μ : ℝ) (h : ℕ) :
    sharpErrorRec η₀ μ (h + 1) = Real.sqrt 2 * sharpErrorRec η₀ μ h + μ := by rfl

/-- Closed-form solution `U_h = (√2)^h η₀ + ((√2)^h - 1) / (√2 - 1) · μ` for the sharp
concatenation tree recurrence. -/
theorem sharpErrorRec_eq (η₀ μ : ℝ) (h : ℕ) :
    sharpErrorRec η₀ μ h =
      (Real.sqrt 2) ^ h * η₀ + ((Real.sqrt 2) ^ h - 1) / (Real.sqrt 2 - 1) * μ := by
  have hne : Real.sqrt 2 - 1 ≠ 0 := by
    have hlt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  induction h with
  | zero => simp
  | succ k ih =>
      rw [sharpErrorRec_succ, ih, pow_succ']
      field_simp
      ring

/-- Comparison `U_h ≤ E_h` between the sharp concatenation recurrence and the loose recurrence
whenever `0 ≤ η₀` and `0 ≤ μ`. -/
theorem sharpErrorRec_le_looseErrorRec {η₀ μ : ℝ} (hη : 0 ≤ η₀) (hμ : 0 ≤ μ) (h : ℕ) :
    sharpErrorRec η₀ μ h ≤ looseErrorRec η₀ μ h := by
  induction h with
  | zero => simp
  | succ k ih =>
      rw [sharpErrorRec_succ, looseErrorRec_succ]
      have hsqrt_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hU_nonneg : 0 ≤ sharpErrorRec η₀ μ k := by
        clear ih
        induction k with
        | zero => exact hη
        | succ m ihm => rw [sharpErrorRec_succ]; positivity
      nlinarith

/-- Normalized forward eigenvalue accuracy metric
`e_fwd = ‖λ_hat - λ_ref‖_∞ / max(1, ‖λ_ref‖_∞)`. -/
noncomputable def fwdRelErr {n : ℕ} (lam_hat lam_ref : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp ⊤ (lam_hat - lam_ref)‖ / max 1 ‖WithLp.toLp ⊤ lam_ref‖

/-- Definitional expansion of `fwdRelErr`. -/
theorem fwdRelErr_def {n : ℕ} (lam_hat lam_ref : Fin n → ℝ) :
    fwdRelErr lam_hat lam_ref =
      ‖WithLp.toLp ⊤ (lam_hat - lam_ref)‖ / max 1 ‖WithLp.toLp ⊤ lam_ref‖ := by rfl

/-- Normalized backward eigenvalue accuracy metric
`e_bwd = ‖λ_hat - λ_ref‖_∞ / max(1, ‖T‖_∞)` scaled by the `ℓ^∞` operator norm of `T`. -/
noncomputable def bwdRelErr {n : ℕ} (lam_hat lam_ref : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖WithLp.toLp ⊤ (lam_hat - lam_ref)‖ / max 1 (open scoped Matrix.Norms.Operator in ‖T‖)

/-- Definitional expansion of `bwdRelErr`. -/
theorem bwdRelErr_def {n : ℕ} (lam_hat lam_ref : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    bwdRelErr lam_hat lam_ref T =
      ‖WithLp.toLp ⊤ (lam_hat - lam_ref)‖ / max 1 (open scoped Matrix.Norms.Operator in ‖T‖) := by
  rfl

/-- Nonnegativity of `fwdRelErr`. -/
theorem fwdRelErr_nonneg {n : ℕ} (lam_hat lam_ref : Fin n → ℝ) :
    0 ≤ fwdRelErr lam_hat lam_ref := by
  rw [fwdRelErr_def]
  exact div_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))

/-- Nonnegativity of `bwdRelErr`. -/
theorem bwdRelErr_nonneg {n : ℕ} (lam_hat lam_ref : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ bwdRelErr lam_hat lam_ref T := by
  rw [bwdRelErr_def]
  exact div_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))

/-- Comparison `e_bwd ≤ e_fwd` whenever `‖λ_ref‖_∞ ≤ ‖T‖_∞`. -/
theorem bwdRelErr_le_fwdRelErr {n : ℕ} (lam_hat lam_ref : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ)
    (hle : ‖WithLp.toLp ⊤ lam_ref‖ ≤ (open scoped Matrix.Norms.Operator in ‖T‖)) :
    bwdRelErr lam_hat lam_ref T ≤ fwdRelErr lam_hat lam_ref := by
  rw [bwdRelErr_def, fwdRelErr_def]
  have hden : 0 < max 1 ‖WithLp.toLp ⊤ lam_ref‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact div_le_div_of_nonneg_left (norm_nonneg _) hden (max_le_max_left 1 hle)

/-- Unconditional comparison `e_bwd ≤ e_fwd` for any real symmetric (`IsHermitian`) matrix `T`
against its reference eigenvalue vector `hT.eigenvalues`. -/
theorem bwdRelErr_le_fwdRelErr_of_hermitian {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : T.IsHermitian) (lam_hat : Fin n → ℝ) :
    bwdRelErr lam_hat hT.eigenvalues T ≤ fwdRelErr lam_hat hT.eigenvalues := by
  apply bwdRelErr_le_fwdRelErr
  open scoped Matrix.Norms.Operator in
  cases n with
  | zero => simp [PiLp.norm_eq_ciSup]
  | succ m =>
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun k ↦ ?_
      let v : Fin (m + 1) → ℝ := ⇑(hT.eigenvectorBasis k)
      have hv_ne : v ≠ 0 := by
        intro hv0
        have heq0 : hT.eigenvectorBasis k = 0 := by ext i; exact congr_fun hv0 i
        have hnorm1 : ‖hT.eigenvectorBasis k‖ = 1 := hT.eigenvectorBasis.orthonormal.1 k
        rw [heq0, norm_zero] at hnorm1
        norm_num at hnorm1
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hmul : T.mulVec v = hT.eigenvalues k • v := hT.mulVec_eigenvectorBasis k
      have hop : ‖T.mulVec v‖ ≤ ‖T‖ * ‖v‖ := Matrix.linfty_opNorm_mulVec T v
      rw [hmul, norm_smul, Real.norm_eq_abs] at hop
      simpa [Real.norm_eq_abs] using le_of_mul_le_mul_right hop hv_pos

end RecurrencesAndMetrics

end Papers.arxiv_2605_26599
