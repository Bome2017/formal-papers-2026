module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bethan Evans, Benjamin Etheridge, Stephen Roberts, and Jared Tanner, "Model Merging by
Output-Space Projection", arXiv:2605.29101 (v1), https://arxiv.org/abs/2605.29101. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import TauCeti.Analysis.InnerProductSpace.KyFan
public import Papers.arxiv_2605_29101.DiagonalQP

/-!
# Output-Space Projection Error, Ky–Fan Subspace Optimality, and Basis Gap

Formalizes Section 4 (`general_basis.tex`, lines 1–83) and Appendix B.1 (`proofs.tex`, lines 1–45)
of Evans, Etheridge, Roberts, and Tanner (*Model Merging by Output-Space Projection*,
`arXiv:2605.29101v1`):

1. **Residual energy matrix (`residualEnergyMatrix`)**:
   $S = \sum_{j \in \mathcal{K}} b_j b_j^\top \in \mathbb{R}^{c \times c}$ for calibration
   residuals $b_j = h(x_j; \theta) - y_j$, with symmetry, positive semidefiniteness, and total
   energy identity $\mathrm{tr}(S) = \sum_{j \in \mathcal{K}} \|b_j\|^2$.
2. **Projection loss and captured energy (`relaxedProjectionLoss`)**:
   for any output subspace $\mathcal{S} \subseteq \mathbb{R}^c$ with orthogonal projector
   $P_{\mathcal{S}}$, optimal per-sample correction $-P_{\mathcal{S}} b_j$, trace identity
   $\sum_{j \in \mathcal{K}} \|P_{\mathcal{S}} b_j\|^2 = \mathrm{tr}(S P_{\mathcal{S}})$,
   relaxed minimal loss $\mathcal{J}_{\mathcal{S}} = \sum_{j \in \mathcal{K}} \|b_j\|^2 -
   \mathrm{tr}(S P_{\mathcal{S}})$, normalized energy-fraction diagnostic
   $\mathcal{J}_{\mathcal{S}} / \mathrm{tr}(S) = 1 -
   \mathrm{tr}(S P_{\mathcal{S}}) / \mathrm{tr}(S)$, and lower bound / attainment
   characterization for shared-coefficient merging $\mathcal{J}(\mathbf{d})$.
3. **Ky–Fan optimal $p$-dimensional subspace (`topEigenSubspace`)**:
   equivalence between minimizing $\mathcal{J}_{\mathcal{S}}$ and maximizing
   $\mathrm{tr}(S P_{\mathcal{S}})$, Ky–Fan upper bound
   $\mathrm{tr}(S P_{\mathcal{S}}) \le \sum_{i < p} \lambda_i(S)$ for any subspace of
   dimension at most $p$, attainment by the span of the top-$p$ eigenvectors of $S$, pointwise
   model subspace $\mathcal{S}_{\mathrm{model}} = \mathrm{span}\{L q_0, \dots, L q_{p-1}\}$,
   excess-loss gap $\mathcal{J}_{\mathcal{S}_{\mathrm{model}}} -
   \mathcal{J}_{\mathcal{S}_{\mathrm{opt}}} = \mathrm{tr}(S (P_{\mathrm{opt}} -
   P_{\mathrm{model}})) \ge 0$, and diagonal-masking optimality criteria (including diagonal $S$
   with $L = I$).

## Main declarations

- `Papers.arxiv_2605_29101.ModelMerging.residualEnergyMatrix`,
  `Papers.arxiv_2605_29101.ModelMerging.relaxedProjectionLoss`,
  `Papers.arxiv_2605_29101.ModelMerging.topEigenSubspace`,
  `Papers.arxiv_2605_29101.ModelMerging.modelOutputSubspace`,
  `Papers.arxiv_2605_29101.ModelMerging.coordSubspace`.
- `Papers.arxiv_2605_29101.ModelMerging.posSemidef_residualEnergyMatrix`,
  `Papers.arxiv_2605_29101.ModelMerging.trace_residualEnergyMatrix`,
  `Papers.arxiv_2605_29101.ModelMerging.sum_sq_norm_starProjection_eq_trace`,
  `Papers.arxiv_2605_29101.ModelMerging.isLeast_relaxedProjectionLoss`,
  `Papers.arxiv_2605_29101.ModelMerging.relaxedProjectionLoss_eq_sum_norm_sq_sub_trace`,
  `Papers.arxiv_2605_29101.ModelMerging.relaxedProjectionLoss_div_trace_eq_one_sub`,
  `Papers.arxiv_2605_29101.ModelMerging.relaxedProjectionLoss_le_diagLoss`,
  `Papers.arxiv_2605_29101.ModelMerging.diagLoss_eq_relaxedProjectionLoss_iff`.
- `ModelMerging.trace_residualEnergyMatrix_mul_starProjectionMatrix_le_sum_eigenvalues`,
  `Papers.arxiv_2605_29101.ModelMerging.isGreatest_trace_subspace_finrank`,
  `Papers.arxiv_2605_29101.ModelMerging.isLeast_relaxedProjectionLoss_subspace_finrank`,
  `Papers.arxiv_2605_29101.ModelMerging.relaxedProjectionLoss_sub_eq_trace_mul_sub`,
  `Papers.arxiv_2605_29101.ModelMerging.zero_le_relaxedProjectionLoss_sub_topEigenSubspace`,
  `Papers.arxiv_2605_29101.ModelMerging.diagonal_matrix_top_coords_optimal`.

## Source correspondence

- `general_basis.tex`, Section 4 (lines 1–83) and `proofs.tex`, Appendix B.1 (lines 1–45):
  Theorem 4.1, Equations (9)–(11), and Corollary 4.2. See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2605_29101.ModelMerging

section ResidualEnergy

variable {n c : ℕ}

/-- Residual energy / second-moment matrix `S = ∑ j, b_j b_jᵀ ∈ ℝ^{c × c}` of calibration
residuals `b : Fin n → EuclideanSpace ℝ (Fin c)`. -/
def residualEnergyMatrix (b : Fin n → EuclideanSpace ℝ (Fin c)) : Matrix (Fin c) (Fin c) ℝ :=
  ∑ j : Fin n, Matrix.vecMulVec (b j).ofLp (b j).ofLp

theorem residualEnergyMatrix_def (b : Fin n → EuclideanSpace ℝ (Fin c)) :
    residualEnergyMatrix b = ∑ j : Fin n, Matrix.vecMulVec (b j).ofLp (b j).ofLp := rfl

@[simp, grind =]
theorem residualEnergyMatrix_apply (b : Fin n → EuclideanSpace ℝ (Fin c)) (u v : Fin c) :
    residualEnergyMatrix b u v = ∑ j : Fin n, (b j).ofLp u * (b j).ofLp v := by
  rw [residualEnergyMatrix_def, Matrix.sum_apply]
  rfl

/-- Symmetry of the residual energy matrix: `Sᵀ = S`. -/
theorem isSymm_residualEnergyMatrix (b : Fin n → EuclideanSpace ℝ (Fin c)) :
    (residualEnergyMatrix b).IsSymm := by
  ext u v
  simp [mul_comm]

/-- Hermitian symmetry of the real residual energy matrix `S`. -/
theorem isHermitian_residualEnergyMatrix (b : Fin n → EuclideanSpace ℝ (Fin c)) :
    (residualEnergyMatrix b).IsHermitian :=
  isSymm_residualEnergyMatrix b

/-- Positive semidefiniteness of the residual energy matrix: `S succeq 0`. -/
theorem posSemidef_residualEnergyMatrix (b : Fin n → EuclideanSpace ℝ (Fin c)) :
    (residualEnergyMatrix b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_residualEnergyMatrix b, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, residualEnergyMatrix_apply,
    Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin c)))
    (t := (Finset.univ : Finset (Fin n)))]
  have hterm : ∀ j : Fin n,
      (∑ u : Fin c, ∑ v : Fin c, x u * ((b j).ofLp u * (b j).ofLp v * x v)) =
        (∑ u : Fin c, x u * (b j).ofLp u) ^ 2 := fun j ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  simp_rw [hterm]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Trace of the residual energy matrix equals total squared residual norm:
`tr(S) = ∑ j, ‖b_j‖²`. -/
theorem trace_residualEnergyMatrix (b : Fin n → EuclideanSpace ℝ (Fin c)) :
    (residualEnergyMatrix b).trace = ∑ j : Fin n, ‖b j‖ ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, residualEnergyMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Linear action of `residualEnergyMatrix b`: `S v = ∑ j, ⟪b_j, v⟫ • b_j`. -/
theorem toEuclideanLin_residualEnergyMatrix_eq_sum (b : Fin n → EuclideanSpace ℝ (Fin c))
    (v : EuclideanSpace ℝ (Fin c)) :
    (residualEnergyMatrix b).toEuclideanLin v = ∑ j : Fin n, ⟪b j, v⟫_ℝ • b j := by
  apply WithLp.ofLp_injective 2
  ext u
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, residualEnergyMatrix_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end ResidualEnergy

section ProjectionTheorem

noncomputable def _root_.Submodule.starProjectionMatrix
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) : Matrix ι ι 𝕜 :=
  Matrix.toEuclideanLin.symm W.starProjection.toLinearMap

private lemma _root_.Submodule.starProjectionMatrix_mulVec
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) (v : ι → 𝕜) :
    W.starProjectionMatrix *ᵥ v = (W.starProjection (WithLp.toLp 2 v)).ofLp := by
  have h : Matrix.toEuclideanLin W.starProjectionMatrix (WithLp.toLp 2 v) =
      W.starProjection (WithLp.toLp 2 v) := by
    change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm W.starProjection.toLinearMap) _ = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp h

private lemma _root_.Submodule.isHermitian_starProjectionMatrix
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    W.starProjectionMatrix.IsHermitian := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  refine LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  have hproj : ∀ z, Matrix.toEuclideanLin W.starProjectionMatrix z = W.starProjection z :=
    fun z ↦ by
      change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm W.starProjection.toLinearMap) z = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
  rw [hproj y, hproj x]
  have hy_orth : ⟪W.starProjection x, y - W.starProjection y⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal W (y - W.starProjection y)).mp
      (W.sub_starProjection_mem_orthogonal y) (W.starProjection x)
      (W.starProjection_apply_mem x)
  have hx_orth : ⟪W.starProjection y, x - W.starProjection x⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal W (x - W.starProjection x)).mp
      (W.sub_starProjection_mem_orthogonal x) (W.starProjection y)
      (W.starProjection_apply_mem y)
  have h1 : ⟪W.starProjection y, x⟫_𝕜 = ⟪W.starProjection y, W.starProjection x⟫_𝕜 := by
    have hx : x = W.starProjection x + (x - W.starProjection x) := by abel
    conv_lhs => rw [hx]
    rw [inner_add_right, hx_orth, add_zero]
  have h2 : ⟪y, W.starProjection x⟫_𝕜 = ⟪W.starProjection y, W.starProjection x⟫_𝕜 := by
    have hy : y = W.starProjection y + (y - W.starProjection y) := by abel
    conv_lhs => rw [hy]
    rw [inner_add_left, inner_eq_zero_symm.mpr hy_orth, add_zero]
  exact h1.trans h2.symm

variable {n c : ℕ}

/-- Pythagorean decomposition for any vector `b` and subspace correction `u ∈ S`:
`‖b + u‖² = ‖b - P_S b‖² + ‖P_S b + u‖²`. -/
theorem norm_sq_add_of_mem (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    (b : EuclideanSpace ℝ (Fin c)) {u : EuclideanSpace ℝ (Fin c)} (hu : u ∈ S_sub) :
    ‖b + u‖ ^ 2 =
      ‖b - S_sub.starProjection b‖ ^ 2 + ‖S_sub.starProjection b + u‖ ^ 2 := by
  have hsplit : b + u = (b - S_sub.starProjection b) + (S_sub.starProjection b + u) := by abel
  have horth : ⟪b - S_sub.starProjection b, S_sub.starProjection b + u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S_sub (b - S_sub.starProjection b)).mp
      (Submodule.sub_starProjection_mem_orthogonal b)
      (S_sub.starProjection b + u) (S_sub.add_mem (S_sub.starProjection_apply_mem b) hu)
  rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]

/-- Pointwise optimality of `-P_S b` inside `S`: `‖b - P_S b‖² ≤ ‖b + u‖²` for all `u ∈ S`. -/
theorem sq_norm_sub_starProjection_le (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    (b : EuclideanSpace ℝ (Fin c)) {u : EuclideanSpace ℝ (Fin c)} (hu : u ∈ S_sub) :
    ‖b - S_sub.starProjection b‖ ^ 2 ≤ ‖b + u‖ ^ 2 := by
  rw [norm_sq_add_of_mem S_sub b hu]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Uniqueness of the optimal pointwise correction `-P_S b` inside `S`. -/
theorem sq_norm_add_eq_sq_norm_sub_starProjection_iff
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    (b : EuclideanSpace ℝ (Fin c)) {u : EuclideanSpace ℝ (Fin c)} (hu : u ∈ S_sub) :
    ‖b + u‖ ^ 2 = ‖b - S_sub.starProjection b‖ ^ 2 ↔ u = -S_sub.starProjection b := by
  rw [norm_sq_add_of_mem S_sub b hu]
  constructor
  · intro heq
    have hzero : ‖S_sub.starProjection b + u‖ = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖S_sub.starProjection b + u‖])
    exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp hzero)
  · rintro rfl
    simp

/-- Captured-energy trace identity:
`∑ j, ‖P_S b_j‖² = tr(S * P_S)`. -/
theorem sum_sq_norm_starProjection_eq_trace (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c))) :
    ∑ j : Fin n, ‖S_sub.starProjection (b j)‖ ^ 2 =
      (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace := by
  have hterm : ∀ j : Fin n, ‖S_sub.starProjection (b j)‖ ^ 2 =
      ⟪b j, S_sub.starProjection (b j)⟫_ℝ := fun j ↦ by
    rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (S_sub.starProjection_apply_mem (b j))]
  simp_rw [hterm]
  have hinner : ∀ j : Fin n, ⟪b j, S_sub.starProjection (b j)⟫_ℝ =
      ∑ u : Fin c, ∑ v : Fin c, (b j).ofLp u * (b j).ofLp v * S_sub.starProjectionMatrix u v := by
    intro j
    have hmulVec : (S_sub.starProjection (b j)).ofLp = S_sub.starProjectionMatrix *ᵥ (b j).ofLp :=
      (Submodule.starProjectionMatrix_mulVec S_sub (b j).ofLp).symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hmulVec]
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  simp_rw [hinner]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, residualEnergyMatrix_apply]
  have hsym : ∀ u v : Fin c, S_sub.starProjectionMatrix v u = S_sub.starProjectionMatrix u v := by
    intro u v
    have hh := (Submodule.isHermitian_starProjectionMatrix S_sub).apply v u
    simpa only [star_trivial] using hh.symm
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin c)))
    (t := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hsym v u]

/-- Relaxed subspace projection loss `J_S = ∑ j, ‖(I - P_S) b_j‖²`. -/
noncomputable def relaxedProjectionLoss (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c))) : ℝ :=
  ∑ j : Fin n, ‖b j - S_sub.starProjection (b j)‖ ^ 2

theorem relaxedProjectionLoss_def (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c))) :
    relaxedProjectionLoss b S_sub = ∑ j : Fin n, ‖b j - S_sub.starProjection (b j)‖ ^ 2 := rfl

/-- Attained global optimality of `relaxedProjectionLoss b S_sub` over all per-sample corrections
`u : Fin n → S_sub`. -/
theorem isLeast_relaxedProjectionLoss (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c))) :
    IsLeast
      {val : ℝ | ∃ u : Fin n → EuclideanSpace ℝ (Fin c),
        (∀ j, u j ∈ S_sub) ∧ val = ∑ j : Fin n, ‖b j + u j‖ ^ 2}
      (relaxedProjectionLoss b S_sub) := by
  refine ⟨⟨fun j ↦ -S_sub.starProjection (b j),
    fun j ↦ S_sub.neg_mem (S_sub.starProjection_apply_mem (b j)), ?_⟩, ?_⟩
  · simp [relaxedProjectionLoss_def, sub_eq_add_neg]
  · rintro _ ⟨u, hu, rfl⟩
    exact Finset.sum_le_sum fun j _ ↦ sq_norm_sub_starProjection_le S_sub (b j) (hu j)

/-- Trace formula for `relaxedProjectionLoss` (Theorem 4.1 / Equation (9)):
`J_S = ∑ j, ‖b_j‖² - tr(S * P_S)`. -/
theorem relaxedProjectionLoss_eq_sum_norm_sq_sub_trace (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c))) :
    relaxedProjectionLoss b S_sub =
      (∑ j : Fin n, ‖b j‖ ^ 2) - (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace := by
  have hpyth : ∀ j : Fin n,
      ‖b j - S_sub.starProjection (b j)‖ ^ 2 =
        ‖b j‖ ^ 2 - ‖S_sub.starProjection (b j)‖ ^ 2 := fun j ↦ by
    have h0 := norm_sq_add_of_mem S_sub (b j) (S_sub.zero_mem)
    rw [add_zero, add_zero] at h0
    linarith
  rw [relaxedProjectionLoss_def]
  simp_rw [hpyth, Finset.sum_sub_distrib, sum_sq_norm_starProjection_eq_trace]

/-- Trace form `J_S = tr(S) - tr(S * P_S)`. -/
theorem relaxedProjectionLoss_eq_trace_sub_trace (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c))) :
    relaxedProjectionLoss b S_sub =
      (residualEnergyMatrix b).trace -
        (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace := by
  rw [relaxedProjectionLoss_eq_sum_norm_sq_sub_trace, trace_residualEnergyMatrix]

/-- Complementary projector form `J_S = tr(S * (1 - P_S))`. -/
theorem relaxedProjectionLoss_eq_trace_mul_one_sub (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c))) :
    relaxedProjectionLoss b S_sub =
      (residualEnergyMatrix b * (1 - S_sub.starProjectionMatrix)).trace := by
  rw [relaxedProjectionLoss_eq_trace_sub_trace, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]

/-- Normalized residual energy diagnostic (Equation (6)):
`J_S / tr(S) = 1 - tr(S * P_S) / tr(S)` whenever `tr(S) ≠ 0`. -/
theorem relaxedProjectionLoss_div_trace_eq_one_sub (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    (htr : (residualEnergyMatrix b).trace ≠ 0) :
    relaxedProjectionLoss b S_sub / (residualEnergyMatrix b).trace =
      1 - (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace /
        (residualEnergyMatrix b).trace := by
  rw [relaxedProjectionLoss_eq_trace_sub_trace, sub_div, div_self htr]

/-- Shared-coefficient lower bound: for any coefficient vector `d` whose induced outputs
`(A j) d` lie in `S_sub` for every sample `j`, `J_S ≤ diagLoss A b d`. -/
theorem relaxedProjectionLoss_le_diagLoss {K : ℕ}
    (A : Fin n → Matrix (Fin c) (Fin K) ℝ) (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    (d : EuclideanSpace ℝ (Fin K)) (hd : ∀ j, (A j).toEuclideanLin d ∈ S_sub) :
    relaxedProjectionLoss b S_sub ≤ diagLoss A b d := by
  refine (isLeast_relaxedProjectionLoss b S_sub).2 ⟨fun j ↦ (A j).toEuclideanLin d, hd, ?_⟩
  simp only [diagLoss_def, add_comm]

/-- Exact attainment condition for shared-coefficient merging: when `(A j) d ∈ S_sub` for all `j`,
`diagLoss A b d = J_S` if and only if `(A j) d = -P_S b_j` simultaneously for every `j`. -/
theorem diagLoss_eq_relaxedProjectionLoss_iff {K : ℕ}
    (A : Fin n → Matrix (Fin c) (Fin K) ℝ) (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    (d : EuclideanSpace ℝ (Fin K)) (hd : ∀ j, (A j).toEuclideanLin d ∈ S_sub) :
    diagLoss A b d = relaxedProjectionLoss b S_sub ↔
      ∀ j, (A j).toEuclideanLin d = -S_sub.starProjection (b j) := by
  constructor
  · intro heq j
    have hle : ∀ i ∈ Finset.univ,
        ‖b i - S_sub.starProjection (b i)‖ ^ 2 ≤ ‖b i + (A i).toEuclideanLin d‖ ^ 2 :=
      fun i _ ↦ sq_norm_sub_starProjection_le S_sub (b i) (hd i)
    have hsum_eq : ∑ i : Fin n, ‖b i + (A i).toEuclideanLin d‖ ^ 2 =
        ∑ i : Fin n, ‖b i - S_sub.starProjection (b i)‖ ^ 2 := by
      simpa [diagLoss_def, relaxedProjectionLoss_def, add_comm] using heq
    have hj_eq : ‖b j + (A j).toEuclideanLin d‖ ^ 2 = ‖b j - S_sub.starProjection (b j)‖ ^ 2 :=
      ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm j (Finset.mem_univ j)).symm
    exact (sq_norm_add_eq_sq_norm_sub_starProjection_iff S_sub (b j) (hd j)).mp hj_eq
  · intro hopt
    rw [diagLoss_def, relaxedProjectionLoss_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hopt j, add_comm, ← sub_eq_add_neg, norm_sub_rev]

end ProjectionTheorem

section KyFanOptimality

lemma isSymmetric_toEuclideanLin_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.toEuclideanLin.IsSymmetric := by
  intro x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA]

variable {n c : ℕ}

/-- Minimizing `relaxedProjectionLoss b S_sub` over subspaces `S_sub` is equivalent to
maximizing `tr(S * P_{S_sub})`. -/
theorem relaxedProjectionLoss_le_iff_trace_le (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin c))) :
    relaxedProjectionLoss b S₁ ≤ relaxedProjectionLoss b S₂ ↔
      (residualEnergyMatrix b * S₂.starProjectionMatrix).trace ≤
        (residualEnergyMatrix b * S₁.starProjectionMatrix).trace := by
  rw [relaxedProjectionLoss_eq_sum_norm_sq_sub_trace,
    relaxedProjectionLoss_eq_sum_norm_sq_sub_trace]
  constructor <;> intro h <;> linarith

/-- Orthonormal basis expansion of captured energy: for any orthonormal basis `w : Fin p → S_sub`,
`tr(S * P_{S_sub}) = ∑ i, ⟪w i, S (w i)⟫`. -/
theorem trace_residualEnergyMatrix_mul_starProjectionMatrix_eq_sum_inner
    (b : Fin n → EuclideanSpace ℝ (Fin c)) (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    {p : ℕ} (w : OrthonormalBasis (Fin p) ℝ S_sub) :
    (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace =
      ∑ i : Fin p, ⟪(w i : EuclideanSpace ℝ (Fin c)),
        (residualEnergyMatrix b).toEuclideanLin (w i)⟫_ℝ := by
  rw [← sum_sq_norm_starProjection_eq_trace]
  have hproj : ∀ j : Fin n, ‖S_sub.starProjection (b j)‖ ^ 2 =
      ∑ i : Fin p, ⟪(w i : EuclideanSpace ℝ (Fin c)), b j⟫_ℝ ^ 2 := fun j ↦ by
    have hnorm : ‖S_sub.starProjection (b j)‖ ^ 2 =
        ‖(⟨S_sub.starProjection (b j),
          S_sub.starProjection_apply_mem (b j)⟩ : S_sub)‖ ^ 2 := rfl
    have hpars := (w.sum_sq_norm_inner_right
      (⟨S_sub.starProjection (b j), S_sub.starProjection_apply_mem (b j)⟩ : S_sub)).symm
    simp_rw [Real.norm_eq_abs, sq_abs] at hpars
    rw [hnorm, hpars]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub :
        ⟪w i, (⟨S_sub.starProjection (b j),
          S_sub.starProjection_apply_mem (b j)⟩ : S_sub)⟫_ℝ =
          ⟪(w i : EuclideanSpace ℝ (Fin c)), S_sub.starProjection (b j)⟫_ℝ := rfl
    rw [hsub, ← S_sub.inner_starProjection_left_eq_right,
      S_sub.starProjection_eq_self_iff.mpr (w i).2, real_inner_comm]
  simp_rw [hproj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_residualEnergyMatrix_eq_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm (b j) (w i), sq]

/-- Ky–Fan upper bound on captured energy (Corollary 4.2): for any subspace `S_sub` of
dimension `≤ p`, `tr(S * P_{S_sub}) ≤ ∑_{j < p} λ_j(S)`. -/
theorem trace_residualEnergyMatrix_mul_starProjectionMatrix_le_sum_eigenvalues
    (b : Fin n → EuclideanSpace ℝ (Fin c)) (S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    {p : ℕ} (hdim : Module.finrank ℝ S_sub ≤ p) :
    let hT : (residualEnergyMatrix b).toEuclideanLin.IsSymmetric :=
      isSymmetric_toEuclideanLin_of_isSymm (isSymm_residualEnergyMatrix b)
    (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ (j : ℕ) < p),
        hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c)) j := by
  intro hT
  set m := Module.finrank ℝ S_sub
  let w : OrthonormalBasis (Fin m) ℝ S_sub := stdOrthonormalBasis ℝ S_sub
  rw [trace_residualEnergyMatrix_mul_starProjectionMatrix_eq_sum_inner b S_sub w]
  let wEmb : Fin m → EuclideanSpace ℝ (Fin c) := fun i ↦ (w i : EuclideanSpace ℝ (Fin c))
  have hwEmb : Orthonormal ℝ wEmb := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp w.orthonormal i j
  have hky := hT.sum_re_inner_apply_self_le_sum_eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c)) hwEmb
  simp only [RCLike.re_to_real, Fintype.card_fin] at hky
  have hky' : (∑ i : Fin m, ⟪(w i : EuclideanSpace ℝ (Fin c)),
      (residualEnergyMatrix b).toEuclideanLin (w i)⟫_ℝ) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ (j : ℕ) < m),
        hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c)) j := by
    simpa only [wEmb, real_inner_comm] using hky
  refine hky'.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_lt_of_le hj hdim
  · intro j _ _
    let u := hT.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c)) j
    have hu_norm : ⟪(u : EuclideanSpace ℝ (Fin c)), u⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq,
        ((hT.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c))).orthonormal.1 j),
        one_pow]
    have heig_eq : hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c)) j =
        ⟪(u : EuclideanSpace ℝ (Fin c)), (residualEnergyMatrix b).toEuclideanLin u⟫_ℝ := by
      rw [hT.apply_eigenvectorBasis, real_inner_smul_right, hu_norm, mul_one]
      simp
    rw [heig_eq, toEuclideanLin_residualEnergyMatrix_eq_sum, inner_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [real_inner_smul_right, real_inner_comm (b k) u, ← sq]
    exact sq_nonneg _

/-- Orthonormal eigenbasis of the symmetric residual energy matrix `S = residualEnergyMatrix b`. -/
noncomputable def resEigenBasis (b : Fin n → EuclideanSpace ℝ (Fin c)) :
    OrthonormalBasis (Fin c) ℝ (EuclideanSpace ℝ (Fin c)) :=
  (isSymmetric_toEuclideanLin_of_isSymm
    (isSymm_residualEnergyMatrix b)).eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c))

private lemma resEigenBasis_eq (b : Fin n → EuclideanSpace ℝ (Fin c))
    (hT : (residualEnergyMatrix b).toEuclideanLin.IsSymmetric) :
    resEigenBasis b = hT.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c)) :=
  rfl

/-- Top-`p` eigenspace of the residual energy matrix `S = residualEnergyMatrix b` for `p ≤ c`. -/
noncomputable def topEigenSubspace (b : Fin n → EuclideanSpace ℝ (Fin c))
    {p : ℕ} (hp : p ≤ c) : Submodule ℝ (EuclideanSpace ℝ (Fin c)) :=
  Submodule.span ℝ (Set.range fun i : Fin p ↦
    (resEigenBasis b (Fin.castLE hp i) : EuclideanSpace ℝ (Fin c)))

/-- Dimension of `topEigenSubspace b hp` is `p`. -/
theorem finrank_topEigenSubspace (b : Fin n → EuclideanSpace ℝ (Fin c))
    {p : ℕ} (hp : p ≤ c) :
    Module.finrank ℝ (topEigenSubspace b hp) = p := by
  have hu : Orthonormal ℝ
      (fun i : Fin p ↦ (resEigenBasis b (Fin.castLE hp i) : EuclideanSpace ℝ (Fin c))) :=
    (resEigenBasis b).orthonormal.comp _ (Fin.castLE_injective hp)
  rw [topEigenSubspace, finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]

private lemma starProjection_span_orthonormal {c p : ℕ}
    (v : Fin p → EuclideanSpace ℝ (Fin c)) (hv : Orthonormal ℝ v)
    (x : EuclideanSpace ℝ (Fin c)) :
    (Submodule.span ℝ (Set.range v)).starProjection x = ∑ i : Fin p, ⟪v i, x⟫_ℝ • v i := by
  set S_sub := Submodule.span ℝ (Set.range v)
  set y : EuclideanSpace ℝ (Fin c) := ∑ i : Fin p, ⟪v i, x⟫_ℝ • v i
  have hy_mem : y ∈ S_sub :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hxy_orth : x - y ∈ S_subᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨k, rfl⟩
      rw [inner_sub_right, inner_sum]
      have hkron : ∑ i : Fin p, ⟪v k, ⟪v i, x⟫_ℝ • v i⟫_ℝ = ⟪v k, x⟫_ℝ := by
        simp_rw [inner_smul_right, orthonormal_iff_ite.mp hv k]
        simp
      rw [hkron, sub_self]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul a _ _ ih => rw [inner_smul_left, ih, mul_zero]
  have hdiff_mem : S_sub.starProjection x - y ∈ S_sub :=
    S_sub.sub_mem (S_sub.starProjection_apply_mem x) hy_mem
  have hdiff_orth : S_sub.starProjection x - y ∈ S_subᗮ := by
    have hsplit : S_sub.starProjection x - y = (x - y) - (x - S_sub.starProjection x) := by abel
    exact hsplit ▸ S_subᗮ.sub_mem hxy_orth (S_sub.sub_starProjection_mem_orthogonal x)
  have hzero : S_sub.starProjection x - y = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hdiff_orth _ hdiff_mem)
  exact sub_eq_zero.mp hzero

private lemma trace_residualEnergyMatrix_mul_span_orthonormal {n c p : ℕ}
    (b : Fin n → EuclideanSpace ℝ (Fin c))
    (v : Fin p → EuclideanSpace ℝ (Fin c)) (hv : Orthonormal ℝ v) :
    (residualEnergyMatrix b * (Submodule.span ℝ (Set.range v)).starProjectionMatrix).trace =
      ∑ i : Fin p, ⟪v i, (residualEnergyMatrix b).toEuclideanLin (v i)⟫_ℝ := by
  rw [← sum_sq_norm_starProjection_eq_trace]
  have hterm : ∀ j : Fin n,
      ‖(Submodule.span ℝ (Set.range v)).starProjection (b j)‖ ^ 2 =
        ∑ i : Fin p, ⟪v i, b j⟫_ℝ ^ 2 := fun j ↦ by
    rw [starProjection_span_orthonormal v hv (b j), ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : ∀ k : Fin p, ⟪v i, v k⟫_ℝ = if i = k then (1 : ℝ) else 0 :=
      orthonormal_iff_ite.mp hv i
    simp_rw [hcol]
    simp [sq, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_residualEnergyMatrix_eq_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm (b j) (v i), sq]

/-- Captured energy of `topEigenSubspace b hp` equals `∑_{j < p} λ_j(S)`. -/
theorem trace_residualEnergyMatrix_mul_topEigenSubspace (b : Fin n → EuclideanSpace ℝ (Fin c))
    {p : ℕ} (hp : p ≤ c) :
    let hT : (residualEnergyMatrix b).toEuclideanLin.IsSymmetric :=
      isSymmetric_toEuclideanLin_of_isSymm (isSymm_residualEnergyMatrix b)
    (residualEnergyMatrix b * (topEigenSubspace b hp).starProjectionMatrix).trace =
      ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ (j : ℕ) < p),
        hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c)) j := by
  intro hT
  let v : Fin p → EuclideanSpace ℝ (Fin c) := fun i ↦ resEigenBasis b (Fin.castLE hp i)
  have hv : Orthonormal ℝ v := (resEigenBasis b).orthonormal.comp _ (Fin.castLE_injective hp)
  have htr : (residualEnergyMatrix b * (topEigenSubspace b hp).starProjectionMatrix).trace =
      ∑ i : Fin p, ⟪v i, (residualEnergyMatrix b).toEuclideanLin (v i)⟫_ℝ :=
    trace_residualEnergyMatrix_mul_span_orthonormal b v hv
  rw [htr]
  have heig : ∀ i : Fin p,
      ⟪v i, (residualEnergyMatrix b).toEuclideanLin (v i)⟫_ℝ =
        hT.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c)) (Fin.castLE hp i) := by
    intro i
    dsimp only [v]
    rw [resEigenBasis_eq b hT, hT.apply_eigenvectorBasis, real_inner_smul_right,
      real_inner_self_eq_norm_sq,
      ((hT.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := c))).orthonormal.1 _),
      one_pow, mul_one]
    simp
  simp_rw [heig]
  refine Finset.sum_nbij (fun i : Fin p ↦ Fin.castLE hp i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hp h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Corollary 4.2 (trace maximization)**: `topEigenSubspace b hp` maximizes
`tr(S * P_S)` over all `p`-dimensional (and `≤ p`-dimensional) subspaces of `ℝ^c`. -/
theorem isGreatest_trace_subspace_finrank (b : Fin n → EuclideanSpace ℝ (Fin c))
    {p : ℕ} (hp : p ≤ c) :
    IsGreatest
      {val : ℝ | ∃ S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)),
        Module.finrank ℝ S_sub = p ∧
          val = (residualEnergyMatrix b * S_sub.starProjectionMatrix).trace}
      ((residualEnergyMatrix b * (topEigenSubspace b hp).starProjectionMatrix).trace) := by
  refine ⟨⟨topEigenSubspace b hp, finrank_topEigenSubspace b hp, rfl⟩, ?_⟩
  rintro _ ⟨S_sub, hdim, rfl⟩
  rw [trace_residualEnergyMatrix_mul_topEigenSubspace b hp]
  exact trace_residualEnergyMatrix_mul_starProjectionMatrix_le_sum_eigenvalues b S_sub hdim.le

/-- **Corollary 4.2 (loss minimization)**: `topEigenSubspace b hp` minimizes
`relaxedProjectionLoss b S_sub` over all `p`-dimensional subspaces of `ℝ^c`. -/
theorem isLeast_relaxedProjectionLoss_subspace_finrank (b : Fin n → EuclideanSpace ℝ (Fin c))
    {p : ℕ} (hp : p ≤ c) :
    IsLeast
      {val : ℝ | ∃ S_sub : Submodule ℝ (EuclideanSpace ℝ (Fin c)),
        Module.finrank ℝ S_sub = p ∧ val = relaxedProjectionLoss b S_sub}
      (relaxedProjectionLoss b (topEigenSubspace b hp)) := by
  refine ⟨⟨topEigenSubspace b hp, finrank_topEigenSubspace b hp, rfl⟩, ?_⟩
  rintro _ ⟨S_sub, hdim, rfl⟩
  rw [relaxedProjectionLoss_le_iff_trace_le]
  exact (isGreatest_trace_subspace_finrank b hp).2 ⟨S_sub, hdim, rfl⟩

end KyFanOptimality

section BasisGapAndDiagonalOptimality

variable {n c r p : ℕ}

/-- Pointwise output subspace `S_model = span {L q_0, ..., L q_{p-1}} ⊆ ℝ^c` induced by a
residual-space family `q : Fin p → EuclideanSpace ℝ (Fin r)` and downstream map `L`. -/
noncomputable def modelOutputSubspace (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin p → EuclideanSpace ℝ (Fin r)) : Submodule ℝ (EuclideanSpace ℝ (Fin c)) :=
  Submodule.span ℝ (Set.range fun i : Fin p ↦ L.toEuclideanLin (q i))

theorem modelOutputSubspace_def (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin p → EuclideanSpace ℝ (Fin r)) :
    modelOutputSubspace L q =
      Submodule.span ℝ (Set.range fun i : Fin p ↦ L.toEuclideanLin (q i)) := rfl

/-- The pointwise output subspace `modelOutputSubspace L q` has dimension at most `p`. -/
theorem finrank_modelOutputSubspace_le (L : Matrix (Fin c) (Fin r) ℝ)
    (q : Fin p → EuclideanSpace ℝ (Fin r)) :
    Module.finrank ℝ (modelOutputSubspace L q) ≤ p := by
  rw [modelOutputSubspace_def]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans (by simp)

/-- Excess-loss gap between two subspaces (Equation (11)):
`J_{S_model} - J_{S_opt} = tr(S * (P_opt - P_model))`. -/
theorem relaxedProjectionLoss_sub_eq_trace_mul_sub (b : Fin n → EuclideanSpace ℝ (Fin c))
    (S_model S_opt : Submodule ℝ (EuclideanSpace ℝ (Fin c))) :
    relaxedProjectionLoss b S_model - relaxedProjectionLoss b S_opt =
      (residualEnergyMatrix b *
        (S_opt.starProjectionMatrix - S_model.starProjectionMatrix)).trace := by
  rw [relaxedProjectionLoss_eq_trace_sub_trace b S_model,
    relaxedProjectionLoss_eq_trace_sub_trace b S_opt, Matrix.mul_sub, Matrix.trace_sub]
  ring

/-- Nonnegativity of the excess-loss gap against the top-`p` eigenspace for any subspace of
dimension `≤ p` (in particular, `modelOutputSubspace L q`). -/
theorem zero_le_relaxedProjectionLoss_sub_topEigenSubspace
    (b : Fin n → EuclideanSpace ℝ (Fin c)) (S_model : Submodule ℝ (EuclideanSpace ℝ (Fin c)))
    (hp : p ≤ c) (hdim : Module.finrank ℝ S_model ≤ p) :
    0 ≤ relaxedProjectionLoss b S_model - relaxedProjectionLoss b (topEigenSubspace b hp) := by
  rw [sub_nonneg, relaxedProjectionLoss_le_iff_trace_le,
    trace_residualEnergyMatrix_mul_topEigenSubspace b hp]
  exact trace_residualEnergyMatrix_mul_starProjectionMatrix_le_sum_eigenvalues b S_model hdim

/-- Diagonal-masking optimality: if the standard-basis output subspace
`span {L e_0, ..., L e_{p-1}}` coincides with `topEigenSubspace b hp`, it attains the optimal
`p`-dimensional loss. -/
theorem diagonal_optimal_of_eq_topEigenSubspace (b : Fin n → EuclideanSpace ℝ (Fin c))
    (L : Matrix (Fin c) (Fin r) ℝ) (hp : p ≤ c) (hpr : p ≤ r)
    (heq : modelOutputSubspace L
      (fun i : Fin p ↦ EuclideanSpace.single (Fin.castLE hpr i) (1 : ℝ)) =
      topEigenSubspace b hp) :
    relaxedProjectionLoss b
      (modelOutputSubspace L (fun i : Fin p ↦ EuclideanSpace.single (Fin.castLE hpr i) (1 : ℝ))) =
      relaxedProjectionLoss b (topEigenSubspace b hp) := by
  rw [heq]

/-- Coordinate subspace `span {e_i : i ∈ I} ⊆ ℝ^c` indexed by a subset `I : Finset (Fin c)`. -/
noncomputable def coordSubspace (I : Finset (Fin c)) : Submodule ℝ (EuclideanSpace ℝ (Fin c)) :=
  Submodule.span ℝ ((fun i : Fin c ↦ EuclideanSpace.single i (1 : ℝ)) '' (I : Set (Fin c)))

theorem coordSubspace_def (I : Finset (Fin c)) :
    coordSubspace I =
      Submodule.span ℝ ((fun i : Fin c ↦ EuclideanSpace.single i (1 : ℝ)) '' (I : Set (Fin c))) :=
  rfl

/-- Captured energy of `coordSubspace I` for a diagonal matrix `S = diagonal s` equals
`∑ i ∈ I, s i` (special case `L = I` and diagonal `S`). -/
theorem trace_diagonal_mul_coordSubspace (s : Fin c → ℝ) (I : Finset (Fin c)) :
    (Matrix.diagonal s * (coordSubspace I).starProjectionMatrix).trace = ∑ i ∈ I, s i := by
  have hself_inner : ∀ i : Fin c,
      ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := fun i ↦ by
    simp
  have horth_of_notMem : ∀ {i : Fin c}, i ∉ I →
      EuclideanSpace.single i (1 : ℝ) ∈ (coordSubspace I)ᗮ := by
    intro i hi
    rw [coordSubspace_def, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, hj, rfl⟩
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
      simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul a _ _ ih => rw [inner_smul_left, ih, mul_zero]
  have hmem : ∀ i : Fin c, EuclideanSpace.single i (1 : ℝ) ∈ coordSubspace I ↔ i ∈ I := by
    intro i
    refine ⟨fun hi ↦ ?_, fun hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩⟩
    by_contra hni
    have hself := (Submodule.mem_orthogonal _ _).mp (horth_of_notMem hni) _ hi
    rw [hself_inner] at hself
    exact one_ne_zero hself
  have hproj :
      ∀ i : Fin c, (coordSubspace I).starProjectionMatrix i i = if i ∈ I then 1 else 0 := by
    intro i
    have hdiag : (coordSubspace I).starProjectionMatrix i i =
        ⟪EuclideanSpace.single i (1 : ℝ),
          (coordSubspace I).starProjection (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
      have hv := congrFun
        (Submodule.starProjectionMatrix_mulVec (coordSubspace I)
          (EuclideanSpace.single i (1 : ℝ)).ofLp) i
      have hsingle : (WithLp.toLp 2 (EuclideanSpace.single i (1 : ℝ)).ofLp :
          EuclideanSpace ℝ (Fin c)) = EuclideanSpace.single i (1 : ℝ) := rfl
      rw [hsingle] at hv
      rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, ← hv]
      simp [Matrix.mulVec, dotProduct]
    rw [hdiag]
    split_ifs with hi
    · rw [(coordSubspace I).starProjection_eq_self_iff.mpr ((hmem i).mpr hi), hself_inner]
    · have hzero : (coordSubspace I).starProjection (EuclideanSpace.single i (1 : ℝ)) = 0 := by
        have hsub : (coordSubspace I).starProjection (EuclideanSpace.single i (1 : ℝ)) =
            EuclideanSpace.single i (1 : ℝ) -
              (EuclideanSpace.single i (1 : ℝ) -
                (coordSubspace I).starProjection (EuclideanSpace.single i (1 : ℝ))) := by abel
        have hmem_orth :
            (coordSubspace I).starProjection (EuclideanSpace.single i (1 : ℝ)) ∈
              (coordSubspace I)ᗮ :=
          hsub ▸ (coordSubspace I)ᗮ.sub_mem (horth_of_notMem hi)
            ((coordSubspace I).sub_starProjection_mem_orthogonal _)
        rw [Submodule.mem_orthogonal] at hmem_orth
        have hself : ⟪(coordSubspace I).starProjection (EuclideanSpace.single i (1 : ℝ)),
            (coordSubspace I).starProjection (EuclideanSpace.single i (1 : ℝ))⟫_ℝ = 0 :=
          hmem_orth _ ((coordSubspace I).starProjection_apply_mem _)
        exact inner_self_eq_zero.mp hself
      rw [hzero, inner_zero_right]
  have hdiagMul : ∀ i : Fin c,
      (Matrix.diagonal s * (coordSubspace I).starProjectionMatrix) i i =
        s i * (coordSubspace I).starProjectionMatrix i i := fun i ↦ by
    rw [Matrix.diagonal_mul]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hdiagMul]
  have hterm : ∀ i : Fin c,
      s i * (coordSubspace I).starProjectionMatrix i i = if i ∈ I then s i else 0 := fun i ↦ by
    rw [hproj i]
    split_ifs <;> simp
  simp [hterm]

/-- When `S = diagonal s` is diagonal in the standard basis and `I_top : Finset (Fin c)` has
cardinality `p` with `∀ i ∈ I_top, ∀ j ∉ I_top, s j ≤ s i`, `coordSubspace I_top` maximizes
captured energy among all `p`-element coordinate subspaces. -/
theorem diagonal_matrix_top_coords_optimal (s : Fin c → ℝ)
    {I_top I : Finset (Fin c)} (hcard : I_top.card = I.card)
    (htop : ∀ i ∈ I_top, ∀ j ∉ I_top, s j ≤ s i) :
    (Matrix.diagonal s * (coordSubspace I).starProjectionMatrix).trace ≤
      (Matrix.diagonal s * (coordSubspace I_top).starProjectionMatrix).trace := by
  rw [trace_diagonal_mul_coordSubspace, trace_diagonal_mul_coordSubspace]
  have hsplit1 : ∑ x ∈ I \ I_top, s x + ∑ x ∈ I ∩ I_top, s x = ∑ x ∈ I, s x := by
    simpa only [Finset.sdiff_inter_self_left] using
      Finset.sum_sdiff (Finset.inter_subset_left (s₁ := I) (s₂ := I_top)) (f := s)
  have hsplit2 : ∑ x ∈ I_top \ I, s x + ∑ x ∈ I ∩ I_top, s x = ∑ x ∈ I_top, s x := by
    rw [Finset.inter_comm I I_top]
    simpa only [Finset.sdiff_inter_self_left] using
      Finset.sum_sdiff (Finset.inter_subset_left (s₁ := I_top) (s₂ := I)) (f := s)
  rw [← hsplit1, ← hsplit2]
  refine add_le_add ?_ le_rfl
  have hcard_diff : (I \ I_top).card = (I_top \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I I_top
    have h2 := Finset.card_sdiff_add_card_inter I_top I
    rw [Finset.inter_comm I I_top, ← hcard] at h1
    omega
  by_cases hempty : (I \ I_top).Nonempty
  · obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (I \ I_top) s hempty
    have hj₀_not_top : j₀ ∉ I_top := (Finset.mem_sdiff.mp hj₀_mem).2
    have hI_le : ∑ j ∈ I \ I_top, s j ≤ ((I \ I_top).card : ℝ) * s j₀ := by
      calc ∑ j ∈ I \ I_top, s j
          ≤ ∑ _j ∈ I \ I_top, s j₀ := Finset.sum_le_sum fun j hj ↦ hj₀_max j hj
        _ = ((I \ I_top).card : ℝ) * s j₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have htop_ge : ((I_top \ I).card : ℝ) * s j₀ ≤ ∑ i ∈ I_top \ I, s i := by
      calc ((I_top \ I).card : ℝ) * s j₀
          = ∑ _i ∈ I_top \ I, s j₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ I_top \ I, s i :=
            Finset.sum_le_sum fun i hi ↦ htop i (Finset.mem_sdiff.mp hi).1 j₀ hj₀_not_top
    calc ∑ j ∈ I \ I_top, s j
        ≤ ((I \ I_top).card : ℝ) * s j₀ := hI_le
      _ = ((I_top \ I).card : ℝ) * s j₀ := by rw [hcard_diff]
      _ ≤ ∑ i ∈ I_top \ I, s i := htop_ge
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hempty2 : I_top \ I = ∅ := Finset.card_eq_zero.mp (hcard_diff.symm.trans
      (Finset.card_eq_zero.mpr hempty))
    simp [hempty, hempty2]

end BasisGapAndDiagonalOptimality

end Papers.arxiv_2605_29101.ModelMerging
