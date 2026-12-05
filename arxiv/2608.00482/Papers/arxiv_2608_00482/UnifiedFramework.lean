module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2608_00482.Defs
public import Papers.arxiv_2608_00482.Smoothness

import PaperLib.Optimization.FirstOrder.Zoutendijk
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Papers.arxiv_2608_00482.VariableMetricFejer
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Unified Necessary and Sufficient Conditions for AdaGrad Iterate Convergence

This module establishes the unified sequential convergence characterization for all three AdaGrad
variants (`adaNorm`, `adaDiag`, and `adaFull`) on convex objectives with locally Lipschitz
gradients and nonempty global minimizer sets under standard Lean axioms:

1. **Sherman-Morrison identity and inverse-accumulator bounds**: rank-one inverse quadratic-form
   identity for `adaFull`, coordinate/spectral bounds, and telescopic `log (1 + S_T / δ²)` sum
   bounds across `adaNorm`, `adaDiag`, and `adaFull`.
2. **Preconditioner lower-sum and sublinear-logarithmic summability**: cumulative lower bound
   `S_T / √(δ² + S_T)` on `∑_{k=0}^T ⟪g_k, Γ_k g_k⟫_ℝ` and summability of `‖gradient f (x_k)‖²`
   whenever `S_T / √(δ² + S_T)` is bounded by an affine function of `log (1 + S_T / δ²)`.
3. **Unified three-way equivalence (`List.TFAE`)**: convergence to a point of `argMinSet f`,
   boundedness of the iterates, and summability of `‖gradient f (x_k)‖²` are pairwise equivalent.

## Main declarations

- **Shifted accumulator & quadratic forms**: `adaGradPrevAccumulator`,
  `adaGradAccumulator_eq_prev_add`, `norm_adaGradPrecond_toEuclideanLin_sq`,
  `norm_adaGradIter_succ_sub_sq`, `inner_adaGradAccumulator_inv_nonneg`,
  `inner_adaGradAccumulator_inv_adaFull_eq`, `inner_adaGradAccumulator_inv_adaFull_le_one`,
  `inner_adaGradAccumulator_inv_adaDiag_le`.
- **Logarithmic telescoping & summability**: `gradNormSqSum_div_sqrt_le_sum_inner_adaGradPrecond`,
  `sum_inner_adaGradAccumulator_inv_le_adaNorm`, `sum_inner_adaGradAccumulator_inv_le_adaDiag`,
  `sum_inner_adaGradAccumulator_inv_le_adaFull`, `sum_inner_adaGradAccumulator_inv_le`,
  `summable_grad_sq_of_div_sqrt_le_add_log`.
- **Unified convergence equivalences**: `unified_framework_tfae`,
  `tendsto_adaGradIter_iff_isBounded`, `isBounded_adaGradIter_iff_summable_grad_sq`,
  `tendsto_adaGradIter_iff_summable_grad_sq`.

## Source correspondence

Anchored to `adagrad_sequence_convergence.tex` and
`appendix.tex` (`arXiv:2608.00482v1`):
- `\label{theorem:unified-framework}`,
  `\label{eq:adafull-after-convexity}`: `unified_framework_tfae`,
  `tendsto_adaGradIter_iff_isBounded`, `isBounded_adaGradIter_iff_summable_grad_sq`,
  `tendsto_adaGradIter_iff_summable_grad_sq`.
- `\label{eq:telescope-L-smooth}`, `\label{eq:estimate-LHS}`:
  `gradNormSqSum_div_sqrt_le_sum_inner_adaGradPrecond`, `summable_grad_sq_of_div_sqrt_le_add_log`.
- `\label{eq:shermanmorrison}`, `\label{eq:estimate-RHS}`:
  `inner_adaGradAccumulator_inv_adaFull_eq`, `inner_adaGradAccumulator_inv_adaFull_le_one`,
  `sum_inner_adaGradAccumulator_inv_le_adaNorm`, `sum_inner_adaGradAccumulator_inv_le_adaDiag`,
  `sum_inner_adaGradAccumulator_inv_le_adaFull`, `sum_inner_adaGradAccumulator_inv_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Bornology Filter Finset Matrix Set Topology
open scoped Gradient InnerProductSpace Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2608_00482

/-! ### 1. Shifted Accumulator Sequence and Preconditioner Quadratic Forms -/

/-- One-step shifted AdaGrad accumulator sequence `G_{k-1}` initialized at `G_{-1} = δ² • 1` for
`k = 0` and equal to `adaGradAccumulator variant f δ η x₀ k'` at `k = k' + 1`. -/
def adaGradPrevAccumulator {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  | k + 1 => adaGradAccumulator variant f δ η x₀ k

@[simp] theorem adaGradPrevAccumulator_zero {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    adaGradPrevAccumulator variant f δ η x₀ 0 = (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp] theorem adaGradPrevAccumulator_succ {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradPrevAccumulator variant f δ η x₀ (k + 1) = adaGradAccumulator variant f δ η x₀ k := by
  rfl

/-- Uniform one-step additive update `G_k = G_{k-1} + adaGradGradMatrix variant (∇ f (x_k))`. -/
theorem adaGradAccumulator_eq_prev_add {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adaGradAccumulator variant f δ η x₀ k = adaGradPrevAccumulator variant f δ η x₀ k +
      adaGradGradMatrix variant (gradient f (adaGradIter variant f δ η x₀ k)) := by
  cases k <;> simp [adaGradAccumulator_succ]

private theorem posSemidef_adaGradPrevAccumulator_sub_smul_one {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k, (adaGradPrevAccumulator variant f δ η x₀ k -
      (δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
  | 0 => by simpa using Matrix.PosSemidef.zero
  | k + 1 => posSemidef_adaGradAccumulator_sub_smul_one variant f δ η x₀ k

private theorem posDef_adaGradPrevAccumulator {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ∀ k, (adaGradPrevAccumulator variant f δ η x₀ k).PosDef
  | 0 => Matrix.PosDef.one.smul (sq_pos_of_pos hδ)
  | k + 1 => posDef_adaGradAccumulator variant f hδ η x₀ k

private theorem isHermitian_adaGradPrevAccumulator {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k, (adaGradPrevAccumulator variant f δ η x₀ k).IsHermitian
  | 0 => (Matrix.PosDef.one.posSemidef.smul (sq_nonneg δ)).isHermitian
  | k + 1 => isHermitian_adaGradAccumulator variant f δ η x₀ k

private theorem inner_toEuclideanLin_eq_dotProduct_mulVec {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

private theorem inner_toEuclideanLin_symm_of_isHermitian {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
  have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
    rw [Matrix.adjoint_toEuclideanCLM, hM.eq]
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← ContinuousLinearMap.adjoint_inner_right, hadj]

private theorem toEuclideanLin_one_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by
  rw [← Matrix.toEuclideanCLM_apply, map_one]; rfl

/-- Squared Euclidean norm of `Γ_k u` equals `⟪u, G_k⁻¹ u⟫_ℝ` whenever `0 < δ`. -/
theorem norm_adaGradPrecond_toEuclideanLin_sq {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    ‖(adaGradPrecond variant f δ η x₀ k).toEuclideanLin u‖ ^ 2 =
      ⟪u, (adaGradAccumulator variant f δ η x₀ k)⁻¹.toEuclideanLin u⟫_ℝ := by
  set Γ := adaGradPrecond variant f δ η x₀ k
  rw [← real_inner_self_eq_norm_sq]
  have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin Γ (1 : Matrix (Fin n) (Fin n) ℝ) u
  rw [toEuclideanLin_one_apply, mul_one, (isHermitian_adaGradPrecond variant f δ η x₀ k).eq]
    at hquad
  rw [hquad, adaGradPrecond_mul_self variant f hδ η x₀ k]

/-- Squared Euclidean step length `‖x_{k+1} - x_k‖² = η² * ⟪g_k, G_k⁻¹ g_k⟫_ℝ` (`0 < δ`). -/
theorem norm_adaGradIter_succ_sub_sq {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖adaGradIter variant f δ η x₀ (k + 1) - adaGradIter variant f δ η x₀ k‖ ^ 2 =
      η ^ 2 * ⟪gradient f (adaGradIter variant f δ η x₀ k),
        (adaGradAccumulator variant f δ η x₀ k)⁻¹.toEuclideanLin
          (gradient f (adaGradIter variant f δ η x₀ k))⟫_ℝ := by
  rw [adaGradIter_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_adaGradPrecond_toEuclideanLin_sq variant f hδ η x₀ k]

/-- Nonnegativity of the inverse-accumulator quadratic form `⟪u, G_k⁻¹ u⟫_ℝ` for `0 < δ`. -/
theorem inner_adaGradAccumulator_inv_nonneg {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪u, (adaGradAccumulator variant f δ η x₀ k)⁻¹.toEuclideanLin u⟫_ℝ := by
  rw [← norm_adaGradPrecond_toEuclideanLin_sq variant f hδ η x₀ k]; exact sq_nonneg _

/-! ### 2. Sherman-Morrison Identity and Telescopic Logarithmic Sum Bounds -/

private theorem sherman_morrison_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (g : EuclideanSpace ℝ (Fin n)) :
    let α := ⟪g, A⁻¹.toEuclideanLin g⟫_ℝ
    0 ≤ α ∧ ⟪g, (A + Matrix.vecMulVec g.ofLp g.ofLp)⁻¹.toEuclideanLin g⟫_ℝ = α / (1 + α) := by
  intro α
  have hα_nn : 0 ≤ α := by
    dsimp only [α]; rw [← Matrix.weightedNorm_sq_of_posSemidef hA.inv.posSemidef g]
    exact sq_nonneg _
  have h1α_pos : 0 < 1 + α := by linarith
  let B := A + Matrix.vecMulVec g.ofLp g.ofLp
  have hgg_psd : (Matrix.vecMulVec g.ofLp g.ofLp).PosSemidef := by
    simpa only [adaGradGradMatrix_adaFull] using posSemidef_adaGradGradMatrix .adaFull g
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr (hA.add_posSemidef hgg_psd).det_pos.ne'
  let u : Fin n → ℝ := A⁻¹ *ᵥ g.ofLp
  have hα_dot : g.ofLp ⬝ᵥ u = α := (inner_toEuclideanLin_eq_dotProduct_mulVec A⁻¹ g g).symm
  have hgg_u : Matrix.vecMulVec g.ofLp g.ofLp *ᵥ u = α • g.ofLp := by
    ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, ← hα_dot,
      dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hBu : B *ᵥ u = (1 + α) • g.ofLp := by
    dsimp only [B, u]
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit,
      Matrix.one_mulVec, hgg_u, add_smul, one_smul]
  have hu_eq : u = (1 + α) • (B⁻¹ *ᵥ g.ofLp) := by
    rw [← Matrix.one_mulVec u, ← Matrix.nonsing_inv_mul B hB_unit, ← Matrix.mulVec_mulVec, hBu,
      Matrix.mulVec_smul]
  have hrel : α = (1 + α) * ⟪g, B⁻¹.toEuclideanLin g⟫_ℝ := by
    calc α = g.ofLp ⬝ᵥ u := hα_dot.symm
      _ = g.ofLp ⬝ᵥ ((1 + α) • (B⁻¹ *ᵥ g.ofLp)) := by rw [hu_eq]
      _ = (1 + α) * ⟪g, B⁻¹.toEuclideanLin g⟫_ℝ := by
        rw [dotProduct_smul, smul_eq_mul, inner_toEuclideanLin_eq_dotProduct_mulVec]
  exact ⟨hα_nn, (eq_div_iff h1α_pos.ne').mpr (by linarith)⟩

/-- Sherman-Morrison quadratic-form identity for `adaFull`: for `0 < δ`, letting `g_k = ∇ f (x_k)`
and `G_k = adaGradAccumulator .adaFull f δ η x₀ k`, one has `⟪g_k, G_k⁻¹ g_k⟫_ℝ = α / (1 + α)`
where `α = ⟪g_k, G_{k-1}⁻¹ g_k⟫_ℝ`. -/
theorem inner_adaGradAccumulator_inv_adaFull_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let g := gradient f (adaGradIter .adaFull f δ η x₀ k)
    let α := ⟪g, (adaGradPrevAccumulator .adaFull f δ η x₀ k)⁻¹.toEuclideanLin g⟫_ℝ
    ⟪g, (adaGradAccumulator .adaFull f δ η x₀ k)⁻¹.toEuclideanLin g⟫_ℝ = α / (1 + α) := by
  intro g α
  have hsm := (sherman_morrison_quad (posDef_adaGradPrevAccumulator .adaFull f hδ η x₀ k) g).2
  rwa [adaGradAccumulator_eq_prev_add, adaGradGradMatrix_adaFull]

/-- Unit upper bound `⟪g_k, G_k⁻¹ g_k⟫_ℝ ≤ 1` for the `adaFull` inverse accumulator (`0 < δ`). -/
theorem inner_adaGradAccumulator_inv_adaFull_le_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let g := gradient f (adaGradIter .adaFull f δ η x₀ k)
    ⟪g, (adaGradAccumulator .adaFull f δ η x₀ k)⁻¹.toEuclideanLin g⟫_ℝ ≤ 1 := by
  intro g
  obtain ⟨hα_nn, hsm⟩ := sherman_morrison_quad
    (posDef_adaGradPrevAccumulator .adaFull f hδ η x₀ k) g
  rw [adaGradAccumulator_eq_prev_add, adaGradGradMatrix_adaFull, hsm]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

private theorem inv_diagonal_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ 1 / d i) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i).ne']
  · simp [hij]

private theorem inner_adaGradAccumulator_inv_adaDiag_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ⟪gradient f (adaGradIter .adaDiag f δ η x₀ k),
        (adaGradAccumulator .adaDiag f δ η x₀ k)⁻¹.toEuclideanLin
          (gradient f (adaGradIter .adaDiag f δ η x₀ k))⟫_ℝ =
      ∑ i : Fin n, (gradient f (adaGradIter .adaDiag f δ η x₀ k) i) ^ 2 /
        (δ ^ 2 + ∑ s ∈ Finset.range (k + 1),
          (gradient f (adaGradIter .adaDiag f δ η x₀ s) i) ^ 2) := by
  let d : Fin n → ℝ := fun i ↦
    δ ^ 2 + ∑ s ∈ Finset.range (k + 1), (gradient f (adaGradIter .adaDiag f δ η x₀ s) i) ^ 2
  have hd : ∀ i, 0 < d i := fun i ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [adaGradAccumulator_adaDiag, inv_diagonal_pos hd, inner_toEuclideanLin_eq_dotProduct_mulVec]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [d]; ring

/-- Coordinate upper bound `⟪g_k, G_k⁻¹ g_k⟫_ℝ ≤ n` for `adaDiag` when `0 < δ`. -/
theorem inner_adaGradAccumulator_inv_adaDiag_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let g := gradient f (adaGradIter .adaDiag f δ η x₀ k)
    ⟪g, (adaGradAccumulator .adaDiag f δ η x₀ k)⁻¹.toEuclideanLin g⟫_ℝ ≤ (n : ℝ) := by
  intro g; dsimp only [g]; rw [inner_adaGradAccumulator_inv_adaDiag_eq f hδ η x₀ k]
  refine (Finset.sum_le_sum fun i _ ↦ div_le_one_of_le₀ ?_ ?_).trans_eq (by simp)
  · rw [Finset.sum_range_succ]; linarith [sq_nonneg δ, Finset.sum_nonneg fun s (_ : s ∈ range k) ↦
      sq_nonneg (gradient f (adaGradIter .adaDiag f δ η x₀ s) i)]
  · exact add_nonneg (sq_nonneg δ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem sum_div_le_log {u : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hu : ∀ k, 0 ≤ u k) (T : ℕ) :
    ∑ k ∈ Finset.range (T + 1), u k / (δ ^ 2 + ∑ s ∈ Finset.range (k + 1), u s) ≤
      Real.log (1 + (∑ s ∈ Finset.range (T + 1), u s) / δ ^ 2) := by
  let A : ℕ → ℝ := fun k ↦ δ ^ 2 + ∑ s ∈ Finset.range k, u s
  have hA_pos : ∀ k, 0 < A k := fun k ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (Finset.sum_nonneg fun s _ ↦ hu s)
  have hstep : ∀ k, u k / A (k + 1) ≤ Real.log (A (k + 1)) - Real.log (A k) := fun k ↦ by
    have hAk := hA_pos k; have hAk1 := hA_pos (k + 1)
    have hsucc : A (k + 1) = A k + u k := by simp only [A, Finset.sum_range_succ, add_assoc]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hAk hAk1)
    rw [Real.log_div hAk.ne' hAk1.ne'] at hlog
    have hdiv : u k / A (k + 1) = 1 - A k / A (k + 1) := by
      rw [show u k = A (k + 1) - A k by linarith, sub_div, div_self hAk1.ne']
    linarith
  refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq ?_
  rw [Finset.sum_range_sub (fun k ↦ Real.log (A k)) (T + 1), show A 0 = δ ^ 2 by simp [A],
    ← Real.log_div (hA_pos (T + 1)).ne' (sq_pos_of_pos hδ).ne']
  congr 1; dsimp only [A]; field_simp [(sq_pos_of_pos hδ).ne']

/-- Logarithmic telescoping bound for `adaNorm` (`0 < δ`):
`∑_{k=0}^T ⟪g_k, G_k⁻¹ g_k⟫_ℝ ≤ log (1 + S_T / δ²)`. -/
theorem sum_inner_adaGradAccumulator_inv_le_adaNorm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    let x := adaGradIter .adaNorm f δ η x₀
    ∑ k ∈ Finset.range (T + 1),
      ⟪gradient f (x k), (adaGradAccumulator .adaNorm f δ η x₀ k)⁻¹.toEuclideanLin
        (gradient f (x k))⟫_ℝ ≤ Real.log (1 + gradNormSqSum f x T / δ ^ 2) := by
  intro x
  have hterm : ∀ k,
      ⟪gradient f (x k), (adaGradAccumulator .adaNorm f δ η x₀ k)⁻¹.toEuclideanLin
        (gradient f (x k))⟫_ℝ =
      ‖gradient f (x k)‖ ^ 2 / (δ ^ 2 + ∑ s ∈ Finset.range (k + 1), ‖gradient f (x s)‖ ^ 2) := by
    intro k; rw [← norm_adaGradPrecond_toEuclideanLin_sq .adaNorm f hδ η x₀ k,
      adaGradPrecond_adaNorm f hδ η x₀ k]
    set c := δ ^ 2 + gradNormSqSum f x k
    have hc : 0 < c := add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (gradNormSqSum_nonneg f x k)
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, div_pow, one_pow, Real.sq_sqrt hc.le]
    dsimp only [c]; rw [gradNormSqSum_def]; ring
  simp_rw [hterm]; rw [gradNormSqSum_def]; exact sum_div_le_log hδ (fun _ ↦ sq_nonneg _) T

/-- Coordinatewise logarithmic telescoping bound for `adaDiag` (`0 < δ`):
`∑_{k=0}^T ⟪g_k, G_k⁻¹ g_k⟫_ℝ ≤ n * log (1 + S_T / δ²)`. -/
theorem sum_inner_adaGradAccumulator_inv_le_adaDiag {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    let x := adaGradIter .adaDiag f δ η x₀
    ∑ k ∈ Finset.range (T + 1),
      ⟪gradient f (x k), (adaGradAccumulator .adaDiag f δ η x₀ k)⁻¹.toEuclideanLin
        (gradient f (x k))⟫_ℝ ≤ (n : ℝ) * Real.log (1 + gradNormSqSum f x T / δ ^ 2) := by
  intro x; dsimp only [x]
  simp_rw [inner_adaGradAccumulator_inv_adaDiag_eq f hδ η x₀]; rw [Finset.sum_comm]
  have hconst : ∑ _i : Fin n, Real.log (1 + gradNormSqSum f x T / δ ^ 2) =
      (n : ℝ) * Real.log (1 + gradNormSqSum f x T / δ ^ 2) := by simp
  dsimp only [x] at hconst; rw [← hconst]; refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (sum_div_le_log hδ (fun _ ↦ sq_nonneg _) T).trans (Real.log_le_log
    (add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg δ))) ?_)
  rw [gradNormSqSum_def]; refine add_le_add le_rfl (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun s _ ↦ ?_) (sq_nonneg δ))
  have hnorm : ∑ j : Fin n, (gradient f (adaGradIter .adaDiag f δ η x₀ s) j) ^ 2 =
      ‖gradient f (adaGradIter .adaDiag f δ η x₀ s)‖ ^ 2 := by
    simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [← hnorm]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private theorem det_add_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (g : EuclideanSpace ℝ (Fin n)) :
    (A + Matrix.vecMulVec g.ofLp g.ofLp).det = A.det * (1 + ⟪g, A⁻¹.toEuclideanLin g⟫_ℝ) := by
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hrep : Matrix.vecMulVec g.ofLp g.ofLp =
      Matrix.replicateCol Unit g.ofLp * Matrix.replicateRow Unit g.ofLp := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  let Q : Matrix Unit Unit ℝ :=
    1 + Matrix.replicateRow Unit g.ofLp * A⁻¹ * Matrix.replicateCol Unit g.ofLp
  rw [hrep, Matrix.det_add_replicateCol_mul_replicateRow hA_unit g.ofLp g.ofLp,
    Matrix.det_unique Q]
  congr 1; simp only [Q, Matrix.add_apply, Matrix.one_apply_eq]; congr 1
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, dotProduct,
    Matrix.mulVec]
  calc ∑ i : Fin n, (∑ j : Fin n, g.ofLp j * A⁻¹ j i) * g.ofLp i
      = ∑ i : Fin n, ∑ j : Fin n, g.ofLp j * (A⁻¹ j i * g.ofLp i) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Fin n, g.ofLp j * ∑ i : Fin n, A⁻¹ j i * g.ofLp i := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private theorem posSemidef_norm_sq_smul_one_sub_vecMulVec {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n)) :
    (‖g‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.vecMulVec g.ofLp g.ofLp).PosSemidef := by
  have hherm : (‖g‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.vecMulVec g.ofLp g.ofLp).IsHermitian :=
    ((Matrix.PosDef.one.posSemidef.smul (sq_nonneg ‖g‖)).isHermitian).sub
      (by simpa only [adaGradGradMatrix_adaFull] using isHermitian_adaGradGradMatrix .adaFull g)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hherm, fun x ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ ((‖g‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) = ‖g‖ ^ 2 * ‖u‖ ^ 2 := by
    have hnorm : ∑ i : Fin n, x i * x i = ‖u‖ ^ 2 := by
      have hsq : ∑ i : Fin n, (u i) ^ 2 = ‖u‖ ^ 2 := by
        simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i))]
      simpa [u, sq] using hsq
    rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, hnorm]
  have h2 : star x ⬝ᵥ (Matrix.vecMulVec g.ofLp g.ofLp *ᵥ x) = ⟪g, u⟫_ℝ ^ 2 := by
    have hinner : ∑ i : Fin n, x i * g.ofLp i = ⟪g, u⟫_ℝ := by
      simp [u, PiLp.inner_apply, RCLike.inner_apply]
    simp only [star_trivial, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
      Finset.mul_sum, Finset.sum_mul, ← hinner, sq]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, sub_nonneg, ← mul_pow]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm g u) 2

/-- Sherman-Morrison and determinant-telescoping bound for `adaFull` (`0 < δ`):
`∑_{k=0}^T ⟪g_k, G_k⁻¹ g_k⟫_ℝ ≤ n * log (1 + S_T / δ²)`. -/
theorem sum_inner_adaGradAccumulator_inv_le_adaFull {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    let x := adaGradIter .adaFull f δ η x₀
    ∑ k ∈ Finset.range (T + 1),
      ⟪gradient f (x k), (adaGradAccumulator .adaFull f δ η x₀ k)⁻¹.toEuclideanLin
        (gradient f (x k))⟫_ℝ ≤ (n : ℝ) * Real.log (1 + gradNormSqSum f x T / δ ^ 2) := by
  intro x; let Gprev := adaGradPrevAccumulator .adaFull f δ η x₀
  have hGprev_pd : ∀ k, (Gprev k).PosDef := posDef_adaGradPrevAccumulator .adaFull f hδ η x₀
  have hstep : ∀ k, ⟪gradient f (x k), (adaGradAccumulator .adaFull f δ η x₀ k)⁻¹.toEuclideanLin
      (gradient f (x k))⟫_ℝ ≤ Real.log (Gprev (k + 1)).det - Real.log (Gprev k).det := fun k ↦ by
    set g := gradient f (x k); set α := ⟪g, (Gprev k)⁻¹.toEuclideanLin g⟫_ℝ
    obtain ⟨hα_nn, hsm⟩ := sherman_morrison_quad (hGprev_pd k) g
    have h1α_pos : 0 < 1 + α := by linarith
    have hsm_eq : ⟪g, (adaGradAccumulator .adaFull f δ η x₀ k)⁻¹.toEuclideanLin g⟫_ℝ =
        α / (1 + α) := by
      simpa only [adaGradAccumulator_eq_prev_add, adaGradGradMatrix_adaFull] using hsm
    have hlog_bound : α / (1 + α) ≤ Real.log (1 + α) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1α_pos); rw [Real.log_inv] at h
      have hdiv : (1 + α)⁻¹ - 1 = -(α / (1 + α)) := by field_simp [h1α_pos.ne']; ring
      linarith
    have hdet : (Gprev (k + 1)).det = (Gprev k).det * (1 + α) := by
      change (adaGradAccumulator .adaFull f δ η x₀ k).det = _
      rw [adaGradAccumulator_eq_prev_add, adaGradGradMatrix_adaFull]
      exact det_add_vecMulVec (hGprev_pd k) g
    have hlog_det : Real.log (1 + α) = Real.log (Gprev (k + 1)).det - Real.log (Gprev k).det := by
      rw [hdet, Real.log_mul (hGprev_pd k).det_pos.ne' h1α_pos.ne', add_sub_cancel_left]
    linarith
  set M := δ ^ 2 + gradNormSqSum f x T
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (gradNormSqSum_nonneg f x T)
  have hpsd_sum : ∀ m : ℕ,
      (∑ s ∈ Finset.range (m + 1), (‖gradient f (x s)‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
        Matrix.vecMulVec (gradient f (x s)).ofLp (gradient f (x s)).ofLp)).PosSemidef := by
    intro m; induction m with
    | zero => simpa using posSemidef_norm_sq_smul_one_sub_vecMulVec (gradient f (x 0))
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (posSemidef_norm_sq_smul_one_sub_vecMulVec (gradient f (x (m + 1))))
  have hpsd_diff : (M • (1 : Matrix (Fin n) (Fin n) ℝ) -
      adaGradAccumulator .adaFull f δ η x₀ T).PosSemidef := by
    have heq : M • (1 : Matrix (Fin n) (Fin n) ℝ) - adaGradAccumulator .adaFull f δ η x₀ T =
        ∑ s ∈ Finset.range (T + 1), (‖gradient f (x s)‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
          Matrix.vecMulVec (gradient f (x s)).ofLp (gradient f (x s)).ofLp) := by
      dsimp only [M, x]; rw [adaGradAccumulator_eq, gradNormSqSum_def, add_smul, Finset.sum_smul,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      simp only [adaGradGradMatrix_adaFull]
    exact heq ▸ hpsd_sum T
  have hdet_le : (adaGradAccumulator .adaFull f δ η x₀ T).det ≤ M ^ n := by
    have h1 := (posSemidef_adaGradAccumulator .adaFull f δ η x₀ T).det_le_det_add hpsd_diff
    rwa [add_sub_cancel, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h1
  calc ∑ k ∈ Finset.range (T + 1),
        ⟪gradient f (x k), (adaGradAccumulator .adaFull f δ η x₀ k)⁻¹.toEuclideanLin
          (gradient f (x k))⟫_ℝ
      ≤ ∑ k ∈ Finset.range (T + 1), (Real.log (Gprev (k + 1)).det - Real.log (Gprev k).det) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = Real.log (adaGradAccumulator .adaFull f δ η x₀ T).det - Real.log ((δ ^ 2) ^ n) := by
        rw [Finset.sum_range_sub (fun k ↦ Real.log (Gprev k).det) (T + 1)]; simp [Gprev]
    _ ≤ Real.log (M ^ n) - Real.log ((δ ^ 2) ^ n) :=
        sub_le_sub_right (Real.log_le_log
          (posDef_adaGradAccumulator .adaFull f hδ η x₀ T).det_pos hdet_le) _
    _ = (n : ℝ) * Real.log (1 + gradNormSqSum f x T / δ ^ 2) := by
        have hδ2 : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
        rw [Real.log_pow, Real.log_pow, ← mul_sub, ← Real.log_div hM_pos.ne' hδ2]
        congr 2; dsimp only [M]; field_simp [hδ2]

/-- Unified inverse-accumulator quadratic-form sum bound across all three AdaGrad variants:
`∑_{k=0}^T ⟪g_k, G_k⁻¹ g_k⟫_ℝ ≤ n * log (1 + S_T / δ²)` for every `0 < δ`. -/
theorem sum_inner_adaGradAccumulator_inv_le {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    let x := adaGradIter variant f δ η x₀
    ∑ k ∈ Finset.range (T + 1),
      ⟪gradient f (x k), (adaGradAccumulator variant f δ η x₀ k)⁻¹.toEuclideanLin
        (gradient f (x k))⟫_ℝ ≤ (n : ℝ) * Real.log (1 + gradNormSqSum f x T / δ ^ 2) := by
  intro x; cases variant with
  | adaNorm =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [fun k ↦ Subsingleton.elim (gradient f (x k)) 0]
    · have hn1 : (1 : ℝ) ≤ n := mod_cast hn
      have hlog_nn : 0 ≤ Real.log (1 + gradNormSqSum f x T / δ ^ 2) :=
        Real.log_nonneg (by linarith [div_nonneg (gradNormSqSum_nonneg f x T) (sq_nonneg δ)])
      exact (sum_inner_adaGradAccumulator_inv_le_adaNorm f hδ η x₀ T).trans
        (by simpa using mul_le_mul_of_nonneg_right hn1 hlog_nn)
  | adaDiag => exact sum_inner_adaGradAccumulator_inv_le_adaDiag f hδ η x₀ T
  | adaFull => exact sum_inner_adaGradAccumulator_inv_le_adaFull f hδ η x₀ T

/-! ### 3. Preconditioner Lower-Sum Bound and Logarithmic-vs-Square-Root Summability -/

/-- Cumulative lower bound `S_T / √(δ² + S_T) ≤ ∑_{k=0}^T ⟪g_k, Γ_k g_k⟫_ℝ` for `0 < δ`. -/
theorem gradNormSqSum_div_sqrt_le_sum_inner_adaGradPrecond {n : ℕ} (variant : AdaGradVariant)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    let x := adaGradIter variant f δ η x₀
    gradNormSqSum f x T / Real.sqrt (δ ^ 2 + gradNormSqSum f x T) ≤
      ∑ k ∈ Finset.range (T + 1),
        ⟪gradient f (x k), (adaGradPrecond variant f δ η x₀ k).toEuclideanLin
          (gradient f (x k))⟫_ℝ := by
  intro x; set denom := Real.sqrt (δ ^ 2 + gradNormSqSum f x T)
  rw [gradNormSqSum_def, Finset.sum_div]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hS_mono := gradNormSqSum_mono f x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hpos_k : 0 < Real.sqrt (δ ^ 2 + gradNormSqSum f x k) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (gradNormSqSum_nonneg f x k))
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hpos_k
    (Real.sqrt_le_sqrt (add_le_add le_rfl hS_mono))).trans
    (le_inner_adaGradPrecond_self variant f hδ η x₀ k (gradient f (x k)))

/-- Sublinear-logarithmic vs. square-root growth bound: if `0 < δ`, `0 < c_lhs`, `0 ≤ C₁`, and
`c_lhs * (S_T / √(δ² + S_T)) ≤ C₀ + C₁ * log (1 + S_T / δ²)` for all `T : ℕ`, then
`fun k ↦ ‖gradient f (x k)‖ ^ 2` is summable. -/
theorem summable_grad_sq_of_div_sqrt_le_add_log {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {δ c_lhs C₀ C₁ : ℝ} (hδ : 0 < δ) (hc : 0 < c_lhs)
    (hC₁ : 0 ≤ C₁)
    (hbound : ∀ T : ℕ, c_lhs * (gradNormSqSum f x T / Real.sqrt (δ ^ 2 + gradNormSqSum f x T)) ≤
      C₀ + C₁ * Real.log (1 + gradNormSqSum f x T / δ ^ 2)) :
    Summable (fun k ↦ ‖gradient f (x k)‖ ^ 2) := by
  set C₀' := max C₀ 0
  let Bq : ℝ := max 1 ((4 * C₁ + C₀') / (c_lhs * δ) + 2)
  have hS_bdd : ∀ T : ℕ, gradNormSqSum f x T ≤ δ ^ 2 * Bq ^ 4 := fun T ↦ by
    set S := gradNormSqSum f x T; set v := 1 + S / δ ^ 2
    have hv1 : 1 ≤ v := by linarith [div_nonneg (gradNormSqSum_nonneg f x T) (sq_nonneg δ)]
    have hv_pos : 0 < v := by linarith
    set q := Real.sqrt (Real.sqrt v)
    have hq1 : 1 ≤ q := by
      rw [← Real.sqrt_one, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hv1)
    have hq_pos : 0 < q := by linarith
    have hq2 : q ^ 2 = Real.sqrt v := Real.sq_sqrt (Real.sqrt_nonneg v)
    have hq4 : q ^ 4 = v := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = v := by rw [hq2, Real.sq_sqrt hv_pos.le]
    have hlog_v : Real.log v ≤ 4 * q := by
      rw [← hq4, Real.log_pow]; have hlog_q := Real.log_le_sub_one_of_pos hq_pos
      norm_num; linarith
    have hS_eq : S = δ ^ 2 * (q ^ 4 - 1) := by rw [hq4]; dsimp only [v]; field_simp [hδ.ne']; ring
    have hsqrt_denom : Real.sqrt (δ ^ 2 + S) = δ * q ^ 2 := by
      rw [show δ ^ 2 + S = δ ^ 2 * v by dsimp only [v]; field_simp [hδ.ne'],
        Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le, hq2]
    have hlhs_ge : c_lhs * δ * (q ^ 2 - 1) ≤ c_lhs * (S / Real.sqrt (δ ^ 2 + S)) := by
      rw [hsqrt_denom, hS_eq, show δ ^ 2 * (q ^ 4 - 1) / (δ * q ^ 2) = δ * (q ^ 2 - 1 / q ^ 2) by
        field_simp [hδ.ne', hq_pos.ne']]
      have hinv_le : 1 / q ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      nlinarith [mul_pos hc hδ]
    have hquad : c_lhs * δ * (q ^ 2 - 1) ≤ C₀' + 4 * C₁ * q :=
      hlhs_ge.trans ((hbound T).trans (by
        linarith [le_max_left C₀ 0, mul_le_mul_of_nonneg_left hlog_v hC₁]))
    have hq_le : q ≤ Bq := by
      by_contra hq_gt; push Not at hq_gt
      have h1 : (4 * C₁ + C₀') / (c_lhs * δ) + 2 < q := (le_max_right 1 _).trans_lt hq_gt
      have h2 := (div_lt_iff₀ (mul_pos hc hδ)).mp (by linarith :
        (4 * C₁ + C₀') / (c_lhs * δ) < q - 2)
      have hmul_q := mul_lt_mul_of_pos_right
        (by linarith : 4 * C₁ + C₀' + 2 * (c_lhs * δ) < c_lhs * δ * q) hq_pos
      nlinarith [le_max_right C₀ 0, mul_pos hc hδ]
    rw [hS_eq]; nlinarith [pow_le_pow_left₀ hq_pos.le hq_le 4, sq_nonneg δ]
  refine summable_of_sum_range_le (c := δ ^ 2 * Bq ^ 4)
      (fun k ↦ sq_nonneg ‖gradient f (x k)‖) fun m ↦ ?_
  cases m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ m => rw [← gradNormSqSum_def]; exact hS_bdd m

/-! ### 4. First-Order Convexity Helpers and the Unified Convergence Equivalence -/

private theorem sub_le_inner_gradient_of_convexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f x - f y ≤ ⟪gradient f x, x - y⟫_ℝ := by
  let L : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) := AffineMap.lineMap x y
  have hderiv : HasDerivAt (f ∘ L) ⟪gradient f x, y - x⟫_ℝ 0 := by
    have hL : HasDerivAt L (y - x) 0 := by
      have heq : (L : ℝ → EuclideanSpace ℝ (Fin n)) = fun t ↦ t • (y - x) + x := by
        ext t i; simp only [L, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]; ring
      rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).add_const x
    have hcomp := (hdiff (L 0)).hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 hL
    rw [show L 0 = x by simp [L]] at hcomp
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hslope := (hconv.comp_affineMap L).deriv_le_slope (mem_univ 0) (mem_univ 1) zero_lt_one
    hderiv.differentiableAt
  rw [hderiv.deriv, slope_def_field, show (f ∘ L) 0 = f x by simp [L],
    show (f ∘ L) 1 = f y by simp [L], sub_zero, div_one] at hslope
  have hneg : ⟪gradient f x, y - x⟫_ℝ = -⟪gradient f x, x - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  linarith

private theorem mem_argMinSet_of_gradient_eq_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    {z : EuclideanSpace ℝ (Fin n)} (hz : gradient f z = 0) : z ∈ argMinSet f := by
  rw [mem_argMinSet_iff]; intro y
  have h := sub_le_inner_gradient_of_convexOn hconv hdiff z y
  rw [hz, inner_zero_left] at h; linarith

private theorem summable_grad_sq_of_isBounded {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hloc : HasLocallyLipschitzGrad f) (hmin : (argMinSet f).Nonempty)
    (variant : AdaGradVariant) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hbdd : Bornology.IsBounded (Set.range (adaGradIter variant f δ η x₀))) :
    Summable (fun k ↦ ‖gradient f (adaGradIter variant f δ η x₀ k)‖ ^ 2) := by
  set x := adaGradIter variant f δ η x₀
  rw [hasLocallyLipschitzGrad_iff] at hloc; obtain ⟨hdiff, hllip⟩ := hloc
  obtain ⟨x_star, hx_star⟩ := hmin; obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R : ℝ := max R₀ 0; let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hx_mem : ∀ k, x k ∈ B := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₀ (x k) (mem_range_self k)).trans (le_max_left R₀ 0)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R) hllip.locallyLipschitzOn
  have hlip_B : ∀ u ∈ B, ∀ v ∈ B, ‖gradient f u - gradient f v‖ ≤ (K : ℝ) * ‖u - v‖ :=
    fun u hu v hv ↦ by
      simpa only [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hK) u hu v hv
  have hstep : ∀ k,
      η * ⟪gradient f (x k), (adaGradPrecond variant f δ η x₀ k).toEuclideanLin
          (gradient f (x k))⟫_ℝ ≤ (f (x k) - f (x (k + 1))) +
        (η ^ 2 * (K : ℝ) / 2) *
          ⟪gradient f (x k), (adaGradAccumulator variant f δ η x₀ k)⁻¹.toEuclideanLin
            (gradient f (x k))⟫_ℝ := fun k ↦ by
    have hdesc := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) (fun z _ ↦ hdiff z) hlip_B
      (hx_mem k) (hx_mem (k + 1))
    have hlin : ⟪gradient f (x k), x (k + 1) - x k⟫_ℝ =
        -η * ⟪gradient f (x k), (adaGradPrecond variant f δ η x₀ k).toEuclideanLin
          (gradient f (x k))⟫_ℝ := by
      rw [show x (k + 1) - x k =
          -(η • (adaGradPrecond variant f δ η x₀ k).toEuclideanLin (gradient f (x k))) by
          dsimp only [x]; rw [adaGradIter_succ, sub_sub_cancel_left],
        inner_neg_right, inner_smul_right]; ring
    rw [hlin, norm_adaGradIter_succ_sub_sq variant f hδ η x₀ k] at hdesc; linarith
  refine summable_grad_sq_of_div_sqrt_le_add_log hδ hη
    (C₀ := f x₀ - f x_star) (C₁ := (η ^ 2 * (K : ℝ) / 2) * (n : ℝ)) (by positivity) fun T ↦ ?_
  have hsum_step := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (T + 1)) ↦ hstep k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  have htele : ∑ k ∈ Finset.range (T + 1), (f (x k) - f (x (k + 1))) = f x₀ - f (x (T + 1)) := by
    have hx0 : x 0 = x₀ := adaGradIter_zero variant f δ η x₀
    rw [← hx0]; clear hsum_step; induction T with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hf_min : f x_star ≤ f (x (T + 1)) := mem_argMinSet_iff.mp hx_star (x (T + 1))
  have hlhs := mul_le_mul_of_nonneg_left
    (gradNormSqSum_div_sqrt_le_sum_inner_adaGradPrecond variant f hδ η x₀ T) hη.le
  have hrhs := mul_le_mul_of_nonneg_left
    (sum_inner_adaGradAccumulator_inv_le variant f hδ η x₀ T)
    (by positivity : 0 ≤ η ^ 2 * (K : ℝ) / 2)
  linarith

private theorem tendsto_adaGradIter_of_summable_grad_sq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hloc : HasLocallyLipschitzGrad f) (hmin : (argMinSet f).Nonempty)
    (variant : AdaGradVariant) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hsum : Summable (fun k ↦ ‖gradient f (adaGradIter variant f δ η x₀ k)‖ ^ 2)) :
    ∃ x_star ∈ argMinSet f, Tendsto (adaGradIter variant f δ η x₀) atTop (𝓝 x_star) := by
  set x := adaGradIter variant f δ η x₀
  rw [hasLocallyLipschitzGrad_iff] at hloc; obtain ⟨hdiff, hllip⟩ := hloc
  let Gprev := adaGradPrevAccumulator variant f δ η x₀
  let S_inf : ℝ := ∑' k, ‖gradient f (x k)‖ ^ 2
  have hGprev_mono : ∀ k, (Gprev (k + 1) - Gprev k).PosSemidef := fun k ↦ by
    change (adaGradAccumulator variant f δ η x₀ k - Gprev k).PosSemidef
    rw [adaGradAccumulator_eq_prev_add, add_sub_cancel_left]
    exact posSemidef_adaGradGradMatrix variant _
  have hGprev_norm : ∀ k, ‖Gprev k‖ ≤ δ ^ 2 + S_inf := fun k ↦ by
    cases k with
    | zero =>
      dsimp only [Gprev]; rw [adaGradPrevAccumulator_zero]
      have hS_nn : 0 ≤ S_inf := tsum_nonneg fun _ ↦ sq_nonneg _
      have h1 : ‖(δ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ δ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ)]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℝ) 0, norm_zero, mul_zero]
          exact sq_nonneg δ
        · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn; simp
      linarith
    | succ k =>
      have hpart : gradNormSqSum f x k ≤ S_inf := by
        rw [gradNormSqSum_def]
        exact hsum.sum_le_tsum (Finset.range (k + 1)) fun _ _ ↦ sq_nonneg _
      exact (norm_adaGradAccumulator_le variant f δ η x₀ k).trans (by linarith)
  obtain ⟨G_inf, hG_lim, -, -⟩ := tendsto_of_monotone_posSemidef_norm_le
    (isHermitian_adaGradPrevAccumulator variant f δ η x₀) hGprev_mono hGprev_norm
  let W : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ CFC.sqrt (Gprev k)
  obtain ⟨hW_raw, -, hW_lim⟩ := tendsto_cfcSqrt_of_sub_smul_posSemidef (sq_pos_of_pos hδ)
    (posSemidef_adaGradPrevAccumulator_sub_smul_one variant f δ η x₀) hG_lim
  have hW : IsUniformlyPosDef δ W := by rwa [Real.sqrt_sq hδ.le] at hW_raw
  have hW_diff_sum : Summable (fun k ↦ ‖W (k + 1) - W k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hsum.mul_left (1 / (2 * δ)))
    have hlip := norm_cfcSqrt_sub_le (sq_pos_of_pos hδ)
      (posSemidef_adaGradPrevAccumulator_sub_smul_one variant f δ η x₀ (k + 1))
      (posSemidef_adaGradPrevAccumulator_sub_smul_one variant f δ η x₀ k)
    rw [Real.sqrt_sq hδ.le, show Gprev (k + 1) - Gprev k =
        adaGradGradMatrix variant (gradient f (x k)) by
      change adaGradAccumulator variant f δ η x₀ k - Gprev k = _
      rw [adaGradAccumulator_eq_prev_add, add_sub_cancel_left]] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (norm_adaGradGradMatrix_le variant _)
      (by positivity))
  let ε : ℕ → ℝ := fun k ↦ η ^ 2 * ⟪gradient f (x k),
    (adaGradPrecond variant f δ η x₀ k).toEuclideanLin (gradient f (x k))⟫_ℝ
  have hε_nn : ∀ k, 0 ≤ ε k := fun k ↦ by
    dsimp only [ε]
    have hpsd := (posDef_adaGradPrecond variant f hδ η x₀ k).posSemidef
    rw [← Matrix.weightedNorm_sq_of_posSemidef hpsd]; positivity
  have hε_sum : Summable ε := by
    refine Summable.of_nonneg_of_le hε_nn (fun k ↦ ?_) (hsum.mul_left (η ^ 2 * (1 / δ)))
    dsimp only [ε]; set Γ := adaGradPrecond variant f δ η x₀ k; set g := gradient f (x k)
    have hnorm_Γ : ‖Γ.toEuclideanLin g‖ ≤ (1 / δ) * ‖g‖ := by
      rw [← Matrix.toEuclideanCLM_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        exact mul_le_mul_of_nonneg_right (norm_adaGradPrecond_le variant f hδ η x₀ k)
          (norm_nonneg g))
    have hinner : ⟪g, Γ.toEuclideanLin g⟫_ℝ ≤ (1 / δ) * ‖g‖ ^ 2 :=
      (real_inner_le_norm g _).trans
        ((mul_le_mul_of_nonneg_left hnorm_Γ (norm_nonneg g)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hinner (sq_nonneg η)).trans_eq (by ring)
  have hFejer : IsVarMetricQuasiFejer (argMinSet f) W x := by
    refine hW.isVarMetricQuasiFejer_of_summable_norm_sub hW_diff_sum fun z hz ↦
      ⟨ε, hε_nn, hε_sum, fun k ↦ ?_⟩
    set u := x k - z; set g := gradient f (x k)
    set Γ := adaGradPrecond variant f δ η x₀ k; set d := Γ.toEuclideanLin g
    have hstep_u : x (k + 1) - z = u - η • d := by
      dsimp only [x, u, d, Γ, g]; rw [adaGradIter_succ, sub_right_comm]
    have hW1_psd : (W (k + 1)).PosSemidef := hW.posSemidef (k + 1)
    have hW1_herm : (W (k + 1)).IsHermitian := hW.isHermitian (k + 1)
    have hWd : (W (k + 1)).toEuclideanLin d = g := by
      rw [show W (k + 1) = CFC.sqrt (adaGradAccumulator variant f δ η x₀ k) by simp [W, Gprev]]
      dsimp only [d, Γ]
      let S := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (adaGradAccumulator variant f δ η x₀ k))
      let P := Matrix.toEuclideanCLM (𝕜 := ℝ) (adaGradPrecond variant f δ η x₀ k)
      have hcomp : S * P = 1 := by
        rw [← map_mul, sqrt_mul_adaGradPrecond variant f hδ η x₀ k, map_one]
      have hmul : S (P g) = g := by simpa using DFunLike.congr_fun hcomp g
      simpa only [S, P, Matrix.toEuclideanCLM_apply] using hmul
    have hexpand : Matrix.weightedNorm (W (k + 1)) (x (k + 1) - z) ^ 2 =
        Matrix.weightedNorm (W (k + 1)) u ^ 2 - 2 * η * ⟪g, u⟫_ℝ + ε k := by
      rw [hstep_u, Matrix.weightedNorm_sq_of_posSemidef hW1_psd (u - η • d),
        Matrix.weightedNorm_sq_of_posSemidef hW1_psd u,
        map_sub, map_smul, hWd, inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [← inner_toEuclideanLin_symm_of_isHermitian hW1_herm d u, hWd, real_inner_comm u g]
      dsimp only [ε, d, g, Γ]; rw [real_inner_comm (Γ.toEuclideanLin g) g]; ring
    have hconv_nn : 0 ≤ ⟪g, u⟫_ℝ := by
      have h1 := mem_argMinSet_iff.mp hz (x k)
      have h2 := sub_le_inner_gradient_of_convexOn hconv hdiff (x k) z
      linarith
    rw [hexpand]; nlinarith [hη.le]
  rw [hFejer.exists_mem_and_tendsto_iff_mapClusterPt_mem hW_lim hmin]
  intro z hz; obtain ⟨φ, hφ, hz_sub⟩ := hz.tendsto_subseq
  have hgrad_lim : Tendsto (fun m ↦ ‖gradient f (x (φ m))‖ ^ 2) atTop (𝓝 (‖gradient f z‖ ^ 2)) :=
    (((continuous_norm.pow 2).tendsto _).comp (hllip.continuous.tendsto z)).comp hz_sub
  have hgrad_zero : Tendsto (fun m ↦ ‖gradient f (x (φ m))‖ ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero.comp hφ.tendsto_atTop
  have hgz : gradient f z = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hgrad_lim hgrad_zero))
  exact mem_argMinSet_of_gradient_eq_zero hconv hdiff hgz

/-- **Unified sequential convergence equivalence for AdaGrad**: for any convex objective
`f : EuclideanSpace ℝ (Fin n) → ℝ` with locally Lipschitz gradient, nonempty global minimizer set,
and parameters `δ > 0`, `η > 0`, the following three properties of the iterate sequence
`x_k = adaGradIter variant f δ η x₀ k` are equivalent for all three AdaGrad variants:
1. `x_k` converges to a global minimizer `x_star ∈ argMinSet f`.
2. The iterate range `Set.range x` is bounded.
3. The squared gradient norm sequence `k ↦ ‖gradient f (x_k)‖ ^ 2` is summable. -/
theorem unified_framework_tfae {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hloc : HasLocallyLipschitzGrad f)
    (hmin : (argMinSet f).Nonempty) (variant : AdaGradVariant) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (x₀ : EuclideanSpace ℝ (Fin n)) :
    List.TFAE
      [∃ x_star ∈ argMinSet f, Tendsto (adaGradIter variant f δ η x₀) atTop (𝓝 x_star),
       Bornology.IsBounded (Set.range (adaGradIter variant f δ η x₀)),
       Summable (fun k ↦ ‖gradient f (adaGradIter variant f δ η x₀ k)‖ ^ 2)] := by
  tfae_have 1 → 2 := fun ⟨_, _, hlim⟩ ↦ Metric.isBounded_range_of_tendsto _ hlim
  tfae_have 2 → 3 := summable_grad_sq_of_isBounded hloc hmin variant hδ hη x₀
  tfae_have 3 → 1 := tendsto_adaGradIter_of_summable_grad_sq hconv hloc hmin variant hδ hη x₀
  tfae_finish

/-- Iterate convergence of AdaGrad to a global minimizer is equivalent to boundedness of the
iterate trajectory for convex objectives with locally Lipschitz gradients. -/
theorem tendsto_adaGradIter_iff_isBounded {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hloc : HasLocallyLipschitzGrad f)
    (hmin : (argMinSet f).Nonempty) (variant : AdaGradVariant) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∃ x_star ∈ argMinSet f, Tendsto (adaGradIter variant f δ η x₀) atTop (𝓝 x_star)) ↔
      Bornology.IsBounded (Set.range (adaGradIter variant f δ η x₀)) :=
  ⟨fun ⟨_, _, hlim⟩ ↦ Metric.isBounded_range_of_tendsto _ hlim, fun hbdd ↦
    tendsto_adaGradIter_of_summable_grad_sq hconv hloc hmin variant hδ hη x₀
      (summable_grad_sq_of_isBounded hloc hmin variant hδ hη x₀ hbdd)⟩

/-- Boundedness of the AdaGrad iterate trajectory is equivalent to summability of squared gradient
norms for convex objectives with locally Lipschitz gradients. -/
theorem isBounded_adaGradIter_iff_summable_grad_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hloc : HasLocallyLipschitzGrad f)
    (hmin : (argMinSet f).Nonempty) (variant : AdaGradVariant) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Bornology.IsBounded (Set.range (adaGradIter variant f δ η x₀)) ↔
      Summable (fun k ↦ ‖gradient f (adaGradIter variant f δ η x₀ k)‖ ^ 2) :=
  ⟨summable_grad_sq_of_isBounded hloc hmin variant hδ hη x₀, fun hsum ↦
    let ⟨_, _, hlim⟩ := tendsto_adaGradIter_of_summable_grad_sq hconv hloc hmin variant hδ hη x₀
      hsum
    Metric.isBounded_range_of_tendsto _ hlim⟩

/-- Iterate convergence of AdaGrad to a global minimizer is equivalent to summability of squared
gradient norms for convex objectives with locally Lipschitz gradients. -/
theorem tendsto_adaGradIter_iff_summable_grad_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hloc : HasLocallyLipschitzGrad f)
    (hmin : (argMinSet f).Nonempty) (variant : AdaGradVariant) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∃ x_star ∈ argMinSet f, Tendsto (adaGradIter variant f δ η x₀) atTop (𝓝 x_star)) ↔
      Summable (fun k ↦ ‖gradient f (adaGradIter variant f δ η x₀ k)‖ ^ 2) :=
  ⟨fun ⟨_, _, hlim⟩ ↦ summable_grad_sq_of_isBounded hloc hmin variant hδ hη x₀
      (Metric.isBounded_range_of_tendsto _ hlim),
    tendsto_adaGradIter_of_summable_grad_sq hconv hloc hmin variant hδ hη x₀⟩

end Papers.arxiv_2608_00482
end
