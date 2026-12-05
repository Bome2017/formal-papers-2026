module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_03553.EtaTrick
public import Papers.arxiv_2606_03553.Procrustes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Ridge Subproblem and Complete AdvPCA Iteration (`arXiv:2606.03553v1`)

This module formalizes the weighted ridge regression subproblem induced by the variational
$\eta$-trick, majorization-minimization descent for both the exact and $\varepsilon$-stabilized
alternating updates, and the complete Adversarial PCA initialization and outer-loop iteration in
David Vävinggren, Francis Bach, André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro,
*A Robust Optimization Approach to Sparse Principal Component Analysis* (`arXiv:2606.03553v1`).

## Main declarations

* `etaSampleWeights`, `etaRidgeWeights`, `weightedRidgeObj`, `weightedRidgeMatrix`,
  `weightedRidgeRhs`, `weightedRidgeSol`, `etaTrickJointObj_eq_weightedRidgeObj`,
  `weightedRidgeObj_one_one`, `weightedRidgeMatrix_posSemidef`, `weightedRidgeMatrix_posDef`,
  `strictConvexOn_weightedRidgeObj`, `isMinOn_weightedRidgeObj_iff_normalEq`,
  `isMinOn_weightedRidgeSol`, `isMinOn_weightedRidgeObj_iff_eq_sol`,
  `existsUnique_min_weightedRidgeObj`: weighted ridge reformulation, positive definiteness, strict
  convexity, and unique closed-form normal-equation solution.
* `etaTrickStep`, `advPCARisk_le_of_isMinOn_weightedRidgeObj`,
  `advPCARisk_lt_of_isMinOn_weightedRidgeObj_of_ne`, `advPCARisk_etaTrickStep_le`,
  `advPCARisk_etaTrickStep_lt_iff_ne`, `etaTrickSmoothStep`, `isMinOn_etaTrickSmoothStep`,
  `isMinOn_weightedRidgeObj_smooth_iff_eq`, `advPCARisk_etaTrickSmoothStep_le`: exact and
  $\varepsilon$-smoothed alternating minimization updates and quantitative descent bounds.
* `advPCAInitDecoder`, `advPCAInitDecoder_mem_stiefel`, `advPCAEncoderStep`,
  `advPCAClosedFormObj_advPCAEncoderStep_le`, `advPCAObj_advPCAEncoderStep_le`,
  `advPCAEncoderSmoothStep`, `advPCAClosedFormObj_advPCAEncoderSmoothStep_le`, `advPCAOuterIter`,
  `advPCAOuterStep_spec`, `advPCAOuterIter_spec`: SVD initialization, columnwise encoder updates,
  and complete outer-loop Adversarial PCA step with hyperrectangle maximization, Procrustes
  optimality, and smoothed Stiefel projection guarantees.
* `exists_nontrivial_etaTrick_witness`: explicit non-degenerate $2 \times 2$ witness.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`),
Section 4.2 (Algorithm 1), Appendix A.3 (Algorithm 2), Appendix A.4, and Appendix B.7:
* Algorithm 2 and Appendix B.7:
  `etaSampleWeights`, `etaRidgeWeights`, `weightedRidgeObj`, `weightedRidgeMatrix`,
  `weightedRidgeRhs`, `weightedRidgeSol`, `etaTrickStep`, `etaTrickJointObj_eq_weightedRidgeObj`,
  `weightedRidgeObj_one_one`, `weightedRidgeMatrix_posDef`, `strictConvexOn_weightedRidgeObj`,
  `isMinOn_weightedRidgeObj_iff_normalEq`, `existsUnique_min_weightedRidgeObj`,
  `advPCARisk_le_of_isMinOn_weightedRidgeObj`, `advPCARisk_lt_of_isMinOn_weightedRidgeObj_of_ne`,
  `advPCARisk_etaTrickStep_le`, `advPCARisk_etaTrickStep_lt_iff_ne`.
* Appendix A.3 (L713 denominator stabilization):
  `etaTrickSmoothStep`, `isMinOn_etaTrickSmoothStep`, `isMinOn_weightedRidgeObj_smooth_iff_eq`,
  `advPCARisk_etaTrickSmoothStep_le`, `advPCAEncoderSmoothStep`,
  `advPCAClosedFormObj_advPCAEncoderSmoothStep_le`.
* Section 4.2 Algorithm 1 (lines 376--400):
  `advPCAInitDecoder`, `advPCAInitDecoder_mem_stiefel`, `advPCAEncoderStep`,
  `advPCAClosedFormObj_advPCAEncoderStep_le`, `advPCAObj_advPCAEncoderStep_le`, `advPCAOuterIter`,
  `advPCAOuterStep_spec`, `advPCAOuterIter_spec`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03553

/-! ### 1. Weighted ridge regression subproblem -/

/-- Sample observation weights $w_i = 1 / \eta_0^{(i)}$ induced by $\eta_0$. -/
def etaSampleWeights {n : ℕ} (η₀ : Fin n → ℝ) : Fin n → ℝ := fun i ↦ 1 / η₀ i

@[simp, grind =]
lemma etaSampleWeights_apply {n : ℕ} (η₀ : Fin n → ℝ) (i : Fin n) :
    etaSampleWeights η₀ i = 1 / η₀ i := rfl

/-- Coordinate ridge penalty weights $\gamma_\ell = \delta^2 \sum_{i=1}^n 1 / \eta_\ell^{(i)}$. -/
def etaRidgeWeights {n d : ℕ} (δ : ℝ) (η : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun ℓ ↦ δ ^ 2 * ∑ i : Fin n, 1 / η i ℓ

@[simp, grind =]
lemma etaRidgeWeights_apply {n d : ℕ} (δ : ℝ) (η : Fin n → Fin d → ℝ) (ℓ : Fin d) :
    etaRidgeWeights δ η ℓ = δ ^ 2 * ∑ i : Fin n, 1 / η i ℓ := rfl

/-- Sample weights $w_i = 1 / \eta_0^{(i)}$ are strictly positive on `posSimplexSplitSet n d`. -/
lemma etaSampleWeights_pos {n d : ℕ} {η₀ : Fin n → ℝ} {η : Fin n → Fin d → ℝ}
    (hη : (η₀, η) ∈ posSimplexSplitSet n d) (i : Fin n) : 0 < etaSampleWeights η₀ i :=
  one_div_pos.mpr (mem_posSimplexSplitSet_iff.mp hη i).1

/-- Coordinate ridge weights $\gamma_\ell$ are nonnegative on `posSimplexSplitSet n d`. -/
lemma etaRidgeWeights_nonneg {n d : ℕ} (δ : ℝ) {η₀ : Fin n → ℝ} {η : Fin n → Fin d → ℝ}
    (hη : (η₀, η) ∈ posSimplexSplitSet n d) (ℓ : Fin d) : 0 ≤ etaRidgeWeights δ η ℓ :=
  mul_nonneg (sq_nonneg δ) (Finset.sum_nonneg fun i _ ↦
    one_div_nonneg.mpr ((mem_posSimplexSplitSet_iff.mp hη i).2.1 ℓ).le)

/-- Coordinate ridge weights $\gamma_\ell$ are strictly positive when $n > 0$ and $\delta > 0$. -/
lemma etaRidgeWeights_pos {n d : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {η₀ : Fin n → ℝ} {η : Fin n → Fin d → ℝ} (hη : (η₀, η) ∈ posSimplexSplitSet n d)
    (ℓ : Fin d) : 0 < etaRidgeWeights δ η ℓ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact mul_pos (pow_pos hδ 2) (Finset.sum_pos
    (fun i _ ↦ one_div_pos.mpr ((mem_posSimplexSplitSet_iff.mp hη i).2.1 ℓ)) Finset.univ_nonempty)

/-- Weighted ridge regression objective
$\sum_{i=1}^n w_i (\alpha^\top x_i - \beta^\top x_i)^2 +
\sum_{\ell=1}^d \gamma_\ell \beta_\ell^2$. -/
def weightedRidgeObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (w : Fin n → ℝ) (γ : Fin d → ℝ) (β : Fin d → ℝ) : ℝ :=
  (∑ i : Fin n, w i * (α ⬝ᵥ X i - β ⬝ᵥ X i) ^ 2) + ∑ ℓ : Fin d, γ ℓ * β ℓ ^ 2

lemma weightedRidgeObj_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (w : Fin n → ℝ) (γ : Fin d → ℝ) (β : Fin d → ℝ) :
    weightedRidgeObj X α w γ β =
      (∑ i : Fin n, w i * (α ⬝ᵥ X i - β ⬝ᵥ X i) ^ 2) + ∑ ℓ : Fin d, γ ℓ * β ℓ ^ 2 := rfl

/-- **Equivalence of the joint variational objective and weighted ridge regression.** -/
theorem etaTrickJointObj_eq_weightedRidgeObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (δ : ℝ) (β : Fin d → ℝ) (η₀ : Fin n → ℝ) (η : Fin n → Fin d → ℝ) :
    etaTrickJointObj X α δ β η₀ η =
      weightedRidgeObj X α (etaSampleWeights η₀) (etaRidgeWeights δ η) β := by
  rw [etaTrickJointObj_def, weightedRidgeObj_def]
  simp_rw [etaTrickSampleObj_def, etaSampleWeights_apply, etaRidgeWeights_apply,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Unit-weight initialization identity.** At unit weights $w_i = 1$ and $\gamma_\ell = 1$,
`weightedRidgeObj` reduces to $\|X \alpha - X \beta\|_2^2 + \|\beta\|_2^2$. -/
theorem weightedRidgeObj_one_one {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α β : Fin d → ℝ) :
    weightedRidgeObj X α (fun _ ↦ 1) (fun _ ↦ 1) β =
      l2VecNormSq (X *ᵥ α - X *ᵥ β) + l2VecNormSq β := by
  rw [weightedRidgeObj_def, l2VecNormSq_def, l2VecNormSq_def]
  exact congrArg₂ _
    (Finset.sum_congr rfl fun i _ ↦ by simp only [one_mul, Pi.sub_apply, Matrix.mulVec,
      dotProduct_comm]) (by simp)

/-- Normal matrix $X^\top \mathrm{diag}(w) X + \mathrm{diag}(\gamma)$ of the weighted ridge
subproblem. -/
def weightedRidgeMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (w : Fin n → ℝ) (γ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Xᵀ * Matrix.diagonal w * X + Matrix.diagonal γ

lemma weightedRidgeMatrix_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (w : Fin n → ℝ) (γ : Fin d → ℝ) :
    weightedRidgeMatrix X w γ = Xᵀ * Matrix.diagonal w * X + Matrix.diagonal γ := rfl

/-- Right-hand side vector $X^\top \mathrm{diag}(w) X \alpha$ of the normal equations. -/
def weightedRidgeRhs {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (w : Fin n → ℝ) : Fin d → ℝ :=
  Xᵀ *ᵥ (Matrix.diagonal w *ᵥ (X *ᵥ α))

lemma weightedRidgeRhs_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (w : Fin n → ℝ) :
    weightedRidgeRhs X α w = Xᵀ *ᵥ (Matrix.diagonal w *ᵥ (X *ᵥ α)) := rfl

/-- Symmetry of `weightedRidgeMatrix`. -/
lemma isSymm_weightedRidgeMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (w : Fin n → ℝ) (γ : Fin d → ℝ) : (weightedRidgeMatrix X w γ).IsSymm := by
  rw [Matrix.IsSymm, weightedRidgeMatrix_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Quadratic form evaluation $v^\top (X^\top \mathrm{diag}(w) X + \mathrm{diag}(\gamma)) v$. -/
lemma dotProduct_weightedRidgeMatrix_mulVec {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (w : Fin n → ℝ) (γ : Fin d → ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ (weightedRidgeMatrix X w γ *ᵥ v) =
      (∑ i : Fin n, w i * (v ⬝ᵥ X i) ^ 2) + ∑ ℓ : Fin d, γ ℓ * v ℓ ^ 2 := by
  rw [weightedRidgeMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    ← Matrix.mulVec_mulVec]
  congr 1
  · change ∑ i : Fin n, (X *ᵥ v) i * (Matrix.diagonal w *ᵥ (X *ᵥ v)) i = _
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_diagonal, show (X *ᵥ v) i = v ⬝ᵥ X i from dotProduct_comm (X i) v]; ring
  · change ∑ ℓ : Fin d, v ℓ * (Matrix.diagonal γ *ᵥ v) ℓ = _
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Matrix.mulVec_diagonal]; ring

private lemma dotProduct_weightedRidgeRhs {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (w : Fin n → ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ weightedRidgeRhs X α w = ∑ i : Fin n, w i * (α ⬝ᵥ X i) * (v ⬝ᵥ X i) := by
  rw [weightedRidgeRhs_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  change ∑ i : Fin n, (X *ᵥ v) i * (Matrix.diagonal w *ᵥ (X *ᵥ α)) i = _
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mulVec_diagonal, show (X *ᵥ v) i = v ⬝ᵥ X i from dotProduct_comm (X i) v,
      show (X *ᵥ α) i = α ⬝ᵥ X i from dotProduct_comm (X i) α]; ring

private lemma weightedRidgeObj_eq_quad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (w : Fin n → ℝ) (γ : Fin d → ℝ) (β : Fin d → ℝ) :
    weightedRidgeObj X α w γ β =
      (∑ i : Fin n, w i * (α ⬝ᵥ X i) ^ 2) - 2 * (β ⬝ᵥ weightedRidgeRhs X α w) +
        β ⬝ᵥ (weightedRidgeMatrix X w γ *ᵥ β) := by
  rw [weightedRidgeObj_def, dotProduct_weightedRidgeRhs, dotProduct_weightedRidgeMatrix_mulVec]
  have hsum : ∑ i : Fin n, w i * (α ⬝ᵥ X i - β ⬝ᵥ X i) ^ 2 =
      (∑ i : Fin n, w i * (α ⬝ᵥ X i) ^ 2) - 2 * (∑ i : Fin n, w i * (α ⬝ᵥ X i) * (β ⬝ᵥ X i)) +
        ∑ i : Fin n, w i * (β ⬝ᵥ X i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Positive semidefiniteness of `weightedRidgeMatrix`** for $w_i \ge 0$ and
$\gamma_\ell \ge 0$. -/
theorem weightedRidgeMatrix_posSemidef {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {w : Fin n → ℝ} {γ : Fin d → ℝ} (hw : ∀ i : Fin n, 0 ≤ w i) (hγ : ∀ ℓ : Fin d, 0 ≤ γ ℓ) :
    (weightedRidgeMatrix X w γ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedRidgeMatrix X w γ)) fun v ↦ ?_
  rw [star_trivial, dotProduct_weightedRidgeMatrix_mulVec]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))
    (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hγ ℓ) (sq_nonneg _))

/-- **Positive definiteness of `weightedRidgeMatrix`** for $w_i \ge 0$ and $\gamma_\ell > 0$. -/
theorem weightedRidgeMatrix_posDef {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {w : Fin n → ℝ} {γ : Fin d → ℝ} (hw : ∀ i : Fin n, 0 ≤ w i) (hγ : ∀ ℓ : Fin d, 0 < γ ℓ) :
    (weightedRidgeMatrix X w γ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedRidgeMatrix X w γ)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_weightedRidgeMatrix_mulVec]
  have hex : ∃ ℓ : Fin d, v ℓ ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨ℓ₀, hℓ₀⟩ := hex
  have h1 : 0 ≤ ∑ i : Fin n, w i * (v ⬝ᵥ X i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  have h2 : 0 < ∑ ℓ : Fin d, γ ℓ * v ℓ ^ 2 :=
    lt_of_lt_of_le (mul_pos (hγ ℓ₀) (sq_pos_of_ne_zero hℓ₀))
      (Finset.single_le_sum (fun ℓ _ ↦ mul_nonneg (hγ ℓ).le (sq_nonneg _)) (Finset.mem_univ ℓ₀))
  linarith

/-- **Exact quadratic expansion of `weightedRidgeObj` around any $\beta_0 \in \mathbb{R}^d$.** -/
theorem weightedRidgeObj_sub_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (w : Fin n → ℝ) (γ : Fin d → ℝ) (β β₀ : Fin d → ℝ) :
    weightedRidgeObj X α w γ β - weightedRidgeObj X α w γ β₀ =
      2 * ((β - β₀) ⬝ᵥ (weightedRidgeMatrix X w γ *ᵥ β₀ - weightedRidgeRhs X α w)) +
        (β - β₀) ⬝ᵥ (weightedRidgeMatrix X w γ *ᵥ (β - β₀)) := by
  set M := weightedRidgeMatrix X w γ
  have hsymm : β₀ ⬝ᵥ (M *ᵥ β) = β ⬝ᵥ (M *ᵥ β₀) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_weightedRidgeMatrix X w γ).eq, dotProduct_comm]
  rw [weightedRidgeObj_eq_quad X α w γ β, weightedRidgeObj_eq_quad X α w γ β₀]
  simp only [M, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsymm]; ring

/-- **Strict convexity of `weightedRidgeObj`** on $\mathbb{R}^d$ when $w_i \ge 0$ and
$\gamma_\ell > 0$. -/
theorem strictConvexOn_weightedRidgeObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {w : Fin n → ℝ} {γ : Fin d → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hγ : ∀ ℓ : Fin d, 0 < γ ℓ) :
    StrictConvexOn ℝ Set.univ (weightedRidgeObj X α w γ) := by
  have hpd := weightedRidgeMatrix_posDef X hw hγ
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set M := weightedRidgeMatrix X w γ
  have hsymm : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_weightedRidgeMatrix X w γ).eq, dotProduct_comm]
  have hgap : a • weightedRidgeObj X α w γ x + b • weightedRidgeObj X α w γ y -
      weightedRidgeObj X α w γ (a • x + b • y) = a * b * ((x - y) ⬝ᵥ (M *ᵥ (x - y))) := by
    rw [weightedRidgeObj_eq_quad X α w γ x, weightedRidgeObj_eq_quad X α w γ y,
      weightedRidgeObj_eq_quad X α w γ (a • x + b • y)]
    simp only [M, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, hsymm]
    rw [show b = 1 - a by linarith]; ring
  have hpos : 0 < (x - y) ⬝ᵥ (M *ᵥ (x - y)) := by
    simpa using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hxy)
  linarith [mul_pos (mul_pos ha hb) hpos]

/-- **Normal-equation characterization of global minimizers of `weightedRidgeObj`.** Under
$w_i \ge 0$ and $\gamma_\ell \ge 0$, $\beta_0$ globally minimizes `weightedRidgeObj X α w γ` iff
$(X^\top \mathrm{diag}(w) X + \mathrm{diag}(\gamma)) \beta_0 = X^\top \mathrm{diag}(w) X \alpha$. -/
theorem isMinOn_weightedRidgeObj_iff_normalEq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {w : Fin n → ℝ} {γ : Fin d → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hγ : ∀ ℓ : Fin d, 0 ≤ γ ℓ) (β₀ : Fin d → ℝ) :
    IsMinOn (weightedRidgeObj X α w γ) Set.univ β₀ ↔
      weightedRidgeMatrix X w γ *ᵥ β₀ = weightedRidgeRhs X α w := by
  set M := weightedRidgeMatrix X w γ
  set b := weightedRidgeRhs X α w
  constructor
  · intro hmin
    set g : Fin d → ℝ := M *ᵥ β₀ - b
    suffices hg : g = 0 from sub_eq_zero.mp hg
    by_contra hg_ne
    have hgg_pos : 0 < g ⬝ᵥ g := by
      have hex : ∃ ℓ : Fin d, g ℓ ≠ 0 := by
        by_contra hall; push Not at hall; exact hg_ne (funext hall)
      obtain ⟨ℓ₀, hℓ₀⟩ := hex; simp only [dotProduct]
      exact lt_of_lt_of_le (mul_self_pos.mpr hℓ₀)
        (Finset.single_le_sum (fun ℓ _ ↦ mul_self_nonneg (g ℓ)) (Finset.mem_univ ℓ₀))
    let t : ℝ := (g ⬝ᵥ g) / (|g ⬝ᵥ (M *ᵥ g)| + 1)
    have hden_pos : 0 < |g ⬝ᵥ (M *ᵥ g)| + 1 := by positivity
    have ht_pos : 0 < t := div_pos hgg_pos hden_pos
    have hle : weightedRidgeObj X α w γ β₀ ≤ weightedRidgeObj X α w γ (β₀ - t • g) :=
      hmin (Set.mem_univ _)
    have hexp := weightedRidgeObj_sub_eq X α w γ (β₀ - t • g) β₀
    rw [show β₀ - t • g - β₀ = -(t • g) by abel] at hexp
    simp only [neg_dotProduct, smul_dotProduct, Matrix.mulVec_neg, Matrix.mulVec_smul,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at hexp
    have htM : t * (g ⬝ᵥ (M *ᵥ g)) < g ⬝ᵥ g := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le) ?_
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      nlinarith [abs_nonneg (g ⬝ᵥ (M *ᵥ g))]
    nlinarith
  · intro heq β _
    change weightedRidgeObj X α w γ β₀ ≤ weightedRidgeObj X α w γ β
    have hnonneg : 0 ≤ (β - β₀) ⬝ᵥ (M *ᵥ (β - β₀)) := by
      simpa [M] using (weightedRidgeMatrix_posSemidef X hw hγ).dotProduct_mulVec_nonneg (β - β₀)
    have hexp := weightedRidgeObj_sub_eq X α w γ β β₀
    rw [heq, sub_self, dotProduct_zero, mul_zero, zero_add] at hexp; linarith

/-- Closed-form global minimizer
$(X^\top \mathrm{diag}(w) X + \mathrm{diag}(\gamma))^{-1} X^\top \mathrm{diag}(w) X \alpha$. -/
def weightedRidgeSol {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (w : Fin n → ℝ) (γ : Fin d → ℝ) : Fin d → ℝ :=
  (weightedRidgeMatrix X w γ)⁻¹ *ᵥ weightedRidgeRhs X α w

lemma weightedRidgeSol_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (w : Fin n → ℝ) (γ : Fin d → ℝ) :
    weightedRidgeSol X α w γ = (weightedRidgeMatrix X w γ)⁻¹ *ᵥ weightedRidgeRhs X α w := rfl

/-- Under $w_i \ge 0$ and $\gamma_\ell > 0$, `weightedRidgeSol` solves the normal equations. -/
theorem weightedRidgeMatrix_mulVec_weightedRidgeSol {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {w : Fin n → ℝ} {γ : Fin d → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hγ : ∀ ℓ : Fin d, 0 < γ ℓ) :
    weightedRidgeMatrix X w γ *ᵥ weightedRidgeSol X α w γ = weightedRidgeRhs X α w := by
  have hunit : IsUnit (weightedRidgeMatrix X w γ).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (weightedRidgeMatrix_posDef X hw hγ).isUnit
  rw [weightedRidgeSol_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Under $w_i \ge 0$ and $\gamma_\ell > 0$, `weightedRidgeSol` globally minimizes
`weightedRidgeObj`. -/
theorem isMinOn_weightedRidgeSol {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {w : Fin n → ℝ} {γ : Fin d → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hγ : ∀ ℓ : Fin d, 0 < γ ℓ) :
    IsMinOn (weightedRidgeObj X α w γ) Set.univ (weightedRidgeSol X α w γ) :=
  (isMinOn_weightedRidgeObj_iff_normalEq X α hw (fun ℓ ↦ (hγ ℓ).le) _).mpr
    (weightedRidgeMatrix_mulVec_weightedRidgeSol X α hw hγ)

/-- Under $w_i \ge 0$ and $\gamma_\ell > 0$, any $\beta \ne \beta_0$ has strictly larger
`weightedRidgeObj` than a global minimizer $\beta_0$. -/
theorem weightedRidgeObj_lt_of_isMinOn_of_ne {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {w : Fin n → ℝ} {γ : Fin d → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hγ : ∀ ℓ : Fin d, 0 < γ ℓ)
    {β₀ β : Fin d → ℝ} (hmin : IsMinOn (weightedRidgeObj X α w γ) Set.univ β₀) (hne : β ≠ β₀) :
    weightedRidgeObj X α w γ β₀ < weightedRidgeObj X α w γ β := by
  have heq := (isMinOn_weightedRidgeObj_iff_normalEq X α hw (fun ℓ ↦ (hγ ℓ).le) β₀).mp hmin
  have hpos : 0 < (β - β₀) ⬝ᵥ (weightedRidgeMatrix X w γ *ᵥ (β - β₀)) := by
    simpa using (weightedRidgeMatrix_posDef X hw hγ).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hexp := weightedRidgeObj_sub_eq X α w γ β β₀
  rw [heq, sub_self, dotProduct_zero, mul_zero, zero_add] at hexp; linarith

/-- Under $w_i \ge 0$ and $\gamma_\ell > 0$, $\beta$ globally minimizes `weightedRidgeObj X α w γ`
if and only if $\beta = \mathrm{weightedRidgeSol}(X, \alpha, w, \gamma)$. -/
theorem isMinOn_weightedRidgeObj_iff_eq_sol {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {w : Fin n → ℝ} {γ : Fin d → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hγ : ∀ ℓ : Fin d, 0 < γ ℓ) (β : Fin d → ℝ) :
    IsMinOn (weightedRidgeObj X α w γ) Set.univ β ↔ β = weightedRidgeSol X α w γ := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_weightedRidgeSol X α hw hγ⟩
  have h1 := (isMinOn_weightedRidgeObj_iff_normalEq X α hw (fun ℓ ↦ (hγ ℓ).le) β).mp hmin
  exact (weightedRidgeMatrix_posDef X hw hγ).mulVec_injective
    (h1.trans (weightedRidgeMatrix_mulVec_weightedRidgeSol X α hw hγ).symm)

/-- **Existence and uniqueness of the global weighted ridge minimizer** under $w_i \ge 0$ and
$\gamma_\ell > 0$. -/
theorem existsUnique_min_weightedRidgeObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {w : Fin n → ℝ} {γ : Fin d → ℝ}
    (hw : ∀ i : Fin n, 0 ≤ w i) (hγ : ∀ ℓ : Fin d, 0 < γ ℓ) :
    ∃! β : Fin d → ℝ, IsMinOn (weightedRidgeObj X α w γ) Set.univ β :=
  ⟨weightedRidgeSol X α w γ, isMinOn_weightedRidgeSol X α hw hγ,
    fun β hβ ↦ (isMinOn_weightedRidgeObj_iff_eq_sol X α hw hγ β).mp hβ⟩

/-! ### 2. Exact and smoothed alternating minimization descent -/

/-- **Majorization-minimization weak descent chain.** When $\delta > 0$, $\beta$ has nonzero sample
residuals and nonzero coordinates, and $\beta_{\mathrm{next}}$ minimizes the weighted ridge
objective at $(\mathrm{etaOptZero}, \mathrm{etaOptCoord})$, the empirical risk does not increase. -/
theorem advPCARisk_le_of_isMinOn_weightedRidgeObj {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {α β βNext : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hres : ∀ i : Fin n, α ⬝ᵥ X i ≠ β ⬝ᵥ X i) (hβ : ∀ ℓ : Fin d, β ℓ ≠ 0)
    (hmin : IsMinOn (weightedRidgeObj X α (etaSampleWeights (etaOptZero X α δ β))
      (etaRidgeWeights δ (etaOptCoord X α δ β))) Set.univ βNext) :
    advPCARisk X α δ βNext ≤
        etaTrickJointObj X α δ βNext (etaOptZero X α δ β) (etaOptCoord X α δ β) ∧
      etaTrickJointObj X α δ βNext (etaOptZero X α δ β) (etaOptCoord X α δ β) ≤
        etaTrickJointObj X α δ β (etaOptZero X α δ β) (etaOptCoord X α δ β) ∧
      etaTrickJointObj X α δ β (etaOptZero X α δ β) (etaOptCoord X α δ β) =
        advPCARisk X α δ β ∧
      advPCARisk X α δ βNext ≤ advPCARisk X α δ β := by
  have hmem := etaOpt_mem_posSimplexSplitSet hδ hres hβ
  have h1 := advPCARisk_le_etaTrickJointObj X α hδ.le βNext hmem
  have h2 : etaTrickJointObj X α δ βNext (etaOptZero X α δ β) (etaOptCoord X α δ β) ≤
      etaTrickJointObj X α δ β (etaOptZero X α δ β) (etaOptCoord X α δ β) := by
    rw [etaTrickJointObj_eq_weightedRidgeObj, etaTrickJointObj_eq_weightedRidgeObj]
    exact hmin (Set.mem_univ β)
  have h3 := etaTrickJointObj_etaOpt_eq_advPCARisk hδ hres hβ
  exact ⟨h1, h2, h3, by linarith⟩

/-- **Majorization-minimization strict descent.** If in addition $n > 0$ and
$\beta_{\mathrm{next}} \ne \beta$, then $\widehat{\mathcal{R}}_\delta(\beta_{\mathrm{next}}) <
\widehat{\mathcal{R}}_\delta(\beta)$ strictly. -/
theorem advPCARisk_lt_of_isMinOn_weightedRidgeObj_of_ne {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {α β βNext : Fin d → ℝ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hres : ∀ i : Fin n, α ⬝ᵥ X i ≠ β ⬝ᵥ X i) (hβ : ∀ ℓ : Fin d, β ℓ ≠ 0)
    (hmin : IsMinOn (weightedRidgeObj X α (etaSampleWeights (etaOptZero X α δ β))
      (etaRidgeWeights δ (etaOptCoord X α δ β))) Set.univ βNext)
    (hne : βNext ≠ β) : advPCARisk X α δ βNext < advPCARisk X α δ β := by
  have hmem := etaOpt_mem_posSimplexSplitSet hδ hres hβ
  have hw : ∀ i : Fin n, 0 ≤ etaSampleWeights (etaOptZero X α δ β) i :=
    fun i ↦ (etaSampleWeights_pos hmem i).le
  have hγ : ∀ ℓ : Fin d, 0 < etaRidgeWeights δ (etaOptCoord X α δ β) ℓ :=
    etaRidgeWeights_pos hn hδ hmem
  have h1 := advPCARisk_le_etaTrickJointObj X α hδ.le βNext hmem
  have h2 : etaTrickJointObj X α δ βNext (etaOptZero X α δ β) (etaOptCoord X α δ β) <
      etaTrickJointObj X α δ β (etaOptZero X α δ β) (etaOptCoord X α δ β) := by
    rw [etaTrickJointObj_eq_weightedRidgeObj, etaTrickJointObj_eq_weightedRidgeObj]
    exact weightedRidgeObj_lt_of_isMinOn_of_ne X α hw hγ hmin hne.symm
  linarith [etaTrickJointObj_etaOpt_eq_advPCARisk hδ hres hβ]

/-- Closed-form single alternating-minimization step updating $(\eta_0, \eta)$ at $\beta$ and
returning the unique weighted ridge minimizer. -/
def etaTrickStep {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) : Fin d → ℝ :=
  weightedRidgeSol X α
    (etaSampleWeights (etaOptZero X α δ β)) (etaRidgeWeights δ (etaOptCoord X α δ β))

lemma etaTrickStep_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ)
    (β : Fin d → ℝ) :
    etaTrickStep X α δ β = weightedRidgeSol X α
      (etaSampleWeights (etaOptZero X α δ β)) (etaRidgeWeights δ (etaOptCoord X α δ β)) := rfl

/-- **Monotonic risk decrease of `etaTrickStep`** for $n > 0$, $\delta > 0$, nonzero sample
residuals, and nonzero coordinates of $\beta$. -/
theorem advPCARisk_etaTrickStep_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {α β : Fin d → ℝ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hres : ∀ i : Fin n, α ⬝ᵥ X i ≠ β ⬝ᵥ X i) (hβ : ∀ ℓ : Fin d, β ℓ ≠ 0) :
    advPCARisk X α δ (etaTrickStep X α δ β) ≤ advPCARisk X α δ β := by
  have hmem := etaOpt_mem_posSimplexSplitSet hδ hres hβ
  exact (advPCARisk_le_of_isMinOn_weightedRidgeObj hδ hres hβ
    (isMinOn_weightedRidgeSol X α (fun i ↦ (etaSampleWeights_pos hmem i).le)
      (etaRidgeWeights_pos hn hδ hmem))).2.2.2

/-- **Exact characterization of strict risk decrease under `etaTrickStep`.** -/
theorem advPCARisk_etaTrickStep_lt_iff_ne {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {α β : Fin d → ℝ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hres : ∀ i : Fin n, α ⬝ᵥ X i ≠ β ⬝ᵥ X i) (hβ : ∀ ℓ : Fin d, β ℓ ≠ 0) :
    advPCARisk X α δ (etaTrickStep X α δ β) < advPCARisk X α δ β ↔
      etaTrickStep X α δ β ≠ β := by
  refine ⟨fun hlt heq ↦ lt_irrefl _ (heq ▸ hlt), fun hne ↦ ?_⟩
  have hmem := etaOpt_mem_posSimplexSplitSet hδ hres hβ
  exact advPCARisk_lt_of_isMinOn_weightedRidgeObj_of_ne hn hδ hres hβ
    (isMinOn_weightedRidgeSol X α (fun i ↦ (etaSampleWeights_pos hmem i).le)
      (etaRidgeWeights_pos hn hδ hmem)) hne

/-- Denominator-stabilized single alternating-minimization step updating $(\eta_0, \eta)$ via the
$\varepsilon$-smoothed simplex weights `(etaSmoothZero, etaSmoothCoord)` without nonzeroness
hypotheses on residuals or coordinates. -/
def etaTrickSmoothStep {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ ε : ℝ) (β : Fin d → ℝ) : Fin d → ℝ :=
  weightedRidgeSol X α
    (etaSampleWeights (etaSmoothZero X α δ β ε)) (etaRidgeWeights δ (etaSmoothCoord X α δ β ε))

lemma etaTrickSmoothStep_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ ε : ℝ) (β : Fin d → ℝ) :
    etaTrickSmoothStep X α δ ε β = weightedRidgeSol X α
      (etaSampleWeights (etaSmoothZero X α δ β ε))
      (etaRidgeWeights δ (etaSmoothCoord X α δ β ε)) := rfl

/-- **Unconditional global optimality of `etaTrickSmoothStep`** for $n > 0$, $\delta > 0$, and
$\varepsilon > 0$. -/
theorem isMinOn_etaTrickSmoothStep {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    {δ ε : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hε : 0 < ε) (β : Fin d → ℝ) :
    IsMinOn (weightedRidgeObj X α (etaSampleWeights (etaSmoothZero X α δ β ε))
      (etaRidgeWeights δ (etaSmoothCoord X α δ β ε))) Set.univ (etaTrickSmoothStep X α δ ε β) := by
  have hmem := etaSmooth_mem_posSimplexSplitSet X α hδ.le β hε
  exact isMinOn_weightedRidgeSol X α (fun i ↦ (etaSampleWeights_pos hmem i).le)
    (etaRidgeWeights_pos hn hδ hmem)

/-- **Unconditional uniqueness of `etaTrickSmoothStep`** as the global minimizer of the smoothed
weighted ridge subproblem for $n > 0$, $\delta > 0$, and $\varepsilon > 0$. -/
theorem isMinOn_weightedRidgeObj_smooth_iff_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ ε : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hε : 0 < ε) (β β' : Fin d → ℝ) :
    IsMinOn (weightedRidgeObj X α (etaSampleWeights (etaSmoothZero X α δ β ε))
      (etaRidgeWeights δ (etaSmoothCoord X α δ β ε))) Set.univ β' ↔
      β' = etaTrickSmoothStep X α δ ε β := by
  have hmem := etaSmooth_mem_posSimplexSplitSet X α hδ.le β hε
  exact isMinOn_weightedRidgeObj_iff_eq_sol X α (fun i ↦ (etaSampleWeights_pos hmem i).le)
    (etaRidgeWeights_pos hn hδ hmem) β'

/-- **Quantitative $O(\varepsilon)$ descent bound for `etaTrickSmoothStep`** under $n > 0$,
$\delta > 0$, and $\varepsilon > 0$, with zero nonzeroness assumptions on residuals or $\beta$. -/
theorem advPCARisk_etaTrickSmoothStep_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) {δ ε : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hε : 0 < ε) (β : Fin d → ℝ) :
    advPCARisk X α δ (etaTrickSmoothStep X α δ ε β) ≤
      advPCARisk X α δ β +
        ((d + 1 : ℕ) : ℝ) * (∑ i : Fin n, (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β)) * ε := by
  have hmem := etaSmooth_mem_posSimplexSplitSet X α hδ.le β hε
  have h1 := advPCARisk_le_etaTrickJointObj X α hδ.le (etaTrickSmoothStep X α δ ε β) hmem
  have h2 : etaTrickJointObj X α δ (etaTrickSmoothStep X α δ ε β)
        (etaSmoothZero X α δ β ε) (etaSmoothCoord X α δ β ε) ≤
      etaTrickJointObj X α δ β (etaSmoothZero X α δ β ε) (etaSmoothCoord X α δ β ε) := by
    rw [etaTrickJointObj_eq_weightedRidgeObj, etaTrickJointObj_eq_weightedRidgeObj]
    exact isMinOn_etaTrickSmoothStep X α hn hδ hε β (Set.mem_univ β)
  linarith [etaTrickJointObj_etaSmooth_le X α hδ.le β hε]

/-! ### 3. Complete Adversarial PCA initialization and outer-loop iteration -/

/-- Principal-component SVD decoder initialization $A \leftarrow V_{1:k}$ extracting the leading
$k$ right singular vectors of `D : Matrix.FullSVD n d` when $k \le d$. -/
def advPCAInitDecoder {n d k : ℕ} (hkd : k ≤ d) (D : Matrix.FullSVD n d) :
    Matrix (Fin d) (Fin k) ℝ :=
  D.V.submatrix id (Fin.castLE hkd)

lemma advPCAInitDecoder_def {n d k : ℕ} (hkd : k ≤ d) (D : Matrix.FullSVD n d) :
    advPCAInitDecoder hkd D = D.V.submatrix id (Fin.castLE hkd) := rfl

/-- **Stiefel feasibility of the SVD initialization** whenever `D.IsFullSVD X`. -/
theorem advPCAInitDecoder_mem_stiefel {n d k : ℕ} (hkd : k ≤ d)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.FullSVD n d} (hD : D.IsFullSVD X) :
    advPCAInitDecoder hkd D ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  have hVorth : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    ((Matrix.FullSVD.isFullSVD_iff D X).mp hD).2.1
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hVorth
  ext j₁ j₂
  have h := congrFun (congrFun hVtV (Fin.castLE hkd j₁)) (Fin.castLE hkd j₂)
  simpa only [advPCAInitDecoder_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, (Fin.castLE_injective hkd).eq_iff] using h

/-- Columnwise encoder update applying `etaTrickStep` independently to each column $j$. -/
def advPCAEncoderStep {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦ etaTrickStep X (fun r ↦ A r j) (δ j) (fun r ↦ B r j) i

lemma advPCAEncoderStep_def {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    advPCAEncoderStep X A δ B =
      Matrix.of fun i j ↦ etaTrickStep X (fun r ↦ A r j) (δ j) (fun r ↦ B r j) i := rfl

@[simp, grind =] lemma advPCAEncoderStep_apply {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (i : Fin d) (j : Fin k) :
    advPCAEncoderStep X A δ B i j = etaTrickStep X (fun r ↦ A r j) (δ j) (fun r ↦ B r j) i := rfl

/-- **Columnwise closed-form objective non-increase of `advPCAEncoderStep`.** -/
theorem advPCAClosedFormObj_advPCAEncoderStep_le {n d k : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {A B : Matrix (Fin d) (Fin k) ℝ} {δ : Fin k → ℝ} (hn : 0 < n) (hδ : ∀ j : Fin k, 0 < δ j)
    (hres : ∀ j : Fin k, ∀ i : Fin n, (fun r ↦ A r j) ⬝ᵥ X i ≠ (fun r ↦ B r j) ⬝ᵥ X i)
    (hB : ∀ i : Fin d, ∀ j : Fin k, B i j ≠ 0) :
    advPCAClosedFormObj X δ A (advPCAEncoderStep X A δ B) ≤ advPCAClosedFormObj X δ A B := by
  rw [advPCAClosedFormObj_eq_sum_risk, advPCAClosedFormObj_eq_sum_risk]
  gcongr with j _; exact advPCARisk_etaTrickStep_le hn (hδ j) (hres j) (fun i ↦ hB i j)

/-- **Min-max objective non-increase of `advPCAEncoderStep`** for any Stiefel decoder $A$. -/
theorem advPCAObj_advPCAEncoderStep_le {n d k : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {A B : Matrix (Fin d) (Fin k) ℝ} {δ : Fin k → ℝ}
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) (hn : 0 < n) (hδ : ∀ j : Fin k, 0 < δ j)
    (hres : ∀ j : Fin k, ∀ i : Fin n, (fun r ↦ A r j) ⬝ᵥ X i ≠ (fun r ↦ B r j) ⬝ᵥ X i)
    (hB : ∀ i : Fin d, ∀ j : Fin k, B i j ≠ 0) :
    advPCAObj X δ A (advPCAEncoderStep X A δ B) ≤ advPCAObj X δ A B := by
  have hAtA : Aᵀ * A = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hA)
  rw [advPCAObj_eq_closedFormObj X δ A _ hAtA (fun j ↦ (hδ j).le),
    advPCAObj_eq_closedFormObj X δ A B hAtA (fun j ↦ (hδ j).le)]
  exact advPCAClosedFormObj_advPCAEncoderStep_le hn hδ hres hB

/-- Denominator-stabilized columnwise encoder update via `etaTrickSmoothStep`. -/
def advPCAEncoderSmoothStep {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) (εEta : ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦ etaTrickSmoothStep X (fun r ↦ A r j) (δ j) εEta (fun r ↦ B r j) i

lemma advPCAEncoderSmoothStep_def {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) (εEta : ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    advPCAEncoderSmoothStep X A δ εEta B =
      Matrix.of fun i j ↦ etaTrickSmoothStep X (fun r ↦ A r j) (δ j) εEta (fun r ↦ B r j) i := rfl

@[simp, grind =] lemma advPCAEncoderSmoothStep_apply {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (δ : Fin k → ℝ) (εEta : ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (i : Fin d) (j : Fin k) :
    advPCAEncoderSmoothStep X A δ εEta B i j =
      etaTrickSmoothStep X (fun r ↦ A r j) (δ j) εEta (fun r ↦ B r j) i := rfl

/-- **Unconditional $O(\varepsilon_{\eta})$ descent bound for `advPCAEncoderSmoothStep`.** -/
theorem advPCAClosedFormObj_advPCAEncoderSmoothStep_le {n d k : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (A : Matrix (Fin d) (Fin k) ℝ)
    {δ : Fin k → ℝ} {εEta : ℝ} (hn : 0 < n) (hδ : ∀ j : Fin k, 0 < δ j) (hε : 0 < εEta)
    (B : Matrix (Fin d) (Fin k) ℝ) :
    advPCAClosedFormObj X δ A (advPCAEncoderSmoothStep X A δ εEta B) ≤
      advPCAClosedFormObj X δ A B + ∑ j : Fin k, ((d + 1 : ℕ) : ℝ) *
        (∑ i : Fin n, (|(fun r ↦ A r j) ⬝ᵥ X i - (fun r ↦ B r j) ⬝ᵥ X i| +
          δ j * l1VecNorm (fun r ↦ B r j))) * εEta := by
  rw [advPCAClosedFormObj_eq_sum_risk, advPCAClosedFormObj_eq_sum_risk, add_assoc,
    ← Finset.sum_add_distrib]
  gcongr with j _; exact advPCARisk_etaTrickSmoothStep_le X (fun r ↦ A r j) hn (hδ j) hε _

/-- Complete single outer-loop Adversarial PCA iteration updating `(A, B)` to `(ANext, BNext)` via
`BNext = advPCAEncoderStep X A δ B`, `R = advPCAMaxMatrixPert X BNext A δ`, Procrustes SVD update
`AUpd`, damped matrix `ε • A + (1 - ε) • AUpd` (default `ε = 1 / 2`), and Stiefel projection. -/
def advPCAOuterIter {n d k : ℕ} (hkd : k ≤ d) (X : Matrix (Fin n) (Fin d) ℝ)
    (δ : Fin k → ℝ) (ε : ℝ) (AB : Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin k) ℝ :=
  let BNext := advPCAEncoderStep X AB.1 δ AB.2
  let DUpd := Matrix.canonicalFullSVD (Xᵀ * (X * BNext + advPCAMaxMatrixPert X BNext AB.1 δ))
  let AUpd := DUpd.U.submatrix id (Fin.castLE hkd) * DUpd.Vᵀ
  let DSmooth := Matrix.canonicalFullSVD (ε • AB.1 + (1 - ε) • AUpd)
  (DSmooth.U.submatrix id (Fin.castLE hkd) * DSmooth.Vᵀ, BNext)

lemma advPCAOuterIter_def {n d k : ℕ} (hkd : k ≤ d) (X : Matrix (Fin n) (Fin d) ℝ)
    (δ : Fin k → ℝ) (ε : ℝ) (AB : Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin k) ℝ) :
    advPCAOuterIter hkd X δ ε AB =
      let BNext := advPCAEncoderStep X AB.1 δ AB.2
      let DUpd := Matrix.canonicalFullSVD (Xᵀ * (X * BNext + advPCAMaxMatrixPert X BNext AB.1 δ))
      let AUpd := DUpd.U.submatrix id (Fin.castLE hkd) * DUpd.Vᵀ
      let DSmooth := Matrix.canonicalFullSVD (ε • AB.1 + (1 - ε) • AUpd)
      (DSmooth.U.submatrix id (Fin.castLE hkd) * DSmooth.Vᵀ, BNext) := rfl

/-- **Subproblem optimality of the outer-loop Adversarial PCA step for arbitrary full SVDs.**
For $k \le d$, Stiefel decoder $A$, updated encoder $B_{\mathrm{next}}$, and $\delta_j \ge 0$:
(i) $R = \mathrm{advPCAMaxMatrixPert}(X, B_{\mathrm{next}}, A, \delta)$ attains the inner
hyperrectangle maximum, (ii) $A_{\mathrm{upd}} = U_{1:k} V^\top$ from any full SVD `DUpd` of
$X^\top(X B_{\mathrm{next}} + R)$ lies in `Matrix.stiefelMatrixSet` and globally minimizes
`advPCAMatrixObj X BNext · R`, and (iii) $A_{\mathrm{next}} = U_{1:k} V^\top$ from any full SVD
`DSmooth` of $A_{\mathrm{smooth}} = \varepsilon A + (1 - \varepsilon) A_{\mathrm{upd}}$ lies in
`Matrix.stiefelMatrixSet` and globally minimizes `procrustesSmoothObj ASmooth`. -/
theorem advPCAOuterStep_spec {n d k : ℕ} (hkd : k ≤ d) (X : Matrix (Fin n) (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin k) ℝ} (BNext : Matrix (Fin d) (Fin k) ℝ) {δ : Fin k → ℝ} (ε : ℝ)
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) (hδ : ∀ j : Fin k, 0 ≤ δ j)
    {DUpd DSmooth : Matrix.FullSVD d k}
    (hDUpd : DUpd.IsFullSVD (Xᵀ * (X * BNext + advPCAMaxMatrixPert X BNext A δ)))
    (hDSmooth : DSmooth.IsFullSVD
      (ε • A + (1 - ε) • (DUpd.U.submatrix id (Fin.castLE hkd) * DUpd.Vᵀ))) :
    let R := advPCAMaxMatrixPert X BNext A δ
    let AUpd := DUpd.U.submatrix id (Fin.castLE hkd) * DUpd.Vᵀ
    let ASmooth := ε • A + (1 - ε) • AUpd
    let ANext := DSmooth.U.submatrix id (Fin.castLE hkd) * DSmooth.Vᵀ
    IsGreatest {advPCAMatrixObj X BNext A R' |
        (R' : Matrix (Fin n) (Fin k) ℝ) (_ : ∀ i, R' i ∈ latentHyperrectangle δ BNext)}
      (advPCAMatrixObj X BNext A R) ∧
    advPCAMatrixObj X BNext A R = advPCAObj X δ A BNext ∧
    AUpd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
    IsMinOn (fun Z ↦ advPCAMatrixObj X BNext Z R)
      (Matrix.stiefelMatrixSet (Fin d) (Fin k)) AUpd ∧
    ANext ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
    IsMinOn (procrustesSmoothObj ASmooth) (Matrix.stiefelMatrixSet (Fin d) (Fin k)) ANext := by
  intro R AUpd ASmooth ANext
  have hAtA : Aᵀ * A = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hA)
  have hReq : advPCAMatrixObj X BNext A R = advPCAObj X δ A BNext :=
    advPCAMatrixObj_maxMatrixPert_self_eq_advPCAObj X BNext A δ hA hδ
  have hRmax : IsGreatest {advPCAMatrixObj X BNext A R' |
      (R' : Matrix (Fin n) (Fin k) ℝ) (_ : ∀ i, R' i ∈ latentHyperrectangle δ BNext)}
      (advPCAMatrixObj X BNext A R) := by
    refine ⟨⟨R, fun i ↦ (mem_latentHyperrectangle_iff δ BNext (R i)).mpr fun j ↦
      abs_advPCAMaxMatrixPert_le X BNext A hδ i j, rfl⟩, ?_⟩
    rintro _ ⟨R', hR', rfl⟩
    rw [hReq, advPCAMatrixObj_eq_sum_sampleLoss, advPCAObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [advPCASampleSupLoss_eq_closedForm (X i) δ A BNext hAtA hδ]
    exact advPCASampleLoss_le_closedForm (X i) A BNext (hR' i) hAtA
  obtain ⟨hUpdMem, hUpdMin⟩ := advPCA_procrustes_minimizer hkd X BNext A δ hDUpd
  obtain ⟨hNextMem, hNextMin⟩ := smoothed_stiefel_projection_step hkd ε A AUpd hDSmooth
  exact ⟨hRmax, hReq, hUpdMem, hUpdMin, hNextMem, hNextMin⟩

/-- **Complete optimality certificate for `advPCAOuterIter`.** -/
theorem advPCAOuterIter_spec {n d k : ℕ} (hkd : k ≤ d) (X : Matrix (Fin n) (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin k) ℝ} (B : Matrix (Fin d) (Fin k) ℝ) {δ : Fin k → ℝ} (ε : ℝ)
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k)) (hδ : ∀ j : Fin k, 0 ≤ δ j) :
    let BNext := (advPCAOuterIter hkd X δ ε (A, B)).2
    let R := advPCAMaxMatrixPert X BNext A δ
    let DUpd := Matrix.canonicalFullSVD (Xᵀ * (X * BNext + R))
    let AUpd := DUpd.U.submatrix id (Fin.castLE hkd) * DUpd.Vᵀ
    let ASmooth := ε • A + (1 - ε) • AUpd
    let ANext := (advPCAOuterIter hkd X δ ε (A, B)).1
    IsGreatest {advPCAMatrixObj X BNext A R' |
        (R' : Matrix (Fin n) (Fin k) ℝ) (_ : ∀ i, R' i ∈ latentHyperrectangle δ BNext)}
      (advPCAMatrixObj X BNext A R) ∧
    advPCAMatrixObj X BNext A R = advPCAObj X δ A BNext ∧
    AUpd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
    IsMinOn (fun Z ↦ advPCAMatrixObj X BNext Z R)
      (Matrix.stiefelMatrixSet (Fin d) (Fin k)) AUpd ∧
    ANext ∈ Matrix.stiefelMatrixSet (Fin d) (Fin k) ∧
    IsMinOn (procrustesSmoothObj ASmooth) (Matrix.stiefelMatrixSet (Fin d) (Fin k)) ANext :=
  advPCAOuterStep_spec hkd X (advPCAEncoderStep X A δ B) ε hA hδ
    (Matrix.isFullSVD_canonicalFullSVD _) (Matrix.isFullSVD_canonicalFullSVD _)

/-! ### 4. Non-degenerate intended-domain witness -/

/-- **Non-degenerate $2 \times 2$ intended-domain witness for the variational $\eta$-trick.** -/
theorem exists_nontrivial_etaTrick_witness :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2 → ℝ) (δ : ℝ),
      0 < δ ∧ (∀ i : Fin 2, α ⬝ᵥ X i ≠ β ⬝ᵥ X i) ∧ (∀ ℓ : Fin 2, β ℓ ≠ 0) ∧
      (etaOptZero X α δ β, etaOptCoord X α δ β) ∈ posSimplexSplitSet 2 2 ∧
      etaTrickStep X α δ β ≠ β ∧ advPCARisk X α δ (etaTrickStep X α δ β) < advPCARisk X α δ β := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then -1 else 1
  let α : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then 3 else 0
  let β : Fin 2 → ℝ := fun _ ↦ 1
  let βAlt : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then 1 else 0
  let δ : ℝ := 1
  have hδ : 0 < δ := by norm_num [δ]
  have hres : ∀ i : Fin 2, α ⬝ᵥ X i ≠ β ⬝ᵥ X i := by
    intro i; fin_cases i <;> norm_num [X, α, β, dotProduct, Fin.sum_univ_two]
  have hβ : ∀ ℓ : Fin 2, β ℓ ≠ 0 := by intro ℓ; fin_cases ℓ <;> norm_num [β]
  have hmem := etaOpt_mem_posSimplexSplitSet hδ hres hβ
  have hmin : IsMinOn (weightedRidgeObj X α (etaSampleWeights (etaOptZero X α δ β))
      (etaRidgeWeights δ (etaOptCoord X α δ β))) Set.univ (etaTrickStep X α δ β) :=
    isMinOn_weightedRidgeSol X α (fun i ↦ (etaSampleWeights_pos hmem i).le)
      (etaRidgeWeights_pos (by decide) hδ hmem)
  have hne : etaTrickStep X α δ β ≠ β := by
    intro heq
    have hle : weightedRidgeObj X α (etaSampleWeights (etaOptZero X α δ β))
        (etaRidgeWeights δ (etaOptCoord X α δ β)) (etaTrickStep X α δ β) ≤
      weightedRidgeObj X α (etaSampleWeights (etaOptZero X α δ β))
        (etaRidgeWeights δ (etaOptCoord X α δ β)) βAlt := hmin (Set.mem_univ βAlt)
    rw [heq, weightedRidgeObj_def, weightedRidgeObj_def] at hle
    simp_rw [etaSampleWeights_apply, etaRidgeWeights_apply, etaOptZero_apply, etaOptCoord_apply,
      l1VecNorm_def] at hle
    simp only [dotProduct, Fin.sum_univ_two, Matrix.of_apply, X, α, β, βAlt, δ] at hle
    norm_num at hle
  exact ⟨X, α, β, δ, hδ, hres, hβ, hmem, hne,
    (advPCARisk_etaTrickStep_lt_iff_ne (by decide) hδ hres hβ).mpr hne⟩

end Papers.arxiv_2606_03553

end
