module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.ModelsAndAlgorithms
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kronecker Operator-Norm Bounds and Multiclass Logistic Regression

Formalization of `Appendix/Examples.tex` (`\label{lemma:krondecomp}`, `\label{prop:multiclass}`)
of `arXiv:2605.30648v1`: *Convergence of Steepest Descent and Adam under Non-Uniform Smoothness*
by Sharan Vaswani, Yifan Sun, and Reza Babanezhad, under standard Lean axioms.

## Main declarations

- **Kronecker `(p → q)` operator-norm bounds**: `matrixOpNorm_le_sum_rpow_of_ne_top`,
  `matrixOpNorm_one_top_eq_sup'`, `matrixOpNorm_one_top_le_sup'`,
  `matrixOpNorm_kronecker_le_of_ne_top`, `matrixOpNorm_kronecker_le_top`.
- **Multiclass cross-entropy objective**: `multiclassLoss_isNonnegC2`, `multiclassLoss_isNUS`,
  `multiclassLoss_optVal_eq_zero`, `multiclassLoss_le_grad_of_le_log_two`,
  `multiclassLoss_le_grad_div_classes_of_le_log_two`, `multiclassLoss_grad_ge_of_gt_log_two`,
  `multiclass_raw_margin_counterexample`.

## Source correspondence

- `Appendix/Examples.tex` (`\label{lemma:krondecomp}`, `\label{eq:kron-inter-1}`,
  `\label{eq:kron-inter-2}`): entrywise and Kronecker-product `(p → q)` operator-norm bounds.
- `Appendix/Examples.tex` (`\label{prop:multiclass}`): non-negative smoothness, `(0, H₁)`
  non-uniform smoothness via Kronecker Hessian decomposition, and margin-based gradient bounds
  for multiclass cross-entropy classification.
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators Kronecker Matrix
open Set Finset

/-! ### Finite-sum and rank-one operator-norm helpers -/

section OpNormHelpers

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem clmLpOpNorm_zero {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    clmLpOpNorm p q (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) = 0 := by
  apply le_antisymm _ (clmLpOpNorm_nonneg hp hq 0)
  rw [clmLpOpNorm_le_iff hp hq]; intro _ _; simp [lpNorm_zero q hq]

private theorem clmLpOpNorm_sum_le {α : Type*} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (s : Finset α) (T : α → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)) :
    clmLpOpNorm p q (∑ a ∈ s, T a) ≤ ∑ a ∈ s, clmLpOpNorm p q (T a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [clmLpOpNorm_zero hp hq]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (clmLpOpNorm_add_le hp hq (T a) (∑ b ∈ u, T b)).trans (add_le_add le_rfl ih)

end OpNormHelpers

/-! ### Kronecker-product `(p → q)` operator-norm bounds (`Appendix/Examples.tex:305-338`) -/

section KroneckerBounds

/-- Entrywise `ℓ_q` upper bound on the `(p → q)` matrix operator norm for conjugate exponents
`(p, q)` with `q ≠ ∞`: `‖M‖_{p → q} ≤ (∑_{i, j} |M_{i, j}|^q)^{1/q}`. -/
theorem matrixOpNorm_le_sum_rpow_of_ne_top {ι κ : Type*} [Fintype ι] [Fintype κ]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (hq : q ≠ ∞) (M : Matrix κ ι ℝ) :
    matrixOpNorm p q M ≤ (∑ i : κ, ∑ j : ι, |M i j| ^ q.toReal) ^ (1 / q.toReal) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq
  rw [matrixOpNorm_le_iff hp1 hq1]; intro x hx; rw [lpNorm_eq_sum hq_pos]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  let row : EuclideanSpace ℝ ι := WithLp.toLp 2 (M i)
  have hcoord : (matrixToEuclideanCLM M x).ofLp i = ⟪x, row⟫ := by
    simp [matrixToEuclideanCLM_ofLp, Matrix.mulVec, dotProduct, PiLp.inner_apply, row]
  have hle : |(matrixToEuclideanCLM M x).ofLp i| ≤ lpNorm q row := by
    rw [hcoord]
    exact (abs_inner_le_lpNorm_mul_lpNorm hpq x row).trans
      (mul_le_of_le_one_left (lpNorm_nonneg hq1 row) hx)
  calc |(matrixToEuclideanCLM M x).ofLp i| ^ q.toReal
      ≤ (lpNorm q row) ^ q.toReal := Real.rpow_le_rpow (abs_nonneg _) hle hq_pos.le
    _ = ∑ j : ι, |M i j| ^ q.toReal := by
        rw [lpNorm_eq_sum hq_pos row, ← Real.rpow_mul
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]

/-- Exact entrywise characterization of the `(1 → ∞)` matrix operator norm on nonempty index
types: `‖M‖_{1 → ∞} = max_{i, j} |M_{i, j}|`. -/
theorem matrixOpNorm_one_top_eq_sup' {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (M : Matrix κ ι ℝ) :
    matrixOpNorm 1 ∞ M =
      (univ : Finset (κ × ι)).sup' univ_nonempty fun ij ↦ |M ij.1 ij.2| := by
  classical
  let S : ℝ := (univ : Finset (κ × ι)).sup' univ_nonempty fun ij ↦ |M ij.1 ij.2|
  obtain ⟨i₀⟩ := ‹Nonempty κ›; obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hS_nn : 0 ≤ S := (abs_nonneg (M i₀ j₀)).trans
    (Finset.le_sup' (fun ij : κ × ι ↦ |M ij.1 ij.2|) (Finset.mem_univ (i₀, j₀)))
  apply le_antisymm
  · rw [matrixOpNorm_le_iff le_rfl le_top]; intro x hx; rw [lpNorm_top_le_iff hS_nn]; intro i
    let row : EuclideanSpace ℝ ι := WithLp.toLp 2 (M i)
    have hcoord : (matrixToEuclideanCLM M x).ofLp i = ⟪x, row⟫ := by
      simp [matrixToEuclideanCLM_ofLp, Matrix.mulVec, dotProduct, PiLp.inner_apply, row]
    have hrow : lpNorm ∞ row ≤ S := (lpNorm_top_le_iff hS_nn).mpr fun j ↦
      Finset.le_sup' (fun ij : κ × ι ↦ |M ij.1 ij.2|) (Finset.mem_univ (i, j))
    rw [hcoord]
    exact (abs_inner_le_lpNorm_mul_lpNorm ENNReal.HolderConjugate.one_top x row).trans
      ((mul_le_mul hx hrow (lpNorm_nonneg le_top row) zero_le_one).trans_eq (one_mul S))
  · refine Finset.sup'_le univ_nonempty _ fun ij _ ↦ ?_
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single ij.2 (1 : ℝ)
    have he_norm : lpNorm 1 e = 1 := by
      rw [lpNorm_one]
      have hsingle : ∀ j : ι, |e.ofLp j| = if j = ij.2 then 1 else 0 := fun j ↦ by
        simp [e]; split_ifs <;> norm_num
      simp [hsingle]
    have happly : (matrixToEuclideanCLM M e).ofLp ij.1 = M ij.1 ij.2 := by
      simp [matrixToEuclideanCLM_ofLp, Matrix.mulVec, dotProduct, e]
    calc |M ij.1 ij.2| = |(matrixToEuclideanCLM M e).ofLp ij.1| := by rw [happly]
      _ ≤ lpNorm ∞ (matrixToEuclideanCLM M e) :=
          abs_coord_le_lpNorm le_top (matrixToEuclideanCLM M e) ij.1
      _ ≤ matrixOpNorm 1 ∞ M * lpNorm 1 e := lpNorm_matrixToEuclideanCLM_le le_rfl le_top M e
      _ = matrixOpNorm 1 ∞ M := by rw [he_norm, mul_one]

/-- Entrywise upper bound `‖M‖_{1 → ∞} ≤ max_{i, j} |M_{i, j}|` on nonempty index types. -/
theorem matrixOpNorm_one_top_le_sup' {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (M : Matrix κ ι ℝ) :
    matrixOpNorm 1 ∞ M ≤
      (univ : Finset (κ × ι)).sup' univ_nonempty fun ij ↦ |M ij.1 ij.2| :=
  (matrixOpNorm_one_top_eq_sup' M).le

/-- Kronecker-product `(p → q)` operator-norm bound for Hölder conjugates `(p, q)` with `q ≠ ∞`:
`‖A ⊗ₖ B‖_{p → q} ≤ (∑_{i, j} |A_{i, j}|^q)^{1/q} (∑_{k, l} |B_{k, l}|^q)^{1/q}`. -/
theorem matrixOpNorm_kronecker_le_of_ne_top {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (hq : q ≠ ∞)
    (A : Matrix ι₁ κ₁ ℝ) (B : Matrix ι₂ κ₂ ℝ) :
    matrixOpNorm p q (A ⊗ₖ B) ≤
      (∑ ij : ι₁ × κ₁, |A ij.1 ij.2| ^ q.toReal) ^ (1 / q.toReal) *
        (∑ kl : ι₂ × κ₂, |B kl.1 kl.2| ^ q.toReal) ^ (1 / q.toReal) := by
  have hsum_eq : (∑ i : ι₁ × ι₂, ∑ j : κ₁ × κ₂, |(A ⊗ₖ B) i j| ^ q.toReal) =
      (∑ ij : ι₁ × κ₁, |A ij.1 ij.2| ^ q.toReal) *
        (∑ kl : ι₂ × κ₂, |B kl.1 kl.2| ^ q.toReal) := by
    calc ∑ i : ι₁ × ι₂, ∑ j : κ₁ × κ₂, |(A ⊗ₖ B) i j| ^ q.toReal
        = ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ j₁ : κ₁, ∑ j₂ : κ₂,
            (|A i₁ j₁| ^ q.toReal * |B i₂ j₂| ^ q.toReal) := by
          simp_rw [Fintype.sum_prod_type, Matrix.kronecker_apply, abs_mul,
            Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      _ = ∑ i₁ : ι₁, ∑ j₁ : κ₁, ∑ i₂ : ι₂, ∑ j₂ : κ₂,
            (|A i₁ j₁| ^ q.toReal * |B i₂ j₂| ^ q.toReal) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (∑ ij : ι₁ × κ₁, |A ij.1 ij.2| ^ q.toReal) *
            (∑ kl : ι₂ × κ₂, |B kl.1 kl.2| ^ q.toReal) := by
          rw [Finset.sum_mul_sum]; simp_rw [Fintype.sum_prod_type]
  refine (matrixOpNorm_le_sum_rpow_of_ne_top hpq hq (A ⊗ₖ B)).trans_eq ?_
  rw [hsum_eq, Real.mul_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

/-- Kronecker-product `(1 → ∞)` operator-norm bound on nonempty index types:
`‖A ⊗ₖ B‖_{1 → ∞} ≤ (max_{i, j} |A_{i, j}|) (max_{k, l} |B_{k, l}|)`. -/
theorem matrixOpNorm_kronecker_le_top {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    [Nonempty ι₁] [Nonempty κ₁] [Nonempty ι₂] [Nonempty κ₂]
    (A : Matrix ι₁ κ₁ ℝ) (B : Matrix ι₂ κ₂ ℝ) :
    matrixOpNorm 1 ∞ (A ⊗ₖ B) ≤
      ((univ : Finset (ι₁ × κ₁)).sup' univ_nonempty fun ij ↦ |A ij.1 ij.2|) *
        ((univ : Finset (ι₂ × κ₂)).sup' univ_nonempty fun kl ↦ |B kl.1 kl.2|) := by
  rw [matrixOpNorm_one_top_eq_sup' (A ⊗ₖ B)]
  refine Finset.sup'_le univ_nonempty _ fun ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ _ ↦ ?_
  rw [Matrix.kronecker_apply, abs_mul]
  exact mul_le_mul
    (Finset.le_sup' (fun ij : ι₁ × κ₁ ↦ |A ij.1 ij.2|) (Finset.mem_univ (i₁, j₁)))
    (Finset.le_sup' (fun kl : ι₂ × κ₂ ↦ |B kl.1 kl.2|) (Finset.mem_univ (i₂, j₂)))
    (abs_nonneg _) ((abs_nonneg (A i₁ j₁)).trans
      (Finset.le_sup' (fun ij : ι₁ × κ₁ ↦ |A ij.1 ij.2|) (Finset.mem_univ (i₁, j₁))))

end KroneckerBounds

/-! ### Multiclass logistic regression (`Appendix/Examples.tex:187-270`) -/

section Multiclass

private theorem erase_trueLabel_nonempty {K : ℕ} (hK : 2 ≤ K) (y : Fin K) :
    ((univ : Finset (Fin K)).erase y).Nonempty := by
  rw [Finset.erase_nonempty (Finset.mem_univ y)]
  exact Finset.one_lt_card.mp (by simp; omega)

private noncomputable def blockRowCLM {K : ℕ} {ι : Type*} [Fintype ι] (k : Fin K) :
    EuclideanSpace ℝ (Fin K × ι) →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ blockRow θ k
      map_add' := fun _ _ ↦ by ext d; simp [blockRow_ofLp]
      map_smul' := fun _ _ ↦ by ext d; simp [blockRow_ofLp] }

private noncomputable def blockRowEmbedCLM {K : ℕ} {ι : Type*} [Fintype ι] (k : Fin K) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin K × ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun ld : Fin K × ι ↦ if ld.1 = k then v.ofLp ld.2 else 0
      map_add' := fun _ _ ↦ by ext ⟨l, d⟩; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext ⟨l, d⟩; dsimp; split_ifs <;> simp }

private theorem blockRowEmbedCLM_ofLp {K : ℕ} {ι : Type*} [Fintype ι]
    (k l : Fin K) (v : EuclideanSpace ℝ ι) (d : ι) :
    (blockRowEmbedCLM k v).ofLp (l, d) = if l = k then v.ofLp d else 0 := rfl

private theorem inner_eq_sum_blockRow {K : ℕ} {ι : Type*} [Fintype ι]
    (θ η : EuclideanSpace ℝ (Fin K × ι)) :
    ⟪θ, η⟫ = ∑ k : Fin K, ⟪blockRow θ k, blockRow η k⟫ := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, blockRow_ofLp]

private noncomputable def multiclassProb {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ (Fin K × ι)) (k : Fin K) : ℝ :=
  (univ : Finset (Fin K)).softmax (fun l ↦ ⟪v, blockRow θ l⟫) k

private noncomputable def multiclassSampleLoss {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (y : Fin K) (θ : EuclideanSpace ℝ (Fin K × ι)) : ℝ :=
  -Real.log (multiclassProb v θ y)

private noncomputable def multiclassSampleGrad {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (y : Fin K) (θ : EuclideanSpace ℝ (Fin K × ι)) :
    EuclideanSpace ℝ (Fin K × ι) :=
  ∑ k : Fin K, (multiclassProb v θ k - if k = y then 1 else 0) • blockRowEmbedCLM k v

private theorem multiclassSampleGrad_ofLp {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (y : Fin K) (θ : EuclideanSpace ℝ (Fin K × ι))
    (k : Fin K) (d : ι) :
    (multiclassSampleGrad v y θ).ofLp (k, d) =
      (multiclassProb v θ k - if k = y then 1 else 0) * v.ofLp d := by
  have hsum : (multiclassSampleGrad v y θ).ofLp (k, d) =
      ∑ l : Fin K, (multiclassProb v θ l - if l = y then 1 else 0) *
        (blockRowEmbedCLM l v).ofLp (k, d) := by simp [multiclassSampleGrad]
  rw [hsum]; simp [blockRowEmbedCLM_ofLp, mul_ite]

private theorem blockRow_multiclassSampleGrad {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (y : Fin K) (θ : EuclideanSpace ℝ (Fin K × ι)) (k : Fin K) :
    blockRow (multiclassSampleGrad v y θ) k =
      (multiclassProb v θ k - if k = y then 1 else 0) • v := by
  ext d; simp [blockRow_ofLp, multiclassSampleGrad_ofLp]

private noncomputable def softmaxJacMatrix {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ (Fin K × ι)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k l ↦
    (if k = l then multiclassProb v θ k else 0) - multiclassProb v θ k * multiclassProb v θ l

private def outerMatrix {ι : Type*} (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun d₁ d₂ ↦ v.ofLp d₁ * v.ofLp d₂

private theorem hasGradientAt_multiclassSampleLoss {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (y : Fin K) (θ : EuclideanSpace ℝ (Fin K × ι)) :
    HasGradientAt (multiclassSampleLoss v y) (multiclassSampleGrad v y θ) θ := by
  have hneK : (univ : Finset (Fin K)).Nonempty := ⟨y, Finset.mem_univ y⟩
  let L : Fin K → (EuclideanSpace ℝ (Fin K × ι) →L[ℝ] ℝ) :=
    fun k ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v).comp (blockRowCLM k)
  have hL : ∀ (k : Fin K) (η : EuclideanSpace ℝ (Fin K × ι)), L k η = ⟪v, blockRow η k⟫ :=
    fun _ _ ↦ rfl
  have hexp_fd : HasFDerivAt (fun η ↦ ∑ k : Fin K, Real.exp (L k η))
      (∑ k : Fin K, Real.exp (L k θ) • L k) θ := by
    convert HasFDerivAt.sum fun k (_ : k ∈ (univ : Finset (Fin K))) ↦
      (L k).hasFDerivAt.exp with η
    simp
  have hlse : HasFDerivAt (fun η ↦ (univ : Finset (Fin K)).logSumExp (fun k ↦ L k η))
      ((∑ k : Fin K, Real.exp (L k θ))⁻¹ • ∑ k : Fin K, Real.exp (L k θ) • L k) θ := by
    simpa [Finset.logSumExp_def] using hexp_fd.log (Finset.sum_exp_pos hneK _).ne'
  have hfun_eq : multiclassSampleLoss v y =
      fun η ↦ (univ : Finset (Fin K)).logSumExp (fun k ↦ L k η) - L y η := by
    ext η; simp only [multiclassSampleLoss, multiclassProb, hL, Finset.log_softmax hneK]; ring
  rw [hasGradientAt_iff_hasFDerivAt, hfun_eq]
  refine (hlse.sub (L y).hasFDerivAt).congr_fderiv ?_
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul,
    hL, inner_eq_sum_blockRow, blockRow_multiclassSampleGrad, inner_smul_left, RCLike.conj_to_real]
  rw [Finset.mul_sum]
  have hy_sum : ⟪v, blockRow h y⟫ =
      ∑ k : Fin K, (if k = y then (1 : ℝ) else 0) * ⟪v, blockRow h k⟫ := by simp
  rw [hy_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [multiclassProb, Finset.softmax_apply, div_eq_inv_mul]; ring

private theorem hessianCLM_multiclassSampleLoss {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (y : Fin K) (θ : EuclideanSpace ℝ (Fin K × ι)) :
    hessianCLM (multiclassSampleLoss v y) θ =
      matrixToEuclideanCLM (softmaxJacMatrix v θ ⊗ₖ outerMatrix v) := by
  have hneK : (univ : Finset (Fin K)).Nonempty := ⟨y, Finset.mem_univ y⟩
  rw [hessianCLM_def, gradient_eq (hasGradientAt_multiclassSampleLoss v y)]
  let L : Fin K → (EuclideanSpace ℝ (Fin K × ι) →L[ℝ] ℝ) :=
    fun k ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v).comp (blockRowCLM k)
  have hL : ∀ (k : Fin K) (η : EuclideanSpace ℝ (Fin K × ι)), L k η = ⟪v, blockRow η k⟫ :=
    fun _ _ ↦ rfl
  have hexp_fd : HasFDerivAt (fun η ↦ ∑ l : Fin K, Real.exp (L l η))
      (∑ l : Fin K, Real.exp (L l θ) • L l) θ := by
    convert HasFDerivAt.sum fun l (_ : l ∈ (univ : Finset (Fin K))) ↦
      (L l).hasFDerivAt.exp with η
    simp
  have hlse : HasFDerivAt (fun η ↦ (univ : Finset (Fin K)).logSumExp (fun l ↦ L l η))
      ((∑ l : Fin K, Real.exp (L l θ))⁻¹ • ∑ l : Fin K, Real.exp (L l θ) • L l) θ := by
    simpa [Finset.logSumExp_def] using hexp_fd.log (Finset.sum_exp_pos hneK _).ne'
  have hprob : ∀ k : Fin K, HasFDerivAt (fun η ↦ multiclassProb v η k)
      (multiclassProb v θ k •
        (L k - (∑ l : Fin K, Real.exp (L l θ))⁻¹ • ∑ l : Fin K, Real.exp (L l θ) • L l)) θ := by
    intro k
    have hpeq : (fun η ↦ multiclassProb v η k) =
        fun η ↦ Real.exp (L k η - (univ : Finset (Fin K)).logSumExp (fun l ↦ L l η)) := by
      ext η; change (univ : Finset (Fin K)).softmax (fun l ↦ ⟪v, blockRow η l⟫) k = _
      rw [← Real.exp_log (Finset.softmax_pos hneK _ k), Finset.log_softmax hneK]; rfl
    rw [hpeq]
    have hval : Real.exp (L k θ - (univ : Finset (Fin K)).logSumExp (fun l ↦ L l θ)) =
        multiclassProb v θ k := by
      change Real.exp (⟪v, blockRow θ k⟫ -
        (univ : Finset (Fin K)).logSumExp (fun l ↦ ⟪v, blockRow θ l⟫)) = _
      rw [← Finset.log_softmax hneK (fun l ↦ ⟪v, blockRow θ l⟫) k,
        Real.exp_log (Finset.softmax_pos hneK _ k)]; rfl
    exact hval ▸ ((L k).hasFDerivAt.sub hlse).exp
  have hgrad_fd : HasFDerivAt (multiclassSampleGrad v y)
      (∑ k : Fin K, ((multiclassProb v θ k •
        (L k - (∑ l : Fin K, Real.exp (L l θ))⁻¹ • ∑ l : Fin K, Real.exp (L l θ) • L l)).smulRight
          (blockRowEmbedCLM k v))) θ := by
    convert HasFDerivAt.sum fun k (_ : k ∈ (univ : Finset (Fin K))) ↦
      ((hprob k).sub_const (if k = y then (1 : ℝ) else 0)).smul_const (blockRowEmbedCLM k v)
      with η
    ext η; simp [multiclassSampleGrad, Finset.sum_apply]
  rw [hgrad_fd.fderiv]; ext h ⟨k, d⟩
  have hsum_lhs : ((∑ m : Fin K, ((multiclassProb v θ m •
      (L m - (∑ l : Fin K, Real.exp (L l θ))⁻¹ • ∑ l : Fin K, Real.exp (L l θ) • L l)).smulRight
        (blockRowEmbedCLM m v))) h).ofLp (k, d) =
      multiclassProb v θ k *
        (⟪v, blockRow h k⟫ - ∑ l : Fin K, multiclassProb v θ l * ⟪v, blockRow h l⟫) *
          v.ofLp d := by
    have h1 : ((∑ m : Fin K, ((multiclassProb v θ m •
        (L m - (∑ l : Fin K, Real.exp (L l θ))⁻¹ • ∑ l : Fin K, Real.exp (L l θ) • L l)).smulRight
          (blockRowEmbedCLM m v))) h).ofLp (k, d) =
        ∑ m : Fin K, (multiclassProb v θ m *
          (⟪v, blockRow h m⟫ - (∑ l : Fin K, Real.exp ⟪v, blockRow θ l⟫)⁻¹ *
            ∑ l : Fin K, Real.exp ⟪v, blockRow θ l⟫ * ⟪v, blockRow h l⟫)) *
          (blockRowEmbedCLM m v).ofLp (k, d) := by simp [hL]
    rw [h1]
    simp only [blockRowEmbedCLM_ofLp, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum]
    congr 3; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [multiclassProb, Finset.softmax_apply, div_eq_inv_mul]; ring
  rw [hsum_lhs, matrixToEuclideanCLM_ofLp]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    softmaxJacMatrix, outerMatrix, Matrix.of_apply]
  have hk_sum : ⟪v, blockRow h k⟫ =
      ∑ l : Fin K, (if k = l then (1 : ℝ) else 0) * ⟪v, blockRow h l⟫ := by simp
  calc multiclassProb v θ k *
        (⟪v, blockRow h k⟫ - ∑ l : Fin K, multiclassProb v θ l * ⟪v, blockRow h l⟫) * v.ofLp d
      = ∑ l : Fin K, ((if k = l then multiclassProb v θ k else 0) -
          multiclassProb v θ k * multiclassProb v θ l) * ⟪v, blockRow h l⟫ * v.ofLp d := by
        rw [hk_sum, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs <;> ring
    _ = ∑ l : Fin K, ∑ d' : ι,
          (((if k = l then multiclassProb v θ k else 0) -
            multiclassProb v θ k * multiclassProb v θ l) *
            (v.ofLp d * v.ofLp d') * h.ofLp (l, d')) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hin : ⟪v, blockRow h l⟫ = ∑ d' : ι, h.ofLp (l, d') * v.ofLp d' := by
          simp [PiLp.inner_apply, blockRow_ofLp]
        rw [hin, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun d' _ ↦ by ring

private theorem sum_abs_softmaxJacMatrix_le {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (y : Fin K) (θ : EuclideanSpace ℝ (Fin K × ι)) :
    ∑ k : Fin K, ∑ l : Fin K, |softmaxJacMatrix v θ k l| ≤ 4 * multiclassSampleLoss v y θ := by
  classical
  have hneK : (univ : Finset (Fin K)).Nonempty := ⟨y, Finset.mem_univ y⟩
  let z : Fin K → ℝ := multiclassProb v θ
  have hz_pos : ∀ k : Fin K, 0 < z k := fun k ↦ Finset.softmax_pos hneK _ k
  have hz_le : ∀ k : Fin K, z k ≤ 1 := fun k ↦ Finset.softmax_le_one _ (Finset.mem_univ k)
  have hrow : ∀ k : Fin K, ∑ l : Fin K, |softmaxJacMatrix v θ k l| = 2 * (z k * (1 - z k)) := by
    intro k; rw [← Finset.add_sum_erase univ _ (Finset.mem_univ k)]
    have hdiag : |softmaxJacMatrix v θ k k| = z k * (1 - z k) := by
      simp only [softmaxJacMatrix, Matrix.of_apply, ↓reduceIte]
      rw [abs_of_nonneg (by nlinarith [hz_pos k, hz_le k])]; ring
    have hoff : ∑ l ∈ univ.erase k, |softmaxJacMatrix v θ k l| =
        z k * ∑ l ∈ univ.erase k, z l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hne : k ≠ l := (Finset.ne_of_mem_erase hl).symm
      simp only [softmaxJacMatrix, Matrix.of_apply, hne, ↓reduceIte, zero_sub, abs_neg]
      exact abs_of_nonneg (mul_nonneg (hz_pos k).le (hz_pos l).le)
    have hsum_z : ∑ l : Fin K, z l = 1 := Finset.sum_softmax hneK _
    have herase : ∑ l ∈ univ.erase k, z l = 1 - z k := by
      linarith [Finset.add_sum_erase univ z (Finset.mem_univ k)]
    rw [hdiag, hoff, herase]; ring
  have hpy_sq : (z y) ^ 2 ≤ ∑ k : Fin K, (z k) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (z k)) (Finset.mem_univ y)
  have hsum_z : ∑ k : Fin K, z k = 1 := Finset.sum_softmax hneK _
  calc ∑ k : Fin K, ∑ l : Fin K, |softmaxJacMatrix v θ k l|
      = 2 * (∑ k : Fin K, z k - ∑ k : Fin K, (z k) ^ 2) := by
        simp_rw [hrow, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 2 * (1 - ∑ k : Fin K, (z k) ^ 2) := by rw [hsum_z]
    _ ≤ 4 * (1 - z y) := by nlinarith [hz_le y]
    _ ≤ 4 * (-Real.log (z y)) := by linarith [Real.log_le_sub_one_of_pos (hz_pos y)]

private theorem hessianOpNorm_multiclassSampleLoss_le {K : ℕ} {ι : Type*} [Fintype ι]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (v : EuclideanSpace ℝ ι) (y : Fin K) (θ : EuclideanSpace ℝ (Fin K × ι)) :
    hessianOpNorm p q (multiclassSampleLoss v y) θ ≤
      4 * (lpNorm q v) ^ 2 * multiclassSampleLoss v y θ := by
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hstep1 : hessianOpNorm p q (multiclassSampleLoss v y) θ ≤
      (∑ k : Fin K, ∑ l : Fin K, |softmaxJacMatrix v θ k l|) * (lpNorm q v) ^ 2 := by
    rw [hessianOpNorm_def, hessianCLM_multiclassSampleLoss, ← matrixOpNorm_def]
    rcases eq_or_ne q ∞ with rfl | hq_ne
    · have hp : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl
      subst hp
      rcases isEmpty_or_nonempty ι with hEmp | hNe
      · have hzero : matrixOpNorm 1 ∞ (softmaxJacMatrix v θ ⊗ₖ outerMatrix v) = 0 := by
          apply le_antisymm _ (matrixOpNorm_nonneg le_rfl le_top _)
          rw [matrixOpNorm_le_iff le_rfl le_top]; intro u _
          have hu : matrixToEuclideanCLM (softmaxJacMatrix v θ ⊗ₖ outerMatrix v) u = 0 := by
            ext ⟨_, d⟩; exact hEmp.elim d
          rw [hu, lpNorm_zero ∞ le_top]
        rw [hzero]
        exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (sq_nonneg _)
      · have : Nonempty ι := hNe; have : Nonempty (Fin K) := ⟨y⟩; obtain ⟨d₀⟩ := hNe
        have hG : ((univ : Finset (Fin K × Fin K)).sup' univ_nonempty
            fun kl ↦ |softmaxJacMatrix v θ kl.1 kl.2|) ≤
            ∑ k : Fin K, ∑ l : Fin K, |softmaxJacMatrix v θ k l| :=
          (Finset.sup'_le univ_nonempty _ fun kl _ ↦ Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ kl)).trans_eq (Fintype.sum_prod_type _)
        have hv : ((univ : Finset (ι × ι)).sup' univ_nonempty
            fun ab ↦ |outerMatrix v ab.1 ab.2|) ≤ (lpNorm ∞ v) ^ 2 :=
          Finset.sup'_le univ_nonempty _ fun ab _ ↦ by
            simp only [outerMatrix, Matrix.of_apply, abs_mul, sq]
            exact mul_le_mul (abs_coord_le_lpNorm le_top v ab.1)
              (abs_coord_le_lpNorm le_top v ab.2) (abs_nonneg _) (lpNorm_nonneg le_top v)
        exact (matrixOpNorm_kronecker_le_top (softmaxJacMatrix v θ) (outerMatrix v)).trans
          (mul_le_mul hG hv ((abs_nonneg _).trans (Finset.le_sup'
            (fun ab : ι × ι ↦ |outerMatrix v ab.1 ab.2|) (Finset.mem_univ (d₀, d₀))))
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq_ne
      let gVec : EuclideanSpace ℝ (Fin K × Fin K) :=
        WithLp.toLp 2 fun kl ↦ softmaxJacMatrix v θ kl.1 kl.2
      have hg1 : (∑ kl : Fin K × Fin K, |softmaxJacMatrix v θ kl.1 kl.2| ^ q.toReal) ^
          (1 / q.toReal) ≤ ∑ k : Fin K, ∑ l : Fin K, |softmaxJacMatrix v θ k l| := by
        calc (∑ kl : Fin K × Fin K, |softmaxJacMatrix v θ kl.1 kl.2| ^ q.toReal) ^
              (1 / q.toReal) = lpNorm q gVec := (lpNorm_eq_sum hq_pos gVec).symm
          _ ≤ lpNorm 1 gVec := lpNorm_le_lpNorm_one hq1 gVec
          _ = ∑ k : Fin K, ∑ l : Fin K, |softmaxJacMatrix v θ k l| := by
              rw [lpNorm_one, Fintype.sum_prod_type]
      have hv2 : (∑ ab : ι × ι, |outerMatrix v ab.1 ab.2| ^ q.toReal) ^ (1 / q.toReal) =
          (lpNorm q v) ^ 2 := by
        have hprod : ∑ ab : ι × ι, |outerMatrix v ab.1 ab.2| ^ q.toReal =
            (∑ a : ι, |v.ofLp a| ^ q.toReal) * (∑ b : ι, |v.ofLp b| ^ q.toReal) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp [outerMatrix, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        rw [hprod, Real.mul_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ← lpNorm_eq_sum hq_pos v, sq]
      refine (matrixOpNorm_kronecker_le_of_ne_top hpq hq_ne _ _).trans ?_
      rw [hv2]; exact mul_le_mul_of_nonneg_right hg1 (sq_nonneg _)
  calc hessianOpNorm p q (multiclassSampleLoss v y) θ
      ≤ (∑ k : Fin K, ∑ l : Fin K, |softmaxJacMatrix v θ k l|) * (lpNorm q v) ^ 2 := hstep1
    _ ≤ (4 * multiclassSampleLoss v y θ) * (lpNorm q v) ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_abs_softmaxJacMatrix_le v y θ) (sq_nonneg _)
    _ = 4 * (lpNorm q v) ^ 2 * multiclassSampleLoss v y θ := by ring

private theorem multiclassSampleLoss_nonneg {K : ℕ} {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (y : Fin K) (θ : EuclideanSpace ℝ (Fin K × ι)) :
    0 ≤ multiclassSampleLoss v y θ :=
  neg_nonneg.mpr (Real.log_nonpos (Finset.softmax_pos ⟨y, Finset.mem_univ y⟩ _ y).le
    (Finset.softmax_le_one _ (Finset.mem_univ y)))

private theorem hasGradientAt_multiclassLoss {n K : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K)
    (θ : EuclideanSpace ℝ (Fin K × ι)) :
    HasGradientAt (multiclassLoss x c)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, multiclassSampleGrad (x i) (c i) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun η ↦ ∑ i : Fin n, multiclassSampleLoss (x i) (c i) η)
      (∑ i : Fin n, InnerProductSpace.toDual ℝ _ (multiclassSampleGrad (x i) (c i) θ)) θ := by
    convert HasFDerivAt.sum fun i (_ : i ∈ (univ : Finset (Fin n))) ↦
      hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_multiclassSampleLoss (x i) (c i) θ) with η
    simp
  have heq : multiclassLoss x c =
      fun η ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, multiclassSampleLoss (x i) (c i) η := by
    ext η; simp [multiclassLoss_def, multiclassSampleLoss, multiclassProb]
  rw [heq]; convert hsum.const_mul (n : ℝ)⁻¹ using 1; rw [map_smul, map_sum]

/-- Multiclass cross-entropy loss is twice continuously differentiable and non-negative
everywhere (`IsNonnegC2`). -/
theorem multiclassLoss_isNonnegC2 {n K : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K) :
    IsNonnegC2 (multiclassLoss x c) := by
  rw [isNonnegC2_iff]
  refine ⟨?_, fun θ ↦ ?_⟩
  · have hfn : multiclassLoss x c =
        fun θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, multiclassSampleLoss (x i) (c i) θ := by
      ext θ; exact multiclassLoss_def x c θ
    rw [hfn]; refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
    have hneK : (univ : Finset (Fin K)).Nonempty := ⟨c i, Finset.mem_univ (c i)⟩
    have hlin : ∀ k : Fin K, ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin K × ι) ↦
        ⟪x i, blockRow θ k⟫) := fun k ↦
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (x i)).comp (blockRowCLM k)).contDiff
    have hsoftmax_eq : (fun θ : EuclideanSpace ℝ (Fin K × ι) ↦
        multiclassProb (x i) θ (c i)) =
        (fun θ ↦ Real.exp ⟪x i, blockRow θ (c i)⟫ / ∑ k : Fin K, Real.exp ⟪x i, blockRow θ k⟫) :=
      rfl
    have hcd : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin K × ι) ↦
        multiclassProb (x i) θ (c i)) := by
      rw [hsoftmax_eq]
      exact (hlin (c i)).exp.div (ContDiff.sum fun k _ ↦ (hlin k).exp)
        fun _ ↦ (Finset.sum_exp_pos hneK _).ne'
    exact (hcd.log fun _ ↦ (Finset.softmax_pos hneK _ (c i)).ne').neg
  · rw [multiclassLoss_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ multiclassSampleLoss_nonneg (x i) (c i) θ)

/-- Multiclass cross-entropy loss satisfies `(0, 4 max_i ‖x_i‖_q²)` non-uniform smoothness
(`IsNUS`) for all Hölder conjugate exponents `(p, q)`. -/
theorem multiclassLoss_isNUS {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K) :
    IsNUS p q 0 (4 * (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2)
      (multiclassLoss x c) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let M : ℝ := (univ : Finset (Fin n)).sup' univ_nonempty fun i ↦ (lpNorm q (x i)) ^ 2
  have hM_nn : 0 ≤ M := (sq_nonneg (lpNorm q (x 0))).trans
    (Finset.le_sup' (fun i : Fin n ↦ (lpNorm q (x i)) ^ 2) (Finset.mem_univ 0))
  rw [isNUS_iff]
  refine ⟨hpq, le_rfl, mul_nonneg (by norm_num) hM_nn, fun θ ↦ ?_⟩
  have hgrad_eq : gradient (multiclassLoss x c) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (multiclassSampleLoss (x i) (c i)) := by
    ext η kd; simp only [Pi.smul_apply, Finset.sum_apply]
    rw [(hasGradientAt_multiclassLoss x c η).gradient]
    simp [(hasGradientAt_multiclassSampleLoss _ _ η).gradient]
  have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (gradient (multiclassSampleLoss (x i) (c i))) θ :=
    fun i ↦ by
      rw [gradient_eq (hasGradientAt_multiclassSampleLoss (x i) (c i))]
      have hneK : (univ : Finset (Fin K)).Nonempty := ⟨c i, Finset.mem_univ (c i)⟩
      have hlin : ∀ l : Fin K, ContDiff ℝ 1 (fun η : EuclideanSpace ℝ (Fin K × ι) ↦
          ⟪x i, blockRow η l⟫) := fun l ↦
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (x i)).comp (blockRowCLM l)).contDiff
      exact (ContDiff.sum fun k _ ↦ (((hlin k).exp.div (ContDiff.sum fun l _ ↦ (hlin l).exp)
        fun _ ↦ (Finset.sum_exp_pos hneK _).ne').sub contDiff_const).smul
          contDiff_const).differentiable one_ne_zero θ
  have hfderiv : hessianCLM (multiclassLoss x c) θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, hessianCLM (multiclassSampleLoss (x i) (c i)) θ := by
    rw [hessianCLM_def, hgrad_eq]; simp_rw [hessianCLM_def]
    exact ((HasFDerivAt.sum fun i _ ↦ (hdiff i).hasFDerivAt).const_smul (n : ℝ)⁻¹).fderiv
  rw [hessianOpNorm_def, hfderiv, clmLpOpNorm_smul hp1 hq1,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), zero_add]
  calc (n : ℝ)⁻¹ * clmLpOpNorm p q (∑ i : Fin n, hessianCLM (multiclassSampleLoss (x i) (c i)) θ)
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, hessianOpNorm p q (multiclassSampleLoss (x i) (c i)) θ := by
        simp_rw [hessianOpNorm_def]
        exact mul_le_mul_of_nonneg_left (clmLpOpNorm_sum_le hp1 hq1 univ _)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 4 * (lpNorm q (x i)) ^ 2 *
          multiclassSampleLoss (x i) (c i) θ := by
        gcongr with i; exact hessianOpNorm_multiclassSampleLoss_le hpq (x i) (c i) θ
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 4 * M * multiclassSampleLoss (x i) (c i) θ := by
        gcongr with i
        · exact multiclassSampleLoss_nonneg (x i) (c i) θ
        · exact Finset.le_sup' (fun j : Fin n ↦ (lpNorm q (x j)) ^ 2) (Finset.mem_univ i)
    _ = 4 * M * multiclassLoss x c θ := by
        rw [← Finset.mul_sum, multiclassLoss_def]
        simp only [multiclassSampleLoss, multiclassProb]; ring

private noncomputable def marginObj {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (hK : 2 ≤ K) (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K)
    (θ : EuclideanSpace ℝ (Fin K × ι)) : ℝ :=
  (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦
    ((univ : Finset (Fin K)).erase (c i)).inf' (erase_trueLabel_nonempty hK (c i)) fun k ↦
      ⟪x i, blockRow θ (c i) - blockRow θ k⟫

/-- When the normalized multiclass margin `multiclassMargin hK p x c` is strictly positive,
the infimum of `multiclassLoss x c` over parameter space is `0`. -/
theorem multiclassLoss_optVal_eq_zero {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (hK : 2 ≤ K) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K)
    (hγ : 0 < multiclassMargin hK p x c) :
    optVal (multiclassLoss x c) = 0 := by
  have hc2 := multiclassLoss_isNonnegC2 x c
  apply le_antisymm _ hc2.optVal_nonneg
  have hbdd : BddAbove (marginObj hK x c '' {θ | lpNorm p θ ≤ 1}) := by
    obtain ⟨k₀, hk₀⟩ := erase_trueLabel_nonempty hK (c 0)
    refine ⟨2 * ∑ d : ι, |(x 0).ofLp d|, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    refine ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin n))).trans (Finset.inf'_le _ hk₀)).trans ?_
    calc ⟪x 0, blockRow θ (c 0) - blockRow θ k₀⟫
        ≤ |⟪x 0, blockRow θ (c 0) - blockRow θ k₀⟫| := le_abs_self _
      _ ≤ ∑ d : ι, |(θ.ofLp (c 0, d) - θ.ofLp (k₀, d)) * (x 0).ofLp d| := by
          simpa [PiLp.inner_apply, blockRow_ofLp] using Finset.abs_sum_le_sum_abs
            (fun d : ι ↦ (θ.ofLp (c 0, d) - θ.ofLp (k₀, d)) * (x 0).ofLp d) univ
      _ ≤ ∑ d : ι, 2 * |(x 0).ofLp d| := Finset.sum_le_sum fun d _ ↦ by
          rw [abs_mul]
          have hc0 : |θ.ofLp (c 0, d)| ≤ 1 := (abs_coord_le_lpNorm hp θ (c 0, d)).trans hθ
          have hk0 : |θ.ofLp (k₀, d)| ≤ 1 := (abs_coord_le_lpNorm hp θ (k₀, d)).trans hθ
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
      _ = 2 * ∑ d : ι, |(x 0).ofLp d| := (Finset.mul_sum _ _ _).symm
  rw [multiclassMargin_def] at hγ
  obtain ⟨m, ⟨u, _, hm_eq⟩, hm_pos⟩ := (lt_csSup_iff hbdd
    ⟨_, ⟨0, by simp [lpNorm_zero p hp], rfl⟩⟩).mp hγ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let t : ℝ := max 0 (Real.log (K / ε) / m)
  have ht_nn : 0 ≤ t := le_max_left _ _
  have hsample : ∀ i : Fin n, multiclassSampleLoss (x i) (c i) (t • u) ≤ ε := by
    intro i; have hneK : (univ : Finset (Fin K)).Nonempty := ⟨c i, Finset.mem_univ (c i)⟩
    have hexp_sum : ∑ k : Fin K, Real.exp ⟪x i, blockRow (t • u) k⟫ ≤
        Real.exp ⟪x i, blockRow (t • u) (c i)⟫ * (1 + (K : ℝ) * Real.exp (-(t * m))) := by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (c i)), mul_add, mul_one]
      refine add_le_add le_rfl ?_
      calc ∑ k ∈ univ.erase (c i), Real.exp ⟪x i, blockRow (t • u) k⟫
          = ∑ k ∈ univ.erase (c i), Real.exp ⟪x i, blockRow (t • u) (c i)⟫ *
              Real.exp (⟪x i, blockRow (t • u) k⟫ - ⟪x i, blockRow (t • u) (c i)⟫) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.exp_add]; congr 1; ring
        _ ≤ ∑ _k ∈ univ.erase (c i), Real.exp ⟪x i, blockRow (t • u) (c i)⟫ *
              Real.exp (-(t * m)) := Finset.sum_le_sum fun k hk ↦ by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
            have hku : m ≤ ⟪x i, blockRow u (c i) - blockRow u k⟫ := hm_eq ▸
              (Finset.inf'_le _ (Finset.mem_univ i)).trans (Finset.inf'_le _ hk)
            have hbr : ∀ l : Fin K, blockRow (t • u) l = t • blockRow u l := fun l ↦ by
              ext d; simp [blockRow_ofLp]
            rw [hbr k, hbr (c i), inner_smul_right, inner_smul_right]
            have hsub : t * ⟪x i, blockRow u k⟫ - t * ⟪x i, blockRow u (c i)⟫ =
                -(t * ⟪x i, blockRow u (c i) - blockRow u k⟫) := by rw [inner_sub_right]; ring
            rw [hsub, neg_le_neg_iff]; exact mul_le_mul_of_nonneg_left hku ht_nn
        _ ≤ Real.exp ⟪x i, blockRow (t • u) (c i)⟫ * ((K : ℝ) * Real.exp (-(t * m))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              mul_comm ((univ.erase (c i)).card : ℝ), mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
              (Real.exp_nonneg _)
            exact_mod_cast (Finset.card_le_univ (univ.erase (c i))).trans_eq (Finset.card_fin K)
    have hprob_lb : (1 + (K : ℝ) * Real.exp (-(t * m)))⁻¹ ≤ multiclassProb (x i) (t • u) (c i) := by
      rw [multiclassProb, Finset.softmax_apply, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (Finset.sum_exp_pos hneK _), one_mul]
      exact hexp_sum
    have hlog := Real.log_le_log (by positivity) hprob_lb
    rw [Real.log_inv] at hlog
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (K : ℝ) * Real.exp (-(t * m)))
    have hloss_ub : multiclassSampleLoss (x i) (c i) (t • u) ≤ (K : ℝ) * Real.exp (-(t * m)) := by
      simp only [multiclassSampleLoss]; linarith
    have htm : Real.log (K / ε) ≤ t * m := (div_le_iff₀ hm_pos).mp (le_max_right _ _)
    have hexp_tm : Real.exp (-(t * m)) ≤ ε / K := by
      have h1 : -(t * m) ≤ Real.log (ε / K) := by
        rw [Real.log_div hε.ne' hK_pos.ne']; rw [Real.log_div hK_pos.ne' hε.ne'] at htm; linarith
      exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (div_pos hε hK_pos))
    exact hloss_ub.trans ((mul_le_mul_of_nonneg_left hexp_tm hK_pos.le).trans_eq
      (mul_div_cancel₀ ε hK_pos.ne'))
  refine (hc2.optVal_le (t • u)).trans ?_; rw [multiclassLoss_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, -Real.log ((univ : Finset (Fin K)).softmax
          (fun k ↦ ⟪x i, blockRow (t • u) k⟫) (c i))
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsample i)
          (inv_nonneg.mpr hn_pos.le)
    _ = ε := by simp [hn_pos.ne']

private theorem multiclassMargin_sum_one_sub_le_grad {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (hK : 2 ≤ K) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K)
    (θ : EuclideanSpace ℝ (Fin K × ι)) :
    multiclassMargin hK p x c *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 - multiclassProb (x i) θ (c i))) ≤
      lpNorm q (gradient (multiclassLoss x c) θ) := by
  classical
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let S : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - multiclassProb (x i) θ (c i))
  have hS_nn : 0 ≤ S := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (Finset.softmax_le_one _ (Finset.mem_univ (c i))))
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · change multiclassMargin hK p x c * S ≤ lpNorm q (gradient (multiclassLoss x c) θ)
    rw [← hS0, mul_zero]; exact lpNorm_nonneg hq1 _
  have hpt : ∀ u : EuclideanSpace ℝ (Fin K × ι), lpNorm p u ≤ 1 →
      marginObj hK x c u * S ≤ lpNorm q (gradient (multiclassLoss x c) θ) := by
    intro u _
    have hsample_inner : ∀ i : Fin n,
        marginObj hK x c u * (1 - multiclassProb (x i) θ (c i)) ≤
          -⟪u, multiclassSampleGrad (x i) (c i) θ⟫ := by
      intro i; have hneK : (univ : Finset (Fin K)).Nonempty := ⟨c i, Finset.mem_univ (c i)⟩
      have hsum_prob : ∑ k : Fin K, multiclassProb (x i) θ k = 1 := Finset.sum_softmax hneK _
      have herase_prob : ∑ k ∈ univ.erase (c i), multiclassProb (x i) θ k =
          1 - multiclassProb (x i) θ (c i) := by
        linarith [Finset.add_sum_erase univ (multiclassProb (x i) θ) (Finset.mem_univ (c i))]
      have hinner : -⟪u, multiclassSampleGrad (x i) (c i) θ⟫ =
          ∑ k ∈ univ.erase (c i),
            multiclassProb (x i) θ k * ⟪x i, blockRow u (c i) - blockRow u k⟫ := by
        rw [inner_eq_sum_blockRow]
        simp_rw [blockRow_multiclassSampleGrad, inner_smul_right]
        have hcomm : ∀ k : Fin K, ⟪blockRow u k, x i⟫ = ⟪x i, blockRow u k⟫ := fun k ↦
          real_inner_comm (x i) (blockRow u k)
        simp_rw [hcomm]
        have hsplit : -(∑ k : Fin K,
            (multiclassProb (x i) θ k - if k = c i then 1 else 0) * ⟪x i, blockRow u k⟫) =
            ⟪x i, blockRow u (c i)⟫ -
              ∑ k : Fin K, multiclassProb (x i) θ k * ⟪x i, blockRow u k⟫ := by
          simp [sub_mul, Finset.sum_sub_distrib]
        have hci : ⟪x i, blockRow u (c i)⟫ =
            ∑ k : Fin K, multiclassProb (x i) θ k * ⟪x i, blockRow u (c i)⟫ := by
          rw [← Finset.sum_mul, hsum_prob, one_mul]
        rw [hsplit, hci, ← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase univ _ (Finset.mem_univ (c i)), sub_self, zero_add]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [inner_sub_right, mul_sub]
      rw [hinner, ← herase_prob, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [mul_comm (multiclassProb (x i) θ k)]
      exact mul_le_mul_of_nonneg_right
        ((Finset.inf'_le _ (Finset.mem_univ i)).trans (Finset.inf'_le _ hk))
        (Finset.softmax_nonneg _ _ k)
    have hgrad_inner : marginObj hK x c u * S ≤ ⟪-u, gradient (multiclassLoss x c) θ⟫ := by
      rw [(hasGradientAt_multiclassLoss x c θ).gradient, inner_neg_left, inner_smul_right,
        inner_sum]
      have hneg : -((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u, multiclassSampleGrad (x i) (c i) θ⟫) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, -⟪u, multiclassSampleGrad (x i) (c i) θ⟫ := by
        rw [Finset.sum_neg_distrib]; ring
      rw [hneg]; simp only [S]
      rw [← mul_assoc, mul_comm (marginObj hK x c u) (n : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsample_inner i)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    exact hgrad_inner.trans ((inner_le_lpNorm_mul_lpNorm hpq (-u) _).trans
      (mul_le_of_le_one_left (lpNorm_nonneg hq1 _) (by rwa [lpNorm_neg p hp1])))
  rw [multiclassMargin_def]
  rw [← le_div_iff₀ hS_pos]
  refine csSup_le ⟨_, ⟨0, by simp [lpNorm_zero p hp1], rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩; exact (le_div_iff₀ hS_pos).mpr (hpt u hu)

private theorem neg_log_le_two_mul_one_sub {u : ℝ} (hu_half : (1 : ℝ) / 2 ≤ u) (hu_one : u ≤ 1) :
    -Real.log u ≤ 2 * (1 - u) := by
  let a : ℝ := 2 * (1 - u)
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by dsimp [a]; linarith : 0 ≤ a)
    (by linarith : 0 ≤ 2 * u - 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one (by dsimp [a]; ring)
  rw [show a * (1 / 2 : ℝ) + (2 * u - 1) * 1 = u by dsimp [a]; ring, Real.one_rpow, mul_one] at hgm
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) a) hgm
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [show 0 ≤ a by dsimp [a]; linarith]

/-- In the low-loss regime `multiclassLoss x c θ ≤ ln 2 / n` under positive normalized margin,
the gradient satisfies `(γ_p / 2) (f(θ) - f*) ≤ ‖∇ f(θ)‖_q`. -/
theorem multiclassLoss_le_grad_of_le_log_two {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (hK : 2 ≤ K) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K)
    (hγ : 0 < multiclassMargin hK p x c)
    {θ : EuclideanSpace ℝ (Fin K × ι)} (hθ : multiclassLoss x c θ ≤ Real.log 2 / n) :
    (multiclassMargin hK p x c / 2) * (multiclassLoss x c θ - optVal (multiclassLoss x c)) ≤
      lpNorm q (gradient (multiclassLoss x c) θ) := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  rw [multiclassLoss_optVal_eq_zero hK hp1 x c hγ, sub_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_le : ∑ i : Fin n, multiclassSampleLoss (x i) (c i) θ ≤ Real.log 2 := by
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, multiclassSampleLoss (x i) (c i) θ ≤ Real.log 2 / n := by
      simpa [multiclassLoss_def, multiclassSampleLoss, multiclassProb] using hθ
    have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_div_cancel₀ _ hn_pos.ne'] at h2
  have hpt : ∀ i : Fin n,
      multiclassSampleLoss (x i) (c i) θ / 2 ≤ 1 - multiclassProb (x i) θ (c i) := fun i ↦ by
    have hfi : multiclassSampleLoss (x i) (c i) θ ≤ Real.log 2 :=
      (Finset.single_le_sum (fun j _ ↦ multiclassSampleLoss_nonneg (x j) (c j) θ)
        (Finset.mem_univ i)).trans hsum_le
    have hpos : 0 < multiclassProb (x i) θ (c i) :=
      Finset.softmax_pos ⟨c i, Finset.mem_univ (c i)⟩ _ (c i)
    have hhalf : (1 : ℝ) / 2 ≤ multiclassProb (x i) θ (c i) := by
      have hlog : Real.log ((1 : ℝ) / 2) ≤ Real.log (multiclassProb (x i) θ (c i)) := by
        rw [one_div, Real.log_inv]; simp only [multiclassSampleLoss] at hfi; linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), Real.exp_log hpos] at hexp
    have hbound := neg_log_le_two_mul_one_sub hhalf (Finset.softmax_le_one _ (Finset.mem_univ _))
    simp only [multiclassSampleLoss]; linarith
  calc (multiclassMargin hK p x c / 2) * multiclassLoss x c θ
      = multiclassMargin hK p x c *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, multiclassSampleLoss (x i) (c i) θ / 2) := by
        rw [multiclassLoss_def, ← Finset.sum_div]
        simp only [multiclassSampleLoss, multiclassProb]; ring
    _ ≤ multiclassMargin hK p x c *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 - multiclassProb (x i) θ (c i))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
            (inv_nonneg.mpr hn_pos.le)) hγ.le
    _ ≤ lpNorm q (gradient (multiclassLoss x c) θ) :=
        multiclassMargin_sum_one_sub_le_grad hK hpq x c θ

/-- Low-loss Łojasiewicz bound with class-scaled modulus `γ_p / K`:
`(γ_p / K) (f(θ) - f*) ≤ ‖∇ f(θ)‖_q` whenever `multiclassLoss x c θ ≤ ln 2 / n`. -/
theorem multiclassLoss_le_grad_div_classes_of_le_log_two {n K : ℕ} {ι : Type*} [Fintype ι]
    [NeZero n] (hK : 2 ≤ K) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K)
    (hγ : 0 < multiclassMargin hK p x c)
    {θ : EuclideanSpace ℝ (Fin K × ι)} (hθ : multiclassLoss x c θ ≤ Real.log 2 / n) :
    (multiclassMargin hK p x c / K) * (multiclassLoss x c θ - optVal (multiclassLoss x c)) ≤
      lpNorm q (gradient (multiclassLoss x c) θ) := by
  have hc2 := multiclassLoss_isNonnegC2 x c
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hγ.le zero_lt_two
    (by exact_mod_cast hK)) (hc2.sub_optVal_nonneg θ)).trans
    (multiclassLoss_le_grad_of_le_log_two hK hpq x c hγ hθ)

private theorem one_sub_sum_one_sub_le_prod {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp0 : ∀ a ∈ s, 0 ≤ p a) (hp1 : ∀ a ∈ s, p a ≤ 1) :
    1 - ∑ a ∈ s, (1 - p a) ≤ ∏ a ∈ s, p a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hu0 : ∀ b ∈ u, 0 ≤ p b := fun b hb ↦ hp0 b (Finset.mem_insert_of_mem hb)
    have hu1 : ∀ b ∈ u, p b ≤ 1 := fun b hb ↦ hp1 b (Finset.mem_insert_of_mem hb)
    have hpa0 : 0 ≤ p a := hp0 a (Finset.mem_insert_self a u)
    have hpa1 : p a ≤ 1 := hp1 a (Finset.mem_insert_self a u)
    have hS_nn : 0 ≤ ∑ b ∈ u, (1 - p b) :=
      Finset.sum_nonneg fun b hb ↦ sub_nonneg.mpr (hu1 b hb)
    rcases le_or_gt (1 - ∑ b ∈ u, (1 - p b)) 0 with hneg | hpos
    · exact (by linarith : 1 - (1 - p a + ∑ b ∈ u, (1 - p b)) ≤ 0).trans
        (mul_nonneg hpa0 (Finset.prod_nonneg hu0))
    · calc 1 - (1 - p a + ∑ b ∈ u, (1 - p b)) = p a - ∑ b ∈ u, (1 - p b) := by ring
        _ ≤ p a * (1 - ∑ b ∈ u, (1 - p b)) := by nlinarith
        _ ≤ p a * ∏ b ∈ u, p b := mul_le_mul_of_nonneg_left (ih hu0 hu1) hpa0

/-- In the high-loss regime `ln 2 / n < multiclassLoss x c θ` under positive normalized margin,
the gradient norm is bounded away from zero: `γ_p / (2 n) ≤ ‖∇ f(θ)‖_q`. -/
theorem multiclassLoss_grad_ge_of_gt_log_two {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (hK : 2 ≤ K) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K)
    (hγ : 0 < multiclassMargin hK p x c)
    {θ : EuclideanSpace ℝ (Fin K × ι)} (hθ : Real.log 2 / n < multiclassLoss x c θ) :
    multiclassMargin hK p x c / (2 * n) ≤ lpNorm q (gradient (multiclassLoss x c) θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_gt : Real.log 2 < ∑ i : Fin n, multiclassSampleLoss (x i) (c i) θ := by
    have h1 : Real.log 2 / n < (n : ℝ)⁻¹ * ∑ i : Fin n, multiclassSampleLoss (x i) (c i) θ := by
      simpa [multiclassLoss_def, multiclassSampleLoss, multiclassProb] using hθ
    have h2 := mul_lt_mul_of_pos_left h1 hn_pos
    rwa [mul_div_cancel₀ _ hn_pos.ne', ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h2
  have hpos_prob : ∀ i : Fin n, 0 < multiclassProb (x i) θ (c i) := fun i ↦
    Finset.softmax_pos ⟨c i, Finset.mem_univ (c i)⟩ _ (c i)
  have hprod_le : ∏ i : Fin n, multiclassProb (x i) θ (c i) ≤ (1 : ℝ) / 2 := by
    have hlog_prod : Real.log (∏ i : Fin n, multiclassProb (x i) θ (c i)) <
        Real.log ((1 : ℝ) / 2) := by
      rw [Real.log_prod fun i _ ↦ (hpos_prob i).ne', one_div, Real.log_inv]
      simp only [multiclassSampleLoss, Finset.sum_neg_distrib] at hsum_gt; linarith
    have hexp := (Real.exp_lt_exp.mpr hlog_prod).le
    rwa [Real.exp_log (Finset.prod_pos fun i _ ↦ hpos_prob i),
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hexp
  have hweier := one_sub_sum_one_sub_le_prod (univ : Finset (Fin n))
    (fun i ↦ multiclassProb (x i) θ (c i)) (fun i _ ↦ (hpos_prob i).le)
    (fun i _ ↦ Finset.softmax_le_one _ (Finset.mem_univ (c i)))
  calc multiclassMargin hK p x c / (2 * n)
      = multiclassMargin hK p x c * ((n : ℝ)⁻¹ * ((1 : ℝ) / 2)) := by ring
    _ ≤ multiclassMargin hK p x c *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (1 - multiclassProb (x i) θ (c i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
          (inv_nonneg.mpr hn_pos.le)) hγ.le
    _ ≤ lpNorm q (gradient (multiclassLoss x c) θ) :=
        multiclassMargin_sum_one_sub_le_grad hK hpq x c θ

/-- Counterexample showing that replacing `multiclassMargin` with the literal formula
`multiclassMinMarginRaw` (`⟪x_i, θ_{c_i}⟫ - min_{k ≠ c_i} ⟪x_i, θ_k⟫`) allows a non-separable
three-class dataset (`n = 2`, `K = 3`) to have strictly positive raw margin while both
`optVal (multiclassLoss x c) ≥ ln 2 > 0` and the high-loss gradient lower bound fail. -/
theorem multiclass_raw_margin_counterexample :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (c : Fin 2 → Fin 3)
      (θ : EuclideanSpace ℝ (Fin 3 × Fin 1)),
      have hK : 2 ≤ 3 := by decide
      1 ≤ multiclassMinMarginRaw hK 2 x c ∧
      Real.log 2 ≤ optVal (multiclassLoss x c) ∧
      Real.log 2 / 2 < multiclassLoss x c θ ∧
      lpNorm 2 (gradient (multiclassLoss x c) θ) < multiclassMinMarginRaw hK 2 x c / (2 * 2) := by
  have hK : 2 ≤ 3 := by decide
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let c : Fin 2 → Fin 3 := ![0, 1]
  let θ₁ : EuclideanSpace ℝ (Fin 3 × Fin 1) :=
    WithLp.toLp 2 fun kd ↦ if kd.1 = 2 then (-10 : ℝ) else 0
  have hraw_ge1 : 1 ≤ multiclassMinMarginRaw hK 2 x c := by
    let rawObj : EuclideanSpace ℝ (Fin 3 × Fin 1) → ℝ := fun θ ↦
      (univ : Finset (Fin 2)).inf' univ_nonempty fun i ↦
        ⟪x i, blockRow θ (c i)⟫ -
          ((univ : Finset (Fin 3)).erase (c i)).inf' (erase_trueLabel_nonempty hK (c i)) fun k ↦
            ⟪x i, blockRow θ k⟫
    let θ₀ : EuclideanSpace ℝ (Fin 3 × Fin 1) :=
      WithLp.toLp 2 fun kd ↦ if kd.1 = 2 then (-1 : ℝ) else 0
    have hθ₀_norm : lpNorm 2 θ₀ ≤ 1 := by
      rw [lpNorm_two, PiLp.norm_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_three]
      simp [θ₀]
    have hbdd : BddAbove (rawObj '' {θ | lpNorm 2 θ ≤ 1}) := by
      refine ⟨2, ?_⟩; rintro _ ⟨θ, hθ, rfl⟩
      have hinf0 : rawObj θ ≤ ⟪x 0, blockRow θ (c 0)⟫ -
          ((univ : Finset (Fin 3)).erase (c 0)).inf' (erase_trueLabel_nonempty hK (c 0))
            (fun k ↦ ⟪x 0, blockRow θ k⟫) :=
        Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))
      have hc0 : |θ.ofLp (0, 0)| ≤ 1 :=
        (abs_coord_le_lpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2) θ (0, 0)).trans hθ
      have hc0_le : θ.ofLp (0, 0) ≤ 1 := (abs_le.mp hc0).2
      have hval0 : ⟪x 0, blockRow θ (c 0)⟫ = θ.ofLp (0, 0) := by
        simp [PiLp.inner_apply, x, c, blockRow_ofLp]
      have hmin_lb : -1 ≤ ((univ : Finset (Fin 3)).erase (c 0)).inf'
          (erase_trueLabel_nonempty hK (c 0)) (fun k ↦ ⟪x 0, blockRow θ k⟫) := by
        rw [Finset.le_inf'_iff]; intro k _
        have hk : |θ.ofLp (k, 0)| ≤ 1 :=
          (abs_coord_le_lpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2) θ (k, 0)).trans hθ
        have hvalk : ⟪x 0, blockRow θ k⟫ = θ.ofLp (k, 0) := by
          simp [PiLp.inner_apply, x, blockRow_ofLp]
        rw [hvalk]; exact (abs_le.mp hk).1
      rw [hval0] at hinf0
      linarith
    have hval_θ₀ : 1 ≤ rawObj θ₀ := by
      dsimp only [rawObj]; rw [Finset.le_inf'_iff]; intro i _
      have hm : (2 : Fin 3) ∈ (univ : Finset (Fin 3)).erase (c i) := by fin_cases i <;> decide
      have hmin := Finset.inf'_le (s := (univ : Finset (Fin 3)).erase (c i))
        (fun k ↦ ⟪x i, blockRow θ₀ k⟫) hm
      have h2 : ⟪x i, blockRow θ₀ 2⟫ = -1 := by simp [PiLp.inner_apply, x, θ₀, blockRow_ofLp]
      have hci : ⟪x i, blockRow θ₀ (c i)⟫ = 0 := by
        fin_cases i <;> simp [PiLp.inner_apply, x, c, θ₀, blockRow_ofLp]
      linarith
    rw [multiclassMinMarginRaw_def]
    exact hval_θ₀.trans (le_csSup hbdd ⟨θ₀, hθ₀_norm, rfl⟩)
  have hloss_ge : ∀ θ : EuclideanSpace ℝ (Fin 3 × Fin 1), Real.log 2 ≤ multiclassLoss x c θ := by
    intro θ; rw [multiclassLoss_def, Fin.sum_univ_two]
    have hinner_eq : ∀ (i : Fin 2) (k : Fin 3), ⟪x i, blockRow θ k⟫ = θ.ofLp (k, 0) :=
      fun _ _ ↦ by simp [PiLp.inner_apply, x, blockRow_ofLp]
    simp_rw [hinner_eq]
    let a : ℝ := Real.exp (θ.ofLp (0, 0)); let b : ℝ := Real.exp (θ.ofLp (1, 0))
    let Z : ℝ := a + b + Real.exp (θ.ofLp (2, 0))
    have ha : 0 < a := Real.exp_pos _; have hb : 0 < b := Real.exp_pos _
    have hZ_pos : 0 < Z := by dsimp [Z]; positivity
    have hZ : ∑ k : Fin 3, Real.exp (θ.ofLp (k, 0)) = Z := by rw [Fin.sum_univ_three]
    have hp0 : (univ : Finset (Fin 3)).softmax (fun k ↦ θ.ofLp (k, 0)) (c 0) = a / Z := by
      simp [Finset.softmax_apply, c, hZ, a]
    have hp1 : (univ : Finset (Fin 3)).softmax (fun k ↦ θ.ofLp (k, 0)) (c 1) = b / Z := by
      simp [Finset.softmax_apply, c, hZ, b]
    rw [hp0, hp1]
    have habZ : (a / Z) * (b / Z) ≤ (1 : ℝ) / 4 := by
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos hZ_pos hZ_pos)]
      have hZ_gt : a + b ≤ Z := by dsimp [Z]; linarith [Real.exp_pos (θ.ofLp (2, 0))]
      nlinarith [sq_nonneg (a - b)]
    have hlog_ab := Real.log_le_log (mul_pos (div_pos ha hZ_pos) (div_pos hb hZ_pos)) habZ
    have hlog4 : Real.log ((1 : ℝ) / 4) = -2 * Real.log 2 := by
      rw [(by norm_num : ((1 : ℝ) / 4) = (2 ^ 2 : ℝ)⁻¹), Real.log_inv, Real.log_pow]; ring
    rw [Real.log_mul (div_pos ha hZ_pos).ne' (div_pos hb hZ_pos).ne', hlog4] at hlog_ab
    linarith
  refine ⟨x, c, θ₁, hraw_ge1, ?_, by linarith [Real.log_pos one_lt_two, hloss_ge θ₁], ?_⟩
  · rw [optVal_def]; exact le_ciInf hloss_ge
  · let e : ℝ := Real.exp (-10)
    have he_pos : 0 < e := Real.exp_pos (-10)
    have he_le : e ≤ 1 / 11 := by
      rw [show e = (Real.exp 10)⁻¹ from Real.exp_neg 10, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 10])
    have hZ : ∀ i : Fin 2, ∑ k : Fin 3, Real.exp ⟪x i, blockRow θ₁ k⟫ = 2 + e := fun i ↦ by
      rw [Fin.sum_univ_three]; simp [PiLp.inner_apply, x, θ₁, blockRow_ofLp, e]; ring
    have hg : gradient (multiclassLoss x c) θ₁ =
        (2 : ℝ)⁻¹ • ∑ i : Fin 2, multiclassSampleGrad (x i) (c i) θ₁ :=
      (hasGradientAt_multiclassLoss x c θ₁).gradient
    have hnorm1 : lpNorm 1 (gradient (multiclassLoss x c) θ₁) = 2 * e / (2 + e) := by
      rw [lpNorm_one, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one,
        Fin.sum_univ_one, Fin.sum_univ_one, hg]
      have hp0 : ∀ i : Fin 2, multiclassProb (x i) θ₁ 0 = 1 / (2 + e) := fun i ↦ by
        rw [multiclassProb, Finset.softmax_apply, hZ i]
        simp [PiLp.inner_apply, x, θ₁, blockRow_ofLp]
      have hp1 : ∀ i : Fin 2, multiclassProb (x i) θ₁ 1 = 1 / (2 + e) := fun i ↦ by
        rw [multiclassProb, Finset.softmax_apply, hZ i]
        simp [PiLp.inner_apply, x, θ₁, blockRow_ofLp]
      have hp2 : ∀ i : Fin 2, multiclassProb (x i) θ₁ 2 = e / (2 + e) := fun i ↦ by
        rw [multiclassProb, Finset.softmax_apply, hZ i]
        simp [PiLp.inner_apply, x, θ₁, blockRow_ofLp, e]
      simp only [Fin.sum_univ_two, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, multiclassSampleGrad_ofLp, hp0, hp1, hp2]
      simp only [x, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
        (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte, mul_one]
      have hneg0 : (2 : ℝ)⁻¹ * (1 / (2 + e) - 1 + (1 / (2 + e) - 0)) = -e / (2 * (2 + e)) := by
        field_simp; ring
      have hneg1 : (2 : ℝ)⁻¹ * (1 / (2 + e) - 0 + (1 / (2 + e) - 1)) = -e / (2 * (2 + e)) := by
        field_simp; ring
      have hpos2 : (2 : ℝ)⁻¹ * (e / (2 + e) - 0 + (e / (2 + e) - 0)) = e / (2 + e) := by
        field_simp; ring
      rw [hneg0, hneg1, hpos2, abs_div, abs_neg, abs_of_pos he_pos,
        abs_of_pos (by positivity : 0 < 2 * (2 + e)), abs_div, abs_of_pos he_pos,
        abs_of_pos (by positivity : 0 < 2 + e)]
      have hsum_eq : e / (2 * (2 + e)) + e / (2 * (2 + e)) + e / (2 + e) = 2 * e / (2 + e) := by
        field_simp; ring
      exact hsum_eq
    calc lpNorm 2 (gradient (multiclassLoss x c) θ₁)
        ≤ lpNorm 1 (gradient (multiclassLoss x c) θ₁) := lpNorm_le_lpNorm_one (by norm_num) _
      _ = 2 * e / (2 + e) := hnorm1
      _ < e := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      _ ≤ 1 / 11 := he_le
      _ < multiclassMinMarginRaw hK 2 x c / (2 * 2) := by linarith

end Multiclass

end Papers.arxiv_2605_30648
