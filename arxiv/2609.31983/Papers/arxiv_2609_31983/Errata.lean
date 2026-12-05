module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix",
   arXiv:2609.31983 (v1), https://arxiv.org/abs/2609.31983. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_31983.CrossClassAlignment
public import Papers.arxiv_2609_31983.CrossEntropyFisher
public import Papers.arxiv_2609_31983.HessianBulkProjection
public import Papers.arxiv_2609_31983.SubspaceDynamics

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Source Discrepancy Counterexample and Intended-Domain Non-Vacuity Witnesses

Formalizes:

1. A concrete multi-class cross-entropy counterexample
   (`thm_g_subspace_diff_unweighted_counterexample`) showing that the unweighted main-text display
   of Theorem 4 (`\label{thm:g_subspace_diff}`, line 225 of
   `main.tex`)
   does not hold in general when class sizes `n_c` are unequal: for `C = 2`, `p = 3`, `n = 20`
   (`n_0 = 2`, `n_1 = 18`), genuine softmax probabilities `p_{i,c} = softmax(z_i)_c`, and
   cross-entropy gradients `ĝ_i = J_iᵀ(p_i - e_{y_i})`,
   `σ_min(Uᵀ U')^2 = 4 / 5 < 23 / 25 = 1 - ‖Σ_bulk‖_2 / (4 σ_C(G')^2)`, whereas the exact
   class-weighted Appendix E bound `thm_g_subspace_diff` holds (`1 / 5 ≤ 4 / 5`).
2. An intended-domain joint-satisfiability theorem (`intended_domain_joint_witness`) showing that
   the standing and local hypotheses of `thm_subspace_change`, `thm_hessian_proj`,
   `thm_simplify_g_prime`, and `thm_g_subspace_diff` hold jointly on a non-degenerate `C = 2, p = 3,
   n = 20` cross-entropy instance.
3. A smooth quadratic multi-class cross-entropy model (`ceQuadLogits`, `ceQuadLoss`, `ceQuadGrad`,
   `ceQuadClassGrad`, `ceQuadHess`, `ceQuadClassHess`) and exact gradient-flow trajectory
   `ceQuadTraj(t) = (-t) • ceQuadGrad 0` at `t = 0` (`intended_domain_all_theorems_witness`)
   that directly invokes all four main theorems (`thm_subspace_change`, `thm_hessian_proj`,
   `thm_simplify_g_prime`, and `thm_g_subspace_diff`) on the same concrete `C = 2, p = 3, n = 20`
   model.

## Source correspondence

* `main.tex` (`arXiv:2609.31983v1`), Section 4.1
  (`\label{thm:g_subspace_diff}`, line 225) vs. Appendix E (lines 451–467).

## Formalization Notes

* `main.tex` (`arXiv:2609.31983v1`), Theorem 4
  (`\label{thm:g_subspace_diff}`, line 225): the main-text display writes `σ_C(G')^2` for the
  unweighted matrix `G'` whose `c`-th row is `g'_c`, omitting the class-proportion weights
  `√(n_c / n)` used in Appendix E (line 451). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_31983

section CounterexampleAndWitness

/-- Class labels for the `n = 20, C = 2` imbalanced counterexample (`n_0 = 2`, `n_1 = 18`). -/
def ceLabels : Fin 20 → Fin 2 :=
  fun i ↦ if i.val < 2 then 0 else 1

/-- Logit vectors `z_i ∈ ℝ^2` yielding exact rational softmax probabilities `(1/4, 3/4)` and
`(3/4, 1/4)`. -/
noncomputable def ceLogits : Fin 20 → Fin 2 → ℝ :=
  fun i ↦ if i.val = 1 then ![Real.log 3, 0] else ![0, Real.log 3]

/-- Per-sample logit Jacobians `J_i ∈ ℝ^{2 × 3}` realizing `ĝ_0 = (0,0,1)`, `ĝ_1 = (0,1,0)`,
and `ĝ_i = (1,0,0)` for `2 ≤ i < 20`. -/
noncomputable def ceJacobians : Fin 20 → Matrix (Fin 2) (Fin 3) ℝ :=
  fun i ↦
    if i.val = 0 then Matrix.of ![![0, 0, 0], ![0, 0, 4 / 3]]
    else if i.val = 1 then Matrix.of ![![0, 0, 0], ![0, 4, 0]]
    else Matrix.of ![![0, 0, 0], ![-4, 0, 0]]

/-- Orthonormal basis `U ∈ ℝ^{3 × 2}` of `span {g_0, g_1}`. -/
noncomputable def ceBasisU : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1 / Real.sqrt 2, 0], ![1 / Real.sqrt 2, 0]]

/-- Orthonormal basis `U' ∈ ℝ^{3 × 2}` of `span {g'_0, g'_1}`. -/
noncomputable def ceBasisU' : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![3 / Real.sqrt 10, 0], ![1 / Real.sqrt 10, 0]]

private lemma ceIndices_zero : classIndices ceLabels 0 = ({0, 1} : Finset (Fin 20)) := by
  ext i
  simp only [mem_classIndices, ceLabels, Finset.mem_insert, Finset.mem_singleton]
  fin_cases i <;> simp

private lemma ceIndices_one :
    classIndices ceLabels 1 = Finset.univ.filter (fun i : Fin 20 ↦ 2 ≤ i.val) := by
  ext i
  simp only [mem_classIndices, ceLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> simp

private lemma ceCount_zero : classCount ceLabels 0 = 2 := by
  rw [classCount_def, ceIndices_zero]
  decide

private lemma ceCount_one : classCount ceLabels 1 = 18 := by
  rw [classCount_def, ceIndices_one]
  decide

private lemma ceCount_pos (c : Fin 2) : 0 < classCount ceLabels c := by
  fin_cases c
  · simp [ceCount_zero]
  · simp [ceCount_one]

private lemma ceSoftmax_zero_branch {z : Fin 2 → ℝ} (hz : z = ![0, Real.log 3]) :
    Finset.softmax Finset.univ z 0 = 1 / 4 ∧ Finset.softmax Finset.univ z 1 = 3 / 4 := by
  have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hsum : ∑ j : Fin 2, Real.exp (z j) = 4 := by
    rw [Fin.sum_univ_two, hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero, hexp3]
    norm_num
  constructor
  · rw [Finset.softmax_apply, hsum, hz]
    simp
  · rw [Finset.softmax_apply, hsum, hz]
    simp [hexp3]

private lemma ceSoftmax_one_branch {z : Fin 2 → ℝ} (hz : z = ![Real.log 3, 0]) :
    Finset.softmax Finset.univ z 0 = 3 / 4 ∧ Finset.softmax Finset.univ z 1 = 1 / 4 := by
  have hexp3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  have hsum : ∑ j : Fin 2, Real.exp (z j) = 4 := by
    rw [Fin.sum_univ_two, hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero, hexp3]
    norm_num
  constructor
  · rw [Finset.softmax_apply, hsum, hz]
    simp [hexp3]
  · rw [Finset.softmax_apply, hsum, hz]
    simp

private lemma ceProb_eval (i : Fin 20) :
    (i = 0 → sampleSoftmax ceLogits i 0 = 1 / 4 ∧ sampleSoftmax ceLogits i 1 = 3 / 4) ∧
    (i = 1 → sampleSoftmax ceLogits i 0 = 3 / 4 ∧ sampleSoftmax ceLogits i 1 = 1 / 4) ∧
    (2 ≤ i.val → sampleSoftmax ceLogits i 0 = 1 / 4 ∧ sampleSoftmax ceLogits i 1 = 3 / 4) := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · subst h0
    exact ceSoftmax_zero_branch (by simp [ceLogits])
  · subst h1
    exact ceSoftmax_one_branch (by simp [ceLogits])
  · exact ceSoftmax_zero_branch (by simp [ceLogits, show i.val ≠ 1 by omega])

private lemma ceGrad_eval (i : Fin 20) :
    trueSampleGrad ceLogits ceLabels ceJacobians i =
      if i = 0 then ![0, 0, 1] else if i = 1 then ![0, 1, 0] else ![1, 0, 0] := by
  by_cases h0 : i = 0
  · subst h0
    have hp := (ceProb_eval 0).1 rfl
    ext k
    rw [trueSampleGrad_def, crossClassSampleGrad_def]
    simp only [Fin.sum_univ_two, ceLabels, ceJacobians, hp.1, hp.2]
    fin_cases k <;> simp
  · by_cases h1 : i = 1
    · subst h1
      have hp := (ceProb_eval 1).2.1 rfl
      ext k
      rw [trueSampleGrad_def, crossClassSampleGrad_def]
      simp only [Fin.sum_univ_two, ceLabels, ceJacobians, hp.1, hp.2]
      fin_cases k <;> simp
    · have hi2 : 2 ≤ i.val := by
        have hv0 : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        omega
      have hp := (ceProb_eval i).2.2 hi2
      ext k
      rw [trueSampleGrad_def, crossClassSampleGrad_def]
      simp only [Fin.sum_univ_two, ceLabels, ceJacobians,
        hp.1, hp.2, h0, h1, ↓reduceIte, show ¬i.val < 2 by omega, show i.val ≠ 0 by omega,
        show i.val ≠ 1 by omega]
      fin_cases k
      · simp; norm_num
      · simp
      · simp

private lemma ceClassGrad_zero :
    classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 0 =
      ![0, 1 / 2, 1 / 2] := by
  rw [classGradient_def, ceCount_zero, ceIndices_zero]
  ext k
  simp only [Pi.smul_apply, smul_eq_mul,
    Finset.sum_pair (by decide : (0 : Fin 20) ≠ 1), ceGrad_eval]
  fin_cases k <;> simp

private lemma ceClassGrad_one :
    classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 1 = ![1, 0, 0] := by
  rw [classGradient_def, ceCount_one]
  ext k
  have hsum : ∑ i ∈ classIndices ceLabels 1, trueSampleGrad ceLogits ceLabels ceJacobians i k =
      ∑ i ∈ classIndices ceLabels 1, (![1, 0, 0] : Fin 3 → ℝ) k := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ceIndices_one, Finset.mem_filter] at hi
    have h0 : i ≠ 0 := fun h ↦ by simp [h] at hi
    have h1 : i ≠ 1 := fun h ↦ by simp [h] at hi
    simp [ceGrad_eval i, h0, h1]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hsum, Finset.sum_const,
    nsmul_eq_mul, ← classCount_def, ceCount_one]
  fin_cases k <;> simp

private lemma ceWeightedClassGrad_zero :
    weightedClassGrad ceLabels ceLogits ceJacobians 0 = ![0, 3 / 8, 1 / 8] := by
  rw [weightedClassGrad_def, ceCount_zero, ceIndices_zero]
  have hp0 := (ceProb_eval 0).1 rfl
  have hp1 := (ceProb_eval 1).2.1 rfl
  ext k
  simp only [Pi.smul_apply, smul_eq_mul,
    Finset.sum_pair (by decide : (0 : Fin 20) ≠ 1), hp0.1, hp1.1, ceGrad_eval]
  fin_cases k <;> simp <;> norm_num

private lemma ceWeightedClassGrad_one :
    weightedClassGrad ceLabels ceLogits ceJacobians 1 = ![3 / 4, 0, 0] := by
  rw [weightedClassGrad_def, ceCount_one]
  ext k
  have hsum : ∑ i ∈ classIndices ceLabels 1,
      sampleSoftmax ceLogits i 1 * trueSampleGrad ceLogits ceLabels ceJacobians i k =
      ∑ i ∈ classIndices ceLabels 1, (3 / 4 : ℝ) * (![1, 0, 0] : Fin 3 → ℝ) k := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ceIndices_one, Finset.mem_filter] at hi
    have h0 : i ≠ 0 := fun h ↦ by simp [h] at hi
    have h1 : i ≠ 1 := fun h ↦ by simp [h] at hi
    have hp := (ceProb_eval i).2.2 hi.2
    simp [ceGrad_eval i, hp.2, h0, h1]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hsum, Finset.sum_const,
    nsmul_eq_mul, ← classCount_def, ceCount_one]
  fin_cases k <;> simp

private lemma ceBasisU_orthonormal : ceBasisU.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  simp only [ceBasisU, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp
  · field_simp [hs]; linarith

private lemma ceBasisU'_orthonormal : ceBasisU'.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hs10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 10 ≠ 0 := by positivity
  simp only [ceBasisU', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp
  · field_simp [hs]; linarith

private lemma ceBasisU_apply_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ceBasisU.toEuclideanLin x =
      WithLp.toLp 2 ![x.ofLp 1, (1 / Real.sqrt 2) * x.ofLp 0, (1 / Real.sqrt 2) * x.ofLp 0] := by
  ext k
  change (ceBasisU *ᵥ x.ofLp) k = _
  simp only [ceBasisU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  fin_cases k <;> simp

private lemma ceBasisU'_apply_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ceBasisU'.toEuclideanLin x =
      WithLp.toLp 2 ![x.ofLp 1, (3 / Real.sqrt 10) * x.ofLp 0, (1 / Real.sqrt 10) * x.ofLp 0] := by
  ext k
  change (ceBasisU' *ᵥ x.ofLp) k = _
  simp only [ceBasisU', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  fin_cases k <;> simp

private lemma ceBasisU_range :
    LinearMap.range ceBasisU.toEuclideanLin =
      Submodule.span ℝ (Set.range fun c : Fin 2 ↦
        (WithLp.toLp 2 (classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) c) :
          EuclideanSpace ℝ (Fin 3))) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hvec : ceBasisU.toEuclideanLin x =
        (Real.sqrt 2 * x.ofLp 0) •
          (WithLp.toLp 2 (classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 0) :
            EuclideanSpace ℝ (Fin 3)) +
        (x.ofLp 1) •
          (WithLp.toLp 2 (classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 1) :
            EuclideanSpace ℝ (Fin 3)) := by
      rw [ceBasisU_apply_eq]
      ext k
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ceClassGrad_zero, ceClassGrad_one]
      fin_cases k
      · simp
      · change (1 / Real.sqrt 2) * x.ofLp 0 = Real.sqrt 2 * x.ofLp 0 * (1 / 2) + x.ofLp 1 * 0
        rw [mul_zero, add_zero]
        have hstep : Real.sqrt 2 * x.ofLp 0 * (1 / 2) =
            (Real.sqrt 2 * Real.sqrt 2) / (2 * Real.sqrt 2) * x.ofLp 0 := by
          field_simp [hs2_ne]
        rw [hstep, hs2]
        field_simp [hs2_ne]
      · change (1 / Real.sqrt 2) * x.ofLp 0 = Real.sqrt 2 * x.ofLp 0 * (1 / 2) + x.ofLp 1 * 0
        rw [mul_zero, add_zero]
        have hstep : Real.sqrt 2 * x.ofLp 0 * (1 / 2) =
            (Real.sqrt 2 * Real.sqrt 2) / (2 * Real.sqrt 2) * x.ofLp 0 := by
          field_simp [hs2_ne]
        rw [hstep, hs2]
        field_simp [hs2_ne]
    rw [hvec]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    fin_cases c
    · refine ⟨WithLp.toLp 2 ![Real.sqrt 2 / 2, 0], ?_⟩
      rw [ceBasisU_apply_eq]
      ext k
      fin_cases k
      · simp [ceClassGrad_zero]
      · simp [ceClassGrad_zero]
        field_simp [hs2_ne]
      · simp [ceClassGrad_zero]
        field_simp [hs2_ne]
    · refine ⟨WithLp.toLp 2 ![0, 1], ?_⟩
      rw [ceBasisU_apply_eq]
      ext k
      fin_cases k <;> simp [ceClassGrad_one]

private lemma ceBasisU'_range :
    LinearMap.range ceBasisU'.toEuclideanLin =
      Submodule.span ℝ (Set.range fun c : Fin 2 ↦
        (WithLp.toLp 2 (weightedClassGrad ceLabels ceLogits ceJacobians c) :
          EuclideanSpace ℝ (Fin 3))) := by
  have hs10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hs10_ne : Real.sqrt 10 ≠ 0 := by positivity
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hvec : ceBasisU'.toEuclideanLin x =
        (8 / Real.sqrt 10 * x.ofLp 0) •
          (WithLp.toLp 2 (weightedClassGrad ceLabels ceLogits ceJacobians 0) :
            EuclideanSpace ℝ (Fin 3)) +
        (4 / 3 * x.ofLp 1) •
          (WithLp.toLp 2 (weightedClassGrad ceLabels ceLogits ceJacobians 1) :
            EuclideanSpace ℝ (Fin 3)) := by
      rw [ceBasisU'_apply_eq]
      ext k
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ceWeightedClassGrad_zero, ceWeightedClassGrad_one]
      fin_cases k
      · change x.ofLp 1 = 8 / Real.sqrt 10 * x.ofLp 0 * 0 + 4 / 3 * x.ofLp 1 * (3 / 4)
        ring
      · change (3 / Real.sqrt 10) * x.ofLp 0 =
          8 / Real.sqrt 10 * x.ofLp 0 * (3 / 8) + 4 / 3 * x.ofLp 1 * 0
        ring
      · change (1 / Real.sqrt 10) * x.ofLp 0 =
          8 / Real.sqrt 10 * x.ofLp 0 * (1 / 8) + 4 / 3 * x.ofLp 1 * 0
        ring
    rw [hvec]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    fin_cases c
    · refine ⟨WithLp.toLp 2 ![Real.sqrt 10 / 8, 0], ?_⟩
      rw [ceBasisU'_apply_eq]
      ext k
      fin_cases k
      · simp [ceWeightedClassGrad_zero]
      · simp [ceWeightedClassGrad_zero]
        field_simp [hs10_ne]
      · simp [ceWeightedClassGrad_zero]
        field_simp [hs10_ne]
    · refine ⟨WithLp.toLp 2 ![0, 3 / 4], ?_⟩
      rw [ceBasisU'_apply_eq]
      ext k
      fin_cases k
      · simp [ceWeightedClassGrad_one]
      · simp [ceWeightedClassGrad_one]
      · simp [ceWeightedClassGrad_one]

private lemma ceBulk_entry (a b : Fin 3) :
    gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) a b =
      (1 / 40 : ℝ) * (Matrix.of ![![0, 0, 0], ![0, 1, -1], ![0, -1, 1]]) a b := by
  rw [gradCovarianceBulk_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, ceIndices_zero,
    Finset.sum_pair (by decide : (0 : Fin 20) ≠ 1)]
  have h1_zero : ∑ i ∈ classIndices ceLabels 1,
      (trueSampleGrad ceLogits ceLabels ceJacobians i a -
        classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 1 a) *
      (trueSampleGrad ceLogits ceLabels ceJacobians i b -
        classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 1 b) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [ceIndices_one, Finset.mem_filter] at hi
    have h0 : i ≠ 0 := fun h ↦ by simp [h] at hi
    have h1 : i ≠ 1 := fun h ↦ by simp [h] at hi
    simp [ceGrad_eval i, ceClassGrad_one, h0, h1]
  have h1_zero' : (∑ x ∈ classIndices ceLabels 1,
      vecOuter (trueSampleGrad ceLogits ceLabels ceJacobians x -
        classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 1)
        (trueSampleGrad ceLogits ceLabels ceJacobians x -
          classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 1)) a b = 0 := by
    simpa [Matrix.sum_apply, vecOuter_apply] using h1_zero
  change ((20 : ℝ)⁻¹) * (vecOuter _ _ a b + vecOuter _ _ a b +
    (∑ x ∈ classIndices ceLabels 1, vecOuter _ _ ) a b) = _
  rw [h1_zero', add_zero]
  simp only [vecOuter_apply, Pi.sub_apply, ceGrad_eval, ceClassGrad_zero, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

private lemma ceBulk_spectralNorm :
    Matrix.spectralNorm
        (gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians)) =
      1 / 20 := by
  let B := gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians)
  have hle : Matrix.spectralNorm B ≤ 1 / 20 := by
    rw [Matrix.spectralNorm_le_iff (by norm_num)]
    intro x
    have hsq : ‖B.toEuclideanLin x‖ ^ 2 ≤ ((1 / 20 : ℝ) * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change ∑ i : Fin 3, ‖(B *ᵥ x.ofLp) i‖ ^ 2 ≤ _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 0 0 *
          x.ofLp 0 +
        gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 0 1 *
          x.ofLp 1 +
        gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 0 2 *
          x.ofLp 2) ^ 2 +
        (gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 1 0 *
          x.ofLp 0 +
        gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 1 1 *
          x.ofLp 1 +
        gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 1 2 *
          x.ofLp 2) ^ 2 +
        (gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 2 0 *
          x.ofLp 0 +
        gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 2 1 *
          x.ofLp 1 +
        gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) 2 2 *
          x.ofLp 2) ^ 2 ≤ _
      simp_rw [ceBulk_entry, Matrix.of_apply]
      norm_num
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1 + x.ofLp 2)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hge : 1 / 20 ≤ Matrix.spectralNorm B := by
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [v, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        norm_num
      nlinarith [norm_nonneg v]
    have hBv : B.toEuclideanLin v = (1 / 20 : ℝ) • v := by
      ext k
      change (B *ᵥ v.ofLp) k = (1 / 20 : ℝ) * v.ofLp k
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) k 0 * _ +
        gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) k 1 * _ +
        gradCovarianceBulk ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) k 2 * _ = _
      rw [ceBulk_entry k 0, ceBulk_entry k 1, ceBulk_entry k 2]
      fin_cases k <;> simp <;> ring
    calc
      (1 / 20 : ℝ) = ‖(1 / 20 : ℝ) • v‖ := by
        rw [norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
      _ = ‖B.toEuclideanLin v‖ := by rw [hBv]
      _ ≤ Matrix.spectralNorm B * ‖v‖ := Matrix.norm_toEuclideanLin_le_spectralNorm B v
      _ = Matrix.spectralNorm B := by rw [hv_norm, mul_one]
  exact le_antisymm hle hge

private lemma ceGram_singularValue_sq :
    ((ceBasisUᵀ * ceBasisU').singularValue 1) ^ 2 = 4 / 5 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := ceBasisUᵀ * ceBasisU'
  have hs : Real.sqrt 2 * Real.sqrt 10 ≠ 0 := by positivity
  have hD_apply : ∀ w : EuclideanSpace ℝ (Fin 2),
      D.toEuclideanLin w =
        WithLp.toLp 2 ![4 / (Real.sqrt 2 * Real.sqrt 10) * w.ofLp 0, w.ofLp 1] := by
    intro w
    ext k
    change (D *ᵥ w.ofLp) k = _
    simp only [D, ceBasisU, ceBasisU', Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    fin_cases k
    · change (0 * 0 + (1 / Real.sqrt 2) * (3 / Real.sqrt 10) +
        (1 / Real.sqrt 2) * (1 / Real.sqrt 10)) * w.ofLp 0 +
        (0 * 1 + (1 / Real.sqrt 2) * 0 + (1 / Real.sqrt 2) * 0) * w.ofLp 1 =
        4 / (Real.sqrt 2 * Real.sqrt 10) * w.ofLp 0
      field_simp [hs]
      ring
    · change (1 * 0 + 0 * (3 / Real.sqrt 10) + 0 * (1 / Real.sqrt 10)) * w.ofLp 0 +
        (1 * 1 + 0 * 0 + 0 * 0) * w.ofLp 1 = w.ofLp 1
      ring
  have hfac_sq : (4 / (Real.sqrt 2 * Real.sqrt 10)) ^ 2 = 4 / 5 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hle : (D.singularValue 1) ^ 2 ≤ 4 / 5 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e₀, Fin.sum_univ_two]
      nlinarith [norm_nonneg e₀]
    have hlow := Matrix.singularValue_min_mul_norm_le_norm_apply (by omega : 1 ≤ 2) D e₀
    simp only [he₀, mul_one] at hlow
    have hnorm_e₀ : ‖D.toEuclideanLin e₀‖ ^ 2 = 4 / 5 := by
      rw [hD_apply, EuclideanSpace.norm_sq_eq]
      simp only [e₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, mul_one, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact hfac_sq
    calc
      (D.singularValue 1) ^ 2 ≤ ‖D.toEuclideanLin e₀‖ ^ 2 :=
        pow_le_pow_left₀ (Matrix.singularValue_nonneg D 1) hlow 2
      _ = 4 / 5 := hnorm_e₀
  have hge : 4 / 5 ≤ (D.singularValue 1) ^ 2 := by
    let kLast : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨1, by simp [finrank_euclideanSpace]⟩
    let w : EuclideanSpace ℝ (Fin 2) := D.toEuclideanLin.rightSingularBasis kLast
    have hw_norm : ‖w‖ = 1 := D.toEuclideanLin.rightSingularBasis.orthonormal.1 kLast
    have hw_sv : ‖D.toEuclideanLin w‖ = D.singularValue 1 := by
      have h1 := D.toEuclideanLin.norm_apply_rightSingularBasis kLast
      rw [h1]
      rfl
    rw [← hw_sv, hD_apply, EuclideanSpace.norm_sq_eq]
    have hw_sq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq w
      rw [hw_norm, one_pow, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, mul_pow, hfac_sq]
    nlinarith [sq_nonneg (w.ofLp 1)]
  exact le_antisymm hle hge

private lemma ceG'_singularValue_sq :
    let G' : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun c k ↦ weightedClassGrad ceLabels ceLogits ceJacobians c k
    (G'.singularValue 1) ^ 2 = 5 / 32 := by
  intro G'
  have hGT_apply : ∀ w : EuclideanSpace ℝ (Fin 2),
      G'ᵀ.toEuclideanLin w =
        WithLp.toLp 2
          ![(3 / 4 : ℝ) * w.ofLp 1, (3 / 8 : ℝ) * w.ofLp 0, (1 / 8 : ℝ) * w.ofLp 0] := by
    intro w
    ext k
    change (G'ᵀ *ᵥ w.ofLp) k = _
    simp only [G', Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Fin.sum_univ_two, ceWeightedClassGrad_zero, ceWeightedClassGrad_one]
    fin_cases k <;> simp
  have hle : (G'.singularValue 1) ^ 2 ≤ 5 / 32 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e₀, Fin.sum_univ_two]
      nlinarith [norm_nonneg e₀]
    have hlow : G'.singularValue 1 * ‖e₀‖ ≤ ‖G'ᵀ.toEuclideanLin e₀‖ := by
      simpa [Matrix.singularValue_transpose] using
        Matrix.singularValue_min_mul_norm_le_norm_apply (by omega : 1 ≤ 2) G'ᵀ e₀
    rw [he₀, mul_one] at hlow
    have hnorm_e₀ : ‖G'ᵀ.toEuclideanLin e₀‖ ^ 2 = 5 / 32 := by
      rw [hGT_apply, EuclideanSpace.norm_sq_eq]
      simp only [e₀, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
      norm_num
    calc
      (G'.singularValue 1) ^ 2 ≤ ‖G'ᵀ.toEuclideanLin e₀‖ ^ 2 :=
        pow_le_pow_left₀ (Matrix.singularValue_nonneg G' 1) hlow 2
      _ = 5 / 32 := hnorm_e₀
  have hge : 5 / 32 ≤ (G'.singularValue 1) ^ 2 := by
    let kLast : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨1, by simp [finrank_euclideanSpace]⟩
    let w : EuclideanSpace ℝ (Fin 2) := G'ᵀ.toEuclideanLin.rightSingularBasis kLast
    have hw_norm : ‖w‖ = 1 := G'ᵀ.toEuclideanLin.rightSingularBasis.orthonormal.1 kLast
    have hw_sv : ‖G'ᵀ.toEuclideanLin w‖ = G'.singularValue 1 := by
      have h1 := G'ᵀ.toEuclideanLin.norm_apply_rightSingularBasis kLast
      rw [h1]
      change G'ᵀ.singularValue 1 = G'.singularValue 1
      exact Matrix.singularValue_transpose G' 1
    rw [← hw_sv, hGT_apply, EuclideanSpace.norm_sq_eq]
    have hw_sq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq w
      rw [hw_norm, one_pow, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    have hsum3 :
        ∑ i : Fin 3,
          ‖(!₂[(3 / 4 : ℝ) * w.ofLp 1, (3 / 8 : ℝ) * w.ofLp 0, (1 / 8 : ℝ) * w.ofLp 0]).ofLp i‖ ^
            2 =
        (3 / 4 * w.ofLp 1) ^ 2 + (3 / 8 * w.ofLp 0) ^ 2 + (1 / 8 * w.ofLp 0) ^ 2 := by
      rw [Fin.sum_univ_three]
      simp [Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsum3]
    nlinarith [sq_nonneg (w.ofLp 1)]
  exact le_antisymm hle hge

/-- **Counterexample to the unweighted display of Theorem 4 (`\label{thm:g_subspace_diff}`,
line 225)**:
On genuine `C = 2, p = 3, n = 20` softmax probabilities `p_{i,c} = softmax(z_i)_c` and
cross-entropy gradients `ĝ_i = J_iᵀ(p_i - e_{y_i})`, `σ_min(Uᵀ U')^2 = 4 / 5` is strictly less
than `1 - ‖Σ_bulk‖_2 / (4 σ_C(G')^2) = 23 / 25`. -/
theorem thm_g_subspace_diff_unweighted_counterexample :
    let grad := trueSampleGrad ceLogits ceLabels ceJacobians
    let prob := sampleSoftmax ceLogits
    let gc' : Fin 2 → Fin 3 → ℝ := fun c ↦
      ((classCount ceLabels c : ℝ)⁻¹) • ∑ i ∈ classIndices ceLabels c, prob i c • grad i
    let G' : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun c k ↦ gc' c k
    (∀ c : Fin 2, 0 < classCount ceLabels c) ∧
    (∀ c : Fin 2, ∀ i ∈ classIndices ceLabels c, 0 ≤ prob i c ∧ prob i c ≤ 1) ∧
    ceBasisU.IsOrthonormalCols ∧
    ceBasisU'.IsOrthonormalCols ∧
    LinearMap.range ceBasisU.toEuclideanLin =
      Submodule.span ℝ (Set.range fun c : Fin 2 ↦
        (WithLp.toLp 2 (classGradient ceLabels grad c) : EuclideanSpace ℝ (Fin 3))) ∧
    LinearMap.range ceBasisU'.toEuclideanLin =
      Submodule.span ℝ (Set.range fun c : Fin 2 ↦
        (WithLp.toLp 2 (gc' c) : EuclideanSpace ℝ (Fin 3))) ∧
    ((ceBasisUᵀ * ceBasisU').singularValue 1) ^ 2 = 4 / 5 ∧
    1 - Matrix.spectralNorm (gradCovarianceBulk ceLabels grad) /
        (4 * (G'.singularValue 1) ^ 2) = 23 / 25 ∧
    ((ceBasisUᵀ * ceBasisU').singularValue 1) ^ 2 <
      1 - Matrix.spectralNorm (gradCovarianceBulk ceLabels grad) /
        (4 * (G'.singularValue 1) ^ 2) := by
  intro grad prob gc' G'
  have hgc'_eq : gc' = weightedClassGrad ceLabels ceLogits ceJacobians := rfl
  have hprob_bounds : ∀ c : Fin 2, ∀ i ∈ classIndices ceLabels c, 0 ≤ prob i c ∧ prob i c ≤ 1 := by
    intro c i _
    exact ⟨Finset.softmax_nonneg Finset.univ (ceLogits i) c,
      Finset.softmax_le_one (ceLogits i) (Finset.mem_univ c)⟩
  have hsv_lhs : ((ceBasisUᵀ * ceBasisU').singularValue 1) ^ 2 = 4 / 5 := ceGram_singularValue_sq
  have hsv_G' : (G'.singularValue 1) ^ 2 = 5 / 32 := by
    simpa [G', hgc'_eq] using ceG'_singularValue_sq
  have hbulk : Matrix.spectralNorm (gradCovarianceBulk ceLabels grad) = 1 / 20 :=
    ceBulk_spectralNorm
  have hrhs : 1 - Matrix.spectralNorm (gradCovarianceBulk ceLabels grad) /
      (4 * (G'.singularValue 1) ^ 2) = 23 / 25 := by
    rw [hbulk, hsv_G']
    norm_num
  refine ⟨ceCount_pos, hprob_bounds, ceBasisU_orthonormal, ceBasisU'_orthonormal,
    ceBasisU_range, ?_, hsv_lhs, hrhs, by linarith⟩
  simpa [hgc'_eq] using ceBasisU'_range

/-- **Intended-domain joint-satisfiability witness**:
Verifies on the non-degenerate `C = 2, p = 3, n = 20` cross-entropy instance `(ceLabels, ceLogits,
ceJacobians)` with `H_c = I_3` (`ν = 0`, `ε = 1`) that the hypotheses of `thm_subspace_change`,
`thm_hessian_proj`, `thm_simplify_g_prime`, and `thm_g_subspace_diff` are jointly satisfiable. -/
theorem intended_domain_joint_witness :
    let grad := trueSampleGrad ceLogits ceLabels ceJacobians
    let prob := sampleSoftmax ceLogits
    let G : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun (c : Fin 1) (j : Fin 3) ↦
      (classGradient ceLabels grad ⟨c.val, by omega⟩ - fullGradient grad) j
    let P := rowSpaceProj G
    let Hc : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let _H : Matrix (Fin 3) (Fin 3) ℝ :=
      ∑ c : Fin 2, ((classCount ceLabels c : ℝ) / (20 : ℝ)) • Hc c
    let gc' : Fin 2 → Fin 3 → ℝ := fun c ↦
      ((classCount ceLabels c : ℝ)⁻¹) • ∑ i ∈ classIndices ceLabels c, prob i c • grad i
    let Gtilde : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun c k ↦ Real.sqrt ((classCount ceLabels c : ℝ) / (20 : ℝ)) * gc' c k
    (∀ c : Fin 2, 0 < classCount ceLabels c) ∧
    0 < G.singularValue 0 ∧
    Pᵀ = P ∧
    P * P = P ∧
    0 < Gtilde.singularValue 1 ∧
    1 - Matrix.spectralNorm (gradCovarianceBulk ceLabels grad) /
        (4 * (Gtilde.singularValue 1) ^ 2) ≤
      ((ceBasisUᵀ * ceBasisU').singularValue 1) ^ 2 := by
  intro grad prob G P Hc _H gc' Gtilde
  have hfull : fullGradient grad = ![9 / 10, 1 / 20, 1 / 20] := by
    rw [fullGradient_eq_sum_classGradient ceLabels grad ceCount_pos, Fin.sum_univ_two,
      ceCount_zero, ceCount_one, ceClassGrad_zero, ceClassGrad_one]
    ext k
    fin_cases k <;> (simp; norm_num)
  have hG_row : G = Matrix.of ![![-(9 / 10 : ℝ), 9 / 20, 9 / 20]] := by
    ext c j
    fin_cases c
    have h0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
    change classGradient ceLabels grad 0 j - fullGradient grad j = _
    rw [ceClassGrad_zero, hfull]
    fin_cases j <;> simp <;> norm_num
  have hG_pos : 0 < G.singularValue 0 := by
    rw [Matrix.singularValue_pos_iff G 0, Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hne : LinearMap.range G.toEuclideanLin ≠ ⊥ := by
      intro hbot
      have h0 : (G.toEuclideanLin (EuclideanSpace.single 0 1)).ofLp 0 = 0 := by
        have hmem : G.toEuclideanLin (EuclideanSpace.single 0 1) ∈
            (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) :=
          hbot ▸ ⟨EuclideanSpace.single 0 1, rfl⟩
        rw [Submodule.mem_bot] at hmem
        simp [hmem]
      change (G *ᵥ (EuclideanSpace.single 0 (1 : ℝ)).ofLp) 0 = 0 at h0
      simp only [hG_row, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        PiLp.single_apply] at h0
      norm_num at h0
    exact Nat.pos_of_ne_zero fun h0 ↦ hne ((Submodule.finrank_eq_zero).mp h0)
  have hGram : IsUnit (G * Gᵀ).det :=
    isUnit_gram_det_of_singularValue_pos (by omega : 1 ≤ 1) (by simpa using hG_pos)
  have hGt_pos : 0 < Gtilde.singularValue 1 := by
    by_contra hle0
    have h0 : Gtilde.singularValue 1 = 0 :=
      le_antisymm (not_lt.mp hle0) (Matrix.singularValue_nonneg Gtilde 1)
    have hrank_lt : Gtilde.rank ≤ 1 :=
      (Matrix.singularValue_eq_zero_iff Gtilde 1).mp h0
    have hGt_rank : Gtildeᵀ.rank ≤ 1 := by simpa using hrank_lt
    have hrange_Gt : LinearMap.range Gtildeᵀ.toEuclideanLin =
        LinearMap.range ceBasisU'.toEuclideanLin := by
      rw [ceBasisU'_range]
      refine le_antisymm ?_ ?_
      · rintro _ ⟨α, rfl⟩
        have hvec : Gtildeᵀ.toEuclideanLin α =
            ∑ c : Fin 2, (Real.sqrt ((classCount ceLabels c : ℝ) / (20 : ℝ)) * α.ofLp c) •
              (WithLp.toLp 2 (weightedClassGrad ceLabels ceLogits ceJacobians c) :
                EuclideanSpace ℝ (Fin 3)) := by
          ext k
          change (Gtildeᵀ *ᵥ α.ofLp) k = _
          simp only [Gtilde, Matrix.mulVec, Matrix.transpose_apply,
            Matrix.of_apply, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          change √((classCount ceLabels c : ℝ) / 20) * gc' c k * α.ofLp c =
            √((classCount ceLabels c : ℝ) / 20) * α.ofLp c *
              weightedClassGrad ceLabels ceLogits ceJacobians c k
          have hgc'_eq : gc' c k = weightedClassGrad ceLabels ceLogits ceJacobians c k := rfl
          rw [hgc'_eq]
          ring
        rw [hvec]
        exact Submodule.sum_mem _ fun c _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        have hw_pos : 0 < Real.sqrt ((classCount ceLabels c : ℝ) / (20 : ℝ)) :=
          Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (ceCount_pos c)) (by norm_num))
        refine ⟨(Real.sqrt ((classCount ceLabels c : ℝ) / (20 : ℝ)))⁻¹ •
          EuclideanSpace.single c 1, ?_⟩
        ext k
        change (Gtildeᵀ *ᵥ
          (((Real.sqrt ((classCount ceLabels c : ℝ) / (20 : ℝ)))⁻¹ •
            EuclideanSpace.single c (1 : ℝ)).ofLp)) k = _
        simp only [Gtilde, Matrix.mulVec, Matrix.transpose_apply,
          Matrix.of_apply, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have hgc'_eq : gc' c k = weightedClassGrad ceLabels ceLogits ceJacobians c k := rfl
        rw [hgc'_eq]
        field_simp [hw_pos.ne']
    have hcard : Fintype.card (Fin 2) ≤ 1 := by
      rw [← ceBasisU'_orthonormal.rank_eq_card, Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← hrange_Gt, ← Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact hGt_rank
    simp at hcard
  have hprob_bounds : ∀ c : Fin 2, ∀ i ∈ classIndices ceLabels c, 0 ≤ prob i c ∧ prob i c ≤ 1 := by
    intro c i _
    exact ⟨Finset.softmax_nonneg Finset.univ (ceLogits i) c,
      Finset.softmax_le_one (ceLogits i) (Finset.mem_univ c)⟩
  have hmain := thm_g_subspace_diff (by omega : 1 ≤ 2) (by omega : 0 < 20)
    ceLabels grad prob ceCount_pos
    (fun c i hi ↦ (hprob_bounds c i hi).1)
    (fun c i hi ↦ (hprob_bounds c i hi).2)
    ceBasisU_orthonormal ceBasisU'_orthonormal ceBasisU_range
    (by
      change LinearMap.range ceBasisU'.toEuclideanLin = Submodule.span ℝ (Set.range fun c : Fin 2 ↦
        (WithLp.toLp 2 (weightedClassGrad ceLabels ceLogits ceJacobians c) :
          EuclideanSpace ℝ (Fin 3)))
      exact ceBasisU'_range)
  exact ⟨ceCount_pos, hG_pos, rowSpaceProj_transpose G, rowSpaceProj_idem hGram, hGt_pos, hmain⟩

end CounterexampleAndWitness

section QuadraticModelWitness

/-- Smooth quadratic logit model `f_i(θ)_c = z_{i,c} + J_{i,c} θ + (1/2) ‖θ‖_2^2` around
`θ₀ = 0 ∈ ℝ^3` on the `C = 2, p = 3, n = 20` cross-entropy instance. -/
noncomputable def ceQuadLogits (i : Fin 20) (θ : EuclideanSpace ℝ (Fin 3)) (c : Fin 2) : ℝ :=
  ceLogits i c + ∑ k : Fin 3, ceJacobians i c k * θ.ofLp k + (1 / 2 : ℝ) * ∑ k : Fin 3, θ.ofLp k ^ 2

/-- Smooth empirical cross-entropy loss `L(θ) = (1/20) ∑_{i=0}^{19} ℓ(f_i(θ), y_i)` for the
quadratic logit model `ceQuadLogits`. -/
noncomputable def ceQuadLoss (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((20 : ℝ)⁻¹) * ∑ i : Fin 20, crossEntropyLoss (ceQuadLogits i θ) (ceLabels i)

/-- Exact gradient `g(θ) = ∇_θ ceQuadLoss(θ) ∈ ℝ^3` using `∂(ceQuadLogits i θ c')/∂θ_k =
ceJacobians i c' k + θ.ofLp k`. -/
noncomputable def ceQuadGrad (θ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    ((20 : ℝ)⁻¹) * ∑ i : Fin 20, ∑ c' : Fin 2,
      (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
        if c' = ceLabels i then (1 : ℝ) else 0) *
      (ceJacobians i c' k + θ.ofLp k)

/-- Exact per-class gradient `g_c(θ) = n_c⁻¹ ∑_{i ∈ I_c} ∇_θ ℓ(f_i(θ), y_i) ∈ ℝ^3` for class
`c : Fin 2`. -/
noncomputable def ceQuadClassGrad (c : Fin 2) (θ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    ((classCount ceLabels c : ℝ)⁻¹) * ∑ i ∈ classIndices ceLabels c, ∑ c' : Fin 2,
      (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
        if c' = ceLabels i then (1 : ℝ) else 0) *
      (ceJacobians i c' k + θ.ofLp k)

/-- Exact per-class Hessian `H_c(0) ∈ ℝ^{3 × 3}` of the quadratic cross-entropy model at `θ = 0`,
where the second-order logit residual vanishes because `∇²_θ (ceQuadLogits i · c') 0 = 1` and
`∑_{c'} (p_{i,c'} - δ_{c', y_i}) = 0`. -/
noncomputable def ceQuadClassHess (c : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((classCount ceLabels c : ℝ)⁻¹) • ∑ i ∈ classIndices ceLabels c, ∑ c' : Fin 2,
    sampleSoftmax ceLogits i c' •
      vecOuter (crossClassSampleGrad ceLogits ceJacobians i c')
        (crossClassSampleGrad ceLogits ceJacobians i c')

/-- Exact full Hessian `H(0) ∈ ℝ^{3 × 3}` of `ceQuadLoss` at `θ = 0`, equal to the Fisher
information matrix `fisherInformationMatrix ceLogits ceJacobians`. -/
noncomputable def ceQuadHess : Matrix (Fin 3) (Fin 3) ℝ :=
  fisherInformationMatrix ceLogits ceJacobians

/-- Exact straight-line gradient-flow trajectory `θ(t) = (-t) • g(0)` anchored at `θ(0) = 0`. -/
noncomputable def ceQuadTraj (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (-t) • ceQuadGrad 0

/-- At `θ = 0`, `ceQuadLogits` evaluates to `ceLogits`. -/
@[simp] theorem ceQuadLogits_zero (i : Fin 20) (c : Fin 2) :
    ceQuadLogits i 0 c = ceLogits i c := by
  simp [ceQuadLogits]

/-- At `θ = 0`, `ceQuadGrad 0` equals the full dataset gradient `g`. -/
theorem ceQuadGrad_zero :
    ceQuadGrad 0 = WithLp.toLp 2 (fullGradient (trueSampleGrad ceLogits ceLabels ceJacobians)) := by
  ext k
  have hlog : ∀ i : Fin 20, ceQuadLogits i 0 = ceLogits i := fun i ↦ funext (ceQuadLogits_zero i)
  rw [fullGradient_def]
  simp only [ceQuadGrad, hlog, WithLp.ofLp_zero, Pi.zero_apply, add_zero,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trueSampleGrad_def, crossClassSampleGrad_def]
  change ∑ c' : Fin 2,
      (sampleSoftmax ceLogits i c' - if c' = ceLabels i then (1 : ℝ) else 0) *
        ceJacobians i c' k =
    ∑ c' : Fin 2,
      ceJacobians i c' k * (sampleSoftmax ceLogits i c' - if c' = ceLabels i then (1 : ℝ) else 0)
  refine Finset.sum_congr rfl fun c' _ ↦ by ring

/-- At `θ = 0`, `ceQuadClassGrad c 0` equals the class gradient `g_c`. -/
theorem ceQuadClassGrad_zero (c : Fin 2) :
    ceQuadClassGrad c 0 =
      WithLp.toLp 2 (classGradient ceLabels (trueSampleGrad ceLogits ceLabels ceJacobians) c) := by
  ext k
  have hlog : ∀ i : Fin 20, ceQuadLogits i 0 = ceLogits i := fun i ↦ funext (ceQuadLogits_zero i)
  rw [classGradient_def]
  simp only [ceQuadClassGrad, hlog, WithLp.ofLp_zero, Pi.zero_apply, add_zero,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trueSampleGrad_def, crossClassSampleGrad_def]
  change ∑ c' : Fin 2,
      (sampleSoftmax ceLogits i c' - if c' = ceLabels i then (1 : ℝ) else 0) *
        ceJacobians i c' k =
    ∑ c' : Fin 2,
      ceJacobians i c' k * (sampleSoftmax ceLogits i c' - if c' = ceLabels i then (1 : ℝ) else 0)
  refine Finset.sum_congr rfl fun c' _ ↦ by ring

private lemma ceQuadClassHess_posSemidef (c : Fin 2) : (ceQuadClassHess c).PosSemidef := by
  rw [ceQuadClassHess, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply, vecOuter_apply,
      star_trivial, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
    ring, fun x ↦ ?_⟩
  simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun idx _ ↦ Finset.sum_nonneg fun c' _ ↦ ?_)
  refine mul_nonneg (Finset.softmax_nonneg Finset.univ (ceLogits idx) c') ?_
  rw [star_trivial]
  have hquad :
      dotProduct x
        (vecOuter (crossClassSampleGrad ceLogits ceJacobians idx c')
          (crossClassSampleGrad ceLogits ceJacobians idx c') *ᵥ x) =
      (∑ a : Fin 3, x a * crossClassSampleGrad ceLogits ceJacobians idx c' a) ^ 2 := by
    simp only [dotProduct, vecOuter_apply, Matrix.mulVec, sq, Finset.sum_mul]
    refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = Finset.univ) fun a _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = Finset.univ) fun b _ ↦ ?_
    ring
  rw [hquad]
  exact sq_nonneg _

/-- Each per-class Hessian `ceQuadClassHess c` at `θ = 0` is symmetric. -/
theorem ceQuadClassHess_isSymm (c : Fin 2) : (ceQuadClassHess c).IsSymm :=
  (ceQuadClassHess_posSemidef c).isHermitian.eq

/-- Each per-class Hessian `ceQuadClassHess c` at `θ = 0` has minimum eigenvalue `≥ 0` (`ν = 0`). -/
theorem ceQuadClassHess_minEigenvalue (c : Fin 2) :
    -(0 : ℝ) ≤ minEigenvalue (ceQuadClassHess_isSymm c) := by
  rw [minEigenvalue_ge_neg_iff_posSemidef_add_smul_one (by omega : 0 < 3)
    (ceQuadClassHess_isSymm c) 0]
  have h0 : ceQuadClassHess c + (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = ceQuadClassHess c := by
    ext i j
    change ceQuadClassHess c i j + (0 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j =
      ceQuadClassHess c i j
    ring
  rw [h0]
  exact ceQuadClassHess_posSemidef c

/-- `ceQuadTraj 0 = 0`. -/
@[simp] theorem ceQuadTraj_zero : ceQuadTraj 0 = 0 := by
  simp [ceQuadTraj]

/-- `ceQuadTraj` satisfies the gradient-flow ODE `θ̇(0) = -ceQuadGrad(θ(0))` at `t = 0`. -/
theorem hasDerivAt_ceQuadTraj : HasDerivAt ceQuadTraj (-ceQuadGrad (ceQuadTraj 0)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (-t) • ceQuadGrad 0) ((-1 : ℝ) • ceQuadGrad 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).neg).smul_const (ceQuadGrad 0)
  refine h1.congr_deriv ?_
  simp [ceQuadTraj_zero]

private noncomputable def coordProj (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ θ.ofLp k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def toLpCLM : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def ceQuadLogitsFDeriv (i : Fin 20) (c : Fin 2) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ∑ k : Fin 3, ceJacobians i c k • coordProj k

private lemma hasFDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    {f' : ι → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun θ ↦ ∑ i ∈ s, f i θ) (∑ i ∈ s, f' i) x := by
  have h1 : HasFDerivAt (∑ i ∈ s, f i) (∑ i ∈ s, f' i) x := HasFDerivAt.sum h
  have hfn : (∑ i ∈ s, f i) = fun θ ↦ ∑ i ∈ s, f i θ := by
    ext θ; simp
  rwa [hfn] at h1

private lemma hasFDerivAt_ceQuadLogits (i : Fin 20) (c : Fin 2) :
    HasFDerivAt (fun θ ↦ ceQuadLogits i θ c) (ceQuadLogitsFDeriv i c) 0 := by
  have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ ceLogits i c)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
    hasFDerivAt_const (ceLogits i c) 0
  have hlin : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      ∑ k : Fin 3, ceJacobians i c k * θ.ofLp k) (ceQuadLogitsFDeriv i c) 0 := by
    have h1 := hasFDerivAt_finset_sum (x := (0 : EuclideanSpace ℝ (Fin 3))) Finset.univ
      fun (k : Fin 3) _ ↦ (ceJacobians i c k • coordProj k).hasFDerivAt
    have hfn : (fun θ : EuclideanSpace ℝ (Fin 3) ↦
        ∑ k : Fin 3, (ceJacobians i c k • coordProj k) θ) =
        fun θ ↦ ∑ k : Fin 3, ceJacobians i c k * θ.ofLp k := by
      ext θ
      rfl
    rwa [hfn] at h1
  have hquad : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ∑ k : Fin 3, θ.ofLp k ^ 2) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have hterm : ∀ k : Fin 3, HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ.ofLp k ^ 2)
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
      intro k
      have hk := ((coordProj k).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 3)))).pow 2
      refine hk.congr_fderiv ?_
      ext v
      simp [coordProj]
    have h1 := (hasFDerivAt_finset_sum Finset.univ fun k _ ↦ hterm k).const_smul (1 / 2 : ℝ)
    have hfn : ((1 / 2 : ℝ) • fun θ : EuclideanSpace ℝ (Fin 3) ↦ ∑ k : Fin 3, θ.ofLp k ^ 2) =
        fun θ ↦ (1 / 2 : ℝ) * ∑ k : Fin 3, θ.ofLp k ^ 2 := by
      ext θ
      rfl
    rw [hfn] at h1
    refine h1.congr_fderiv ?_
    simp
  have hsum := (hconst.add hlin).add hquad
  refine hsum.congr_fderiv ?_
  ext v
  simp

private noncomputable def ceQuadSoftmaxFDeriv (i : Fin 20) (c' : Fin 2) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ∑ c'' : Fin 2,
    (sampleSoftmax ceLogits i c' *
      ((if c' = c'' then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c'')) •
      ceQuadLogitsFDeriv i c''

private lemma hasFDerivAt_ceQuadSoftmax (i : Fin 20) (c' : Fin 2) :
    HasFDerivAt (fun θ ↦ Finset.softmax Finset.univ (ceQuadLogits i θ) c')
      (ceQuadSoftmaxFDeriv i c') 0 := by
  have hlog : ∀ c'' : Fin 2, ceQuadLogits i 0 c'' = ceLogits i c'' := ceQuadLogits_zero i
  have hexp : ∀ c'' : Fin 2,
      HasFDerivAt (fun θ ↦ Real.exp (ceQuadLogits i θ c''))
        (Real.exp (ceLogits i c'') • ceQuadLogitsFDeriv i c'') 0 := by
    intro c''
    have h1 : HasFDerivAt (Real.exp ∘ fun θ ↦ ceQuadLogits i θ c'')
        (Real.exp (ceQuadLogits i 0 c'') • ceQuadLogitsFDeriv i c'') 0 :=
      (Real.hasDerivAt_exp (ceQuadLogits i 0 c'')).comp_hasFDerivAt 0
        (hasFDerivAt_ceQuadLogits i c'')
    have hfn_exp : (Real.exp ∘ fun θ ↦ ceQuadLogits i θ c'') =
        fun θ ↦ Real.exp (ceQuadLogits i θ c'') := rfl
    rw [hfn_exp] at h1
    refine h1.congr_fderiv ?_
    rw [hlog c'']
  have hden : HasFDerivAt (fun θ ↦ ∑ c'' : Fin 2, Real.exp (ceQuadLogits i θ c''))
      (∑ c'' : Fin 2, Real.exp (ceLogits i c'') • ceQuadLogitsFDeriv i c'') 0 :=
    hasFDerivAt_finset_sum Finset.univ fun c'' _ ↦ hexp c''
  let S : ℝ := ∑ c'' : Fin 2, Real.exp (ceLogits i c'')
  have hS_pos : 0 < S := Finset.sum_exp_pos Finset.univ_nonempty (ceLogits i)
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hden0 : (∑ c'' : Fin 2, Real.exp (ceQuadLogits i 0 c'')) = S := by
    simp [S, hlog]
  have hinv0 : HasDerivAt Inv.inv (-(S ^ 2)⁻¹)
      (∑ c'' : Fin 2, Real.exp (ceQuadLogits i 0 c'')) := by
    rw [hden0]
    exact hasDerivAt_inv hS_ne
  have hinv := hinv0.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 3)) hden
  have hprod := (hexp c').mul hinv
  have hfn_eq : (fun θ ↦ Finset.softmax Finset.univ (ceQuadLogits i θ) c') =
      fun θ ↦ Real.exp (ceQuadLogits i θ c') *
        (Inv.inv ∘ fun θ ↦ ∑ c'' : Fin 2, Real.exp (ceQuadLogits i θ c'')) θ := by
    ext θ
    rw [Finset.softmax_apply, div_eq_mul_inv]
    rfl
  rw [hfn_eq]
  refine hprod.congr_fderiv ?_
  ext v
  simp only [ceQuadSoftmaxFDeriv, add_apply, smul_apply, Function.comp_apply, hlog,
    smul_eq_mul, Fin.sum_univ_two]
  have hS_def : S = Real.exp (ceLogits i 0) + Real.exp (ceLogits i 1) := Fin.sum_univ_two _
  change Real.exp (ceLogits i c') *
      (-(S ^ 2)⁻¹ * (Real.exp (ceLogits i 0) * ceQuadLogitsFDeriv i 0 v +
        Real.exp (ceLogits i 1) * ceQuadLogitsFDeriv i 1 v)) +
    (Real.exp (ceLogits i 0) + Real.exp (ceLogits i 1))⁻¹ *
      (Real.exp (ceLogits i c') * ceQuadLogitsFDeriv i c' v) =
    (Real.exp (ceLogits i c') / S *
      ((if c' = 0 then (1 : ℝ) else 0) - Real.exp (ceLogits i 0) / S)) *
      ceQuadLogitsFDeriv i 0 v +
    (Real.exp (ceLogits i c') / S *
      ((if c' = 1 then (1 : ℝ) else 0) - Real.exp (ceLogits i 1) / S)) *
      ceQuadLogitsFDeriv i 1 v
  rw [← hS_def]
  have hden_ne : Real.exp (ceLogits i 0) + Real.exp (ceLogits i 1) ≠ 0 := by
    simpa [hS_def] using hS_ne
  fin_cases c'
  · simp only [Fin.zero_eta, Fin.isValue, neg_mul, mul_neg, ↓reduceIte, zero_ne_one, zero_sub]
    rw [hS_def]
    field_simp [hden_ne]
    ring
  · simp only [Fin.mk_one, Fin.isValue, neg_mul, mul_neg, one_ne_zero, ↓reduceIte, zero_sub]
    rw [hS_def]
    field_simp [hden_ne]
    ring

private lemma ceQuad_sample_term_eq (i : Fin 20) (θ : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    ∑ c' : Fin 2,
      (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
        if c' = ceLabels i then (1 : ℝ) else 0) *
      (ceJacobians i c' k + θ.ofLp k) =
    ∑ c' : Fin 2,
      (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
        if c' = ceLabels i then (1 : ℝ) else 0) *
      ceJacobians i c' k := by
  have hsum_p : ∑ c' : Fin 2, Finset.softmax Finset.univ (ceQuadLogits i θ) c' = 1 :=
    Finset.sum_softmax Finset.univ_nonempty (ceQuadLogits i θ)
  have hsum_d : ∑ c' : Fin 2, (if c' = ceLabels i then (1 : ℝ) else 0) = 1 := by simp
  have hsplit : ∀ c' : Fin 2,
      (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
        if c' = ceLabels i then (1 : ℝ) else 0) * (ceJacobians i c' k + θ.ofLp k) =
      (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
        if c' = ceLabels i then (1 : ℝ) else 0) * ceJacobians i c' k +
      (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
        if c' = ceLabels i then (1 : ℝ) else 0) * θ.ofLp k := fun c' ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum_p, hsum_d,
    sub_self, zero_mul, add_zero]

private noncomputable def ceQuadSampleFDerivCoord (i : Fin 20) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ∑ c' : Fin 2, ceJacobians i c' k • ceQuadSoftmaxFDeriv i c'

private lemma hasFDerivAt_ceQuadSampleCoord (i : Fin 20) (k : Fin 3) :
    HasFDerivAt
      (fun θ : EuclideanSpace ℝ (Fin 3) ↦
        ∑ c' : Fin 2,
          (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
            if c' = ceLabels i then (1 : ℝ) else 0) *
          (ceJacobians i c' k + θ.ofLp k))
      (ceQuadSampleFDerivCoord i k) 0 := by
  have hfn : (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      ∑ c' : Fin 2,
        (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
          if c' = ceLabels i then (1 : ℝ) else 0) *
        (ceJacobians i c' k + θ.ofLp k)) =
      fun θ ↦ ∑ c' : Fin 2,
        (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
          if c' = ceLabels i then (1 : ℝ) else 0) *
        ceJacobians i c' k := funext fun θ ↦ ceQuad_sample_term_eq i θ k
  rw [hfn]
  have hterm : ∀ c' : Fin 2,
      HasFDerivAt
        (fun θ : EuclideanSpace ℝ (Fin 3) ↦
          (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
            if c' = ceLabels i then (1 : ℝ) else 0) *
          ceJacobians i c' k)
        (ceJacobians i c' k • ceQuadSoftmaxFDeriv i c') 0 := by
    intro c'
    have hsub := (hasFDerivAt_ceQuadSoftmax i c').sub
      (hasFDerivAt_const (if c' = ceLabels i then (1 : ℝ) else 0) 0)
    have hmul := hsub.mul_const (ceJacobians i c' k)
    refine hmul.congr_fderiv ?_
    ext v
    simp
  simpa [ceQuadSampleFDerivCoord] using hasFDerivAt_finset_sum Finset.univ fun c' _ ↦ hterm c'

private lemma ceQuadSampleFDerivCoord_apply (i : Fin 20) (k : Fin 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ceQuadSampleFDerivCoord i k v =
      ∑ l : Fin 3,
        (∑ c : Fin 2, sampleSoftmax ceLogits i c *
          crossClassSampleGrad ceLogits ceJacobians i c k *
          crossClassSampleGrad ceLogits ceJacobians i c l) * v.ofLp l := by
  have hcoord : ∀ (l : Fin 3), coordProj l v = v.ofLp l := fun _ ↦ rfl
  simp only [ceQuadSampleFDerivCoord, ceQuadSoftmaxFDeriv, ceQuadLogitsFDeriv,
    sum_apply, smul_apply, hcoord, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  have hinner : ∀ (c' c'' : Fin 2) (l : Fin 3),
      ceJacobians i c' k * (sampleSoftmax ceLogits i c' *
        ((if c' = c'' then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c'') *
        (ceJacobians i c'' l * v.ofLp l)) =
      (∑ c : Fin 2, sampleSoftmax ceLogits i c *
        ((if c' = c then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c') *
        ((if c'' = c then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c'')) *
      (ceJacobians i c' k * (ceJacobians i c'' l * v.ofLp l)) := by
    intro c' c'' l
    have hsec : sampleSoftmax ceLogits i c' *
        ((if c' = c'' then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c'') =
      ∑ c : Fin 2, sampleSoftmax ceLogits i c *
        ((if c' = c then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c') *
        ((if c'' = c then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c'') :=
      crossEntropy_second_deriv_eq_fisher_expectation (by omega : 0 < 2)
        (ceLogits i) c' c''
    rw [← hsec]
    ring
  calc
    ∑ c' : Fin 2, ∑ c'' : Fin 2, ∑ l : Fin 3,
        ceJacobians i c' k * (sampleSoftmax ceLogits i c' *
          ((if c' = c'' then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c'') *
          (ceJacobians i c'' l * v.ofLp l))
        = ∑ c' : Fin 2, ∑ l : Fin 3, ∑ c'' : Fin 2,
            ceJacobians i c' k * (sampleSoftmax ceLogits i c' *
              ((if c' = c'' then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c'') *
              (ceJacobians i c'' l * v.ofLp l)) :=
          Finset.sum_congr rfl fun c' _ ↦ Finset.sum_comm
    _ = ∑ l : Fin 3, ∑ c' : Fin 2, ∑ c'' : Fin 2,
          ceJacobians i c' k * (sampleSoftmax ceLogits i c' *
            ((if c' = c'' then (1 : ℝ) else 0) - sampleSoftmax ceLogits i c'') *
            (ceJacobians i c'' l * v.ofLp l)) :=
          Finset.sum_comm
    _ = ∑ l : Fin 3,
          ∑ c : Fin 2, sampleSoftmax ceLogits i c *
            crossClassSampleGrad ceLogits ceJacobians i c k *
            crossClassSampleGrad ceLogits ceJacobians i c l * v.ofLp l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp_rw [hinner, Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext c'
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [crossClassSampleGrad_def, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun c'' _ ↦ by ring

/-- Exact Fréchet derivative of `ceQuadGrad` at `θ = 0` is `ceQuadHess.toEuclideanLin`. -/
theorem hasFDerivAt_ceQuadGrad :
    HasFDerivAt ceQuadGrad (LinearMap.toContinuousLinearMap ceQuadHess.toEuclideanLin) 0 := by
  have hcoord : ∀ k : Fin 3,
      HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (ceQuadGrad θ).ofLp k)
        (((20 : ℝ)⁻¹) • ∑ i : Fin 20, ceQuadSampleFDerivCoord i k) 0 := by
    intro k
    have h1 := (hasFDerivAt_finset_sum Finset.univ fun i _ ↦
      hasFDerivAt_ceQuadSampleCoord i k).const_smul ((20 : ℝ)⁻¹)
    have hfn : (((20 : ℝ)⁻¹) • fun θ : EuclideanSpace ℝ (Fin 3) ↦
        ∑ i : Fin 20, ∑ c' : Fin 2,
          (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
            if c' = ceLabels i then (1 : ℝ) else 0) *
          (ceJacobians i c' k + θ.ofLp k)) =
        fun θ ↦ (ceQuadGrad θ).ofLp k := by
      ext θ
      rfl
    rwa [hfn] at h1
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hcomp := toLpCLM.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3)) hpi
  have hfn : (toLpCLM ∘ fun θ : EuclideanSpace ℝ (Fin 3) ↦ fun k : Fin 3 ↦
      (ceQuadGrad θ).ofLp k) = ceQuadGrad := by
    ext θ k
    rfl
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v k
  have hlhs : ((toLpCLM ∘SL ContinuousLinearMap.pi fun j : Fin 3 ↦
      ((20 : ℝ)⁻¹) • ∑ i : Fin 20, ceQuadSampleFDerivCoord i j) v).ofLp k =
      ((20 : ℝ)⁻¹) * ∑ i : Fin 20, ceQuadSampleFDerivCoord i k v := by
    simp [toLpCLM]
    rfl
  rw [hlhs]
  simp_rw [ceQuadSampleFDerivCoord_apply]
  change ((20 : ℝ)⁻¹) * ∑ i : Fin 20, ∑ l : Fin 3,
      (∑ c : Fin 2, sampleSoftmax ceLogits i c *
        crossClassSampleGrad ceLogits ceJacobians i c k *
        crossClassSampleGrad ceLogits ceJacobians i c l) * v.ofLp l =
    ∑ l : Fin 3,
      (((20 : ℝ)⁻¹) * ∑ i : Fin 20, ∑ c : Fin 2, sampleSoftmax ceLogits i c *
        ((∑ c'' : Fin 2,
          (sampleSoftmax ceLogits i c'' - if c'' = c then (1 : ℝ) else 0) * ceJacobians i c'' k) *
         (∑ c' : Fin 2,
          (sampleSoftmax ceLogits i c' - if c' = c then (1 : ℝ) else 0) * ceJacobians i c' l))) *
        v.ofLp l
  simp only [crossClassSampleGrad_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦
    Finset.sum_congr rfl fun c'' _ ↦ by
    change (20 : ℝ)⁻¹ * (sampleSoftmax ceLogits i c *
        (ceJacobians i c'' k * (sampleSoftmax ceLogits i c'' - if c'' = c then (1 : ℝ) else 0)) *
        (ceJacobians i c' l * (sampleSoftmax ceLogits i c' - if c' = c then (1 : ℝ) else 0)) *
        v.ofLp l) =
      (20 : ℝ)⁻¹ * (sampleSoftmax ceLogits i c *
        ((sampleSoftmax ceLogits i c'' - if c'' = c then (1 : ℝ) else 0) * ceJacobians i c'' k *
          ((sampleSoftmax ceLogits i c' - if c' = c then (1 : ℝ) else 0) *
            ceJacobians i c' l))) * v.ofLp l
    ring

/-- Exact Fréchet derivative of `ceQuadClassGrad c` at `θ = 0` is
`(ceQuadClassHess c).toEuclideanLin`. -/
theorem hasFDerivAt_ceQuadClassGrad (c : Fin 2) :
    HasFDerivAt (ceQuadClassGrad c)
      (LinearMap.toContinuousLinearMap (ceQuadClassHess c).toEuclideanLin) 0 := by
  have hcoord : ∀ k : Fin 3,
      HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (ceQuadClassGrad c θ).ofLp k)
        (((classCount ceLabels c : ℝ)⁻¹) •
          ∑ i ∈ classIndices ceLabels c, ceQuadSampleFDerivCoord i k) 0 := by
    intro k
    have h1 := (hasFDerivAt_finset_sum (classIndices ceLabels c) fun i _ ↦
      hasFDerivAt_ceQuadSampleCoord i k).const_smul ((classCount ceLabels c : ℝ)⁻¹)
    have hfn : (((classCount ceLabels c : ℝ)⁻¹) • fun θ : EuclideanSpace ℝ (Fin 3) ↦
        ∑ i ∈ classIndices ceLabels c, ∑ c' : Fin 2,
          (Finset.softmax Finset.univ (ceQuadLogits i θ) c' -
            if c' = ceLabels i then (1 : ℝ) else 0) *
          (ceJacobians i c' k + θ.ofLp k)) =
        fun θ ↦ (ceQuadClassGrad c θ).ofLp k := by
      ext θ
      rfl
    rwa [hfn] at h1
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hcomp := toLpCLM.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3)) hpi
  have hfn : (toLpCLM ∘ fun θ : EuclideanSpace ℝ (Fin 3) ↦ fun k : Fin 3 ↦
      (ceQuadClassGrad c θ).ofLp k) = ceQuadClassGrad c := by
    ext θ k
    rfl
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v k
  have hlhs : ((toLpCLM ∘SL ContinuousLinearMap.pi fun j : Fin 3 ↦
      ((classCount ceLabels c : ℝ)⁻¹) •
        ∑ i ∈ classIndices ceLabels c, ceQuadSampleFDerivCoord i j) v).ofLp k =
      ((classCount ceLabels c : ℝ)⁻¹) *
        ∑ i ∈ classIndices ceLabels c, ceQuadSampleFDerivCoord i k v := by
    simp [toLpCLM]
    rfl
  rw [hlhs]
  simp_rw [ceQuadSampleFDerivCoord_apply]
  change ((classCount ceLabels c : ℝ)⁻¹) *
      ∑ i ∈ classIndices ceLabels c, ∑ l : Fin 3,
        (∑ c' : Fin 2, sampleSoftmax ceLogits i c' *
          crossClassSampleGrad ceLogits ceJacobians i c' k *
          crossClassSampleGrad ceLogits ceJacobians i c' l) * v.ofLp l =
    ∑ l : Fin 3, ceQuadClassHess c k l * v.ofLp l
  simp only [ceQuadClassHess, crossClassSampleGrad_def, Matrix.smul_apply, Matrix.sum_apply,
    vecOuter_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun c'' _ ↦
    Finset.sum_congr rfl fun c''' _ ↦ by ring

/-- At `θ = 0`, `ceQuadHess` decomposes as the class-proportion-weighted average of
`ceQuadClassHess c`. -/
theorem ceQuadHess_eq_sum_classHess :
    ceQuadHess = ∑ c : Fin 2, ((classCount ceLabels c : ℝ) / (20 : ℝ)) • ceQuadClassHess c := by
  have hgrad_split : ceQuadGrad =
      ∑ c : Fin 2, ((classCount ceLabels c : ℝ) / (20 : ℝ)) • ceQuadClassGrad c := by
    ext θ k
    have huniv_part : (Finset.univ : Finset (Fin 20)) =
        classIndices ceLabels 0 ∪ classIndices ceLabels 1 := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, mem_classIndices, ceLabels, true_iff]
      by_cases h : i.val < 2 <;> simp [h]
    have hdisj : Disjoint (classIndices ceLabels 0) (classIndices ceLabels 1) := by
      rw [Finset.disjoint_left]
      intro i hi0 hi1
      rw [mem_classIndices] at hi0 hi1
      rw [hi0] at hi1
      exact absurd hi1 (by decide)
    simp only [ceQuadGrad, ceQuadClassGrad, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_eq_mul, Fin.sum_univ_two,
      ceCount_zero, ceCount_one]
    rw [huniv_part, Finset.sum_union hdisj]
    ring
  have hsum_deriv : HasFDerivAt
      (∑ c : Fin 2, ((classCount ceLabels c : ℝ) / (20 : ℝ)) • ceQuadClassGrad c)
      (∑ c : Fin 2, ((classCount ceLabels c : ℝ) / (20 : ℝ)) •
        LinearMap.toContinuousLinearMap (ceQuadClassHess c).toEuclideanLin) 0 :=
    HasFDerivAt.sum fun c _ ↦ (hasFDerivAt_ceQuadClassGrad c).const_smul _
  rw [← hgrad_split] at hsum_deriv
  have huniq := hasFDerivAt_ceQuadGrad.unique hsum_deriv
  ext a b
  have hvec := congrFun (congrArg WithLp.ofLp
    (ContinuousLinearMap.ext_iff.mp huniq (EuclideanSpace.single b (1 : ℝ)))) a
  rw [Fin.sum_univ_two] at hvec
  simp only [add_apply, smul_apply, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ceCount_zero, ceCount_one] at hvec
  change (ceQuadHess *ᵥ (EuclideanSpace.single b (1 : ℝ)).ofLp) a =
    ((2 / 20 : ℝ) * (ceQuadClassHess 0 *ᵥ (EuclideanSpace.single b (1 : ℝ)).ofLp) a +
      (18 / 20 : ℝ) * (ceQuadClassHess 1 *ᵥ (EuclideanSpace.single b (1 : ℝ)).ofLp) a) at hvec
  simp only [Matrix.mulVec, dotProduct, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hvec
  simpa [Fin.sum_univ_two, ceCount_zero, ceCount_one] using hvec

open scoped Matrix.Norms.Frobenius in
/-- **Full 4-theorem intended-domain witness**:
Constructs the smooth quadratic cross-entropy model (`ceQuadLogits`, `ceQuadLoss`, `ceQuadGrad`,
`ceQuadClassGrad`, `ceQuadHess`, `ceQuadClassHess`) and gradient-flow trajectory `ceQuadTraj`
at `t = 0` on the non-degenerate `C = 2, p = 3, n = 20` instance, and directly invokes all four
main theorems (`thm_subspace_change`, `thm_hessian_proj`, `thm_simplify_g_prime`, and
`thm_g_subspace_diff`). -/
theorem intended_domain_all_theorems_witness :
    let grad := trueSampleGrad ceLogits ceLabels ceJacobians
    let prob := sampleSoftmax ceLogits
    let G : ℝ → Matrix (Fin 1) (Fin 3) ℝ := fun s ↦
      Matrix.of fun c j ↦
        (ceQuadClassGrad ⟨c.val, by omega⟩ (ceQuadTraj s) - ceQuadGrad (ceQuadTraj s)).ofLp j
    let P := rowSpaceProj (G 0)
    let ε := Matrix.spectralNorm ((1 - P) * ceQuadHess * (1 - P))
    let gc' : Fin 2 → Fin 3 → ℝ := fun c ↦
      ((classCount ceLabels c : ℝ)⁻¹) • ∑ i ∈ classIndices ceLabels c, prob i c • grad i
    let Gtilde : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun c k ↦ Real.sqrt ((classCount ceLabels c : ℝ) / (20 : ℝ)) * gc' c k
    (∃ P' : Matrix (Fin 3) (Fin 3) ℝ,
      HasDerivAt (fun s ↦ rowSpaceProj (G s)) P' 0 ∧
      ‖P'‖ ^ 2 ≤ (4 / (G 0).singularValue 0 ^ 2) *
        (((1 : ℕ) : ℝ) *
          ‖((1 - P) * ceQuadHess).toEuclideanLin (ceQuadGrad (ceQuadTraj 0))‖ ^ 2 +
          ∑ c : Fin 1,
            ‖((1 - P) * ceQuadClassHess ⟨c.val, by omega⟩).toEuclideanLin
              (ceQuadGrad (ceQuadTraj 0))‖ ^ 2)) ∧
    (∃ (hH_symm : ceQuadHess.IsSymm),
      -(0 : ℝ) ≤ minEigenvalue hH_symm ∧
      Matrix.spectralNorm ((1 - P) * ceQuadHess) ≤
        2 * Real.sqrt ((ε + 0) * (Matrix.spectralNorm ceQuadHess + 0)) ∧
      ∀ c : Fin 2, Matrix.spectralNorm ((1 - P) * ceQuadClassHess c) ≤
        (2 * (20 : ℝ) / (classCount ceLabels c : ℝ)) *
          Real.sqrt ((ε + 0) * (Matrix.spectralNorm ceQuadHess + 0))) ∧
    (Submodule.span ℝ (Set.range (papyanClassGrad ceLabels ceLogits ceJacobians)) =
      Submodule.span ℝ (Set.range (weightedClassGrad ceLabels ceLogits ceJacobians)) ∧
    LinearMap.range ((papyanGramMatrix ceLabels ceLogits ceJacobians).toEuclideanLin) =
      Submodule.span ℝ (Set.range fun c : Fin 2 ↦
        (WithLp.toLp 2 (weightedClassGrad ceLabels ceLogits ceJacobians c) :
          EuclideanSpace ℝ (Fin 3)))) ∧
    1 - Matrix.spectralNorm (gradCovarianceBulk ceLabels grad) /
        (4 * (Gtilde.singularValue 1) ^ 2) ≤
      ((ceBasisUᵀ * ceBasisU').singularValue 1) ^ 2 := by
  intro grad prob G P ε gc' Gtilde
  have hG0_eq : G 0 = Matrix.of fun (c : Fin 1) (j : Fin 3) ↦
      (classGradient ceLabels grad ⟨c.val, by omega⟩ - fullGradient grad) j := by
    ext c j
    simp [G, grad, ceQuadTraj_zero, ceQuadClassGrad_zero, ceQuadGrad_zero]
  have hG0_pos : 0 < (G 0).singularValue 0 := by
    rw [hG0_eq]
    exact (intended_domain_joint_witness).2.1
  have hGram0 : IsUnit (G 0 * (G 0)ᵀ).det :=
    isUnit_gram_det_of_singularValue_pos (by omega : 1 ≤ 1) (by simpa using hG0_pos)
  have hthm1 := thm_subspace_change (by omega : 2 ≤ 2)
    ceQuadTraj ceQuadGrad ceQuadClassGrad ceQuadHess ceQuadClassHess
    hasDerivAt_ceQuadTraj
    (ceQuadTraj_zero ▸ hasFDerivAt_ceQuadGrad)
    (fun c ↦ ceQuadTraj_zero ▸ hasFDerivAt_ceQuadClassGrad c)
    (by simpa [G] using hG0_pos)
  have hsum_hess : ∑ c : Fin 2, ((classCount ceLabels c : ℝ) / ((20 : ℕ) : ℝ)) •
      ceQuadClassHess c = ceQuadHess := by
    simpa using ceQuadHess_eq_sum_classHess.symm
  have hthm2 := thm_hessian_proj (by omega : 0 < 3) (by omega : 0 < 2)
    (classCount ceLabels) ceCount_pos (sum_classCount_eq ceLabels)
    ceQuadClassHess ceQuadClassHess_isSymm
    (rowSpaceProj_transpose (G 0)) (rowSpaceProj_idem hGram0)
    (le_rfl : (0 : ℝ) ≤ 0) ceQuadClassHess_minEigenvalue
    (by
      rw [hsum_hess])
  dsimp only at hthm2
  rw [hsum_hess] at hthm2
  have hthm3 := thm_simplify_g_prime (by omega : 2 ≤ 2)
    ceLabels ceLogits ceJacobians ceCount_pos
  have hprob_bounds : ∀ c : Fin 2, ∀ i ∈ classIndices ceLabels c, 0 ≤ prob i c ∧ prob i c ≤ 1 := by
    intro c i _
    exact ⟨Finset.softmax_nonneg Finset.univ (ceLogits i) c,
      Finset.softmax_le_one (ceLogits i) (Finset.mem_univ c)⟩
  have hthm4 := thm_g_subspace_diff (by omega : 1 ≤ 2) (by omega : 0 < 20)
    ceLabels grad prob ceCount_pos
    (fun c i hi ↦ (hprob_bounds c i hi).1)
    (fun c i hi ↦ (hprob_bounds c i hi).2)
    ceBasisU_orthonormal ceBasisU'_orthonormal ceBasisU_range
    (by
      change LinearMap.range ceBasisU'.toEuclideanLin = Submodule.span ℝ (Set.range fun c : Fin 2 ↦
        (WithLp.toLp 2 (weightedClassGrad ceLabels ceLogits ceJacobians c) :
          EuclideanSpace ℝ (Fin 3)))
      exact ceBasisU'_range)
  exact ⟨hthm1, hthm2, hthm3, hthm4⟩

end QuadraticModelWitness

end Papers.arxiv_2609_31983
