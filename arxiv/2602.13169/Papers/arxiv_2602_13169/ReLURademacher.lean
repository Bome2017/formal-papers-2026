module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Papers.arxiv_2602_13169.ReLUApprox

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Width-Independent Rademacher Complexity and Weight Normalization for ReLU Networks

This module formalizes layer-wise weight normalization for feedforward ReLU neural networks,
countable pointwise-dense parameterizations, measurable approximate-ERM selection, and
width-independent empirical Rademacher complexity / clamped squared-loss symmetrization bounds over
$\mathcal{NN}(W, L, K)$ on $[0, 1]^d$ in Lean with standard axioms for `arXiv:2602.13169v1`.

## Main declarations

- `Papers.arxiv_2602_13169.ReLUNetwork.normalize`,
  `Papers.arxiv_2602_13169.ReLUNetwork.normalize_eval`,
  `Papers.arxiv_2602_13169.ReLUNetwork.normalize_augRowNorm_le_one`,
  `Papers.arxiv_2602_13169.ReLUNetwork.normalize_outRowNorm`: positive-homogeneity rescaling of
  a ReLU network to unit hidden-layer row norms and output norm $p(\{A_j\}, \{b_j\})$.
- `Papers.arxiv_2602_13169.nnEvalSet`, `Papers.arxiv_2602_13169.clampedSqLossSet`,
  `Papers.arxiv_2602_13169.hasCountablePointwiseDense_nnEvalSet`,
  `Papers.arxiv_2602_13169.hasCountablePointwiseDense_clampedSqLossSet`,
  `Papers.arxiv_2602_13169.exists_measurable_approxERM`: countable pointwise-dense reduction and
  measurable approximate-ERM selection over $\mathcal{NN}(W, L, K)$.
- `Papers.arxiv_2602_13169.absEmpiricalRademacherComplexity_nnEvalSet_le`,
  `Papers.arxiv_2602_13169.empiricalRademacherComplexity_clampedSqLossSet_le`,
  `Papers.arxiv_2602_13169.integral_empiricalSupExcess_neg_clampedSqLossSet_le`: width-independent
  empirical Rademacher bound $O(2^L K \sqrt{\log(4(d+1))/n})$ and symmetrized clamped squared-loss
  excess bound.

## Source correspondence

- Section 4 (`prop:jiao-generalization-unregularized`, Eq. `eqn:trained-erm`): `nnEvalSet`,
  `clampedSqLossSet`, `absEmpiricalRademacherComplexity_nnEvalSet_le`,
  `integral_empiricalSupExcess_neg_clampedSqLossSet_le`.
- Appendix E.2 (`Proof of Corollary 4.5`): `exists_measurable_approxERM`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2602_13169

open NeuralNetwork (relu relu_def relu_zero relu_nonneg relu_eq_self_of_nonneg
  relu_eq_zero_of_nonpos relu_mul_of_nonneg)

/-! ### 1. Layer-Wise Weight Normalization and Parametric Function Classes -/

/-- Cumulative prefix product of augmented hidden-layer weight norms
$\prod_{s < j} \max(\|(A_s, b_s)\|_\infty, 1)$ used for positive-homogeneity normalization. -/
def normPrefixProd {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L) (j : Fin (L + 1)) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j), max (Ψ.augRowNorm s) 1

private theorem one_le_normPrefixProd {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L) (j : Fin (L + 1)) :
    1 ≤ normPrefixProd Ψ j :=
  Finset.one_le_prod₀ fun s _ ↦ le_max_right (Ψ.augRowNorm s) 1

private theorem normPrefixProd_pos {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L) (j : Fin (L + 1)) :
    0 < normPrefixProd Ψ j :=
  lt_of_lt_of_le zero_lt_one (one_le_normPrefixProd Ψ j)

private theorem normPrefixProd_zero {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L) :
    normPrefixProd Ψ 0 = 1 := by
  have h : Finset.univ.filter (fun s : Fin L ↦ s.castSucc < (0 : Fin (L + 1))) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; exact Fin.zero_le _
  rw [normPrefixProd, h, Finset.prod_empty]

private theorem normPrefixProd_succ {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L) (j : Fin L) :
    normPrefixProd Ψ j.succ = max (Ψ.augRowNorm j) 1 * normPrefixProd Ψ j.castSucc := by
  have hset : Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j.succ) =
      insert j (Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j.castSucc)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  have hj : j ∉ Finset.univ.filter (fun s : Fin L ↦ s.castSucc < j.castSucc) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact le_rfl
  rw [normPrefixProd, hset, Finset.prod_insert hj, ← normPrefixProd]

private theorem normPrefixProd_last {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L) :
    normPrefixProd Ψ (Fin.last L) = ∏ s : Fin L, max (Ψ.augRowNorm s) 1 := by
  have h : Finset.univ.filter (fun s : Fin L ↦ s.castSucc < Fin.last L) = Finset.univ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.lt_def,
      Fin.val_castSucc, Fin.val_last]; exact s.isLt
  rw [normPrefixProd, h]

private theorem mul_fold_max_zero_nonneg {ι : Type*} (s : Finset ι) {c : ℝ}
    (hc : 0 ≤ c) (f : ι → ℝ) : s.fold max 0 (fun i ↦ c * f i) = c * s.fold max 0 f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih => simp only [Finset.fold_cons, ih, mul_max_of_nonneg _ _ hc]

/-- Positive-homogeneity layer normalization of a ReLU neural network: rescales each hidden layer
to induced row-sum norm at most $1$ and concentrates the total multiplicative norm
$p(\{A_j\}, \{b_j\})$ into the linear output matrix. -/
def ReLUNetwork.normalize {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L) : ReLUNetwork k₁ k₂ L where
  hiddenWidths := Ψ.hiddenWidths
  weights := fun j ↦ (max (Ψ.augRowNorm j) 1)⁻¹ • Ψ.weights j
  biases := fun j ↦ (normPrefixProd Ψ j.succ)⁻¹ • Ψ.biases j
  outWeight := normPrefixProd Ψ (Fin.last L) • Ψ.outWeight

@[simp, grind =] theorem ReLUNetwork.normalize_hiddenWidths {k₁ k₂ L : ℕ}
    (Ψ : ReLUNetwork k₁ k₂ L) : Ψ.normalize.hiddenWidths = Ψ.hiddenWidths := rfl

@[simp, grind =] theorem ReLUNetwork.normalize_width {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L) :
    Ψ.normalize.width = Ψ.width := by
  rw [ReLUNetwork.width_def, ReLUNetwork.width_def]; rfl

private theorem normalize_evalHidden_eq {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L)
    (j : Fin (L + 1)) (x : Fin k₁ → ℝ) (i : Fin (layerDim k₁ Ψ.hiddenWidths j)) :
    Ψ.normalize.evalHidden j x i = (normPrefixProd Ψ j)⁻¹ * Ψ.evalHidden j x i := by
  induction j using Fin.induction with
  | zero =>
    rw [ReLUNetwork.evalHidden_zero, ReLUNetwork.evalHidden_zero, normPrefixProd_zero, inv_one,
      one_mul]
  | succ s ih =>
    have hR : Ψ.evalHidden s.succ x i =
        relu ((∑ r, Ψ.weights s i r * Ψ.evalHidden s.castSucc x r) + Ψ.biases s i) := rfl
    change relu ((∑ r, ((max (Ψ.augRowNorm s) 1)⁻¹ * Ψ.weights s i r) *
          Ψ.normalize.evalHidden s.castSucc x r) +
          (normPrefixProd Ψ s.succ)⁻¹ * Ψ.biases s i) = _
    rw [hR, normPrefixProd_succ, mul_inv]
    have hfactor :
        (∑ r, ((max (Ψ.augRowNorm s) 1)⁻¹ * Ψ.weights s i r) *
            Ψ.normalize.evalHidden s.castSucc x r) +
          ((max (Ψ.augRowNorm s) 1)⁻¹ * (normPrefixProd Ψ s.castSucc)⁻¹) * Ψ.biases s i =
        ((max (Ψ.augRowNorm s) 1)⁻¹ * (normPrefixProd Ψ s.castSucc)⁻¹) *
          ((∑ r, Ψ.weights s i r * Ψ.evalHidden s.castSucc x r) + Ψ.biases s i) := by
      rw [mul_add, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by rw [ih r]; ring
    have hnn : 0 ≤ (max (Ψ.augRowNorm s) 1)⁻¹ * (normPrefixProd Ψ s.castSucc)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_right _ 1)))
        (inv_nonneg.mpr (normPrefixProd_pos Ψ _).le)
    rw [hfactor, relu_mul_of_nonneg hnn]

@[simp, grind =] theorem ReLUNetwork.normalize_eval {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L) :
    Ψ.normalize.eval = Ψ.eval := by
  ext x i; rw [ReLUNetwork.eval_apply, ReLUNetwork.eval_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr := normalize_evalHidden_eq Ψ (Fin.last L) x r
  have hout : Ψ.normalize.outWeight i r = normPrefixProd Ψ (Fin.last L) * Ψ.outWeight i r := rfl
  have hne : normPrefixProd Ψ (Fin.last L) ≠ 0 := (normPrefixProd_pos Ψ _).ne'
  change Ψ.normalize.outWeight i r * Ψ.normalize.evalHidden (Fin.last L) x r = _
  rw [hout, hr]; field_simp [hne]

theorem ReLUNetwork.normalize_augRowNorm_le_one {k₁ k₂ L : ℕ} (Ψ : ReLUNetwork k₁ k₂ L)
    (j : Fin L) : Ψ.normalize.augRowNorm j ≤ 1 := by
  set M : ℝ := max (Ψ.augRowNorm j) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  set P : ℝ := normPrefixProd Ψ j.castSucc
  have hP1 : 1 ≤ P := one_le_normPrefixProd Ψ j.castSucc
  have hP_inv_le : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
  rw [ReLUNetwork.augRowNorm_def]
  refine (fold_max_zero_le_iff _ 1).mpr ⟨zero_le_one, fun i ↦ ?_⟩
  change (∑ r, |M⁻¹ * Ψ.weights j i r|) + |(normPrefixProd Ψ j.succ)⁻¹ * Ψ.biases j i| ≤ 1
  have hw : ∀ r, |M⁻¹ * Ψ.weights j i r| = M⁻¹ * |Ψ.weights j i r| := fun r ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
  have hb : |(normPrefixProd Ψ j.succ)⁻¹ * Ψ.biases j i| = M⁻¹ * P⁻¹ * |Ψ.biases j i| := by
    rw [normPrefixProd_succ, mul_inv, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos),
      abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hP1))]
  simp_rw [hw, hb, ← Finset.mul_sum]
  calc M⁻¹ * (∑ r, |Ψ.weights j i r|) + M⁻¹ * P⁻¹ * |Ψ.biases j i|
      ≤ M⁻¹ * (∑ r, |Ψ.weights j i r|) + M⁻¹ * 1 * |Ψ.biases j i| := by gcongr
    _ = M⁻¹ * ((∑ r, |Ψ.weights j i r|) + |Ψ.biases j i|) := by ring
    _ ≤ M⁻¹ * Ψ.augRowNorm j := by
        rw [Ψ.augRowNorm_def]
        exact mul_le_mul_of_nonneg_left
          (le_fold_max_zero (fun q ↦ (∑ r, |Ψ.weights j q r|) + |Ψ.biases j q|) i)
          (inv_nonneg.mpr hM_pos.le)
    _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (le_max_left _ 1) (inv_nonneg.mpr hM_pos.le)
    _ = 1 := inv_mul_cancel₀ hM_pos.ne'

@[simp, grind =] theorem ReLUNetwork.normalize_outRowNorm {k₁ k₂ L : ℕ}
    (Ψ : ReLUNetwork k₁ k₂ L) : Ψ.normalize.outRowNorm = Ψ.weightNormProd := by
  have hP0 : 0 ≤ normPrefixProd Ψ (Fin.last L) := (normPrefixProd_pos Ψ _).le
  rw [ReLUNetwork.outRowNorm_def, ReLUNetwork.weightNormProd_def, Ψ.outRowNorm_def]
  have hout : ∀ i : Fin k₂, (∑ r, |Ψ.normalize.outWeight i r|) =
      normPrefixProd Ψ (Fin.last L) * ∑ r, |Ψ.outWeight i r| := fun i ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    change |normPrefixProd Ψ (Fin.last L) * Ψ.outWeight i r| =
      normPrefixProd Ψ (Fin.last L) * |Ψ.outWeight i r|
    rw [abs_mul, abs_of_nonneg hP0]
  simp_rw [hout]
  rw [mul_fold_max_zero_nonneg Finset.univ hP0, mul_comm, normPrefixProd_last]

@[simp, grind =] theorem ReLUNetwork.normalize_weightNormProd {k₁ k₂ L : ℕ}
    (Ψ : ReLUNetwork k₁ k₂ L) : Ψ.normalize.weightNormProd = Ψ.weightNormProd := by
  rw [ReLUNetwork.weightNormProd_def, Ψ.normalize_outRowNorm]
  have hprod : (∏ j : Fin L, max (Ψ.normalize.augRowNorm j) 1) = 1 :=
    Finset.prod_eq_one fun j _ ↦ max_eq_right (Ψ.normalize_augRowNorm_le_one j)
  rw [hprod, mul_one]

theorem ReLUNetwork.normalize_inNNClass {k₁ k₂ L W : ℕ} {K : ℝ} {Ψ : ReLUNetwork k₁ k₂ L}
    (hΨ : InNNClass Ψ W K) : InNNClass Ψ.normalize W K := by
  rw [inNNClass_def] at hΨ ⊢; rwa [Ψ.normalize_width, Ψ.normalize_weightNormProd]

/-- Set of scalar functions $\mathbb{R}^d \to \mathbb{R}$ realized by depth-$L$ ReLU networks in
$\mathcal{NN}(W, L, K)$. -/
def nnEvalSet (d W L : ℕ) (K : ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ∃ Ψ : ReLUNetwork d 1 L, InNNClass Ψ W K ∧ f = fun x ↦ Ψ.eval x 0}

theorem nnEvalSet_def (d W L : ℕ) (K : ℝ) :
    nnEvalSet d W L K =
      {f | ∃ Ψ : ReLUNetwork d 1 L, InNNClass Ψ W K ∧ f = fun x ↦ Ψ.eval x 0} := rfl

@[simp, grind =] theorem mem_nnEvalSet_iff {d W L : ℕ} {K : ℝ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ nnEvalSet d W L K ↔
      ∃ Ψ : ReLUNetwork d 1 L, InNNClass Ψ W K ∧ f = fun x ↦ Ψ.eval x 0 := Iff.rfl

/-- Clamped squared-loss class $x \mapsto (\mathrm{clampScalar}_B(f(x)) -
\mathrm{clampScalar}_B(\Phi(x)))^2$ associated with `nnEvalSet d W L K`. -/
def clampedSqLossSet (d : ℕ) (B : ℝ) (Φ : (Fin d → ℝ) → ℝ) (W L : ℕ) (K : ℝ) :
    Set ((Fin d → ℝ) → ℝ) :=
  (fun f x ↦ (clampScalar B (f x) - clampScalar B (Φ x)) ^ 2) '' nnEvalSet d W L K

theorem clampedSqLossSet_def (d : ℕ) (B : ℝ) (Φ : (Fin d → ℝ) → ℝ) (W L : ℕ) (K : ℝ) :
    clampedSqLossSet d B Φ W L K =
      (fun f x ↦ (clampScalar B (f x) - clampScalar B (Φ x)) ^ 2) '' nnEvalSet d W L K := rfl

@[simp, grind =] theorem mem_clampedSqLossSet_iff {d W L : ℕ} {B K : ℝ}
    {Φ g : (Fin d → ℝ) → ℝ} :
    g ∈ clampedSqLossSet d B Φ W L K ↔
      ∃ f ∈ nnEvalSet d W L K, g = fun x ↦ (clampScalar B (f x) - clampScalar B (Φ x)) ^ 2 := by
  rw [clampedSqLossSet_def, Set.mem_image]
  exact ⟨fun ⟨f, hf, hEq⟩ ↦ ⟨f, hf, hEq.symm⟩, fun ⟨f, hf, hEq⟩ ↦ ⟨f, hf, hEq.symm⟩⟩

/-! ### 2. Fixed-Width Padding, Pointwise Separability, and Measurable ERM Selection -/

private abbrev FixedWidthParamVec (d m W L : ℕ) : Type :=
  (∀ j : Fin L, Fin W → Fin (layerDim d (fun _ ↦ W) j.castSucc) → ℝ) ×
    (Fin L → Fin W → ℝ) ×
    (Fin m → Fin (layerDim d (fun _ ↦ W) (Fin.last L)) → ℝ)

private def paramVecToNet {d m W L : ℕ} (θ : FixedWidthParamVec d m W L) : ReLUNetwork d m L where
  hiddenWidths := fun _ ↦ W
  weights := θ.1
  biases := θ.2.1
  outWeight := θ.2.2

private theorem continuous_paramVecToNet_evalHidden {d m W L : ℕ} (j : Fin (L + 1))
    (x : Fin d → ℝ) :
    Continuous (fun θ : FixedWidthParamVec d m W L ↦
      fun i : Fin (layerDim d (fun _ ↦ W) j) ↦ (paramVecToNet θ).evalHidden j x i) := by
  have hrel : Continuous relu := lipschitzWith_relu.continuous
  induction j using Fin.induction with
  | zero => exact continuous_pi fun _ ↦ continuous_const
  | succ s ih =>
    have heq : (fun θ : FixedWidthParamVec d m W L ↦
          fun i : Fin (layerDim d (fun _ ↦ W) s.succ) ↦
            (paramVecToNet θ).evalHidden s.succ x i) =
        fun θ (i : Fin W) ↦ relu ((∑ r : Fin (layerDim d (fun _ ↦ W) s.castSucc),
          θ.1 s i r * (paramVecToNet θ).evalHidden s.castSucc x r) + θ.2.1 s i) := rfl
    rw [heq]; refine continuous_pi fun i ↦ hrel.comp (Continuous.add ?_ ?_)
    · refine continuous_finsetSum Finset.univ fun r _ ↦ Continuous.mul ?_ ?_
      · exact (continuous_apply r).comp ((continuous_apply i).comp
          ((continuous_apply s).comp continuous_fst))
      · exact (continuous_apply r).comp ih
    · exact (continuous_apply i).comp ((continuous_apply s).comp
        (continuous_fst.comp continuous_snd))

private theorem continuous_paramVecToNet_eval {d m W L : ℕ} (x : Fin d → ℝ) :
    Continuous (fun θ : FixedWidthParamVec d m W L ↦ (paramVecToNet θ).eval x) := by
  have heq : (fun θ : FixedWidthParamVec d m W L ↦ (paramVecToNet θ).eval x) = fun θ i ↦
      ∑ r : Fin (layerDim d (fun _ ↦ W) (Fin.last L)),
        θ.2.2 i r * (paramVecToNet θ).evalHidden (Fin.last L) x r := rfl
  rw [heq]
  refine continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun r _ ↦ Continuous.mul ?_ ?_
  · exact (continuous_apply r).comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  · exact (continuous_apply r).comp (continuous_paramVecToNet_evalHidden (Fin.last L) x)

private theorem layerDim_le_fixed {d W L : ℕ} {w : Fin L → ℕ} (hw : ∀ s, w s ≤ W)
    (j : Fin (L + 1)) : layerDim d w j ≤ layerDim d (fun _ ↦ W) j := by
  cases j using Fin.cases with
  | zero => exact le_rfl
  | succ s => exact hw s

private def padNetToParamVec {d m W L : ℕ} (Ψ : ReLUNetwork d m L) : FixedWidthParamVec d m W L :=
  (fun j i col ↦
      if hi : i.val < Ψ.hiddenWidths j then
        if hc : col.val < layerDim d Ψ.hiddenWidths j.castSucc then
          Ψ.weights j ⟨i.val, hi⟩ ⟨col.val, hc⟩ else 0 else 0,
    fun j i ↦ if hi : i.val < Ψ.hiddenWidths j then Ψ.biases j ⟨i.val, hi⟩ else 0,
    fun i col ↦ if hc : col.val < layerDim d Ψ.hiddenWidths (Fin.last L) then
      Ψ.outWeight i ⟨col.val, hc⟩ else 0)

private theorem sum_dite_lt_eq {n₀ n₁ : ℕ} (hle : n₀ ≤ n₁) (a : Fin n₀ → ℝ) (b : Fin n₁ → ℝ) :
    (∑ col : Fin n₁, (if hc : col.val < n₀ then a ⟨col.val, hc⟩ else 0) * b col) =
      ∑ r : Fin n₀, a r * b ⟨r.val, r.isLt.trans_le hle⟩ := by
  let emb : Fin n₀ ↪ Fin n₁ := Fin.castLEEmb hle
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE, r.isLt, ↓reduceDIte]; rfl
  · intro col _ hnot
    have hge : ¬ col.val < n₀ := fun hlt ↦
      hnot (Finset.mem_map.mpr ⟨⟨col.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]

private theorem sum_abs_dite_lt_eq {n₀ n₁ : ℕ} (hle : n₀ ≤ n₁) (a : Fin n₀ → ℝ) :
    (∑ col : Fin n₁, |if hc : col.val < n₀ then a ⟨col.val, hc⟩ else 0|) =
      ∑ r : Fin n₀, |a r| := by
  have h1 : ∀ col : Fin n₁,
      |if hc : col.val < n₀ then a ⟨col.val, hc⟩ else 0| =
        (if hc : col.val < n₀ then |a ⟨col.val, hc⟩| else 0) * 1 := fun col ↦ by
    split_ifs <;> simp
  simp_rw [h1]; simpa using sum_dite_lt_eq hle (fun r ↦ |a r|) (fun _ ↦ 1)

private theorem padNetToParamVec_properties {d m W L : ℕ} {K : ℝ} {Ψ : ReLUNetwork d m L}
    (hΨ : InNNClass Ψ W K) :
    InNNClass (paramVecToNet (padNetToParamVec (W := W) Ψ)) W K ∧
      (paramVecToNet (padNetToParamVec (W := W) Ψ)).eval = Ψ.eval := by
  rw [inNNClass_def] at hΨ
  have hw_le : ∀ s : Fin L, Ψ.hiddenWidths s ≤ W := fun s ↦ by
    have hsup := hΨ.1; rw [ReLUNetwork.width_def] at hsup
    exact (Finset.le_sup (f := Ψ.hiddenWidths) (Finset.mem_univ s)).trans hsup
  let θ := padNetToParamVec (W := W) Ψ
  have hhid : ∀ (j : Fin (L + 1)) (x : Fin d → ℝ) (r : Fin (layerDim d Ψ.hiddenWidths j))
      (h : r.val < layerDim d (fun _ ↦ W) j),
      (paramVecToNet θ).evalHidden j x ⟨r.val, h⟩ = Ψ.evalHidden j x r := by
    intro j x
    induction j using Fin.induction with
    | zero => intro r _; rfl
    | succ s ih =>
      intro r h
      have hr : r.val < Ψ.hiddenWidths s := r.isLt
      have hle_cs := layerDim_le_fixed (d := d) hw_le s.castSucc
      have hL : (paramVecToNet θ).evalHidden s.succ x ⟨r.val, h⟩ =
          relu ((∑ col : Fin (layerDim d (fun _ ↦ W) s.castSucc),
            (if hc : col.val < layerDim d Ψ.hiddenWidths s.castSucc then
              Ψ.weights s ⟨r.val, hr⟩ ⟨col.val, hc⟩ else 0) *
              (paramVecToNet θ).evalHidden s.castSucc x col) + Ψ.biases s ⟨r.val, hr⟩) := by
        change relu ((∑ col, (if hi : r.val < Ψ.hiddenWidths s then
          if hc : col.val < layerDim d Ψ.hiddenWidths s.castSucc then
            Ψ.weights s ⟨r.val, hi⟩ ⟨col.val, hc⟩ else 0 else 0) *
          (paramVecToNet θ).evalHidden s.castSucc x col) +
          if hi : r.val < Ψ.hiddenWidths s then Ψ.biases s ⟨r.val, hi⟩ else 0) = _
        simp only [hr, ↓reduceDIte]; rfl
      have hR : Ψ.evalHidden s.succ x r =
          relu ((∑ q, Ψ.weights s ⟨r.val, hr⟩ q * Ψ.evalHidden s.castSucc x q) +
            Ψ.biases s ⟨r.val, hr⟩) := rfl
      have hsum : (∑ col : Fin (layerDim d (fun _ ↦ W) s.castSucc),
            (if hc : col.val < layerDim d Ψ.hiddenWidths s.castSucc then
              Ψ.weights s ⟨r.val, hr⟩ ⟨col.val, hc⟩ else 0) *
              (paramVecToNet θ).evalHidden s.castSucc x col) =
          ∑ q : Fin (layerDim d Ψ.hiddenWidths s.castSucc),
            Ψ.weights s ⟨r.val, hr⟩ q *
              (paramVecToNet θ).evalHidden s.castSucc x
                ⟨q.val, q.isLt.trans_le hle_cs⟩ :=
        sum_dite_lt_eq hle_cs (fun q ↦ Ψ.weights s ⟨r.val, hr⟩ q)
          (fun col ↦ (paramVecToNet θ).evalHidden s.castSucc x col)
      have hS : (∑ col : Fin (layerDim d (fun _ ↦ W) s.castSucc),
            (if hc : col.val < layerDim d Ψ.hiddenWidths s.castSucc then
              Ψ.weights s ⟨r.val, hr⟩ ⟨col.val, hc⟩ else 0) *
              (paramVecToNet θ).evalHidden s.castSucc x col) =
          ∑ q, Ψ.weights s ⟨r.val, hr⟩ q * Ψ.evalHidden s.castSucc x q := by
        rw [hsum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        congr 1; exact ih q (q.isLt.trans_le hle_cs)
      rw [hL, hR, hS]
  have heval : (paramVecToNet θ).eval = Ψ.eval := by
    ext x i; rw [ReLUNetwork.eval_apply, ReLUNetwork.eval_apply]
    have hle_last := layerDim_le_fixed (d := d) hw_le (Fin.last L)
    have hL : (∑ r, (paramVecToNet θ).outWeight i r *
          (paramVecToNet θ).evalHidden (Fin.last L) x r) =
        ∑ col : Fin (layerDim d (fun _ ↦ W) (Fin.last L)),
          (if hc : col.val < layerDim d Ψ.hiddenWidths (Fin.last L) then
            Ψ.outWeight i ⟨col.val, hc⟩ else 0) *
            (paramVecToNet θ).evalHidden (Fin.last L) x col := rfl
    have hsum : (∑ col : Fin (layerDim d (fun _ ↦ W) (Fin.last L)),
          (if hc : col.val < layerDim d Ψ.hiddenWidths (Fin.last L) then
            Ψ.outWeight i ⟨col.val, hc⟩ else 0) *
            (paramVecToNet θ).evalHidden (Fin.last L) x col) =
        ∑ r : Fin (layerDim d Ψ.hiddenWidths (Fin.last L)),
          Ψ.outWeight i r *
            (paramVecToNet θ).evalHidden (Fin.last L) x
              ⟨r.val, r.isLt.trans_le hle_last⟩ :=
      sum_dite_lt_eq hle_last (fun q ↦ Ψ.outWeight i q)
        (fun col ↦ (paramVecToNet θ).evalHidden (Fin.last L) x col)
    rw [hL, hsum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; exact hhid (Fin.last L) x r (r.isLt.trans_le hle_last)
  refine ⟨⟨?_, ?_⟩, heval⟩
  · rw [ReLUNetwork.width_def]; change Finset.univ.sup (fun _ : Fin L ↦ W) ≤ W; simp
  · have haug : ∀ j : Fin L, (paramVecToNet θ).augRowNorm j ≤ Ψ.augRowNorm j := fun j ↦ by
      rw [ReLUNetwork.augRowNorm_def]
      refine (fold_max_zero_le_iff _ _).mpr ⟨Ψ.augRowNorm_nonneg j, fun i ↦ ?_⟩
      change (∑ col : Fin (layerDim d (fun _ ↦ W) j.castSucc),
          |if hi : i.val < Ψ.hiddenWidths j then
            if hc : col.val < layerDim d Ψ.hiddenWidths j.castSucc then
              Ψ.weights j ⟨i.val, hi⟩ ⟨col.val, hc⟩ else 0 else 0|) +
          |if hi : i.val < Ψ.hiddenWidths j then Ψ.biases j ⟨i.val, hi⟩ else 0| ≤ _
      by_cases hi : i.val < Ψ.hiddenWidths j
      · simp only [hi, ↓reduceDIte]
        rw [sum_abs_dite_lt_eq (layerDim_le_fixed (d := d) hw_le j.castSucc), Ψ.augRowNorm_def]
        exact le_fold_max_zero
          (fun q ↦ (∑ c, |Ψ.weights j q c|) + |Ψ.biases j q|) ⟨i.val, hi⟩
      · simp [hi, Ψ.augRowNorm_nonneg j]
    have hout : (paramVecToNet θ).outRowNorm ≤ Ψ.outRowNorm := by
      rw [ReLUNetwork.outRowNorm_def]
      refine (fold_max_zero_le_iff _ _).mpr ⟨Ψ.outRowNorm_nonneg, fun i ↦ ?_⟩
      change (∑ col : Fin (layerDim d (fun _ ↦ W) (Fin.last L)),
          |if hc : col.val < layerDim d Ψ.hiddenWidths (Fin.last L) then
            Ψ.outWeight i ⟨col.val, hc⟩ else 0|) ≤ _
      rw [sum_abs_dite_lt_eq (layerDim_le_fixed (d := d) hw_le (Fin.last L)), Ψ.outRowNorm_def]
      exact le_fold_max_zero (fun q ↦ ∑ c, |Ψ.outWeight q c|) i
    rw [ReLUNetwork.weightNormProd_def]
    refine (mul_le_mul hout (Finset.prod_le_prod₀
      (fun j _ ↦ le_trans zero_le_one (le_max_right _ 1))
      fun j _ ↦ max_le_max_right 1 (haug j))
      (Finset.prod_nonneg fun j _ ↦ le_trans zero_le_one (le_max_right _ 1))
      Ψ.outRowNorm_nonneg).trans ?_
    rw [← Ψ.weightNormProd_def]; exact hΨ.2

private theorem nnEvalSet_eq_image_paramVec (d W L : ℕ) (K : ℝ) :
    nnEvalSet d W L K =
      (fun (θ : FixedWidthParamVec d 1 W L) x ↦ (paramVecToNet θ).eval x 0) ''
        {θ | InNNClass (paramVecToNet θ) W K} := by
  ext f; rw [mem_nnEvalSet_iff, Set.mem_image]
  constructor
  · rintro ⟨Ψ, hΨ, rfl⟩
    obtain ⟨hθ, heval⟩ := padNetToParamVec_properties (W := W) hΨ
    exact ⟨padNetToParamVec Ψ, hθ, funext fun x ↦ congrFun (congrFun heval x) 0⟩
  · rintro ⟨θ, hθ, rfl⟩; exact ⟨paramVecToNet θ, hθ, rfl⟩

/-- `nnEvalSet d W L K` admits a countable pointwise-dense subclass via second-countability of the
fixed-width Euclidean parameter space. -/
theorem hasCountablePointwiseDense_nnEvalSet (d W L : ℕ) (K : ℝ) :
    ProbabilityTheory.HasCountablePointwiseDense (nnEvalSet d W L K) := by
  rw [nnEvalSet_eq_image_paramVec]
  exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous _ _ fun x ↦
    (continuous_apply 0).comp (continuous_paramVecToNet_eval x)

/-- `clampedSqLossSet d B Φ W L K` admits a countable pointwise-dense subclass for any target
function `Φ`. -/
theorem hasCountablePointwiseDense_clampedSqLossSet (d : ℕ) (B : ℝ) (Φ : (Fin d → ℝ) → ℝ)
    (W L : ℕ) (K : ℝ) :
    ProbabilityTheory.HasCountablePointwiseDense (clampedSqLossSet d B Φ W L K) := by
  rw [clampedSqLossSet_def, nnEvalSet_eq_image_paramVec, ← Set.image_comp]
  refine ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous _ _ fun x ↦ ?_
  have h1 : Continuous (fun θ : FixedWidthParamVec d 1 W L ↦
      clampScalar B ((paramVecToNet θ).eval x 0) - clampScalar B (Φ x)) :=
    ((lipschitzWith_clampScalar B).continuous.comp
      ((continuous_apply 0).comp (continuous_paramVecToNet_eval x))).sub continuous_const
  exact h1.pow 2

/-- Measurable approximate-ERM selection: for any $K \ge 0$, $\varepsilon_{\mathrm{opt}} > 0$, and
Borel measurable target $\Phi$, there exists a sample-indexed ReLU network family whose evaluation
is jointly Borel measurable and satisfies `IsApproxERM` on every sample. -/
theorem exists_measurable_approxERM {d m W L n : ℕ} {K ε_opt : ℝ} (hK : 0 ≤ K)
    (hε : 0 < ε_opt) {Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin m)} (hΦ : Measurable Φ) :
    ∃ Ψ_hat : (Fin n → (Fin d → ℝ)) → ReLUNetwork d m L,
      Measurable (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (Ψ_hat p.1).eval p.2) ∧
        ∀ S : Fin n → (Fin d → ℝ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, Φ (S i))) (Ψ_hat S) := by
  let S_par : Set (FixedWidthParamVec d m W L) := {θ | InNNClass (paramVecToNet θ) W K}
  obtain ⟨hθ0, -⟩ := padNetToParamVec_properties (W := W) (zeroNetwork_inNNClass d m L W hK)
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S_par
  have hD_ne : D.Nonempty := by
    by_contra hD_emp; rw [Set.not_nonempty_iff_eq_empty] at hD_emp
    have hcl := hD_dense ⟨_, hθ0⟩; rw [hD_emp, closure_empty] at hcl; exact hcl
  obtain ⟨g, rfl⟩ := hD_cnt.exists_eq_range hD_ne
  let netSeq (k : ℕ) : ReLUNetwork d m L := paramVecToNet (g k).1
  have hnet_in : ∀ k : ℕ, InNNClass (netSeq k) W K := fun k ↦ (g k).2
  let lossSeq (k : ℕ) (S : Fin n → (Fin d → ℝ)) : ℝ :=
    empiricalSqLoss (netSeq k) (fun i ↦ (S i, Φ (S i)))
  have hloss_meas : ∀ k : ℕ, Measurable (lossSeq k) := fun k ↦ by
    simp only [lossSeq, empiricalSqLoss_def]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hterm : Measurable (fun S : Fin n → (Fin d → ℝ) ↦
        (netSeq k).evalEuclidean (WithLp.toLp 2 (S i)) - Φ (S i)) :=
      ((netSeq k).continuous_evalEuclidean.measurable.comp
        ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply i))).sub
        (hΦ.comp (measurable_pi_apply i))
    exact (continuous_norm.pow 2).measurable.comp hterm
  let infLoss (S : Fin n → (Fin d → ℝ)) : ℝ := ⨅ k : ℕ, lossSeq k S
  have hinf_meas : Measurable infLoss := Measurable.iInf hloss_meas
  have hinf_le : ∀ (S : Fin n → (Fin d → ℝ)) (Ψ : ReLUNetwork d m L), InNNClass Ψ W K →
      infLoss S ≤ empiricalSqLoss Ψ (fun i ↦ (S i, Φ (S i))) := by
    intro S Ψ hΨ
    obtain ⟨hθΨ, hevalΨ⟩ := padNetToParamVec_properties (W := W) hΨ
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
      (hD_dense ⟨padNetToParamVec Ψ, hθΨ⟩)
    have hcont_S : Continuous (fun θ : FixedWidthParamVec d m W L ↦
        empiricalSqLoss (paramVecToNet θ) (fun i ↦ (S i, Φ (S i)))) := by
      simp only [empiricalSqLoss_def]
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
      have hc1 : Continuous (fun θ : FixedWidthParamVec d m W L ↦
          WithLp.toLp 2 ((paramVecToNet θ).eval (S i)) - Φ (S i)) :=
        ((PiLp.continuous_toLp 2 _).comp (continuous_paramVecToNet_eval (S i))).sub continuous_const
      exact (continuous_norm.comp hc1).pow 2
    have hlim := hcont_S.continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hu_tend)
    have heqΨ : empiricalSqLoss (paramVecToNet (padNetToParamVec (W := W) Ψ))
        (fun i ↦ (S i, Φ (S i))) = empiricalSqLoss Ψ (fun i ↦ (S i, Φ (S i))) := by
      simp only [empiricalSqLoss_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heu : (paramVecToNet (padNetToParamVec (W := W) Ψ)).evalEuclidean (WithLp.toLp 2 (S i)) =
          Ψ.evalEuclidean (WithLp.toLp 2 (S i)) := by
        ext r; rw [ReLUNetwork.ofLp_evalEuclidean, ReLUNetwork.ofLp_evalEuclidean, hevalΨ]
      rw [heu]
    rw [← heqΨ]; refine ge_of_tendsto hlim (Eventually.of_forall fun r ↦ ?_)
    obtain ⟨k, hk⟩ := hu_mem r
    have hbdd : BddBelow (Set.range fun j : ℕ ↦ lossSeq j S) :=
      ⟨0, by rintro _ ⟨j, rfl⟩; exact empiricalSqLoss_nonneg _ _⟩
    have hval : lossSeq k S =
        empiricalSqLoss (paramVecToNet (u r).1) (fun i ↦ (S i, Φ (S i))) := by
      dsimp only [lossSeq, netSeq]; rw [hk]
    exact (ciInf_le hbdd k).trans_eq hval
  have hex_k : ∀ S : Fin n → (Fin d → ℝ), ∃ k : ℕ, lossSeq k S ≤ infLoss S + ε_opt := fun S ↦ by
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (infLoss S) hε); exact ⟨k, hk.le⟩
  classical
  let idx (S : Fin n → (Fin d → ℝ)) : ℕ := Nat.find (hex_k S)
  have hmeas_eq : ∀ k : ℕ, MeasurableSet {S | idx S = k} := fun k ↦ by
    have hset : {S | idx S = k} = {S | lossSeq k S ≤ infLoss S + ε_opt} \
        ⋃ j ∈ Finset.range k, {S | lossSeq j S ≤ infLoss S + ε_opt} := by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range,
        not_exists, not_le, idx, Nat.find_eq_iff]
    rw [hset]
    exact (measurableSet_le (hloss_meas k) (hinf_meas.add measurable_const)).diff
      ((Finset.range k).measurableSet_biUnion fun j _ ↦
        measurableSet_le (hloss_meas j) (hinf_meas.add measurable_const))
  refine ⟨fun S ↦ netSeq (idx S), ?_, fun S ↦ ?_⟩
  · intro U hU
    have hpre : (fun p : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) ↦ (netSeq (idx p.1)).eval p.2) ⁻¹' U =
        ⋃ k : ℕ, ({S | idx S = k} ×ˢ ((netSeq k).eval ⁻¹' U)) := by
      ext ⟨S, x⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨idx S, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk.symm ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (hmeas_eq k).prod ((netSeq k).continuous_eval.measurable hU)
  · rw [isApproxERM_def]
    exact ⟨hnet_in (idx S), fun Ψ hΨ ↦
      (Nat.find_spec (hex_k S)).trans (add_le_add_left (hinf_le S Ψ hΨ) ε_opt)⟩

/-! ### 3. Width-Independent Rademacher Complexity and Clamped Loss Symmetrization -/

private def baseGen (d : ℕ) : (Fin d ⊕ Fin d) ⊕ Bool → (Fin d → ℝ) → ℝ
  | Sum.inl (Sum.inl r) => fun x ↦ x r
  | Sum.inl (Sum.inr r) => fun x ↦ -x r
  | Sum.inr false => fun _ ↦ 1
  | Sum.inr true => fun _ ↦ -1

private def hiddenSymClass (d : ℕ) : ℕ → Set ((Fin d → ℝ) → ℝ)
  | 0 => Set.range (baseGen d)
  | j + 1 =>
      let R := (fun g x ↦ relu (g x)) '' convexHull ℝ (hiddenSymClass d j)
      R ∪ (-·) '' R

private theorem one_mem_hiddenSymClass (d : ℕ) :
    ∀ j : ℕ, (fun _ : Fin d → ℝ ↦ (1 : ℝ)) ∈ hiddenSymClass d j
  | 0 => ⟨Sum.inr false, rfl⟩
  | j + 1 => Or.inl ⟨fun _ ↦ 1, subset_convexHull ℝ _ (one_mem_hiddenSymClass d j),
      funext fun _ ↦ relu_eq_self_of_nonneg zero_le_one⟩

private theorem neg_mem_hiddenSymClass (d : ℕ) :
    ∀ {j : ℕ} {g : (Fin d → ℝ) → ℝ}, g ∈ hiddenSymClass d j → (-g) ∈ hiddenSymClass d j
  | 0, _, ⟨Sum.inl (Sum.inl r), rfl⟩ => ⟨Sum.inl (Sum.inr r), rfl⟩
  | 0, _, ⟨Sum.inl (Sum.inr r), rfl⟩ => ⟨Sum.inl (Sum.inl r), funext fun x ↦ by simp [baseGen]⟩
  | 0, _, ⟨Sum.inr false, rfl⟩ => ⟨Sum.inr true, rfl⟩
  | 0, _, ⟨Sum.inr true, rfl⟩ => ⟨Sum.inr false, funext fun _ ↦ by simp [baseGen]⟩
  | _ + 1, g, Or.inl hg => Or.inr ⟨g, hg, rfl⟩
  | _ + 1, _, Or.inr ⟨h, hh, rfl⟩ => Or.inl (by simpa using hh)

private theorem abs_le_one_of_mem_convexHull {α : Type*} {ℱ : Set (α → ℝ)} {x : α}
    (hℱ : ∀ f ∈ ℱ, |f x| ≤ 1) {g : α → ℝ} (hg : g ∈ convexHull ℝ ℱ) : |g x| ≤ 1 := by
  refine mem_convexHull_iff.mp hg {h : α → ℝ | |h x| ≤ 1} hℱ fun u hu v hv a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
  calc |a * u x + b * v x|
      ≤ |a * u x| + |b * v x| := abs_add_le _ _
    _ = a * |u x| + b * |v x| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
    _ = 1 := by linarith

private theorem abs_hiddenSymClass_le_one (d : ℕ) :
    ∀ (j : ℕ) {g : (Fin d → ℝ) → ℝ}, g ∈ hiddenSymClass d j →
      ∀ {x : Fin d → ℝ}, x ∈ unitCube d → |g x| ≤ 1
  | 0, _, ⟨Sum.inl (Sum.inl r), rfl⟩, _, hx => abs_le_one_of_mem_unitCube hx r
  | 0, _, ⟨Sum.inl (Sum.inr r), rfl⟩, x, hx =>
      (abs_neg (x r)).trans_le (abs_le_one_of_mem_unitCube hx r)
  | 0, _, ⟨Sum.inr false, rfl⟩, _, _ => by simp [baseGen]
  | 0, _, ⟨Sum.inr true, rfl⟩, _, _ => by simp [baseGen]
  | j + 1, _, Or.inl ⟨h, hh, rfl⟩, x, hx =>
      (abs_relu_le (h x)).trans (abs_le_one_of_mem_convexHull
        (fun f hf ↦ abs_hiddenSymClass_le_one d j hf hx) hh)
  | j + 1, _, Or.inr ⟨_, ⟨h, hh, rfl⟩, rfl⟩, x, hx =>
      (abs_neg _).trans_le ((abs_relu_le (h x)).trans (abs_le_one_of_mem_convexHull
        (fun f hf ↦ abs_hiddenSymClass_le_one d j hf hx) hh))

private theorem affine_comb_mem_convexHull_of_sym {α : Type*} {ℱ : Set (α → ℝ)}
    (hone : (fun _ : α ↦ (1 : ℝ)) ∈ ℱ) (hsym : ∀ g ∈ ℱ, (-g) ∈ ℱ) {m : ℕ}
    {h : Fin m → α → ℝ} (hh : ∀ r, h r ∈ ℱ) {w : Fin m → ℝ} {b : ℝ}
    (hnorm : (∑ r, |w r|) + |b| ≤ 1) :
    (fun x ↦ (∑ r, w r * h r x) + b) ∈ convexHull ℝ ℱ := by
  let rem : ℝ := 1 - ((∑ r, |w r|) + |b|)
  have hrem0 : 0 ≤ rem := sub_nonneg.mpr hnorm
  let ι := Fin m ⊕ Unit ⊕ Bool
  let ω : ι → ℝ
    | Sum.inl r => |w r|
    | Sum.inr (Sum.inl ()) => |b|
    | Sum.inr (Sum.inr _) => rem / 2
  let z : ι → α → ℝ
    | Sum.inl r => if 0 ≤ w r then h r else -h r
    | Sum.inr (Sum.inl ()) => if 0 ≤ b then (fun _ ↦ 1) else -(fun _ ↦ 1)
    | Sum.inr (Sum.inr false) => fun _ ↦ 1
    | Sum.inr (Sum.inr true) => -(fun _ ↦ 1)
  have hω0 : ∀ q ∈ (Finset.univ : Finset ι), 0 ≤ ω q := by
    rintro (r | (⟨⟩ | _)) _
    · exact abs_nonneg _
    · exact abs_nonneg _
    · exact div_nonneg hrem0 zero_le_two
  have hω1 : (∑ q : ι, ω q) = 1 := by
    simp only [ι, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, ω]
    dsimp only [rem]; ring
  have hz : ∀ q ∈ (Finset.univ : Finset ι), z q ∈ ℱ := by
    rintro (r | (⟨⟩ | b_sgn)) _
    · dsimp only [z]; split_ifs; exacts [hh r, hsym _ (hh r)]
    · dsimp only [z]; split_ifs; exacts [hone, hsym _ hone]
    · cases b_sgn; exacts [hone, hsym _ hone]
  have heq : (Finset.univ : Finset ι).centerMass ω z = fun x ↦ (∑ r, w r * h r x) + b := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hω1]; ext x
    simp only [ι, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_bool, ω, z]
    have hterm_w : ∀ r : Fin m,
        |w r| * (if 0 ≤ w r then h r else -h r) x = w r * h r x := fun r ↦ by
      by_cases hw : 0 ≤ w r
      · rw [ite_eq_left hw, abs_of_nonneg hw]
      · rw [ite_eq_right hw, abs_of_neg (not_le.mp hw), Pi.neg_apply]; ring
    have hterm_b :
        |b| * (if 0 ≤ b then (fun _ : α ↦ (1 : ℝ)) else -(fun _ : α ↦ (1 : ℝ))) x = b := by
      by_cases hb : 0 ≤ b
      · rw [ite_eq_left hb, abs_of_nonneg hb, mul_one]
      · rw [ite_eq_right hb, abs_of_neg (not_le.mp hb), Pi.neg_apply]; ring
    simp_rw [hterm_w, hterm_b, Pi.neg_apply]; ring
  rw [← heq]; exact Finset.centerMass_mem_convexHull Finset.univ hω0 (hω1 ▸ zero_lt_one) hz

private theorem normalize_evalHidden_mem_hiddenSymClass {d k₂ L : ℕ} (Ψ : ReLUNetwork d k₂ L)
    (j : Fin (L + 1)) (i : Fin (layerDim d Ψ.hiddenWidths j)) :
    (fun x ↦ Ψ.normalize.evalHidden j x i) ∈ hiddenSymClass d j.val := by
  induction j using Fin.induction with
  | zero => exact ⟨Sum.inl (Sum.inl i), rfl⟩
  | succ s ih =>
    have hnorm : (∑ r, |((max (Ψ.augRowNorm s) 1)⁻¹ • Ψ.weights s) i r|) +
        |((normPrefixProd Ψ s.succ)⁻¹ • Ψ.biases s) i| ≤ 1 := by
      have haug := Ψ.normalize_augRowNorm_le_one s
      rw [ReLUNetwork.augRowNorm_def] at haug
      exact (le_fold_max_zero (fun q ↦ (∑ r, |((max (Ψ.augRowNorm s) 1)⁻¹ • Ψ.weights s) q r|) +
        |((normPrefixProd Ψ s.succ)⁻¹ • Ψ.biases s) q|) i).trans haug
    have haff : (fun x ↦ (∑ r, ((max (Ψ.augRowNorm s) 1)⁻¹ • Ψ.weights s) i r *
        Ψ.normalize.evalHidden s.castSucc x r) + ((normPrefixProd Ψ s.succ)⁻¹ • Ψ.biases s) i) ∈
          convexHull ℝ (hiddenSymClass d s.val) :=
      affine_comb_mem_convexHull_of_sym (one_mem_hiddenSymClass d s.val)
        (fun _ hg ↦ neg_mem_hiddenSymClass d hg) (fun r ↦ ih r) hnorm
    exact Or.inl ⟨_, haff, rfl⟩

private theorem nnEvalSet_subset_smul_convexHull {d W L : ℕ} {K : ℝ} (hK : 0 ≤ K) :
    nnEvalSet d W L K ⊆ (K • ·) '' convexHull ℝ (hiddenSymClass d L) := by
  rintro _ ⟨Ψ, hΨ, rfl⟩
  rw [inNNClass_def] at hΨ
  have hout_le : (∑ r, |Ψ.normalize.outWeight 0 r|) ≤ K := by
    have h1 : (∑ r, |Ψ.normalize.outWeight 0 r|) ≤ Ψ.normalize.outRowNorm := by
      rw [ReLUNetwork.outRowNorm_def]
      exact le_fold_max_zero (fun q ↦ ∑ r, |Ψ.normalize.outWeight q r|) 0
    exact h1.trans (Ψ.normalize_outRowNorm.trans_le hΨ.2)
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have hzero : ∀ x, Ψ.eval x 0 = 0 := fun x ↦ by
      rw [← Ψ.normalize_eval, ReLUNetwork.eval_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr0 : |Ψ.normalize.outWeight 0 r| ≤ 0 :=
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)).trans hout_le
      rw [abs_nonpos_iff.mp hr0, zero_mul]
    refine ⟨fun _ ↦ 1, subset_convexHull ℝ _ (one_mem_hiddenSymClass d L), ?_⟩
    ext x; simp only [Pi.smul_apply, smul_eq_mul, mul_one]; exact (hzero x).symm
  · have hnorm : (∑ r, |K⁻¹ * Ψ.normalize.outWeight 0 r|) + |(0 : ℝ)| ≤ 1 := by
      rw [abs_zero, add_zero]
      simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hK_pos), ← Finset.mul_sum]
      exact (inv_mul_le_iff₀ hK_pos).mpr (hout_le.trans_eq (mul_one K).symm)
    have hmem : (fun x ↦ (∑ r, (K⁻¹ * Ψ.normalize.outWeight 0 r) *
        Ψ.normalize.evalHidden (Fin.last L) x r) + 0) ∈ convexHull ℝ (hiddenSymClass d L) :=
      affine_comb_mem_convexHull_of_sym (one_mem_hiddenSymClass d L)
        (fun _ hg ↦ neg_mem_hiddenSymClass d hg)
        (fun r ↦ normalize_evalHidden_mem_hiddenSymClass Ψ (Fin.last L) r) hnorm
    refine ⟨_, hmem, ?_⟩
    ext x; rw [← Ψ.normalize_eval, ReLUNetwork.eval_apply]
    simp only [Pi.smul_apply, smul_eq_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hKne : K ≠ 0 := hK_pos.ne'; field_simp [hKne]

private theorem absEmpiricalRademacherComplexity_hiddenSymClass_le {d n : ℕ} (hn : 0 < n)
    (j : ℕ) {S : Fin n → (Fin d → ℝ)} (hS : ∀ i, S i ∈ unitCube d) :
    ProbabilityTheory.absEmpiricalRademacherComplexity (hiddenSymClass d j) S ≤
      (2 : ℝ) ^ j * Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  induction j with
  | zero =>
    classical
    rw [pow_zero, one_mul]
    let A : Finset (Fin n → ℝ) := Finset.univ.image fun idx i ↦ baseGen d idx (S i)
    have hA_ne : A.Nonempty := Finset.univ_nonempty.image _
    have hsub : (fun f : (Fin d → ℝ) → ℝ ↦ fun i : Fin n ↦ f (S i)) '' hiddenSymClass d 0 ⊆
        (A : Set (Fin n → ℝ)) := by
      rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
    have hbdd_A : ∀ v ∈ A, ∀ i : Fin n, |v i| ≤ 1 := by
      intro v hv i; obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hv
      exact abs_hiddenSymClass_le_one d 0 ⟨idx, rfl⟩ (hS i)
    have h1 := ProbabilityTheory.absEmpiricalRademacherComplexity_le_of_eval_finset hA_ne hsub
      zero_le_one hbdd_A
    rw [one_mul, Fintype.card_fin] at h1
    have hcard : 2 * A.card ≤ 4 * (d + 1) := by
      have hc : A.card ≤ Fintype.card ((Fin d ⊕ Fin d) ⊕ Bool) := Finset.card_image_le
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hc; omega
    have hlog : Real.log (2 * (A.card : ℝ)) ≤ Real.log (4 * ((d : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hcard)
    exact h1.trans (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog zero_le_two)
        (Nat.cast_nonneg n)))
  | succ j ih =>
    let R := (fun g x ↦ relu (g x)) '' convexHull ℝ (hiddenSymClass d j)
    have hsym_union : (-·) '' (R ∪ (-·) '' R) = R ∪ (-·) '' R := by
      ext g; simp only [Set.mem_image, Set.mem_union]
      constructor
      · rintro ⟨h, hh | ⟨u, hu, rfl⟩, rfl⟩
        · exact Or.inr ⟨h, hh, rfl⟩
        · exact Or.inl (by simpa using hu)
      · rintro (hg | ⟨u, hu, rfl⟩)
        · exact ⟨-g, Or.inr ⟨g, hg, rfl⟩, neg_neg g⟩
        · exact ⟨u, Or.inl hu, rfl⟩
    have heq_sym : ProbabilityTheory.absEmpiricalRademacherComplexity (hiddenSymClass d (j + 1)) S =
        ProbabilityTheory.absEmpiricalRademacherComplexity R S := by
      change ProbabilityTheory.absEmpiricalRademacherComplexity (R ∪ (-·) '' R) S = _
      rw [ProbabilityTheory.absEmpiricalRademacherComplexity_eq_of_neg_eq hsym_union,
        ← ProbabilityTheory.absEmpiricalRademacherComplexity_eq_union_neg]
    have hbdd_j : ∃ C, ∀ f ∈ hiddenSymClass d j, ∀ i : Fin n, |f (S i)| ≤ C :=
      ⟨1, fun _ hf i ↦ abs_hiddenSymClass_le_one d j hf (hS i)⟩
    have hbdd_cvx : ∃ C, ∀ g ∈ convexHull ℝ (hiddenSymClass d j), ∀ i : Fin n, |g (S i)| ≤ C :=
      ⟨1, fun _ hg i ↦ abs_le_one_of_mem_convexHull
        (fun _ hf ↦ abs_hiddenSymClass_le_one d j hf (hS i)) hg⟩
    have hcontr := ProbabilityTheory.absEmpiricalRademacherComplexity_comp_lipschitz_le
      (x := S) hbdd_cvx zero_le_one relu
      (fun a b ↦ by rw [one_mul]; exact abs_relu_sub_relu_le a b) relu_zero
    rw [mul_one] at hcontr
    have hcvx := ProbabilityTheory.absEmpiricalRademacherComplexity_convexHull (x := S) hbdd_j
    rw [heq_sym, pow_succ, mul_comm ((2 : ℝ) ^ j) 2, mul_assoc]
    exact hcontr.trans (by rw [hcvx]; exact mul_le_mul_of_nonneg_left ih zero_le_two)

/-- **Width-independent empirical Rademacher complexity bound** for norm-constrained ReLU networks
$\mathcal{NN}(W, L, K)$ on $[0, 1]^d$: scales linearly in $K$, with factor $2^L$, and is completely
independent of the hidden width $W$. -/
theorem absEmpiricalRademacherComplexity_nnEvalSet_le {d W L n : ℕ} (hn : 0 < n) {K : ℝ}
    (hK : 0 ≤ K) {S : Fin n → (Fin d → ℝ)} (hS : ∀ i, S i ∈ unitCube d) :
    ProbabilityTheory.absEmpiricalRademacherComplexity (nnEvalSet d W L K) S ≤
      (2 : ℝ) ^ L * K * Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ)) := by
  have hbdd_smul : ∃ C, ∀ g ∈ (K • ·) '' convexHull ℝ (hiddenSymClass d L),
      ∀ i : Fin n, |g (S i)| ≤ C := by
    refine ⟨K, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hK]
    exact mul_le_of_le_one_right hK
      (abs_le_one_of_mem_convexHull (fun _ hf ↦ abs_hiddenSymClass_le_one d L hf (hS i)) hu)
  have hbdd_L : ∃ C, ∀ f ∈ hiddenSymClass d L, ∀ i : Fin n, |f (S i)| ≤ C :=
    ⟨1, fun _ hf i ↦ abs_hiddenSymClass_le_one d L hf (hS i)⟩
  calc ProbabilityTheory.absEmpiricalRademacherComplexity (nnEvalSet d W L K) S
      ≤ ProbabilityTheory.absEmpiricalRademacherComplexity
          ((K • ·) '' convexHull ℝ (hiddenSymClass d L)) S :=
        ProbabilityTheory.absEmpiricalRademacherComplexity_mono
          (nnEvalSet_subset_smul_convexHull hK) hbdd_smul
    _ = |K| * ProbabilityTheory.absEmpiricalRademacherComplexity
          (convexHull ℝ (hiddenSymClass d L)) S :=
        ProbabilityTheory.absEmpiricalRademacherComplexity_smul K _ S
    _ = K * ProbabilityTheory.absEmpiricalRademacherComplexity (hiddenSymClass d L) S := by
        rw [abs_of_nonneg hK,
          ProbabilityTheory.absEmpiricalRademacherComplexity_convexHull hbdd_L]
    _ ≤ K * ((2 : ℝ) ^ L * Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (absEmpiricalRademacherComplexity_hiddenSymClass_le hn L hS) hK
    _ = (2 : ℝ) ^ L * K * Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ)) := by ring

/-- Empirical Rademacher complexity bound for the clamped squared-loss class on $[0, 1]^d$. -/
theorem empiricalRademacherComplexity_clampedSqLossSet_le {d W L n : ℕ} (hn : 0 < n) {B K : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (Φ : (Fin d → ℝ) → ℝ) {S : Fin n → (Fin d → ℝ)}
    (hS : ∀ i, S i ∈ unitCube d) :
    ProbabilityTheory.empiricalRademacherComplexity (clampedSqLossSet d B Φ W L K) S ≤
      4 * B * (2 : ℝ) ^ L * K * Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ)) := by
  let ℱ₀ := nnEvalSet d W L K
  let ℱ₁ := (fun f x ↦ clampScalar B (f x)) '' ℱ₀
  let ℱ₂ := (· + fun x ↦ -clampScalar B (Φ x)) '' ℱ₁
  let φ_sq (u : ℝ) : ℝ := (clampScalar (2 * B) u) ^ 2
  have himg_eq : (fun u x ↦ φ_sq (u x)) '' ℱ₂ = clampedSqLossSet d B Φ W L K := by
    ext g; simp only [ℱ₂, ℱ₁, ℱ₀, φ_sq, clampedSqLossSet_def, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
      refine ⟨f, hf, funext fun x ↦ ?_⟩
      have h2B : |clampScalar B (f x) + -clampScalar B (Φ x)| ≤ 2 * B :=
        (abs_add_le _ _).trans (by
          rw [abs_neg]; linarith [abs_clampScalar_le hB (f x), abs_clampScalar_le hB (Φ x)])
      simp only [Pi.add_apply, clampScalar_eq_self h2B, sub_eq_add_neg]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, funext fun x ↦ ?_⟩
      have h2B : |clampScalar B (f x) + -clampScalar B (Φ x)| ≤ 2 * B :=
        (abs_add_le _ _).trans (by
          rw [abs_neg]; linarith [abs_clampScalar_le hB (f x), abs_clampScalar_le hB (Φ x)])
      simp only [Pi.add_apply, clampScalar_eq_self h2B, sub_eq_add_neg]
  have hbdd₀ : ∃ C, ∀ f ∈ ℱ₀, ∀ i : Fin n, |f (S i)| ≤ C := by
    refine ⟨K, ?_⟩
    rintro _ ⟨Ψ, hΨ, rfl⟩ i; rw [inNNClass_def] at hΨ
    exact (Ψ.abs_eval_le_weightNormProd_of_abs_le_one
      (fun r ↦ abs_le_one_of_mem_unitCube (hS i) r) 0).trans hΨ.2
  have hbdd₁ : ∃ C, ∀ h ∈ ℱ₁, ∀ i : Fin n, |h (S i)| ≤ C :=
    ⟨B, by rintro _ ⟨f, -, rfl⟩ i; exact abs_clampScalar_le hB (f (S i))⟩
  have hbdd₂ : ∃ C, ∀ u ∈ ℱ₂, ∀ i : Fin n, |u (S i)| ≤ C := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨_, ⟨f, -, rfl⟩, rfl⟩ i
    exact (abs_add_le _ _).trans (by
      rw [abs_neg]; linarith [abs_clampScalar_le hB (f (S i)), abs_clampScalar_le hB (Φ (S i))])
  have hφ_lip : ∀ a b : ℝ, |φ_sq a - φ_sq b| ≤ (4 * B) * |a - b| := fun a b ↦ by
    dsimp only [φ_sq]
    have hfact : (clampScalar (2 * B) a) ^ 2 - (clampScalar (2 * B) b) ^ 2 =
        (clampScalar (2 * B) a + clampScalar (2 * B) b) *
          (clampScalar (2 * B) a - clampScalar (2 * B) b) := by ring
    have hsum : |clampScalar (2 * B) a + clampScalar (2 * B) b| ≤ 4 * B :=
      (abs_add_le _ _).trans (by
        linarith [abs_clampScalar_le (by positivity : 0 ≤ 2 * B) a,
          abs_clampScalar_le (by positivity : 0 ≤ 2 * B) b])
    rw [hfact, abs_mul]
    exact mul_le_mul hsum (abs_clampScalar_sub_clampScalar_le (2 * B) a b)
      (abs_nonneg _) (by positivity)
  rw [← himg_eq]
  have hstep1 := ProbabilityTheory.empiricalRademacherComplexity_comp_lipschitz_le
    (x := S) hbdd₀ zero_le_one (clampScalar B)
    (fun a b ↦ by rw [one_mul]; exact abs_clampScalar_sub_clampScalar_le B a b)
  have hstep2 := ProbabilityTheory.empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
    (x := S) hbdd₀
  calc ProbabilityTheory.empiricalRademacherComplexity ((fun u x ↦ φ_sq (u x)) '' ℱ₂) S
      ≤ (4 * B) * ProbabilityTheory.empiricalRademacherComplexity ℱ₂ S :=
        ProbabilityTheory.empiricalRademacherComplexity_comp_lipschitz_le hbdd₂
          (by positivity) φ_sq hφ_lip
    _ = (4 * B) * ProbabilityTheory.empiricalRademacherComplexity ℱ₁ S := by
        rw [ProbabilityTheory.empiricalRademacherComplexity_translate hbdd₁]
    _ ≤ (4 * B) * (1 * ProbabilityTheory.empiricalRademacherComplexity ℱ₀ S) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ ≤ (4 * B) * ProbabilityTheory.absEmpiricalRademacherComplexity ℱ₀ S := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ ≤ (4 * B) * ((2 : ℝ) ^ L * K *
          Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (absEmpiricalRademacherComplexity_nnEvalSet_le hn hK hS)
          (by positivity)
    _ = 4 * B * (2 : ℝ) ^ L * K *
          Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ)) := by ring

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d = Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [mem_unitCube_iff, Pi.le_def, forall_and]
  rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem ae_mem_unitCube {d : ℕ} {ρ : Measure (Fin d → ℝ)} (hρ : ρ (unitCube d)ᶜ = 0) :
    ∀ᵐ x ∂ρ, x ∈ unitCube d := ae_iff.mpr hρ

theorem ae_mem_unitCube_pi {d n : ℕ} {ρ : Measure (Fin d → ℝ)} [IsProbabilityMeasure ρ]
    (hρ : ρ (unitCube d)ᶜ = 0) :
    ∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ), ∀ i : Fin n, S i ∈ unitCube d := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ρ) i
  have hnull : (Measure.pi fun _ : Fin n ↦ ρ) ((Function.eval i) ⁻¹' (unitCube d)ᶜ) = 0 := by
    rw [← hmp.map_eq] at hρ
    rwa [Measure.map_apply (measurable_pi_apply i) (measurableSet_unitCube d).compl] at hρ
  exact ae_iff.mpr hnull

theorem measurable_and_bdd_clampedSqLossSet {d W L : ℕ} {B K : ℝ} (hB : 0 ≤ B)
    {Φ : (Fin d → ℝ) → ℝ} (hΦ : Measurable Φ) :
    (∀ g ∈ clampedSqLossSet d B Φ W L K, Measurable g) ∧
      ∀ g ∈ clampedSqLossSet d B Φ W L K, ∀ z : Fin d → ℝ, |g z| ≤ 4 * B ^ 2 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨Ψ, -, rfl⟩, rfl⟩
    have hm1 : Measurable (fun x : Fin d → ℝ ↦
        clampScalar B (Ψ.eval x 0) - clampScalar B (Φ x)) :=
      ((lipschitzWith_clampScalar B).continuous.measurable.comp
        ((continuous_apply 0).measurable.comp Ψ.continuous_eval.measurable)).sub
        ((lipschitzWith_clampScalar B).continuous.measurable.comp hΦ)
    exact (continuous_pow 2).measurable.comp hm1
  · rintro _ ⟨f, -, rfl⟩ z
    have hdiff : |clampScalar B (f z) - clampScalar B (Φ z)| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [abs_clampScalar_le hB (f z), abs_clampScalar_le hB (Φ z)])
    change |(clampScalar B (f z) - clampScalar B (Φ z)) ^ 2| ≤ 4 * B ^ 2
    rw [abs_of_nonneg (sq_nonneg _), show (4 * B ^ 2 : ℝ) = (2 * B) ^ 2 by ring, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2

theorem integrable_empiricalSupExcess_neg_clampedSqLossSet {d W L n : ℕ} (hn : 0 < n)
    {B K : ℝ} (hB : 0 ≤ B) {Φ : (Fin d → ℝ) → ℝ} (hΦ : Measurable Φ)
    (ρ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ρ] :
    Integrable (ProbabilityTheory.empiricalSupExcess ρ
        ((-·) '' clampedSqLossSet d B Φ W L K))
      (Measure.pi fun _ : Fin n ↦ ρ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨hmG, hbdG⟩ := measurable_and_bdd_clampedSqLossSet (W := W) (L := L) (K := K) hB hΦ
  have hmH : ∀ h ∈ (-·) '' clampedSqLossSet d B Φ W L K, Measurable h := by
    rintro _ ⟨g, hg, rfl⟩; exact (hmG g hg).neg
  have hbdH : ∀ h ∈ (-·) '' clampedSqLossSet d B Φ W L K, ∀ z, |h z| ≤ 4 * B ^ 2 := by
    rintro _ ⟨g, hg, rfl⟩ z; exact (abs_neg _).trans_le (hbdG g hg z)
  obtain ⟨ℋ₀, hsub, hcnt, hlim⟩ :=
    ProbabilityTheory.HasCountablePointwiseDense.neg
      (hasCountablePointwiseDense_clampedSqLossSet d B Φ W L K)
  have hint₀ := ProbabilityTheory.integrable_empiricalSupExcess_of_bdd (κ := Fin n) ρ hcnt
    (fun h hh ↦ hmH h (hsub hh)) (by positivity) (fun h hh ↦ hbdH h (hsub hh))
  exact hint₀.congr (ae_of_all _ fun S ↦
    (ProbabilityTheory.empiricalSupExcess_eq_of_pointwiseDense ρ hsub hmH hbdH hlim S).symm)

/-- Symmetrization inequality for the expected supremum excess of the negated clamped squared-loss
class on any probability distribution $\rho$ supported on $[0, 1]^d$. -/
theorem integral_empiricalSupExcess_neg_clampedSqLossSet_le {d W L n : ℕ} (hn : 0 < n) {B K : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) {Φ : (Fin d → ℝ) → ℝ} (hΦ : Measurable Φ)
    {ρ : Measure (Fin d → ℝ)} [IsProbabilityMeasure ρ] (hρ : ρ (unitCube d)ᶜ = 0) :
    (∫ S, ProbabilityTheory.empiricalSupExcess ρ ((-·) '' clampedSqLossSet d B Φ W L K) S
        ∂Measure.pi (fun _ : Fin n ↦ ρ)) ≤
      8 * B * (2 : ℝ) ^ L * K * Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let μn := Measure.pi (fun _ : Fin n ↦ ρ)
  let 𝒢 := clampedSqLossSet d B Φ W L K
  let ℋ := (-·) '' 𝒢
  obtain ⟨hmG, hbdG⟩ := measurable_and_bdd_clampedSqLossSet (W := W) (L := L) (K := K) hB hΦ
  have hmH : ∀ h ∈ ℋ, Measurable h := by rintro _ ⟨g, hg, rfl⟩; exact (hmG g hg).neg
  have hbdH : ∀ h ∈ ℋ, ∀ z, |h z| ≤ 4 * B ^ 2 := by
    rintro _ ⟨g, hg, rfl⟩ z; exact (abs_neg _).trans_le (hbdG g hg z)
  obtain ⟨𝒢₀, hsubG, hcntG, hlimG⟩ := hasCountablePointwiseDense_clampedSqLossSet d B Φ W L K
  obtain ⟨ℋ₀, hsubH, hcntH, hlimH⟩ :=
    ProbabilityTheory.HasCountablePointwiseDense.neg ⟨𝒢₀, hsubG, hcntG, hlimG⟩
  have heq_sup : ∀ S : Fin n → (Fin d → ℝ),
      ProbabilityTheory.empiricalSupExcess ρ ℋ S =
        ProbabilityTheory.empiricalSupExcess ρ ℋ₀ S :=
    ProbabilityTheory.empiricalSupExcess_eq_of_pointwiseDense ρ hsubH hmH hbdH hlimH
  have hsym := ProbabilityTheory.integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) ρ
    hcntH (fun h hh ↦ hmH h (hsubH hh)) (by positivity) (fun h hh ↦ hbdH h (hsubH hh))
  have heq_prad := ProbabilityTheory.populationRademacherComplexity_eq_of_pointwiseDense ρ
    (Fin n) hsubH hbdH hlimH
  have heq_erad : ∀ S : Fin n → (Fin d → ℝ),
      ProbabilityTheory.empiricalRademacherComplexity 𝒢 S =
        ProbabilityTheory.empiricalRademacherComplexity 𝒢₀ S :=
    ProbabilityTheory.empiricalRademacherComplexity_eq_of_pointwiseDense hsubG hbdG hlimG
  have hint_erad₀ := ProbabilityTheory.integrable_empiricalRademacherComplexity_of_bdd
    (κ := Fin n) ρ hcntG (fun g hg ↦ hmG g (hsubG hg)) (by positivity)
    (fun g hg ↦ hbdG g (hsubG hg))
  set R_bound : ℝ :=
    4 * B * (2 : ℝ) ^ L * K * Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ))
  have hprad_le : ProbabilityTheory.populationRademacherComplexity (Fin n) ρ ℋ ≤ R_bound := by
    rw [ProbabilityTheory.populationRademacherComplexity_def]
    have hneg_eq : ∀ S : Fin n → Fin d → ℝ,
        ProbabilityTheory.empiricalRademacherComplexity ℋ S =
          ProbabilityTheory.empiricalRademacherComplexity 𝒢 S := fun S ↦
      ProbabilityTheory.empiricalRademacherComplexity_neg 𝒢 S
    simp_rw [hneg_eq]
    calc (∫ S, ProbabilityTheory.empiricalRademacherComplexity 𝒢 S ∂μn)
        = ∫ S, ProbabilityTheory.empiricalRademacherComplexity 𝒢₀ S ∂μn :=
          integral_congr_ae (ae_of_all μn fun S ↦ heq_erad S)
      _ ≤ ∫ _S, R_bound ∂μn := by
          refine integral_mono_ae hint_erad₀ (integrable_const R_bound) ?_
          filter_upwards [ae_mem_unitCube_pi hρ] with S hS
          rw [← heq_erad S]
          exact empiricalRademacherComplexity_clampedSqLossSet_le hn hB hK Φ hS
      _ = R_bound := by simp [μn]
  calc (∫ S, ProbabilityTheory.empiricalSupExcess ρ ℋ S ∂μn)
      = ∫ S, ProbabilityTheory.empiricalSupExcess ρ ℋ₀ S ∂μn := by simp_rw [heq_sup]
    _ ≤ 2 * ProbabilityTheory.populationRademacherComplexity (Fin n) ρ ℋ₀ := hsym
    _ = 2 * ProbabilityTheory.populationRademacherComplexity (Fin n) ρ ℋ := by rw [← heq_prad]
    _ ≤ 2 * R_bound := mul_le_mul_of_nonneg_left hprad_le zero_le_two
    _ = 8 * B * (2 : ℝ) ^ L * K *
          Real.sqrt (2 * Real.log (4 * ((d : ℝ) + 1)) / (n : ℝ)) := by dsimp [R_bound]; ring

end Papers.arxiv_2602_13169
