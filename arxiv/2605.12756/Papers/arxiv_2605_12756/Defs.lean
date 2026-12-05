module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Circulant

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Foundations for Layer-Peeled Next-Token Optimization and Symmetry Transfer

Core definitions and foundational algebraic and analytic APIs for the constrained
layer-peeled next-token prediction optimization problem:
$$\min_{W, H} \sum_{j=1}^n \mathcal{L}\bigl(\sigma((WH)_{:,j}), Y_{:,j}\bigr)
  \quad\mathrm{s.t.}\quad \|W\|_F^2 \le E_W,\; \|H\|_F^2 \le E_H.$$

## Main declarations

- **Distributions, cross-entropy, and softmax**: `IsNonuniformDist`,
  `two_le_of_isNonuniformDist`, `ne_const_inv_of_isNonuniformDist`, `crossEntropyLoss`,
  `crossEntropyLoss_softmax_eq`, `entropy_le_crossEntropyLoss_softmax`,
  `crossEntropyLoss_softmax_eq_entropy_iff`, `crossEntropyLoss_softmax_add_const`,
  `crossEntropyLoss_softmax_comp_equiv`, `softmaxCols`, `softmaxCols_eq_iff`,
  `softmaxCols_pos`.
- **Objective, feasibility, and active constraints**: `frobenius_norm_sq_eq_sum_sq`,
  `layerPeeledObj`, `continuous_layerPeeledObj`, `IsFeasiblePair`, `isCompact_feasiblePairs`,
  `IsGlobalMinimizer`, `exists_isGlobalMinimizer`, `HasActiveConstraints`, `IsNonRealizable`.
- **Cyclic shifts and circulant matrices**: `shiftPermMatrix`, `shiftPermMatrix_mulVec`,
  `shiftPermMatrix_transpose_mul_self`, `shiftPermMatrix_mul_transpose_self`,
  `shiftPermMatrix_pow_mulVec`, `IsCirculantMatrix`,
  `isCirculantMatrix_iff_shiftPermMatrix_pow_col`,
  `isCirculantMatrix_iff_conj_shiftPermMatrix`, `circulantTargetMatrix`.
- **Witnesses**: `isNonuniformDist_fin3_witness`, `isNonuniformDist_fin2_witnesses`,
  `isCirculantMatrix_witnesses`.

## Source correspondence

From `main.tex`:
- `\label{eq:intro}`, `\label{eq:obj_function_constrained}`: `crossEntropyLoss`, `softmaxCols`,
  `layerPeeledObj`, `IsFeasiblePair`, `IsGlobalMinimizer`.
- `\label{ass:active_constraint}`: `HasActiveConstraints`.
- `\label{eq:cyclic}`, Circulant Matrix Def.: `shiftPermMatrix`, `IsCirculantMatrix`,
  `circulantTargetMatrix`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped Matrix InnerProductSpace Fin.NatCast

/-! ### 1. Nonuniform distributions, cross-entropy, and columnwise softmax -/

section DistributionsAndSoftmax
variable {m : ℕ}

/-- A vector `y : Fin m → ℝ` is a nonuniform probability distribution if it is a simplex weight
on `Finset.univ` with at least two distinct entries. -/
def IsNonuniformDist (y : Fin m → ℝ) : Prop :=
  Finset.univ.IsSimplexWeightOn y ∧ ∃ i j : Fin m, y i ≠ y j
lemma isNonuniformDist_def (y : Fin m → ℝ) :
    IsNonuniformDist y = (Finset.univ.IsSimplexWeightOn y ∧ ∃ i j : Fin m, y i ≠ y j) := rfl
@[simp, grind =] lemma isNonuniformDist_iff {y : Fin m → ℝ} :
    IsNonuniformDist y ↔ Finset.univ.IsSimplexWeightOn y ∧ ∃ i j : Fin m, y i ≠ y j := Iff.rfl

/-- Any nonuniform distribution on `Fin m` requires `2 ≤ m`. -/
theorem two_le_of_isNonuniformDist {y : Fin m → ℝ} (hy : IsNonuniformDist y) : 2 ≤ m := by
  obtain ⟨i, j, hij⟩ := hy.2
  have hlt : 1 < m := by
    simpa only [Fintype.card_fin] using
      Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i, j, fun h ↦ hij (congrArg y h)⟩⟩
  exact hlt

/-- A nonuniform distribution is never equal to the uniform vector `fun _ ↦ (m : ℝ)⁻¹`. -/
theorem ne_const_inv_of_isNonuniformDist {y : Fin m → ℝ} (hy : IsNonuniformDist y) :
    y ≠ fun _ ↦ (m : ℝ)⁻¹ := by
  intro h; obtain ⟨i, j, hij⟩ := hy.2; exact hij (by simp [h])

/-- Cross-entropy loss $\mathcal{L}(\boldsymbol{q}, \boldsymbol{p}) =
-\sum_{i=1}^m p_i \log q_i$ between prediction `q` and target `p`. -/
noncomputable def crossEntropyLoss (q p : Fin m → ℝ) : ℝ := -∑ i : Fin m, p i * Real.log (q i)
lemma crossEntropyLoss_def (q p : Fin m → ℝ) :
    crossEntropyLoss q p = -∑ i : Fin m, p i * Real.log (q i) := rfl

/-- Evaluation of `crossEntropyLoss` at a softmax prediction on a nonempty vocabulary `Fin m`. -/
theorem crossEntropyLoss_softmax_eq_sum_mul_logSumExp [NeZero m] (z p : Fin m → ℝ) :
    crossEntropyLoss (Finset.univ.softmax z) p =
      (∑ i : Fin m, p i) * Finset.univ.logSumExp z - ∑ i : Fin m, p i * z i := by
  rw [crossEntropyLoss_def]
  have hterm (i : Fin m) :
      p i * Real.log (Finset.univ.softmax z i) = p i * z i - p i * Finset.univ.logSumExp z := by
    rw [Finset.log_softmax Finset.univ_nonempty z i, mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

/-- For any simplex weight `p` on `Fin m`, `crossEntropyLoss (Finset.univ.softmax z) p` equals
`Finset.univ.logSumExp z - ∑ i, p i * z i`. -/
theorem crossEntropyLoss_softmax_eq {z p : Fin m → ℝ} (hp : Finset.univ.IsSimplexWeightOn p) :
    crossEntropyLoss (Finset.univ.softmax z) p =
      Finset.univ.logSumExp z - ∑ i : Fin m, p i * z i := by
  obtain ⟨i, _⟩ := hp.nonempty
  have : NeZero m := ⟨(Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0).ne'⟩
  rw [crossEntropyLoss_softmax_eq_sum_mul_logSumExp, hp.2, one_mul]

/-- Gibbs' inequality: Shannon entropy bounds `crossEntropyLoss (Finset.univ.softmax z) p` below. -/
theorem entropy_le_crossEntropyLoss_softmax {p : Fin m → ℝ}
    (hp : Finset.univ.IsSimplexWeightOn p) (z : Fin m → ℝ) :
    -∑ i : Fin m, p i * Real.log (p i) ≤ crossEntropyLoss (Finset.univ.softmax z) p := by
  rw [crossEntropyLoss_softmax_eq hp]; linarith [Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp z]

/-- Equality in Gibbs' inequality holds iff `p = Finset.univ.softmax z`. -/
theorem crossEntropyLoss_softmax_eq_entropy_iff {p : Fin m → ℝ}
    (hp : Finset.univ.IsSimplexWeightOn p) (z : Fin m → ℝ) :
    crossEntropyLoss (Finset.univ.softmax z) p = -∑ i : Fin m, p i * Real.log (p i) ↔
      p = Finset.univ.softmax z := by
  rw [crossEntropyLoss_softmax_eq hp]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · exact (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp z).mp (by linarith) i
      (Finset.mem_univ i)
  · have := (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp z).mpr fun i _ ↦ congrFun h i
    linarith

/-- Adding a constant `c` to every logit entry leaves `crossEntropyLoss (softmax z) p` fixed. -/
theorem crossEntropyLoss_softmax_add_const (z p : Fin m → ℝ) (c : ℝ) :
    crossEntropyLoss (Finset.univ.softmax (fun i ↦ z i + c)) p =
      crossEntropyLoss (Finset.univ.softmax z) p := by rw [Finset.softmax_add_const]

/-- Cross-entropy loss is invariant under simultaneous coordinate permutation. -/
theorem crossEntropyLoss_comp_equiv (e : Fin m ≃ Fin m) (q p : Fin m → ℝ) :
    crossEntropyLoss (q ∘ e) (p ∘ e) = crossEntropyLoss q p := by
  simp only [crossEntropyLoss_def, Function.comp_apply]
  congr 1; exact e.sum_comp fun i ↦ p i * Real.log (q i)

/-- `Finset.univ.softmax` is equivariant under coordinate permutation `e : Fin m ≃ Fin m`. -/
theorem softmax_comp_equiv (e : Fin m ≃ Fin m) (z : Fin m → ℝ) :
    Finset.univ.softmax (z ∘ e) = Finset.univ.softmax z ∘ e := by
  ext i; simp only [Finset.softmax_apply, Function.comp_apply]
  congr 1; exact e.sum_comp fun j ↦ Real.exp (z j)

/-- Cross-entropy loss composed with softmax is invariant under coordinate permutation. -/
theorem crossEntropyLoss_softmax_comp_equiv (e : Fin m ≃ Fin m) (z p : Fin m → ℝ) :
    crossEntropyLoss (Finset.univ.softmax (z ∘ e)) (p ∘ e) =
      crossEntropyLoss (Finset.univ.softmax z) p := by
  rw [softmax_comp_equiv, crossEntropyLoss_comp_equiv]

/-- Columnwise softmax $\boldsymbol{\sigma}(Z)$ of a matrix `Z : Matrix α β ℝ`. -/
noncomputable def softmaxCols {α β : Type*} [Fintype α] (Z : Matrix α β ℝ) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ Finset.univ.softmax (fun k ↦ Z k j) i
lemma softmaxCols_def {α β : Type*} [Fintype α] (Z : Matrix α β ℝ) :
    softmaxCols Z = Matrix.of fun i j ↦ Finset.univ.softmax (fun k ↦ Z k j) i := rfl
@[simp, grind =] lemma softmaxCols_apply {α β : Type*} [Fintype α] (Z : Matrix α β ℝ)
    (i : α) (j : β) : softmaxCols Z i j = Finset.univ.softmax (fun k ↦ Z k j) i := rfl

/-- When `α` is nonempty, every entry of `softmaxCols Z` is strictly positive. -/
theorem softmaxCols_pos {α β : Type*} [Fintype α] [Nonempty α] (Z : Matrix α β ℝ)
    (i : α) (j : β) : 0 < softmaxCols Z i j :=
  Finset.univ.softmax_pos Finset.univ_nonempty (fun k ↦ Z k j) i

theorem sum_softmaxCols {α β : Type*} [Fintype α] [Nonempty α] (Z : Matrix α β ℝ)
    (j : β) : ∑ i : α, softmaxCols Z i j = 1 :=
  Finset.sum_softmax Finset.univ_nonempty (fun k ↦ Z k j)

/-- Two logit vectors have the same `Finset.univ.softmax` iff they differ by a constant. -/
theorem softmax_eq_softmax_iff {α : Type*} [Fintype α] {z₁ z₂ : α → ℝ} :
    Finset.univ.softmax z₁ = Finset.univ.softmax z₂ ↔ ∃ c : ℝ, ∀ i : α, z₁ i = z₂ i + c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rcases isEmpty_or_nonempty α with hm | hm
    · exact ⟨0, fun i ↦ (IsEmpty.false i).elim⟩
    · refine ⟨Finset.univ.logSumExp z₁ - Finset.univ.logSumExp z₂, fun i ↦ ?_⟩
      have hlog := congrArg Real.log (congrFun h i)
      rw [Finset.log_softmax Finset.univ_nonempty z₁ i,
        Finset.log_softmax Finset.univ_nonempty z₂ i] at hlog; linarith
  · have hz : z₁ = fun i ↦ z₂ i + c := funext hc; rw [hz, Finset.softmax_add_const]

/-- Two matrices have the same columnwise softmax iff their columns differ by columnwise
constant shifts. -/
theorem softmaxCols_eq_iff {α β : Type*} [Fintype α] {Z₁ Z₂ : Matrix α β ℝ} :
    softmaxCols Z₁ = softmaxCols Z₂ ↔ ∀ j : β, ∃ c : ℝ, ∀ i : α, Z₁ i j = Z₂ i j + c :=
  ⟨fun h j ↦ softmax_eq_softmax_iff.mp (funext fun i ↦ congrFun (congrFun h i) j),
    fun h ↦ Matrix.ext fun i j ↦ congrFun (softmax_eq_softmax_iff.mpr (h j)) i⟩

/-- Continuity of `z ↦ crossEntropyLoss (Finset.univ.softmax z) p` on `Fin m → ℝ`. -/
theorem continuous_crossEntropyLoss_softmax (p : Fin m → ℝ) :
    Continuous (fun z : Fin m → ℝ ↦ crossEntropyLoss (Finset.univ.softmax z) p) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [crossEntropyLoss_def, continuous_const]
  · have : NeZero m := ⟨hm.ne'⟩
    simp_rw [crossEntropyLoss_softmax_eq_sum_mul_logSumExp]
    have hlse : Continuous (fun z : Fin m → ℝ ↦ Finset.univ.logSumExp z) := by
      have hdef : (fun z : Fin m → ℝ ↦ Finset.univ.logSumExp z) =
          fun z ↦ Real.log (∑ j : Fin m, Real.exp (z j)) :=
        funext fun z ↦ Finset.logSumExp_def Finset.univ z
      rw [hdef]
      exact (continuous_finsetSum Finset.univ fun j _ ↦
        Real.continuous_exp.comp (continuous_apply j)).log
        fun z ↦ (Finset.sum_exp_pos Finset.univ_nonempty z).ne'
    exact (continuous_const.mul hlse).sub
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))

end DistributionsAndSoftmax

/-! ### 2. Layer-peeled objective, feasibility, global minimizers, and active constraints -/

section Optimization

section FrobeniusDefs
open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm of a real matrix as the double sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    ‖A‖ ^ 2 = ∑ i : α, ∑ j : β, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Feasibility predicate: `‖W‖ ^ 2 ≤ E_W` and `‖H‖ ^ 2 ≤ E_H` in the Frobenius norm. -/
def IsFeasiblePair {m d n : ℕ} (E_W E_H : ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ‖W‖ ^ 2 ≤ E_W ∧ ‖H‖ ^ 2 ≤ E_H
lemma isFeasiblePair_def {m d n : ℕ} (E_W E_H : ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) :
    IsFeasiblePair E_W E_H W H = (‖W‖ ^ 2 ≤ E_W ∧ ‖H‖ ^ 2 ≤ E_H) := rfl
@[simp, grind =] lemma isFeasiblePair_iff {m d n : ℕ} {E_W E_H : ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ} :
    IsFeasiblePair E_W E_H W H ↔ ‖W‖ ^ 2 ≤ E_W ∧ ‖H‖ ^ 2 ≤ E_H := Iff.rfl

private theorem isFeasiblePair_iff_sum_sq {m d n : ℕ} {E_W E_H : ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ} :
    IsFeasiblePair E_W E_H W H ↔
      (∑ i : Fin m, ∑ j : Fin d, W i j ^ 2 ≤ E_W) ∧
        (∑ i : Fin d, ∑ j : Fin n, H i j ^ 2 ≤ E_H) := by
  rw [isFeasiblePair_iff, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]

end FrobeniusDefs

section ObjAndMinimizers
variable {m d n : ℕ}

/-- Layer-peeled cross-entropy objective
$\mathcal{J}(W, H; Y) = \sum_{j=1}^n \mathcal{L}(\sigma((WH)_{:,j}), Y_{:,j})$. -/
noncomputable def layerPeeledObj (Y : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin n, crossEntropyLoss (fun i ↦ softmaxCols (W * H) i j) (fun i ↦ Y i j)
lemma layerPeeledObj_def (Y : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ) :
    layerPeeledObj Y W H =
      ∑ j : Fin n, crossEntropyLoss (fun i ↦ softmaxCols (W * H) i j) (fun i ↦ Y i j) := rfl

/-- `layerPeeledObj Y W H` depends on `(W, H)` only through `W * H`. -/
theorem layerPeeledObj_eq_of_mul_eq {d₂ : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    {W₁ : Matrix (Fin m) (Fin d) ℝ} {H₁ : Matrix (Fin d) (Fin n) ℝ}
    {W₂ : Matrix (Fin m) (Fin d₂) ℝ} {H₂ : Matrix (Fin d₂) (Fin n) ℝ}
    (h : W₁ * H₁ = W₂ * H₂) : layerPeeledObj Y W₁ H₁ = layerPeeledObj Y W₂ H₂ := by
  simp only [layerPeeledObj_def, h]

/-- When every column of `Y` is a simplex weight, `layerPeeledObj Y W H` expands via
`Finset.logSumExp`. -/
theorem layerPeeledObj_eq_sum_logSumExp {Y : Matrix (Fin m) (Fin n) ℝ}
    (hY : ∀ j : Fin n, Finset.univ.IsSimplexWeightOn (fun i ↦ Y i j))
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ) :
    layerPeeledObj Y W H =
      ∑ j : Fin n,
        (Finset.univ.logSumExp (fun i ↦ (W * H) i j) - ∑ i : Fin m, Y i j * (W * H) i j) :=
  Finset.sum_congr rfl fun j _ ↦ crossEntropyLoss_softmax_eq (hY j)

/-- The layer-peeled objective `(W, H) ↦ layerPeeledObj Y W H` is continuous. -/
theorem continuous_layerPeeledObj (Y : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ ↦
      layerPeeledObj Y p.1 p.2) := by
  simp only [layerPeeledObj_def, softmaxCols_apply]
  have hmul : Continuous (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ ↦
      p.1 * p.2) := continuous_fst.matrix_mul continuous_snd
  refine continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_crossEntropyLoss_softmax (fun i ↦ Y i j)).comp
      (continuous_pi fun i ↦ hmul.matrix_elem i j)

private theorem isCompact_pi_sum_sq_le (r c : ℕ) (E : ℝ) :
    IsCompact {A : Fin r → Fin c → ℝ | ∑ i : Fin r, ∑ j : Fin c, A i j ^ 2 ≤ E} := by
  by_cases hE : 0 ≤ E
  · have hcl : IsClosed {A : Fin r → Fin c → ℝ | ∑ i : Fin r, ∑ j : Fin c, A i j ^ 2 ≤ E} :=
      isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).comp (continuous_apply i)).pow 2) continuous_const
    have hbox : IsCompact
        (Set.univ.pi fun _ : Fin r ↦ Set.univ.pi fun _ : Fin c ↦ Set.Icc (-√E) (√E)) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset hcl fun A hA i _ j _ ↦ abs_le.mp
      ((Real.sqrt_sq_eq_abs (A i j)) ▸ Real.sqrt_le_sqrt ?_)
    exact ((Finset.single_le_sum (fun b _ ↦ sq_nonneg (A i b)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b))
        (Finset.mem_univ i))).trans hA
  · have hset : {A : Fin r → Fin c → ℝ | ∑ i : Fin r, ∑ j : Fin c, A i j ^ 2 ≤ E} = ∅ := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (lt_of_not_ge hE)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact hset ▸ isCompact_empty

/-- The set of feasible factor pairs `(W, H)` is compact. -/
theorem isCompact_feasiblePairs (m d n : ℕ) (E_W E_H : ℝ) :
    IsCompact {p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ |
      IsFeasiblePair E_W E_H p.1 p.2} := by
  have himg : {p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ |
      IsFeasiblePair E_W E_H p.1 p.2} =
      (fun q : (Fin m → Fin d → ℝ) × (Fin d → Fin n → ℝ) ↦ (Matrix.of q.1, Matrix.of q.2)) ''
        ({W | ∑ i : Fin m, ∑ j : Fin d, W i j ^ 2 ≤ E_W} ×ˢ
          {H | ∑ i : Fin d, ∑ j : Fin n, H i j ^ 2 ≤ E_H}) := by
    ext ⟨W, H⟩
    simp only [Set.mem_ofPred_eq, isFeasiblePair_iff_sum_sq, Set.mem_image, Prod.exists,
      Set.mem_prod]
    exact ⟨fun h ↦ ⟨W, H, h, rfl⟩, fun ⟨W', H', h, heq⟩ ↦ by cases heq; exact h⟩
  rw [himg]
  exact ((isCompact_pi_sum_sq_le m d E_W).prod (isCompact_pi_sum_sq_le d n E_H)).image
    ((continuous_fst.matrixOf).prodMk (continuous_snd.matrixOf))

/-- Global minimizer of the layer-peeled objective for target `Y` under budgets `(E_W, E_H)`. -/
def IsGlobalMinimizer (Y : Matrix (Fin m) (Fin n) ℝ) (E_W E_H : ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  IsFeasiblePair E_W E_H W H ∧
    ∀ (W' : Matrix (Fin m) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin n) ℝ),
      IsFeasiblePair E_W E_H W' H' → layerPeeledObj Y W H ≤ layerPeeledObj Y W' H'
lemma isGlobalMinimizer_def (Y : Matrix (Fin m) (Fin n) ℝ) (E_W E_H : ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ) :
    IsGlobalMinimizer Y E_W E_H W H = (IsFeasiblePair E_W E_H W H ∧
      ∀ (W' : Matrix (Fin m) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin n) ℝ),
        IsFeasiblePair E_W E_H W' H' → layerPeeledObj Y W H ≤ layerPeeledObj Y W' H') := rfl
@[simp, grind =] lemma isGlobalMinimizer_iff {Y : Matrix (Fin m) (Fin n) ℝ}
    {E_W E_H : ℝ} {W : Matrix (Fin m) (Fin d) ℝ} {H : Matrix (Fin d) (Fin n) ℝ} :
    IsGlobalMinimizer Y E_W E_H W H ↔ IsFeasiblePair E_W E_H W H ∧
      ∀ (W' : Matrix (Fin m) (Fin d) ℝ) (H' : Matrix (Fin d) (Fin n) ℝ),
        IsFeasiblePair E_W E_H W' H' → layerPeeledObj Y W H ≤ layerPeeledObj Y W' H' := Iff.rfl

/-- Whenever `0 ≤ E_W` and `0 ≤ E_H`, the layer-peeled problem admits a global minimizer. -/
theorem exists_isGlobalMinimizer (d : ℕ) (Y : Matrix (Fin m) (Fin n) ℝ)
    {E_W E_H : ℝ} (hW : 0 ≤ E_W) (hH : 0 ≤ E_H) :
    ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
      IsGlobalMinimizer Y E_W E_H W H := by
  let S : Set ((Fin m → Fin d → ℝ) × (Fin d → Fin n → ℝ)) :=
    {W | ∑ i : Fin m, ∑ j : Fin d, W i j ^ 2 ≤ E_W} ×ˢ
      {H | ∑ i : Fin d, ∑ j : Fin n, H i j ^ 2 ≤ E_H}
  let φ : (Fin m → Fin d → ℝ) × (Fin d → Fin n → ℝ) → ℝ :=
    fun p ↦ layerPeeledObj Y (Matrix.of p.1) (Matrix.of p.2)
  have hcomp : IsCompact (φ '' S) :=
    ((isCompact_pi_sum_sq_le m d E_W).prod (isCompact_pi_sum_sq_le d n E_H)).image
      ((continuous_layerPeeledObj Y).comp
        ((continuous_fst.matrixOf).prodMk (continuous_snd.matrixOf)))
  have hne : (φ '' S).Nonempty := ⟨φ (0, 0), ⟨(0, 0), by simp [S, hW, hH], rfl⟩⟩
  obtain ⟨v, ⟨⟨W, H⟩, hfeas, rfl⟩, hleast⟩ := hcomp.exists_isLeast hne
  refine ⟨Matrix.of W, Matrix.of H, isFeasiblePair_iff_sum_sq.mpr hfeas, fun W' H' h' ↦ ?_⟩
  exact hleast ⟨(W', H'), isFeasiblePair_iff_sum_sq.mp h', rfl⟩

end ObjAndMinimizers

section ActiveAndNonRealizable
open scoped Matrix.Norms.Frobenius
variable {m d n : ℕ}

/-- Active-constraint assumption (Assumption 1): `0 < E_W`, `0 < E_H`, and every global
minimizer `(W, H)` saturates `‖W‖ ^ 2 = E_W` and `‖H‖ ^ 2 = E_H`. -/
def HasActiveConstraints (Y : Matrix (Fin m) (Fin n) ℝ) (E_W E_H : ℝ) (d : ℕ) : Prop :=
  0 < E_W ∧ 0 < E_H ∧ ∀ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
    IsGlobalMinimizer Y E_W E_H W H → ‖W‖ ^ 2 = E_W ∧ ‖H‖ ^ 2 = E_H
lemma hasActiveConstraints_def (Y : Matrix (Fin m) (Fin n) ℝ) (E_W E_H : ℝ) (d : ℕ) :
    HasActiveConstraints Y E_W E_H d = (0 < E_W ∧ 0 < E_H ∧
      ∀ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
        IsGlobalMinimizer Y E_W E_H W H → ‖W‖ ^ 2 = E_W ∧ ‖H‖ ^ 2 = E_H) := rfl
@[simp, grind =] lemma hasActiveConstraints_iff {Y : Matrix (Fin m) (Fin n) ℝ}
    {E_W E_H : ℝ} {d : ℕ} :
    HasActiveConstraints Y E_W E_H d ↔ 0 < E_W ∧ 0 < E_H ∧
      ∀ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
        IsGlobalMinimizer Y E_W E_H W H → ‖W‖ ^ 2 = E_W ∧ ‖H‖ ^ 2 = E_H := Iff.rfl

/-- Non-realizability of target matrix `Y` at hidden dimension `d` and budgets `(E_W, E_H)`. -/
def IsNonRealizable (Y : Matrix (Fin m) (Fin n) ℝ) (E_W E_H : ℝ) (d : ℕ) : Prop :=
  ¬ ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
      IsFeasiblePair E_W E_H W H ∧ softmaxCols (W * H) = Y
lemma isNonRealizable_def (Y : Matrix (Fin m) (Fin n) ℝ) (E_W E_H : ℝ) (d : ℕ) :
    IsNonRealizable Y E_W E_H d =
      (¬ ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
        IsFeasiblePair E_W E_H W H ∧ softmaxCols (W * H) = Y) := rfl
@[simp, grind =] lemma isNonRealizable_iff {Y : Matrix (Fin m) (Fin n) ℝ} {E_W E_H : ℝ} {d : ℕ} :
    IsNonRealizable Y E_W E_H d ↔ ¬ ∃ (W : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin d) (Fin n) ℝ),
      IsFeasiblePair E_W E_H W H ∧ softmaxCols (W * H) = Y := Iff.rfl

/-- Any target matrix on a nonempty vocabulary `Fin m` with a nonpositive entry is
non-realizable. -/
theorem isNonRealizable_of_exists_entry_le_zero [NeZero m]
    {Y : Matrix (Fin m) (Fin n) ℝ} (hY : ∃ i j, Y i j ≤ 0) (E_W E_H : ℝ) (d : ℕ) :
    IsNonRealizable Y E_W E_H d := by
  rintro ⟨W, H, _, hsm⟩; obtain ⟨i, j, hij⟩ := hY
  have hpos := softmaxCols_pos (W * H) i j; rw [hsm] at hpos; exact not_lt_of_ge hij hpos

end ActiveAndNonRealizable
end Optimization

/-! ### 3. Cyclic-shift permutation matrix and circulant matrices -/

section Circulant
variable {m : ℕ}

/-- The `m × m` one-step cyclic-shift permutation matrix $\Pi$ with `(i, j)`-entry `1` when
`i - 1 = j` (for `m ≥ 1`) and `0` otherwise. -/
def shiftPermMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i.1 = (j.1 + 1) % m then 1 else 0
lemma shiftPermMatrix_def (m : ℕ) :
    shiftPermMatrix m = Matrix.of fun i j ↦ if i.1 = (j.1 + 1) % m then 1 else 0 := rfl
@[simp, grind =] lemma shiftPermMatrix_apply (m : ℕ) (i j : Fin m) :
    shiftPermMatrix m i j = if i.1 = (j.1 + 1) % m then 1 else 0 := rfl

/-- Entrywise formula for `shiftPermMatrix m` as `if i - 1 = j then 1 else 0` (`[NeZero m]`). -/
theorem shiftPermMatrix_apply_eq_ite_sub [NeZero m] (i j : Fin m) :
    shiftPermMatrix m i j = if i - 1 = j then 1 else 0 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hiff : i.1 = (j.1 + 1) % m ↔ i - 1 = j := by
    have hval : (j + (1 : Fin m)).1 = (j.1 + 1) % m := by
      rcases eq_or_lt_of_le hm with h1 | h1
      · subst h1; simp [Fin.eq_zero j]
      · simp [Fin.val_add, Nat.mod_eq_of_lt h1]
    rw [sub_eq_iff_eq_add, Fin.ext_iff, hval, eq_comm]
  simp only [shiftPermMatrix_apply, hiff]

/-- `shiftPermMatrix m` equals `Matrix.circulant (Pi.single 1 1)` when `[NeZero m]`. -/
theorem shiftPermMatrix_eq_circulant [NeZero m] :
    shiftPermMatrix m = Matrix.circulant (Pi.single (1 : Fin m) (1 : ℝ)) := by
  ext i j
  simp only [shiftPermMatrix_apply_eq_ite_sub, Matrix.circulant_apply, Pi.single_apply,
    sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_comm]

@[simp] theorem shiftPermMatrix_mulVec [NeZero m] (y : Fin m → ℝ) :
    shiftPermMatrix m *ᵥ y = fun i ↦ y (i - 1) := by
  ext i; simp only [Matrix.mulVec, dotProduct, shiftPermMatrix_apply_eq_ite_sub]
  rw [Finset.sum_eq_single (i - 1) (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp

@[simp] theorem shiftPermMatrix_transpose_mulVec [NeZero m] (y : Fin m → ℝ) :
    (shiftPermMatrix m)ᵀ *ᵥ y = fun i ↦ y (i + 1) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    shiftPermMatrix_apply_eq_ite_sub]
  rw [Finset.sum_eq_single (i + 1) (fun j _ hj ↦ by
    have hne : j - 1 ≠ i := fun h ↦ hj (sub_eq_iff_eq_add.mp h)
    simp [hne]) (by simp)]
  simp

@[simp] theorem shiftPermMatrix_transpose_mul_self (m : ℕ) :
    (shiftPermMatrix m)ᵀ * shiftPermMatrix m = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim _ _
  · have : NeZero m := ⟨hm.ne'⟩
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftPermMatrix_apply_eq_ite_sub,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (j + 1) (fun k _ hk ↦ by
      have hne : k - 1 ≠ j := fun h ↦ hk (sub_eq_iff_eq_add.mp h)
      simp [hne]) (by simp)]
    simp [eq_comm]

@[simp] theorem shiftPermMatrix_mul_transpose_self (m : ℕ) :
    shiftPermMatrix m * (shiftPermMatrix m)ᵀ = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Subsingleton.elim _ _
  · have : NeZero m := ⟨hm.ne'⟩
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftPermMatrix_apply_eq_ite_sub,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (i - 1) (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show j - 1 ≠ i - 1 from fun h ↦ hij (sub_left_injective h).symm]

/-- Iterating `shiftPermMatrix m` `k` times shifts a vector by `k` steps modulo `m`. -/
theorem shiftPermMatrix_pow_mulVec [NeZero m] (k : ℕ) (y : Fin m → ℝ) :
    (shiftPermMatrix m ^ k) *ᵥ y = fun i ↦ y (i - Fin.ofNat m k) := by
  induction k with
  | zero => simp [Fin.ofNat_eq_cast]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, shiftPermMatrix_mulVec]
    ext i; congr 1
    have hcast : Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
      rw [Fin.ofNat_eq_cast, Fin.ofNat_eq_cast, Nat.cast_add, Nat.cast_one]
    rw [hcast]; abel

/-- For `j : Fin m`, `(shiftPermMatrix m ^ (j : ℕ)) *ᵥ y = fun i ↦ y (i - j)`. -/
theorem shiftPermMatrix_pow_val_mulVec (j : Fin m) (y : Fin m → ℝ) :
    (shiftPermMatrix m ^ (j : ℕ)) *ᵥ y = fun i ↦ y (i - j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact j.elim0
  · have : NeZero m := ⟨hm.ne'⟩
    rw [shiftPermMatrix_pow_mulVec, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]

@[simp] theorem shiftPermMatrix_pow_card (m : ℕ) : shiftPermMatrix m ^ m = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : NeZero m := ⟨hm.ne'⟩; ext i j
    have h := congrFun (shiftPermMatrix_pow_mulVec m (Pi.single j (1 : ℝ))) i
    simpa [Matrix.mulVec_single, Fin.ofNat_eq_cast, Fin.natCast_self, Matrix.one_apply,
      Pi.single_apply, eq_comm] using h

/-- Orthogonality of powers of `shiftPermMatrix m`. -/
theorem shiftPermMatrix_pow_transpose_mul_self (m k : ℕ) :
    (shiftPermMatrix m ^ k)ᵀ * shiftPermMatrix m ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (shiftPermMatrix m ^ k)ᵀ, ih, Matrix.one_mul,
      shiftPermMatrix_transpose_mul_self]

/-- Right orthogonality of powers of `shiftPermMatrix m`. -/
theorem shiftPermMatrix_pow_mul_transpose_self (m k : ℕ) :
    shiftPermMatrix m ^ k * (shiftPermMatrix m ^ k)ᵀ = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (shiftPermMatrix m ^ k), ih, Matrix.one_mul,
      shiftPermMatrix_mul_transpose_self]

/-- An `m × m` matrix `A` over `𝕜` is circulant if `A = Matrix.circulant a` for some `a`. -/
def IsCirculantMatrix {𝕜 : Type*} (A : Matrix (Fin m) (Fin m) 𝕜) : Prop :=
  ∃ a : Fin m → 𝕜, A = Matrix.circulant a
lemma isCirculantMatrix_def {𝕜 : Type*} (A : Matrix (Fin m) (Fin m) 𝕜) :
    IsCirculantMatrix A = ∃ a : Fin m → 𝕜, A = Matrix.circulant a := rfl
@[simp, grind =] lemma isCirculantMatrix_iff {𝕜 : Type*} {A : Matrix (Fin m) (Fin m) 𝕜} :
    IsCirculantMatrix A ↔ ∃ a : Fin m → 𝕜, A = Matrix.circulant a := Iff.rfl

section CirculantClosure
theorem isCirculantMatrix_circulant {𝕜 : Type*} (a : Fin m → 𝕜) :
    IsCirculantMatrix (Matrix.circulant a) := ⟨a, rfl⟩
theorem IsCirculantMatrix.smul {R 𝕜 : Type*} [SMul R 𝕜] (c : R)
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : IsCirculantMatrix A) : IsCirculantMatrix (c • A) := by
  rcases hA with ⟨a, rfl⟩; exact ⟨c • a, (Matrix.circulant_smul c a).symm⟩
theorem IsCirculantMatrix.transpose {𝕜 : Type*} {A : Matrix (Fin m) (Fin m) 𝕜}
    (hA : IsCirculantMatrix A) : IsCirculantMatrix Aᵀ := by
  rcases hA with ⟨a, rfl⟩; exact ⟨fun i ↦ a (-i), Matrix.Fin.transpose_circulant a⟩
section Ring
variable {𝕜 : Type*} [Ring 𝕜]
theorem isCirculantMatrix_zero : IsCirculantMatrix (0 : Matrix (Fin m) (Fin m) 𝕜) :=
  ⟨0, (Matrix.circulant_zero 𝕜 (Fin m)).symm⟩
theorem isCirculantMatrix_one : IsCirculantMatrix (1 : Matrix (Fin m) (Fin m) 𝕜) :=
  ⟨fun i ↦ if i.1 = 0 then 1 else 0, (Matrix.Fin.circulant_ite 𝕜 m).symm⟩
theorem IsCirculantMatrix.add {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : IsCirculantMatrix A) (hB : IsCirculantMatrix B) : IsCirculantMatrix (A + B) := by
  rcases hA with ⟨a, rfl⟩; rcases hB with ⟨b, rfl⟩; exact ⟨a + b, Matrix.circulant_add a b⟩
theorem IsCirculantMatrix.mul {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : IsCirculantMatrix A) (hB : IsCirculantMatrix B) : IsCirculantMatrix (A * B) := by
  rcases hA with ⟨a, rfl⟩; rcases hB with ⟨b, rfl⟩
  exact ⟨Matrix.circulant a *ᵥ b, Matrix.Fin.circulant_mul a b⟩
end Ring
end CirculantClosure

theorem isCirculantMatrix_shiftPermMatrix (m : ℕ) : IsCirculantMatrix (shiftPermMatrix m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, Subsingleton.elim _ _⟩
  · have : NeZero m := ⟨hm.ne'⟩; exact ⟨Pi.single 1 1, shiftPermMatrix_eq_circulant⟩

theorem IsCirculantMatrix.commute {𝕜 : Type*} [CommRing 𝕜] {A B : Matrix (Fin m) (Fin m) 𝕜}
    (hA : IsCirculantMatrix A) (hB : IsCirculantMatrix B) : A * B = B * A := by
  rcases hA with ⟨a, rfl⟩; rcases hB with ⟨b, rfl⟩; exact Matrix.Fin.circulant_mul_comm a b

/-- A real `m × m` matrix `A` is circulant iff its columns are cyclic shifts of a vector `a`. -/
theorem isCirculantMatrix_iff_shiftPermMatrix_pow_col (A : Matrix (Fin m) (Fin m) ℝ) :
    IsCirculantMatrix A ↔
      ∃ a : Fin m → ℝ, ∀ j : Fin m, (fun i ↦ A i j) = (shiftPermMatrix m ^ (j : ℕ)) *ᵥ a := by
  rw [isCirculantMatrix_iff]
  refine exists_congr fun a ↦ ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [shiftPermMatrix_pow_val_mulVec]; rfl
  · ext i j; have hj := congrFun (h j) i; rwa [shiftPermMatrix_pow_val_mulVec] at hj

/-- Conjugation invariance characterization of real circulant matrices for `[NeZero m]`. -/
theorem isCirculantMatrix_iff_conj_shiftPermMatrix [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) :
    IsCirculantMatrix A ↔ shiftPermMatrix m * A * (shiftPermMatrix m)ᵀ = A := by
  have hconj (i j : Fin m) :
      (shiftPermMatrix m * A * (shiftPermMatrix m)ᵀ) i j = A (i - 1) (j - 1) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, shiftPermMatrix_apply_eq_ite_sub]
    rw [Finset.sum_eq_single (j - 1) (fun k _ hk ↦ by simp [hk.symm]) (by simp),
      Finset.sum_eq_single (i - 1) (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    simp
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨fun i ↦ A i 0, ?_⟩⟩
  · subst ha; ext i j
    rw [hconj, Matrix.circulant_apply, Matrix.circulant_apply, sub_sub_sub_cancel_right]
  · have hshift : ∀ (k : ℕ) (i j : Fin m),
        A (i - Fin.ofNat m k) (j - Fin.ofNat m k) = A i j := by
      intro k; induction k with
      | zero => simp [Fin.ofNat_eq_cast]
      | succ k ih =>
        intro i j
        have heq := congrFun (congrFun h (i - Fin.ofNat m k)) (j - Fin.ofNat m k)
        rw [hconj] at heq
        have hc : Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
          rw [Fin.ofNat_eq_cast, Fin.ofNat_eq_cast, Nat.cast_add, Nat.cast_one]
        have hi : i - Fin.ofNat m (k + 1) = i - Fin.ofNat m k - 1 := by rw [hc]; abel
        have hj : j - Fin.ofNat m (k + 1) = j - Fin.ofNat m k - 1 := by rw [hc]; abel
        rw [hi, hj]
        exact heq.trans (ih i j)
    ext i j; have hj := hshift j.1 i j
    rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self, sub_self] at hj; exact hj.symm

/-- Circulant target distribution matrix `Matrix.circulant y`. -/
def circulantTargetMatrix (y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := Matrix.circulant y
lemma circulantTargetMatrix_def (y : Fin m → ℝ) :
    circulantTargetMatrix y = Matrix.circulant y := rfl
@[simp, grind =] lemma circulantTargetMatrix_apply (y : Fin m → ℝ) (i j : Fin m) :
    circulantTargetMatrix y i j = y (i - j) := rfl

theorem circulantTargetMatrix_col (y : Fin m → ℝ) (j : Fin m) :
    (fun i ↦ circulantTargetMatrix y i j) = (shiftPermMatrix m ^ (j : ℕ)) *ᵥ y := by
  rw [shiftPermMatrix_pow_val_mulVec]; rfl

theorem isCirculantMatrix_circulantTargetMatrix (y : Fin m → ℝ) :
    IsCirculantMatrix (circulantTargetMatrix y) := ⟨y, rfl⟩

end Circulant

/-! ### 6. Non-vacuity and separation witnesses -/

section Witnesses
open scoped Matrix.Norms.Frobenius

/-- Non-vacuity witness on `m = 3`: `(1/2, 1/3, 1/6)` is a nonuniform distribution. -/
theorem isNonuniformDist_fin3_witness : IsNonuniformDist ![(1 : ℝ) / 2, 1 / 3, 1 / 6] := by
  refine ⟨⟨fun i _ ↦ ?_, ?_⟩, ⟨0, 1, by norm_num⟩⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num

/-- Non-vacuity and separation witnesses on `m = 2`: `(3/4, 1/4)` is nonuniform while `(1/2, 1/2)`
is not. -/
theorem isNonuniformDist_fin2_witnesses :
    IsNonuniformDist ![(3 : ℝ) / 4, 1 / 4] ∧ ¬ IsNonuniformDist ![(1 : ℝ) / 2, 1 / 2] := by
  refine ⟨⟨⟨fun i _ ↦ ?_, ?_⟩, ⟨0, 1, by norm_num⟩⟩, fun ⟨_, i, j, hij⟩ ↦ ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · fin_cases i <;> fin_cases j <;> simp at hij


/-- Non-vacuity and separation witnesses for `IsCirculantMatrix`. -/
theorem isCirculantMatrix_witnesses :
    IsCirculantMatrix (circulantTargetMatrix ![(1 : ℝ) / 2, 1 / 3, 1 / 6]) ∧
      ¬ IsCirculantMatrix (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) := by
  refine ⟨isCirculantMatrix_circulantTargetMatrix _, fun ⟨a, ha⟩ ↦ ?_⟩
  have h00 := congrFun (congrFun ha 0) 0; have h11 := congrFun (congrFun ha 1) 1
  simp at h00 h11; linarith


end Witnesses

end Papers.arxiv_2605_12756
