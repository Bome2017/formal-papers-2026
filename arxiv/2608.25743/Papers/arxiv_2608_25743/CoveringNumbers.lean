module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_25743.CoveringTheory

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Empirical Covering Number Bounds for Sparse Neural Networks (`le4`, `le14`, `le15`)

This module formalizes the neural network covering-number bounds from Sections 5–6 of Kohler,
Krzyżak, and Molinero Römer (`arXiv:2608.25743v1`):

- Higher-order coordinate partial derivative bounds for sparse sigmoid networks
  (`abs_iteratedFDeriv_evalLayerNet_le`, `abs_iteratedFDeriv_evalNet_le`, –
  ).
- Multivariate Taylor polynomial approximation on subcubes of side length `h ≤ 1` and
  piecewise polynomial subspaces (`taylorPolyEval`, `polySubspace`, `piecewisePolySubspace`,
  `abs_sub_taylorPolyEval_le`).
- Lemma 4 (`le4`, ): empirical $L_1$ covering number bound for truncated sparse
  bounded neural networks on `closedCube d α`.
- Lemma 14 (`le14`, ): cube-intersection count for compact `d*`-dimensional
  Lipschitz manifolds (`IsLipschitzManifold`).
- Repaired Lemma 15 (`le15`, ): manifold-supported empirical $L_1$ covering number
  bound on `deltaNeighborhood M δ` including the missing hidden-layer sparsity bound
  `IsActiveBoundedBy mask r`.

## Main declarations

- `Papers.arxiv_2608_25743.IsWeightBounded`, `Papers.arxiv_2608_25743.IsSparseWeight`,
  `Papers.arxiv_2608_25743.boundedSparseNetClass`,
  `Papers.arxiv_2608_25743.maskedBoundedNetClass`.
- `Papers.arxiv_2608_25743.netDerivBound`,
  `Papers.arxiv_2608_25743.abs_iteratedFDeriv_evalLayerNet_le`,
  `Papers.arxiv_2608_25743.abs_iteratedFDeriv_evalNet_le`.
- `Papers.arxiv_2608_25743.stepLength`, `Papers.arxiv_2608_25743.taylorPolyEval`,
  `Papers.arxiv_2608_25743.polySubspace`, `Papers.arxiv_2608_25743.piecewisePolySubspace`,
  `Papers.arxiv_2608_25743.abs_sub_taylorPolyEval_le`.
- `Papers.arxiv_2608_25743.le4`, `Papers.arxiv_2608_25743.le4_of_mask`.
- `Papers.arxiv_2608_25743.le14`, `Papers.arxiv_2608_25743.le14_gridCube`.
- `Papers.arxiv_2608_25743.le15_const`, `Papers.arxiv_2608_25743.le15_of_sparse`,
  `Papers.arxiv_2608_25743.le15`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Lemma 4 (lines 1894–2495): `netDerivBound`, `abs_iteratedFDeriv_evalLayerNet_le`,
  `abs_iteratedFDeriv_evalNet_le`, `taylorPolyEval`, `piecewisePolySubspace`, `le4`.
- Lemma 14 (lines 4805–4822): `le14`, `le14_gridCube`.
- Lemma 15 (lines 4828–4964): `le15_const`, `le15`.

## Formalization Notes

- Lemma 15 in `arXiv:2608.25743v1` (lines 4833–4834) omits the hidden-layer sparsity constraint
  `(\ref{le4eq4})` (`IsActiveBoundedBy mask r` / `IsSparseWeight r`); `le15` restores this
  required assumption (and drops the redundant `α ≥ 1` hypothesis via global `h`-grid cubes).
-/

@[expose] public section

open Filter ProbabilityTheory Real Set
open scoped BigOperators ENNReal Nat NNReal

namespace Papers.arxiv_2608_25743

/-! ### Combinatorial and Factorial Estimates -/

section CombinatoricsAndArithmetic

/-- Upper bound `Fintype.card (OrderedFinpartition k) ≤ k !`. -/
theorem card_orderedFinpartition_le_factorial (k : ℕ) :
    Fintype.card (OrderedFinpartition k) ≤ k ! := by
  induction k with
  | zero => simp [Nat.factorial_zero]
  | succ k ih =>
    rw [Fintype.card_congr (OrderedFinpartition.extendEquiv k).symm, Fintype.card_sigma,
      Nat.factorial_succ, mul_comm (k + 1)]
    calc ∑ c : OrderedFinpartition k, Fintype.card (Option (Fin c.length))
        = ∑ c : OrderedFinpartition k, (c.length + 1) := by simp
      _ ≤ Fintype.card (OrderedFinpartition k) * (k + 1) :=
          (Finset.sum_le_sum fun c _ ↦ Nat.add_le_add_right c.length_le 1).trans_eq (by simp)
      _ ≤ k ! * (k + 1) := Nat.mul_le_mul_right _ ih

/-- Factorial bound `(k + 1)! ≤ (k + 1) ^ k` for `1 ≤ k`. -/
lemma factorial_succ_le_pow {k : ℕ} (hk : 1 ≤ k) : (k + 1)! ≤ (k + 1) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (m + 2) ((ih hm).trans (Nat.pow_le_pow_left (by omega) m))

/-- Factorial bound `k ! ≤ k ^ k` for all `k : ℕ`. -/
lemma factorial_le_pow (k : ℕ) : k ! ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

/-- Combinatorial bound `card (OrderedFinpartition k) * r ^ k * (k + 1)! ≤ (r + k) ^ (3 * k)`. -/
lemma orderedFinpartition_comb_bound {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (Fintype.card (OrderedFinpartition k) : ℝ) * (r : ℝ) ^ k * ((k + 1)! : ℝ) ≤
      (r + k : ℝ) ^ (3 * k) := by
  have h1 : (Fintype.card (OrderedFinpartition k) : ℝ) ≤ (r + k : ℝ) ^ k := by
    exact_mod_cast (card_orderedFinpartition_le_factorial k).trans
      ((factorial_le_pow k).trans (Nat.pow_le_pow_left (by omega) k))
  have h2 : (r : ℝ) ^ k ≤ (r + k : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg r) (by linarith) k
  have h3 : ((k + 1)! : ℝ) ≤ (r + k : ℝ) ^ k := by
    exact_mod_cast (factorial_succ_le_pow hk).trans (Nat.pow_le_pow_left (by omega) k)
  calc (Fintype.card (OrderedFinpartition k) : ℝ) * (r : ℝ) ^ k * ((k + 1)! : ℝ)
      ≤ (r + k : ℝ) ^ k * (r + k : ℝ) ^ k * (r + k : ℝ) ^ k := by gcongr
    _ = (r + k : ℝ) ^ (3 * k) := by rw [← pow_add, ← pow_add]; ring_nf

/-- Stirling-style lower bound `k / (k !)^(1/k) ≤ e` (`e^k ≥ k^k / k!`) for `1 ≤ k`. -/
theorem factorial_lower_exp_bound {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / ((k ! : ℝ) ^ (1 / (k : ℝ))) ≤ Real.exp 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hle : ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) ≤ (Real.exp 1) ^ k :=
    (Real.sum_le_exp_of_nonneg hk_pos.le (k + 1)).trans_eq (by rw [← Real.exp_nat_mul, mul_one])
  have hsum : (k : ℝ) ^ k / (k ! : ℝ) ≤ (Real.exp 1) ^ k :=
    (Finset.single_le_sum (fun m _ ↦ div_nonneg (pow_nonneg hk_pos.le m) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hle
  have hrpow := Real.rpow_le_rpow (by positivity) hsum (by positivity : 0 ≤ 1 / (k : ℝ))
  rw [Real.div_rpow (pow_nonneg hk_pos.le k) hkfac_pos.le, ← Real.rpow_natCast (k : ℝ) k,
    ← Real.rpow_natCast (Real.exp 1) k, one_div, Real.rpow_rpow_inv hk_pos.le hk_pos.ne',
    Real.rpow_rpow_inv (Real.exp_pos 1).le hk_pos.ne', ← one_div] at hrpow
  exact hrpow

end CombinatoricsAndArithmetic

/-! ### Weight Bounds, Sparsity, and Network Higher Partial Derivatives -/

section NetworkDerivatives

/-- Weight magnitude bounds `le4eq1`–`le4eq3` for `w : WeightVec d L r_n`. -/
def IsWeightBounded {d L r_n : ℕ} (A B C : ℝ) (w : WeightVec d L r_n) : Prop :=
  (∑ i : Fin r_n, |w (.outputW i)| ≤ C) ∧
    (∀ (l : Fin (L - 1)) (i j : Fin r_n), |w (.hiddenW l i j)| ≤ B) ∧
    (∀ (i : Fin r_n) (j : Fin d), |w (.inputW i j)| ≤ A)

lemma isWeightBounded_def {d L r_n : ℕ} (A B C : ℝ) (w : WeightVec d L r_n) :
    IsWeightBounded A B C w =
      ((∑ i : Fin r_n, |w (.outputW i)| ≤ C) ∧
        (∀ (l : Fin (L - 1)) (i j : Fin r_n), |w (.hiddenW l i j)| ≤ B) ∧
        (∀ (i : Fin r_n) (j : Fin d), |w (.inputW i j)| ≤ A)) := rfl

/-- Hidden-layer row sparsity predicate `le4eq4`: at most `r` nonzero incoming edges per neuron. -/
def IsSparseWeight {d L r_n : ℕ} (r : ℕ) (w : WeightVec d L r_n) : Prop :=
  ∀ (l : Fin (L - 1)) (i : Fin r_n),
    (Finset.univ.filter fun j : Fin r_n ↦ w (.hiddenW l i j) ≠ 0).card ≤ r

lemma isSparseWeight_def {d L r_n : ℕ} (r : ℕ) (w : WeightVec d L r_n) :
    IsSparseWeight r w =
      (∀ (l : Fin (L - 1)) (i : Fin r_n),
        (Finset.univ.filter fun j : Fin r_n ↦ w (.hiddenW l i j) ≠ 0).card ≤ r) := rfl

/-- Any weight vector respecting a mask with active degree `≤ r` satisfies `IsSparseWeight r`. -/
theorem RespectsMask.isSparseWeight {d L r_n r : ℕ} {mask : PruneMask L r_n}
    (hm : IsActiveBoundedBy mask r) {w : WeightVec d L r_n} (hw : RespectsMask mask w) :
    IsSparseWeight r w := by
  rw [isSparseWeight_def]
  intro l i
  have hsub : (Finset.univ.filter fun j : Fin r_n ↦ w (.hiddenW l i j) ≠ 0) ⊆ mask l i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_contra hnot
    exact hj.2 ((respectsMask_iff mask w).mp hw l i j hnot)
  exact (Finset.card_le_card hsub).trans ((isActiveBoundedBy_def mask r).mp hm l i)

/-- Class of neural network functions `evalNet w` with `IsWeightBounded A B C w` and
`IsSparseWeight r w` (`le4eq1`–`le4eq4`). -/
def boundedSparseNetClass (d L r_n r : ℕ) (A B C : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { f | ∃ w : WeightVec d L r_n, IsWeightBounded A B C w ∧ IsSparseWeight r w ∧ f = evalNet w }

lemma boundedSparseNetClass_def (d L r_n r : ℕ) (A B C : ℝ) :
    boundedSparseNetClass d L r_n r A B C =
      { f | ∃ w : WeightVec d L r_n,
        IsWeightBounded A B C w ∧ IsSparseWeight r w ∧ f = evalNet w } := rfl

/-- Class of neural network functions `evalNet w` with `IsWeightBounded A B C w` and
`RespectsMask mask w`. -/
def maskedBoundedNetClass {d L r_n : ℕ} (mask : PruneMask L r_n) (A B C : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { f | ∃ w : WeightVec d L r_n,
    IsWeightBounded A B C w ∧ RespectsMask mask w ∧ f = evalNet w }

lemma maskedBoundedNetClass_def {d L r_n : ℕ} (mask : PruneMask L r_n) (A B C : ℝ) :
    maskedBoundedNetClass (d := d) mask A B C =
      { f | ∃ w : WeightVec d L r_n,
        IsWeightBounded A B C w ∧ RespectsMask mask w ∧ f = evalNet w } := rfl

lemma maskedBoundedNetClass_subset_boundedSparseNetClass {d L r_n r : ℕ}
    {mask : PruneMask L r_n} (hm : IsActiveBoundedBy mask r) (A B C : ℝ) :
    maskedBoundedNetClass (d := d) mask A B C ⊆ boundedSparseNetClass d L r_n r A B C := by
  rintro f ⟨w, hwb, hwm, rfl⟩
  exact ⟨w, hwb, RespectsMask.isSparseWeight hm hwm, rfl⟩

/-- Explicit upper bound `c` for `k`-th partial derivatives of a sparse neural network (`ple4eq1`).
-/
noncomputable def netDerivBound (r L k : ℕ) (A B C : ℝ) : ℝ :=
  (r + k : ℝ) ^ (3 * k * L) * ((2 : ℝ) ^ (k - 1)) ^ L * C * B ^ ((L - 1) * k) * A ^ k

lemma netDerivBound_def (r L k : ℕ) (A B C : ℝ) :
    netDerivBound r L k A B C =
      (r + k : ℝ) ^ (3 * k * L) * ((2 : ℝ) ^ (k - 1)) ^ L * C * B ^ ((L - 1) * k) * A ^ k :=
  rfl

lemma netDerivBound_pos {r L k : ℕ} (hk : 1 ≤ k) {A B C : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hC : 1 ≤ C) : 0 < netDerivBound r L k A B C := by
  rw [netDerivBound_def]
  have h1 : (1 : ℝ) ≤ (r + k : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + k)
  positivity

private lemma abs_iteratedFDeriv_evalLayerNet_le_aux {d L r_n r : ℕ} (hr : 1 ≤ r)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) {w : WeightVec d L r_n}
    (hBnd : ∀ (l : Fin (L - 1)) (i j : Fin r_n), |w (.hiddenW l i j)| ≤ B)
    (hABnd : ∀ (i : Fin r_n) (j : Fin d), |w (.inputW i j)| ≤ A)
    (hSparse : IsSparseWeight r w) :
    ∀ (l : ℕ), l < L → ∀ (k : ℕ), 1 ≤ k → ∀ (i : Fin r_n)
      (x : EuclideanSpace ℝ (Fin d)) (idx : Fin k → Fin d),
      |iteratedFDeriv ℝ k (evalLayerNet w l i) x
        (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))| ≤
          (r + k : ℝ) ^ (3 * k * (l + 1)) * ((2 : ℝ) ^ (k - 1)) ^ (l + 1) *
            B ^ (l * k) * A ^ k := by
  intro l
  induction l with
  | zero =>
    intro _ k hk i x idx
    let L0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      ∑ j : Fin d, w (.inputW i j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    have hL0_apply : ∀ y, L0 y = ∑ j : Fin d, w (.inputW i j) * y j :=
      fun y ↦ by simp [L0, sum_apply, smul_eq_mul]
    have hL0_single : ∀ j, L0 (EuclideanSpace.single j (1 : ℝ)) = w (.inputW i j) :=
      fun j ↦ by rw [hL0_apply]; simp [PiLp.single_apply]
    have hfun : evalLayerNet w 0 i = (fun y : ℝ ↦ Real.sigmoid (y + w (.inputB i))) ∘ L0 := by
      ext y; rw [Function.comp_apply, evalLayerNet_zero, hL0_apply]
    have hsmooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun y : ℝ ↦ Real.sigmoid (y + w (.inputB i))) :=
      NeuralNetwork.contDiff_sigmoid'.comp (contDiff_id.add contDiff_const)
    rw [hfun, L0.iteratedFDeriv_comp_right (hsmooth.of_le le_top) x le_top]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL0_single]
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, abs_mul, Finset.abs_prod,
      show iteratedDeriv k (fun y : ℝ ↦ Real.sigmoid (y + w (.inputB i))) (L0 x) =
        iteratedDeriv k Real.sigmoid (L0 x + w (.inputB i)) by
          rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_add_right,
            ← iteratedDeriv_eq_iteratedFDeriv]]
    have hprod : ∏ a : Fin k, |w (.inputW i (idx a))| ≤ A ^ k :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun a _ ↦ hABnd i (idx a))).trans_eq
        (by simp)
    have hfac : ((k + 1)! : ℝ) ≤ (r + k : ℝ) ^ (3 * k) := by
      exact_mod_cast ((factorial_succ_le_pow hk).trans (Nat.pow_le_pow_left (by omega) k)).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    calc (∏ a : Fin k, |w (.inputW i (idx a))|) *
          |iteratedDeriv k Real.sigmoid (L0 x + w (.inputB i))|
        ≤ A ^ k * ((2 : ℝ) ^ (k - 1) * ((k + 1)! : ℝ)) :=
          mul_le_mul hprod (abs_iteratedDeriv_sigmoid_le k _) (abs_nonneg _) (by positivity)
      _ = ((k + 1)! : ℝ) * (2 : ℝ) ^ (k - 1) * A ^ k := by ring
      _ ≤ (r + k : ℝ) ^ (3 * k * (0 + 1)) * ((2 : ℝ) ^ (k - 1)) ^ (0 + 1) *
            B ^ (0 * k) * A ^ k := by
          simp only [zero_add, mul_one, pow_one, zero_mul, pow_zero]; gcongr
  | succ l ih =>
    intro hl k hk i x idx
    have hlL : l < L := Nat.lt_of_succ_lt hl
    have hlL1 : l < L - 1 := by omega
    let lFin : Fin (L - 1) := ⟨l, hlL1⟩
    let active : Finset (Fin r_n) := Finset.univ.filter fun j : Fin r_n ↦ w (.hiddenW lFin i j) ≠ 0
    have hcard_active : active.card ≤ r := (isSparseWeight_def r w).mp hSparse lFin i
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (∑ j ∈ active, w (.hiddenW lFin i j) * evalLayerNet w l j y) + w (.hiddenB lFin i)
    have heq_fun : evalLayerNet w (l + 1) i = Real.sigmoid ∘ h := by
      ext y; rw [Function.comp_apply, evalLayerNet_succ w hlL1 i y]
      have hsum_act : ∑ j : Fin r_n, w (.hiddenW lFin i j) * evalLayerNet w l j y =
          ∑ j ∈ active, w (.hiddenW lFin i j) * evalLayerNet w l j y := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : w (.hiddenW lFin i j) = 0 <;> simp [hj]
      dsimp only [h]; rw [hsum_act]
    have hsmooth_layer : ∀ j : Fin r_n, ContDiff ℝ (⊤ : WithTop ℕ∞) (evalLayerNet w l j) :=
      fun j ↦ (contDiff_evalLayerNet (d := d) (L := L) (r := r_n) l j).comp
        (contDiff_const.prodMk contDiff_id)
    have hsmooth_h : ContDiff ℝ (⊤ : WithTop ℕ∞) h :=
      (ContDiff.sum fun j _ ↦ contDiff_const.mul (hsmooth_layer j)).add contDiff_const
    rw [heq_fun, iteratedFDeriv_comp (NeuralNetwork.contDiff_sigmoid'.contDiffAt)
      (hsmooth_h.contDiffAt) le_top]
    simp only [FormalMultilinearSeries.taylorComp, sum_apply,
      FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
      OrderedFinpartition.applyOrderedFinpartition_apply]
    have hterm_bound : ∀ c : OrderedFinpartition k,
        |iteratedFDeriv ℝ c.length Real.sigmoid (h x)
          (fun m ↦ iteratedFDeriv ℝ (c.partSize m) h x
            (fun a ↦ EuclideanSpace.single (idx (c.emb m a)) (1 : ℝ)))| ≤
          (r : ℝ) ^ k * ((k + 1)! : ℝ) * (r + k : ℝ) ^ (3 * k * (l + 1)) *
            ((2 : ℝ) ^ (k - 1)) ^ (l + 2) * B ^ ((l + 1) * k) * A ^ k := fun c ↦ by
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, abs_mul, Finset.abs_prod]
      have hc_len_le : c.length ≤ k := c.length_le
      have hsig_c : |iteratedDeriv c.length Real.sigmoid (h x)| ≤
          (2 : ℝ) ^ (k - 1) * ((k + 1)! : ℝ) :=
        (abs_iteratedDeriv_sigmoid_le c.length (h x)).trans <| mul_le_mul
          (pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_right hc_len_le 1))
          (by exact_mod_cast Nat.factorial_le (Nat.add_le_add_right hc_len_le 1))
          (by positivity) (by positivity)
      have hsum_parts : ∑ m : Fin c.length, c.partSize m = k := by
        simpa using Fintype.card_congr c.equivSigma
      have hsum_sub_one : ∑ m : Fin c.length, (c.partSize m - 1) ≤ k - 1 := by
        have hadd : (∑ m : Fin c.length, (c.partSize m - 1)) + c.length = k := by
          simpa [Finset.sum_add_distrib] using
            (Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦
              Nat.sub_add_cancel (c.partSize_pos m)).trans hsum_parts
        have hc_len_pos : 1 ≤ c.length := c.length_pos (Nat.lt_of_lt_of_le zero_lt_one hk)
        omega
      have hm_bound : ∀ m : Fin c.length,
          |iteratedFDeriv ℝ (c.partSize m) h x
            (fun a ↦ EuclideanSpace.single (idx (c.emb m a)) (1 : ℝ))| ≤
            ((r : ℝ) * B) * ((r + k : ℝ) ^ (3 * c.partSize m * (l + 1)) *
              ((2 : ℝ) ^ (c.partSize m - 1)) ^ (l + 1) * B ^ (l * c.partSize m) *
              A ^ c.partSize m) := fun m ↦ by
        let tm := c.partSize m
        have hh_deriv : iteratedFDeriv ℝ tm h x =
            ∑ j ∈ active, w (.hiddenW lFin i j) • iteratedFDeriv ℝ tm (evalLayerNet w l j) x := by
          change iteratedFDeriv ℝ tm ((fun y ↦ ∑ j ∈ active,
            w (.hiddenW lFin i j) * evalLayerNet w l j y) + (fun _ ↦ w (.hiddenB lFin i))) x = _
          rw [iteratedFDeriv_add_apply ((ContDiff.sum fun j _ ↦
              contDiff_const.mul (hsmooth_layer j)).contDiffAt.of_le le_top)
            (contDiff_const.contDiffAt.of_le le_top),
            iteratedFDeriv_const_of_ne (Nat.ne_of_gt (c.partSize_pos m)), Pi.zero_apply, add_zero,
            iteratedFDeriv_fun_sum_apply fun j _ ↦
              (contDiff_const.mul (hsmooth_layer j)).contDiffAt.of_le le_top]
          exact Finset.sum_congr rfl fun j _ ↦ iteratedFDeriv_const_smul_apply'
            (a := w (.hiddenW lFin i j)) ((hsmooth_layer j).contDiffAt.of_le le_top)
        rw [hh_deriv, sum_apply]
        have hcard_r : (active.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard_active
        have hrk : (r + tm : ℝ) ≤ (r + k : ℝ) := by
          exact_mod_cast Nat.add_le_add_left (c.partSize_le m) r
        calc |∑ j ∈ active, (w (.hiddenW lFin i j) • iteratedFDeriv ℝ tm (evalLayerNet w l j) x)
                (fun a ↦ EuclideanSpace.single (idx (c.emb m a)) (1 : ℝ))|
            ≤ ∑ j ∈ active, |w (.hiddenW lFin i j)| * |iteratedFDeriv ℝ tm (evalLayerNet w l j) x
                (fun a ↦ EuclideanSpace.single (idx (c.emb m a)) (1 : ℝ))| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun j _ ↦ by simp only [smul_apply, smul_eq_mul, abs_mul])
          _ ≤ ∑ _j ∈ active, B * ((r + tm : ℝ) ^ (3 * tm * (l + 1)) *
                ((2 : ℝ) ^ (tm - 1)) ^ (l + 1) * B ^ (l * tm) * A ^ tm) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul (hBnd lFin i j)
                (ih hlL tm (c.partSize_pos m) j x (idx ∘ c.emb m)) (abs_nonneg _) (by positivity)
          _ ≤ ((r : ℝ) * B) * ((r + k : ℝ) ^ (3 * tm * (l + 1)) *
                ((2 : ℝ) ^ (tm - 1)) ^ (l + 1) * B ^ (l * tm) * A ^ tm) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (r : ℝ) B _]; gcongr
      have hprod_m : ∏ m : Fin c.length, |iteratedFDeriv ℝ (c.partSize m) h x
              (fun a ↦ EuclideanSpace.single (idx (c.emb m a)) (1 : ℝ))| ≤
          ((r : ℝ) ^ k * B ^ k) * ((r + k : ℝ) ^ (3 * k * (l + 1)) *
            ((2 : ℝ) ^ (k - 1)) ^ (l + 1) * B ^ (l * k) * A ^ k) := by
        have hrb : ((r : ℝ) * B) ^ c.length ≤ (r : ℝ) ^ k * B ^ k := by
          rw [mul_pow]; exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hr) hc_len_le)
            (pow_le_pow_right₀ hB hc_len_le) (by positivity) (by positivity)
        have h2_prod : ∏ m : Fin c.length, ((2 : ℝ) ^ (c.partSize m - 1)) ^ (l + 1) ≤
            ((2 : ℝ) ^ (k - 1)) ^ (l + 1) := by
          calc ∏ m : Fin c.length, ((2 : ℝ) ^ (c.partSize m - 1)) ^ (l + 1)
              = ((2 : ℝ) ^ (∑ m : Fin c.length, (c.partSize m - 1))) ^ (l + 1) := by
                simp_rw [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, pow_mul]
            _ ≤ ((2 : ℝ) ^ (k - 1)) ^ (l + 1) :=
                pow_le_pow_left₀ (by positivity)
                  (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hsum_sub_one) _
        calc ∏ m : Fin c.length, |iteratedFDeriv ℝ (c.partSize m) h x
                (fun a ↦ EuclideanSpace.single (idx (c.emb m a)) (1 : ℝ))|
            ≤ ∏ m : Fin c.length, (((r : ℝ) * B) * ((r + k : ℝ) ^ (3 * c.partSize m * (l + 1)) *
                ((2 : ℝ) ^ (c.partSize m - 1)) ^ (l + 1) * B ^ (l * c.partSize m) *
                A ^ c.partSize m)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ hm_bound m
          _ = (((r : ℝ) * B) ^ c.length) *
                ((∏ m : Fin c.length, (r + k : ℝ) ^ (3 * c.partSize m * (l + 1))) *
                 (∏ m : Fin c.length, ((2 : ℝ) ^ (c.partSize m - 1)) ^ (l + 1)) *
                 (∏ m : Fin c.length, B ^ (l * c.partSize m)) *
                 (∏ m : Fin c.length, A ^ c.partSize m)) := by
              simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring
          _ ≤ ((r : ℝ) ^ k * B ^ k) * ((r + k : ℝ) ^ (3 * k * (l + 1)) *
                ((2 : ℝ) ^ (k - 1)) ^ (l + 1) * B ^ (l * k) * A ^ k) := by
              rw [Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, ← Finset.mul_sum, hsum_parts,
                Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_parts,
                Finset.prod_pow_eq_pow_sum, hsum_parts]
              gcongr
      calc (∏ m : Fin c.length, |iteratedFDeriv ℝ (c.partSize m) h x
              (fun a ↦ EuclideanSpace.single (idx (c.emb m a)) (1 : ℝ))|) *
              |iteratedDeriv c.length Real.sigmoid (h x)|
          ≤ (((r : ℝ) ^ k * B ^ k) * ((r + k : ℝ) ^ (3 * k * (l + 1)) *
              ((2 : ℝ) ^ (k - 1)) ^ (l + 1) * B ^ (l * k) * A ^ k)) *
              ((2 : ℝ) ^ (k - 1) * ((k + 1)! : ℝ)) :=
            mul_le_mul hprod_m hsig_c (abs_nonneg _) (by positivity)
        _ = (r : ℝ) ^ k * ((k + 1)! : ℝ) * (r + k : ℝ) ^ (3 * k * (l + 1)) *
              ((2 : ℝ) ^ (k - 1)) ^ (l + 2) * B ^ ((l + 1) * k) * A ^ k := by
            rw [show ((2 : ℝ) ^ (k - 1)) ^ (l + 2) =
                ((2 : ℝ) ^ (k - 1)) ^ (l + 1) * (2 : ℝ) ^ (k - 1) by rw [pow_succ],
              show B ^ ((l + 1) * k) = B ^ k * B ^ (l * k) by
                rw [← pow_add]; congr 1; ring]
            ring
    calc |∑ c : OrderedFinpartition k, iteratedFDeriv ℝ c.length Real.sigmoid (h x)
            (fun m ↦ iteratedFDeriv ℝ (c.partSize m) h x
              (fun a ↦ EuclideanSpace.single (idx (c.emb m a)) (1 : ℝ)))|
        ≤ ∑ c : OrderedFinpartition k, |iteratedFDeriv ℝ c.length Real.sigmoid (h x)
            (fun m ↦ iteratedFDeriv ℝ (c.partSize m) h x
              (fun a ↦ EuclideanSpace.single (idx (c.emb m a)) (1 : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((Fintype.card (OrderedFinpartition k) : ℝ) * (r : ℝ) ^ k * ((k + 1)! : ℝ)) *
            ((r + k : ℝ) ^ (3 * k * (l + 1)) * ((2 : ℝ) ^ (k - 1)) ^ (l + 2) *
              B ^ ((l + 1) * k) * A ^ k) :=
          (Finset.sum_le_sum fun c _ ↦ hterm_bound c).trans_eq (by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
      _ ≤ (r + k : ℝ) ^ (3 * k) * ((r + k : ℝ) ^ (3 * k * (l + 1)) *
            ((2 : ℝ) ^ (k - 1)) ^ (l + 2) * B ^ ((l + 1) * k) * A ^ k) := by
          gcongr; exact orderedFinpartition_comb_bound hr hk
      _ = (r + k : ℝ) ^ (3 * k * (l + 2)) * ((2 : ℝ) ^ (k - 1)) ^ (l + 2) *
            B ^ ((l + 1) * k) * A ^ k := by
          rw [show 3 * k * (l + 2) = 3 * k + 3 * k * (l + 1) by ring, pow_add]; ring

/-- Coordinate partial derivative bound for hidden layer `l < L` (`ple4eq3`). -/
theorem abs_iteratedFDeriv_evalLayerNet_le {d L r_n r : ℕ} (hr : 1 ≤ r)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) {w : WeightVec d L r_n}
    (hBnd : IsWeightBounded A B (∑ i : Fin r_n, |w (.outputW i)|) w)
    (hSparse : IsSparseWeight r w) {l : ℕ} (hl : l < L) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin r_n) (x : EuclideanSpace ℝ (Fin d)) (idx : Fin k → Fin d) :
    |iteratedFDeriv ℝ k (evalLayerNet w l i) x
      (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))| ≤
        (r + k : ℝ) ^ (3 * k * (l + 1)) * ((2 : ℝ) ^ (k - 1)) ^ (l + 1) *
          B ^ (l * k) * A ^ k :=
  abs_iteratedFDeriv_evalLayerNet_le_aux hr hA hB hBnd.2.1 hBnd.2.2 hSparse l hl k hk i x idx

/-- Full network `k`-th coordinate partial derivative bound `|D^k f_w(x)(e_{s₁},...,e_{s_k})| ≤
netDerivBound r L k A B C` (`ple4eq1`). -/
theorem abs_iteratedFDeriv_evalNet_le {d L r_n r k : ℕ} (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hk : 1 ≤ k) {A B C : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {w : WeightVec d L r_n} (hBnd : IsWeightBounded A B C w) (hSparse : IsSparseWeight r w)
    (x : EuclideanSpace ℝ (Fin d)) (idx : Fin k → Fin d) :
    |iteratedFDeriv ℝ k (evalNet w) x (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))| ≤
      netDerivBound r L k A B C := by
  have heq : evalNet w = fun y ↦ ∑ i : Fin r_n, w (.outputW i) * evalLayerNet w (L - 1) i y := by
    ext y; exact evalNet_eq_sum hL w y
  have hsmooth_layer : ∀ i : Fin r_n,
      ContDiff ℝ (⊤ : WithTop ℕ∞) (evalLayerNet w (L - 1) i) := fun i ↦
    (contDiff_evalLayerNet (d := d) (L := L) (r := r_n) (L - 1) i).comp
      (contDiff_const.prodMk contDiff_id)
  have hderiv : iteratedFDeriv ℝ k (evalNet w) x =
      ∑ i : Fin r_n, w (.outputW i) • iteratedFDeriv ℝ k (evalLayerNet w (L - 1) i) x := by
    rw [heq, iteratedFDeriv_fun_sum_apply fun i _ ↦
      (contDiff_const.mul (hsmooth_layer i)).contDiffAt.of_le le_top]
    exact Finset.sum_congr rfl fun i _ ↦ iteratedFDeriv_const_smul_apply'
      (a := w (.outputW i)) ((hsmooth_layer i).contDiffAt.of_le le_top)
  rw [hderiv, sum_apply]
  calc |∑ i : Fin r_n, (w (.outputW i) • iteratedFDeriv ℝ k (evalLayerNet w (L - 1) i) x)
          (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))|
      ≤ ∑ i : Fin r_n, |w (.outputW i)| * |iteratedFDeriv ℝ k (evalLayerNet w (L - 1) i) x
          (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ by simp only [smul_apply, smul_eq_mul, abs_mul])
    _ ≤ (∑ i : Fin r_n, |w (.outputW i)|) *
          ((r + k : ℝ) ^ (3 * k * L) * ((2 : ℝ) ^ (k - 1)) ^ L * B ^ ((L - 1) * k) * A ^ k) :=
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
          have hlay := abs_iteratedFDeriv_evalLayerNet_le_aux hr hA hB hBnd.2.1 hBnd.2.2
            hSparse (L - 1) (Nat.sub_lt hL Nat.one_pos) k hk i x idx
          rwa [Nat.sub_add_cancel hL] at hlay) (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm
    _ ≤ C * ((r + k : ℝ) ^ (3 * k * L) * ((2 : ℝ) ^ (k - 1)) ^ L * B ^ ((L - 1) * k) * A ^ k) :=
        mul_le_mul_of_nonneg_right hBnd.1 (by positivity)
    _ = netDerivBound r L k A B C := by rw [netDerivBound_def]; ring

end NetworkDerivatives

/-! ### Multivariate Taylor Approximation and Piecewise Polynomial Subspaces -/

section PiecewiseTaylorApprox

/-- Cube sidelength `h = (k ! / (2 * d^k) * ε / c)^(1 / k)` from Lemma 4 and Lemma 15. -/
noncomputable def stepLength (d L r k : ℕ) (A B C ε : ℝ) : ℝ :=
  ((k ! : ℝ) / (2 * (d : ℝ) ^ k) * (ε / netDerivBound r L k A B C)) ^ (1 / (k : ℝ))

lemma stepLength_def (d L r k : ℕ) (A B C ε : ℝ) :
    stepLength d L r k A B C ε =
      ((k ! : ℝ) / (2 * (d : ℝ) ^ k) * (ε / netDerivBound r L k A B C)) ^ (1 / (k : ℝ)) := rfl

/-- Positivity of `stepLength` under the standing conditions. -/
theorem stepLength_pos {d L r k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {A B C ε : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hε : 0 < ε) :
    0 < stepLength d L r k A B C ε := by
  rw [stepLength_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc_pos : 0 < netDerivBound r L k A B C := netDerivBound_pos hk hA hB hC
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Bound `stepLength ≤ 1` (`neurogradprun6.tex` line 2149 and line 4872). -/
theorem stepLength_le_one {d L r k : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hk : 1 ≤ k)
    {A B C ε : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    stepLength d L r k A B C ε ≤ 1 := by
  rw [stepLength_def]
  have hc_pos : 0 < netDerivBound r L k A B C := netDerivBound_pos hk hA hB hC
  have h1r : (k ! : ℝ) ≤ (r + k : ℝ) ^ (3 * k * L) := by
    exact_mod_cast ((factorial_le_pow k).trans (Nat.pow_le_pow_left (by omega) k)).trans
      (Nat.pow_le_pow_right (by omega) (by nlinarith))
  have hrest : 1 ≤ ((2 : ℝ) ^ (k - 1)) ^ L * C * B ^ ((L - 1) * k) * A ^ k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_pow₀ one_le_two)) hC) (one_le_pow₀ hB)) (one_le_pow₀ hA)
  have hfac_le : (k ! : ℝ) ≤ netDerivBound r L k A B C := by
    rw [netDerivBound_def]
    calc (k ! : ℝ) = (k ! : ℝ) * 1 := (mul_one _).symm
      _ ≤ (r + k : ℝ) ^ (3 * k * L) *
            (((2 : ℝ) ^ (k - 1)) ^ L * C * B ^ ((L - 1) * k) * A ^ k) :=
          mul_le_mul h1r hrest zero_le_one (by positivity)
      _ = _ := by ring
  have hden : 1 ≤ 2 * (d : ℝ) ^ k := by
    have hdpow : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hd); linarith
  have harg_le : (k ! : ℝ) / (2 * (d : ℝ) ^ k) * (ε / netDerivBound r L k A B C) ≤ 1 := by
    rw [show (k ! : ℝ) / (2 * (d : ℝ) ^ k) * (ε / netDerivBound r L k A B C) =
        ((k ! : ℝ) / netDerivBound r L k A B C) * (ε / (2 * (d : ℝ) ^ k)) by ring]
    exact (mul_le_mul ((div_le_one hc_pos).mpr hfac_le)
      ((div_le_one (by positivity)).mpr (hε1.trans hden)) (by positivity) zero_le_one).trans_eq
      (one_mul 1)
  exact Real.rpow_le_one (by positivity) harg_le (by positivity)

/-- Multivariate Taylor polynomial `(T f)_{k - 1, u}(x)` of degree `≤ k - 1` around `u`. -/
noncomputable def taylorPolyEval {d : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m ∈ Finset.range k, ((m ! : ℝ)⁻¹) * iteratedFDeriv ℝ m f u (fun _ : Fin m ↦ x - u)

lemma taylorPolyEval_def {d : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) :
    taylorPolyEval k f u x =
      ∑ m ∈ Finset.range k, ((m ! : ℝ)⁻¹) * iteratedFDeriv ℝ m f u (fun _ : Fin m ↦ x - u) :=
  rfl

private lemma euclid_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ) := by
  have hpi : (fun i : Fin d ↦ v i) = ∑ j : Fin d, (v j) • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  simpa [map_sum, map_smul] using congrArg (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm hpi

private lemma iteratedDeriv_segment_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) (u x : EuclideanSpace ℝ (Fin d)) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ f (u + s • (x - u))) t =
      iteratedFDeriv ℝ m f (u + t • (x - u)) (fun _ : Fin m ↦ x - u) := by
  let Lseg : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (ContinuousLinearMap.id ℝ ℝ).smulRight (x - u)
  have hfun : (fun s : ℝ ↦ f (u + s • (x - u))) = (fun z ↦ f (u + z)) ∘ Lseg := by ext s; rfl
  have hshift : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z ↦ f (u + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hfun,
    Lseg.iteratedFDeriv_comp_right (hshift.of_le le_top) t le_top,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [Lseg, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
  rw [iteratedFDeriv_comp_add_left]

private lemma iteratedFDeriv_constVec_eq_sum {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ) (z v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m f z (fun _ : Fin m ↦ v) =
      ∑ idx : Fin m → Fin d, (∏ a : Fin m, v (idx a)) *
        iteratedFDeriv ℝ m f z (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ)) := by
  have hv : (fun _ : Fin m ↦ v) =
      fun _ : Fin m ↦ ∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ) :=
    funext fun _ ↦ euclid_eq_sum_single v
  rw [hv]
  change ((iteratedFDeriv ℝ m f z).toMultilinearMap
      (fun _ : Fin m ↦ ∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ))) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  change (iteratedFDeriv ℝ m f z).toMultilinearMap
      (fun a : Fin m ↦ v (idx a) • EuclideanSpace.single (idx a) (1 : ℝ)) = _
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]; rfl

/-- Subspace `polySubspace d k` spanned by monomials `∏ j, (x j) ^ (α j)` with `α j < k`. -/
def polySubspace (d k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range fun α : Fin d → Fin k ↦
    fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (x j) ^ (α j : ℕ))

lemma polySubspace_def (d k : ℕ) :
    polySubspace d k = Submodule.span ℝ (Set.range fun α : Fin d → Fin k ↦
      fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (x j) ^ (α j : ℕ)) := rfl

instance instModuleFinitePolySubspace (d k : ℕ) : Module.Finite ℝ (polySubspace d k) := by
  rw [polySubspace_def]; exact Module.Finite.span_of_finite ℝ (Set.finite_range _)

/-- Dimension bound `Module.finrank ℝ (polySubspace d k) ≤ k ^ d`. -/
theorem finrank_polySubspace_le (d k : ℕ) :
    Module.finrank ℝ (polySubspace d k) ≤ k ^ d := by
  classical
  rw [polySubspace_def]
  refine (finrank_span_le_card (R := ℝ) _).trans ?_
  simpa [Set.toFinset_range] using (Finset.card_image_le
    (f := fun α : Fin d → Fin k ↦ fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j, (x j) ^ (α j : ℕ))
    (s := Finset.univ)).trans_eq (by simp)

private def polyDegSubspace (d m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ { g | ∃ α : Fin d → ℕ, (∑ j : Fin d, α j ≤ m) ∧
    g = fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (x j) ^ (α j) }

private lemma polyDegSubspace_le_polySubspace {d m k : ℕ} (hm : m < k) :
    polyDegSubspace d m ≤ polySubspace d k := by
  rw [polyDegSubspace, polySubspace_def, Submodule.span_le]
  rintro _ ⟨α, hsum, rfl⟩
  have hlt : ∀ j : Fin d, α j < k := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_lt (hsum.trans_lt hm)
  exact Submodule.subset_span ⟨fun j ↦ ⟨α j, hlt j⟩, by ext x; simp⟩

private lemma linear_factor_mul_mem_polyDegSubspace {d m : ℕ} (i : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ polyDegSubspace d m) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i - u i) * g x) ∈ polyDegSubspace d (m + 1) := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨α, hsum, rfl⟩
    let α' : Fin d → ℕ := Function.update α i (α i + 1)
    have hsum' : ∑ j : Fin d, α' j ≤ m + 1 := by
      have hupd := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ i)
      have hupd0 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      have herase : ∑ j ∈ Finset.univ.erase i, α' j = ∑ j ∈ Finset.univ.erase i, α j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [← hupd]; dsimp only [α']; rw [Function.update_self]
      change α i + 1 + ∑ j ∈ Finset.univ.erase i, α' j ≤ m + 1; rw [herase]; omega
    have hmon1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (x j) ^ (α' j)) ∈
        polyDegSubspace d (m + 1) := Submodule.subset_span ⟨α', hsum', rfl⟩
    have hmon2 : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (x j) ^ (α j)) ∈
        polyDegSubspace d (m + 1) := Submodule.subset_span ⟨α, hsum.trans (Nat.le_succ m), rfl⟩
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i - u i) * ∏ j : Fin d, (x j) ^ (α j)) =
        (fun x ↦ ∏ j : Fin d, (x j) ^ (α' j)) - u i • (fun x ↦ ∏ j : Fin d, (x j) ^ (α j)) := by
      ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hprod' : ∏ j : Fin d, (x j) ^ (α' j) = x i * ∏ j : Fin d, (x j) ^ (α j) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (x j) ^ (α' j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ (x j) ^ (α j)) (Finset.mem_univ i)]
        have herase : ∏ j ∈ Finset.univ.erase i, (x j) ^ (α' j) =
            ∏ j ∈ Finset.univ.erase i, (x j) ^ (α j) := Finset.prod_congr rfl fun j hj ↦ by
          dsimp only [α']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        dsimp only [α']; rw [Function.update_self, herase, pow_succ']; ring
      rw [hprod']; ring
    rw [heq]; exact Submodule.sub_mem _ hmon1 (Submodule.smul_mem _ _ hmon2)
  | zero =>
    rw [show (fun x ↦ (x i - u i) * (0 : EuclideanSpace ℝ (Fin d) → ℝ) x) = 0 by ext x; simp]
    exact (polyDegSubspace d (m + 1)).zero_mem
  | add x y _ _ hx hy =>
    rw [show (fun z ↦ (z i - u i) * (x + y) z) =
      (fun z ↦ (z i - u i) * x z) + (fun z ↦ (z i - u i) * y z) by ext z; simp [mul_add]]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show (fun z ↦ (z i - u i) * (c • x) z) = c • (fun z ↦ (z i - u i) * x z) by
      ext z; simp [smul_eq_mul]; ring]
    exact Submodule.smul_mem _ c hx

private lemma prod_sub_mem_polyDegSubspace {d : ℕ} (m : ℕ) (idx : Fin m → Fin d)
    (u : EuclideanSpace ℝ (Fin d)) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ a : Fin m, (x (idx a) - u (idx a))) ∈
      polyDegSubspace d m := by
  induction m with
  | zero => exact Submodule.subset_span ⟨fun _ ↦ 0, by simp, by ext x; simp⟩
  | succ m ih =>
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ a : Fin (m + 1), (x (idx a) - u (idx a))) =
      fun x ↦ (x (idx 0) - u (idx 0)) * ∏ a : Fin m, (x (idx a.succ) - u (idx a.succ)) by
        ext x; exact Fin.prod_univ_succ _]
    exact linear_factor_mul_mem_polyDegSubspace (idx 0) u (ih (idx ∘ Fin.succ))

/-- Multivariate Taylor polynomial `x ↦ taylorPolyEval k f u x` belongs to `polySubspace d k`. -/
theorem taylorPolyEval_mem_polySubspace {d : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ taylorPolyEval k f u x) ∈ polySubspace d k := by
  have heq : (fun x ↦ taylorPolyEval k f u x) =
      ∑ m ∈ Finset.range k, ∑ idx : Fin m → Fin d,
        (((m ! : ℝ)⁻¹ * iteratedFDeriv ℝ m f u (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))) •
          fun x ↦ ∏ a : Fin m, (x (idx a) - u (idx a))) := by
    ext x
    simp only [taylorPolyEval_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      iteratedFDeriv_constVec_eq_sum, PiLp.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
  rw [heq]
  exact Submodule.sum_mem _ fun m hm ↦ Submodule.sum_mem _ fun idx _ ↦
    Submodule.smul_mem _ _ (polyDegSubspace_le_polySubspace (Finset.mem_range.mp hm)
      (prod_sub_mem_polyDegSubspace m idx u))

/-- Multivariate Taylor remainder bound on an `ℓ^∞`-ball of radius `h` (`1 ≤ k`). -/
theorem abs_sub_taylorPolyEval_le {d k : ℕ} (hk : 1 ≤ k) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) {c h : ℝ}
    {u x : EuclideanSpace ℝ (Fin d)} (hcoord : ∀ j : Fin d, |x j - u j| ≤ h)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ idx : Fin k → Fin d,
      |iteratedFDeriv ℝ k f (u + t • (x - u))
        (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))| ≤ c) :
    |f x - taylorPolyEval k f u x| ≤ c * (d : ℝ) ^ k * h ^ k / (k ! : ℝ) := by
  let gSeg : ℝ → ℝ := fun t ↦ f (u + t • (x - u))
  have hgSeg : ContDiff ℝ (⊤ : WithTop ℕ∞) gSeg :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hk_add : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hrem := taylor_integral_remainder (f := gSeg) (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := k - 1)
    (hgSeg.of_le le_top).contDiffOn
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have htay : taylorWithinEval gSeg (k - 1) (uIcc (0 : ℝ) 1) 0 1 = taylorPolyEval k f u x := by
    rw [taylor_within_apply, hk_add, taylorPolyEval_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [sub_zero, one_pow, mul_one, smul_eq_mul]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      ((hgSeg.of_le le_top).contDiffAt) left_mem_uIcc,
      iteratedDeriv_segment_eq hf u x m 0, zero_smul, add_zero]
  have hcongr : ∫ t in (0 : ℝ)..1,
        ((1 - t) ^ (k - 1) / ((k - 1)! : ℝ)) •
          iteratedDerivWithin (k - 1 + 1) gSeg (uIcc 0 1) t =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ (k - 1) / ((k - 1)! : ℝ)) *
          iteratedFDeriv ℝ k f (u + t • (x - u)) (fun _ : Fin k ↦ x - u) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_icc : t ∈ uIcc (0 : ℝ) 1 := by simpa [huIcc] using ht
    rw [hk_add, smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      ((hgSeg.of_le le_top).contDiffAt) ht_icc, iteratedDeriv_segment_eq hf u x k t]
  rw [show gSeg 1 = f x by simp [gSeg], htay, hcongr] at hrem
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      |((1 - t) ^ (k - 1) / ((k - 1)! : ℝ)) *
          iteratedFDeriv ℝ k f (u + t • (x - u)) (fun _ : Fin k ↦ x - u)| ≤
        ((1 - t) ^ (k - 1) / ((k - 1)! : ℝ)) * (c * (d : ℝ) ^ k * h ^ k) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hfac_nn : 0 ≤ (1 - t) ^ (k - 1) / ((k - 1)! : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hfac_nn]
    refine mul_le_mul_of_nonneg_left ?_ hfac_nn
    rw [iteratedFDeriv_constVec_eq_sum]
    calc |∑ idx : Fin k → Fin d, (∏ a : Fin k, (x - u) (idx a)) *
            iteratedFDeriv ℝ k f (u + t • (x - u))
              (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))|
        ≤ ∑ idx : Fin k → Fin d, |iteratedFDeriv ℝ k f (u + t • (x - u))
            (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))| *
            ∏ a : Fin k, |x (idx a) - u (idx a)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun idx _ ↦ by
            rw [abs_mul, Finset.abs_prod, mul_comm]; rfl)
      _ ≤ ∑ _idx : Fin k → Fin d, c * h ^ k := Finset.sum_le_sum fun idx _ ↦ mul_le_mul
            (hderiv t ht idx) ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun a _ ↦ hcoord (idx a)).trans_eq (by simp))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            ((abs_nonneg _).trans (hderiv t ht idx))
      _ = c * (d : ℝ) ^ k * h ^ k := by simp; ring
  have hderiv_cont : Continuous (fun t : ℝ ↦
      iteratedFDeriv ℝ k f (u + t • (x - u)) (fun _ : Fin k ↦ x - u)) := by
    simpa only [← iteratedDeriv_segment_eq hf u x k] using hgSeg.continuous_iteratedDeriv k le_top
  have hpoly_cont : Continuous (fun t : ℝ ↦ (1 - t) ^ (k - 1) / ((k - 1)! : ℝ)) :=
    ((continuous_const.sub continuous_id).pow (k - 1)).div_const _
  have hfac_eq : (k : ℝ) * ((k - 1)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast (by conv_rhs => rw [← hk_add, Nat.factorial_succ, hk_add] : k * (k - 1)! = k !)
  have hint_val : ∫ t in (0 : ℝ)..1,
      ((1 - t) ^ (k - 1) / ((k - 1)! : ℝ)) * (c * (d : ℝ) ^ k * h ^ k) =
      c * (d : ℝ) ^ k * h ^ k / (k ! : ℝ) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ (k - 1)) 1, sub_zero, sub_self,
      integral_pow, ← Nat.cast_add_one (k - 1), hk_add, one_pow, zero_pow (Nat.ne_of_gt hk),
      sub_zero, div_div, hfac_eq]
    ring
  rw [hrem]
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one
      ((hpoly_cont.mul hderiv_cont).abs.intervalIntegrable 0 1)
      ((hpoly_cont.mul continuous_const).intervalIntegrable 0 1) hpt).trans_eq hint_val)

/-- Grid cell index `⌊x_i / h⌋` of `x ∈ ℝ^d` for the half-open `h`-grid partition of `ℝ^d`. -/
noncomputable def gridIndex {d : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊x i / h⌋

lemma gridIndex_def {d : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gridIndex h x = fun i ↦ ⌊x i / h⌋ := rfl

/-- Half-open `h`-grid cube indexed by `z : Fin d → ℤ`. -/
def gridCube {d : ℕ} (h : ℝ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∀ i : Fin d, x i ∈ Set.Ico ((z i : ℝ) * h) (((z i : ℝ) + 1) * h) }

lemma gridCube_def {d : ℕ} (h : ℝ) (z : Fin d → ℤ) :
    gridCube h z =
      { x : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, x i ∈ Set.Ico ((z i : ℝ) * h) (((z i : ℝ) + 1) * h) } := rfl

lemma mem_gridCube_iff_gridIndex {d : ℕ} {h : ℝ} (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin d)} {z : Fin d → ℤ} :
    x ∈ gridCube h z ↔ gridIndex h x = z := by
  rw [gridCube_def, Set.mem_ofPred_eq, funext_iff, gridIndex_def]
  exact forall_congr' fun i ↦ by rw [Set.mem_Ico, Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]

lemma mem_gridCube_gridIndex {d : ℕ} {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ gridCube h (gridIndex h x) :=
  (mem_gridCube_iff_gridIndex hh).mpr rfl

/-- Lower-left corner `(z_i * h)_{i}` of `gridCube h z`. -/
noncomputable def gridCorner {d : ℕ} (h : ℝ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (z i : ℝ) * h

lemma abs_sub_gridCorner_le {d : ℕ} {h : ℝ} (hh : 0 < h) {x : EuclideanSpace ℝ (Fin d)}
    (j : Fin d) : |x j - gridCorner h (gridIndex h x) j| ≤ h := by
  have hx := mem_gridCube_gridIndex hh x j
  have hc : gridCorner h (gridIndex h x) j = (gridIndex h x j : ℝ) * h := rfl
  rw [hc, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]

/-- Linear map embedding cube-indexed polynomials in `polySubspace d k` into piecewise functions
on `Z`-grid cubes. -/
noncomputable def piecewisePolyMap (d k : ℕ) (h : ℝ) (Z : Finset (Fin d → ℤ)) :
    (Z → polySubspace d k) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
  { toFun := fun p x ↦ if hz : gridIndex h x ∈ Z then (p ⟨gridIndex h x, hz⟩).1 x else 0
    map_add' := fun p q ↦ by ext x; by_cases hz : gridIndex h x ∈ Z <;> simp [hz]
    map_smul' := fun c p ↦ by
      ext x; by_cases hz : gridIndex h x ∈ Z <;> simp [hz, RingHom.id_apply] }

/-- Piecewise polynomial subspace of degree `≤ k - 1` on cubes `z ∈ Z`, vanishing outside `Z`. -/
noncomputable def piecewisePolySubspace (d k : ℕ) (h : ℝ) (Z : Finset (Fin d → ℤ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  LinearMap.range (piecewisePolyMap d k h Z)

lemma mem_piecewisePolySubspace_iff {d k : ℕ} {h : ℝ} {Z : Finset (Fin d → ℤ)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    g ∈ piecewisePolySubspace d k h Z ↔
      ∃ p : Z → polySubspace d k, g = fun x ↦
        if hz : gridIndex h x ∈ Z then (p ⟨gridIndex h x, hz⟩).1 x else 0 := by
  rw [piecewisePolySubspace, LinearMap.mem_range]; exact exists_congr fun _ ↦ eq_comm

instance instModuleFinitePiecewisePolySubspace (d k : ℕ) (h : ℝ) (Z : Finset (Fin d → ℤ)) :
    Module.Finite ℝ (piecewisePolySubspace d k h Z) := by
  rw [piecewisePolySubspace]; exact Module.Finite.range _

/-- Dimension bound `Module.finrank ℝ (piecewisePolySubspace d k h Z) ≤ Z.card * k ^ d`. -/
theorem finrank_piecewisePolySubspace_le (d k : ℕ) (h : ℝ) (Z : Finset (Fin d → ℤ)) :
    Module.finrank ℝ (piecewisePolySubspace d k h Z) ≤ Z.card * k ^ d := by
  rw [piecewisePolySubspace]
  calc Module.finrank ℝ (LinearMap.range (piecewisePolyMap d k h Z))
      ≤ Module.finrank ℝ (Z → polySubspace d k) := LinearMap.finrank_range_le _
    _ = ∑ _z : Z, Module.finrank ℝ (polySubspace d k) := Module.finrank_pi_fintype ℝ
    _ = Z.card * Module.finrank ℝ (polySubspace d k) := by simp
    _ ≤ Z.card * k ^ d := Nat.mul_le_mul_left Z.card (finrank_polySubspace_le d k)

/-- Existence of an approximating element in `piecewisePolySubspace d k h Z` on `Z`-cubes. -/
theorem exists_mem_piecewisePolySubspace_approx {d k : ℕ} (hk : 1 ≤ k) {h c : ℝ}
    (hh : 0 < h) (Z : Finset (Fin d → ℤ))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f)
    (hderiv : ∀ (x : EuclideanSpace ℝ (Fin d)) (idx : Fin k → Fin d),
      |iteratedFDeriv ℝ k f x (fun a ↦ EuclideanSpace.single (idx a) (1 : ℝ))| ≤ c) :
    ∃ g ∈ piecewisePolySubspace d k h Z, ∀ x : EuclideanSpace ℝ (Fin d),
      gridIndex h x ∈ Z → |f x - g x| ≤ c * (d : ℝ) ^ k * h ^ k / (k ! : ℝ) := by
  let p : Z → polySubspace d k := fun z ↦
    ⟨fun x ↦ taylorPolyEval k f (gridCorner h z.1) x,
      taylorPolyEval_mem_polySubspace k f (gridCorner h z.1)⟩
  refine ⟨_, mem_piecewisePolySubspace_iff.mpr ⟨p, rfl⟩, fun x hxZ ↦ ?_⟩
  simp only [hxZ, ↓reduceDIte, p]
  exact abs_sub_taylorPolyEval_le hk hf (abs_sub_gridCorner_le hh) fun t _ idx ↦ hderiv _ idx

end PiecewiseTaylorApprox

/-! ### Lemma 4 (`le4`): Empirical $L_1$ Covering Number on `[-α, α]^d` -/

section Lemma4Covering

private lemma rpow_nat_mul_div_cancel {x : ℝ} (hx : 0 ≤ x) {a b k : ℕ} (hk : 1 ≤ k) :
    (x ^ (a * k)) ^ ((b : ℝ) / k) = x ^ (a * b) := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [← Real.rpow_natCast x (a * k), ← Real.rpow_mul hx]
  have hexp : ((a * k : ℕ) : ℝ) * ((b : ℝ) / k) = (a * b : ℕ) := by
    push_cast; field_simp [hk_ne]
  rw [hexp, Real.rpow_natCast]

private lemma one_div_stepLength_pow_eq {d L r k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (m : ℕ)
    {A B C ε : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hε : 0 < ε) :
    (1 / stepLength d L r k A B C ε) ^ m =
      (2 : ℝ) ^ ((m : ℝ) / k) * (d : ℝ) ^ m / ((k ! : ℝ) ^ (1 / (k : ℝ))) ^ m *
        ((r + k : ℝ) ^ (3 * m * L) * (2 : ℝ) ^ (L * m * (((k : ℝ) - 1) / k)) *
          A ^ m * B ^ ((L - 1) * m) * (C / ε) ^ ((m : ℝ) / k)) := by
  set c := netDerivBound r L k A B C
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc_pos : 0 < c := netDerivBound_pos hk hA hB hC
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have harg : (k ! : ℝ) / (2 * (d : ℝ) ^ k) * (ε / c) =
      ((2 * (d : ℝ) ^ k / (k ! : ℝ)) * (c / ε))⁻¹ := by
    field_simp [hd_pos.ne', hfac_pos.ne', hε.ne', hc_pos.ne']
  have h_inv : 1 / stepLength d L r k A B C ε =
      ((2 * (d : ℝ) ^ k / (k ! : ℝ)) * (c / ε)) ^ (1 / (k : ℝ)) := by
    rw [stepLength_def, harg, one_div, Real.inv_rpow (by positivity), inv_inv]
  have hdk : ((d : ℝ) ^ k) ^ ((m : ℝ) / k) = (d : ℝ) ^ m := by
    simpa using rpow_nat_mul_div_cancel hd_pos.le hk (a := 1) (b := m)
  have hkd : ((k ! : ℝ) ^ (1 / (k : ℝ))) ^ m = (k ! : ℝ) ^ ((m : ℝ) / k) := by
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hfac_pos.le]; congr 1; ring
  have hce : c / ε = ((r + k : ℝ) ^ (3 * L * k) * ((2 : ℝ) ^ (k - 1)) ^ L *
      B ^ ((L - 1) * k) * A ^ k) * (C / ε) := by
    dsimp [c]; rw [netDerivBound_def, mul_right_comm 3 k L]; ring
  have hrk : ((r + k : ℝ) ^ (3 * L * k)) ^ ((m : ℝ) / k) = (r + k : ℝ) ^ (3 * m * L) := by
    simpa [mul_right_comm 3 m L] using
      rpow_nat_mul_div_cancel (by positivity : (0 : ℝ) ≤ r + k) hk (a := 3 * L) (b := m)
  have h2pow : (((2 : ℝ) ^ (k - 1)) ^ L) ^ ((m : ℝ) / k) =
      (2 : ℝ) ^ (L * m * (((k : ℝ) - 1) / k)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_natCast _ L,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
    congr 1; rw [Nat.cast_sub hk, Nat.cast_one]; ring
  have hBpow : (B ^ ((L - 1) * k)) ^ ((m : ℝ) / k) = B ^ ((L - 1) * m) :=
    rpow_nat_mul_div_cancel (by positivity) hk
  have hApow : (A ^ k) ^ ((m : ℝ) / k) = A ^ m := by
    simpa using rpow_nat_mul_div_cancel (by positivity : 0 ≤ A) hk (a := 1) (b := m)
  rw [h_inv, ← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity),
    show (1 / (k : ℝ)) * (m : ℝ) = (m : ℝ) / k by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) hfac_pos.le,
    Real.mul_rpow (by positivity) (pow_nonneg hd_pos.le k), hdk, ← hkd, hce]
  repeat rw [Real.mul_rpow (by positivity) (by positivity)]
  rw [hrk, h2pow, hBpow, hApow]; ring

private noncomputable def cubeGridSet (d : ℕ) (α h : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(⌈α / h⌉₊ : ℤ)) ⌊α / h⌋

private lemma gridIndex_mem_cubeGridSet {d : ℕ} {α h : ℝ} (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d α) :
    gridIndex h x ∈ cubeGridSet d α h := by
  rw [cubeGridSet, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc, gridIndex_def]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (mem_closedCube_iff_abs_le.mp hx i)
  refine ⟨?_, Int.floor_mono (div_le_div_of_nonneg_right hhi hh.le)⟩
  rw [Int.le_floor]
  have hdiv : -(α / h) ≤ x i / h := by simpa [neg_div] using div_le_div_of_nonneg_right hlo hh.le
  have hceil : α / h ≤ (⌈α / h⌉₊ : ℝ) := Nat.le_ceil _
  push_cast; linarith

private lemma card_cubeGridSet_le {d : ℕ} {α h : ℝ} (hα : 1 ≤ α) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ((cubeGridSet d α h).card : ℝ) ≤ (4 * α / h) ^ d := by
  have hu : 1 ≤ α / h := (one_le_div hh0).mpr (hh1.trans hα)
  have hab : -(⌈α / h⌉₊ : ℤ) ≤ ⌊α / h⌋ :=
    (by omega : -(⌈α / h⌉₊ : ℤ) ≤ 0).trans (Int.floor_nonneg.mpr (by positivity))
  have hcard_Icc : ((Finset.Icc (-(⌈α / h⌉₊ : ℤ)) ⌊α / h⌋).card : ℝ) ≤ 4 * α / h := by
    have hr : ((Finset.Icc (-(⌈α / h⌉₊ : ℤ)) ⌊α / h⌋).card : ℝ) =
        (⌊α / h⌋ : ℝ) + (⌈α / h⌉₊ : ℝ) + 1 := by
      exact_mod_cast (by rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring :
        ((Finset.Icc (-(⌈α / h⌉₊ : ℤ)) ⌊α / h⌋).card : ℤ) = ⌊α / h⌋ + ⌈α / h⌉₊ + 1)
    rw [hr, show 4 * α / h = 4 * (α / h) by ring]
    linarith [Int.floor_le (α / h), Nat.ceil_lt_add_one (by positivity : 0 ≤ α / h), hu]
  rw [cubeGridSet, Fintype.card_piFinset]; push_cast
  calc ∏ _i : Fin d, ((Finset.Icc (-(⌈α / h⌉₊ : ℤ)) ⌊α / h⌋).card : ℝ)
      ≤ ∏ _i : Fin d, (4 * α / h) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun _ _ ↦ hcard_Icc
    _ = (4 * α / h) ^ d := by rw [Finset.prod_const, Finset.card_fin]

private lemma covering_exp_algebra_le4 {d L r k : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hk : 1 ≤ k)
    {α A B C ε : ℝ} (hα : 0 ≤ α) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hε : 0 < ε) :
    let h := stepLength d L r k A B C ε
    (4 * α / h) ^ d * (k : ℝ) ^ d ≤
      (4 * Real.exp 1 * d) ^ d * (2 : ℝ) ^ (L * d) * (r + k : ℝ) ^ (3 * d * L) *
        α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) := by
  intro h
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2pow : (2 : ℝ) ^ ((d : ℝ) / k) * (2 : ℝ) ^ (L * d * (((k : ℝ) - 1) / k)) ≤
      (2 : ℝ) ^ (L * d) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_natCast (2 : ℝ) (L * d)]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hdiff : (L : ℝ) * d - ((d : ℝ) / k + (L : ℝ) * d * (((k : ℝ) - 1) / k)) =
        ((L : ℝ) - 1) * ((d : ℝ) / k) := by field_simp [hk_pos.ne']; ring
    have hL1 : (0 : ℝ) ≤ (L : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hL)
    push_cast; linarith [mul_nonneg hL1 (by positivity : 0 ≤ (d : ℝ) / k), hdiff]
  have he_pow : ((k : ℝ) / ((k ! : ℝ) ^ (1 / (k : ℝ)))) ^ d ≤ (Real.exp 1) ^ d :=
    pow_le_pow_left₀ (by positivity) (factorial_lower_exp_bound hk) d
  calc (4 * α / h) ^ d * (k : ℝ) ^ d
      = (4 * α * (k : ℝ)) ^ d * (1 / h) ^ d := by
        rw [show 4 * α / h = (4 * α) * (1 / h) by ring, mul_pow]; ring
    _ = (4 : ℝ) ^ d * α ^ d * (d : ℝ) ^ d * ((k : ℝ) / ((k ! : ℝ) ^ (1 / (k : ℝ)))) ^ d *
          ((2 : ℝ) ^ ((d : ℝ) / k) * (2 : ℝ) ^ (L * d * (((k : ℝ) - 1) / k)) *
            (r + k : ℝ) ^ (3 * d * L) * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k)) := by
        dsimp [h]; rw [one_div_stepLength_pow_eq hd hk d hA hB hC hε, div_pow, mul_pow, mul_pow]
        ring
    _ ≤ (4 : ℝ) ^ d * α ^ d * (d : ℝ) ^ d * (Real.exp 1) ^ d *
          ((2 : ℝ) ^ (L * d) * (r + k : ℝ) ^ (3 * d * L) * A ^ d * B ^ ((L - 1) * d) *
            (C / ε) ^ ((d : ℝ) / k)) := by gcongr
    _ = (4 * Real.exp 1 * d) ^ d * (2 : ℝ) ^ (L * d) * (r + k : ℝ) ^ (3 * d * L) *
          α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) := by
        rw [mul_pow, mul_pow]; ring

private lemma one_le_coverBase {β ε : ℝ} (hβ : 1 ≤ β) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ 12 * Real.exp 1 * β / ε :=
  (one_le_div hε).mpr (hε1.trans (by nlinarith [Real.add_one_le_exp (1 : ℝ)]))

private lemma approx_to_covering_le {d L r_n r k n : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hk : 1 ≤ k) {β A B C ε : ℝ} (hβ : 1 ≤ β) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (Z : Finset (Fin d → ℤ))
    (hxZ : ∀ i : Fin n, gridIndex (stepLength d L r k A B C ε) (x i) ∈ Z) :
    empL1CoveringNumber ε (truncClass β (boundedSparseNetClass d L r_n r A B C)) x ≠ ⊤ ∧
      ((empL1CoveringNumber ε
        (truncClass β (boundedSparseNetClass d L r_n r A B C)) x).toNat : ℝ) ≤
        3 * (12 * Real.exp 1 * β / ε) ^ (2 * (Z.card : ℝ) * (k : ℝ) ^ d + 2) := by
  let c := netDerivBound r L k A B C
  let h := stepLength d L r k A B C ε
  have hc_pos : 0 < c := netDerivBound_pos hk hA hB hC
  let V := piecewisePolySubspace d k h Z
  let VSet : Set (EuclideanSpace ℝ (Fin d) → ℝ) := V
  have happrox : ∀ f ∈ boundedSparseNetClass d L r_n r A B C, ∃ g ∈ VSet,
      ∀ i : Fin n, |f (x i) - g (x i)| ≤ ε / 2 := by
    rintro f ⟨w, hwb, hws, rfl⟩
    obtain ⟨g, hgV, hg_app⟩ := exists_mem_piecewisePolySubspace_approx (c := c) hk
      (stepLength_pos hd hk hA hB hC hε) Z (contDiff_evalNet_x w)
      fun y idx ↦ abs_iteratedFDeriv_evalNet_le hL hr hk hA hB hwb hws y idx
    refine ⟨g, hgV, fun i ↦ (hg_app (x i) (hxZ i)).trans_eq ?_⟩
    have hhk : h ^ k = (k ! : ℝ) / (2 * (d : ℝ) ^ k) * (ε / c) := by
      dsimp [h]
      rw [stepLength_def, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel (Nat.cast_pos.mpr hk).ne', Real.rpow_one]
    have hfac_ne : (k ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    rw [hhk]; field_simp [hfac_ne, hd_ne, hc_pos.ne']
  have hcov_mono := empL1CoveringNumber_truncClass_le_of_approx hε.le β x happrox
  have hgy := empL1CoveringNumber_truncClass_submodule_le V (by linarith : 0 < β) hε (by linarith) x
  refine ⟨ne_top_of_le_ne_top hgy.1 hcov_mono, ?_⟩
  have htoNat : ((empL1CoveringNumber ε
      (truncClass β (boundedSparseNetClass d L r_n r A B C)) x).toNat : ℝ) ≤
      ((empL1CoveringNumber (ε / 2) (truncClass β VSet) x).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_le_toNat hcov_mono hgy.1
  have hdim_le : (Module.finrank ℝ V : ℝ) ≤ (Z.card : ℝ) * (k : ℝ) ^ d := by
    exact_mod_cast finrank_piecewisePolySubspace_le d k h Z
  have hbase_ge := one_le_coverBase hβ hε hε1
  refine htoNat.trans (hgy.2.trans ?_)
  rw [← Real.rpow_natCast (12 * Real.exp 1 * β / ε) (2 * Module.finrank ℝ V + 2)]
  gcongr; push_cast; linarith

private lemma empL1CoveringNumber_truncClass_masked_le {d L r_n r n : ℕ}
    {mask : PruneMask L r_n} (hm : IsActiveBoundedBy mask r) {β A B C ε M : ℝ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hsparse : empL1CoveringNumber ε (truncClass β (boundedSparseNetClass d L r_n r A B C)) x ≠ ⊤ ∧
      ((empL1CoveringNumber ε
        (truncClass β (boundedSparseNetClass d L r_n r A B C)) x).toNat : ℝ) ≤ M) :
    empL1CoveringNumber ε (truncClass β (maskedBoundedNetClass (d := d) mask A B C)) x ≠ ⊤ ∧
      ((empL1CoveringNumber ε
        (truncClass β (maskedBoundedNetClass (d := d) mask A B C)) x).toNat : ℝ) ≤ M := by
  have hsub : truncClass β (maskedBoundedNetClass (d := d) mask A B C) ⊆
      truncClass β (boundedSparseNetClass d L r_n r A B C) := fun _ ⟨f, hf, hEq⟩ ↦
    ⟨f, maskedBoundedNetClass_subset_boundedSparseNetClass hm A B C hf, hEq⟩
  have hmono := empLpCoveringNumber_mono_set 1 ε hsub x
  refine ⟨ne_top_of_le_ne_top hsparse.1 hmono, ?_⟩
  exact (by exact_mod_cast ENat.toNat_le_toNat hmono hsparse.1 :
    ((empL1CoveringNumber ε
      (truncClass β (maskedBoundedNetClass (d := d) mask A B C)) x).toNat : ℝ) ≤
      ((empL1CoveringNumber ε
        (truncClass β (boundedSparseNetClass d L r_n r A B C)) x).toNat : ℝ)).trans hsparse.2

/-- **Lemma 4 (`le4`)**: empirical $L_1$ covering number bound for truncated sparse bounded
neural networks on `closedCube d α`. -/
theorem le4 {d L r_n r k n : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hr : 1 ≤ r) (hk : 1 ≤ k)
    {α β A B C ε : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i : Fin n, x i ∈ closedCube d α) :
    empL1CoveringNumber ε (truncClass β (boundedSparseNetClass d L r_n r A B C)) x ≠ ⊤ ∧
      ((empL1CoveringNumber ε
        (truncClass β (boundedSparseNetClass d L r_n r A B C)) x).toNat : ℝ) ≤
        3 * (12 * Real.exp 1 * β / ε) ^
          (2 * (4 * Real.exp 1 * d) ^ d * (2 : ℝ) ^ (L * d) * (r + k : ℝ) ^ (3 * d * L) *
            α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) + 2) := by
  let h := stepLength d L r k A B C ε
  let Z := cubeGridSet d α h
  have hcov := approx_to_covering_le (r_n := r_n) hd hL hr hk hβ hA hB hC hε hε1 x Z
    fun i ↦ gridIndex_mem_cubeGridSet (stepLength_pos hd hk hA hB hC hε) (hx i)
  refine ⟨hcov.1, hcov.2.trans ?_⟩
  have hbase_ge := one_le_coverBase hβ hε hε1
  have hcard := card_cubeGridSet_le (d := d) (h := h) hα (stepLength_pos hd hk hA hB hC hε)
    (stepLength_le_one hd hL hk hA hB hC hε hε1)
  have halg := (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (k : ℝ) ^ d)).trans
    (covering_exp_algebra_le4 hd hL hk (by linarith) hA hB hC hε)
  have hexp_le : 2 * (Z.card : ℝ) * (k : ℝ) ^ d + 2 ≤
      2 * (4 * Real.exp 1 * d) ^ d * (2 : ℝ) ^ (L * d) * (r + k : ℝ) ^ (3 * d * L) *
        α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) + 2 := by linarith
  gcongr

/-- Mask-based corollary of Lemma 4 (`le4`) for `maskedBoundedNetClass`. -/
theorem le4_of_mask {d L r_n r k n : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hr : 1 ≤ r) (hk : 1 ≤ k)
    {mask : PruneMask L r_n} (hm : IsActiveBoundedBy mask r)
    {α β A B C ε : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i : Fin n, x i ∈ closedCube d α) :
    empL1CoveringNumber ε (truncClass β (maskedBoundedNetClass (d := d) mask A B C)) x ≠ ⊤ ∧
      ((empL1CoveringNumber ε
        (truncClass β (maskedBoundedNetClass (d := d) mask A B C)) x).toNat : ℝ) ≤
        3 * (12 * Real.exp 1 * β / ε) ^
          (2 * (4 * Real.exp 1 * d) ^ d * (2 : ℝ) ^ (L * d) * (r + k : ℝ) ^ (3 * d * L) *
            α ^ d * A ^ d * B ^ ((L - 1) * d) * (C / ε) ^ ((d : ℝ) / k) + 2) :=
  empL1CoveringNumber_truncClass_masked_le hm x
    (le4 (r_n := r_n) (k := k) hd hL hr hk hα hβ hA hB hC hε hε1 x hx)

end Lemma4Covering

/-! ### Lemma 14 (`le14`) and Repaired Lemma 15 (`le15`): Manifold Covering Bounds -/

section ManifoldCovering

private lemma card_grid_interval_range_le (a b : ℝ) (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  by_cases hle : ⌈a⌉ ≤ ⌊b⌋
  · have hr : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) + 1 := by
      exact_mod_cast (by rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring :
        ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℤ) = ⌊b⌋ - ⌈a⌉ + 1)
    rw [hr]; linarith [Int.floor_le b, Int.le_ceil a]
  · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero]; linarith

private lemma le14_coverFinset {d dStar s : ℕ} {cLo cHi h : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsLipschitzManifold d dStar s cLo cHi M)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (origin : Fin d → ℝ)
    (C : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)))
    (hC : ∀ z : Fin d → ℤ, C z ⊆
      { x | ∀ i : Fin d, x i ∈ Set.Icc (origin i + (z i : ℝ) * h)
        (origin i + ((z i : ℝ) + 1) * h) }) :
    ∃ coverSet : Finset (Fin d → ℤ),
      { z : Fin d → ℤ | (C z ∩ M).Nonempty } ⊆ (coverSet : Set (Fin d → ℤ)) ∧
        (coverSet.card : ℝ) ≤
          (s : ℝ) * (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar := by
  classical
  rcases hM with ⟨_, hdStar_d, _, _, hcLo, hcLoHi, U, ψ, _, hMU, hbi, himg⟩
  have hcHi_nn : 0 ≤ cHi := hcLo.le.trans hcLoHi
  let N : ℕ := ⌈1 / h⌉₊
  have hN_pos : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by rw [one_div]; positivity)
  have hN_ge : 1 / h ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 2 / h := by
    have hlt : (N : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1h : 1 ≤ 1 / h := (one_le_div hh0).mpr hh1
    rw [show (2 : ℝ) / h = 2 * (1 / h) by ring]; linarith
  have hN_inv : (N : ℝ)⁻¹ ≤ h := by
    rw [inv_le_comm₀ (Nat.cast_pos.mpr hN_pos) hh0]; simpa [one_div] using hN_ge
  let center : (Fin dStar → Fin N) → EuclideanSpace ℝ (Fin dStar) :=
    fun q ↦ WithLp.toLp 2 fun j ↦ ((q j : ℝ) + 1 / 2) / N
  have hcenter_mem : ∀ q, center q ∈ unitCube dStar := fun q ↦
    mem_unitCube_iff.mpr fun j ↦ by
      have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hq1 : (q j : ℝ) + 1 ≤ N := by exact_mod_cast (q j).isLt
      exact ⟨by positivity, (div_le_one hN_pos_r).mpr (by linarith)⟩
  let R : ℝ := cHi * Real.sqrt (dStar : ℝ) / 2
  let box : Fin s → (Fin dStar → Fin N) → Finset (Fin d → ℤ) := fun l q ↦
    let y := ψ l (center q)
    Fintype.piFinset fun i : Fin d ↦
      Finset.Icc ⌈(y i - origin i) / h - R - 1⌉ ⌊(y i - origin i) / h + R⌋
  have hbox_card : ∀ l q, ((box l q).card : ℝ) ≤ (cHi * Real.sqrt (dStar : ℝ) + 2) ^ d := by
    intro l q; dsimp [box]; rw [Fintype.card_piFinset]; push_cast
    have ha_le : ∀ i : Fin d, (ψ l (center q) i - origin i) / h - R - 1 ≤
        (ψ l (center q) i - origin i) / h + R := fun _ ↦ by
      dsimp [R]; linarith [mul_nonneg hcHi_nn (Real.sqrt_nonneg (dStar : ℝ))]
    calc ∏ i : Fin d, ((Finset.Icc ⌈(ψ l (center q) i - origin i) / h - R - 1⌉
            ⌊(ψ l (center q) i - origin i) / h + R⌋).card : ℝ)
        ≤ ∏ _i : Fin d, (cHi * Real.sqrt (dStar : ℝ) + 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
            (card_grid_interval_range_le _ _ (ha_le i)).trans_eq (by dsimp [R]; ring)
      _ = (cHi * Real.sqrt (dStar : ℝ) + 2) ^ d := by simp
  let coverSet : Finset (Fin d → ℤ) :=
    (Finset.univ : Finset (Fin s × (Fin dStar → Fin N))).biUnion fun p ↦ box p.1 p.2
  refine ⟨coverSet, ?_, ?_⟩
  · intro z hz; rw [Set.mem_ofPred_eq] at hz
    obtain ⟨x, hxC, hxM⟩ := hz
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hMU hxM)
    have hxUl : x ∈ M ∩ U l := ⟨hxM, hl⟩
    rw [← himg l] at hxUl
    obtain ⟨t, ht_open, rfl⟩ := hxUl
    have ht_unit : t ∈ unitCube dStar := openUnitCube_subset_unitCube dStar ht_open
    let q : Fin dStar → Fin N := fun j ↦ ⟨min ⌊t j * (N : ℝ)⌋₊ (N - 1), by omega⟩
    have ht_close : ∀ j : Fin dStar, |t j - center q j| ≤ h / 2 := fun j ↦ by
      have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have ht0 : 0 ≤ t j := (mem_unitCube_iff.mp ht_unit j).1
      have ht1 : t j ≤ 1 := (mem_unitCube_iff.mp ht_unit j).2
      have hqj_le : ((q j : ℕ) : ℝ) / N ≤ t j := (div_le_iff₀ hN_pos_r).mpr
        ((by exact_mod_cast min_le_left ⌊t j * (N : ℝ)⌋₊ (N - 1) : ((q j : ℕ) : ℝ) ≤ _).trans
          (Nat.floor_le (by positivity)))
      have hqj_gt : t j ≤ (((q j : ℕ) : ℝ) + 1) / N := by
        rw [le_div_iff₀ hN_pos_r]
        by_cases hlt : ⌊t j * (N : ℝ)⌋₊ ≤ N - 1
        · rw [show (q j : ℕ) = ⌊t j * (N : ℝ)⌋₊ from min_eq_left hlt]
          exact (Nat.lt_floor_add_one (t j * (N : ℝ))).le
        · rw [show (q j : ℕ) = N - 1 from min_eq_right (by omega), Nat.cast_sub hN_pos,
            Nat.cast_one]
          linarith [mul_le_mul_of_nonneg_right ht1 hN_pos_r.le]
      have h1 : t j - ((q j : ℝ) + 1 / 2) / N = (t j - (q j : ℝ) / N) - 1 / (2 * (N : ℝ)) := by
        field_simp [hN_pos_r.ne']; ring
      have h2 : t j - ((q j : ℝ) + 1 / 2) / N =
          (t j - ((q j : ℝ) + 1) / N) + 1 / (2 * (N : ℝ)) := by
        field_simp [hN_pos_r.ne']; ring
      have hN2 : 1 / (2 * (N : ℝ)) ≤ h / 2 := by
        rw [show 1 / (2 * (N : ℝ)) = (N : ℝ)⁻¹ / 2 by ring]; linarith
      rw [show center q j = ((q j : ℝ) + 1 / 2) / N from rfl, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hnorm_t : ‖t - center q‖ ≤ Real.sqrt (dStar : ℝ) * (h / 2) := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ j : Fin dStar, ‖(t - center q) j‖ ^ 2 ≤ (dStar : ℝ) * (h / 2) ^ 2 :=
        (Finset.sum_le_sum (g := fun _ ↦ (h / 2) ^ 2) fun j _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          exact sq_le_sq' (abs_le.mp (ht_close j)).1 (abs_le.mp (ht_close j)).2).trans_eq
          (by simp)
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)])
    have hlip := ((biLipschitzOnWith_iff_se3de1 hcLo hcHi_nn (ψ l) (unitCube dStar)).mp (hbi l)
      t ht_unit (center q) (hcenter_mem q)).2
    have hdist_x : ‖ψ l t - ψ l (center q)‖ ≤ R * h :=
      hlip.trans ((mul_le_mul_of_nonneg_left hnorm_t hcHi_nn).trans_eq (by dsimp [R]; ring))
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨(l, q), Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_⟩
    have hxi := hC z hxC i
    have hcoord_diff : |ψ l t i - ψ l (center q) i| ≤ R * h := by
      have hle : ‖(ψ l t - ψ l (center q)) i‖ ≤ ‖ψ l t - ψ l (center q)‖ := PiLp.norm_apply_le _ i
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hle; exact hle.trans hdist_x
    obtain ⟨hd1, hd2⟩ := abs_le.mp hcoord_diff
    constructor
    · rw [Int.ceil_le]; refine le_of_mul_le_mul_right ?_ hh0
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hh0.ne', one_mul]; linarith [hxi.2]
    · rw [Int.le_floor]; refine le_of_mul_le_mul_right ?_ hh0
      rw [add_mul, div_mul_cancel₀ _ hh0.ne']; linarith [hxi.1]
  · have h2pow : (2 : ℝ) ^ dStar ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ one_le_two hdStar_d
    calc (coverSet.card : ℝ)
        ≤ ∑ p : Fin s × (Fin dStar → Fin N), ((box p.1 p.2).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin s × (Fin dStar → Fin N), (cHi * Real.sqrt (dStar : ℝ) + 2) ^ d :=
          Finset.sum_le_sum fun p _ ↦ hbox_card p.1 p.2
      _ = (s : ℝ) * (N : ℝ) ^ dStar * (cHi * Real.sqrt (dStar : ℝ) + 2) ^ d := by
          simp [Fintype.card_prod, mul_assoc]
      _ ≤ (s : ℝ) * (2 / h) ^ dStar * (cHi * Real.sqrt (dStar : ℝ) + 2) ^ d := by gcongr
      _ = (s : ℝ) * (2 : ℝ) ^ dStar * (cHi * Real.sqrt (dStar : ℝ) + 2) ^ d * (1 / h) ^ dStar := by
          rw [show (2 / h) = 2 * (1 / h) by ring, mul_pow]; ring
      _ ≤ (s : ℝ) * (2 : ℝ) ^ d * (cHi * Real.sqrt (dStar : ℝ) + 2) ^ d * (1 / h) ^ dStar := by
          gcongr
      _ = (s : ℝ) * (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar := by
          rw [mul_assoc (s : ℝ) ((2 : ℝ) ^ d) _, ← mul_pow]; congr 2; ring

/-- **Lemma 14 (`le14`, finset version)**: any finite set `Z` of side-`h` cubes meeting a
`d*`-dimensional Lipschitz manifold `M` has `Z.card ≤ s * (2 * cHi * √d* + 4)^d * (1/h)^{d*}`.
-/
theorem le14_finset {d dStar s : ℕ} {cLo cHi h : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsLipschitzManifold d dStar s cLo cHi M)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (origin : Fin d → ℝ)
    (C : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)))
    (hC : ∀ z : Fin d → ℤ, C z ⊆
      { x | ∀ i : Fin d, x i ∈ Set.Icc (origin i + (z i : ℝ) * h)
        (origin i + ((z i : ℝ) + 1) * h) })
    (Z : Finset (Fin d → ℤ)) (hZ : ∀ z ∈ Z, (C z ∩ M).Nonempty) :
    (Z.card : ℝ) ≤
      (s : ℝ) * (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar := by
  obtain ⟨coverSet, hsub, hcard⟩ := le14_coverFinset hM hh0 hh1 origin C hC
  exact (by exact_mod_cast Finset.card_le_card fun z hz ↦
    Finset.mem_coe.mp (hsub (hZ z hz)) : (Z.card : ℝ) ≤ coverSet.card).trans hcard

/-- **Lemma 14 (`le14`)**: number of side-`h` partition cubes intersecting a compact
`d*`-dimensional Lipschitz manifold `M` is at most `s * (2 * cHi * √d* + 4)^d * (1/h)^{d*}`. -/
theorem le14 {d dStar s : ℕ} {cLo cHi h : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsLipschitzManifold d dStar s cLo cHi M)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (origin : Fin d → ℝ)
    (C : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)))
    (hC : ∀ z : Fin d → ℤ, C z ⊆
      { x | ∀ i : Fin d, x i ∈ Set.Icc (origin i + (z i : ℝ) * h)
        (origin i + ((z i : ℝ) + 1) * h) }) :
    { z : Fin d → ℤ | (C z ∩ M).Nonempty }.Finite ∧
      (({ z : Fin d → ℤ | (C z ∩ M).Nonempty }.ncard : ℝ) ≤
        (s : ℝ) * (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar) := by
  classical
  obtain ⟨coverSet, hsub, hcard⟩ := le14_coverFinset hM hh0 hh1 origin C hC
  have hfin : { z : Fin d → ℤ | (C z ∩ M).Nonempty }.Finite := coverSet.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact (by exact_mod_cast Finset.card_le_card fun z hz ↦
    Finset.mem_coe.mp (hsub (hfin.mem_toFinset.mp hz)) :
    (hfin.toFinset.card : ℝ) ≤ coverSet.card).trans hcard

/-- Specialization of `le14` to the standard half-open `h`-grid `gridCube h`. -/
theorem le14_gridCube {d dStar s : ℕ} {cLo cHi h : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsLipschitzManifold d dStar s cLo cHi M)
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    { z : Fin d → ℤ | (gridCube h z ∩ M).Nonempty }.Finite ∧
      (({ z : Fin d → ℤ | (gridCube h z ∩ M).Nonempty }.ncard : ℝ) ≤
        (s : ℝ) * (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar) :=
  le14 hM hh0 hh1 (fun _ ↦ 0) (gridCube h) fun z x hx i ↦ by
    have hi := hx i; rw [zero_add, zero_add]; exact ⟨hi.1, hi.2.le⟩

/-- Explicit positive constant `c_le15(d, r, L, cHi, s)` in Lemma 15 (`le15`). -/
noncomputable def le15_const (d r L : ℕ) (cHi : ℝ) (s : ℕ) : ℝ :=
  2 * ((3 : ℝ) ^ d * (s : ℝ) * (2 * cHi * Real.sqrt (d : ℝ) + 4) ^ d * (2 : ℝ) ^ d *
    (d : ℝ) ^ d * ((r : ℝ) + 1) ^ (3 * L * d) * (2 : ℝ) ^ (L * d)) + 2

lemma le15_const_def (d r L : ℕ) (cHi : ℝ) (s : ℕ) :
    le15_const d r L cHi s =
      2 * ((3 : ℝ) ^ d * (s : ℝ) * (2 * cHi * Real.sqrt (d : ℝ) + 4) ^ d * (2 : ℝ) ^ d *
        (d : ℝ) ^ d * ((r : ℝ) + 1) ^ (3 * L * d) * (2 : ℝ) ^ (L * d)) + 2 := rfl

lemma le15_const_pos {cHi : ℝ} (hcHi : 0 ≤ cHi) (d r L s : ℕ) :
    0 < le15_const d r L cHi s := by
  rw [le15_const_def]; positivity

private lemma card_sampleGrid_le15 {d dStar s n : ℕ} {cLo cHi h : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsLipschitzManifold d dStar s cLo cHi M)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i : Fin n, x i ∈ deltaNeighborhood M (h / 2)) :
    let Z : Finset (Fin d → ℤ) := Finset.univ.image fun i : Fin n ↦ gridIndex h (x i)
    (Z.card : ℝ) ≤
      (3 : ℝ) ^ d * (s : ℝ) * (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar := by
  classical
  intro Z
  let Z_M : Finset (Fin d → ℤ) := Finset.univ.image fun i : Fin n ↦
    gridIndex h (Classical.choose (mem_deltaNeighborhood_iff.mp (hx i)))
  have hZ_M_meet : ∀ z' ∈ Z_M, (gridCube h z' ∩ M).Nonempty := by
    intro z' hz'; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz'
    exact ⟨_, mem_gridCube_gridIndex hh0 _,
      (Classical.choose_spec (mem_deltaNeighborhood_iff.mp (hx i))).1⟩
  have hZ_sub : Z ⊆ Z_M.biUnion fun z' ↦
      (Finset.univ : Finset (Fin d → Fin 3)).image fun δ i ↦ z' i + ((δ i : ℤ) - 1) := by
    intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    let y := Classical.choose (mem_deltaNeighborhood_iff.mp (hx i))
    have hy_spec := Classical.choose_spec (mem_deltaNeighborhood_iff.mp (hx i))
    have hcoord_diff : ∀ j : Fin d, |x i j - y j| ≤ h := fun j ↦ by
      have h1 : |x i j - y j| ≤ ‖x i - y‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x i - y) j
      linarith [hy_spec.2]
    have hgrid_x := mem_gridCube_gridIndex hh0 (x i)
    have hgrid_y := mem_gridCube_gridIndex hh0 y
    have hnear : ∀ j : Fin d, ∃ δj : Fin 3,
        gridIndex h (x i) j = gridIndex h y j + ((δj : ℤ) - 1) := fun j ↦ by
      obtain ⟨hd1, hd2⟩ := abs_le.mp (hcoord_diff j)
      have hz_lt1 : gridIndex h (x i) j < gridIndex h y j + 2 := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith [(hgrid_x j).1, (hgrid_y j).2] :
            (gridIndex h (x i) j : ℝ) * h < ((gridIndex h y j : ℝ) + 2) * h) hh0.le
      have hz_lt2 : gridIndex h y j < gridIndex h (x i) j + 2 := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (by linarith [(hgrid_y j).1, (hgrid_x j).2] :
            (gridIndex h y j : ℝ) * h < ((gridIndex h (x i) j : ℝ) + 2) * h) hh0.le
      let dnat : ℕ := (gridIndex h (x i) j - gridIndex h y j + 1).toNat
      exact ⟨⟨dnat, by dsimp [dnat]; omega⟩, by dsimp [dnat]; omega⟩
    choose δ hδ using hnear
    exact Finset.mem_biUnion.mpr ⟨gridIndex h y, Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.mem_image.mpr ⟨δ, Finset.mem_univ _, funext fun j ↦ (hδ j).symm⟩⟩
  have hle_ZM : (Z_M.card : ℝ) ≤
      (s : ℝ) * (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar :=
    le14_finset hM hh0 hh1 (fun _ ↦ 0) (gridCube h)
      (fun z x hx i ↦ by have hi := hx i; rw [zero_add, zero_add]; exact ⟨hi.1, hi.2.le⟩)
      Z_M hZ_M_meet
  have hnat : Z.card ≤ Z_M.card * 3 ^ d := by
    calc Z.card ≤ (Z_M.biUnion fun z' ↦ (Finset.univ : Finset (Fin d → Fin 3)).image
            fun δ i ↦ z' i + ((δ i : ℤ) - 1)).card := Finset.card_le_card hZ_sub
      _ ≤ ∑ _z' ∈ Z_M, ((Finset.univ : Finset (Fin d → Fin 3)).image _).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z' ∈ Z_M, 3 ^ d := Finset.sum_le_sum fun _ _ ↦ by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin d → Fin 3)))
      _ = Z_M.card * 3 ^ d := by simp
  calc (Z.card : ℝ) ≤ (3 : ℝ) ^ d * (Z_M.card : ℝ) := by
        have hreal : (Z.card : ℝ) ≤ (Z_M.card : ℝ) * (3 : ℝ) ^ d := by exact_mod_cast hnat
        linarith
    _ ≤ (3 : ℝ) ^ d * ((s : ℝ) * (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar) :=
        mul_le_mul_of_nonneg_left hle_ZM (by positivity)
    _ = (3 : ℝ) ^ d * (s : ℝ) * (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar := by
        ring

private lemma covering_exp_algebra_le15 {d dStar s L r k : ℕ} {cHi : ℝ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (hM_dsd : dStar ≤ d) (hcHi : 0 ≤ cHi)
    {A B C ε : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let h := stepLength d L r k A B C ε
    2 * ((k : ℝ) ^ d * ((3 : ℝ) ^ d * (s : ℝ) *
        (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar)) + 2 ≤
      le15_const d r L cHi s * (k : ℝ) ^ (3 * L * dStar + d) * A ^ dStar *
        B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k) := by
  intro h
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hh_pos : 0 < h := stepLength_pos hd hk hA hB hC hε
  have hfac_den : 1 ≤ ((k ! : ℝ) ^ (1 / (k : ℝ))) ^ dStar :=
    one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos k) (by positivity))
  have h1 : (2 : ℝ) ^ ((dStar : ℝ) / k) ≤ (2 : ℝ) ^ d := by
    rw [← Real.rpow_natCast (2 : ℝ) d]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk)).trans (by exact_mod_cast hM_dsd))
  have h2 : (d : ℝ) ^ dStar ≤ (d : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast hd) hM_dsd
  have h3 : (r + k : ℝ) ^ (3 * dStar * L) ≤
      ((r : ℝ) + 1) ^ (3 * L * d) * (k : ℝ) ^ (3 * L * dStar) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hpow_mono := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (r : ℝ) + 1)
      (Nat.mul_le_mul_left (3 * L) hM_dsd)
    rw [mul_right_comm 3 dStar L]
    exact ((pow_le_pow_left₀ (by positivity) (by nlinarith) _).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul_of_nonneg_right hpow_mono (by positivity))
  have h4 : (2 : ℝ) ^ (L * dStar * (((k : ℝ) - 1) / k)) ≤ (2 : ℝ) ^ (L * d) := by
    rw [← Real.rpow_natCast (2 : ℝ) (L * d)]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hkm1 : ((k : ℝ) - 1) / k ≤ 1 := by rw [div_le_one hk_pos]; linarith
    have hds_le : (dStar : ℝ) ≤ d := by exact_mod_cast hM_dsd
    push_cast
    exact (mul_le_mul_of_nonneg_left hkm1 (by positivity)).trans (by rw [mul_one]; gcongr)
  have h_bound_inv : (1 / h) ^ dStar ≤ (2 : ℝ) ^ d * (d : ℝ) ^ d * ((r : ℝ) + 1) ^ (3 * L * d) *
      (2 : ℝ) ^ (L * d) * (k : ℝ) ^ (3 * L * dStar) * A ^ dStar * B ^ ((L - 1) * dStar) *
      (C / ε) ^ ((dStar : ℝ) / k) := by
    dsimp [h]; rw [one_div_stepLength_pow_eq hd hk dStar hA hB hC hε]
    have hdiv1 : (2 : ℝ) ^ ((dStar : ℝ) / k) * (d : ℝ) ^ dStar /
        ((k ! : ℝ) ^ (1 / (k : ℝ))) ^ dStar ≤ (2 : ℝ) ^ d * (d : ℝ) ^ d :=
      (div_le_self (by positivity) hfac_den).trans
        (mul_le_mul h1 h2 (by positivity) (by positivity))
    calc _ ≤ ((2 : ℝ) ^ d * (d : ℝ) ^ d) * (((r : ℝ) + 1) ^ (3 * L * d) *
            (k : ℝ) ^ (3 * L * dStar) * (2 : ℝ) ^ (L * d) * A ^ dStar *
            B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k)) :=
          mul_le_mul hdiv1 (by gcongr) (by positivity) (by positivity)
      _ = _ := by ring
  have hsqrt : Real.sqrt (dStar : ℝ) ≤ Real.sqrt (d : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hM_dsd)
  have h1_prod : 1 ≤ (k : ℝ) ^ (3 * L * dStar + d) * A ^ dStar * B ^ ((L - 1) * dStar) *
      (C / ε) ^ ((dStar : ℝ) / k) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hk)) (one_le_pow₀ hA))
      (one_le_pow₀ hB)) (Real.one_le_rpow ((one_le_div hε).mpr (hε1.trans hC)) (by positivity))
  have hk_split : (k : ℝ) ^ d * (k : ℝ) ^ (3 * L * dStar) = (k : ℝ) ^ (3 * L * dStar + d) := by
    rw [← pow_add, add_comm]
  calc 2 * ((k : ℝ) ^ d * ((3 : ℝ) ^ d * (s : ℝ) *
          (2 * cHi * Real.sqrt (dStar : ℝ) + 4) ^ d * (1 / h) ^ dStar)) + 2
      ≤ 2 * ((k : ℝ) ^ d * ((3 : ℝ) ^ d * (s : ℝ) * (2 * cHi * Real.sqrt (d : ℝ) + 4) ^ d *
          ((2 : ℝ) ^ d * (d : ℝ) ^ d * ((r : ℝ) + 1) ^ (3 * L * d) * (2 : ℝ) ^ (L * d) *
            (k : ℝ) ^ (3 * L * dStar) * A ^ dStar * B ^ ((L - 1) * dStar) *
            (C / ε) ^ ((dStar : ℝ) / k)))) + 2 := by gcongr
    _ = 2 * ((3 : ℝ) ^ d * (s : ℝ) * (2 * cHi * Real.sqrt (d : ℝ) + 4) ^ d * (2 : ℝ) ^ d *
          (d : ℝ) ^ d * ((r : ℝ) + 1) ^ (3 * L * d) * (2 : ℝ) ^ (L * d)) *
          ((k : ℝ) ^ (3 * L * dStar + d) * A ^ dStar * B ^ ((L - 1) * dStar) *
            (C / ε) ^ ((dStar : ℝ) / k)) + 2 := by rw [← hk_split]; ring
    _ ≤ (2 * ((3 : ℝ) ^ d * (s : ℝ) * (2 * cHi * Real.sqrt (d : ℝ) + 4) ^ d * (2 : ℝ) ^ d *
          (d : ℝ) ^ d * ((r : ℝ) + 1) ^ (3 * L * d) * (2 : ℝ) ^ (L * d)) + 2) *
          ((k : ℝ) ^ (3 * L * dStar + d) * A ^ dStar * B ^ ((L - 1) * dStar) *
            (C / ε) ^ ((dStar : ℝ) / k)) := by linarith
    _ = le15_const d r L cHi s * (k : ℝ) ^ (3 * L * dStar + d) * A ^ dStar *
          B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k) := by rw [le15_const_def]; ring

/-- Manifold covering bound for `boundedSparseNetClass` (`le15` in sparse form). -/
theorem le15_of_sparse {d L r_n r k n dStar s : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hk : 1 ≤ k) {β A B C ε cLo cHi : ℝ} (hβ : 1 ≤ β) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : IsLipschitzManifold d dStar s cLo cHi M) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i : Fin n,
      x i ∈ deltaNeighborhood M (stepLength d L r k A B C ε / 2)) :
    empL1CoveringNumber ε (truncClass β (boundedSparseNetClass d L r_n r A B C)) x ≠ ⊤ ∧
      ((empL1CoveringNumber ε
        (truncClass β (boundedSparseNetClass d L r_n r A B C)) x).toNat : ℝ) ≤
        3 * (12 * Real.exp 1 * β / ε) ^
          (le15_const d r L cHi s * (k : ℝ) ^ (3 * L * dStar + d) * A ^ dStar *
            B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k)) := by
  let h := stepLength d L r k A B C ε
  let Z : Finset (Fin d → ℤ) := Finset.univ.image fun i : Fin n ↦ gridIndex h (x i)
  have hcov := approx_to_covering_le (r_n := r_n) hd hL hr hk hβ hA hB hC hε hε1 x Z
    fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨hcov.1, hcov.2.trans ?_⟩
  have ⟨_, hM_dsd, _, _, hcLo, hcLoHi, _⟩ := hM
  have hcardZ := card_sampleGrid_le15 hM (stepLength_pos hd hk hA hB hC hε)
    (stepLength_le_one hd hL hk hA hB hC hε hε1) x hx
  have hbase_ge := one_le_coverBase hβ hε hε1
  have halg := covering_exp_algebra_le15 (dStar := dStar) (s := s) (L := L) (r := r) (cHi := cHi)
    hd hk hM_dsd (hcLo.le.trans hcLoHi) hA hB hC hε hε1
  have h1 := mul_le_mul_of_nonneg_left hcardZ (by positivity : 0 ≤ (k : ℝ) ^ d)
  have hexp_le : 2 * (Z.card : ℝ) * (k : ℝ) ^ d + 2 ≤
      le15_const d r L cHi s * (k : ℝ) ^ (3 * L * dStar + d) * A ^ dStar *
        B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k) := by
    linarith [mul_comm (Z.card : ℝ) ((k : ℝ) ^ d)]
  gcongr

/-- **Repaired Lemma 15 (`le15`)**: manifold-supported empirical $L_1$ covering number bound on
`deltaNeighborhood M (stepLength d L r k A B C ε / 2)` for networks respecting a sparse mask
`mask` satisfying `IsActiveBoundedBy mask r` ( restored). -/
theorem le15 {d L r_n r k n dStar s : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hr : 1 ≤ r) (hk : 1 ≤ k)
    {mask : PruneMask L r_n} (hm : IsActiveBoundedBy mask r)
    {β A B C ε cLo cHi : ℝ} (hβ : 1 ≤ β) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {M : Set (EuclideanSpace ℝ (Fin d))}
    (hM : IsLipschitzManifold d dStar s cLo cHi M) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i : Fin n,
      x i ∈ deltaNeighborhood M (stepLength d L r k A B C ε / 2)) :
    empL1CoveringNumber ε (truncClass β (maskedBoundedNetClass (d := d) mask A B C)) x ≠ ⊤ ∧
      ((empL1CoveringNumber ε
        (truncClass β (maskedBoundedNetClass (d := d) mask A B C)) x).toNat : ℝ) ≤
        3 * (12 * Real.exp 1 * β / ε) ^
          (le15_const d r L cHi s * (k : ℝ) ^ (3 * L * dStar + d) * A ^ dStar *
            B ^ ((L - 1) * dStar) * (C / ε) ^ ((dStar : ℝ) / k)) :=
  empL1CoveringNumber_truncClass_masked_le hm x
    (le15_of_sparse (r_n := r_n) (k := k) hd hL hr hk hβ hA hB hC hε hε1 hM x hx)

end ManifoldCovering

end Papers.arxiv_2608_25743
