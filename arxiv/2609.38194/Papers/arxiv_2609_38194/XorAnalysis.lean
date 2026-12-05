module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenxuanyin Zou, Jiayang Ren, Qiangqiang
   Mao, Jing Liu, Marcus Lai, Yankai Cao, "A Moving-Horizon Approximate Branch-and-Reduce Method
   for Deep Classification Trees", arXiv:2609.38194 (v1), https://arxiv.org/abs/2609.38194.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2609_38194.MovingHorizon

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# XOR Failure of Greedy Splits and Reduction Immunity

This module formalizes the XOR-distractor probabilistic and realized dataset models, immediate
greedy misclassification-loss reduction, the greedy split failure theorem showing that `CART`
selects a noise feature rather than either informative XOR coordinate, depth-$2$ global optimality
and reduction immunity of `ABR` and `MHABR`, and the concrete $8$-sample and $16$-point planar
XOR topology benchmarks.

## Main declarations
- `Papers.arxiv_2609_38194.xorTarget`, `Papers.arxiv_2609_38194.xorDistractorPMF`,
  `Papers.arxiv_2609_38194.xorDistractorPMF_apply`,
  `Papers.arxiv_2609_38194.xorDistractorPMF_coord_eq_one`,
  `Papers.arxiv_2609_38194.IsXorDistractorDataset`,
  `Papers.arxiv_2609_38194.isXorDistractorDataset_isUnitScaled`: XOR target function, uniform
  Bernoulli XOR-distractor `PMF`, coordinate marginal probability $1/2$, and realized binary
  dataset predicate.
- `Papers.arxiv_2609_38194.greedyLossReduction`, `Papers.arxiv_2609_38194.classCount`,
  `Papers.arxiv_2609_38194.IsClassBalanced`,
  `Papers.arxiv_2609_38194.two_mul_leafOptimalLoss_eq_sub_abs_classCount_diff`,
  `Papers.arxiv_2609_38194.two_mul_greedyLossReduction_eq`,
  `Papers.arxiv_2609_38194.greedy_split_failure`: immediate loss reduction formula,
  class-balance characterization, and failure of greedy misclassification `CART`.
- `Papers.arxiv_2609_38194.exists_xor_zero_split`,
  `Papers.arxiv_2609_38194.xor_reduction_immunity`: depth-$2$ exact zero-loss root split and
  reduction immunity of `ABR` and `MHABR` for all depths $d \ge 2$.
- `Papers.arxiv_2609_38194.xorEightSampleDataset`,
  `Papers.arxiv_2609_38194.xorEightSampleDataset_benchmark`,
  `Papers.arxiv_2609_38194.xorTopologyFigureDataset`,
  `Papers.arxiv_2609_38194.xorTopologyFigureDataset_benchmark`: intended-domain $8$-sample
  $3$-feature witness and $16$-point planar XOR topology benchmark.

## Source correspondence
Corresponds to `arXiv:2609.38194v1` (`main.tex:807-827` and
`appendix.tex:371-588`):
- `\label{LLPapprox}`, `\label{appXOR}`: `xorTarget`, `xorDistractorPMF`, `IsXorDistractorDataset`.
- `\label{def:xor}`: `xorTarget`, `xorDistractorPMF`, `xorDistractorPMF_apply`,
  `xorDistractorPMF_coord_eq_one`, `IsXorDistractorDataset`.
- `\label{thm:greedy_failure}`: `greedyLossReduction`, `classCount`, `IsClassBalanced`,
  `two_mul_leafOptimalLoss_eq_sub_abs_classCount_diff`, `two_mul_greedyLossReduction_eq`,
  `greedy_split_failure`.
- `\label{fig:xor_topology}`: `xorTopologyFigureDataset`, `xorTopologyFigureDataset_benchmark`.
- `\label{thm:xor_reduction_immunity}`: `exists_xor_zero_split`, `xor_reduction_immunity`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_38194

open BinaryDecisionTree
open scoped ENNReal

/-! ### XOR-Distractor Data Distribution and Realized Datasets -/

section XorModel

/-- Binary XOR target $y = x^0 \oplus x^1$ on $\{0, 1\}^p$ for $p \ge 2$. -/
def xorTarget (p : ℕ) (hp : 2 ≤ p) (x : Fin p → Fin 2) : Fin 2 :=
  x ⟨0, by omega⟩ + x ⟨1, by omega⟩

lemma xorTarget_def (p : ℕ) (hp : 2 ≤ p) (x : Fin p → Fin 2) :
    xorTarget p hp x = x ⟨0, by omega⟩ + x ⟨1, by omega⟩ := by rfl

@[simp] lemma xorTarget_eq_zero_iff (p : ℕ) (hp : 2 ≤ p) (x : Fin p → Fin 2) :
    xorTarget p hp x = 0 ↔ x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := by
  rw [xorTarget_def]
  rcases x ⟨0, by omega⟩ with ⟨_ | _ | m, hm⟩ <;>
    rcases x ⟨1, by omega⟩ with ⟨_ | _ | k, hk⟩ <;> simp <;> omega

@[simp] lemma xorTarget_eq_one_iff (p : ℕ) (hp : 2 ≤ p) (x : Fin p → Fin 2) :
    xorTarget p hp x = 1 ↔ x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := by
  rw [xorTarget_def]
  rcases x ⟨0, by omega⟩ with ⟨_ | _ | m, hm⟩ <;>
    rcases x ⟨1, by omega⟩ with ⟨_ | _ | k, hk⟩ <;> simp <;> omega

private lemma fin_two_eq_zero_or_one : ∀ c : Fin 2, c = 0 ∨ c = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Joint `PMF` of the XOR-distractor distribution over $(x, y) \in \{0, 1\}^p \times \{0, 1\}$,
drawing $x$ uniformly over $\{0, 1\}^p$ (independent Bernoulli$(1/2)$ coordinates) with
deterministic label $y = x^0 \oplus x^1$. -/
noncomputable def xorDistractorPMF (p : ℕ) (hp : 2 ≤ p) : PMF ((Fin p → Fin 2) × Fin 2) :=
  (PMF.ofFintype (fun _ : Fin p → Fin 2 ↦ ((2 : ℝ≥0∞)⁻¹) ^ p) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_pow])).map (fun x ↦ (x, xorTarget p hp x))

lemma xorDistractorPMF_def (p : ℕ) (hp : 2 ≤ p) :
    xorDistractorPMF p hp = (PMF.ofFintype (fun _ : Fin p → Fin 2 ↦ ((2 : ℝ≥0∞)⁻¹) ^ p) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_pow])).map (fun x ↦ (x, xorTarget p hp x)) := by rfl

/-- Pointwise evaluation of `xorDistractorPMF` at $(x, y) \in \{0, 1\}^p \times \{0, 1\}$. -/
theorem xorDistractorPMF_apply (p : ℕ) (hp : 2 ≤ p) (x : Fin p → Fin 2) (y : Fin 2) :
    xorDistractorPMF p hp (x, y) = if y = xorTarget p hp x then ((2 : ℝ≥0∞)⁻¹) ^ p else 0 := by
  rw [xorDistractorPMF_def, PMF.map_apply]
  rw [tsum_eq_single x]
  · simp [PMF.ofFintype_apply]
  · intro x' hx'
    have hne : (x, y) ≠ (x', xorTarget p hp x') := fun h ↦ hx' (congrArg Prod.fst h).symm
    simp [hne]

/-- Coordinate marginal probability of `xorDistractorPMF` taking value `c : Fin 2` on feature `a`
equals `2⁻¹`. -/
theorem xorDistractorPMF_coord_apply (p : ℕ) (hp : 2 ≤ p) (a : Fin p) (c : Fin 2) :
    ((xorDistractorPMF p hp).map (fun xy ↦ xy.1 a)) c = (2 : ℝ≥0∞)⁻¹ := by
  have hcard : (Finset.univ.filter (fun x : Fin p → Fin 2 ↦ x a = c)).card = 2 ^ (p - 1) := by
    have heq : (Finset.univ.filter (fun x : Fin p → Fin 2 ↦ x a = c)).card =
        Fintype.card ({b : Fin p // b ≠ a} → Fin 2) := by
      refine Finset.card_bij (fun x _ b ↦ x b.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ hfun
        rw [Finset.mem_filter] at hx₁ hx₂
        funext b
        by_cases hba : b = a
        · subst hba; rw [hx₁.2, hx₂.2]
        · exact congrFun hfun ⟨b, hba⟩
      · intro g _
        refine ⟨fun b ↦ if hba : b = a then c else g ⟨b, hba⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        funext ⟨b, hba⟩
        simp [hba]
    rw [heq, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl (fun b : Fin p ↦ b = a), Fintype.card_fin, Fintype.card_unique]
  rw [xorDistractorPMF_def, PMF.map_comp, PMF.map_apply]
  simp only [Function.comp_def, PMF.ofFintype_apply]
  rw [tsum_eq_sum (s := Finset.univ) fun x hx ↦ (hx (Finset.mem_univ x)).elim]
  simp_rw [@eq_comm (Fin 2) c _]
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero, hcard]
  have hp1 : 1 ≤ p := by omega
  calc ((2 ^ (p - 1) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ p
      = (2 : ℝ≥0∞) ^ (p - 1) * ((2 : ℝ≥0∞)⁻¹) ^ ((p - 1) + 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Nat.sub_add_cancel hp1]
    _ = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) ^ (p - 1) * (2 : ℝ≥0∞)⁻¹ := by
        rw [pow_succ, mul_pow]; ring
    _ = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- Every coordinate marginal $P(x^a = 1)$ under `xorDistractorPMF` equals $1/2$. -/
theorem xorDistractorPMF_coord_eq_one (p : ℕ) (hp : 2 ≤ p) (a : Fin p) :
    ((xorDistractorPMF p hp).map (fun xy ↦ xy.1 a)) 1 = (2 : ℝ≥0∞)⁻¹ :=
  xorDistractorPMF_coord_apply p hp a 1

/-- Realized finite-sample predicate for an XOR-distractor dataset: every feature entry lies in
$\{0, 1\}$, and label $y_i = 0$ holds iff $x_i^0 = x_i^1$ (equivalently $y_i = x_i^0 \oplus x_i^1$
in `Fin 2`). -/
def IsXorDistractorDataset {n p : ℕ} (hp : 2 ≤ p) (D : Dataset n p (Fin 2)) : Prop :=
  ∀ i : Fin n, (∀ a : Fin p, D.features i a = 0 ∨ D.features i a = 1) ∧
    (D.labels i = 0 ↔ D.features i ⟨0, by omega⟩ = D.features i ⟨1, by omega⟩)

lemma isXorDistractorDataset_def {n p : ℕ} (hp : 2 ≤ p) (D : Dataset n p (Fin 2)) :
    IsXorDistractorDataset hp D = (∀ i : Fin n, (∀ a : Fin p, D.features i a = 0 ∨
      D.features i a = 1) ∧ (D.labels i = 0 ↔
        D.features i ⟨0, by omega⟩ = D.features i ⟨1, by omega⟩)) := by rfl

@[simp] lemma isXorDistractorDataset_iff {n p : ℕ} {hp : 2 ≤ p} {D : Dataset n p (Fin 2)} :
    IsXorDistractorDataset hp D ↔ ∀ i : Fin n, (∀ a : Fin p, D.features i a = 0 ∨
      D.features i a = 1) ∧ (D.labels i = 0 ↔
        D.features i ⟨0, by omega⟩ = D.features i ⟨1, by omega⟩) := by rfl

/-- Every realized XOR-distractor dataset is unit-scaled in $[0, 1]^p$. -/
theorem isXorDistractorDataset_isUnitScaled {n p : ℕ} {hp : 2 ≤ p} {D : Dataset n p (Fin 2)}
    (hxor : IsXorDistractorDataset hp D) : D.IsUnitScaled := by
  rw [Dataset.isUnitScaled_iff]
  intro i a
  rcases (hxor i).1 a with h | h <;> rw [h] <;> norm_num

end XorModel

/-! ### Immediate Greedy Loss Reduction, Class Balance, and Greedy Split Failure -/

section GreedyFailure

/-- Immediate misclassification-loss reduction
$\Delta V_0(\mathcal{I}, a, k) = V_0(\mathcal{I}) -
(V_0(\mathcal{I}_{[0, k]}^a) + V_0(\mathcal{I}_{[k, n_a]}^a))$ achieved by splitting $\mathcal{I}$
on feature $a$ at index $k$. -/
noncomputable def greedyLossReduction {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n))
    (a : Fin p) (k : ℕ) : ℕ :=
  leafOptimalLoss D I - greedySplitScore D I a k

lemma greedyLossReduction_def {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n))
    (a : Fin p) (k : ℕ) :
    greedyLossReduction D I a k = leafOptimalLoss D I - greedySplitScore D I a k := by rfl

@[simp] lemma greedyLossReduction_empty {n p : ℕ} (D : Dataset n p (Fin 2)) (a : Fin p) (k : ℕ) :
    greedyLossReduction D ∅ a k = 0 := by
  rw [greedyLossReduction_def, leafOptimalLoss_empty, greedySplitScore_empty]

@[simp] lemma greedyLossReduction_zero {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n))
    (a : Fin p) : greedyLossReduction D I a 0 = 0 := by
  rw [greedyLossReduction_def, greedySplitScore_zero, Nat.sub_self]

@[simp] lemma greedyLossReduction_numDistinctValues {n p : ℕ} (D : Dataset n p (Fin 2))
    (I : Finset (Fin n)) (a : Fin p) :
    greedyLossReduction D I a (numDistinctValues D I a) = 0 := by
  rw [greedyLossReduction_def, greedySplitScore_numDistinctValues, Nat.sub_self]

lemma greedyLossReduction_eq_zero_iff {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n))
    (a : Fin p) (k : ℕ) :
    greedyLossReduction D I a k = 0 ↔ greedySplitScore D I a k = leafOptimalLoss D I := by
  have hle := greedySplitScore_le_leafOptimalLoss D I a k
  rw [greedyLossReduction_def]
  omega

lemma zero_lt_greedyLossReduction_iff {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n))
    (a : Fin p) (k : ℕ) :
    0 < greedyLossReduction D I a k ↔ greedySplitScore D I a k < leafOptimalLoss D I := by
  have hle := greedySplitScore_le_leafOptimalLoss D I a k
  rw [greedyLossReduction_def]
  omega

/-- Number $n_c(\mathcal{I}) = |\{i \in \mathcal{I} \mid y_i = c\}|$ of samples in $\mathcal{I}$
carrying binary class label $c \in \mathrm{Fin}\,2$. -/
def classCount {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n)) (c : Fin 2) : ℕ :=
  (I.filter (fun i ↦ D.labels i = c)).card

lemma classCount_def {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n)) (c : Fin 2) :
    classCount D I c = (I.filter (fun i ↦ D.labels i = c)).card := by rfl

@[simp] lemma classCount_empty {n p : ℕ} (D : Dataset n p (Fin 2)) (c : Fin 2) :
    classCount D ∅ c = 0 := by simp [classCount_def]

lemma classCount_add_classCount {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n)) :
    classCount D I 0 + classCount D I 1 = I.card := by
  rw [classCount_def, classCount_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
    rcases fin_two_eq_zero_or_one (D.labels i) with h | h
    · exact Or.inl ⟨hi, h⟩
    · exact Or.inr ⟨hi, h⟩
  · rw [Finset.disjoint_left]; intro i hi0 hi1
    rw [Finset.mem_filter] at hi0 hi1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact h01 (hi0.2.symm.trans hi1.2)

private lemma constLoss_zero_eq_classCount_one {n p : ℕ} (D : Dataset n p (Fin 2))
    (I : Finset (Fin n)) : constLoss D I 0 = classCount D I 1 := by
  rw [constLoss_apply, classCount_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases fin_two_eq_zero_or_one (D.labels i) with h | h <;> rw [h]
  · simp
  · simp [zeroOneLoss_apply]

private lemma constLoss_one_eq_classCount_zero {n p : ℕ} (D : Dataset n p (Fin 2))
    (I : Finset (Fin n)) : constLoss D I 1 = classCount D I 0 := by
  rw [constLoss_apply, classCount_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases fin_two_eq_zero_or_one (D.labels i) with h | h <;> rw [h]
  · simp [zeroOneLoss_apply]
  · simp

lemma leafOptimalLoss_eq_min_classCount {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n)) :
    leafOptimalLoss D I = min (classCount D I 0) (classCount D I 1) := by
  refine le_antisymm ?_ ?_
  · rw [le_min_iff, ← constLoss_one_eq_classCount_zero, ← constLoss_zero_eq_classCount_one]
    exact ⟨leafOptimalLoss_le_constLoss D I 1, leafOptimalLoss_le_constLoss D I 0⟩
  · obtain ⟨c, hc⟩ := exists_constLoss_eq_leafOptimalLoss D I
    rw [← hc]
    rcases fin_two_eq_zero_or_one c with rfl | rfl
    · rw [constLoss_zero_eq_classCount_one]; exact Nat.min_le_right _ _
    · rw [constLoss_one_eq_classCount_zero]; exact Nat.min_le_left _ _

lemma classCount_leftChild_add_rightChild {n p : ℕ} (D : Dataset n p (Fin 2))
    (I : Finset (Fin n)) (a : Fin p) (k : ℕ) (c : Fin 2) :
    classCount D (leftChildSamples D I a k) c + classCount D (rightChildSamples D I a k) c =
      classCount D I c := by
  rw [classCount_def, classCount_def, classCount_def, ← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Finset.filter_union, leftChildSamples_union_rightChildSamples]
  · exact (disjoint_leftChildSamples_rightChildSamples D I a k).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Class-balance predicate on binary-labeled sample set $\mathcal{I}$:
$n_0(\mathcal{I}) = n_1(\mathcal{I})$. -/
def IsClassBalanced {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n)) : Prop :=
  classCount D I 0 = classCount D I 1

lemma isClassBalanced_def {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n)) :
    IsClassBalanced D I = (classCount D I 0 = classCount D I 1) := by rfl

@[simp] lemma isClassBalanced_iff {n p : ℕ} {D : Dataset n p (Fin 2)} {I : Finset (Fin n)} :
    IsClassBalanced D I ↔ classCount D I 0 = classCount D I 1 := by rfl

lemma isClassBalanced_empty {n p : ℕ} (D : Dataset n p (Fin 2)) :
    IsClassBalanced D ∅ := by simp

/-- Exact leaf-loss identity $2 V_0(\mathcal{I}) = |\mathcal{I}| - |n_1(\mathcal{I}) -
n_0(\mathcal{I})|$ for binary classification. -/
theorem two_mul_leafOptimalLoss_eq_sub_abs_classCount_diff {n p : ℕ} (D : Dataset n p (Fin 2))
    (I : Finset (Fin n)) :
    2 * leafOptimalLoss D I =
      I.card - Int.natAbs ((classCount D I 1 : ℤ) - (classCount D I 0 : ℤ)) := by
  rw [leafOptimalLoss_eq_min_classCount, ← classCount_add_classCount D I]
  set c0 := classCount D I 0
  set c1 := classCount D I 1
  rcases le_total c0 c1 with hle | hle
  · have hsub : (c1 : ℤ) - (c0 : ℤ) = ((c1 - c0 : ℕ) : ℤ) := by omega
    rw [Nat.min_eq_left hle, hsub, Int.natAbs_natCast]; omega
  · have hsub : (c1 : ℤ) - (c0 : ℤ) = -((c0 - c1 : ℕ) : ℤ) := by omega
    rw [Nat.min_eq_right hle, hsub, Int.natAbs_neg, Int.natAbs_natCast]; omega

/-- Immediate greedy loss-reduction formula when the parent node $\mathcal{I}$ is class-balanced:
$2 \Delta V_0(\mathcal{I}, a, k) = |n_{L,1} - n_{L,0}| + |n_{R,1} - n_{R,0}|$. -/
theorem two_mul_greedyLossReduction_eq {n p : ℕ} {D : Dataset n p (Fin 2)} {I : Finset (Fin n)}
    (hbal : IsClassBalanced D I) (a : Fin p) (k : ℕ) :
    2 * greedyLossReduction D I a k =
      Int.natAbs ((classCount D (leftChildSamples D I a k) 1 : ℤ) -
        (classCount D (leftChildSamples D I a k) 0 : ℤ)) +
      Int.natAbs ((classCount D (rightChildSamples D I a k) 1 : ℤ) -
        (classCount D (rightChildSamples D I a k) 0 : ℤ)) := by
  have hle := greedySplitScore_le_leafOptimalLoss D I a k
  have hpar := two_mul_leafOptimalLoss_eq_sub_abs_classCount_diff D I
  rw [isClassBalanced_iff.mp hbal, sub_self, Int.natAbs_zero, Nat.sub_zero] at hpar
  have hL := two_mul_leafOptimalLoss_eq_sub_abs_classCount_diff D (leftChildSamples D I a k)
  have hR := two_mul_leafOptimalLoss_eq_sub_abs_classCount_diff D (rightChildSamples D I a k)
  have hcard : (leftChildSamples D I a k).card + (rightChildSamples D I a k).card = I.card := by
    rw [← Finset.card_union_of_disjoint (disjoint_leftChildSamples_rightChildSamples D I a k),
      leftChildSamples_union_rightChildSamples]
  have hbdL : Int.natAbs ((classCount D (leftChildSamples D I a k) 1 : ℤ) -
      (classCount D (leftChildSamples D I a k) 0 : ℤ)) ≤ (leftChildSamples D I a k).card := by
    rw [← classCount_add_classCount D (leftChildSamples D I a k)]; omega
  have hbdR : Int.natAbs ((classCount D (rightChildSamples D I a k) 1 : ℤ) -
      (classCount D (rightChildSamples D I a k) 0 : ℤ)) ≤ (rightChildSamples D I a k).card := by
    rw [← classCount_add_classCount D (rightChildSamples D I a k)]; omega
  rw [greedyLossReduction_def, greedySplitScore_def]
  omega

private lemma isClassBalanced_sdiff {n p : ℕ} {D : Dataset n p (Fin 2)} {I J : Finset (Fin n)}
    (hsub : J ⊆ I) (hI : IsClassBalanced D I) (hJ : IsClassBalanced D J) :
    IsClassBalanced D (I \ J) := by
  have hsplit (c : Fin 2) : classCount D (I \ J) c + classCount D J c = classCount D I c := by
    rw [classCount_def, classCount_def, classCount_def, ← Finset.card_union_of_disjoint]
    · congr 1; rw [← Finset.filter_union, Finset.sdiff_union_of_subset hsub]
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      exact (Finset.mem_sdiff.mp hi1.1).2 hi2.1
  rw [isClassBalanced_iff] at hI hJ ⊢
  have h0 := hsplit 0; have h1 := hsplit 1
  omega

private lemma isClassBalanced_children_of_binary_split {n p : ℕ} {D : Dataset n p (Fin 2)}
    (hp : 2 ≤ p) (hxor : IsXorDistractorDataset hp D) {I : Finset (Fin n)}
    (hbal : IsClassBalanced D I) {a : Fin p}
    (hbin : IsClassBalanced D (I.filter fun i ↦ D.features i a = 0)) (k : ℕ) :
    IsClassBalanced D (leftChildSamples D I a k) ∧
      IsClassBalanced D (rightChildSamples D I a k) := by
  let θ := candidateThreshold D I a k
  have hR_comp : rightChildSamples D I a k = I \ leftChildSamples D I a k := by
    ext i; simp only [rightChildSamples_eq_filter, leftChildSamples_eq_filter, Finset.mem_sdiff,
      Finset.mem_filter]
    constructor
    · rintro ⟨hi, hgt⟩; exact ⟨hi, fun ⟨_, hle⟩ ↦ not_le_of_gt hgt hle⟩
    · rintro ⟨hi, hnot⟩; exact ⟨hi, lt_of_not_ge fun hle ↦ hnot ⟨hi, hle⟩⟩
  have hL_bal : IsClassBalanced D (leftChildSamples D I a k) := by
    by_cases h0 : θ < 0
    · have hL : leftChildSamples D I a k = ∅ := by
        rw [leftChildSamples_eq_filter, Finset.filter_eq_empty_iff]
        intro i _
        rcases (hxor i).1 a with h | h <;> rw [h] <;> change ¬ (_ ≤ θ) <;> linarith
      rw [hL]; exact isClassBalanced_empty D
    · by_cases h1 : 1 ≤ θ
      · have hL : leftChildSamples D I a k = I := by
          rw [leftChildSamples_eq_filter, Finset.filter_eq_self]
          intro i _
          rcases (hxor i).1 a with h | h <;> rw [h] <;> change _ ≤ θ <;> linarith
        rw [hL]; exact hbal
      · have hL : leftChildSamples D I a k = I.filter (fun i ↦ D.features i a = 0) := by
          ext i; rw [leftChildSamples_eq_filter, Finset.mem_filter, Finset.mem_filter]
          refine and_congr_right fun _ ↦ ?_
          rcases (hxor i).1 a with h | h <;> rw [h] <;>
            exact ⟨fun hle ↦ by linarith, fun heq ↦ by linarith⟩
        rw [hL]; exact hbin
  refine ⟨hL_bal, ?_⟩
  rw [hR_comp]
  exact isClassBalanced_sdiff (by rw [leftChildSamples_eq_filter]; exact Finset.filter_subset _ I)
    hbal hL_bal

/-- Failure of greedy misclassification `CART` on an XOR-distractor dataset: if the root sample
set $\mathcal{I}$ is class-balanced and remains balanced under splitting on either informative
coordinate $a \in \{0, 1\}$, while some feature $h$ has a candidate split $k_h \in \mathcal{K}^h$
leaving at least one child unbalanced, then every split on $a \in \{0, 1\}$ has zero immediate loss
reduction, $(h, k_h)$ has strictly positive loss reduction, and `cartBestSplit` selects a feature
with index $\ge 2$ rather than $0$ or $1$. -/
theorem greedy_split_failure {n p : ℕ} [NeZero p] {D : Dataset n p (Fin 2)} (hp : 2 ≤ p)
    (hxor : IsXorDistractorDataset hp D) {I : Finset (Fin n)} (hbal : IsClassBalanced D I)
    (hbal_inf : ∀ a ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin p)),
      IsClassBalanced D (I.filter fun i ↦ D.features i a = 0))
    {h : Fin p} {kh : ℕ} (hkh : kh ∈ candidateIndices D I h)
    (hunbal : ¬ IsClassBalanced D (leftChildSamples D I h kh) ∨
      ¬ IsClassBalanced D (rightChildSamples D I h kh)) :
    (∀ a ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin p)), ∀ k ∈ candidateIndices D I a,
      greedyLossReduction D I a k = 0 ∧ greedySplitScore D I a k = leafOptimalLoss D I) ∧
    (0 < greedyLossReduction D I h kh ∧ greedySplitScore D I h kh < leafOptimalLoss D I) ∧
    (2 ≤ (cartBestSplit D I).1.1 ∧ (cartBestSplit D I).1 ≠ ⟨0, by omega⟩ ∧
      (cartBestSplit D I).1 ≠ ⟨1, by omega⟩) := by
  have hinf : ∀ a ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin p)),
      ∀ k ∈ candidateIndices D I a,
        greedyLossReduction D I a k = 0 ∧ greedySplitScore D I a k = leafOptimalLoss D I := by
    intro a ha k _
    obtain ⟨hL, hR⟩ := isClassBalanced_children_of_binary_split hp hxor hbal (hbal_inf a ha) k
    have h2 := two_mul_greedyLossReduction_eq hbal a k
    rw [isClassBalanced_iff.mp hL, isClassBalanced_iff.mp hR, sub_self, sub_self,
      Int.natAbs_zero, add_zero] at h2
    have hred : greedyLossReduction D I a k = 0 := by omega
    exact ⟨hred, (greedyLossReduction_eq_zero_iff D I a k).mp hred⟩
  have hpos : 0 < greedyLossReduction D I h kh := by
    have h2 := two_mul_greedyLossReduction_eq hbal h kh
    rcases hunbal with hunL | hunR
    · have hne : (classCount D (leftChildSamples D I h kh) 1 : ℤ) -
          (classCount D (leftChildSamples D I h kh) 0 : ℤ) ≠ 0 := by
        intro heq; apply hunL; rw [isClassBalanced_iff]; omega
      have habs : 0 < Int.natAbs ((classCount D (leftChildSamples D I h kh) 1 : ℤ) -
          (classCount D (leftChildSamples D I h kh) 0 : ℤ)) := Int.natAbs_pos.mpr hne
      omega
    · have hne : (classCount D (rightChildSamples D I h kh) 1 : ℤ) -
          (classCount D (rightChildSamples D I h kh) 0 : ℤ) ≠ 0 := by
        intro heq; apply hunR; rw [isClassBalanced_iff]; omega
      have habs : 0 < Int.natAbs ((classCount D (rightChildSamples D I h kh) 1 : ℤ) -
          (classCount D (rightChildSamples D I h kh) 0 : ℤ)) := Int.natAbs_pos.mpr hne
      omega
  have hlt_score : greedySplitScore D I h kh < leafOptimalLoss D I :=
    (zero_lt_greedyLossReduction_iff D I h kh).mp hpos
  have hne0 : (cartBestSplit D I).1 ≠ ⟨0, by omega⟩ :=
    cartBestSplit_fst_ne_of_exists_lt D I hkh fun k hk ↦ by
      rw [(hinf ⟨0, by omega⟩ (Set.mem_insert _ _) k hk).2]; exact hlt_score
  have hne1 : (cartBestSplit D I).1 ≠ ⟨1, by omega⟩ :=
    cartBestSplit_fst_ne_of_exists_lt D I hkh fun k hk ↦ by
      rw [(hinf ⟨1, by omega⟩ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) k hk).2]
      exact hlt_score
  have hge2 : 2 ≤ (cartBestSplit D I).1.1 := by
    by_contra hlt2
    have hcases : (cartBestSplit D I).1.1 = 0 ∨ (cartBestSplit D I).1.1 = 1 := by omega
    rcases hcases with h0 | h1
    · exact hne0 (Fin.ext h0)
    · exact hne1 (Fin.ext h1)
  exact ⟨hinf, ⟨hpos, hlt_score⟩, ⟨hge2, hne0, hne1⟩⟩

end GreedyFailure

/-! ### Depth-2 Separation and Reduction Immunity -/

section ReductionImmunity

/-- Existence of a depth-$2$ root split with zero split optimal loss on any realized XOR-distractor
dataset: splitting first on feature `0` at the midpoint threshold `1 / 2` yields pure depth-$1$
subproblems solvable with zero loss by splitting on feature `1`. -/
theorem exists_xor_zero_split {n p : ℕ} (hp : 2 ≤ p) {D : Dataset n p (Fin 2)}
    (hxor : IsXorDistractorDataset hp D) (I : Finset (Fin n)) :
    ∃ kStar ∈ candidateIndices D I ⟨0, by omega⟩,
      splitOptimalLoss D 2 I ⟨0, by omega⟩ kStar = 0 := by
  let a₀ : Fin p := ⟨0, by omega⟩
  let a₁ : Fin p := ⟨1, by omega⟩
  obtain ⟨kStar, hkStar, hk_iff⟩ := exists_mem_candidateIndices_le_iff D I a₀ (1 / 2 : ℝ)
  let TL := AxisAlignedTree.joinSubtrees a₁ (1 / 2 : ℝ)
    (AxisAlignedTree.constTree 0 a₁ (0 : ℝ) (0 : Fin 2))
    (AxisAlignedTree.constTree 0 a₁ (0 : ℝ) (1 : Fin 2))
  let TR := AxisAlignedTree.joinSubtrees a₁ (1 / 2 : ℝ)
    (AxisAlignedTree.constTree 0 a₁ (0 : ℝ) (1 : Fin 2))
    (AxisAlignedTree.constTree 0 a₁ (0 : ℝ) (0 : Fin 2))
  have hTL_loss : empiricalLoss D (leftChildSamples D I a₀ kStar) TL = 0 := by
    rw [empiricalLoss_apply, Finset.sum_eq_zero_iff]
    intro i hi
    rw [leftChildSamples_eq_filter, Finset.mem_filter] at hi
    have hx0_le : D.features i a₀ ≤ 1 / 2 := (hk_iff i hi.1).mpr hi.2
    have hx0 : D.features i a₀ = 0 := by
      rcases (hxor i).1 a₀ with h | h
      · exact h
      · exfalso; rw [h] at hx0_le; norm_num at hx0_le
    have heval : TL.eval (D.features i) = D.labels i := by
      dsimp only [TL]
      have hD : (AxisAlignedTree.constTree 0 a₁ (0 : ℝ) (0 : Fin 2)).depth =
          (AxisAlignedTree.constTree 0 a₁ (0 : ℝ) (1 : Fin 2)).depth := rfl
      rw [AxisAlignedTree.eval_joinSubtrees hD]
      rcases (hxor i).1 a₁ with hx1 | hx1
      · have hle : D.features i a₁ ≤ 1 / 2 := by rw [hx1]; norm_num
        simp only [hle, ↓reduceIte, AxisAlignedTree.eval_constTree]
        exact ((hxor i).2.mpr (hx0.trans hx1.symm)).symm
      · have hnle : ¬ (D.features i a₁ ≤ 1 / 2) := by rw [hx1]; norm_num
        simp only [hnle, ↓reduceIte, AxisAlignedTree.eval_constTree]
        have hne : D.labels i ≠ 0 := fun h0 ↦ by
          have h01 := (hxor i).2.mp h0
          rw [hx0, hx1] at h01; norm_num at h01
        rcases fin_two_eq_zero_or_one (D.labels i) with h | h
        · exact absurd h hne
        · exact h.symm
    rw [heval, zeroOneLoss_self]
  have hTR_loss : empiricalLoss D (rightChildSamples D I a₀ kStar) TR = 0 := by
    rw [empiricalLoss_apply, Finset.sum_eq_zero_iff]
    intro i hi
    rw [rightChildSamples_eq_filter, Finset.mem_filter] at hi
    have hx0_nle : ¬ (D.features i a₀ ≤ 1 / 2) := fun hle ↦
      not_le_of_gt hi.2 ((hk_iff i hi.1).mp hle)
    have hx0 : D.features i a₀ = 1 := by
      rcases (hxor i).1 a₀ with h | h
      · exfalso; apply hx0_nle; rw [h]; norm_num
      · exact h
    have heval : TR.eval (D.features i) = D.labels i := by
      dsimp only [TR]
      have hD : (AxisAlignedTree.constTree 0 a₁ (0 : ℝ) (1 : Fin 2)).depth =
          (AxisAlignedTree.constTree 0 a₁ (0 : ℝ) (0 : Fin 2)).depth := rfl
      rw [AxisAlignedTree.eval_joinSubtrees hD]
      rcases (hxor i).1 a₁ with hx1 | hx1
      · have hle : D.features i a₁ ≤ 1 / 2 := by rw [hx1]; norm_num
        simp only [hle, ↓reduceIte, AxisAlignedTree.eval_constTree]
        have hne : D.labels i ≠ 0 := fun h0 ↦ by
          have h01 := (hxor i).2.mp h0
          rw [hx0, hx1] at h01; norm_num at h01
        rcases fin_two_eq_zero_or_one (D.labels i) with h | h
        · exact absurd h hne
        · exact h.symm
      · have hnle : ¬ (D.features i a₁ ≤ 1 / 2) := by rw [hx1]; norm_num
        simp only [hnle, ↓reduceIte, AxisAlignedTree.eval_constTree]
        exact ((hxor i).2.mpr (hx0.trans hx1.symm)).symm
    rw [heval, zeroOneLoss_self]
  have hoptL : optimalLoss D 1 (leftChildSamples D I a₀ kStar) = 0 :=
    Nat.eq_zero_of_le_zero ((optimalLoss_le_empiricalLoss D _ (by rfl : TL.depth = 1)).trans
      hTL_loss.le)
  have hoptR : optimalLoss D 1 (rightChildSamples D I a₀ kStar) = 0 :=
    Nat.eq_zero_of_le_zero ((optimalLoss_le_empiricalLoss D _ (by rfl : TR.depth = 1)).trans
      hTR_loss.le)
  exact ⟨kStar, hkStar, by rw [splitOptimalLoss_succ, hoptL, hoptR]⟩

/-- Depth-$2$ separation and reduction immunity on any realized XOR-distractor dataset: for every
depth $d \ge 2$ and both `useReduction = false` and `useReduction = true`, `ABR` and `MHABR`
return zero training loss (matching global optimality $V_d(\mathcal{I}) = 0$), and whenever `CART`
returns positive training loss, both `MHABR` and `ABR` strictly outperform `CART`. -/
theorem xor_reduction_immunity {n p : ℕ} [NeZero p] (hp : 2 ≤ p) {D : Dataset n p (Fin 2)}
    (hxor : IsXorDistractorDataset hp D) (I : Finset (Fin n)) (useReduction : Bool) {d : ℕ}
    (hd : 2 ≤ d) :
    abrLoss D useReduction I d = 0 ∧ mhabrLoss D useReduction I d = 0 ∧
      optimalLoss D d I = 0 ∧
      (0 < cartLoss D I d →
        mhabrLoss D useReduction I d < cartLoss D I d ∧
        abrLoss D useReduction I d < cartLoss D I d) := by
  obtain ⟨kStar, hkStar, hzero⟩ := exists_xor_zero_split hp hxor I
  have habr : abrLoss D useReduction I d = 0 :=
    abrLoss_eq_zero_of_exists_zero_split D useReduction I hd ⟨0, by omega⟩ hkStar hzero
  have hmhabr : mhabrLoss D useReduction I d = 0 :=
    mhabrLoss_eq_zero_of_exists_zero_split D useReduction I hd ⟨0, by omega⟩ hkStar hzero
  have hopt : optimalLoss D d I = 0 :=
    Nat.eq_zero_of_le_zero ((optimalLoss_le_abrLoss D useReduction I d).trans habr.le)
  exact ⟨habr, hmhabr, hopt, fun hpos ↦ ⟨hmhabr ▸ hpos, habr ▸ hpos⟩⟩

end ReductionImmunity

/-! ### Concrete Intended-Domain Benchmarks and Figure 4 XOR Topology -/

section ConcreteBenchmarks

/-- Eight-sample, three-feature XOR-distractor dataset
`(0,0,0):0, (0,0,0):0, (1,1,0):0, (1,1,1):0, (0,1,0):1, (0,1,1):1, (1,0,1):1, (1,0,1):1`
with two informative XOR coordinates ($0, 1$) and one spurious noise coordinate ($2$). -/
def xorEightSampleDataset : Dataset 8 3 (Fin 2) where
  features i a := match i.1, a.1 with
    | 0, _ => 0
    | 1, _ => 0
    | 2, 0 => 1 | 2, 1 => 1 | 2, _ => 0
    | 3, _ => 1
    | 4, 1 => 1 | 4, _ => 0
    | 5, 0 => 0 | 5, _ => 1
    | 6, 1 => 0 | 6, _ => 1
    | 7, 1 => 0 | 7, _ => 1
    | _, _ => 0
  labels i := if i.1 < 4 then 0 else 1

private lemma sort_pair_eq {a b : ℝ} (hab : a < b) : ({a, b} : Finset ℝ).sort (· ≤ ·) = [a, b] := by
  rw [Finset.sort_insert (r := (· ≤ ·)) (fun x hx ↦ ?_) (by simp [hab.ne]), Finset.sort_singleton]
  simp only [Finset.mem_singleton] at hx
  rw [hx]; exact hab.le

private lemma classCount_eq_of_filter_eq {n p : ℕ} (D : Dataset n p (Fin 2)) (I : Finset (Fin n))
    (c : Fin 2) {S : Finset (Fin n)} (hS : I.filter (fun i ↦ D.labels i = c) = S) :
    classCount D I c = S.card := by
  rw [classCount_def, hS]

private lemma fin_eight_cases (P : Fin 8 → Prop)
    (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3)
    (p4 : P 4) (p5 : P 5) (p6 : P 6) (p7 : P 7) :
    ∀ i : Fin 8, P i
  | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2 | ⟨3, _⟩ => p3
  | ⟨4, _⟩ => p4 | ⟨5, _⟩ => p5 | ⟨6, _⟩ => p6 | ⟨7, _⟩ => p7

private lemma fin_three_cases (P : Fin 3 → Prop)
    (p0 : P 0) (p1 : P 1) (p2 : P 2) : ∀ a : Fin 3, P a
  | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2

private lemma fin_sixteen_cases (P : Fin 16 → Prop)
    (p0 : P ⟨0, by omega⟩) (p1 : P ⟨1, by omega⟩) (p2 : P ⟨2, by omega⟩)
    (p3 : P ⟨3, by omega⟩) (p4 : P ⟨4, by omega⟩) (p5 : P ⟨5, by omega⟩)
    (p6 : P ⟨6, by omega⟩) (p7 : P ⟨7, by omega⟩) (p8 : P ⟨8, by omega⟩)
    (p9 : P ⟨9, by omega⟩) (p10 : P ⟨10, by omega⟩) (p11 : P ⟨11, by omega⟩)
    (p12 : P ⟨12, by omega⟩) (p13 : P ⟨13, by omega⟩) (p14 : P ⟨14, by omega⟩)
    (p15 : P ⟨15, by omega⟩) : ∀ i : Fin 16, P i
  | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2 | ⟨3, _⟩ => p3
  | ⟨4, _⟩ => p4 | ⟨5, _⟩ => p5 | ⟨6, _⟩ => p6 | ⟨7, _⟩ => p7
  | ⟨8, _⟩ => p8 | ⟨9, _⟩ => p9 | ⟨10, _⟩ => p10 | ⟨11, _⟩ => p11
  | ⟨12, _⟩ => p12 | ⟨13, _⟩ => p13 | ⟨14, _⟩ => p14 | ⟨15, _⟩ => p15
  | ⟨_ + 16, h⟩ => absurd h (by omega)

private lemma one_le_optimalLoss_one_of_pairs {n p : ℕ} [NeZero p] (D : Dataset n p (Fin 2))
    (S : Finset (Fin n))
    (h : ∀ a : Fin p, ∃ i ∈ S, ∃ j ∈ S, D.features i a = D.features j a ∧ D.labels i ≠ D.labels j) :
    1 ≤ optimalLoss D 1 S := by
  obtain ⟨a, k, _, hsplit⟩ := exists_root_split_eq_optimalLoss D S (le_refl 1)
  obtain ⟨i, hi, j, hj, hfeq, hlne⟩ := h a
  rw [← hsplit, splitOptimalLoss_succ, optimalLoss_zero, optimalLoss_zero]
  rcases le_or_gt (D.features i a) (candidateThreshold D S a k) with hle | hgt
  · have hiL : i ∈ leftChildSamples D S a k := by
      rw [leftChildSamples_eq_filter, Finset.mem_filter]; exact ⟨hi, hle⟩
    have hjL : j ∈ leftChildSamples D S a k := by
      rw [leftChildSamples_eq_filter, Finset.mem_filter]; exact ⟨hj, hfeq ▸ hle⟩
    obtain ⟨c, hc⟩ := exists_constLoss_eq_leafOptimalLoss D (leftChildSamples D S a k)
    have hsum : 1 ≤ constLoss D (leftChildSamples D S a k) c := by
      rw [constLoss_apply]
      by_cases hci : D.labels i = c
      · have hcj : D.labels j ≠ c := fun h' ↦ hlne (hci.trans h'.symm)
        exact (zeroOneLoss_of_ne hcj).symm.le.trans
          (Finset.single_le_sum (f := fun x ↦ zeroOneLoss (D.labels x) c)
            (fun _ _ ↦ Nat.zero_le _) hjL)
      · exact (zeroOneLoss_of_ne hci).symm.le.trans
          (Finset.single_le_sum (f := fun x ↦ zeroOneLoss (D.labels x) c)
            (fun _ _ ↦ Nat.zero_le _) hiL)
    rw [hc] at hsum; omega
  · have hiR : i ∈ rightChildSamples D S a k := by
      rw [rightChildSamples_eq_filter, Finset.mem_filter]; exact ⟨hi, hgt⟩
    have hjR : j ∈ rightChildSamples D S a k := by
      rw [rightChildSamples_eq_filter, Finset.mem_filter]; exact ⟨hj, hfeq ▸ hgt⟩
    obtain ⟨c, hc⟩ := exists_constLoss_eq_leafOptimalLoss D (rightChildSamples D S a k)
    have hsum : 1 ≤ constLoss D (rightChildSamples D S a k) c := by
      rw [constLoss_apply]
      by_cases hci : D.labels i = c
      · have hcj : D.labels j ≠ c := fun h' ↦ hlne (hci.trans h'.symm)
        exact (zeroOneLoss_of_ne hcj).symm.le.trans
          (Finset.single_le_sum (f := fun x ↦ zeroOneLoss (D.labels x) c)
            (fun _ _ ↦ Nat.zero_le _) hjR)
      · exact (zeroOneLoss_of_ne hci).symm.le.trans
          (Finset.single_le_sum (f := fun x ↦ zeroOneLoss (D.labels x) c)
            (fun _ _ ↦ Nat.zero_le _) hiR)
    rw [hc] at hsum; omega

/-- Concrete $8$-sample, $3$-feature witness (`xorEightSampleDataset`) jointly demonstrating
realized binary XOR-distractor structure, unit scaling, root and feature-$0$/$1$ class balance,
unbalanced noise feature $2$ at split $k = 1$, greedy failure of `CART` (`cartBestSplit = (2, 1)`,
`cartLoss ... 2 = 2 > 0`), and zero-loss global optimality of `ABR` and `MHABR` with candidate
reduction enabled. -/
theorem xorEightSampleDataset_benchmark :
    IsXorDistractorDataset (by omega) xorEightSampleDataset ∧
      xorEightSampleDataset.IsUnitScaled ∧
      IsClassBalanced xorEightSampleDataset Finset.univ ∧
      (∀ a ∈ ({0, 1} : Set (Fin 3)), ∀ k ∈ candidateIndices xorEightSampleDataset Finset.univ a,
        IsClassBalanced xorEightSampleDataset
          (leftChildSamples xorEightSampleDataset Finset.univ a k) ∧
        IsClassBalanced xorEightSampleDataset
          (rightChildSamples xorEightSampleDataset Finset.univ a k) ∧
        greedyLossReduction xorEightSampleDataset Finset.univ a k = 0) ∧
      (¬ IsClassBalanced xorEightSampleDataset
          (leftChildSamples xorEightSampleDataset Finset.univ 2 1) ∧
        ¬ IsClassBalanced xorEightSampleDataset
          (rightChildSamples xorEightSampleDataset Finset.univ 2 1) ∧
        0 < greedyLossReduction xorEightSampleDataset Finset.univ 2 1) ∧
      cartBestSplit xorEightSampleDataset Finset.univ = (2, 1) ∧
      cartLoss xorEightSampleDataset Finset.univ 2 = 2 ∧
      0 < cartLoss xorEightSampleDataset Finset.univ 2 ∧
      abrLoss xorEightSampleDataset true Finset.univ 2 = 0 ∧
      mhabrLoss xorEightSampleDataset true Finset.univ 2 = 0 := by
  have hxor : IsXorDistractorDataset (by omega) xorEightSampleDataset := by
    rw [isXorDistractorDataset_iff]
    refine fin_eight_cases (fun i ↦ (∀ a : Fin 3, xorEightSampleDataset.features i a = 0 ∨
        xorEightSampleDataset.features i a = 1) ∧
        (xorEightSampleDataset.labels i = 0 ↔
          xorEightSampleDataset.features i ⟨0, by omega⟩ =
            xorEightSampleDataset.features i ⟨1, by omega⟩))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      refine ⟨fin_three_cases _ ?_ ?_ ?_, ?_⟩ <;>
      simp [xorEightSampleDataset]
  have hunit : xorEightSampleDataset.IsUnitScaled := isXorDistractorDataset_isUnitScaled hxor
  have hbal_univ : IsClassBalanced xorEightSampleDataset Finset.univ := by
    rw [isClassBalanced_iff,
      classCount_eq_of_filter_eq xorEightSampleDataset Finset.univ 0
        (S := {0, 1, 2, 3}) (by decide),
      classCount_eq_of_filter_eq xorEightSampleDataset Finset.univ 1
        (S := {4, 5, 6, 7}) (by decide)]
    decide
  have hleaf_univ : leafOptimalLoss xorEightSampleDataset Finset.univ = 4 := by
    rw [leafOptimalLoss_eq_min_classCount,
      classCount_eq_of_filter_eq xorEightSampleDataset Finset.univ 0
        (S := {0, 1, 2, 3}) (by decide),
      classCount_eq_of_filter_eq xorEightSampleDataset Finset.univ 1
        (S := {4, 5, 6, 7}) (by decide)]
    decide
  have hbal0 : IsClassBalanced xorEightSampleDataset
      (Finset.univ.filter fun i ↦ xorEightSampleDataset.features i 0 = 0) := by
    have hfilt : (Finset.univ.filter fun i ↦ xorEightSampleDataset.features i 0 = 0) =
        {0, 1, 4, 5} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine fin_eight_cases (fun i ↦
          xorEightSampleDataset.features i 0 = 0 ↔ i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i <;>
        (dsimp only [xorEightSampleDataset]; simp)
    rw [hfilt, isClassBalanced_iff,
      classCount_eq_of_filter_eq xorEightSampleDataset {0, 1, 4, 5} 0 (S := {0, 1}) (by decide),
      classCount_eq_of_filter_eq xorEightSampleDataset {0, 1, 4, 5} 1 (S := {4, 5}) (by decide)]
    decide
  have hbal1 : IsClassBalanced xorEightSampleDataset
      (Finset.univ.filter fun i ↦ xorEightSampleDataset.features i 1 = 0) := by
    have hfilt : (Finset.univ.filter fun i ↦ xorEightSampleDataset.features i 1 = 0) =
        {0, 1, 6, 7} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine fin_eight_cases (fun i ↦
          xorEightSampleDataset.features i 1 = 0 ↔ i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i <;>
        (dsimp only [xorEightSampleDataset]; simp)
    rw [hfilt, isClassBalanced_iff,
      classCount_eq_of_filter_eq xorEightSampleDataset {0, 1, 6, 7} 0 (S := {0, 1}) (by decide),
      classCount_eq_of_filter_eq xorEightSampleDataset {0, 1, 6, 7} 1 (S := {6, 7}) (by decide)]
    decide
  have himg2 : (Finset.univ : Finset (Fin 8)).image
      (fun i ↦ xorEightSampleDataset.features i 2) = {0, 1} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      refine fin_eight_cases (fun i ↦ xorEightSampleDataset.features i 2 = 0 ∨
          xorEightSampleDataset.features i 2 = 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i <;>
        simp [xorEightSampleDataset]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
  have hnum2 : numDistinctValues xorEightSampleDataset Finset.univ 2 = 2 := by
    rw [numDistinctValues_def, himg2, Finset.card_pair (by norm_num)]
  have hvals2 : distinctFeatureValues xorEightSampleDataset Finset.univ 2 = [0, 1] := by
    rw [distinctFeatureValues_def, himg2]; exact sort_pair_eq (by norm_num)
  have hthresh21 : candidateThreshold xorEightSampleDataset Finset.univ 2 1 = 1 / 2 := by
    rw [candidateThreshold_def, extendedFeatureValue_def, extendedFeatureValue_def, hvals2]
    norm_num
  have hL21 : leftChildSamples xorEightSampleDataset Finset.univ 2 1 = {0, 1, 2, 4} := by
    ext i; rw [leftChildSamples_eq_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      hthresh21]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine fin_eight_cases (fun i ↦
        xorEightSampleDataset.features i 2 ≤ 1 / 2 ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
    all_goals dsimp only [xorEightSampleDataset]; simp
    all_goals norm_num
  have hR21 : rightChildSamples xorEightSampleDataset Finset.univ 2 1 = {3, 5, 6, 7} := by
    ext i; rw [rightChildSamples_eq_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      hthresh21]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine fin_eight_cases (fun i ↦
        1 / 2 < xorEightSampleDataset.features i 2 ↔ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
    all_goals dsimp only [xorEightSampleDataset]; simp
    all_goals norm_num
  have hunL21 :
      ¬ IsClassBalanced xorEightSampleDataset
          (leftChildSamples xorEightSampleDataset Finset.univ 2 1) := by
    rw [hL21, isClassBalanced_iff,
      classCount_eq_of_filter_eq xorEightSampleDataset {0, 1, 2, 4} 0 (S := {0, 1, 2}) (by decide),
      classCount_eq_of_filter_eq xorEightSampleDataset {0, 1, 2, 4} 1 (S := {4}) (by decide)]
    decide
  have hunR21 :
      ¬ IsClassBalanced xorEightSampleDataset
          (rightChildSamples xorEightSampleDataset Finset.univ 2 1) := by
    rw [hR21, isClassBalanced_iff,
      classCount_eq_of_filter_eq xorEightSampleDataset {3, 5, 6, 7} 0 (S := {3}) (by decide),
      classCount_eq_of_filter_eq xorEightSampleDataset {3, 5, 6, 7} 1 (S := {5, 6, 7}) (by decide)]
    decide
  have hscore21 : greedySplitScore xorEightSampleDataset Finset.univ 2 1 = 2 := by
    rw [greedySplitScore_def, hL21, hR21, leafOptimalLoss_eq_min_classCount,
      leafOptimalLoss_eq_min_classCount,
      classCount_eq_of_filter_eq xorEightSampleDataset {0, 1, 2, 4} 0 (S := {0, 1, 2}) (by decide),
      classCount_eq_of_filter_eq xorEightSampleDataset {0, 1, 2, 4} 1 (S := {4}) (by decide),
      classCount_eq_of_filter_eq xorEightSampleDataset {3, 5, 6, 7} 0 (S := {3}) (by decide),
      classCount_eq_of_filter_eq xorEightSampleDataset {3, 5, 6, 7} 1 (S := {5, 6, 7}) (by decide)]
    decide
  have hred21 : 0 < greedyLossReduction xorEightSampleDataset Finset.univ 2 1 := by
    rw [zero_lt_greedyLossReduction_iff, hscore21, hleaf_univ]; omega
  have hinf_bal : ∀ a ∈ ({0, 1} : Set (Fin 3)),
      ∀ k ∈ candidateIndices xorEightSampleDataset Finset.univ a,
        IsClassBalanced xorEightSampleDataset
          (leftChildSamples xorEightSampleDataset Finset.univ a k) ∧
        IsClassBalanced xorEightSampleDataset
          (rightChildSamples xorEightSampleDataset Finset.univ a k) ∧
        greedyLossReduction xorEightSampleDataset Finset.univ a k = 0 := by
    intro a ha k _
    have hbin : IsClassBalanced xorEightSampleDataset
        (Finset.univ.filter fun i ↦ xorEightSampleDataset.features i a = 0) := by
      rcases ha with rfl | rfl
      · exact hbal0
      · exact hbal1
    obtain ⟨hL, hR⟩ := isClassBalanced_children_of_binary_split (by omega) hxor hbal_univ hbin k
    have h2 := two_mul_greedyLossReduction_eq hbal_univ a k
    rw [isClassBalanced_iff.mp hL, isClassBalanced_iff.mp hR, sub_self, sub_self,
      Int.natAbs_zero, add_zero] at h2
    exact ⟨hL, hR, by omega⟩
  have hbest : cartBestSplit xorEightSampleDataset Finset.univ = (2, 1) := by
    rw [cartBestSplit_eq_iff]
    have h21_mem : 1 ∈ candidateIndices xorEightSampleDataset Finset.univ 2 := by
      rw [mem_candidateIndices_iff, hnum2]; omega
    have hscore_other : ∀ a' : Fin 3, ∀ k' ∈ candidateIndices xorEightSampleDataset Finset.univ a',
        (a' ≠ 2 ∨ k' ≠ 1) → 2 < greedySplitScore xorEightSampleDataset Finset.univ a' k' := by
      refine fin_three_cases (fun a' ↦ ∀ k' ∈ candidateIndices xorEightSampleDataset Finset.univ a',
          (a' ≠ 2 ∨ k' ≠ 1) → 2 < greedySplitScore xorEightSampleDataset Finset.univ a' k')
        ?_ ?_ ?_
      · intro k' hk' _
        have hred0 := (hinf_bal 0 (Set.mem_insert _ _) k' hk').2.2
        rw [(greedyLossReduction_eq_zero_iff xorEightSampleDataset Finset.univ 0 k').mp hred0,
          hleaf_univ]
        omega
      · intro k' hk' _
        have hred0 := (hinf_bal 1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)) k' hk').2.2
        rw [(greedyLossReduction_eq_zero_iff xorEightSampleDataset Finset.univ 1 k').mp hred0,
          hleaf_univ]
        omega
      · intro k' hk' hne
        rw [mem_candidateIndices_iff, hnum2] at hk'
        rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 by omega) with rfl | rfl | rfl
        · rw [greedySplitScore_zero, hleaf_univ]; omega
        · rcases hne with hne | hne <;> exact absurd rfl hne
        · have hscore22 : greedySplitScore xorEightSampleDataset Finset.univ 2 2 = 4 := by
            have heq := congrArg (greedySplitScore xorEightSampleDataset Finset.univ 2) hnum2
            rw [← heq, greedySplitScore_numDistinctValues, hleaf_univ]
          rw [hscore22]; omega
    refine ⟨h21_mem, fun a' k' hk' ↦ ?_, fun a' k' hk' hle ↦ ?_⟩
    · by_cases h21 : a' = 2 ∧ k' = 1
      · rw [h21.1, h21.2]
      · rw [hscore21]; exact (hscore_other a' k' hk' (not_and_or.mp h21)).le
    · have h21 : a' = 2 ∧ k' = 1 := by
        by_contra hne
        have hlt := hscore_other a' k' hk' (not_and_or.mp hne)
        rw [hscore21] at hle; omega
      exact Or.inr ⟨h21.1.symm, h21.2.symm.le⟩
  have hoptL : optimalLoss xorEightSampleDataset 1 {0, 1, 2, 4} = 1 := by
    refine le_antisymm ?_ ?_
    · let T := AxisAlignedTree.constTree 1 (0 : Fin 3) (0 : ℝ) (0 : Fin 2)
      have hloss : empiricalLoss xorEightSampleDataset {0, 1, 2, 4} T = 1 := by
        rw [empiricalLoss_apply]
        simp_rw [show ∀ i : Fin 8, T.eval (xorEightSampleDataset.features i) = 0 from
          fun _ ↦ AxisAlignedTree.eval_constTree _ _ _ _ _]
        rw [← constLoss_apply, constLoss_zero_eq_classCount_one,
          classCount_eq_of_filter_eq xorEightSampleDataset {0, 1, 2, 4} 1 (S := {4}) (by decide)]
        decide
      exact (optimalLoss_le_empiricalLoss xorEightSampleDataset {0, 1, 2, 4}
        (rfl : T.depth = 1)).trans hloss.le
    · refine one_le_optimalLoss_one_of_pairs xorEightSampleDataset {0, 1, 2, 4} ?_
      refine fin_three_cases (fun a ↦ ∃ i ∈ ({0, 1, 2, 4} : Finset (Fin 8)),
          ∃ j ∈ ({0, 1, 2, 4} : Finset (Fin 8)),
            xorEightSampleDataset.features i a = xorEightSampleDataset.features j a ∧
            xorEightSampleDataset.labels i ≠ xorEightSampleDataset.labels j) ?_ ?_ ?_
      · exact ⟨⟨0, by omega⟩, by decide, ⟨4, by omega⟩, by decide, rfl, by decide⟩
      · exact ⟨⟨2, by omega⟩, by decide, ⟨4, by omega⟩, by decide, rfl, by decide⟩
      · exact ⟨⟨0, by omega⟩, by decide, ⟨4, by omega⟩, by decide, rfl, by decide⟩
  have hoptR : optimalLoss xorEightSampleDataset 1 {3, 5, 6, 7} = 1 := by
    refine le_antisymm ?_ ?_
    · let T := AxisAlignedTree.constTree 1 (0 : Fin 3) (0 : ℝ) (1 : Fin 2)
      have hloss : empiricalLoss xorEightSampleDataset {3, 5, 6, 7} T = 1 := by
        rw [empiricalLoss_apply]
        simp_rw [show ∀ i : Fin 8, T.eval (xorEightSampleDataset.features i) = 1 from
          fun _ ↦ AxisAlignedTree.eval_constTree _ _ _ _ _]
        rw [← constLoss_apply, constLoss_one_eq_classCount_zero,
          classCount_eq_of_filter_eq xorEightSampleDataset {3, 5, 6, 7} 0 (S := {3}) (by decide)]
        decide
      exact (optimalLoss_le_empiricalLoss xorEightSampleDataset {3, 5, 6, 7}
        (rfl : T.depth = 1)).trans hloss.le
    · refine one_le_optimalLoss_one_of_pairs xorEightSampleDataset {3, 5, 6, 7} ?_
      refine fin_three_cases (fun a ↦ ∃ i ∈ ({3, 5, 6, 7} : Finset (Fin 8)),
          ∃ j ∈ ({3, 5, 6, 7} : Finset (Fin 8)),
            xorEightSampleDataset.features i a = xorEightSampleDataset.features j a ∧
            xorEightSampleDataset.labels i ≠ xorEightSampleDataset.labels j) ?_ ?_ ?_
      · exact ⟨⟨3, by omega⟩, by decide, ⟨6, by omega⟩, by decide, rfl, by decide⟩
      · exact ⟨⟨3, by omega⟩, by decide, ⟨5, by omega⟩, by decide, rfl, by decide⟩
      · exact ⟨⟨3, by omega⟩, by decide, ⟨5, by omega⟩, by decide, rfl, by decide⟩
  have hcart2 : cartLoss xorEightSampleDataset Finset.univ 2 = 2 := by
    rw [cartLoss_succ, hbest, hL21, hR21, cartLoss_one_eq_optimalLoss, cartLoss_one_eq_optimalLoss,
      hoptL, hoptR]
  obtain ⟨habr, hmhabr, _, _⟩ :=
    xor_reduction_immunity (by omega) hxor Finset.univ true (le_refl 2)
  exact ⟨hxor, hunit, hbal_univ, hinf_bal, ⟨hunL21, hunR21, hred21⟩, hbest, hcart2,
    hcart2.symm ▸ by decide, habr, hmhabr⟩

/-- Sixteen-point planar XOR dataset: quadrants II and IV contain points
$(-1.2, 1.2), (-1.5, 0.8), (-0.8, 1.5), (-1.0, 1.0)$ and
$(1.2, -1.2), (1.5, -0.8), (0.8, -1.5), (1.0, -1.0)$ with class label $0$, while quadrants I and
III contain $(1.2, 1.2), (1.5, 0.8), (0.8, 1.5), (1.0, 1.0)$ and
$(-1.2, -1.2), (-1.5, -0.8), (-0.8, -1.5), (-1.0, -1.0)$ with class label $1$. -/
noncomputable def xorTopologyFigureDataset : Dataset 16 2 (Fin 2) where
  features i a := match i.1, a.1 with
    | 0, 0 => -6 / 5 | 0, _ => 6 / 5
    | 1, 0 => -3 / 2 | 1, _ => 4 / 5
    | 2, 0 => -4 / 5 | 2, _ => 3 / 2
    | 3, 0 => -1     | 3, _ => 1
    | 4, 0 => 6 / 5  | 4, _ => -6 / 5
    | 5, 0 => 3 / 2  | 5, _ => -4 / 5
    | 6, 0 => 4 / 5  | 6, _ => -3 / 2
    | 7, 0 => 1      | 7, _ => -1
    | 8, 0 => 6 / 5  | 8, _ => 6 / 5
    | 9, 0 => 3 / 2  | 9, _ => 4 / 5
    | 10, 0 => 4 / 5 | 10, _ => 3 / 2
    | 11, 0 => 1     | 11, _ => 1
    | 12, 0 => -6 / 5 | 12, _ => -6 / 5
    | 13, 0 => -3 / 2 | 13, _ => -4 / 5
    | 14, 0 => -4 / 5 | 14, _ => -3 / 2
    | 15, 0 => -1    | 15, _ => -1
    | _, _ => 0
  labels i := if i.1 < 8 then 0 else 1

private lemma isClassBalanced_of_involution {n p : ℕ} (D : Dataset n p (Fin 2)) (S : Finset (Fin n))
    (σ : Fin n → Fin n) (hσ_inv : ∀ i, σ (σ i) = i) (hσ_mem : ∀ i ∈ S, σ i ∈ S)
    (hσ_lbl : ∀ i, D.labels (σ i) ≠ D.labels i) : IsClassBalanced D S := by
  rw [isClassBalanced_iff, classCount_def, classCount_def]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun i j _ _ hij ↦ ?_)
    (fun j hj ↦ ?_)
  · rw [Finset.mem_filter] at hi ⊢
    refine ⟨hσ_mem i hi.1, ?_⟩
    rcases fin_two_eq_zero_or_one (D.labels (σ i)) with h | h
    · exact absurd (h.trans hi.2.symm) (hσ_lbl i)
    · exact h
  · have := congrArg σ hij; rwa [hσ_inv, hσ_inv] at this
  · rw [Finset.mem_filter] at hj
    refine ⟨σ j, Finset.mem_filter.mpr ⟨hσ_mem j hj.1, ?_⟩, hσ_inv j⟩
    rcases fin_two_eq_zero_or_one (D.labels (σ j)) with h | h
    · exact h
    · exact absurd (h.trans hj.2.symm) (hσ_lbl j)

private def figFlip0 : Fin 16 → Fin 16
  | ⟨0, _⟩ => 12 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 14 | ⟨3, _⟩ => 15
  | ⟨4, _⟩ => 8  | ⟨5, _⟩ => 9  | ⟨6, _⟩ => 10 | ⟨7, _⟩ => 11
  | ⟨8, _⟩ => 4  | ⟨9, _⟩ => 5  | ⟨10, _⟩ => 6 | ⟨11, _⟩ => 7
  | ⟨12, _⟩ => 0 | ⟨13, _⟩ => 1 | ⟨14, _⟩ => 2 | ⟨15, _⟩ => 3
  | ⟨_ + 16, h⟩ => absurd h (by omega)

private def figFlip1 : Fin 16 → Fin 16
  | ⟨0, _⟩ => 8  | ⟨1, _⟩ => 9  | ⟨2, _⟩ => 10 | ⟨3, _⟩ => 11
  | ⟨4, _⟩ => 12 | ⟨5, _⟩ => 13 | ⟨6, _⟩ => 14 | ⟨7, _⟩ => 15
  | ⟨8, _⟩ => 0  | ⟨9, _⟩ => 1  | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 3
  | ⟨12, _⟩ => 4 | ⟨13, _⟩ => 5 | ⟨14, _⟩ => 6 | ⟨15, _⟩ => 7
  | ⟨_ + 16, h⟩ => absurd h (by omega)

private lemma xorTopology_quadrants (i : Fin 16) :
    (xorTopologyFigureDataset.features i 0 ≤ 0 ↔ i.1 < 4 ∨ 12 ≤ i.1) ∧
    (xorTopologyFigureDataset.features i 1 ≤ 0 ↔ (4 ≤ i.1 ∧ i.1 < 8) ∨ 12 ≤ i.1) := by
  refine fin_sixteen_cases (fun i ↦
      (xorTopologyFigureDataset.features i 0 ≤ 0 ↔ i.1 < 4 ∨ 12 ≤ i.1) ∧
      (xorTopologyFigureDataset.features i 1 ≤ 0 ↔ (4 ≤ i.1 ∧ i.1 < 8) ∨ 12 ≤ i.1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i <;>
    · simp only [xorTopologyFigureDataset, Fin.val_zero, Fin.val_one]
      constructor <;> constructor <;> intro h <;>
        first | (exfalso; linarith) | (exfalso; omega) | norm_num

/-- Separation benchmark on the sixteen-point planar XOR topology (`xorTopologyFigureDataset`):
every single-feature split `(a, k)` leaves both child subsets class-balanced and achieves zero
immediate loss reduction (`greedyLossReduction = 0`, `cartLoss ... 2 = 8 > 0`), whereas depth-$2$
lookahead (`ABR` and `MHABR` with candidate reduction enabled) isolates the four quadrants with
zero loss. -/
theorem xorTopologyFigureDataset_benchmark :
    IsClassBalanced xorTopologyFigureDataset Finset.univ ∧
      (∀ (a : Fin 2) (k : ℕ),
        greedyLossReduction xorTopologyFigureDataset Finset.univ a k = 0 ∧
        greedySplitScore xorTopologyFigureDataset Finset.univ a k =
          leafOptimalLoss xorTopologyFigureDataset Finset.univ) ∧
      cartLoss xorTopologyFigureDataset Finset.univ 2 = 8 ∧
      0 < cartLoss xorTopologyFigureDataset Finset.univ 2 ∧
      abrLoss xorTopologyFigureDataset true Finset.univ 2 = 0 ∧
      mhabrLoss xorTopologyFigureDataset true Finset.univ 2 = 0 := by
  have hflip0_inv : ∀ i : Fin 16, figFlip0 (figFlip0 i) = i := by decide
  have hflip1_inv : ∀ i : Fin 16, figFlip1 (figFlip1 i) = i := by decide
  have hflip0_lbl : ∀ i : Fin 16,
      xorTopologyFigureDataset.labels (figFlip0 i) ≠ xorTopologyFigureDataset.labels i := by
    decide
  have hflip1_lbl : ∀ i : Fin 16,
      xorTopologyFigureDataset.labels (figFlip1 i) ≠ xorTopologyFigureDataset.labels i := by
    decide
  have hflip0_feat : ∀ i : Fin 16,
      xorTopologyFigureDataset.features (figFlip0 i) 0 = xorTopologyFigureDataset.features i 0 := by
    refine fin_sixteen_cases _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  have hflip1_feat : ∀ i : Fin 16,
      xorTopologyFigureDataset.features (figFlip1 i) 1 = xorTopologyFigureDataset.features i 1 := by
    refine fin_sixteen_cases _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  have hbal_univ : IsClassBalanced xorTopologyFigureDataset Finset.univ :=
    isClassBalanced_of_involution xorTopologyFigureDataset Finset.univ figFlip0 hflip0_inv
      (fun _ _ ↦ Finset.mem_univ _) hflip0_lbl
  have hleaf_univ : leafOptimalLoss xorTopologyFigureDataset Finset.univ = 8 := by
    rw [leafOptimalLoss_eq_min_classCount,
      classCount_eq_of_filter_eq xorTopologyFigureDataset Finset.univ 0
        (S := Finset.univ.filter (fun i : Fin 16 ↦ i.1 < 8)) (by decide),
      classCount_eq_of_filter_eq xorTopologyFigureDataset Finset.univ 1
        (S := Finset.univ.filter (fun i : Fin 16 ↦ 8 ≤ i.1)) (by decide)]
    decide
  have hgreedy : ∀ (a : Fin 2) (k : ℕ),
      greedyLossReduction xorTopologyFigureDataset Finset.univ a k = 0 ∧
      greedySplitScore xorTopologyFigureDataset Finset.univ a k =
        leafOptimalLoss xorTopologyFigureDataset Finset.univ := by
    intro a k
    have hLR : IsClassBalanced xorTopologyFigureDataset
          (leftChildSamples xorTopologyFigureDataset Finset.univ a k) ∧
        IsClassBalanced xorTopologyFigureDataset
          (rightChildSamples xorTopologyFigureDataset Finset.univ a k) := by
      rcases fin_two_eq_zero_or_one a with rfl | rfl
      · refine ⟨isClassBalanced_of_involution xorTopologyFigureDataset _ figFlip0 hflip0_inv
            (fun i hi ↦ ?_) hflip0_lbl,
          isClassBalanced_of_involution xorTopologyFigureDataset _ figFlip0 hflip0_inv
            (fun i hi ↦ ?_) hflip0_lbl⟩
        · rw [leftChildSamples_eq_filter, Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, (hflip0_feat i).symm ▸ hi.2⟩
        · rw [rightChildSamples_eq_filter, Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, (hflip0_feat i).symm ▸ hi.2⟩
      · refine ⟨isClassBalanced_of_involution xorTopologyFigureDataset _ figFlip1 hflip1_inv
            (fun i hi ↦ ?_) hflip1_lbl,
          isClassBalanced_of_involution xorTopologyFigureDataset _ figFlip1 hflip1_inv
            (fun i hi ↦ ?_) hflip1_lbl⟩
        · rw [leftChildSamples_eq_filter, Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, (hflip1_feat i).symm ▸ hi.2⟩
        · rw [rightChildSamples_eq_filter, Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, (hflip1_feat i).symm ▸ hi.2⟩
    have h2 := two_mul_greedyLossReduction_eq hbal_univ a k
    rw [isClassBalanced_iff.mp hLR.1, isClassBalanced_iff.mp hLR.2, sub_self, sub_self,
      Int.natAbs_zero, add_zero] at h2
    have hred : greedyLossReduction xorTopologyFigureDataset Finset.univ a k = 0 := by omega
    exact ⟨hred, (greedyLossReduction_eq_zero_iff xorTopologyFigureDataset Finset.univ a k).mp hred⟩
  have hbest : cartBestSplit xorTopologyFigureDataset Finset.univ = (0, 0) := by
    rw [cartBestSplit_eq_iff]
    refine ⟨zero_mem_candidateIndices _ _ _, fun a' k' _ ↦ ?_, fun a' k' _ _ ↦ ?_⟩
    · rw [(hgreedy 0 0).2, (hgreedy a' k').2]
    · exact (eq_or_lt_of_le (Fin.zero_le a')).elim (fun ha ↦ Or.inr ⟨ha, Nat.zero_le k'⟩) Or.inl
  have hcart2 : cartLoss xorTopologyFigureDataset Finset.univ 2 = 8 := by
    rw [cartLoss_succ, hbest, leftChildSamples_zero, rightChildSamples_zero, cartLoss_empty,
      zero_add, cartLoss_succ, hbest, leftChildSamples_zero, rightChildSamples_zero,
      cartLoss_empty, zero_add, cartLoss_zero, hleaf_univ]
  obtain ⟨kStar, hkStar, hk_iff⟩ :=
    exists_mem_candidateIndices_le_iff xorTopologyFigureDataset Finset.univ 0 (0 : ℝ)
  let TL := AxisAlignedTree.joinSubtrees (1 : Fin 2) (0 : ℝ)
    (AxisAlignedTree.constTree 0 1 (0 : ℝ) (1 : Fin 2))
    (AxisAlignedTree.constTree 0 1 (0 : ℝ) (0 : Fin 2))
  let TR := AxisAlignedTree.joinSubtrees (1 : Fin 2) (0 : ℝ)
    (AxisAlignedTree.constTree 0 1 (0 : ℝ) (0 : Fin 2))
    (AxisAlignedTree.constTree 0 1 (0 : ℝ) (1 : Fin 2))
  have hTL : empiricalLoss xorTopologyFigureDataset
      (leftChildSamples xorTopologyFigureDataset Finset.univ 0 kStar) TL = 0 := by
    rw [empiricalLoss_apply, Finset.sum_eq_zero_iff]
    intro i hi
    rw [leftChildSamples_eq_filter, Finset.mem_filter] at hi
    have hi0 : i.1 < 4 ∨ 12 ≤ i.1 :=
      (xorTopology_quadrants i).1.mp ((hk_iff i (Finset.mem_univ _)).mpr hi.2)
    have heval : TL.eval (xorTopologyFigureDataset.features i) =
        xorTopologyFigureDataset.labels i := by
      dsimp only [TL]
      have hD : (AxisAlignedTree.constTree 0 (1 : Fin 2) (0 : ℝ) (1 : Fin 2)).depth =
          (AxisAlignedTree.constTree 0 (1 : Fin 2) (0 : ℝ) (0 : Fin 2)).depth := rfl
      rw [AxisAlignedTree.eval_joinSubtrees hD]
      simp only [AxisAlignedTree.eval_constTree]
      by_cases h1 : xorTopologyFigureDataset.features i 1 ≤ 0
      · simp only [h1, ↓reduceIte]
        have hi1 := (xorTopology_quadrants i).2.mp h1
        change (1 : Fin 2) = if i.1 < 8 then 0 else 1
        simp only [show ¬ i.1 < 8 by omega, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        have hi1 := mt (xorTopology_quadrants i).2.mpr h1
        change (0 : Fin 2) = if i.1 < 8 then 0 else 1
        simp only [show i.1 < 8 by omega, ↓reduceIte]
    rw [heval, zeroOneLoss_self]
  have hTR : empiricalLoss xorTopologyFigureDataset
      (rightChildSamples xorTopologyFigureDataset Finset.univ 0 kStar) TR = 0 := by
    rw [empiricalLoss_apply, Finset.sum_eq_zero_iff]
    intro i hi
    rw [rightChildSamples_eq_filter, Finset.mem_filter] at hi
    have hi0 : 4 ≤ i.1 ∧ i.1 < 12 := by
      have hn : ¬ (i.1 < 4 ∨ 12 ≤ i.1) :=
        mt (xorTopology_quadrants i).1.mpr (not_le_of_gt hi.2 ∘ (hk_iff i (Finset.mem_univ _)).mp)
      omega
    have heval : TR.eval (xorTopologyFigureDataset.features i) =
        xorTopologyFigureDataset.labels i := by
      dsimp only [TR]
      have hD : (AxisAlignedTree.constTree 0 (1 : Fin 2) (0 : ℝ) (0 : Fin 2)).depth =
          (AxisAlignedTree.constTree 0 (1 : Fin 2) (0 : ℝ) (1 : Fin 2)).depth := rfl
      rw [AxisAlignedTree.eval_joinSubtrees hD]
      simp only [AxisAlignedTree.eval_constTree]
      by_cases h1 : xorTopologyFigureDataset.features i 1 ≤ 0
      · simp only [h1, ↓reduceIte]
        have hi1 := (xorTopology_quadrants i).2.mp h1
        change (0 : Fin 2) = if i.1 < 8 then 0 else 1
        simp only [show i.1 < 8 by omega, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        have hi1 := mt (xorTopology_quadrants i).2.mpr h1
        change (1 : Fin 2) = if i.1 < 8 then 0 else 1
        simp only [show ¬ i.1 < 8 by omega, ↓reduceIte]
    rw [heval, zeroOneLoss_self]
  have hsplit0 : splitOptimalLoss xorTopologyFigureDataset 2 Finset.univ 0 kStar = 0 := by
    rw [splitOptimalLoss_succ,
      Nat.eq_zero_of_le_zero ((optimalLoss_le_empiricalLoss xorTopologyFigureDataset _
        (show TL.depth = 1 from rfl)).trans hTL.le),
      Nat.eq_zero_of_le_zero ((optimalLoss_le_empiricalLoss xorTopologyFigureDataset _
        (show TR.depth = 1 from rfl)).trans hTR.le)]
  exact ⟨hbal_univ, hgreedy, hcart2, hcart2.symm ▸ by decide,
    abrLoss_eq_zero_of_exists_zero_split xorTopologyFigureDataset true Finset.univ (le_refl 2) 0
      hkStar hsplit0,
    mhabrLoss_eq_zero_of_exists_zero_split xorTopologyFigureDataset true Finset.univ (le_refl 2) 0
      hkStar hsplit0⟩

end ConcreteBenchmarks

end Papers.arxiv_2609_38194
