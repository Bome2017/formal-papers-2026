module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Nguyen Hong Phuc, "An
   Epidemic Threshold Set for Networks", arXiv:2607.14048 (v1),
   https://arxiv.org/abs/2607.14048v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14048.Defs
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Discrete-Time SIS Propagation Model, Figure 1, and Remark 1

This module formalizes Section 2.1 of Hoang Phi Dung and Nguyen Hong Phuc,
*An Epidemic Threshold Set for Networks* (`arXiv:2607.14048v1`), building on
`Papers.arxiv_2607_14048.Defs`:

1. **Uninfected-neighborhood probability**: equality of the
   neighbor product `uninfectedNeighborProb` and matrix product `uninfectedAdjMatrixProb`,
   `[0, 1]` bounds, antitonicity in `p`, the Weierstrass linear upper bound
   `1 - ζ_i(p) ≤ β (A *ᵥ p)_i`, and the quadratic Bonferroni upper bound on `ζ_i(p)`.
2. **Discrete-time SIS dynamics**: invariance of `[0, 1]^V`,
   monotonicity, subhomogeneity, and continuity of `sisStep`, and trajectory order preservation.
3. **Figure 1 and Remark 1(i)–(ii)**: stochastic bounds and exact `sisStep` decomposition for
   the nodal transition diagram, exact algebraic difference
   against Wang et al. (2003) (Remark 1(i)), and quantitative non-additivity/non-linearity of
   `sisStep` on connected nontrivial networks (Remark 1(ii)).

## Main declarations

- **Neighborhood resistance**:
  `uninfectedNeighborProb_eq_uninfectedAdjMatrixProb`, `uninfectedAdjMatrixProb_nonneg`,
  `uninfectedAdjMatrixProb_le_one`, `uninfectedAdjMatrixProb_antitone`,
  `one_sub_uninfectedAdjMatrixProb_le_mulVec`, `uninfectedAdjMatrixProb_le_bonferroni`,
  `uninfectedAdjMatrixProb_le_one_sub_of_adj`.
- **Discrete-time SIS propagation**:
  `sisStep_eq_uninfectedNeighborProb`, `sisTrajectory_succ_eq_uninfectedNeighborProb`,
  `sisStep_zero`, `sisStep_nonneg`, `sisStep_le_one`, `sisStep_mem_Icc`, `sisStep_mono`,
  `sisStep_subhomogeneous`, `sisStep_continuous`, `sisTrajectory_zero_state`,
  `sisTrajectory_mem_Icc`, `sisTrajectory_mono_init`, `sisTrajectory_mono_of_le_step`,
  `sisTrajectory_antitone_of_step_le`.
- **Figure 1 & Remark 1(i)–(ii)**: `nodalTransitionProb_nonneg`,
  `nodalTransitionProb_le_one`, `nodalTransitionProb_mem_Icc`, `nodalTransitionProb_sum_eq_one`,
  `sisStep_eq_nodalTransitionProb`, `sisStep_sub_wangSisStep`, `wangSisStep_le_sisStep`,
  `sisStep_not_additive_of_adj`, `sisStep_not_additive_of_two_neighbors`,
  `sisStep_not_linear_of_connected`.

## Source correspondence

Corresponds to `Dung-Phuc-Eidt2026.tex` Section 2.1 (lines 157–251):
- `\label{neighborhood-infected}` (lines 171–175): neighborhood resistance product lemmas.
- `\label{main-model}` & `\label{fig:sis_transition_diagram}` (lines 180–244):
  `sisStep_*`, `sisTrajectory_*`, `nodalTransitionProb_*`.
- Remark 1(i)–(ii) (lines 246–251): `sisStep_sub_wangSisStep`, `wangSisStep_le_sisStep`,
  `sisStep_not_additive_of_adj`, `sisStep_not_linear_of_connected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14048

open SimpleGraph Matrix Filter
open scoped Matrix

/-! ### 1. Uninfected-Neighborhood Probability -/

section NeighborhoodResistance

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma adjMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

omit [Fintype V] in
private lemma adjMatrix_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    G.adjMatrix ℝ i j ≤ 1 := by
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

omit [Fintype V] in
private lemma adjEntry_mul_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ₀ : 0 ≤ β) {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i j : V) :
    0 ≤ β * G.adjMatrix ℝ i j * p j :=
  mul_nonneg (mul_nonneg hβ₀ (adjMatrix_nonneg G i j)) (hp j).1

omit [Fintype V] in
private lemma adjEntry_mul_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i j : V) :
    β * G.adjMatrix ℝ i j * p j ≤ 1 := by
  have hAnn := adjMatrix_nonneg G i j
  have hA := adjMatrix_le_one G i j
  have hβA : β * G.adjMatrix ℝ i j ≤ 1 := by nlinarith
  nlinarith [mul_nonneg hβ₀ hAnn, (hp j).1, (hp j).2]

private lemma prod_le_one_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf₀ : ∀ j ∈ s, 0 ≤ f j) (hf₁ : ∀ j ∈ s, f j ≤ 1) :
    ∏ j ∈ s, f j ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hx₀ := hf₀ x (Finset.mem_insert_self x s)
    have hx₁ := hf₁ x (Finset.mem_insert_self x s)
    have hprod₀ : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj ↦ hf₀ j (Finset.mem_insert_of_mem hj)
    have hprod₁ : ∏ j ∈ s, f j ≤ 1 :=
      ih (fun j hj ↦ hf₀ j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf₁ j (Finset.mem_insert_of_mem hj))
    nlinarith

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf₀ : ∀ j ∈ s, 0 ≤ f j) (hfg : ∀ j ∈ s, f j ≤ g j) :
    ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx₀ := hf₀ x (Finset.mem_insert_self x s)
    have hxf := hfg x (Finset.mem_insert_self x s)
    have hp₀ : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj ↦ hf₀ j (Finset.mem_insert_of_mem hj)
    have hrec := ih (fun j hj ↦ hf₀ j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj))
    exact mul_le_mul hxf hrec hp₀ (hx₀.trans hxf)

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha₀ : ∀ j ∈ s, 0 ≤ a j) (ha₁ : ∀ j ∈ s, a j ≤ 1) :
    1 - ∏ j ∈ s, (1 - a j) ≤ ∑ j ∈ s, a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx₀ : 0 ≤ a x := ha₀ x (Finset.mem_insert_self x s)
    have hx₁ : a x ≤ 1 := ha₁ x (Finset.mem_insert_self x s)
    have hs₀ : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha₀ j (Finset.mem_insert_of_mem hj)
    have hs₁ : ∀ j ∈ s, a j ≤ 1 := fun j hj ↦ ha₁ j (Finset.mem_insert_of_mem hj)
    have hprod_le : ∏ j ∈ s, (1 - a j) ≤ 1 :=
      prod_le_one_of_le_one s _ (fun j hj ↦ sub_nonneg.mpr (hs₁ j hj))
        (fun j hj ↦ sub_le_self 1 (hs₀ j hj))
    have hih := ih hs₀ hs₁
    nlinarith

private lemma prod_one_sub_le_bonferroni {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha₀ : ∀ j ∈ s, 0 ≤ a j) (ha₁ : ∀ j ∈ s, a j ≤ 1) :
    ∏ j ∈ s, (1 - a j) ≤ 1 - (∑ j ∈ s, a j) + (∑ j ∈ s, a j) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx₀ : 0 ≤ a x := ha₀ x (Finset.mem_insert_self x s)
    have hx₁ : a x ≤ 1 := ha₁ x (Finset.mem_insert_self x s)
    have hs₀ : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha₀ j (Finset.mem_insert_of_mem hj)
    have hs₁ : ∀ j ∈ s, a j ≤ 1 := fun j hj ↦ ha₁ j (Finset.mem_insert_of_mem hj)
    have hS₀ : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg hs₀
    have hmul := mul_le_mul_of_nonneg_left (ih hs₀ hs₁) (sub_nonneg.mpr hx₁)
    have hgap :
        (1 - a x) * (1 - ∑ j ∈ s, a j + (∑ j ∈ s, a j) ^ 2) ≤
          1 - (a x + ∑ j ∈ s, a j) + (a x + ∑ j ∈ s, a j) ^ 2 := by
      have hid :
          (1 - (a x + ∑ j ∈ s, a j) + (a x + ∑ j ∈ s, a j) ^ 2) -
            (1 - a x) * (1 - ∑ j ∈ s, a j + (∑ j ∈ s, a j) ^ 2) =
          a x ^ 2 + a x * (∑ j ∈ s, a j) + a x * (∑ j ∈ s, a j) ^ 2 := by ring
      nlinarith [sq_nonneg (a x), sq_nonneg (∑ j ∈ s, a j), mul_nonneg hx₀ hS₀]
    exact hmul.trans hgap

private lemma prod_one_sub_mul_le {ι : Type*} (s : Finset ι) (y : ι → ℝ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hy₀ : ∀ j ∈ s, 0 ≤ y j) (hy₁ : ∀ j ∈ s, y j ≤ 1) :
    ∏ j ∈ s, (1 - c * y j) ≤ (1 - c) + c * ∏ j ∈ s, (1 - y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx₀ : 0 ≤ y x := hy₀ x (Finset.mem_insert_self x s)
    have hx₁ : y x ≤ 1 := hy₁ x (Finset.mem_insert_self x s)
    have hs₀ : ∀ j ∈ s, 0 ≤ y j := fun j hj ↦ hy₀ j (Finset.mem_insert_of_mem hj)
    have hs₁ : ∀ j ∈ s, y j ≤ 1 := fun j hj ↦ hy₁ j (Finset.mem_insert_of_mem hj)
    have hB₁ : ∏ j ∈ s, (1 - y j) ≤ 1 :=
      prod_le_one_of_le_one s _ (fun j hj ↦ sub_nonneg.mpr (hs₁ j hj))
        (fun j hj ↦ sub_le_self 1 (hs₀ j hj))
    have hcx₁ : 0 ≤ 1 - c * y x := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left (ih hs₀ hs₁) hcx₁
    have hgap :
        (1 - c * y x) * ((1 - c) + c * ∏ j ∈ s, (1 - y j)) ≤
          (1 - c) + c * ((1 - y x) * ∏ j ∈ s, (1 - y j)) := by
      have hid :
          ((1 - c) + c * ((1 - y x) * ∏ j ∈ s, (1 - y j))) -
            (1 - c * y x) * ((1 - c) + c * ∏ j ∈ s, (1 - y j)) =
          c * (1 - c) * y x * (1 - ∏ j ∈ s, (1 - y j)) := by ring
      have hterm : 0 ≤ c * (1 - c) * y x * (1 - ∏ j ∈ s, (1 - y j)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hc₀ (sub_nonneg.mpr hc₁)) hx₀) (sub_nonneg.mpr hB₁)
      linarith
    exact hmul.trans hgap

private lemma continuous_prod_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun x ↦ ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Equivalence of the neighbor-product and adjacency-matrix-product representations of the
uninfected-neighborhood probability:
`∏_{j ∈ N(i)} (1 - β p_j) = ∏_{j ∈ V} (1 - β A_{ij} p_j)`. -/
theorem uninfectedNeighborProb_eq_uninfectedAdjMatrixProb (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) (p : V → ℝ) (i : V) :
    uninfectedNeighborProb G β p i = uninfectedAdjMatrixProb G β p i := by
  rw [uninfectedNeighborProb_def, uninfectedAdjMatrixProb_def]
  have hcongr :
      ∏ j ∈ G.neighborFinset i, (1 - β * p j) =
        ∏ j ∈ G.neighborFinset i, (1 - β * G.adjMatrix ℝ i j * p j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hadj : G.Adj i j := (mem_neighborFinset G i j).mp hj
    simp [adjMatrix_apply, hadj]
  rw [hcongr]
  refine Finset.prod_subset (Finset.subset_univ (G.neighborFinset i)) fun j _ hj ↦ ?_
  have hnot : ¬ G.Adj i j := by simpa [mem_neighborFinset] using hj
  simp [adjMatrix_apply, hnot]

/-- When `β ∈ [0, 1]` and `p_j ∈ [0, 1]` for all `j`, `uninfectedAdjMatrixProb G β p i ≥ 0`. -/
theorem uninfectedAdjMatrixProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) :
    0 ≤ uninfectedAdjMatrixProb G β p i := by
  rw [uninfectedAdjMatrixProb_def]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  have hAnn := adjMatrix_nonneg G i j
  have hA := adjMatrix_le_one G i j
  have hβA : β * G.adjMatrix ℝ i j ≤ 1 := by nlinarith
  have hprod : β * G.adjMatrix ℝ i j * p j ≤ 1 := by
    nlinarith [mul_nonneg hβ₀ hAnn, (hp j).1, (hp j).2]
  linarith

/-- When `β ∈ [0, 1]` and `p_j ∈ [0, 1]` for all `j`, `uninfectedAdjMatrixProb G β p i ≤ 1`. -/
theorem uninfectedAdjMatrixProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) :
    uninfectedAdjMatrixProb G β p i ≤ 1 := by
  rw [uninfectedAdjMatrixProb_def]
  refine prod_le_one_of_le_one Finset.univ _ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hAnn := adjMatrix_nonneg G i j
    have hA := adjMatrix_le_one G i j
    have hβA : β * G.adjMatrix ℝ i j ≤ 1 := by nlinarith
    have hprod : β * G.adjMatrix ℝ i j * p j ≤ 1 := by
      nlinarith [mul_nonneg hβ₀ hAnn, (hp j).1, (hp j).2]
    linarith
  · have hprod : 0 ≤ β * G.adjMatrix ℝ i j * p j :=
      mul_nonneg (mul_nonneg hβ₀ (adjMatrix_nonneg G i j)) (hp j).1
    linarith

/-- Antitonicity of `uninfectedAdjMatrixProb G β · i` on `[0, 1]^V` when `β ∈ [0, 1]`. -/
theorem uninfectedAdjMatrixProb_antitone (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {p q : V → ℝ}
    (hq : ∀ j, q j ∈ Set.Icc 0 1) (hpq : ∀ j, p j ≤ q j) (i : V) :
    uninfectedAdjMatrixProb G β q i ≤ uninfectedAdjMatrixProb G β p i := by
  rw [uninfectedAdjMatrixProb_def, uninfectedAdjMatrixProb_def]
  refine prod_le_prod_nonneg Finset.univ _ _ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hAnn := adjMatrix_nonneg G i j
    have hA := adjMatrix_le_one G i j
    have hβA : β * G.adjMatrix ℝ i j ≤ 1 := by nlinarith
    have hprod : β * G.adjMatrix ℝ i j * q j ≤ 1 := by
      nlinarith [mul_nonneg hβ₀ hAnn, (hq j).1, (hq j).2]
    linarith
  · have hcoeff : 0 ≤ β * G.adjMatrix ℝ i j := mul_nonneg hβ₀ (adjMatrix_nonneg G i j)
    nlinarith [hpq j]

/-- Linear Weierstrass upper bound on the probability `1 - ζ_i(p)` of being infected by at least
one neighbor: `1 - ∏_{j ∈ V} (1 - β A_{ij} p_j) ≤ β (A *ᵥ p)_i`. -/
theorem one_sub_uninfectedAdjMatrixProb_le_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) :
    1 - uninfectedAdjMatrixProb G β p i ≤ β * (G.adjMatrix ℝ *ᵥ p) i := by
  classical
  rw [uninfectedAdjMatrixProb_def]
  have hle := one_sub_prod_le_sum (Finset.univ : Finset V)
    (fun j ↦ β * G.adjMatrix ℝ i j * p j)
    (fun j _ ↦ adjEntry_mul_nonneg G hβ₀ hp i j)
    (fun j _ ↦ adjEntry_mul_le_one G hβ₀ hβ₁ hp i j)
  refine hle.trans (le_of_eq ?_)
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Quadratic Bonferroni upper bound on `ζ_i(p)`:
`uninfectedAdjMatrixProb G β p i ≤ 1 - β (A *ᵥ p)_i + (β (A *ᵥ p)_i)^2`. -/
theorem uninfectedAdjMatrixProb_le_bonferroni (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) :
    uninfectedAdjMatrixProb G β p i ≤
      1 - β * (G.adjMatrix ℝ *ᵥ p) i + (β * (G.adjMatrix ℝ *ᵥ p) i) ^ 2 := by
  classical
  rw [uninfectedAdjMatrixProb_def]
  have hle := prod_one_sub_le_bonferroni (Finset.univ : Finset V)
    (fun j ↦ β * G.adjMatrix ℝ i j * p j)
    (fun j _ ↦ adjEntry_mul_nonneg G hβ₀ hp i j)
    (fun j _ ↦ adjEntry_mul_le_one G hβ₀ hβ₁ hp i j)
  have hsum : (∑ j : V, β * G.adjMatrix ℝ i j * p j) = β * (G.adjMatrix ℝ *ᵥ p) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rwa [hsum] at hle

/-- If `G.Adj i k`, `β ∈ [0, 1]`, and `p_j ∈ [0, 1]` for all `j`, then
`uninfectedAdjMatrixProb G β p i ≤ 1 - β * p k`. -/
theorem uninfectedAdjMatrixProb_le_one_sub_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1)
    {i k : V} (hik : G.Adj i k) :
    uninfectedAdjMatrixProb G β p i ≤ 1 - β * p k := by
  classical
  rw [uninfectedAdjMatrixProb_def]
  have hsplit :
      (∏ j : V, (1 - β * G.adjMatrix ℝ i j * p j)) =
        (1 - β * G.adjMatrix ℝ i k * p k) *
          ∏ j ∈ Finset.univ.erase k, (1 - β * G.adjMatrix ℝ i j * p j) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
  rw [hsplit]
  have hk_term : 1 - β * G.adjMatrix ℝ i k * p k = 1 - β * p k := by
    simp [adjMatrix_apply, hik]
  rw [hk_term]
  have hk_nonneg : 0 ≤ 1 - β * p k := by
    have : β * p k ≤ 1 := by nlinarith [(hp k).1, (hp k).2]
    linarith
  have herase_le :
      (∏ j ∈ Finset.univ.erase k, (1 - β * G.adjMatrix ℝ i j * p j)) ≤ 1 := by
    refine prod_le_one_of_le_one (Finset.univ.erase k) _ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have hAnn := adjMatrix_nonneg G i j
      have hA := adjMatrix_le_one G i j
      have hβA : β * G.adjMatrix ℝ i j ≤ 1 := by nlinarith
      have hprod : β * G.adjMatrix ℝ i j * p j ≤ 1 := by
        nlinarith [mul_nonneg hβ₀ hAnn, (hp j).1, (hp j).2]
      linarith
    · have hprod : 0 ≤ β * G.adjMatrix ℝ i j * p j :=
        mul_nonneg (mul_nonneg hβ₀ (adjMatrix_nonneg G i j)) (hp j).1
      linarith
  nlinarith

end NeighborhoodResistance

/-! ### 2. Discrete-Time SIS Propagation, Figure 1 & Remark 1 -/

section DiscreteTimeSIS

variable {V : Type*} [Fintype V]

/-- Equivalent neighbor-product expression for `sisStep`. -/
theorem sisStep_eq_uninfectedNeighborProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) :
    sisStep G β δ p i =
      1 - ((1 - p i) + δ * p i) * uninfectedNeighborProb G β p i := by
  rw [sisStep_def, uninfectedNeighborProb_eq_uninfectedAdjMatrixProb]

/-- Trajectory recurrence in terms of `uninfectedNeighborProb`. -/
theorem sisTrajectory_succ_eq_uninfectedNeighborProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p₀ : V → ℝ) (t : ℕ) (i : V) :
    sisTrajectory G β δ p₀ (t + 1) i =
      1 - ((1 - sisTrajectory G β δ p₀ t i) + δ * sisTrajectory G β δ p₀ t i) *
        uninfectedNeighborProb G β (sisTrajectory G β δ p₀ t) i := by
  rw [sisTrajectory_succ, sisStep_eq_uninfectedNeighborProb]

/-- The disease-free state `p = 0` is a fixed point of `sisStep`. -/
@[simp]
theorem sisStep_zero (G : SimpleGraph V) [DecidableRel G.Adj] (β δ : ℝ) :
    sisStep G β δ 0 = 0 := by
  ext i
  simp [sisStep_def, uninfectedAdjMatrixProb_def]

/-- Nonnegativity of `sisStep` on the probability cube `[0, 1]^V` when `β, δ ∈ [0, 1]`. -/
theorem sisStep_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) :
    0 ≤ sisStep G β δ p i := by
  rw [sisStep_def]
  have hpi := hp i
  have hcoeff₀ : 0 ≤ (1 - p i) + δ * p i := by
    have : 0 ≤ δ * p i := mul_nonneg hδ₀ hpi.1
    linarith [hpi.2]
  have hcoeff₁ : (1 - p i) + δ * p i ≤ 1 := by nlinarith [hpi.1, hδ₁]
  have hzeta₁ := uninfectedAdjMatrixProb_le_one G hβ₀ hβ₁ hp i
  nlinarith

/-- Upper bound `sisStep ≤ 1` on the probability cube `[0, 1]^V` when `β, δ ∈ [0, 1]`. -/
theorem sisStep_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) :
    sisStep G β δ p i ≤ 1 := by
  rw [sisStep_def]
  have hpi := hp i
  have hcoeff₀ : 0 ≤ (1 - p i) + δ * p i := by
    have : 0 ≤ δ * p i := mul_nonneg hδ₀ hpi.1
    linarith [hpi.2]
  have hzeta₀ := uninfectedAdjMatrixProb_nonneg G hβ₀ hβ₁ hp i
  nlinarith

/-- Invariance of the unit cube `[0, 1]^V` under `sisStep`. -/
theorem sisStep_mem_Icc (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) :
    sisStep G β δ p i ∈ Set.Icc 0 1 :=
  ⟨sisStep_nonneg G hβ₀ hβ₁ hδ₀ hδ₁ hp i, sisStep_le_one G hβ₀ hβ₁ hδ₀ hp i⟩

/-- Entrywise monotonicity of `sisStep` on `[0, 1]^V` when `β, δ ∈ [0, 1]`. -/
theorem sisStep_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p q : V → ℝ} (hq : ∀ j, q j ∈ Set.Icc 0 1)
    (hpq : ∀ j, p j ≤ q j) (i : V) :
    sisStep G β δ p i ≤ sisStep G β δ q i := by
  rw [sisStep_def, sisStep_def]
  have hqi := hq i
  have hcoeff_q₀ : 0 ≤ (1 - q i) + δ * q i := by
    have : 0 ≤ δ * q i := mul_nonneg hδ₀ hqi.1
    linarith [hqi.2]
  have hcoeff_le : (1 - q i) + δ * q i ≤ (1 - p i) + δ * p i := by
    have : 0 ≤ (1 - δ) * (q i - p i) := mul_nonneg (sub_nonneg.mpr hδ₁) (sub_nonneg.mpr (hpq i))
    linarith
  have hzeta_q₀ := uninfectedAdjMatrixProb_nonneg G hβ₀ hβ₁ hq i
  have hzeta_le := uninfectedAdjMatrixProb_antitone G hβ₀ hβ₁ hq hpq i
  have hmul := mul_le_mul hcoeff_le hzeta_le hzeta_q₀ (hcoeff_q₀.trans hcoeff_le)
  linarith

/-- Non-strict subhomogeneity of `sisStep` on `[0, 1]^V` for `c ∈ [0, 1]`:
`c * sisStep G β δ p i ≤ sisStep G β δ (c • p) i`. -/
theorem sisStep_subhomogeneous (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (i : V) :
    c * sisStep G β δ p i ≤ sisStep G β δ (c • p) i := by
  rw [sisStep_def, sisStep_def, uninfectedAdjMatrixProb_def, uninfectedAdjMatrixProb_def]
  have hprod_le :
      (∏ j : V, (1 - c * (β * G.adjMatrix ℝ i j * p j))) ≤
        (1 - c) + c * (∏ j : V, (1 - β * G.adjMatrix ℝ i j * p j)) :=
    prod_one_sub_mul_le Finset.univ (fun j ↦ β * G.adjMatrix ℝ i j * p j) hc₀ hc₁
      (fun j _ ↦ adjEntry_mul_nonneg G hβ₀ hp i j)
      (fun j _ ↦ adjEntry_mul_le_one G hβ₀ hβ₁ hp i j)
  have hzeta_rewrite :
      (∏ j : V, (1 - β * G.adjMatrix ℝ i j * (c • p) j)) =
        ∏ j : V, (1 - c * (β * G.adjMatrix ℝ i j * p j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hzeta_rewrite]
  set B : ℝ := ∏ j : V, (1 - β * G.adjMatrix ℝ i j * p j)
  have hB₁ : B ≤ 1 := by
    simpa [B, uninfectedAdjMatrixProb_def] using uninfectedAdjMatrixProb_le_one G hβ₀ hβ₁ hp i
  have hy₀ : 0 ≤ (1 - δ) * p i := mul_nonneg (sub_nonneg.mpr hδ₁) (hp i).1
  have hy₁ : (1 - δ) * p i ≤ 1 := by nlinarith [(hp i).1, (hp i).2]
  have hc_coeff : 0 ≤ (1 - (c • p) i) + δ * (c • p) i := by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : (1 - c * p i) + δ * (c * p i) = 1 - c * ((1 - δ) * p i) := by ring
    rw [h1]
    nlinarith
  have hmul₁ := mul_le_mul_of_nonneg_left hprod_le hc_coeff
  have hcoeff_eq : (1 - (c • p) i) + δ * (c • p) i = 1 - c * ((1 - δ) * p i) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hcoeff_p : (1 - p i) + δ * p i = 1 - (1 - δ) * p i := by ring
  rw [hcoeff_eq] at hmul₁ ⊢
  rw [hcoeff_p]
  have hgap :
      (1 - c * ((1 - δ) * p i)) * ((1 - c) + c * B) ≤
        (1 - c) + c * ((1 - (1 - δ) * p i) * B) := by
    have hid :
        ((1 - c) + c * ((1 - (1 - δ) * p i) * B)) -
          (1 - c * ((1 - δ) * p i)) * ((1 - c) + c * B) =
        c * (1 - c) * ((1 - δ) * p i) * (1 - B) := by ring
    have hnonneg : 0 ≤ c * (1 - c) * ((1 - δ) * p i) * (1 - B) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc₀ (sub_nonneg.mpr hc₁)) hy₀) (sub_nonneg.mpr hB₁)
    linarith
  have hchain := hmul₁.trans hgap
  linarith [hchain]

/-- Continuity of the nonlinear discrete-time SIS update `sisStep G β δ : (V → ℝ) → (V → ℝ)`. -/
theorem sisStep_continuous (G : SimpleGraph V) [DecidableRel G.Adj] (β δ : ℝ) :
    Continuous (sisStep G β δ) := by
  refine continuous_pi fun i ↦ ?_
  have hfn : (fun p : V → ℝ ↦ sisStep G β δ p i) =
      fun p ↦ 1 - ((1 - p i) + δ * p i) * ∏ j : V, (1 - β * G.adjMatrix ℝ i j * p j) := by
    ext p
    rw [sisStep_def, uninfectedAdjMatrixProb_def]
  rw [hfn]
  refine continuous_const.sub (Continuous.mul ?_ ?_)
  · exact (continuous_const.sub (continuous_apply i)).add
      (continuous_const.mul (continuous_apply i))
  · exact continuous_prod_finset Finset.univ
      (fun j (p : V → ℝ) ↦ 1 - β * G.adjMatrix ℝ i j * p j)
      fun j _ ↦ continuous_const.sub (continuous_const.mul (continuous_apply j))

/-- Starting from the disease-free initial condition `p₀ = 0`, the SIS trajectory remains `0`
at all times. -/
@[simp]
theorem sisTrajectory_zero_state (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (t : ℕ) :
    sisTrajectory G β δ 0 t = 0 := by
  induction t with
  | zero => rw [sisTrajectory_zero]
  | succ t ih => rw [sisTrajectory_succ, ih, sisStep_zero]

/-- Invariance of the probability cube `[0, 1]^V` along the entire discrete-time SIS trajectory. -/
theorem sisTrajectory_mem_Icc (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) (t : ℕ) (i : V) :
    sisTrajectory G β δ p₀ t i ∈ Set.Icc 0 1 := by
  induction t generalizing i with
  | zero => rw [sisTrajectory_zero]; exact hp₀ i
  | succ t ih => rw [sisTrajectory_succ]; exact sisStep_mem_Icc G hβ₀ hβ₁ hδ₀ hδ₁ ih i

/-- Order preservation of `sisTrajectory` with respect to initial states in `[0, 1]^V`. -/
theorem sisTrajectory_mono_init (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p₀ q₀ : V → ℝ} (hq₀ : ∀ j, q₀ j ∈ Set.Icc 0 1)
    (hle : ∀ j, p₀ j ≤ q₀ j) (t : ℕ) (i : V) :
    sisTrajectory G β δ p₀ t i ≤ sisTrajectory G β δ q₀ t i := by
  induction t generalizing i with
  | zero => rw [sisTrajectory_zero, sisTrajectory_zero]; exact hle i
  | succ t ih =>
    rw [sisTrajectory_succ, sisTrajectory_succ]
    exact sisStep_mono G hβ₀ hβ₁ hδ₀ hδ₁
      (sisTrajectory_mem_Icc G hβ₀ hβ₁ hδ₀ hδ₁ hq₀ t) ih i

/-- If `p₀ ≤ sisStep G β δ p₀` on `[0, 1]^V`, then `t ↦ sisTrajectory G β δ p₀ t i` is
monotone nondecreasing at every node `i`. -/
theorem sisTrajectory_mono_of_le_step (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1)
    (hstep : ∀ j, p₀ j ≤ sisStep G β δ p₀ j) (i : V) :
    Monotone (fun t ↦ sisTrajectory G β δ p₀ t i) := by
  have hsucc : ∀ t j, sisTrajectory G β δ p₀ t j ≤ sisTrajectory G β δ p₀ (t + 1) j := by
    intro t
    induction t with
    | zero =>
      intro j
      rw [sisTrajectory_zero, sisTrajectory_succ, sisTrajectory_zero]
      exact hstep j
    | succ t ih =>
      intro j
      rw [sisTrajectory_succ G β δ p₀ (t + 1)]
      conv_lhs => rw [sisTrajectory_succ G β δ p₀ t]
      exact sisStep_mono G hβ₀ hβ₁ hδ₀ hδ₁
        (sisTrajectory_mem_Icc G hβ₀ hβ₁ hδ₀ hδ₁ hp₀ (t + 1)) ih j
  exact monotone_nat_of_le_succ fun t ↦ hsucc t i

/-- If `sisStep G β δ p₀ ≤ p₀` on `[0, 1]^V`, then `t ↦ sisTrajectory G β δ p₀ t i` is
antitone nonincreasing at every node `i`. -/
theorem sisTrajectory_antitone_of_step_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1)
    (hstep : ∀ j, sisStep G β δ p₀ j ≤ p₀ j) (i : V) :
    Antitone (fun t ↦ sisTrajectory G β δ p₀ t i) := by
  have hsucc : ∀ t j, sisTrajectory G β δ p₀ (t + 1) j ≤ sisTrajectory G β δ p₀ t j := by
    intro t
    induction t with
    | zero => intro j; rw [sisTrajectory_succ, sisTrajectory_zero]; exact hstep j
    | succ t ih =>
      intro j
      rw [sisTrajectory_succ G β δ p₀ (t + 1)]
      conv_rhs => rw [sisTrajectory_succ G β δ p₀ t]
      exact sisStep_mono G hβ₀ hβ₁ hδ₀ hδ₁
        (sisTrajectory_mem_Icc G hβ₀ hβ₁ hδ₀ hδ₁ hp₀ t) ih j
  exact antitone_nat_of_succ_le fun t ↦ hsucc t i

/-- Every transition weight in `nodalTransitionProb` is nonnegative when `β, δ ∈ [0, 1]` and
`p ∈ [0, 1]^V`. -/
theorem nodalTransitionProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) (s₁ s₂ : NodeState) :
    0 ≤ nodalTransitionProb G β δ p i s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp only [nodalTransitionProb_susceptible_susceptible,
    nodalTransitionProb_susceptible_infective, nodalTransitionProb_infective_susceptible,
    nodalTransitionProb_infective_infective]
  · exact uninfectedAdjMatrixProb_nonneg G hβ₀ hβ₁ hp i
  · exact sub_nonneg.mpr (uninfectedAdjMatrixProb_le_one G hβ₀ hβ₁ hp i)
  · exact hδ₀
  · exact sub_nonneg.mpr hδ₁

/-- Every transition weight in `nodalTransitionProb` is at most `1` when `β, δ ∈ [0, 1]` and
`p ∈ [0, 1]^V`. -/
theorem nodalTransitionProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) (s₁ s₂ : NodeState) :
    nodalTransitionProb G β δ p i s₁ s₂ ≤ 1 := by
  cases s₁ <;> cases s₂ <;> simp only [nodalTransitionProb_susceptible_susceptible,
    nodalTransitionProb_susceptible_infective, nodalTransitionProb_infective_susceptible,
    nodalTransitionProb_infective_infective]
  · exact uninfectedAdjMatrixProb_le_one G hβ₀ hβ₁ hp i
  · exact sub_le_self 1 (uninfectedAdjMatrixProb_nonneg G hβ₀ hβ₁ hp i)
  · exact hδ₁
  · exact sub_le_self 1 hδ₀

/-- Each nodal transition weight in `nodalTransitionProb` lies in `[0, 1]`. -/
theorem nodalTransitionProb_mem_Icc (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) (s₁ s₂ : NodeState) :
    nodalTransitionProb G β δ p i s₁ s₂ ∈ Set.Icc 0 1 :=
  ⟨nodalTransitionProb_nonneg G hβ₀ hβ₁ hδ₀ hδ₁ hp i s₁ s₂,
    nodalTransitionProb_le_one G hβ₀ hβ₁ hδ₀ hδ₁ hp i s₁ s₂⟩

/-- Each row of the nodal transition probability kernel `nodalTransitionProb` sums to `1`. -/
@[simp]
theorem nodalTransitionProb_sum_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) (s : NodeState) :
    nodalTransitionProb G β δ p i s .susceptible +
      nodalTransitionProb G β δ p i s .infective = 1 := by
  cases s <;> simp

/-- Decomposition of `sisStep` via the nodal transition probabilities `nodalTransitionProb`:
`p_i(t + 1) = (1 - p_i) P(S → I) + p_i (P(I → I) + P(I → S) P(S → I))`. -/
theorem sisStep_eq_nodalTransitionProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) :
    sisStep G β δ p i =
      (1 - p i) * nodalTransitionProb G β δ p i .susceptible .infective +
        p i * (nodalTransitionProb G β δ p i .infective .infective +
          nodalTransitionProb G β δ p i .infective .susceptible *
            nodalTransitionProb G β δ p i .susceptible .infective) := by
  rw [sisStep_def]
  simp only [nodalTransitionProb_susceptible_infective,
    nodalTransitionProb_infective_infective, nodalTransitionProb_infective_susceptible]
  ring

/-- Exact algebraic difference between `sisStep` (Chakrabarti et al. 2008) and `wangSisStep`
(Wang et al. 2003): `sisStep - wangSisStep = (1 / 2) δ p_i (1 - ζ_i)`. -/
theorem sisStep_sub_wangSisStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (β δ : ℝ) (p : V → ℝ) (i : V) :
    sisStep G β δ p i - wangSisStep G β δ p i =
      (1 / 2 : ℝ) * δ * p i * (1 - uninfectedAdjMatrixProb G β p i) := by
  rw [sisStep_def, wangSisStep_def]
  ring

/-- The Wang et al. (2003) update `wangSisStep` is bounded above by `sisStep` when `β ∈ [0, 1]`,
`δ ≥ 0`, and `p ∈ [0, 1]^V`. -/
theorem wangSisStep_le_sisStep (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) :
    wangSisStep G β δ p i ≤ sisStep G β δ p i := by
  have hdiff := sisStep_sub_wangSisStep G β δ p i
  have hzeta := sub_nonneg.mpr (uninfectedAdjMatrixProb_le_one G hβ₀ hβ₁ hp i)
  have hnn : 0 ≤ (1 / 2 : ℝ) * δ * p i * (1 - uninfectedAdjMatrixProb G β p i) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ₀) (hp i).1) hzeta
  linarith

/-- Quantitative non-additivity along an edge `G.Adj u v` when `0 < β` and `δ < 1`: there exist
vectors `p₁, p₂ : V → ℝ` such that `p₁`, `p₂`, and `p₁ + p₂` lie in `[0, 1]^V`,
`sisStep G β δ (p₁ + p₂) v - (sisStep G β δ p₁ v + sisStep G β δ p₂ v) = -(β * (1 - δ))`, and
`sisStep G β δ (p₁ + p₂) v < sisStep G β δ p₁ v + sisStep G β δ p₂ v`. -/
theorem sisStep_not_additive_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 < β) (hδ₁ : δ < 1) {u v : V} (huv : G.Adj u v) :
    ∃ p₁ p₂ : V → ℝ,
      (∀ j, p₁ j ∈ Set.Icc 0 1) ∧ (∀ j, p₂ j ∈ Set.Icc 0 1) ∧
        (∀ j, (p₁ + p₂) j ∈ Set.Icc 0 1) ∧
        sisStep G β δ (p₁ + p₂) v - (sisStep G β δ p₁ v + sisStep G β δ p₂ v) =
          -(β * (1 - δ)) ∧
        sisStep G β δ (p₁ + p₂) v < sisStep G β δ p₁ v + sisStep G β δ p₂ v := by
  classical
  have hne : u ≠ v := G.ne_of_adj huv
  let p₁ : V → ℝ := Pi.single u 1
  let p₂ : V → ℝ := Pi.single v 1
  have hdiff : sisStep G β δ (p₁ + p₂) v - (sisStep G β δ p₁ v + sisStep G β δ p₂ v) =
      -(β * (1 - δ)) := by
    have hz1 : uninfectedAdjMatrixProb G β p₁ v = 1 - β := by
      rw [uninfectedAdjMatrixProb_def, Finset.prod_eq_single u]
      · simp [p₁, adjMatrix_apply, huv.symm]
      · intro j _ hj; simp [p₁, hj]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    have hz2 : uninfectedAdjMatrixProb G β p₂ v = 1 := by
      rw [uninfectedAdjMatrixProb_def, Finset.prod_eq_one]
      intro j _
      by_cases hj : j = v
      · subst hj; simp [adjMatrix_apply]
      · simp [p₂, hj]
    have hz12 : uninfectedAdjMatrixProb G β (p₁ + p₂) v = 1 - β := by
      rw [uninfectedAdjMatrixProb_def, Finset.prod_eq_single u]
      · simp [p₁, p₂, hne, adjMatrix_apply, huv.symm]
      · intro j _ hj
        by_cases hjv : j = v
        · subst hjv; simp [adjMatrix_apply]
        · simp [p₁, p₂, hj, hjv]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    have hp1v : p₁ v = 0 := by simp [p₁, hne.symm]
    have hp2v : p₂ v = 1 := by simp [p₂]
    have hp12v : (p₁ + p₂) v = 1 := by simp [p₁, p₂, hne.symm]
    rw [sisStep_def, sisStep_def, sisStep_def, hz1, hz2, hz12, hp1v, hp2v, hp12v]
    ring
  refine ⟨p₁, p₂, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, hdiff, ?_⟩
  · simp only [p₁, Pi.single_apply]; split_ifs <;> constructor <;> norm_num
  · simp only [p₂, Pi.single_apply]; split_ifs <;> constructor <;> norm_num
  · simp only [p₁, p₂, Pi.add_apply, Pi.single_apply]
    by_cases hju : j = u
    · subst hju; simp [hne]
    · by_cases hjv : j = v
      · subst hjv; simp [hju]
      · simp [hju, hjv]
  · nlinarith [mul_pos hβ₀ (sub_pos.mpr hδ₁)]

/-- Quadratic non-additivity at a vertex `v` with two distinct neighbors `u₁ ≠ u₂` (valid for
all `δ`, including `δ = 1`, when `0 < β`): there exist vectors `p₁, p₂ : V → ℝ` such that
`p₁`, `p₂`, and `p₁ + p₂` lie in `[0, 1]^V`,
`sisStep G β δ (p₁ + p₂) v - (sisStep G β δ p₁ v + sisStep G β δ p₂ v) = -(β ^ 2)`, and
`sisStep G β δ (p₁ + p₂) v < sisStep G β δ p₁ v + sisStep G β δ p₂ v`. -/
theorem sisStep_not_additive_of_two_neighbors (G : SimpleGraph V)
    [DecidableRel G.Adj] {β : ℝ} (hβ₀ : 0 < β) (δ : ℝ) {v u₁ u₂ : V}
    (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (h12 : u₁ ≠ u₂) :
    ∃ p₁ p₂ : V → ℝ,
      (∀ j, p₁ j ∈ Set.Icc 0 1) ∧ (∀ j, p₂ j ∈ Set.Icc 0 1) ∧
        (∀ j, (p₁ + p₂) j ∈ Set.Icc 0 1) ∧
        sisStep G β δ (p₁ + p₂) v - (sisStep G β δ p₁ v + sisStep G β δ p₂ v) = -(β ^ 2) ∧
        sisStep G β δ (p₁ + p₂) v < sisStep G β δ p₁ v + sisStep G β δ p₂ v := by
  classical
  let p₁ : V → ℝ := Pi.single u₁ 1
  let p₂ : V → ℝ := Pi.single u₂ 1
  have hv1 : v ≠ u₁ := G.ne_of_adj hvu₁
  have hv2 : v ≠ u₂ := G.ne_of_adj hvu₂
  have hdiff : sisStep G β δ (p₁ + p₂) v - (sisStep G β δ p₁ v + sisStep G β δ p₂ v) =
      -(β ^ 2) := by
    have hz1 : uninfectedAdjMatrixProb G β p₁ v = 1 - β := by
      rw [uninfectedAdjMatrixProb_def, Finset.prod_eq_single u₁]
      · simp [p₁, adjMatrix_apply, hvu₁]
      · intro j _ hj; simp [p₁, hj]
      · intro hm; exact absurd (Finset.mem_univ u₁) hm
    have hz2 : uninfectedAdjMatrixProb G β p₂ v = 1 - β := by
      rw [uninfectedAdjMatrixProb_def, Finset.prod_eq_single u₂]
      · simp [p₂, adjMatrix_apply, hvu₂]
      · intro j _ hj; simp [p₂, hj]
      · intro hm; exact absurd (Finset.mem_univ u₂) hm
    have hz12 : uninfectedAdjMatrixProb G β (p₁ + p₂) v = (1 - β) * (1 - β) := by
      rw [uninfectedAdjMatrixProb_def,
        ← Finset.prod_subset (Finset.subset_univ ({u₁, u₂} : Finset V))]
      · rw [Finset.prod_pair h12]
        simp [p₁, p₂, h12, h12.symm, adjMatrix_apply, hvu₁, hvu₂]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [p₁, p₂, hj.1, hj.2]
    have hp1v : p₁ v = 0 := by simp [p₁, hv1]
    have hp2v : p₂ v = 0 := by simp [p₂, hv2]
    have hp12v : (p₁ + p₂) v = 0 := by simp [p₁, p₂, hv1, hv2]
    rw [sisStep_def, sisStep_def, sisStep_def, hz1, hz2, hz12, hp1v, hp2v, hp12v]
    ring
  refine ⟨p₁, p₂, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, hdiff, ?_⟩
  · simp only [p₁, Pi.single_apply]; split_ifs <;> constructor <;> norm_num
  · simp only [p₂, Pi.single_apply]; split_ifs <;> constructor <;> norm_num
  · simp only [p₁, p₂, Pi.add_apply, Pi.single_apply]
    by_cases hj1 : j = u₁
    · subst hj1; simp [h12]
    · by_cases hj2 : j = u₂
      · subst hj2; simp [hj1]
      · simp [hj1, hj2]
  · have hsq : 0 < β ^ 2 := sq_pos_of_pos hβ₀
    linarith

/-- On any connected graph with `|V| ≥ 2`, `sisStep G β δ` is nonlinear on `[0, 1]^V` whenever
`0 < β` and `δ < 1`. -/
theorem sisStep_not_linear_of_connected [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {β δ : ℝ} (hβ₀ : 0 < β) (hδ₁ : δ < 1) :
    ¬ ∃ L : (V → ℝ) →ₗ[ℝ] (V → ℝ),
      ∀ p : V → ℝ, (∀ j, p j ∈ Set.Icc 0 1) → sisStep G β δ p = L p := by
  classical
  rintro ⟨L, hL⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hG u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ z _ huz _ =>
    obtain ⟨p₁, p₂, hp₁, hp₂, hp₁₂, _, hlt⟩ :=
      sisStep_not_additive_of_adj G hβ₀ hδ₁ huz
    have h1 := congrFun (hL p₁ hp₁) z
    have h2 := congrFun (hL p₂ hp₂) z
    have h12 := congrFun (hL (p₁ + p₂) hp₁₂) z
    rw [map_add, Pi.add_apply] at h12
    linarith

end DiscreteTimeSIS

end Papers.arxiv_2607_14048
