module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, Mitchell A. Taylor, Peiyang
   Yu, "Grothendieck's theorem for Bessel sequences", arXiv:2608.12280,
   https://arxiv.org/abs/2608.12280v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Step-Function Realization on Unit-Interval Partitions (`arXiv:2608.12280v1`)

This module formalizes the finite step-function construction on weighted interval partitions of
$[0, 1]$, the realization of matrices in the convex hull of unit-ball rank-one Hermitian outer
products as $L^2([0, 1])$ correlation matrices of functions in the closed unit ball of
$L^\infty([0, 1])$, and the sharp $K = 1$ diagonal optimality lower bound for
*Grothendieck's theorem for Bessel sequences* by Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu
(`arXiv:2608.12280v1`).

Given nonnegative weights $p_0, \dots, p_{m - 1} \ge 0$ summing to $1$ and vectors
$\zeta^{(0)}, \dots, \zeta^{(m - 1)}$ with coordinate norms at most $1$, we partition $[0, 1)$ into
half-open intervals $I_r = [\sum_{s < r} p_s, \sum_{s \le r} p_s)$ of Lebesgue measure $p_r$, check
almost-everywhere equivalence with the closed-final-interval partition closing the top endpoint at
$1$, and define the piecewise-constant step functions $f_j = \sum_r \zeta_j^{(r)} \mathbf{1}_{I_r}$.
Their $L^2([0, 1])$ correlation integrals equal $\sum_r p_r \zeta_j^{(r)} \overline{\zeta_k^{(r)}}$,
bridging finite convex combinations of rank-one outer products $\zeta \zeta^*$ to the unit ball of
$L^\infty([0, 1])$.

## Main declarations

- **Weight prefix sums and unit-interval partition cells**
  (`Papers.arxiv_2608_12280.MeasureTheory`):
  `weightPrefixSum`, `weightPrefixSum_zero`, `weightPrefixSum_succ`, `weightPrefixSum_card`,
  `monotone_weightPrefixSum`, `weightIntervalCell`, `measurableSet_weightIntervalCell`,
  `pairwiseDisjoint_weightIntervalCell`, `weightIntervalCell_subset_Ico`,
  `weightIntervalCell_subset_Icc`, `iUnion_weightIntervalCell_eq_Ico`,
  `volumeReal_weightIntervalCell`, `volume_weightIntervalCell`, `weightClosedFinalCell`,
  `measurableSet_weightClosedFinalCell`, `pairwiseDisjoint_weightClosedFinalCell`,
  `iUnion_weightClosedFinalCell_eq_Icc`, `weightIntervalCell_ae_eq_weightClosedFinalCell`.
- **Piecewise-constant step functions and $L^\infty([0, 1])$ lifting**
  (`Papers.arxiv_2608_12280.MeasureTheory`):
  `stepPartitionFun`, `stepPartitionFun_of_mem_cell`, `stepPartitionClosedFinalFun`,
  `stepPartitionClosedFinalFun_of_mem_cell`, `stepPartitionFun_ae_eq_stepPartitionClosedFinalFun`,
  `measurable_stepPartitionFun`, `norm_stepPartitionFun_le`,
  `integrableOn_stepPartitionFun_mul_star`, `integral_stepPartitionFun_mul_star`,
  `memLp_top_stepPartitionFun`, `stepPartitionLpTop`, `coeFn_stepPartitionLpTop`,
  `norm_stepPartitionLpTop_le_one`, `integrableOn_stepPartitionLpTop_mul_star`,
  `integral_stepPartitionLpTop_mul_star`.
- **Convex-hull-to-$L^\infty([0, 1])$ realization bridge**
  (`Papers.arxiv_2608_12280.MeasureTheory`):
  `exists_measurable_step_of_mem_convexHull_vecMulVec`,
  `exists_lpTop_of_mem_convexHull_vecMulVec`.
- **Unit-ball $L^\infty([0, 1])$ diagonal optimality bound**
  (`Papers.arxiv_2608_12280.MeasureTheory`):
  `integral_Icc_mul_star_self_re_le_one`,
  `integral_Icc_mul_star_self_re_le_one_of_aestronglyMeasurable`,
  `one_le_of_unit_diag_integral_lpTop`, `one_le_of_unit_diag_integral_measurable`.

## Source correspondence

- `\label{fct}` and `\label{thm:main1:finite}` (`paper.tex`,
  lines 476–522): `weightPrefixSum`, `weightIntervalCell`, `weightClosedFinalCell`,
  `weightIntervalCell_ae_eq_weightClosedFinalCell`, `stepPartitionFun`,
  `integral_stepPartitionFun_mul_star`, `stepPartitionLpTop`,
  `integral_stepPartitionLpTop_mul_star`,
  `exists_measurable_step_of_mem_convexHull_vecMulVec`, `exists_lpTop_of_mem_convexHull_vecMulVec`.
- `\label{thm:main1}` and `\label{thm:main1:finite}` (`paper.tex`,
  lines 156–165, 485): `integral_Icc_mul_star_self_re_le_one`, `one_le_of_unit_diag_integral_lpTop`,
  `one_le_of_unit_diag_integral_measurable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ENNReal

namespace Papers.arxiv_2608_12280

open _root_.MeasureTheory

namespace MeasureTheory

/-! ### 1. Weight Prefix Sums and Unit-Interval Partition Cells -/

section IntervalCells

/-- Prefix sum $\sum_{r < k} p_r$ of a weight vector $p : \mathrm{Fin}\, m \to \mathbb{R}$. -/
def weightPrefixSum {m : ℕ} (p : Fin m → ℝ) (k : ℕ) : ℝ := ∑ r : Fin m with r.1 < k, p r

/-- Definitional expansion of `MeasureTheory.weightPrefixSum`. -/
theorem weightPrefixSum_def {m : ℕ} (p : Fin m → ℝ) (k : ℕ) :
    weightPrefixSum p k = ∑ r : Fin m with r.1 < k, p r := rfl

/-- The empty prefix sum of `p` at `k = 0` vanishes. -/
@[simp]
theorem weightPrefixSum_zero {m : ℕ} (p : Fin m → ℝ) : weightPrefixSum p 0 = 0 := by
  simp [weightPrefixSum]

/-- Stepping across `r : Fin m` increments `weightPrefixSum p r.1` by `p r`. -/
theorem weightPrefixSum_succ {m : ℕ} (p : Fin m → ℝ) (r : Fin m) :
    weightPrefixSum p (r.1 + 1) = weightPrefixSum p r.1 + p r := by
  rw [weightPrefixSum_def, weightPrefixSum_def]
  have hfilter : ({s : Fin m | s.1 < r.1 + 1} : Finset (Fin m)) =
      insert r ({s : Fin m | s.1 < r.1} : Finset (Fin m)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

/-- At `k = m`, `weightPrefixSum p m` equals the total sum `∑ r : Fin m, p r`. -/
theorem weightPrefixSum_card {m : ℕ} (p : Fin m → ℝ) : weightPrefixSum p m = ∑ r : Fin m, p r := by
  rw [weightPrefixSum_def, Finset.filter_true_of_mem fun r _ ↦ r.2]

/-- If all weights `p r` are nonnegative, `weightPrefixSum p` is monotone in `k`. -/
theorem monotone_weightPrefixSum {m : ℕ} {p : Fin m → ℝ} (hp : ∀ r : Fin m, 0 ≤ p r) :
    Monotone (weightPrefixSum p) := fun _ _ hkl ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hr ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega)
    (fun r _ _ ↦ hp r)

/-- Half-open partition cell $I_r = [\sum_{s < r} p_s, \sum_{s \le r} p_s)$ for `r : Fin m`. -/
def weightIntervalCell {m : ℕ} (p : Fin m → ℝ) (r : Fin m) : Set ℝ :=
  Set.Ico (weightPrefixSum p r.1) (weightPrefixSum p (r.1 + 1))

/-- Definitional expansion of `MeasureTheory.weightIntervalCell`. -/
theorem weightIntervalCell_def {m : ℕ} (p : Fin m → ℝ) (r : Fin m) :
    weightIntervalCell p r = Set.Ico (weightPrefixSum p r.1) (weightPrefixSum p (r.1 + 1)) := rfl

/-- Every interval cell `weightIntervalCell p r` is Borel measurable. -/
theorem measurableSet_weightIntervalCell {m : ℕ} (p : Fin m → ℝ) (r : Fin m) :
    MeasurableSet (weightIntervalCell p r) := measurableSet_Ico

/-- For nonnegative weights `p`, the cells `weightIntervalCell p r` are pairwise disjoint. -/
theorem pairwiseDisjoint_weightIntervalCell {m : ℕ} {p : Fin m → ℝ} (hp : ∀ r : Fin m, 0 ≤ p r) :
    (Set.univ : Set (Fin m)).PairwiseDisjoint (weightIntervalCell p) := by
  intro r _ s _ hrs
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · exact Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦
      (ht₁.2.trans_le (monotone_weightPrefixSum hp hlt)).not_ge ht₂.1
  · exact (hrs rfl).elim
  · exact Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦
      (ht₂.2.trans_le (monotone_weightPrefixSum hp hgt)).not_ge ht₁.1

/-- For nonnegative weights summing to `1`, each `weightIntervalCell p r` lies in `[0, 1)`. -/
theorem weightIntervalCell_subset_Ico {m : ℕ} {p : Fin m → ℝ}
    (hp_nonneg : ∀ r : Fin m, 0 ≤ p r) (hp_sum : ∑ r : Fin m, p r = 1) (r : Fin m) :
    weightIntervalCell p r ⊆ Set.Ico (0 : ℝ) 1 := fun _ ht ↦ by
  have h0 : 0 ≤ weightPrefixSum p r.1 := by
    simpa [weightPrefixSum_zero] using monotone_weightPrefixSum hp_nonneg (Nat.zero_le r.1)
  have h1 : weightPrefixSum p (r.1 + 1) ≤ 1 :=
    (monotone_weightPrefixSum hp_nonneg r.2).trans_eq (by rw [weightPrefixSum_card, hp_sum])
  exact ⟨h0.trans ht.1, ht.2.trans_le h1⟩

/-- For nonnegative weights summing to `1`, each `weightIntervalCell p r` lies in `[0, 1]`. -/
theorem weightIntervalCell_subset_Icc {m : ℕ} {p : Fin m → ℝ}
    (hp_nonneg : ∀ r : Fin m, 0 ≤ p r) (hp_sum : ∑ r : Fin m, p r = 1) (r : Fin m) :
    weightIntervalCell p r ⊆ Set.Icc (0 : ℝ) 1 :=
  (weightIntervalCell_subset_Ico hp_nonneg hp_sum r).trans Set.Ico_subset_Icc_self

private theorem biUnion_range_Ico_eq_Ico {a : ℕ → ℝ} (ha : Monotone a) :
    ∀ n : ℕ, (⋃ k ∈ Finset.range n, Set.Ico (a k) (a (k + 1))) = Set.Ico (a 0) (a n)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm,
      biUnion_range_Ico_eq_Ico ha n,
      Set.Ico_union_Ico_eq_Ico (ha (Nat.zero_le n)) (ha (Nat.le_succ n))]

/-- For nonnegative weights summing to `1`, `⋃ r, weightIntervalCell p r = [0, 1)`. -/
theorem iUnion_weightIntervalCell_eq_Ico {m : ℕ} {p : Fin m → ℝ}
    (hp_nonneg : ∀ r : Fin m, 0 ≤ p r) (hp_sum : ∑ r : Fin m, p r = 1) :
    (⋃ r : Fin m, weightIntervalCell p r) = Set.Ico (0 : ℝ) 1 := by
  have hbi : (⋃ r : Fin m, weightIntervalCell p r) =
      ⋃ k ∈ Finset.range m, Set.Ico (weightPrefixSum p k) (weightPrefixSum p (k + 1)) := by
    ext t; simp [weightIntervalCell_def, Fin.exists_iff]
  rw [hbi, biUnion_range_Ico_eq_Ico (monotone_weightPrefixSum hp_nonneg) m,
    weightPrefixSum_zero, weightPrefixSum_card, hp_sum]

/-- Real-valued Lebesgue measure of `weightIntervalCell p r` when `0 ≤ p r`. -/
theorem volumeReal_weightIntervalCell {m : ℕ} {p : Fin m → ℝ} {r : Fin m} (hp : 0 ≤ p r) :
    volume.real (weightIntervalCell p r) = p r := by
  rw [Measure.real, weightIntervalCell_def, Real.volume_Ico, weightPrefixSum_succ,
    add_sub_cancel_left, ENNReal.toReal_ofReal hp]

/-- Extended-real Lebesgue measure of `weightIntervalCell p r` when `0 ≤ p r`. -/
theorem volume_weightIntervalCell {m : ℕ} {p : Fin m → ℝ} {r : Fin m} (hp : 0 ≤ p r) :
    volume (weightIntervalCell p r) = ENNReal.ofReal (p r) := by
  have hfin : volume (weightIntervalCell p r) ≠ ⊤ := by
    rw [weightIntervalCell_def]; exact measure_Ico_lt_top.ne
  rw [← ofReal_measureReal hfin, volumeReal_weightIntervalCell hp]

/-- Closed-final-interval partition cell $I_r = [\sum_{s < r} p_s, \sum_{s \le r} p_s)$ for
$r + 1 < m$ and $I_{m - 1} = [\sum_{s < m - 1} p_s, 1]$ for $r + 1 = m$. -/
def weightClosedFinalCell {m : ℕ} (p : Fin m → ℝ) (r : Fin m) : Set ℝ :=
  if r.1 + 1 < m then Set.Ico (weightPrefixSum p r.1) (weightPrefixSum p (r.1 + 1))
  else Set.Icc (weightPrefixSum p r.1) 1

/-- Definitional expansion of `MeasureTheory.weightClosedFinalCell`. -/
theorem weightClosedFinalCell_def {m : ℕ} (p : Fin m → ℝ) (r : Fin m) :
    weightClosedFinalCell p r =
      if r.1 + 1 < m then Set.Ico (weightPrefixSum p r.1) (weightPrefixSum p (r.1 + 1))
      else Set.Icc (weightPrefixSum p r.1) 1 := rfl

/-- Every cell `weightClosedFinalCell p r` is Borel measurable. -/
theorem measurableSet_weightClosedFinalCell {m : ℕ} (p : Fin m → ℝ) (r : Fin m) :
    MeasurableSet (weightClosedFinalCell p r) := by
  rw [weightClosedFinalCell_def]; split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Icc

/-- Under nonnegative weights, the cells `weightClosedFinalCell p r` are pairwise disjoint. -/
theorem pairwiseDisjoint_weightClosedFinalCell {m : ℕ} {p : Fin m → ℝ} (hp : ∀ r : Fin m, 0 ≤ p r) :
    (Set.univ : Set (Fin m)).PairwiseDisjoint (weightClosedFinalCell p) := by
  have haux : ∀ {r s : Fin m}, r < s →
      Disjoint (weightClosedFinalCell p r) (weightClosedFinalCell p s) := fun {r s} hlt ↦ by
    have hr_lt : r.1 + 1 < m := Nat.lt_of_le_of_lt hlt s.2
    have hle := monotone_weightPrefixSum hp hlt
    simp only [weightClosedFinalCell_def, hr_lt, ↓reduceIte]
    split_ifs <;> exact Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦ (ht₁.2.trans_le hle).not_ge ht₂.1
  intro r _ s _ hrs
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · exact haux hlt
  · exact (hrs rfl).elim
  · exact (haux hgt).symm

/-- For nonnegative weights summing to `1`, `⋃ r, weightClosedFinalCell p r = [0, 1]`. -/
theorem iUnion_weightClosedFinalCell_eq_Icc {m : ℕ} {p : Fin m → ℝ}
    (hp_nonneg : ∀ r : Fin m, 0 ≤ p r) (hp_sum : ∑ r : Fin m, p r = 1) :
    (⋃ r : Fin m, weightClosedFinalCell p r) = Set.Icc (0 : ℝ) 1 := by
  have hm : 0 < m := by
    by_contra! hm0; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0; simp at hp_sum
  refine Set.Subset.antisymm (Set.iUnion_subset fun r ↦ ?_) fun t ht ↦ ?_
  · rw [weightClosedFinalCell_def]; split_ifs
    · exact weightIntervalCell_subset_Icc hp_nonneg hp_sum r
    · intro x hx
      have h0 : 0 ≤ weightPrefixSum p r.1 := by
        simpa [weightPrefixSum_zero] using monotone_weightPrefixSum hp_nonneg (Nat.zero_le r.1)
      exact ⟨h0.trans hx.1, hx.2⟩
  · rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
    · have ht_mem : t ∈ ⋃ r : Fin m, weightIntervalCell p r := by
        rw [iUnion_weightIntervalCell_eq_Ico hp_nonneg hp_sum]; exact ⟨ht.1, ht_lt⟩
      obtain ⟨r, hr_mem⟩ := Set.mem_iUnion.mp ht_mem
      refine Set.mem_iUnion.mpr ⟨r, ?_⟩; rw [weightClosedFinalCell_def]; split_ifs
      · exact hr_mem
      · exact ⟨hr_mem.1, ht_lt.le⟩
    · let r_last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      have hnot_lt : ¬ (r_last.1 + 1 < m) := by dsimp [r_last]; omega
      refine Set.mem_iUnion.mpr ⟨r_last, ?_⟩
      simp only [weightClosedFinalCell_def, hnot_lt, ↓reduceIte]
      exact ⟨(monotone_weightPrefixSum hp_nonneg r_last.2.le).trans_eq
        (by rw [weightPrefixSum_card, hp_sum]), le_rfl⟩

/-- When `∑ r, p r = 1`, `weightIntervalCell p r =ᵐ[volume] weightClosedFinalCell p r`. -/
theorem weightIntervalCell_ae_eq_weightClosedFinalCell {m : ℕ} {p : Fin m → ℝ}
    (hp_sum : ∑ r : Fin m, p r = 1) (r : Fin m) :
    weightIntervalCell p r =ᵐ[volume] weightClosedFinalCell p r := by
  rw [weightIntervalCell_def, weightClosedFinalCell_def]; split_ifs with hr
  · rfl
  · rw [show r.1 + 1 = m by omega, weightPrefixSum_card, hp_sum]; exact Ico_ae_eq_Icc

end IntervalCells

/-! ### 2. Piecewise-Constant Step Functions and `L^∞([0, 1])` Lifting -/

section StepPartition

/-- Piecewise-constant step function $f_j(t) = \sum_{r=0}^{m-1} \zeta_j^{(r)} \mathbf{1}_{I_r}(t)$
associated with weights `p : Fin m → ℝ` and vectors `ζ : Fin m → ι → 𝕜`. -/
noncomputable def stepPartitionFun {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) (t : ℝ) : 𝕜 :=
  ∑ r : Fin m, (weightIntervalCell p r).indicator (fun _ ↦ ζ r j) t

/-- Definitional expansion of `MeasureTheory.stepPartitionFun`. -/
theorem stepPartitionFun_def {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) (t : ℝ) :
    stepPartitionFun p ζ j t = ∑ r : Fin m, (weightIntervalCell p r).indicator (fun _ ↦ ζ r j) t :=
  rfl

/-- For nonnegative weights `p`, `stepPartitionFun p ζ j` equals `ζ r j` on
`weightIntervalCell p r`. -/
theorem stepPartitionFun_of_mem_cell {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    {p : Fin m → ℝ} {ζ : Fin m → ι → 𝕜} {r : Fin m} {t : ℝ}
    (hp : ∀ s : Fin m, 0 ≤ p s) (hr : t ∈ weightIntervalCell p r) (j : ι) :
    stepPartitionFun p ζ j t = ζ r j := by
  rw [stepPartitionFun_def, Finset.sum_eq_single r]
  · exact Set.indicator_of_mem hr _
  · exact fun s _ hsr ↦ Set.indicator_of_notMem (Set.disjoint_left.mp
      (pairwiseDisjoint_weightIntervalCell hp (Set.mem_univ r) (Set.mem_univ s) hsr.symm) hr) _
  · exact fun h ↦ (h (Finset.mem_univ r)).elim

/-- Piecewise-constant step function built from the closed-final-interval partition
`weightClosedFinalCell p`. -/
noncomputable def stepPartitionClosedFinalFun {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) (t : ℝ) : 𝕜 :=
  ∑ r : Fin m, (weightClosedFinalCell p r).indicator (fun _ ↦ ζ r j) t

/-- Definitional expansion of `MeasureTheory.stepPartitionClosedFinalFun`. -/
theorem stepPartitionClosedFinalFun_def {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) (t : ℝ) :
    stepPartitionClosedFinalFun p ζ j t =
      ∑ r : Fin m, (weightClosedFinalCell p r).indicator (fun _ ↦ ζ r j) t := rfl

/-- For nonnegative weights `p`, `stepPartitionClosedFinalFun p ζ j` equals `ζ r j` on
`weightClosedFinalCell p r`. -/
theorem stepPartitionClosedFinalFun_of_mem_cell {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    {p : Fin m → ℝ} {ζ : Fin m → ι → 𝕜} {r : Fin m} {t : ℝ}
    (hp : ∀ s : Fin m, 0 ≤ p s) (hr : t ∈ weightClosedFinalCell p r) (j : ι) :
    stepPartitionClosedFinalFun p ζ j t = ζ r j := by
  rw [stepPartitionClosedFinalFun_def, Finset.sum_eq_single r]
  · exact Set.indicator_of_mem hr _
  · exact fun s _ hsr ↦ Set.indicator_of_notMem (Set.disjoint_left.mp
      (pairwiseDisjoint_weightClosedFinalCell hp (Set.mem_univ r) (Set.mem_univ s) hsr.symm) hr) _
  · exact fun h ↦ (h (Finset.mem_univ r)).elim

/-- When `∑ r, p r = 1`, `stepPartitionFun p ζ j` agrees almost everywhere with
`stepPartitionClosedFinalFun p ζ j`. -/
theorem stepPartitionFun_ae_eq_stepPartitionClosedFinalFun {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    {p : Fin m → ℝ} (hp_sum : ∑ r : Fin m, p r = 1) (ζ : Fin m → ι → 𝕜) (j : ι) :
    stepPartitionFun p ζ j =ᵐ[volume] stepPartitionClosedFinalFun p ζ j := by
  have hcell : ∀ r : Fin m,
      (weightIntervalCell p r).indicator (fun _ : ℝ ↦ ζ r j) =ᵐ[volume]
        (weightClosedFinalCell p r).indicator (fun _ : ℝ ↦ ζ r j) := fun r ↦
    indicator_ae_eq_of_ae_eq_set (weightIntervalCell_ae_eq_weightClosedFinalCell hp_sum r)
  filter_upwards [eventually_all.mpr hcell] with t ht
  exact Finset.sum_congr rfl fun r _ ↦ ht r

/-- Every step function `stepPartitionFun p ζ j` is Borel measurable on `ℝ`. -/
theorem measurable_stepPartitionFun {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) : Measurable (stepPartitionFun p ζ j) := by
  unfold stepPartitionFun
  exact Finset.measurable_sum Finset.univ fun r _ ↦
    measurable_const.indicator (measurableSet_weightIntervalCell p r)

private theorem norm_stepPartitionFun_le_sum {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) (t : ℝ) :
    ‖stepPartitionFun p ζ j t‖ ≤ ∑ r : Fin m, ‖ζ r j‖ := by
  rw [stepPartitionFun_def]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ norm_indicator_le_norm_self _ _)

/-- For nonnegative weights `p` and `‖ζ r j‖ ≤ 1`, `‖stepPartitionFun p ζ j t‖ ≤ 1` on `ℝ`. -/
theorem norm_stepPartitionFun_le {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    {p : Fin m → ℝ} {ζ : Fin m → ι → 𝕜}
    (hp : ∀ r : Fin m, 0 ≤ p r) (hζ : ∀ r j, ‖ζ r j‖ ≤ 1) (j : ι) (t : ℝ) :
    ‖stepPartitionFun p ζ j t‖ ≤ 1 := by
  by_cases hmem : ∃ r : Fin m, t ∈ weightIntervalCell p r
  · obtain ⟨r, hr⟩ := hmem; rw [stepPartitionFun_of_mem_cell hp hr j]; exact hζ r j
  · push Not at hmem
    rw [stepPartitionFun_def, Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (hmem r) _,
      norm_zero]
    exact zero_le_one

/-- Pairwise products `t ↦ stepPartitionFun p ζ j t * star (stepPartitionFun p ζ k t)` are
Lebesgue integrable on `[0, 1]`. -/
theorem integrableOn_stepPartitionFun_mul_star {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j k : ι) :
    IntegrableOn (fun t ↦ stepPartitionFun p ζ j t * star (stepPartitionFun p ζ k t))
      (Set.Icc (0 : ℝ) 1) volume := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hmeas : Measurable fun t ↦ stepPartitionFun p ζ j t * star (stepPartitionFun p ζ k t) :=
    (measurable_stepPartitionFun p ζ j).mul
      (continuous_star.measurable.comp (measurable_stepPartitionFun p ζ k))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((∑ r : Fin m, ‖ζ r j‖) * (∑ r : Fin m, ‖ζ r k‖)) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul (norm_stepPartitionFun_le_sum p ζ j t) (norm_stepPartitionFun_le_sum p ζ k t)
    (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

private theorem stepPartitionFun_mul_star_eq_sum_indicator {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    {p : Fin m → ℝ} (hp : ∀ r : Fin m, 0 ≤ p r) (ζ : Fin m → ι → 𝕜) (j k : ι) (t : ℝ) :
    stepPartitionFun p ζ j t * star (stepPartitionFun p ζ k t) =
      ∑ r : Fin m, (weightIntervalCell p r).indicator (fun _ ↦ ζ r j * star (ζ r k)) t := by
  by_cases hmem : ∃ r : Fin m, t ∈ weightIntervalCell p r
  · obtain ⟨r, hr⟩ := hmem
    rw [stepPartitionFun_of_mem_cell hp hr j, stepPartitionFun_of_mem_cell hp hr k]
    symm; rw [Finset.sum_eq_single r]
    · exact Set.indicator_of_mem hr _
    · exact fun s _ hsr ↦ Set.indicator_of_notMem (Set.disjoint_left.mp
        (pairwiseDisjoint_weightIntervalCell hp (Set.mem_univ r) (Set.mem_univ s) hsr.symm) hr) _
    · exact fun h ↦ (h (Finset.mem_univ r)).elim
  · push Not at hmem
    rw [stepPartitionFun_def, Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (hmem r) _,
      zero_mul, Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (hmem r) _]

/-- For nonnegative weights summing to `1`, the `[0, 1]` correlation integral of
`stepPartitionFun p ζ j` against `star (stepPartitionFun p ζ k)` equals
`∑ r : Fin m, (p r : 𝕜) * (ζ r j * star (ζ r k))`. -/
theorem integral_stepPartitionFun_mul_star {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    {p : Fin m → ℝ} (hp_nonneg : ∀ r : Fin m, 0 ≤ p r) (hp_sum : ∑ r : Fin m, p r = 1)
    (ζ : Fin m → ι → 𝕜) (j k : ι) :
    ∫ t in Set.Icc (0 : ℝ) 1, stepPartitionFun p ζ j t * star (stepPartitionFun p ζ k t) =
      ∑ r : Fin m, (p r : 𝕜) * (ζ r j * star (ζ r k)) := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hfun : (fun t ↦ stepPartitionFun p ζ j t * star (stepPartitionFun p ζ k t)) =
      fun t ↦ ∑ r ∈ (Finset.univ : Finset (Fin m)),
        (weightIntervalCell p r).indicator (fun _ ↦ ζ r j * star (ζ r k)) t :=
    funext (stepPartitionFun_mul_star_eq_sum_indicator hp_nonneg ζ j k)
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin m)),
      Integrable ((weightIntervalCell p r).indicator (fun _ : ℝ ↦ ζ r j * star (ζ r k)))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun r _ ↦
    (integrable_const (ζ r j * star (ζ r k))).indicator (measurableSet_weightIntervalCell p r)
  rw [hfun, integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_indicator (measurableSet_weightIntervalCell p r),
    Measure.restrict_restrict (measurableSet_weightIntervalCell p r),
    Set.inter_eq_left.mpr (weightIntervalCell_subset_Icc hp_nonneg hp_sum r),
    setIntegral_const, volumeReal_weightIntervalCell (hp_nonneg r), RCLike.real_smul_eq_coe_mul]

/-- Every step function `stepPartitionFun p ζ j` belongs to `MemLp · ⊤` on `[0, 1]`. -/
theorem memLp_top_stepPartitionFun {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) :
    MemLp (stepPartitionFun p ζ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_top_of_bound (measurable_stepPartitionFun p ζ j).aestronglyMeasurable
    (∑ r : Fin m, ‖ζ r j‖) (Eventually.of_forall (norm_stepPartitionFun_le_sum p ζ j))

/-- Equivalence class in $L^\infty([0, 1]; \mathbb{K})$ of `stepPartitionFun p ζ j`. -/
noncomputable def stepPartitionLpTop {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) :
    Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_top_stepPartitionFun p ζ j).toLp (stepPartitionFun p ζ j)

/-- Definitional expansion of `MeasureTheory.stepPartitionLpTop`. -/
theorem stepPartitionLpTop_def {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) :
    stepPartitionLpTop p ζ j = (memLp_top_stepPartitionFun p ζ j).toLp (stepPartitionFun p ζ j) :=
  rfl

/-- `stepPartitionLpTop p ζ j` agrees almost everywhere on `[0, 1]` with `stepPartitionFun p ζ j`.
-/
theorem coeFn_stepPartitionLpTop {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j : ι) :
    (stepPartitionLpTop p ζ j : ℝ → 𝕜) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      stepPartitionFun p ζ j :=
  (memLp_top_stepPartitionFun p ζ j).coeFn_toLp

/-- For nonnegative weights `p` and `‖ζ r j‖ ≤ 1`, `‖stepPartitionLpTop p ζ j‖ ≤ 1`. -/
theorem norm_stepPartitionLpTop_le_one {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    {p : Fin m → ℝ} {ζ : Fin m → ι → 𝕜}
    (hp : ∀ r : Fin m, 0 ≤ p r) (hζ : ∀ r j, ‖ζ r j‖ ≤ 1) (j : ι) :
    ‖stepPartitionLpTop p ζ j‖ ≤ 1 := by
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      ‖(stepPartitionLpTop p ζ j : ℝ → 𝕜) t‖ ≤ 1 := by
    filter_upwards [coeFn_stepPartitionLpTop p ζ j] with t ht
    rw [ht]; exact norm_stepPartitionFun_le hp hζ j t
  simpa using Lp.norm_le_of_ae_bound (f := stepPartitionLpTop p ζ j) zero_le_one hae

private theorem coeFn_stepPartitionLpTop_mul_star {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j k : ι) :
    (fun t ↦ (stepPartitionLpTop p ζ j : ℝ → 𝕜) t *
        star ((stepPartitionLpTop p ζ k : ℝ → 𝕜) t)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ stepPartitionFun p ζ j t * star (stepPartitionFun p ζ k t) := by
  filter_upwards [coeFn_stepPartitionLpTop p ζ j, coeFn_stepPartitionLpTop p ζ k] with _ htj htk
  rw [htj, htk]

/-- Pairwise correlation products of `stepPartitionLpTop p ζ` are Lebesgue integrable on `[0, 1]`.
-/
theorem integrableOn_stepPartitionLpTop_mul_star {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜) (j k : ι) :
    IntegrableOn
      (fun t ↦ (stepPartitionLpTop p ζ j : ℝ → 𝕜) t *
        star ((stepPartitionLpTop p ζ k : ℝ → 𝕜) t))
      (Set.Icc (0 : ℝ) 1) volume :=
  (integrableOn_stepPartitionFun_mul_star p ζ j k).congr
    (coeFn_stepPartitionLpTop_mul_star p ζ j k).symm

/-- For nonnegative weights summing to `1`, the `[0, 1]` correlation integral of
`stepPartitionLpTop p ζ j` against `star (stepPartitionLpTop p ζ k)` equals
`∑ r : Fin m, (p r : 𝕜) * (ζ r j * star (ζ r k))`. -/
theorem integral_stepPartitionLpTop_mul_star {𝕜 ι : Type*} [RCLike 𝕜] {m : ℕ}
    {p : Fin m → ℝ} (hp_nonneg : ∀ r : Fin m, 0 ≤ p r) (hp_sum : ∑ r : Fin m, p r = 1)
    (ζ : Fin m → ι → 𝕜) (j k : ι) :
    ∫ t in Set.Icc (0 : ℝ) 1,
        (stepPartitionLpTop p ζ j : ℝ → 𝕜) t *
          star ((stepPartitionLpTop p ζ k : ℝ → 𝕜) t) =
      ∑ r : Fin m, (p r : 𝕜) * (ζ r j * star (ζ r k)) := by
  rw [integral_congr_ae (coeFn_stepPartitionLpTop_mul_star p ζ j k),
    integral_stepPartitionFun_mul_star hp_nonneg hp_sum ζ j k]

end StepPartition

/-! ### 3. Convex-Hull-to-`L^∞([0, 1])` Realization Bridge -/

section ConvexHullBridge

private theorem exists_fin_convex_combination_of_mem_convexHull_vecMulVec
    {𝕜 ι : Type*} [RCLike 𝕜] {G : Matrix ι ι 𝕜}
    (hG : G ∈ convexHull ℝ {Matrix.vecMulVec ζ (star ζ) | (ζ : ι → 𝕜) (_ : ∀ j, ‖ζ j‖ ≤ 1)}) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (ζ : Fin m → ι → 𝕜),
      (∀ r : Fin m, 0 ≤ p r) ∧ ∑ r : Fin m, p r = 1 ∧ (∀ (r : Fin m) (j : ι), ‖ζ r j‖ ≤ 1) ∧
      ∀ j k : ι, G j k = ∑ r : Fin m, (p r : 𝕜) * (ζ r j * star (ζ r k)) := by
  obtain ⟨κ, hκ, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hG
  let _ : Fintype κ := hκ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let p : Fin (Fintype.card κ) → ℝ := fun r ↦ w (e.symm r)
  choose ζ hζ hz_eq using fun r : Fin (Fintype.card κ) ↦ hz (e.symm r)
  refine ⟨Fintype.card κ, p, ζ, fun r ↦ hw₀ (e.symm r), (Equiv.sum_comp e.symm w).trans hw₁,
    hζ, fun j k ↦ ?_⟩
  have hG_eq : G = ∑ r : Fin (Fintype.card κ), p r • Matrix.vecMulVec (ζ r) (star (ζ r)) := by
    calc
      G = ∑ i : κ, w i • z i := hsum.symm
      _ = ∑ r : Fin (Fintype.card κ), p r • z (e.symm r) :=
        (Equiv.sum_comp e.symm fun i ↦ w i • z i).symm
      _ = ∑ r : Fin (Fintype.card κ), p r • Matrix.vecMulVec (ζ r) (star (ζ r)) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hz_eq r]
  rw [hG_eq, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.real_smul_eq_coe_mul]

/-- Every matrix `G` in the real convex hull of rank-one outer products `ζ ζ^*` with
`∀ j, ‖ζ j‖ ≤ 1` is realized as the `[0, 1]` correlation matrix of Borel measurable step functions
uniformly bounded by `1` everywhere on `ℝ`. -/
theorem exists_measurable_step_of_mem_convexHull_vecMulVec
    {𝕜 ι : Type*} [RCLike 𝕜] {G : Matrix ι ι 𝕜}
    (hG : G ∈ convexHull ℝ {Matrix.vecMulVec ζ (star ζ) | (ζ : ι → 𝕜) (_ : ∀ j, ‖ζ j‖ ≤ 1)}) :
    ∃ f : ι → ℝ → 𝕜,
      (∀ j, Measurable (f j)) ∧
      (∀ j t, ‖f j t‖ ≤ 1) ∧
      ∀ j k, G j k = ∫ t in Set.Icc (0 : ℝ) 1, f j t * star (f k t) := by
  obtain ⟨m, p, ζ, hp_nonneg, hp_sum, hζ, hG_eq⟩ :=
    exists_fin_convex_combination_of_mem_convexHull_vecMulVec hG
  refine ⟨stepPartitionFun p ζ, fun j ↦ measurable_stepPartitionFun p ζ j,
    fun j t ↦ norm_stepPartitionFun_le hp_nonneg hζ j t, fun j k ↦ ?_⟩
  rw [hG_eq j k, integral_stepPartitionFun_mul_star hp_nonneg hp_sum ζ j k]

/-- Every matrix `G` in the real convex hull of rank-one outer products `ζ ζ^*` with
`∀ j, ‖ζ j‖ ≤ 1` is realized as the `[0, 1]` correlation matrix of a family in the closed unit
ball of $L^\infty([0, 1]; \mathbb{K})$ with integrable pairwise correlation products. -/
theorem exists_lpTop_of_mem_convexHull_vecMulVec
    {𝕜 ι : Type*} [RCLike 𝕜] {G : Matrix ι ι 𝕜}
    (hG : G ∈ convexHull ℝ {Matrix.vecMulVec ζ (star ζ) | (ζ : ι → 𝕜) (_ : ∀ j, ‖ζ j‖ ≤ 1)}) :
    ∃ f : ι → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ j, ‖f j‖ ≤ 1) ∧
      (∀ j k, IntegrableOn
        (fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) (Set.Icc (0 : ℝ) 1) volume) ∧
      ∀ j k, G j k = ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) := by
  obtain ⟨m, p, ζ, hp_nonneg, hp_sum, hζ, hG_eq⟩ :=
    exists_fin_convex_combination_of_mem_convexHull_vecMulVec hG
  refine ⟨stepPartitionLpTop p ζ, fun j ↦ norm_stepPartitionLpTop_le_one hp_nonneg hζ j,
    fun j k ↦ integrableOn_stepPartitionLpTop_mul_star p ζ j k, fun j k ↦ ?_⟩
  rw [hG_eq j k, integral_stepPartitionLpTop_mul_star hp_nonneg hp_sum ζ j k]

end ConvexHullBridge

/-! ### 4. Unit-Ball `L^∞([0, 1])` Diagonal Optimality Bound -/

section OptimalityBound

private theorem integral_Icc_mul_star_self_re_eq_integral_norm_sq {𝕜 : Type*} [RCLike 𝕜]
    (f : ℝ → 𝕜) :
    RCLike.re (∫ t in Set.Icc (0 : ℝ) 1, f t * star (f t)) =
      ∫ t in Set.Icc (0 : ℝ) 1, ‖f t‖ ^ 2 := by
  have hpt : (fun t : ℝ ↦ f t * star (f t)) = fun t : ℝ ↦ ((‖f t‖ ^ 2 : ℝ) : 𝕜) := by
    ext t; rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
  rw [hpt, integral_ofReal, RCLike.ofReal_re]

/-- For every `f` in the closed unit ball of $L^\infty([0, 1]; \mathbb{K})$, the real part of the
self-correlation integral `∫ t in [0, 1], f t * star (f t)` lies in `[0, 1]`. -/
theorem integral_Icc_mul_star_self_re_le_one {𝕜 : Type*} [RCLike 𝕜]
    {f : Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))} (hf : ‖f‖ ≤ 1) :
    0 ≤ RCLike.re (∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → 𝕜) t * star ((f : ℝ → 𝕜) t)) ∧
      RCLike.re (∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → 𝕜) t * star ((f : ℝ → 𝕜) t)) ≤ 1 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  rw [integral_Icc_mul_star_self_re_eq_integral_norm_sq]
  refine ⟨integral_nonneg fun t ↦ sq_nonneg ‖(f : ℝ → 𝕜) t‖, ?_⟩
  have hae_norm : ∀ᵐ t ∂μ, ‖(f : ℝ → 𝕜) t‖ ≤ 1 := by
    filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f)] with t ht
    exact ht.trans hf
  have hsq_le : ∀ᵐ t ∂μ, ‖(f : ℝ → 𝕜) t‖ ^ 2 ≤ (1 : ℝ) := by
    filter_upwards [hae_norm] with t ht; nlinarith [norm_nonneg ((f : ℝ → 𝕜) t)]
  have hint_sq : Integrable (fun t ↦ ‖(f : ℝ → 𝕜) t‖ ^ 2) μ := by
    refine Integrable.of_bound ((Lp.aestronglyMeasurable f).norm.pow 2) 1 ?_
    filter_upwards [hsq_le] with _ ht; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ∫ t, ‖(f : ℝ → 𝕜) t‖ ^ 2 ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
      integral_mono_ae hint_sq (integrable_const (1 : ℝ)) hsq_le
    _ = 1 := by simp [μ, Measure.real, Real.volume_Icc]

private theorem exists_unit_lpTop_eq_integral_mul_star_self {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hf_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ 1) :
    ∃ g : Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)), ‖g‖ ≤ 1 ∧
      ∫ t in Set.Icc (0 : ℝ) 1, (g : ℝ → 𝕜) t * star ((g : ℝ → 𝕜) t) =
        ∫ t in Set.Icc (0 : ℝ) 1, f t * star (f t) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hae : ∀ᵐ t ∂μ, ‖f t‖ ≤ 1 :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hf_bound t ht
  let hmem : MemLp f ⊤ μ := memLp_top_of_bound hf_meas 1 hae
  let g : Lp 𝕜 ⊤ μ := hmem.toLp f
  have hg_norm : ‖g‖ ≤ 1 := by
    have hae_g : ∀ᵐ t ∂μ, ‖(g : ℝ → 𝕜) t‖ ≤ 1 := by
      filter_upwards [hmem.coeFn_toLp, hae] with _ htg ht; rwa [htg]
    simpa using Lp.norm_le_of_ae_bound (f := g) zero_le_one hae_g
  refine ⟨g, hg_norm, integral_congr_ae ?_⟩
  filter_upwards [hmem.coeFn_toLp] with _ htg; rw [htg]

/-- Pointwise unit-ball bound on `[0, 1]` self-correlation integrals: if `f : ℝ → 𝕜` is a.e.
strongly measurable on `[0, 1]` and satisfies `‖f t‖ ≤ 1` for all `t ∈ [0, 1]`, then
`0 ≤ RCLike.re (∫ t in [0, 1], f t * star (f t)) ≤ 1`. -/
theorem integral_Icc_mul_star_self_re_le_one_of_aestronglyMeasurable
    {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hf_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ 1) :
    0 ≤ RCLike.re (∫ t in Set.Icc (0 : ℝ) 1, f t * star (f t)) ∧
      RCLike.re (∫ t in Set.Icc (0 : ℝ) 1, f t * star (f t)) ≤ 1 := by
  obtain ⟨g, hg_norm, hg_int⟩ := exists_unit_lpTop_eq_integral_mul_star_self hf_meas hf_bound
  rw [← hg_int]
  exact integral_Icc_mul_star_self_re_le_one hg_norm

/-- Optimality of `K = 1` in `L^∞([0, 1])`: if `0 < K`, `‖f‖ ≤ 1` in
$L^\infty([0, 1]; \mathbb{K})$, and `1 = K * ∫ t in [0, 1], f t * star (f t)`, then `1 ≤ K`. -/
theorem one_le_of_unit_diag_integral_lpTop {𝕜 : Type*} [RCLike 𝕜] {K : ℝ}
    {f : Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hK : 0 < K) (hf : ‖f‖ ≤ 1)
    (hdiag : (1 : 𝕜) = (K : 𝕜) * ∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → 𝕜) t * star ((f : ℝ → 𝕜) t)) :
    1 ≤ K := by
  have hre : 1 = K * RCLike.re
      (∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → 𝕜) t * star ((f : ℝ → 𝕜) t)) := by
    simpa [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im] using congrArg RCLike.re hdiag
  calc
    1 = K * RCLike.re (∫ t in Set.Icc (0 : ℝ) 1, (f : ℝ → 𝕜) t * star ((f : ℝ → 𝕜) t)) := hre
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left (integral_Icc_mul_star_self_re_le_one hf).2 hK.le
    _ = K := mul_one K

/-- Pointwise optimality of `K = 1`: if `0 < K`, `f : ℝ → 𝕜` is a.e. strongly measurable on
`[0, 1]` with `‖f t‖ ≤ 1` for all `t ∈ [0, 1]`, and `1 = K * ∫ t in [0, 1], f t * star (f t)`,
then `1 ≤ K`. -/
theorem one_le_of_unit_diag_integral_measurable {𝕜 : Type*} [RCLike 𝕜] {K : ℝ} {f : ℝ → 𝕜}
    (hK : 0 < K)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hf_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ 1)
    (hdiag : (1 : 𝕜) = (K : 𝕜) * ∫ t in Set.Icc (0 : ℝ) 1, f t * star (f t)) :
    1 ≤ K := by
  obtain ⟨g, hg_norm, hg_int⟩ := exists_unit_lpTop_eq_integral_mul_star_self hf_meas hf_bound
  exact one_le_of_unit_diag_integral_lpTop hK hg_norm (hg_int.symm ▸ hdiag)

end OptimalityBound

end MeasureTheory

end Papers.arxiv_2608_12280
