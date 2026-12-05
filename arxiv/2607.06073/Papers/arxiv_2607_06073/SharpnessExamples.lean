module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Franchi, W. T. Gowers, Fredy Yip,
   "Product-free subsets of $(0,1)$", arXiv:2607.06073v1, https://arxiv.org/abs/2607.06073v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06073.Discrepancy

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
# Sharpness Families, Equality Cases, and Edge-Discrepancy Counterexample

Concrete extremal constructions, equality witnesses, and counterexamples accompanying the main
product-free, sumset-discrepancy, discrete integer sumset, and cumulative triple-sum theorems,
proved under standard Lean axioms:

1. Finite and bi-infinite geometric open product-free interval unions (and their intersections with
   `(0, 1)`) achieving Lebesgue measure `1 / (α + 1 + α⁻¹)` arbitrarily close to `1 / 3`.
2. The period-`3` sum-free half-open interval union achieving exact equality
   `f(u - 1) + f(u) + f(u + 1) = u` for every `u ≥ 0`.
3. Single intervals `[a, b]`, general arithmetic-progression block unions `P + [0, t]`,
   unit-step block unions `[0, t] ∪ [1, 1 + t] ∪ ⋯ ∪ [n - 1, n - 1 + t]`, and interval-minus-
   small-set families `A ⊆ [a, b]` achieving exact equality `|A + A| = 4 |A| - 2 d(A)`.
4. Discrete block sets `{0, 2k, ..., 2(n - 1)k} + {0, 1, ..., k - 1}` achieving equality
   `|A + A + {0, 1}| = 4 |A| - 2k` in Corollary 1.6.
5. The three-interval counterexample `[0, 1] ∪ [4, 6] ∪ [8, 11]` refuting the hypothetical
   endpoint-discrepancy lower bound `|A + A| ≥ 4 |A| - d_L(A) - d_R(A)`.

## Main declarations

* `Papers.arxiv_2607_06073.geomProductFreeSet`,
  `Papers.arxiv_2607_06073.biInfiniteGeomProductFreeSet`,
  `Papers.arxiv_2607_06073.volume_real_geomProductFreeSet`,
  `Papers.arxiv_2607_06073.volume_real_biInfiniteGeomProductFreeSet_inter_Ioo`,
  `Papers.arxiv_2607_06073.exists_isOpen_isMulFree_subset_Ioo_volume_gt`.
* `Papers.arxiv_2607_06073.periodThreeSumFreeSet`,
  `Papers.arxiv_2607_06073.cumMeasure_periodThreeSumFreeSet_triple_eq`.
* `Papers.arxiv_2607_06073.posDiscrepancy_Icc`, `Papers.arxiv_2607_06073.periodicBlockSet`,
  `Papers.arxiv_2607_06073.twoBlockSet`, `Papers.arxiv_2607_06073.apBlockSet`,
  `Papers.arxiv_2607_06073.volume_real_Icc_add_self_eq_bound`,
  `Papers.arxiv_2607_06073.volume_real_periodicBlockSet_add_self_eq_bound`,
  `Papers.arxiv_2607_06073.volume_real_apBlockSet_add_self_eq_bound`,
  `Papers.arxiv_2607_06073.volume_real_add_self_eq_of_sdiff_Icc`.
* `Papers.arxiv_2607_06073.discreteBlockSet`, `Papers.arxiv_2607_06073.card_discreteBlockSet`,
  `Papers.arxiv_2607_06073.disjoint_discreteBlockSet`,
  `Papers.arxiv_2607_06073.discreteBlockSet_add_self_add_zero_one`,
  `Papers.arxiv_2607_06073.card_discreteBlockSet_add_self_add_zero_one`.
* `Papers.arxiv_2607_06073.edgeDiscrepancyCounterexample`,
  `Papers.arxiv_2607_06073.edgeDiscrepancyCounterexample_add_self`,
  `Papers.arxiv_2607_06073.volume_real_edgeDiscrepancyCounterexample_add_self_lt`,
  `Papers.arxiv_2607_06073.edgeDiscrepancyCounterexample_not_first_cond`.

## Source correspondence

`product_set_arxiv.tex` (`arXiv:2607.06073`):
* Asymptotic `1 / 3` sharpness (`lines 215–216`): `geomProductFreeSet`,
  `biInfiniteGeomProductFreeSet`, `volume_real_biInfiniteGeomProductFreeSet_inter_Ioo`,
  `exists_isOpen_isMulFree_subset_Ioo_volume_gt`.
* Equality families (`lines 234–252`): `posDiscrepancy_Icc`, `volume_real_Icc_add_self_eq_bound`,
  `periodicBlockSet`, `apBlockSet`, `volume_real_periodicBlockSet_add_self_eq_bound`,
  `volume_real_apBlockSet_add_self_eq_bound`, `volume_real_add_self_eq_of_sdiff_Icc`.
* Discrete family (`lines 340–342`): `discreteBlockSet`, `disjoint_discreteBlockSet`,
  `card_discreteBlockSet`, `discreteBlockSet_add_self_add_zero_one`,
  `card_discreteBlockSet_add_self_add_zero_one`.
* Counterexample (`lines 351–358`): `edgeDiscrepancyCounterexample`,
  `leftDiscrepancy_edgeDiscrepancyCounterexample`, `rightDiscrepancy_edgeDiscrepancyCounterexample`,
  `edgeDiscrepancyCounterexample_add_self`, `volume_real_edgeDiscrepancyCounterexample_add_self_lt`,
  `edgeDiscrepancyCounterexample_not_first_cond`.
* Period-`3` set (`lines 385, 798–802`): `periodThreeSumFreeSet`,
  `cumMeasure_periodThreeSumFreeSet_triple_eq`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2607_06073

private lemma rightEndDiscrepancy_le_iff {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) {M : ℝ} :
    rightEndDiscrepancy A z ≤ M ↔ ∀ x : ℝ, z ≤ x → intervalDiscrepancy A z x ≤ M :=
  ⟨fun h _ hzx ↦ (intervalDiscrepancy_le_rightEndDiscrepancy hA hzx).trans h,
    fun h ↦ by
      rw [rightEndDiscrepancy_def]
      exact csSup_le ⟨0, z, le_rfl, by simp⟩ fun _ ⟨x, hzx, hr⟩ ↦ hr ▸ h x hzx⟩

/-! ### 1. Asymptotic `1 / 3` sharpness of open product-free subsets of `(0, 1)` -/

/-- The finite union $\bigcup_{n=0}^{N-1} (\alpha^{-(3n+2)}, \alpha^{-(3n+1)})$ of `N` geometric
open intervals inside `(0, 1)`. -/
noncomputable def geomProductFreeSet (α : ℝ) (N : ℕ) : Set ℝ :=
  ⋃ n ∈ Finset.range N, Ioo (α ^ (-((3 * n + 2 : ℕ) : ℤ))) (α ^ (-((3 * n + 1 : ℕ) : ℤ)))

/-- Definitional expansion of `geomProductFreeSet`. -/
lemma geomProductFreeSet_def (α : ℝ) (N : ℕ) :
    geomProductFreeSet α N =
      ⋃ n ∈ Finset.range N, Ioo (α ^ (-((3 * n + 2 : ℕ) : ℤ))) (α ^ (-((3 * n + 1 : ℕ) : ℤ))) := by
  rfl

/-- The bi-infinite geometric union $\bigcup_{n \in \mathbb{Z}} (\alpha^{3n+1}, \alpha^{3n+2})$. -/
noncomputable def biInfiniteGeomProductFreeSet (α : ℝ) : Set ℝ :=
  ⋃ n : ℤ, Ioo (α ^ (3 * n + 1)) (α ^ (3 * n + 2))

/-- Definitional expansion of `biInfiniteGeomProductFreeSet`. -/
lemma biInfiniteGeomProductFreeSet_def (α : ℝ) :
    biInfiniteGeomProductFreeSet α = ⋃ n : ℤ, Ioo (α ^ (3 * n + 1)) (α ^ (3 * n + 2)) := by
  rfl

/-- Every `biInfiniteGeomProductFreeSet α` is open. -/
theorem isOpen_biInfiniteGeomProductFreeSet (α : ℝ) :
    IsOpen (biInfiniteGeomProductFreeSet α) := by
  rw [biInfiniteGeomProductFreeSet_def]
  exact isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- For `1 < α`, the bi-infinite union $\bigcup_{n \in \mathbb{Z}} (\alpha^{3n+1}, \alpha^{3n+2})$
is product-free. -/
theorem isMulFree_biInfiniteGeomProductFreeSet {α : ℝ} (hα : 1 < α) :
    Set.IsMulFree (biInfiniteGeomProductFreeSet α) := by
  have hα0 : 0 < α := by linarith
  rw [Set.isMulFree_iff]
  intro x hx y hy hxy
  rw [biInfiniteGeomProductFreeSet_def, mem_iUnion] at hx hy hxy
  rcases hx with ⟨m, hxm1, hxm2⟩
  rcases hy with ⟨n, hyn1, hyn2⟩
  rcases hxy with ⟨k, hzk1, hzk2⟩
  have hpos_m : 0 < α ^ (3 * m + 1) := zpow_pos hα0 _
  have hpos_n : 0 < α ^ (3 * n + 1) := zpow_pos hα0 _
  have hlo : α ^ ((3 * m + 1) + (3 * n + 1)) < x * y := by
    rw [zpow_add₀ hα0.ne']
    exact mul_lt_mul'' hxm1 hyn1 hpos_m.le hpos_n.le
  have hhi : x * y < α ^ ((3 * m + 2) + (3 * n + 2)) := by
    rw [zpow_add₀ hα0.ne']
    exact mul_lt_mul'' hxm2 hyn2 (hpos_m.trans hxm1).le (hpos_n.trans hyn1).le
  have he1 : (3 * m + 1) + (3 * n + 1) < 3 * k + 2 :=
    (zpow_lt_zpow_iff_right₀ hα).mp (hlo.trans hzk2)
  have he2 : 3 * k + 1 < (3 * m + 2) + (3 * n + 2) :=
    (zpow_lt_zpow_iff_right₀ hα).mp (hzk1.trans hhi)
  omega

/-- Every `geomProductFreeSet α N` is contained in `biInfiniteGeomProductFreeSet α`. -/
lemma geomProductFreeSet_subset_biInfinite (α : ℝ) (N : ℕ) :
    geomProductFreeSet α N ⊆ biInfiniteGeomProductFreeSet α := by
  rw [geomProductFreeSet_def, biInfiniteGeomProductFreeSet_def]
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨n, _, hxn⟩
  refine mem_iUnion.mpr ⟨-((n : ℤ) + 1), ?_⟩
  have h1 : 3 * (-((n : ℤ) + 1)) + 1 = -((3 * n + 2 : ℕ) : ℤ) := by push_cast; ring
  have h2 : 3 * (-((n : ℤ) + 1)) + 2 = -((3 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  rwa [h1, h2]

/-- Every `geomProductFreeSet α N` is an open subset of `ℝ`. -/
theorem isOpen_geomProductFreeSet (α : ℝ) (N : ℕ) : IsOpen (geomProductFreeSet α N) := by
  rw [geomProductFreeSet_def]
  exact isOpen_biUnion fun _ _ ↦ isOpen_Ioo

/-- For `1 < α`, `geomProductFreeSet α N` is contained in `(0, 1)`. -/
theorem geomProductFreeSet_subset_Ioo {α : ℝ} (hα : 1 < α) (N : ℕ) :
    geomProductFreeSet α N ⊆ Ioo 0 1 := by
  have hα0 : 0 < α := by linarith
  rw [geomProductFreeSet_def]
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨n, _, hx1, hx2⟩
  refine ⟨(zpow_pos hα0 _).trans hx1, hx2.trans ?_⟩
  simpa using (zpow_lt_zpow_iff_right₀ hα).mpr (by omega : -((3 * n + 1 : ℕ) : ℤ) < 0)

/-- For `1 < α`, `geomProductFreeSet α N` is product-free. -/
theorem isMulFree_geomProductFreeSet {α : ℝ} (hα : 1 < α) (N : ℕ) :
    Set.IsMulFree (geomProductFreeSet α N) :=
  (isMulFree_biInfiniteGeomProductFreeSet hα).mono (geomProductFreeSet_subset_biInfinite α N)

/-- Closed-form Lebesgue measure of `geomProductFreeSet α N` for `1 < α`. -/
theorem volume_real_geomProductFreeSet {α : ℝ} (hα : 1 < α) (N : ℕ) :
    volume.real (geomProductFreeSet α N) = (1 - (α⁻¹ ^ 3) ^ N) / (α + 1 + α⁻¹) := by
  have hα0 : 0 < α := by linarith
  induction N with
  | zero =>
    simp [geomProductFreeSet_def]
  | succ N ih =>
    let J : Set ℝ := Ioo (α ^ (-((3 * N + 2 : ℕ) : ℤ))) (α ^ (-((3 * N + 1 : ℕ) : ℤ)))
    have hsplit : geomProductFreeSet α (N + 1) = geomProductFreeSet α N ∪ J := by
      ext x
      simp [geomProductFreeSet_def, Finset.range_add_one, J, or_comm]
    have hdisj : Disjoint (geomProductFreeSet α N) J := by
      rw [disjoint_left]
      intro x hx hxJ
      rw [geomProductFreeSet_def, mem_iUnion₂] at hx
      rcases hx with ⟨m, hm, hxm1, _⟩
      have hmN : m < N := Finset.mem_range.mp hm
      have hle : α ^ (-((3 * N + 1 : ℕ) : ℤ)) ≤ α ^ (-((3 * m + 2 : ℕ) : ℤ)) :=
        (zpow_le_zpow_iff_right₀ hα).mpr (by omega)
      linarith [hxJ.2]
    have hfin1 : volume (geomProductFreeSet α N) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)
        (measure_mono (geomProductFreeSet_subset_Ioo hα N))
    have hfin2 : volume J ≠ ⊤ := by simp [J]
    have hle_end : α ^ (-((3 * N + 2 : ℕ) : ℤ)) ≤ α ^ (-((3 * N + 1 : ℕ) : ℤ)) :=
      (zpow_le_zpow_iff_right₀ hα).mpr (by omega)
    have hvolJ : volume.real J = α⁻¹ ^ (3 * N + 1) - α⁻¹ ^ (3 * N + 2) := by
      dsimp only [J]
      rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hle_end),
        zpow_neg, zpow_natCast, inv_pow, zpow_neg, zpow_natCast, inv_pow]
    rw [hsplit, measureReal_union hdisj measurableSet_Ioo hfin1 hfin2, ih, hvolJ]
    have hden : α + 1 + α⁻¹ ≠ 0 := by positivity
    apply mul_right_cancel₀ hden
    rw [add_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden, pow_succ]
    have h1 : α⁻¹ ^ (3 * N + 1) * α = (α⁻¹ ^ 3) ^ N := by
      calc
        α⁻¹ ^ (3 * N + 1) * α = (α⁻¹ ^ 3) ^ N * (α⁻¹ * α) := by ring
        _ = (α⁻¹ ^ 3) ^ N * 1 := by rw [inv_mul_cancel₀ hα0.ne']
        _ = (α⁻¹ ^ 3) ^ N := mul_one _
    have h2 : α⁻¹ ^ (3 * N + 2) * α = (α⁻¹ ^ 3) ^ N * α⁻¹ := by
      calc
        α⁻¹ ^ (3 * N + 2) * α = (α⁻¹ ^ 3) ^ N * α⁻¹ * (α⁻¹ * α) := by ring
        _ = (α⁻¹ ^ 3) ^ N * α⁻¹ * 1 := by rw [inv_mul_cancel₀ hα0.ne']
        _ = (α⁻¹ ^ 3) ^ N * α⁻¹ := mul_one _
    have hp1 : α⁻¹ ^ (3 * N + 1) = (α⁻¹ ^ 3) ^ N * α⁻¹ := by ring
    have hp2 : α⁻¹ ^ (3 * N + 2) = (α⁻¹ ^ 3) ^ N * α⁻¹ ^ 2 := by ring
    calc
      1 - (α⁻¹ ^ 3) ^ N + (α⁻¹ ^ (3 * N + 1) - α⁻¹ ^ (3 * N + 2)) * (α + 1 + α⁻¹) =
          1 - (α⁻¹ ^ 3) ^ N + (α⁻¹ ^ (3 * N + 1) * α - α⁻¹ ^ (3 * N + 2) * α) +
            (α⁻¹ ^ (3 * N + 1) - α⁻¹ ^ (3 * N + 2)) * (1 + α⁻¹) := by ring
      _ = 1 - (α⁻¹ ^ 3) ^ N * α⁻¹ ^ 3 := by rw [h1, h2, hp1, hp2]; ring

/-- The intersection `biInfiniteGeomProductFreeSet α ∩ (0, 1)` is open. -/
theorem isOpen_biInfiniteGeomProductFreeSet_inter_Ioo (α : ℝ) :
    IsOpen (biInfiniteGeomProductFreeSet α ∩ Ioo 0 1) :=
  (isOpen_biInfiniteGeomProductFreeSet α).inter isOpen_Ioo

/-- For `1 < α`, `biInfiniteGeomProductFreeSet α ∩ (0, 1)` is product-free. -/
theorem isMulFree_biInfiniteGeomProductFreeSet_inter_Ioo {α : ℝ} (hα : 1 < α) :
    Set.IsMulFree (biInfiniteGeomProductFreeSet α ∩ Ioo 0 1) :=
  (isMulFree_biInfiniteGeomProductFreeSet hα).mono inter_subset_left

/-- For `1 < α`, the Lebesgue measure of `biInfiniteGeomProductFreeSet α ∩ (0, 1)` is
`1 / (α + 1 + α⁻¹)`. -/
theorem volume_real_biInfiniteGeomProductFreeSet_inter_Ioo {α : ℝ} (hα : 1 < α) :
    volume.real (biInfiniteGeomProductFreeSet α ∩ Ioo 0 1) = 1 / (α + 1 + α⁻¹) := by
  have hunion : (⋃ N : ℕ, geomProductFreeSet α N) =
      biInfiniteGeomProductFreeSet α ∩ Ioo 0 1 := by
    refine subset_antisymm (iUnion_subset fun N ↦ subset_inter
      (geomProductFreeSet_subset_biInfinite α N) (geomProductFreeSet_subset_Ioo hα N)) ?_
    rintro x ⟨hxbi, _, hx1⟩
    rcases mem_iUnion.mp (biInfiniteGeomProductFreeSet_def α ▸ hxbi) with ⟨k, hxk1, hxk2⟩
    have hk_neg : k < 0 := by
      by_contra hk0
      have : (1 : ℝ) < α ^ (3 * k + 1) := by
        simpa using (zpow_lt_zpow_iff_right₀ hα).mpr (by omega : (0 : ℤ) < 3 * k + 1)
      linarith
    let n : ℕ := (-k - 1).toNat
    have hk_eq : k = -((n : ℤ) + 1) := by dsimp only [n]; omega
    exact mem_iUnion.mpr ⟨n + 1, mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n),
      by rwa [show -((3 * n + 2 : ℕ) : ℤ) = 3 * k + 1 by rw [hk_eq]; push_cast; ring],
      by rwa [show -((3 * n + 1 : ℕ) : ℤ) = 3 * k + 2 by rw [hk_eq]; push_cast; ring]⟩⟩
  have hfin : volume (biInfiniteGeomProductFreeSet α ∩ Ioo 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤) (measure_mono inter_subset_right)
  have htend_real : Filter.Tendsto (fun N : ℕ ↦ volume.real (geomProductFreeSet α N))
      Filter.atTop (nhds (volume.real (biInfiniteGeomProductFreeSet α ∩ Ioo 0 1))) :=
    (ENNReal.continuousAt_toReal hfin).tendsto.comp
      (hunion ▸ MeasureTheory.tendsto_measure_iUnion_atTop
        fun _ _ hMN ↦ biUnion_subset_biUnion_left (Finset.range_mono hMN))
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ α⁻¹ ^ 3)
    (pow_lt_one₀ (inv_pos.mpr (by linarith)).le (inv_lt_one_of_one_lt₀ hα) (by decide))
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (1 - (α⁻¹ ^ 3) ^ N) / (α + 1 + α⁻¹))
      Filter.atTop (nhds (1 / (α + 1 + α⁻¹))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (α + 1 + α⁻¹)
  exact tendsto_nhds_unique htend_real
    (hlim.congr fun N ↦ (volume_real_geomProductFreeSet hα N).symm)

/-- For every `ε > 0`, there exists an open product-free subset `E ⊆ (0, 1)` whose Lebesgue measure
exceeds `1 / 3 - ε`, showing that the `1 / 3` upper bound is best possible. -/
theorem exists_isOpen_isMulFree_subset_Ioo_volume_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, IsOpen E ∧ E ⊆ Ioo 0 1 ∧ Set.IsMulFree E ∧ 1 / 3 - ε < volume.real E := by
  let η : ℝ := min ε 1
  have hη_pos : 0 < η := lt_min hε one_pos
  have hη_le_ε : η ≤ ε := min_le_left ε 1
  have hη_le_one : η ≤ 1 := min_le_right ε 1
  let α : ℝ := 1 + η
  have hα : 1 < α := by dsimp only [α]; linarith
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr (by linarith)
  have hα_inv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hcube_lt : α⁻¹ ^ 3 < 1 := pow_lt_one₀ hα_inv_pos.le hα_inv_lt (by decide)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη_pos hcube_lt
  refine ⟨geomProductFreeSet α N, isOpen_geomProductFreeSet α N,
    geomProductFreeSet_subset_Ioo hα N, isMulFree_geomProductFreeSet hα N, ?_⟩
  rw [volume_real_geomProductFreeSet hα N]
  have hden_pos : 0 < α + 1 + α⁻¹ := by positivity
  have hden_lt : α + 1 + α⁻¹ < 3 + η := by dsimp only [α]; linarith
  have hstep1 : 1 / 3 - ε < (1 - η) / (3 + η) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hstep2 : (1 - η) / (3 + η) ≤ (1 - η) / (α + 1 + α⁻¹) :=
    div_le_div_of_nonneg_left (by linarith) hden_pos hden_lt.le
  have hstep3 : (1 - η) / (α + 1 + α⁻¹) < (1 - (α⁻¹ ^ 3) ^ N) / (α + 1 + α⁻¹) :=
    div_lt_div_of_pos_right (by linarith) hden_pos
  exact (hstep1.trans_le hstep2).trans hstep3

/-! ### 2. Period-`3` extremal sum-free set achieving `f(u - 1) + f(u) + f(u + 1) = u` -/

/-- The period-`3` half-open interval union $\bigcup_{k=0}^\infty [3k + 1, 3k + 2)$. -/
noncomputable def periodThreeSumFreeSet : Set ℝ :=
  ⋃ k : ℕ, Ico (3 * (k : ℝ) + 1) (3 * (k : ℝ) + 2)

/-- Definitional expansion of `periodThreeSumFreeSet`. -/
lemma periodThreeSumFreeSet_def :
    periodThreeSumFreeSet = ⋃ k : ℕ, Ico (3 * (k : ℝ) + 1) (3 * (k : ℝ) + 2) := by
  rfl

/-- `periodThreeSumFreeSet` is Borel measurable. -/
theorem measurableSet_periodThreeSumFreeSet : MeasurableSet periodThreeSumFreeSet := by
  rw [periodThreeSumFreeSet_def]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

/-- `periodThreeSumFreeSet` is sum-free. -/
theorem isSumFree_periodThreeSumFreeSet : Set.IsSumFree periodThreeSumFreeSet := by
  rw [Set.isSumFree_iff]
  intro x hx y hy hxy
  rw [periodThreeSumFreeSet_def, mem_iUnion] at hx hy hxy
  rcases hx with ⟨j, hxj1, hxj2⟩
  rcases hy with ⟨k, hyk1, hyk2⟩
  rcases hxy with ⟨m, hzm1, hzm2⟩
  have h1 : ((j + k : ℕ) : ℝ) < (m : ℝ) := by push_cast; linarith
  have h2 : (m : ℝ) < ((j + k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hn1 : j + k < m := Nat.cast_lt.mp h1
  have hn2 : m < j + k + 1 := Nat.cast_lt.mp h2
  omega

/-- `1` is the minimum element of `periodThreeSumFreeSet`. -/
theorem isLeast_periodThreeSumFreeSet : IsLeast periodThreeSumFreeSet 1 := by
  refine ⟨?_, ?_⟩
  · rw [periodThreeSumFreeSet_def, mem_iUnion]
    exact ⟨0, by norm_num⟩
  · intro x hx
    rw [periodThreeSumFreeSet_def, mem_iUnion] at hx
    rcases hx with ⟨k, hx1, _⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma periodThreeSumFreeSet_inter_Icc_of_le_three {u : ℝ} (hu : u ≤ 3) :
    periodThreeSumFreeSet ∩ Icc 0 u = Ico 1 2 ∩ Icc 0 u := by
  ext x
  simp only [periodThreeSumFreeSet_def, mem_inter_iff, mem_iUnion, mem_Ico, mem_Icc]
  refine ⟨?_, fun ⟨hx12, hx0u⟩ ↦ ⟨⟨0, by push_cast; exact ⟨by linarith, by linarith⟩⟩, hx0u⟩⟩
  rintro ⟨⟨k, hxk1, hxk2⟩, hx0, hxu⟩
  rcases eq_or_ne k 0 with rfl | hk
  · push_cast at hxk1 hxk2
    exact ⟨⟨by linarith, by linarith⟩, hx0, hxu⟩
  · exfalso
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    linarith

private lemma cumMeasure_periodThreeSumFreeSet_of_le_one {u : ℝ} (hu : u ≤ 1) :
    cumMeasure periodThreeSumFreeSet u = 0 :=
  cumMeasure_eq_zero_of_forall_ge zero_le_one
    (fun _ hx ↦ isLeast_periodThreeSumFreeSet.2 hx) hu

private lemma cumMeasure_periodThreeSumFreeSet_of_mem_Icc_one_two {u : ℝ} (hu1 : 1 ≤ u)
    (hu2 : u ≤ 2) : cumMeasure periodThreeSumFreeSet u = u - 1 := by
  rw [cumMeasure_def, periodThreeSumFreeSet_inter_Icc_of_le_three (by linarith)]
  have hlo : u - 1 ≤ volume.real (Ico (1 : ℝ) 2 ∩ Icc 0 u) := by
    have hsub : Ico (1 : ℝ) u ⊆ Ico 1 2 ∩ Icc 0 u := fun x ⟨hx1, hxu⟩ ↦
      ⟨⟨hx1, hxu.trans_le hu2⟩, zero_le_one.trans hx1, hxu.le⟩
    exact (Real.volume_real_Ico_of_le hu1).symm.trans_le
      (measureReal_mono hsub (ne_top_of_le_ne_top (by simp : volume (Icc (0 : ℝ) u) ≠ ⊤)
        (measure_mono inter_subset_right)))
  have hhi : volume.real (Ico (1 : ℝ) 2 ∩ Icc 0 u) ≤ u - 1 := by
    have hsub : Ico (1 : ℝ) 2 ∩ Icc 0 u ⊆ Icc 1 u := fun x ⟨⟨hx1, _⟩, _, hxu⟩ ↦ ⟨hx1, hxu⟩
    exact (measureReal_mono hsub (by simp)).trans_eq (Real.volume_real_Icc_of_le hu1)
  exact le_antisymm hhi hlo

private lemma cumMeasure_periodThreeSumFreeSet_of_mem_Icc_two_three {u : ℝ} (hu2 : 2 ≤ u)
    (hu3 : u ≤ 3) : cumMeasure periodThreeSumFreeSet u = 1 := by
  rw [cumMeasure_def, periodThreeSumFreeSet_inter_Icc_of_le_three hu3]
  have heq : Ico (1 : ℝ) 2 ∩ Icc 0 u = Ico 1 2 := by
    ext x
    simp only [mem_inter_iff, mem_Ico, mem_Icc]
    exact ⟨fun h ↦ h.1, fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hx2⟩, by linarith, by linarith⟩⟩
  rw [heq, Real.volume_real_Ico_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

/-- Period-`3` shift identity for `cumMeasure periodThreeSumFreeSet`. -/
lemma cumMeasure_periodThreeSumFreeSet_add_three {w : ℝ} (hw : -1 ≤ w) :
    cumMeasure periodThreeSumFreeSet (w + 3) = cumMeasure periodThreeSumFreeSet w + 1 := by
  rcases lt_or_ge w 0 with hw0 | hw0
  · rw [cumMeasure_of_nonpos periodThreeSumFreeSet hw0.le, zero_add]
    exact cumMeasure_periodThreeSumFreeSet_of_mem_Icc_two_three (by linarith) (by linarith)
  · have hdiff := cumMeasure_sub_eq_volume_real_inter_Icc periodThreeSumFreeSet
      (by norm_num : (0 : ℝ) ≤ 3) (by linarith : 3 ≤ w + 3)
    have hc3 : cumMeasure periodThreeSumFreeSet 3 = 1 :=
      cumMeasure_periodThreeSumFreeSet_of_mem_Icc_two_three (by norm_num) le_rfl
    have hshift : periodThreeSumFreeSet ∩ Icc 3 (w + 3) =
        (3 : ℝ) +ᵥ (periodThreeSumFreeSet ∩ Icc 0 w) := by
      ext x
      simp only [periodThreeSumFreeSet_def, mem_inter_iff, mem_iUnion, mem_Ico, mem_Icc,
        mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨⟨k, hxk1, hxk2⟩, hx3, hxw⟩
        rcases k with _ | m
        · exfalso; push_cast at hxk2; linarith
        · refine ⟨x - 3, ⟨⟨m, ?_, ?_⟩, by linarith, by linarith⟩, by ring⟩
          · push_cast at hxk1 ⊢; linarith
          · push_cast at hxk2 ⊢; linarith
      · rintro ⟨y, ⟨⟨m, hym1, hym2⟩, hy0, hyw⟩, rfl⟩
        refine ⟨⟨m + 1, ?_, ?_⟩, by linarith, by linarith⟩
        · push_cast; linarith
        · push_cast; linarith
    rw [hc3, hshift, measureReal_def, measure_vadd, ← measureReal_def, ← cumMeasure_def] at hdiff
    linarith

private lemma cumMeasure_periodThreeSumFreeSet_triple_base {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 3) :
    cumMeasure periodThreeSumFreeSet (r - 1) + cumMeasure periodThreeSumFreeSet r +
      cumMeasure periodThreeSumFreeSet (r + 1) = r := by
  rcases le_total r 1 with hr1 | hr1
  · rw [cumMeasure_periodThreeSumFreeSet_of_le_one (by linarith),
      cumMeasure_periodThreeSumFreeSet_of_le_one hr1,
      cumMeasure_periodThreeSumFreeSet_of_mem_Icc_one_two (by linarith) (by linarith)]
    ring
  · rcases le_total r 2 with hr2 | hr2
    · rw [cumMeasure_periodThreeSumFreeSet_of_le_one (by linarith),
        cumMeasure_periodThreeSumFreeSet_of_mem_Icc_one_two hr1 hr2,
        cumMeasure_periodThreeSumFreeSet_of_mem_Icc_two_three (by linarith) (by linarith)]
      ring
    · have hr_plus : r + 1 = (r - 2) + 3 := by ring
      rw [cumMeasure_periodThreeSumFreeSet_of_mem_Icc_one_two (by linarith) (by linarith),
        cumMeasure_periodThreeSumFreeSet_of_mem_Icc_two_three hr2 hr3, hr_plus,
        cumMeasure_periodThreeSumFreeSet_add_three (by linarith),
        cumMeasure_periodThreeSumFreeSet_of_le_one (by linarith)]
      ring

/-- For every `u ≥ 0`, the cumulative measure `f(u) = |A ∩ [0, u]|` of `periodThreeSumFreeSet`
satisfies exact equality `f(u - 1) + f(u) + f(u + 1) = u`. -/
theorem cumMeasure_periodThreeSumFreeSet_triple_eq {u : ℝ} (hu : 0 ≤ u) :
    cumMeasure periodThreeSumFreeSet (u - 1) + cumMeasure periodThreeSumFreeSet u +
      cumMeasure periodThreeSumFreeSet (u + 1) = u := by
  have hshift_ind : ∀ (m : ℕ) {r : ℝ}, 0 ≤ r → r ≤ 3 →
      cumMeasure periodThreeSumFreeSet (r + 3 * (m : ℝ) - 1) +
        cumMeasure periodThreeSumFreeSet (r + 3 * (m : ℝ)) +
        cumMeasure periodThreeSumFreeSet (r + 3 * (m : ℝ) + 1) = r + 3 * (m : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro r hr0 hr3
      simpa using cumMeasure_periodThreeSumFreeSet_triple_base hr0 hr3
    | succ m ih =>
      intro r hr0 hr3
      have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : r + 3 * ((m + 1 : ℕ) : ℝ) - 1 = (r + 3 * (m : ℝ) - 1) + 3 := by push_cast; ring
      have h2 : r + 3 * ((m + 1 : ℕ) : ℝ) = (r + 3 * (m : ℝ)) + 3 := by push_cast; ring
      have h3 : r + 3 * ((m + 1 : ℕ) : ℝ) + 1 = (r + 3 * (m : ℝ) + 1) + 3 := by push_cast; ring
      rw [h1, h3, h2, cumMeasure_periodThreeSumFreeSet_add_three (by linarith),
        cumMeasure_periodThreeSumFreeSet_add_three (by linarith),
        cumMeasure_periodThreeSumFreeSet_add_three (by linarith)]
      have hrec := ih hr0 hr3
      linarith
  let m : ℕ := Nat.floor (u / 3)
  let r : ℝ := u - 3 * (m : ℝ)
  have hm_le : (m : ℝ) ≤ u / 3 := Nat.floor_le (by positivity)
  have hm_lt : u / 3 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr3 : r ≤ 3 := by dsimp only [r]; linarith
  have hu_eq : u = r + 3 * (m : ℝ) := by dsimp only [r]; ring
  rw [hu_eq]
  exact hshift_ind m hr0 hr3

/-! ### 3. Arithmetic-progression block equality family -/

/-- The `n`-block arithmetic-progression union
$\bigcup_{k=0}^{n-1} [k, k + t] = [0, t] \cup [1, 1 + t] \cup \dots \cup [n - 1, n - 1 + t]$. -/
noncomputable def periodicBlockSet (n : ℕ) (t : ℝ) : Set ℝ :=
  ⋃ k ∈ Finset.range n, Icc (k : ℝ) ((k : ℝ) + t)

/-- Definitional expansion of `periodicBlockSet`. -/
lemma periodicBlockSet_def (n : ℕ) (t : ℝ) :
    periodicBlockSet n t = ⋃ k ∈ Finset.range n, Icc (k : ℝ) ((k : ℝ) + t) := by
  rfl

/-- The two-block specialization `[0, t] ∪ [1, 1 + t]`. -/
noncomputable def twoBlockSet (t : ℝ) : Set ℝ :=
  Icc 0 t ∪ Icc 1 (1 + t)

/-- Definitional expansion of `twoBlockSet`. -/
lemma twoBlockSet_def (t : ℝ) :
    twoBlockSet t = Icc 0 t ∪ Icc 1 (1 + t) := by
  rfl

/-- `twoBlockSet t` coincides with `periodicBlockSet 2 t`. -/
lemma twoBlockSet_eq_periodicBlockSet (t : ℝ) :
    twoBlockSet t = periodicBlockSet 2 t := by
  ext x
  simp [twoBlockSet_def, periodicBlockSet_def, Finset.range_add_one, or_comm]

/-- Every `periodicBlockSet n t` is a finite union of closed intervals. -/
theorem isFiniteClosedIntervalUnion_periodicBlockSet (n : ℕ) (t : ℝ) :
    IsFiniteClosedIntervalUnion (periodicBlockSet n t) := by
  induction n with
  | zero =>
    simpa [periodicBlockSet_def] using isFiniteClosedIntervalUnion_empty
  | succ n ih =>
    have hsplit : periodicBlockSet (n + 1) t =
        periodicBlockSet n t ∪ Icc (n : ℝ) ((n : ℝ) + t) := by
      ext x
      simp [periodicBlockSet_def, Finset.range_add_one, or_comm]
    rw [hsplit]
    exact ih.union (isFiniteClosedIntervalUnion_Icc _ _)

/-- Lebesgue measure of `⋃ m ∈ Finset.range K, Icc (m : ℝ) (m + s)` when `0 ≤ s ≤ 1`. -/
private lemma volume_real_biUnion_Icc_of_le_one (K : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    volume.real (⋃ m ∈ Finset.range K, Icc (m : ℝ) ((m : ℝ) + s)) = (K : ℝ) * s := by
  induction K with
  | zero => simp
  | succ K ih =>
    let U : Set ℝ := ⋃ m ∈ Finset.range K, Icc (m : ℝ) ((m : ℝ) + s)
    let J : Set ℝ := Icc (K : ℝ) ((K : ℝ) + s)
    have hsplit : (⋃ m ∈ Finset.range (K + 1), Icc (m : ℝ) ((m : ℝ) + s)) = U ∪ J := by
      ext x
      simp [U, J, Finset.range_add_one, or_comm]
    have hinter_sub : U ∩ J ⊆ {(K : ℝ)} := by
      intro x ⟨hxU, hxJ⟩
      rcases mem_iUnion₂.mp hxU with ⟨m, hm, _, hxm2⟩
      have hmK : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
      exact mem_singleton_iff.mpr (le_antisymm (by linarith) hxJ.1)
    have hinter_zero : volume (U ∩ J) = 0 :=
      measure_mono_null hinter_sub (measure_singleton (K : ℝ))
    have hU_fin : volume U ≠ ⊤ :=
      (isFiniteClosedIntervalUnion_periodicBlockSet K s).volume_ne_top
    have hJ_fin : volume J ≠ ⊤ := by simp [J]
    have hvol_eq : volume (U ∪ J) = volume U + volume J := by
      have h := measure_union_add_inter (μ := volume) U (measurableSet_Icc : MeasurableSet J)
      rwa [hinter_zero, add_zero] at h
    rw [hsplit, measureReal_def, hvol_eq, ENNReal.toReal_add hU_fin hJ_fin, ← measureReal_def,
      ← measureReal_def, ih]
    dsimp only [J]
    rw [Real.volume_real_Icc_of_le (by linarith)]
    push_cast
    ring

/-- For `0 ≤ t ≤ 1`, `periodicBlockSet n t` has Lebesgue measure `n * t`. -/
theorem volume_real_periodicBlockSet (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume.real (periodicBlockSet n t) = (n : ℝ) * t :=
  volume_real_biUnion_Icc_of_le_one n ht0 ht1

/-- Explicit sumset formula
`periodicBlockSet n t + periodicBlockSet n t = ⋃ m ∈ range (2n - 1), [m, m + 2t]`
for `1 ≤ n` and `0 ≤ t`. -/
theorem periodicBlockSet_add_self {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    periodicBlockSet n t + periodicBlockSet n t =
      ⋃ m ∈ Finset.range (2 * n - 1), Icc (m : ℝ) ((m : ℝ) + 2 * t) := by
  ext z
  simp only [Set.mem_add, periodicBlockSet_def, mem_iUnion, Finset.mem_range, mem_Icc]
  constructor
  · rintro ⟨x, ⟨j, hj, hxj1, hxj2⟩, y, ⟨k, hk, hyk1, hyk2⟩, rfl⟩
    refine ⟨j + k, by omega, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · rintro ⟨m, hm, hzm1, hzm2⟩
    let j : ℕ := min m (n - 1)
    let k : ℕ := m - j
    have hj : j < n := by omega
    have hk : k < n := by omega
    have hjk : j + k = m := by omega
    let u : ℝ := min (z - (m : ℝ)) t
    let v : ℝ := z - (m : ℝ) - u
    have hu0 : 0 ≤ u := le_min (by linarith) ht
    have hut : u ≤ t := min_le_right _ _
    have hv0 : 0 ≤ v := by dsimp only [v, u]; linarith [min_le_left (z - (m : ℝ)) t]
    have hvt : v ≤ t := by
      dsimp only [v, u]
      rcases le_total (z - (m : ℝ)) t with hle | hge
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hge]; linarith
    refine ⟨(j : ℝ) + u, ⟨j, hj, by linarith, by linarith⟩,
      (k : ℝ) + v, ⟨k, hk, by linarith, by linarith⟩, ?_⟩
    have hjkR : (j : ℝ) + (k : ℝ) = (m : ℝ) := by exact_mod_cast hjk
    dsimp only [v]
    linarith

/-- For `1 ≤ n` and `0 ≤ t ≤ 1 / 2`, `periodicBlockSet n t + periodicBlockSet n t` has measure
`(2 * n - 1) * (2 * t)`. -/
theorem volume_real_periodicBlockSet_add_self_of_le_half {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    volume.real (periodicBlockSet n t + periodicBlockSet n t) =
      (2 * (n : ℝ) - 1) * (2 * t) := by
  rw [periodicBlockSet_add_self hn ht0,
    volume_real_biUnion_Icc_of_le_one (2 * n - 1) (by linarith) (by linarith)]
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [hcast]

/-- When `1 ≤ s`, consecutive shifted intervals `[m, m + s]` overlap to form a single interval. -/
private lemma biUnion_Icc_eq_Icc_of_one_le {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs : 1 ≤ s) :
    (⋃ m ∈ Finset.range K, Icc (m : ℝ) ((m : ℝ) + s)) = Icc 0 (((K - 1 : ℕ) : ℝ) + s) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hK
  induction d with
  | zero => simp
  | succ d ih =>
    have hd1 : d + 1 - 1 = d := Nat.add_sub_cancel d 1
    have hd2 : d + 1 + 1 - 1 = d + 1 := Nat.add_sub_cancel (d + 1) 1
    rw [Finset.range_add_one (n := d + 1), Finset.set_biUnion_insert, union_comm,
      ih (Nat.succ_pos d), hd1, hd2]
    ext x
    simp only [mem_union, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, by push_cast; linarith⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨(Nat.cast_nonneg _).trans h1, h2⟩),
      fun ⟨h1, h2⟩ ↦ (le_or_gt x ((d : ℝ) + s)).elim
        (fun hx ↦ Or.inl ⟨h1, hx⟩) (fun hx ↦ Or.inr ⟨by push_cast; linarith, h2⟩)⟩

/-- For `1 ≤ n` and `1 / 2 ≤ t`, `periodicBlockSet n t + periodicBlockSet n t` equals the single
interval `[0, 2 * (n - 1) + 2 * t]` and has measure `2 * (n - 1) + 2 * t`. -/
theorem volume_real_periodicBlockSet_add_self_of_ge_half {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 1 / 2 ≤ t) :
    volume.real (periodicBlockSet n t + periodicBlockSet n t) =
      2 * ((n : ℝ) - 1) + 2 * t := by
  have hK : 1 ≤ 2 * n - 1 := by omega
  rw [periodicBlockSet_add_self hn (by linarith),
    biUnion_Icc_eq_Icc_of_one_le hK (by linarith)]
  have hcast : ((2 * n - 1 - 1 : ℕ) : ℝ) + 2 * t = 2 * ((n : ℝ) - 1) + 2 * t := by
    have heq : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
    rw [heq, Nat.cast_mul, Nat.cast_sub hn]
    push_cast
    ring
  rw [hcast, Real.volume_real_Icc_of_le (by
    have : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
    linarith)]
  ring

/-- For `1 ≤ n` and `0 < t ≤ 1 / 2`, `[0, t]` is a discrepancy-maximizing interval of
`periodicBlockSet n t` and `posDiscrepancy (periodicBlockSet n t) = t`. -/
theorem posDiscrepancy_periodicBlockSet_of_le_half {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    posDiscrepancy (periodicBlockSet n t) = t := by
  let A := periodicBlockSet n t
  let U : Set ℝ := ⋃ k ∈ Finset.range n, Ioo (k : ℝ) ((k : ℝ) + t)
  have hAfin : volume A ≠ ⊤ := (isFiniteClosedIntervalUnion_periodicBlockSet n t).volume_ne_top
  have hU_sub : U ⊆ A := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨k, hk, hx1, hx2⟩
    exact mem_iUnion₂.mpr ⟨k, hk, hx1.le, hx2.le⟩
  have hdiff_null : volume (A \ U) = 0 := by
    let F : Set ℝ := ⋃ k ∈ Finset.range n, ({(k : ℝ), (k : ℝ) + t} : Set ℝ)
    have hF_sub : A \ U ⊆ F := by
      intro x ⟨hxA, hxU⟩
      rcases mem_iUnion₂.mp hxA with ⟨k, hk, hx1, hx2⟩
      refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
      rcases eq_or_lt_of_le hx1 with rfl | hlt1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hx2 with rfl | hlt2
        · exact Or.inr rfl
        · exact False.elim (hxU (mem_iUnion₂.mpr ⟨k, hk, hlt1, hlt2⟩))
    have hF_fin : F.Finite :=
      (Finset.range n).finite_toSet.biUnion fun _ _ ↦ (Set.finite_singleton _).insert _
    exact measure_mono_null hF_sub (hF_fin.measure_zero volume)
  have hdisc_eq : ∀ a b : ℝ, intervalDiscrepancy A a b = intervalDiscrepancy U a b := by
    intro a b
    have hle1 : volume (U ∩ Icc a b) ≤ volume (A ∩ Icc a b) :=
      measure_mono (inter_subset_inter_left _ hU_sub)
    have hle2 : volume (A ∩ Icc a b) ≤ volume (U ∩ Icc a b) := by
      calc
        volume (A ∩ Icc a b) ≤ volume ((U ∩ Icc a b) ∪ (A \ U)) :=
          measure_mono fun x ⟨hxA, hxI⟩ ↦ by
            by_cases hxU : x ∈ U
            · exact Or.inl ⟨hxU, hxI⟩
            · exact Or.inr ⟨hxA, hxU⟩
        _ ≤ volume (U ∩ Icc a b) + volume (A \ U) := measure_union_le _ _
        _ = volume (U ∩ Icc a b) := by rw [hdiff_null, add_zero]
    rw [intervalDiscrepancy_def, intervalDiscrepancy_def, measureReal_def,
      le_antisymm hle2 hle1, ← measureReal_def]
  have hpos_eq : posDiscrepancy A = posDiscrepancy U := by
    rw [posDiscrepancy_def, posDiscrepancy_def]
    congr 1; ext r
    exact ⟨fun ⟨a, b, hab, hr⟩ ↦ ⟨a, b, hab, hr.trans (hdisc_eq a b)⟩,
      fun ⟨a, b, hab, hr⟩ ↦ ⟨a, b, hab, hr.trans (hdisc_eq a b).symm⟩⟩
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_Ioo
  have hU_fin : volume U ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono hU_sub)
  have hU_disj : Disjoint U ((· - t) '' U) := by
    rw [disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    rcases mem_iUnion₂.mp hx with ⟨j, _, hxj1, hxj2⟩
    rcases mem_iUnion₂.mp hy with ⟨k, _, hyk1, hyk2⟩
    have hlt1 : (j : ℝ) < (k : ℝ) := by linarith
    have hlt2 : (k : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hjk1 : j < k := Nat.cast_lt.mp hlt1
    have hjk2 : k < j + 1 := Nat.cast_lt.mp hlt2
    omega
  have hle : posDiscrepancy A ≤ t := by
    rw [hpos_eq]
    exact posDiscrepancy_le_of_disjoint_sub hU_open.measurableSet hU_fin ht0 hU_disj
  have h0t_sub : Icc 0 t ⊆ A := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hn, by simpa using hx⟩
  have h0t_disc : intervalDiscrepancy A 0 t = t := by
    rw [intervalDiscrepancy_def, inter_eq_right.mpr h0t_sub, Real.volume_real_Icc_of_le ht0.le]
    ring
  refine le_antisymm hle ?_
  have hge := intervalDiscrepancy_le_posDiscrepancy hAfin ht0.le
  rwa [h0t_disc] at hge

/-- Single-period left-discrepancy positivity for `periodicBlockSet n t` when `1 / 2 < t < 1`. -/
private lemma intervalDiscrepancy_periodicBlockSet_unit_pos {n k : ℕ} (hk : k < n) {t : ℝ}
    (ht_half : 1 / 2 < t) (ht1 : t < 1) {x : ℝ} (hxk : (k : ℝ) < x)
    (hx_end : x ≤ if k + 1 < n then ((k + 1 : ℕ) : ℝ) else (k : ℝ) + t) :
    0 < intervalDiscrepancy (periodicBlockSet n t) (k : ℝ) x := by
  let A := periodicBlockSet n t
  have hx_le1 : x ≤ (k : ℝ) + 1 := by
    split_ifs at hx_end with hkn
    · push_cast at hx_end; exact hx_end
    · linarith
  rcases le_or_gt x ((k : ℝ) + t) with hxt | hxt
  · have hsub : Icc (k : ℝ) x ⊆ A := fun z ⟨hz1, hz2⟩ ↦
      mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hz1, hz2.trans hxt⟩
    rw [intervalDiscrepancy_def, inter_eq_right.mpr hsub, Real.volume_real_Icc_of_le hxk.le]
    linarith
  · have hsub : Icc (k : ℝ) ((k : ℝ) + t) ⊆ A ∩ Icc (k : ℝ) x := fun z ⟨hz1, hz2⟩ ↦
      ⟨mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hz1, hz2⟩, hz1, hz2.trans hxt.le⟩
    have hvol : t ≤ volume.real (A ∩ Icc (k : ℝ) x) := by
      have hm := measureReal_mono hsub (ne_top_of_le_ne_top
        (by simp : volume (Icc (k : ℝ) x) ≠ ⊤) (measure_mono inter_subset_right))
      rw [Real.volume_real_Icc_of_le (by linarith)] at hm
      linarith
    rw [intervalDiscrepancy_def]
    linarith

/-- Reflection symmetry of `periodicBlockSet n t` across `[0, n - 1 + t]`. -/
private lemma periodicBlockSet_reflect {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ((n : ℝ) - 1 + t) +ᵥ (-periodicBlockSet n t) = periodicBlockSet n t := by
  ext x
  simp only [periodicBlockSet_def, mem_vadd_set, vadd_eq_add, mem_neg, mem_iUnion,
    Finset.mem_range, mem_Icc]
  constructor
  · rintro ⟨y, ⟨k, hk, hy1, hy2⟩, rfl⟩
    have hc : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; push_cast; rfl
    exact ⟨n - 1 - k, by omega, by rw [hc]; linarith, by rw [hc]; linarith⟩
  · rintro ⟨k, hk, hx1, hx2⟩
    have hc : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; push_cast; rfl
    exact ⟨x - ((n : ℝ) - 1 + t),
      ⟨n - 1 - k, by omega, by rw [hc]; linarith, by rw [hc]; linarith⟩, by ring⟩

/-- Strict positivity of left subinterval discrepancies of `[0, n - 1 + t]` when
`1 / 2 < t < 1`. -/
private lemma intervalDiscrepancy_periodicBlockSet_zero_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht_half : 1 / 2 < t) (ht1 : t < 1) {x : ℝ} (hx0 : 0 < x) (hxM : x ≤ (n : ℝ) - 1 + t) :
    0 < intervalDiscrepancy (periodicBlockSet n t) 0 x := by
  let A := periodicBlockSet n t
  have hstep : ∀ m : ℕ, m < n - 1 → 0 < intervalDiscrepancy A 0 ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    induction m with
    | zero =>
      have h := intervalDiscrepancy_periodicBlockSet_unit_pos (n := n) (k := 0) hn ht_half ht1
        (x := ((0 + 1 : ℕ) : ℝ)) (by norm_num) (by simp [show 0 + 1 < n by omega])
      simpa using h
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := intervalDiscrepancy_periodicBlockSet_unit_pos (n := n) (k := m + 1)
        (by omega) ht_half ht1 (x := ((m + 1 + 1 : ℕ) : ℝ))
        (by push_cast; linarith) (by simp [show m + 1 + 1 < n by omega])
      rw [intervalDiscrepancy_add A (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        (by push_cast; linarith)]
      linarith
  let k : ℕ := min (Nat.floor x) (n - 1)
  have hk_lt : k < n := by omega
  have hkx_ge : (k : ℝ) ≤ x := by
    dsimp only [k]
    rcases le_total (Nat.floor x) (n - 1) with hle | hge
    · rw [min_eq_left hle]; exact Nat.floor_le hx0.le
    · rw [min_eq_right hge]
      have hfloor : ((n - 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast hge
      exact hfloor.trans (Nat.floor_le hx0.le)
  have hx_end : x ≤ if k + 1 < n then ((k + 1 : ℕ) : ℝ) else (k : ℝ) + t := by
    split_ifs with hkn
    · have hk_eq : k = Nat.floor x := min_eq_left (by omega)
      rw [hk_eq]
      push_cast
      exact (Nat.lt_floor_add_one x).le
    · have hk_eq : k = n - 1 := by omega
      rw [hk_eq, Nat.cast_sub hn]
      simpa using hxM
  rcases eq_or_ne k 0 with hk_zero | hk_ne
  · rw [hk_zero] at hx_end
    simpa using intervalDiscrepancy_periodicBlockSet_unit_pos hn ht_half ht1
      (by simpa using hx0) hx_end
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
    have h0k : 0 < intervalDiscrepancy A 0 (k : ℝ) := by
      have := hstep (k - 1) (by omega)
      have hkeq : k - 1 + 1 = k := by omega
      rwa [hkeq] at this
    rcases eq_or_lt_of_le hkx_ge with hkx_eq | hkx_lt
    · rwa [← hkx_eq]
    · have hkx_pos := intervalDiscrepancy_periodicBlockSet_unit_pos hk_lt ht_half ht1 hkx_lt hx_end
      rw [intervalDiscrepancy_add A hk_pos.le hkx_lt.le]
      linarith

/-- For `1 ≤ n` and `1 / 2 < t < 1`, `[0, n - 1 + t]` is the unique discrepancy-maximizing
interval of `periodicBlockSet n t`, and `posDiscrepancy (periodicBlockSet n t) =
n * (2 * t - 1) + 1 - t`. -/
theorem posDiscrepancy_periodicBlockSet_of_gt_half {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht_half : 1 / 2 < t) (ht1 : t < 1) :
    posDiscrepancy (periodicBlockSet n t) = (n : ℝ) * (2 * t - 1) + 1 - t ∧
      ∀ a b : ℝ, a ≤ b →
        (intervalDiscrepancy (periodicBlockSet n t) a b =
            posDiscrepancy (periodicBlockSet n t) ↔
          a = 0 ∧ b = (n : ℝ) - 1 + t) := by
  let A := periodicBlockSet n t
  let M : ℝ := (n : ℝ) - 1 + t
  have hM_pos : 0 < M := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [M]; linarith
  have hAfin : volume A ≠ ⊤ := (isFiniteClosedIntervalUnion_periodicBlockSet n t).volume_ne_top
  have hA_sub : A ⊆ Icc 0 M := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨k, hk, hx1, hx2⟩
    have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have hk' : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      have := (Nat.cast_le (α := ℝ)).mpr hk'
      rwa [Nat.cast_sub hn, Nat.cast_one] at this
    exact ⟨(Nat.cast_nonneg k).trans hx1, hx2.trans (by dsimp only [M]; linarith)⟩
  have hdisc_0M : intervalDiscrepancy A 0 M = (n : ℝ) * (2 * t - 1) + 1 - t := by
    rw [intervalDiscrepancy_def, inter_eq_left.mpr hA_sub,
      volume_real_periodicBlockSet n (by linarith) ht1.le]
    dsimp only [M]
    ring
  have hdisc_0M_pos : 0 < intervalDiscrepancy A 0 M := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hdisc_0M]
    nlinarith
  have hright_pos : ∀ y : ℝ, 0 ≤ y → y < M → 0 < intervalDiscrepancy A y M := by
    intro y hy0 hyM
    have hrefl := periodicBlockSet_reflect hn t
    have hcalc : intervalDiscrepancy A y M = intervalDiscrepancy A 0 (M - y) := by
      calc
        intervalDiscrepancy A y M = intervalDiscrepancy (M +ᵥ (-A)) y M := by
          dsimp only [A, M]; rw [hrefl]
        _ = intervalDiscrepancy (-A) (y - M) (M - M) := intervalDiscrepancy_vadd (-A) M y M
        _ = intervalDiscrepancy A 0 (M - y) := by
          rw [sub_self, intervalDiscrepancy_neg, neg_zero, neg_sub]
    rw [hcalc]
    exact intervalDiscrepancy_periodicBlockSet_zero_pos hn ht_half ht1 (by linarith) (by linarith)
  have hstrict : ∀ a b : ℝ, a ≤ b → ¬ (a = 0 ∧ b = M) →
      intervalDiscrepancy A a b < intervalDiscrepancy A 0 M := by
    intro a b hab hne
    by_cases hle : max a 0 ≤ min b M
    · let a' := max a 0
      let b' := min b M
      have ha'0 : 0 ≤ a' := le_max_right a 0
      have hb'M : b' ≤ M := min_le_right b M
      have ha'M : a' ≤ M := hle.trans hb'M
      have hinter : A ∩ Icc a b = A ∩ Icc a' b' := by
        ext x
        exact ⟨fun ⟨hxA, hxa, hxb⟩ ↦
            ⟨hxA, max_le hxa (hA_sub hxA).1, le_min hxb (hA_sub hxA).2⟩,
          fun ⟨hxA, hxa', hxb'⟩ ↦
            ⟨hxA, (le_max_left a 0).trans hxa', hxb'.trans (min_le_left b M)⟩⟩
      have hshrink : intervalDiscrepancy A a b ≤ intervalDiscrepancy A a' b' := by
        simp only [intervalDiscrepancy_def, hinter]
        linarith [le_max_left a 0, min_le_left b M]
      have hsplit : intervalDiscrepancy A 0 M =
          intervalDiscrepancy A 0 a' + intervalDiscrepancy A a' b' +
            intervalDiscrepancy A b' M := by
        rw [intervalDiscrepancy_add A ha'0 ha'M, intervalDiscrepancy_add A hle hb'M]
        ring
      have h0a'_nonneg : 0 ≤ intervalDiscrepancy A 0 a' := by
        rcases eq_or_lt_of_le ha'0 with ha'eq | ha'pos
        · simp [← ha'eq]
        · exact (intervalDiscrepancy_periodicBlockSet_zero_pos hn ht_half ht1 ha'pos ha'M).le
      have hb'M_nonneg : 0 ≤ intervalDiscrepancy A b' M := by
        rcases eq_or_lt_of_le hb'M with hb'eq | hb'lt
        · simp [hb'eq]
        · exact (hright_pos b' (ha'0.trans hle) hb'lt).le
      by_cases hab'_eq : a' = 0 ∧ b' = M
      · have hstrict_shrink : intervalDiscrepancy A a b < intervalDiscrepancy A a' b' := by
          simp only [intervalDiscrepancy_def, hinter]
          have h1 : a ≤ a' := le_max_left a 0
          have h2 : b' ≤ b := min_le_left b M
          have hlt : a < a' ∨ b' < b := by
            by_contra hboth
            push Not at hboth
            exact hne ⟨by linarith [hboth.1, h1, hab'_eq.1],
              by linarith [hboth.2, h2, hab'_eq.2]⟩
          rcases hlt with hl | hr <;> linarith
        exact hstrict_shrink.trans_le (by linarith)
      · rcases not_and_or.mp hab'_eq with ha'_ne | hb'_ne
        · have ha'_pos : 0 < a' := lt_of_le_of_ne ha'0 (Ne.symm ha'_ne)
          have := intervalDiscrepancy_periodicBlockSet_zero_pos hn ht_half ht1 ha'_pos ha'M
          linarith
        · have hb'_lt : b' < M := lt_of_le_of_ne hb'M hb'_ne
          have := hright_pos b' (ha'0.trans hle) hb'_lt
          linarith
    · have hinter : A ∩ Icc a b = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro hxA hxa hxb
        exact hle (le_min (max_le (hxa.trans hxb) ((hA_sub hxA).1.trans hxb))
          (max_le (hxa.trans (hA_sub hxA).2) ((hA_sub hxA).1.trans (hA_sub hxA).2)))
      have hnonpos : intervalDiscrepancy A a b ≤ 0 := by
        rw [intervalDiscrepancy_def, hinter]; simp; linarith
      exact hnonpos.trans_lt hdisc_0M_pos
  have hpos_eq : posDiscrepancy A = intervalDiscrepancy A 0 M := by
    refine le_antisymm ?_ (intervalDiscrepancy_le_posDiscrepancy hAfin hM_pos.le)
    rw [posDiscrepancy_le_iff hAfin]
    intro a b hab
    by_cases heq : a = 0 ∧ b = M
    · rw [heq.1, heq.2]
    · exact (hstrict a b hab heq).le
  refine ⟨hpos_eq.trans hdisc_0M, fun a b hab ↦ ?_⟩
  rw [hpos_eq]
  exact ⟨fun heq ↦ by
      by_contra hne
      exact (hstrict a b hab hne).ne heq,
    fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩

/-- For every `n ≥ 1` and every `t ∈ (0, 1)`, `periodicBlockSet n t` achieves exact equality
`|A + A| = 4 |A| - 2 d(A)` in the sumset-discrepancy lower bound. -/
theorem volume_real_periodicBlockSet_add_self_eq_bound {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    volume.real (periodicBlockSet n t + periodicBlockSet n t) =
      4 * volume.real (periodicBlockSet n t) - 2 * posDiscrepancy (periodicBlockSet n t) := by
  rw [volume_real_periodicBlockSet n ht0.le ht1.le]
  rcases le_or_gt t (1 / 2) with hle | hgt
  · rw [volume_real_periodicBlockSet_add_self_of_le_half hn ht0.le hle,
      posDiscrepancy_periodicBlockSet_of_le_half hn ht0 hle]
    ring
  · rw [volume_real_periodicBlockSet_add_self_of_ge_half hn hgt.le,
      (posDiscrepancy_periodicBlockSet_of_gt_half hn hgt ht1).1]
    ring

/-- `twoBlockSet t` is a finite union of closed intervals. -/
theorem isFiniteClosedIntervalUnion_twoBlockSet (t : ℝ) :
    IsFiniteClosedIntervalUnion (twoBlockSet t) := by
  rw [twoBlockSet_eq_periodicBlockSet]
  exact isFiniteClosedIntervalUnion_periodicBlockSet 2 t

/-- For `0 ≤ t ≤ 1`, `twoBlockSet t` has Lebesgue measure `2 * t`. -/
theorem volume_real_twoBlockSet {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume.real (twoBlockSet t) = 2 * t := by
  rw [twoBlockSet_eq_periodicBlockSet, volume_real_periodicBlockSet 2 ht0 ht1]
  norm_num

/-- For `0 < t ≤ 1 / 2`, `twoBlockSet t` has positive discrepancy `t`. -/
theorem posDiscrepancy_twoBlockSet {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    posDiscrepancy (twoBlockSet t) = t := by
  rw [twoBlockSet_eq_periodicBlockSet]
  exact posDiscrepancy_periodicBlockSet_of_le_half (by decide) ht0 ht1

/-- For `0 < t ≤ 1 / 2`, `twoBlockSet t + twoBlockSet t` has measure `6 * t`, achieving exact
equality `4 |A| - 2 d(A)`. -/
theorem volume_real_twoBlockSet_add_self {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    volume.real (twoBlockSet t + twoBlockSet t) = 6 * t ∧
      volume.real (twoBlockSet t + twoBlockSet t) =
        4 * volume.real (twoBlockSet t) - 2 * posDiscrepancy (twoBlockSet t) := by
  have h1 : volume.real (twoBlockSet t + twoBlockSet t) = 6 * t := by
    rw [twoBlockSet_eq_periodicBlockSet,
      volume_real_periodicBlockSet_add_self_of_le_half (by decide) ht0.le ht1]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, volume_real_twoBlockSet ht0.le (by linarith), posDiscrepancy_twoBlockSet ht0 ht1]
  ring

/-- Every closed interval `[a, b]` (`a ≤ b`) has positive discrepancy `b - a`. -/
theorem posDiscrepancy_Icc {a b : ℝ} (hab : a ≤ b) :
    posDiscrepancy (Icc a b) = b - a := by
  refine le_antisymm
    ((posDiscrepancy_le_volume_real (by simp)).trans_eq (Real.volume_real_Icc_of_le hab)) ?_
  have hle := intervalDiscrepancy_le_posDiscrepancy (A := Icc a b) (by simp) hab
  rw [intervalDiscrepancy_def, inter_self, Real.volume_real_Icc_of_le hab] at hle
  linarith

/-- Every closed interval `[a, b]` (`a ≤ b`) achieves exact equality
`|I + I| = 4 |I| - 2 d(I)` in Theorem 1.2. -/
theorem volume_real_Icc_add_self_eq_bound {a b : ℝ} (hab : a ≤ b) :
    volume.real (Icc a b + Icc a b) =
      4 * volume.real (Icc a b) - 2 * posDiscrepancy (Icc a b) := by
  rw [Set.Icc_add_Icc hab hab, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le hab, posDiscrepancy_Icc hab]
  ring

/-- The general arithmetic-progression block union
`⋃ k ∈ Finset.range n, [a₀ + k * d, a₀ + k * d + t] = {a₀, a₀ + d, ..., a₀ + (n - 1)d} + [0, t]`. -/
noncomputable def apBlockSet (a₀ d : ℝ) (n : ℕ) (t : ℝ) : Set ℝ :=
  ⋃ k ∈ Finset.range n, Icc (a₀ + (k : ℝ) * d) (a₀ + (k : ℝ) * d + t)

/-- Definitional expansion of `apBlockSet`. -/
lemma apBlockSet_def (a₀ d : ℝ) (n : ℕ) (t : ℝ) :
    apBlockSet a₀ d n t =
      ⋃ k ∈ Finset.range n, Icc (a₀ + (k : ℝ) * d) (a₀ + (k : ℝ) * d + t) := by
  rfl

private lemma mem_vadd_smul_iff (a₀ d : ℝ) (S : Set ℝ) (x : ℝ) :
    x ∈ a₀ +ᵥ (d • S) ↔ ∃ z ∈ S, a₀ + d * z = x := by
  simp only [mem_vadd_set, vadd_eq_add, mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨d * z, ⟨z, hz, rfl⟩, rfl⟩

private lemma apBlockSet_eq_vadd_smul (a₀ : ℝ) {d : ℝ} (hd : 0 < d) (n : ℕ) (t : ℝ) :
    apBlockSet a₀ d n t = a₀ +ᵥ (d • periodicBlockSet n (t / d)) := by
  ext x
  rw [mem_vadd_smul_iff]
  simp only [apBlockSet_def, periodicBlockSet_def, mem_iUnion, Finset.mem_range, mem_Icc]
  constructor
  · rintro ⟨k, hk, hx1, hx2⟩
    have htd : ((k : ℝ) + t / d) * d = (k : ℝ) * d + t := by field_simp
    exact ⟨(x - a₀) / d, ⟨k, hk, (le_div_iff₀ hd).mpr (by linarith),
      (div_le_iff₀ hd).mpr (by linarith)⟩, by field_simp; ring⟩
  · rintro ⟨z, ⟨k, hk, hz1, hz2⟩, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left hz1 hd.le
    have h2 := mul_le_mul_of_nonneg_left hz2 hd.le
    have htd : d * ((k : ℝ) + t / d) = (k : ℝ) * d + t := by field_simp
    exact ⟨k, hk, by linarith, by linarith⟩

private lemma volume_real_vadd_smul (a₀ : ℝ) {d : ℝ} (hd : 0 < d) (S : Set ℝ) :
    volume.real (a₀ +ᵥ (d • S)) = d * volume.real S := by
  rw [measureReal_def, measure_vadd, Measure.addHaar_smul_of_nonneg volume hd.le,
    ENNReal.toReal_mul]
  simp [hd.le, ← measureReal_def]

private lemma vadd_smul_add_self (a₀ d : ℝ) (S : Set ℝ) :
    (a₀ +ᵥ (d • S)) + (a₀ +ᵥ (d • S)) = (a₀ + a₀) +ᵥ (d • (S + S)) := by
  ext z
  simp only [Set.mem_add, mem_vadd_smul_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨a₀ + d * x, ⟨x, hx, rfl⟩, a₀ + d * y, ⟨y, hy, rfl⟩, by ring⟩

/-- For `0 < d`, `1 ≤ n`, and `0 < t < d`, `apBlockSet a₀ d n t` achieves exact equality
`|A + A| = 4 |A| - 2 d(A)` in Theorem 1.2. -/
theorem volume_real_apBlockSet_add_self_eq_bound {a₀ d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht0 : 0 < t) (htd : t < d) :
    volume.real (apBlockSet a₀ d n t + apBlockSet a₀ d n t) =
      4 * volume.real (apBlockSet a₀ d n t) - 2 * posDiscrepancy (apBlockSet a₀ d n t) := by
  rw [apBlockSet_eq_vadd_smul a₀ hd n t, vadd_smul_add_self, volume_real_vadd_smul _ hd,
    volume_real_vadd_smul _ hd, posDiscrepancy_vadd, posDiscrepancy_smul hd,
    volume_real_periodicBlockSet_add_self_eq_bound hn (div_pos ht0 hd) ((div_lt_one hd).mpr htd)]
  ring

/-- If `A ⊆ [a, b]` (`a ≤ b`) attains `d(A)` on `[a, b]` and satisfies `A + A = [a, b] + [a, b]`,
then `d(A) = 2 |A| - (b - a)` and `|A + A| = 4 |A| - 2 d(A)`. -/
theorem volume_real_add_self_eq_of_sdiff_Icc {A : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsub : A ⊆ Icc a b) (hmax : intervalDiscrepancy A a b = posDiscrepancy A)
    (hadd : A + A = Icc a b + Icc a b) :
    posDiscrepancy A = 2 * volume.real A - (b - a) ∧
      volume.real (A + A) = 4 * volume.real A - 2 * posDiscrepancy A := by
  have hdisc : posDiscrepancy A = 2 * volume.real A - (b - a) := by
    rw [← hmax, intervalDiscrepancy_def, inter_eq_left.mpr hsub]
  refine ⟨hdisc, ?_⟩
  rw [hadd, Set.Icc_add_Icc hab hab, Real.volume_real_Icc_of_le (by linarith), hdisc]
  ring

/-! ### 4. Three-interval counterexample to the edge-discrepancy conjecture -/

/-- The three-interval set `A = [0, 1] ∪ [4, 6] ∪ [8, 11]`. -/
noncomputable def edgeDiscrepancyCounterexample : Set ℝ :=
  Icc 0 1 ∪ Icc 4 6 ∪ Icc 8 11

/-- Definitional expansion of `edgeDiscrepancyCounterexample`. -/
lemma edgeDiscrepancyCounterexample_def :
    edgeDiscrepancyCounterexample = Icc 0 1 ∪ Icc 4 6 ∪ Icc 8 11 := by
  rfl

private lemma volume_real_subset_union_le (S : Set ℝ) {U V : Set ℝ} (hU : volume U ≠ ⊤)
    (hV : volume V ≠ ⊤) (h : S ⊆ U ∪ V) :
    volume.real S ≤ volume.real U + volume.real V :=
  (measureReal_mono h ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hU.lt_top, hV.lt_top⟩)).ne).trans (measureReal_union_le U V)

private lemma volume_real_three_disjoint_Icc {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (h₁ : a₁ ≤ b₁) (h₁₂ : b₁ < a₂) (h₂ : a₂ ≤ b₂) (h₂₃ : b₂ < a₃) (h₃ : a₃ ≤ b₃) :
    volume.real (Icc a₁ b₁ ∪ Icc a₂ b₂ ∪ Icc a₃ b₃) =
      (b₁ - a₁) + (b₂ - a₂) + (b₃ - a₃) := by
  have hdj12 : Disjoint (Icc a₁ b₁) (Icc a₂ b₂) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.2, hy.1]
  have hdj123 : Disjoint (Icc a₁ b₁ ∪ Icc a₂ b₂) (Icc a₃ b₃) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ by
      rcases hx with hx1 | hx2
      · linarith [hx1.2, hy.1]
      · linarith [hx2.2, hy.1]
  have hfin12 : volume (Icc a₁ b₁ ∪ Icc a₂ b₂) ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩)).ne
  rw [measureReal_union hdj123 measurableSet_Icc hfin12 (by simp),
    measureReal_union hdj12 measurableSet_Icc (by simp) (by simp),
    Real.volume_real_Icc_of_le h₁, Real.volume_real_Icc_of_le h₂,
    Real.volume_real_Icc_of_le h₃]

/-- `edgeDiscrepancyCounterexample` is a finite union of closed intervals. -/
theorem isFiniteClosedIntervalUnion_edgeDiscrepancyCounterexample :
    IsFiniteClosedIntervalUnion edgeDiscrepancyCounterexample := by
  rw [edgeDiscrepancyCounterexample_def]
  exact ((isFiniteClosedIntervalUnion_Icc 0 1).union (isFiniteClosedIntervalUnion_Icc 4 6)).union
    (isFiniteClosedIntervalUnion_Icc 8 11)

/-- `edgeDiscrepancyCounterexample` has Lebesgue measure `6`. -/
theorem volume_real_edgeDiscrepancyCounterexample :
    volume.real edgeDiscrepancyCounterexample = 6 := by
  rw [edgeDiscrepancyCounterexample_def,
    volume_real_three_disjoint_Icc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  norm_num

private lemma sInf_edgeDiscrepancyCounterexample :
    sInf edgeDiscrepancyCounterexample = 0 := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · rw [edgeDiscrepancyCounterexample_def]; exact Or.inl (Or.inl ⟨le_rfl, zero_le_one⟩)
  · rintro x ((hx | hx) | hx) <;> linarith [hx.1]

private lemma sSup_edgeDiscrepancyCounterexample :
    sSup edgeDiscrepancyCounterexample = 11 := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · rw [edgeDiscrepancyCounterexample_def]; exact Or.inr ⟨by norm_num, le_rfl⟩
  · rintro x ((hx | hx) | hx) <;> linarith [hx.2]

/-- The left discrepancy `d_L(A)` of `edgeDiscrepancyCounterexample` equals `1`. -/
theorem leftDiscrepancy_edgeDiscrepancyCounterexample :
    leftDiscrepancy edgeDiscrepancyCounterexample = 1 := by
  let A := edgeDiscrepancyCounterexample
  have hAfin : volume A ≠ ⊤ :=
    isFiniteClosedIntervalUnion_edgeDiscrepancyCounterexample.volume_ne_top
  have hfin12 : volume (Icc (0 : ℝ) 1 ∪ Icc 4 6) ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩)).ne
  have hv12 : volume.real (Icc (0 : ℝ) 1 ∪ Icc 4 6) ≤ 3 := by
    have hm := measureReal_union_le (μ := volume) (Icc (0 : ℝ) 1) (Icc 4 6)
    rw [Real.volume_real_Icc_of_le zero_le_one,
      Real.volume_real_Icc_of_le (by norm_num : (4 : ℝ) ≤ 6)] at hm
    linarith
  rw [leftDiscrepancy_def, sInf_edgeDiscrepancyCounterexample]
  have hge : 1 ≤ rightEndDiscrepancy A 0 := by
    have h01 : intervalDiscrepancy A 0 1 = 1 := by
      have hsub : Icc 0 1 ⊆ A := fun x hx ↦ Or.inl (Or.inl hx)
      rw [intervalDiscrepancy_def, inter_eq_right.mpr hsub,
        Real.volume_real_Icc_of_le zero_le_one]
      norm_num
    have hle := intervalDiscrepancy_le_rightEndDiscrepancy hAfin zero_le_one
    rwa [h01] at hle
  refine le_antisymm ?_ hge
  rw [rightEndDiscrepancy_le_iff hAfin 0]
  intro x hx0
  rw [intervalDiscrepancy_def]
  rcases le_or_gt x 1 with hx1 | hx1
  · linarith [volume_real_inter_Icc_le A hx0]
  · rcases le_or_gt x 4 with hx4 | hx4
    · have hm := volume_real_subset_union_le (A ∩ Icc 0 x) (U := Icc (0 : ℝ) 1) (V := {4})
        (by simp) (by simp) fun y hy ↦ by
          rcases hy with ⟨((hy | hy) | hy), _, hyx⟩
          · exact Or.inl hy
          · exact Or.inr (mem_singleton_iff.mpr (by linarith [hy.1]))
          · exfalso; linarith [hy.1]
      rw [Real.volume_real_Icc_of_le zero_le_one] at hm
      have hs0 : volume.real ({(4 : ℝ)} : Set ℝ) = 0 := by simp [measureReal_def]
      linarith
    · rcases le_or_gt x 6 with hx6 | hx6
      · have hm := volume_real_subset_union_le (A ∩ Icc 0 x) (U := Icc (0 : ℝ) 1) (V := Icc 4 x)
          (by simp) (by simp) fun y hy ↦ by
            rcases hy with ⟨((hy | hy) | hy), _, hyx⟩
            · exact Or.inl hy
            · exact Or.inr ⟨hy.1, hyx⟩
            · exfalso; linarith [hy.1]
        rw [Real.volume_real_Icc_of_le zero_le_one, Real.volume_real_Icc_of_le hx4.le] at hm
        linarith
      · rcases le_or_gt x 8 with hx8 | hx8
        · have hm := volume_real_subset_union_le (A ∩ Icc 0 x) hfin12 (V := {(8 : ℝ)}) (by simp)
            fun y hy ↦ by
              rcases hy with ⟨((hy | hy) | hy), _, hyx⟩
              · exact Or.inl (Or.inl hy)
              · exact Or.inl (Or.inr hy)
              · exact Or.inr (mem_singleton_iff.mpr (by linarith [hy.1]))
          have hs0 : volume.real ({(8 : ℝ)} : Set ℝ) = 0 := by simp [measureReal_def]
          linarith
        · rcases le_or_gt x 11 with hx11 | hx11
          · have hm := volume_real_subset_union_le (A ∩ Icc 0 x) hfin12 (V := Icc 8 x) (by simp)
              fun y hy ↦ by
                rcases hy with ⟨((hy | hy) | hy), _, hyx⟩
                · exact Or.inl (Or.inl hy)
                · exact Or.inl (Or.inr hy)
                · exact Or.inr ⟨hy.1, hyx⟩
            rw [Real.volume_real_Icc_of_le hx8.le] at hm
            linarith
          · have hm := measureReal_mono (inter_subset_left : A ∩ Icc 0 x ⊆ A) hAfin
            dsimp only [A] at hm
            rw [volume_real_edgeDiscrepancyCounterexample] at hm
            linarith

/-- The right discrepancy `d_R(A)` of `edgeDiscrepancyCounterexample` equals `3`. -/
theorem rightDiscrepancy_edgeDiscrepancyCounterexample :
    rightDiscrepancy edgeDiscrepancyCounterexample = 3 := by
  let A := edgeDiscrepancyCounterexample
  have hAfin : volume A ≠ ⊤ :=
    isFiniteClosedIntervalUnion_edgeDiscrepancyCounterexample.volume_ne_top
  have hfin23 : volume (Icc (4 : ℝ) 6 ∪ Icc 8 11) ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩)).ne
  have hv23 : volume.real (Icc (4 : ℝ) 6 ∪ Icc 8 11) ≤ 5 := by
    have hm := measureReal_union_le (μ := volume) (Icc (4 : ℝ) 6) (Icc 8 11)
    rw [Real.volume_real_Icc_of_le (by norm_num : (4 : ℝ) ≤ 6),
      Real.volume_real_Icc_of_le (by norm_num : (8 : ℝ) ≤ 11)] at hm
    linarith
  rw [rightDiscrepancy_def, sSup_edgeDiscrepancyCounterexample]
  have hge : 3 ≤ leftEndDiscrepancy A 11 := by
    have h811 : intervalDiscrepancy A 8 11 = 3 := by
      have hsub : Icc 8 11 ⊆ A := fun x hx ↦ Or.inr hx
      rw [intervalDiscrepancy_def, inter_eq_right.mpr hsub,
        Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    have hle := intervalDiscrepancy_le_leftEndDiscrepancy hAfin (by norm_num : (8 : ℝ) ≤ 11)
    rwa [h811] at hle
  refine le_antisymm ?_ hge
  rw [leftEndDiscrepancy_le_iff hAfin 11]
  intro x hx11
  rw [intervalDiscrepancy_def]
  rcases le_or_gt 8 x with hx8 | hx8
  · linarith [volume_real_inter_Icc_le A hx11]
  · rcases le_or_gt 6 x with hx6 | hx6
    · have hm := volume_real_subset_union_le (A ∩ Icc x 11) (U := {(6 : ℝ)}) (V := Icc 8 11)
        (by simp) (by simp) fun y hy ↦ by
          rcases hy with ⟨((hy | hy) | hy), hyx, _⟩
          · exfalso; linarith [hy.2]
          · exact Or.inl (mem_singleton_iff.mpr (by linarith [hy.2]))
          · exact Or.inr hy
      rw [Real.volume_real_Icc_of_le (by norm_num : (8 : ℝ) ≤ 11)] at hm
      have hs0 : volume.real ({(6 : ℝ)} : Set ℝ) = 0 := by simp [measureReal_def]
      linarith
    · rcases le_or_gt 4 x with hx4 | hx4
      · have hm := volume_real_subset_union_le (A ∩ Icc x 11) (U := Icc x 6)
          (V := Icc (8 : ℝ) 11) (by simp) (by simp) fun y hy ↦ by
            rcases hy with ⟨((hy | hy) | hy), hyx, _⟩
            · exfalso; linarith [hy.2]
            · exact Or.inl ⟨hyx, hy.2⟩
            · exact Or.inr hy
        rw [Real.volume_real_Icc_of_le hx6.le,
          Real.volume_real_Icc_of_le (by norm_num : (8 : ℝ) ≤ 11)] at hm
        linarith
      · rcases le_or_gt 1 x with hx1 | hx1
        · have hm := volume_real_subset_union_le (A ∩ Icc x 11) (U := {(1 : ℝ)}) (by simp) hfin23
            fun y hy ↦ by
              rcases hy with ⟨((hy | hy) | hy), hyx, _⟩
              · exact Or.inl (mem_singleton_iff.mpr (by linarith [hy.2]))
              · exact Or.inr (Or.inl hy)
              · exact Or.inr (Or.inr hy)
          have hs0 : volume.real ({(1 : ℝ)} : Set ℝ) = 0 := by simp [measureReal_def]
          linarith
        · have hm := measureReal_mono (inter_subset_left : A ∩ Icc x 11 ⊆ A) hAfin
          dsimp only [A] at hm
          rw [volume_real_edgeDiscrepancyCounterexample] at hm
          linarith

/-- Explicit sumset computation
`edgeDiscrepancyCounterexample + edgeDiscrepancyCounterexample = [0, 2] ∪ [4, 7] ∪ [8, 22]`. -/
theorem edgeDiscrepancyCounterexample_add_self :
    edgeDiscrepancyCounterexample + edgeDiscrepancyCounterexample =
      Icc 0 2 ∪ Icc 4 7 ∪ Icc 8 22 := by
  ext z
  simp only [Set.mem_add, edgeDiscrepancyCounterexample_def, mem_union, mem_Icc]
  constructor
  · rintro ⟨x, (hx | hx) | hx, y, (hy | hy) | hy, rfl⟩
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro ((hz | hz) | hz)
    · refine ⟨z / 2, Or.inl (Or.inl ⟨by linarith, by linarith⟩),
        z / 2, Or.inl (Or.inl ⟨by linarith, by linarith⟩), by ring⟩
    · let x := min (z - 4) 1
      have hx0 : 0 ≤ x := le_min (by linarith) zero_le_one
      have hx1 : x ≤ 1 := min_le_right _ _
      have hy4 : 4 ≤ z - x := by dsimp only [x]; linarith [min_le_left (z - 4) 1]
      have hy6 : z - x ≤ 6 := by
        dsimp only [x]
        rcases le_total (z - 4) 1 with hle | hge
        · rw [min_eq_left hle]; linarith
        · rw [min_eq_right hge]; linarith
      exact ⟨x, Or.inl (Or.inl ⟨hx0, hx1⟩), z - x, Or.inl (Or.inr ⟨hy4, hy6⟩), by ring⟩
    · rcases le_total z 12 with hz12 | hz12
      · refine ⟨z / 2, Or.inl (Or.inr ⟨by linarith, by linarith⟩),
          z / 2, Or.inl (Or.inr ⟨by linarith, by linarith⟩), by ring⟩
      · rcases le_total z 17 with hz17 | hz17
        · let x := min (z - 8) 6
          have hx4 : 4 ≤ x := le_min (by linarith) (by norm_num)
          have hx6 : x ≤ 6 := min_le_right _ _
          have hy8 : 8 ≤ z - x := by dsimp only [x]; linarith [min_le_left (z - 8) 6]
          have hy11 : z - x ≤ 11 := by
            dsimp only [x]
            rcases le_total (z - 8) 6 with hle | hge
            · rw [min_eq_left hle]; linarith
            · rw [min_eq_right hge]; linarith
          exact ⟨x, Or.inl (Or.inr ⟨hx4, hx6⟩), z - x, Or.inr ⟨hy8, hy11⟩, by ring⟩
        · refine ⟨z / 2, Or.inr ⟨by linarith, by linarith⟩,
            z / 2, Or.inr ⟨by linarith, by linarith⟩, by ring⟩

/-- `edgeDiscrepancyCounterexample + edgeDiscrepancyCounterexample` has Lebesgue measure `19`. -/
theorem volume_real_edgeDiscrepancyCounterexample_add_self :
    volume.real (edgeDiscrepancyCounterexample + edgeDiscrepancyCounterexample) = 19 := by
  rw [edgeDiscrepancyCounterexample_add_self,
    volume_real_three_disjoint_Icc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  norm_num

/-- `edgeDiscrepancyCounterexample` satisfies `|A + A| = 19 < 20 = 4 |A| - d_L(A) - d_R(A)`,
refuting the hypothetical endpoint-discrepancy lower bound. -/
theorem volume_real_edgeDiscrepancyCounterexample_add_self_lt :
    volume.real (edgeDiscrepancyCounterexample + edgeDiscrepancyCounterexample) <
      4 * volume.real edgeDiscrepancyCounterexample -
        leftDiscrepancy edgeDiscrepancyCounterexample -
        rightDiscrepancy edgeDiscrepancyCounterexample := by
  rw [volume_real_edgeDiscrepancyCounterexample_add_self,
    volume_real_edgeDiscrepancyCounterexample,
    leftDiscrepancy_edgeDiscrepancyCounterexample,
    rightDiscrepancy_edgeDiscrepancyCounterexample]
  norm_num

/-- The component intervals `I₁ = [0, 1]`, `I₂ = [4, 6]`, `I₃ = [8, 11]` of
`edgeDiscrepancyCounterexample` satisfy the interval-sum convexity inclusion
`I₁ + I₃ ⊆ I₂ + I₂` (`[8, 12] ⊆ [8, 12]`). -/
theorem edgeDiscrepancyCounterexample_interval_convexity :
    (Icc (0 : ℝ) 1 + Icc (8 : ℝ) 11) ⊆ (Icc (4 : ℝ) 6 + Icc (4 : ℝ) 6) := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  refine ⟨(x + y) / 2, ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩,
    (x + y) / 2, ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩, by ring⟩

/-- The component intervals `I₂ = [4, 6]` and `I₃ = [8, 11]` of
`edgeDiscrepancyCounterexample` violate the first condition `b₂ + b₃ ≤ 2 a₃`. -/
theorem edgeDiscrepancyCounterexample_not_first_cond : ¬ ((6 : ℝ) + 11 ≤ 2 * 8) := by
  norm_num

/-! ### 5. Discrete sharpness family for Corollary 1.6 -/

/-- The discrete block set `{0, 2k, ..., 2(n - 1)k} + {0, 1, ..., k - 1} ⊆ ℤ`. -/
def discreteBlockSet (k n : ℕ) : Finset ℤ :=
  (Finset.range n).image (fun j : ℕ ↦ (2 * (j : ℤ)) * (k : ℤ)) +
    Finset.image (Nat.cast : ℕ → ℤ) (Finset.range k)

/-- Definitional expansion of `discreteBlockSet`. -/
lemma discreteBlockSet_def (k n : ℕ) :
    discreteBlockSet k n =
      (Finset.range n).image (fun j : ℕ ↦ (2 * (j : ℤ)) * (k : ℤ)) +
        Finset.image (Nat.cast : ℕ → ℤ) (Finset.range k) := by
  rfl

private lemma mem_discreteBlockSet_iff {k n : ℕ} {x : ℤ} :
    x ∈ discreteBlockSet k n ↔
      ∃ j < n, ∃ r < k, 2 * (j : ℤ) * (k : ℤ) + (r : ℤ) = x := by
  simp only [discreteBlockSet_def, Finset.mem_add, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, _, ⟨r, hr, rfl⟩, h⟩ ↦ ⟨j, hj, r, hr, h⟩,
    fun ⟨j, hj, r, hr, h⟩ ↦ ⟨_, ⟨j, hj, rfl⟩, _, ⟨r, hr, rfl⟩, h⟩⟩

/-- `discreteBlockSet k n` is disjoint from its translate `discreteBlockSet k n - k`. -/
theorem disjoint_discreteBlockSet (k n : ℕ) :
    Disjoint (discreteBlockSet k n) ((discreteBlockSet k n).image (· - (k : ℤ))) := by
  rw [Finset.disjoint_left]
  rintro x hx1 hx2
  rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
  rcases mem_discreteBlockSet_iff.mp hx1 with ⟨j₁, _, r₁, hr₁, h1⟩
  rcases mem_discreteBlockSet_iff.mp hy with ⟨j₂, _, r₂, hr₂, h2⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have : (j₁ : ℤ) + 1 ≤ (j₂ : ℤ) := by omega
    nlinarith
  · omega
  · have : (j₂ : ℤ) + 1 ≤ (j₁ : ℤ) := by omega
    nlinarith

/-- `discreteBlockSet k n` has cardinality `n * k`. -/
theorem card_discreteBlockSet (k n : ℕ) :
    (discreteBlockSet k n).card = n * k := by
  let f : ℕ × ℕ → ℤ := fun p ↦ 2 * (p.1 : ℤ) * (k : ℤ) + (p.2 : ℤ)
  have himg : discreteBlockSet k n = (Finset.range n ×ˢ Finset.range k).image f := by
    ext x
    simp only [mem_discreteBlockSet_iff, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, f]
    exact ⟨fun ⟨j, hj, r, hr, h⟩ ↦ ⟨(j, r), ⟨hj, hr⟩, h⟩,
      fun ⟨⟨j, r⟩, ⟨hj, hr⟩, h⟩ ↦ ⟨j, hj, r, hr, h⟩⟩
  have hinj : Set.InjOn f ↑(Finset.range n ×ˢ Finset.range k) := by
    rintro ⟨j₁, r₁⟩ h₁ ⟨j₂, r₂⟩ h₂ heq
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at h₁ h₂
    dsimp only [f] at heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have : (j₁ : ℤ) + 1 ≤ (j₂ : ℤ) := by omega
      nlinarith
    · simp [show r₁ = r₂ by omega]
    · have : (j₂ : ℤ) + 1 ≤ (j₁ : ℤ) := by omega
      nlinarith
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_range, Finset.card_range]

/-- For `1 ≤ k` and `1 ≤ n`, `discreteBlockSet k n + discreteBlockSet k n + {0, 1}` equals
`Finset.Icc 0 (4 * (n - 1) * k + 2 * k - 1)`. -/
theorem discreteBlockSet_add_self_add_zero_one {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    discreteBlockSet k n + discreteBlockSet k n + ({0, 1} : Finset ℤ) =
      Finset.Icc (0 : ℤ) (4 * ((n : ℤ) - 1) * (k : ℤ) + 2 * (k : ℤ) - 1) := by
  ext z
  simp only [Finset.mem_add, mem_discreteBlockSet_iff, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Icc]
  constructor
  · rintro ⟨_, ⟨_, ⟨j₁, hj₁, r₁, hr₁, rfl⟩, _, ⟨j₂, hj₂, r₂, hr₂, rfl⟩, rfl⟩, c, hc, rfl⟩
    have : (j₁ : ℤ) ≤ (n : ℤ) - 1 := by omega
    have : (j₂ : ℤ) ≤ (n : ℤ) - 1 := by omega
    rcases hc with rfl | rfl <;> exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hz0, hzM⟩
    let m : ℤ := z / (2 * (k : ℤ))
    let rem : ℤ := z % (2 * (k : ℤ))
    have hm0 : 0 ≤ m := Int.ediv_nonneg hz0 (by omega)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg z (by omega)
    have hrem_lt : rem < 2 * (k : ℤ) := Int.emod_lt_of_pos z (by omega)
    have hdiv : 2 * (k : ℤ) * m + rem = z := Int.mul_ediv_add_emod z (2 * (k : ℤ))
    have hm_le : m ≤ 2 * (n : ℤ) - 2 := by
      by_contra hlt
      exact absurd (by nlinarith : 4 * ((n : ℤ) - 1) * (k : ℤ) + 2 * (k : ℤ) ≤ z) (by omega)
    let j₁ : ℕ := min m.toNat (n - 1)
    have hj_sum : (j₁ : ℤ) + ((m.toNat - j₁ : ℕ) : ℤ) = m := by omega
    have hrem_eq : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem0
    rcases eq_or_ne rem.toNat (2 * k - 1) with htop | hlt
    · refine ⟨_, ⟨_, ⟨j₁, by omega, k - 1, by omega, rfl⟩,
        _, ⟨m.toNat - j₁, by omega, k - 1, by omega, rfl⟩, rfl⟩, 1, Or.inr rfl, ?_⟩
      have hkc : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hrem_top : rem = 2 * (k : ℤ) - 1 := by omega
      nlinarith
    · let r₁ : ℕ := min rem.toNat (k - 1)
      refine ⟨_, ⟨_, ⟨j₁, by omega, r₁, by omega, rfl⟩,
        _, ⟨m.toNat - j₁, by omega, rem.toNat - r₁, by omega, rfl⟩, rfl⟩, 0, Or.inl rfl, ?_⟩
      have hr_sum : (r₁ : ℤ) + ((rem.toNat - r₁ : ℕ) : ℤ) = rem := by omega
      nlinarith

/-- For `1 ≤ k` and `1 ≤ n`, `discreteBlockSet k n` achieves exact equality
`|A + A + {0, 1}| = 4 |A| - 2k` in Corollary 1.6. -/
theorem card_discreteBlockSet_add_self_add_zero_one {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((discreteBlockSet k n + discreteBlockSet k n + ({0, 1} : Finset ℤ)).card : ℤ) =
      4 * ((discreteBlockSet k n).card : ℤ) - 2 * (k : ℤ) := by
  rw [discreteBlockSet_add_self_add_zero_one hk hn, card_discreteBlockSet, Int.card_Icc,
    show 4 * ((n : ℤ) - 1) * (k : ℤ) + 2 * (k : ℤ) - 1 + 1 - 0 =
      4 * ((n : ℤ) - 1) * (k : ℤ) + 2 * (k : ℤ) by ring,
    Int.toNat_of_nonneg (by nlinarith)]
  push_cast; ring

end Papers.arxiv_2607_06073
