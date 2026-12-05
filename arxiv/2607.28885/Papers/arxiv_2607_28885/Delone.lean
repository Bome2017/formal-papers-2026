module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.JohnMacbeath
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Macbeath-Based Delone Sets and One-Dimensional Size Counterexample

This module formalizes Section 3.2 of Abdelkader and Mount,
*"Convex Approximation and the Hilbert Geometry"* (`arXiv:2607.28885`):
- `IsPackingEllipsoidSet` and `IsMaximalDeloneSet`: maximal subsets `X_ε ⊆ K_ε` with pairwise
  disjoint packing ellipsoids `E''(x) = E^{λ_p}(x)`.
- Finiteness, the baseline `O(1/ε^d)` packing cardinality bound, and existence of maximal
  Delone sets (`exists_maximalDeloneSet`).
- Lemma 3.2 (`packing_covering`, `packing-covering.lem`): the `E''` ellipsoids form a packing,
  the `E'` ellipsoids form a covering of `K_ε` (in fact `∀ y ∈ K_ε, ∃ x ∈ X_ε, E''(y) ⊆ E'(x)`),
  and `⋃_{x ∈ X_ε} E'(x) ⊆ K`.
- `size_bound_false_dim_one`: a concrete disproof showing that the `O(1/ε^{(d-1)/2})` size bound
  of Theorem 3.1 (`size-bound.thm`) fails in dimension `d = 1` (for `K = [-1/2, 1/2]`,
  `|X_ε| = Ω(log (1/ε)) → ∞` whereas `1/ε^{(1-1)/2} = 1`), necessitating the sharp repair `d ≥ 2`.

## Main definitions

* `Papers.arxiv_2607_28885.IsPackingEllipsoidSet`
* `Papers.arxiv_2607_28885.IsMaximalDeloneSet`

## Main results

* `Papers.arxiv_2607_28885.IsPackingEllipsoidSet.finite`
* `Papers.arxiv_2607_28885.exists_maximalDeloneSet`
* `Papers.arxiv_2607_28885.packing_covering`
* `Papers.arxiv_2607_28885.size_bound_false_dim_one`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology MeasureTheory
open scoped Pointwise ENNReal

/-! ### Packing Ellipsoid Sets and Maximal Delone Sets -/

/-- A subset `X ⊆ K_ε` whose packing Macbeath ellipsoids `E''(x)` are pairwise disjoint. -/
structure IsPackingEllipsoidSet {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (γ ε : ℝ) (X : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  subset_erosion : X ⊆ erosion γ ε K
  pairwiseDisjoint : X.PairwiseDisjoint (macbeathPackingEllipsoid K)

/-- A maximal packing set `X_ε ⊆ K_ε` of pairwise disjoint `E''(x)` ellipsoids (Section 3.2). -/
structure IsMaximalDeloneSet {d : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (γ ε : ℝ) (X : Set (EuclideanSpace ℝ (Fin d))) : Prop extends
    IsPackingEllipsoidSet K γ ε X where
  maximal : ∀ y ∈ erosion γ ε K,
    ∃ x ∈ X, (macbeathPackingEllipsoid K y ∩ macbeathPackingEllipsoid K x).Nonempty

/-- Equivalence between `IsMaximalDeloneSet` and subset-maximality among packing sets. -/
theorem isMaximalDeloneSet_iff_maximal {d : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))}
    {γ ε : ℝ} (hK : IsCanonicalForm γ K) (hε0 : 0 < ε) (hε : 2 * ε ≤ γ)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsPackingEllipsoidSet K γ ε X) :
    IsMaximalDeloneSet K γ ε X ↔
      ∀ Y : Set (EuclideanSpace ℝ (Fin d)),
        IsPackingEllipsoidSet K γ ε Y → X ⊆ Y → Y = X := by
  constructor
  · intro hmax Y hY hXY
    refine Set.Subset.antisymm (fun y hy => ?_) hXY
    by_contra hyX
    obtain ⟨x, hx, hinter⟩ := hmax.maximal y (hY.subset_erosion hy)
    have hdisj := hY.pairwiseDisjoint hy (hXY hx) (fun h => hyX (h ▸ hx))
    exact hinter.ne_empty (Set.disjoint_iff_inter_eq_empty.1 hdisj)
  · intro hsub
    refine ⟨hX, fun y hy => ?_⟩
    by_contra hno
    push Not at hno
    have hdisj : ∀ x ∈ X, Disjoint (macbeathPackingEllipsoid K y) (macbeathPackingEllipsoid K x) :=
      fun x hx => Set.disjoint_iff_inter_eq_empty.2 (hno x hx)
    have hY : IsPackingEllipsoidSet K γ ε (insert y X) := by
      refine ⟨Set.insert_subset hy hX.subset_erosion, ?_⟩
      intro a ha b hb hab
      rcases Set.mem_insert_iff.1 ha with rfl | haX <;>
        rcases Set.mem_insert_iff.1 hb with rfl | hbX
      · exact absurd rfl hab
      · exact hdisj b hbX
      · exact (hdisj a haX).symm
      · exact hX.pairwiseDisjoint haX hbX hab
    have heq := hsub (insert y X) hY (Set.subset_insert y X)
    have hyX : y ∈ X := heq ▸ Set.mem_insert y X
    have hne : (macbeathPackingEllipsoid K y ∩ macbeathPackingEllipsoid K y).Nonempty := by
      have hyK : y ∈ (K : Set _) := erosion_subset hK.zero_mem hK.γ_pos hε0.le hε hy
      exact ⟨y, center_mem_macbeathEllipsoid hyK _, center_mem_macbeathEllipsoid hyK _⟩
    exact hne.ne_empty (hno y hyX)

/-! ### Baseline `O(1/ε^d)` Packing Bound, Finiteness, and Existence -/

/-- For every `x ∈ K_ε`, the Euclidean ball `B(x, λ_p ε / √d)` lies inside `E''(x)`. -/
theorem closedBall_subset_packingEllipsoid {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ erosion γ ε K) :
    Metric.closedBall x (lambdaP d * ε / Real.sqrt d) ⊆ macbeathPackingEllipsoid K x := by
  have hx_int : x ∈ interior (K : Set _) :=
    erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε hx
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hlp_pos : 0 < lambdaP d := lambdaP_pos hd
  have hballK : Metric.closedBall x ε ⊆ (K : Set _) :=
    closedBall_subset_of_mem_erosion hK hε0 hε.le hx
  have hballM : Metric.closedBall x (lambdaP d * ε / Real.sqrt d) ⊆
      macbeathRegion K (lambdaP d / Real.sqrt d) x := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [mem_macbeathRegion_of_pos (div_pos hlp_pos hsd_pos)]
    have hnorm : ‖(lambdaP d / Real.sqrt d)⁻¹ • (y - x)‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (div_pos hlp_pos hsd_pos).le)]
      have heq : (lambdaP d / Real.sqrt d)⁻¹ * (lambdaP d * ε / Real.sqrt d) = ε := by
        field_simp [hlp_pos.ne', hsd_pos.ne']
      calc (lambdaP d / Real.sqrt d)⁻¹ * ‖y - x‖
          ≤ (lambdaP d / Real.sqrt d)⁻¹ * (lambdaP d * ε / Real.sqrt d) := by gcongr
        _ = ε := heq
    constructor
    · apply hballK
      simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
    · apply hballK
      simpa [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hnorm
  have hME := macbeathRegion_subset_macbeathEllipsoid_sqrt (lambdaP d / Real.sqrt d) hx_int
  rw [div_mul_cancel₀ _ hsd_pos.ne'] at hME
  exact hballM.trans hME

/-- Baseline `O(1/ε^d)` packing cardinality bound for any finite subset of a packing set
(Section 3.3, paragraph 1). -/
theorem finset_card_le_of_isPackingEllipsoidSet {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsPackingEllipsoidSet K γ ε X) {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hFX : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ X) :
    (F.card : ℝ) ≤ (4 * (d : ℝ) / ε) ^ d := by
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hlp_pos : 0 < lambdaP d := lambdaP_pos hd
  set r : ℝ := lambdaP d * ε / Real.sqrt d
  have hr_pos : 0 < r := div_pos (mul_pos hlp_pos hε0) hsd_pos
  have hr_eq : r = ε / (8 * (d : ℝ)) := by
    dsimp [r]
    rw [mul_div_right_comm, lambdaP_div_sqrt]
    ring
  have hball_vol (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) (hs : 0 ≤ s) :
      volume (Metric.closedBall c s) =
        ENNReal.ofReal (s ^ d) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have htrans : Metric.closedBall c s = (fun v => c + v) '' (s • Metric.closedBall 0 1) := by
      ext y
      constructor
      · intro hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have hyc : y = c := by
            rw [← sub_eq_zero, ← norm_le_zero_iff]; exact hy
          exact ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩, by simp [hyc]⟩
        · refine ⟨y - c, ⟨s⁻¹ • (y - c), ?_,
            by dsimp only; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩, by abel_nf⟩
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le)]
          exact (inv_mul_le_one₀ hs_pos).2 hy
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs]
        calc s * ‖u‖ ≤ s * 1 := by gcongr
          _ = s := mul_one s
    have hvol_add : ∀ t : Set (EuclideanSpace ℝ (Fin d)),
        volume ((fun v => c + v) '' t) = volume t := fun t => by
      have hpre : (fun v => c + v) '' t = (fun v => -c + v) ⁻¹' t := by
        ext y
        constructor
        · rintro ⟨v, hv, rfl⟩; simpa using hv
        · intro hy; exact ⟨-c + y, hy, by abel_nf⟩
      rw [hpre, MeasureTheory.measure_preimage_add]
    rw [htrans, hvol_add, Measure.addHaar_smul_of_nonneg volume hs,
      finrank_euclideanSpace_fin]
  have hdisj : (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (macbeathPackingEllipsoid K) :=
    hX.pairwiseDisjoint.subset hFX
  have hmeas : ∀ x ∈ F, MeasurableSet (macbeathPackingEllipsoid K x) := fun x _ =>
    (isCompact_macbeathEllipsoid K (lambdaP d) x).measurableSet
  have hsub_union : (⋃ x ∈ F, macbeathPackingEllipsoid K x) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    refine Set.iUnion₂_subset fun x hx => ?_
    have hxK : x ∈ (K : Set _) :=
      erosion_subset hK.zero_mem hK.γ_pos hε0.le hε.le (hX.subset_erosion (hFX hx))
    exact ((macbeathEllipsoid_subset_macbeathRegion (lambdaP d) x).trans
      (macbeathRegion_subset hlp_pos.le (lambdaP_lt_one hd).le hxK)).trans hK.subset_closedBall
  have hsum_le : ∑ x ∈ F, volume (macbeathPackingEllipsoid K x) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono hsub_union
  have hlow : ∑ x ∈ F, volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) ≤
      ∑ x ∈ F, volume (macbeathPackingEllipsoid K x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 : volume (Metric.closedBall x r) ≤ volume (macbeathPackingEllipsoid K x) :=
      measure_mono (closedBall_subset_packingEllipsoid hd hK hε0 hε
        (hX.subset_erosion (hFX hx)))
    rwa [hball_vol x r hr_pos.le, ← hball_vol 0 r hr_pos.le] at h1
  have hcomb := hlow.trans hsum_le
  rw [Finset.sum_const, nsmul_eq_mul, hball_vol 0 r hr_pos.le, hball_vol 0 (1 / 2) (by norm_num),
    ← mul_assoc] at hcomb
  have hball_pos : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ 0 :=
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
  have hball_top : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hof : (F.card : ℝ≥0∞) * ENNReal.ofReal (r ^ d) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ d) :=
    (ENNReal.mul_le_mul_iff_left hball_pos hball_top).1 hcomb
  have hreal : (F.card : ℝ) * r ^ d ≤ (1 / 2 : ℝ) ^ d := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hof
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hof
  have hdiv : (F.card : ℝ) ≤ (1 / 2 : ℝ) ^ d / r ^ d :=
    (le_div_iff₀ (pow_pos hr_pos d)).2 hreal
  rw [← div_pow, hr_eq] at hdiv
  have heq : (1 / 2 : ℝ) / (ε / (8 * (d : ℝ))) = 4 * (d : ℝ) / ε := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp [hε0.ne', hd_ne]; ring
  rwa [heq] at hdiv

/-- Every packing set `X ⊆ K_ε` is finite. -/
theorem IsPackingEllipsoidSet.finite {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsPackingEllipsoidSet K γ ε X) : X.Finite := by
  classical
  by_contra hinf
  set N : ℕ := Nat.floor ((4 * (d : ℝ) / ε) ^ d) + 1
  obtain ⟨F, hFX, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf N)
  have hle := finset_card_le_of_isPackingEllipsoidSet hd hK hε0 hε hX hFX
  rw [hFcard] at hle
  have hlt : (4 * (d : ℝ) / ε) ^ d < (N : ℝ) := by
    dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  linarith

/-- Existence of a finite maximal Delone set `X_ε ⊆ K_ε` (obtained by choosing a finite packing
set of maximum cardinality). -/
theorem exists_maximalDeloneSet {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaximalDeloneSet K γ ε (X : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set B : ℕ := Nat.floor ((4 * (d : ℝ) / ε) ^ d)
  let P : ℕ → Prop := fun n =>
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.card = n ∧ IsPackingEllipsoidSet K γ ε (X : Set (EuclideanSpace ℝ (Fin d)))
  have hP0 : P 0 := ⟨∅, rfl, ⟨by simp, by simp⟩⟩
  have hPbdd : ∀ n, P n → n ≤ B := by
    rintro n ⟨X, rfl, hX⟩
    have hle := finset_card_le_of_isPackingEllipsoidSet hd hK hε0 hε hX Subset.rfl
    exact Nat.le_floor hle
  -- Pick the largest `n ≤ B` satisfying `P n`
  have hex_max : ∃ n, P n ∧ ∀ m, P m → m ≤ n := by
    let S : Finset ℕ := (Finset.range (B + 1)).filter P
    have hSne : S.Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ B), hP0⟩⟩
    obtain ⟨n, hnS, hnmax⟩ := S.exists_max_image id hSne
    refine ⟨n, (Finset.mem_filter.1 hnS).2, fun m hm => ?_⟩
    exact hnmax m (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hPbdd m hm)), hm⟩)
  obtain ⟨n, ⟨X, hXcard, hXpack⟩, hnmax⟩ := hex_max
  refine ⟨X, ?_⟩
  rw [isMaximalDeloneSet_iff_maximal hK hε0 hε.le hXpack]
  intro Y hY hXY
  have hYfin : Y.Finite := hY.finite hd hK hε0 hε
  let FY : Finset (EuclideanSpace ℝ (Fin d)) := hYfin.toFinset
  have hFY_coe : (FY : Set (EuclideanSpace ℝ (Fin d))) = Y := hYfin.coe_toFinset
  have hXsubFY : X ⊆ FY := by
    intro x hx; rw [← Finset.mem_coe, hFY_coe]; exact hXY hx
  have hFYle : FY.card ≤ X.card := by
    rw [hXcard]
    exact hnmax FY.card ⟨FY, rfl, by rwa [hFY_coe]⟩
  have hFYeq : FY = X := (Finset.eq_of_subset_of_card_le hXsubFY hFYle).symm
  rw [← hFY_coe, hFYeq]

/-! ### Lemma 3.2: Packing and Covering Properties of Delone Sets -/

/-- **Lemma 3.2 (`packing-covering.lem`, Macbeath-Based Delone Set)**:
For a `γ`-canonical convex body `K ⊆ ℝᵈ` (`d ≥ 1`) and `0 < ε < γ/2`, any maximal Delone set
`X_ε ⊆ K_ε` satisfies:
1. The packing ellipsoids `{ E''(x) | x ∈ X_ε }` are pairwise disjoint,
2. For every `y ∈ K_ε`, there exists `x ∈ X_ε` such that `E''(y) ⊆ E'(x)` (stronger covering
   property also used in Lemma 4.2),
3. The covering ellipsoids `{ E'(x) | x ∈ X_ε }` cover `K_ε`, and
4. `⋃_{x ∈ X_ε} E'(x) ⊆ K`. -/
theorem packing_covering {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsMaximalDeloneSet K γ ε X) :
    X.PairwiseDisjoint (macbeathPackingEllipsoid K) ∧
      (∀ y ∈ erosion γ ε K, ∃ x ∈ X,
        macbeathPackingEllipsoid K y ⊆ macbeathCoveringEllipsoid K x) ∧
      erosion γ ε K ⊆ ⋃ x ∈ X, macbeathCoveringEllipsoid K x ∧
      (⋃ x ∈ X, macbeathCoveringEllipsoid K x) ⊆ (K : Set _) := by
  have hlp_pos : 0 < lambdaP d := lambdaP_pos hd
  have hlp_lt5 : lambdaP d < 1 / 5 := lambdaP_lt_one_fifth hd
  have hlp_lt1 : lambdaP d < 1 := lambdaP_lt_one hd
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hstrong : ∀ y ∈ erosion γ ε K, ∃ x ∈ X,
      macbeathPackingEllipsoid K y ⊆ macbeathCoveringEllipsoid K x := by
    intro y hy
    obtain ⟨x, hx, hinter⟩ := hX.maximal y hy
    have hx_int : x ∈ interior (K : Set _) :=
      erosion_subset_interior hK.zero_mem_interior hK.γ_pos hε0 hε (hX.subset_erosion hx)
    have hinter' : (macbeathEllipsoid K (lambdaP d) x ∩
        macbeathEllipsoid K (lambdaP d) y).Nonempty := by
      rwa [Set.inter_comm] at hinter
    have hexp := expansion_containment_ellipsoid hlp_pos hlp_lt1 hx_int hinter'
      (α := 1) zero_le_one
    simp only [one_mul] at hexp
    set β : ℝ := ((2 + (1 + lambdaP d)) / (1 - lambdaP d)) * Real.sqrt d
    have hβlp_lt : β * lambdaP d < lambdaC := by
      have h1mlp : 0 < 1 - lambdaP d := sub_pos.2 hlp_lt1
      have hprod : Real.sqrt d * lambdaP d = 1 / 8 := sqrt_mul_lambdaP hd
      calc β * lambdaP d
          = ((3 + lambdaP d) / (1 - lambdaP d)) * (Real.sqrt d * lambdaP d) := by
              dsimp [β]; ring
        _ = (3 + lambdaP d) / (8 * (1 - lambdaP d)) := by
              rw [hprod]; field_simp [h1mlp.ne']
        _ < (3 + 1 / 5) / (8 * (4 / 5)) := by
              have hnum : 3 + lambdaP d < 3 + 1 / 5 := by linarith
              have hden : 8 * (4 / 5 : ℝ) < 8 * (1 - lambdaP d) := by linarith
              calc (3 + lambdaP d) / (8 * (1 - lambdaP d))
                  < (3 + 1 / 5) / (8 * (1 - lambdaP d)) :=
                    div_lt_div_of_pos_right hnum (by linarith)
                _ < (3 + 1 / 5) / (8 * (4 / 5)) :=
                    div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
        _ = lambdaC := by norm_num
    have hβlp_nn : 0 ≤ β * lambdaP d := by
      have : 0 < 1 - lambdaP d := sub_pos.2 hlp_lt1
      positivity
    refine ⟨x, hx, hexp.trans (macbeathEllipsoid_mono hβlp_nn hβlp_lt.le (interior_subset hx_int))⟩
  refine ⟨hX.pairwiseDisjoint, hstrong, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hsub⟩ := hstrong y hy
    have hyK : y ∈ (K : Set _) := erosion_subset hK.zero_mem hK.γ_pos hε0.le hε.le hy
    exact Set.mem_biUnion hx (hsub (center_mem_macbeathEllipsoid hyK _))
  · refine Set.iUnion₂_subset fun x hx => ?_
    have hxK : x ∈ (K : Set _) :=
      erosion_subset hK.zero_mem hK.γ_pos hε0.le hε.le (hX.subset_erosion hx)
    exact (macbeathEllipsoid_subset_macbeathRegion lambdaC x).trans
      (macbeathRegion_subset (by norm_num) (by norm_num) hxK)

/-! ### Dimension `d = 1` Counterexample to `|X_ε| = O(1 / ε^{(d-1)/2})` -/

/-- The `1`-canonical unit interval `[-1/2, 1/2]` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def unitIntervalBody1D : ConvexBody (EuclideanSpace ℝ (Fin 1)) where
  carrier := Metric.closedBall 0 (1 / 2)
  convex' := convex_closedBall 0 (1 / 2)
  isCompact' := isCompact_closedBall 0 (1 / 2)
  nonempty' := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩

theorem unitIntervalBody1D_isCanonicalForm : IsCanonicalForm 1 unitIntervalBody1D where
  γ_pos := zero_lt_one
  γ_le_one := le_rfl
  closedBall_subset := Subset.rfl
  subset_closedBall := Subset.rfl

/-- **Counterexample to Theorem 3.1 (`size-bound.thm`) and Lemma 4.4 (`apm-space-bound.lem`) at
`d = 1`**: for the `1`-canonical body `K = [-1/2, 1/2] ⊂ ℝ¹`, for every constant `C : ℝ` there
exist `ε ∈ (0, 1/4)` and a finite maximal Delone set `X_ε` over `K_ε` whose cardinality strictly
exceeds `C * (1 / ε) ^ ((1 - 1 : ℝ) / 2) = C`. Thus `d ≥ 2` is necessary for the `O(1/ε^{(d-1)/2})`
size bound. -/
theorem size_bound_false_dim_one :
    ∀ C : ℝ, ∃ ε : ℝ, 0 < ε ∧ 2 * ε < 1 ∧
      ∃ X : Finset (EuclideanSpace ℝ (Fin 1)),
        IsMaximalDeloneSet unitIntervalBody1D 1 ε (X : Set (EuclideanSpace ℝ (Fin 1))) ∧
        C * (1 / ε) ^ (((1 : ℕ) - 1 : ℝ) / 2) < (X.card : ℝ) := by
  intro C
  set m : ℕ := Nat.floor (max C 0) + 1
  set ε : ℝ := 1 / ((10 : ℝ) ^ m + 2)
  have h10m_pos : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε_lt : 2 * ε < 1 := by
    dsimp [ε]
    have h10m_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [mul_one_div, div_lt_one (by linarith)]
    linarith
  obtain ⟨X, hX⟩ := exists_maximalDeloneSet (d := 1) le_rfl unitIntervalBody1D_isCanonicalForm
    hε0 hε_lt
  refine ⟨ε, hε0, hε_lt, X, hX, ?_⟩
  have hexp0 : (((1 : ℕ) - 1 : ℝ) / 2) = 0 := by norm_num
  rw [hexp0, Real.rpow_zero, mul_one]
  -- Construct `m` points `p k` in `K_ε` at pairwise Hilbert distance `≥ (1/2) ln 10 > ln 3`.
  let coord : Fin m → ℝ :=
    fun k => (1 / 2 : ℝ) * (((10 : ℝ) ^ (k : ℕ) - 1) / ((10 : ℝ) ^ (k : ℕ) + 1))
  let pts : Fin m → EuclideanSpace ℝ (Fin 1) := fun k => WithLp.toLp 2 (fun _ => coord k)
  have hcoord_nn : ∀ k : Fin m, 0 ≤ coord k := fun k => by
    dsimp [coord]
    have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ (k : ℕ) := one_le_pow₀ (by norm_num)
    positivity
  have hcoord_lt : ∀ k : Fin m, coord k ≤ 1 / 2 - ε := fun k => by
    dsimp [coord, ε]
    have hk_le : (10 : ℝ) ^ (k : ℕ) ≤ (10 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt k.2)
    have hpos1 : (0 : ℝ) < (10 : ℝ) ^ (k : ℕ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (10 : ℝ) ^ m + 2 := by positivity
    have hdiff : (1 / 2 : ℝ) - (1 / 2) * (((10 : ℝ) ^ (k : ℕ) - 1) / ((10 : ℝ) ^ (k : ℕ) + 1)) =
        1 / ((10 : ℝ) ^ (k : ℕ) + 1) := by field_simp [hpos1.ne']; ring
    have hle : 1 / ((10 : ℝ) ^ m + 2) ≤ 1 / ((10 : ℝ) ^ (k : ℕ) + 1) :=
      one_div_le_one_div_of_le hpos1 (by linarith)
    linarith
  have hpts_erosion : ∀ k : Fin m, pts k ∈ erosion 1 ε unitIntervalBody1D := fun k => by
    have h1m : 0 < 1 - 2 * ε / 1 := by linarith
    refine mem_erosion_iff.2 ⟨(1 - 2 * ε / 1)⁻¹ • pts k, ?_,
      by rw [smul_smul, mul_inv_cancel₀ h1m.ne', one_smul]⟩
    change (1 - 2 * ε / 1)⁻¹ • pts k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 h1m.le)]
    have hnorm : ‖pts k‖ = coord k := by
      rw [EuclideanSpace.norm_eq]
      simp [pts, Real.sqrt_sq (hcoord_nn k)]
    rw [hnorm, inv_mul_le_iff₀ h1m]
    linarith [hcoord_lt k]
  -- Compute exact Hilbert distance `d_K(pts j, pts k) > ln 3` for `j < k`
  have hpts_int : ∀ k : Fin m, pts k ∈ interior (unitIntervalBody1D : Set _) := fun k =>
    erosion_subset_interior unitIntervalBody1D_isCanonicalForm.zero_mem_interior zero_lt_one
      hε0 hε_lt (hpts_erosion k)
  have hhilb_gt : ∀ j k : Fin m, j < k →
      Real.log 3 < hilbertDist unitIntervalBody1D (pts j) (pts k) := by
    intro j k hjk
    have hj_lt_k : coord j < coord k := by
      dsimp [coord]
      have hpow : (10 : ℝ) ^ (j : ℕ) < (10 : ℝ) ^ (k : ℕ) :=
        pow_lt_pow_right₀ (by norm_num) hjk
      have h1 : (0 : ℝ) < (10 : ℝ) ^ (j : ℕ) + 1 := by positivity
      have h2 : (0 : ℝ) < (10 : ℝ) ^ (k : ℕ) + 1 := by positivity
      have hdiv : ((10 : ℝ) ^ (j : ℕ) - 1) / ((10 : ℝ) ^ (j : ℕ) + 1) <
          ((10 : ℝ) ^ (k : ℕ) - 1) / ((10 : ℝ) ^ (k : ℕ) + 1) := by
        rw [div_lt_div_iff₀ h1 h2]; nlinarith
      linarith
    have hne : pts j ≠ pts k := by
      intro heq
      have h0 : (pts j) 0 = (pts k) 0 := congrArg (fun v => v 0) heq
      simp [pts] at h0
      linarith
    have hdiff_pos : 0 < coord k - coord j := sub_pos.2 hj_lt_k
    have hcoord_le_half (i : Fin m) : coord i < 1 / 2 := by linarith [hcoord_lt i]
    -- Compute `rayExit` in both directions along the 1D interval `[-1/2, 1/2]`
    have htp_eq : rayExit unitIntervalBody1D (pts j) (pts k - pts j) =
        (1 / 2 - coord j) / (coord k - coord j) := by
      have hv : pts k - pts j ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      apply le_antisymm
      · refine (rayExit_le_iff (interior_subset (hpts_int j)) hv).2 fun t ht hmem => ?_
        have hmem' : ‖pts j + t • (pts k - pts j)‖ ≤ 1 / 2 := by
          simpa [unitIntervalBody1D, Metric.mem_closedBall, dist_zero_right] using hmem
        have hval : (pts j + t • (pts k - pts j)) 0 = coord j + t * (coord k - coord j) := by
          simp [pts]
        have habs : |coord j + t * (coord k - coord j)| ≤ 1 / 2 := by
          have hle := PiLp.norm_apply_le (pts j + t • (pts k - pts j)) 0
          rw [hval, Real.norm_eq_abs] at hle
          exact hle.trans hmem'
        have hupper : coord j + t * (coord k - coord j) ≤ 1 / 2 := (abs_le.1 habs).2
        exact (le_div_iff₀ hdiff_pos).2 (by linarith)
      · refine (add_smul_mem_iff_le_rayExit (interior_subset (hpts_int j)) hv
          (div_nonneg (by linarith [hcoord_le_half j]) hdiff_pos.le)).1 ?_
        change pts j + ((1 / 2 - coord j) / (coord k - coord j)) • (pts k - pts j) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pts, Real.norm_eq_abs, sq_abs]
        rw [div_mul_cancel₀ _ hdiff_pos.ne', add_sub_cancel, Real.sqrt_sq (by norm_num)]
    have htm_eq : rayExit unitIntervalBody1D (pts j) (pts j - pts k) =
        (1 / 2 + coord j) / (coord k - coord j) := by
      have hv : pts j - pts k ≠ 0 := sub_ne_zero.2 hne
      apply le_antisymm
      · refine (rayExit_le_iff (interior_subset (hpts_int j)) hv).2 fun t ht hmem => ?_
        have hmem' : ‖pts j + t • (pts j - pts k)‖ ≤ 1 / 2 := by
          simpa [unitIntervalBody1D, Metric.mem_closedBall, dist_zero_right] using hmem
        have hval : (pts j + t • (pts j - pts k)) 0 = coord j - t * (coord k - coord j) := by
          simp [pts]; ring
        have habs : |coord j - t * (coord k - coord j)| ≤ 1 / 2 := by
          have hle := PiLp.norm_apply_le (pts j + t • (pts j - pts k)) 0
          rw [hval, Real.norm_eq_abs] at hle
          exact hle.trans hmem'
        have hlower : -(1 / 2) ≤ coord j - t * (coord k - coord j) := (abs_le.1 habs).1
        exact (le_div_iff₀ hdiff_pos).2 (by linarith)
      · refine (add_smul_mem_iff_le_rayExit (interior_subset (hpts_int j)) hv
          (div_nonneg (by linarith [hcoord_nn j]) hdiff_pos.le)).1 ?_
        change pts j + ((1 / 2 + coord j) / (coord k - coord j)) • (pts j - pts k) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pts, Real.norm_eq_abs, sq_abs]
        have hval : coord j + (1 / 2 + coord j) / (coord k - coord j) * (coord j - coord k) =
            -(1 / 2) := by
          have : coord j - coord k = -(coord k - coord j) := by ring
          rw [this, mul_neg, div_mul_cancel₀ _ hdiff_pos.ne']
          ring
        rw [hval, neg_sq, Real.sqrt_sq (by norm_num)]
    rw [hilbertDist_eq_half_log_funk (hpts_int j) (hpts_int k) hne, htp_eq, htm_eq]
    have hnum_eq :
        (((1 / 2 + coord j) / (coord k - coord j) + 1) /
            ((1 / 2 + coord j) / (coord k - coord j))) *
          (((1 / 2 - coord j) / (coord k - coord j)) /
            ((1 / 2 - coord j) / (coord k - coord j) - 1)) =
        ((1 / 2 + coord k) / (1 / 2 - coord k)) / ((1 / 2 + coord j) / (1 / 2 - coord j)) := by
      have h1 : 0 < 1 / 2 + coord j := by linarith [hcoord_nn j]
      have h2 : 0 < 1 / 2 - coord k := by linarith [hcoord_le_half k]
      have h3 : 0 < 1 / 2 - coord j := by linarith [hcoord_le_half j]
      field_simp [hdiff_pos.ne', h1.ne', h2.ne', h3.ne']
      ring
    rw [hnum_eq]
    have hratio (i : Fin m) : (1 / 2 + coord i) / (1 / 2 - coord i) = (10 : ℝ) ^ (i : ℕ) := by
      dsimp [coord]
      have hpos : (0 : ℝ) < (10 : ℝ) ^ (i : ℕ) + 1 := by positivity
      field_simp [hpos.ne']
      ring
    rw [hratio k, hratio j]
    have hpow_ge : (10 : ℝ) ≤ (10 : ℝ) ^ (k : ℕ) / (10 : ℝ) ^ (j : ℕ) := by
      rw [le_div_iff₀ (by positivity)]
      have hjk1 : (j : ℕ) + 1 ≤ (k : ℕ) := hjk
      calc (10 : ℝ) * (10 : ℝ) ^ (j : ℕ) = (10 : ℝ) ^ ((j : ℕ) + 1) := by rw [pow_succ']
        _ ≤ (10 : ℝ) ^ (k : ℕ) := pow_le_pow_right₀ (by norm_num) hjk1
    have h9lt : Real.log 9 < Real.log ((10 : ℝ) ^ (k : ℕ) / (10 : ℝ) ^ (j : ℕ)) :=
      Real.log_lt_log (by norm_num) (lt_of_lt_of_le (by norm_num) hpow_ge)
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      have : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith
  -- Map each `k : Fin m` to a vertex `f k ∈ X` whose covering ellipsoid `E'(f k)` contains `pts k`.
  have hcov :=
    (packing_covering (d := 1) le_rfl unitIntervalBody1D_isCanonicalForm hε0 hε_lt hX).2.2.1
  have hex_v : ∀ k : Fin m, ∃ x ∈ X, pts k ∈ macbeathCoveringEllipsoid unitIntervalBody1D x := by
    intro k
    have hmem := hcov (hpts_erosion k)
    rcases Set.mem_iUnion₂.1 hmem with ⟨x, hx, hpx⟩
    exact ⟨x, hx, hpx⟩
  choose f hfX hfmem using hex_v
  have hf_inj : Function.Injective f := by
    intro j k hjk_eq
    by_contra hne
    have h1 : pts j ∈ hilbertBall unitIntervalBody1D (f j) ((1 / 2) * Real.log 3) := by
      have hfx_int : f j ∈ interior (unitIntervalBody1D : Set _) :=
        erosion_subset_interior unitIntervalBody1D_isCanonicalForm.zero_mem_interior zero_lt_one
          hε0 hε_lt (hX.subset_erosion (hfX j))
      have hball := (macbeath_ellipsoid_to_hilbert hfx_int (lam := lambdaC)
        (by norm_num) (by norm_num)).2 (hfmem j)
      have h3 : (1 + lambdaC) / (1 - lambdaC) = 3 := by norm_num
      rwa [h3] at hball
    have h2 : pts k ∈ hilbertBall unitIntervalBody1D (f j) ((1 / 2) * Real.log 3) := by
      have hfx_int : f k ∈ interior (unitIntervalBody1D : Set _) :=
        erosion_subset_interior unitIntervalBody1D_isCanonicalForm.zero_mem_interior zero_lt_one
          hε0 hε_lt (hX.subset_erosion (hfX k))
      have hball := (macbeath_ellipsoid_to_hilbert hfx_int (lam := lambdaC)
        (by norm_num) (by norm_num)).2 (hfmem k)
      have h3 : (1 + lambdaC) / (1 - lambdaC) = 3 := by norm_num
      rw [h3, ← hjk_eq] at hball
      exact hball
    have hfx_int : f j ∈ interior (unitIntervalBody1D : Set _) :=
      erosion_subset_interior unitIntervalBody1D_isCanonicalForm.zero_mem_interior zero_lt_one
        hε0 hε_lt (hX.subset_erosion (hfX j))
    have hdist_le : hilbertDist unitIntervalBody1D (pts j) (pts k) ≤ Real.log 3 := by
      have htri := hilbertDist_triangle (hpts_int j) hfx_int (hpts_int k)
      have hd1 := (mem_hilbertBall_iff.1 h1).2
      have hd2 := (mem_hilbertBall_iff.1 h2).2
      rw [hilbertDist_comm] at hd1
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hhilb_gt j k hlt).not_ge hdist_le
    · rw [hilbertDist_comm] at hdist_le
      exact (hhilb_gt k j hgt).not_ge hdist_le
  have hm_le : m ≤ X.card := by
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m))) f
      (fun k _ => hfX k) (fun a _ b _ h => hf_inj h)
    simpa using this
  have hC_lt_m : C < (m : ℝ) := by
    calc C ≤ max C 0 := le_max_left C 0
      _ < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one (max C 0)
  have hm_le_real : (m : ℝ) ≤ (X.card : ℝ) := Nat.cast_le.2 hm_le
  linarith

end Papers.arxiv_2607_28885
