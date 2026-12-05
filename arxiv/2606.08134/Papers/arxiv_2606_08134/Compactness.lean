/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08134.Discretization

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Sequences

/-!
# Sequential Compactness for Critical-Scale Fractional Phase Transitions

Piecewise-constant discrete approximants, finite-jump sequential compactness in
`BV((0, 1); {-1, 1})`, quantitative `L²(0, 1)` approximation estimates, and strong `L²(0, 1)`
precompactness for sequences with uniformly bounded critical-scale transition energy in
Braides–Komilov (`arXiv:2606.08134`, Section 3.2).

## Main declarations

* `Papers.arxiv_2606_08134.discreteApprox`,
  `Papers.arxiv_2606_08134.memBinaryBV_discreteApprox`,
  `Papers.arxiv_2606_08134.card_binaryJumpSet_discreteApprox_le`: piecewise-constant `{-1, 1}`
  approximant on the unit-interval discretization, membership in `BV((0, 1); {-1, 1})`, and jump
  cardinality bound in terms of transition cell indices.
* `Papers.arxiv_2606_08134.exists_subseq_tendsto_ae_of_card_binaryJumpSet_le`: Helly-type
  sequential compactness in `BV((0, 1); {-1, 1})` under a uniform jump-point count bound.
* `Papers.arxiv_2606_08134.integral_sq_sub_discreteApprox_le_eventually`,
  `Papers.arxiv_2606_08134.eLpNorm_sub_discreteApprox_le_eventually`: quantitative asymptotic
  `L²(0, 1)` approximation bound between finite-energy sequences and their discrete approximants.
* `Papers.arxiv_2606_08134.compactness`: strong `L²(0, 1)` and almost-everywhere sequential
  compactness with limit in `BV((0, 1); {-1, 1})`.

## Source correspondence

* `2026BK.tex`:
  * Section 3.2 (Proposition `\ref{compactness}`, lines 425–502): `discreteApprox`,
    `memBinaryBV_discreteApprox`, `card_binaryJumpSet_discreteApprox_le`,
    `exists_subseq_tendsto_ae_of_card_binaryJumpSet_le`,
    `integral_sq_sub_discreteApprox_le_eventually`,
    `eLpNorm_sub_discreteApprox_le_eventually`, `compactness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Piecewise-constant discrete approximant -/

section DiscreteApprox

/-- Piecewise-constant `{-1, 1}`-valued discrete approximant on the unit-interval grid of mesh
`h`, equal to `-1` on pure `-1`-well cells and `1` elsewhere. -/
def discreteApprox (τ h : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if ∃ k ∈ unitGridIdx h,
      t ∈ gridCell (-h) h k ∧ k ∈ indexSetP1 τ (-h) h u (unitGridIdx h) then -1 else 1

/-- Unapplied definition of `discreteApprox`. -/
theorem discreteApprox_def (τ h : ℝ) (u : ℝ → ℝ) :
    discreteApprox τ h u = fun t ↦
      have := Classical.propDecidable
      if ∃ k ∈ unitGridIdx h,
          t ∈ gridCell (-h) h k ∧ k ∈ indexSetP1 τ (-h) h u (unitGridIdx h) then -1 else 1 := by
  classical
  ext t; rw [discreteApprox]; split_ifs <;> rfl

private lemma ite_congr_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    {a b : α} (h : P ↔ Q) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hp : P
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (h.mp hp) hnot]
  · rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hp,
      ite_eq_right_iff.mpr fun hq ↦ absurd (h.mpr hq) hp]

private lemma measurableSet_gridCell (x₀ h : ℝ) (k : ℤ) :
    MeasurableSet (gridCell x₀ h k) := by
  rw [gridCell_def]; exact measurableSet_Ico

private lemma discreteApprox_eq_ite_biUnion (τ h : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    discreteApprox τ h u t =
      have := Classical.propDecidable
      if t ∈ ⋃ k ∈ indexSetP1 τ (-h) h u (unitGridIdx h), gridCell (-h) h k then -1 else 1 := by
  classical
  rw [discreteApprox]
  refine ite_congr_iff ?_
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨k, _, htk, hk1⟩ ↦ ⟨k, hk1, htk⟩,
    fun ⟨k, hk1, htk⟩ ↦ ⟨k, indexSetP1_subset τ (-h) h u (unitGridIdx h) hk1, htk, hk1⟩⟩

/-- Every value of `discreteApprox τ h u` belongs to `{-1, 1}`. -/
theorem discreteApprox_mem_pm_one (τ h : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    discreteApprox τ h u t = -1 ∨ discreteApprox τ h u t = 1 := by
  classical
  rw [discreteApprox]; split_ifs <;> simp

/-- `discreteApprox τ h u` takes values in `{-1, 1}` almost everywhere on `(0, 1)`. -/
theorem isBinaryValued_discreteApprox (τ h : ℝ) (u : ℝ → ℝ) :
    MeasureTheory.IsBinaryValued 0 1 (discreteApprox τ h u) :=
  (MeasureTheory.isBinaryValued_def 0 1 _).mpr
    (Eventually.of_forall fun t ↦ discreteApprox_mem_pm_one τ h u t)

/-- `discreteApprox τ h u` is Borel measurable for any `τ`, `h`, and `u`. -/
theorem measurable_discreteApprox (τ h : ℝ) (u : ℝ → ℝ) :
    Measurable (discreteApprox τ h u) := by
  classical
  have heq : discreteApprox τ h u = fun t ↦
      if t ∈ ⋃ k ∈ indexSetP1 τ (-h) h u (unitGridIdx h), gridCell (-h) h k then -1 else 1 := by
    ext t; simpa using discreteApprox_eq_ite_biUnion τ h u t
  rw [heq]
  exact Measurable.ite
    (Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_gridCell (-h) h k)
    measurable_const measurable_const

/-- On any cell `gridCell (-h) h k` with `k ∈ unitGridIdx h`, `discreteApprox τ h u` equals `-1`
if `k ∈ indexSetP1 τ (-h) h u (unitGridIdx h)` and `1` otherwise. -/
theorem discreteApprox_eq_on_gridCell {τ h : ℝ} {u : ℝ → ℝ} {k : ℤ}
    (hk : k ∈ unitGridIdx h) {t : ℝ} (ht : t ∈ gridCell (-h) h k) :
    discreteApprox τ h u t =
      if k ∈ indexSetP1 τ (-h) h u (unitGridIdx h) then -1 else 1 := by
  classical
  rw [discreteApprox]
  refine ite_congr_iff ⟨?_, fun hk1 ↦ ⟨k, hk, ht, hk1⟩⟩
  rintro ⟨j, _, htj, hj1⟩
  have hjk : j = k := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_gridCell (-h) h hne) htj ht
  exact hjk ▸ hj1

/-- Outside `⋃ k ∈ unitGridIdx h, gridCell (-h) h k`, `discreteApprox τ h u` equals `1`. -/
theorem discreteApprox_eq_one_of_notMem_biUnion {τ h : ℝ} {u : ℝ → ℝ} {t : ℝ}
    (ht : t ∉ ⋃ k ∈ unitGridIdx h, gridCell (-h) h k) :
    discreteApprox τ h u t = 1 := by
  classical
  rw [discreteApprox, ite_eq_right_iff]
  exact fun ⟨k, hk, htk, _⟩ ↦ absurd (mem_biUnion hk htk) ht

private lemma sum_range_sub_nat {f : ℕ → ℕ} (hf : ∀ i, f i ≤ f (i + 1)) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h0n : f 0 ≤ f n :=
      Nat.le_induction le_rfl (fun k _ hk ↦ hk.trans (hf k)) n (Nat.zero_le n)
    have hns : f n ≤ f (n + 1) := hf n
    omega

private lemma boundedVariationOn_of_const_off_finset {a b : ℝ} {g : ℝ → ℝ}
    (hg_val : ∀ x ∈ Ioo a b, g x = -1 ∨ g x = 1) (F : Finset ℝ)
    (hconst : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y →
      (∀ z ∈ F, ¬ (x ≤ z ∧ z ≤ y)) → g x = g y) :
    BoundedVariationOn g (Ioo a b) := by
  classical
  rw [BoundedVariationOn]
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 4)) (ENNReal.natCast_ne_top F.card)) ?_
  rw [eVariationOn]
  refine iSup_le fun ⟨n, ⟨p, hp_mono, hp_mem⟩⟩ ↦ ?_
  dsimp only
  let idx : ℝ → ℕ := fun x ↦ (F.filter (· < x)).card + (F.filter (· ≤ x)).card
  have hidx_mono : Monotone idx := fun x y hxy ↦
    add_le_add
      (Finset.card_le_card fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_le hxy⟩)
      (Finset.card_le_card fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩)
  have hidx_le (x : ℝ) : idx x ≤ 2 * F.card := by
    dsimp only [idx]
    have h1 := Finset.card_filter_le F (· < x)
    have h2 := Finset.card_filter_le F (· ≤ x)
    omega
  have hstep (i : ℕ) :
      edist (g (p (i + 1))) (g (p i)) ≤
        2 * ((idx (p (i + 1)) - idx (p i) : ℕ) : ℝ≥0∞) := by
    have hle_p : p i ≤ p (i + 1) := hp_mono (Nat.le_succ i)
    rcases eq_or_lt_of_le hle_p with hpeq | hplt
    · rw [hpeq, edist_self]; exact zero_le
    · rcases eq_or_ne (idx (p i)) (idx (p (i + 1))) with heq | hne
      · have hno : ∀ z ∈ F, ¬ (p i ≤ z ∧ z ≤ p (i + 1)) := by
          intro z hz ⟨hz1, hz2⟩
          have hc1 : (F.filter (· < p i)).card ≤ (F.filter (· < p (i + 1))).card :=
            Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hplt⟩
          have hc2 : (F.filter (· ≤ p i)).card ≤ (F.filter (· ≤ p (i + 1))).card :=
            Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hplt.le⟩
          have heq' : (F.filter (· < p i)).card + (F.filter (· ≤ p i)).card =
              (F.filter (· < p (i + 1))).card + (F.filter (· ≤ p (i + 1))).card := heq
          rcases eq_or_lt_of_le hz1 with hzeq | hzlt
          · have hlt_card : (F.filter (· < p i)).card < (F.filter (· < p (i + 1))).card :=
              Finset.card_lt_card (Finset.ssubset_iff_of_subset
                (fun w hw ↦ Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hplt⟩) |>.mpr
                ⟨z, Finset.mem_filter.mpr ⟨hz, hzeq ▸ hplt⟩,
                  fun hm ↦ lt_irrefl z (hzeq ▸ (Finset.mem_filter.mp hm).2)⟩)
            omega
          · have hlt_card : (F.filter (· ≤ p i)).card < (F.filter (· ≤ p (i + 1))).card :=
              Finset.card_lt_card (Finset.ssubset_iff_of_subset
                (fun w hw ↦ Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hplt.le⟩) |>.mpr
                ⟨z, Finset.mem_filter.mpr ⟨hz, hz2⟩,
                  fun hm ↦ hzlt.not_ge (Finset.mem_filter.mp hm).2⟩)
            omega
        rw [hconst (p i) (hp_mem i) (p (i + 1)) (hp_mem (i + 1)) hplt hno, edist_self]
        exact zero_le
      · have hlt : idx (p i) < idx (p (i + 1)) := lt_of_le_of_ne (hidx_mono hle_p) hne
        have hed : edist (g (p (i + 1))) (g (p i)) ≤ 2 := by
          rw [edist_dist, Real.dist_eq]
          rcases hg_val _ (hp_mem (i + 1)) with h1 | h1 <;>
            rcases hg_val _ (hp_mem i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
        calc edist (g (p (i + 1))) (g (p i)) ≤ 2 := hed
          _ = 2 * ((1 : ℕ) : ℝ≥0∞) := by simp
          _ ≤ 2 * ((idx (p (i + 1)) - idx (p i) : ℕ) : ℝ≥0∞) := by gcongr; omega
  calc ∑ i ∈ Finset.range n, edist (g (p (i + 1))) (g (p i))
      ≤ ∑ i ∈ Finset.range n, 2 * ((idx (p (i + 1)) - idx (p i) : ℕ) : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
    _ = 2 * ((∑ i ∈ Finset.range n, (idx (p (i + 1)) - idx (p i)) : ℕ) : ℝ≥0∞) := by
        rw [← Finset.mul_sum, Nat.cast_sum]
    _ = 2 * ((idx (p n) - idx (p 0) : ℕ) : ℝ≥0∞) := by
        rw [sum_range_sub_nat (fun i ↦ hidx_mono (hp_mono (Nat.le_succ i))) n]
    _ ≤ 2 * ((2 * F.card : ℕ) : ℝ≥0∞) := by
        gcongr
        exact (Nat.sub_le _ _).trans (hidx_le _)
    _ = 4 * (F.card : ℝ≥0∞) := by push_cast; ring

private lemma rightContinuous_discreteApprox (τ h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    ContinuousWithinAt (discreteApprox τ h u) (Ici x) x := by
  classical
  let P1 := indexSetP1 τ (-h) h u (unitGridIdx h)
  let U := ⋃ k ∈ P1, gridCell (-h) h k
  by_cases hx : x ∈ U
  · obtain ⟨k, hk1, hxk⟩ := mem_iUnion₂.mp hx
    rw [mem_gridCell] at hxk
    have hev : discreteApprox τ h u =ᶠ[𝓝[Ici x] x] fun _ ↦ (-1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hxk.2)] with y hyx hyr
      rw [discreteApprox_eq_ite_biUnion]
      exact ite_eq_left_iff.mpr fun hnot ↦
        absurd (mem_iUnion₂.mpr ⟨k, hk1, mem_gridCell.mpr ⟨hxk.1.trans hyx, hyr⟩⟩) hnot
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (by rw [discreteApprox_eq_ite_biUnion]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot)
  · have hall : ∀ k ∈ P1, ∀ᶠ y in 𝓝[Ici x] x, y ∉ gridCell (-h) h k := by
      intro k hk1
      have hxk : x ∉ gridCell (-h) h k := fun hxk ↦ hx (mem_iUnion₂.mpr ⟨k, hk1, hxk⟩)
      rw [mem_gridCell, not_and_or, not_le, not_lt] at hxk
      rcases hxk with hlt | hge
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy hmem
        exact (mem_Iio.mp hy).not_ge (mem_gridCell.mp hmem).1
      · filter_upwards [self_mem_nhdsWithin] with y hy hmem
        exact (mem_gridCell.mp hmem).2.not_ge (hge.trans hy)
    have hev_not : ∀ᶠ y in 𝓝[Ici x] x, y ∉ U := by
      rw [← Finset.eventually_all] at hall
      filter_upwards [hall] with y hy hyU
      obtain ⟨k, hk1, hyk⟩ := mem_iUnion₂.mp hyU
      exact hy k hk1 hyk
    have hev : discreteApprox τ h u =ᶠ[𝓝[Ici x] x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hev_not] with y hy
      rw [discreteApprox_eq_ite_biUnion]
      exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hy
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (by rw [discreteApprox_eq_ite_biUnion]; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm hx)

/-- The discrete approximant `discreteApprox τ h u` belongs to `BV((0, 1); {-1, 1})`. -/
theorem memBinaryBV_discreteApprox (τ h : ℝ) (u : ℝ → ℝ) :
    MeasureTheory.MemBinaryBV 0 1 (discreteApprox τ h u) := by
  classical
  let P1 := indexSetP1 τ (-h) h u (unitGridIdx h)
  let F : Finset ℝ := P1.biUnion fun k ↦ {-h + (k : ℝ) * h, -h + ((k : ℝ) + 1) * h}
  refine MeasureTheory.memBinaryBV_of_boundedVariationOn_Ioo
    (boundedVariationOn_of_const_off_finset
      (fun x _ ↦ discreteApprox_mem_pm_one τ h u x) F ?_)
    (isBinaryValued_discreteApprox τ h u)
    (measurable_discreteApprox τ h u).aestronglyMeasurable
  intro x _ y _ hxy hno
  rw [discreteApprox_eq_ite_biUnion, discreteApprox_eq_ite_biUnion]
  have hiff : (x ∈ ⋃ k ∈ P1, gridCell (-h) h k) ↔ (y ∈ ⋃ k ∈ P1, gridCell (-h) h k) := by
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨k, hk1, hxk⟩
      refine ⟨k, hk1, ?_⟩
      rw [mem_gridCell] at hxk ⊢
      refine ⟨hxk.1.trans hxy.le, ?_⟩
      by_contra! hyr
      refine hno (-h + ((k : ℝ) + 1) * h) ?_ ⟨hxk.2.le, hyr⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk1, by simp⟩
    · rintro ⟨k, hk1, hyk⟩
      refine ⟨k, hk1, ?_⟩
      rw [mem_gridCell] at hyk ⊢
      refine ⟨?_, hxy.trans hyk.2⟩
      by_contra! hxl
      refine hno (-h + (k : ℝ) * h) ?_ ⟨hxl.le, hyk.1⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk1, by simp⟩
  exact ite_congr_iff hiff

/-- When `P₁ ∪ P₂ ∪ P₃ = unitGridIdx h`, the number of jumps of `discreteApprox τ h u` in `(0, 1)`
is at most `2 * #(P̄₃ ∪ P₃) + 1`. -/
theorem card_binaryJumpSet_discreteApprox_le {τ h : ℝ} {u : ℝ → ℝ}
    (hpart : indexSetP1 τ (-h) h u (unitGridIdx h) ∪
        indexSetP2 τ (-h) h u (unitGridIdx h) ∪
        indexSetP3 τ (-h) h u (unitGridIdx h) = unitGridIdx h) :
    (MeasureTheory.binaryJumpSet 0 1 (discreteApprox τ h u)).card ≤
      2 * (indexSetP3Bar τ (-h) h u (unitGridIdx h) ∪
        indexSetP3 τ (-h) h u (unitGridIdx h)).card + 1 := by
  classical
  set K := unitGridIdx h
  set P1 := indexSetP1 τ (-h) h u K
  set P2 := indexSetP2 τ (-h) h u K
  set P3 := indexSetP3 τ (-h) h u K
  set B := indexSetP3Bar τ (-h) h u K ∪ P3
  set v := discreteApprox τ h u
  have hv_bv : MeasureTheory.MemBinaryBV 0 1 v := memBinaryBV_discreteApprox τ h u
  have hrep : EqOn v (MeasureTheory.binaryStepRep 0 1 v) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.eqOn_binaryStepRep_of_rightContinuous zero_lt_one hv_bv EventuallyEq.rfl
      fun x _ ↦ rightContinuous_discreteApprox τ h u x
  rcases le_or_gt h 0 with hh | hh
  · have hK_empty : unitGridIdx h = ∅ := by
      have hn0 : unitGridCount h = 0 :=
        Nat.floor_eq_zero.mpr ((div_nonpos_of_nonneg_of_nonpos zero_le_one hh).trans_lt zero_lt_one)
      simp [unitGridIdx_def, hn0]
    have hv_one : v = fun _ ↦ 1 := by
      ext t
      dsimp [v]
      rw [discreteApprox]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨k, hk, _⟩
      rw [hK_empty] at hk
      exact absurd hk (Finset.notMem_empty k)
    rw [hv_one, MeasureTheory.binaryJumpSet_const_one]
    simp
  · let n := unitGridCount h
    let Cands : Finset ℝ :=
      B.image (fun m : ℤ ↦ -h + (m : ℝ) * h) ∪
        B.image (fun m : ℤ ↦ -h + ((m : ℝ) + 1) * h) ∪
        {(n : ℝ) * h}
    have hsub : MeasureTheory.binaryJumpSet 0 1 v ⊆ Cands := by
      intro t₀ ht₀
      rw [MeasureTheory.mem_binaryJumpSet_iff zero_lt_one hv_bv] at ht₀
      obtain ⟨ht₀_Ioo, hnc_rep⟩ := ht₀
      have hnc : ¬ ContinuousAt v t₀ := fun hc ↦ hnc_rep <| by
        refine (continuousAt_congr ?_).mpr hc
        filter_upwards [isOpen_Ioo.mem_nhds ht₀_Ioo] with y hy
        exact (hrep hy).symm
      rcases lt_trichotomy t₀ ((n : ℝ) * h) with hlt_nh | rfl | hgt_nh
      · have ht₀_mem : t₀ ∈ ⋃ k ∈ K, gridCell (-h) h k := by
          rw [biUnion_unitGridIdx_gridCell hh]
          exact ⟨ht₀_Ioo.1.le, hlt_nh⟩
        obtain ⟨k, hkK, htk⟩ := mem_iUnion₂.mp ht₀_mem
        rcases lt_or_eq_of_le (mem_gridCell.mp htk).1 with hlt_left | heq_left
        · exfalso
          apply hnc
          have hopen : gridOpenCell (-h) h k ∈ 𝓝 t₀ :=
            isOpen_Ioo.mem_nhds ⟨hlt_left, (mem_gridCell.mp htk).2⟩
          refine (continuousAt_congr ?_).mpr
            (continuousAt_const (y := if k ∈ P1 then (-1 : ℝ) else 1))
          filter_upwards [hopen] with y hy
          exact discreteApprox_eq_on_gridCell hkK (Ioo_subset_Ico_self hy)
        · subst t₀
          have hk_bounds : 1 ≤ k ∧ k ≤ (n : ℤ) := mem_unitGridIdx.mp hkK
          have hk_ge2 : 2 ≤ k := by
            have hpos : 0 < ((k : ℝ) - 1) * h := by linarith [ht₀_Ioo.1]
            have hk1 : 1 < (k : ℝ) := by
              have := (mul_pos_iff_of_pos_right hh).mp hpos; linarith
            have hk1z : (1 : ℤ) < k := by exact_mod_cast hk1
            omega
          have hkm1_K : k - 1 ∈ K := mem_unitGridIdx.mpr ⟨by omega, by omega⟩
          have hdiff : ¬ (k - 1 ∈ P1 ↔ k ∈ P1) := by
            intro hiff
            apply hnc
            let J := Ioo (-h + ((k - 1 : ℤ) : ℝ) * h) (-h + ((k : ℝ) + 1) * h)
            have ht₀_J : -h + (k : ℝ) * h ∈ J := by
              dsimp [J]; push_cast; exact ⟨by linarith, by linarith⟩
            refine (continuousAt_congr ?_).mpr
              (continuousAt_const (y := if k ∈ P1 then (-1 : ℝ) else 1))
            filter_upwards [isOpen_Ioo.mem_nhds ht₀_J] with y hy
            rcases lt_or_ge y (-h + (k : ℝ) * h) with hyl | hyr
            · have hy_cell : y ∈ gridCell (-h) h (k - 1) := by
                have hy1 : -h + ((k - 1 : ℤ) : ℝ) * h < y := hy.1
                rw [mem_gridCell]
                exact ⟨hy1.le, by push_cast; linarith⟩
              have hvy := discreteApprox_eq_on_gridCell (τ := τ) (u := u) hkm1_K hy_cell
              change v y = _ at hvy
              rw [hvy]
              exact ite_congr_iff hiff
            · have hy_cell : y ∈ gridCell (-h) h k := ⟨hyr, hy.2⟩
              exact discreteApprox_eq_on_gridCell hkK hy_cell
          have hk_part : k ∈ P1 ∪ P2 ∪ P3 := hpart ▸ hkK
          have hkm1_part : k - 1 ∈ P1 ∪ P2 ∪ P3 := hpart ▸ hkm1_K
          have hB_or : k ∈ B ∨ k - 1 ∈ B := by
            by_cases hk1 : k ∈ P1
            · have hkm1_not : k - 1 ∉ P1 := fun h' ↦ hdiff ⟨fun _ ↦ hk1, fun _ ↦ h'⟩
              simp only [Finset.mem_union, hkm1_not, false_or] at hkm1_part
              rcases hkm1_part with hkm1_2 | hkm1_3
              · refine Or.inr (Finset.mem_union_left _
                  (mem_indexSetP3Bar.mpr ⟨hkm1_K, Or.inr ⟨hkm1_2, ?_⟩⟩))
                rwa [sub_add_cancel]
              · exact Or.inr (Finset.mem_union_right _ hkm1_3)
            · have hkm1_1 : k - 1 ∈ P1 := by
                by_contra hnot
                exact hdiff ⟨fun h' ↦ absurd h' hnot, fun h' ↦ absurd h' hk1⟩
              simp only [Finset.mem_union, hk1, false_or] at hk_part
              rcases hk_part with hk_2 | hk_3
              · refine Or.inr (Finset.mem_union_left _
                  (mem_indexSetP3Bar.mpr ⟨hkm1_K, Or.inl ⟨hkm1_1, ?_⟩⟩))
                rwa [sub_add_cancel]
              · exact Or.inl (Finset.mem_union_right _ hk_3)
          rcases hB_or with hkB | hkm1B
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨k, hkB, rfl⟩))
          · refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨k - 1, hkm1B, ?_⟩))
            push_cast; ring
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exfalso
        apply hnc
        refine (continuousAt_congr ?_).mpr (continuousAt_const (y := (1 : ℝ)))
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt_nh, ht₀_Ioo.2⟩] with y hy
        refine discreteApprox_eq_one_of_notMem_biUnion ?_
        rw [biUnion_unitGridIdx_gridCell hh, mem_Ico, not_and_or, not_lt]
        exact Or.inr hy.1.le
    calc (MeasureTheory.binaryJumpSet 0 1 v).card
        ≤ Cands.card := Finset.card_le_card hsub
      _ ≤ (B.image (fun m : ℤ ↦ -h + (m : ℝ) * h) ∪
            B.image (fun m : ℤ ↦ -h + ((m : ℝ) + 1) * h)).card +
          ({(n : ℝ) * h} : Finset ℝ).card := Finset.card_union_le _ _
      _ ≤ (B.image (fun m : ℤ ↦ -h + (m : ℝ) * h)).card +
          (B.image (fun m : ℤ ↦ -h + ((m : ℝ) + 1) * h)).card + 1 := by
        rw [Finset.card_singleton]
        exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ B.card + B.card + 1 :=
        Nat.add_le_add_right (add_le_add Finset.card_image_le Finset.card_image_le) 1
      _ = 2 * B.card + 1 := by omega

end DiscreteApprox

/-! ### Helly sequential compactness for bounded-jump binary BV functions -/

section HellyCompactness

/-- `MemLp` membership in `L²(0, 1)` for any measurable function taking values in `{-1, 1}` almost
everywhere on `(0, 1)`. -/
theorem memLp_of_isBinaryValued {v : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo (0 : ℝ) 1)))
    (hv_bin : MeasureTheory.IsBinaryValued 0 1 v) :
    MemLp v 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine MemLp.of_bound hv_meas 1 ?_
  filter_upwards [(MeasureTheory.isBinaryValued_def 0 1 v).mp hv_bin] with t ht
  rcases ht with h1 | h1 <;> rw [h1] <;> norm_num

/-- Dominated `L²(0, 1)` convergence for sequences of `{-1, 1}`-valued functions converging almost
everywhere on `(0, 1)`. -/
theorem tendsto_toLp_of_tendsto_ae_of_isBinaryValued {v : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (hv_meas : ∀ m, AEStronglyMeasurable (v m) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hv_bin : ∀ m, MeasureTheory.IsBinaryValued 0 1 (v m))
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo (0 : ℝ) 1)))
    (hw_bin : MeasureTheory.IsBinaryValued 0 1 w)
    (htend : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun m ↦ v m t) atTop (𝓝 (w t))) :
    Tendsto (fun m ↦ (memLp_of_isBinaryValued (hv_meas m) (hv_bin m)).toLp (v m))
      atTop (𝓝 ((memLp_of_isBinaryValued hw_meas hw_bin).toLp w)) := by
  set μ := volume.restrict (Ioo (0 : ℝ) 1)
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have heq : (fun m ↦ eLpNorm (v m - w) 2 μ) =
      fun m ↦ (∫⁻ t, ‖v m t - w t‖ₑ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ := by
    ext m
    simpa [one_div] using eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by simp)
      ((hv_meas m).sub hw_meas)
  rw [heq]
  have hlin : Tendsto (fun m ↦ ∫⁻ t, ‖v m t - w t‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have hzero : (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ) = 0 := lintegral_zero
    rw [← hzero]
    refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ (4 : ℝ≥0∞))
      (fun m ↦ ((hv_meas m).sub hw_meas).eNorm.pow_const 2)
      (fun m ↦ ?_) ?_ ?_
    · filter_upwards [(MeasureTheory.isBinaryValued_def 0 1 (v m)).mp (hv_bin m),
        (MeasureTheory.isBinaryValued_def 0 1 w).mp hw_bin] with t hvt hwt
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        ← ENNReal.ofReal_ofNat]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases hvt with h1 | h1 <;> rcases hwt with h2 | h2 <;> rw [h1, h2] <;> norm_num
    · rw [lintegral_const]
      have hvol : μ univ = 1 := by simp [μ, Real.volume_Ioo]
      rw [hvol, mul_one]
      exact ENNReal.ofNat_ne_top
    · filter_upwards [htend] with t htt
      have hsub : Tendsto (fun m ↦ ENNReal.ofReal (|v m t - w t| ^ (2 : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ |v m t - w t| ^ (2 : ℝ)) atTop (𝓝 0) := by
          simpa [sub_self] using
            ((htt.sub (tendsto_const_nhds (x := w t))).abs.rpow_const (Or.inr zero_le_two))
        simpa using ENNReal.tendsto_ofReal h1
      refine hsub.congr fun m ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
  have hcont : Continuous fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)⁻¹ := ENNReal.continuous_rpow_const
  exact (hcont.tendsto' 0 0 (by simp)).comp hlin

private lemma exists_subseq_tendsto_ae_of_card_le_all {K₀ : ℕ} {v : ℕ → ℝ → ℝ}
    (hv : ∀ n, MeasureTheory.MemBinaryBV 0 1 (v n))
    (hcard : ∀ n, (MeasureTheory.binaryJumpSet 0 1 (v n)).card ≤ K₀) :
    ∃ (w : ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Measurable w ∧
        MeasureTheory.MemBinaryBV 0 1 w ∧
        (MeasureTheory.binaryJumpSet 0 1 w).card ≤ K₀ ∧
        ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun m ↦ v (φ m) t) atTop (𝓝 (w t)) := by
  classical
  let g : ℕ → ℝ → ℝ := fun n ↦ MeasureTheory.binaryStepRep 0 1 (v n)
  let S : ℕ → Finset ℝ := fun n ↦ MeasureTheory.binaryJumpSet 0 1 (v n)
  let pts : ℕ → Fin (K₀ + 2) → ℝ := fun n i ↦
    if i.val = 0 then 0
    else if hs : i.val - 1 < (S n).card then
      (S n).orderEmbOfFin rfl ⟨i.val - 1, hs⟩
    else 1
  have hpts_mem (n : ℕ) (i : Fin (K₀ + 2)) : pts n i ∈ Icc (0 : ℝ) 1 := by
    dsimp [pts]
    split_ifs with hi0 his
    · exact left_mem_Icc.mpr zero_le_one
    · exact Ioo_subset_Icc_self (MeasureTheory.binaryJumpSet_subset_Ioo 0 1 (v n)
        ((S n).orderEmbOfFin_mem rfl ⟨i.val - 1, his⟩))
    · exact right_mem_Icc.mpr zero_le_one
  have hpts_zero (n : ℕ) : pts n 0 = 0 := by simp [pts]
  have hpts_last (n : ℕ) : pts n (Fin.last (K₀ + 1)) = 1 := by
    have hnot : ¬ (K₀ < (S n).card) := not_lt.mpr (hcard n)
    simp [pts, Fin.last, hnot]
  have hpts_mono (n : ℕ) : Monotone (pts n) := by
    intro i j hij
    dsimp [pts]
    split_ifs with hi0 hj0 his hjs hjs'
    · exact le_rfl
    · exact (Ioo_subset_Icc_self (MeasureTheory.binaryJumpSet_subset_Ioo 0 1 (v n)
        ((S n).orderEmbOfFin_mem rfl _))).1
    · exact zero_le_one
    · exfalso; rw [Fin.le_def] at hij; omega
    · exact ((S n).orderEmbOfFin rfl).monotone (by rw [Fin.le_def]; dsimp; omega)
    · exact (Ioo_subset_Icc_self (MeasureTheory.binaryJumpSet_subset_Ioo 0 1 (v n)
        ((S n).orderEmbOfFin_mem rfl _))).2
    · exfalso; rw [Fin.le_def] at hij; omega
    · exfalso; rw [Fin.le_def] at hij; omega
    · exact le_rfl
  have hdisj_Sn (n : ℕ) (j : Fin (K₀ + 1)) :
      Disjoint (Ioo (pts n j.castSucc) (pts n j.succ)) (S n : Set ℝ) := by
    rw [Set.disjoint_left]
    intro z hz hzS
    obtain ⟨r, rfl⟩ := ((S n).range_orderEmbOfFin rfl).symm ▸ (Finset.mem_coe.mpr hzS)
    have hr_lt : r.val < K₀ := r.isLt.trans_le (hcard n)
    let idx : Fin (K₀ + 2) := ⟨r.val + 1, by omega⟩
    have hpts_idx : pts n idx = (S n).orderEmbOfFin rfl r := by
      have hne0 : idx.val ≠ 0 := by dsimp [idx]; omega
      have hltS : idx.val - 1 < (S n).card := by dsimp [idx]; exact r.isLt
      have hfin_eq : (⟨idx.val - 1, hltS⟩ : Fin (S n).card) = r := by ext; simp [idx]
      simp only [pts, hne0, ↓reduceIte, hltS, ↓reduceDIte, hfin_eq]
    rcases le_or_gt idx j.castSucc with hle | hgt
    · have hle_r : pts n idx ≤ pts n j.castSucc := hpts_mono n hle
      rw [hpts_idx] at hle_r
      exact hz.1.not_ge hle_r
    · have hge_succ : j.succ ≤ idx := by rw [Fin.le_def]; rw [Fin.lt_def] at hgt; exact hgt
      have hge_r : pts n j.succ ≤ pts n idx := hpts_mono n hge_succ
      rw [hpts_idx] at hge_r
      exact hz.2.not_ge hge_r
  let σ : ℕ → Fin (K₀ + 1) → Bool := fun n j ↦
    decide (0 ≤ g n ((pts n j.castSucc + pts n j.succ) / 2))
  have hg_on_Ioo (n : ℕ) (j : Fin (K₀ + 1)) {t : ℝ}
      (ht : t ∈ Ioo (pts n j.castSucc) (pts n j.succ)) :
      g n t = if σ n j then 1 else -1 := by
    let mid := (pts n j.castSucc + pts n j.succ) / 2
    have hmid : mid ∈ Ioo (pts n j.castSucc) (pts n j.succ) :=
      ⟨by dsimp [mid]; linarith [ht.1, ht.2], by dsimp [mid]; linarith [ht.1, ht.2]⟩
    have hsub_Ioo : Ioo (pts n j.castSucc) (pts n j.succ) ⊆ Ioo (0 : ℝ) 1 :=
      Ioo_subset_Ioo ((hpts_mem n j.castSucc).1) ((hpts_mem n j.succ).2)
    obtain ⟨c, _, hc_eq⟩ := MeasureTheory.binaryStepRep_eqOn_constant_of_disjoint
      zero_lt_one (hv n) isPreconnected_Ioo ⟨mid, hmid⟩ hsub_Ioo (hdisj_Sn n j)
    have hgt : g n t = g n mid := (hc_eq t ht).trans (hc_eq mid hmid).symm
    have hgmid_pm : g n mid = -1 ∨ g n mid = 1 :=
      MeasureTheory.binaryStepRep_mem_pm_one zero_lt_one (hv n) (hsub_Ioo hmid)
    rw [hgt]
    change g n mid = if decide (0 ≤ g n mid) = true then 1 else -1
    rcases hgmid_pm with hm | hm <;> rw [hm] <;> norm_num
  let K_set : Set ((Fin (K₀ + 2) → ℝ) × (Fin (K₀ + 1) → Bool)) :=
    (Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Set.univ
  have hK_comp : IsCompact K_set :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_univ
  obtain ⟨⟨p_lim, σ_lim⟩, hp_mem_K, φ, hφ_mono, hφ_tend⟩ :=
    hK_comp.tendsto_subseq (x := fun n ↦ (pts n, σ n)) fun n ↦ ⟨fun i _ ↦ hpts_mem n i, trivial⟩
  have hp_mem (i : Fin (K₀ + 2)) : p_lim i ∈ Icc (0 : ℝ) 1 := hp_mem_K.1 i trivial
  have hp_tend (i : Fin (K₀ + 2)) :
      Tendsto (fun m ↦ pts (φ m) i) atTop (𝓝 (p_lim i)) :=
    ((continuous_apply i).comp continuous_fst).tendsto (p_lim, σ_lim) |>.comp hφ_tend
  have hσ_ev : ∀ᶠ m in atTop, ∀ j : Fin (K₀ + 1), σ (φ m) j = σ_lim j := by
    rw [Filter.eventually_all]
    intro j
    have htj : Tendsto (fun m ↦ σ (φ m) j) atTop (𝓝 (σ_lim j)) :=
      ((continuous_apply j).comp continuous_snd).tendsto (p_lim, σ_lim) |>.comp hφ_tend
    exact htj.eventually ((isOpen_discrete ({σ_lim j} : Set Bool)).mem_nhds rfl)
  have hp_zero : p_lim 0 = 0 :=
    tendsto_nhds_unique (hp_tend 0) (by simpa only [hpts_zero] using tendsto_const_nhds)
  have hp_last : p_lim (Fin.last (K₀ + 1)) = 1 :=
    tendsto_nhds_unique (hp_tend (Fin.last (K₀ + 1)))
      (by simpa only [hpts_last] using tendsto_const_nhds)
  have hp_mono : Monotone p_lim := fun i j hij ↦
    le_of_tendsto_of_tendsto (hp_tend i) (hp_tend j)
      (Eventually.of_forall fun m ↦ hpts_mono (φ m) hij)
  let w : ℝ → ℝ := fun t ↦
    if ∃ j : Fin (K₀ + 1), σ_lim j = false ∧ t ∈ Ioo (p_lim j.castSucc) (p_lim j.succ) then -1
    else 1
  have hw_meas : Measurable w := by
    let idxFalse : Finset (Fin (K₀ + 1)) := Finset.univ.filter fun j ↦ σ_lim j = false
    have heq : w = fun t ↦
        if t ∈ ⋃ j ∈ idxFalse, Ioo (p_lim j.castSucc) (p_lim j.succ) then -1 else 1 := by
      ext t; dsimp [w]
      exact ite_congr_iff (by
        simp only [idxFalse, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop])
    rw [heq]
    exact Measurable.ite (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo)
      measurable_const measurable_const
  have hw_on_Ioo (j : Fin (K₀ + 1)) {t : ℝ}
      (ht : t ∈ Ioo (p_lim j.castSucc) (p_lim j.succ)) :
      w t = if σ_lim j then 1 else -1 := by
    have hunique : ∀ j' : Fin (K₀ + 1),
        t ∈ Ioo (p_lim j'.castSucc) (p_lim j'.succ) → j' = j := by
      intro j' hj'
      rcases lt_trichotomy j' j with hlt | rfl | hgt
      · exact absurd ht.1
          (hj'.2.trans_le (hp_mono (Fin.succ_le_castSucc_iff.mpr hlt))).not_gt
      · rfl
      · exact absurd hj'.1
          (ht.2.trans_le (hp_mono (Fin.succ_le_castSucc_iff.mpr hgt))).not_gt
    dsimp [w]
    cases hσj : σ_lim j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨j, hσj, ht⟩ hnot
    · simp only [↓reduceIte]
      refine ite_eq_right_iff.mpr fun ⟨j', hj'f, hj't⟩ ↦ ?_
      rw [hunique j' hj't, hσj] at hj'f
      exact Bool.noConfusion hj'f
  let F_in : Finset ℝ := (Finset.univ : Finset (Fin K₀)).image fun i ↦ p_lim i.castSucc.succ
  have hslot {t : ℝ} (htI : t ∈ Ioo (0 : ℝ) 1) (htF : t ∉ F_in) :
      ∃ j : Fin (K₀ + 1), t ∈ Ioo (p_lim j.castSucc) (p_lim j.succ) := by
    have ht_ne : ∀ i : Fin (K₀ + 2), t ≠ p_lim i := by
      intro i hti
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · exact htI.1.ne' (hti.trans hp_zero)
      · rcases Fin.eq_castSucc_or_eq_last i' with ⟨r, rfl⟩ | rfl
        · exact htF (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hti.symm⟩)
        · exact htI.2.ne (hti.trans hp_last)
    let S_lt : Finset (Fin (K₀ + 2)) := Finset.univ.filter fun i ↦ p_lim i < t
    have h0_mem : (0 : Fin (K₀ + 2)) ∈ S_lt :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_zero.symm ▸ htI.1⟩
    let i₀ := S_lt.max' ⟨0, h0_mem⟩
    have hi₀_lt : p_lim i₀ < t := (Finset.mem_filter.mp (S_lt.max'_mem ⟨0, h0_mem⟩)).2
    have hi₀_ne_last : i₀ ≠ Fin.last (K₀ + 1) := fun h ↦ by
      rw [h, hp_last] at hi₀_lt; exact htI.2.not_gt hi₀_lt
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi₀_ne_last
    refine ⟨j, hj ▸ hi₀_lt, ?_⟩
    have hnot_mem : j.succ ∉ S_lt := fun hm ↦ by
      have hle : j.succ ≤ i₀ := S_lt.le_max' j.succ hm
      rw [← hj, Fin.le_def] at hle; dsimp at hle; omega
    have hle : t ≤ p_lim j.succ :=
      not_lt.mp fun hlt ↦ hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    exact lt_of_le_of_ne hle (ht_ne j.succ)
  have hF_null : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ∉ F_in := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    have hsub_F : {t : ℝ | ¬ t ∉ F_in} ∩ Ioo (0 : ℝ) 1 ⊆ (F_in : Set ℝ) :=
      fun _ ht ↦ by simpa using ht.1
    exact measure_mono_null hsub_F (F_in.finite_toSet.measure_zero volume)
  have hg_ae_all : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ m, g (φ m) t = v (φ m) t :=
    ae_all_iff.mpr fun m ↦ MeasureTheory.binaryStepRep_ae_eq_self zero_lt_one (hv (φ m))
  have htend_ae :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun m ↦ v (φ m) t) atTop (𝓝 (w t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hF_null, hg_ae_all] with t htI htF hgv
    obtain ⟨j, htj⟩ := hslot htI htF
    have hev : (fun m ↦ v (φ m) t) =ᶠ[atTop] fun _ ↦ w t := by
      filter_upwards [(hp_tend j.castSucc) (Iio_mem_nhds htj.1),
        (hp_tend j.succ) (Ioi_mem_nhds htj.2), hσ_ev] with m hml hmr hσm
      rw [← hgv m, hg_on_Ioo (φ m) j ⟨hml, hmr⟩, hσm j, hw_on_Ioo j htj]
    exact tendsto_const_nhds.congr' hev.symm
  have hw_bv : MeasureTheory.MemBinaryBV 0 1 w := by
    refine MeasureTheory.memBinaryBV_of_tendsto_ae (fun m ↦ hv (φ m))
      ⟨2 * (K₀ : ℝ≥0∞), ENNReal.mul_lt_top (by simp) (ENNReal.natCast_lt_top K₀), fun m ↦ ?_⟩
      hw_meas.aestronglyMeasurable htend_ae
    rw [MeasureTheory.totalVariationOn_Ioo_eq_two_mul_card_binaryJumpSet (hv (φ m))]
    gcongr
    exact hcard (φ m)
  have hw_card : (MeasureTheory.binaryJumpSet 0 1 w).card ≤ K₀ := by
    have hsub : MeasureTheory.binaryJumpSet 0 1 w ⊆ F_in := by
      intro t ht
      rw [MeasureTheory.mem_binaryJumpSet_iff zero_lt_one hw_bv] at ht
      by_contra htF
      obtain ⟨j, htj⟩ := hslot ht.1 htF
      let J := Ioo (p_lim j.castSucc) (p_lim j.succ)
      have hJ_sub : J ⊆ Ioo (0 : ℝ) 1 :=
        Ioo_subset_Ioo (hp_mem j.castSucc).1 (hp_mem j.succ).2
      let c : ℝ := if σ_lim j then 1 else -1
      have hrep_J : ∀ y ∈ J, MeasureTheory.binaryStepRep 0 1 w y = c := by
        intro y hy
        have hyI : y ∈ Ioo (0 : ℝ) 1 := hJ_sub hy
        have hrc := MeasureTheory.binaryStepRep_rightContinuous zero_lt_one hw_bv y hyI
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (hrc.eventually (Metric.ball_mem_nhds (MeasureTheory.binaryStepRep 0 1 w y) zero_lt_one))
        let r := min (y + δ) (p_lim j.succ)
        have hyr : y < r := lt_min (lt_add_of_pos_right y hδ_pos) hy.2
        have hpos : 0 < volume (Ioo y r) := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hyr)
        have hIoo_sub : Ioo y r ⊆ J := fun z hz ↦
          ⟨hy.1.trans hz.1, hz.2.trans_le (min_le_right _ _)⟩
        obtain ⟨z, hz_mem, hz_eq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
          (ae_restrict_of_ae_restrict_of_subset (hIoo_sub.trans hJ_sub)
            (MeasureTheory.binaryStepRep_ae_eq_self zero_lt_one hw_bv))
        have hz_ball : z ∈ Metric.ball y δ ∩ Ici y := by
          refine ⟨?_, hz_mem.1.le⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_mem.1)]
          have hzr : z < y + δ := hz_mem.2.trans_le (min_le_left _ _)
          linarith
        have hdist : dist (MeasureTheory.binaryStepRep 0 1 w z)
            (MeasureTheory.binaryStepRep 0 1 w y) < 1 := hδ hz_ball
        rw [hz_eq, hw_on_Ioo j (hIoo_sub hz_mem), Real.dist_eq] at hdist
        rcases MeasureTheory.binaryStepRep_mem_pm_one zero_lt_one hw_bv hyI with hm | hm <;>
          cases hσ : σ_lim j <;> simp [c, hσ, hm] at hdist ⊢ <;> norm_num at hdist
      apply ht.2
      refine (continuousAt_congr ?_).mpr (continuousAt_const (y := c))
      filter_upwards [isOpen_Ioo.mem_nhds htj] with y hy
      exact hrep_J y hy
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  exact ⟨w, φ, hφ_mono, hw_meas, hw_bv, hw_card, htend_ae⟩

/-- **Finite-jump sequential compactness in `BV((0, 1); {-1, 1})`**: any sequence in
`BV((0, 1); {-1, 1})` whose jump-point count is eventually bounded by `K₀` admits a subsequence
converging almost everywhere on `(0, 1)` to a limit in `BV((0, 1); {-1, 1})` with at most `K₀`
jump points. -/
theorem exists_subseq_tendsto_ae_of_card_binaryJumpSet_le {K₀ : ℕ} {v : ℕ → ℝ → ℝ}
    (hv : ∀ n, MeasureTheory.MemBinaryBV 0 1 (v n))
    (hcard : ∀ᶠ n in atTop, (MeasureTheory.binaryJumpSet 0 1 (v n)).card ≤ K₀) :
    ∃ (w : ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Measurable w ∧
        MeasureTheory.MemBinaryBV 0 1 w ∧
        (MeasureTheory.binaryJumpSet 0 1 w).card ≤ K₀ ∧
        ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun m ↦ v (φ m) t) atTop (𝓝 (w t)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hcard
  obtain ⟨w, φ₀, hφ₀, hw_meas, hw_bv, hw_card, htend⟩ :=
    exists_subseq_tendsto_ae_of_card_le_all (fun n ↦ hv (n + N₀)) (fun n ↦ hN₀ (n + N₀) (by omega))
  exact ⟨w, fun m ↦ φ₀ m + N₀, fun a b hab ↦ Nat.add_lt_add_right (hφ₀ hab) N₀,
    hw_meas, hw_bv, hw_card, htend⟩

end HellyCompactness

/-! ### Quantitative `L²(0, 1)` approximation estimate -/

section L2Approx

private lemma lintegral_well_cells_le {τ h : ℝ} {u₀ v : ℝ → ℝ} {P_idx : Finset ℤ} {s : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8) (hh : 0 < h)
    (hu₀_meas : Measurable u₀)
    (hP_sub : P_idx ⊆ unitGridIdx h)
    (hs : s = -1 ∨ s = 1)
    (hv_eq : ∀ k ∈ P_idx, ∀ t ∈ gridCell (-h) h k, v t = s)
    (Q : ℝ → Prop) (hQ_meas : MeasurableSet {x : ℝ | Q x})
    (hQ_dist : ∀ x : ℝ, |x| ≤ 1 + τ → Q x → (x - s) ^ 2 ≤ τ ^ 2)
    (hQ_vol : ∀ k ∈ P_idx,
      (1 - 2 * τ) * h ≤ (volume {t ∈ gridCell (-h) h k | Q (u₀ t)}).toReal) :
    (∫⁻ t in (⋃ k ∈ P_idx, gridCell (-h) h k) ∩ {t ∈ Ioo (0 : ℝ) 1 | |u₀ t| ≤ 1 + τ},
        ENNReal.ofReal ((u₀ t - v t) ^ 2)) ≤ ENNReal.ofReal (18 * τ) := by
  let L_small : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | |u₀ t| ≤ 1 + τ}
  let A_set : Set ℝ := (⋃ k ∈ P_idx, {t ∈ gridCell (-h) h k | Q (u₀ t)}) ∩ L_small
  let C_set : Set ℝ :=
    (⋃ k ∈ P_idx, (gridCell (-h) h k \ {t ∈ gridCell (-h) h k | Q (u₀ t)})) ∩ L_small
  have hsub : (⋃ k ∈ P_idx, gridCell (-h) h k) ∩ L_small ⊆ A_set ∪ C_set := by
    rintro t ⟨htU, htL⟩
    obtain ⟨k, hkP, htk⟩ := mem_iUnion₂.mp htU
    by_cases hq : Q (u₀ t)
    · exact Or.inl ⟨mem_iUnion₂.mpr ⟨k, hkP, htk, hq⟩, htL⟩
    · exact Or.inr ⟨mem_iUnion₂.mpr ⟨k, hkP, htk, fun hm ↦ hq hm.2⟩, htL⟩
  have hL_meas : MeasurableSet L_small :=
    measurableSet_Ioo.inter ((continuous_abs.measurable.comp hu₀_meas) measurableSet_Iic)
  have hcellQ_meas (k : ℤ) : MeasurableSet {t ∈ gridCell (-h) h k | Q (u₀ t)} :=
    (measurableSet_gridCell (-h) h k).inter (hu₀_meas hQ_meas)
  have hA_meas : MeasurableSet A_set :=
    (Finset.measurableSet_biUnion _ fun k _ ↦ hcellQ_meas k).inter hL_meas
  have hC_meas : MeasurableSet C_set :=
    (Finset.measurableSet_biUnion _ fun k _ ↦
      (measurableSet_gridCell (-h) h k).diff (hcellQ_meas k)).inter hL_meas
  have hA_int : (∫⁻ t in A_set, ENNReal.ofReal ((u₀ t - v t) ^ 2)) ≤ ENNReal.ofReal (τ ^ 2) := by
    calc (∫⁻ t in A_set, ENNReal.ofReal ((u₀ t - v t) ^ 2))
        ≤ ∫⁻ _ in A_set, ENNReal.ofReal (τ ^ 2) := by
          refine setLIntegral_mono' hA_meas fun t ⟨htU, htL⟩ ↦ ?_
          obtain ⟨k, hkP, htk, hq⟩ := mem_iUnion₂.mp htU
          rw [hv_eq k hkP t htk]
          exact ENNReal.ofReal_le_ofReal (hQ_dist (u₀ t) htL.2 hq)
      _ = ENNReal.ofReal (τ ^ 2) * volume A_set := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (τ ^ 2) * 1 := by
          refine mul_le_mul' le_rfl ?_
          calc volume A_set ≤ volume (Ioo (0 : ℝ) 1) := measure_mono fun _ ht ↦ ht.2.1
            _ = 1 := by rw [Real.volume_Ioo]; norm_num
      _ = ENNReal.ofReal (τ ^ 2) := mul_one _
  have hm_mul_le : (unitGridCount h : ℝ) * h ≤ 1 := by
    have hfl : (unitGridCount h : ℝ) ≤ 1 / h := Nat.floor_le (div_nonneg zero_le_one hh.le)
    have := mul_le_mul_of_nonneg_right hfl hh.le
    rwa [one_div_mul_cancel hh.ne'] at this
  have hC_vol : volume C_set ≤ ENNReal.ofReal (2 * τ) := by
    calc volume C_set
        ≤ volume (⋃ k ∈ P_idx, (gridCell (-h) h k \ {t ∈ gridCell (-h) h k | Q (u₀ t)})) :=
          measure_mono inter_subset_left
      _ ≤ ∑ k ∈ P_idx, volume (gridCell (-h) h k \ {t ∈ gridCell (-h) h k | Q (u₀ t)}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ P_idx, ENNReal.ofReal (2 * τ * h) := by
          refine Finset.sum_le_sum fun k hkP ↦ ?_
          let Ak := {t ∈ gridCell (-h) h k | Q (u₀ t)}
          have hAk_sub : Ak ⊆ gridCell (-h) h k := fun _ ht ↦ ht.1
          have hAk_ne : volume Ak ≠ ⊤ :=
            ne_top_of_le_ne_top (by rw [volume_gridCell]; exact ENNReal.ofReal_ne_top)
              (measure_mono hAk_sub)
          rw [measure_sdiff hAk_sub (hcellQ_meas k).nullMeasurableSet hAk_ne,
            volume_gridCell, ← ENNReal.ofReal_toReal hAk_ne,
            ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
          have hge : (1 - 2 * τ) * h ≤ (volume Ak).toReal := hQ_vol k hkP
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal ((P_idx.card : ℝ) * (2 * τ * h)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (2 * τ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard_le : (P_idx.card : ℝ) ≤ (unitGridCount h : ℝ) := by
            exact_mod_cast (Finset.card_le_card hP_sub).trans (card_unitGridIdx h).le
          have h1 : (P_idx.card : ℝ) * h ≤ 1 :=
            (mul_le_mul_of_nonneg_right hcard_le hh.le).trans hm_mul_le
          nlinarith
  have hC_int : (∫⁻ t in C_set, ENNReal.ofReal ((u₀ t - v t) ^ 2)) ≤
      ENNReal.ofReal (2 * τ * (2 + τ) ^ 2) := by
    calc (∫⁻ t in C_set, ENNReal.ofReal ((u₀ t - v t) ^ 2))
        ≤ ∫⁻ _ in C_set, ENNReal.ofReal ((2 + τ) ^ 2) := by
          refine setLIntegral_mono' hC_meas fun t ⟨htU, htL⟩ ↦ ?_
          obtain ⟨k, hkP, htk, _⟩ := mem_iUnion₂.mp htU
          rw [hv_eq k hkP t htk]
          have habs := abs_le.mp htL.2
          rcases hs with rfl | rfl <;> exact ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal ((2 + τ) ^ 2) * volume C_set := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 + τ) ^ 2) * ENNReal.ofReal (2 * τ) := mul_le_mul' le_rfl hC_vol
      _ = ENNReal.ofReal (2 * τ * (2 + τ) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  calc (∫⁻ t in (⋃ k ∈ P_idx, gridCell (-h) h k) ∩ L_small, ENNReal.ofReal ((u₀ t - v t) ^ 2))
      ≤ (∫⁻ t in A_set, ENNReal.ofReal ((u₀ t - v t) ^ 2)) +
          (∫⁻ t in C_set, ENNReal.ofReal ((u₀ t - v t) ^ 2)) :=
        (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (τ ^ 2) + ENNReal.ofReal (2 * τ * (2 + τ) ^ 2) :=
        add_le_add hA_int hC_int
    _ = ENNReal.ofReal (τ ^ 2 + 2 * τ * (2 + τ) ^ 2) := by
        rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    _ ≤ ENNReal.ofReal (18 * τ) := ENNReal.ofReal_le_ofReal (by nlinarith)

private lemma lintegral_ofReal_sq_sub_discreteApprox_le_eventually
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε h : ℕ → ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {α β C θ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hlog : Tendsto (fun n ↦ Real.log (h n) / Real.log (ε n)) atTop (𝓝 θ))
    (hθ : θ < 1)
    (hE : ∀ᶠ n in atTop, criticalEnergy W a (δ n) (ε n) (u n) ≤ (C : EReal))
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8)) :
    ∀ᶠ n in atTop,
      (∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((u n t - discreteApprox τ (h n) (u n) t) ^ 2)) ≤
          ENNReal.ofReal (37 * τ) := by
  obtain ⟨hτ₀, hτ₁⟩ := hτ
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := hh self_mem_nhdsWithin
  have hh_zero : Tendsto h atTop (𝓝 0) := hh.mono_right nhdsWithin_le_nhds
  obtain ⟨c₁, hc₁, c₂, hc₂, hgrow⟩ := hW.growth
  obtain ⟨M, hM_ev⟩ := discretization_unit_bad_card_bdd hW ha hε hh_pos hlog hθ hE
  have hpart_ev := discretization_unit_partition_eventually hW hε hh_pos hlog hθ hE τ ⟨hτ₀, hτ₁⟩
  have hbig_vol := tendsto_measure_abs_gt_one_add hW hε hE τ hτ₀
  have hεlog_zero := tendsto_mul_abs_log_nhdsGT_zero hε
  have hbig_rhs : Tendsto
      (fun n ↦ ENNReal.ofReal (2 / c₁ * (C * (ε n * |Real.log (ε n)|))) +
        ENNReal.ofReal (2 * (c₂ / c₁ + 1)) * volume {t ∈ Ioo (0 : ℝ) 1 | 1 + τ < |u n t|})
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal (2 / c₁ * (C * (ε n * |Real.log (ε n)|))))
        atTop (𝓝 0) := by
      have hr : Tendsto (fun n ↦ 2 / c₁ * (C * (ε n * |Real.log (ε n)|))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_const_nhds.mul hεlog_zero)
      simpa using ENNReal.tendsto_ofReal hr
    have h2 : Tendsto
        (fun n ↦ ENNReal.ofReal (2 * (c₂ / c₁ + 1)) * volume {t ∈ Ioo (0 : ℝ) 1 | 1 + τ < |u n t|})
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hbig_vol (Or.inr ENNReal.ofReal_ne_top)
    simpa only [add_zero] using h1.add h2
  have hJ3_rhs : Tendsto
      (fun n ↦ ENNReal.ofReal ((2 + τ) ^ 2 * (((M : ℝ) + 1) * h n))) atTop (𝓝 0) := by
    have hr : Tendsto (fun n ↦ (2 + τ) ^ 2 * (((M : ℝ) + 1) * h n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_const_nhds.mul hh_zero)
    simpa using ENNReal.tendsto_ofReal hr
  have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (τ / 2) :=
    ENNReal.ofReal_pos.mpr (half_pos hτ₀)
  filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one), hh_pos, hE, hM_ev τ ⟨hτ₀, hτ₁⟩, hpart_ev,
    hbig_rhs (Iio_mem_nhds hhalf_pos), hJ3_rhs (Iio_mem_nhds hhalf_pos)] with
      n hεn hhn hEn hMn hpartn hbign hJ3n
  let hu_am : AEMeasurable (u n) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.aestronglyMeasurable (u n)).aemeasurable
  let u₀ : ℝ → ℝ := hu_am.mk (u n)
  have hu₀_meas : Measurable u₀ := hu_am.measurable_mk
  have hae : (u n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u₀ := hu_am.ae_eq_mk
  set v : ℝ → ℝ := discreteApprox τ (h n) (u n)
  set K := unitGridIdx (h n)
  set P1 := indexSetP1 τ (-h n) (h n) (u n) K
  set P2 := indexSetP2 τ (-h n) (h n) (u n) K
  set P3 := indexSetP3 τ (-h n) (h n) (u n) K
  set m := unitGridCount (h n)
  have hcongr :
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((u n t - v t) ^ 2)) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((u₀ t - v t) ^ 2) :=
    lintegral_congr_ae (hae.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [hcongr]
  let L_big : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | 1 + τ < |u₀ t|}
  let L_small : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | |u₀ t| ≤ 1 + τ}
  have hI_sub : Ioo (0 : ℝ) 1 ⊆ L_big ∪ L_small := fun t ht ↦ by
    rcases lt_or_ge (1 + τ) |u₀ t| with hgt | hle
    · exact Or.inl ⟨ht, hgt⟩
    · exact Or.inr ⟨ht, hle⟩
  have hL_big_bound :
      (∫⁻ t in L_big, ENNReal.ofReal ((u₀ t - v t) ^ 2)) ≤ ENNReal.ofReal (τ / 2) := by
    have hL_big_meas : MeasurableSet L_big :=
      measurableSet_Ioo.inter ((continuous_abs.measurable.comp hu₀_meas) measurableSet_Ioi)
    have hvol_eq : volume L_big = volume {t ∈ Ioo (0 : ℝ) 1 | 1 + τ < |u n t|} := by
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae.symm] with t ht
      exact and_congr_right fun htI ↦ by rw [ht htI]
    have hlog_pos : 0 < |Real.log (ε n)| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hεn.1 hεn.2.ne)
    have hεlog_pos : 0 < ε n * |Real.log (ε n)| := mul_pos hεn.1 hlog_pos
    have hE₀ : criticalEnergyOn W a (δ n) (ε n) 0 1 u₀ ≤ (C : EReal) := by
      rw [← criticalEnergyOn_congr_ae W a (δ n) (ε n) 0 1 hae, ← criticalEnergyFun_def,
        ← criticalEnergy_def]
      exact hEn
    have hC₀ : 0 ≤ C := EReal.coe_nonneg.mp ((criticalEnergyOn_nonneg _ _ _ _ 0 1 u₀).trans hE₀)
    rw [criticalEnergyOn_def, slobodeckijTransitionEnergyWeighted_def] at hE₀
    have hpot_le :
        (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (W (u₀ t))) ≤
          ENNReal.ofReal (C * (ε n * |Real.log (ε n)|)) := by
      have h1 :
          (((ENNReal.ofReal (ε n * |Real.log (ε n)|))⁻¹ *
              (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (W (u₀ t))) : ℝ≥0∞) : EReal) ≤
            (C : EReal) :=
        (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans <| by
          simpa only [EReal.coe_ennreal_add] using hE₀
      have hC_eq : (C : EReal) = ((ENNReal.ofReal C : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hC₀]
      rw [hC_eq, EReal.coe_ennreal_le_coe_ennreal_iff] at h1
      have h2 := mul_le_mul' (le_rfl : ENNReal.ofReal (ε n * |Real.log (ε n)|) ≤ _) h1
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hεlog_pos).ne'
          ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_mul hεlog_pos.le, mul_comm] at h2
      exact h2
    have hpt : ∀ t ∈ L_big, ENNReal.ofReal ((u₀ t - v t) ^ 2) ≤
        ENNReal.ofReal (2 / c₁) * ENNReal.ofReal (W (u₀ t)) +
          ENNReal.ofReal (2 * (c₂ / c₁ + 1)) := by
      intro t _
      have hv_sq : v t ^ 2 = 1 := by
        rcases discreteApprox_mem_pm_one τ (h n) (u n) t with h1 | h1 <;>
          (change v t = _ at h1; rw [h1]; norm_num)
      have hsq : (u₀ t - v t) ^ 2 ≤ 2 * (u₀ t ^ 2 + 1) := by
        have : 0 ≤ (u₀ t + v t) ^ 2 := sq_nonneg _
        nlinarith [hv_sq]
      have hW_ge : c₁ * u₀ t ^ 2 - c₂ ≤ W (u₀ t) := hgrow (u₀ t)
      have hlin_le : (u₀ t - v t) ^ 2 ≤ 2 / c₁ * W (u₀ t) + 2 * (c₂ / c₁ + 1) := by
        have hdiv : u₀ t ^ 2 ≤ (W (u₀ t) + c₂) / c₁ :=
          (le_div_iff₀ hc₁).mpr (by linarith)
        have hmul2 : 2 * (u₀ t ^ 2 + 1) ≤ 2 * ((W (u₀ t) + c₂) / c₁ + 1) := by linarith
        have heq_r : 2 * ((W (u₀ t) + c₂) / c₁ + 1) = 2 / c₁ * W (u₀ t) + 2 * (c₂ / c₁ + 1) := by
          field_simp [hc₁.ne']; ring
        linarith
      have hnn1 : 0 ≤ 2 / c₁ := by positivity
      have hnnW : 0 ≤ W (u₀ t) := hW.nonneg (u₀ t)
      have hnn2 : 0 ≤ 2 * (c₂ / c₁ + 1) := by positivity
      calc ENNReal.ofReal ((u₀ t - v t) ^ 2)
          ≤ ENNReal.ofReal (2 / c₁ * W (u₀ t) + 2 * (c₂ / c₁ + 1)) :=
            ENNReal.ofReal_le_ofReal hlin_le
        _ = ENNReal.ofReal (2 / c₁) * ENNReal.ofReal (W (u₀ t)) +
              ENNReal.ofReal (2 * (c₂ / c₁ + 1)) := by
            rw [ENNReal.ofReal_add (mul_nonneg hnn1 hnnW) hnn2, ENNReal.ofReal_mul hnn1]
    have hmW : Measurable fun t ↦ ENNReal.ofReal (2 / c₁) * ENNReal.ofReal (W (u₀ t)) :=
      measurable_const.mul ((hW.continuous.measurable.comp hu₀_meas).ennreal_ofReal)
    calc (∫⁻ t in L_big, ENNReal.ofReal ((u₀ t - v t) ^ 2))
        ≤ ∫⁻ t in L_big, (ENNReal.ofReal (2 / c₁) * ENNReal.ofReal (W (u₀ t)) +
            ENNReal.ofReal (2 * (c₂ / c₁ + 1))) :=
          setLIntegral_mono' hL_big_meas hpt
      _ = ENNReal.ofReal (2 / c₁) * (∫⁻ t in L_big, ENNReal.ofReal (W (u₀ t))) +
            ENNReal.ofReal (2 * (c₂ / c₁ + 1)) * volume L_big := by
          rw [lintegral_add_left hmW, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal (2 / c₁) * (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (W (u₀ t))) +
            ENNReal.ofReal (2 * (c₂ / c₁ + 1)) * volume {t ∈ Ioo (0 : ℝ) 1 | 1 + τ < |u n t|} := by
          rw [hvol_eq]
          exact add_le_add (mul_le_mul' le_rfl (lintegral_mono_set fun _ ht ↦ ht.1)) le_rfl
      _ ≤ ENNReal.ofReal (2 / c₁) * ENNReal.ofReal (C * (ε n * |Real.log (ε n)|)) +
            ENNReal.ofReal (2 * (c₂ / c₁ + 1)) * volume {t ∈ Ioo (0 : ℝ) 1 | 1 + τ < |u n t|} :=
          add_le_add (mul_le_mul' le_rfl hpot_le) le_rfl
      _ = ENNReal.ofReal (2 / c₁ * (C * (ε n * |Real.log (ε n)|))) +
            ENNReal.ofReal (2 * (c₂ / c₁ + 1)) * volume {t ∈ Ioo (0 : ℝ) 1 | 1 + τ < |u n t|} := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / c₁)]
      _ ≤ ENNReal.ofReal (τ / 2) := hbign.le
  let J1 : Set ℝ := (⋃ k ∈ P1, gridCell (-h n) (h n) k) ∩ L_small
  let J2 : Set ℝ := (⋃ k ∈ P2, gridCell (-h n) (h n) k) ∩ L_small
  let J3 : Set ℝ := ((⋃ k ∈ P3, gridCell (-h n) (h n) k) ∪ Ico ((m : ℝ) * h n) 1) ∩ L_small
  have hL_small_sub : L_small ⊆ J1 ∪ J2 ∪ J3 := by
    intro t ht
    rcases lt_or_ge t ((m : ℝ) * h n) with hlt | hge
    · have ht_bi : t ∈ ⋃ k ∈ K, gridCell (-h n) (h n) k := by
        rw [biUnion_unitGridIdx_gridCell hhn]
        exact ⟨ht.1.1.le, hlt⟩
      obtain ⟨k, hkK, htk⟩ := mem_iUnion₂.mp ht_bi
      have hk_u : k ∈ P1 ∪ P2 ∪ P3 := hpartn ▸ hkK
      simp only [Finset.mem_union] at hk_u
      rcases hk_u with (hk1 | hk2) | hk3
      · exact Or.inl (Or.inl ⟨mem_iUnion₂.mpr ⟨k, hk1, htk⟩, ht⟩)
      · exact Or.inl (Or.inr ⟨mem_iUnion₂.mpr ⟨k, hk2, htk⟩, ht⟩)
      · exact Or.inr ⟨Or.inl (mem_iUnion₂.mpr ⟨k, hk3, htk⟩), ht⟩
    · exact Or.inr ⟨Or.inr ⟨hge, ht.1.2⟩, ht⟩
  have hcell_vol_eq (k : ℤ) (hkK : k ∈ K) (P : ℝ → Prop) :
      volume {t ∈ gridCell (-h n) (h n) k | P (u₀ t)} =
        volume {t ∈ gridCell (-h n) (h n) k | P (u n t)} := by
    have hk_sub : gridOpenCell (-h n) (h n) k ⊆ Ioo (0 : ℝ) 1 :=
      gridOpenCell_subset_Ioo_unitGridIdx hhn hkK
    have hae_open : (u n : ℝ → ℝ) =ᵐ[volume.restrict (gridOpenCell (-h n) (h n) k)] u₀ :=
      ae_restrict_of_ae_restrict_of_subset hk_sub hae
    have hae_cell : (u n : ℝ → ℝ) =ᵐ[volume.restrict (gridCell (-h n) (h n) k)] u₀ := by
      rwa [gridCell_def, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [(ae_restrict_iff' (measurableSet_gridCell (-h n) (h n) k)).mp
      hae_cell.symm] with t ht
    exact and_congr_right fun htk ↦ by rw [ht htk]
  have hJ1_bound : (∫⁻ t in J1, ENNReal.ofReal ((u₀ t - v t) ^ 2)) ≤ ENNReal.ofReal (18 * τ) := by
    refine lintegral_well_cells_le hτ₀ hτ₁ hhn hu₀_meas (indexSetP1_subset _ _ _ _ _)
      (Or.inl rfl) (fun k hk1 t htk ↦ ?_) (· ≤ τ - 1) measurableSet_Iic
      (fun x hx hq ↦ by have := abs_le.mp hx; nlinarith)
      (fun k hk1 ↦ ?_)
    · have hv_eq := discreteApprox_eq_on_gridCell (τ := τ) (u := u n)
        (indexSetP1_subset _ _ _ _ _ hk1) htk
      change v t = _ at hv_eq
      rw [hv_eq]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hk1 hnot
    · rw [hcell_vol_eq k (indexSetP1_subset _ _ _ _ _ hk1) (· ≤ τ - 1)]
      exact (mem_indexSetP1.mp hk1).2
  have hJ2_bound : (∫⁻ t in J2, ENNReal.ofReal ((u₀ t - v t) ^ 2)) ≤ ENNReal.ofReal (18 * τ) := by
    have hdisj12 : Disjoint P1 P2 :=
      disjoint_indexSetP1_indexSetP2 (by linarith) hhn
        (fun k hk ↦ gridOpenCell_subset_Ioo_unitGridIdx hhn hk) hu_am
    refine lintegral_well_cells_le hτ₀ hτ₁ hhn hu₀_meas (indexSetP2_subset _ _ _ _ _)
      (Or.inr rfl) (fun k hk2 t htk ↦ ?_) (1 - τ ≤ ·) measurableSet_Ici
      (fun x hx hq ↦ by have := abs_le.mp hx; nlinarith)
      (fun k hk2 ↦ ?_)
    · have hv_eq := discreteApprox_eq_on_gridCell (τ := τ) (u := u n)
        (indexSetP2_subset _ _ _ _ _ hk2) htk
      change v t = _ at hv_eq
      rw [hv_eq]
      exact ite_eq_right_iff.mpr fun hk1 ↦ absurd hk1 (Finset.disjoint_right.mp hdisj12 hk2)
    · rw [hcell_vol_eq k (indexSetP2_subset _ _ _ _ _ hk2) (1 - τ ≤ ·)]
      exact (mem_indexSetP2.mp hk2).2
  have hJ3_bound :
      (∫⁻ t in J3, ENNReal.ofReal ((u₀ t - v t) ^ 2)) ≤ ENNReal.ofReal (τ / 2) := by
    have hL_meas : MeasurableSet L_small :=
      measurableSet_Ioo.inter ((continuous_abs.measurable.comp hu₀_meas) measurableSet_Iic)
    have hJ3_meas : MeasurableSet J3 :=
      ((Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_gridCell (-h n) (h n) k).union
        measurableSet_Ico).inter hL_meas
    have hP3_card : P3.card ≤ M :=
      (Finset.card_le_card Finset.subset_union_right).trans hMn
    have hJ3_vol : volume J3 ≤ ENNReal.ofReal (((M : ℝ) + 1) * h n) := by
      calc volume J3
          ≤ volume ((⋃ k ∈ P3, gridCell (-h n) (h n) k) ∪ Ico ((m : ℝ) * h n) 1) :=
            measure_mono inter_subset_left
        _ ≤ (∑ k ∈ P3, volume (gridCell (-h n) (h n) k)) + volume (Ico ((m : ℝ) * h n) 1) :=
            (measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _) le_rfl)
        _ ≤ (∑ _k ∈ P3, ENNReal.ofReal (h n)) + ENNReal.ofReal (h n) := by
            refine add_le_add (Finset.sum_le_sum fun k _ ↦ (volume_gridCell _ _ _).le) ?_
            rw [Real.volume_Ico]
            exact ENNReal.ofReal_le_ofReal (one_sub_unitGridCount_mul_lt hhn).le
        _ = ENNReal.ofReal (((P3.card : ℝ) + 1) * h n) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hhn.le) hhn.le]
            congr 1; ring
        _ ≤ ENNReal.ofReal (((M : ℝ) + 1) * h n) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hhn.le)
            have : (P3.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hP3_card
            linarith
    calc (∫⁻ t in J3, ENNReal.ofReal ((u₀ t - v t) ^ 2))
        ≤ ∫⁻ _ in J3, ENNReal.ofReal ((2 + τ) ^ 2) := by
          refine setLIntegral_mono' hJ3_meas fun t ⟨_, htL⟩ ↦ ?_
          have habs := abs_le.mp htL.2
          rcases discreteApprox_mem_pm_one τ (h n) (u n) t with hv1 | hv1 <;>
            (change v t = _ at hv1; rw [hv1]; exact ENNReal.ofReal_le_ofReal (by nlinarith))
      _ = ENNReal.ofReal ((2 + τ) ^ 2) * volume J3 := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 + τ) ^ 2) * ENNReal.ofReal (((M : ℝ) + 1) * h n) :=
          mul_le_mul' le_rfl hJ3_vol
      _ = ENNReal.ofReal ((2 + τ) ^ 2 * (((M : ℝ) + 1) * h n)) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ENNReal.ofReal (τ / 2) := hJ3n.le
  calc (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((u₀ t - v t) ^ 2))
      ≤ (∫⁻ t in L_big, ENNReal.ofReal ((u₀ t - v t) ^ 2)) +
          (∫⁻ t in L_small, ENNReal.ofReal ((u₀ t - v t) ^ 2)) :=
        (lintegral_mono_set hI_sub).trans (lintegral_union_le _ _ _)
    _ ≤ (∫⁻ t in L_big, ENNReal.ofReal ((u₀ t - v t) ^ 2)) +
          ((∫⁻ t in J1, ENNReal.ofReal ((u₀ t - v t) ^ 2)) +
            (∫⁻ t in J2, ENNReal.ofReal ((u₀ t - v t) ^ 2)) +
            (∫⁻ t in J3, ENNReal.ofReal ((u₀ t - v t) ^ 2))) := by
        refine add_le_add le_rfl ?_
        calc (∫⁻ t in L_small, ENNReal.ofReal ((u₀ t - v t) ^ 2))
            ≤ ∫⁻ t in J1 ∪ J2 ∪ J3, ENNReal.ofReal ((u₀ t - v t) ^ 2) :=
              lintegral_mono_set hL_small_sub
          _ ≤ (∫⁻ t in J1 ∪ J2, ENNReal.ofReal ((u₀ t - v t) ^ 2)) +
                (∫⁻ t in J3, ENNReal.ofReal ((u₀ t - v t) ^ 2)) := lintegral_union_le _ _ _
          _ ≤ (∫⁻ t in J1, ENNReal.ofReal ((u₀ t - v t) ^ 2)) +
                (∫⁻ t in J2, ENNReal.ofReal ((u₀ t - v t) ^ 2)) +
                (∫⁻ t in J3, ENNReal.ofReal ((u₀ t - v t) ^ 2)) :=
              add_le_add (lintegral_union_le _ _ _) le_rfl
    _ ≤ ENNReal.ofReal (τ / 2) +
          (ENNReal.ofReal (18 * τ) + ENNReal.ofReal (18 * τ) + ENNReal.ofReal (τ / 2)) :=
        add_le_add hL_big_bound (add_le_add (add_le_add hJ1_bound hJ2_bound) hJ3_bound)
    _ = ENNReal.ofReal (37 * τ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Quantitative asymptotic `L²(0, 1)` norm bound between a finite-energy sequence and its
piecewise-constant discrete approximant. -/
theorem eLpNorm_sub_discreteApprox_le_eventually
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε h : ℕ → ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {α β C θ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hlog : Tendsto (fun n ↦ Real.log (h n) / Real.log (ε n)) atTop (𝓝 θ))
    (hθ : θ < 1)
    (hE : ∀ᶠ n in atTop, criticalEnergy W a (δ n) (ε n) (u n) ≤ (C : EReal))
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8)) :
    ∀ᶠ n in atTop,
      eLpNorm ((u n : ℝ → ℝ) - discreteApprox τ (h n) (u n)) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) ≤ ENNReal.ofReal (Real.sqrt (37 * τ)) := by
  filter_upwards [lintegral_ofReal_sq_sub_discreteApprox_le_eventually
    hW ha hε hh hlog hθ hE hτ] with n hn
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hf_meas : AEStronglyMeasurable ((u n : ℝ → ℝ) - discreteApprox τ (h n) (u n)) μ :=
    (Lp.aestronglyMeasurable (u n)).sub
      (measurable_discreteApprox τ (h n) (u n)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf_meas]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hrw : (∫⁻ t, ‖((u n : ℝ → ℝ) - discreteApprox τ (h n) (u n)) t‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((u n t - discreteApprox τ (h n) (u n) t) ^ 2) := by
    refine lintegral_congr fun t ↦ ?_
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hrw]
  calc (∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((u n t - discreteApprox τ (h n) (u n) t) ^ 2)) ^ (2 : ℝ)⁻¹
      ≤ (ENNReal.ofReal (37 * τ)) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow hn (by positivity)
    _ = ENNReal.ofReal (Real.sqrt (37 * τ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [hτ.1]) (by positivity),
          Real.sqrt_eq_rpow, one_div]

/-- Quantitative asymptotic Bochner `L²(0, 1)` integral bound between a finite-energy sequence and
its piecewise-constant discrete approximant. -/
theorem integral_sq_sub_discreteApprox_le_eventually
    {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε h : ℕ → ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {α β C θ : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hh : Tendsto h atTop (𝓝[>] (0 : ℝ)))
    (hlog : Tendsto (fun n ↦ Real.log (h n) / Real.log (ε n)) atTop (𝓝 θ))
    (hθ : θ < 1)
    (hE : ∀ᶠ n in atTop, criticalEnergy W a (δ n) (ε n) (u n) ≤ (C : EReal))
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 8)) :
    ∀ᶠ n in atTop,
      (∫ t in Ioo (0 : ℝ) 1, (u n t - discreteApprox τ (h n) (u n) t) ^ 2) ≤ 37 * τ := by
  filter_upwards [lintegral_ofReal_sq_sub_discreteApprox_le_eventually
    hW ha hε hh hlog hθ hE hτ] with n hn
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hf_meas : AEStronglyMeasurable ((u n : ℝ → ℝ) - discreteApprox τ (h n) (u n)) μ :=
    (Lp.aestronglyMeasurable (u n)).sub
      (measurable_discreteApprox τ (h n) (u n)).aestronglyMeasurable
  have hint : Integrable (fun t ↦ (u n t - discreteApprox τ (h n) (u n) t) ^ 2) μ := by
    refine ⟨hf_meas.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ t, ‖(u n t - discreteApprox τ (h n) (u n) t) ^ 2‖ₑ ∂μ) =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((u n t - discreteApprox τ (h n) (u n) t) ^ 2) := by
      refine lintegral_congr fun t ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact hn.trans_lt ENNReal.ofReal_lt_top
  have hnn : 0 ≤ᵐ[μ] fun t ↦ (u n t - discreteApprox τ (h n) (u n) t) ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnn
  have hle : ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, (u n t - discreteApprox τ (h n) (u n) t) ^ 2) ≤
      ENNReal.ofReal (37 * τ) := hofReal.le.trans hn
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hτ.1])).mp hle

end L2Approx

/-! ### Main sequential compactness proposition -/

section MainCompactness

/-- **Sequential compactness for critical-scale phase-transition energies**: every sequence
`u_n ∈ L²(0, 1)` with uniformly bounded critical-scale energy along `ε_n → 0⁺` admits a
subsequence converging strongly in `L²(0, 1)` and almost everywhere on `(0, 1)` to a limit
`v ∈ BV((0, 1); {-1, 1})`. -/
theorem compactness {W : ℝ → ℝ} {a : ℝ → ℝ → ℝ} {δ ε : ℕ → ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {α β C : ℝ}
    (hW : IsDoubleWellPotential W) (ha : IsPeriodicKernel a α β)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hE : ∀ n, criticalEnergy W a (δ n) (ε n) (u n) ≤ (C : EReal)) :
    ∃ (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (φ : ℕ → ℕ),
      StrictMono φ ∧
        MeasureTheory.MemBinaryBV 0 1 v ∧
        Tendsto (u ∘ φ) atTop (𝓝 v) ∧
        ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
          Tendsto (fun m ↦ u (φ m) t) atTop (𝓝 (v t)) := by
  classical
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let h : ℕ → ℝ := fun n ↦ Real.sqrt (ε n)
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp (hε.mono_right nhdsWithin_le_nhds)
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hε self_mem_nhdsWithin] with n hn
    exact Real.sqrt_pos.mpr hn
  have hh : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh_zero, hh_pos⟩
  have hlog : Tendsto (fun n ↦ Real.log (h n) / Real.log (ε n)) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε (Ioo_mem_nhdsGT zero_lt_one)] with n hn
    have hln_ne : Real.log (ε n) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hn.1 hn.2.ne
    dsimp [h]
    rw [Real.log_sqrt hn.1.le, div_right_comm, div_self hln_ne]
  have hθ : (1 / 2 : ℝ) < 1 := by norm_num
  have hE_ev : ∀ᶠ n in atTop, criticalEnergy W a (δ n) (ε n) (u n) ≤ (C : EReal) :=
    Eventually.of_forall hE
  obtain ⟨M, hM_ev⟩ := discretization_unit_bad_card_bdd hW ha hε hh_pos hlog hθ hE_ev
  let K₀ : ℕ := 2 * M + 1
  let τ : ℕ → ℝ := fun k ↦ 1 / (16 * ((k : ℝ) + 1))
  have hτ_mem (k : ℕ) : τ k ∈ Ioo (0 : ℝ) (1 / 8) := by
    dsimp [τ]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hτ_zero : Tendsto τ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity))
  have hsqrt_zero : Tendsto (fun k ↦ Real.sqrt (37 * τ k)) atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun k ↦ 37 * τ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (37 : ℝ))).mul hτ_zero
    exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hmul0
  let V : ℕ → ℕ → ℝ → ℝ := fun k n ↦ discreteApprox (τ k) (h n) (u n)
  let V_lp : ℕ → ℕ → Lp ℝ 2 μ := fun k n ↦
    (memLp_of_isBinaryValued
      (measurable_discreteApprox (τ k) (h n) (u n)).aestronglyMeasurable
      (isBinaryValued_discreteApprox (τ k) (h n) (u n))).toLp (V k n)
  have hV_card (k : ℕ) : ∀ᶠ n in atTop, (MeasureTheory.binaryJumpSet 0 1 (V k n)).card ≤ K₀ := by
    filter_upwards [discretization_unit_partition_eventually hW hε hh_pos hlog hθ hE_ev
      (τ k) (hτ_mem k), hM_ev (τ k) (hτ_mem k)] with n hpartn hMn
    exact (card_binaryJumpSet_discreteApprox_le hpartn).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 hMn) 1)
  have hstep_ex (k : ℕ) (prev : ℕ → ℕ) (hprev : StrictMono prev) :
      ∃ p : (ℕ → ℕ) × (ℝ → ℝ),
        (∃ ξ : ℕ → ℕ, StrictMono ξ ∧ p.1 = prev ∘ ξ) ∧
        Measurable p.2 ∧
        MeasureTheory.MemBinaryBV 0 1 p.2 ∧
        (MeasureTheory.binaryJumpSet 0 1 p.2).card ≤ K₀ ∧
        ∀ᵐ t ∂μ, Tendsto (fun m ↦ V k (p.1 m) t) atTop (𝓝 (p.2 t)) := by
    obtain ⟨w, ξ, hξ, hw_meas, hw_bv, hw_card, htend⟩ :=
      exists_subseq_tendsto_ae_of_card_binaryJumpSet_le
        (fun m ↦ memBinaryBV_discreteApprox (τ k) (h (prev m)) (u (prev m)))
        (hprev.tendsto_atTop.eventually (hV_card k))
    exact ⟨(prev ∘ ξ, w), ⟨ξ, hξ, rfl⟩, hw_meas, hw_bv, hw_card, htend⟩
  let stepChoice (k : ℕ) (prev : ℕ → ℕ) : (ℕ → ℕ) × (ℝ → ℝ) :=
    if hprev : StrictMono prev then (hstep_ex k prev hprev).choose else (id, fun _ ↦ 1)
  let chain : ℕ → (ℕ → ℕ) × (ℝ → ℝ) := fun k ↦
    Nat.rec (stepChoice 0 id) (fun j ih ↦ stepChoice (j + 1) ih.1) k
  let ψ : ℕ → ℕ → ℕ := fun k ↦ (chain k).1
  let w_fun : ℕ → ℝ → ℝ := fun k ↦ (chain k).2
  have hchain_spec : ∀ k : ℕ,
      StrictMono (ψ k) ∧ Measurable (w_fun k) ∧ MeasureTheory.MemBinaryBV 0 1 (w_fun k) ∧
      (MeasureTheory.binaryJumpSet 0 1 (w_fun k)).card ≤ K₀ ∧
      ∀ᵐ t ∂μ, Tendsto (fun m ↦ V k (ψ k m) t) atTop (𝓝 (w_fun k t)) := by
    intro k
    induction k with
    | zero =>
      have heq : chain 0 = (hstep_ex 0 id strictMono_id).choose := by
        simp [chain, stepChoice, strictMono_id]
      obtain ⟨⟨ξ, hξ, h1⟩, h2, h3, h4, h5⟩ := (hstep_ex 0 id strictMono_id).choose_spec
      exact ⟨by change StrictMono (chain 0).1; rw [heq, h1]; exact strictMono_id.comp hξ,
        by simpa only [w_fun, heq] using h2, by simpa only [w_fun, heq] using h3,
        by simpa only [w_fun, heq] using h4, by simpa only [ψ, w_fun, heq] using h5⟩
    | succ k ih =>
      have heq : chain (k + 1) = (hstep_ex (k + 1) (ψ k) ih.1).choose := by
        change stepChoice (k + 1) (ψ k) = _; simp [stepChoice, ih.1]
      obtain ⟨⟨ξ, hξ, h1⟩, h2, h3, h4, h5⟩ := (hstep_ex (k + 1) (ψ k) ih.1).choose_spec
      exact ⟨by change StrictMono (chain (k + 1)).1; rw [heq, h1]; exact ih.1.comp hξ,
        by simpa only [w_fun, heq] using h2, by simpa only [w_fun, heq] using h3,
        by simpa only [w_fun, heq] using h4, by simpa only [ψ, w_fun, heq] using h5⟩
  have hsub_rel (k : ℕ) : ∀ r ≥ k, ∃ η : ℕ → ℕ, StrictMono η ∧ ψ r = ψ k ∘ η := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ r _ ihr =>
      obtain ⟨η, hη, heq_r⟩ := ihr
      have hprev : StrictMono (ψ r) := (hchain_spec r).1
      have heq_s : ψ (r + 1) = ((hstep_ex (r + 1) (ψ r) hprev).choose).1 := by
        change (stepChoice (r + 1) (ψ r)).1 = _; simp [stepChoice, hprev]
      obtain ⟨ξ, hξ, h1⟩ := (hstep_ex (r + 1) (ψ r) hprev).choose_spec.1
      exact ⟨η ∘ ξ, hη.comp hξ, by rw [heq_s, h1, heq_r]; rfl⟩
  have hw_bin (k : ℕ) : MeasureTheory.IsBinaryValued 0 1 (w_fun k) :=
    ((MeasureTheory.memBinaryBV_iff 0 1 (w_fun k)).mp (hchain_spec k).2.2.1).2
  let w_lp : ℕ → Lp ℝ 2 μ := fun k ↦
    (memLp_of_isBinaryValued (hchain_spec k).2.1.aestronglyMeasurable (hw_bin k)).toLp (w_fun k)
  have hV_tend (k : ℕ) : Tendsto (fun m ↦ V_lp k (ψ k m)) atTop (𝓝 (w_lp k)) :=
    tendsto_toLp_of_tendsto_ae_of_isBinaryValued
      (fun m ↦ (measurable_discreteApprox (τ k) (h (ψ k m)) (u (ψ k m))).aestronglyMeasurable)
      (fun m ↦ isBinaryValued_discreteApprox (τ k) (h (ψ k m)) (u (ψ k m)))
      (hchain_spec k).2.1.aestronglyMeasurable (hw_bin k) (hchain_spec k).2.2.2.2
  let φ : ℕ → ℕ := fun i ↦ ψ i i
  have hφ_mono : StrictMono φ := by
    intro i j hij
    obtain ⟨η, hη, heq⟩ := hsub_rel (i + 1) j (Nat.succ_le_of_lt hij)
    have hprev : StrictMono (ψ i) := (hchain_spec i).1
    have heq_s : ψ (i + 1) = ((hstep_ex (i + 1) (ψ i) hprev).choose).1 := by
      change (stepChoice (i + 1) (ψ i)).1 = _; simp [stepChoice, hprev]
    obtain ⟨ξ, hξ, h1⟩ := (hstep_ex (i + 1) (ψ i) hprev).choose_spec.1
    dsimp [φ]; rw [heq, heq_s, h1]
    exact hprev ((hij.trans_le (hη.id_le j)).trans_le (hξ.id_le (η j)))
  have hV_diag (k : ℕ) : Tendsto (fun i ↦ V_lp k (φ i)) atTop (𝓝 (w_lp k)) := by
    have hex : ∀ i, ∃ m, (k ≤ i → i ≤ m ∧ φ i = ψ k m) := by
      intro i
      by_cases hki : k ≤ i
      · obtain ⟨η, hη, heq⟩ := hsub_rel k i hki
        exact ⟨η i, fun _ ↦ ⟨hη.id_le i, by dsimp [φ]; rw [heq]; rfl⟩⟩
      · exact ⟨0, fun h ↦ absurd h hki⟩
    choose idx hidx using hex
    have hidx_top : Tendsto idx atTop atTop :=
      tendsto_atTop_mono' atTop
        (by filter_upwards [eventually_ge_atTop k] with i hi; exact (hidx i hi).1) tendsto_id
    refine ((hV_tend k).comp hidx_top).congr' ?_
    filter_upwards [eventually_ge_atTop k] with i hi
    simp [(hidx i hi).2]
  have hdist_u_V (k : ℕ) :
      ∀ᶠ i in atTop, dist (u (φ i)) (V_lp k (φ i)) ≤ Real.sqrt (37 * τ k) := by
    have hev_n := eLpNorm_sub_discreteApprox_le_eventually hW ha hε hh hlog hθ hE_ev (hτ_mem k)
    filter_upwards [hφ_mono.tendsto_atTop.eventually hev_n] with i hi
    rw [dist_eq_norm, Lp.norm_def]
    have hae_sub : ((u (φ i) - V_lp k (φ i) : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ]
        ((u (φ i) : ℝ → ℝ) - V k (φ i)) :=
      (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub (MemLp.coeFn_toLp _))
    rw [eLpNorm_congr_ae hae_sub]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq
      (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
  have hdist_w (k m : ℕ) :
      dist (w_lp k) (w_lp m) ≤ Real.sqrt (37 * τ k) + Real.sqrt (37 * τ m) := by
    have hd1 : Tendsto (fun i ↦ dist (w_lp k) (V_lp k (φ i))) atTop (𝓝 0) := by
      simpa only [dist_self] using Tendsto.dist (tendsto_const_nhds (x := w_lp k)) (hV_diag k)
    have hd2 : Tendsto (fun i ↦ dist (V_lp m (φ i)) (w_lp m)) atTop (𝓝 0) := by
      simpa only [dist_self] using Tendsto.dist (hV_diag m) (tendsto_const_nhds (x := w_lp m))
    have ht_rhs : Tendsto
        (fun i ↦ dist (w_lp k) (V_lp k (φ i)) + Real.sqrt (37 * τ k) +
          Real.sqrt (37 * τ m) + dist (V_lp m (φ i)) (w_lp m))
        atTop (𝓝 (0 + Real.sqrt (37 * τ k) + Real.sqrt (37 * τ m) + 0)) :=
      (((hd1.add tendsto_const_nhds).add tendsto_const_nhds).add hd2)
    rw [zero_add, add_zero] at ht_rhs
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht_rhs ?_
    filter_upwards [hdist_u_V k, hdist_u_V m] with i hik him
    calc dist (w_lp k) (w_lp m)
        ≤ dist (w_lp k) (V_lp k (φ i)) + dist (V_lp k (φ i)) (u (φ i)) +
            dist (u (φ i)) (V_lp m (φ i)) + dist (V_lp m (φ i)) (w_lp m) := by
          linarith [dist_triangle4 (w_lp k) (V_lp k (φ i)) (u (φ i)) (w_lp m),
            dist_triangle (u (φ i)) (V_lp m (φ i)) (w_lp m)]
      _ ≤ dist (w_lp k) (V_lp k (φ i)) + Real.sqrt (37 * τ k) +
            Real.sqrt (37 * τ m) + dist (V_lp m (φ i)) (w_lp m) := by
          rw [dist_comm (V_lp k (φ i)) (u (φ i))]
          linarith
  have hcauchy : CauchySeq w_lp := by
    rw [Metric.cauchySeq_iff]
    intro ε₀ hε₀
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsqrt_zero (ε₀ / 2) (half_pos hε₀)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have hk' : Real.sqrt (37 * τ k) < ε₀ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hN k hk
    have hm' : Real.sqrt (37 * τ m) < ε₀ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hN m hm
    linarith [hdist_w k m]
  obtain ⟨v, hv_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_bv : MeasureTheory.MemBinaryBV 0 1 v := by
    have hinm : TendstoInMeasure μ (fun k ↦ (w_lp k : ℝ → ℝ)) atTop v :=
      tendstoInMeasure_of_tendsto_Lp hv_tend
    obtain ⟨ns, _, hns_ae⟩ := hinm.exists_seq_tendsto_ae
    have hw_coe_all : ∀ᵐ t ∂μ, ∀ j, (w_lp (ns j) : ℝ → ℝ) t = w_fun (ns j) t :=
      ae_all_iff.mpr fun j ↦ MemLp.coeFn_toLp _
    have hw_ae : ∀ᵐ t ∂μ, Tendsto (fun j ↦ w_fun (ns j) t) atTop (𝓝 (v t)) := by
      filter_upwards [hns_ae, hw_coe_all] with t ht hcoe
      exact ht.congr fun j ↦ hcoe j
    refine MeasureTheory.memBinaryBV_of_tendsto_ae
      (fun j ↦ (hchain_spec (ns j)).2.2.1)
      ⟨2 * (K₀ : ℝ≥0∞), ENNReal.mul_lt_top (by simp) (ENNReal.natCast_lt_top K₀), fun j ↦ ?_⟩
      (Lp.aestronglyMeasurable v) hw_ae
    rw [MeasureTheory.totalVariationOn_Ioo_eq_two_mul_card_binaryJumpSet
      (hchain_spec (ns j)).2.2.1]
    gcongr
    exact (hchain_spec (ns j)).2.2.2.1
  have hu_tend : Tendsto (u ∘ φ) atTop (𝓝 v) := by
    rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hsqrt_zero (ε₀ / 3) (by positivity)
    obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hv_tend (ε₀ / 3) (by positivity)
    let k := max k₁ k₂
    have hsqrt_k : Real.sqrt (37 * τ k) < ε₀ / 3 := by
      simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hk₁ k (le_max_left _ _)
    have hw_k : dist (w_lp k) v < ε₀ / 3 := hk₂ k (le_max_right _ _)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hdist_u_V k)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hV_diag k) (ε₀ / 3) (by positivity)
    refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
    have h1 : dist (u (φ i)) (V_lp k (φ i)) ≤ Real.sqrt (37 * τ k) := hN₁ i (le_of_max_le_left hi)
    have h2 : dist (V_lp k (φ i)) (w_lp k) < ε₀ / 3 := hN₂ i (le_of_max_le_right hi)
    calc dist ((u ∘ φ) i) v
        ≤ dist (u (φ i)) (V_lp k (φ i)) + dist (V_lp k (φ i)) (w_lp k) + dist (w_lp k) v :=
          dist_triangle4 (u (φ i)) (V_lp k (φ i)) (w_lp k) v
      _ < ε₀ / 3 + ε₀ / 3 + ε₀ / 3 := by linarith
      _ = ε₀ := by ring
  obtain ⟨ξ, hξ_mono, hξ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hu_tend).exists_seq_tendsto_ae
  exact ⟨v, φ ∘ ξ, hφ_mono.comp hξ_mono, hv_bv, hu_tend.comp hξ_mono.tendsto_atTop, hξ_ae⟩

end MainCompactness

end Papers.arxiv_2606_08134

end
